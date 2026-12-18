import Support
open Profiles Finset
namespace Many
-- Each entry counts disagreements for one possible transcript.
-- Fixed tests keep all transcripts together, forcing a shared next test.
-- Adaptive tests separate the two replies.
def replies (fixed side : Bool) := if fixed then [false,true] else [side]
def move (L : List (Code ℕ)) (Q : W) (fixed side : Bool) : List (Code ℕ) :=
  L.flatMap fun p => (replies fixed side).map fun y S =>
    p S + if decide (S ∩ Q).Nonempty = y then 0 else 1

def Play (fixed : Bool) (U : W) (s t : ℕ) : ℕ → List (Code ℕ) → Prop
  | 0,L => ∀ p ∈ L, Leaf U s t p
  | d+1,L => ∃ Q : W, Play fixed U s t d (move L Q fixed false) ∧
                       Play fixed U s t d (move L Q fixed true)

variable {α : Type} [Fintype α] [DecidableEq α]
def carry (f : ℕ → α) (L : List (Code α)) : List (Code ℕ) :=
  L.map fun p S => p (S.image f)
def extend (L : List (Code α)) (fixed side : Bool) : List (Code (α × Bool)) :=
  L.flatMap fun p => (replies fixed side).map fun y V =>
    p (V.image Prod.fst) + if decide (∃ a ∈ V, a.2 = true) = y then 0 else 1
def tag (f : ℕ → α) (Q : W) := fun i => (f i,decide (i ∈ Q))

lemma carry_step (f : ℕ → α) (Q : W) (L : List (Code α)) (fixed side : Bool) :
    move (carry f L) Q fixed side = carry (tag f Q) (extend L fixed side) := by
  have e (S : W) : decide (∃ a ∈ S.image (tag f Q), a.2 = true) = decide (S ∩ Q).Nonempty := by
    apply Bool.eq_iff_iff.mpr
    simp [tag,Finset.Nonempty]
  simp only [move,carry,extend,List.flatMap_map,List.map_flatMap,Function.comp_def,List.map_map,
    e,image_image]
  rfl

def add (M : ℕ) (a b : α × Bool → ℕ) (x : α) :=
  min M (min (a (x,true)) (b (x,true)) + min (a (x,false)) (b (x,false)))
def forms (fixed : Bool) (M s t : ℕ) : (d : ℕ) → {β : Type} → [Fintype β] → [DecidableEq β] →
    List (Code β) → Finset (β → ℕ)
  | 0,β,_,_,L => (univ.image (decode M : (β → Fin 3) → β → ℕ)).filter
    (fun h => ∀ p ∈ L, cert s t p h)
  | d+1,_,_,_,L => (forms fixed M s t d (extend L fixed false) ×ˢ
    forms fixed M s t d (extend L fixed true)).image (fun p => add M p.1 p.2)

theorem allTables (fixed : Bool) (M s t d : ℕ) (pos : 0 < s) (U : W)
    (f : ℕ → α) (L : List (Code α)) (size : U.card ≤ M) :
    Play fixed U s t d (carry f L) ↔
    ∃ h ∈ forms fixed M s t d L, ∀ x, hist U f x ≤ h x := by
  induction d generalizing α with
  | zero =>
    have bound (x) : hist U f x ≤ M := (card_filter_le _ _).trans size
    rw [Play,forms]
    simp only [carry,List.forall_mem_map,cert_ok _ _ _ _ pos,mem_filter]
    constructor
    · intro ok
      refine ⟨expand M (hist U f),⟨?_,fun p v => cert_expand bound (ok p v)⟩,?_⟩
      · refine mem_image.mpr ⟨fun x => if hist U f x = 0 then 0 else if hist U f x = 1 then 1 else 2,mem_univ _,?_⟩
        ext x
        by_cases z : hist U f x = 0
        · simp [decode,expand,z]
        by_cases o : hist U f x = 1
        · simp [decode,expand,o]
        simp [decode,expand,z,o,show ¬ hist U f x ≤ 1 by omega]
      intro x; unfold expand; split; exact le_rfl; exact bound x
    rintro ⟨_,⟨_,ok⟩,le⟩ p v
    exact cert_down pos le (ok p v)
  | succ d ih =>
    rw [Play,forms]
    simp only [carry_step,ih]
    constructor
    · rintro ⟨Q,⟨a,m,va⟩,b,n,vb⟩
      refine ⟨add M a b,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨m,n⟩,rfl⟩,?_⟩
      intro x
      have le : hist U f x ≤ M := (card_filter_le _ _).trans size
      have a1 := va (x,true)
      have a2 := va (x,false)
      have b1 := vb (x,true)
      have b2 := vb (x,false)
      unfold tag at a1 a2 b1 b2
      obtain ⟨u,v⟩ := counts U Q f x
      unfold add; omega
    rintro ⟨h,m,z⟩
    obtain ⟨⟨a,b⟩,mm,rfl⟩ := mem_image.mp m
    obtain ⟨ma,mb⟩ := mem_product.mp mm
    let c := fun w => min (a w) (b w)
    have le (x) : hist U f x ≤ combine M (fun x => c (x,false)) c x := by
      specialize z x; simpa [combine,c,add] using z
    obtain ⟨Q,_,ok⟩ := split_counts U f _ _ M le
    exact ⟨Q,⟨a,ma,fun w => (ok w).trans (min_le_left _ _)⟩,
      b,mb,fun w => (ok w).trans (min_le_right _ _)⟩

def cap (fixed : Bool) (M s t d : ℕ) :=
  (forms fixed M s t d [fun _ : Finset Unit => 0]).sup fun h => h ()

theorem decideBudget (fixed : Bool) (U : W) (s t d : ℕ) (pos : 0 < s)
    (live : 0 < U.card) :
    Play fixed U s t d [fun _ => 0] ↔ U.card ≤ cap fixed U.card s t d := by
  have w := allTables fixed U.card s t d pos U (fun _ => ()) [fun _ => 0] le_rfl
  simp only [carry,List.map_cons,List.map_nil] at w
  rw [w]
  simp [hist]
  unfold cap
  constructor
  · rintro ⟨v,m,h⟩
    exact (h ()).trans (le_sup (f:=fun h => h ()) m)
  intro h
  obtain ⟨v,m,z⟩ := Finset.lt_sup_iff.mp ((Nat.sub_lt live (by decide : 0 < 1)).trans_le h)
  exact ⟨v,m,by intro x; cases x; change U.card ≤ v (); omega⟩
#print axioms decideBudget
