import Profiles
open Finset
namespace Profiles
variable {α : Type} [Fintype α] [DecidableEq α]
def more (R : Rules α) : Rules (α × Bool) := Prod.snd :: R.map (fun r t => r t.1)
def combine (M : ℕ) (b : α → ℕ) (c : α × Bool → ℕ) (x : α) :=
  min M (c (x,true) + min (c (x,false)) (b x))
def decode (M : ℕ) (v : α → Fin 3) (x : α) :=
  if v x = 0 then 0 else if v x = 1 then 1 else M
instance (s : ℕ) (R : Rules α) (h : α → ℕ) : Decidable (terminal s R h) := by
  unfold terminal; infer_instance

def front (M s : ℕ) : (d : ℕ) → {β : Type} → [Fintype β] → [DecidableEq β] →
    Rules β → Finset (β → ℕ)
  | 0,β,_,_,R => (univ.image (decode M : (β → Fin 3) → β → ℕ)).filter (terminal s R)
  | d+1,_,_,_,R => (front M s d R ×ˢ front M s d (more R)).image
        (fun p => combine M p.1 p.2)

def below (M s d : ℕ) (R : Rules α) (h : α → ℕ) :=
  ∃ b ∈ front M s d R, ∀ x, h x ≤ b x

lemma base (M s : ℕ) (R : Rules α) (h : α → ℕ) (bound : ∀ x, h x ≤ M) :
    below M s 0 R h ↔ terminal s R h := by
  unfold below; rw [front]
  constructor
  · rintro ⟨b,m,u⟩
    exact down u (mem_filter.mp m).2
  intro t
  refine ⟨expand M h,mem_filter.mpr ⟨?_,expand_ok bound t⟩,?_⟩
  · refine mem_image.mpr ⟨fun x => if h x = 0 then 0 else if h x = 1 then 1 else 2,mem_univ _,?_⟩
    ext x
    by_cases z : h x = 0
    · simp [decode,expand,z]
    by_cases o : h x = 1
    · simp [decode,expand,o]
    simp [decode,expand,z,o,show ¬ h x ≤ 1 by omega]
  intro x; unfold expand; split; exact le_rfl; exact bound x

lemma split_state (U Q : W) (f : ℕ → α) (R : Rules α) :
    let g := fun i => (f i,decide (i ∈ Q))
    (fun S => state U f R S ∧ ¬(S ∩ Q).Nonempty) = state (U \ Q) f R ∧
    (fun S => state U f R S ∧ (S ∩ Q).Nonempty) = state U g (more R) := by
  intro g
  constructor
  · funext S; apply propext
    constructor
    · rintro ⟨⟨u,t⟩,n⟩
      exact ⟨fun i hi => mem_sdiff.mpr ⟨u hi,fun m => n ⟨i,mem_inter.mpr ⟨hi,m⟩⟩⟩,t⟩
    rintro ⟨u,t⟩
    exact ⟨⟨u.trans sdiff_subset,t⟩,fun ⟨i,m⟩ => (mem_sdiff.mp (u (mem_inter.mp m).1)).2
      (mem_inter.mp m).2⟩
  funext S; apply propext
  simp [state,more,g,Finset.Nonempty,and_assoc,and_comm,and_left_comm]

lemma counts (U Q : W) (f : ℕ → α) (x : α) :
    let g := fun i => (f i,decide (i ∈ Q))
    hist U g (x,false) = hist (U \ Q) f x ∧
    hist U g (x,true) + hist (U \ Q) f x = hist U f x := by
  intro g
  have v : U.filter (fun i => g i = (x,false)) = (U \ Q).filter (fun i => f i = x) := by
    ext i; simp [g]; tauto
  have u : U.filter (fun i => g i = (x,true)) = (U.filter (fun i => f i = x)) \ (U \ Q).filter (fun i => f i = x) := by
    ext i; simp [g]; tauto
  unfold hist
  rw [u,v]
  exact ⟨rfl,card_sdiff_add_card_eq_card (filter_subset_filter _ sdiff_subset)⟩
lemma split_counts (U : W) (f : ℕ → α) (b : α → ℕ) (c : α × Bool → ℕ)
    (M : ℕ) (bound : ∀ x, hist U f x ≤ combine M b c x) :
    ∃ Q : W, (∀ x, hist (U \ Q) f x ≤ b x) ∧
    (∀ t, hist U (fun i => (f i,decide (i ∈ Q))) t ≤ c t) := by
  classical
  let n := fun x => min (hist U f x) (min (c (x,false)) (b x))
  have a (x) : ∃ V ⊆ U.filter (fun i => f i = x), V.card = n x :=
    exists_subset_card_eq (min_le_left _ _)
  choose T sub num using a
  let Q := U.filter fun i => i ∉ T (f i)
  have eq (x) : hist (U \ Q) f x = n x := by
    rw [← num x]
    apply congrArg Finset.card
    ext i
    simp only [Q,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨⟨m,e⟩,z⟩
      rw [z] at e; tauto
    intro m
    obtain ⟨u,v⟩ := mem_filter.mp (sub x m)
    rw [v]; tauto
  refine ⟨Q,fun x => by rw [eq]; unfold n; omega,?_⟩
  rintro ⟨x,y⟩
  obtain ⟨u,v⟩ := counts U Q f x
  rw [eq] at u v
  specialize bound x
  unfold combine at bound
  unfold n at u v
  cases y <;> omega

theorem profiles (M s d : ℕ) (U : W) (f : ℕ → α) (R : Rules α) (size : U.card ≤ M) :
    Win s d (state U f R) ↔ below M s d R (hist U f) := by
  have h (x) : hist U f x ≤ M := (card_filter_le _ _).trans size
  induction d generalizing α U with
  | zero => rw [base _ _ _ _ h,end_ok]
  | succ d ih =>
    unfold below; rw [front]
    constructor
    · intro w
      cases w with
      | ask Q no yes =>
        obtain ⟨a,e⟩ := split_state U Q f R
        rw [a] at no
        rw [e] at yes
        have smaller := (card_le_card (show U \ Q ⊆ U from sdiff_subset)).trans size
        obtain ⟨b,m,u⟩ := (ih (U \ Q) f R smaller (fun x => (card_filter_le _ _).trans smaller)).mp no
        obtain ⟨c,l,v⟩ := (ih U _ (more R) size (fun x => (card_filter_le _ _).trans size)).mp yes
        refine ⟨combine M b c,mem_image.mpr ⟨(b,c),mem_product.mpr ⟨m,l⟩,rfl⟩,?_⟩
        intro x
        obtain ⟨p,q⟩ := counts U Q f x
        have t := v (x,true)
        have g := v (x,false)
        specialize u x; specialize h x
        unfold combine; omega
    rintro ⟨r,m,u⟩
    obtain ⟨⟨b,c⟩,l,rfl⟩ := mem_image.mp m
    obtain ⟨e,t⟩ := mem_product.mp l
    obtain ⟨Q,qn,qy⟩ := split_counts U f b c M u
    obtain ⟨a,g⟩ := split_state U Q f R
    apply Win.ask Q
    · rw [a]
      have smaller := (card_le_card (show U \ Q ⊆ U from sdiff_subset)).trans size
      exact (ih _ f R smaller (fun x => (card_filter_le _ _).trans smaller)).mpr ⟨b,e,qn⟩
    rw [g]
    exact (ih _ _ (more R) size (fun x => (card_filter_le _ _).trans size)).mpr ⟨c,t,qy⟩

lemma singles {s d : ℕ} {p : P} (w : Win s d p) (pos : 0 < s) (U : W)
    (one : ∀ i ∈ U, p {i}) (two : ∀ i ∈ U, ∀ j ∈ U, p {i,j}) :
    U.card ≤ 2^d := by
  induction w generalizing U with
  | report r _ ok =>
    rw [pow_zero,card_le_one]
    intro i m j n
    by_contra ne
    have h := ok _ (one i m)
    have g := ok _ (two i m j n)
    simp [ne] at h g; omega
  | name A e ok =>
    obtain ⟨k,m⟩ := card_pos.mp (show 0 < A.card by omega)
    rw [pow_zero,card_le_one]
    intro i u j v
    exact (mem_singleton.mp (ok _ (one i u) m)).symm.trans (mem_singleton.mp (ok _ (one j v) m))
  | @ask p d Q _ _ ih jh =>
    have a := ih (U \ Q) (by
      intro i h
      obtain ⟨u,v⟩ := mem_sdiff.mp h
      exact ⟨one i u,by simp [Finset.Nonempty,v]⟩) (by
      intro i m j n
      obtain ⟨u,v⟩ := mem_sdiff.mp m
      obtain ⟨u',v'⟩ := mem_sdiff.mp n
      refine ⟨two i u j u',?_⟩
      rintro ⟨k,hk⟩
      obtain ⟨e,f⟩ := mem_inter.mp hk
      simp only [mem_insert,mem_singleton] at e
      rcases e with rfl|rfl <;> contradiction)
    have b := jh (U ∩ Q) (by
      intro i h
      obtain ⟨u,v⟩ := mem_inter.mp h
      exact ⟨one i u,⟨i,mem_inter.mpr ⟨by simp,v⟩⟩⟩) (by
      intro i m j n
      obtain ⟨u,v⟩ := mem_inter.mp m
      exact ⟨two i u j (mem_inter.mp n).1,⟨i,mem_inter.mpr ⟨by simp,v⟩⟩⟩)
    have := card_sdiff_add_card_inter U Q
    rw [pow_succ]; omega

def capacity (s d : ℕ) := (front (2^d) s d ([] : Rules Unit)).sup fun h => h ()

theorem exact (s d : ℕ) (pos : 0 < s) (U : W) :
    Win s d (fun S => S ⊆ U) ↔ U.card ≤ capacity s d := by
  let f : ℕ → Unit := fun _ => ()
  have start : state U f [] = fun S => S ⊆ U := by funext S; simp [state]
  have number (x : Unit) : hist U f x = U.card := by cases x; simp [hist,f]
  have bounded : capacity s d ≤ 2^d := by
    apply Finset.sup_le
    intro v m
    cases d with
    | zero =>
      rw [front] at m
      obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_filter.mp m).1
      simp only [decode,pow_zero]; split_ifs <;> omega
    | succ d =>
      rw [front] at m
      obtain ⟨⟨b,c⟩,_,rfl⟩ := mem_image.mp m
      exact min_le_left _ _
  by_cases size : U.card ≤ 2^d
  · rw [← start,profiles _ _ _ _ _ _ size]
    unfold below capacity
    simp only [number]
    constructor
    · rintro ⟨v,m,u⟩
      exact (u ()).trans (le_sup (f:=fun h => h ()) m)
    intro cap
    by_cases z : U.card = 0
    · have ex (n : ℕ) {β : Type} [Fintype β] [DecidableEq β] (R : Rules β) :
          (front (2^d) s n R).Nonempty := by
        induction n generalizing β with
        | zero =>
          rw [front]
          refine ⟨fun _ => 0,mem_filter.mpr ⟨mem_image.mpr ⟨fun _ => 0,mem_univ _,?_⟩,?_⟩⟩
          · ext; simp [decode]
          exact fun _ => Or.inr (by simp)
        | succ n ih =>
          rw [front]
          exact ((ih R).product (ih (more R))).image _
      obtain ⟨v,m⟩ := ex d ([] : Rules Unit)
      exact ⟨v,m,fun x => by omega⟩
    have lt : U.card-1 < (front (2^d) s d ([] : Rules Unit)).sup (fun h => h ()) := by omega
    obtain ⟨v,m,u⟩ := Finset.lt_sup_iff.mp lt
    exact ⟨v,m,fun x => by cases x; change U.card ≤ v (); omega⟩
  constructor
  · intro w
    exact False.elim (size (singles w pos U (fun i m => singleton_subset_iff.mpr m)
      (fun i m j n => insert_subset_iff.mpr ⟨m,singleton_subset_iff.mpr n⟩)))
  exact fun h => False.elim (size (h.trans bounded))
#print axioms exact
