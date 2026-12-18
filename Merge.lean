import Numbers
open Finset
namespace Hunt
noncomputable section
def addTwin (x y : ℕ) (s : World) := if x ∈ s then insert y s else s
def twin (q : Pool) (x y : ℕ) : Pool := fun i => q i || (decide (i = x) && q y)
lemma twin_hit (q : Pool) (x y : ℕ) (s : World) :
    hit (twin q x y) s = hit q (addTwin x y s) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hits,twin,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,addTwin]
  split <;> aesop

lemma contract {p r : State} {d x y : ℕ} (w : Can d p) (hx : x ≠ 0)
    (m : ∀ s, 0 < r s → y ∉ s ∧ r s ≤ p (addTwin x y s)) : Can d r := by
  induction w generalizing r with
  | stop i ok =>
    apply Can.stop (if i = y then x else i)
    intro s h
    obtain ⟨n,v⟩ := m s h
    have e := ok _ (h.trans_le v)
    unfold addTwin at e
    split at e <;> simp_all [mem_insert] <;> split <;> aesop
  | ask q h _ _ ih jh =>
    apply Can.ask (twin q x y) (by simp [twin,h,Ne.symm hx])
    apply ih
    swap
    apply jh
    all_goals
      intro s hs
      simp only [child,twin_hit,nextL] at hs ⊢
      obtain ⟨n,b⟩ := m s (by split at hs <;> omega)
      exact ⟨n,by split <;> omega⟩

def touches (s A : World) := ∃ i ∈ s, i ∈ A
-- Real labels are positive. A are fresh and C optional. There is
-- no restriction on additional worlds or their remaining budgets.
structure Rich (p : State) (A C : World) (z : ℕ) : Prop where
  sep : Disjoint A C
  real : 0 ∉ A ∪ C
  empty : p {0} = z
  spent : ∀ i ∈ C, 1 ≤ p {i}
  fresh : ∀ s, s ⊆ A ∪ C → touches s A → p s = 2

structure Mixed (p : State) (I X K : World) (z : ℕ) : Prop where
  sep : Disjoint I (X ∪ K)
  apart : Disjoint X K
  real : 0 ∉ I ∪ (X ∪ K)
  empty : p {0} = z
  spent : ∀ i ∈ X ∪ K, 1 ≤ p {i}
  fresh : ∀ s, s ⊆ I ∪ (X ∪ K) →
    touches s I ∨ (touches s X ∧ touches s K) → p s = 2

def merged (p : State) (x y : ℕ) : State := fun s =>
  if y ∈ s then 0 else p (addTwin x y s)
lemma mergeStep {p : State} {I X K : World} {z x y : ℕ} (h : Mixed p I X K z)
    (hx : x ∈ X) (hy : y ∈ K) :
    Mixed (merged p x y) (insert x I) (X.erase x) (K.erase y) z := by
  have xy : x ∉ K := disjoint_left.mp h.apart hx
  have yx : y ∉ X := disjoint_right.mp h.apart hy
  have nex : x ≠ 0 := fun e => h.real (e ▸ mem_union_right _ (mem_union_left _ hx))
  have ney : y ≠ 0 := fun e => h.real (e ▸ mem_union_right _ (mem_union_right _ hy))
  have sub : insert x I ∪ (X.erase x ∪ K.erase y) ⊆ I ∪ (X ∪ K) := by
    intro i hi
    simp only [mem_union,mem_insert,mem_erase] at hi ⊢; aesop
  have ni : y ∉ I := disjoint_right.mp h.sep (mem_union_right _ hy)
  have ne : y ≠ x := fun e => yx (e.symm ▸ hx)
  constructor
  · rw [disjoint_left]
    intro i hi hu
    rcases mem_insert.mp hi with rfl|m
    · simp [xy] at hu
    exact disjoint_left.mp h.sep m ((union_subset_union (erase_subset _ _) (erase_subset _ _)) hu)
  · exact h.apart.mono (erase_subset _ _) (erase_subset _ _)
  · exact fun m => h.real (sub m)
  · simp [merged,addTwin,nex,ney,h.empty]
  · intro i hi
    have c := h.spent i (union_subset_union (erase_subset _ _) (erase_subset _ _) hi)
    simp only [mem_union,mem_erase] at hi
    have u : y ≠ i := by rintro rfl; aesop
    have v : x ≠ i := by rintro rfl; aesop
    simpa [merged,addTwin,u,v] using c
  intro s hs t
  have ys : y ∉ s := fun m => by have := hs m; simp [ni,ne,yx] at this
  simp only [merged,if_neg ys]
  apply h.fresh
  · unfold addTwin; split
    · exact insert_subset_iff.mpr ⟨mem_union_right _ (mem_union_right _ hy),hs.trans sub⟩
    exact hs.trans sub
  unfold addTwin
  split
  · rename_i m
    exact Or.inr ⟨⟨x,mem_insert_of_mem m,hx⟩,⟨y,mem_insert_self _ _,hy⟩⟩
  simp only [touches,mem_insert,mem_erase] at t ⊢
  aesop

theorem pairOff {d z : ℕ} {p : State} {I X K : World}
    (w : Can d p) (b : ∀ s, p s ≤ 2) (h : Mixed p I X K z) :
    ∃ (r : State) (A C : World), Can d r ∧ (∀ s, r s ≤ 2) ∧ Rich r A C z ∧
      A.card = I.card + min X.card K.card ∧
      C.card = X.card - min X.card K.card + (K.card - min X.card K.card) := by
  induction X using Finset.strongInductionOn generalizing p I K with
  | _ X ih =>
    by_cases m : X.Nonempty ∧ K.Nonempty
    · obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := m
      have nx : x ≠ 0 := by rintro rfl; exact h.real (mem_union_right _ (mem_union_left _ hx))
      have ni : x ∉ I := disjoint_right.mp h.sep (mem_union_left _ hx)
      have t : Can d (merged p x y) := by
        apply contract (y:=y) w nx
        intro s e; unfold merged at *; split at e <;> simp_all
      have bound : ∀ s, merged p x y s ≤ 2 := by
        intro s; unfold merged; split; decide; exact b _
      obtain ⟨r,A,C,u,v,f,ca,cc⟩ := ih _ (erase_ssubset hx) t bound (mergeStep h hx hy)
      rw [card_insert_of_not_mem ni,card_erase_of_mem hx,card_erase_of_mem hy] at ca
      rw [card_erase_of_mem hx,card_erase_of_mem hy] at cc
      have a1 := card_pos.mpr (show X.Nonempty from ⟨x,hx⟩)
      have a2 := card_pos.mpr (show K.Nonempty from ⟨y,hy⟩)
      exact ⟨r,A,C,u,v,f,by omega,by omega⟩
    have small : min X.card K.card = 0 := by
      simp only [← card_pos] at m; omega
    refine ⟨p,I,X ∪ K,w,b,⟨h.sep,h.real,h.empty,h.spent,fun s hs e => h.fresh s hs (.inl e)⟩,
      by omega,?_⟩
    rw [card_union_eq_card_add_card.mpr h.apart]; omega
