import Merge
open Finset
namespace Hunt
noncomputable section
lemma volume {d z : ℕ} {p : State} {A C : World} (w : Can d p) (b : ∀ s, p s ≤ 2)
    (sep : Disjoint A C) (real : 0 ∉ A ∪ C) (e : p {0} = z)
    (f : ∀ i ∈ A, p {i} = 2) (h : ∀ i ∈ C, 1 ≤ p {i}) :
    vol d A.card C.card z ≤ 2^d := by
  have v := wtLe w b (insert 0 (A ∪ C))
  unfold wt at v
  rw [sum_insert real,sum_union sep,e] at v
  have av : (∑ i ∈ A, cost d (p {i})) = (d+1)*A.card := by
    rw [sum_congr rfl (g:= fun _ => d+1) (fun i hi => by simp [f i hi,cost])]
    simp [Nat.mul_comm]
  have cv : (∑ _i ∈ C, 1) ≤ ∑ i ∈ C, cost d (p {i}) := by
    apply sum_le_sum
    intro i hi
    specialize h i hi
    unfold cost; split_ifs <;> omega
  simp at cv; unfold vol; omega

lemma Rich.singletons {p : State} {A C : World} {z} (h : Rich p A C z) :
    ∀ i ∈ A, p {i} = 2 :=
  fun i m => h.fresh _ (singleton_subset_iff.mpr (mem_union_left _ m)) ⟨i,by simp,m⟩

lemma Rich.weight {d z} {p : State} {A C : World} (h : Rich p A C z)
    (w : Can d p) (b : ∀ s, p s ≤ 2) : vol d A.card C.card z ≤ 2^d :=
  volume w b h.sep h.real h.empty h.singletons h.spent

structure Parts (q : Pool) (A I X : World) : Prop where
  all : A = I ∪ X
  sep : Disjoint I X
  yes : ∀ i ∈ I, q i = true
  no : ∀ i ∈ X, q i = false
lemma parts (q : Pool) (A : World) : ∃ I X, Parts q A I X := by
  refine ⟨A.filter fun i => q i,A.filter fun i => ¬ q i,?_,?_,?_,?_⟩
  · ext i; simp only [mem_union,mem_filter]; tauto
  · simp [disjoint_left]; tauto
  · simp
  · simp
lemma Parts.size {q A I X} (h : Parts q A I X) : A.card = I.card + X.card := by
  rw [h.all,card_union_eq_card_add_card.mpr h.sep]

lemma branches {p : State} {I X K L : World} {z : ℕ} {q : Pool} (leg : q 0 = false)
    (h : Rich p (I ∪ X) (K ∪ L) z)
    (ix : Disjoint I X) (kl : Disjoint K L)
    (xi : ∀ i ∈ I, q i = true) (xx : ∀ i ∈ X, q i = false)
    (xk : ∀ i ∈ K, q i = true) (xl : ∀ i ∈ L, q i = false) :
    Mixed (child p q true) I X K (yz z) ∧ Rich (child p q false) X L z ∧
    ∀ i ∈ I, 1 ≤ child p q false {i} := by
  have sep := h.sep
  simp only [disjoint_union_left,disjoint_union_right] at sep
  have real := h.real
  simp only [mem_union,not_or] at real
  have inX (i) (m : i ∈ X) := h.singletons i (mem_union_right _ m)
  have inI (i) (m : i ∈ I) := h.singletons i (mem_union_left _ m)
  constructor
  · constructor
    · exact disjoint_union_right.mpr ⟨ix,sep.1.1⟩
    · exact sep.1.2
    · simp only [mem_union]; tauto
    · simp [child,h.empty,leg,nextL,yz]
    · intro i m
      rcases mem_union.mp m with a|a
      · simp [child,inX i a,xx i a,nextL]
      simpa [child,xk i a,nextL] using h.spent i (mem_union_left _ a)
    intro s hs t
    have hitq : hit q s = true := by
      apply (hits _ _).mpr
      rcases t with ⟨i,m,a⟩|⟨_,i,m,a⟩
      · exact ⟨i,m,xi i a⟩
      exact ⟨i,m,xk i a⟩
    have u : s ⊆ (I ∪ X) ∪ (K ∪ L) := by
      intro i hi; have := hs hi; simp only [mem_union] at *; tauto
    have t' : touches s (I ∪ X) := by
      rcases t with ⟨i,m,a⟩|⟨⟨i,m,a⟩,_⟩
      · exact ⟨i,m,mem_union_left _ a⟩
      exact ⟨i,m,mem_union_right _ a⟩
    simp [child,h.fresh s u t',hitq,nextL]
  refine ⟨⟨sep.2.2,by simp only [mem_union]; tauto,by simp [child,leg,h.empty,nextL],?_,?_⟩,?_⟩
  · intro i a; simpa [child,xl i a,nextL] using h.spent i (mem_union_right _ a)
  · intro s hs t
    have u := hs.trans (union_subset_union (subset_union_right (s₁:=I)) (subset_union_right (s₁:=K)))
    have miss : hit q s = false := by
      rw [← Bool.not_eq_true,hits]
      rintro ⟨i,m,e⟩
      rcases mem_union.mp (hs m) with a|a
      · simp [xx i a] at e
      simp [xl i a] at e
    obtain ⟨i,m,a⟩ := t
    have v := h.fresh s u ⟨i,m,mem_union_right _ a⟩
    simp [child,miss,v,nextL]
  · intro i a; simp [child,inI i a,xi i a,nextL]

lemma demote {p : State} {X L : World} {z m} (h : Rich p X L z) (hm : m ≤ X.card) :
    ∃ A C, Rich p A C z ∧ A.card = X.card-m ∧ C.card = L.card+m := by
  obtain ⟨A,s,e⟩ := exists_subset_card_eq (Nat.sub_le X.card m)
  have ss : A ∪ (L ∪ (X \ A)) ⊆ X ∪ L := by
    intro i hi; simp only [mem_union,mem_sdiff] at hi ⊢; aesop
  refine ⟨A,L ∪ (X \ A),?_,e,?_⟩
  · constructor
    · rw [disjoint_union_right]
      exact ⟨h.sep.mono_left s,by simp [disjoint_left]; tauto⟩
    · exact fun n => h.real (ss n)
    · exact h.empty
    · intro i hi
      rcases mem_union.mp hi with l|x
      · exact h.spent i l
      rw [h.singletons i (mem_sdiff.mp x).1]; decide
    intro t u v
    obtain ⟨i,m',a⟩ := v
    exact h.fresh t (u.trans ss) ⟨i,m',s a⟩
  rw [card_union_eq_card_add_card.mpr (h.sep.symm.mono_right sdiff_subset)]
  have := card_sdiff_add_card_eq_card s
  omega

theorem necessary {d z} {p : State} {A C : World} (w : Can d p) (b : ∀ s, p s ≤ 2)
    (h : Rich p A C z) : FitsN d A.card C.card z := by
  have root := h.weight w b
  induction d generalizing p A C z with
  | zero => exact root
  | succ d ih =>
    cases w with
    | ask q leg y n =>
      obtain ⟨I,X,r⟩ := parts q A
      obtain ⟨K,L,t⟩ := parts q C
      have si := r.size
      have sk := t.size
      rw [r.all,t.all] at h
      obtain ⟨mix,nh,extra⟩ := branches leg h r.sep t.sep r.yes r.no t.yes t.no
      have bn := bounded b q false
      obtain ⟨u,V,D,wu,bu,hu,e,g⟩ := pairOff y (bounded b q true) mix
      have hy := ih wu bu hu (hu.weight wu bu)
      rw [e,g] at hy
      obtain ⟨M,R,hr,f,l⟩ := demote nh (min_le_left X.card K.card)
      have hn := ih n bn hr (hr.weight n bn)
      rw [f,l] at hn
      have real := h.real
      simp only [mem_union] at real
      have vv : vol d X.card (L ∪ I).card z ≤ 2^d := by
        apply volume n bn (A:=X) (disjoint_union_right.mpr ⟨nh.sep,r.sep.symm⟩)
          (by simp only [mem_union]; tauto) nh.empty nh.singletons
        intro i hi
        exact (mem_union.mp hi).elim (nh.spent i) (extra i)
      have il : Disjoint I L := h.sep.mono subset_union_left subset_union_right
      rw [card_union_eq_card_add_card.mpr il.symm] at vv
      apply normalize (i:=I.card) (k:=K.card) (by omega) (by omega) root
      all_goals rw [show A.card-I.card = X.card by omega]
      · rw [show C.card-K.card = L.card by omega]; unfold vol at *; omega
      · exact hy
      rw [show C.card-K.card = L.card by omega]; exact hn
