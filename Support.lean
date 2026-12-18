import Front
open Finset Profiles
namespace Many
abbrev Code (α : Type) := Finset α → ℕ
def Leaf (U : W) (s t : ℕ) (p : Code ℕ) :=
  (∃ r < s, ∀ S ⊆ U, p S ≤ t → S.card = r) ∨
  ∃ A : W, A.card = s ∧ ∀ S ⊆ U, p S ≤ t → A ⊆ S

variable {α : Type} [Fintype α] [DecidableEq α]
def support (h : α → ℕ) := univ.filter fun x => 0 < h x
def cert (s t : ℕ) (p : Code α) (h : α → ℕ) :=
  (∃ r ∈ range s, ∀ V ∈ (support h).powerset, p V ≤ t →
    V.card = r ∧ ∀ x ∈ V, h x = 1) ∨
  ∃ B ∈ (support h).powerset, B.card = s ∧ (∀ x ∈ B, h x = 1) ∧
    ∀ V ∈ (support h).powerset, p V ≤ t → B ⊆ V

instance (s t : ℕ) (p : Code α) (h : α → ℕ) : Decidable (cert s t p h) := by
  unfold cert; infer_instance

lemma supp (U : W) (f : ℕ → α) : support (hist U f) = U.image f := by
  ext x; simp [support,hist_pos]
lemma realize (U : W) (f : ℕ → α) (V : Finset α) (m : V ⊆ U.image f) :
    ∃ S ⊆ U, S.image f = V := by
  refine ⟨U.filter fun i => f i ∈ V,filter_subset _ _,?_⟩
  ext x
  constructor
  · intro a
    obtain ⟨i,b,rfl⟩ := mem_image.mp a
    exact (mem_filter.mp b).2
  intro a
  obtain ⟨i,b,rfl⟩ := mem_image.mp (m a)
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨b,a⟩,rfl⟩

lemma unique {U : W} {f : ℕ → α} {i j : ℕ} (a : i ∈ U) (b : j ∈ U)
    (e : f j = f i) (h : hist U f (f i) = 1) : i = j :=
  card_le_one.mp h.le i (mem_filter.mpr ⟨a,rfl⟩) j (mem_filter.mpr ⟨b,e⟩)

lemma one {U : W} {f : ℕ → α} {i : ℕ} (m : i ∈ U)
    (h : ∀ j ∈ U, f j = f i → j = i) : hist U f (f i) = 1 := by
  apply card_eq_one.mpr
  refine ⟨i,?_⟩
  ext j
  simp only [mem_filter,mem_singleton]
  exact ⟨fun a => h _ a.1 a.2,by rintro rfl; exact ⟨m,rfl⟩⟩

lemma full_card {U S : W} {f : ℕ → α} (m : S ⊆ U)
    (h : ∀ x ∈ S.image f, hist U f x = 1) : (S.image f).card = S.card := by
  apply card_image_of_injOn
  intro i a j b e
  exact unique (m a) (m b) e.symm (h _ (mem_image_of_mem _ a))

lemma cert_ok (U : W) (f : ℕ → α) (s t : ℕ) (pos : 0 < s) (p : Code α) :
    Leaf U s t (fun S => p (S.image f)) ↔ cert s t p (hist U f) := by
  classical
  unfold Leaf cert
  simp only [supp,mem_range,mem_powerset]
  constructor
  · rintro (⟨r,lt,h⟩|⟨A,e,h⟩)
    · left; refine ⟨r,lt,?_⟩
      intro V sub ok
      have all := realize U f V sub
      obtain ⟨S,m,rfl⟩ := all
      have a : ∀ x ∈ S.image f, hist U f x = 1 := by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        apply one (m hi)
        intro j hj eq
        have lo := h S m ok
        have up := h (insert j S) (insert_subset_iff.mpr ⟨hj,m⟩)
          (by rw [image_insert,eq,insert_eq_of_mem (mem_image_of_mem f hi)]; exact ok)
        have jS : j ∈ S := by
          by_contra n; rw [card_insert_of_not_mem n] at up; omega
        by_contra ne
        have same : (S.erase i).image f = S.image f := by
          apply Subset.antisymm (image_subset_image (erase_subset _ _))
          intro y hy
          obtain ⟨k,mk,rfl⟩ := mem_image.mp hy
          by_cases z : k = i
          · subst k; exact mem_image.mpr ⟨j,mem_erase.mpr ⟨ne,jS⟩,eq⟩
          exact mem_image_of_mem _ (mem_erase.mpr ⟨z,mk⟩)
        have v := h _ ((erase_subset i S).trans m) (by rwa [same])
        rw [card_erase_of_mem hi] at v
        have := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
        omega
      exact ⟨(full_card m a).trans (h S m ok),a⟩
    by_cases live : ∃ V ⊆ U.image f, p V ≤ t
    · obtain ⟨V,m,ok⟩ := live
      obtain ⟨S,u,rfl⟩ := realize _ _ _ m
      have sub := (h S u ok).trans u
      have a : ∀ x ∈ A.image f, hist U f x = 1 := by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        apply one (sub hi)
        intro j hj eq
        by_contra ne
        have same : (insert j (S.erase i)).image f = S.image f := by
          rw [image_insert,eq,← image_insert,insert_erase (h S u ok hi)]
        have v := h (insert j (S.erase i)) (insert_subset_iff.mpr ⟨hj,(erase_subset _ _).trans u⟩)
          (by rwa [same]) hi
        simp [Ne.symm ne] at v
      refine Or.inr ⟨_,image_subset_image sub,(full_card sub a).trans e,a,?_⟩
      intro V m ok
      obtain ⟨T,v,rfl⟩ := realize _ _ _ m
      exact image_subset_image (h T v ok)
    exact Or.inl ⟨0,pos,fun V m ok => False.elim (live ⟨V,m,ok⟩)⟩
  rintro (⟨r,lt,h⟩|⟨B,m,e,a,h⟩)
  · left; refine ⟨r,lt,?_⟩
    intro S sub ok
    obtain ⟨b,c⟩ := h _ (image_subset_image sub) ok
    exact (full_card sub c).symm.trans b
  obtain ⟨A,u,rfl⟩ := realize _ _ _ m
  refine Or.inr ⟨A,(full_card u a).symm.trans e,?_⟩
  intro S sub ok i hi
  have fA := mem_image_of_mem f hi
  obtain ⟨j,hj,eq⟩ := mem_image.mp (h _ (image_subset_image sub) ok fA)
  rwa [unique (u hi) (sub hj) eq (a _ fA)]
lemma cert_down {s t : ℕ} {p : Code α} {a b : α → ℕ} (pos : 0 < s)
    (le : ∀ x, a x ≤ b x) (h : cert s t p b) : cert s t p a := by
  classical
  have sub : support a ⊆ support b := by
    intro x m
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp m).2 (le x)⟩
  have change (x) (m : x ∈ support a) (u : b x = 1) : a x = 1 := by
    have v := (mem_filter.mp m).2; specialize le x; omega
  unfold cert at *
  simp only [mem_powerset] at *
  rcases h with ⟨r,m,c⟩|⟨B,_,e,k,c⟩
  · refine Or.inl ⟨r,m,?_⟩
    intro V v ok
    obtain ⟨z,u⟩ := c V (v.trans sub) ok
    exact ⟨z,fun x n => change x (v n) (u x n)⟩
  by_cases m : B ⊆ support a
  · exact Or.inr ⟨B,m,e,fun x n => change x (m n) (k x n),fun V v => c V (v.trans sub)⟩
  exact Or.inl ⟨0,mem_range.mpr pos,fun V v ok => False.elim (m ((c V (v.trans sub) ok).trans v))⟩

lemma cert_expand {M s t : ℕ} {p : Code α} {a : α → ℕ}
    (le : ∀ x, a x ≤ M) (h : cert s t p a) : cert s t p (expand M a) := by
  have same : support (expand M a) = support a := by
    ext x; simp only [support,mem_filter,expand]; specialize le x; split <;> simp <;> omega
  unfold cert; rw [same]
  rcases h with ⟨r,m,c⟩|⟨B,u,e,k,c⟩
  · refine Or.inl ⟨r,m,?_⟩
    intro V v ok
    obtain ⟨z,k⟩ := c V v ok
    exact ⟨z,fun x n => by simp [expand,k x n]⟩
  exact Or.inr ⟨B,u,e,fun x n => by simp [expand,k x n],c⟩
