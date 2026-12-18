import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
open Finset
namespace Excellent
open scoped Classical
variable {α I : Type}
-- U is the universe of items. Q indexes individual test occurrences.
-- pool i x means test i includes item x. Repetitions are allowed.
noncomputable def yes (Q : Finset I) (pool : I → α → Prop) (S : Finset α) :=
  Q.filter fun i => ∃ x ∈ S, pool i x
def near [DecidableEq I] (t : ℕ) (A Y : Finset I) : Prop :=
  (A \ Y).card + (Y \ A).card ≤ t
-- For each received YES set Y, a common correct response must exist.
def solves [DecidableEq I] (U : Finset α) (t : ℕ) (Q : Finset I) (pool : I → α → Prop) : Prop :=
  ∀ Y ⊆ Q, (∀ S ⊆ U, near t (yes Q pool S) Y → S = ∅) ∨
    ∃ x ∈ U, ∀ S ⊆ U, near t (yes Q pool S) Y → x ∈ S

variable {U S : Finset α} {t : ℕ} {Q : Finset I} {pool : I → α → Prop}
lemma mono {T : Finset α} (h : T ⊆ S) : yes Q pool T ⊆ yes Q pool S := by
  intro i hi
  obtain ⟨a,x,b,c⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨a,x,h b,c⟩

variable [DecidableEq I]
lemma many (good : solves U t Q pool) (sub : S ⊆ U) (ne : S.Nonempty) :
    2*t+1 ≤ (yes Q pool S).card := by
  let A := yes Q pool S
  by_contra! h
  obtain ⟨Y,hy,hc⟩ := exists_subset_card_eq (s := A) (min_le_right t A.card)
  have count := card_sdiff_add_card_inter A Y
  rw [inter_eq_right.mpr hy] at count
  have hs : near t A Y := by
    unfold near
    rw [sdiff_eq_empty_iff_subset.mpr hy,card_empty]
    change A.card < _ at h
    omega
  have he : near t (yes Q pool ∅) Y := by
    simp [near,yes,hc]
  rcases good Y (hy.trans (filter_subset _ _)) with no|⟨x,_,hx⟩
  · exact ne.ne_empty (no S sub hs)
  · exact not_mem_empty x (hx ∅ (empty_subset _) he)

theorem bound (good : solves U t Q pool) (S : Finset α) (sub : S ⊆ U) (ne : S.Nonempty) :
    S.card*(t+1)+t ≤ (yes Q pool S).card := by
  by_cases one : S.card = 1
  · rw [one,one_mul]; have := many good sub ne; omega
  have self : near t (yes Q pool S) (yes Q pool S) := by simp [near]
  rcases good (yes Q pool S) (filter_subset _ _) with no|⟨x,_,hx⟩
  · exact (ne.ne_empty (no S sub self)).elim
  have mem := hx S sub self
  have small := erase_subset x S
  have size := card_erase_of_mem mem
  have pos := card_pos.mpr ne
  have ih := bound good (S.erase x) (small.trans sub) (card_pos.mp (by omega))
  have incl : yes Q pool (S.erase x) ⊆ yes Q pool S := mono small
  have far : ¬near t (yes Q pool (S.erase x)) (yes Q pool S) :=
    fun hh => not_mem_erase x S (hx _ (small.trans sub) hh)
  unfold near at far
  rw [sdiff_eq_empty_iff_subset.mpr incl,card_empty] at far
  have eq := card_sdiff_add_card_inter (yes Q pool S) (yes Q pool (S.erase x))
  rw [inter_eq_right.mpr incl] at eq
  rw [show S.card = (S.erase x).card + 1 by omega, Nat.add_mul,one_mul]
  omega
termination_by S.card
decreasing_by omega

theorem lower (good : solves U t Q pool) (ne : U.Nonempty) :
    U.card*(t+1)+t ≤ Q.card :=
  (bound good U Subset.rfl ne).trans (card_le_card (filter_subset _ _))

abbrev Index (α : Type) := Option α × ℕ
noncomputable def block (x : α) (t : ℕ) : Finset (Index α) :=
  {some x} ×ˢ range (t+1)
noncomputable def extra (α : Type) (t : ℕ) : Finset (Index α) :=
  {none} ×ˢ range t
noncomputable def design (U : Finset α) (t : ℕ) : Finset (Index α) :=
  (U.image some ×ˢ range (t+1)) ∪ extra α t
def test (i : Index α) (x : α) : Prop := i.1 = none ∨ i.1 = some x

lemma size (U : Finset α) (t : ℕ) : (design U t).card = U.card*(t+1)+t := by
  unfold design extra
  rw [card_union_of_disjoint]
  · simp [card_product,card_image_of_injective _ (Option.some_injective α)]
  · simp [disjoint_left]; rintro a b x _ rfl _ y _ e; cases e
lemma support {x : α} (hx : x ∈ S) (hs : S ⊆ U) :
    block x t ∪ extra α t ⊆ yes (design U t) test S := by
  rintro ⟨o,i⟩ hi
  refine mem_filter.mpr ⟨?_,x,hx,?_⟩
  · simp [block,extra] at hi
    simp [design,extra]
    rcases hi with ⟨h,rfl⟩|h
    · exact Or.inl ⟨⟨x,hs hx,rfl⟩,h⟩
    · exact Or.inr h
  · simp [test]; simp [block,extra] at hi; tauto
lemma missed {x : α} (hx : x ∉ S) (Y : Finset (Index α)) :
    block x t ∩ Y ⊆ Y \ yes (design U t) test S := by
  rintro ⟨o,i⟩ h
  obtain ⟨hb,hy⟩ := mem_inter.mp h
  have ho : o = some x := (mem_singleton.mp (mem_product.mp hb).1)
  exact mem_sdiff.mpr ⟨hy,by simp [yes,test,ho,hx]⟩

theorem upper (U : Finset α) (t : ℕ) : solves U t (design U t) test := by
  intro Y _
  by_cases empty : Y.card ≤ t
  · left
    intro S sub close
    by_contra h
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h
    have big := card_le_card (support (t:=t) hx sub)
    rw [card_union_of_disjoint (by simp [block,extra,disjoint_left])] at big
    simp [block,extra,card_product] at big
    have eq := card_sdiff_add_card_inter (yes (design U t) test S) Y
    have le := card_le_card (inter_subset_right (s₁:=yes (design U t) test S) (s₂:=Y))
    unfold near at close
    have small : (yes (design U t) test S).card ≤ t+t :=
      eq ▸ (Nat.add_le_add ((Nat.le_add_right _ _).trans close) (le.trans empty))
    omega
  have nonempty : ∀ S ⊆ U, near t (yes (design U t) test S) Y → S.Nonempty := by
    intro S _ h
    apply nonempty_iff_ne_empty.mpr
    intro he
    subst S
    simp [near,yes] at h
    exact empty h
  by_cases hu : U.Nonempty
  · right
    obtain ⟨x,hx,top⟩ := exists_max_image U (fun z => (block z t ∩ Y).card) hu
    refine ⟨x,hx,?_⟩
    intro S sub close
    obtain ⟨z,hz⟩ := nonempty S sub close
    apply Classical.byContradiction; intro h
    have bad := card_le_card (missed (U:=U) (t:=t) h Y)
    have incl : block z t ⊆ yes (design U t) test S :=
      subset_union_left.trans (support hz sub)
    have loss := card_le_card (sdiff_subset_sdiff incl (Subset.refl Y))
    have eq := card_sdiff_add_card_inter (block z t) Y
    rw [show (block z t).card = t+1 by simp [block,card_product]] at eq
    have best := top z (sub hz)
    unfold near at close
    omega
  · left
    intro S sub close
    exact (hu ((nonempty S sub close).mono sub)).elim

theorem problem_one (ne : U.Nonempty) (t : ℕ) :
    (∃ (J : Type) (R : Finset J) (f : J → α → Prop),
        R.card = U.card*(t+1)+t ∧ @solves α J (Classical.typeDecidableEq J) U t R f) ∧
    (∀ (J : Type) [DecidableEq J] (R : Finset J) (f : J → α → Prop),
        solves U t R f → U.card*(t+1)+t ≤ R.card) := by
  constructor
  · refine ⟨Index α,design U t,test,size U t,?_⟩
    have e : Classical.typeDecidableEq (Index α) = (inferInstance : DecidableEq (Index α)) :=
      Subsingleton.elim _ _
    rw [e]
    exact upper U t
  · intro J _ R f good
    exact lower good ne
#print axioms problem_one
end Excellent
