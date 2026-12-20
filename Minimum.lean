import Mathlib.Data.Finset.Max
import General
open Finset Profiles
namespace Many

lemma repeatOne (fixed : Bool) (U : W) (s t d i m : ℕ) (L : List (Code ℕ))
    (cont : ∀ R : List (Code ℕ), (∀ p ∈ R, ∃ q ∈ L, (∀ S, q S ≤ p S) ∧
      ∀ S T : W, i ∈ S → i ∉ T → m + q S + q T ≤ p S + p T) → Play fixed U s t d R) :
    Play fixed U s t (d+m) L := by
  induction m generalizing L with
  | zero =>
    exact cont L fun p hp => ⟨p,hp,fun _ => le_rfl,fun _ _ _ _ => by omega⟩
  | succ m ih =>
    rw [← Nat.add_assoc,Play]
    refine ⟨{i},?_,?_⟩
    all_goals
      apply ih
      intro R hr
      apply cont
      intro p hp
      obtain ⟨q,mq,le,h⟩ := hr p hp
      obtain ⟨u,mu,a⟩ := List.mem_flatMap.mp mq
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp a
      refine ⟨u,mu,fun S => (Nat.le_add_right _ _).trans (le S),?_⟩
      intro S T f g
      have l := le S
      have r := le T
      specialize h S T f g
      -- The last m repeats alone guarantee m, and we must include
      -- the first disagreement as well.
      cases y <;> simp [Finset.Nonempty,f,g] at l r h <;> omega

theorem repeatAll (fixed : Bool) (U V : W) (s t : ℕ) (pos : 0 < s) (L : List (Code ℕ))
    (sep : ∀ p ∈ L, ∀ S ⊆ U, ∀ T ⊆ U, p S ≤ t → p T ≤ t → ∀ i ∉ V, i ∈ S → i ∈ T) :
    Play fixed U s t (V.card*(2*t+1)) L := by
  classical
  induction V using Finset.induction_on generalizing L with
  | empty =>
    rw [card_empty,Nat.zero_mul,Play]
    intro p m
    by_cases live : ∃ S ⊆ U, p S ≤ t
    · obtain ⟨S,a,b⟩ := live
      have eq (T) (c : T ⊆ U) (e : p T ≤ t) : S = T :=
        Subset.antisymm (fun i => sep p m S a T c b e i (by simp))
          (fun i => sep p m T c S a e b i (by simp))
      by_cases big : s ≤ S.card
      · obtain ⟨A,u,v⟩ := exists_subset_card_eq big
        exact Or.inr ⟨A,v,fun T c e => (eq T c e) ▸ u⟩
      exact Or.inl ⟨S.card,by omega,fun T c e => congrArg Finset.card (eq T c e).symm⟩
    exact Or.inl ⟨0,pos,fun T c e => False.elim (live ⟨T,c,e⟩)⟩
  | @insert i V n ih =>
    rw [card_insert_of_not_mem n,Nat.succ_mul]
    apply repeatOne fixed U s t _ i
    intro R hr
    apply ih
    intro p m S a T c b e j nj h
    obtain ⟨q,u,v,w⟩ := hr p m
    by_cases z : i = j
    · subst j; by_contra bad; specialize w S T h bad; omega
    exact sep q u S a T c ((v S).trans b) ((v T).trans e) j (by simp [nj,Ne.symm z]) h

def budgets (fixed : Bool) (U : W) (s t : ℕ) :=
  (range (U.card*(2*t+1)+1)).filter fun d => U.card ≤ cap fixed U.card s t d
lemma member (fixed : Bool) (U : W) (s t : ℕ) (pos : 0 < s) (n : 0 < U.card) :
    U.card*(2*t+1) ∈ budgets fixed U s t := by
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.lt_succ_self _),(decideBudget fixed U _ _ _ pos n).mp ?_⟩
  exact repeatAll fixed U U s t pos _ fun _ _ _ m _ _ _ _ _ h x => False.elim (h (m x))
def minimum (fixed : Bool) (U : W) (s t : ℕ) (pos : 0 < s) (n : 0 < U.card) :=
  (budgets fixed U s t).min' ⟨_,member fixed U s t pos n⟩
theorem exactMinimum (fixed : Bool) (U : W) (s t : ℕ) (pos : 0 < s) (n : 0 < U.card) :
    Play fixed U s t (minimum fixed U s t pos n) [fun _ => 0] ∧
    ∀ d, Play fixed U s t d [fun _ => 0] → minimum fixed U s t pos n ≤ d := by
  constructor
  · have m : minimum fixed U s t pos n ∈ budgets fixed U s t := min'_mem _ _
    exact (decideBudget fixed U s t _ pos n).mpr (mem_filter.mp m).2
  intro d w
  by_cases h : d ≤ U.card*(2*t+1)
  · exact min'_le (budgets fixed U s t) d (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),
      (decideBudget fixed U s t d pos n).mp w⟩)
  exact le_trans (min'_le _ _ (member fixed U s t pos n)) (by omega)
#print axioms exactMinimum

-- Keep the pointwise feasibility test and the least-budget guarantee together.
theorem profileCriterion (fixed : Bool) (U : W) (s t : ℕ) (pos : 0 < s) (n : 0 < U.card) :
    (∀ d, Play fixed U s t d [fun _ => 0] ↔ U.card ≤ cap fixed U.card s t d) ∧
    minimum fixed U s t pos n ≤ U.card*(2*t+1) ∧
    Play fixed U s t (minimum fixed U s t pos n) [fun _ => 0] ∧
    ∀ d, Play fixed U s t d [fun _ => 0] → minimum fixed U s t pos n ≤ d :=
  ⟨fun d => decideBudget fixed U s t d pos n, min'_le _ _ (member fixed U s t pos n),
    exactMinimum fixed U s t pos n⟩
#print axioms profileCriterion
