import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
open Finset
namespace Hunt
noncomputable section
-- Label 0 stands for the empty world. All other labels are real items.
abbrev World := Finset ℕ
abbrev State := World → ℕ
abbrev Pool := ℕ → Bool
def hit (q : Pool) (s : World) : Bool := s.toList.any q
lemma hits (q : Pool) (s : World) : hit q s = true ↔ ∃ i ∈ s, q i = true := by
  simp [hit]
@[simp] lemma single (q : Pool) (x : ℕ) : hit q {x} = q x := by
  apply Bool.eq_iff_iff.mpr; simp [hits]
def cost (d b : ℕ) : ℕ := if b = 0 then 0 else if b = 1 then 1 else d+1
def nextL (b : ℕ) (h y : Bool) := if h = y then b else b-1
def child (p : State) (q : Pool) (y : Bool) : State := fun s => nextL (p s) (hit q s) y
-- 2 = no lie spent, 1 = spent, 0 = impossible.
def start (n : ℕ) : State := fun s =>
  if s.Nonempty ∧ s ⊆ range (n+1) ∧ (0 ∈ s → s = {0}) then 2 else 0
inductive Can : ℕ → State → Prop
| stop {p : State} (x : ℕ) (ok : ∀ s, 0 < p s → x ∈ s) : Can 0 p
| ask {p : State} {d : ℕ} (q : Pool) (legal : q 0 = false)
    (yes : Can d (child p q true)) (no : Can d (child p q false)) : Can (d+1) p

lemma split (d b : ℕ) (h : Bool) (hb : b ≤ 2) :
    cost d (nextL b h true) + cost d (nextL b h false) = cost (d+1) b := by
  cases h <;> simp [nextL,cost] <;> split_ifs <;> omega
def wt (U : World) (d : ℕ) (p : State) := ∑ i ∈ U, cost d (p {i})
lemma weightSplit (U : World) (d : ℕ) (p : State) (q : Pool) (h : ∀ s, p s ≤ 2) :
    wt U d (child p q true) + wt U d (child p q false) = wt U (d+1) p := by
  unfold wt
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => split _ _ _ (h _)
lemma bounded {p : State} (h : ∀ s, p s ≤ 2) (q : Pool) (y : Bool) :
    ∀ s, child p q y s ≤ 2 := by
  intro s; unfold child nextL; specialize h s; split <;> omega

-- We can allocate at most 2^d leaves to output labels. Each feasible
-- world needs enough leaves whose output is among its valid answers.
theorem capacity {d : ℕ} {p : State} (w : Can d p) (h : ∀ s, p s ≤ 2) (U : World) :
    ∃ f : ℕ → ℕ, (∑ x ∈ U, f x) ≤ 2^d ∧ ∀ s, cost d (p s) ≤ ∑ x ∈ s, f x := by
  induction w with
  | @stop p x ok =>
    refine ⟨fun i => if i = x then 1 else 0, ?_, ?_⟩
    · rw [← sum_filter]; simp [Finset.filter_eq']; split <;> simp
    intro s
    by_cases e : p s = 0
    · simp [cost,e]
    rw [← sum_filter]; simp [Finset.filter_eq',cost,e,ok s (by omega)]
  | @ask p d q _ _ _ ih jh =>
    obtain ⟨f,hf,hf'⟩ := ih (bounded h q true)
    obtain ⟨g,hg,hg'⟩ := jh (bounded h q false)
    refine ⟨fun i => f i + g i,?_,?_⟩
    · rw [sum_add_distrib,pow_succ]; omega
    intro s
    rw [sum_add_distrib, ← split d (p s) (hit q s) (h s)]
    exact Nat.add_le_add (hf' s) (hg' s)

lemma wtLe {d : ℕ} {p : State} (w : Can d p) (h : ∀ s, p s ≤ 2) (U : World) :
    wt U d p ≤ 2^d := by
  obtain ⟨f,hf,hf'⟩ := capacity w h U
  exact le_trans (sum_le_sum fun i _ => by simpa using hf' {i}) hf

lemma children {d : ℕ} {p : State} (w : Can (d+1) p) (h : ∀ s, p s ≤ 2)
    (U : World) (full : wt U (d+1) p = 2^(d+1)) :
    ∃ q : Pool, q 0 = false ∧ Can d (child p q true) ∧
      wt U d (child p q true) = 2^d ∧ wt U d (child p q false) = 2^d := by
  cases w with
  | ask q legal y n =>
    have a := wtLe y (bounded h q true) U
    have b := wtLe n (bounded h q false) U
    have c := weightSplit U d p q h
    rw [pow_succ] at full
    exact ⟨q,legal,y,by omega,by omega⟩
lemma countYes (U : World) (q : Pool) (k : ℕ) :
    (∑ i ∈ U, if q i then k else 0) = k * (U.filter fun i => q i).card := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]

lemma oddDiv (k n : ℕ) (hk : 0 < k) : ¬ (2*k+1) ∣ 2^n := by
  induction n with
  | zero => intro h; have := Nat.le_of_dvd (by decide : 0 < 2^0) h; omega
  | succ n ih =>
    rintro ⟨m,hm⟩
    rw [pow_succ, Nat.add_mul,one_mul,mul_assoc] at hm
    have he : m = 2*(m/2) := by omega
    apply ih
    refine ⟨m/2,?_⟩
    rw [Nat.add_mul,one_mul,mul_assoc]
    have hh := congrArg (fun x => k*x) he
    dsimp at hh
    rw [← mul_assoc,Nat.mul_comm k 2,mul_assoc] at hh
    omega

lemma atStart (n x : ℕ) (hx : x ∈ range (n+1)) : start n {x} = 2 := by
  simp [start,hx]; aesop

theorem perfectImpossible (n d : ℕ) (hd : 3 ≤ d) (odd : d % 2 = 1)
    (perfect : (d+3)*(n+1) = 2^(d+2)) : ¬ Can (d+2) (start n) := by
  intro w
  let U := range (n+1)
  have h : ∀ s, start n s ≤ 2 := by intro s; unfold start; split <;> omega
  have full : wt U (d+2) (start n) = 2^(d+2) := by
    unfold wt
    trans ∑ _i ∈ U, (d+3)
    · exact sum_congr rfl fun i hi => by simp [atStart n i hi,cost]
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]; simpa [U] using perfect
  obtain ⟨a,ha,wa,fa,_⟩ := children w h U full
  obtain ⟨b,hb,wb,fb,_⟩ := children wa (bounded h a true) U fa
  let A := U.filter fun i => a i
  have first : (n+1) + (d+1)*A.card = 2^(d+1) := by
    rw [← fa]; unfold wt
    change (n+1) + (d+1)*(U.filter fun i => a i).card = _
    rw [← countYes, show n+1 = ∑ _i ∈ U, 1 by simp [U],← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    simp only [child,single,atStart n i hi]
    cases a i <;> simp [nextL,cost,Nat.add_comm]
  rw [pow_succ,pow_succ] at perfect
  rw [pow_succ] at first
  have half : 2*A.card = n+1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < d+1 by omega)
    nlinarith
  have missing : ∃ x ∈ U, a x = true ∧ b x = false := by
    classical
    by_contra bad
    push_neg at bad
    have low : (d+1)*A.card ≤ 2^d := by
      rw [← fb]; unfold wt
      change (d+1)*(U.filter fun i => a i).card ≤ _
      rw [← countYes]
      apply sum_le_sum
      intro i hi
      by_cases e : a i = true
      · simp [child,atStart n i hi,e,bad i hi e,nextL,cost]
      simp [e]
    nlinarith
  have extra : ∃ y ∈ U, a y = false ∧ b y = true := by
    classical
    by_contra bad
    push_neg at bad
    let B := U.filter fun i => b i
    have eq : A.card + d*B.card = 2^d := by
      rw [← fb]; unfold wt
      change (U.filter fun i => a i).card + d*(U.filter fun i => b i).card = _
      rw [← one_mul (U.filter fun i => a i).card,← countYes,← countYes,← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      simp only [child,single,atStart n i hi]
      cases e : a i
      · simp [bad i hi e,nextL,cost]
      cases b i <;> simp [nextL,cost,Nat.add_comm]
    have hh : d * (2*B.card) = d*A.card + A.card := by nlinarith
    have dv : d ∣ 2^d := by
      rw [← eq]
      have dvA : d ∣ A.card := (Nat.dvd_add_right (dvd_mul_right d A.card)).mp (by rw [← hh]; exact dvd_mul_right _ _)
      exact Nat.dvd_add dvA (dvd_mul_right _ _)
    rw [show d = 2*(d/2)+1 by omega] at dv
    exact oddDiv _ _ (by omega) dv
  obtain ⟨x,hx,ax,bx⟩ := missing
  obtain ⟨y,hy,ay,byy⟩ := extra
  have xy : x ≠ y := by intro e; subst x; simp_all
  have zx : 0 ≠ x := by intro e; subst x; simp_all
  have zy : 0 ≠ y := by intro e; subst y; simp_all
  let p := child (child (start n) a true) b true
  obtain ⟨f,cap,need⟩ := capacity wb (bounded (bounded h a true) b true) U
  have lo : ∀ i ∈ U, cost d (p {i}) ≤ f i := fun i _ => by simpa using need {i}
  have exactCost := (sum_eq_sum_iff_of_le lo).mp (le_antisymm (sum_le_sum lo) (cap.trans_eq fb.symm))
  have pair : start n {x,y} = 2 := by
    simp [start,insert_subset_iff,show x ∈ range (n+1) from hx,show y ∈ range (n+1) from hy,zx,zy]
  have h1 : hit a {x,y} = true := (hits _ _).mpr ⟨x,by simp,ax⟩
  have h2 : hit b {x,y} = true := (hits _ _).mpr ⟨y,by simp,byy⟩
  have z := need {x,y}
  rw [sum_insert (by simp [xy]),sum_singleton,← exactCost x hx,← exactCost y hy] at z
  simp [p,child,pair,h1,h2,atStart n x hx,atStart n y hy,ax,ay,bx,byy,nextL,cost] at z
  omega

theorem sevenFail : ¬ Can 7 (start 15) :=
  perfectImpossible 15 5 (by decide) (by decide) (by decide)

#print axioms perfectImpossible
