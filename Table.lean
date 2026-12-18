import Complete
import Mathlib.Data.Finset.Lattice.Fold
namespace Hunt
open Finset
-- Value = one plus the largest number of optional items, or zero
-- when even zero optional items cannot be accommodated.
def roomN (d a z : ℕ) := 2^d+1 - ((d+1)*a + cost d z)
lemma roomN_ok (d a c z : ℕ) : c < roomN d a z ↔ vol d a c z ≤ 2^d := by
  unfold roomN vol; omega

def entry (d a z : ℕ) (prev : ℕ → ℕ → ℕ) (i : ℕ) : ℕ :=
  let y := prev (yz z) i
  let n := min (prev z (a-i)) (roomN d (a-i) z - i)
  if a-i < y ∧ 0 < n then n + (if i = a then y-1 else 0) else 0

lemma entry_ok (d a c z : ℕ) (prev : ℕ → ℕ → ℕ) (i : ℕ) :
    c < entry d a z prev i ↔
    ∃ k ≤ c, (i = a ∨ k = 0) ∧ vol d (a-i) (c-k) z + i ≤ 2^d ∧
    a-i+k < prev (yz z) i ∧ c-k < prev z (a-i) := by
  have v (k : ℕ) : vol d (a-i) (c-k) z + i ≤ 2^d ↔ c-k+i < roomN d (a-i) z := by
    rw [roomN_ok]; unfold vol; omega
  simp only [v,entry]
  constructor
  · intro h
    refine ⟨if i = a then min c (prev (yz z) i - 1) else 0,?_⟩
    split_ifs at * <;> omega
  rintro ⟨k,h⟩
  split_ifs <;> omega

def line : ℕ → ℕ → ℕ → ℕ
  | 0,z,a => roomN 0 a z
  | d+1,z,a => min (roomN (d+1) a z)
      ((range (a+1)).sup (entry d a z (line d)))

theorem line_ok (d a c z : ℕ) : c < line d z a ↔ FitsN d a c z := by
  induction d generalizing a c z with
  | zero => exact roomN_ok 0 a c z
  | succ d ih =>
    rw [line,lt_min_iff,roomN_ok,Finset.lt_sup_iff,FitsN]
    simp only [mem_range,Nat.lt_succ_iff,entry_ok,ih]

theorem all_sizes (n d : ℕ) : Can d (start n) ↔ 0 < line d 2 n :=
  (characterization n d).trans (line_ok d n 0 2).symm
#print axioms all_sizes

-- Evaluate a whole row once to avoid recomputing earlier entries.
structure Row where
  data : Array (Array ℕ)
def get (r : Row) (z i : ℕ) := (r.data[z]?.getD #[])[i]?.getD 0
instance : CoeFun Row (fun _ => ℕ → ℕ → ℕ) := ⟨get⟩

def tabulate (N : ℕ) (f : ℕ → ℕ → ℕ) : Row :=
  let rows := Array.ofFn fun z : Fin 3 => Array.ofFn fun i : Fin (N+1) => f z i
  ⟨rows⟩

lemma lookup (N : ℕ) (f : ℕ → ℕ → ℕ) (z i : ℕ) (hz : z ≤ 2) (hi : i ≤ N) :
    tabulate N f z i = f z i := by
  simp [get,tabulate,show z < 3 by omega,show i < N+1 by omega,Array.getElem?_eq_getElem]

def table (N : ℕ) : ℕ → Row
  | 0 => tabulate N fun z a => roomN 0 a z
  | d+1 =>
    let prev := table N d
    tabulate N fun z a => min (roomN (d+1) a z)
      ((range (a+1)).sup (entry d a z prev))

lemma table_ok (N d z a : ℕ) (hz : z ≤ 2) (ha : a ≤ N) : table N d z a = line d z a := by
  induction d generalizing a z with
  | zero => rw [table,lookup _ _ _ _ hz ha,line]
  | succ d ih =>
    rw [table,lookup _ _ _ _ hz ha,line]
    congr 1
    apply Finset.sup_congr rfl
    intro i hi
    have := mem_range.mp hi
    unfold entry
    rw [ih (yz z) i (by unfold yz; omega) (by omega),ih z (a-i) hz (by omega)]

theorem calculator (n d : ℕ) : Can d (start n) ↔ 0 < table n d 2 n := by
  rw [table_ok n d 2 n le_rfl le_rfl,all_sizes]
#print axioms calculator
