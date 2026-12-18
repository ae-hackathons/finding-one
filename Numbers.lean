import Game
namespace Hunt
-- z is the status of the empty case. a fresh real items, c optional ones.
def vol (d a c z : ℕ) := (d+1)*a + c + cost d z
def yz (z : ℕ) := z-1

-- Move i fresh items and k optional items into the query.
-- Only allow k positive when all fresh items are included.
def FitsN : ℕ → ℕ → ℕ → ℕ → Prop
  | 0,a,c,z => vol 0 a c z ≤ 1
  | d+1,a,c,z => vol (d+1) a c z ≤ 2^(d+1) ∧
    ∃ i ≤ a, ∃ k ≤ c, (i = a ∨ k = 0) ∧
      vol d (a-i) (c-k) z + i ≤ 2^d ∧
      FitsN d i (a-i+k) (yz z) ∧ FitsN d (a-i) (c-k) z
lemma weightN {d a c z} (h : FitsN d a c z) : vol d a c z ≤ 2^d := by
  cases d with
  | zero => exact h
  | succ => rw [FitsN] at h; exact h.1

-- After merging m pairs on the yes branch, move m fresh labels to
-- the optional class on the no branch.
lemma normalize {a c i k d z : ℕ} (hi : i ≤ a) (hk : k ≤ c)
    (root : vol (d+1) a c z ≤ 2^(d+1))
    (no : vol d (a-i) (c-k) z + i ≤ 2^d)
    (Y : FitsN d (i+min (a-i) k) (a-i-min (a-i) k + (k-min (a-i) k)) (yz z))
    (N : FitsN d (a-i-min (a-i) k) (c-k+min (a-i) k) z) :
    FitsN (d+1) a c z := by
  let m := min (a-i) k
  rw [FitsN]
  refine ⟨root,i+m,by unfold m; omega,k-m,by unfold m; omega,by unfold m; omega,?_,?_,?_⟩
  · unfold vol at *
    rw [show a-i = a-(i+m)+m by unfold m; omega,Nat.mul_add,Nat.add_mul d 1 m,one_mul] at no
    by_cases h : d = 0
    · subst d; simp at root no ⊢; unfold m; omega
    have := Nat.mul_le_mul_right m (show 1 ≤ d by omega)
    rw [one_mul] at this
    unfold m at *; omega
  · rwa [show a-(i+m)+(k-m) = a-i-min (a-i) k + (k-min (a-i) k) by unfold m; omega]
  · rwa [show a-(i+m) = a-i-min (a-i) k by unfold m; omega,
         show c-(k-m) = c-k+min (a-i) k by unfold m; omega]

lemma allocate {a c b i k d z : ℕ} (hi : i ≤ a) (hk : k ≤ c) (hz : z ≤ 2)
    (root : vol (d+1) a c z + b ≤ 2^(d+1))
    (yes : vol d i (a-i+k) (yz z) ≤ 2^d)
    (no : vol d (a-i) (c-k) z + i ≤ 2^d) :
    ∃ j ≤ b, vol d i (a-i+k) (yz z) + j ≤ 2^d ∧
      vol d (a-i) (c-k) z + (i+(b-j)) ≤ 2^d := by
  have e : cost d (yz z) + cost d z = cost (d+1) z := by
    simpa [nextL,yz] using split d z false hz
  unfold vol at *
  rw [pow_succ,show (d+1+1)*a = (d+1)*a+a by rw [Nat.add_mul,one_mul],
    show (d+1)*a = (d+1)*i+(d+1)*(a-i) by rw [← Nat.mul_add,Nat.add_sub_of_le hi]] at root
  exact ⟨min b (2^d - ((d+1)*i+(a-i+k)+cost d (yz z))),by omega,by omega,by omega⟩
