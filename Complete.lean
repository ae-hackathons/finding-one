import Build
open Finset
namespace Hunt
def realItems (n : ℕ) := (range (n+1)).erase 0
lemma number (n : ℕ) : (realItems n).card = n := by
  unfold realItems; rw [card_erase_of_mem (by simp),card_range,Nat.add_sub_cancel]
lemma startRich (n : ℕ) : Rich (start n) (realItems n) ∅ 2 := by
  constructor
  · simp
  · simp [realItems]
  · simp [start]
  · simp
  intro s hs t
  obtain ⟨i,m,_⟩ := t
  rw [union_empty] at hs
  have u := hs.trans (erase_subset _ _)
  have ne : 0 ∉ s := fun a => not_mem_erase _ _ (hs a)
  simp [start,show s.Nonempty from ⟨i,m⟩,u,ne]

lemma startCover (n : ℕ) : Cover (start n) (realItems n) ∅ ∅ 2 := by
  have t (s : World) (ne : s ≠ {0}) (pos : 0 < start n s) : touches s (realItems n) := by
    unfold start at pos; split at pos
    · rename_i e
      obtain ⟨i,m⟩ := e.1
      exact ⟨i,m,mem_erase.mpr ⟨by rintro rfl; exact ne (e.2.2 m),e.2.1 m⟩⟩
    omega
  exact ⟨by simp,by simp,by simp,by simp [realItems],by simp [start],
    fun s ne pos => Or.inl (t s ne pos),fun s ne e => ⟨t s ne (by omega),touch_empty _⟩⟩

theorem characterization (n d : ℕ) : Can d (start n) ↔ FitsN d n 0 2 := by
  have b : ∀ s, start n s ≤ 2 := by intro s; unfold start; split <;> omega
  constructor
  · intro w; simpa [number] using necessary w b (startRich n)
  intro f
  apply sufficient (startCover n) b
  · simpa [number]
  simpa [number] using weightN f
#print axioms characterization
