import Excellent
open Finset Excellent
namespace DecoderAudit
open scoped Classical
variable {α I : Type} [DecidableEq I]
-- Toggle exactly the indices in the lie mask.
def flip (a b : Finset I) := (a \ b) ∪ (b \ a)
lemma involution (a b : Finset I) : flip a (flip a b) = b := by
  ext i
  simp only [flip,mem_union,mem_sdiff]
  tauto
lemma count (a b : Finset I) : (flip a b).card = (a \ b).card + (b \ a).card := by
  apply card_union_of_disjoint
  simp only [disjoint_left,mem_sdiff]
  tauto
lemma inside {a b q : Finset I} (ha : a ⊆ q) (hb : b ⊆ q) : flip a b ⊆ q :=
  union_subset (sdiff_subset.trans ha) (sdiff_subset.trans hb)
def right (s : Finset α) : Option α → Prop
  | none => s = ∅
  | some x => x ∈ s
-- A single decoder is chosen before the hidden set and adversary.
def game (U : Finset α) (t : ℕ) (Q : Finset I) (pool : I → α → Prop) :=
  ∃ decode : Finset I → Option α, ∀ S ⊆ U, ∀ L ⊆ Q, L.card ≤ t →
    right S (decode (flip (yes Q pool S) L))

theorem equivalence (U : Finset α) (t : ℕ) (Q : Finset I) (pool : I → α → Prop) :
    game U t Q pool ↔ solves U t Q pool := by
  constructor
  · rintro ⟨d,hd⟩ Y hy
    have ok : ∀ S ⊆ U, near t (yes Q pool S) Y → right S (d Y) := by
      intro S hs h
      have sub : yes Q pool S ⊆ Q := filter_subset _ _
      have r := hd S hs _ (inside sub hy) (by rw [count]; exact h)
      rwa [involution] at r
    cases e : d Y with
    | none => left; simpa [e,right] using ok
    | some x =>
      by_cases hx : x ∈ U
      · right; exact ⟨x,hx,by simpa [e,right] using ok⟩
      · left; intro S hs h
        have r := ok S hs h
        rw [e] at r
        exact (hx (hs r)).elim
  · intro h
    have pick : ∀ Y : Finset I, ∃ z : Option α, Y ⊆ Q →
        ∀ S ⊆ U, near t (yes Q pool S) Y → right S z := by
      intro Y
      by_cases hy : Y ⊆ Q
      · rcases h Y hy with hn|⟨x,_,hx⟩
        · exact ⟨none,fun _ => hn⟩
        · exact ⟨some x,fun _ => hx⟩
      · exact ⟨none, fun he => (hy he).elim⟩
    choose d hd using pick
    refine ⟨d,?_⟩
    intro S hs L hl hc
    have sub : yes Q pool S ⊆ Q := filter_subset _ _
    apply hd _ (inside sub hl) S hs
    unfold near
    rwa [← count,involution]

theorem audited (U : Finset α) (h : U.Nonempty) (t : ℕ) :
    (game U t (design U t) test ∧ (design U t).card = U.card*(t+1)+t) ∧
    ∀ (J : Type) [DecidableEq J] (Q : Finset J) (pool : J → α → Prop),
      game U t Q pool → U.card*(t+1)+t ≤ Q.card := by
  refine ⟨⟨(equivalence ..).mpr (upper U t), size U t⟩,?_⟩
  intro J _ Q pool good
  exact lower ((equivalence ..).mp good) h
#print axioms audited
end DecoderAudit
