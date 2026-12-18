import Lower
open Finset
namespace Hunt
noncomputable section
structure Cover (p : State) (A C B : World) (z : ℕ) : Prop where
  sep : Disjoint A C
  ab : Disjoint A B
  cb : Disjoint C B
  real : 0 ∉ A ∪ C ∪ B
  zero : p {0} = z
  spent : ∀ s, s ≠ {0} → 0 < p s → touches s A ∨ touches s C ∨ touches s B
  fresh : ∀ s, s ≠ {0} → p s = 2 → touches s A ∧ ¬ touches s B

lemma touch_union (s A C : World) : touches s (A ∪ C) ↔ touches s A ∨ touches s C := by
  simp only [touches,mem_union]; aesop
lemma touch_empty (s : World) : ¬ touches s ∅ := by simp [touches]
def query (Q : World) : Pool := fun i => decide (i ∈ Q)
lemma query_hit (s Q : World) : hit (query Q) s = true ↔ touches s Q := by simp [hits,query,touches]

set_option maxHeartbeats 1000000 in
lemma coverStep {p : State} {I X K L J R : World} {z : ℕ}
    (h : Cover p (I ∪ X) (K ∪ L) (J ∪ R) z) (b : ∀ s, p s ≤ 2)
    (ix : Disjoint I X) (kl : Disjoint K L) (jr : Disjoint J R)
    (normal : X = ∅ ∨ K = ∅) :
    let q := query (I ∪ K ∪ J)
    q 0 = false ∧ Cover (child p q true) I (X ∪ K) J (yz z) ∧
      Cover (child p q false) X L (I ∪ R) z := by
  intro q
  have real := h.real
  simp only [mem_union] at real
  have leg : q 0 = false := by simp only [q,query,decide_eq_false_iff_not,mem_union]; tauto
  have ac := h.sep
  have ab := h.ab
  have cb := h.cb
  simp only [disjoint_union_right,disjoint_union_left] at ac ab cb
  have info (s : World) (ne : s ≠ {0}) :
      (0 < p s → (touches s I ∨ touches s X) ∨ (touches s K ∨ touches s L) ∨
        touches s J ∨ touches s R) ∧
      (p s = 2 → (touches s I ∨ touches s X) ∧ ¬ (touches s J ∨ touches s R)) ∧
      (hit q s = true ↔ (touches s I ∨ touches s K) ∨ touches s J) := by
    simpa only [touch_union,q,query_hit] using
      And.intro (h.spent s ne) (And.intro (h.fresh s ne) (query_hit s (I ∪ K ∪ J)))
  refine ⟨leg,?_,?_⟩
  · refine ⟨disjoint_union_right.mpr ⟨ix,ac.1.1⟩,ab.1.1,
      disjoint_union_left.mpr ⟨ab.1.2,cb.1.1⟩,by simp only [mem_union]; tauto,
      by simp [child,leg,h.zero,nextL,yz],?_,?_⟩
    · intro s ne pos
      obtain ⟨_,f,v⟩ := info s ne
      rw [touch_union]
      simp only [child,nextL] at pos
      split at pos
      · rename_i e; rcases v.mp e with (u|u)|u
        · exact .inl u
        · exact .inr (.inl (.inr u))
        exact .inr (.inr u)
      have := f (by specialize b s; omega)
      exact this.1.elim Or.inl fun x => .inr (.inl (.inl x))
    intro s ne fresh
    obtain ⟨_,f,v⟩ := info s ne
    simp only [child,nextL] at fresh
    split at fresh
    · rename_i e
      have t := v.mp e
      specialize f fresh
      refine ⟨?_,fun j => f.2 (.inl j)⟩
      rcases normal with u|u
      · rw [u] at f; exact f.1.resolve_right (touch_empty s)
      rw [u] at t; exact (t.resolve_right fun j => f.2 (.inl j)).resolve_right (touch_empty s)
    specialize b s; omega
  refine ⟨ac.2.2,disjoint_union_right.mpr ⟨ix.symm,ab.2.2⟩,
    disjoint_union_right.mpr ⟨ac.2.1.symm,cb.2.2⟩,by simp only [mem_union]; tauto,
    by simp [child,leg,h.zero,nextL],?_,?_⟩
  · intro s ne pos
    obtain ⟨u,f,v⟩ := info s ne
    rw [touch_union]
    simp only [child,nextL] at pos
    split at pos
    · rename_i e
      have m := u pos
      have no : ¬ ((touches s I ∨ touches s K) ∨ touches s J) := by simp [← v,e]
      rcases m with (i|x)|(k|l)|j|r
      · exact False.elim (no (.inl (.inl i)))
      · exact .inl x
      · exact False.elim (no (.inl (.inr k)))
      · exact .inr (.inl l)
      · exact False.elim (no (.inr j))
      exact .inr (.inr (.inr r))
    have := f (by specialize b s; omega)
    exact this.1.elim (fun i => .inr (.inr (.inl i))) Or.inl
  intro s ne fresh
  obtain ⟨_,f,v⟩ := info s ne
  rw [touch_union]
  simp only [child,nextL] at fresh
  split at fresh
  · rename_i e
    have no : ¬ ((touches s I ∨ touches s K) ∨ touches s J) := by simp [← v,e]
    specialize f fresh
    have ni : ¬ touches s I := fun i => no (.inl (.inl i))
    exact ⟨f.1.resolve_left ni,fun a => a.elim ni (fun r => f.2 (.inr r))⟩
  specialize b s; omega

lemma finishCover {p : State} {A C B : World} {z}
    (h : Cover p A C B z) (cap : vol 0 A.card C.card z + B.card ≤ 1) : Can 0 p := by
  let U := A ∪ C ∪ B
  have e : U.card = A.card+C.card+B.card := by
    unfold U
    rw [card_union_eq_card_add_card.mpr (disjoint_union_left.mpr ⟨h.ab,h.cb⟩),
      card_union_eq_card_add_card.mpr h.sep]
  have t (s : World) (n : s ≠ {0}) (pos : 0 < p s) : touches s U := by
    simp only [U,touch_union]; have := h.spent s n pos; tauto
  simp only [vol,cost,one_mul] at cap
  by_cases live : U.Nonempty
  · obtain ⟨i,m⟩ := live
    have k := card_pos.mpr (show U.Nonempty from ⟨i,m⟩)
    apply Can.stop i
    intro s pos
    have ne : s ≠ {0} := by rintro rfl; rw [h.zero] at pos; split_ifs at cap <;> omega
    obtain ⟨j,u,v⟩ := t s ne pos
    have eq := card_le_one.mp (show U.card ≤ 1 by split_ifs at cap <;> omega) i m j v
    exact eq.symm ▸ u
  apply Can.stop 0
  intro s pos
  by_cases n : s = {0}
  · simp [n]
  obtain ⟨i,_,m⟩ := t s n pos
  exact False.elim (live ⟨i,m⟩)

lemma partitionN (A : World) (i : ℕ) (hi : i ≤ A.card) :
    ∃ I X : World, A = I ∪ X ∧ Disjoint I X ∧ I.card = i ∧ X.card = A.card-i := by
  obtain ⟨I,sub,c⟩ := exists_subset_card_eq hi
  have e := card_sdiff_add_card_eq_card sub
  exact ⟨I,A \ I,by ext j; simp only [mem_union,mem_sdiff]; specialize @sub j; tauto,
    by simp [disjoint_left]; tauto,c,by omega⟩

theorem sufficient {p : State} {A C B : World} {z d : ℕ}
    (h : Cover p A C B z) (b : ∀ s, p s ≤ 2) (f : FitsN d A.card C.card z)
    (cap : vol d A.card C.card z + B.card ≤ 2^d) : Can d p := by
  induction d generalizing p A C B z with
  | zero => exact finishCover h cap
  | succ d ih =>
    rw [FitsN] at f
    obtain ⟨_,i,hi,k,hk,norm,v,u,w⟩ := f
    obtain ⟨j,hj,vc,nc⟩ := allocate hi hk (h.zero ▸ b {0} : z ≤ 2) cap (weightN u) v
    obtain ⟨I,X,ax,ix,ci,cx⟩ := partitionN A i hi
    obtain ⟨K,L,cl,kl,ck,cl'⟩ := partitionN C k hk
    obtain ⟨J,R,br,jr,cj,cr⟩ := partitionN B j hj
    rw [ax,cl,br] at h
    have xc : Disjoint X K := h.sep.mono subset_union_right subset_union_left
    have ir : Disjoint I R := h.ab.mono subset_union_left subset_union_right
    have normal : X = ∅ ∨ K = ∅ := by rw [← card_eq_zero,← card_eq_zero]; omega
    obtain ⟨leg,yes,no⟩ := coverStep h b ix kl jr normal
    apply Can.ask _ leg
    · apply ih yes (bounded b _ true)
      · rwa [ci,card_union_eq_card_add_card.mpr xc,cx,ck]
      rwa [ci,card_union_eq_card_add_card.mpr xc,cx,ck,cj]
    apply ih no (bounded b _ false)
    · rwa [cx,cl']
    rwa [cx,cl',card_union_eq_card_add_card.mpr ir,ci,cr]
