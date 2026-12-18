import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset
namespace Profiles
abbrev W := Finset ℕ
abbrev P := W → Prop
-- Fixed depth, with early outputs padded by ignored queries.
inductive Win (s : ℕ) : ℕ → P → Prop
| report {p : P} (r : ℕ) (lt : r < s) (ok : ∀ S, p S → S.card = r) : Win s 0 p
| name {p : P} (A : W) (size : A.card = s) (ok : ∀ S, p S → A ⊆ S) : Win s 0 p
| ask {p : P} {d : ℕ} (Q : W)
    (no : Win s d fun S => p S ∧ ¬(S ∩ Q).Nonempty)
    (yes : Win s d fun S => p S ∧ (S ∩ Q).Nonempty) : Win s (d+1) p

variable {α : Type} [Fintype α] [DecidableEq α]
abbrev Rules (α : Type) := List (α → Bool)
def state (U : W) (f : ℕ → α) (R : Rules α) : P := fun S =>
  S ⊆ U ∧ ∀ r ∈ R, ∃ i ∈ S, r (f i) = true
def hist (U : W) (f : ℕ → α) (x : α) := (U.filter fun i => f i = x).card
def live (R : Rules α) (h : α → ℕ) : Prop :=
  ∀ r ∈ R, ∃ x, 0 < h x ∧ r x = true
def key (R : Rules α) (h : α → ℕ) (x : α) : Prop :=
  h x = 1 ∧ ∃ r ∈ R, r x = true ∧ ∀ y, 0 < h y → r y = true → y = x
instance (R : Rules α) (h : α → ℕ) : Decidable (live R h) := by unfold live; infer_instance
instance (R : Rules α) (h : α → ℕ) (x : α) : Decidable (key R h x) := by unfold key; infer_instance
def keys (R : Rules α) (h : α → ℕ) := univ.filter (key R h)
def terminal (s : ℕ) (R : Rules α) (h : α → ℕ) :=
  live R h → s ≤ (keys R h).card ∨ ∀ x, 0 < h x → key R h x

lemma hist_pos (U : W) (f : ℕ → α) (x : α) :
    0 < hist U f x ↔ ∃ i ∈ U, f i = x := by simp [hist,card_pos,Finset.Nonempty]
lemma maximal (U : W) (f : ℕ → α) (R : Rules α) :
    state U f R U ↔ live R (hist U f) := by
  simp only [state,Subset.refl,true_and,live,hist_pos]; aesop
lemma up {U S : W} {f : ℕ → α} {R : Rules α} (p : state U f R S) : state U f R U := by
  refine ⟨Subset.refl _,fun r m => ?_⟩
  obtain ⟨i,a,e⟩ := p.2 r m
  exact ⟨i,p.1 a,e⟩

lemma isKey {U : W} {f : ℕ → α} {R : Rules α} {i : ℕ}
    (m : i ∈ U) (top : state U f R U) :
    key R (hist U f) (f i) ↔ ∀ S, state U f R S → i ∈ S := by
  classical
  constructor
  · rintro ⟨one,r,a,_,unique⟩ S ok
    obtain ⟨j,hj,e⟩ := ok.2 r a
    have c := unique (f j) ((hist_pos _ _ _).mpr ⟨j,ok.1 hj,rfl⟩) e
    have eq := card_le_one.mp one.le i
      (mem_filter.mpr ⟨m,rfl⟩) j (mem_filter.mpr ⟨ok.1 hj,c⟩)
    exact eq.symm ▸ hj
  intro h
  have bad : ¬ (∀ r ∈ R, ∃ j ∈ U.erase i, r (f j) = true) :=
    fun a => not_mem_erase _ _ (h _ ⟨erase_subset _ _,a⟩)
  push_neg at bad
  obtain ⟨r,mr,b⟩ := bad
  have only (j) (u : j ∈ U) (e : r (f j) = true) : j = i := by
    by_contra ne
    have := b j (mem_erase.mpr ⟨ne,u⟩)
    simp_all
  obtain ⟨j,u,e⟩ := top.2 r mr
  obtain rfl := only j u e
  refine ⟨?_,r,mr,e,?_⟩
  · apply card_eq_one.mpr
    refine ⟨j,?_⟩
    ext k
    simp only [mem_filter,mem_singleton]
    exact ⟨fun a => only k a.1 (by rw [a.2,e]),by rintro rfl; exact ⟨u,rfl⟩⟩
  intro y pos eq
  obtain ⟨k,n,rfl⟩ := (hist_pos _ _ _).mp pos
  exact congrArg f (only k n eq)

lemma end_ok (s : ℕ) (U : W) (f : ℕ → α) (R : Rules α) :
    Win s 0 (state U f R) ↔ terminal s R (hist U f) := by
  classical
  let F := U.filter fun i => key R (hist U f) (f i)
  have eq : F.image f = keys R (hist U f) := by
    ext x; simp only [F,mem_image,mem_filter,keys,mem_univ,true_and]
    constructor
    · rintro ⟨i,⟨_,k⟩,rfl⟩; exact k
    intro h
    obtain ⟨i,m,rfl⟩ := (hist_pos _ _ _).mp (show 0 < hist U f x by rw [h.1]; decide)
    exact ⟨i,⟨m,h⟩,rfl⟩
  have size : (keys R (hist U f)).card = F.card := by
    rw [← eq]
    apply card_image_of_injOn
    intro i hi j hj e
    obtain ⟨m,k⟩ := mem_filter.mp hi
    exact card_le_one.mp k.1.le i (mem_filter.mpr ⟨m,rfl⟩) j
      (mem_filter.mpr ⟨(mem_filter.mp hj).1,e.symm⟩)
  unfold terminal; rw [size,← maximal]
  constructor
  · intro w top
    cases w with
    | name A c ok =>
      left; rw [← c]; apply card_le_card
      intro i m
      have t := ok U top m
      exact mem_filter.mpr ⟨t,(isKey t top).mpr (fun S h => ok S h m)⟩
    | report r _ ok =>
      right; intro x pos
      obtain ⟨i,m,rfl⟩ := (hist_pos _ _ _).mp pos
      apply (isKey m top).mpr
      intro S h
      have a : S = U := eq_of_subset_of_card_le h.1 (by rw [ok S h,ok U top])
      rwa [a]
  intro e
  have sub (S : W) (p : state U f R S) : F ⊆ S := by
    intro i m
    obtain ⟨t,k⟩ := mem_filter.mp m
    exact (isKey t (up p)).mp k S p
  by_cases big : s ≤ F.card
  · obtain ⟨A,u,c⟩ := exists_subset_card_eq big
    exact .name A c fun S p => u.trans (sub S p)
  apply Win.report F.card (by omega)
  intro S h
  have all := (e (up h)).resolve_left big
  apply congrArg Finset.card
  exact Subset.antisymm (fun i m => mem_filter.mpr ⟨h.1 m,
    all _ ((hist_pos _ _ _).mpr ⟨i,h.1 m,rfl⟩)⟩) (sub S h)

lemma down {s : ℕ} {R : Rules α} {a b : α → ℕ}
    (le : ∀ x, a x ≤ b x) (endB : terminal s R b) : terminal s R a := by
  intro l
  have l' : live R b := by
    intro r m
    obtain ⟨x,u,e⟩ := l r m
    exact ⟨x,u.trans_le (le x),e⟩
  have keep (x) (k : key R b x) : key R a x := by
    obtain ⟨one,r,m,e,u⟩ := k
    obtain ⟨y,v,t⟩ := l r m
    obtain rfl := u y (v.trans_le (le y)) t
    exact ⟨by specialize le y; omega,r,m,e,fun z h => u z (h.trans_le (le z))⟩
  rcases endB l' with h|h
  · left; apply h.trans; apply card_le_card
    intro x m; exact mem_filter.mpr ⟨mem_univ _,keep x (mem_filter.mp m).2⟩
  exact Or.inr fun x v => keep x (h x (v.trans_le (le x)))

-- Three values suffice in a terminal profile. Large classes cannot
-- certify an individual, and can be increased all the way to the cap.
def expand (M : ℕ) (h : α → ℕ) (x : α) := if h x ≤ 1 then h x else M
lemma expand_ok {M s : ℕ} {R : Rules α} {h : α → ℕ}
    (le : ∀ x, h x ≤ M) (t : terminal s R h) : terminal s R (expand M h) := by
  have pos (x) : 0 < expand M h x ↔ 0 < h x := by
    unfold expand; specialize le x; split <;> omega
  have k (x) (u : key R h x) : key R (expand M h) x := by
    obtain ⟨one,r,m,a,v⟩ := u
    exact ⟨by simp [expand,one],r,m,a,fun y e => v y ((pos y).mp e)⟩
  intro l
  simp only [live,pos] at l
  rcases t l with e|e
  · left; apply e.trans; apply card_le_card
    intro x m; exact mem_filter.mpr ⟨mem_univ _,k x (mem_filter.mp m).2⟩
  exact Or.inr fun x v => k x (e x ((pos x).mp v))
