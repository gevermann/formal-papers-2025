module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil Thapen, "On the consistency of
   stronger lower bounds for NEXP", arXiv:2504.03320, https://arxiv.org/abs/2504.03320, DOI:
   https://doi.org/10.46298/lmcs-21(4:23)2025. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial matchings and PHP decision trees

This module provides the finite combinatorial infrastructure for the pigeonhole principle
switching lemma:
- `PMatch m`: partial bijections between `Fin (m + 1)` (pigeons) and `Fin m` (holes), with
  extension, consistency, union, edge insertion/deletion, and counting of `matchings m ℓ`
  (partial matchings leaving `ℓ` free holes).
- Exact double-counting recurrence `card_matchings_step` and the ratio bound
  `card_matchings_sub_mul_le`:
  `#(matchings m (ℓ - b)) * (m - ℓ + 1) ^ b ≤ #(matchings m ℓ) * (ℓ * (ℓ + 1)) ^ b`.
- `PHPTree m`: decision trees querying pigeons or holes, with `depth`, `neg`, `Valid`,
  `restrict`, `ReachesLeaf`, `trueBranches`, and `followAny`.
-/

public section

namespace Papers.arxiv_2504_03320

open Finset

/-! ## Partial matchings between `m + 1` pigeons and `m` holes -/

/-- A partial bijection (matching) between `m + 1` pigeons and `m` holes. -/
@[ext]
structure PMatch (m : ℕ) where
  /-- Partial assignment sending each pigeon to an optional hole. -/
  toFun : Fin (m + 1) → Option (Fin m)
  /-- Injectivity on matched pigeons (no two pigeons share a hole). -/
  inj : ∀ p₁ p₂ h, toFun p₁ = some h → toFun p₂ = some h → p₁ = p₂
  deriving DecidableEq

namespace PMatch

variable {m : ℕ}

instance : Fintype (PMatch m) :=
  Fintype.ofEquiv
    { f : Fin (m + 1) → Option (Fin m) // ∀ p₁ p₂ h, f p₁ = some h → f p₂ = some h → p₁ = p₂ }
    { toFun := fun ⟨f, hf⟩ => ⟨f, hf⟩
      invFun := fun ρ => ⟨ρ.toFun, ρ.inj⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- The empty partial matching. -/
@[expose] def empty : PMatch m where
  toFun _ := none
  inj _ _ _ h := by simp at h

theorem empty_toFun (p : Fin (m + 1)) : (empty (m := m)).toFun p = none := rfl

/-- Inverse lookup: the unique pigeon matched to hole `h`, if any. -/
@[expose] def inv (ρ : PMatch m) (h : Fin m) : Option (Fin (m + 1)) :=
  (List.finRange (m + 1)).find? fun p => ρ.toFun p == some h

theorem inv_eq_some_iff (ρ : PMatch m) (p : Fin (m + 1)) (h : Fin m) :
    ρ.inv h = some p ↔ ρ.toFun p = some h := by
  unfold inv
  constructor
  · intro hfind
    have hp := List.find?_some hfind
    simpa [beq_iff_eq] using hp
  · intro hp
    cases hfind : (List.finRange (m + 1)).find? (fun p' => ρ.toFun p' == some h) with
    | none =>
      have hnone := List.find?_eq_none.mp hfind p (List.mem_finRange p)
      simp [hp] at hnone
    | some p' =>
      have hp' : ρ.toFun p' = some h := by simpa [beq_iff_eq] using List.find?_some hfind
      exact congrArg some (ρ.inj p' p h hp' hp)

theorem inv_eq_none_iff (ρ : PMatch m) (h : Fin m) :
    ρ.inv h = none ↔ ∀ p, ρ.toFun p ≠ some h := by
  constructor
  · intro hn p hp
    have := (ρ.inv_eq_some_iff p h).mpr hp
    rw [hn] at this
    exact nomatch this
  · intro hall
    cases hfind : ρ.inv h with
    | none => rfl
    | some p => exact False.elim (hall p ((ρ.inv_eq_some_iff p h).mp hfind))

/-- Matched pigeons (domain). -/
@[expose] def dom (ρ : PMatch m) : Finset (Fin (m + 1)) :=
  univ.filter fun p => (ρ.toFun p).isSome

theorem dom_eq (ρ : PMatch m) : ρ.dom = univ.filter (fun p => (ρ.toFun p).isSome) := rfl

/-- Matched holes (range). -/
@[expose] def ran (ρ : PMatch m) : Finset (Fin m) :=
  univ.filter fun h => (ρ.inv h).isSome

/-- Number of matched edges. -/
@[expose] def card (ρ : PMatch m) : ℕ :=
  ρ.dom.card

theorem card_eq (ρ : PMatch m) : ρ.card = ρ.dom.card := rfl

/-- Unmatched pigeons. -/
@[expose] def freePigeons (ρ : PMatch m) : Finset (Fin (m + 1)) :=
  univ.filter fun p => ρ.toFun p = none

/-- Unmatched holes. -/
@[expose] def freeHoles (ρ : PMatch m) : Finset (Fin m) :=
  univ.filter fun h => ρ.inv h = none

@[simp] theorem mem_dom_iff (ρ : PMatch m) (p : Fin (m + 1)) :
    p ∈ ρ.dom ↔ ∃ h, ρ.toFun p = some h := by
  simp [dom, Option.isSome_iff_exists]

@[simp] theorem mem_ran_iff (ρ : PMatch m) (h : Fin m) :
    h ∈ ρ.ran ↔ ∃ p, ρ.toFun p = some h := by
  simp [ran, Option.isSome_iff_exists, inv_eq_some_iff]

@[simp] theorem mem_freePigeons_iff (ρ : PMatch m) (p : Fin (m + 1)) :
    p ∈ ρ.freePigeons ↔ ρ.toFun p = none := by
  simp [freePigeons]

@[simp] theorem mem_freeHoles_iff (ρ : PMatch m) (h : Fin m) :
    h ∈ ρ.freeHoles ↔ ρ.inv h = none := by
  simp [freeHoles]

theorem card_ran_eq_card (ρ : PMatch m) : ρ.ran.card = ρ.card := by
  symm
  refine Finset.card_bij (fun p hp => (ρ.toFun p).get (by simpa [dom] using hp)) ?_ ?_ ?_
  · intro p hp
    rw [mem_ran_iff]
    exact ⟨p, (Option.some_get _).symm⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 : ρ.toFun p₁ = some ((ρ.toFun p₁).get (by simpa [dom] using hp₁)) :=
      (Option.some_get _).symm
    have h2 : ρ.toFun p₂ = some ((ρ.toFun p₁).get (by simpa [dom] using hp₁)) := by
      rw [heq]; exact (Option.some_get _).symm
    exact ρ.inj p₁ p₂ _ h1 h2
  · intro h hh
    rw [mem_ran_iff] at hh
    rcases hh with ⟨p, hp⟩
    refine ⟨p, by simp [dom, hp], ?_⟩
    simp [hp]

theorem card_le (ρ : PMatch m) : ρ.card ≤ m := by
  rw [← card_ran_eq_card]
  exact le_trans (Finset.card_le_univ _) (by simp)

theorem card_freePigeons (ρ : PMatch m) : ρ.freePigeons.card = m + 1 - ρ.card := by
  have hdisj : Disjoint ρ.dom ρ.freePigeons := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_dom_iff] at hp1
    rw [mem_freePigeons_iff] at hp2
    rcases hp1 with ⟨h, hh⟩
    rw [hp2] at hh
    exact nomatch hh
  have hunion : ρ.dom ∪ ρ.freePigeons = univ := by
    ext p
    simp only [mem_union, mem_dom_iff, mem_freePigeons_iff, mem_univ, iff_true]
    cases h : ρ.toFun p with
    | none => exact Or.inr rfl
    | some v => exact Or.inl ⟨v, rfl⟩
  have hsum : ρ.dom.card + ρ.freePigeons.card = m + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hle : ρ.card ≤ m := ρ.card_le
  change ρ.card + ρ.freePigeons.card = m + 1 at hsum
  omega

theorem card_freeHoles (ρ : PMatch m) : ρ.freeHoles.card = m - ρ.card := by
  have hdisj : Disjoint ρ.ran ρ.freeHoles := by
    rw [Finset.disjoint_left]
    intro h hh1 hh2
    rw [mem_ran_iff] at hh1
    rw [mem_freeHoles_iff, inv_eq_none_iff] at hh2
    rcases hh1 with ⟨p, hp⟩
    exact hh2 p hp
  have hunion : ρ.ran ∪ ρ.freeHoles = univ := by
    ext h
    simp only [mem_union, mem_ran_iff, mem_freeHoles_iff, mem_univ, iff_true]
    cases hi : ρ.inv h with
    | none => exact Or.inr rfl
    | some p => exact Or.inl ⟨p, (ρ.inv_eq_some_iff p h).mp hi⟩
  have hsum : ρ.ran.card + ρ.freeHoles.card = m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rw [card_ran_eq_card] at hsum
  have hle : ρ.card ≤ m := ρ.card_le
  omega

/-- Insert a new edge `(p, h)` into `ρ` (when `p` and `h` are both free). -/
@[expose] def insert (ρ : PMatch m) (p : Fin (m + 1)) (h : Fin m)
    (hh : ρ.inv h = none) : PMatch m where
  toFun p' := if p' = p then some h else ρ.toFun p'
  inj p₁ p₂ h' h1 h2 := by
    by_cases hp1 : p₁ = p <;> by_cases hp2 : p₂ = p
    · rw [hp1, hp2]
    · simp only [hp1, hp2, ↓reduceIte] at h1 h2
      have hEq : h = h' := Option.some.inj h1
      subst hEq
      exact False.elim ((ρ.inv_eq_none_iff h).mp hh p₂ h2)
    · simp only [hp1, hp2, ↓reduceIte] at h1 h2
      have hEq : h = h' := Option.some.inj h2
      subst hEq
      exact False.elim ((ρ.inv_eq_none_iff h).mp hh p₁ h1)
    · simp only [hp1, hp2, ↓reduceIte] at h1 h2
      exact ρ.inj p₁ p₂ h' h1 h2

theorem insert_toFun (ρ : PMatch m) (p : Fin (m + 1)) (h : Fin m)
    (hh : ρ.inv h = none) (p' : Fin (m + 1)) :
    (ρ.insert p h hh).toFun p' = if p' = p then some h else ρ.toFun p' := rfl

/-- Delete the edge at pigeon `p` from `ρ`. -/
@[expose] def erase (ρ : PMatch m) (p : Fin (m + 1)) : PMatch m where
  toFun p' := if p' = p then none else ρ.toFun p'
  inj p₁ p₂ h h1 h2 := by
    by_cases hp1 : p₁ = p
    · simp [hp1] at h1
    · by_cases hp2 : p₂ = p
      · simp [hp2] at h2
      · simp only [hp1, hp2, ↓reduceIte] at h1 h2
        exact ρ.inj p₁ p₂ h h1 h2

theorem card_insert (ρ : PMatch m) (p : Fin (m + 1)) (h : Fin m)
    (hp : ρ.toFun p = none) (hh : ρ.inv h = none) :
    (ρ.insert p h hh).card = ρ.card + 1 := by
  have hdom : (ρ.insert p h hh).dom = Insert.insert p ρ.dom := by
    ext p'
    simp only [mem_dom_iff, insert, Finset.mem_insert]
    by_cases hpp : p' = p
    · subst hpp; simp
    · simp [hpp]
  have hp_not : p ∉ ρ.dom := by simp [mem_dom_iff, hp]
  rw [card, hdom, Finset.card_insert_of_notMem hp_not, card]

theorem card_erase (ρ : PMatch m) (p : Fin (m + 1)) (h : Fin m) (hp : ρ.toFun p = some h) :
    (ρ.erase p).card + 1 = ρ.card := by
  have hdom : ρ.dom = Insert.insert p (ρ.erase p).dom := by
    ext p'
    simp only [mem_dom_iff, erase, Finset.mem_insert]
    by_cases hpp : p' = p
    · subst hpp; simp [hp]
    · simp [hpp]
  have hp_not : p ∉ (ρ.erase p).dom := by simp [mem_dom_iff, erase]
  rw [card, card, hdom, Finset.card_insert_of_notMem hp_not]

theorem erase_insert (ρ : PMatch m) (p : Fin (m + 1)) (h : Fin m)
    (hp : ρ.toFun p = none) (hh : ρ.inv h = none) :
    (ρ.insert p h hh).erase p = ρ := by
  ext p'
  simp only [erase, insert]
  by_cases hpp : p' = p
  · subst hpp; simp [hp]
  · simp [hpp]

theorem insert_erase (ρ : PMatch m) (p : Fin (m + 1)) (h : Fin m)
    (hp : ρ.toFun p = some h) :
    (ρ.erase p).insert p h (by
      rw [inv_eq_none_iff]
      intro p' hp'
      by_cases hpp : p' = p
      · simp [erase, hpp] at hp'
      · simp only [erase, hpp, ↓reduceIte] at hp'
        exact hpp (ρ.inj p' p h hp' hp)) = ρ := by
  ext p'
  simp only [insert, erase]
  by_cases hpp : p' = p
  · subst hpp; simp [hp]
  · simp [hpp]

/-- Partial matching `ρ'` extends `ρ`. -/
@[expose] def Extends (ρ' ρ : PMatch m) : Prop :=
  ∀ p h, ρ.toFun p = some h → ρ'.toFun p = some h

theorem Extends.refl (ρ : PMatch m) : ρ.Extends ρ := fun _ _ h => h

theorem Extends.trans {ρ₁ ρ₂ ρ₃ : PMatch m} (h1 : ρ₁.Extends ρ₂) (h2 : ρ₂.Extends ρ₃) :
    ρ₁.Extends ρ₃ := fun p h hp => h1 p h (h2 p h hp)

theorem Extends.empty (ρ : PMatch m) : ρ.Extends empty := fun _ _ h => nomatch h

theorem Extends.insert (ρ : PMatch m) (p : Fin (m + 1)) (h : Fin m)
    (hp : ρ.toFun p = none) (hh : ρ.inv h = none) :
    (ρ.insert p h hh).Extends ρ := by
  intro p' h' hp'
  have hne : p' ≠ p := fun heq => by subst heq; rw [hp] at hp'; exact nomatch hp'
  simp [PMatch.insert, hne, hp']

theorem Extends.card_le {ρ' ρ : PMatch m} (h : ρ'.Extends ρ) : ρ.card ≤ ρ'.card := by
  refine Finset.card_le_card fun p hp => ?_
  rw [mem_dom_iff] at hp ⊢
  rcases hp with ⟨v, hv⟩
  exact ⟨v, h p v hv⟩

/-- Two partial matchings are consistent if their union is still a partial matching. -/
@[expose] def Consistent (ρ₁ ρ₂ : PMatch m) : Prop :=
  (∀ p h₁ h₂, ρ₁.toFun p = some h₁ → ρ₂.toFun p = some h₂ → h₁ = h₂) ∧
  (∀ p₁ p₂ h, ρ₁.toFun p₁ = some h → ρ₂.toFun p₂ = some h → p₁ = p₂)

instance (ρ₁ ρ₂ : PMatch m) : Decidable (ρ₁.Consistent ρ₂) := by
  unfold Consistent
  infer_instance

theorem Consistent.symm {ρ₁ ρ₂ : PMatch m} (hc : ρ₁.Consistent ρ₂) : ρ₂.Consistent ρ₁ :=
  ⟨fun p h₁ h₂ hp₁ hp₂ => (hc.1 p h₂ h₁ hp₂ hp₁).symm,
   fun p₁ p₂ h hp₁ hp₂ => (hc.2 p₂ p₁ h hp₂ hp₁).symm⟩

theorem Consistent.of_extends {ρ' ρ₁ ρ₂ : PMatch m}
    (h1 : ρ'.Extends ρ₁) (h2 : ρ'.Extends ρ₂) : ρ₁.Consistent ρ₂ := by
  refine ⟨fun p h₁ h₂ hp₁ hp₂ => ?_, fun p₁ p₂ h hp₁ hp₂ => ?_⟩
  · exact Option.some.inj ((h1 p h₁ hp₁).symm.trans (h2 p h₂ hp₂))
  · exact ρ'.inj p₁ p₂ h (h1 p₁ h hp₁) (h2 p₂ h hp₂)

/-- Union of two consistent partial matchings. -/
@[expose] def union (ρ₁ ρ₂ : PMatch m) (hc : ρ₁.Consistent ρ₂) : PMatch m where
  toFun p := match ρ₁.toFun p with
    | some h => some h
    | none => ρ₂.toFun p
  inj p₁ p₂ h h1 h2 := by
    cases hp1 : ρ₁.toFun p₁ with
    | some v₁ =>
      simp only [hp1] at h1
      rcases Option.some.inj h1 with rfl
      cases hp2 : ρ₁.toFun p₂ with
      | some v₂ =>
        simp only [hp2] at h2
        rcases Option.some.inj h2 with rfl
        exact ρ₁.inj p₁ p₂ v₂ hp1 hp2
      | none =>
        simp only [hp2] at h2
        exact hc.2 p₁ p₂ v₁ hp1 h2
    | none =>
      simp only [hp1] at h1
      cases hp2 : ρ₁.toFun p₂ with
      | some v₂ =>
        simp only [hp2] at h2
        rcases Option.some.inj h2 with rfl
        exact (hc.2 p₂ p₁ v₂ hp2 h1).symm
      | none =>
        simp only [hp2] at h2
        exact ρ₂.inj p₁ p₂ h h1 h2

theorem union_toFun (ρ₁ ρ₂ : PMatch m) (hc : ρ₁.Consistent ρ₂) (p : Fin (m + 1)) :
    (ρ₁.union ρ₂ hc).toFun p =
      match ρ₁.toFun p with | some h => some h | none => ρ₂.toFun p := rfl

theorem union_toFun_eq_some_iff {ρ₁ ρ₂ : PMatch m} (hc : ρ₁.Consistent ρ₂)
    (p : Fin (m + 1)) (h : Fin m) :
    (ρ₁.union ρ₂ hc).toFun p = some h ↔ ρ₁.toFun p = some h ∨ ρ₂.toFun p = some h := by
  simp only [union]
  cases hp : ρ₁.toFun p with
  | none => simp
  | some v =>
    constructor
    · intro hEq; exact Or.inl hEq
    · rintro (hEq | h2)
      · exact hEq
      · exact congrArg some (hc.1 p v h hp h2)

theorem union_extends_left (ρ₁ ρ₂ : PMatch m) (hc : ρ₁.Consistent ρ₂) :
    (ρ₁.union ρ₂ hc).Extends ρ₁ :=
  fun p h hp => (union_toFun_eq_some_iff hc p h).mpr (Or.inl hp)

theorem union_extends_right (ρ₁ ρ₂ : PMatch m) (hc : ρ₁.Consistent ρ₂) :
    (ρ₁.union ρ₂ hc).Extends ρ₂ :=
  fun p h hp => (union_toFun_eq_some_iff hc p h).mpr (Or.inr hp)

theorem extends_union_iff {τ ρ₁ ρ₂ : PMatch m} (hc : ρ₁.Consistent ρ₂) :
    τ.Extends (ρ₁.union ρ₂ hc) ↔ τ.Extends ρ₁ ∧ τ.Extends ρ₂ := by
  constructor
  · intro h
    exact ⟨h.trans (union_extends_left ρ₁ ρ₂ hc), h.trans (union_extends_right ρ₁ ρ₂ hc)⟩
  · rintro ⟨h1, h2⟩ p h hp
    rw [union_toFun_eq_some_iff] at hp
    rcases hp with hp1 | hp2
    · exact h1 p h hp1
    · exact h2 p h hp2

/-- Edges of `ρ₁` that are not already in `ρ₂`. -/
@[expose] def sdiff (ρ₁ ρ₂ : PMatch m) : PMatch m where
  toFun p := if ρ₁.toFun p = ρ₂.toFun p then none else ρ₁.toFun p
  inj p₁ p₂ h h1 h2 := by
    by_cases heq1 : ρ₁.toFun p₁ = ρ₂.toFun p₁
    · simp [heq1] at h1
    · by_cases heq2 : ρ₁.toFun p₂ = ρ₂.toFun p₂
      · simp [heq2] at h2
      · simp only [heq1, heq2, ↓reduceIte] at h1 h2
        exact ρ₁.inj p₁ p₂ h h1 h2

theorem sdiff_toFun (ρ₁ ρ₂ : PMatch m) (p : Fin (m + 1)) :
    (ρ₁.sdiff ρ₂).toFun p = if ρ₁.toFun p = ρ₂.toFun p then none else ρ₁.toFun p := rfl

/-- Two matchings are vertex-disjoint if they share no pigeon and no hole. -/
@[expose] def Disjoint (ρ₁ ρ₂ : PMatch m) : Prop :=
  (∀ p, ρ₁.toFun p = none ∨ ρ₂.toFun p = none) ∧
  (∀ h, ρ₁.inv h = none ∨ ρ₂.inv h = none)

theorem Disjoint.consistent {ρ₁ ρ₂ : PMatch m} (hd : ρ₁.Disjoint ρ₂) : ρ₁.Consistent ρ₂ := by
  refine ⟨fun p h₁ h₂ hp₁ hp₂ => ?_, fun p₁ p₂ h hp₁ hp₂ => ?_⟩
  · rcases hd.1 p with h | h <;> simp_all
  · rcases hd.2 h with hn | hn
    · exact False.elim ((ρ₁.inv_eq_none_iff h).mp hn p₁ hp₁)
    · exact False.elim ((ρ₂.inv_eq_none_iff h).mp hn p₂ hp₂)

theorem Disjoint.card_union {ρ₁ ρ₂ : PMatch m} (hd : ρ₁.Disjoint ρ₂) :
    (ρ₁.union ρ₂ hd.consistent).card = ρ₁.card + ρ₂.card := by
  have hdisj : _root_.Disjoint ρ₁.dom ρ₂.dom := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_dom_iff] at hp1 hp2
    rcases hp1 with ⟨h1, hh1⟩
    rcases hp2 with ⟨h2, hh2⟩
    rcases hd.1 p with h | h <;> simp_all
  have hunion : (ρ₁.union ρ₂ hd.consistent).dom = ρ₁.dom ∪ ρ₂.dom := by
    ext p
    simp only [mem_dom_iff, mem_union, union_toFun_eq_some_iff]
    exact exists_or
  rw [card, hunion, Finset.card_union_of_disjoint hdisj, card, card]

/-! ## Counting partial matchings `matchings m ℓ` -/

/-- All partial matchings on `m + 1` pigeons and `m` holes of size `k`. -/
@[expose] def matchingsOfSize (m k : ℕ) : Finset (PMatch m) :=
  univ.filter fun ρ => ρ.card = k

/-- All partial matchings on `m + 1` pigeons and `m` holes leaving `ℓ` free holes. -/
@[expose] def matchings (m ℓ : ℕ) : Finset (PMatch m) :=
  univ.filter fun ρ => ρ.card + ℓ = m

theorem matchings_eq_matchingsOfSize (m ℓ : ℕ) (hℓ : ℓ ≤ m) :
    matchings m ℓ = matchingsOfSize m (m - ℓ) := by
  ext ρ
  simp only [matchings, matchingsOfSize, mem_filter, mem_univ, true_and]
  omega

/-- Exact double-counting recurrence:
`#(matchingsOfSize m (k + 1)) * (k + 1) = #(matchingsOfSize m k) * (m + 1 - k) * (m - k)`. -/
theorem card_matchingsOfSize_succ (m k : ℕ) :
    (matchingsOfSize m (k + 1)).card * (k + 1) =
      (matchingsOfSize m k).card * ((m + 1 - k) * (m - k)) := by
  let S₁ : Finset (PMatch m × Fin (m + 1) × Fin m) :=
    (matchingsOfSize m k).biUnion fun ρ =>
      (ρ.freePigeons ×ˢ ρ.freeHoles).map
        ⟨fun ph => (ρ, ph), fun _ _ h => (Prod.mk.inj h).2⟩
  let S₂ : Finset (PMatch m × Fin (m + 1)) :=
    (matchingsOfSize m (k + 1)).biUnion fun ρ' =>
      ρ'.dom.map ⟨fun p => (ρ', p), fun _ _ h => (Prod.mk.inj h).2⟩
  have hcard1 : S₁.card = (matchingsOfSize m k).card * ((m + 1 - k) * (m - k)) := by
    rw [Finset.card_biUnion]
    · trans ∑ ρ ∈ matchingsOfSize m k, (m + 1 - k) * (m - k)
      · refine Finset.sum_congr rfl fun ρ hρ => ?_
        have hρk : ρ.card = k := (Finset.mem_filter.mp hρ).2
        rw [Finset.card_map, Finset.card_product, ρ.card_freePigeons, ρ.card_freeHoles, hρk]
      · simp
    · intro ρ₁ _ ρ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  have hcard2 : S₂.card = (matchingsOfSize m (k + 1)).card * (k + 1) := by
    rw [Finset.card_biUnion]
    · trans ∑ ρ' ∈ matchingsOfSize m (k + 1), (k + 1)
      · refine Finset.sum_congr rfl fun ρ' hρ' => ?_
        have hρk : ρ'.card = k + 1 := (Finset.mem_filter.mp hρ').2
        rw [Finset.card_map]
        exact hρk
      · simp
    · intro ρ₁ _ ρ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  rw [← hcard1, ← hcard2]
  symm
  refine Finset.card_bij
    (fun x hx =>
      have hmem : x.1 ∈ matchingsOfSize m k ∧ x.2.1 ∈ x.1.freePigeons ∧ x.2.2 ∈ x.1.freeHoles := by
        simp only [S₁, Finset.mem_biUnion, Finset.mem_map, Finset.mem_product] at hx
        rcases hx with ⟨ρ, hρ, ⟨p, h⟩, ⟨hp, hh⟩, hEq⟩
        cases hEq
        exact ⟨hρ, hp, hh⟩
      (x.1.insert x.2.1 x.2.2 ((mem_freeHoles_iff x.1 x.2.2).mp hmem.2.2), x.2.1)) ?_ ?_ ?_
  · intro x hx
    simp only [S₁, Finset.mem_biUnion, Finset.mem_map, Finset.mem_product] at hx
    rcases hx with ⟨ρ, hρ, ⟨p, h⟩, ⟨hp, hh⟩, rfl⟩
    have hρk : ρ.card = k := (Finset.mem_filter.mp hρ).2
    have hp_none : ρ.toFun p = none := (mem_freePigeons_iff ρ p).mp hp
    have hh_none : ρ.inv h = none := (mem_freeHoles_iff ρ h).mp hh
    simp only [S₂, Finset.mem_biUnion, Finset.mem_map]
    refine ⟨ρ.insert p h hh_none, ?_, p, ?_, rfl⟩
    · simp only [matchingsOfSize, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [card_insert ρ p h hp_none hh_none, hρk]
    · rw [mem_dom_iff]
      exact ⟨h, by simp [PMatch.insert]⟩
  · intro x₁ hx₁ x₂ hx₂ hEq
    simp only [S₁, Finset.mem_biUnion, Finset.mem_map, Finset.mem_product] at hx₁ hx₂
    rcases hx₁ with ⟨ρa, _, ⟨pa, ha⟩, ⟨hp₁, hh₁⟩, rfl⟩
    rcases hx₂ with ⟨ρb, _, ⟨pb, hb⟩, ⟨hp₂, hh₂⟩, rfl⟩
    have hp1n : ρa.toFun pa = none := (mem_freePigeons_iff ρa pa).mp hp₁
    have hp2n : ρb.toFun pb = none := (mem_freePigeons_iff ρb pb).mp hp₂
    have hh1n : ρa.inv ha = none := (mem_freeHoles_iff ρa ha).mp hh₁
    have hh2n : ρb.inv hb = none := (mem_freeHoles_iff ρb hb).mp hh₂
    have hpeq : pa = pb := (Prod.mk.inj hEq).2
    subst hpeq
    have hρins : ρa.insert pa ha hh1n = ρb.insert pa hb hh2n := (Prod.mk.inj hEq).1
    have hheq : ha = hb := by
      have := congrArg (fun ρ => ρ.toFun pa) hρins
      simpa [PMatch.insert] using this
    subst hheq
    have hρeq : ρa = ρb := by
      rw [← erase_insert ρa pa ha hp1n hh1n, hρins, erase_insert ρb pa ha hp2n hh2n]
    rw [hρeq]
  · intro y hy
    simp only [S₂, Finset.mem_biUnion, Finset.mem_map] at hy
    rcases hy with ⟨ρ', hρ', p, hp, rfl⟩
    have hρk : ρ'.card = k + 1 := (Finset.mem_filter.mp hρ').2
    rw [mem_dom_iff] at hp
    rcases hp with ⟨h, hh⟩
    refine ⟨(ρ'.erase p, p, h), ?_, ?_⟩
    · simp only [S₁, Finset.mem_biUnion, Finset.mem_map, Finset.mem_product]
      refine ⟨ρ'.erase p, ?_, (p, h), ⟨?_, ?_⟩, rfl⟩
      · simp only [matchingsOfSize, Finset.mem_filter, Finset.mem_univ, true_and]
        have := card_erase ρ' p h hh
        omega
      · simp [mem_freePigeons_iff, erase]
      · rw [mem_freeHoles_iff, inv_eq_none_iff]
        intro p' hp'
        by_cases hpp : p' = p
        · simp [erase, hpp] at hp'
        · simp only [erase, hpp, ↓reduceIte] at hp'
          exact hpp (ρ'.inj p' p h hp' hh)
    · exact Prod.ext (insert_erase ρ' p h hh) rfl

/-- Exact one-step counting identity for `matchings m ℓ`:
`#(matchings m (ℓ - 1)) * (m - ℓ + 1) = #(matchings m ℓ) * ((ℓ + 1) * ℓ)`. -/
theorem card_matchings_pred (m ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m) :
    (matchings m (ℓ - 1)).card * (m - ℓ + 1) = (matchings m ℓ).card * ((ℓ + 1) * ℓ) := by
  rw [matchings_eq_matchingsOfSize m (ℓ - 1) (by omega),
    matchings_eq_matchingsOfSize m ℓ hℓm]
  have heq : m - (ℓ - 1) = (m - ℓ) + 1 := by omega
  rw [heq]
  have h := card_matchingsOfSize_succ m (m - ℓ)
  have h1 : m + 1 - (m - ℓ) = ℓ + 1 := by omega
  have h2 : m - (m - ℓ) = ℓ := by omega
  rw [h1, h2] at h
  exact h

/-- Multi-step matching counting ratio inequality (in pure `ℕ`, zero division):
for `b ≤ ℓ ≤ m`,
`#(matchings m (ℓ - b)) * (m - ℓ + 1) ^ b ≤ #(matchings m ℓ) * (ℓ * (ℓ + 1)) ^ b`. -/
theorem card_matchings_sub_mul_le (m ℓ b : ℕ) (hb : b ≤ ℓ) (hℓm : ℓ ≤ m) :
    (matchings m (ℓ - b)).card * (m - ℓ + 1) ^ b ≤
      (matchings m ℓ).card * (ℓ * (ℓ + 1)) ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hb' : b ≤ ℓ := by omega
    have hℓb1 : 1 ≤ ℓ - b := by omega
    have hℓbm : ℓ - b ≤ m := by omega
    have hstep := card_matchings_pred m (ℓ - b) hℓb1 hℓbm
    have hsub : ℓ - (b + 1) = (ℓ - b) - 1 := by omega
    rw [hsub, pow_succ, pow_succ]
    have hmono1 : m - ℓ + 1 ≤ m - (ℓ - b) + 1 := by omega
    have hmono2 : (ℓ - b + 1) * (ℓ - b) ≤ ℓ * (ℓ + 1) := by
      have : ℓ - b ≤ ℓ := Nat.sub_le _ _
      nlinarith
    calc (matchings m ((ℓ - b) - 1)).card * ((m - ℓ + 1) ^ b * (m - ℓ + 1))
        = ((matchings m ((ℓ - b) - 1)).card * (m - ℓ + 1)) * (m - ℓ + 1) ^ b := by ring
      _ ≤ ((matchings m ((ℓ - b) - 1)).card * (m - (ℓ - b) + 1)) * (m - ℓ + 1) ^ b :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmono1)
      _ = ((matchings m (ℓ - b)).card * ((ℓ - b + 1) * (ℓ - b))) * (m - ℓ + 1) ^ b := by
          rw [hstep]
      _ = ((matchings m (ℓ - b)).card * (m - ℓ + 1) ^ b) * ((ℓ - b + 1) * (ℓ - b)) := by ring
      _ ≤ ((matchings m ℓ).card * (ℓ * (ℓ + 1)) ^ b) * (ℓ * (ℓ + 1)) :=
          Nat.mul_le_mul (ih hb') hmono2
      _ = (matchings m ℓ).card * ((ℓ * (ℓ + 1)) ^ b * (ℓ * (ℓ + 1))) := by ring

theorem card_matchings_pos (m ℓ : ℕ) (hℓm : ℓ ≤ m) : 0 < (matchings m ℓ).card := by
  rw [matchings_eq_matchingsOfSize m ℓ hℓm]
  generalize hk : m - ℓ = k
  have hkm : k ≤ m := by omega
  clear hk hℓm
  induction k with
  | zero =>
    refine Finset.card_pos.mpr ⟨empty, ?_⟩
    simp [matchingsOfSize, card, dom, empty]
  | succ k ih =>
    have hpos := ih (by omega)
    have hrec := card_matchingsOfSize_succ m k
    have h1 : 0 < m + 1 - k := by omega
    have h2 : 0 < m - k := by omega
    have hprod : 0 < (matchingsOfSize m k).card * ((m + 1 - k) * (m - k)) :=
      Nat.mul_pos hpos (Nat.mul_pos h1 h2)
    rw [← hrec] at hprod
    exact Nat.pos_of_mul_pos_right hprod

/-! ## PHP decision trees -/

/-- A PHP decision tree over `m + 1` pigeons and `m` holes. Each internal node queries either
a pigeon (branching over all holes) or a hole (branching over all pigeons). -/
inductive PHPTree (m : ℕ) : Type
  | leaf (b : Bool) : PHPTree m
  | queryPigeon (p : Fin (m + 1)) (ch : Fin m → PHPTree m) : PHPTree m
  | queryHole (h : Fin m) (ch : Fin (m + 1) → PHPTree m) : PHPTree m

namespace PHPTree

/-- Depth (maximum number of queries along any branch) of a PHP decision tree. -/
@[expose] def depth {m : ℕ} : PHPTree m → ℕ
  | leaf _ => 0
  | queryPigeon _ ch => 1 + (univ.sup fun h => (ch h).depth)
  | queryHole _ ch => 1 + (univ.sup fun p => (ch p).depth)

theorem depth_leaf {m : ℕ} (b : Bool) : (leaf (m := m) b).depth = 0 := rfl

theorem depth_queryPigeon {m : ℕ} (p : Fin (m + 1)) (ch : Fin m → PHPTree m) :
    (queryPigeon p ch).depth = 1 + (univ.sup fun h => (ch h).depth) := rfl

theorem depth_queryHole {m : ℕ} (h : Fin m) (ch : Fin (m + 1) → PHPTree m) :
    (queryHole h ch).depth = 1 + (univ.sup fun p => (ch p).depth) := rfl

/-- Negate all leaf labels of a PHP decision tree. -/
@[expose] def neg {m : ℕ} : PHPTree m → PHPTree m
  | leaf b => leaf (!b)
  | queryPigeon p ch => queryPigeon p fun h => (ch h).neg
  | queryHole h ch => queryHole h fun p => (ch p).neg

theorem neg_leaf {m : ℕ} (b : Bool) : (leaf (m := m) b).neg = leaf (!b) := rfl

theorem neg_queryPigeon {m : ℕ} (p : Fin (m + 1)) (ch : Fin m → PHPTree m) :
    (queryPigeon p ch).neg = queryPigeon p fun h => (ch h).neg := rfl

theorem neg_queryHole {m : ℕ} (h : Fin m) (ch : Fin (m + 1) → PHPTree m) :
    (queryHole h ch).neg = queryHole h fun p => (ch p).neg := rfl

@[simp] theorem depth_neg {m : ℕ} (T : PHPTree m) : T.neg.depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | queryPigeon _ _ ih => simp [neg, depth, ih]
  | queryHole _ _ ih => simp [neg, depth, ih]

@[simp] theorem neg_neg {m : ℕ} (T : PHPTree m) : T.neg.neg = T := by
  induction T with
  | leaf b => cases b <;> rfl
  | queryPigeon _ _ ih => simp [neg, ih]
  | queryHole _ _ ih => simp [neg, ih]

/-- Restrict a PHP decision tree by a partial matching `σ`: whenever a queried pigeon or hole is
already matched by `σ`, immediately follow that unique child. -/
@[expose] def restrict {m : ℕ} (σ : PMatch m) : PHPTree m → PHPTree m
  | leaf b => leaf b
  | queryPigeon p ch =>
    match σ.toFun p with
    | some h => (ch h).restrict σ
    | none => queryPigeon p fun h => (ch h).restrict σ
  | queryHole h ch =>
    match σ.inv h with
    | some p => (ch p).restrict σ
    | none => queryHole h fun p => (ch p).restrict σ

theorem depth_restrict_le {m : ℕ} (σ : PMatch m) (T : PHPTree m) :
    (T.restrict σ).depth ≤ T.depth := by
  induction T with
  | leaf _ => exact le_rfl
  | queryPigeon p ch ih =>
    simp only [restrict, depth]
    cases h : σ.toFun p with
    | some v =>
      exact le_trans (ih v) (le_trans (Finset.le_sup (f := fun x => (ch x).depth) (mem_univ v))
        (Nat.le_add_left _ 1))
    | none =>
      simp only [depth]
      exact Nat.add_le_add_left (Finset.sup_le fun v _ =>
        le_trans (ih v) (Finset.le_sup (f := fun x => (ch x).depth) (mem_univ v))) 1
  | queryHole h ch ih =>
    simp only [restrict, depth]
    cases hp : σ.inv h with
    | some v =>
      exact le_trans (ih v) (le_trans (Finset.le_sup (f := fun x => (ch x).depth) (mem_univ v))
        (Nat.le_add_left _ 1))
    | none =>
      simp only [depth]
      exact Nat.add_le_add_left (Finset.sup_le fun v _ =>
        le_trans (ih v) (Finset.le_sup (f := fun x => (ch x).depth) (mem_univ v))) 1

theorem neg_restrict {m : ℕ} (σ : PMatch m) (T : PHPTree m) :
    (T.restrict σ).neg = T.neg.restrict σ := by
  induction T with
  | leaf _ => rfl
  | queryPigeon p ch ih =>
    simp only [restrict, neg]
    cases σ.toFun p <;> simp [neg, ih]
  | queryHole h ch ih =>
    simp only [restrict, neg]
    cases σ.inv h <;> simp [neg, ih]

/-- `ReachesLeaf T τ b` means the partial matching `τ` follows a root-to-leaf path in `T` ending
at a leaf labeled `b`. -/
inductive ReachesLeaf {m : ℕ} : PHPTree m → PMatch m → Bool → Prop
  | leaf {b : Bool} {τ : PMatch m} : ReachesLeaf (PHPTree.leaf b) τ b
  | queryPigeon {p : Fin (m + 1)} {ch : Fin m → PHPTree m} {τ : PMatch m} {h : Fin m} {b : Bool} :
      τ.toFun p = some h → ReachesLeaf (ch h) τ b → ReachesLeaf (queryPigeon p ch) τ b
  | queryHole {h : Fin m} {ch : Fin (m + 1) → PHPTree m} {τ : PMatch m} {p : Fin (m + 1)}
      {b : Bool} :
      τ.toFun p = some h → ReachesLeaf (ch p) τ b → ReachesLeaf (queryHole h ch) τ b

theorem ReachesLeaf.mono {m : ℕ} {T : PHPTree m} {τ τ' : PMatch m} {b : Bool}
    (h : T.ReachesLeaf τ b) (hext : τ'.Extends τ) : T.ReachesLeaf τ' b := by
  induction h with
  | leaf => exact .leaf
  | queryPigeon hp _ ih => exact .queryPigeon (hext _ _ hp) (ih hext)
  | queryHole hp _ ih => exact .queryHole (hext _ _ hp) (ih hext)

theorem ReachesLeaf.unique {m : ℕ} {T : PHPTree m} {τ : PMatch m} {b₁ b₂ : Bool}
    (h1 : T.ReachesLeaf τ b₁) (h2 : T.ReachesLeaf τ b₂) : b₁ = b₂ := by
  induction h1 with
  | leaf => cases h2; rfl
  | queryPigeon hp _ ih =>
    cases h2 with
    | queryPigeon hp' h2' =>
      have hh : _ = _ := Option.some.inj (hp.symm.trans hp')
      subst hh
      exact ih h2'
  | @queryHole h ch τ₀ p _ hp _ ih =>
    cases h2 with
    | queryHole hp' h2' =>
      have hp_eq := τ₀.inj _ _ _ hp hp'
      subst hp_eq
      exact ih h2'

theorem ReachesLeaf.neg_iff {m : ℕ} {T : PHPTree m} {τ : PMatch m} {b : Bool} :
    T.neg.ReachesLeaf τ b ↔ T.ReachesLeaf τ (!b) := by
  induction T generalizing b with
  | leaf b' =>
    constructor
    · intro h; cases h; simp [ReachesLeaf.leaf]
    · intro h; cases h; cases b <;> exact ReachesLeaf.leaf
  | queryPigeon p ch ih =>
    constructor
    · intro h; cases h with | queryPigeon hp h' => exact .queryPigeon hp ((ih _).mp h')
    · intro h; cases h with | queryPigeon hp h' => exact .queryPigeon hp ((ih _).mpr h')
  | queryHole h ch ih =>
    constructor
    · intro h1; cases h1 with | queryHole hp h' => exact .queryHole hp ((ih _).mp h')
    · intro h1; cases h1 with | queryHole hp h' => exact .queryHole hp ((ih _).mpr h')

theorem ReachesLeaf.restrict_iff {m : ℕ} {σ τ : PMatch m} (hext : τ.Extends σ)
    {T : PHPTree m} {b : Bool} :
    (T.restrict σ).ReachesLeaf τ b ↔ T.ReachesLeaf τ b := by
  induction T with
  | leaf b' =>
    constructor <;> (intro h; cases h; exact .leaf)
  | queryPigeon p ch ih =>
    simp only [restrict]
    cases hp : σ.toFun p with
    | some h =>
      rw [ih h]
      constructor
      · intro h1; exact .queryPigeon (hext p h hp) h1
      · intro h1
        cases h1 with
        | queryPigeon hp' h1' =>
          have hEq : h = _ := Option.some.inj ((hext p h hp).symm.trans hp')
          subst hEq; exact h1'
    | none =>
      constructor
      · intro h1; cases h1 with | queryPigeon hp' h1' => exact .queryPigeon hp' ((ih _).mp h1')
      · intro h1; cases h1 with | queryPigeon hp' h1' => exact .queryPigeon hp' ((ih _).mpr h1')
  | queryHole h ch ih =>
    simp only [restrict]
    cases hh : σ.inv h with
    | some p =>
      rw [ih p]
      have hph : τ.toFun p = some h := hext p h ((σ.inv_eq_some_iff p h).mp hh)
      constructor
      · intro h1; exact .queryHole hph h1
      · intro h1
        cases h1 with
        | queryHole hp' h1' =>
          have hEq : p = _ := τ.inj _ _ h hph hp'
          subst hEq; exact h1'
    | none =>
      constructor
      · intro h1; cases h1 with | queryHole hp' h1' => exact .queryHole hp' ((ih _).mp h1')
      · intro h1; cases h1 with | queryHole hp' h1' => exact .queryHole hp' ((ih _).mpr h1')

/-- Follow any valid branch of `T` starting from a partial matching `ρ`, adding at most `T.depth`
edges, provided `ρ` has at least `T.depth` free holes. -/
theorem exists_reachesLeaf_ext {m : ℕ} (T : PHPTree m) (ρ : PMatch m)
    (hfree : T.depth ≤ m - ρ.card) :
    ∃ (τ : PMatch m) (b : Bool), τ.Extends ρ ∧ τ.card ≤ ρ.card + T.depth ∧ T.ReachesLeaf τ b := by
  induction T generalizing ρ with
  | leaf b =>
    exact ⟨ρ, b, PMatch.Extends.refl ρ, by simp [depth], .leaf⟩
  | queryPigeon p ch ih =>
    have hdepth : ∀ h, (ch h).depth + 1 ≤ (queryPigeon p ch).depth := fun h => by
      simp only [depth]
      have := Finset.le_sup (f := fun x => (ch x).depth) (mem_univ h)
      omega
    cases hp : ρ.toFun p with
    | some h =>
      obtain ⟨τ, b, hext, hcard, hreach⟩ := ih h ρ (by have := hdepth h; omega)
      exact ⟨τ, b, hext, by have := hdepth h; omega, .queryPigeon (hext p h hp) hreach⟩
    | none =>
      have hpos : 0 < ρ.freeHoles.card := by
        rw [ρ.card_freeHoles]
        have : 1 ≤ (queryPigeon p ch).depth := by simp [depth]
        omega
      obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
      have hh_none : ρ.inv h = none := (PMatch.mem_freeHoles_iff ρ h).mp hh
      let ρ' := ρ.insert p h hh_none
      have hcard' : ρ'.card = ρ.card + 1 := PMatch.card_insert ρ p h hp hh_none
      have hext' : ρ'.Extends ρ := PMatch.Extends.insert ρ p h hp hh_none
      have hfree' : (ch h).depth ≤ m - ρ'.card := by
        have := hdepth h
        rw [hcard']
        omega
      obtain ⟨τ, b, hext, hcard, hreach⟩ := ih h ρ' hfree'
      have hτp : τ.toFun p = some h := hext p h (by simp [ρ', PMatch.insert])
      exact ⟨τ, b, hext.trans hext', by have := hdepth h; rw [hcard'] at hcard; omega,
        .queryPigeon hτp hreach⟩
  | queryHole h ch ih =>
    have hdepth : ∀ p, (ch p).depth + 1 ≤ (queryHole h ch).depth := fun p => by
      simp only [depth]
      have := Finset.le_sup (f := fun x => (ch x).depth) (mem_univ p)
      omega
    cases hh : ρ.inv h with
    | some p =>
      have hph : ρ.toFun p = some h := (ρ.inv_eq_some_iff p h).mp hh
      obtain ⟨τ, b, hext, hcard, hreach⟩ := ih p ρ (by have := hdepth p; omega)
      exact ⟨τ, b, hext, by have := hdepth p; omega, .queryHole (hext p h hph) hreach⟩
    | none =>
      have hpos : 0 < ρ.freePigeons.card := by
        rw [ρ.card_freePigeons]
        have : 1 ≤ (queryHole h ch).depth := by simp [depth]
        omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      have hp_none : ρ.toFun p = none := (PMatch.mem_freePigeons_iff ρ p).mp hp
      let ρ' := ρ.insert p h hh
      have hcard' : ρ'.card = ρ.card + 1 := PMatch.card_insert ρ p h hp_none hh
      have hext' : ρ'.Extends ρ := PMatch.Extends.insert ρ p h hp_none hh
      have hfree' : (ch p).depth ≤ m - ρ'.card := by
        have := hdepth p
        rw [hcard']
        omega
      obtain ⟨τ, b, hext, hcard, hreach⟩ := ih p ρ' hfree'
      have hτp : τ.toFun p = some h := hext p h (by simp [ρ', PMatch.insert])
      exact ⟨τ, b, hext.trans hext', by have := hdepth p; rw [hcard'] at hcard; omega,
        .queryHole hτp hreach⟩

/-- Collect all minimal partial matchings (of size `≤ T.depth`) reaching a `true` leaf of `T`
starting from accumulated branch `π`. -/
@[expose] def trueBranchesAux {m : ℕ} : PHPTree m → PMatch m → List (PMatch m)
  | leaf true, π => [π]
  | leaf false, _ => []
  | queryPigeon p ch, π =>
    match π.toFun p with
    | some h => (ch h).trueBranchesAux π
    | none =>
      (List.finRange m).flatMap fun h =>
        if hh : π.inv h = none then (ch h).trueBranchesAux (π.insert p h hh)
        else []
  | queryHole h ch, π =>
    match hh : π.inv h with
    | some p => (ch p).trueBranchesAux π
    | none =>
      (List.finRange (m + 1)).flatMap fun p =>
        if _ : π.toFun p = none then (ch p).trueBranchesAux (π.insert p h hh)
        else []

/-- All minimal partial matchings reaching a `true` leaf of `T`. -/
@[expose] def trueBranches {m : ℕ} (T : PHPTree m) : List (PMatch m) :=
  T.trueBranchesAux PMatch.empty

theorem extends_of_mem_trueBranchesAux {m : ℕ} (T : PHPTree m) (π π' : PMatch m)
    (hmem : π' ∈ T.trueBranchesAux π) : π'.Extends π := by
  induction T generalizing π with
  | leaf b =>
    cases b with
    | true =>
      simp only [trueBranchesAux, List.mem_singleton] at hmem
      subst hmem; exact PMatch.Extends.refl _
    | false => simp [trueBranchesAux] at hmem
  | queryPigeon p ch ih =>
    simp only [trueBranchesAux] at hmem
    split at hmem
    · exact ih _ π hmem
    · rename_i hp
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨h, _, hmem'⟩
      split_ifs at hmem' with hh
      · exact (ih h _ hmem').trans (PMatch.Extends.insert π p h hp hh)
      · simp at hmem'
  | queryHole h ch ih =>
    simp only [trueBranchesAux] at hmem
    split at hmem
    · exact ih _ π hmem
    · rename_i hh
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨p, _, hmem'⟩
      split_ifs at hmem' with hp
      · exact (ih p _ hmem').trans (PMatch.Extends.insert π p h hp hh)
      · simp at hmem'

theorem card_le_of_mem_trueBranchesAux {m : ℕ} (T : PHPTree m) (π π' : PMatch m)
    (hmem : π' ∈ T.trueBranchesAux π) : π'.card ≤ π.card + T.depth := by
  induction T generalizing π with
  | leaf b =>
    cases b with
    | true =>
      simp only [trueBranchesAux, List.mem_singleton] at hmem
      subst hmem
      simp [depth]
    | false =>
      simp [trueBranchesAux] at hmem
  | queryPigeon p ch ih =>
    have hdepth : ∀ h, (ch h).depth + 1 ≤ (queryPigeon p ch).depth := fun h => by
      simp only [depth]
      have := Finset.le_sup (f := fun x => (ch x).depth) (mem_univ h)
      omega
    simp only [trueBranchesAux] at hmem
    split at hmem
    · rename_i h _
      have := ih h π hmem; have := hdepth h; omega
    · rename_i hp
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨h, _, hmem'⟩
      split_ifs at hmem' with hh
      · have h1 := ih h (π.insert p h hh) hmem'
        rw [PMatch.card_insert π p h hp hh] at h1
        have := hdepth h
        omega
      · simp at hmem'
  | queryHole h ch ih =>
    have hdepth : ∀ p, (ch p).depth + 1 ≤ (queryHole h ch).depth := fun p => by
      simp only [depth]
      have := Finset.le_sup (f := fun x => (ch x).depth) (mem_univ p)
      omega
    simp only [trueBranchesAux] at hmem
    split at hmem
    · rename_i p _
      have := ih p π hmem; have := hdepth p; omega
    · rename_i hh
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨p, _, hmem'⟩
      split_ifs at hmem' with hp
      · have h1 := ih p (π.insert p h hh) hmem'
        rw [PMatch.card_insert π p h hp hh] at h1
        have := hdepth p
        omega
      · simp at hmem'

theorem card_le_depth_of_mem_trueBranches {m : ℕ} {T : PHPTree m} {π : PMatch m}
    (hmem : π ∈ T.trueBranches) : π.card ≤ T.depth := by
  have h := card_le_of_mem_trueBranchesAux T PMatch.empty π hmem
  have hempty : (PMatch.empty (m := m)).card = 0 := by simp [PMatch.card, PMatch.dom, PMatch.empty]
  omega

theorem reachesLeaf_true_iff_exists_trueBranchesAux {m : ℕ} (T : PHPTree m) (π τ : PMatch m)
    (hext : τ.Extends π) :
    T.ReachesLeaf τ true ↔ ∃ π' ∈ T.trueBranchesAux π, τ.Extends π' := by
  induction T generalizing π with
  | leaf b =>
    cases b with
    | true =>
      simp only [trueBranchesAux, List.mem_singleton, exists_eq_left]
      exact ⟨fun _ => hext, fun _ => .leaf⟩
    | false =>
      simp only [trueBranchesAux, List.not_mem_nil, false_and, exists_false, iff_false]
      intro h; cases h
  | queryPigeon p ch ih =>
    simp only [trueBranchesAux]
    split
    · rename_i h hp
      constructor
      · intro hr
        cases hr with
        | queryPigeon hp' hr' =>
          have hEq : h = _ := Option.some.inj ((hext p h hp).symm.trans hp')
          subst hEq; exact (ih h π hext).mp hr'
      · intro hr
        exact .queryPigeon (hext p h hp) ((ih h π hext).mpr hr)
    · rename_i hp
      constructor
      · intro hr
        cases hr with
        | queryPigeon hp' hr' =>
          rename_i h
          have hh : π.inv h = none := by
            rw [PMatch.inv_eq_none_iff]
            intro p' hp''
            have hpeq : p' = p := τ.inj p' p h (hext p' h hp'') hp'
            subst hpeq
            rw [hp] at hp''
            simp at hp''
          have hext' : τ.Extends (π.insert p h hh) := by
            intro p' h' hp''
            by_cases hpp : p' = p
            · subst hpp; simp only [PMatch.insert, ↓reduceIte] at hp''
              have := Option.some.inj hp''; subst this; exact hp'
            · simp only [PMatch.insert, hpp, ↓reduceIte] at hp''
              exact hext p' h' hp''
          obtain ⟨π', hmem', hext''⟩ := (ih h (π.insert p h hh) hext').mp hr'
          refine ⟨π', ?_, hext''⟩
          rw [List.mem_flatMap]
          exact ⟨h, List.mem_finRange h, by simp [hh, hmem']⟩
      · rintro ⟨π', hmem, hext'⟩
        rw [List.mem_flatMap] at hmem
        rcases hmem with ⟨h, _, hmem'⟩
        split_ifs at hmem' with hh
        · have hext_ins : τ.Extends (π.insert p h hh) :=
            hext'.trans (extends_of_mem_trueBranchesAux (ch h) (π.insert p h hh) π' hmem')
          have hτp : τ.toFun p = some h := hext_ins p h (by simp [PMatch.insert])
          exact .queryPigeon hτp ((ih h (π.insert p h hh) hext_ins).mpr ⟨π', hmem', hext'⟩)
        · simp at hmem'
  | queryHole h ch ih =>
    simp only [trueBranchesAux]
    split
    · rename_i p hh
      have hph : τ.toFun p = some h := hext p h ((π.inv_eq_some_iff p h).mp hh)
      constructor
      · intro hr
        cases hr with
        | queryHole hp' hr' =>
          have hEq : p = _ := τ.inj p _ h hph hp'
          subst hEq; exact (ih p π hext).mp hr'
      · intro hr
        exact .queryHole hph ((ih p π hext).mpr hr)
    · rename_i hh
      constructor
      · intro hr
        cases hr with
        | queryHole hp' hr' =>
          rename_i p
          have hp : π.toFun p = none := by
            cases hpp : π.toFun p with
            | none => rfl
            | some h' =>
              have hEq : h' = h := Option.some.inj ((hext p h' hpp).symm.trans hp')
              subst hEq
              exact False.elim ((π.inv_eq_none_iff h').mp hh p hpp)
          have hext' : τ.Extends (π.insert p h hh) := by
            intro p' h' hp''
            by_cases hpp : p' = p
            · subst hpp; simp only [PMatch.insert, ↓reduceIte] at hp''
              have := Option.some.inj hp''; subst this; exact hp'
            · simp only [PMatch.insert, hpp, ↓reduceIte] at hp''
              exact hext p' h' hp''
          obtain ⟨π', hmem', hext''⟩ := (ih p (π.insert p h hh) hext').mp hr'
          refine ⟨π', ?_, hext''⟩
          rw [List.mem_flatMap]
          exact ⟨p, List.mem_finRange p, by simp [hp, hmem']⟩
      · rintro ⟨π', hmem, hext'⟩
        rw [List.mem_flatMap] at hmem
        rcases hmem with ⟨p, _, hmem'⟩
        split_ifs at hmem' with hp
        · have hext_ins : τ.Extends (π.insert p h hh) :=
            hext'.trans (extends_of_mem_trueBranchesAux (ch p) (π.insert p h hh) π' hmem')
          have hτp : τ.toFun p = some h := hext_ins p h (by simp [PMatch.insert])
          exact .queryHole hτp ((ih p (π.insert p h hh) hext_ins).mpr ⟨π', hmem', hext'⟩)
        · simp at hmem'

theorem reachesLeaf_true_iff_exists_trueBranches {m : ℕ} (T : PHPTree m) (τ : PMatch m) :
    T.ReachesLeaf τ true ↔ ∃ π ∈ T.trueBranches, τ.Extends π :=
  reachesLeaf_true_iff_exists_trueBranchesAux T PMatch.empty τ (PMatch.Extends.empty τ)

end PHPTree

end PMatch

end Papers.arxiv_2504_03320
