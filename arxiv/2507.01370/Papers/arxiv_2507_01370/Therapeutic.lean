module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David C. Norris, "Dose-Escalation Trial
   Protocols that Extend Naturally to Admit Titration", arXiv:2507.01370,
   https://arxiv.org/abs/2507.01370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01370.DoseMonotone

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Therapeutic Intent and Graded Safety Preorders `⪯_r`

This module formalizes Sections 3.2 and 3.3 of David C. Norris,
*Dose-Escalation Trial Protocols that Extend Naturally to Admit Titration*
(`arXiv:2507.01370`, `escatology.tex`):

1. **Therapeutic intent**: `StepTherapeutic` (`bal` and `exch`),
   `StepOne`, `leOne`, and `IsTherapeutic`.
2. **Graded balance relations and nested preorders `⪯_r`**: `StepBal D r`,
`leZero_or_balR_step_down`,
   `leZero_or_balR_implies_bal1`, `StepR D r`, `leR D r`, `leR_mono`, `TallySpace D r`,
   strict nestedness `Q₀ ⊊ Q₁ ⊊ Q₂ ⊊ ⋯`, and induced braided strong monoidal inclusion functors.

## Main declarations

- `Papers.arxiv_2507_01370.StepTherapeutic`, `Papers.arxiv_2507_01370.StepOne`,
  `Papers.arxiv_2507_01370.leOne`, `Papers.arxiv_2507_01370.IsTherapeutic`,
  `Papers.arxiv_2507_01370.StepBal`, `Papers.arxiv_2507_01370.leZero_or_balR_implies_bal1`,
  `Papers.arxiv_2507_01370.stepBal_two_not_implies_stepBal_one`.
- `Papers.arxiv_2507_01370.StepR`, `Papers.arxiv_2507_01370.leR`,
  `Papers.arxiv_2507_01370.leR_mono`, `Papers.arxiv_2507_01370.TallySpace`,
  `Papers.arxiv_2507_01370.TallySpace.stepEmbed`,
  `Papers.arxiv_2507_01370.TallySpace.zeroToOne`,
  `Papers.arxiv_2507_01370.exch_separates_leZero_leOne`,
  `Papers.arxiv_2507_01370.balRat_succ_separates_leR`.

## Source correspondence

- `escatology.tex`:
  - Section 3.2:
    `StepTherapeutic`, `StepOne`, `leOne`, `IsTherapeutic`.
  - Section 3.3:
    `StepBal`, `leZero_or_balR_implies_bal1`, `stepBal_two_not_implies_stepBal_one`,
    `StepR`, `leR`, `leR_mono`, `TallySpace`, `TallySpace.stepEmbed`, `TallySpace.zeroToOne`.

## Formalization Notes

- In `\label{rimplies}`, `escatology.tex` states `q ⪯_{bal_r} q' ⇒ q ⪯_{bal} q'`, whereas
  the proof uses `⪯₀` arrows (`tol₁` and `titro`) to pass from `bal_r` to `bal₁`; without `⪯₀`,
  `StepBal 1 2` does not imply `StepBal 1 1` (`stepBal_two_not_implies_stepBal_one`), while
  adjoining `StepBal D r` to `⪯₀` yields `bal₁` (`leZero_or_balR_implies_bal1`).
-/

@[expose] public section

namespace Papers.arxiv_2507_01370

private theorem reflTransGen_mono {α : Type*} {r s : α → α → Prop}
    (h : ∀ {x y}, r x y → s x y) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen s a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (h hstep)

/-! ### 1. Therapeutic Intent and Nested Preorders `⪯_r` -/

section Therapeutic

/-- Additional atomic generating steps expressing therapeutic intent:
- `bal`: a `1/2` balance at the highest dose `D - 1` is no safer than `0/0`;
- `exch`: observing `(1/1, 0/1)` at doses `j < k` is no safer than `(0/1, 1/1)`. -/
inductive StepTherapeutic (D : ℕ) [NeZero D] : (Fin D → Tally) → (Fin D → Tally) → Prop
  | bal (b : Fin D → Tally) :
      StepTherapeutic D
        (b + singleTally ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ (Tally.balRat 1))
        b
  | exch (b : Fin D → Tally) (j k : Fin D) (hjk : j < k) :
      StepTherapeutic D
        (b + pairTally j k Tally.toxOne Tally.tol)
        (b + pairTally j k Tally.tol Tally.toxOne)

namespace StepTherapeutic

/-- Left translation invariance of `StepTherapeutic`. -/
theorem add_left {D : ℕ} [NeZero D] (c : Fin D → Tally) {q₁ q₂ : Fin D → Tally}
    (h : StepTherapeutic D q₁ q₂) : StepTherapeutic D (c + q₁) (c + q₂) := by
  cases h with
  | bal => rw [← add_assoc]; exact bal (c + q₂)
  | exch b j k hjk => rw [← add_assoc, ← add_assoc]; exact exch (c + b) j k hjk

/-- Right translation invariance of `StepTherapeutic`. -/
theorem add_right {D : ℕ} [NeZero D] {q₁ q₂ : Fin D → Tally} (h : StepTherapeutic D q₁ q₂)
    (c : Fin D → Tally) : StepTherapeutic D (q₁ + c) (q₂ + c) := by
  rw [add_comm q₁ c, add_comm q₂ c]; exact add_left c h

end StepTherapeutic

/-- Single step of the therapeutic preorder `⪯₁`. -/
def StepOne (D : ℕ) [NeZero D] (q₁ q₂ : Fin D → Tally) : Prop :=
  StepZero D q₁ q₂ ∨ StepTherapeutic D q₁ q₂

/-- Therapeutic dose-monotone preorder relation `⪯₁` on `Fin D → Tally`. -/
def leOne (D : ℕ) [NeZero D] (q₁ q₂ : Fin D → Tally) : Prop :=
  Relation.ReflTransGen (StepOne D) q₁ q₂

/-- Predicate expressing that a relation `r` on `Fin D → Tally` is therapeutic (`⪯₁ ⊆ r`). -/
def IsTherapeutic (D : ℕ) [NeZero D] (r : (Fin D → Tally) → (Fin D → Tally) → Prop) : Prop :=
  ∀ ⦃q₁ q₂⦄, leOne D q₁ q₂ → r q₁ q₂

/-- Graded balance step `⪯_{bal_r}` asserting that `1/(1 + r)` at the highest dose `D - 1` is
no safer than `0/0`. -/
inductive StepBal (D r : ℕ) [NeZero D] : (Fin D → Tally) → (Fin D → Tally) → Prop
  | mk (b : Fin D → Tally) :
      StepBal D r
        (b + singleTally ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ (Tally.balRat r))
        b

/-- Single step of the `r`-graded preorder `⪯_r` (`StepOne D ∪ StepBal D r`). -/
def StepR (D r : ℕ) [NeZero D] (q₁ q₂ : Fin D → Tally) : Prop :=
  StepOne D q₁ q₂ ∨ StepBal D r q₁ q₂

/-- Graded preorder relation `⪯_r` on `Fin D → Tally`, generated by `StepR D r`. -/
def leR (D r : ℕ) [NeZero D] (q₁ q₂ : Fin D → Tally) : Prop :=
  Relation.ReflTransGen (StepR D r) q₁ q₂

section TherapeuticLemmas

variable {D : ℕ} [NeZero D]

theorem stepOne_def (q₁ q₂ : Fin D → Tally) :
    StepOne D q₁ q₂ ↔ StepZero D q₁ q₂ ∨ StepTherapeutic D q₁ q₂ := Iff.rfl

/-- Left translation invariance of `StepOne`. -/
theorem StepOne.add_left (c : Fin D → Tally) {q₁ q₂ : Fin D → Tally}
    (h : StepOne D q₁ q₂) : StepOne D (c + q₁) (c + q₂) := by
  rcases h with h0 | ht
  · exact Or.inl (h0.add_left c)
  · exact Or.inr (ht.add_left c)

/-- Right translation invariance of `StepOne`. -/
theorem StepOne.add_right {q₁ q₂ : Fin D → Tally} (h : StepOne D q₁ q₂)
    (c : Fin D → Tally) : StepOne D (q₁ + c) (q₂ + c) := by
  rw [add_comm q₁ c, add_comm q₂ c]; exact h.add_left c

theorem leOne_def (q₁ q₂ : Fin D → Tally) :
    leOne D q₁ q₂ ↔ Relation.ReflTransGen (StepOne D) q₁ q₂ := Iff.rfl

/-- Reflexivity of `leOne`. -/
theorem leOne_refl (q : Fin D → Tally) : leOne D q q := Relation.ReflTransGen.refl

/-- Transitivity of `leOne`. -/
theorem leOne_trans {q₁ q₂ q₃ : Fin D → Tally}
    (h₁₂ : leOne D q₁ q₂) (h₂₃ : leOne D q₂ q₃) : leOne D q₁ q₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Single `StepOne` transitions belong to `leOne`. -/
theorem leOne_of_step {q₁ q₂ : Fin D → Tally} (h : StepOne D q₁ q₂) : leOne D q₁ q₂ :=
  Relation.ReflTransGen.single h

/-- Monotonicity inclusion `leZero ⊆ leOne`. -/
theorem leZero_le_leOne {q₁ q₂ : Fin D → Tally} (h : leZero q₁ q₂) : leOne D q₁ q₂ := by
  rw [leZero_def] at h; exact reflTransGen_mono (fun hs ↦ Or.inl hs) h

/-- Left translation invariance of `leOne`. -/
theorem leOne_add_left (c : Fin D → Tally) {q₁ q₂ : Fin D → Tally}
    (h : leOne D q₁ q₂) : leOne D (c + q₁) (c + q₂) := by
  rw [leOne_def] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hstep.add_left c)

/-- Right translation invariance of `leOne`. -/
theorem leOne_add_right {q₁ q₂ : Fin D → Tally} (h : leOne D q₁ q₂)
    (c : Fin D → Tally) : leOne D (q₁ + c) (q₂ + c) := by
  rw [add_comm q₁ c, add_comm q₂ c]; exact leOne_add_left c h

theorem isTherapeutic_iff (r : (Fin D → Tally) → (Fin D → Tally) → Prop) :
    IsTherapeutic D r ↔ ∀ ⦃q₁ q₂⦄, leOne D q₁ q₂ → r q₁ q₂ := Iff.rfl

/-- Every therapeutic relation is dose-monotone. -/
theorem IsTherapeutic.isDoseMonotone {r : (Fin D → Tally) → (Fin D → Tally) → Prop}
    (hr : IsTherapeutic D r) : IsDoseMonotone r :=
  fun _ _ h ↦ hr (leZero_le_leOne h)

/-- Left translation invariance of `StepBal`. -/
theorem StepBal.add_left {r : ℕ} (c : Fin D → Tally) {q₁ q₂ : Fin D → Tally}
    (h : StepBal D r q₁ q₂) : StepBal D r (c + q₁) (c + q₂) := by
  cases h with | mk => rw [← add_assoc]; exact StepBal.mk (c + q₂)

/-- Right translation invariance of `StepBal`. -/
theorem StepBal.add_right {r : ℕ} {q₁ q₂ : Fin D → Tally} (h : StepBal D r q₁ q₂)
    (c : Fin D → Tally) : StepBal D r (q₁ + c) (q₂ + c) := by
  rw [add_comm q₁ c, add_comm q₂ c]; exact h.add_left c

/-- Adding a tolerated observation at any dose `d` improves evident safety in `⪯₀`. -/
theorem leZero_le_add_singleTally_tol (b : Fin D → Tally) (d : Fin D) :
    leZero b (b + singleTally d Tally.tol) := by
  rw [leZero_iff]; exact ⟨fun e ↦ by simp, fun e ↦ by simp⟩

/-- Within `⪯₀`, `b + ⟨1/(1 + r)⟩_D ⪯₀ b + ⟨1/(1 + s)⟩_D` whenever `r ≤ s`. -/
theorem leZero_balRat_mono (b : Fin D → Tally) {r s : ℕ} (hrs : r ≤ s) :
    leZero
      (b + singleTally ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ (Tally.balRat r))
      (b + singleTally ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ (Tally.balRat s)) := by
  rw [leZero_iff]
  refine ⟨fun e ↦ ?_, fun e ↦ by simp⟩
  simp only [toleratedDoseIntensity_add, toleratedDoseIntensity_singleTally,
    Tally.balRat_tolerated]
  split_ifs <;> omega

/-- Inductive step showing that in any preorder containing `⪯₀` and `StepBal D r`,
`b + ⟨1/(1 + (r - 1))⟩_D` is bounded above by `b`. -/
theorem leZero_or_balR_step_down {r : ℕ} [NeZero r] (b : Fin D → Tally) :
    Relation.ReflTransGen (fun x y ↦ StepZero D x y ∨ StepBal D r x y)
      (b + singleTally ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ (Tally.balRat (r - 1)))
      b := by
  have hr : 1 ≤ r := NeZero.one_le
  have h0 : leZero
      (b + singleTally ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ (Tally.balRat (r - 1)))
      (b + singleTally ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ (Tally.balRat r)) :=
    leZero_balRat_mono b (Nat.sub_le r 1)
  rw [leZero_def] at h0
  exact Relation.ReflTransGen.tail (reflTransGen_mono (fun hs ↦ Or.inl hs) h0)
    (Or.inr (StepBal.mk b))

/-- In any preorder containing `⪯₀` and `StepBal D r` (with `r ≥ 1`),
the `bal₁` relation `b + ⟨1/2⟩_D ⪯ b` holds. -/
theorem leZero_or_balR_implies_bal1 {r : ℕ} [NeZero r] (b : Fin D → Tally) :
    Relation.ReflTransGen (fun x y ↦ StepZero D x y ∨ StepBal D r x y)
      (b + singleTally ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ (Tally.balRat 1))
      b := by
  have h0 : leZero
      (b + singleTally ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ (Tally.balRat 1))
      (b + singleTally ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ (Tally.balRat r)) :=
    leZero_balRat_mono b NeZero.one_le
  rw [leZero_def] at h0
  exact Relation.ReflTransGen.tail (reflTransGen_mono (fun hs ↦ Or.inl hs) h0)
    (Or.inr (StepBal.mk b))

theorem stepR_def (r : ℕ) (q₁ q₂ : Fin D → Tally) :
    StepR D r q₁ q₂ ↔ StepOne D q₁ q₂ ∨ StepBal D r q₁ q₂ := Iff.rfl

/-- Left translation invariance of `StepR`. -/
theorem StepR.add_left {r : ℕ} (c : Fin D → Tally) {q₁ q₂ : Fin D → Tally}
    (h : StepR D r q₁ q₂) : StepR D r (c + q₁) (c + q₂) := by
  rcases h with h1 | hb
  · exact Or.inl (h1.add_left c)
  · exact Or.inr (hb.add_left c)

/-- Right translation invariance of `StepR`. -/
theorem StepR.add_right {r : ℕ} {q₁ q₂ : Fin D → Tally} (h : StepR D r q₁ q₂)
    (c : Fin D → Tally) : StepR D r (q₁ + c) (q₂ + c) := by
  rw [add_comm q₁ c, add_comm q₂ c]; exact h.add_left c

theorem leR_def (r : ℕ) (q₁ q₂ : Fin D → Tally) :
    leR D r q₁ q₂ ↔ Relation.ReflTransGen (StepR D r) q₁ q₂ := Iff.rfl

/-- Reflexivity of `leR`. -/
theorem leR_refl (r : ℕ) (q : Fin D → Tally) : leR D r q q := Relation.ReflTransGen.refl

/-- Transitivity of `leR`. -/
theorem leR_trans {r : ℕ} {q₁ q₂ q₃ : Fin D → Tally}
    (h₁₂ : leR D r q₁ q₂) (h₂₃ : leR D r q₂ q₃) : leR D r q₁ q₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Single `StepR` transitions belong to `leR`. -/
theorem leR_of_step {r : ℕ} {q₁ q₂ : Fin D → Tally} (h : StepR D r q₁ q₂) : leR D r q₁ q₂ :=
  Relation.ReflTransGen.single h

/-- Monotonicity inclusion `leOne ⊆ leR r`. -/
theorem leOne_le_leR (r : ℕ) {q₁ q₂ : Fin D → Tally} (h : leOne D q₁ q₂) : leR D r q₁ q₂ := by
  rw [leOne_def] at h; exact reflTransGen_mono (fun hs ↦ Or.inl hs) h

/-- Monotonicity inclusion `leZero ⊆ leR r`. -/
theorem leZero_le_leR (r : ℕ) {q₁ q₂ : Fin D → Tally} (h : leZero q₁ q₂) : leR D r q₁ q₂ :=
  leOne_le_leR r (leZero_le_leOne h)

/-- Left translation invariance of `leR`. -/
theorem leR_add_left {r : ℕ} (c : Fin D → Tally) {q₁ q₂ : Fin D → Tally}
    (h : leR D r q₁ q₂) : leR D r (c + q₁) (c + q₂) := by
  rw [leR_def] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hstep.add_left c)

/-- Right translation invariance of `leR`. -/
theorem leR_add_right {r : ℕ} {q₁ q₂ : Fin D → Tally} (h : leR D r q₁ q₂)
    (c : Fin D → Tally) : leR D r (q₁ + c) (q₂ + c) := by
  rw [add_comm q₁ c, add_comm q₂ c]; exact leR_add_left c h

/-- Monoidal additivity of `leR`. -/
theorem leR_add {r : ℕ} {a₁ a₂ b₁ b₂ : Fin D → Tally}
    (ha : leR D r a₁ a₂) (hb : leR D r b₁ b₂) : leR D r (a₁ + b₁) (a₂ + b₂) :=
  leR_trans (leR_add_right ha b₁) (leR_add_left a₂ hb)

/-- At `r = 1`, `leR D 1` coincides with `leOne D`. -/
theorem leR_one_iff_leOne {q₁ q₂ : Fin D → Tally} : leR D 1 q₁ q₂ ↔ leOne D q₁ q₂ := by
  constructor
  · intro h
    rw [leR_def] at h
    refine reflTransGen_mono (fun {x y} hs ↦ ?_) h
    rcases hs with h1 | hb
    · exact h1
    · cases hb with | mk => exact Or.inr (StepTherapeutic.bal y)
  · exact leOne_le_leR 1

/-- Nesting of `⪯_r`: whenever `r ≤ s`, `leR D r q₁ q₂ → leR D s q₁ q₂`. -/
theorem leR_mono {r s : ℕ} (hrs : r ≤ s) {q₁ q₂ : Fin D → Tally} (h : leR D r q₁ q₂) :
    leR D s q₁ q₂ := by
  rw [leR_def] at h
  induction h with
  | refl => exact leR_refl s _
  | @tail x y _ hstep ih =>
    apply leR_trans ih
    rcases hstep with h1 | hb
    · exact leR_of_step (Or.inl h1)
    · cases hb with
      | mk =>
        have h0 : leZero
            (y + singleTally ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ (Tally.balRat r))
            (y + singleTally ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ (Tally.balRat s)) :=
          leZero_balRat_mono y hrs
        exact leR_trans (leZero_le_leR s h0) (leR_of_step (Or.inr (StepBal.mk y)))

/-- Step nesting: `leR D r q₁ q₂ → leR D (r + 1) q₁ q₂`. -/
theorem leR_succ (r : ℕ) {q₁ q₂ : Fin D → Tally} (h : leR D r q₁ q₂) : leR D (r + 1) q₁ q₂ :=
  leR_mono (Nat.le_succ r) h

end TherapeuticLemmas

end Therapeutic

/-! ### 2. Graded Symmetric Monoidal Preorders `Q_r` (`TallySpace D r`) -/

/-- Dedicated wrapper type for the `r`-graded preorder `Q_r = (Q^D, ⪯_r, 0, +)` (`D > 0`),
avoiding typeclass collisions across distinct grades `r`. -/
@[ext]
structure TallySpace (D r : ℕ) where
  /-- Underlying dosewise vector of formal tallies. -/
  toFun : Fin D → Tally

namespace TallySpace

/-- Pointwise extensionality for `TallySpace D r`. -/
theorem ext_apply {D r : ℕ} {q₁ q₂ : TallySpace D r} (h : ∀ j, q₁.toFun j = q₂.toFun j) :
    q₁ = q₂ :=
  TallySpace.ext (funext h)

/-- Decidable equality on `TallySpace D r`. -/
instance instDecidableEq (D r : ℕ) : DecidableEq (TallySpace D r) :=
  fun a b ↦ decidable_of_iff (∀ j : Fin D, a.toFun j = b.toFun j)
    ⟨fun h ↦ ext_apply h, fun h j ↦ congrFun (congrArg toFun h) j⟩

/-- Zero dosewise tally `(0/0, ..., 0/0)` in `TallySpace D r`. -/
instance instZero (D r : ℕ) : Zero (TallySpace D r) := ⟨⟨0⟩⟩

/-- Componentwise pooling of dosewise tallies in `TallySpace D r`. -/
instance instAdd (D r : ℕ) : Add (TallySpace D r) := ⟨fun q₁ q₂ ↦ ⟨q₁.toFun + q₂.toFun⟩⟩

@[simp, grind =] theorem zero_toFun (D r : ℕ) : (0 : TallySpace D r).toFun = 0 := rfl

@[simp, grind =]
theorem add_toFun {D r : ℕ} (q₁ q₂ : TallySpace D r) :
    (q₁ + q₂).toFun = q₁.toFun + q₂.toFun := rfl

@[simp] theorem mk_toFun {D r : ℕ} (f : Fin D → Tally) : (⟨f⟩ : TallySpace D r).toFun = f := rfl

/-- Commutative additive monoid structure on `TallySpace D r`. -/
instance instAddCommMonoid (D r : ℕ) : AddCommMonoid (TallySpace D r) where
  add_assoc a b c := ext_apply fun j ↦ add_assoc (a.toFun j) (b.toFun j) (c.toFun j)
  zero_add a := ext_apply fun j ↦ zero_add (a.toFun j)
  add_zero a := ext_apply fun j ↦ add_zero (a.toFun j)
  add_comm a b := ext_apply fun j ↦ add_comm (a.toFun j) (b.toFun j)
  nsmul := nsmulRec

@[simp, grind =]
theorem nsmul_toFun {D r : ℕ} (k : ℕ) (q : TallySpace D r) : (k • q).toFun = k • q.toFun := by
  induction k with
  | zero => simp
  | succ k ih => simp [succ_nsmul, ih]

/-- Additive cancellation on `TallySpace D r`. -/
instance instIsCancelAdd (D r : ℕ) : IsCancelAdd (TallySpace D r) where
  add_left_cancel a b c h := ext_apply fun j ↦ by simpa using congrFun (congrArg toFun h) j
  add_right_cancel a b c h := ext_apply fun j ↦ by simpa using congrFun (congrArg toFun h) j

/-- Additive equivalence `TallySpace D r ≃+ (Fin D → Tally)`. -/
def equivPi (D r : ℕ) : TallySpace D r ≃+ (Fin D → Tally) where
  toFun q := q.toFun
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem equivPi_apply {D r : ℕ} (q : TallySpace D r) : equivPi D r q = q.toFun := rfl

@[simp, grind =]
theorem equivPi_symm_apply {D r : ℕ} (f : Fin D → Tally) : (equivPi D r).symm f = ⟨f⟩ := rfl

/-- Graded evident-safety preorder `⪯_r` on `TallySpace D r` for `D > 0`. -/
instance instPreorder (D r : ℕ) [NeZero D] : Preorder (TallySpace D r) where
  le q₁ q₂ := leR D r q₁.toFun q₂.toFun
  le_refl _ := leR_refl r _
  le_trans _ _ _ := leR_trans

@[simp, grind =]
theorem le_iff_leR {D r : ℕ} [NeZero D] {q₁ q₂ : TallySpace D r} :
    q₁ ≤ q₂ ↔ leR D r q₁.toFun q₂.toFun := Iff.rfl

/-- Compatibility of addition on `TallySpace D r` with `⪯_r` (`IsOrderedAddMonoid`). -/
instance instIsOrderedAddMonoid (D r : ℕ) [NeZero D] : IsOrderedAddMonoid (TallySpace D r) where
  add_le_add_left _ _ h c := leR_add_right h c.toFun

/-- Identity-on-objects ordered monoid embedding `Q_r ↪ Q_{r + 1}`. -/
def stepEmbed (D r : ℕ) [NeZero D] : TallySpace D r →+o TallySpace D (r + 1) where
  toFun q := ⟨q.toFun⟩; map_zero' := rfl; map_add' _ _ := rfl; monotone' _ _ h := leR_succ r h

@[simp, grind =]
theorem stepEmbed_apply (D r : ℕ) [NeZero D] (q : TallySpace D r) :
    stepEmbed D r q = ⟨q.toFun⟩ := rfl

/-- General ordered monoid embedding `Q_r ↪ Q_s` for `r ≤ s`. -/
def embedOfLE {D r s : ℕ} [NeZero D] (hrs : r ≤ s) : TallySpace D r →+o TallySpace D s where
  toFun q := ⟨q.toFun⟩; map_zero' := rfl; map_add' _ _ := rfl; monotone' _ _ h := leR_mono hrs h

@[simp, grind =]
theorem embedOfLE_apply {D r s : ℕ} [NeZero D] (hrs : r ≤ s) (q : TallySpace D r) :
    embedOfLE hrs q = ⟨q.toFun⟩ := rfl

/-- Identity-on-objects ordered monoid embedding `Q₀ ↪ Q₁`. -/
def zeroToOne (D : ℕ) [NeZero D] : TallyZero D →+o TallySpace D 1 where
  toFun q := ⟨q.toFun⟩; map_zero' := rfl; map_add' _ _ := rfl
  monotone' _ _ h := leZero_le_leR 1 h

@[simp, grind =]
theorem zeroToOne_apply (D : ℕ) [NeZero D] (q : TallyZero D) :
    zeroToOne D q = ⟨q.toFun⟩ := rfl

/-- Identity-on-objects ordered monoid embedding `Q₀ ↪ Q_r`. -/
def zeroToR (D r : ℕ) [NeZero D] : TallyZero D →+o TallySpace D r where
  toFun q := ⟨q.toFun⟩; map_zero' := rfl; map_add' _ _ := rfl
  monotone' _ _ h := leZero_le_leR r h

@[simp, grind =]
theorem zeroToR_apply (D r : ℕ) [NeZero D] (q : TallyZero D) :
    zeroToR D r q = ⟨q.toFun⟩ := rfl

section Monoidal

open scoped IsOrderedAddMonoid.Monoidal

/-- Canonical monoidal category structure on `Q_r = (TallySpace D r, ⪯_r, 0, +)`. -/
@[instance_reducible]
def monoidalCategory (D r : ℕ) [NeZero D] : CategoryTheory.MonoidalCategory (TallySpace D r) :=
  inferInstance

/-- Canonical braided monoidal category structure on `Q_r = (TallySpace D r, ⪯_r, 0, +)`. -/
@[instance_reducible]
def braidedCategory (D r : ℕ) [NeZero D] : CategoryTheory.BraidedCategory (TallySpace D r) :=
  inferInstance

/-- Canonical symmetric monoidal category structure on `Q_r = (TallySpace D r, ⪯_r, 0, +)`. -/
@[instance_reducible]
def symmetricCategory (D r : ℕ) [NeZero D] : CategoryTheory.SymmetricCategory (TallySpace D r) :=
  inferInstance

/-- Witness that `Q_r` forms a symmetric monoidal category for every `D > 0` and `r`. -/
theorem nonempty_symmetricCategory (D r : ℕ) [NeZero D] :
    Nonempty (CategoryTheory.SymmetricCategory (TallySpace D r)) := ⟨symmetricCategory D r⟩

/-- The inclusion `Q_r ↪ Q_{r + 1}` induces a braided strong monoidal functor. -/
theorem nonempty_braided_stepEmbed (D r : ℕ) [NeZero D] :
    Nonempty (stepEmbed D r).toOrderHom.toFunctor.Braided :=
  ⟨IsOrderedAddMonoid.Monoidal.functorBraided (stepEmbed D r)⟩

/-- The inclusion `Q₀ ↪ Q₁` induces a braided strong monoidal functor. -/
theorem nonempty_braided_zeroToOne (D : ℕ) [NeZero D] :
    Nonempty (zeroToOne D).toOrderHom.toFunctor.Braided :=
  ⟨IsOrderedAddMonoid.Monoidal.functorBraided (zeroToOne D)⟩

end Monoidal

end TallySpace

/-! ### 3. Strict Separation and Non-Vacuity Witnesses -/

section Separation

private def weightedScore {D : ℕ} (r : ℕ) (q : Fin D → Tally) : ℤ :=
  (∑ d : Fin D, ((q d).tolerated : ℤ)) - (r : ℤ) * (∑ d : Fin D, ((q d).tox : ℤ))

private theorem weightedScore_add {D : ℕ} (r : ℕ) (q₁ q₂ : Fin D → Tally) :
    weightedScore r (q₁ + q₂) = weightedScore r q₁ + weightedScore r q₂ := by
  simp only [weightedScore, Pi.add_apply, Tally.tolerated_add, Tally.add_tox, Nat.cast_add,
    Finset.sum_add_distrib]
  linarith

private theorem weightedScore_singleTally {D : ℕ} (r : ℕ) (j : Fin D) (q₀ : Tally) :
    weightedScore r (singleTally j q₀) = (q₀.tolerated : ℤ) - (r : ℤ) * (q₀.tox : ℤ) := by
  have h1 : (∑ d : Fin D, ((singleTally j q₀ d).tolerated : ℤ)) = (q₀.tolerated : ℤ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro d _ hdj; simp [singleTally_apply_ne q₀ hdj]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have h2 : (∑ d : Fin D, ((singleTally j q₀ d).tox : ℤ)) = (q₀.tox : ℤ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro d _ hdj; simp [singleTally_apply_ne q₀ hdj]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rw [weightedScore, h1, h2]

private theorem weightedScore_pairTally {D : ℕ} (r : ℕ) (j k : Fin D) (q₁ q₂ : Tally) :
    weightedScore r (pairTally j k q₁ q₂) =
      ((q₁.tolerated : ℤ) + (q₂.tolerated : ℤ)) -
        (r : ℤ) * ((q₁.tox : ℤ) + (q₂.tox : ℤ)) := by
  rw [pairTally_def, weightedScore_add, weightedScore_singleTally, weightedScore_singleTally]
  linarith

private theorem weightedScore_mono_of_leR {D r : ℕ} [NeZero D] [NeZero r]
    {q₁ q₂ : Fin D → Tally} (h : leR D r q₁ q₂) :
    weightedScore r q₁ ≤ weightedScore r q₂ := by
  have hr : (1 : ℤ) ≤ (r : ℤ) := Int.ofNat_le.mpr NeZero.one_le
  rw [leR_def] at h
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    refine ih.trans ?_
    rcases hstep with (h0 | ht) | hb
    · cases h0 with
      | tol₁ =>
        rw [weightedScore_add, weightedScore_singleTally]
        simp only [Tally.tol_tolerated, Nat.cast_one, Tally.tol_tox, Nat.cast_zero, mul_zero,
          sub_zero]; linarith
      | titro => rw [weightedScore_add, weightedScore_add, weightedScore_singleTally,
          weightedScore_singleTally]
      | titrx => rw [weightedScore_add, weightedScore_add, weightedScore_singleTally,
          weightedScore_singleTally]
      | det =>
        rw [weightedScore_add, weightedScore_singleTally]
        simp only [Tally.toxOne_tolerated, Nat.cast_zero, Tally.toxOne_tox, Nat.cast_one, mul_one,
          zero_sub]; linarith
    · cases ht with
      | bal =>
        rw [weightedScore_add, weightedScore_singleTally]
        simp only [Tally.balRat_tolerated, Nat.cast_one, Tally.balRat_tox, mul_one]; linarith
      | exch =>
        rw [weightedScore_add, weightedScore_add, weightedScore_pairTally,
          weightedScore_pairTally]
        simp only [Tally.toxOne_tolerated, Tally.tol_tolerated, Tally.toxOne_tox, Tally.tol_tox,
          Nat.cast_zero, Nat.cast_one, zero_add, add_zero, le_refl]
    · cases hb with
      | mk =>
        rw [weightedScore_add, weightedScore_singleTally]
        simp only [Tally.balRat_tolerated, Tally.balRat_tox, Nat.cast_one, mul_one, sub_self,
          add_zero, le_refl]

/-- Witness separating `Q₀` from `Q₁`: `exch₁₂` holds in `Q₁` (`leOne`) while failing in `Q₀`
(`leZero`). -/
theorem exch_separates_leZero_leOne :
    leOne 2 (pairTally (0 : Fin 2) 1 Tally.toxOne Tally.tol)
      (pairTally (0 : Fin 2) 1 Tally.tol Tally.toxOne) ∧
      ¬ leZero (pairTally (0 : Fin 2) 1 Tally.toxOne Tally.tol)
        (pairTally (0 : Fin 2) 1 Tally.tol Tally.toxOne) := by
  refine ⟨?_, ?_⟩
  · have hstep : StepOne 2 (0 + pairTally (0 : Fin 2) 1 Tally.toxOne Tally.tol)
        (0 + pairTally (0 : Fin 2) 1 Tally.tol Tally.toxOne) :=
      Or.inr (StepTherapeutic.exch 0 (0 : Fin 2) 1 (by decide))
    simpa using leOne_of_step hstep
  · intro h; rw [leZero_iff] at h; have h1 := h.1 (1 : Fin 2); simp at h1

/-- Strict nestedness witness separating `Q_r` from `Q_{r + 1}` for every `r ≥ 1`:
`⟨1/(r + 2)⟩_D ⪯_{r + 1} 0`, whereas `⟨1/(r + 2)⟩_D ⋠_r 0`. -/
theorem balRat_succ_separates_leR (D r : ℕ) [NeZero D] [NeZero r] :
    leR D (r + 1)
      (singleTally ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ (Tally.balRat (r + 1))) 0 ∧
      ¬ leR D r
        (singleTally ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ (Tally.balRat (r + 1))) 0 := by
  let last : Fin D := ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩
  refine ⟨?_, ?_⟩
  · have hstep : StepR D (r + 1) (0 + singleTally last (Tally.balRat (r + 1))) 0 :=
      Or.inr (StepBal.mk 0)
    simpa using leR_of_step hstep
  · intro h
    have hscore := weightedScore_mono_of_leR h
    rw [weightedScore_singleTally] at hscore
    have hzero : weightedScore r (0 : Fin D → Tally) = 0 := by simp [weightedScore]
    rw [hzero] at hscore
    simp only [Tally.balRat_tolerated, Nat.cast_add, Nat.cast_one, Tally.balRat_tox, mul_one]
      at hscore
    linarith


/-- Counterexample to a literal reading of `q ⪯_{bal_r} q' → q ⪯_{bal} q'` without `⪯₀`:
at `D = 1`, `⟨1/3⟩₀` reduces to `0` in one `StepBal 1 2` step, yet is unreachable from `0` under
the reflexive-transitive closure of `StepBal 1 1` alone (since `total - 2 * tox` is preserved by
`StepBal 1 1`). -/
theorem stepBal_two_not_implies_stepBal_one :
    Relation.ReflTransGen (StepBal 1 2) (singleTally (0 : Fin 1) (Tally.balRat 2)) 0 ∧
      ¬ Relation.ReflTransGen (StepBal 1 1) (singleTally (0 : Fin 1) (Tally.balRat 2)) 0 := by
  refine ⟨?_, ?_⟩
  · have hstep : StepBal 1 2 (0 + singleTally (0 : Fin 1) (Tally.balRat 2)) 0 := StepBal.mk 0
    simpa using Relation.ReflTransGen.single hstep
  · intro h
    have hinv : ∀ {x y : Fin 1 → Tally}, Relation.ReflTransGen (StepBal 1 1) x y →
        ((x 0).total : ℤ) - 2 * ((x 0).tox : ℤ) = ((y 0).total : ℤ) - 2 * ((y 0).tox : ℤ) := by
      intro x y hxy
      induction hxy with
      | refl => rfl
      | @tail a b _ hstep ih =>
        rw [ih]
        cases hstep with
        | mk =>
          have hlast : (⟨1 - 1, Nat.sub_lt (NeZero.pos 1) Nat.one_pos⟩ : Fin 1) = 0 := rfl
          rw [hlast]
          simp only [Pi.add_apply, Tally.add_total, Tally.add_tox, singleTally_apply_same,
            Tally.balRat_total, Tally.balRat_tox, Nat.cast_add, Nat.cast_one]
          linarith
    have heq := hinv h
    simp only [singleTally_apply_same, Tally.balRat_total, Tally.balRat_tox, Pi.zero_apply,
      Tally.zero_total, Tally.zero_tox, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
      Nat.cast_ofNat] at heq
    linarith

end Separation

end Papers.arxiv_2507_01370
