module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Le Digabel, Antoine
   Lesage-Landry, Ludovic Salomon, Christophe Tribes, "Efficient search strategies for
   constrained multiobjective blackbox optimization", arXiv:2504.02986 (v1),
   https://arxiv.org/abs/2504.02986v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2504_02986.DirectSearch

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nelder–Mead Search Step, Lexicographic `best_ψ` Ordering, and Simplex Geometry

This module formalizes under standard Lean axioms the scalar `ψ`-dominance relation, age-based
tie-breaking, the `best_ψ` comparison selector and its lexicographic transitivity over trial points,
Nelder–Mead simplex candidate geometry, affine independence preservation under nonzero steps, and
ordered simplices from Section 6.3.2 of Le Digabel, Lesage-Landry, Salomon, and Tribes,
`arXiv:2504.02986v1`.

## Main declarations

- **`ψ`-dominance and `best_ψ` ordering**:
  `PsiDominates`, `PsiDominates.trans`, `older`, `bestPsi`, `IsBetterPsi`,
  `bestPsi_fallthrough_iff_on_X`, `bestPsi_comm`, `isBetterPsi_iff_lex`, `isBetterPsi_trans`,
  `bestPsi_trans`.
- **Simplex candidate geometry and non-degeneracy**:
  `nmCandidatePool`, `nmCentroid`, `nmCandidate`, `nmReflect`, `nmExpand`,
  `nmOutsideContract`, `nmInsideContract`, `affineIndependent_update_nmCandidate_iff`,
  `not_affineIndependent_update_nmCentroid`, `IsOrderedSimplex`, `IsOrderedSimplex.card_objImage`,
  `IsOrderedSimplex.isBetterPsi_of_le`, `exampleOrderedSimplex2`,
  `isOrderedSimplex_exampleOrderedSimplex2`.

## Source correspondence

- Section 6.3.2 (Definitions 6.1–6.3, Algorithm 5,
  lines 893–970): `PsiDominates`, `older`, `bestPsi`, `IsBetterPsi`, `bestPsi_trans`,
  `nmCandidatePool`, `nmCentroid`, `nmReflect`, `nmExpand`, `nmOutsideContract`,
  `nmInsideContract`, `IsOrderedSimplex`, `affineIndependent_update_nmCandidate_iff`.

## Formalization Notes

None (note that in Definition 6.3, read sequentially as an `if–else if–else` selector, the final
`older` tie-break branch is reached on `X` if and only if both `h(x₁) = h(x₂)` and `ψ(x₁) = ψ(x₂)`
hold simultaneously, formalized in `bestPsi_fallthrough_iff_on_X`).
-/

public section

namespace Papers.arxiv_2504_02986

/-! ### Nelder–Mead search step, `best_ψ` ordering, and simplex geometry -/

section NelderMeadSearch

section PsiOrder

variable {n : ℕ} {J : Type*} [Fintype J]
  (X : Set (EuclideanSpace ℝ (Fin n))) (c : J → EuclideanSpace ℝ (Fin n) → EReal)
  (ψ : EuclideanSpace ℝ (Fin n) → EReal) (stamp : EuclideanSpace ℝ (Fin n) → ℕ)

/-- Scalar `ψ`-dominance relation `x₁ ≺_ψ x₂` on `X`: either both points are feasible with
`ψ x₁ < ψ x₂`, or both points are infeasible in `X` with `(ψ x₁, h(x₁)) < (ψ x₂, h(x₂))` in the
product order. -/
@[expose, nolint defsWithUnderscore]
def PsiDominates (x₁ x₂ : EuclideanSpace ℝ (Fin n)) : Prop :=
  (x₁ ∈ feasibleSet X c ∧ x₂ ∈ feasibleSet X c ∧ ψ x₁ < ψ x₂) ∨
    (x₁ ∈ X ∧ x₁ ∉ feasibleSet X c ∧ x₂ ∈ X ∧ x₂ ∉ feasibleSet X c ∧
      ψ x₁ ≤ ψ x₂ ∧ constraintViolation X c x₁ ≤ constraintViolation X c x₂ ∧
      (ψ x₁ < ψ x₂ ∨ constraintViolation X c x₁ < constraintViolation X c x₂))

/-- Definitional unfolding of `PsiDominates`. -/
theorem psiDominates_def (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    PsiDominates X c ψ x₁ x₂ =
      ((x₁ ∈ feasibleSet X c ∧ x₂ ∈ feasibleSet X c ∧ ψ x₁ < ψ x₂) ∨
        (x₁ ∈ X ∧ x₁ ∉ feasibleSet X c ∧ x₂ ∈ X ∧ x₂ ∉ feasibleSet X c ∧
          ψ x₁ ≤ ψ x₂ ∧ constraintViolation X c x₁ ≤ constraintViolation X c x₂ ∧
          (ψ x₁ < ψ x₂ ∨ constraintViolation X c x₁ < constraintViolation X c x₂))) := rfl

/-- Age-based tie-breaking selector returning `x₁` if `stamp x₁ < stamp x₂` (`x₁` generated
strictly before `x₂`) and `x₂` otherwise. -/
@[expose, nolint defsWithUnderscore]
def older (x₁ x₂ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if stamp x₁ < stamp x₂ then x₁ else x₂

/-- Definitional unfolding of `older`. -/
theorem older_def (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    older stamp x₁ x₂ = if stamp x₁ < stamp x₂ then x₁ else x₂ := rfl

/-- Nelder–Mead comparison selector `best_ψ(x₁, x₂)` returning `x₁` when
`x₁ ≺_ψ x₂ ∨ h(x₁) < h(x₂)`, else `x₂` when `x₂ ≺_ψ x₁ ∨ h(x₂) < h(x₁)`, else
`older stamp x₁ x₂`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bestPsi (x₁ x₂ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @ite _ (PsiDominates X c ψ x₁ x₂ ∨ constraintViolation X c x₁ < constraintViolation X c x₂)
    (Classical.propDecidable _) x₁
    (@ite _ (PsiDominates X c ψ x₂ x₁ ∨ constraintViolation X c x₂ < constraintViolation X c x₁)
      (Classical.propDecidable _) x₂ (older stamp x₁ x₂))

/-- Definitional unfolding of `bestPsi`. -/
theorem bestPsi_def (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    bestPsi X c ψ stamp x₁ x₂ =
      @ite _ (PsiDominates X c ψ x₁ x₂ ∨ constraintViolation X c x₁ < constraintViolation X c x₂)
        (Classical.propDecidable _) x₁
        (@ite _
          (PsiDominates X c ψ x₂ x₁ ∨ constraintViolation X c x₂ < constraintViolation X c x₁)
          (Classical.propDecidable _) x₂ (older stamp x₁ x₂)) := rfl

/-- Binary comparison predicate "`x₁` is better than `x₂` relative to `ψ`":
`x₁ = bestPsi X c ψ stamp x₁ x₂`. -/
@[expose, nolint defsWithUnderscore]
def IsBetterPsi (x₁ x₂ : EuclideanSpace ℝ (Fin n)) : Prop :=
  x₁ = bestPsi X c ψ stamp x₁ x₂

/-- Definitional unfolding of `IsBetterPsi`. -/
theorem isBetterPsi_def (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    IsBetterPsi X c ψ stamp x₁ x₂ = (x₁ = bestPsi X c ψ stamp x₁ x₂) := rfl

end PsiOrder

section PsiOrderLemmas

variable {n : ℕ} {J : Type*} [Fintype J]
  {X : Set (EuclideanSpace ℝ (Fin n))} {c : J → EuclideanSpace ℝ (Fin n) → EReal}
  {ψ : EuclideanSpace ℝ (Fin n) → EReal} {stamp : EuclideanSpace ℝ (Fin n) → ℕ}

/-- Characterization of `PsiDominates`. -/
@[simp, grind =]
theorem psiDominates_iff {x₁ x₂ : EuclideanSpace ℝ (Fin n)} :
    PsiDominates X c ψ x₁ x₂ ↔
      (x₁ ∈ feasibleSet X c ∧ x₂ ∈ feasibleSet X c ∧ ψ x₁ < ψ x₂) ∨
        (x₁ ∈ X ∧ x₁ ∉ feasibleSet X c ∧ x₂ ∈ X ∧ x₂ ∉ feasibleSet X c ∧
          ψ x₁ ≤ ψ x₂ ∧ constraintViolation X c x₁ ≤ constraintViolation X c x₂ ∧
          (ψ x₁ < ψ x₂ ∨ constraintViolation X c x₁ < constraintViolation X c x₂)) := Iff.rfl

/-- Left ambient membership `x₁ ∈ X` from `PsiDominates X c ψ x₁ x₂`. -/
theorem PsiDominates.mem_X_left {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (h : PsiDominates X c ψ x₁ x₂) : x₁ ∈ X :=
  h.elim (fun hf ↦ hf.1.1) (fun hi ↦ hi.1)

/-- Right ambient membership `x₂ ∈ X` from `PsiDominates X c ψ x₁ x₂`. -/
theorem PsiDominates.mem_X_right {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (h : PsiDominates X c ψ x₁ x₂) : x₂ ∈ X :=
  h.elim (fun hf ↦ hf.2.1.1) (fun hi ↦ hi.2.2.1)

/-- `PsiDominates X c ψ x₁ x₂` implies `constraintViolation X c x₁ ≤ constraintViolation X c x₂`. -/
theorem PsiDominates.constraintViolation_le {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (h : PsiDominates X c ψ x₁ x₂) :
    constraintViolation X c x₁ ≤ constraintViolation X c x₂ := by
  rcases h with ⟨hf₁, hf₂, -⟩ | ⟨-, -, -, -, -, hh, -⟩
  · rw [constraintViolation_eq_zero_iff.mpr hf₁, constraintViolation_eq_zero_iff.mpr hf₂]
  · exact hh

/-- `PsiDominates X c ψ x₁ x₂` implies `ψ x₁ ≤ ψ x₂`. -/
theorem PsiDominates.psi_le {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (h : PsiDominates X c ψ x₁ x₂) : ψ x₁ ≤ ψ x₂ :=
  h.elim (fun hf ↦ hf.2.2.le) (fun hi ↦ hi.2.2.2.2.1)

/-- Irreflexivity of `PsiDominates`. -/
theorem PsiDominates.irrefl (x : EuclideanSpace ℝ (Fin n)) : ¬ PsiDominates X c ψ x x := by
  rintro (⟨-, -, hlt⟩ | ⟨-, -, -, -, -, -, hlt | hlt⟩) <;> exact lt_irrefl _ hlt

/-- Transitivity of `PsiDominates`. -/
theorem PsiDominates.trans {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin n)}
    (h₁₂ : PsiDominates X c ψ x₁ x₂) (h₂₃ : PsiDominates X c ψ x₂ x₃) :
    PsiDominates X c ψ x₁ x₃ := by
  rcases h₁₂ with ⟨hf₁, hf₂, hψ₁₂⟩ | ⟨hx₁, hnf₁, -, hnf₂, hψ₁₂, hh₁₂, hs₁₂⟩ <;>
    rcases h₂₃ with ⟨hf₂', hf₃, hψ₂₃⟩ | ⟨-, hnf₂', hx₃, hnf₃, hψ₂₃, hh₂₃, -⟩
  · exact Or.inl ⟨hf₁, hf₃, hψ₁₂.trans hψ₂₃⟩
  · exact absurd hf₂ hnf₂'
  · exact absurd hf₂' hnf₂
  · refine Or.inr ⟨hx₁, hnf₁, hx₃, hnf₃, hψ₁₂.trans hψ₂₃, hh₁₂.trans hh₂₃, ?_⟩
    exact hs₁₂.elim (fun hlt ↦ Or.inl (lt_of_lt_of_le hlt hψ₂₃))
      (fun hlt ↦ Or.inr (lt_of_lt_of_le hlt hh₂₃))

/-- Asymmetry of `PsiDominates`. -/
theorem PsiDominates.asymm {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (h : PsiDominates X c ψ x₁ x₂) : ¬ PsiDominates X c ψ x₂ x₁ :=
  fun h' ↦ PsiDominates.irrefl x₁ (h.trans h')

/-- On `X`, whenever `constraintViolation X c x₁ = constraintViolation X c x₂`, `PsiDominates`
reduces directly to `ψ x₁ < ψ x₂`. -/
theorem psiDominates_on_X_of_constraintViolation_eq {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hh : constraintViolation X c x₁ = constraintViolation X c x₂) :
    PsiDominates X c ψ x₁ x₂ ↔ ψ x₁ < ψ x₂ := by
  by_cases hf₁ : x₁ ∈ feasibleSet X c
  · have hf₂ : x₂ ∈ feasibleSet X c :=
      constraintViolation_eq_zero_iff.mp (hh.symm.trans (constraintViolation_eq_zero_iff.mpr hf₁))
    simp [PsiDominates, hf₁, hf₂]
  · have hnf₂ : x₂ ∉ feasibleSet X c := fun hf₂ ↦
      hf₁ (constraintViolation_eq_zero_iff.mp (hh.trans (constraintViolation_eq_zero_iff.mpr hf₂)))
    simp only [PsiDominates, hf₁, hnf₂, hx₁, hx₂, not_false_eq_true, hh, le_refl, lt_irrefl,
      or_false, true_and, false_and, false_or]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

/-- For a single real-valued objective `f : ℝⁿ → Fin 1 → ℝ`, `PsiDominates` with `ψ x = (f x 0)`
coincides with `ConstrainedDominates`. -/
theorem psiDominates_coe_single_iff_constrainedDominates
    {f : EuclideanSpace ℝ (Fin n) → Fin 1 → ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)} :
    PsiDominates X c (fun x ↦ (f x 0 : EReal)) x₁ x₂ ↔ ConstrainedDominates X c f x₁ x₂ := by
  simp only [psiDominates_iff, constrainedDominates_iff, dominatesFeasible_def,
    dominatesInfeasible_def, Fin.forall_fin_one, Fin.exists_fin_one, EReal.coe_le_coe_iff,
    EReal.coe_lt_coe_iff]
  exact or_congr ⟨fun ⟨h₁, h₂, hlt⟩ ↦ ⟨h₁, h₂, hlt.le, hlt⟩, fun ⟨h₁, h₂, _, hlt⟩ ↦ ⟨h₁, h₂, hlt⟩⟩
    Iff.rfl

/-- Idempotence `older stamp x x = x`. -/
@[simp, grind =]
theorem older_self (stamp : EuclideanSpace ℝ (Fin n) → ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    older stamp x x = x := by simp [older_def]

/-- `older stamp x₁ x₂` always equals either `x₁` or `x₂`. -/
theorem older_eq_left_or_right (stamp : EuclideanSpace ℝ (Fin n) → ℕ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    older stamp x₁ x₂ = x₁ ∨ older stamp x₁ x₂ = x₂ := by
  rw [older_def]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Symmetry of `older` on any set `S` where `stamp` is injective. -/
theorem older_comm_of_injOn {S : Set (EuclideanSpace ℝ (Fin n))} (hinj : Set.InjOn stamp S)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    older stamp x₁ x₂ = older stamp x₂ x₁ := by
  by_cases heq : x₁ = x₂
  · subst heq; rfl
  · have hne : stamp x₁ ≠ stamp x₂ := fun hs ↦ heq (hinj hx₁ hx₂ hs)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [older_def, older_def, ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le)]
    · rw [older_def, older_def, ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt]

/-- On any set `S` where `stamp` is injective, `x₁ = older stamp x₁ x₂ ↔ stamp x₁ ≤ stamp x₂`. -/
theorem eq_older_iff_stamp_le {S : Set (EuclideanSpace ℝ (Fin n))} (hinj : Set.InjOn stamp S)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    x₁ = older stamp x₁ x₂ ↔ stamp x₁ ≤ stamp x₂ := by
  rw [older_def]
  split_ifs with hlt
  · exact ⟨fun _ ↦ hlt.le, fun _ ↦ rfl⟩
  · push Not at hlt
    exact ⟨fun heq ↦ heq ▸ le_rfl, fun hle ↦ hinj hx₁ hx₂ (le_antisymm hle hlt)⟩

/-- The two strict preference branches of `bestPsi` are mutually exclusive for all `x₁, x₂`. -/
theorem not_both_branches_bestPsi (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    ¬ ((PsiDominates X c ψ x₁ x₂ ∨ constraintViolation X c x₁ < constraintViolation X c x₂) ∧
      (PsiDominates X c ψ x₂ x₁ ∨ constraintViolation X c x₂ < constraintViolation X c x₁)) := by
  rintro ⟨hb₁, hb₂⟩
  rcases hb₁ with hd₁ | hh₁ <;> rcases hb₂ with hd₂ | hh₂
  · exact hd₁.asymm hd₂
  · exact not_lt_of_ge hd₁.constraintViolation_le hh₂
  · exact not_lt_of_ge hd₂.constraintViolation_le hh₁
  · exact lt_asymm hh₁ hh₂

/-- Idempotence `bestPsi X c ψ stamp x x = x`. -/
@[simp, grind =]
theorem bestPsi_self (x : EuclideanSpace ℝ (Fin n)) :
    bestPsi X c ψ stamp x x = x := by
  rw [bestPsi_def]
  split_ifs <;> simp

/-- `bestPsi X c ψ stamp x₁ x₂` always equals `x₁` or `x₂`. -/
theorem bestPsi_eq_left_or_right (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    bestPsi X c ψ stamp x₁ x₂ = x₁ ∨ bestPsi X c ψ stamp x₁ x₂ = x₂ := by
  rw [bestPsi_def]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact older_eq_left_or_right stamp x₁ x₂

/-- On `X`, `bestPsi` falls through to `older` iff both `constraintViolation` and `ψ` tie. -/
theorem bestPsi_fallthrough_iff_on_X {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) :
    (¬ (PsiDominates X c ψ x₁ x₂ ∨ constraintViolation X c x₁ < constraintViolation X c x₂) ∧
      ¬ (PsiDominates X c ψ x₂ x₁ ∨ constraintViolation X c x₂ < constraintViolation X c x₁)) ↔
      (constraintViolation X c x₁ = constraintViolation X c x₂ ∧ ψ x₁ = ψ x₂) := by
  constructor
  · rintro ⟨hn₁, hn₂⟩
    push Not at hn₁ hn₂
    have hh : constraintViolation X c x₁ = constraintViolation X c x₂ :=
      le_antisymm hn₂.2 hn₁.2
    have hψ₁ : ¬ ψ x₁ < ψ x₂ :=
      (psiDominates_on_X_of_constraintViolation_eq hx₁ hx₂ hh).not.mp hn₁.1
    have hψ₂ : ¬ ψ x₂ < ψ x₁ :=
      (psiDominates_on_X_of_constraintViolation_eq hx₂ hx₁ hh.symm).not.mp hn₂.1
    exact ⟨hh, le_antisymm (not_lt.mp hψ₂) (not_lt.mp hψ₁)⟩
  · rintro ⟨hh, hψ⟩
    refine ⟨?_, ?_⟩ <;> rintro (hd | hlt)
    · exact lt_irrefl _ (hψ ▸ (psiDominates_on_X_of_constraintViolation_eq hx₁ hx₂ hh).mp hd)
    · exact lt_irrefl _ (hh ▸ hlt)
    · exact lt_irrefl _ (hψ ▸ (psiDominates_on_X_of_constraintViolation_eq hx₂ hx₁ hh.symm).mp hd)
    · exact lt_irrefl _ (hh ▸ hlt)

/-- When `h(x₁) = h(x₂)` and `ψ(x₁) = ψ(x₂)` on `X`, `bestPsi` evaluates to `older stamp x₁ x₂`. -/
theorem bestPsi_eq_older_of_eq {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hh : constraintViolation X c x₁ = constraintViolation X c x₂) (hψ : ψ x₁ = ψ x₂) :
    bestPsi X c ψ stamp x₁ x₂ = older stamp x₁ x₂ := by
  obtain ⟨hn₁, hn₂⟩ := (bestPsi_fallthrough_iff_on_X hx₁ hx₂).mpr ⟨hh, hψ⟩
  rw [bestPsi_def, ite_eq_right (h := Classical.propDecidable _) hn₁,
    ite_eq_right (h := Classical.propDecidable _) hn₂]

/-- Symmetry of `bestPsi` on any trial set `S` where `stamp` is injective. -/
theorem bestPsi_comm {S : Set (EuclideanSpace ℝ (Fin n))}
    (hinj : Set.InjOn stamp S) {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    bestPsi X c ψ stamp x₁ x₂ = bestPsi X c ψ stamp x₂ x₁ := by
  let B₁ := PsiDominates X c ψ x₁ x₂ ∨ constraintViolation X c x₁ < constraintViolation X c x₂
  let B₂ := PsiDominates X c ψ x₂ x₁ ∨ constraintViolation X c x₂ < constraintViolation X c x₁
  by_cases hb₁ : B₁
  · have hnb₂ : ¬ B₂ := fun hb₂ ↦ not_both_branches_bestPsi x₁ x₂ ⟨hb₁, hb₂⟩
    rw [bestPsi_def, bestPsi_def, ite_eq_left (h := Classical.propDecidable _) hb₁,
      ite_eq_right (h := Classical.propDecidable _) hnb₂,
      ite_eq_left (h := Classical.propDecidable _) hb₁]
  · by_cases hb₂ : B₂
    · rw [bestPsi_def, bestPsi_def, ite_eq_right (h := Classical.propDecidable _) hb₁,
        ite_eq_left (h := Classical.propDecidable _) hb₂,
        ite_eq_left (h := Classical.propDecidable _) hb₂]
    · rw [bestPsi_def, bestPsi_def, ite_eq_right (h := Classical.propDecidable _) hb₁,
        ite_eq_right (h := Classical.propDecidable _) hb₂,
        ite_eq_right (h := Classical.propDecidable _) hb₂,
        ite_eq_right (h := Classical.propDecidable _) hb₁]
      exact older_comm_of_injOn hinj hx₁ hx₂

/-- Characterization of `IsBetterPsi`. -/
@[simp, grind =]
theorem isBetterPsi_iff {x₁ x₂ : EuclideanSpace ℝ (Fin n)} :
    IsBetterPsi X c ψ stamp x₁ x₂ ↔ x₁ = bestPsi X c ψ stamp x₁ x₂ := Iff.rfl

/-- Reflexivity of `IsBetterPsi`. -/
theorem isBetterPsi_refl (x : EuclideanSpace ℝ (Fin n)) :
    IsBetterPsi X c ψ stamp x x := (bestPsi_self x).symm

/-- Exact lexicographic characterization of `IsBetterPsi` on `(h(x), ψ(x), stamp(x))` over any
trial set `S ⊆ X` with injective `stamp`. -/
theorem isBetterPsi_iff_lex {S : Set (EuclideanSpace ℝ (Fin n))} (hSX : S ⊆ X)
    (hinj : Set.InjOn stamp S) {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    IsBetterPsi X c ψ stamp x₁ x₂ ↔
      constraintViolation X c x₁ < constraintViolation X c x₂ ∨
        (constraintViolation X c x₁ = constraintViolation X c x₂ ∧
          (ψ x₁ < ψ x₂ ∨ (ψ x₁ = ψ x₂ ∧ stamp x₁ ≤ stamp x₂))) := by
  have hx₁X := hSX hx₁
  have hx₂X := hSX hx₂
  rcases lt_trichotomy (constraintViolation X c x₁) (constraintViolation X c x₂) with
    hh_lt | hh_eq | hh_gt
  · have hb₁ : PsiDominates X c ψ x₁ x₂ ∨
        constraintViolation X c x₁ < constraintViolation X c x₂ := Or.inr hh_lt
    rw [isBetterPsi_iff, bestPsi_def, ite_eq_left (h := Classical.propDecidable _) hb₁]
    simp [hh_lt]
  · simp only [hh_eq, lt_self_iff_false, false_or, true_and]
    rcases lt_trichotomy (ψ x₁) (ψ x₂) with hψ_lt | hψ_eq | hψ_gt
    · have hb₁ : PsiDominates X c ψ x₁ x₂ ∨
          constraintViolation X c x₁ < constraintViolation X c x₂ :=
        Or.inl ((psiDominates_on_X_of_constraintViolation_eq hx₁X hx₂X hh_eq).mpr hψ_lt)
      rw [isBetterPsi_iff, bestPsi_def, ite_eq_left (h := Classical.propDecidable _) hb₁]
      simp [hψ_lt]
    · rw [isBetterPsi_iff, bestPsi_eq_older_of_eq hx₁X hx₂X hh_eq hψ_eq,
        eq_older_iff_stamp_le hinj hx₁ hx₂]
      simp [hψ_eq]
    · have hb₂ : PsiDominates X c ψ x₂ x₁ ∨
          constraintViolation X c x₂ < constraintViolation X c x₁ :=
        Or.inl ((psiDominates_on_X_of_constraintViolation_eq hx₂X hx₁X hh_eq.symm).mpr hψ_gt)
      have hnb₁ : ¬ (PsiDominates X c ψ x₁ x₂ ∨
          constraintViolation X c x₁ < constraintViolation X c x₂) :=
        fun hb₁ ↦ not_both_branches_bestPsi x₁ x₂ ⟨hb₁, hb₂⟩
      have hne : x₁ ≠ x₂ := fun heq ↦ lt_irrefl _ (heq ▸ hψ_gt)
      rw [isBetterPsi_iff, bestPsi_def, ite_eq_right (h := Classical.propDecidable _) hnb₁,
        ite_eq_left (h := Classical.propDecidable _) hb₂]
      simp [hne, not_lt_of_gt hψ_gt, hψ_gt.ne']
  · have hb₂ : PsiDominates X c ψ x₂ x₁ ∨
        constraintViolation X c x₂ < constraintViolation X c x₁ := Or.inr hh_gt
    have hnb₁ : ¬ (PsiDominates X c ψ x₁ x₂ ∨
        constraintViolation X c x₁ < constraintViolation X c x₂) :=
      fun hb₁ ↦ not_both_branches_bestPsi x₁ x₂ ⟨hb₁, hb₂⟩
    have hne : x₁ ≠ x₂ := fun heq ↦ lt_irrefl _ (heq ▸ hh_gt)
    rw [isBetterPsi_iff, bestPsi_def, ite_eq_right (h := Classical.propDecidable _) hnb₁,
      ite_eq_left (h := Classical.propDecidable _) hb₂]
    simp [hne, not_lt_of_gt hh_gt, hh_gt.ne']

/-- Totality of `IsBetterPsi` on any trial set `S` with injective `stamp`. -/
theorem isBetterPsi_total {S : Set (EuclideanSpace ℝ (Fin n))}
    (hinj : Set.InjOn stamp S) {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    IsBetterPsi X c ψ stamp x₁ x₂ ∨ IsBetterPsi X c ψ stamp x₂ x₁ := by
  rcases bestPsi_eq_left_or_right (X := X) (c := c) (ψ := ψ) (stamp := stamp) x₁ x₂ with h | h
  · exact Or.inl h.symm
  · exact Or.inr ((bestPsi_comm hinj hx₂ hx₁).trans h).symm

/-- Antisymmetry of `IsBetterPsi` on any trial set `S` with injective `stamp`. -/
theorem isBetterPsi_antisymm {S : Set (EuclideanSpace ℝ (Fin n))}
    (hinj : Set.InjOn stamp S) {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (h₁₂ : IsBetterPsi X c ψ stamp x₁ x₂) (h₂₁ : IsBetterPsi X c ψ stamp x₂ x₁) :
    x₁ = x₂ :=
  h₁₂.trans ((bestPsi_comm hinj hx₁ hx₂).trans h₂₁.symm)

/-- Transitivity of `IsBetterPsi` (`best_ψ`) over any trial set `S ⊆ X` with injective `stamp`. -/
theorem isBetterPsi_trans {S : Set (EuclideanSpace ℝ (Fin n))} (hSX : S ⊆ X)
    (hinj : Set.InjOn stamp S) {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hx₃ : x₃ ∈ S)
    (h₁₂ : IsBetterPsi X c ψ stamp x₁ x₂) (h₂₃ : IsBetterPsi X c ψ stamp x₂ x₃) :
    IsBetterPsi X c ψ stamp x₁ x₃ := by
  rw [isBetterPsi_iff_lex hSX hinj hx₁ hx₂] at h₁₂
  rw [isBetterPsi_iff_lex hSX hinj hx₂ hx₃] at h₂₃
  rw [isBetterPsi_iff_lex hSX hinj hx₁ hx₃]
  rcases h₁₂ with hh₁₂ | ⟨hh₁₂, hψ₁₂ | ⟨hψ₁₂, hs₁₂⟩⟩ <;>
    rcases h₂₃ with hh₂₃ | ⟨hh₂₃, hψ₂₃ | ⟨hψ₂₃, hs₂₃⟩⟩
  · exact Or.inl (hh₁₂.trans hh₂₃)
  · exact Or.inl (hh₁₂.trans_eq hh₂₃)
  · exact Or.inl (hh₁₂.trans_eq hh₂₃)
  · exact Or.inl (hh₁₂.symm ▸ hh₂₃)
  · exact Or.inr ⟨hh₁₂.trans hh₂₃, Or.inl (hψ₁₂.trans hψ₂₃)⟩
  · exact Or.inr ⟨hh₁₂.trans hh₂₃, Or.inl (hψ₁₂.trans_eq hψ₂₃)⟩
  · exact Or.inl (hh₁₂.symm ▸ hh₂₃)
  · exact Or.inr ⟨hh₁₂.trans hh₂₃, Or.inl (hψ₁₂.symm ▸ hψ₂₃)⟩
  · exact Or.inr ⟨hh₁₂.trans hh₂₃, Or.inr ⟨hψ₁₂.trans hψ₂₃, hs₁₂.trans hs₂₃⟩⟩

/-- Direct `bestPsi` equation form of transitivity over a trial set `S ⊆ X` with injective
`stamp`. -/
theorem bestPsi_trans {S : Set (EuclideanSpace ℝ (Fin n))} (hSX : S ⊆ X)
    (hinj : Set.InjOn stamp S) {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hx₃ : x₃ ∈ S)
    (h₁₂ : x₁ = bestPsi X c ψ stamp x₁ x₂) (h₂₃ : x₂ = bestPsi X c ψ stamp x₂ x₃) :
    x₁ = bestPsi X c ψ stamp x₁ x₃ :=
  isBetterPsi_trans hSX hinj hx₁ hx₂ hx₃ h₁₂ h₂₃

end PsiOrderLemmas

section SimplexGeometry

variable {n : ℕ}

/-- Nelder–Mead cache sampling pool `𝕋_{π_radius} = {x ∈ Vk | linfNorm (x - xk) ≤ πRadius * Δk}`. -/
@[expose, nolint defsWithUnderscore]
def nmCandidatePool (Vk : Set (EuclideanSpace ℝ (Fin n)))
    (xk : EuclideanSpace ℝ (Fin n)) (Δk πRadius : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Vk | linfNorm (x - xk) ≤ πRadius * Δk}

/-- Definitional unfolding of `nmCandidatePool`. -/
theorem nmCandidatePool_def (Vk : Set (EuclideanSpace ℝ (Fin n)))
    (xk : EuclideanSpace ℝ (Fin n)) (Δk πRadius : ℝ) :
    nmCandidatePool Vk xk Δk πRadius = {x ∈ Vk | linfNorm (x - xk) ≤ πRadius * Δk} := rfl

/-- Membership in `nmCandidatePool`. -/
@[simp, grind =]
theorem mem_nmCandidatePool_iff {Vk : Set (EuclideanSpace ℝ (Fin n))}
    {xk x : EuclideanSpace ℝ (Fin n)} {Δk πRadius : ℝ} :
    x ∈ nmCandidatePool Vk xk Δk πRadius ↔ x ∈ Vk ∧ linfNorm (x - xk) ≤ πRadius * Δk := Iff.rfl

/-- `nmCandidatePool` as the intersection `Vk ∩ linfClosedBall xk (πRadius * Δk)`. -/
theorem nmCandidatePool_eq_inter_linfClosedBall (Vk : Set (EuclideanSpace ℝ (Fin n)))
    (xk : EuclideanSpace ℝ (Fin n)) (Δk πRadius : ℝ) :
    nmCandidatePool Vk xk Δk πRadius = Vk ∩ linfClosedBall xk (πRadius * Δk) := rfl

/-- Centroid `x^c = (1 / n) • ∑_{j < n} x(j)` of the `n` best vertices of an `(n + 1)`-point
simplex `x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nmCentroid (x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 / (n : ℝ)) • ∑ j : Fin n, x j.castSucc

/-- Definitional unfolding of `nmCentroid`. -/
theorem nmCentroid_def (x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    nmCentroid x = (1 / (n : ℝ)) • ∑ j : Fin n, x j.castSucc := rfl

/-- On positive dimension `[NeZero n]`, the centroid of a constant vertex tuple equals that
vertex. -/
@[simp]
theorem nmCentroid_const [NeZero n] (v : EuclideanSpace ℝ (Fin n)) :
    nmCentroid (fun _ : Fin (n + 1) ↦ v) = v := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [nmCentroid_def, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ n v,
    smul_smul, one_div_mul_cancel hn, one_smul]

/-- Updating the worst vertex `x (Fin.last n)` leaves `nmCentroid x` invariant. -/
@[simp, grind =]
theorem nmCentroid_update_last (x : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    nmCentroid (Function.update x (Fin.last n) y) = nmCentroid x := by
  rw [nmCentroid_def, nmCentroid_def]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ Function.update_of_ne (Fin.castSucc_lt_last j).ne _ _

/-- General Nelder–Mead line search candidate `xc + δ • (xc - xn)` along the ray from worst vertex
`xn` through centroid `xc`. -/
@[expose, nolint defsWithUnderscore]
def nmCandidate (xc xn : EuclideanSpace ℝ (Fin n)) (δ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  xc + δ • (xc - xn)

/-- Definitional unfolding of `nmCandidate`. -/
theorem nmCandidate_def (xc xn : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    nmCandidate xc xn δ = xc + δ • (xc - xn) := rfl

/-- At `δ = 0`, `nmCandidate xc xn 0 = xc`. -/
@[simp, grind =]
theorem nmCandidate_zero (xc xn : EuclideanSpace ℝ (Fin n)) : nmCandidate xc xn 0 = xc := by
  simp [nmCandidate_def]

/-- Nelder–Mead reflection candidate `x^r = xc + (xc - xn)` (`δ = 1`). -/
@[expose, nolint defsWithUnderscore]
def nmReflect (xc xn : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  xc + (xc - xn)

/-- Definitional unfolding of `nmReflect`. -/
theorem nmReflect_def (xc xn : EuclideanSpace ℝ (Fin n)) :
    nmReflect xc xn = xc + (xc - xn) := rfl

/-- `nmReflect` equals `nmCandidate` at `δ = 1`. -/
theorem nmReflect_eq_nmCandidate (xc xn : EuclideanSpace ℝ (Fin n)) :
    nmReflect xc xn = nmCandidate xc xn 1 := by
  simp [nmReflect_def, nmCandidate_def]

/-- Nelder–Mead expansion candidate `x^e = xc + δe • (xc - xn)` (with `1 < δe`). -/
@[expose, nolint defsWithUnderscore]
def nmExpand (xc xn : EuclideanSpace ℝ (Fin n)) (δe : ℝ) : EuclideanSpace ℝ (Fin n) :=
  xc + δe • (xc - xn)

/-- Definitional unfolding of `nmExpand`. -/
theorem nmExpand_def (xc xn : EuclideanSpace ℝ (Fin n)) (δe : ℝ) :
    nmExpand xc xn δe = xc + δe • (xc - xn) := rfl

/-- `nmExpand` equals `nmCandidate`. -/
theorem nmExpand_eq_nmCandidate (xc xn : EuclideanSpace ℝ (Fin n)) (δe : ℝ) :
    nmExpand xc xn δe = nmCandidate xc xn δe := rfl

/-- Nelder–Mead outside-contraction candidate `x^{oc} = xc + δoc • (xc - xn)`
(with `0 < δoc < 1`). -/
@[expose, nolint defsWithUnderscore]
def nmOutsideContract (xc xn : EuclideanSpace ℝ (Fin n)) (δoc : ℝ) : EuclideanSpace ℝ (Fin n) :=
  xc + δoc • (xc - xn)

/-- Definitional unfolding of `nmOutsideContract`. -/
theorem nmOutsideContract_def (xc xn : EuclideanSpace ℝ (Fin n)) (δoc : ℝ) :
    nmOutsideContract xc xn δoc = xc + δoc • (xc - xn) := rfl

/-- `nmOutsideContract` equals `nmCandidate`. -/
theorem nmOutsideContract_eq_nmCandidate (xc xn : EuclideanSpace ℝ (Fin n)) (δoc : ℝ) :
    nmOutsideContract xc xn δoc = nmCandidate xc xn δoc := rfl

/-- Convex-combination decomposition `x^{oc} = (1 - δoc) • xc + δoc • x^r` between `xc` and
`nmReflect xc xn`. -/
theorem nmOutsideContract_eq_convex_comb (xc xn : EuclideanSpace ℝ (Fin n)) (δoc : ℝ) :
    nmOutsideContract xc xn δoc = (1 - δoc) • xc + δoc • nmReflect xc xn := by
  rw [nmOutsideContract_def, nmReflect_def]
  module

/-- Nelder–Mead inside-contraction candidate `x^{ic} = xc + δic • (xc - xn)`
(with `-1 < δic < 0`). -/
@[expose, nolint defsWithUnderscore]
def nmInsideContract (xc xn : EuclideanSpace ℝ (Fin n)) (δic : ℝ) : EuclideanSpace ℝ (Fin n) :=
  xc + δic • (xc - xn)

/-- Definitional unfolding of `nmInsideContract`. -/
theorem nmInsideContract_def (xc xn : EuclideanSpace ℝ (Fin n)) (δic : ℝ) :
    nmInsideContract xc xn δic = xc + δic • (xc - xn) := rfl

/-- `nmInsideContract` equals `nmCandidate`. -/
theorem nmInsideContract_eq_nmCandidate (xc xn : EuclideanSpace ℝ (Fin n)) (δic : ℝ) :
    nmInsideContract xc xn δic = nmCandidate xc xn δic := rfl

/-- Convex-combination decomposition `x^{ic} = (1 + δic) • xc + (-δic) • xn` between `xc` and
`xn` (with positive weights when `-1 < δic < 0`). -/
theorem nmInsideContract_eq_convex_comb (xc xn : EuclideanSpace ℝ (Fin n)) (δic : ℝ) :
    nmInsideContract xc xn δic = (1 + δic) • xc + (-δic) • xn := by
  rw [nmInsideContract_def]
  module

private lemma affineIndependent_update_nmCandidate_imp [NeZero n]
    {x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)} (hx : AffineIndependent ℝ x)
    {δ : ℝ} (hδ : δ ≠ 0) :
    AffineIndependent ℝ
      (Function.update x (Fin.last n) (nmCandidate (nmCentroid x) (x (Fin.last n)) δ)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [affineIndependent_iff_of_fintype] at hx ⊢
  intro w hw_sum hw_vsub
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum 0,
    Finset.weightedVSubOfPoint_apply] at hw_vsub
  simp only [vsub_eq_sub, sub_zero] at hw_vsub
  rw [Fin.sum_univ_castSucc] at hw_vsub
  have hupd_cast : ∀ j : Fin n,
      Function.update x (Fin.last n) (nmCandidate (nmCentroid x) (x (Fin.last n)) δ) j.castSucc =
        x j.castSucc :=
    fun j ↦ Function.update_of_ne (Fin.castSucc_lt_last j).ne _ _
  have hupd_last :
      Function.update x (Fin.last n) (nmCandidate (nmCentroid x) (x (Fin.last n)) δ) (Fin.last n) =
        nmCandidate (nmCentroid x) (x (Fin.last n)) δ :=
    Function.update_self _ _ _
  simp only [hupd_cast, hupd_last] at hw_vsub
  let c : ℝ := w (Fin.last n) * ((1 + δ) / (n : ℝ))
  let w' : Fin (n + 1) → ℝ := Fin.snoc (fun j : Fin n ↦ w j.castSucc + c) (-δ * w (Fin.last n))
  have hw'_cast : ∀ j : Fin n, w' j.castSucc = w j.castSucc + c := fun j ↦ Fin.snoc_castSucc _ _ j
  have hw'_last : w' (Fin.last n) = -δ * w (Fin.last n) := Fin.snoc_last _ _
  have hw'_sum : ∑ i : Fin (n + 1), w' i = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [hw'_cast, hw'_last, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    have hsum_split : (∑ j : Fin n, w j.castSucc) + w (Fin.last n) = 0 := by
      rwa [Fin.sum_univ_castSucc] at hw_sum
    have hnc : (n : ℝ) * c = w (Fin.last n) * (1 + δ) := by
      dsimp only [c]; field_simp
    linarith
  have hw'_vsub : Finset.univ.weightedVSub x w' = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw'_sum 0,
      Finset.weightedVSubOfPoint_apply]
    simp only [vsub_eq_sub, sub_zero]
    rw [Fin.sum_univ_castSucc]
    simp only [hw'_cast, hw'_last, add_smul, Finset.sum_add_distrib]
    have hcand : w (Fin.last n) • nmCandidate (nmCentroid x) (x (Fin.last n)) δ =
        (∑ j : Fin n, c • x j.castSucc) + (-δ * w (Fin.last n)) • x (Fin.last n) := by
      rw [nmCandidate_def, nmCentroid_def, ← Finset.smul_sum]
      have hcoef : w (Fin.last n) • ((1 / (n : ℝ)) • ∑ j : Fin n, x j.castSucc +
          δ • ((1 / (n : ℝ)) • ∑ j : Fin n, x j.castSucc - x (Fin.last n))) =
          c • (∑ j : Fin n, x j.castSucc) + (-δ * w (Fin.last n)) • x (Fin.last n) := by
        dsimp only [c]
        ext k
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      exact hcoef
    rw [add_assoc, ← hcand]
    exact hw_vsub
  have hw'_zero := hx w' hw'_sum hw'_vsub
  have hlast_zero : w (Fin.last n) = 0 := by
    have h0 := hw'_zero (Fin.last n)
    rw [hw'_last, mul_eq_zero, neg_eq_zero, or_iff_right hδ] at h0
    exact h0
  have hc_zero : c = 0 := by simp [c, hlast_zero]
  intro i
  refine Fin.lastCases hlast_zero (fun j ↦ ?_) i
  have hj := hw'_zero j.castSucc
  rwa [hw'_cast, hc_zero, add_zero] at hj

/-- Exact simplex non-degeneracy equivalence under Nelder–Mead vertex replacement: in positive
dimension `[NeZero n]` and for any nonzero step parameter `δ ≠ 0`, replacing `x (Fin.last n)` by
`nmCandidate (nmCentroid x) (x (Fin.last n)) δ` preserves `AffineIndependent ℝ`. -/
theorem affineIndependent_update_nmCandidate_iff [NeZero n]
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : δ ≠ 0) :
    AffineIndependent ℝ
        (Function.update x (Fin.last n) (nmCandidate (nmCentroid x) (x (Fin.last n)) δ)) ↔
      AffineIndependent ℝ x := by
  refine ⟨fun hupd ↦ ?_, fun hx ↦ affineIndependent_update_nmCandidate_imp hx hδ⟩
  let x' := Function.update x (Fin.last n) (nmCandidate (nmCentroid x) (x (Fin.last n)) δ)
  have hinv := affineIndependent_update_nmCandidate_imp hupd (inv_ne_zero hδ)
  have hrec : Function.update x' (Fin.last n)
      (nmCandidate (nmCentroid x') (x' (Fin.last n)) (δ⁻¹)) = x := by
    have hcent : nmCentroid x' = nmCentroid x := nmCentroid_update_last x _
    have hlast : x' (Fin.last n) = nmCandidate (nmCentroid x) (x (Fin.last n)) δ :=
      Function.update_self _ _ _
    have hval : nmCandidate (nmCentroid x') (x' (Fin.last n)) (δ⁻¹) = x (Fin.last n) := by
      rw [hcent, hlast, nmCandidate_def, nmCandidate_def]
      ext k
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      ring
    ext i
    by_cases hi : i = Fin.last n
    · subst hi; simp [hval]
    · simp [x', hi]
  rwa [hrec] at hinv

/-- Nelder–Mead reflection (`δ = 1`) preserves `AffineIndependent ℝ` in positive dimension. -/
theorem affineIndependent_update_nmReflect_iff [NeZero n]
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    AffineIndependent ℝ
        (Function.update x (Fin.last n) (nmReflect (nmCentroid x) (x (Fin.last n)))) ↔
      AffineIndependent ℝ x := by
  rw [nmReflect_eq_nmCandidate]
  exact affineIndependent_update_nmCandidate_iff x one_ne_zero

/-- Nelder–Mead expansion (`1 < δe`) preserves `AffineIndependent ℝ` in positive dimension. -/
theorem affineIndependent_update_nmExpand_iff [NeZero n]
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) {δe : ℝ} (hδe : 1 < δe) :
    AffineIndependent ℝ
        (Function.update x (Fin.last n) (nmExpand (nmCentroid x) (x (Fin.last n)) δe)) ↔
      AffineIndependent ℝ x :=
  affineIndependent_update_nmCandidate_iff x (by linarith)

/-- Nelder–Mead outside contraction (`0 < δoc`) preserves `AffineIndependent ℝ` in positive
dimension. -/
theorem affineIndependent_update_nmOutsideContract_iff [NeZero n]
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) {δoc : ℝ} (hδoc : 0 < δoc) :
    AffineIndependent ℝ
        (Function.update x (Fin.last n) (nmOutsideContract (nmCentroid x) (x (Fin.last n)) δoc)) ↔
      AffineIndependent ℝ x :=
  affineIndependent_update_nmCandidate_iff x hδoc.ne'

/-- Nelder–Mead inside contraction (`δic < 0`) preserves `AffineIndependent ℝ` in positive
dimension. -/
theorem affineIndependent_update_nmInsideContract_iff [NeZero n]
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) {δic : ℝ} (hδic : δic < 0) :
    AffineIndependent ℝ
        (Function.update x (Fin.last n) (nmInsideContract (nmCentroid x) (x (Fin.last n)) δic)) ↔
      AffineIndependent ℝ x :=
  affineIndependent_update_nmCandidate_iff x hδic.ne

/-- Sharpness at `δ = 0`: replacing `x (Fin.last n)` by the centroid `nmCentroid x` collapses the
simplex into an affine hyperplane (`¬ AffineIndependent ℝ`). -/
theorem not_affineIndependent_update_nmCentroid [NeZero n]
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    ¬ AffineIndependent ℝ (Function.update x (Fin.last n) (nmCentroid x)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [affineIndependent_iff_of_fintype]
  intro h
  let w : Fin (n + 1) → ℝ := Fin.snoc (fun _ : Fin n ↦ 1 / (n : ℝ)) (-1)
  have hw_sum : ∑ i : Fin (n + 1), w i = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [w, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  have hw_vsub :
      Finset.univ.weightedVSub (Function.update x (Fin.last n) (nmCentroid x)) w = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum 0,
      Finset.weightedVSubOfPoint_apply]
    simp only [vsub_eq_sub, sub_zero]
    rw [Fin.sum_univ_castSucc]
    have hsum_eq : ∑ j : Fin n,
        (1 / (n : ℝ)) • Function.update x (Fin.last n) (nmCentroid x) j.castSucc =
        nmCentroid x := by
      rw [← Finset.smul_sum, nmCentroid_def]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ Function.update_of_ne (Fin.castSucc_lt_last j).ne _ _
    simp only [w, Fin.snoc_castSucc, Fin.snoc_last, Function.update_self, neg_one_smul, hsum_eq,
      add_neg_cancel]
  have hlast := h w hw_sum hw_vsub (Fin.last n)
  simp [w] at hlast

/-- Valid `best_ψ`-ordered Nelder–Mead simplex `𝕏_s` in a sampling pool `T ⊆ ℝⁿ`:
positive dimension `0 < n`, all `n + 1` vertices in `T`, affine independence in `ℝⁿ`, and adjacent
ordering `x j.castSucc = bestPsi X c ψ stamp (x j.castSucc) (x j.succ)`. -/
@[expose, nolint defsWithUnderscore]
def IsOrderedSimplex {J : Type*} [Fintype J]
    (X : Set (EuclideanSpace ℝ (Fin n))) (c : J → EuclideanSpace ℝ (Fin n) → EReal)
    (ψ : EuclideanSpace ℝ (Fin n) → EReal) (stamp : EuclideanSpace ℝ (Fin n) → ℕ)
    (T : Set (EuclideanSpace ℝ (Fin n)))
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < n ∧ (∀ i : Fin (n + 1), x i ∈ T) ∧ AffineIndependent ℝ x ∧
    ∀ j : Fin n, IsBetterPsi X c ψ stamp (x j.castSucc) (x j.succ)

/-- Definitional unfolding of `IsOrderedSimplex`. -/
theorem isOrderedSimplex_def {J : Type*} [Fintype J]
    (X : Set (EuclideanSpace ℝ (Fin n))) (c : J → EuclideanSpace ℝ (Fin n) → EReal)
    (ψ : EuclideanSpace ℝ (Fin n) → EReal) (stamp : EuclideanSpace ℝ (Fin n) → ℕ)
    (T : Set (EuclideanSpace ℝ (Fin n)))
    (x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    IsOrderedSimplex X c ψ stamp T x =
      (0 < n ∧ (∀ i : Fin (n + 1), x i ∈ T) ∧ AffineIndependent ℝ x ∧
        ∀ j : Fin n, IsBetterPsi X c ψ stamp (x j.castSucc) (x j.succ)) := rfl

/-- Characterization of `IsOrderedSimplex`. -/
@[simp, grind =]
theorem isOrderedSimplex_iff {J : Type*} [Fintype J]
    {X : Set (EuclideanSpace ℝ (Fin n))} {c : J → EuclideanSpace ℝ (Fin n) → EReal}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} {stamp : EuclideanSpace ℝ (Fin n) → ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n))}
    {x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)} :
    IsOrderedSimplex X c ψ stamp T x ↔
      0 < n ∧ (∀ i : Fin (n + 1), x i ∈ T) ∧ AffineIndependent ℝ x ∧
        ∀ j : Fin n, IsBetterPsi X c ψ stamp (x j.castSucc) (x j.succ) := Iff.rfl

/-- Every `IsOrderedSimplex` has pairwise distinct (`Injective`) vertices. -/
theorem IsOrderedSimplex.injective {J : Type*} [Fintype J]
    {X : Set (EuclideanSpace ℝ (Fin n))} {c : J → EuclideanSpace ℝ (Fin n) → EReal}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} {stamp : EuclideanSpace ℝ (Fin n) → ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n))} {x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)}
    (hs : IsOrderedSimplex X c ψ stamp T x) : Function.Injective x :=
  hs.2.2.1.injective

/-- Every `IsOrderedSimplex` spans a vertex finset of cardinality `n + 1`. -/
theorem IsOrderedSimplex.card_objImage {J : Type*} [Fintype J]
    {X : Set (EuclideanSpace ℝ (Fin n))} {c : J → EuclideanSpace ℝ (Fin n) → EReal}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} {stamp : EuclideanSpace ℝ (Fin n) → ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n))} {x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)}
    (hs : IsOrderedSimplex X c ψ stamp T x) :
    (@Finset.image _ _ (Classical.decEq _) x Finset.univ).card = n + 1 :=
  (@Finset.card_image_of_injective _ _ _ (Classical.decEq _) Finset.univ hs.injective).trans
    (Finset.card_fin (n + 1))

/-- Full pairwise `IsBetterPsi` monotonicity `i ≤ k → IsBetterPsi ... (x i) (x k)` across an
ordered simplex in `T ⊆ X` when `stamp` is injective on `T`. -/
theorem IsOrderedSimplex.isBetterPsi_of_le {J : Type*} [Fintype J]
    {X : Set (EuclideanSpace ℝ (Fin n))} {c : J → EuclideanSpace ℝ (Fin n) → EReal}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} {stamp : EuclideanSpace ℝ (Fin n) → ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n))} {x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)}
    (hs : IsOrderedSimplex X c ψ stamp T x) (hTX : T ⊆ X) (hinj : Set.InjOn stamp T)
    {i k : Fin (n + 1)} (hik : i ≤ k) :
    IsBetterPsi X c ψ stamp (x i) (x k) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k.1 = i.1 + d := ⟨k.1 - i.1, by omega⟩
  induction d generalizing k with
  | zero =>
      have hik_eq : i = k := Fin.ext (by omega)
      subst hik_eq
      exact isBetterPsi_refl (x i)
  | succ d ih =>
      let m : Fin n := ⟨i.1 + d, by omega⟩
      have hm_le : i ≤ m.castSucc := Fin.le_def.mpr (by simp [m])
      have hstep1 := ih (k := m.castSucc) hm_le (by simp [m])
      have hstep2 := hs.2.2.2 m
      have hmk : m.succ = k := Fin.ext (by simp [m, hd, Nat.add_assoc])
      rw [hmk] at hstep2
      exact isBetterPsi_trans hTX hinj (hs.2.1 i) (hs.2.1 m.castSucc) (hs.2.1 k) hstep1 hstep2

/-- Vertex `x 0` of an `IsOrderedSimplex` is `IsBetterPsi` than every vertex `x i`. -/
theorem IsOrderedSimplex.best_first {J : Type*} [Fintype J]
    {X : Set (EuclideanSpace ℝ (Fin n))} {c : J → EuclideanSpace ℝ (Fin n) → EReal}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} {stamp : EuclideanSpace ℝ (Fin n) → ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n))} {x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)}
    (hs : IsOrderedSimplex X c ψ stamp T x) (hTX : T ⊆ X) (hinj : Set.InjOn stamp T)
    (i : Fin (n + 1)) :
    IsBetterPsi X c ψ stamp (x 0) (x i) :=
  hs.isBetterPsi_of_le hTX hinj (Fin.zero_le i)

/-- Vertex `x (Fin.last n)` of an `IsOrderedSimplex` is the worst vertex (`IsBetterPsi` dominated
by every `x i`). -/
theorem IsOrderedSimplex.worst_last {J : Type*} [Fintype J]
    {X : Set (EuclideanSpace ℝ (Fin n))} {c : J → EuclideanSpace ℝ (Fin n) → EReal}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} {stamp : EuclideanSpace ℝ (Fin n) → ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n))} {x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)}
    (hs : IsOrderedSimplex X c ψ stamp T x) (hTX : T ⊆ X) (hinj : Set.InjOn stamp T)
    (i : Fin (n + 1)) :
    IsBetterPsi X c ψ stamp (x i) (x (Fin.last n)) :=
  hs.isBetterPsi_of_le hTX hinj (Fin.le_last i)

/-- Standard two-dimensional non-degenerate simplex `(0, e₀, e₁)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def exampleOrderedSimplex2 : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]

/-- Concrete non-vacuity witness showing `exampleOrderedSimplex2` satisfies `IsOrderedSimplex`
simultaneously with `T ⊆ X` and `Set.InjOn stamp T` on a finite cache `Vk` in `ℝ²`, with a
nontrivial linear constraint and scalar objective `x ↦ x₀ + 2 x₁`. -/
theorem isOrderedSimplex_exampleOrderedSimplex2 :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let c : Fin 1 → EuclideanSpace ℝ (Fin 2) → EReal := fun _ x ↦ ((x 0 + x 1 - 1 : ℝ) : EReal)
    let ψ : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ ((x 0 + 2 * x 1 : ℝ) : EReal)
    let Vk : Set (EuclideanSpace ℝ (Fin 2)) := Set.range exampleOrderedSimplex2
    let stamp : EuclideanSpace ℝ (Fin 2) → ℕ := fun x ↦
      @ite _ (x 0 = 1) (Classical.propDecidable _) 1
        (@ite _ (x 1 = 1) (Classical.propDecidable _) 2 0)
    let T := nmCandidatePool Vk 0 1 1
    IsOrderedSimplex X c ψ stamp T exampleOrderedSimplex2 ∧ T ⊆ X ∧ Set.InjOn stamp T := by
  intro X c ψ Vk stamp T
  refine ⟨⟨by decide, ?_, ?_, ?_⟩, Set.subset_univ T, ?_⟩
  · intro i
    rw [mem_nmCandidatePool_iff]
    refine ⟨⟨i, rfl⟩, ?_⟩
    rw [sub_zero, one_mul, linfNorm_eq_sup']
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    fin_cases i <;> fin_cases k <;> simp [exampleOrderedSimplex2]
  · rw [affineIndependent_iff_of_fintype]
    intro w hw_sum hw_vsub
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum 0,
      Finset.weightedVSubOfPoint_apply] at hw_vsub
    rw [Fin.sum_univ_three] at hw_vsub
    have h1 : w 1 = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hw_vsub
      simpa [exampleOrderedSimplex2] using h
    have h2 : w 2 = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hw_vsub
      simpa [exampleOrderedSimplex2] using h
    have h0 : w 0 = 0 := by
      rw [Fin.sum_univ_three, h1, h2] at hw_sum
      linarith
    intro i; fin_cases i <;> assumption
  · intro j
    have hfeas : ∀ k : Fin 3, exampleOrderedSimplex2 k ∈ feasibleSet X c := fun k ↦ by
      rw [mem_feasibleSet_iff]
      refine ⟨Set.mem_univ _, fun _ ↦ ?_⟩
      dsimp only [c]
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      fin_cases k <;> simp [exampleOrderedSimplex2]
    fin_cases j
    · have hlt : ψ (exampleOrderedSimplex2 0) < ψ (exampleOrderedSimplex2 1) := by
        dsimp only [ψ]
        rw [EReal.coe_lt_coe_iff]
        simp [exampleOrderedSimplex2]
      have hb : PsiDominates X c ψ (exampleOrderedSimplex2 0) (exampleOrderedSimplex2 1) ∨
          constraintViolation X c (exampleOrderedSimplex2 0) <
            constraintViolation X c (exampleOrderedSimplex2 1) :=
        Or.inl (Or.inl ⟨hfeas 0, hfeas 1, hlt⟩)
      exact (ite_eq_left (h := Classical.propDecidable _) hb).symm
    · have hlt : ψ (exampleOrderedSimplex2 1) < ψ (exampleOrderedSimplex2 2) := by
        dsimp only [ψ]
        rw [EReal.coe_lt_coe_iff]
        simp [exampleOrderedSimplex2]
      have hb : PsiDominates X c ψ (exampleOrderedSimplex2 1) (exampleOrderedSimplex2 2) ∨
          constraintViolation X c (exampleOrderedSimplex2 1) <
            constraintViolation X c (exampleOrderedSimplex2 2) :=
        Or.inl (Or.inl ⟨hfeas 1, hfeas 2, hlt⟩)
      exact (ite_eq_left (h := Classical.propDecidable _) hb).symm
  · rintro x ⟨⟨i, rfl⟩, -⟩ y ⟨⟨k, rfl⟩, -⟩ hst
    fin_cases i <;> fin_cases k <;> simp [stamp, exampleOrderedSimplex2] at hst ⊢

end SimplexGeometry

end NelderMeadSearch

end Papers.arxiv_2504_02986
