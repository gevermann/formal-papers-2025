module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. M. Nieto, S. Zarrinkamar, "Hidden
   $sl(2)-$Symmetry of the Generalized Landau-Zener Vibronic Model", arXiv:2502.21145 (v1),
   https://arxiv.org/abs/2502.21145, DOI: https://doi.org/10.1016/j.aop.2025.170126. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.BetheAnsatz
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2502_21145.VibronicModel
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz

import PaperLib.Algebra.Polynomial.NodalDerivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourth-Order Bethe Ansatz and Schwartz / $L^2(\mathbb{R})$ Vibronic Eigenstates

Formalization of Section 4 of L. M. Nieto and S. Zarrinkamar, *"Hidden $sl(2)-$Symmetry of the
Generalized Landau-Zener Vibronic Model"* (`arXiv:2502.21145v1`):

1. **General second-order Bethe ansatz (Eqs. (24)–(25))**: bridges to
   `Polynomial.secondOrderBethe_poly_eq`, `Polynomial.eval_secondOrderBethe_div_nodal`, and
   `Polynomial.secondOrderBethe_eq_zero_iff` from `PaperLib.Algebra.Polynomial.BetheAnsatz`,
   plus `paperBrokenGeneralFormLHS` and `exists_paperGeneralForm_omitted_denom_counterexample`.
2. **Fourth-order vibronic Bethe ansatz (Eqs. (26)–(28))**: `vibronicQuarticBetheResidue`,
   `vibronicQuarticBethePoly`, `vibronicQuarticPolyOp_nodal_eq`,
   `eval_vibronicQuarticPolyOp_div_nodal`, `eval_vibronicQuarticPolyOp_div_nodal_sub_residues`,
   `vibronicQuarticPolyOp_nodal_eq_zero_iff`, `vibronicQuarticBetheResidue_singleton`, and
   `exists_paperBetheResidue_restrict_discrepancy`.
3. **Schwartz space and `L²(ℝ)` eigenfunction lifting**: `gaussianPolySchwartz`,
   `vibronicSchwartzState`, `memLp_vibronicSchwartzState`,
   `vibronicSchwartzState_ne_zero_of_ne_zero`, and `isVibronicSol_vibronicSchwartzState_of_nodal`.
4. **Physical exact-solution witnesses**: `vibronic_witness_n_zero` (`n = 0`) and
   `vibronic_witness_n_one` (`n = 1`).

All results are proved under standard Lean axioms.

## Discrepancies with the printed preprint

* Eq. (25) of `arXiv:2502.21145v1` writes `-c₀ - ∑ Res[H_QES y / y, z = zᵢ]` on the
  left-hand side, omitting both `(H_QES y) / y` and the pole denominators `1 / (z - zᵢ)`
  (`paperBrokenGeneralFormLHS`, `exists_paperGeneralForm_omitted_denom_counterexample`).
* Eqs. (26)–(27) and Eq. (28) propagate the sign and omitted-commutator discrepancies of Eq. (9),
  printing `-F zᵢ²` without `-F` in the residue equation and `-F ∑ zᵢ` in the parameter
  restriction (`exists_paperBetheResidue_restrict_discrepancy`).
-/

public noncomputable section

namespace Papers.arxiv_2502_21145

open Polynomial
open scoped SchwartzMap

/-! ### 1. General second-order Bethe ansatz and Eq. (25) discrepancy -/

/-- Bridge to Zhang's second-order polynomial Bethe ansatz identity. -/
theorem secondOrderBethe_ansatz_poly_eq {𝕜 ι : Type*} [Field 𝕜] [DecidableEq ι]
    {P₄ P₃ P₂ : 𝕜[X]} (h4 : P₄ ∈ degreeLT 𝕜 5) (h3 : P₃ ∈ degreeLT 𝕜 4)
    (h2 : P₂ ∈ degreeLT 𝕜 3) {s : Finset ι} {r : ι → 𝕜} (hrs : Set.InjOn r s) :
    P₄ * derivative^[2] (Lagrange.nodal s r) + P₃ * (Lagrange.nodal s r).derivative +
        P₂ * Lagrange.nodal s r =
      (∑ i ∈ s, C (Polynomial.secondOrderBetheResidue P₄ P₃ s r i) *
        Lagrange.nodal (s.erase i) r) +
        Polynomial.secondOrderBethePoly P₄ P₃ P₂ s r * Lagrange.nodal s r :=
  Polynomial.secondOrderBethe_poly_eq h4 h3 h2 hrs

/-- Pointwise meromorphic form of the second-order Bethe ansatz away from nodes `r i`. -/
theorem eval_secondOrderBethe_ansatz_div_nodal {𝕜 ι : Type*} [Field 𝕜] [DecidableEq ι]
    {P₄ P₃ P₂ : 𝕜[X]} (h4 : P₄ ∈ degreeLT 𝕜 5) (h3 : P₃ ∈ degreeLT 𝕜 4)
    (h2 : P₂ ∈ degreeLT 𝕜 3) {s : Finset ι} {r : ι → 𝕜} (hrs : Set.InjOn r s)
    {z : 𝕜} (hz : ∀ i ∈ s, z ≠ r i) :
    (P₄ * derivative^[2] (Lagrange.nodal s r) + P₃ * (Lagrange.nodal s r).derivative +
        P₂ * Lagrange.nodal s r).eval z / (Lagrange.nodal s r).eval z - P₂.coeff 0 -
        ∑ i ∈ s, Polynomial.secondOrderBetheResidue P₄ P₃ s r i / (z - r i) =
      (Polynomial.secondOrderBethePoly P₄ P₃ P₂ s r - C (P₂.coeff 0)).eval z :=
  Polynomial.eval_secondOrderBethe_div_nodal h4 h3 h2 hrs hz

/-- Explicit expanded right-hand side of `\label{General Form}` (`main.tex` lines 355–359). -/
theorem eval_secondOrderBethe_div_nodal_generalForm {𝕜 ι : Type*} [Field 𝕜] [LinearOrder ι]
    {P₄ P₃ P₂ : 𝕜[X]} (h4 : P₄ ∈ degreeLT 𝕜 5) (h3 : P₃ ∈ degreeLT 𝕜 4)
    (h2 : P₂ ∈ degreeLT 𝕜 3) {s : Finset ι} {r : ι → 𝕜} (hrs : Set.InjOn r s)
    {z : 𝕜} (hz : ∀ i ∈ s, z ≠ r i) :
    (P₄ * derivative^[2] (Lagrange.nodal s r) + P₃ * (Lagrange.nodal s r).derivative +
        P₂ * Lagrange.nodal s r).eval z / (Lagrange.nodal s r).eval z - P₂.coeff 0 -
        ∑ i ∈ s, Polynomial.secondOrderBetheResidue P₄ P₃ s r i / (z - r i) =
      ((s.card : 𝕜) * ((s.card : 𝕜) - 1) * P₄.coeff 4 +
          (s.card : 𝕜) * P₃.coeff 3 + P₂.coeff 2) * z ^ 2 +
        ((2 * ((s.card : 𝕜) - 1) * P₄.coeff 4 + P₃.coeff 3) * (∑ i ∈ s, r i) +
          (s.card : 𝕜) * ((s.card : 𝕜) - 1) * P₄.coeff 3 +
          (s.card : 𝕜) * P₃.coeff 2 + P₂.coeff 1) * z +
        ((2 * ((s.card : 𝕜) - 1) * P₄.coeff 4 + P₃.coeff 3) * (∑ i ∈ s, r i ^ 2) +
          2 * P₄.coeff 4 * (∑ j ∈ s, ∑ k ∈ s.filter (j < ·), r j * r k) +
          (2 * ((s.card : 𝕜) - 1) * P₄.coeff 3 + P₃.coeff 2) * (∑ i ∈ s, r i) +
          (s.card : 𝕜) * ((s.card : 𝕜) - 1) * P₄.coeff 2 + (s.card : 𝕜) * P₃.coeff 1) := by
  rw [Polynomial.eval_secondOrderBethe_div_nodal h4 h3 h2 hrs hz,
    Polynomial.secondOrderBethePoly_eq_sum_lt]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

/-- Bridge to Zhang's second-order Bethe ansatz vanishing characterization. -/
theorem secondOrderBethe_ansatz_eq_zero_iff {𝕜 ι : Type*} [Field 𝕜] [DecidableEq ι]
    {P₄ P₃ P₂ : 𝕜[X]} (h4 : P₄ ∈ degreeLT 𝕜 5) (h3 : P₃ ∈ degreeLT 𝕜 4)
    (h2 : P₂ ∈ degreeLT 𝕜 3) {s : Finset ι} {r : ι → 𝕜} (hrs : Set.InjOn r s) :
    P₄ * derivative^[2] (Lagrange.nodal s r) + P₃ * (Lagrange.nodal s r).derivative +
        P₂ * Lagrange.nodal s r = 0 ↔
      (∀ i ∈ s, Polynomial.secondOrderBetheResidue P₄ P₃ s r i = 0) ∧
        Polynomial.secondOrderBethePoly P₄ P₃ P₂ s r = 0 :=
  Polynomial.secondOrderBethe_eq_zero_iff h4 h3 h2 hrs

/-- Literal left-hand side printed in `main.tex` line 353, omitting both
`(H_QES y) / y` and the pole denominators `1 / (z - r i)`. -/
def paperBrokenGeneralFormLHS {𝕜 ι : Type*} [Field 𝕜] [DecidableEq ι]
    (P₄ P₃ P₂ : 𝕜[X]) (s : Finset ι) (r : ι → 𝕜) : 𝕜 :=
  -(P₂.coeff 0) - ∑ i ∈ s, Polynomial.secondOrderBetheResidue P₄ P₃ s r i

/-- Definitional unfolding of `paperBrokenGeneralFormLHS`. -/
theorem paperBrokenGeneralFormLHS_def {𝕜 ι : Type*} [Field 𝕜] [DecidableEq ι] :
    (paperBrokenGeneralFormLHS : 𝕜[X] → 𝕜[X] → 𝕜[X] → Finset ι → (ι → 𝕜) → 𝕜) =
      fun P₄ P₃ P₂ s r ↦
        -(P₂.coeff 0) - ∑ i ∈ s, Polynomial.secondOrderBetheResidue P₄ P₃ s r i := by rfl

/-- Evaluation of `paperBrokenGeneralFormLHS`. -/
@[simp, grind =]
theorem paperBrokenGeneralFormLHS_apply {𝕜 ι : Type*} [Field 𝕜] [DecidableEq ι]
    (P₄ P₃ P₂ : 𝕜[X]) (s : Finset ι) (r : ι → 𝕜) :
    paperBrokenGeneralFormLHS P₄ P₃ P₂ s r =
      -(P₂.coeff 0) - ∑ i ∈ s, Polynomial.secondOrderBetheResidue P₄ P₃ s r i := by
  rw [paperBrokenGeneralFormLHS_def]

/-- Counterexamples demonstrating why the omitted `(H_QES y) / y` and `1 / (z - zᵢ)` factors in
`main.tex` line 353 are essential:
(a) the broken equation can hold identically for all `z : ℚ` while `P₄ y'' + P₃ y' + P₂ y ≠ 0`;
(b) the broken left-hand side differs from `(secondOrderBethePoly - C c₀).eval 1` (`-1 ≠ 1`),
whereas `eval_secondOrderBethe_div_nodal` holds identically. -/
theorem exists_paperGeneralForm_omitted_denom_counterexample :
    (∃ (P₄ P₃ P₂ : ℚ[X]) (s : Finset (Fin 1)) (r : Fin 1 → ℚ),
      s.Nonempty ∧ Set.InjOn r s ∧ P₄ ∈ degreeLT ℚ 5 ∧ P₃ ∈ degreeLT ℚ 4 ∧ P₂ ∈ degreeLT ℚ 3 ∧
        (∀ z : ℚ, paperBrokenGeneralFormLHS P₄ P₃ P₂ s r =
          (Polynomial.secondOrderBethePoly P₄ P₃ P₂ s r - C (P₂.coeff 0)).eval z) ∧
        P₄ * derivative^[2] (Lagrange.nodal s r) + P₃ * (Lagrange.nodal s r).derivative +
          P₂ * Lagrange.nodal s r ≠ 0) ∧
    (∃ (P₄ P₃ P₂ : ℚ[X]) (s : Finset (Fin 1)) (r : Fin 1 → ℚ) (z : ℚ),
      s.Nonempty ∧ Set.InjOn r s ∧ P₄ ∈ degreeLT ℚ 5 ∧ P₃ ∈ degreeLT ℚ 4 ∧ P₂ ∈ degreeLT ℚ 3 ∧
        (∀ i ∈ s, z ≠ r i) ∧
        paperBrokenGeneralFormLHS P₄ P₃ P₂ s r = -1 ∧
        (Polynomial.secondOrderBethePoly P₄ P₃ P₂ s r - C (P₂.coeff 0)).eval z = 1 ∧
        paperBrokenGeneralFormLHS P₄ P₃ P₂ s r ≠
          (Polynomial.secondOrderBethePoly P₄ P₃ P₂ s r - C (P₂.coeff 0)).eval z ∧
        ∀ w : ℚ, (∀ i ∈ s, w ≠ r i) →
          (P₄ * derivative^[2] (Lagrange.nodal s r) + P₃ * (Lagrange.nodal s r).derivative +
            P₂ * Lagrange.nodal s r).eval w / (Lagrange.nodal s r).eval w - P₂.coeff 0 -
            ∑ i ∈ s, Polynomial.secondOrderBetheResidue P₄ P₃ s r i / (w - r i) =
            (Polynomial.secondOrderBethePoly P₄ P₃ P₂ s r - C (P₂.coeff 0)).eval w) := by
  have hsing : ∀ (s : Finset (Fin 1)), s = {0} → Set.InjOn (![0] : Fin 1 → ℚ) s := by
    intro s _ i _ j _ _; exact Subsingleton.elim i j
  have hC_deg3 : ∀ c : ℚ, (C c : ℚ[X]) ∈ degreeLT ℚ 3 := fun c ↦
    mem_degreeLT.mpr (degree_C_le.trans_lt (by norm_num))
  have hC_deg4 : ∀ c : ℚ, (C c : ℚ[X]) ∈ degreeLT ℚ 4 := fun c ↦
    mem_degreeLT.mpr (degree_C_le.trans_lt (by norm_num))
  have hX_deg3 : (C (1 : ℚ) * X : ℚ[X]) ∈ degreeLT ℚ 3 :=
    mem_degreeLT.mpr <| by simp
  constructor
  · refine ⟨0, -C 1, C 1, {0}, ![0], ⟨0, Finset.mem_singleton_self 0⟩, hsing {0} rfl,
      Submodule.zero_mem _, ?_, hC_deg3 1, fun z ↦ ?_, ?_⟩
    · rw [Submodule.neg_mem_iff]; exact hC_deg4 1
    · simp only [paperBrokenGeneralFormLHS_apply, Polynomial.secondOrderBetheResidue_apply,
        Finset.sum_singleton, eval_neg, eval_C, eval_zero, zero_mul, zero_add, coeff_C_zero,
        sub_neg_eq_add, neg_add_cancel]
      rw [Polynomial.secondOrderBethePoly_def]
      simp [Finset.card_singleton, coeff_one]
    · intro h
      have h1 := congr_arg (eval (0 : ℚ)) h
      simp [Lagrange.nodal_eq] at h1
  · refine ⟨0, C 1, C 1 * X, {0}, ![0], 1, ⟨0, Finset.mem_singleton_self 0⟩, hsing {0} rfl,
      Submodule.zero_mem _, hC_deg4 1, hX_deg3, fun i hi ↦ ?_, ?_, ?_, ?_, fun w hw ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hi]; norm_num
    · simp [paperBrokenGeneralFormLHS_apply, Polynomial.secondOrderBetheResidue_apply]
    · rw [Polynomial.secondOrderBethePoly_def]
      simp [Finset.card_singleton, coeff_one, coeff_X]
    · simp only [paperBrokenGeneralFormLHS_apply, Polynomial.secondOrderBetheResidue_apply,
        Polynomial.secondOrderBethePoly_def]
      simp [Finset.card_singleton, coeff_one, coeff_X]; norm_num
    · exact Polynomial.eval_secondOrderBethe_div_nodal (Submodule.zero_mem _) (hC_deg4 1) hX_deg3
        (hsing {0} rfl) hw

/-! ### 2. Fourth-order vibronic Bethe ansatz -/

/-- Bethe ansatz residue at node `i` of `vibronicQuarticPolyOp F E₁ E₂ v` applied to
`Lagrange.nodal s r` (correcting `\label{Residues}`, `main.tex` lines 377–386). -/
def vibronicQuarticBetheResidue {𝕜 ι : Type*} [Field 𝕜] [DecidableEq ι]
    (F E₁ E₂ : 𝕜) (s : Finset ι) (r : ι → 𝕜) (i : ι) : 𝕜 :=
  (1 / 4 : 𝕜) * Lagrange.nodalFourthSum s r i - r i * Lagrange.nodalThirdSum s r i +
    (r i ^ 2 - (F / 2) * r i + (E₁ / 2 + E₂ / 2 - 1)) * Lagrange.nodalSecondSum s r i +
    (F * r i ^ 2 + (1 - E₂ - E₁) * r i - F)

/-- Unapplied unfolding equation for `vibronicQuarticBetheResidue`. -/
theorem vibronicQuarticBetheResidue_def {𝕜 ι : Type*} [Field 𝕜] [DecidableEq ι]
    (F E₁ E₂ : 𝕜) (s : Finset ι) (r : ι → 𝕜) :
    vibronicQuarticBetheResidue F E₁ E₂ s r = fun i ↦
      (1 / 4 : 𝕜) * Lagrange.nodalFourthSum s r i - r i * Lagrange.nodalThirdSum s r i +
        (r i ^ 2 - (F / 2) * r i + (E₁ / 2 + E₂ / 2 - 1)) * Lagrange.nodalSecondSum s r i +
        (F * r i ^ 2 + (1 - E₂ - E₁) * r i - F) := by rfl

/-- Evaluates `vibronicQuarticBetheResidue` at node `i`. -/
@[simp, grind =]
theorem vibronicQuarticBetheResidue_apply {𝕜 ι : Type*} [Field 𝕜] [DecidableEq ι]
    (F E₁ E₂ : 𝕜) (s : Finset ι) (r : ι → 𝕜) (i : ι) :
    vibronicQuarticBetheResidue F E₁ E₂ s r i =
      (1 / 4 : 𝕜) * Lagrange.nodalFourthSum s r i - r i * Lagrange.nodalThirdSum s r i +
        (r i ^ 2 - (F / 2) * r i + (E₁ / 2 + E₂ / 2 - 1)) * Lagrange.nodalSecondSum s r i +
        (F * r i ^ 2 + (1 - E₂ - E₁) * r i - F) := by rfl

/-- Linear quotient polynomial in the fourth-order vibronic Bethe ansatz expansion. -/
def vibronicQuarticBethePoly {𝕜 ι : Type*} [Field 𝕜]
    (F E₁ E₂ v : 𝕜) (s : Finset ι) (r : ι → 𝕜) : 𝕜[X] :=
  C (F * ((s.card : 𝕜) + 1 - E₂)) * X +
    C (E₁ * E₂ - v ^ 2 + F * (∑ i ∈ s, r i) + (s.card : 𝕜) * ((s.card : 𝕜) - 1) +
      (s.card : 𝕜) * (1 - E₂ - E₁))

/-- Unapplied unfolding equation for `vibronicQuarticBethePoly`. -/
theorem vibronicQuarticBethePoly_def {𝕜 ι : Type*} [Field 𝕜] :
    (vibronicQuarticBethePoly : 𝕜 → 𝕜 → 𝕜 → 𝕜 → Finset ι → (ι → 𝕜) → 𝕜[X]) =
      fun F E₁ E₂ v s r ↦
        C (F * ((s.card : 𝕜) + 1 - E₂)) * X +
          C (E₁ * E₂ - v ^ 2 + F * (∑ i ∈ s, r i) + (s.card : 𝕜) * ((s.card : 𝕜) - 1) +
            (s.card : 𝕜) * (1 - E₂ - E₁)) := by rfl

/-- Constant coefficient of `vibronicQuarticBethePoly`. -/
@[simp, grind =]
theorem coeff_vibronicQuarticBethePoly_zero {𝕜 ι : Type*} [Field 𝕜]
    (F E₁ E₂ v : 𝕜) (s : Finset ι) (r : ι → 𝕜) :
    (vibronicQuarticBethePoly F E₁ E₂ v s r).coeff 0 =
      E₁ * E₂ - v ^ 2 + F * (∑ i ∈ s, r i) + (s.card : 𝕜) * ((s.card : 𝕜) - 1) +
        (s.card : 𝕜) * (1 - E₂ - E₁) := by
  rw [vibronicQuarticBethePoly_def]; simp only [coeff_add, coeff_C_mul_X, coeff_C]; simp

/-- Linear (`X`) coefficient of `vibronicQuarticBethePoly`. -/
@[simp, grind =]
theorem coeff_vibronicQuarticBethePoly_one {𝕜 ι : Type*} [Field 𝕜]
    (F E₁ E₂ v : 𝕜) (s : Finset ι) (r : ι → 𝕜) :
    (vibronicQuarticBethePoly F E₁ E₂ v s r).coeff 1 = F * ((s.card : 𝕜) + 1 - E₂) := by
  rw [vibronicQuarticBethePoly_def]; simp only [coeff_add, coeff_C_mul_X, coeff_C]; simp

/-- Higher coefficients (`n ≥ 2`) of `vibronicQuarticBethePoly` vanish. -/
@[simp, grind =]
theorem coeff_vibronicQuarticBethePoly_of_two_le {𝕜 ι : Type*} [Field 𝕜]
    (F E₁ E₂ v : 𝕜) (s : Finset ι) (r : ι → 𝕜) {n : ℕ} (hn : 2 ≤ n) :
    (vibronicQuarticBethePoly F E₁ E₂ v s r).coeff n = 0 := by
  rw [vibronicQuarticBethePoly_def]
  simp only [coeff_add, coeff_C_mul_X, coeff_C]
  simp [show n ≠ 1 by omega, show n ≠ 0 by omega]

/-- Characterizes `vibronicQuarticBethePoly F E₁ E₂ v s r = 0` via its linear and constant
coefficients. -/
theorem vibronicQuarticBethePoly_eq_zero_iff {𝕜 ι : Type*} [Field 𝕜]
    (F E₁ E₂ v : 𝕜) (s : Finset ι) (r : ι → 𝕜) :
    vibronicQuarticBethePoly F E₁ E₂ v s r = 0 ↔
      F * ((s.card : 𝕜) + 1 - E₂) = 0 ∧
        v ^ 2 - E₁ * E₂ = F * (∑ i ∈ s, r i) + (s.card : 𝕜) * ((s.card : 𝕜) - 1) +
          (s.card : 𝕜) * (1 - E₂ - E₁) := by
  constructor
  · intro h
    have h1 := coeff_vibronicQuarticBethePoly_one F E₁ E₂ v s r
    have h0 := coeff_vibronicQuarticBethePoly_zero F E₁ E₂ v s r
    rw [h, coeff_zero] at h1 h0
    exact ⟨h1.symm, by linear_combination h0⟩
  · rintro ⟨h1, h0⟩
    rw [vibronicQuarticBethePoly_def]; dsimp only
    have hc0 : E₁ * E₂ - v ^ 2 + F * (∑ i ∈ s, r i) + (s.card : 𝕜) * ((s.card : 𝕜) - 1) +
        (s.card : 𝕜) * (1 - E₂ - E₁) = 0 := by linear_combination -h0
    rw [h1, hc0]; simp

private lemma vibronic_X_sq_mul_nodal_erase {R ι : Type*} [CommRing R] [DecidableEq ι]
    {s : Finset ι} {r : ι → R} {i : ι} (hi : i ∈ s) :
    X ^ 2 * Lagrange.nodal (s.erase i) r =
      (X + C (r i)) * Lagrange.nodal s r + C (r i ^ 2) * Lagrange.nodal (s.erase i) r := by
  rw [sq, mul_assoc, Lagrange.X_mul_nodal_erase hi, mul_add, mul_left_comm,
    Lagrange.X_mul_nodal_erase hi]; simp only [map_pow]; ring

private lemma vibronic_eval_sum_C_mul_nodal_erase_div {K ι : Type*} [Field K] [DecidableEq ι]
    (s : Finset ι) (r : ι → K) (c : ι → K) {x : K} (hx : ∀ i ∈ s, x ≠ r i) :
    (∑ i ∈ s, C (c i) * Lagrange.nodal (s.erase i) r).eval x / (Lagrange.nodal s r).eval x =
      ∑ i ∈ s, ((1 : K) / (x - r i)) * c i := by
  rw [eval_finsetSum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hxne : x - r i ≠ 0 := sub_ne_zero.mpr (hx i hi)
  have hQine : (Lagrange.nodal (s.erase i) r).eval x ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun j hj ↦ hx j (Finset.mem_of_mem_erase hj)
  have hfac :
      (Lagrange.nodal s r).eval x = (x - r i) * (Lagrange.nodal (s.erase i) r).eval x := by
    conv_lhs => rw [Lagrange.nodal_eq_mul_nodal_erase hi]; simp
  rw [eval_mul, eval_C, ← div_eq_mul_inv, hfac]; field_simp [hxne, hQine]

/-- Fourth-order Bethe ansatz polynomial decomposition for `vibronicQuarticPolyOp` on
`Lagrange.nodal s r` when `r` is injective on `s`. -/
theorem vibronicQuarticPolyOp_nodal_eq {𝕜 ι : Type*} [Field 𝕜] [DecidableEq ι]
    (F E₁ E₂ v : 𝕜) {s : Finset ι} {r : ι → 𝕜} (hrs : Set.InjOn r s) :
    vibronicQuarticPolyOp F E₁ E₂ v (Lagrange.nodal s r) =
      (∑ i ∈ s, C (vibronicQuarticBetheResidue F E₁ E₂ s r i) *
        Lagrange.nodal (s.erase i) r) +
        vibronicQuarticBethePoly F E₁ E₂ v s r * Lagrange.nodal s r := by
  rw [vibronicQuarticPolyOp_apply, Lagrange.fourth_derivative_nodal_eq_sum hrs,
    Lagrange.third_derivative_nodal_eq_sum hrs, Lagrange.second_derivative_nodal_eq_sum hrs,
    Lagrange.derivative_nodal]
  set S₄ := Lagrange.nodalFourthSum s r
  set S₃ := Lagrange.nodalThirdSum s r
  set S₂ := Lagrange.nodalSecondSum s r
  let Q := Lagrange.nodal s r
  let Qi := fun i ↦ Lagrange.nodal (s.erase i) r
  have h4 : (1 / 4 : 𝕜) • (∑ i ∈ s, C (S₄ i) * Qi i) =
      ∑ i ∈ s, C ((1 / 4 : 𝕜) * S₄ i) * Qi i := by
    rw [smul_eq_C_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← map_mul]
  have h3 : -X * (∑ i ∈ s, C (S₃ i) * Qi i) =
      ∑ i ∈ s, C (-(r i * S₃ i)) * Qi i := by
    rw [Finset.mul_sum]
    have hsplit : ∑ i ∈ s, (-X) * (C (S₃ i) * Qi i) =
        ∑ i ∈ s, (-(C (S₃ i) * Q) + C (-(r i * S₃ i)) * Qi i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [neg_mul, mul_left_comm, Lagrange.X_mul_nodal_erase hi]
        simp only [map_neg, map_mul]; ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, ← map_sum,
      Lagrange.sum_nodalThirdSum_eq_zero hrs, map_zero, zero_mul, neg_zero, zero_add]
  have h2 : (X ^ 2 - C (F / 2) * X + C (E₁ / 2 + E₂ / 2 - 1)) * (∑ i ∈ s, C (S₂ i) * Qi i) =
      C ((s.card : 𝕜) * ((s.card : 𝕜) - 1)) * Q +
        ∑ i ∈ s, C ((r i ^ 2 - (F / 2) * r i + (E₁ / 2 + E₂ / 2 - 1)) * S₂ i) * Qi i := by
    rw [Finset.mul_sum]
    have hsplit : ∑ i ∈ s, (X ^ 2 - C (F / 2) * X + C (E₁ / 2 + E₂ / 2 - 1)) *
          (C (S₂ i) * Qi i) =
        ∑ i ∈ s, ((C (S₂ i) * X + C (r i * S₂ i - (F / 2) * S₂ i)) * Q +
          C ((r i ^ 2 - (F / 2) * r i + (E₁ / 2 + E₂ / 2 - 1)) * S₂ i) * Qi i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hmul : (X ^ 2 - C (F / 2) * X + C (E₁ / 2 + E₂ / 2 - 1)) * (C (S₂ i) * Qi i) =
            C (S₂ i) * (X ^ 2 * Qi i) - C ((F / 2) * S₂ i) * (X * Qi i) +
              C ((E₁ / 2 + E₂ / 2 - 1) * S₂ i) * Qi i := by
          simp only [map_mul]; ring
        rw [hmul, vibronic_X_sq_mul_nodal_erase hi, Lagrange.X_mul_nodal_erase hi]
        simp only [map_sub, map_add, map_mul, map_pow]; ring
    rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← map_sum, ← map_sum, Finset.sum_sub_distrib,
      Lagrange.sum_nodalSecondSum_eq_zero s r, Lagrange.sum_mul_nodalSecondSum_eq hrs,
      show ∑ i ∈ s, (F / 2) * S₂ i = (F / 2) * ∑ i ∈ s, S₂ i from by rw [Finset.mul_sum],
      Lagrange.sum_nodalSecondSum_eq_zero s r]
    simp only [mul_zero, sub_zero, map_zero, zero_mul, zero_add]
  have h1 : (C F * X ^ 2 + C (1 - E₂ - E₁) * X - C F) * (∑ i ∈ s, Qi i) =
      (C ((s.card : 𝕜) * F) * X + C (F * (∑ i ∈ s, r i) + (s.card : 𝕜) * (1 - E₂ - E₁))) * Q +
        ∑ i ∈ s, C (F * r i ^ 2 + (1 - E₂ - E₁) * r i - F) * Qi i := by
    rw [Finset.mul_sum]
    have hsplit : ∑ i ∈ s, (C F * X ^ 2 + C (1 - E₂ - E₁) * X - C F) * Qi i =
        ∑ i ∈ s, ((C F * X + C (F * r i + (1 - E₂ - E₁))) * Q +
          C (F * r i ^ 2 + (1 - E₂ - E₁) * r i - F) * Qi i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hmul : (C F * X ^ 2 + C (1 - E₂ - E₁) * X - C F) * Qi i =
            C F * (X ^ 2 * Qi i) + C (1 - E₂ - E₁) * (X * Qi i) - C F * Qi i := by ring
        rw [hmul, vibronic_X_sq_mul_nodal_erase hi, Lagrange.X_mul_nodal_erase hi]
        simp only [map_sub, map_add, map_mul, map_pow]; ring
    rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← map_sum, ← map_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, map_add, map_mul]
  have hres : (∑ i ∈ s, C ((1 / 4 : 𝕜) * S₄ i) * Qi i) +
      (∑ i ∈ s, C (-(r i * S₃ i)) * Qi i) +
      (∑ i ∈ s, C ((r i ^ 2 - (F / 2) * r i + (E₁ / 2 + E₂ / 2 - 1)) * S₂ i) * Qi i) +
      (∑ i ∈ s, C (F * r i ^ 2 + (1 - E₂ - E₁) * r i - F) * Qi i) =
      ∑ i ∈ s, C (vibronicQuarticBetheResidue F E₁ E₂ s r i) * Qi i := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [vibronicQuarticBetheResidue_apply]
      simp only [map_add, map_sub, map_neg]; ring
  dsimp only [Q, Qi] at h4 h3 h2 h1 hres
  rw [h4, sub_eq_add_neg, ← neg_mul, h3, h2, h1, vibronicQuarticBethePoly_def]
  dsimp only
  calc _ = ((∑ i ∈ s, C ((1 / 4 : 𝕜) * S₄ i) * Lagrange.nodal (s.erase i) r) +
        (∑ i ∈ s, C (-(r i * S₃ i)) * Lagrange.nodal (s.erase i) r) +
        (∑ i ∈ s, C ((r i ^ 2 - (F / 2) * r i + (E₁ / 2 + E₂ / 2 - 1)) * S₂ i) *
          Lagrange.nodal (s.erase i) r) +
        (∑ i ∈ s, C (F * r i ^ 2 + (1 - E₂ - E₁) * r i - F) *
          Lagrange.nodal (s.erase i) r)) +
        (C ((s.card : 𝕜) * ((s.card : 𝕜) - 1)) +
          (C ((s.card : 𝕜) * F) * X + C (F * (∑ i ∈ s, r i) + (s.card : 𝕜) * (1 - E₂ - E₁))) +
          (C (-F * (E₂ - 1)) * X + C (E₁ * E₂ - v ^ 2))) * Lagrange.nodal s r := by ring
    _ = _ := by
        rw [hres]
        congr 1; congr 1
        simp only [map_add, map_sub, map_mul, map_neg, map_one]; ring

/-- Pointwise meromorphic Bethe ansatz identity (`\label{subs}`, `main.tex` lines 367–374) for
`vibronicQuarticPolyOp` divided by `Lagrange.nodal s r` away from nodes `r i`. -/
theorem eval_vibronicQuarticPolyOp_div_nodal {𝕜 ι : Type*} [Field 𝕜] [DecidableEq ι]
    (F E₁ E₂ v : 𝕜) {s : Finset ι} {r : ι → 𝕜} (hrs : Set.InjOn r s)
    {z : 𝕜} (hx : ∀ i ∈ s, z ≠ r i) :
    (vibronicQuarticPolyOp F E₁ E₂ v (Lagrange.nodal s r)).eval z /
        (Lagrange.nodal s r).eval z =
      (E₁ * E₂ - v ^ 2) +
        (1 / 4 : 𝕜) * ∑ i ∈ s, (1 / (z - r i)) * Lagrange.nodalFourthSum s r i -
        z * ∑ i ∈ s, (1 / (z - r i)) * Lagrange.nodalThirdSum s r i +
        (z ^ 2 - (F / 2) * z + (E₁ / 2 + E₂ / 2 - 1)) *
          ∑ i ∈ s, (1 / (z - r i)) * Lagrange.nodalSecondSum s r i +
        (F * z ^ 2 + z * (1 - E₂ - E₁) - F) * ∑ i ∈ s, (1 / (z - r i)) -
        F * (E₂ - 1) * z := by
  have hne : (Lagrange.nodal s r).eval z ≠ 0 := Lagrange.eval_nodal_not_at_node hx
  rw [vibronicQuarticPolyOp_apply, smul_eq_C_mul]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, add_div, sub_div,
    mul_div_assoc]
  rw [Lagrange.eval_fourth_derivative_nodal_div_eval_eq_sum hrs hx,
    Lagrange.eval_third_derivative_nodal_div_eval_eq_sum hrs hx,
    Lagrange.eval_second_derivative_nodal_div_eval_eq_sum hrs hx,
    eval_derivative_nodal_div_eval s r hx, div_self hne, mul_one]
  ring

/-- Residue-separated pointwise form of the fourth-order Bethe ansatz identity away from the
nodes `r i`. -/
theorem eval_vibronicQuarticPolyOp_div_nodal_sub_residues {𝕜 ι : Type*} [Field 𝕜] [DecidableEq ι]
    (F E₁ E₂ v : 𝕜) {s : Finset ι} {r : ι → 𝕜} (hrs : Set.InjOn r s)
    {z : 𝕜} (hx : ∀ i ∈ s, z ≠ r i) :
    (vibronicQuarticPolyOp F E₁ E₂ v (Lagrange.nodal s r)).eval z /
          (Lagrange.nodal s r).eval z -
        ∑ i ∈ s, vibronicQuarticBetheResidue F E₁ E₂ s r i / (z - r i) =
      (vibronicQuarticBethePoly F E₁ E₂ v s r).eval z := by
  have hsum := vibronic_eval_sum_C_mul_nodal_erase_div s r
    (vibronicQuarticBetheResidue F E₁ E₂ s r) hx
  simp_rw [one_div_mul_eq_div] at hsum
  rw [vibronicQuarticPolyOp_nodal_eq F E₁ E₂ v hrs, eval_add, eval_mul, add_div,
    mul_div_cancel_right₀ _ (Lagrange.eval_nodal_not_at_node hx), hsum]; ring

/-- Exact Bethe ansatz characterization (`\label{Residues}` and `\label{restrict}`) for
`vibronicQuarticPolyOp F E₁ E₂ v (Lagrange.nodal s r) = 0` when `r` is injective on `s`. -/
theorem vibronicQuarticPolyOp_nodal_eq_zero_iff {𝕜 ι : Type*} [Field 𝕜] [DecidableEq ι]
    (F E₁ E₂ v : 𝕜) {s : Finset ι} {r : ι → 𝕜} (hrs : Set.InjOn r s) :
    vibronicQuarticPolyOp F E₁ E₂ v (Lagrange.nodal s r) = 0 ↔
      (∀ i ∈ s, vibronicQuarticBetheResidue F E₁ E₂ s r i = 0) ∧
        F * ((s.card : 𝕜) + 1 - E₂) = 0 ∧
        v ^ 2 - E₁ * E₂ =
          F * (∑ i ∈ s, r i) + (s.card : 𝕜) * ((s.card : 𝕜) - 1) +
            (s.card : 𝕜) * (1 - E₂ - E₁) := by
  rw [vibronicQuarticPolyOp_nodal_eq F E₁ E₂ v hrs, ← vibronicQuarticBethePoly_eq_zero_iff]
  constructor
  · intro heq
    have hres : ∀ i ∈ s, vibronicQuarticBetheResidue F E₁ E₂ s r i = 0 := fun i hi ↦ by
      have heval := congr_arg (eval (r i)) heq
      rw [eval_zero, eval_add, eval_mul, Lagrange.eval_nodal_at_node hi, mul_zero, add_zero,
        eval_finsetSum, ← Finset.add_sum_erase _ _ hi, Finset.sum_eq_zero (fun j hj ↦ by
          rw [eval_mul, Lagrange.eval_nodal_erase_of_ne hi (Finset.mem_erase.mp hj).1, mul_zero]),
        add_zero, eval_mul, eval_C, ← Lagrange.eval_nodal_derivative_eval_node_eq hi] at heval
      exact (mul_eq_zero.mp heval).resolve_right (Lagrange.eval_derivative_nodal_ne_zero hrs hi)
    rw [Finset.sum_eq_zero (fun i hi ↦ by rw [hres i hi, map_zero, zero_mul]), zero_add,
      mul_eq_zero] at heq
    exact ⟨hres, heq.resolve_right Lagrange.nodal_ne_zero⟩
  · rintro ⟨hres, hpoly⟩
    rw [Finset.sum_eq_zero (fun i hi ↦ by rw [hres i hi, map_zero, zero_mul]), hpoly, zero_mul,
      add_zero]

/-- Specialization of `vibronicQuarticBetheResidue` to a single root `s = {i}` (`n = 1`,
`main.tex` line 388). -/
theorem vibronicQuarticBetheResidue_singleton {𝕜 ι : Type*} [Field 𝕜] [DecidableEq ι]
    (F E₁ E₂ : 𝕜) (i : ι) (r : ι → 𝕜) :
    vibronicQuarticBetheResidue F E₁ E₂ {i} r i = F * r i ^ 2 + (1 - E₂ - E₁) * r i - F := by
  rw [vibronicQuarticBetheResidue_apply, Lagrange.nodalFourthSum_apply,
    Lagrange.nodalThirdSum_apply, Lagrange.nodalSecondSum_apply, Finset.erase_singleton]
  simp

/-- Printed Bethe residue expression from `main.tex` lines 378–386. -/
def paperQuarticBetheResidue {𝕜 ι : Type*} [Field 𝕜] [DecidableEq ι]
    (F E₁ E₂ : 𝕜) (s : Finset ι) (r : ι → 𝕜) (i : ι) : 𝕜 :=
  (1 / 4 : 𝕜) * Lagrange.nodalFourthSum s r i - r i * Lagrange.nodalThirdSum s r i +
    (r i ^ 2 + (F / 2) * r i + (E₁ / 2 + E₂ / 2 - 1)) * Lagrange.nodalSecondSum s r i +
    (-(F * r i ^ 2) + r i * (1 - E₂ - E₁))

/-- Definitional unfolding of `paperQuarticBetheResidue`. -/
theorem paperQuarticBetheResidue_def {𝕜 ι : Type*} [Field 𝕜] [DecidableEq ι]
    (F E₁ E₂ : 𝕜) (s : Finset ι) (r : ι → 𝕜) :
    paperQuarticBetheResidue F E₁ E₂ s r = fun i ↦
      (1 / 4 : 𝕜) * Lagrange.nodalFourthSum s r i - r i * Lagrange.nodalThirdSum s r i +
        (r i ^ 2 + (F / 2) * r i + (E₁ / 2 + E₂ / 2 - 1)) * Lagrange.nodalSecondSum s r i +
        (-(F * r i ^ 2) + r i * (1 - E₂ - E₁)) := by rfl

/-- Evaluation of `paperQuarticBetheResidue`. -/
@[simp, grind =]
theorem paperQuarticBetheResidue_apply {𝕜 ι : Type*} [Field 𝕜] [DecidableEq ι]
    (F E₁ E₂ : 𝕜) (s : Finset ι) (r : ι → 𝕜) (i : ι) :
    paperQuarticBetheResidue F E₁ E₂ s r i =
      (1 / 4 : 𝕜) * Lagrange.nodalFourthSum s r i - r i * Lagrange.nodalThirdSum s r i +
        (r i ^ 2 + (F / 2) * r i + (E₁ / 2 + E₂ / 2 - 1)) * Lagrange.nodalSecondSum s r i +
        (-(F * r i ^ 2) + r i * (1 - E₂ - E₁)) := by rfl

/-- Printed right-hand side of `\label{restrict}` (`main.tex` line 403). -/
def paperBetheRestrictRHS {𝕜 ι : Type*} [Field 𝕜]
    (F E₁ E₂ : 𝕜) (s : Finset ι) (r : ι → 𝕜) : 𝕜 :=
  -F * (∑ i ∈ s, r i) + (s.card : 𝕜) * ((s.card : 𝕜) - 1) + (s.card : 𝕜) * (1 - E₂ - E₁)

/-- Definitional unfolding of `paperBetheRestrictRHS`. -/
theorem paperBetheRestrictRHS_def {𝕜 ι : Type*} [Field 𝕜] :
    (paperBetheRestrictRHS : 𝕜 → 𝕜 → 𝕜 → Finset ι → (ι → 𝕜) → 𝕜) = fun F E₁ E₂ s r ↦
      -F * (∑ i ∈ s, r i) + (s.card : 𝕜) * ((s.card : 𝕜) - 1) +
        (s.card : 𝕜) * (1 - E₂ - E₁) := by rfl

/-- Evaluation of `paperBetheRestrictRHS`. -/
@[simp, grind =]
theorem paperBetheRestrictRHS_apply {𝕜 ι : Type*} [Field 𝕜]
    (F E₁ E₂ : 𝕜) (s : Finset ι) (r : ι → 𝕜) :
    paperBetheRestrictRHS F E₁ E₂ s r =
      -F * (∑ i ∈ s, r i) + (s.card : 𝕜) * ((s.card : 𝕜) - 1) +
        (s.card : 𝕜) * (1 - E₂ - E₁) := by rfl

/-- Counterexample on the genuine `n = 1` exact solution `F = 3, v = 1, E₂ = 2, E₁ = -1, z₁ = 1`
refuting the printed `\label{Residues}` (`-F z₁² + z₁(1 - E₂ - E₁)`) and `\label{restrict}`
(`-F ∑ zᵢ`) equations in `main.tex` lines 385, 388, and 403. -/
theorem exists_paperBetheResidue_restrict_discrepancy :
    ∃ (F E₁ E₂ v : ℝ) (s : Finset (Fin 1)) (r : Fin 1 → ℝ),
      s.Nonempty ∧ Set.InjOn r s ∧
        (∀ i ∈ s, vibronicQuarticBetheResidue F E₁ E₂ s r i = 0) ∧
        F * ((s.card : ℝ) + 1 - E₂) = 0 ∧
        v ^ 2 - E₁ * E₂ = F * (∑ i ∈ s, r i) + (s.card : ℝ) * ((s.card : ℝ) - 1) +
          (s.card : ℝ) * (1 - E₂ - E₁) ∧
        vibronicQuarticPolyOp F E₁ E₂ v (Lagrange.nodal s r) = 0 ∧
        (∃ i ∈ s, paperQuarticBetheResidue F E₁ E₂ s r i ≠ 0) ∧
        v ^ 2 - E₁ * E₂ ≠ paperBetheRestrictRHS F E₁ E₂ s r := by
  have hrs : Set.InjOn (![1] : Fin 1 → ℝ) ({0} : Finset (Fin 1)) :=
    fun i _ j _ _ ↦ Subsingleton.elim i j
  have hres : ∀ i ∈ ({0} : Finset (Fin 1)),
      vibronicQuarticBetheResidue (3 : ℝ) (-1) 2 {0} ![1] i = 0 := by
    intro i hi; rw [Finset.mem_singleton.mp hi, vibronicQuarticBetheResidue_singleton]; norm_num
  have hen : (3 : ℝ) * ((({0} : Finset (Fin 1)).card : ℝ) + 1 - 2) = 0 := by norm_num
  have hrest : (1 : ℝ) ^ 2 - (-1) * 2 =
      3 * (∑ i ∈ ({0} : Finset (Fin 1)), (![1] : Fin 1 → ℝ) i) +
        (({0} : Finset (Fin 1)).card : ℝ) * ((({0} : Finset (Fin 1)).card : ℝ) - 1) +
        (({0} : Finset (Fin 1)).card : ℝ) * (1 - 2 - (-1)) := by norm_num
  refine ⟨3, -1, 2, 1, {0}, ![1], ⟨0, Finset.mem_singleton_self 0⟩, hrs, hres, hen, hrest,
    (vibronicQuarticPolyOp_nodal_eq_zero_iff 3 (-1) 2 1 hrs).mpr ⟨hres, hen, hrest⟩,
    ⟨0, Finset.mem_singleton_self 0, ?_⟩, ?_⟩
  · simp [paperQuarticBetheResidue_apply]; norm_num
  · simp [paperBetheRestrictRHS_apply]; norm_num

/-! ### 3. Schwartz space and `L²(ℝ)` eigenfunction lifting -/

private lemma hasTemperateGrowth_poly_eval (p : ℝ[X]) :
    Function.HasTemperateGrowth (fun z : ℝ ↦ p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      convert hp.add hq using 1
      ext z; simp only [eval_add, Pi.add_apply]
  | monomial k c =>
      have hm : Function.HasTemperateGrowth ((fun _ : ℝ ↦ c) * (fun z : ℝ ↦ z) ^ k) :=
        (Function.HasTemperateGrowth.const c).mul (Function.HasTemperateGrowth.id'.pow k)
      convert hm using 1
      ext z; simp only [eval_monomial, Pi.mul_apply, Pi.pow_apply]

/-- Schwartz-space lift of `gaussianGauge (fun t ↦ p.eval t)` built from
`TauCeti.hermiteSchwartzMap 0` and `SchwartzMap.smulLeftCLM`. -/
def gaussianPolySchwartz (p : ℝ[X]) : 𝓢(ℝ, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (fun z : ℝ ↦ Real.sqrt (Real.sqrt Real.pi) * p.eval z)
    (TauCeti.hermiteSchwartzMap 0)

/-- Unapplied unfolding equation for `gaussianPolySchwartz`. -/
theorem gaussianPolySchwartz_def :
    gaussianPolySchwartz = fun p : ℝ[X] ↦
      SchwartzMap.smulLeftCLM ℝ (fun z : ℝ ↦ Real.sqrt (Real.sqrt Real.pi) * p.eval z)
        (TauCeti.hermiteSchwartzMap 0) := by rfl

/-- Pointwise evaluation of `gaussianPolySchwartz p` equals `gaussianGauge (fun t ↦ p.eval t)`. -/
@[simp, grind =]
theorem gaussianPolySchwartz_apply (p : ℝ[X]) (z : ℝ) :
    gaussianPolySchwartz p z = gaussianGauge (fun t ↦ p.eval t) z := by
  have hpi : Real.sqrt (Real.sqrt Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne'
  have htg : Function.HasTemperateGrowth
      (fun t : ℝ ↦ Real.sqrt (Real.sqrt Real.pi) * p.eval t) :=
    (Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_poly_eval p)
  rw [gaussianPolySchwartz_def]; dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply htg, TauCeti.hermiteSchwartzMap_apply,
    TauCeti.hermiteFunction_zero, smul_eq_mul, gaussianGauge_apply]
  field_simp [hpi]

/-- Coercion of `gaussianPolySchwartz p` to `ℝ → ℝ`. -/
theorem coe_gaussianPolySchwartz (p : ℝ[X]) :
    (gaussianPolySchwartz p : ℝ → ℝ) = gaussianGauge (fun t ↦ p.eval t) :=
  funext (gaussianPolySchwartz_apply p)

/-- Physical-coordinate Schwartz eigenfunction ansatz associated with polynomial factor `p`,
obtained by rescaling and shifting `gaussianPolySchwartz p`. -/
def vibronicSchwartzState {ħ m Ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hΩ : 0 < Ω)
    (F₂ : ℝ) (p : ℝ[X]) : 𝓢(ℝ, ℝ) :=
  SchwartzMap.compSubConstCLM ℝ (F₂ / (m * Ω ^ 2))
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      (ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 (Real.sqrt (ħ / (m * Ω)))⁻¹
          (inv_ne_zero (Real.sqrt_pos.mpr (div_pos hħ (mul_pos hm hΩ))).ne')))
      (gaussianPolySchwartz p))

/-- Definitional unfolding of `vibronicSchwartzState`. -/
theorem vibronicSchwartzState_def {ħ m Ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hΩ : 0 < Ω)
    (F₂ : ℝ) (p : ℝ[X]) :
    vibronicSchwartzState hħ hm hΩ F₂ p =
      SchwartzMap.compSubConstCLM ℝ (F₂ / (m * Ω ^ 2))
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
          (ContinuousLinearEquiv.unitsEquivAut ℝ
            (Units.mk0 (Real.sqrt (ħ / (m * Ω)))⁻¹
              (inv_ne_zero (Real.sqrt_pos.mpr (div_pos hħ (mul_pos hm hΩ))).ne')))
          (gaussianPolySchwartz p)) := by rfl

/-- Pointwise evaluation of `vibronicSchwartzState` matches the physical `shiftTransform` and
`scaleTransform` pullback of `gaussianGauge (fun t ↦ p.eval t)`. -/
@[simp]
theorem vibronicSchwartzState_apply {ħ m Ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hΩ : 0 < Ω)
    (F₂ : ℝ) (p : ℝ[X]) (x : ℝ) :
    vibronicSchwartzState hħ hm hΩ F₂ p x =
      shiftTransform (-(F₂ / (m * Ω ^ 2)))
        (scaleTransform (Real.sqrt (ħ / (m * Ω)))⁻¹ (gaussianGauge (fun t ↦ p.eval t))) x := by
  rw [vibronicSchwartzState_def, SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0, gaussianPolySchwartz_apply,
    shiftTransform_apply, scaleTransform_apply, sub_eq_add_neg, mul_comm]

/-- Coercion of `vibronicSchwartzState` to `ℝ → ℝ`. -/
theorem coe_vibronicSchwartzState {ħ m Ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hΩ : 0 < Ω)
    (F₂ : ℝ) (p : ℝ[X]) :
    (vibronicSchwartzState hħ hm hΩ F₂ p : ℝ → ℝ) =
      shiftTransform (-(F₂ / (m * Ω ^ 2)))
        (scaleTransform (Real.sqrt (ħ / (m * Ω)))⁻¹ (gaussianGauge (fun t ↦ p.eval t))) :=
  funext (vibronicSchwartzState_apply hħ hm hΩ F₂ p)

/-- Every `vibronicSchwartzState` belongs to `L²(ℝ)` (`MemLp ... 2 volume`). -/
theorem memLp_vibronicSchwartzState {ħ m Ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hΩ : 0 < Ω)
    (F₂ : ℝ) (p : ℝ[X]) :
    MeasureTheory.MemLp (vibronicSchwartzState hħ hm hΩ F₂ p) 2 MeasureTheory.volume :=
  (vibronicSchwartzState hħ hm hΩ F₂ p).memLp 2 MeasureTheory.volume

/-- A nonzero polynomial `p : ℝ[X]` produces a nonzero physical state `vibronicSchwartzState`. -/
theorem vibronicSchwartzState_ne_zero_of_ne_zero {ħ m Ω : ℝ} (hħ : 0 < ħ) (hm : 0 < m)
    (hΩ : 0 < Ω) (F₂ : ℝ) {p : ℝ[X]} (hp : p ≠ 0) :
    (vibronicSchwartzState hħ hm hΩ F₂ p : ℝ → ℝ) ≠ 0 := by
  intro hzero
  apply hp
  refine Polynomial.funext fun z ↦ ?_
  have hℓ : Real.sqrt (ħ / (m * Ω)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hħ (mul_pos hm hΩ))).ne'
  have hmne : m ≠ 0 := hm.ne'
  have hΩne : Ω ≠ 0 := hΩ.ne'
  have hx := congrFun hzero (F₂ / (m * Ω ^ 2) + Real.sqrt (ħ / (m * Ω)) * z)
  rw [vibronicSchwartzState_apply, shiftTransform_apply, scaleTransform_apply,
    gaussianGauge_apply, Pi.zero_apply] at hx
  have harg : (Real.sqrt (ħ / (m * Ω)))⁻¹ *
      (F₂ / (m * Ω ^ 2) + Real.sqrt (ħ / (m * Ω)) * z + -(F₂ / (m * Ω ^ 2))) = z := by
    field_simp [hℓ, hmne, hΩne]; ring
  rw [harg, mul_eq_zero] at hx
  simpa using hx.resolve_left (Real.exp_ne_zero _)

/-- End-to-end Bethe ansatz to Schwartz / `L²(ℝ)` vibronic eigenstate theorem: any simple-root
nodal polynomial `y₁ = Lagrange.nodal s r` satisfying the fourth-order Bethe residue, energy, and
restriction equations lifts together with `y₂ = v⁻¹ * L₁ y₁` to a nontrivial pair of Schwartz and
`L²(ℝ)` eigenfunctions solving `IsVibronicSol ħ m Ω F₁ F₂ V E`. -/
theorem isVibronicSol_vibronicSchwartzState_of_nodal {ι : Type*} [DecidableEq ι]
    {ħ m Ω F₁ F₂ V E : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hΩ : 0 < Ω) (hV : V ≠ 0)
    {s : Finset ι} {r : ι → ℝ} (hrs : Set.InjOn r s)
    (hres : ∀ i ∈ s, vibronicQuarticBetheResidue (dimlessF ħ m Ω F₁ F₂)
      (dimlessE₁ ħ m Ω F₁ F₂ E) (dimlessE₂ ħ m Ω F₂ E) s r i = 0)
    (henergy : dimlessF ħ m Ω F₁ F₂ *
      ((s.card : ℝ) + 1 - dimlessE₂ ħ m Ω F₂ E) = 0)
    (hrestrict : dimlessV ħ Ω V ^ 2 -
        dimlessE₁ ħ m Ω F₁ F₂ E * dimlessE₂ ħ m Ω F₂ E =
      dimlessF ħ m Ω F₁ F₂ * (∑ i ∈ s, r i) +
        (s.card : ℝ) * ((s.card : ℝ) - 1) +
        (s.card : ℝ) * (1 - dimlessE₂ ħ m Ω F₂ E - dimlessE₁ ħ m Ω F₁ F₂ E)) :
    let y₁ : ℝ[X] := Lagrange.nodal s r
    let y₂ : ℝ[X] := C (dimlessV ħ Ω V)⁻¹ *
      vibronicFirstPolyOp (dimlessF ħ m Ω F₁ F₂) (dimlessE₁ ħ m Ω F₁ F₂ E) y₁
    let ψ₁ : 𝓢(ℝ, ℝ) := vibronicSchwartzState hħ hm hΩ F₂ y₁
    let ψ₂ : 𝓢(ℝ, ℝ) := vibronicSchwartzState hħ hm hΩ F₂ y₂
    MeasureTheory.MemLp ψ₁ 2 MeasureTheory.volume ∧
      MeasureTheory.MemLp ψ₂ 2 MeasureTheory.volume ∧
      (ψ₁ : ℝ → ℝ) ≠ 0 ∧ (ψ₂ : ℝ → ℝ) ≠ 0 ∧
      IsVibronicSol ħ m Ω F₁ F₂ V E ψ₁ ψ₂ := by
  intro y₁ y₂ ψ₁ ψ₂
  set F := dimlessF ħ m Ω F₁ F₂
  set E₁ := dimlessE₁ ħ m Ω F₁ F₂ E
  set E₂ := dimlessE₂ ħ m Ω F₂ E
  set v := dimlessV ħ Ω V
  have hv : v ≠ 0 := dimlessV_ne_zero hħ.ne' hΩ.ne' hV
  have hy₁_ne : y₁ ≠ 0 := Lagrange.nodal_ne_zero
  have hq_poly : vibronicQuarticPolyOp F E₁ E₂ v y₁ = 0 :=
    (vibronicQuarticPolyOp_nodal_eq_zero_iff F E₁ E₂ v hrs).mpr ⟨hres, henergy, hrestrict⟩
  have hy₂_ne : y₂ ≠ 0 := by
    intro hy₂0
    have hL10 : vibronicFirstPolyOp F E₁ y₁ = 0 :=
      (mul_eq_zero.mp hy₂0).resolve_left (C_ne_zero.mpr (inv_ne_zero hv))
    have hq_eq : vibronicQuarticPolyOp F E₁ E₂ v y₁ =
        vibronicSecondPolyOp E₂ (vibronicFirstPolyOp F E₁ y₁) - (v ^ 2) • y₁ := by
      rw [vibronicQuarticPolyOp_eq_comp]
      rfl
    rw [hq_poly, hL10, map_zero, zero_sub] at hq_eq
    exact hy₁_ne ((smul_eq_zero.mp (neg_eq_zero.mp hq_eq.symm)).resolve_left (pow_ne_zero 2 hv))
  refine ⟨memLp_vibronicSchwartzState hħ hm hΩ F₂ y₁,
    memLp_vibronicSchwartzState hħ hm hΩ F₂ y₂,
    vibronicSchwartzState_ne_zero_of_ne_zero hħ hm hΩ F₂ hy₁_ne,
    vibronicSchwartzState_ne_zero_of_ne_zero hħ hm hΩ F₂ hy₂_ne, ?_⟩
  rw [coe_vibronicSchwartzState, coe_vibronicSchwartzState,
    isVibronicSol_pullback_iff_vibronicQuarticOp hħ hm hΩ hV]
  refine ⟨isFourTimesDiff_poly_eval y₁, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [← eval_vibronicQuarticPolyOp F E₁ E₂ v y₁ z, hq_poly, eval_zero]
  · simp only [y₂, eval_mul, eval_C, eval_vibronicFirstPolyOp]

/-! ### 4. Concrete rational and integer physical witnesses (`n = 0` and `n = 1`) -/

/-- Exact `n = 0` physical witness at `ħ = m = Ω = 1, F₁ = -1, F₂ = 0, V = 1, E = 3 / 2` with
`y₁ = 1`, `y₂ = -X + 1`, `F = 1 ≠ 0`, and Schwartz / `L²(ℝ)` eigenstates solving
`IsVibronicSol`. -/
theorem vibronic_witness_n_zero :
    let s : Finset (Fin 0) := ∅
    let r : Fin 0 → ℝ := Fin.elim0
    let y₁ : ℝ[X] := Lagrange.nodal s r
    let y₂ : ℝ[X] := C (dimlessV 1 1 1)⁻¹ *
      vibronicFirstPolyOp (dimlessF 1 1 1 (-1) 0) (dimlessE₁ 1 1 1 (-1) 0 (3 / 2)) y₁
    let ψ₁ : 𝓢(ℝ, ℝ) := vibronicSchwartzState one_pos one_pos one_pos 0 y₁
    let ψ₂ : 𝓢(ℝ, ℝ) := vibronicSchwartzState one_pos one_pos one_pos 0 y₂
    y₁ = 1 ∧ y₂ = -X + 1 ∧
      dimlessF 1 1 1 (-1) 0 = 1 ∧
      dimlessE₂ 1 1 1 0 (3 / 2) = 1 ∧
      vibronicQuarticPolyOp (dimlessF 1 1 1 (-1) 0) (dimlessE₁ 1 1 1 (-1) 0 (3 / 2))
        (dimlessE₂ 1 1 1 0 (3 / 2)) (dimlessV 1 1 1) y₁ = 0 ∧
      MeasureTheory.MemLp ψ₁ 2 MeasureTheory.volume ∧
      MeasureTheory.MemLp ψ₂ 2 MeasureTheory.volume ∧
      (ψ₁ : ℝ → ℝ) ≠ 0 ∧ (ψ₂ : ℝ → ℝ) ≠ 0 ∧
      IsVibronicSol 1 1 1 (-1) 0 1 (3 / 2) ψ₁ ψ₂ := by
  intro s r y₁ y₂ ψ₁ ψ₂
  have hF : dimlessF 1 1 1 (-1) 0 = 1 := by simp [dimlessF_def]
  have hE₁ : dimlessE₁ 1 1 1 (-1) 0 (3 / 2) = 1 := by simp [dimlessE₁_def]; norm_num
  have hE₂ : dimlessE₂ 1 1 1 0 (3 / 2) = 1 := by simp [dimlessE₂_def]; norm_num
  have hv : dimlessV 1 1 1 = 1 := by simp [dimlessV_def]
  have hrs : Set.InjOn r s := fun i hi ↦ False.elim (Finset.notMem_empty i hi)
  have hres : ∀ i ∈ s, vibronicQuarticBetheResidue (dimlessF 1 1 1 (-1) 0)
      (dimlessE₁ 1 1 1 (-1) 0 (3 / 2)) (dimlessE₂ 1 1 1 0 (3 / 2)) s r i = 0 :=
    fun i hi ↦ False.elim (Finset.notMem_empty i hi)
  have hen : dimlessF 1 1 1 (-1) 0 *
      ((s.card : ℝ) + 1 - dimlessE₂ 1 1 1 0 (3 / 2)) = 0 := by
    rw [hF, hE₂]; simp [s]
  have hrest : dimlessV 1 1 1 ^ 2 -
      dimlessE₁ 1 1 1 (-1) 0 (3 / 2) * dimlessE₂ 1 1 1 0 (3 / 2) =
      dimlessF 1 1 1 (-1) 0 * (∑ i ∈ s, r i) + (s.card : ℝ) * ((s.card : ℝ) - 1) +
        (s.card : ℝ) * (1 - dimlessE₂ 1 1 1 0 (3 / 2) - dimlessE₁ 1 1 1 (-1) 0 (3 / 2)) := by
    rw [hF, hE₁, hE₂, hv]; simp [s]
  have hy₁ : y₁ = 1 := by simp [y₁, s, Lagrange.nodal_eq]
  have hy₂ : y₂ = -X + 1 := by
    rw [show y₂ = C (dimlessV 1 1 1)⁻¹ * vibronicFirstPolyOp (dimlessF 1 1 1 (-1) 0)
      (dimlessE₁ 1 1 1 (-1) 0 (3 / 2)) y₁ from rfl, hy₁, hF, hE₁, hv,
      vibronicFirstPolyOp_apply]
    simp
  have hq : vibronicQuarticPolyOp (dimlessF 1 1 1 (-1) 0) (dimlessE₁ 1 1 1 (-1) 0 (3 / 2))
      (dimlessE₂ 1 1 1 0 (3 / 2)) (dimlessV 1 1 1) y₁ = 0 :=
    (vibronicQuarticPolyOp_nodal_eq_zero_iff _ _ _ _ hrs).mpr ⟨hres, hen, hrest⟩
  obtain ⟨hm1, hm2, hne1, hne2, hsol⟩ := isVibronicSol_vibronicSchwartzState_of_nodal
    one_pos one_pos one_pos one_ne_zero hrs hres hen hrest
  exact ⟨hy₁, hy₂, hF, hE₂, hq, hm1, hm2, hne1, hne2, hsol⟩

/-- Exact `n = 1` physical witness at `ħ = m = Ω = 1, F₁ = -2, F₂ = 1, V = 1, E = 2` with
`s = {0}`, `r = ![1]`, `y₁ = X - 1`, `y₂ = -3 * X ^ 2 + X + 1`, `F = 3 ≠ 0`, `E₂ = 2`,
vanishing Bethe residue and restriction, and Schwartz / `L²(ℝ)` eigenstates solving
`IsVibronicSol`. -/
theorem vibronic_witness_n_one :
    let s : Finset (Fin 1) := {0}
    let r : Fin 1 → ℝ := ![1]
    let y₁ : ℝ[X] := Lagrange.nodal s r
    let y₂ : ℝ[X] := C (dimlessV 1 1 1)⁻¹ *
      vibronicFirstPolyOp (dimlessF 1 1 1 (-2) 1) (dimlessE₁ 1 1 1 (-2) 1 2) y₁
    let ψ₁ : 𝓢(ℝ, ℝ) := vibronicSchwartzState one_pos one_pos one_pos 1 y₁
    let ψ₂ : 𝓢(ℝ, ℝ) := vibronicSchwartzState one_pos one_pos one_pos 1 y₂
    y₁ = X - 1 ∧ y₂ = -3 * X ^ 2 + X + 1 ∧
      dimlessF 1 1 1 (-2) 1 = 3 ∧
      dimlessE₁ 1 1 1 (-2) 1 2 = -1 ∧
      dimlessE₂ 1 1 1 1 2 = 2 ∧
      (∀ i ∈ s, vibronicQuarticBetheResidue (dimlessF 1 1 1 (-2) 1)
        (dimlessE₁ 1 1 1 (-2) 1 2) (dimlessE₂ 1 1 1 1 2) s r i = 0) ∧
      dimlessV 1 1 1 ^ 2 - dimlessE₁ 1 1 1 (-2) 1 2 * dimlessE₂ 1 1 1 1 2 =
        dimlessF 1 1 1 (-2) 1 * (∑ i ∈ s, r i) + (s.card : ℝ) * ((s.card : ℝ) - 1) +
          (s.card : ℝ) * (1 - dimlessE₂ 1 1 1 1 2 - dimlessE₁ 1 1 1 (-2) 1 2) ∧
      vibronicQuarticPolyOp (dimlessF 1 1 1 (-2) 1) (dimlessE₁ 1 1 1 (-2) 1 2)
        (dimlessE₂ 1 1 1 1 2) (dimlessV 1 1 1) y₁ = 0 ∧
      MeasureTheory.MemLp ψ₁ 2 MeasureTheory.volume ∧
      MeasureTheory.MemLp ψ₂ 2 MeasureTheory.volume ∧
      (ψ₁ : ℝ → ℝ) ≠ 0 ∧ (ψ₂ : ℝ → ℝ) ≠ 0 ∧
      IsVibronicSol 1 1 1 (-2) 1 1 2 ψ₁ ψ₂ := by
  intro s r y₁ y₂ ψ₁ ψ₂
  have hF : dimlessF 1 1 1 (-2) 1 = 3 := by simp [dimlessF_def]; norm_num
  have hE₁ : dimlessE₁ 1 1 1 (-2) 1 2 = -1 := by simp [dimlessE₁_def]; norm_num
  have hE₂ : dimlessE₂ 1 1 1 1 2 = 2 := by simp [dimlessE₂_def]
  have hv : dimlessV 1 1 1 = 1 := by simp [dimlessV_def]
  have hrs : Set.InjOn r s := fun i _ j _ _ ↦ Subsingleton.elim i j
  have hres : ∀ i ∈ s, vibronicQuarticBetheResidue (dimlessF 1 1 1 (-2) 1)
      (dimlessE₁ 1 1 1 (-2) 1 2) (dimlessE₂ 1 1 1 1 2) s r i = 0 := by
    intro i hi
    rw [Finset.mem_singleton.mp hi, hF, hE₁, hE₂]
    dsimp only [s, r]
    rw [vibronicQuarticBetheResidue_singleton]
    simp; norm_num
  have hen : dimlessF 1 1 1 (-2) 1 *
      ((s.card : ℝ) + 1 - dimlessE₂ 1 1 1 1 2) = 0 := by
    rw [hF, hE₂]; simp [s]; norm_num
  have hrest : dimlessV 1 1 1 ^ 2 -
      dimlessE₁ 1 1 1 (-2) 1 2 * dimlessE₂ 1 1 1 1 2 =
      dimlessF 1 1 1 (-2) 1 * (∑ i ∈ s, r i) + (s.card : ℝ) * ((s.card : ℝ) - 1) +
        (s.card : ℝ) * (1 - dimlessE₂ 1 1 1 1 2 - dimlessE₁ 1 1 1 (-2) 1 2) := by
    rw [hF, hE₁, hE₂, hv]; simp [s, r]; norm_num
  have hy₁ : y₁ = X - 1 := by simp [y₁, s, r, Lagrange.nodal_eq]
  have hy₂ : y₂ = -3 * X ^ 2 + X + 1 := by
    rw [show y₂ = C (dimlessV 1 1 1)⁻¹ * vibronicFirstPolyOp (dimlessF 1 1 1 (-2) 1)
      (dimlessE₁ 1 1 1 (-2) 1 2) y₁ from rfl, hy₁, hF, hE₁, hv, vibronicFirstPolyOp_apply]
    simp [Function.iterate_succ_apply', map_ofNat]; ring
  have hq : vibronicQuarticPolyOp (dimlessF 1 1 1 (-2) 1) (dimlessE₁ 1 1 1 (-2) 1 2)
      (dimlessE₂ 1 1 1 1 2) (dimlessV 1 1 1) y₁ = 0 :=
    (vibronicQuarticPolyOp_nodal_eq_zero_iff _ _ _ _ hrs).mpr ⟨hres, hen, hrest⟩
  obtain ⟨hm1, hm2, hne1, hne2, hsol⟩ := isVibronicSol_vibronicSchwartzState_of_nodal
    one_pos one_pos one_pos one_ne_zero hrs hres hen hrest
  exact ⟨hy₁, hy₂, hF, hE₁, hE₂, hres, hrest, hq, hm1, hm2, hne1, hne2, hsol⟩

end Papers.arxiv_2502_21145
