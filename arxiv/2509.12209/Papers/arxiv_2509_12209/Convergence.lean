module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devank Mishra, Sheerin Kayenat, and Amit K. Verma, "Generalized Non-Standard Finite Difference
Method for Fractional PDEs on Non-Uniform Grids", arXiv:2509.12209 (v1),
https://arxiv.org/abs/2509.12209. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_12209.GNSFDScheme
public import Papers.arxiv_2509_12209.ClassicalGFDMOrder
public import Papers.arxiv_2509_12209.GNSFDConsistency
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases

/-!
# Error Decomposition, CFL Stability, and Convergence of the GNSFD Scheme (`arxiv-2509.12209`)

Formalizes the Section 5 stability and convergence analysis (`Devank_Intern_2025.tex`, lines
287–358) of Devank Mishra, Sheerin Kayenat, and Amit K. Verma, *Generalized Non-Standard Finite
Difference Method for Fractional PDEs on Non-Uniform Grids* (`arXiv:2509.12209`):

1. **MVT error decomposition and convergence coefficients**:
   - `Papers.arxiv_2509_12209.convCoeffA`, `Papers.arxiv_2509_12209.convCoeffB`,
     `Papers.arxiv_2509_12209.convCoeffC`, `Papers.arxiv_2509_12209.convCoeffD`,
     `Papers.arxiv_2509_12209.convCoeffE`, and `Papers.arxiv_2509_12209.convCflSum`.
   - `Papers.arxiv_2509_12209.exists_mvt_slope_product` (product-form Mean Value Theorem valid
     even at `a = b`, avoiding division by `u₀^n - U₀^n`).
   - `Papers.arxiv_2509_12209.exists_gnsfd_step_error_identity` and
     `Papers.arxiv_2509_12209.exists_gnsfd_step_error_bound` on
     `Papers.arxiv_2509_12209.gnsfdNextVal` and `Papers.arxiv_2509_12209.spatialOperatorStep`
     (with the corrected `φVal` factor on the local truncation residual `τ₀`).
2. **CFL stability equivalence and sign sharpness**:
   - `Papers.arxiv_2509_12209.gnsfdCflFactor`, the exact equivalence
     `Papers.arxiv_2509_12209.gnsfdCflFactor_lt_one_iff` for `φ > 0` and `S_sum + E_val > 0`,
     the closed-inequality sufficiency `Papers.arxiv_2509_12209.gnsfdCflFactor_le_one_of`, and
     nonpositive-step sharpness `Papers.arxiv_2509_12209.gnsfdCflFactor_ge_one_of_nonpos` /
     `Papers.arxiv_2509_12209.erratum4_nonpos_phi_counterexample`.
3. **Global error accumulation, asymptotic convergence, Erratum 4 counterexample, and non-vacuity**:
   - `Papers.arxiv_2509_12209.unscaledTruncErr`, `Papers.arxiv_2509_12209.unscaledTruncErr_eq`,
     and `Papers.arxiv_2509_12209.erratum4_unscaled_truncation_nonconvergence` refuting the
     literal unscaled truncation-error recursion `e^{n+1} = (1 - Δt) e^n + Δt`
     (`e(N) → 1 - exp (-1) > 0`).
   - `Papers.arxiv_2509_12209.gnsfdRolloutMaxErr`, quantitative global accumulation
     `Papers.arxiv_2509_12209.gnsfdRollout_error_le`, and asymptotic convergence
     `Papers.arxiv_2509_12209.tendsto_gnsfdRollout_error_zero`,
     `Papers.arxiv_2509_12209.gnsfdRollout_converges_nodeDep` (node- and step-varying
     denominators), and `Papers.arxiv_2509_12209.gnsfdRollout_converges` under standard Lean
     axioms.
   - Concrete intended-domain non-vacuity witnesses `Papers.arxiv_2509_12209.convWitnessPDE`,
     `Papers.arxiv_2509_12209.convWitnessSol`,
     `Papers.arxiv_2509_12209.isFractionalPDESolution_convWitness`,
     `Papers.arxiv_2509_12209.convWitness_cfl_and_error_bound`, and
     `Papers.arxiv_2509_12209.convWitness_tendsto_error_zero`.

## Main declarations

- `Papers.arxiv_2509_12209.convCoeffA`, `Papers.arxiv_2509_12209.convCoeffB`,
  `Papers.arxiv_2509_12209.convCoeffC`, `Papers.arxiv_2509_12209.convCoeffD`,
  `Papers.arxiv_2509_12209.convCoeffE`, `Papers.arxiv_2509_12209.convCflSum`,
  `Papers.arxiv_2509_12209.exists_mvt_slope_product`,
  `Papers.arxiv_2509_12209.exists_gnsfd_step_error_identity`,
  `Papers.arxiv_2509_12209.exists_gnsfd_step_error_bound`
- `Papers.arxiv_2509_12209.gnsfdCflFactor`,
  `Papers.arxiv_2509_12209.gnsfdCflFactor_lt_one_iff`,
  `Papers.arxiv_2509_12209.gnsfdCflFactor_le_one_of`,
  `Papers.arxiv_2509_12209.gnsfdCflFactor_ge_one_of_nonpos`,
  `Papers.arxiv_2509_12209.erratum4_nonpos_phi_counterexample`
- `Papers.arxiv_2509_12209.unscaledTruncErr`, `Papers.arxiv_2509_12209.unscaledTruncErr_eq`,
  `Papers.arxiv_2509_12209.erratum4_unscaled_truncation_nonconvergence`,
  `Papers.arxiv_2509_12209.gnsfdRolloutMaxErr`,
  `Papers.arxiv_2509_12209.gnsfdRollout_error_le`,
  `Papers.arxiv_2509_12209.tendsto_gnsfdRollout_error_zero`,
  `Papers.arxiv_2509_12209.gnsfdRollout_converges_nodeDep`,
  `Papers.arxiv_2509_12209.gnsfdRollout_converges`,
  `Papers.arxiv_2509_12209.convWitnessPDE`, `Papers.arxiv_2509_12209.convWitnessSol`,
  `Papers.arxiv_2509_12209.isFractionalPDESolution_convWitness`,
  `Papers.arxiv_2509_12209.convWitness_cfl_and_error_bound`,
  `Papers.arxiv_2509_12209.convWitness_tendsto_error_zero`

## Source correspondence

- `Devank_Intern_2025.tex`:
  - Section 5 (`\label{eq:errorFirst}`, lines 292–328):
    `Papers.arxiv_2509_12209.exists_mvt_slope_product`,
    `Papers.arxiv_2509_12209.exists_gnsfd_step_error_identity`.
  - Section 5 (`\label{eq:errorSecond}`, lines 329–338): `Papers.arxiv_2509_12209.convCoeffA`,
    `Papers.arxiv_2509_12209.convCoeffB`, `Papers.arxiv_2509_12209.convCoeffC`,
    `Papers.arxiv_2509_12209.convCoeffD`, `Papers.arxiv_2509_12209.convCoeffE`,
    `Papers.arxiv_2509_12209.convCflSum`,
    `Papers.arxiv_2509_12209.exists_gnsfd_step_error_bound`.
  - Section 5 (`\label{eq:condition2}`, lines 339–350):
    `Papers.arxiv_2509_12209.gnsfdCflFactor`,
    `Papers.arxiv_2509_12209.gnsfdCflFactor_lt_one_iff`,
    `Papers.arxiv_2509_12209.gnsfdCflFactor_le_one_of`,
    `Papers.arxiv_2509_12209.erratum4_nonpos_phi_counterexample`.
  - Section 5 (Theorem, lines 351–358):
    `Papers.arxiv_2509_12209.erratum4_unscaled_truncation_nonconvergence`,
    `Papers.arxiv_2509_12209.gnsfdRollout_error_le`,
    `Papers.arxiv_2509_12209.tendsto_gnsfdRollout_error_zero`,
    `Papers.arxiv_2509_12209.gnsfdRollout_converges_nodeDep`,
    `Papers.arxiv_2509_12209.gnsfdRollout_converges`.

## Formalization notes

In `arXiv:2509.12209`, Section 5, line 327 and Eq. `\eqref{eq:errorSecond}` (line 331) omit the
temporal denominator factor $\phi(\Delta t)$ on the local truncation term
$\mathcal{O}(\Delta t, h_i^2, \Delta_2(x_i))$ when multiplying Eq. `\eqref{eq:errorFirst}` by
$\phi(\Delta t)$; without this factor, the literal recursion
$e^{n+1} = (1 - \Delta t) e^n + \Delta t$ satisfies the CFL conditions while failing to converge as
$\Delta t \to 0^+$ (`Papers.arxiv_2509_12209.erratum4_unscaled_truncation_nonconvergence`). In
addition, lines 306–310 divide by $u_0^n - U_0^n$ (avoided in
`Papers.arxiv_2509_12209.exists_mvt_slope_product`), and the CFL equivalence in lines 340–349
implicitly assumes $\phi(\Delta t) > 0$
(`Papers.arxiv_2509_12209.erratum4_nonpos_phi_counterexample`).
-/

public section

namespace Papers.arxiv_2509_12209

open Filter Set
open scoped Topology

/-! ### 1. MVT Error Decomposition and Convergence Coefficients -/

section StepErrorDecomposition

/-- Coefficient $A = f_{1,0}^n + \partial_u f_1(\xi_1) U_0^n$ in the step-error decomposition. -/
@[expose] def convCoeffA (f₁_u df₁ U₀ : ℝ) : ℝ :=
  f₁_u + df₁ * U₀

/-- Definitional unfolding of `convCoeffA`. -/
lemma convCoeffA_def (f₁_u df₁ U₀ : ℝ) : convCoeffA f₁_u df₁ U₀ = f₁_u + df₁ * U₀ :=
  rfl

@[simp]
theorem convCoeffA_zero_right (f₁_u df₁ : ℝ) : convCoeffA f₁_u df₁ 0 = f₁_u := by
  simp [convCoeffA_def]

@[simp]
theorem convCoeffA_zero_deriv (f₁_u U₀ : ℝ) : convCoeffA f₁_u 0 U₀ = f₁_u := by
  simp [convCoeffA_def]

/-- Coefficient $B = f_{2,0}^n + \partial_u f_2(\xi_2) U_0^n$ in the step-error decomposition. -/
@[expose] def convCoeffB (f₂_u df₂ U₀ : ℝ) : ℝ :=
  f₂_u + df₂ * U₀

/-- Definitional unfolding of `convCoeffB`. -/
lemma convCoeffB_def (f₂_u df₂ U₀ : ℝ) : convCoeffB f₂_u df₂ U₀ = f₂_u + df₂ * U₀ :=
  rfl

@[simp]
theorem convCoeffB_zero_right (f₂_u df₂ : ℝ) : convCoeffB f₂_u df₂ 0 = f₂_u := by
  simp [convCoeffB_def]

@[simp]
theorem convCoeffB_zero_deriv (f₂_u U₀ : ℝ) : convCoeffB f₂_u 0 U₀ = f₂_u := by
  simp [convCoeffB_def]

/-- Coefficient $C = g_0^n + \partial_u g(\xi_3) U_0^n$ in the step-error decomposition. -/
@[expose] def convCoeffC (g_u dg U₀ : ℝ) : ℝ :=
  g_u + dg * U₀

/-- Definitional unfolding of `convCoeffC`. -/
lemma convCoeffC_def (g_u dg U₀ : ℝ) : convCoeffC g_u dg U₀ = g_u + dg * U₀ :=
  rfl

@[simp]
theorem convCoeffC_zero_right (g_u dg : ℝ) : convCoeffC g_u dg 0 = g_u := by
  simp [convCoeffC_def]

@[simp]
theorem convCoeffC_zero_deriv (g_u U₀ : ℝ) : convCoeffC g_u 0 U₀ = g_u := by
  simp [convCoeffC_def]

/-- Coefficient
$$D = -\partial_u f_1(\xi_1) \sum_{i=1}^s \Lambda_{i,1} U_i^n
      -\partial_u f_2(\xi_2) \sum_{i=1}^s \Lambda_{i,2} U_i^n
      -\partial_u g(\xi_3) \sum_{i=1}^s \Lambda_{i,1}^C U_i^n
      -\partial_u h(\xi_4)$$
in the step-error decomposition. -/
@[expose] noncomputable def convCoeffD {s : ℕ} (S : StarStencil s) (α df₁ df₂ dg dh : ℝ)
    (U_nbr : Fin s → ℝ) : ℝ :=
  -df₁ * ∑ i : Fin s, classicalLambda S i 0 * U_nbr i -
    df₂ * ∑ i : Fin s, classicalLambda S i 1 * U_nbr i -
    dg * ∑ i : Fin s, caputoLambda S α i 0 * U_nbr i - dh

/-- Definitional unfolding of `convCoeffD`. -/
lemma convCoeffD_def {s : ℕ} (S : StarStencil s) (α df₁ df₂ dg dh : ℝ)
    (U_nbr : Fin s → ℝ) :
    convCoeffD S α df₁ df₂ dg dh U_nbr =
      -df₁ * ∑ i : Fin s, classicalLambda S i 0 * U_nbr i -
        df₂ * ∑ i : Fin s, classicalLambda S i 1 * U_nbr i -
        dg * ∑ i : Fin s, caputoLambda S α i 0 * U_nbr i - dh :=
  rfl

@[simp]
theorem convCoeffD_zero_deriv {s : ℕ} (S : StarStencil s) (α dh : ℝ)
    (U_nbr : Fin s → ℝ) :
    convCoeffD S α 0 0 0 dh U_nbr = -dh := by
  simp [convCoeffD_def]

/-- Neighbor-weight error coefficient
$$E = |f_{1,0}^n| \sum_{i=1}^s |\Lambda_{i,1}|
    + |f_{2,0}^n| \sum_{i=1}^s |\Lambda_{i,2}|
    + |g_0^n| \sum_{i=1}^s |\Lambda_{i,1}^C|$$
in the single-step error bound. -/
@[expose] noncomputable def convCoeffE {s : ℕ} (S : StarStencil s) (α f₁_u f₂_u g_u : ℝ) : ℝ :=
  |f₁_u| * ∑ i : Fin s, |classicalLambda S i 0| +
    |f₂_u| * ∑ i : Fin s, |classicalLambda S i 1| +
    |g_u| * ∑ i : Fin s, |caputoLambda S α i 0|

/-- Definitional unfolding of `convCoeffE`. -/
lemma convCoeffE_def {s : ℕ} (S : StarStencil s) (α f₁_u f₂_u g_u : ℝ) :
    convCoeffE S α f₁_u f₂_u g_u =
      |f₁_u| * ∑ i : Fin s, |classicalLambda S i 0| +
        |f₂_u| * ∑ i : Fin s, |classicalLambda S i 1| +
        |g_u| * ∑ i : Fin s, |caputoLambda S α i 0| :=
  rfl

@[simp]
theorem convCoeffE_zero {s : ℕ} (S : StarStencil s) (α : ℝ) :
    convCoeffE S α 0 0 0 = 0 := by
  simp [convCoeffE_def]

/-- Nonnegativity of `convCoeffE`. -/
theorem convCoeffE_nonneg {s : ℕ} (S : StarStencil s) (α f₁_u f₂_u g_u : ℝ) :
    0 ≤ convCoeffE S α f₁_u f₂_u g_u := by
  rw [convCoeffE_def]
  positivity

/-- Combined diagonal stability sum
$S_{\mathrm{sum}} = A \Lambda_{0,1} + B \Lambda_{0,2} + C \Lambda_{0,1}^C + D$
appearing in the amplification factor $|1 - \phi S_{\mathrm{sum}}| + \phi E$. -/
@[expose] noncomputable def convCflSum {s : ℕ} (S : StarStencil s) (α A B C D : ℝ) : ℝ :=
  A * classicalLambda0 S 0 + B * classicalLambda0 S 1 + C * caputoLambda0 S α 0 + D

/-- Definitional unfolding of `convCflSum`. -/
lemma convCflSum_def {s : ℕ} (S : StarStencil s) (α A B C D : ℝ) :
    convCflSum S α A B C D =
      A * classicalLambda0 S 0 + B * classicalLambda0 S 1 + C * caputoLambda0 S α 0 + D :=
  rfl

@[simp]
theorem convCflSum_zero {s : ℕ} (S : StarStencil s) (α : ℝ) :
    convCflSum S α 0 0 0 0 = 0 := by
  simp [convCflSum_def]

/-- Product-form Mean Value Theorem on unordered intervals: for `f : ℝ → ℝ` continuous on
`Set.uIcc a b` and differentiable on `Set.uIoo a b`, there exists `ξ ∈ Set.uIcc a b` such that
`f a - f b = deriv f ξ * (a - b)`. Holds unconditionally when `a = b`, avoiding division by zero. -/
theorem exists_mvt_slope_product {f : ℝ → ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Set.uIcc a b))
    (hf_diff : DifferentiableOn ℝ f (Set.uIoo a b)) :
    ∃ ξ ∈ Set.uIcc a b, f a - f b = deriv f ξ * (a - b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Set.uIcc_of_le hab.le] at hf_cont ⊢
    rw [Set.uIoo_of_le hab.le] at hf_diff
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hab hf_cont hf_diff
    refine ⟨ξ, Set.Ioo_subset_Icc_self hξ, ?_⟩
    rw [hslope]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring
  · exact ⟨a, Set.left_mem_uIcc, by simp⟩
  · rw [Set.uIcc_of_ge hba.le] at hf_cont ⊢
    rw [Set.uIoo_of_ge hba.le] at hf_diff
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hba hf_cont hf_diff
    refine ⟨ξ, Set.Ioo_subset_Icc_self hξ, ?_⟩
    rw [hslope]
    field_simp [sub_ne_zero.mpr hba.ne']

private lemma sum_nbr_mul_split {s : ℕ} (uNbr UNbr w : Fin s → ℝ) :
    ∑ i : Fin s, uNbr i * w i =
      (∑ i : Fin s, w i * UNbr i) + ∑ i : Fin s, w i * (uNbr i - UNbr i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Pointwise step-error identity for the explicit GNSFD update `gnsfdNextVal`: if `u₀, uNbr` and
`U₀, UNbr` represent reference and numerical nodal values with local truncation residual `τ₀`, and
`P.f₁, P.f₂, P.g, P.h` are continuous on `Set.uIcc U₀ u₀` and differentiable on `Set.uIoo U₀ u₀`
in their third argument, then there exist `ξ₁, ξ₂, ξ₃, ξ₄ ∈ Set.uIcc U₀ u₀` expressing `u₁ - U₁`
via `convCflSum` and the neighbor errors `uNbr i - UNbr i` with the `φVal` factor on `τ₀`. -/
theorem exists_gnsfd_step_error_identity {s : ℕ} (P : FractionalPDE) (S : StarStencil s)
    (φVal t u₀ U₀ τ₀ : ℝ) (uNbr UNbr : Fin s → ℝ)
    (hf₁_cont : ContinuousOn (P.f₁ t S.center) (Set.uIcc U₀ u₀))
    (hf₁_diff : DifferentiableOn ℝ (P.f₁ t S.center) (Set.uIoo U₀ u₀))
    (hf₂_cont : ContinuousOn (P.f₂ t S.center) (Set.uIcc U₀ u₀))
    (hf₂_diff : DifferentiableOn ℝ (P.f₂ t S.center) (Set.uIoo U₀ u₀))
    (hg_cont : ContinuousOn (P.g t S.center) (Set.uIcc U₀ u₀))
    (hg_diff : DifferentiableOn ℝ (P.g t S.center) (Set.uIoo U₀ u₀))
    (hh_cont : ContinuousOn (P.h t S.center) (Set.uIcc U₀ u₀))
    (hh_diff : DifferentiableOn ℝ (P.h t S.center) (Set.uIoo U₀ u₀)) :
    ∃ ξ₁ ∈ Set.uIcc U₀ u₀, ∃ ξ₂ ∈ Set.uIcc U₀ u₀,
      ∃ ξ₃ ∈ Set.uIcc U₀ u₀, ∃ ξ₄ ∈ Set.uIcc U₀ u₀,
      let u₁ := u₀ + φVal * (spatialOperatorStep P S t u₀ uNbr + τ₀)
      let U₁ := gnsfdNextVal P S φVal t U₀ UNbr
      let e₀ := u₀ - U₀
      let eNbr := fun i : Fin s ↦ uNbr i - UNbr i
      let A := convCoeffA (P.f₁ t S.center u₀) (deriv (P.f₁ t S.center) ξ₁) U₀
      let B := convCoeffB (P.f₂ t S.center u₀) (deriv (P.f₂ t S.center) ξ₂) U₀
      let C := convCoeffC (P.g t S.center u₀) (deriv (P.g t S.center) ξ₃) U₀
      let D := convCoeffD S P.order (deriv (P.f₁ t S.center) ξ₁)
        (deriv (P.f₂ t S.center) ξ₂) (deriv (P.g t S.center) ξ₃)
        (deriv (P.h t S.center) ξ₄) UNbr
      u₁ - U₁ =
        e₀ * (1 - φVal * convCflSum S P.order A B C D) +
          φVal * (P.f₁ t S.center u₀ * ∑ i : Fin s, classicalLambda S i 0 * eNbr i +
            P.f₂ t S.center u₀ * ∑ i : Fin s, classicalLambda S i 1 * eNbr i +
            P.g t S.center u₀ * ∑ i : Fin s, caputoLambda S P.order i 0 * eNbr i) +
          φVal * τ₀ := by
  rw [Set.uIcc_comm U₀ u₀] at hf₁_cont hf₂_cont hg_cont hh_cont
  rw [Set.uIoo_comm U₀ u₀] at hf₁_diff hf₂_diff hg_diff hh_diff
  obtain ⟨ξ₁, hξ₁, hmvt₁⟩ := exists_mvt_slope_product hf₁_cont hf₁_diff
  obtain ⟨ξ₂, hξ₂, hmvt₂⟩ := exists_mvt_slope_product hf₂_cont hf₂_diff
  obtain ⟨ξ₃, hξ₃, hmvt₃⟩ := exists_mvt_slope_product hg_cont hg_diff
  obtain ⟨ξ₄, hξ₄, hmvt₄⟩ := exists_mvt_slope_product hh_cont hh_diff
  rw [Set.uIcc_comm] at hξ₁ hξ₂ hξ₃ hξ₄
  refine ⟨ξ₁, hξ₁, ξ₂, hξ₂, ξ₃, hξ₃, ξ₄, hξ₄, ?_⟩
  dsimp only
  rw [gnsfdNextVal_def, spatialOperatorStep_eq_expanded, spatialOperatorStep_eq_expanded,
    convCoeffA_def, convCoeffB_def, convCoeffC_def, convCoeffD_def, convCflSum_def]
  have hf₁U : P.f₁ t S.center U₀ =
      P.f₁ t S.center u₀ - deriv (P.f₁ t S.center) ξ₁ * (u₀ - U₀) := by linarith
  have hf₂U : P.f₂ t S.center U₀ =
      P.f₂ t S.center u₀ - deriv (P.f₂ t S.center) ξ₂ * (u₀ - U₀) := by linarith
  have hgU : P.g t S.center U₀ =
      P.g t S.center u₀ - deriv (P.g t S.center) ξ₃ * (u₀ - U₀) := by linarith
  have hhU : P.h t S.center U₀ =
      P.h t S.center u₀ - deriv (P.h t S.center) ξ₄ * (u₀ - U₀) := by linarith
  have hU1 : ∑ i : Fin s, UNbr i * classicalLambda S i 0 =
      ∑ i : Fin s, classicalLambda S i 0 * UNbr i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hU2 : ∑ i : Fin s, UNbr i * classicalLambda S i 1 =
      ∑ i : Fin s, classicalLambda S i 1 * UNbr i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hUc : ∑ i : Fin s, UNbr i * caputoLambda S P.order i 0 =
      ∑ i : Fin s, caputoLambda S P.order i 0 * UNbr i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hf₁U, hf₂U, hgU, hhU,
    sum_nbr_mul_split uNbr UNbr (fun i ↦ classicalLambda S i 0),
    sum_nbr_mul_split uNbr UNbr (fun i ↦ classicalLambda S i 1),
    sum_nbr_mul_split uNbr UNbr (fun i ↦ caputoLambda S P.order i 0), hU1, hU2, hUc]
  ring

/-- CFL amplification factor $|1 - \phi S_{\mathrm{sum}}| + \phi E$. -/
@[expose] def gnsfdCflFactor (φ S_sum E_val : ℝ) : ℝ :=
  |1 - φ * S_sum| + φ * E_val

/-- Definitional unfolding of `gnsfdCflFactor`. -/
lemma gnsfdCflFactor_def (φ S_sum E_val : ℝ) :
    gnsfdCflFactor φ S_sum E_val = |1 - φ * S_sum| + φ * E_val :=
  rfl

@[simp]
theorem gnsfdCflFactor_zero_phi (S_sum E_val : ℝ) :
    gnsfdCflFactor 0 S_sum E_val = 1 := by
  simp [gnsfdCflFactor_def]

private lemma abs_mul_sum_mul_le {s : ℕ} (c : ℝ) (w e : Fin s → ℝ) {eMax : ℝ}
    (he : ∀ i : Fin s, |e i| ≤ eMax) :
    |c * ∑ i : Fin s, w i * e i| ≤ eMax * (|c| * ∑ i : Fin s, |w i|) := by
  rw [abs_mul]
  have hsum : |∑ i : Fin s, w i * e i| ≤ eMax * ∑ i : Fin s, |w i| := by
    calc
      |∑ i : Fin s, w i * e i| ≤ ∑ i : Fin s, |w i * e i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin s, |w i| * |e i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin s, |w i| * eMax :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
      _ = eMax * ∑ i : Fin s, |w i| := by rw [← Finset.sum_mul, mul_comm]
  calc
    |c| * |∑ i : Fin s, w i * e i| ≤ |c| * (eMax * ∑ i : Fin s, |w i|) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = eMax * (|c| * ∑ i : Fin s, |w i|) := by ring

/-- Single-step quantitative error bound for `gnsfdNextVal`: assuming `0 ≤ φVal`,
`|u₀ - U₀| ≤ eMax`, `∀ i, |uNbr i - UNbr i| ≤ eMax`, and regularity on `Set.uIcc U₀ u₀` /
`Set.uIoo U₀ u₀`, there exist `ξ₁, ξ₂, ξ₃, ξ₄ ∈ Set.uIcc U₀ u₀` such that
`|u₁ - U₁| ≤ eMax * gnsfdCflFactor φVal (convCflSum S P.order A B C D) E + φVal * |τ₀|`. -/
theorem exists_gnsfd_step_error_bound {s : ℕ} (P : FractionalPDE) (S : StarStencil s)
    {φVal t u₀ U₀ τ₀ eMax : ℝ} {uNbr UNbr : Fin s → ℝ}
    (hφ : 0 ≤ φVal) (he₀ : |u₀ - U₀| ≤ eMax)
    (heNbr : ∀ i : Fin s, |uNbr i - UNbr i| ≤ eMax)
    (hf₁_cont : ContinuousOn (P.f₁ t S.center) (Set.uIcc U₀ u₀))
    (hf₁_diff : DifferentiableOn ℝ (P.f₁ t S.center) (Set.uIoo U₀ u₀))
    (hf₂_cont : ContinuousOn (P.f₂ t S.center) (Set.uIcc U₀ u₀))
    (hf₂_diff : DifferentiableOn ℝ (P.f₂ t S.center) (Set.uIoo U₀ u₀))
    (hg_cont : ContinuousOn (P.g t S.center) (Set.uIcc U₀ u₀))
    (hg_diff : DifferentiableOn ℝ (P.g t S.center) (Set.uIoo U₀ u₀))
    (hh_cont : ContinuousOn (P.h t S.center) (Set.uIcc U₀ u₀))
    (hh_diff : DifferentiableOn ℝ (P.h t S.center) (Set.uIoo U₀ u₀)) :
    ∃ ξ₁ ∈ Set.uIcc U₀ u₀, ∃ ξ₂ ∈ Set.uIcc U₀ u₀,
      ∃ ξ₃ ∈ Set.uIcc U₀ u₀, ∃ ξ₄ ∈ Set.uIcc U₀ u₀,
      let u₁ := u₀ + φVal * (spatialOperatorStep P S t u₀ uNbr + τ₀)
      let U₁ := gnsfdNextVal P S φVal t U₀ UNbr
      let A := convCoeffA (P.f₁ t S.center u₀) (deriv (P.f₁ t S.center) ξ₁) U₀
      let B := convCoeffB (P.f₂ t S.center u₀) (deriv (P.f₂ t S.center) ξ₂) U₀
      let C := convCoeffC (P.g t S.center u₀) (deriv (P.g t S.center) ξ₃) U₀
      let D := convCoeffD S P.order (deriv (P.f₁ t S.center) ξ₁)
        (deriv (P.f₂ t S.center) ξ₂) (deriv (P.g t S.center) ξ₃)
        (deriv (P.h t S.center) ξ₄) UNbr
      let E := convCoeffE S P.order (P.f₁ t S.center u₀)
        (P.f₂ t S.center u₀) (P.g t S.center u₀)
      |u₁ - U₁| ≤ eMax * gnsfdCflFactor φVal (convCflSum S P.order A B C D) E +
        φVal * |τ₀| := by
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, ξ₃, hξ₃, ξ₄, hξ₄, hid⟩ :=
    exists_gnsfd_step_error_identity P S φVal t u₀ U₀ τ₀ uNbr UNbr
      hf₁_cont hf₁_diff hf₂_cont hf₂_diff hg_cont hg_diff hh_cont hh_diff
  refine ⟨ξ₁, hξ₁, ξ₂, hξ₂, ξ₃, hξ₃, ξ₄, hξ₄, ?_⟩
  dsimp only at hid ⊢
  set A := convCoeffA (P.f₁ t S.center u₀) (deriv (P.f₁ t S.center) ξ₁) U₀
  set B := convCoeffB (P.f₂ t S.center u₀) (deriv (P.f₂ t S.center) ξ₂) U₀
  set C := convCoeffC (P.g t S.center u₀) (deriv (P.g t S.center) ξ₃) U₀
  set D := convCoeffD S P.order (deriv (P.f₁ t S.center) ξ₁)
    (deriv (P.f₂ t S.center) ξ₂) (deriv (P.g t S.center) ξ₃)
    (deriv (P.h t S.center) ξ₄) UNbr
  set E := convCoeffE S P.order (P.f₁ t S.center u₀)
    (P.f₂ t S.center u₀) (P.g t S.center u₀)
  set S_sum := convCflSum S P.order A B C D
  set eNbr : Fin s → ℝ := fun i ↦ uNbr i - UNbr i
  have ht1 : |(u₀ - U₀) * (1 - φVal * S_sum)| ≤ eMax * |1 - φVal * S_sum| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right he₀ (abs_nonneg _)
  have hnbr_sum :
      |P.f₁ t S.center u₀ * ∑ i : Fin s, classicalLambda S i 0 * eNbr i +
          P.f₂ t S.center u₀ * ∑ i : Fin s, classicalLambda S i 1 * eNbr i +
          P.g t S.center u₀ * ∑ i : Fin s, caputoLambda S P.order i 0 * eNbr i| ≤
        eMax * E := by
    have hb1 := abs_mul_sum_mul_le (P.f₁ t S.center u₀) (fun i ↦ classicalLambda S i 0) eNbr heNbr
    have hb2 := abs_mul_sum_mul_le (P.f₂ t S.center u₀) (fun i ↦ classicalLambda S i 1) eNbr heNbr
    have hb3 := abs_mul_sum_mul_le (P.g t S.center u₀) (fun i ↦ caputoLambda S P.order i 0) eNbr
      heNbr
    calc
      |P.f₁ t S.center u₀ * ∑ i : Fin s, classicalLambda S i 0 * eNbr i +
            P.f₂ t S.center u₀ * ∑ i : Fin s, classicalLambda S i 1 * eNbr i +
            P.g t S.center u₀ * ∑ i : Fin s, caputoLambda S P.order i 0 * eNbr i|
          ≤ |P.f₁ t S.center u₀ * ∑ i : Fin s, classicalLambda S i 0 * eNbr i| +
              |P.f₂ t S.center u₀ * ∑ i : Fin s, classicalLambda S i 1 * eNbr i| +
              |P.g t S.center u₀ * ∑ i : Fin s, caputoLambda S P.order i 0 * eNbr i| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ eMax * (|P.f₁ t S.center u₀| * ∑ i : Fin s, |classicalLambda S i 0|) +
            eMax * (|P.f₂ t S.center u₀| * ∑ i : Fin s, |classicalLambda S i 1|) +
            eMax * (|P.g t S.center u₀| * ∑ i : Fin s, |caputoLambda S P.order i 0|) :=
            add_le_add (add_le_add hb1 hb2) hb3
      _ = eMax * E := by
            dsimp only [E]
            rw [convCoeffE_def]
            ring
  have ht2 : |φVal * (P.f₁ t S.center u₀ * ∑ i : Fin s, classicalLambda S i 0 * eNbr i +
      P.f₂ t S.center u₀ * ∑ i : Fin s, classicalLambda S i 1 * eNbr i +
      P.g t S.center u₀ * ∑ i : Fin s, caputoLambda S P.order i 0 * eNbr i)| ≤
      eMax * (φVal * E) := by
    rw [abs_mul, abs_of_nonneg hφ]
    exact (mul_le_mul_of_nonneg_left hnbr_sum hφ).trans_eq (by ring)
  have ht3 : |φVal * τ₀| = φVal * |τ₀| := by rw [abs_mul, abs_of_nonneg hφ]
  rw [hid]
  calc
    |(u₀ - U₀) * (1 - φVal * S_sum) +
          φVal * (P.f₁ t S.center u₀ * ∑ i : Fin s, classicalLambda S i 0 * eNbr i +
            P.f₂ t S.center u₀ * ∑ i : Fin s, classicalLambda S i 1 * eNbr i +
            P.g t S.center u₀ * ∑ i : Fin s, caputoLambda S P.order i 0 * eNbr i) +
          φVal * τ₀|
        ≤ |(u₀ - U₀) * (1 - φVal * S_sum)| +
            |φVal * (P.f₁ t S.center u₀ * ∑ i : Fin s, classicalLambda S i 0 * eNbr i +
              P.f₂ t S.center u₀ * ∑ i : Fin s, classicalLambda S i 1 * eNbr i +
              P.g t S.center u₀ * ∑ i : Fin s, caputoLambda S P.order i 0 * eNbr i)| +
            |φVal * τ₀| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ eMax * |1 - φVal * S_sum| + eMax * (φVal * E) + φVal * |τ₀| := by
          rw [ht3]
          exact add_le_add (add_le_add ht1 ht2) le_rfl
    _ = eMax * gnsfdCflFactor φVal S_sum E + φVal * |τ₀| := by
          rw [gnsfdCflFactor_def]
          ring

end StepErrorDecomposition

/-! ### 2. CFL Inequality Equivalence and Sign Sharpness -/

section CFLStability

/-- Exact equivalence for strict CFL contraction: when `0 < φ` and `0 < S_sum + E_val`,
`gnsfdCflFactor φ S_sum E_val < 1` holds if and only if
`φ < 2 / (S_sum + E_val)` and `S_sum - E_val > 0`. -/
theorem gnsfdCflFactor_lt_one_iff {φ S_sum E_val : ℝ} (hφ : 0 < φ)
    (hSE : 0 < S_sum + E_val) :
    gnsfdCflFactor φ S_sum E_val < 1 ↔
      φ < 2 / (S_sum + E_val) ∧ S_sum - E_val > 0 := by
  rw [gnsfdCflFactor_def]
  constructor
  · intro hlt
    have hlow : -(1 - φ * E_val) < 1 - φ * S_sum := by
      have h1 : -(1 - φ * S_sum) ≤ |1 - φ * S_sum| := neg_le_abs _
      linarith
    have hhigh : 1 - φ * S_sum < 1 - φ * E_val := by
      have h2 : 1 - φ * S_sum ≤ |1 - φ * S_sum| := le_abs_self _
      linarith
    have hmul_upper : φ * (S_sum + E_val) < 2 := by linarith
    have hmul_lower : 0 < φ * (S_sum - E_val) := by linarith
    exact ⟨(lt_div_iff₀ hSE).mpr hmul_upper, pos_of_mul_pos_right hmul_lower hφ.le⟩
  · rintro ⟨hupper, hlower⟩
    have hmul_upper : φ * (S_sum + E_val) < 2 := (lt_div_iff₀ hSE).mp hupper
    have hmul_lower : 0 < φ * (S_sum - E_val) := mul_pos hφ hlower
    have hlt_abs : |1 - φ * S_sum| < 1 - φ * E_val := by
      rw [abs_lt]
      constructor <;> linarith
    linarith

/-- Non-strict CFL stability bound: if `0 ≤ φ`, `0 < S_sum + E_val`, `φ ≤ 2 / (S_sum + E_val)`,
and `0 ≤ S_sum - E_val`, then `gnsfdCflFactor φ S_sum E_val ≤ 1`. -/
theorem gnsfdCflFactor_le_one_of {φ S_sum E_val : ℝ} (hφ : 0 ≤ φ)
    (hSE : 0 < S_sum + E_val) (hupper : φ ≤ 2 / (S_sum + E_val))
    (hlower : 0 ≤ S_sum - E_val) :
    gnsfdCflFactor φ S_sum E_val ≤ 1 := by
  rw [gnsfdCflFactor_def]
  have hmul_upper : φ * (S_sum + E_val) ≤ 2 := (le_div_iff₀ hSE).mp hupper
  have hmul_lower : 0 ≤ φ * (S_sum - E_val) := mul_nonneg hφ hlower
  have hle_abs : |1 - φ * S_sum| ≤ 1 - φ * E_val := by
    rw [abs_le]
    constructor <;> linarith
  linarith

/-- Sharpness of the implicit positivity assumption `0 < φ`: whenever `φ ≤ 0` and
`0 ≤ S_sum - E_val`, `1 ≤ gnsfdCflFactor φ S_sum E_val`, and strictly
`1 < gnsfdCflFactor φ S_sum E_val` whenever `φ < 0` and `0 < S_sum - E_val`. -/
theorem gnsfdCflFactor_ge_one_of_nonpos {φ S_sum E_val : ℝ} (hφ : φ ≤ 0)
    (hlower : 0 ≤ S_sum - E_val) :
    1 ≤ gnsfdCflFactor φ S_sum E_val ∧
      (φ < 0 → 0 < S_sum - E_val → 1 < gnsfdCflFactor φ S_sum E_val) := by
  rw [gnsfdCflFactor_def]
  have h1 : 1 - φ * S_sum ≤ |1 - φ * S_sum| := le_abs_self _
  have hnonneg : 0 ≤ -(φ * (S_sum - E_val)) := by nlinarith
  refine ⟨by linarith, fun hφ_lt hsub_pos ↦ ?_⟩
  have hpos : 0 < -(φ * (S_sum - E_val)) := by nlinarith
  linarith

/-- Concrete nonpositive-step sharpness witness: both `φ = 0` and `φ = -1` (at `S_sum = 1`,
`E_val = 0`) satisfy `0 < S_sum + E_val`, `φ < 2 / (S_sum + E_val)`, and `S_sum - E_val > 0`, yet
fail strict contraction (`gnsfdCflFactor 0 1 0 = 1` and `gnsfdCflFactor (-1) 1 0 = 2 > 1`). -/
theorem erratum4_nonpos_phi_counterexample :
    (0 < (1 : ℝ) + 0 ∧ (0 : ℝ) < 2 / (1 + 0) ∧ (1 : ℝ) - 0 > 0 ∧
        gnsfdCflFactor 0 1 0 = 1) ∧
      (0 < (1 : ℝ) + 0 ∧ (-1 : ℝ) < 2 / (1 + 0) ∧ (1 : ℝ) - 0 > 0 ∧
        1 < gnsfdCflFactor (-1) 1 0 ∧ gnsfdCflFactor (-1) 1 0 = 2) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by simp⟩,
    ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩⟩
  · exact (gnsfdCflFactor_ge_one_of_nonpos (φ := -1) (S_sum := 1) (E_val := 0)
      (by norm_num) (by norm_num)).2 (by norm_num) (by norm_num)
  · simp [gnsfdCflFactor_def]
    norm_num

end CFLStability

/-! ### 3. Erratum 4 Counterexample and Global Convergence -/

section GlobalConvergence

/-- Literal error recursion `e^{n+1} = (1 - dt) * e^n + dt` with `e^0 = 0`, representing the
single-step error inequality when the local truncation term `dt` is not scaled by `φ(dt) = dt`. -/
@[expose] def unscaledTruncErr (dt : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 - dt) * unscaledTruncErr dt n + dt

@[simp]
theorem unscaledTruncErr_zero (dt : ℝ) : unscaledTruncErr dt 0 = 0 :=
  rfl

@[simp]
theorem unscaledTruncErr_succ (dt : ℝ) (n : ℕ) :
    unscaledTruncErr dt (n + 1) = (1 - dt) * unscaledTruncErr dt n + dt :=
  rfl

/-- Exact closed form `unscaledTruncErr dt n = 1 - (1 - dt) ^ n`. -/
theorem unscaledTruncErr_eq (dt : ℝ) (n : ℕ) :
    unscaledTruncErr dt n = 1 - (1 - dt) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [unscaledTruncErr_succ, ih, pow_succ']
    ring

/-- Counterexample demonstrating why the missing `φ(Δt)` factor on the truncation term cannot be
dropped: for every `N ≥ 1` and `dt = 1 / N`, the CFL conditions hold (`S_sum = 1`, `E_val = 0`,
`0 < dt < 2 / (1 + 0)`, `1 - 0 > 0`, `gnsfdCflFactor dt 1 0 = 1 - dt < 1`), yet the unscaled
recursion `unscaledTruncErr dt n` satisfies `1 - Real.exp (-1) ≤ unscaledTruncErr dt N` (with
`1 / 2 < 1 - Real.exp (-1)`), converges to `1 - Real.exp (-1) ≠ 0`, and fails to converge to `0`. -/
theorem erratum4_unscaled_truncation_nonconvergence :
    (∀ N : ℕ, 1 ≤ N →
      let dt : ℝ := 1 / (N : ℝ)
      0 < dt ∧ 0 < (1 : ℝ) + 0 ∧ dt < 2 / (1 + 0) ∧ (1 : ℝ) - 0 > 0 ∧
        gnsfdCflFactor dt 1 0 = 1 - dt ∧ gnsfdCflFactor dt 1 0 < 1 ∧
        unscaledTruncErr dt N = 1 - (1 - 1 / (N : ℝ)) ^ N ∧
        1 - Real.exp (-1) ≤ unscaledTruncErr dt N) ∧
      (0 < 1 - Real.exp (-1) ∧ 1 / 2 < 1 - Real.exp (-1)) ∧
      Tendsto (fun N : ℕ ↦ unscaledTruncErr (1 / (N : ℝ)) N) atTop (𝓝 (1 - Real.exp (-1))) ∧
      ¬ Tendsto (fun N : ℕ ↦ unscaledTruncErr (1 / (N : ℝ)) N) atTop (𝓝 0) := by
  have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    linarith
  have hexp_one : (9 / 4 : ℝ) ≤ Real.exp 1 := by
    have hsq : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hsq]
    nlinarith
  have hexp_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ ≤ (9 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp_one
    linarith
  have hlim_pos : 0 < 1 - Real.exp (-1) := by linarith
  have hlim_half : 1 / 2 < 1 - Real.exp (-1) := by linarith
  have htend :
      Tendsto (fun N : ℕ ↦ unscaledTruncErr (1 / (N : ℝ)) N) atTop
        (𝓝 (1 - Real.exp (-1))) := by
    have hsub : Tendsto (fun N : ℕ ↦ 1 - (1 + (-1 : ℝ) / (N : ℝ)) ^ N) atTop
        (𝓝 (1 - Real.exp (-1))) :=
      tendsto_const_nhds.sub (Real.tendsto_one_add_div_pow_exp (-1))
    refine hsub.congr fun N ↦ ?_
    rw [unscaledTruncErr_eq]
    ring_nf
  refine ⟨fun N hN ↦ ?_, ⟨hlim_pos, hlim_half⟩, htend, fun hzero ↦ ?_⟩
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)
    have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hdt_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_pos
    have hdt_le : (1 : ℝ) / (N : ℝ) ≤ 1 := div_le_one_of_le₀ hN_ge hN_pos.le
    have hdt_lt : (1 : ℝ) / (N : ℝ) < 2 / ((1 : ℝ) + 0) := by linarith
    have hcfl_eq : gnsfdCflFactor (1 / (N : ℝ)) 1 0 = 1 - 1 / (N : ℝ) := by
      rw [gnsfdCflFactor_def, mul_zero, add_zero, mul_one,
        abs_of_nonneg (sub_nonneg.mpr hdt_le)]
    have hcfl : gnsfdCflFactor (1 / (N : ℝ)) 1 0 < 1 :=
      (gnsfdCflFactor_lt_one_iff hdt_pos (by norm_num)).mpr ⟨hdt_lt, by norm_num⟩
    have hbase_le : 1 - 1 / (N : ℝ) ≤ Real.exp (-1 / (N : ℝ)) := by
      have h := Real.add_one_le_exp (-1 / (N : ℝ))
      linarith [show (1 : ℝ) - 1 / (N : ℝ) = -1 / (N : ℝ) + 1 by ring]
    have hpow_le : (1 - 1 / (N : ℝ)) ^ N ≤ Real.exp (-1) := by
      calc
        (1 - 1 / (N : ℝ)) ^ N ≤ (Real.exp (-1 / (N : ℝ))) ^ N :=
            pow_le_pow_left₀ (sub_nonneg.mpr hdt_le) hbase_le N
        _ = Real.exp ((N : ℝ) * (-1 / (N : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-1) := by
            congr 1
            field_simp [hN_pos.ne']
    refine ⟨hdt_pos, by norm_num, hdt_lt, by norm_num, hcfl_eq, hcfl,
      unscaledTruncErr_eq _ N, ?_⟩
    rw [unscaledTruncErr_eq]
    linarith
  · exact hlim_pos.ne' (tendsto_nhds_unique htend hzero)

/-- Discrete global max-norm error over all time steps `n ≤ nMax` and all grid nodes
`i : Fin (N + 2)`. -/
@[expose] noncomputable def gnsfdRolloutMaxErr {N s : ℕ} (P : FractionalPDE) (G : NonUniformGrid N)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φStep : ℕ → Fin (N + 2) → ℝ) (dt : ℝ) (nMax : ℕ)
    (uRef : ℕ → Fin (N + 2) → ℝ) : ℝ :=
  ((Finset.range (nMax + 1)) ×ˢ (Finset.univ : Finset (Fin (N + 2)))).sup'
    ⟨((0 : ℕ), (0 : Fin (N + 2))),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), Finset.mem_univ _⟩⟩
    fun p ↦ |uRef p.1 p.2 - gnsfdRollout P G stencil nbrIdx φStep dt p.1 p.2|

/-- Definitional unfolding of `gnsfdRolloutMaxErr`. -/
lemma gnsfdRolloutMaxErr_def {N s : ℕ} (P : FractionalPDE) (G : NonUniformGrid N)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φStep : ℕ → Fin (N + 2) → ℝ) (dt : ℝ) (nMax : ℕ)
    (uRef : ℕ → Fin (N + 2) → ℝ) :
    gnsfdRolloutMaxErr P G stencil nbrIdx φStep dt nMax uRef =
      ((Finset.range (nMax + 1)) ×ˢ (Finset.univ : Finset (Fin (N + 2)))).sup'
        ⟨((0 : ℕ), (0 : Fin (N + 2))),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), Finset.mem_univ _⟩⟩
        fun p ↦ |uRef p.1 p.2 - gnsfdRollout P G stencil nbrIdx φStep dt p.1 p.2| :=
  rfl

/-- `gnsfdRolloutMaxErr` is always nonnegative. -/
theorem gnsfdRolloutMaxErr_nonneg {N s : ℕ} (P : FractionalPDE) (G : NonUniformGrid N)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φStep : ℕ → Fin (N + 2) → ℝ) (dt : ℝ) (nMax : ℕ)
    (uRef : ℕ → Fin (N + 2) → ℝ) :
    0 ≤ gnsfdRolloutMaxErr P G stencil nbrIdx φStep dt nMax uRef := by
  rw [gnsfdRolloutMaxErr_def]
  exact (abs_nonneg _).trans
    (Finset.le_sup' (s := (Finset.range (nMax + 1)) ×ˢ (Finset.univ : Finset (Fin (N + 2))))
      (fun p : ℕ × Fin (N + 2) ↦
        |uRef p.1 p.2 - gnsfdRollout P G stencil nbrIdx φStep dt p.1 p.2|)
      (b := ((0 : ℕ), (0 : Fin (N + 2))))
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), Finset.mem_univ _⟩))

/-- Pointwise bound by `gnsfdRolloutMaxErr` at any `(n, i)` with `n ≤ nMax`. -/
theorem abs_sub_le_gnsfdRolloutMaxErr {N s : ℕ} (P : FractionalPDE) (G : NonUniformGrid N)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φStep : ℕ → Fin (N + 2) → ℝ) (dt : ℝ) {nMax n : ℕ} (hn : n ≤ nMax)
    (uRef : ℕ → Fin (N + 2) → ℝ) (i : Fin (N + 2)) :
    |uRef n i - gnsfdRollout P G stencil nbrIdx φStep dt n i| ≤
      gnsfdRolloutMaxErr P G stencil nbrIdx φStep dt nMax uRef := by
  rw [gnsfdRolloutMaxErr_def]
  exact Finset.le_sup' (s := (Finset.range (nMax + 1)) ×ˢ (Finset.univ : Finset (Fin (N + 2))))
    (fun p : ℕ × Fin (N + 2) ↦
      |uRef p.1 p.2 - gnsfdRollout P G stencil nbrIdx φStep dt p.1 p.2|)
    (b := (n, i))
    (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn), Finset.mem_univ _⟩)

/-- Upper bound on `gnsfdRolloutMaxErr` from a uniform nodal error bound. -/
theorem gnsfdRolloutMaxErr_le {N s : ℕ} (P : FractionalPDE) (G : NonUniformGrid N)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φStep : ℕ → Fin (N + 2) → ℝ) (dt : ℝ) {nMax : ℕ}
    (uRef : ℕ → Fin (N + 2) → ℝ) {B : ℝ}
    (hB : ∀ n ≤ nMax, ∀ i : Fin (N + 2),
      |uRef n i - gnsfdRollout P G stencil nbrIdx φStep dt n i| ≤ B) :
    gnsfdRolloutMaxErr P G stencil nbrIdx φStep dt nMax uRef ≤ B := by
  rw [gnsfdRolloutMaxErr_def]
  refine Finset.sup'_le _ _ fun p hp ↦ ?_
  rw [Finset.mem_product, Finset.mem_range] at hp
  exact hB p.1 (Nat.lt_succ_iff.mp hp.1) p.2

/-- Quantitative global error accumulation theorem for the explicit GNSFD rollout: under initial
error bound `e₀`, exact Dirichlet boundary values on `uRef`, discrete interior residual bound
`|τ n i| ≤ τMax`, local interval regularity of `P.f₁, P.f₂, P.g, P.h` along `Set.uIcc U₀ u₀`
and `Set.uIoo U₀ u₀`, and CFL stability (`0 ≤ φStep n i ≤ φMax`, `0 < S_sum + E`,
`φStep n i ≤ 2 / (S_sum + E)`, `0 ≤ S_sum - E`), every grid node at every time step `n ≤ nMax`
satisfies `|uRef n i - U n i| ≤ e₀ + n * φMax * τMax`. -/
theorem gnsfdRollout_error_le {N s : ℕ} (P : FractionalPDE) (G : NonUniformGrid N)
    (stencil : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → StarStencil s)
    (nbrIdx : (i : Fin (N + 2)) → 0 < i.1 → i.1 < N + 1 → Fin s → Fin (N + 2))
    (φStep : ℕ → Fin (N + 2) → ℝ) (dt : ℝ) (nMax : ℕ)
    (uRef τ : ℕ → Fin (N + 2) → ℝ) (e₀ φMax τMax : ℝ)
    (hφMax : 0 ≤ φMax) (hτMax : 0 ≤ τMax)
    (hinit : ∀ i : Fin (N + 2), |uRef 0 i - P.u₀ (G.node i)| ≤ e₀)
    (hbc : ∀ n < nMax, uRef (n + 1) 0 = P.uL ∧ uRef (n + 1) (Fin.last (N + 1)) = P.uR)
    (hres : ∀ n < nMax, ∀ (i : Fin (N + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1),
      uRef (n + 1) i = uRef n i + φStep n i *
        (spatialOperatorStep P (stencil i hi₀ hi₁) ((n : ℝ) * dt) (uRef n i)
          (fun k ↦ uRef n (nbrIdx i hi₀ hi₁ k)) + τ n i) ∧
      |τ n i| ≤ τMax)
    (hdiff : ∀ n < nMax, ∀ (i : Fin (N + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1),
      let U := gnsfdRollout P G stencil nbrIdx φStep dt
      let t := (n : ℝ) * dt
      let x := (stencil i hi₀ hi₁).center
      let u₀ := uRef n i
      let U₀ := U n i
      ContinuousOn (P.f₁ t x) (Set.uIcc U₀ u₀) ∧
        DifferentiableOn ℝ (P.f₁ t x) (Set.uIoo U₀ u₀) ∧
        ContinuousOn (P.f₂ t x) (Set.uIcc U₀ u₀) ∧
        DifferentiableOn ℝ (P.f₂ t x) (Set.uIoo U₀ u₀) ∧
        ContinuousOn (P.g t x) (Set.uIcc U₀ u₀) ∧
        DifferentiableOn ℝ (P.g t x) (Set.uIoo U₀ u₀) ∧
        ContinuousOn (P.h t x) (Set.uIcc U₀ u₀) ∧
        DifferentiableOn ℝ (P.h t x) (Set.uIoo U₀ u₀))
    (hcfl : ∀ n < nMax, ∀ (i : Fin (N + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N + 1),
      let U := gnsfdRollout P G stencil nbrIdx φStep dt
      let S := stencil i hi₀ hi₁
      let t := (n : ℝ) * dt
      let u₀ := uRef n i
      let U₀ := U n i
      let UNbr := fun k ↦ U n (nbrIdx i hi₀ hi₁ k)
      0 ≤ φStep n i ∧ φStep n i ≤ φMax ∧
      ∀ ξ₁ ∈ Set.uIcc U₀ u₀, ∀ ξ₂ ∈ Set.uIcc U₀ u₀,
        ∀ ξ₃ ∈ Set.uIcc U₀ u₀, ∀ ξ₄ ∈ Set.uIcc U₀ u₀,
        let A := convCoeffA (P.f₁ t S.center u₀) (deriv (P.f₁ t S.center) ξ₁) U₀
        let B := convCoeffB (P.f₂ t S.center u₀) (deriv (P.f₂ t S.center) ξ₂) U₀
        let C := convCoeffC (P.g t S.center u₀) (deriv (P.g t S.center) ξ₃) U₀
        let D := convCoeffD S P.order (deriv (P.f₁ t S.center) ξ₁)
          (deriv (P.f₂ t S.center) ξ₂) (deriv (P.g t S.center) ξ₃)
          (deriv (P.h t S.center) ξ₄) UNbr
        let E := convCoeffE S P.order (P.f₁ t S.center u₀)
          (P.f₂ t S.center u₀) (P.g t S.center u₀)
        let S_sum := convCflSum S P.order A B C D
        0 < S_sum + E ∧ φStep n i ≤ 2 / (S_sum + E) ∧ 0 ≤ S_sum - E) :
    ∀ n ≤ nMax, ∀ i : Fin (N + 2),
      |uRef n i - gnsfdRollout P G stencil nbrIdx φStep dt n i| ≤
        e₀ + (n : ℝ) * φMax * τMax := by
  have he₀_nonneg : 0 ≤ e₀ := (abs_nonneg _).trans (hinit 0)
  intro n hn
  induction n with
  | zero =>
    intro i
    simpa [gnsfdRollout_zero] using hinit i
  | succ m ih =>
    have hm_lt : m < nMax := Nat.lt_of_succ_le hn
    have ih_m := ih hm_lt.le
    intro i
    by_cases h0 : i.1 = 0
    · have hi0 : i = 0 := Fin.ext h0
      subst hi0
      rw [(hbc m hm_lt).1, gnsfdRollout_boundary_left P G stencil nbrIdx φStep dt (Nat.succ_pos m),
        sub_self, abs_zero]
      positivity
    · by_cases hL : i.1 = N + 1
      · have hiL : i = Fin.last (N + 1) := Fin.ext hL
        subst hiL
        rw [(hbc m hm_lt).2,
          gnsfdRollout_boundary_right P G stencil nbrIdx φStep dt (Nat.succ_pos m),
          sub_self, abs_zero]
        positivity
      · have hi0 : 0 < i.1 := Nat.pos_of_ne_zero h0
        have hi1 : i.1 < N + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hL
        obtain ⟨hres_eq, hτ_bd⟩ := hres m hm_lt i hi0 hi1
        obtain ⟨hf₁_cont, hf₁_diff, hf₂_cont, hf₂_diff, hg_cont, hg_diff, hh_cont, hh_diff⟩ :=
          hdiff m hm_lt i hi0 hi1
        obtain ⟨hφ_nonneg, hφ_le, hcfl_node⟩ := hcfl m hm_lt i hi0 hi1
        set U := gnsfdRollout P G stencil nbrIdx φStep dt
        set S := stencil i hi0 hi1
        set t : ℝ := (m : ℝ) * dt
        set eMax : ℝ := e₀ + (m : ℝ) * φMax * τMax
        have heMax_nonneg : 0 ≤ eMax := by dsimp [eMax]; positivity
        obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, ξ₃, hξ₃, ξ₄, hξ₄, hstep⟩ :=
          exists_gnsfd_step_error_bound P S hφ_nonneg (ih_m i)
            (fun k ↦ ih_m (nbrIdx i hi0 hi1 k))
            hf₁_cont hf₁_diff hf₂_cont hf₂_diff hg_cont hg_diff hh_cont hh_diff
            (φVal := φStep m i) (t := t) (τ₀ := τ m i)
            (uNbr := fun k ↦ uRef m (nbrIdx i hi0 hi1 k))
            (UNbr := fun k ↦ U m (nbrIdx i hi0 hi1 k))
        obtain ⟨hSE_pos, hupper, hlower⟩ := hcfl_node ξ₁ hξ₁ ξ₂ hξ₂ ξ₃ hξ₃ ξ₄ hξ₄
        have hcfl_le_one : gnsfdCflFactor (φStep m i) _ _ ≤ 1 :=
          gnsfdCflFactor_le_one_of hφ_nonneg hSE_pos hupper hlower
        have hstep1 : |uRef (m + 1) i - U (m + 1) i| ≤ eMax * 1 + φMax * τMax := by
          have hmul1 := mul_le_mul_of_nonneg_left hcfl_le_one heMax_nonneg
          have hmul2 := mul_le_mul hφ_le hτ_bd (abs_nonneg _) hφMax
          have hU_eq : U (m + 1) i =
              gnsfdNextVal P S (φStep m i) t (U m i) (fun k ↦ U m (nbrIdx i hi0 hi1 k)) :=
            gnsfdRollout_interior P G stencil nbrIdx φStep dt m hi0 hi1
          rw [hres_eq, hU_eq]
          exact hstep.trans (add_le_add hmul1 hmul2)
        calc
          |uRef (m + 1) i - gnsfdRollout P G stencil nbrIdx φStep dt (m + 1) i|
              = |uRef (m + 1) i - U (m + 1) i| := rfl
          _ ≤ eMax * 1 + φMax * τMax := hstep1
          _ = e₀ + ((m + 1 : ℕ) : ℝ) * φMax * τMax := by
              dsimp [eMax]
              push_cast
              ring

/-- Asymptotic global convergence of the explicit GNSFD rollout over `[0, T]` as the initial
error `e₀ k → 0`, local truncation residual `τMax k → 0`, and step ratio `φMax k / dt k → 1`
while `nMax k * dt k ≤ T`. -/
theorem tendsto_gnsfdRollout_error_zero (P : FractionalPDE) (N s : ℕ → ℕ)
    (G : ∀ k, NonUniformGrid (N k))
    (stencil : ∀ k, (i : Fin (N k + 2)) → 0 < i.1 → i.1 < N k + 1 → StarStencil (s k))
    (nbrIdx : ∀ k, (i : Fin (N k + 2)) → 0 < i.1 → i.1 < N k + 1 → Fin (s k) → Fin (N k + 2))
    (φStep : ∀ k, ℕ → Fin (N k + 2) → ℝ) (dt : ℕ → ℝ) (nMax : ℕ → ℕ)
    (uRef τ : ∀ k, ℕ → Fin (N k + 2) → ℝ) (e₀ φMax τMax : ℕ → ℝ) (T : ℝ)
    (hdt_pos : ∀ k, 0 < dt k) (hhorizon : ∀ k, (nMax k : ℝ) * dt k ≤ T)
    (hφMax : ∀ k, 0 ≤ φMax k) (hτMax : ∀ k, 0 ≤ τMax k)
    (hinit : ∀ k, ∀ i : Fin (N k + 2), |uRef k 0 i - P.u₀ ((G k).node i)| ≤ e₀ k)
    (hbc : ∀ k, ∀ n < nMax k,
      uRef k (n + 1) 0 = P.uL ∧ uRef k (n + 1) (Fin.last (N k + 1)) = P.uR)
    (hres : ∀ k, ∀ n < nMax k, ∀ (i : Fin (N k + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N k + 1),
      uRef k (n + 1) i = uRef k n i + φStep k n i *
        (spatialOperatorStep P (stencil k i hi₀ hi₁) ((n : ℝ) * dt k) (uRef k n i)
          (fun r ↦ uRef k n (nbrIdx k i hi₀ hi₁ r)) + τ k n i) ∧
      |τ k n i| ≤ τMax k)
    (hdiff : ∀ k, ∀ n < nMax k, ∀ (i : Fin (N k + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N k + 1),
      let U := gnsfdRollout P (G k) (stencil k) (nbrIdx k) (φStep k) (dt k)
      let t := (n : ℝ) * dt k
      let x := (stencil k i hi₀ hi₁).center
      let u₀ := uRef k n i
      let U₀ := U n i
      ContinuousOn (P.f₁ t x) (Set.uIcc U₀ u₀) ∧
        DifferentiableOn ℝ (P.f₁ t x) (Set.uIoo U₀ u₀) ∧
        ContinuousOn (P.f₂ t x) (Set.uIcc U₀ u₀) ∧
        DifferentiableOn ℝ (P.f₂ t x) (Set.uIoo U₀ u₀) ∧
        ContinuousOn (P.g t x) (Set.uIcc U₀ u₀) ∧
        DifferentiableOn ℝ (P.g t x) (Set.uIoo U₀ u₀) ∧
        ContinuousOn (P.h t x) (Set.uIcc U₀ u₀) ∧
        DifferentiableOn ℝ (P.h t x) (Set.uIoo U₀ u₀))
    (hcfl : ∀ k, ∀ n < nMax k, ∀ (i : Fin (N k + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N k + 1),
      let U := gnsfdRollout P (G k) (stencil k) (nbrIdx k) (φStep k) (dt k)
      let S := stencil k i hi₀ hi₁
      let t := (n : ℝ) * dt k
      let u₀ := uRef k n i
      let U₀ := U n i
      let UNbr := fun r ↦ U n (nbrIdx k i hi₀ hi₁ r)
      0 ≤ φStep k n i ∧ φStep k n i ≤ φMax k ∧
      ∀ ξ₁ ∈ Set.uIcc U₀ u₀, ∀ ξ₂ ∈ Set.uIcc U₀ u₀,
        ∀ ξ₃ ∈ Set.uIcc U₀ u₀, ∀ ξ₄ ∈ Set.uIcc U₀ u₀,
        let A := convCoeffA (P.f₁ t S.center u₀) (deriv (P.f₁ t S.center) ξ₁) U₀
        let B := convCoeffB (P.f₂ t S.center u₀) (deriv (P.f₂ t S.center) ξ₂) U₀
        let C := convCoeffC (P.g t S.center u₀) (deriv (P.g t S.center) ξ₃) U₀
        let D := convCoeffD S P.order (deriv (P.f₁ t S.center) ξ₁)
          (deriv (P.f₂ t S.center) ξ₂) (deriv (P.g t S.center) ξ₃)
          (deriv (P.h t S.center) ξ₄) UNbr
        let E := convCoeffE S P.order (P.f₁ t S.center u₀)
          (P.f₂ t S.center u₀) (P.g t S.center u₀)
        let S_sum := convCflSum S P.order A B C D
        0 < S_sum + E ∧ φStep k n i ≤ 2 / (S_sum + E) ∧ 0 ≤ S_sum - E)
    (he₀_tend : Tendsto e₀ atTop (𝓝 0))
    (hφ_tend : Tendsto (fun k ↦ φMax k / dt k) atTop (𝓝 1))
    (hτ_tend : Tendsto τMax atTop (𝓝 0)) :
    (∀ k, gnsfdRolloutMaxErr P (G k) (stencil k) (nbrIdx k) (φStep k) (dt k) (nMax k) (uRef k) ≤
        e₀ k + T * (φMax k / dt k) * τMax k) ∧
      Tendsto (fun k ↦
        gnsfdRolloutMaxErr P (G k) (stencil k) (nbrIdx k) (φStep k) (dt k) (nMax k) (uRef k))
        atTop (𝓝 0) := by
  have hbound : ∀ k,
      gnsfdRolloutMaxErr P (G k) (stencil k) (nbrIdx k) (φStep k) (dt k) (nMax k) (uRef k) ≤
        e₀ k + T * (φMax k / dt k) * τMax k := by
    intro k
    refine gnsfdRolloutMaxErr_le P (G k) (stencil k) (nbrIdx k) (φStep k) (dt k) (uRef k)
      fun n hn i ↦ ?_
    have hpt := gnsfdRollout_error_le P (G k) (stencil k) (nbrIdx k) (φStep k) (dt k) (nMax k)
      (uRef k) (τ k) (e₀ k) (φMax k) (τMax k) (hφMax k) (hτMax k) (hinit k) (hbc k)
      (hres k) (hdiff k) (hcfl k) n hn i
    have hn_le : (n : ℝ) ≤ nMax k := by exact_mod_cast hn
    have hdt_ne : dt k ≠ 0 := (hdt_pos k).ne'
    have hcoeff_nonneg : 0 ≤ (φMax k / dt k) * τMax k :=
      mul_nonneg (div_nonneg (hφMax k) (hdt_pos k).le) (hτMax k)
    have hacc : (n : ℝ) * φMax k * τMax k ≤ T * (φMax k / dt k) * τMax k := by
      calc
        (n : ℝ) * φMax k * τMax k
            ≤ (nMax k : ℝ) * φMax k * τMax k :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hn_le (hφMax k)) (hτMax k)
        _ = ((nMax k : ℝ) * dt k) * ((φMax k / dt k) * τMax k) := by field_simp [hdt_ne]
        _ ≤ T * ((φMax k / dt k) * τMax k) :=
              mul_le_mul_of_nonneg_right (hhorizon k) hcoeff_nonneg
        _ = T * (φMax k / dt k) * τMax k := by ring
    linarith [hpt, hacc]
  have hrhs_tend : Tendsto (fun k ↦ e₀ k + T * (φMax k / dt k) * τMax k) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k ↦ e₀ k + T * (φMax k / dt k) * τMax k) atTop
        (𝓝 (0 + T * 1 * 0)) :=
      he₀_tend.add ((tendsto_const_nhds.mul hφ_tend).mul hτ_tend)
    simpa only [mul_one, mul_zero, add_zero] using hlim
  exact ⟨hbound, squeeze_zero (fun k ↦ gnsfdRolloutMaxErr_nonneg _ _ _ _ _ _ _ _) hbound
    hrhs_tend⟩

/-- Convergence of the GNSFD rollout for a continuous PDE field `u : ℝ → ℝ → ℝ` with node- and
step-varying denominators `φStep : ∀ k, ℕ → Fin (N k + 2) → ℝ` controlled by an upper envelope
`φMax : ℕ → ℝ` (`0 < φStep k n i ≤ φMax k`, `φMax k / dt k → 1`), matching Section 3.1 and
Section 5 when $\phi(\Delta t)$ varies across nodes and steps. -/
theorem gnsfdRollout_converges_nodeDep (P : FractionalPDE) {N s : ℕ → ℕ}
    (φStep : ∀ k, ℕ → Fin (N k + 2) → ℝ) (φMax : ℕ → ℝ)
    (u : ℝ → ℝ → ℝ) (G : ∀ k, NonUniformGrid (N k))
    (stencil : ∀ k, (i : Fin (N k + 2)) → 0 < i.1 → i.1 < N k + 1 → StarStencil (s k))
    (nbrIdx : ∀ k, (i : Fin (N k + 2)) → 0 < i.1 → i.1 < N k + 1 → Fin (s k) → Fin (N k + 2))
    (dt : ℕ → ℝ) (nMax : ℕ → ℕ) (e₀ τMax : ℕ → ℝ) (T : ℝ)
    (hdt_pos : ∀ k, 0 < dt k)
    (hφ_step : ∀ k n i, 0 < φStep k n i ∧ φStep k n i ≤ φMax k)
    (hφ_tend : Tendsto (fun k ↦ φMax k / dt k) atTop (𝓝 1))
    (hhorizon : ∀ k, (nMax k : ℝ) * dt k ≤ T)
    (hτMax : ∀ k, 0 ≤ τMax k)
    (hcenter : ∀ k (i : Fin (N k + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N k + 1),
      (stencil k i hi₀ hi₁).center = (G k).node i)
    (hnbr_eq : ∀ k (i : Fin (N k + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N k + 1) (r : Fin (s k)),
      (G k).node (nbrIdx k i hi₀ hi₁ r) = (stencil k i hi₀ hi₁).nbr r)
    (hinit : ∀ k (i : Fin (N k + 2)), |u 0 ((G k).node i) - P.u₀ ((G k).node i)| ≤ e₀ k)
    (hbc : ∀ k, ∀ n < nMax k,
      u (((n + 1 : ℕ) : ℝ) * dt k) 0 = P.uL ∧
      u (((n + 1 : ℕ) : ℝ) * dt k) 1 = P.uR)
    (hres : ∀ k, ∀ n < nMax k, ∀ (i : Fin (N k + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N k + 1),
      |gnsfdLocalResidual P (stencil k i hi₀ hi₁) (φStep k n i) ((n : ℝ) * dt k) (dt k) u| ≤
        τMax k)
    (hdiff : ∀ k, ∀ n < nMax k, ∀ (i : Fin (N k + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N k + 1),
      let U := gnsfdRollout P (G k) (stencil k) (nbrIdx k) (φStep k) (dt k)
      let t := (n : ℝ) * dt k
      let x := (stencil k i hi₀ hi₁).center
      let u₀ := u t ((G k).node i)
      let U₀ := U n i
      ContinuousOn (P.f₁ t x) (Set.uIcc U₀ u₀) ∧
        DifferentiableOn ℝ (P.f₁ t x) (Set.uIoo U₀ u₀) ∧
        ContinuousOn (P.f₂ t x) (Set.uIcc U₀ u₀) ∧
        DifferentiableOn ℝ (P.f₂ t x) (Set.uIoo U₀ u₀) ∧
        ContinuousOn (P.g t x) (Set.uIcc U₀ u₀) ∧
        DifferentiableOn ℝ (P.g t x) (Set.uIoo U₀ u₀) ∧
        ContinuousOn (P.h t x) (Set.uIcc U₀ u₀) ∧
        DifferentiableOn ℝ (P.h t x) (Set.uIoo U₀ u₀))
    (hcfl : ∀ k, ∀ n < nMax k, ∀ (i : Fin (N k + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N k + 1),
      ∀ ξ₁ ∈ Set.uIcc
          (gnsfdRollout P (G k) (stencil k) (nbrIdx k) (φStep k) (dt k) n i)
          (u ((n : ℝ) * dt k) ((G k).node i)),
        ∀ ξ₂ ∈ Set.uIcc
            (gnsfdRollout P (G k) (stencil k) (nbrIdx k) (φStep k) (dt k) n i)
            (u ((n : ℝ) * dt k) ((G k).node i)),
          ∀ ξ₃ ∈ Set.uIcc
              (gnsfdRollout P (G k) (stencil k) (nbrIdx k) (φStep k) (dt k) n i)
              (u ((n : ℝ) * dt k) ((G k).node i)),
            ∀ ξ₄ ∈ Set.uIcc
                (gnsfdRollout P (G k) (stencil k) (nbrIdx k) (φStep k) (dt k) n i)
                (u ((n : ℝ) * dt k) ((G k).node i)),
              let φVal := φStep k n i
              let U := gnsfdRollout P (G k) (stencil k) (nbrIdx k) (φStep k) (dt k)
              let S := stencil k i hi₀ hi₁
              let t := (n : ℝ) * dt k
              let u₀ := u t ((G k).node i)
              let U₀ := U n i
              let UNbr := fun r ↦ U n (nbrIdx k i hi₀ hi₁ r)
              let A := convCoeffA (P.f₁ t S.center u₀) (deriv (P.f₁ t S.center) ξ₁) U₀
              let B := convCoeffB (P.f₂ t S.center u₀) (deriv (P.f₂ t S.center) ξ₂) U₀
              let C := convCoeffC (P.g t S.center u₀) (deriv (P.g t S.center) ξ₃) U₀
              let D := convCoeffD S P.order (deriv (P.f₁ t S.center) ξ₁)
                (deriv (P.f₂ t S.center) ξ₂) (deriv (P.g t S.center) ξ₃)
                (deriv (P.h t S.center) ξ₄) UNbr
              let E := convCoeffE S P.order (P.f₁ t S.center u₀)
                (P.f₂ t S.center u₀) (P.g t S.center u₀)
              let S_sum := convCflSum S P.order A B C D
              0 < S_sum + E ∧ φVal ≤ 2 / (S_sum + E) ∧ 0 ≤ S_sum - E)
    (he₀_tend : Tendsto e₀ atTop (𝓝 0))
    (hτ_tend : Tendsto τMax atTop (𝓝 0)) :
    Tendsto (fun k ↦
      gnsfdRolloutMaxErr P (G k) (stencil k) (nbrIdx k) (φStep k) (dt k) (nMax k)
        (fun n i ↦ u ((n : ℝ) * dt k) ((G k).node i)))
      atTop (𝓝 0) := by
  let τ : ∀ k, ℕ → Fin (N k + 2) → ℝ := fun k n i ↦
    if h : 0 < i.1 ∧ i.1 < N k + 1 then
      gnsfdLocalResidual P (stencil k i h.1 h.2) (φStep k n i) ((n : ℝ) * dt k) (dt k) u
    else 0
  have hφMax : ∀ k, 0 ≤ φMax k := fun k ↦
    ((hφ_step k 0 0).1.trans_le (hφ_step k 0 0).2).le
  refine (tendsto_gnsfdRollout_error_zero P N s G stencil nbrIdx φStep dt nMax
    (fun k n i ↦ u ((n : ℝ) * dt k) ((G k).node i))
    τ e₀ φMax τMax T hdt_pos hhorizon hφMax hτMax
    ?_ ?_ ?_ hdiff ?_ he₀_tend hφ_tend hτ_tend).2
  · intro k i
    simpa only [Nat.cast_zero, zero_mul] using hinit k i
  · intro k n hn
    rw [(G k).node_zero, (G k).node_last]
    exact hbc k n hn
  · intro k n hn i hi₀ hi₁
    have hτ_eq : τ k n i =
        gnsfdLocalResidual P (stencil k i hi₀ hi₁) (φStep k n i) ((n : ℝ) * dt k) (dt k) u := by
      dsimp only [τ]
      split_ifs with h
      · rfl
      · exact absurd ⟨hi₀, hi₁⟩ h
    rw [hτ_eq]
    refine ⟨?_, hres k n hn i hi₀ hi₁⟩
    rw [gnsfdLocalResidual_def, hcenter k i hi₀ hi₁]
    have hnbr_fun : (fun r : Fin (s k) ↦ u ((n : ℝ) * dt k) ((stencil k i hi₀ hi₁).nbr r)) =
        fun r : Fin (s k) ↦ u ((n : ℝ) * dt k) ((G k).node (nbrIdx k i hi₀ hi₁ r)) := by
      ext r
      rw [hnbr_eq k i hi₀ hi₁ r]
    rw [hnbr_fun, show ((n + 1 : ℕ) : ℝ) * dt k = (n : ℝ) * dt k + dt k by push_cast; ring]
    field_simp [(hφ_step k n i).1.ne']
    ring
  · intro k n hn i hi₀ hi₁
    exact ⟨(hφ_step k n i).1.le, (hφ_step k n i).2, hcfl k n hn i hi₀ hi₁⟩

/-- Convergence of the GNSFD rollout for a continuous PDE field `u : ℝ → ℝ → ℝ` and admissible
denominator function `φ` (`IsDenominatorFunction φ`): when `dt k → 0⁺`, `0 < φ (dt k)`,
`nMax k * dt k ≤ T`, the local residual `gnsfdLocalResidual` is bounded by `τMax k → 0`, initial
error vanishes, and CFL stability holds, the max-norm error over `[0, T]` converges to `0`. -/
theorem gnsfdRollout_converges (P : FractionalPDE) (φ : ℝ → ℝ) (hφ : IsDenominatorFunction φ)
    (u : ℝ → ℝ → ℝ) (N s : ℕ → ℕ) (G : ∀ k, NonUniformGrid (N k))
    (stencil : ∀ k, (i : Fin (N k + 2)) → 0 < i.1 → i.1 < N k + 1 → StarStencil (s k))
    (nbrIdx : ∀ k, (i : Fin (N k + 2)) → 0 < i.1 → i.1 < N k + 1 → Fin (s k) → Fin (N k + 2))
    (dt : ℕ → ℝ) (nMax : ℕ → ℕ) (e₀ τMax : ℕ → ℝ) (T : ℝ)
    (hdt_pos : ∀ k, 0 < dt k) (hdt_tend : Tendsto dt atTop (𝓝 0))
    (hφ_pos : ∀ k, 0 < φ (dt k)) (hhorizon : ∀ k, (nMax k : ℝ) * dt k ≤ T)
    (hτMax : ∀ k, 0 ≤ τMax k)
    (hcenter : ∀ k (i : Fin (N k + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N k + 1),
      (stencil k i hi₀ hi₁).center = (G k).node i)
    (hnbr_eq : ∀ k (i : Fin (N k + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N k + 1) (r : Fin (s k)),
      (G k).node (nbrIdx k i hi₀ hi₁ r) = (stencil k i hi₀ hi₁).nbr r)
    (hinit : ∀ k (i : Fin (N k + 2)), |u 0 ((G k).node i) - P.u₀ ((G k).node i)| ≤ e₀ k)
    (hbc : ∀ k, ∀ n < nMax k,
      u (((n + 1 : ℕ) : ℝ) * dt k) 0 = P.uL ∧
      u (((n + 1 : ℕ) : ℝ) * dt k) 1 = P.uR)
    (hres : ∀ k, ∀ n < nMax k, ∀ (i : Fin (N k + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N k + 1),
      |gnsfdLocalResidual P (stencil k i hi₀ hi₁) (φ (dt k)) ((n : ℝ) * dt k) (dt k) u| ≤
        τMax k)
    (hdiff : ∀ k, ∀ n < nMax k, ∀ (i : Fin (N k + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N k + 1),
      let U := gnsfdRollout P (G k) (stencil k) (nbrIdx k) (fun _ _ ↦ φ (dt k)) (dt k)
      let t := (n : ℝ) * dt k
      let x := (stencil k i hi₀ hi₁).center
      let u₀ := u t ((G k).node i)
      let U₀ := U n i
      ContinuousOn (P.f₁ t x) (Set.uIcc U₀ u₀) ∧
        DifferentiableOn ℝ (P.f₁ t x) (Set.uIoo U₀ u₀) ∧
        ContinuousOn (P.f₂ t x) (Set.uIcc U₀ u₀) ∧
        DifferentiableOn ℝ (P.f₂ t x) (Set.uIoo U₀ u₀) ∧
        ContinuousOn (P.g t x) (Set.uIcc U₀ u₀) ∧
        DifferentiableOn ℝ (P.g t x) (Set.uIoo U₀ u₀) ∧
        ContinuousOn (P.h t x) (Set.uIcc U₀ u₀) ∧
        DifferentiableOn ℝ (P.h t x) (Set.uIoo U₀ u₀))
    (hcfl : ∀ k, ∀ n < nMax k, ∀ (i : Fin (N k + 2)) (hi₀ : 0 < i.1) (hi₁ : i.1 < N k + 1),
      ∀ ξ₁ ∈ Set.uIcc
          (gnsfdRollout P (G k) (stencil k) (nbrIdx k) (fun _ _ ↦ φ (dt k)) (dt k) n i)
          (u ((n : ℝ) * dt k) ((G k).node i)),
        ∀ ξ₂ ∈ Set.uIcc
            (gnsfdRollout P (G k) (stencil k) (nbrIdx k) (fun _ _ ↦ φ (dt k)) (dt k) n i)
            (u ((n : ℝ) * dt k) ((G k).node i)),
          ∀ ξ₃ ∈ Set.uIcc
              (gnsfdRollout P (G k) (stencil k) (nbrIdx k) (fun _ _ ↦ φ (dt k)) (dt k) n i)
              (u ((n : ℝ) * dt k) ((G k).node i)),
            ∀ ξ₄ ∈ Set.uIcc
                (gnsfdRollout P (G k) (stencil k) (nbrIdx k) (fun _ _ ↦ φ (dt k)) (dt k) n i)
                (u ((n : ℝ) * dt k) ((G k).node i)),
              let φVal := φ (dt k)
              let U := gnsfdRollout P (G k) (stencil k) (nbrIdx k) (fun _ _ ↦ φVal) (dt k)
              let S := stencil k i hi₀ hi₁
              let t := (n : ℝ) * dt k
              let u₀ := u t ((G k).node i)
              let U₀ := U n i
              let UNbr := fun r ↦ U n (nbrIdx k i hi₀ hi₁ r)
              let A := convCoeffA (P.f₁ t S.center u₀) (deriv (P.f₁ t S.center) ξ₁) U₀
              let B := convCoeffB (P.f₂ t S.center u₀) (deriv (P.f₂ t S.center) ξ₂) U₀
              let C := convCoeffC (P.g t S.center u₀) (deriv (P.g t S.center) ξ₃) U₀
              let D := convCoeffD S P.order (deriv (P.f₁ t S.center) ξ₁)
                (deriv (P.f₂ t S.center) ξ₂) (deriv (P.g t S.center) ξ₃)
                (deriv (P.h t S.center) ξ₄) UNbr
              let E := convCoeffE S P.order (P.f₁ t S.center u₀)
                (P.f₂ t S.center u₀) (P.g t S.center u₀)
              let S_sum := convCflSum S P.order A B C D
              0 < S_sum + E ∧ φVal ≤ 2 / (S_sum + E) ∧ 0 ≤ S_sum - E)
    (he₀_tend : Tendsto e₀ atTop (𝓝 0))
    (hτ_tend : Tendsto τMax atTop (𝓝 0)) :
    Tendsto (fun k ↦
      gnsfdRolloutMaxErr P (G k) (stencil k) (nbrIdx k) (fun _ _ ↦ φ (dt k)) (dt k) (nMax k)
        (fun n i ↦ u ((n : ℝ) * dt k) ((G k).node i)))
      atTop (𝓝 0) := by
  have hdt_nhdsGT : Tendsto dt atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdt_tend
      (Eventually.of_forall hdt_pos)
  have hφ_tend : Tendsto (fun k ↦ φ (dt k) / dt k) atTop (𝓝 1) :=
    (isDenominatorFunction_tendsto_nhdsGT hφ).comp hdt_nhdsGT
  exact gnsfdRollout_converges_nodeDep P (fun k _ _ ↦ φ (dt k)) (fun k ↦ φ (dt k))
    u G stencil nbrIdx dt nMax e₀ τMax T hdt_pos
    (fun k _ _ ↦ ⟨hφ_pos k, le_rfl⟩) hφ_tend hhorizon hτMax hcenter hnbr_eq
    hinit hbc hres hdiff hcfl he₀_tend hτ_tend

end GlobalConvergence

/-! ### 4. Concrete Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitness

/-- Sample diffusion–reaction `FractionalPDE` with unit diffusivity $f_2 = 1$, linear decay and
forcing $h(t, x, u) = -u + 2 e^{-t}$, and exact solution $u(t, x) = x(1 - x)e^{-t}$. -/
@[expose] noncomputable def convWitnessPDE : FractionalPDE where
  order := 1 / 2
  anchor := 0
  f₁ := fun _ _ _ ↦ 0
  f₂ := fun _ _ _ ↦ 1
  g := fun _ _ _ ↦ 0
  h := fun t _ u ↦ -u + 2 * Real.exp (-t)
  u₀ := fun x ↦ x * (1 - x)
  uL := 0
  uR := 0

/-- Exact analytical solution $u(t, x) = x(1 - x)e^{-t}$ of `convWitnessPDE`. -/
@[expose] noncomputable def convWitnessSol (t x : ℝ) : ℝ :=
  x * (1 - x) * Real.exp (-t)

/-- Definitional unfolding of `convWitnessSol`. -/
lemma convWitnessSol_def (t x : ℝ) :
    convWitnessSol t x = x * (1 - x) * Real.exp (-t) :=
  rfl

/-- `convWitnessSol` satisfies `IsFractionalPDESolution` for `convWitnessPDE`. -/
theorem isFractionalPDESolution_convWitness :
    IsFractionalPDESolution convWitnessPDE convWitnessSol := by
  rw [isFractionalPDESolution_iff]
  refine ⟨fun t _ht x _hx ↦ ?_, fun x _hx ↦ ?_, fun t _ht ↦ ?_⟩
  · have ht_deriv : HasDerivAt (fun τ ↦ convWitnessSol τ x)
        (-(x * (1 - x) * Real.exp (-t))) t := by
      have hrexp : HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      simpa [convWitnessSol, mul_neg] using hrexp.const_mul (x * (1 - x))
    have hspatial_cd : ContDiff ℝ ⊤ (fun y ↦ y * (1 - y) * Real.exp (-t)) :=
      (contDiff_id.mul (contDiff_const.sub contDiff_id)).mul contDiff_const
    have hx_deriv1_all : deriv (convWitnessSol t) =
        fun y ↦ (1 - 2 * y) * Real.exp (-t) := by
      ext y
      have hp : HasDerivAt (fun z : ℝ ↦ z * (1 - z)) (1 * (1 - y) + y * (0 - 1)) y :=
        (hasDerivAt_id' y).fun_mul ((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y))
      exact ((hp.mul_const (Real.exp (-t))).congr_deriv (by ring)).deriv
    have hx_deriv2 : iteratedDeriv 2 (convWitnessSol t) x = -2 * Real.exp (-t) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hx_deriv1_all]
      have hlin : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (0 - 2 * 1) x :=
        (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul (2 : ℝ))
      exact ((hlin.mul_const (Real.exp (-t))).congr_deriv (by ring)).deriv
    refine ⟨ht_deriv.differentiableAt, hspatial_cd.contDiffAt.of_le le_top, ?_⟩
    rw [ht_deriv.deriv, pdeSpatialRhs_def]
    simp only [convWitnessPDE, convWitnessSol, hx_deriv2]
    ring
  · simp [convWitnessSol, convWitnessPDE]
  · simp [convWitnessSol, convWitnessPDE]

private lemma twoSided_unitWeight_classicalLambda {S : StarStencil 2}
    (hw : S.weight = fun _ ↦ 1) (h₀_neg : S.offset 0 < 0) (h₁_pos : 0 < S.offset 1) :
    classicalLambda S 0 1 = 2 / ((-S.offset 0) * ((-S.offset 0) + S.offset 1)) ∧
      classicalLambda S 1 1 = 2 / (S.offset 1 * ((-S.offset 0) + S.offset 1)) ∧
      classicalLambda0 S 1 = 2 / ((-S.offset 0) * S.offset 1) := by
  have hS : S.IsNonDegenerate := by
    rw [StarStencil.isNonDegenerate_iff]
    refine ⟨0, 1, by decide, by simp [hw], by simp [hw],
      (StarStencil.offset_eq_zero_iff S 0).not.mp h₀_neg.ne,
      (StarStencil.offset_eq_zero_iff S 1).not.mp h₁_pos.ne', fun h_eq ↦ ?_⟩
    have h01 : S.offset 0 = S.offset 1 := by simp [StarStencil.offset_def, h_eq]
    linarith
  have hm1 := sum_classicalLambda_one_mul_offset hS
  have hm2 := sum_classicalLambda_one_mul_offset_sq hS
  rw [Fin.sum_univ_two] at hm1 hm2
  set a := -S.offset 0
  set b := S.offset 1
  have ha_pos : 0 < a := neg_pos.mpr h₀_neg
  have hab_pos : 0 < a + b := add_pos ha_pos h₁_pos
  have hl0 : classicalLambda S 0 1 = 2 / (a * (a + b)) := by
    refine eq_div_of_mul_eq (mul_pos ha_pos hab_pos).ne' ?_
    dsimp [a, b] at *; linear_combination -S.offset 1 * hm1 + hm2
  have hl1 : classicalLambda S 1 1 = 2 / (b * (a + b)) := by
    refine eq_div_of_mul_eq (mul_pos h₁_pos hab_pos).ne' ?_
    dsimp [a, b] at *; linear_combination -S.offset 0 * hm1 + hm2
  refine ⟨hl0, hl1, ?_⟩
  rw [classicalLambda0_def, Finset.sum_apply, Fin.sum_univ_two, hl0, hl1]
  field_simp [ha_pos.ne', h₁_pos.ne', hab_pos.ne']; ring

private lemma sampleGrid_stencil_props (i : Fin 5) (hi₀ : 0 < i.1) (hi₁ : i.1 < 4) :
    let S := StarStencil.twoSided sampleNonUniformGrid i hi₀ hi₁ (fun _ ↦ 1)
    S.IsNonDegenerate ∧ 0 < classicalLambda S 0 1 ∧ 0 < classicalLambda S 1 1 ∧
      0 < classicalLambda0 S 1 ∧ classicalLambda0 S 1 ≤ 40 := by
  intro S
  have hS : S.IsNonDegenerate :=
    StarStencil.isNonDegenerate_twoSided sampleNonUniformGrid i hi₀ hi₁ one_ne_zero one_ne_zero
  obtain ⟨hl0, hl1, hl0_sum⟩ := twoSided_unitWeight_classicalLambda rfl
    (StarStencil.offset_twoSided_zero_neg sampleNonUniformGrid i hi₀ hi₁ _)
    (StarStencil.offset_twoSided_one_pos sampleNonUniformGrid i hi₀ hi₁ _)
  have ha : 0 < -S.offset 0 :=
    neg_pos.mpr (StarStencil.offset_twoSided_zero_neg sampleNonUniformGrid i hi₀ hi₁ _)
  have hb : 0 < S.offset 1 :=
    StarStencil.offset_twoSided_one_pos sampleNonUniformGrid i hi₀ hi₁ _
  refine ⟨hS, by rw [hl0]; positivity, by rw [hl1]; positivity,
    by rw [hl0_sum]; positivity, ?_⟩
  rw [hl0_sum]
  fin_cases i
  · exfalso; exact Nat.not_lt_zero _ hi₀
  · have h0 : S.offset 0 = 0 - 0.2 := rfl
    have h1 : S.offset 1 = 0.45 - 0.2 := rfl
    rw [h0, h1]; norm_num
  · have h0 : S.offset 0 = 0.2 - 0.45 := rfl
    have h1 : S.offset 1 = 0.75 - 0.45 := rfl
    rw [h0, h1]; norm_num
  · have h0 : S.offset 0 = 0.45 - 0.75 := rfl
    have h1 : S.offset 1 = 1 - 0.75 := rfl
    rw [h0, h1]; norm_num
  · exfalso; exact Nat.lt_irrefl 4 hi₁

private noncomputable def convWitnessDt (k : ℕ) : ℝ :=
  1 / (50 * ((k : ℝ) + 1))

private lemma convWitnessDt_props (k : ℕ) :
    0 < convWitnessDt k ∧ convWitnessDt k ≤ 1 / 50 ∧
      0 < sinDenom 1 (convWitnessDt k) ∧ sinDenom 1 (convWitnessDt k) ≤ convWitnessDt k := by
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdt_pos : 0 < convWitnessDt k := one_div_pos.mpr (by linarith)
  have hdt_le : convWitnessDt k ≤ 1 / 50 := by
    rw [convWitnessDt]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨hdt_pos, hdt_le, sinDenom_pos one_pos hdt_pos (by linarith [Real.two_le_pi]), ?_⟩
  rw [sinDenom_def, one_mul, div_one]; exact Real.sin_le hdt_pos.le

private lemma convWitness_localResidual_le {i : Fin 5} (hi₀ : 0 < i.1) (hi₁ : i.1 < 4)
    {t dt : ℝ} (ht : 0 ≤ t) (hdt : 0 < dt) (hdt_le : dt ≤ 1 / 50) :
    |gnsfdLocalResidual convWitnessPDE
        (StarStencil.twoSided sampleNonUniformGrid i hi₀ hi₁ (fun _ ↦ 1))
        (sinDenom 1 dt) t dt convWitnessSol| ≤ (4 / 3) * dt := by
  set S := StarStencil.twoSided sampleNonUniformGrid i hi₀ hi₁ (fun _ ↦ 1)
  set x := S.center
  have hS : S.IsNonDegenerate := (sampleGrid_stencil_props i hi₀ hi₁).1
  have hx_mem : x ∈ Icc (0 : ℝ) 1 := sampleNonUniformGrid.node_mem_Icc i
  have hquad_eq :
      discreteDeriv2 S (convWitnessSol t x) (fun r ↦ convWitnessSol t (S.nbr r)) =
        -2 * Real.exp (-t) := by
    have hnbr : (fun r : Fin 2 ↦ convWitnessSol t (S.nbr r)) =
        fun r : Fin 2 ↦ convWitnessSol t x + ((1 - 2 * x) * Real.exp (-t)) * (S.nbr r - x) +
          ((-2 * Real.exp (-t)) / 2) * (S.nbr r - x) ^ 2 := by
      ext r; simp only [convWitnessSol]; ring
    rw [hnbr]
    exact discreteDeriv2_quadratic hS _ _ _
  have hres_eq :
      gnsfdLocalResidual convWitnessPDE S (sinDenom 1 dt) t dt convWitnessSol =
        (convWitnessSol (t + dt) x - convWitnessSol t x) / sinDenom 1 dt -
          (-(x * (1 - x) * Real.exp (-t))) := by
    rw [gnsfdLocalResidual_def, spatialOperatorStep_def]
    simp only [convWitnessPDE, zero_mul, zero_add, one_mul]
    rw [hquad_eq]
    dsimp only [x]
    simp only [convWitnessSol]
    ring
  have hrexp : ∀ s : ℝ, HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-s)) s := fun s ↦ by
    simpa using (hasDerivAt_neg s).exp
  have hd1 : ∀ s : ℝ, HasDerivAt (fun τ ↦ convWitnessSol τ x)
      (-(x * (1 - x) * Real.exp (-s))) s := fun s ↦ by
    simpa [convWitnessSol, mul_neg] using (hrexp s).const_mul (x * (1 - x))
  have hd2 : ∀ s : ℝ, HasDerivAt (fun τ ↦ -(x * (1 - x) * Real.exp (-τ)))
      (x * (1 - x) * Real.exp (-s)) s := fun s ↦
    (((hrexp s).const_mul (x * (1 - x))).neg).congr_deriv (by ring)
  have hx_prod : 0 ≤ x * (1 - x) ∧ x * (1 - x) ≤ 1 :=
    ⟨mul_nonneg hx_mem.1 (sub_nonneg.mpr hx_mem.2), by nlinarith [hx_mem.1, hx_mem.2]⟩
  have hval_le : ∀ s ≥ 0, |x * (1 - x) * Real.exp (-s)| ≤ 1 := fun s hs ↦ by
    rw [abs_mul, abs_of_nonneg hx_prod.1, abs_of_pos (Real.exp_pos (-s))]
    have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [hx_prod.1, hx_prod.2]
  have hrem := abs_taylor_first_remainder_le (fun s _ ↦ hd1 s) (by fun_prop) (fun s _ ↦ hd2 s)
    fun s hs ↦ hval_le s (by linarith [hs.1, min_eq_left (a := t) (b := t + dt) (by linarith)])
  have hsin_err : |sinDenom 1 dt - dt| ≤ (1 / 6 : ℝ) * dt ^ 2 := by
    have hb := abs_sinDenom_sub_le (μ := 1) (dt := dt) (R := 1) one_ne_zero
      (by rw [abs_of_pos hdt]; linarith)
    norm_num at hb ⊢; exact hb
  have hlin := abs_nonstandardTimeQuot_sub_deriv_le_linear (φ := sinDenom 1)
    (v := fun τ ↦ convWitnessSol τ x) hdt hrem hsin_err (by linarith)
  have hv'_le : |-(x * (1 - x) * Real.exp (-t))| ≤ 1 := by rw [abs_neg]; exact hval_le t ht
  rw [hres_eq]
  exact hlin.trans (mul_le_mul_of_nonneg_right (by linarith) hdt.le)

private lemma convWitness_diff (t x : ℝ) (s₁ s₂ : Set ℝ) :
    ContinuousOn (convWitnessPDE.f₁ t x) s₁ ∧
      DifferentiableOn ℝ (convWitnessPDE.f₁ t x) s₂ ∧
      ContinuousOn (convWitnessPDE.f₂ t x) s₁ ∧
      DifferentiableOn ℝ (convWitnessPDE.f₂ t x) s₂ ∧
      ContinuousOn (convWitnessPDE.g t x) s₁ ∧
      DifferentiableOn ℝ (convWitnessPDE.g t x) s₂ ∧
      ContinuousOn (convWitnessPDE.h t x) s₁ ∧
      DifferentiableOn ℝ (convWitnessPDE.h t x) s₂ :=
  ⟨continuousOn_const, differentiableOn_const (0 : ℝ),
    continuousOn_const, differentiableOn_const (1 : ℝ),
    continuousOn_const, differentiableOn_const (0 : ℝ),
    continuousOn_id.neg.add continuousOn_const,
      differentiableOn_id.neg.add (differentiableOn_const _)⟩

private lemma convWitness_cfl (k : ℕ) (i : Fin 5) (hi₀ : 0 < i.1) (hi₁ : i.1 < 4)
    (t U₀ u₀ : ℝ) (UNbr : Fin 2 → ℝ) (ξ₁ ξ₂ ξ₃ ξ₄ : ℝ) :
    let S := StarStencil.twoSided sampleNonUniformGrid i hi₀ hi₁ (fun _ ↦ 1)
    let A := convCoeffA (convWitnessPDE.f₁ t S.center u₀)
      (deriv (convWitnessPDE.f₁ t S.center) ξ₁) U₀
    let B := convCoeffB (convWitnessPDE.f₂ t S.center u₀)
      (deriv (convWitnessPDE.f₂ t S.center) ξ₂) U₀
    let C := convCoeffC (convWitnessPDE.g t S.center u₀)
      (deriv (convWitnessPDE.g t S.center) ξ₃) U₀
    let D := convCoeffD S convWitnessPDE.order (deriv (convWitnessPDE.f₁ t S.center) ξ₁)
      (deriv (convWitnessPDE.f₂ t S.center) ξ₂) (deriv (convWitnessPDE.g t S.center) ξ₃)
      (deriv (convWitnessPDE.h t S.center) ξ₄) UNbr
    let E := convCoeffE S convWitnessPDE.order (convWitnessPDE.f₁ t S.center u₀)
      (convWitnessPDE.f₂ t S.center u₀) (convWitnessPDE.g t S.center u₀)
    let S_sum := convCflSum S convWitnessPDE.order A B C D
    0 < S_sum + E ∧ sinDenom 1 (convWitnessDt k) ≤ 2 / (S_sum + E) ∧ 0 ≤ S_sum - E := by
  intro S A B C D E S_sum
  obtain ⟨_, hl0_pos, hl1_pos, hlam0_pos, hlam0_le⟩ := sampleGrid_stencil_props i hi₀ hi₁
  obtain ⟨_, hdt_le, _, hsin_le⟩ := convWitnessDt_props k
  have hdf₁ : deriv (convWitnessPDE.f₁ t S.center) ξ₁ = 0 := deriv_const ξ₁ (0 : ℝ)
  have hdf₂ : deriv (convWitnessPDE.f₂ t S.center) ξ₂ = 0 := deriv_const ξ₂ (1 : ℝ)
  have hdg : deriv (convWitnessPDE.g t S.center) ξ₃ = 0 := deriv_const ξ₃ (0 : ℝ)
  have hdh : deriv (convWitnessPDE.h t S.center) ξ₄ = -1 := by
    have hd := ((hasDerivAt_id ξ₄).neg.add_const (2 * Real.exp (-t))).deriv
    simp [convWitnessPDE]
  have hA : A = 0 := by simp [A, convCoeffA_def, convWitnessPDE]
  have hB : B = 1 := by simp [B, convCoeffB_def, convWitnessPDE]
  have hC : C = 0 := by simp [C, convCoeffC_def, convWitnessPDE]
  have hD : D = 1 := by simp [D, convCoeffD_def, hdf₁, hdf₂, hdg, hdh]
  have hE : E = classicalLambda0 S 1 := by
    dsimp only [E]
    rw [convCoeffE_def, classicalLambda0_def, Finset.sum_apply]
    simp only [convWitnessPDE, abs_zero, zero_mul, zero_add, add_zero, abs_one, one_mul]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, abs_of_pos hl0_pos, abs_of_pos hl1_pos]
  have hS_sum : S_sum = classicalLambda0 S 1 + 1 := by
    dsimp only [S_sum]; rw [convCflSum_def, hA, hB, hC, hD]; ring
  have hSE_pos : 0 < S_sum + E := by linarith
  have hfrac : (2 : ℝ) / 81 ≤ 2 / (S_sum + E) :=
    div_le_div_of_nonneg_left (by norm_num) hSE_pos (by linarith)
  exact ⟨hSE_pos, by linarith, by linarith⟩

/-- Non-vacuity witness for `gnsfdRollout_error_le`: on `convWitnessPDE` with exact solution
`convWitnessSol`, the non-uniform grid `sampleNonUniformGrid`, two-sided unit-weight stencils,
and `sinDenom 1 (1 / (50 * (k + 1)))`, the CFL hypotheses hold unconditionally and the global
nodal error satisfies `|u(t_n, x_i) - U_i^n| ≤ n * φ(Δt) * (4 / 3) * Δt`. -/
theorem convWitness_cfl_and_error_bound (k : ℕ) (n : ℕ) (hn : n ≤ 50 * (k + 1)) (i : Fin 5) :
    |convWitnessSol ((n : ℝ) * (1 / (50 * ((k : ℝ) + 1)))) (sampleNonUniformGrid.node i) -
        gnsfdRollout convWitnessPDE sampleNonUniformGrid
          (fun j hj₀ hj₁ ↦ StarStencil.twoSided sampleNonUniformGrid j hj₀ hj₁ (fun _ ↦ 1))
          twoSidedNbrIdx (fun _ _ ↦ sinDenom 1 (1 / (50 * ((k : ℝ) + 1))))
          (1 / (50 * ((k : ℝ) + 1))) n i| ≤
      (n : ℝ) * sinDenom 1 (1 / (50 * ((k : ℝ) + 1))) *
        ((4 / 3) * (1 / (50 * ((k : ℝ) + 1)))) := by
  obtain ⟨hdt_pos, hdt_le, hsin_pos, _⟩ := convWitnessDt_props k
  have hnode0 : sampleNonUniformGrid.node 0 = 0 := rfl
  have hnode4 : sampleNonUniformGrid.node 4 = 1 := rfl
  have hbound := gnsfdRollout_error_le convWitnessPDE sampleNonUniformGrid
    (fun j hj₀ hj₁ ↦ StarStencil.twoSided sampleNonUniformGrid j hj₀ hj₁ (fun _ ↦ 1))
    twoSidedNbrIdx (fun _ _ ↦ sinDenom 1 (convWitnessDt k)) (convWitnessDt k) (50 * (k + 1))
    (fun m j ↦ convWitnessSol ((m : ℝ) * convWitnessDt k) (sampleNonUniformGrid.node j))
    (fun m j ↦ if h : 0 < j.1 ∧ j.1 < 4 then
      gnsfdLocalResidual convWitnessPDE
        (StarStencil.twoSided sampleNonUniformGrid j h.1 h.2 (fun _ ↦ 1))
        (sinDenom 1 (convWitnessDt k)) ((m : ℝ) * convWitnessDt k) (convWitnessDt k)
        convWitnessSol
      else 0)
    0 (sinDenom 1 (convWitnessDt k)) ((4 / 3) * convWitnessDt k)
    hsin_pos.le (by positivity)
    (fun j ↦ by simp [convWitnessSol, convWitnessPDE])
    (fun m _ ↦ ⟨by simp [convWitnessSol, convWitnessPDE, hnode0],
      by simp [convWitnessSol, convWitnessPDE, hnode4]⟩)
    (fun m _ j hj₀ hj₁ ↦ ?_)
    (fun m _ j hj₀ hj₁ ↦ convWitness_diff _ _ _ _)
    (fun m _ j hj₀ hj₁ ↦ ⟨hsin_pos.le, le_rfl, fun ξ₁ _ ξ₂ _ ξ₃ _ ξ₄ _ ↦
      convWitness_cfl k j hj₀ hj₁ _ _ _ _ ξ₁ ξ₂ ξ₃ ξ₄⟩)
    n hn i
  · simpa only [convWitnessDt, zero_add] using hbound
  · simp only [hj₀, hj₁, and_self, ↓reduceDIte]
    refine ⟨?_, convWitness_localResidual_le hj₀ hj₁ (by positivity) hdt_pos hdt_le⟩
    rw [gnsfdLocalResidual_def, StarStencil.twoSided_center]
    have hnbr_fun :
        (fun r : Fin 2 ↦ convWitnessSol ((m : ℝ) * convWitnessDt k)
          ((StarStencil.twoSided sampleNonUniformGrid j hj₀ hj₁ (fun _ ↦ 1)).nbr r)) =
        fun r : Fin 2 ↦ convWitnessSol ((m : ℝ) * convWitnessDt k)
          (sampleNonUniformGrid.node (twoSidedNbrIdx j hj₀ hj₁ r)) := by
      ext r; rw [node_twoSidedNbrIdx_eq]
    rw [hnbr_fun, show ((m + 1 : ℕ) : ℝ) * convWitnessDt k =
      (m : ℝ) * convWitnessDt k + convWitnessDt k by push_cast; ring]
    field_simp [hsin_pos.ne']; ring

/-- Non-vacuity witness for `gnsfdRollout_converges`: along the time-step sequence
`Δt_k = 1 / (50 * (k + 1))` with `50 * (k + 1)` steps up to `T = 1`, the global max-norm
GNSFD rollout error on `convWitnessPDE` converges to `0` as `k → ∞`. -/
theorem convWitness_tendsto_error_zero :
    Tendsto (fun k : ℕ ↦
      gnsfdRolloutMaxErr convWitnessPDE sampleNonUniformGrid
        (fun j hj₀ hj₁ ↦ StarStencil.twoSided sampleNonUniformGrid j hj₀ hj₁ (fun _ ↦ 1))
        twoSidedNbrIdx (fun _ _ ↦ sinDenom 1 (1 / (50 * ((k : ℝ) + 1))))
        (1 / (50 * ((k : ℝ) + 1))) (50 * (k + 1))
        (fun n i ↦ convWitnessSol ((n : ℝ) * (1 / (50 * ((k : ℝ) + 1))))
          (sampleNonUniformGrid.node i)))
      atTop (𝓝 0) := by
  have hdt_tend : Tendsto convWitnessDt atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
  have hhorizon : ∀ k : ℕ, ((50 * (k + 1) : ℕ) : ℝ) * convWitnessDt k ≤ 1 := fun k ↦ by
    have hden_ne : (50 : ℝ) * ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [convWitnessDt]; push_cast; field_simp [hden_ne]; exact le_rfl
  exact gnsfdRollout_converges convWitnessPDE (sinDenom 1)
    (isDenominatorFunction_sinDenom one_ne_zero) convWitnessSol
    (fun _ ↦ 3) (fun _ ↦ 2) (fun _ ↦ sampleNonUniformGrid)
    (fun _ j hj₀ hj₁ ↦ StarStencil.twoSided sampleNonUniformGrid j hj₀ hj₁ (fun _ ↦ 1))
    (fun _ ↦ twoSidedNbrIdx) convWitnessDt (fun k ↦ 50 * (k + 1))
    (fun _ ↦ 0) (fun k ↦ (4 / 3 : ℝ) * convWitnessDt k) 1
    (fun k ↦ (convWitnessDt_props k).1) hdt_tend
    (fun k ↦ (convWitnessDt_props k).2.2.1) hhorizon
    (fun k ↦ mul_nonneg (by norm_num) (convWitnessDt_props k).1.le)
    (fun _ _ _ _ ↦ rfl)
    (fun _ j hj₀ hj₁ r ↦ node_twoSidedNbrIdx_eq sampleNonUniformGrid j hj₀ hj₁ _ r)
    (fun _ i ↦ by simp [convWitnessSol, convWitnessPDE])
    (fun _ _ _ ↦ ⟨by simp [convWitnessSol, convWitnessPDE],
      by simp [convWitnessSol, convWitnessPDE]⟩)
    (fun k n _ j hj₀ hj₁ ↦ convWitness_localResidual_le hj₀ hj₁
      (mul_nonneg (Nat.cast_nonneg n) (convWitnessDt_props k).1.le)
      (convWitnessDt_props k).1 (convWitnessDt_props k).2.1)
    (fun _ _ _ _ _ _ ↦ convWitness_diff _ _ _ _)
    (fun k _ _ j hj₀ hj₁ ξ₁ _ ξ₂ _ ξ₃ _ ξ₄ _ ↦
      convWitness_cfl k j hj₀ hj₁ _ _ _ _ ξ₁ ξ₂ ξ₃ ξ₄)
    tendsto_const_nhds (by simpa only [mul_zero] using hdt_tend.const_mul (4 / 3 : ℝ))

end NonVacuityWitness

end Papers.arxiv_2509_12209
