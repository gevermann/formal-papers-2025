module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, James Halverson, "Quantum
   Mechanics and Neural Networks", arXiv:2504.05462 (v1), https://arxiv.org/abs/2504.05462.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05462.ParameterSplitting
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Path-Integral Commutators and Non-Differentiable Trajectories

Formalization of Appendix A (`\label{app:commutators}`, lines 1387–1502: *"Commutators and
Non-Differentiability"*) of Christian Ferko and James Halverson, *"Quantum Mechanics and Neural
Networks"* (`arXiv:2504.05462v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Free-Particle Euclidean Propagator (eq. A.7)**: `freePropagator` ($m = 1$), positivity,
  symmetry, continuity, measurability, and unit normalization.
- **Endpoint Derivatives & Velocity-Insertion Identities (eqs. A.9–A.11)**: endpoint derivatives,
  velocity-insertion formulas (`velocityInsertion_snd`, repaired `velocityInsertion_fst_repaired`,
  and line-1458 sign counterexample), and product rule (`velocityInsertion_productRule`).
- **Gaussian Integration by Parts & Chapman–Kolmogorov Composition (eqs. A.12–A.13)**:
  `integral_freePropagator_ibp`, `integral_freePropagator_mul`, and `integral_singleStepCommutator`.
- **Full $N$-Step Discrete Path-Integral Commutator Collapse (eqs. A.8, A.11–A.15)**:
  `gridPath`, `discretePropagatorKernel`, $N$-step propagator fold
  (`integral_discretePropagatorKernel`), commutator collapse (`discretePathIntegralCommutator_eq`),
  mesh independence (`discretePathIntegralCommutator_eq_of_endpoints`), and $\Delta t \to 0^+$
  limits (`tendsto_discretePathIntegralCommutator_uniform`,
  `tendsto_discretePathIntegralCommutator_nhdsGT`).
- **Contrast with Smoothly Differentiable Paths (eq. A.16)**: `nonuniformDiscreteCommutator`
  extending `discreteCommutator`, pointwise vanishing (`tendsto_nonuniformDiscreteCommutator_zero`),
  and dominated-convergence vanishing on differentiable / $C^1$ path ensembles
  (`tendsto_integral_nonuniformDiscreteCommutator_zero`,
  `tendsto_integral_nonuniformDiscreteCommutator_zero_of_contDiff`).

## Source correspondence

- `main.tex` (`arXiv:2504.05462v1`), Appendix A
  (`\label{app:commutators}`, lines 1387–1502):
  - Eq. (A.7) `\label{free_propagator}`: `freePropagator`, `freePropagator_pos`,
    `freePropagator_symm`, `integral_freePropagator_snd`, `integral_freePropagator_fst`.
  - Eq. (A.8) `\label{commutator_intermediate}`: `gridPath`, `discretePropagatorKernel`,
    `discretePathIntegralCommutator`.
  - Eq. (A.9) & line 1454: `hasDerivAt_freePropagator_snd`, `deriv_freePropagator_snd`,
    `hasDerivAt_freePropagator_fst`, `deriv_freePropagator_fst`.
  - Eq. (A.10), lines 1457–1458: `velocityInsertion_snd`,
    `velocityInsertion_fst_repaired`, `velocityInsertion_fst_pos`.
  - Eq. (A.11) `\label{commutator_intermediate_two}`: `velocityInsertion_productRule`.
  - Eq. (A.12) `\label{commutator_intermediate_hree}`: `integral_freePropagator_ibp`,
    `integral_discretePropagatorKernel`.
  - Eq. (A.13), line 1478: `integral_freePropagator_mul`, `integral_singleStepCommutator`.
  - Eq. (A.14), lines 1484–1488: `discretePathIntegralCommutator_eq`,
    `discretePathIntegralCommutator_eq_of_endpoints`, `discretePathIntegralCommutator_uniformGrid`,
    `tendsto_discretePathIntegralCommutator_uniform`,
    `tendsto_discretePathIntegralCommutator_nhdsGT`.
  - Eq. (A.15), line 1490: `commutator_freePropagator_pos`.
  - Eq. (A.16), lines 1495–1501: `nonuniformDiscreteCommutator`,
    `tendsto_nonuniformDiscreteCommutator_zero`,
    `tendsto_integral_nonuniformDiscreteCommutator_zero`,
    `tendsto_integral_nonuniformDiscreteCommutator_zero_of_contDiff`,
    `tendsto_integral_discreteCommutator_zero_of_contDiff`.

## Formalization Notes

- `main.tex` (`arXiv:2504.05462v1`), Appendix A, eq. (A.10) line
  1458: the compiled text writes $K(x_{j+1}, t_{j+1}; x_j, t_j) (-x_j (x_{j+1} - x_j)/\Delta t) =
  \hbar x_j \partial_{x_j} K(x_{j+1}, t_{j+1}; x_j, t_j)$. Because
  $\partial_{x_j} K(x_{j+1}, t_{j+1}; x_j, t_j) = \frac{x_{j+1} - x_j}{\hbar \Delta t}
  K(x_{j+1}, t_{j+1}; x_j, t_j)$, the right-hand side is the negative of the left-hand side
  whenever $x_j \neq 0$ and $x_{j+1} \neq x_j$ (`erratum_velocityInsertion_fst_ne`,
  `erratum_velocityInsertion_fst_counterexample`). Replacing $\hbar x_j$ by $-\hbar x_j$ on the
  right-hand side repairs the identity (`velocityInsertion_fst_repaired`) and matches eq. (A.11).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_05462

/-! ### Private Gaussian, exponential, and grid-indexing helpers -/

section Helpers

private lemma freePropagator_exponent_complete_square
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (x y z : ℝ) :
    -((y - z) ^ 2 / (2 * σ₂)) + -((x - y) ^ 2 / (2 * σ₁)) =
      -((x - z) ^ 2 / (2 * (σ₁ + σ₂))) +
        -((σ₁ + σ₂) / (2 * σ₁ * σ₂)) * (y - (σ₁ * z + σ₂ * x) / (σ₁ + σ₂)) ^ 2 := by
  have h1 : σ₁ ≠ 0 := hσ₁.ne'; have h2 : σ₂ ≠ 0 := hσ₂.ne'
  have h12 : σ₁ + σ₂ ≠ 0 := by positivity
  field_simp; ring

private lemma freePropagator_prefactor_mul {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    (1 / Real.sqrt (2 * Real.pi * σ₂)) * (1 / Real.sqrt (2 * Real.pi * σ₁)) *
        Real.sqrt (Real.pi / ((σ₁ + σ₂) / (2 * σ₁ * σ₂))) =
      1 / Real.sqrt (2 * Real.pi * (σ₁ + σ₂)) := by
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  have hpi : 0 < Real.pi := Real.pi_pos
  simp only [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * σ₂),
    Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * σ₁),
    Real.sq_sqrt (by positivity : 0 ≤ Real.pi / ((σ₁ + σ₂) / (2 * σ₁ * σ₂))),
    Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * (σ₁ + σ₂))]
  field_simp

private lemma prod_le_one_of_nonneg_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (mul_le_mul (hf1 a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)) zero_le_one).trans_eq
      (one_mul 1)

private lemma prod_exp_mul_sq_le {N : ℕ} (w : Fin N → ℝ) (m : Fin N) :
    (∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4))) * (w m) ^ 2 ≤ 4 := by
  have hsq : (w m) ^ 2 * Real.exp (-((w m) ^ 2 / 4)) ≤ 4 := by
    have h1 : (w m) ^ 2 / 4 ≤ Real.exp ((w m) ^ 2 / 4) := by
      linarith [Real.add_one_le_exp ((w m) ^ 2 / 4)]
    have h2 : ((w m) ^ 2 / 4) * Real.exp (-((w m) ^ 2 / 4)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans_eq
        (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
    linarith
  rw [← Finset.mul_prod_erase Finset.univ (fun k : Fin N ↦ Real.exp (-((w k) ^ 2 / 4)))
    (Finset.mem_univ m)]
  calc (Real.exp (-((w m) ^ 2 / 4)) *
          ∏ k ∈ Finset.univ.erase m, Real.exp (-((w k) ^ 2 / 4))) * (w m) ^ 2
      = ((w m) ^ 2 * Real.exp (-((w m) ^ 2 / 4))) *
          ∏ k ∈ Finset.univ.erase m, Real.exp (-((w k) ^ 2 / 4)) := by ring
    _ ≤ 4 * 1 := mul_le_mul hsq (prod_le_one_of_nonneg_le_one _ (fun _ _ ↦ Real.exp_nonneg _)
        fun _ _ ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) zero_le_four)))
        (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _) zero_le_four
    _ = 4 := mul_one 4

private lemma prod_exp_mul_sum_mul_le {N : ℕ} (w : Fin N → ℝ) (k₀ : Fin N) :
    (∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4))) * ((1 + ∑ r : Fin N, w r) * w k₀) ≤ 5 + 8 * N := by
  have hp0 : 0 ≤ ∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4)) :=
    Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _
  have h01 : ∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4)) ≤ 1 :=
    prod_le_one_of_nonneg_le_one Finset.univ (fun _ _ ↦ Real.exp_nonneg _)
      fun _ _ ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) zero_le_four))
  have h1 : (∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4))) * w k₀ ≤ 5 := by
    have hle : w k₀ ≤ 1 + (w k₀) ^ 2 := by nlinarith [sq_nonneg (w k₀ - 1)]
    calc (∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4))) * w k₀
        ≤ (∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4))) * (1 + (w k₀) ^ 2) := by gcongr
      _ ≤ 1 + 4 := by rw [mul_add, mul_one]; exact add_le_add h01 (prod_exp_mul_sq_le w k₀)
      _ = 5 := by norm_num
  have h2 : (∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4))) * ((∑ r : Fin N, w r) * w k₀) ≤ 8 * N := by
    rw [Finset.sum_mul, Finset.mul_sum]
    calc ∑ r : Fin N, (∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4))) * (w r * w k₀)
        ≤ ∑ r : Fin N, (∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4))) * ((w r) ^ 2 + (w k₀) ^ 2) :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
            (by nlinarith [sq_nonneg (w r - w k₀), sq_nonneg (w r + w k₀)]) hp0
      _ ≤ ∑ _r : Fin N, (8 : ℝ) := Finset.sum_le_sum fun r _ ↦ by
          rw [mul_add]; linarith [prod_exp_mul_sq_le w r, prod_exp_mul_sq_le w k₀]
      _ = 8 * N := by simp [mul_comm]
  linarith [show (∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4))) * ((1 + ∑ r : Fin N, w r) * w k₀) =
    (∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4))) * w k₀ +
      (∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4))) * ((∑ r : Fin N, w r) * w k₀) by ring]

end Helpers

/-! ### 1. Free-Particle Euclidean Propagator (eq. A.7) -/

section FreePropagator

/-- Free-particle Euclidean propagator $K(y, t + \Delta t; x, t)$ in units $m = 1$:
$(2\pi\hbar \Delta t)^{-1/2} \exp\bigl(-(x - y)^2 / (2\hbar \Delta t)\bigr)$. -/
noncomputable def freePropagator (ħ Δt x y : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * ħ * Δt)) * Real.exp (-((x - y) ^ 2 / (2 * ħ * Δt)))

/-- Definitional unfolding of `freePropagator`. -/
theorem freePropagator_def (ħ Δt x y : ℝ) :
    freePropagator ħ Δt x y =
      (1 / Real.sqrt (2 * Real.pi * ħ * Δt)) * Real.exp (-((x - y) ^ 2 / (2 * ħ * Δt))) := rfl

/-- Nonnegativity of `freePropagator`. -/
theorem freePropagator_nonneg (ħ Δt x y : ℝ) : 0 ≤ freePropagator ħ Δt x y := by
  rw [freePropagator_def]; positivity

/-- Positivity of `freePropagator` whenever `0 < ħ` and `0 < Δt`. -/
theorem freePropagator_pos {ħ Δt : ℝ} (hħ : 0 < ħ) (hΔt : 0 < Δt) (x y : ℝ) :
    0 < freePropagator ħ Δt x y := by
  rw [freePropagator_def]; have hpi : 0 < Real.pi := Real.pi_pos; positivity

/-- Spatial symmetry of the free-particle propagator. -/
theorem freePropagator_symm (ħ Δt x y : ℝ) : freePropagator ħ Δt x y = freePropagator ħ Δt y x := by
  simp only [freePropagator_def, sub_sq]; ring_nf

/-- Continuity of `freePropagator` in the final position variable. -/
theorem continuous_freePropagator_snd (ħ Δt x : ℝ) :
    Continuous (fun y ↦ freePropagator ħ Δt x y) := by simp_rw [freePropagator_def]; fun_prop

/-- Continuity of `freePropagator` in the initial position variable. -/
theorem continuous_freePropagator_fst (ħ Δt y : ℝ) :
    Continuous (fun x ↦ freePropagator ħ Δt x y) := by
  simp_rw [freePropagator_symm ħ Δt _ y]; exact continuous_freePropagator_snd ħ Δt y

/-- Measurability of `freePropagator` in the final position variable. -/
theorem measurable_freePropagator_snd (ħ Δt x : ℝ) :
    Measurable (fun y ↦ freePropagator ħ Δt x y) :=
  (continuous_freePropagator_snd ħ Δt x).measurable

/-- Measurability of `freePropagator` in the initial position variable. -/
theorem measurable_freePropagator_fst (ħ Δt y : ℝ) :
    Measurable (fun x ↦ freePropagator ħ Δt x y) :=
  (continuous_freePropagator_fst ħ Δt y).measurable

/-- Integrability of `freePropagator` in the final position variable for `0 < ħ`, `0 < Δt`. -/
theorem integrable_freePropagator_snd {ħ Δt : ℝ} (hħ : 0 < ħ) (hΔt : 0 < Δt) (x : ℝ) :
    Integrable (fun y ↦ freePropagator ħ Δt x y) := by
  have hb : 0 < (2 * ħ * Δt)⁻¹ := inv_pos.mpr (by positivity)
  refine (((integrable_exp_neg_mul_sq hb).comp_sub_right x).const_mul
    (1 / Real.sqrt (2 * Real.pi * ħ * Δt))).congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [freePropagator_def]; congr 2
  rw [sub_sq, sub_sq, neg_mul, div_eq_inv_mul, mul_comm (2 * ħ * Δt)⁻¹]; ring

/-- Unit probability normalization of `freePropagator` over the final position variable. -/
theorem integral_freePropagator_snd {ħ Δt : ℝ} (hħ : 0 < ħ) (hΔt : 0 < Δt) (x : ℝ) :
    (∫ y : ℝ, freePropagator ħ Δt x y) = 1 := by
  have hpt : (fun y : ℝ ↦ freePropagator ħ Δt x y) = fun y : ℝ ↦
      (1 / Real.sqrt (2 * Real.pi * ħ * Δt)) * Real.exp (-(2 * ħ * Δt)⁻¹ * (y - x) ^ 2) := by
    ext y; rw [freePropagator_def]; congr 2
    rw [sub_sq, sub_sq, neg_mul, div_eq_inv_mul, mul_comm (2 * ħ * Δt)⁻¹]; ring
  rw [hpt, integral_const_mul,
    integral_sub_right_eq_self (μ := volume) (fun u : ℝ ↦ Real.exp (-(2 * ħ * Δt)⁻¹ * u ^ 2)) x,
    integral_gaussian]
  have hpi : 0 < Real.pi := Real.pi_pos
  refine (sq_eq_sq₀ (by positivity) zero_le_one).mp ?_
  simp only [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * ħ * Δt),
    Real.sq_sqrt (by positivity : 0 ≤ Real.pi / (2 * ħ * Δt)⁻¹)]
  field_simp

/-- Unit probability normalization of `freePropagator` over the initial position variable. -/
theorem integral_freePropagator_fst {ħ Δt : ℝ} (hħ : 0 < ħ) (hΔt : 0 < Δt) (y : ℝ) :
    (∫ x : ℝ, freePropagator ħ Δt x y) = 1 := by
  simp_rw [freePropagator_symm ħ Δt _ y]; exact integral_freePropagator_snd hħ hΔt y

end FreePropagator

/-! ### 2. Endpoint Derivatives, Velocity Insertions, and Line-1458 Sign Erratum -/

section DerivativesAndVelocity

/-- Derivative of `freePropagator` with respect to its final position $y$. -/
theorem hasDerivAt_freePropagator_snd {ħ Δt : ℝ} (hħ : 0 < ħ) (hΔt : 0 < Δt) (x y : ℝ) :
    HasDerivAt (fun u ↦ freePropagator ħ Δt x u)
      (-((y - x) / (ħ * Δt)) * freePropagator ħ Δt x y) y := by
  have hne : 2 * ħ * Δt ≠ 0 := by positivity
  have hsub : HasDerivAt (fun u : ℝ ↦ x - u) (-1) y := by simpa using (hasDerivAt_id y).const_sub x
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-((x - u) ^ 2 / (2 * ħ * Δt))))
      (Real.exp (-((x - y) ^ 2 / (2 * ħ * Δt))) * (-(2 * (x - y) * (-1) / (2 * ħ * Δt)))) y := by
    convert (((hsub.fun_pow 2).div_const (2 * ħ * Δt)).fun_neg).exp using 1; simp
  simp_rw [freePropagator_def]
  have hfull : HasDerivAt (fun u ↦ (1 / Real.sqrt (2 * Real.pi * ħ * Δt)) *
      Real.exp (-((x - u) ^ 2 / (2 * ħ * Δt)))) ((1 / Real.sqrt (2 * Real.pi * ħ * Δt)) *
        (Real.exp (-((x - y) ^ 2 / (2 * ħ * Δt))) * (-(2 * (x - y) * (-1) / (2 * ħ * Δt))))) y := by
    convert hexp.const_mul (1 / Real.sqrt (2 * Real.pi * ħ * Δt)) using 1
  exact hfull.congr_deriv (by field_simp; ring)

/-- `deriv` form of `hasDerivAt_freePropagator_snd`. -/
theorem deriv_freePropagator_snd {ħ Δt : ℝ} (hħ : 0 < ħ) (hΔt : 0 < Δt) (x y : ℝ) :
    deriv (fun u ↦ freePropagator ħ Δt x u) y = -((y - x) / (ħ * Δt)) * freePropagator ħ Δt x y :=
  (hasDerivAt_freePropagator_snd hħ hΔt x y).deriv

/-- Derivative of `freePropagator` with respect to its initial position $x$. -/
theorem hasDerivAt_freePropagator_fst {ħ Δt : ℝ} (hħ : 0 < ħ) (hΔt : 0 < Δt) (x y : ℝ) :
    HasDerivAt (fun u ↦ freePropagator ħ Δt u y)
      (((y - x) / (ħ * Δt)) * freePropagator ħ Δt x y) x := by
  have h := hasDerivAt_freePropagator_snd hħ hΔt y x
  simp_rw [freePropagator_symm ħ Δt y _] at h
  exact h.congr_deriv (by rw [freePropagator_symm ħ Δt x y]; ring)

/-- `deriv` form of `hasDerivAt_freePropagator_fst`. -/
theorem deriv_freePropagator_fst {ħ Δt : ℝ} (hħ : 0 < ħ) (hΔt : 0 < Δt) (x y : ℝ) :
    deriv (fun u ↦ freePropagator ħ Δt u y) x = ((y - x) / (ħ * Δt)) * freePropagator ħ Δt x y :=
  (hasDerivAt_freePropagator_fst hħ hΔt x y).deriv

/-- Backward-difference velocity insertion identity. -/
theorem velocityInsertion_snd {ħ Δt₁ : ℝ} (hħ : 0 < ħ) (hΔt₁ : 0 < Δt₁) (x_prev x_curr : ℝ) :
    x_curr * ((x_curr - x_prev) / Δt₁) * freePropagator ħ Δt₁ x_prev x_curr =
      -ħ * x_curr * deriv (fun u ↦ freePropagator ħ Δt₁ x_prev u) x_curr := by
  rw [deriv_freePropagator_snd hħ hΔt₁ x_prev x_curr]; have hne : ħ * Δt₁ ≠ 0 := by positivity
  field_simp

/-- Repaired forward-difference velocity insertion identity (with negative sign on $\hbar x_j$). -/
theorem velocityInsertion_fst_repaired {ħ Δt₂ : ℝ} (hħ : 0 < ħ) (hΔt₂ : 0 < Δt₂)
    (x_curr x_next : ℝ) :
    freePropagator ħ Δt₂ x_curr x_next * (-(x_curr * ((x_next - x_curr) / Δt₂))) =
      -ħ * x_curr * deriv (fun u ↦ freePropagator ħ Δt₂ u x_next) x_curr := by
  rw [deriv_freePropagator_fst hħ hΔt₂ x_curr x_next]; have hne : ħ * Δt₂ ≠ 0 := by positivity
  field_simp

/-- Positive-sign forward-difference velocity insertion identity. -/
theorem velocityInsertion_fst_pos {ħ Δt₂ : ℝ} (hħ : 0 < ħ) (hΔt₂ : 0 < Δt₂) (x_curr x_next : ℝ) :
    freePropagator ħ Δt₂ x_curr x_next * (x_curr * ((x_next - x_curr) / Δt₂)) =
      ħ * x_curr * deriv (fun u ↦ freePropagator ħ Δt₂ u x_next) x_curr := by
  linarith [velocityInsertion_fst_repaired hħ hΔt₂ x_curr x_next]

/-- Witness that the negated forward-difference insertion disagrees with the unnegated derivative
prefactor whenever $x_{\mathrm{curr}} \neq 0$ and $x_{\mathrm{next}} \neq x_{\mathrm{curr}}$. -/
theorem erratum_velocityInsertion_fst_ne {ħ Δt₂ : ℝ} (hħ : 0 < ħ) (hΔt₂ : 0 < Δt₂)
    {x_curr x_next : ℝ} (hx : x_curr ≠ 0) (hne : x_next ≠ x_curr) :
    freePropagator ħ Δt₂ x_curr x_next * (-(x_curr * ((x_next - x_curr) / Δt₂))) ≠
      ħ * x_curr * deriv (fun u ↦ freePropagator ħ Δt₂ u x_next) x_curr := by
  rw [deriv_freePropagator_fst hħ hΔt₂ x_curr x_next]; intro heq
  have hne_hd : ħ * Δt₂ ≠ 0 := by positivity
  have h2 : ħ * x_curr * ((x_next - x_curr) / (ħ * Δt₂) * freePropagator ħ Δt₂ x_curr x_next) =
      freePropagator ħ Δt₂ x_curr x_next * (x_curr * ((x_next - x_curr) / Δt₂)) := by field_simp
  rw [h2] at heq
  exact mul_ne_zero (freePropagator_pos hħ hΔt₂ x_curr x_next).ne'
    (mul_ne_zero hx (div_ne_zero (sub_ne_zero.mpr hne) hΔt₂.ne')) (by linarith)

/-- Concrete numerical counterexample to the literal forward-difference sign in the preprint. -/
theorem erratum_velocityInsertion_fst_counterexample :
    freePropagator 1 1 1 0 * (-(1 * ((0 - 1) / 1))) ≠
      1 * 1 * deriv (fun u ↦ freePropagator 1 1 u 0) 1 :=
  erratum_velocityInsertion_fst_ne zero_lt_one zero_lt_one one_ne_zero (by norm_num)

/-- Product-rule derivative of the two consecutive propagators. -/
theorem hasDerivAt_freePropagator_prod {ħ Δt₁ Δt₂ : ℝ} (hħ : 0 < ħ) (hΔt₁ : 0 < Δt₁)
    (hΔt₂ : 0 < Δt₂) (x_prev x_curr x_next : ℝ) :
    HasDerivAt (fun u ↦ freePropagator ħ Δt₂ u x_next * freePropagator ħ Δt₁ x_prev u)
      ((((x_next - x_curr) / (ħ * Δt₂)) - ((x_curr - x_prev) / (ħ * Δt₁))) *
        (freePropagator ħ Δt₂ x_curr x_next * freePropagator ħ Δt₁ x_prev x_curr)) x_curr :=
  ((hasDerivAt_freePropagator_fst hħ hΔt₂ x_curr x_next).mul
    (hasDerivAt_freePropagator_snd hħ hΔt₁ x_prev x_curr)).congr_deriv (by ring)

/-- `deriv` form of `hasDerivAt_freePropagator_prod`. -/
theorem deriv_freePropagator_prod {ħ Δt₁ Δt₂ : ℝ} (hħ : 0 < ħ) (hΔt₁ : 0 < Δt₁)
    (hΔt₂ : 0 < Δt₂) (x_prev x_curr x_next : ℝ) :
    deriv (fun u ↦ freePropagator ħ Δt₂ u x_next * freePropagator ħ Δt₁ x_prev u) x_curr =
      (((x_next - x_curr) / (ħ * Δt₂)) - ((x_curr - x_prev) / (ħ * Δt₁))) *
        (freePropagator ħ Δt₂ x_curr x_next * freePropagator ħ Δt₁ x_prev x_curr) :=
  (hasDerivAt_freePropagator_prod hħ hΔt₁ hΔt₂ x_prev x_curr x_next).deriv

/-- Product-rule combination of the discrete commutator velocity insertion. -/
theorem velocityInsertion_productRule {ħ Δt₁ Δt₂ : ℝ} (hħ : 0 < ħ) (hΔt₁ : 0 < Δt₁)
    (hΔt₂ : 0 < Δt₂) (x_prev x_curr x_next : ℝ) :
    (x_curr * ((x_curr - x_prev) / Δt₁) - x_curr * ((x_next - x_curr) / Δt₂)) *
        (freePropagator ħ Δt₂ x_curr x_next * freePropagator ħ Δt₁ x_prev x_curr) =
      -ħ * x_curr *
        deriv (fun u ↦ freePropagator ħ Δt₂ u x_next * freePropagator ħ Δt₁ x_prev u) x_curr := by
  rw [deriv_freePropagator_prod hħ hΔt₁ hΔt₂ x_prev x_curr x_next]
  have h1 : ħ * Δt₁ ≠ 0 := by positivity
  have h2 : ħ * Δt₂ ≠ 0 := by positivity
  field_simp; ring

end DerivativesAndVelocity

/-! ### 3. Gaussian Integration by Parts and Chapman–Kolmogorov Composition (eqs. A.12–A.13) -/

section ChapmanKolmogorovAndIBP

private lemma freePropagator_mul_eq_gaussian {ħ Δt₁ Δt₂ : ℝ} (hħ : 0 < ħ) (hΔt₁ : 0 < Δt₁)
    (hΔt₂ : 0 < Δt₂) (x y z : ℝ) :
    freePropagator ħ Δt₂ y z * freePropagator ħ Δt₁ x y =
      ((1 / Real.sqrt (2 * Real.pi * (ħ * Δt₂))) * (1 / Real.sqrt (2 * Real.pi * (ħ * Δt₁))) *
          Real.exp (-((x - z) ^ 2 / (2 * (ħ * Δt₁ + ħ * Δt₂))))) *
        Real.exp (-((ħ * Δt₁ + ħ * Δt₂) / (2 * (ħ * Δt₁) * (ħ * Δt₂))) *
          (y - (ħ * Δt₁ * z + ħ * Δt₂ * x) / (ħ * Δt₁ + ħ * Δt₂)) ^ 2) := by
  rw [freePropagator_def, freePropagator_def]
  have hexp := freePropagator_exponent_complete_square (mul_pos hħ hΔt₁) (mul_pos hħ hΔt₂) x y z
  have hmul_exp :
      Real.exp (-((y - z) ^ 2 / (2 * ħ * Δt₂))) * Real.exp (-((x - y) ^ 2 / (2 * ħ * Δt₁))) =
        Real.exp (-((x - z) ^ 2 / (2 * (ħ * Δt₁ + ħ * Δt₂)))) *
          Real.exp (-((ħ * Δt₁ + ħ * Δt₂) / (2 * (ħ * Δt₁) * (ħ * Δt₂))) *
            (y - (ħ * Δt₁ * z + ħ * Δt₂ * x) / (ħ * Δt₁ + ħ * Δt₂)) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; simpa only [mul_assoc] using hexp
  calc ((1 / Real.sqrt (2 * Real.pi * ħ * Δt₂)) * Real.exp (-((y - z) ^ 2 / (2 * ħ * Δt₂)))) *
        ((1 / Real.sqrt (2 * Real.pi * ħ * Δt₁)) * Real.exp (-((x - y) ^ 2 / (2 * ħ * Δt₁))))
      = (1 / Real.sqrt (2 * Real.pi * (ħ * Δt₂))) * (1 / Real.sqrt (2 * Real.pi * (ħ * Δt₁))) *
          (Real.exp (-((y - z) ^ 2 / (2 * ħ * Δt₂))) *
            Real.exp (-((x - y) ^ 2 / (2 * ħ * Δt₁)))) := by ring_nf
    _ = _ := by rw [hmul_exp]; ring

/-- Integrability of the two-propagator product. -/
theorem integrable_freePropagator_mul {ħ Δt₁ Δt₂ : ℝ} (hħ : 0 < ħ) (hΔt₁ : 0 < Δt₁)
    (hΔt₂ : 0 < Δt₂) (x z : ℝ) :
    Integrable (fun y ↦ freePropagator ħ Δt₂ y z * freePropagator ħ Δt₁ x y) := by
  have ha : 0 < (ħ * Δt₁ + ħ * Δt₂) / (2 * (ħ * Δt₁) * (ħ * Δt₂)) := by positivity
  set m := (ħ * Δt₁ * z + ħ * Δt₂ * x) / (ħ * Δt₁ + ħ * Δt₂)
  set C := (1 / Real.sqrt (2 * Real.pi * (ħ * Δt₂))) * (1 / Real.sqrt (2 * Real.pi * (ħ * Δt₁))) *
    Real.exp (-((x - z) ^ 2 / (2 * (ħ * Δt₁ + ħ * Δt₂))))
  exact (((integrable_exp_neg_mul_sq ha).comp_sub_right m).const_mul C).congr
    (Filter.Eventually.of_forall fun y ↦ (freePropagator_mul_eq_gaussian hħ hΔt₁ hΔt₂ x y z).symm)

/-- Integrability of the position-weighted two-propagator product. -/
theorem integrable_mul_freePropagator_mul {ħ Δt₁ Δt₂ : ℝ} (hħ : 0 < ħ) (hΔt₁ : 0 < Δt₁)
    (hΔt₂ : 0 < Δt₂) (x z : ℝ) :
    Integrable (fun u ↦ u * (freePropagator ħ Δt₂ u z * freePropagator ħ Δt₁ x u)) := by
  have ha : 0 < (ħ * Δt₁ + ħ * Δt₂) / (2 * (ħ * Δt₁) * (ħ * Δt₂)) := by positivity
  set m := (ħ * Δt₁ * z + ħ * Δt₂ * x) / (ħ * Δt₁ + ħ * Δt₂)
  set C := (1 / Real.sqrt (2 * Real.pi * (ħ * Δt₂))) * (1 / Real.sqrt (2 * Real.pi * (ħ * Δt₁))) *
    Real.exp (-((x - z) ^ 2 / (2 * (ħ * Δt₁ + ħ * Δt₂))))
  refine (((integrable_mul_exp_neg_mul_sq ha).comp_sub_right m).const_mul C |>.add
    (((integrable_exp_neg_mul_sq ha).comp_sub_right m).const_mul (C * m))).congr
    (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only [Pi.add_apply]; rw [freePropagator_mul_eq_gaussian hħ hΔt₁ hΔt₂ x u z]
  dsimp only [m, C]; ring

/-- Integrability of the position-weighted derivative of the two-propagator product. -/
theorem integrable_mul_deriv_freePropagator_mul {ħ Δt₁ Δt₂ : ℝ} (hħ : 0 < ħ) (hΔt₁ : 0 < Δt₁)
    (hΔt₂ : 0 < Δt₂) (x z : ℝ) :
    Integrable (fun u ↦ -ħ * u *
      deriv (fun v ↦ freePropagator ħ Δt₂ v z * freePropagator ħ Δt₁ x v) u) := by
  have ha : 0 < (ħ * Δt₁ + ħ * Δt₂) / (2 * (ħ * Δt₁) * (ħ * Δt₂)) := by positivity
  set a := (ħ * Δt₁ + ħ * Δt₂) / (2 * (ħ * Δt₁) * (ħ * Δt₂))
  set m := (ħ * Δt₁ * z + ħ * Δt₂ * x) / (ħ * Δt₁ + ħ * Δt₂)
  set C := (1 / Real.sqrt (2 * Real.pi * (ħ * Δt₂))) * (1 / Real.sqrt (2 * Real.pi * (ħ * Δt₁))) *
    Real.exp (-((x - z) ^ 2 / (2 * (ħ * Δt₁ + ħ * Δt₂))))
  have h0 : Integrable (fun y : ℝ ↦ y ^ 2 * Real.exp (-a * y ^ 2)) :=
    (integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 2)).congr
      (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [Real.rpow_two])
  refine ((h0.comp_sub_right m).const_mul (2 * ħ * a * C) |>.add
    (((integrable_mul_exp_neg_mul_sq ha).comp_sub_right m).const_mul
      (2 * ħ * a * C * m))).congr (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [deriv_freePropagator_prod hħ hΔt₁ hΔt₂ x u z,
    freePropagator_mul_eq_gaussian hħ hΔt₁ hΔt₂ x u z]
  have hne1 : ħ * Δt₁ ≠ 0 := by positivity
  have hne2 : ħ * Δt₂ ≠ 0 := by positivity
  have hne12 : ħ * Δt₁ + ħ * Δt₂ ≠ 0 := by positivity
  have hlin : -ħ * u * (((z - u) / (ħ * Δt₂)) - ((u - x) / (ħ * Δt₁))) =
      2 * ħ * a * u * (u - m) := by dsimp only [a, m]; field_simp; ring
  calc (2 * ħ * a * C) * ((u - m) ^ 2 * Real.exp (-a * (u - m) ^ 2)) +
        (2 * ħ * a * C * m) * ((u - m) * Real.exp (-a * (u - m) ^ 2))
      = (2 * ħ * a * u * (u - m)) * (C * Real.exp (-a * (u - m) ^ 2)) := by ring
    _ = _ := by rw [← hlin]; dsimp only [a, m, C]; ring

/-- Gaussian integration by parts for the two-propagator product. -/
theorem integral_freePropagator_ibp {ħ Δt₁ Δt₂ : ℝ} (hħ : 0 < ħ) (hΔt₁ : 0 < Δt₁)
    (hΔt₂ : 0 < Δt₂) (x z : ℝ) :
    (∫ u : ℝ, -ħ * u *
      deriv (fun v ↦ freePropagator ħ Δt₂ v z * freePropagator ħ Δt₁ x v) u) =
      ħ * ∫ u : ℝ, freePropagator ħ Δt₂ u z * freePropagator ħ Δt₁ x u := by
  let f : ℝ → ℝ := fun u ↦ -ħ * u
  let g : ℝ → ℝ := fun u ↦ freePropagator ħ Δt₂ u z * freePropagator ħ Δt₁ x u
  have hf : ∀ u ∈ tsupport g, HasDerivAt f (-ħ) u :=
    fun u _ ↦ by simpa [f] using (hasDerivAt_id u).const_mul (-ħ)
  have hg : ∀ u ∈ tsupport f, HasDerivAt g (deriv g u) u := fun u _ ↦ by
    rw [deriv_freePropagator_prod hħ hΔt₁ hΔt₂ x u z]
    exact hasDerivAt_freePropagator_prod hħ hΔt₁ hΔt₂ x u z
  have hfg' : Integrable (f * deriv g) := by
    change Integrable (fun u ↦ f u * deriv g u)
    exact integrable_mul_deriv_freePropagator_mul hħ hΔt₁ hΔt₂ x z
  have hf'g : Integrable ((fun _ ↦ -ħ) * g) := by
    change Integrable (fun u ↦ (-ħ) * g u)
    exact (integrable_freePropagator_mul hħ hΔt₁ hΔt₂ x z).const_mul (-ħ)
  have hfg : Integrable (f * g) := by
    change Integrable (fun u ↦ (-ħ * u) * g u)
    exact ((integrable_mul_freePropagator_mul hħ hΔt₁ hΔt₂ x z).const_mul (-ħ)).congr
      (Filter.Eventually.of_forall fun u ↦ by dsimp only; ring)
  have h_rhs : -(∫ u : ℝ, (-ħ) * g u) = ħ * ∫ u : ℝ, g u := by
    rw [integral_const_mul, neg_mul_eq_neg_mul, neg_neg]
  simpa only [Pi.mul_apply, f, g, h_rhs] using
    integral_mul_deriv_eq_deriv_mul_of_integrable hf hg hfg' hf'g hfg

/-- Chapman–Kolmogorov propagator convolution identity. -/
theorem integral_freePropagator_mul {ħ Δt₁ Δt₂ : ℝ} (hħ : 0 < ħ) (hΔt₁ : 0 < Δt₁)
    (hΔt₂ : 0 < Δt₂) (x z : ℝ) :
    (∫ y : ℝ, freePropagator ħ Δt₂ y z * freePropagator ħ Δt₁ x y) =
      freePropagator ħ (Δt₁ + Δt₂) x z := by
  rw [funext fun y ↦ freePropagator_mul_eq_gaussian hħ hΔt₁ hΔt₂ x y z, integral_const_mul,
    integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ ↦ Real.exp (-((ħ * Δt₁ + ħ * Δt₂) / (2 * (ħ * Δt₁) * (ħ * Δt₂))) * u ^ 2)) _,
    integral_gaussian]
  have hpre := freePropagator_prefactor_mul (mul_pos hħ hΔt₁) (mul_pos hħ hΔt₂)
  calc ((1 / Real.sqrt (2 * Real.pi * (ħ * Δt₂))) * (1 / Real.sqrt (2 * Real.pi * (ħ * Δt₁))) *
          Real.exp (-((x - z) ^ 2 / (2 * (ħ * Δt₁ + ħ * Δt₂))))) *
          Real.sqrt (Real.pi / ((ħ * Δt₁ + ħ * Δt₂) / (2 * (ħ * Δt₁) * (ħ * Δt₂))))
      = ((1 / Real.sqrt (2 * Real.pi * (ħ * Δt₂))) * (1 / Real.sqrt (2 * Real.pi * (ħ * Δt₁))) *
            Real.sqrt (Real.pi / ((ħ * Δt₁ + ħ * Δt₂) / (2 * (ħ * Δt₁) * (ħ * Δt₂))))) *
          Real.exp (-((x - z) ^ 2 / (2 * (ħ * Δt₁ + ħ * Δt₂)))) := by ring
    _ = freePropagator ħ (Δt₁ + Δt₂) x z := by rw [hpre, freePropagator_def]; ring_nf

/-- Single-step path-integral commutator evaluation. -/
theorem integral_singleStepCommutator {ħ Δt₁ Δt₂ : ℝ} (hħ : 0 < ħ) (hΔt₁ : 0 < Δt₁)
    (hΔt₂ : 0 < Δt₂) (x z : ℝ) :
    (∫ y : ℝ, (y * ((y - x) / Δt₁) - y * ((z - y) / Δt₂)) *
        (freePropagator ħ Δt₂ y z * freePropagator ħ Δt₁ x y)) =
      ħ * freePropagator ħ (Δt₁ + Δt₂) x z := by
  rw [funext fun y ↦ velocityInsertion_productRule hħ hΔt₁ hΔt₂ x y z,
    integral_freePropagator_ibp hħ hΔt₁ hΔt₂ x z, integral_freePropagator_mul hħ hΔt₁ hΔt₂ x z]

end ChapmanKolmogorovAndIBP

/-! ### 4. Full N-Step Discrete Path-Integral Commutator Collapse (eqs. A.8, A.11–A.15) -/

section DiscretePathIntegral

/-- Full $(N + 1)$-point discrete trajectory determined by boundary positions $x_a, x_b$ and
interior coordinates $y \in \mathbb{R}^{N-1}$. -/
def gridPath {N : ℕ} (x_a x_b : ℝ) (y : Fin (N - 1) → ℝ) (k : Fin (N + 1)) : ℝ :=
  if _h0 : k.1 = 0 then x_a
  else if _hk : k.1 = N then x_b
  else y ⟨k.1 - 1, by have := k.isLt; omega⟩

/-- Definitional unfolding of `gridPath`. -/
theorem gridPath_def {N : ℕ} (x_a x_b : ℝ) (y : Fin (N - 1) → ℝ) (k : Fin (N + 1)) :
    gridPath x_a x_b y k =
      if _h0 : k.1 = 0 then x_a
      else if _hk : k.1 = N then x_b
      else y ⟨k.1 - 1, by have := k.isLt; omega⟩ := rfl

/-- Initial boundary value of `gridPath`. -/
@[simp, grind =] theorem gridPath_zero {N : ℕ} (x_a x_b : ℝ) (y : Fin (N - 1) → ℝ) :
    gridPath x_a x_b y 0 = x_a := by simp only [gridPath_def, Fin.val_zero, ↓reduceDIte]

/-- Final boundary value of `gridPath` (for $N \ge 1$). -/
@[simp, grind =] theorem gridPath_last {N : ℕ} (hN : 1 ≤ N) (x_a x_b : ℝ) (y : Fin (N - 1) → ℝ) :
    gridPath x_a x_b y (Fin.last N) = x_b := by
  rw [gridPath_def]; split
  · rename_i h0; simp [Fin.val_last] at h0; omega
  · split
    · rfl
    · rename_i hk; simp [Fin.val_last] at hk

/-- Interior coordinate evaluation of `gridPath`. -/
@[simp, grind =] theorem gridPath_interior {N : ℕ} (x_a x_b : ℝ) (y : Fin (N - 1) → ℝ)
    (j : Fin (N - 1)) : gridPath x_a x_b y ⟨j.1 + 1, by have := j.isLt; omega⟩ = y j := by
  rw [gridPath_def]; split
  · rename_i h0; simp at h0
  · split
    · rename_i hk; simp at hk; have := j.isLt; omega
    · rfl

/-- Continuity of each coordinate evaluation of `gridPath`. -/
theorem continuous_gridPath_eval {N : ℕ} (x_a x_b : ℝ) (k : Fin (N + 1)) :
    Continuous (fun y : Fin (N - 1) → ℝ ↦ gridPath x_a x_b y k) := by
  simp only [gridPath_def]; split_ifs <;> [exact continuous_const;
    exact continuous_const; exact continuous_apply _]

/-- Measurability of each coordinate evaluation of `gridPath`. -/
theorem measurable_gridPath_eval {N : ℕ} (x_a x_b : ℝ) (k : Fin (N + 1)) :
    Measurable (fun y : Fin (N - 1) → ℝ ↦ gridPath x_a x_b y k) :=
  (continuous_gridPath_eval x_a x_b k).measurable

private lemma gridPath_insertNth_succAbove {m : ℕ} (x_a x_b : ℝ) (j : Fin (m + 1))
    (u : ℝ) (y' : Fin m → ℝ) (r : Fin (m + 2)) :
    gridPath (N := m + 2) x_a x_b (Fin.insertNth (α := fun _ ↦ ℝ) j u y')
        ((⟨j.1 + 1, by have := j.isLt; omega⟩ : Fin (m + 3)).succAbove r) =
      gridPath (N := m + 1) x_a x_b y' r := by
  let p : Fin (m + 3) := ⟨j.1 + 1, by have := j.isLt; omega⟩
  change gridPath (N := m + 2) x_a x_b (Fin.insertNth (α := fun _ ↦ ℝ) j u y') (p.succAbove r) =
    gridPath (N := m + 1) x_a x_b y' r
  by_cases hr0 : r.1 = 0
  · obtain rfl : r = 0 := Fin.ext hr0
    rw [Fin.succAbove_of_castSucc_lt p 0 (Fin.lt_def.mpr (by dsimp [p]; omega)),
      Fin.castSucc_zero, gridPath_zero, gridPath_zero]
  · by_cases hrlast : r.1 = m + 1
    · obtain rfl : r = Fin.last (m + 1) := Fin.ext hrlast
      rw [Fin.succAbove_of_le_castSucc p _ (Fin.le_def.mpr (by dsimp [p]; have := j.isLt; omega)),
        Fin.succ_last, gridPath_last (by omega), gridPath_last (by omega)]
    · let s : Fin m := ⟨r.1 - 1, by have := r.isLt; omega⟩
      rw [show gridPath (N := m + 1) x_a x_b y' r = y' s by
        rw [show r = ⟨s.1 + 1, by omega⟩ from Fin.ext (by simp [s]; omega)]
        exact gridPath_interior ..]
      by_cases hrp : r.castSucc < p
      · have hsj : s.castSucc < j :=
          Fin.lt_def.mpr (by have := Fin.lt_def.mp hrp; dsimp [p, s] at this ⊢; omega)
        rw [Fin.succAbove_of_castSucc_lt p r hrp,
          show r.castSucc = ⟨(j.succAbove s).1 + 1, by have := (j.succAbove s).isLt; omega⟩ from
            Fin.ext (by simp [Fin.succAbove_of_castSucc_lt _ _ hsj, s]; omega),
          gridPath_interior (N := m + 2), Fin.insertNth_apply_succAbove]
      · have hle : p ≤ r.castSucc := not_lt.mp hrp
        have hsj : j ≤ s.castSucc :=
          Fin.le_def.mpr (by have := Fin.le_def.mp hle; dsimp [p, s] at this ⊢; omega)
        rw [Fin.succAbove_of_le_castSucc p r hle,
          show r.succ = ⟨(j.succAbove s).1 + 1, by have := (j.succAbove s).isLt; omega⟩ from
            Fin.ext (by simp [Fin.succAbove_of_le_castSucc _ _ hsj, s]; omega),
          gridPath_interior (N := m + 2), Fin.insertNth_apply_succAbove]

/-- $N$-step discrete path-integral propagator kernel. -/
noncomputable def discretePropagatorKernel {N : ℕ} (ħ : ℝ) (t : Fin (N + 1) → ℝ)
    (x_a x_b : ℝ) (y : Fin (N - 1) → ℝ) : ℝ :=
  ∏ k : Fin N, freePropagator ħ (t k.succ - t k.castSucc)
    (gridPath x_a x_b y k.castSucc) (gridPath x_a x_b y k.succ)

/-- Definitional unfolding of `discretePropagatorKernel`. -/
theorem discretePropagatorKernel_def {N : ℕ} (ħ : ℝ) (t : Fin (N + 1) → ℝ)
    (x_a x_b : ℝ) (y : Fin (N - 1) → ℝ) :
    discretePropagatorKernel ħ t x_a x_b y =
      ∏ k : Fin N, freePropagator ħ (t k.succ - t k.castSucc)
        (gridPath x_a x_b y k.castSucc) (gridPath x_a x_b y k.succ) := rfl

/-- Nonnegativity of `discretePropagatorKernel`. -/
theorem discretePropagatorKernel_nonneg {N : ℕ} (ħ : ℝ) (t : Fin (N + 1) → ℝ)
    (x_a x_b : ℝ) (y : Fin (N - 1) → ℝ) : 0 ≤ discretePropagatorKernel ħ t x_a x_b y := by
  rw [discretePropagatorKernel_def]
  exact Finset.prod_nonneg fun k _ ↦ freePropagator_nonneg _ _ _ _

/-- Continuity of `discretePropagatorKernel` in the interior path coordinates. -/
theorem continuous_discretePropagatorKernel {N : ℕ} (ħ : ℝ) (t : Fin (N + 1) → ℝ)
    (x_a x_b : ℝ) : Continuous (discretePropagatorKernel ħ t x_a x_b) := by
  change Continuous (fun y ↦ discretePropagatorKernel ħ t x_a x_b y)
  simp_rw [discretePropagatorKernel_def]
  refine continuous_finsetProd Finset.univ fun k _ ↦ ?_
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      freePropagator ħ (t k.succ - t k.castSucc) p.1 p.2) := by
    simp_rw [freePropagator_def]; fun_prop
  exact hcont.comp ((continuous_gridPath_eval x_a x_b k.castSucc).prodMk
    (continuous_gridPath_eval x_a x_b k.succ))

/-- Measurability of `discretePropagatorKernel` in the interior path coordinates. -/
theorem measurable_discretePropagatorKernel {N : ℕ} (ħ : ℝ) (t : Fin (N + 1) → ℝ)
    (x_a x_b : ℝ) : Measurable (discretePropagatorKernel ħ t x_a x_b) :=
  (continuous_discretePropagatorKernel ħ t x_a x_b).measurable

private lemma discretePropagatorKernel_insertNth_split {m : ℕ} (ħ : ℝ) (t : Fin (m + 3) → ℝ)
    (x_a x_b : ℝ) (j : Fin (m + 1)) (u : ℝ) (y' : Fin m → ℝ) :
    discretePropagatorKernel ħ t x_a x_b (Fin.insertNth (α := fun _ ↦ ℝ) j u y') =
      (∏ r ∈ Finset.univ.erase (⟨j.1, j.isLt⟩ : Fin (m + 1)),
          freePropagator ħ
            ((t ∘ (⟨j.1 + 1, by have := j.isLt; omega⟩ : Fin (m + 3)).succAbove) r.succ -
              (t ∘ (⟨j.1 + 1, by have := j.isLt; omega⟩ : Fin (m + 3)).succAbove) r.castSucc)
            (gridPath (N := m + 1) x_a x_b y' r.castSucc)
            (gridPath (N := m + 1) x_a x_b y' r.succ)) *
        (freePropagator ħ (t ⟨j.1 + 2, by have := j.isLt; omega⟩ -
            t ⟨j.1 + 1, by have := j.isLt; omega⟩) u
            (gridPath (N := m + 1) x_a x_b y' ⟨j.1 + 1, by have := j.isLt; omega⟩) *
          freePropagator ħ (t ⟨j.1 + 1, by have := j.isLt; omega⟩ -
            t ⟨j.1, by have := j.isLt; omega⟩)
            (gridPath (N := m + 1) x_a x_b y' ⟨j.1, by have := j.isLt; omega⟩) u) := by
  let p : Fin (m + 3) := ⟨j.1 + 1, by have := j.isLt; omega⟩
  let x := gridPath (N := m + 2) x_a x_b (Fin.insertNth (α := fun _ ↦ ℝ) j u y')
  let x' := gridPath (N := m + 1) x_a x_b y'
  let f : Fin (m + 2) → ℝ :=
    fun k ↦ freePropagator ħ (t k.succ - t k.castSucc) (x k.castSucc) (x k.succ)
  let g : Fin (m + 1) → ℝ := fun r ↦
    freePropagator ħ (t (p.succAbove r.succ) - t (p.succAbove r.castSucc))
      (x' r.castSucc) (x' r.succ)
  have hsub (q : Fin (m + 2)) : x (p.succAbove q) = x' q :=
    gridPath_insertNth_succAbove x_a x_b j u y' q
  let k₁ : Fin (m + 2) := ⟨j.1, by have := j.isLt; omega⟩
  let k₂ : Fin (m + 2) := ⟨j.1 + 1, by have := j.isLt; omega⟩
  have hk1_at : k₁.succAbove ⟨j.1, j.isLt⟩ = k₂ :=
    Fin.ext (by rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [k₁]))]; simp [k₂])
  rw [discretePropagatorKernel_def]
  have hprod_split :
      (∏ k : Fin (m + 2), f k) = (∏ k ∈ (Finset.univ.erase k₁).erase k₂, f k) * (f k₂ * f k₁) := by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ k₁),
      ← Finset.mul_prod_erase (Finset.univ.erase k₁) f
        (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff, k₁, k₂], Finset.mem_univ k₂⟩)]; ring
  have hbij : (∏ k ∈ (Finset.univ.erase k₁).erase k₂, f k) =
      ∏ r ∈ Finset.univ.erase (⟨j.1, j.isLt⟩ : Fin (m + 1)), g r := by
    refine (Finset.prod_bij (fun r _ ↦ k₁.succAbove r) ?_
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) ?_ ?_).symm
    · exact fun r hr ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hr).1
        (Fin.succAbove_right_injective (h.trans hk1_at.symm)),
        Finset.mem_erase.mpr ⟨Fin.succAbove_ne k₁ r, Finset.mem_univ _⟩⟩
    · intro k hk
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      exact ⟨r, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (h ▸ hk1_at),
        Finset.mem_univ _⟩, rfl⟩
    · intro r hr
      have hr_val : r.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
      dsimp only [f, g]
      by_cases hlt : r.1 < j.1
      · have h1 : k₁.succAbove r = r.castSucc :=
          Fin.succAbove_of_castSucc_lt k₁ r (Fin.lt_def.mpr (by dsimp [k₁]; simp; omega))
        have h2 : p.succAbove r.castSucc = r.castSucc.castSucc :=
          Fin.succAbove_of_castSucc_lt p r.castSucc (Fin.lt_def.mpr (by dsimp [p]; simp; omega))
        have h3 : p.succAbove r.succ = r.succ.castSucc :=
          Fin.succAbove_of_castSucc_lt p r.succ (Fin.lt_def.mpr (by dsimp [p]; simp; omega))
        rw [← hsub r.castSucc, ← hsub r.succ, h1, h2, h3,
          show r.castSucc.succ = r.succ.castSucc from Fin.ext (by simp)]
      · have hgt : j.1 < r.1 := by omega
        have h1 : k₁.succAbove r = r.succ :=
          Fin.succAbove_of_le_castSucc k₁ r (Fin.le_def.mpr (by dsimp [k₁]; simp; omega))
        have h2 : p.succAbove r.castSucc = r.castSucc.succ :=
          Fin.succAbove_of_le_castSucc p r.castSucc (Fin.le_def.mpr (by dsimp [p]; simp; omega))
        have h3 : p.succAbove r.succ = r.succ.succ :=
          Fin.succAbove_of_le_castSucc p r.succ (Fin.le_def.mpr (by dsimp [p]; simp; omega))
        rw [← hsub r.castSucc, ← hsub r.succ, h1, h2, h3,
          show r.succ.castSucc = r.castSucc.succ from Fin.ext (by simp)]
  have hu1 : x ⟨j.1 + 1, by have := j.isLt; omega⟩ = u := by
    dsimp only [x]; rw [gridPath_interior (N := m + 2), Fin.insertNth_apply_same]
  have hk1_eq : f k₁ = freePropagator ħ (t ⟨j.1 + 1, by have := j.isLt; omega⟩ -
      t ⟨j.1, by have := j.isLt; omega⟩) (x' ⟨j.1, by have := j.isLt; omega⟩) u := by
    have h0 : p.succAbove ⟨j.1, by have := j.isLt; omega⟩ = k₁.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [p]; omega))
    have h1 : x k₁.succ = u := by
      simpa only [show k₁.succ = ⟨j.1 + 1, by have := j.isLt; omega⟩ from Fin.ext rfl] using hu1
    dsimp only [f]; rw [h1, ← h0, hsub, h0]; rfl
  have hk2_eq : f k₂ = freePropagator ħ (t ⟨j.1 + 2, by have := j.isLt; omega⟩ -
      t ⟨j.1 + 1, by have := j.isLt; omega⟩) u (x' ⟨j.1 + 1, by have := j.isLt; omega⟩) := by
    have h2 : p.succAbove ⟨j.1 + 1, by have := j.isLt; omega⟩ = k₂.succ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp [p]; omega))
    have h1 : x k₂.castSucc = u := by
      simpa only [show k₂.castSucc = ⟨j.1 + 1, by have := j.isLt; omega⟩ from Fin.ext rfl] using hu1
    dsimp only [f]; rw [h1, ← h2, hsub, h2]; rfl
  change (∏ k : Fin (m + 2), f k) = _ at hprod_split
  rw [hprod_split, hbij, hk1_eq, hk2_eq]; rfl

private lemma lintegral_discretePropagatorKernel_eq :
    ∀ (m : ℕ) {ħ : ℝ}, 0 < ħ → ∀ {t : Fin (m + 2) → ℝ}, StrictMono t → ∀ (x_a x_b : ℝ),
      (∫⁻ y : Fin m → ℝ, ENNReal.ofReal (discretePropagatorKernel ħ t x_a x_b y)) =
        ENNReal.ofReal (freePropagator ħ (t (Fin.last (m + 1)) - t 0) x_a x_b)
  | 0, ħ, _hħ, t, _ht, x_a, x_b => by
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_of_empty (fun _ ↦ volume),
      lintegral_dirac]
    congr 1; rw [discretePropagatorKernel_def, Fin.prod_univ_one]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, gridPath_zero]
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, gridPath_last (le_refl 1)]
  | m + 1, ħ, hħ, t, ht, x_a, x_b => by
    let e := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (0 : Fin (m + 1))).symm
    rw [← e.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hmeas : Measurable (fun q : ℝ × (Fin m → ℝ) ↦ ENNReal.ofReal
        (discretePropagatorKernel ħ t x_a x_b
          (Fin.insertNth (α := fun _ ↦ ℝ) (0 : Fin (m + 1)) q.1 q.2))) :=
      ENNReal.measurable_ofReal.comp ((measurable_discretePropagatorKernel ħ t x_a x_b).comp
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm.measurable)
    change (∫⁻ q : ℝ × (Fin m → ℝ), ENNReal.ofReal (discretePropagatorKernel ħ t x_a x_b
        (Fin.insertNth (α := fun _ ↦ ℝ) (0 : Fin (m + 1)) q.1 q.2))) = _
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hmeas.aemeasurable]
    let p : Fin (m + 3) := ⟨1, by omega⟩; let t' : Fin (m + 2) → ℝ := t ∘ p.succAbove
    have ht' : StrictMono t' := ht.comp (Fin.strictMono_succAbove p)
    let i₀ : Fin (m + 3) := ⟨0, by omega⟩; let i₁ : Fin (m + 3) := ⟨1, by omega⟩
    let i₂ : Fin (m + 3) := ⟨2, by omega⟩; let j₁ : Fin (m + 2) := ⟨1, by omega⟩
    have hinner (y' : Fin m → ℝ) :
        (∫⁻ u : ℝ, ENNReal.ofReal (discretePropagatorKernel ħ t x_a x_b
          (Fin.insertNth (α := fun _ ↦ ℝ) (0 : Fin (m + 1)) u y'))) =
        ENNReal.ofReal (discretePropagatorKernel ħ t' x_a x_b y') := by
      let rest := ∏ r ∈ Finset.univ.erase (0 : Fin (m + 1)),
        freePropagator ħ (t' r.succ - t' r.castSucc)
          (gridPath (N := m + 1) x_a x_b y' r.castSucc) (gridPath (N := m + 1) x_a x_b y' r.succ)
      have hrest0 : 0 ≤ rest := Finset.prod_nonneg fun r _ ↦ freePropagator_nonneg _ _ _ _
      have hsplit (u : ℝ) : discretePropagatorKernel ħ t x_a x_b
              (Fin.insertNth (α := fun _ ↦ ℝ) (0 : Fin (m + 1)) u y') =
            rest * (freePropagator ħ (t i₂ - t i₁) u (gridPath (N := m + 1) x_a x_b y' j₁) *
              freePropagator ħ (t i₁ - t i₀) x_a u) := by
        simpa only [Fin.val_zero, zero_add, show (⟨0, by omega⟩ : Fin (m + 1)) = 0 from rfl,
          show (⟨0, by omega⟩ : Fin (m + 2)) = 0 from rfl, gridPath_zero] using
          discretePropagatorKernel_insertNth_split ħ t x_a x_b 0 u y'
      have hΔ1 : 0 < t i₁ - t i₀ := sub_pos.mpr (ht (Fin.lt_def.mpr (by simp [i₀, i₁])))
      have hΔ2 : 0 < t i₂ - t i₁ := sub_pos.mpr (ht (Fin.lt_def.mpr (by simp [i₁, i₂])))
      have hck : (∫⁻ u : ℝ, ENNReal.ofReal
          (freePropagator ħ (t i₂ - t i₁) u (gridPath (N := m + 1) x_a x_b y' j₁) *
            freePropagator ħ (t i₁ - t i₀) x_a u)) =
          ENNReal.ofReal (freePropagator ħ (t i₂ - t i₀) x_a
            (gridPath (N := m + 1) x_a x_b y' j₁)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_freePropagator_mul hħ hΔ1 hΔ2 x_a _)
          (Filter.Eventually.of_forall fun u ↦ mul_nonneg (freePropagator_nonneg _ _ _ _)
            (freePropagator_nonneg _ _ _ _)), integral_freePropagator_mul hħ hΔ1 hΔ2 x_a _]
        congr 2; ring
      have hm_pair : Measurable (fun u : ℝ ↦ ENNReal.ofReal
          (freePropagator ħ (t i₂ - t i₁) u (gridPath (N := m + 1) x_a x_b y' j₁) *
            freePropagator ħ (t i₁ - t i₀) x_a u)) :=
        ENNReal.measurable_ofReal.comp ((measurable_freePropagator_fst ħ _ _).mul
          (measurable_freePropagator_snd ħ _ _))
      rw [show (fun u : ℝ ↦ ENNReal.ofReal (discretePropagatorKernel ħ t x_a x_b
          (Fin.insertNth (α := fun _ ↦ ℝ) (0 : Fin (m + 1)) u y'))) =
          fun u : ℝ ↦ ENNReal.ofReal rest * ENNReal.ofReal (freePropagator ħ (t i₂ - t i₁) u
            (gridPath (N := m + 1) x_a x_b y' j₁) * freePropagator ħ (t i₁ - t i₀) x_a u) by
          ext u; rw [hsplit u, ENNReal.ofReal_mul hrest0],
        lintegral_const_mul _ hm_pair, hck, ← ENNReal.ofReal_mul hrest0]
      have ht'0 : t' 0 = t i₀ :=
        congrArg t (Fin.succAbove_of_castSucc_lt p 0 (Fin.lt_def.mpr (by simp [p])))
      have ht'1 : t' j₁ = t i₂ :=
        congrArg t (Fin.succAbove_of_le_castSucc p j₁ (Fin.le_def.mpr (by simp [p, j₁])))
      congr 1; rw [discretePropagatorKernel_def,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1))),
        show freePropagator ħ (t i₂ - t i₀) x_a (gridPath (N := m + 1) x_a x_b y' j₁) =
          freePropagator ħ (t' (0 : Fin (m + 1)).succ - t' (0 : Fin (m + 1)).castSucc)
            (gridPath (N := m + 1) x_a x_b y' (0 : Fin (m + 1)).castSucc)
            (gridPath (N := m + 1) x_a x_b y' (0 : Fin (m + 1)).succ) by
          rw [show (0 : Fin (m + 1)).castSucc = 0 from rfl,
            show (0 : Fin (m + 1)).succ = j₁ from rfl, gridPath_zero, ht'0, ht'1]]
      dsimp only [rest]; rw [mul_comm]
    simp_rw [hinner]; rw [lintegral_discretePropagatorKernel_eq m hħ ht' x_a x_b]
    have hp0 : p.succAbove 0 = 0 :=
      Fin.succAbove_of_castSucc_lt p 0 (Fin.lt_def.mpr (by simp [p]))
    have hplast : p.succAbove (Fin.last (m + 1)) = Fin.last (m + 2) :=
      Fin.succAbove_of_le_castSucc p (Fin.last (m + 1)) (Fin.le_def.mpr (by simp [p]))
    simp only [t', Function.comp_apply, hp0, hplast]

/-- Integrability of the $N$-step discrete propagator kernel over $\mathbb{R}^{N-1}$. -/
theorem integrable_discretePropagatorKernel {N : ℕ} (hN : 1 ≤ N) {ħ : ℝ} (hħ : 0 < ħ)
    {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (x_a x_b : ℝ) :
    Integrable (discretePropagatorKernel ħ t x_a x_b) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  refine ⟨(measurable_discretePropagatorKernel ħ t x_a x_b).aestronglyMeasurable, ?_⟩
  have hcongr : (fun y : Fin m → ℝ ↦ ‖discretePropagatorKernel (N := m + 1) ħ t x_a x_b y‖ₑ) =
      fun y : Fin m → ℝ ↦ ENNReal.ofReal (discretePropagatorKernel (N := m + 1) ħ t x_a x_b y) := by
    ext y
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (discretePropagatorKernel_nonneg ħ t x_a x_b y)]
  change (∫⁻ y : Fin m → ℝ, ‖discretePropagatorKernel (N := m + 1) ħ t x_a x_b y‖ₑ) < ⊤
  rw [hcongr, lintegral_discretePropagatorKernel_eq m hħ ht x_a x_b]; exact ENNReal.ofReal_lt_top

/-- Exact $N$-step propagator fold: integrating the product of $N$ consecutive propagators over
the $N - 1$ interior positions $x_1, \ldots, x_{N-1}$ yields $K(x_b, t_N; x_a, t_0)$. -/
theorem integral_discretePropagatorKernel {N : ℕ} (hN : 1 ≤ N) {ħ : ℝ} (hħ : 0 < ħ)
    {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (x_a x_b : ℝ) :
    (∫ y : Fin (N - 1) → ℝ, discretePropagatorKernel ħ t x_a x_b y) =
      freePropagator ħ (t (Fin.last N) - t 0) x_a x_b := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hnonneg : ∀ y : Fin m → ℝ, 0 ≤ discretePropagatorKernel (N := m + 1) ħ t x_a x_b y :=
    fun y ↦ discretePropagatorKernel_nonneg ħ t x_a x_b y
  have h_eq := ofReal_integral_eq_lintegral_ofReal
    (integrable_discretePropagatorKernel hN hħ ht x_a x_b) (Filter.Eventually.of_forall hnonneg)
  change ENNReal.ofReal (∫ y : Fin m → ℝ, discretePropagatorKernel (N := m + 1) ħ t x_a x_b y) =
    ∫⁻ y : Fin m → ℝ, ENNReal.ofReal (discretePropagatorKernel (N := m + 1) ħ t x_a x_b y) at h_eq
  rw [lintegral_discretePropagatorKernel_eq m hħ ht x_a x_b] at h_eq
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg hnonneg) (freePropagator_nonneg _ _ _ _)).mp h_eq

private noncomputable def pathCommFactor {N : ℕ} (t : Fin (N + 1) → ℝ)
    (x : Fin (N + 1) → ℝ) (j : Fin (N - 1)) : ℝ :=
  let i₀ : Fin (N + 1) := ⟨j.1, by have := j.isLt; omega⟩
  let i₁ : Fin (N + 1) := ⟨j.1 + 1, by have := j.isLt; omega⟩
  let i₂ : Fin (N + 1) := ⟨j.1 + 2, by have := j.isLt; omega⟩
  x i₁ * ((x i₁ - x i₀) / (t i₁ - t i₀)) - x i₁ * ((x i₂ - x i₁) / (t i₂ - t i₁))

/-- The $N$-step discrete path-integral commutator insertion at interior index $j$ ($t_{j+1}$,
$1 \le j + 1 \le N - 1$). -/
noncomputable def discretePathIntegralCommutator {N : ℕ} (ħ : ℝ) (t : Fin (N + 1) → ℝ)
    (x_a x_b : ℝ) (j : Fin (N - 1)) : ℝ :=
  ∫ y : Fin (N - 1) → ℝ,
    (let x := gridPath x_a x_b y
     let i₀ : Fin (N + 1) := ⟨j.1, by have := j.isLt; omega⟩
     let i₁ : Fin (N + 1) := ⟨j.1 + 1, by have := j.isLt; omega⟩
     let i₂ : Fin (N + 1) := ⟨j.1 + 2, by have := j.isLt; omega⟩
     x i₁ * ((x i₁ - x i₀) / (t i₁ - t i₀)) - x i₁ * ((x i₂ - x i₁) / (t i₂ - t i₁))) *
    discretePropagatorKernel ħ t x_a x_b y

/-- Definitional unfolding of `discretePathIntegralCommutator`. -/
theorem discretePathIntegralCommutator_def {N : ℕ} (ħ : ℝ) (t : Fin (N + 1) → ℝ)
    (x_a x_b : ℝ) (j : Fin (N - 1)) :
    discretePathIntegralCommutator ħ t x_a x_b j =
      ∫ y : Fin (N - 1) → ℝ,
        (let x := gridPath x_a x_b y
         let i₀ : Fin (N + 1) := ⟨j.1, by have := j.isLt; omega⟩
         let i₁ : Fin (N + 1) := ⟨j.1 + 1, by have := j.isLt; omega⟩
         let i₂ : Fin (N + 1) := ⟨j.1 + 2, by have := j.isLt; omega⟩
         x i₁ * ((x i₁ - x i₀) / (t i₁ - t i₀)) - x i₁ * ((x i₂ - x i₁) / (t i₂ - t i₁))) *
        discretePropagatorKernel ħ t x_a x_b y := rfl

private lemma gridPath_telesc_abs_le {N : ℕ} (x_a x_b : ℝ) (y : Fin (N - 1) → ℝ)
    (σ : Fin N → ℝ) (hσ : ∀ k : Fin N, 0 < σ k) (m : Fin (N + 1)) :
    |gridPath x_a x_b y m| ≤ |x_a| + (∑ k : Fin N, Real.sqrt (σ k)) * ∑ r : Fin N,
      |gridPath x_a x_b y r.succ - gridPath x_a x_b y r.castSucc| / Real.sqrt (σ r) := by
  let x := gridPath x_a x_b y
  let w : Fin N → ℝ := fun r ↦ |x r.succ - x r.castSucc| / Real.sqrt (σ r)
  have hsum : ∀ (n : ℕ) (hn : n ≤ N),
      x ⟨n, by omega⟩ - x_a = ∑ k : Fin n, (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) := by
    intro n; induction n with
    | zero => intro _; change x 0 - x_a = 0; simp [x]
    | succ n ihn =>
      intro hn; rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]; rw [← ihn (by omega)]; ring
  let f : Fin m.1 ↪ Fin N := ⟨fun k ↦ ⟨k.1, by have := m.isLt; omega⟩,
    fun a b h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)⟩
  have hsum_w : ∑ k : Fin m.1, w (f k) ≤ ∑ r : Fin N, w r := by
    rw [← Finset.sum_map Finset.univ f w]
    exact Finset.sum_le_univ_sum_of_nonneg fun r ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hsum_le : |x m - x_a| ≤ (∑ k : Fin N, Real.sqrt (σ k)) * ∑ r : Fin N, w r := by
    rw [show x m - x_a = x ⟨m.1, m.isLt⟩ - x_a from rfl, hsum m.1 (by have := m.isLt; omega)]
    calc |∑ k : Fin m.1, (x ⟨k.1 + 1, by have := m.isLt; omega⟩ -
            x ⟨k.1, by have := m.isLt; omega⟩)|
        ≤ ∑ k : Fin m.1, |x ⟨k.1 + 1, by have := m.isLt; omega⟩ -
            x ⟨k.1, by have := m.isLt; omega⟩| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin m.1, Real.sqrt (σ (f k)) * w (f k) := Finset.sum_congr rfl fun k _ ↦
          (mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hσ (f k))).ne').symm
      _ ≤ ∑ k : Fin m.1, (∑ r : Fin N, Real.sqrt (σ r)) * w (f k) := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun r _ ↦ Real.sqrt_nonneg _)
            (Finset.mem_univ (f k))) (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      _ = (∑ r : Fin N, Real.sqrt (σ r)) * ∑ k : Fin m.1, w (f k) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_w (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  linarith [show |x m| ≤ |x_a| + |x m - x_a| by simpa using abs_add_le x_a (x m - x_a)]

private lemma discretePropagatorKernel_split_doubled {N : ℕ} {ħ : ℝ} (hħ : 0 < ħ)
    {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (x_a x_b : ℝ) (y : Fin (N - 1) → ℝ) :
    discretePropagatorKernel ħ t x_a x_b y =
      (Real.sqrt 2) ^ N *
        (∏ k : Fin N, Real.exp (-((|gridPath x_a x_b y k.succ - gridPath x_a x_b y k.castSucc| /
          Real.sqrt (ħ * (t k.succ - t k.castSucc))) ^ 2 / 4))) *
        discretePropagatorKernel (2 * ħ) t x_a x_b y := by
  let x := gridPath x_a x_b y
  rw [discretePropagatorKernel_def, discretePropagatorKernel_def,
    show (Real.sqrt 2) ^ N = ∏ _k : Fin N, Real.sqrt 2 by simp, mul_assoc,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hkΔ : 0 < t k.succ - t k.castSucc := sub_pos.mpr (ht (Fin.castSucc_lt_succ_iff.mpr le_rfl))
  have hσ : 0 < ħ * (t k.succ - t k.castSucc) := mul_pos hħ hkΔ
  have hsqrt_eq : 1 / Real.sqrt (2 * Real.pi * ħ * (t k.succ - t k.castSucc)) =
      Real.sqrt 2 * (1 / Real.sqrt (2 * Real.pi * (2 * ħ) * (t k.succ - t k.castSucc))) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    have hpi : 0 < Real.pi := Real.pi_pos
    simp only [mul_pow, div_pow, one_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * ħ * (t k.succ - t k.castSucc)),
      Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ)),
      Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * (2 * ħ) * (t k.succ - t k.castSucc))]
    field_simp
  have hexp_eq : Real.exp (-((x k.castSucc - x k.succ) ^ 2 / (2 * ħ * (t k.succ - t k.castSucc)))) =
      Real.exp (-((|x k.succ - x k.castSucc| /
          Real.sqrt (ħ * (t k.succ - t k.castSucc))) ^ 2 / 4)) *
        Real.exp (-((x k.castSucc - x k.succ) ^ 2 /
          (2 * (2 * ħ) * (t k.succ - t k.castSucc)))) := by
    rw [← Real.exp_add]; congr 1
    have hne : ħ * (t k.succ - t k.castSucc) ≠ 0 := hσ.ne'
    rw [div_pow, sq_abs, Real.sq_sqrt hσ.le,
      show (x k.succ - x k.castSucc) ^ 2 = (x k.castSucc - x k.succ) ^ 2 by ring]
    field_simp; ring
  rw [freePropagator_def, freePropagator_def, hsqrt_eq, hexp_eq]; ring

private lemma integrable_pathCommFactor_kernel {N : ℕ} {ħ : ℝ} (hħ : 0 < ħ)
    {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (x_a x_b : ℝ) (j : Fin (N - 1)) :
    Integrable (fun y : Fin (N - 1) → ℝ ↦
      pathCommFactor t (gridPath x_a x_b y) j * discretePropagatorKernel ħ t x_a x_b y) := by
  have hj := j.isLt; have hN : 1 ≤ N := by omega
  let σ : Fin N → ℝ := fun k ↦ ħ * (t k.succ - t k.castSucc)
  have hσ_pos : ∀ k : Fin N, 0 < σ k := fun k ↦
    mul_pos hħ (sub_pos.mpr (ht (Fin.castSucc_lt_succ_iff.mpr le_rfl)))
  let A : ℝ := ∑ k : Fin N, Real.sqrt (σ k)
  let k₁ : Fin N := ⟨j.1, by omega⟩; let k₂ : Fin N := ⟨j.1 + 1, by omega⟩
  have hΔ1 : 0 < t k₁.succ - t k₁.castSucc := sub_pos.mpr (ht (Fin.castSucc_lt_succ_iff.mpr le_rfl))
  have hΔ2 : 0 < t k₂.succ - t k₂.castSucc := sub_pos.mpr (ht (Fin.castSucc_lt_succ_iff.mpr le_rfl))
  let M : ℝ := (Real.sqrt 2) ^ N *
    (max |x_a| A * (Real.sqrt (σ k₁) / (t k₁.succ - t k₁.castSucc)) * (5 + 8 * N) +
     max |x_a| A * (Real.sqrt (σ k₂) / (t k₂.succ - t k₂.castSucc)) * (5 + 8 * N))
  have hmeas : Measurable (fun y : Fin (N - 1) → ℝ ↦
      pathCommFactor t (gridPath x_a x_b y) j * discretePropagatorKernel ħ t x_a x_b y) :=
    ((((measurable_gridPath_eval x_a x_b ⟨j.1 + 1, by omega⟩).mul
      (((measurable_gridPath_eval x_a x_b ⟨j.1 + 1, by omega⟩).sub
        (measurable_gridPath_eval x_a x_b ⟨j.1, by omega⟩)).div_const _)).sub
      ((measurable_gridPath_eval x_a x_b ⟨j.1 + 1, by omega⟩).mul
        (((measurable_gridPath_eval x_a x_b ⟨j.1 + 2, by omega⟩).sub
          (measurable_gridPath_eval x_a x_b ⟨j.1 + 1, by omega⟩)).div_const _))).mul
      (measurable_discretePropagatorKernel ħ t x_a x_b))
  refine Integrable.mono'
    ((integrable_discretePropagatorKernel hN (by positivity : 0 < 2 * ħ) ht x_a x_b).const_mul M)
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  let x := gridPath x_a x_b y
  let w : Fin N → ℝ := fun k ↦ |x k.succ - x k.castSucc| / Real.sqrt (σ k)
  have hx_bound : |x ⟨j.1 + 1, by omega⟩| ≤ max |x_a| A * (1 + ∑ r : Fin N, w r) := by
    have hsum0 : 0 ≤ ∑ r : Fin N, w r :=
      Finset.sum_nonneg fun r _ ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    calc |x ⟨j.1 + 1, by omega⟩| ≤ |x_a| + A * ∑ r : Fin N, w r :=
          gridPath_telesc_abs_le x_a x_b y σ hσ_pos ⟨j.1 + 1, by omega⟩
      _ ≤ max |x_a| A * 1 + max |x_a| A * ∑ r : Fin N, w r := add_le_add
          (by rw [mul_one]; exact le_max_left _ _)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hsum0)
      _ = max |x_a| A * (1 + ∑ r : Fin N, w r) := by ring
  have hedge (k : Fin N) (hΔ : 0 < t k.succ - t k.castSucc) :
      (∏ r : Fin N, Real.exp (-((w r) ^ 2 / 4))) *
        |x ⟨j.1 + 1, by omega⟩ * ((x k.succ - x k.castSucc) / (t k.succ - t k.castSucc))| ≤
      max |x_a| A * (Real.sqrt (σ k) / (t k.succ - t k.castSucc)) * (5 + 8 * N) := by
    let C := Real.sqrt (σ k) / (t k.succ - t k.castSucc)
    have hstep : |x k.succ - x k.castSucc| / (t k.succ - t k.castSucc) = C * w k := by
      simp only [C, w]; rw [div_mul_div_comm, mul_comm (Real.sqrt (σ k)) _,
        mul_div_mul_right _ _ (Real.sqrt_pos.mpr (hσ_pos k)).ne']
    rw [abs_mul, abs_div, abs_of_pos hΔ, hstep]
    have hprod0 : 0 ≤ ∏ r : Fin N, Real.exp (-((w r) ^ 2 / 4)) :=
      Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _
    have hmaxC : 0 ≤ max |x_a| A * C :=
      mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (div_nonneg (Real.sqrt_nonneg _) hΔ.le)
    calc (∏ r : Fin N, Real.exp (-((w r) ^ 2 / 4))) * (|x ⟨j.1 + 1, by omega⟩| * (C * w k))
        ≤ (∏ r : Fin N, Real.exp (-((w r) ^ 2 / 4))) *
            ((max |x_a| A * (1 + ∑ r : Fin N, w r)) * (C * w k)) := by gcongr
      _ = (max |x_a| A * C) *
            ((∏ r : Fin N, Real.exp (-((w r) ^ 2 / 4))) * ((1 + ∑ r : Fin N, w r) * w k)) := by ring
      _ ≤ (max |x_a| A * C) * (5 + 8 * N) :=
          mul_le_mul_of_nonneg_left (prod_exp_mul_sum_mul_le w k) hmaxC
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (discretePropagatorKernel_nonneg _ _ _ _ y),
    discretePropagatorKernel_split_doubled hħ ht x_a x_b y]
  have hker2_nonneg := discretePropagatorKernel_nonneg (2 * ħ) t x_a x_b y
  have hprod0 : 0 ≤ ∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4)) :=
    Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _
  let T₁ := x ⟨j.1 + 1, by omega⟩ * ((x k₁.succ - x k₁.castSucc) / (t k₁.succ - t k₁.castSucc))
  let T₂ := x ⟨j.1 + 1, by omega⟩ * ((x k₂.succ - x k₂.castSucc) / (t k₂.succ - t k₂.castSucc))
  have hmain : (Real.sqrt 2) ^ N *
      ((∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4))) * |T₁| +
        (∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4))) * |T₂|) ≤ M :=
    mul_le_mul_of_nonneg_left (add_le_add (hedge k₁ hΔ1) (hedge k₂ hΔ2)) (by positivity)
  calc |T₁ - T₂| * ((Real.sqrt 2) ^ N * (∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4))) *
          discretePropagatorKernel (2 * ħ) t x_a x_b y)
      ≤ (|T₁| + |T₂|) * ((Real.sqrt 2) ^ N * (∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4))) *
          discretePropagatorKernel (2 * ħ) t x_a x_b y) := by gcongr; exact abs_sub _ _
    _ = ((Real.sqrt 2) ^ N * ((∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4))) * |T₁| +
          (∏ k : Fin N, Real.exp (-((w k) ^ 2 / 4))) * |T₂|)) *
          discretePropagatorKernel (2 * ħ) t x_a x_b y := by ring
    _ ≤ M * discretePropagatorKernel (2 * ħ) t x_a x_b y := by gcongr

/-- Exact $N$-step discrete path-integral commutator collapse: for any $N \ge 2$,
strictly increasing grid $t$, endpoints $x_a, x_b$, and interior index $j$,
$C(t_j, t_{j+1}, t_{j+2}) = \hbar K(x_b, t_N; x_a, t_0)$. -/
theorem discretePathIntegralCommutator_eq {N : ℕ} {ħ : ℝ} (hħ : 0 < ħ)
    {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (x_a x_b : ℝ) (j : Fin (N - 1)) :
    discretePathIntegralCommutator ħ t x_a x_b j =
      ħ * freePropagator ħ (t (Fin.last N) - t 0) x_a x_b := by
  have hj := j.isLt
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  let j' : Fin (m + 1) := ⟨j.1, by omega⟩
  rw [discretePathIntegralCommutator_def]
  change (∫ y : Fin (m + 1) → ℝ,
    pathCommFactor t (gridPath (N := m + 2) x_a x_b y) j' *
      discretePropagatorKernel ħ t x_a x_b y) = _
  let e := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j').symm
  have hint_prod : Integrable (fun q : ℝ × (Fin m → ℝ) ↦
      pathCommFactor t (gridPath (N := m + 2) x_a x_b
        (Fin.insertNth (α := fun _ ↦ ℝ) j' q.1 q.2)) j' *
      discretePropagatorKernel ħ t x_a x_b (Fin.insertNth (α := fun _ ↦ ℝ) j' q.1 q.2)) :=
    (e.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr
      (integrable_pathCommFactor_kernel hħ ht x_a x_b j')
  rw [← e.integral_comp']
  simp_rw [show ∀ q : ℝ × (Fin m → ℝ),
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j').symm q) =
      Fin.insertNth (α := fun _ ↦ ℝ) j' q.1 q.2 from fun _ ↦ rfl]
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint_prod]
  let p : Fin (m + 3) := ⟨j'.1 + 1, by omega⟩; let t' : Fin (m + 2) → ℝ := t ∘ p.succAbove
  have ht' : StrictMono t' := ht.comp (Fin.strictMono_succAbove p)
  have hinner (y' : Fin m → ℝ) :
      (∫ u : ℝ, pathCommFactor t (gridPath (N := m + 2) x_a x_b
        (Fin.insertNth (α := fun _ ↦ ℝ) j' u y')) j' *
        discretePropagatorKernel ħ t x_a x_b (Fin.insertNth (α := fun _ ↦ ℝ) j' u y')) =
      ħ * discretePropagatorKernel ħ t' x_a x_b y' := by
    let x' := gridPath (N := m + 1) x_a x_b y'
    let x_prev := x' ⟨j'.1, by omega⟩; let x_next := x' ⟨j'.1 + 1, by omega⟩
    let Δt₁ := t ⟨j'.1 + 1, by omega⟩ - t ⟨j'.1, by omega⟩
    let Δt₂ := t ⟨j'.1 + 2, by omega⟩ - t ⟨j'.1 + 1, by omega⟩
    have hΔ1 : 0 < Δt₁ := sub_pos.mpr (ht (Fin.lt_def.mpr (by simp)))
    have hΔ2 : 0 < Δt₂ := sub_pos.mpr (ht (Fin.lt_def.mpr (by simp)))
    let rest := ∏ r ∈ Finset.univ.erase (⟨j'.1, by omega⟩ : Fin (m + 1)),
      freePropagator ħ (t' r.succ - t' r.castSucc) (x' r.castSucc) (x' r.succ)
    have h0 : p.succAbove ⟨j'.1, by omega⟩ = ⟨j'.1, by omega⟩ :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [p]; omega))
    have h2 : p.succAbove ⟨j'.1 + 1, by omega⟩ = ⟨j'.1 + 2, by omega⟩ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp [p]; omega))
    have h_eq (u : ℝ) : pathCommFactor t (gridPath (N := m + 2) x_a x_b
          (Fin.insertNth (α := fun _ ↦ ℝ) j' u y')) j' *
        discretePropagatorKernel ħ t x_a x_b (Fin.insertNth (α := fun _ ↦ ℝ) j' u y') =
        rest * ((u * ((u - x_prev) / Δt₁) - u * ((x_next - u) / Δt₂)) *
          (freePropagator ħ Δt₂ u x_next * freePropagator ħ Δt₁ x_prev u)) := by
      have hi1 : gridPath (N := m + 2) x_a x_b
          (Fin.insertNth (α := fun _ ↦ ℝ) j' u y') ⟨j'.1 + 1, by omega⟩ = u := by
        rw [gridPath_interior (N := m + 2), Fin.insertNth_apply_same]
      have hi0 : gridPath (N := m + 2) x_a x_b
          (Fin.insertNth (α := fun _ ↦ ℝ) j' u y') ⟨j'.1, by omega⟩ = x_prev := by
        rw [← h0]; exact gridPath_insertNth_succAbove x_a x_b j' u y' ⟨j'.1, by omega⟩
      have hi2 : gridPath (N := m + 2) x_a x_b
          (Fin.insertNth (α := fun _ ↦ ℝ) j' u y') ⟨j'.1 + 2, by omega⟩ = x_next := by
        rw [← h2]; exact gridPath_insertNth_succAbove x_a x_b j' u y' ⟨j'.1 + 1, by omega⟩
      dsimp only [pathCommFactor]
      rw [hi1, hi0, hi2, discretePropagatorKernel_insertNth_split ħ t x_a x_b j' u y']
      dsimp only [rest, t', p, x', x_prev, x_next, Δt₁, Δt₂]; ring
    simp_rw [h_eq]; rw [integral_const_mul, integral_singleStepCommutator hħ hΔ1 hΔ2 x_prev x_next]
    have hΔsum : Δt₁ + Δt₂ =
        t' (⟨j'.1, by omega⟩ : Fin (m + 1)).succ -
        t' (⟨j'.1, by omega⟩ : Fin (m + 1)).castSucc := by
      simp only [t', Function.comp_apply, show (⟨j'.1, by omega⟩ : Fin (m + 1)).castSucc =
        ⟨j'.1, by omega⟩ from rfl, show (⟨j'.1, by omega⟩ : Fin (m + 1)).succ =
        ⟨j'.1 + 1, by omega⟩ from rfl, h0, h2, Δt₁, Δt₂]; ring
    rw [hΔsum, discretePropagatorKernel_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨j'.1, by omega⟩ : Fin (m + 1)))]
    dsimp only [rest, x', x_prev, x_next]
    change rest * (ħ * freePropagator ħ
      (t' (⟨j'.1, by omega⟩ : Fin (m + 1)).succ -
        t' (⟨j'.1, by omega⟩ : Fin (m + 1)).castSucc)
      (gridPath (N := m + 1) x_a x_b y' (⟨j'.1, by omega⟩ : Fin (m + 1)).castSucc)
      (gridPath (N := m + 1) x_a x_b y' (⟨j'.1, by omega⟩ : Fin (m + 1)).succ)) = _
    ring
  simp_rw [hinner, integral_const_mul]
  have hint_sub := integral_discretePropagatorKernel (N := m + 1) (by omega) hħ ht' x_a x_b
  change (∫ y : Fin m → ℝ, discretePropagatorKernel (N := m + 1) ħ t' x_a x_b y) = _ at hint_sub
  rw [hint_sub]
  have hp0 : p.succAbove 0 = 0 :=
    Fin.succAbove_of_castSucc_lt p 0 (Fin.lt_def.mpr (by simp [p]))
  have hplast : p.succAbove (Fin.last (m + 1)) = Fin.last (m + 2) :=
    Fin.succAbove_of_le_castSucc p (Fin.last (m + 1))
      (Fin.le_def.mpr (by simp [p]; have := j'.isLt; omega))
  simp only [t', Function.comp_apply, hp0, hplast]

/-- Independence of `discretePathIntegralCommutator` from the choice of discretization grid and
interior index $j$, provided the endpoints $t_a = t_0$ and $t_b = t_N$ agree. -/
theorem discretePathIntegralCommutator_eq_of_endpoints {N₁ N₂ : ℕ} {ħ : ℝ} (hħ : 0 < ħ)
    {t₁ : Fin (N₁ + 1) → ℝ} {t₂ : Fin (N₂ + 1) → ℝ}
    (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂)
    (h0 : t₁ 0 = t₂ 0) (hlast : t₁ (Fin.last N₁) = t₂ (Fin.last N₂))
    (x_a x_b : ℝ) (j₁ : Fin (N₁ - 1)) (j₂ : Fin (N₂ - 1)) :
    discretePathIntegralCommutator ħ t₁ x_a x_b j₁ =
      discretePathIntegralCommutator ħ t₂ x_a x_b j₂ := by
  rw [discretePathIntegralCommutator_eq hħ ht₁ x_a x_b j₁,
    discretePathIntegralCommutator_eq hħ ht₂ x_a x_b j₂, h0, hlast]

/-- Uniform partition of $[t_a, t_b]$ into $N$ subintervals of spacing $(t_b - t_a)/N$. -/
noncomputable def uniformGrid (t_a t_b : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  t_a + (k : ℝ) * ((t_b - t_a) / N)

/-- Definitional unfolding of `uniformGrid`. -/
theorem uniformGrid_def (t_a t_b : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    uniformGrid t_a t_b N k = t_a + (k : ℝ) * ((t_b - t_a) / N) := rfl

/-- Initial time `t_a` of `uniformGrid`. -/
@[simp, grind =] theorem uniformGrid_zero (t_a t_b : ℝ) (N : ℕ) :
    uniformGrid t_a t_b N 0 = t_a := by simp [uniformGrid_def]

/-- Final time `t_b` of `uniformGrid` (for $N \ge 1$). -/
@[simp, grind =] theorem uniformGrid_last (t_a t_b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    uniformGrid t_a t_b N (Fin.last N) = t_b := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hN
  simp [uniformGrid_def]; field_simp; ring

/-- Constant step size $(t_b - t_a) / N$ of `uniformGrid`. -/
theorem uniformGrid_step (t_a t_b : ℝ) (N : ℕ) (k : Fin N) :
    uniformGrid t_a t_b N k.succ - uniformGrid t_a t_b N k.castSucc = (t_b - t_a) / N := by
  simp only [uniformGrid_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring

/-- Strict monotonicity of `uniformGrid` when $t_a < t_b$ and $N \ge 1$. -/
theorem strictMono_uniformGrid {t_a t_b : ℝ} (htab : t_a < t_b) {N : ℕ} (hN : 1 ≤ N) :
    StrictMono (uniformGrid t_a t_b N) := by
  intro i j hij; simp only [uniformGrid_def]
  have hΔ : 0 < (t_b - t_a) / N := div_pos (sub_pos.mpr htab) (Nat.cast_pos.mpr hN)
  have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  linarith [mul_lt_mul_of_pos_right hlt hΔ]

/-- Exact evaluation of `discretePathIntegralCommutator` on a uniform mesh of size $N \ge 2$. -/
theorem discretePathIntegralCommutator_uniformGrid {N : ℕ} {ħ t_a t_b : ℝ}
    (hħ : 0 < ħ) (htab : t_a < t_b) (x_a x_b : ℝ) (j : Fin (N - 1)) :
    discretePathIntegralCommutator ħ (uniformGrid t_a t_b N) x_a x_b j =
      ħ * freePropagator ħ (t_b - t_a) x_a x_b := by
  have hj := j.isLt; have hN : 1 ≤ N := by omega
  rw [discretePathIntegralCommutator_eq hħ (strictMono_uniformGrid htab hN) x_a x_b j,
    uniformGrid_zero, uniformGrid_last _ _ hN]

/-- Mesh-refinement limit as $N \to \infty$ ($\Delta t = (t_b - t_a) / N \to 0^+$). -/
theorem tendsto_discretePathIntegralCommutator_uniform {ħ t_a t_b : ℝ}
    (hħ : 0 < ħ) (htab : t_a < t_b) (x_a x_b : ℝ) (j : (N : ℕ) → Fin ((N + 2) - 1)) :
    Tendsto (fun N ↦ discretePathIntegralCommutator ħ (uniformGrid t_a t_b (N + 2))
      x_a x_b (j N)) atTop (𝓝 (ħ * freePropagator ħ (t_b - t_a) x_a x_b)) := by
  simp_rw [discretePathIntegralCommutator_uniformGrid hħ htab x_a x_b]; exact tendsto_const_nhds

/-- Five-point grid `![t_a, t - Δt, t, t + Δt, t_b]` placing spacing $\Delta t$ around $t$. -/
def symmetricSplitGrid (t_a t t_b Δt : ℝ) : Fin 5 → ℝ := ![t_a, t - Δt, t, t + Δt, t_b]

/-- Definitional unfolding of `symmetricSplitGrid`. -/
theorem symmetricSplitGrid_def (t_a t t_b Δt : ℝ) :
    symmetricSplitGrid t_a t t_b Δt = ![t_a, t - Δt, t, t + Δt, t_b] := rfl

/-- Strict monotonicity of `symmetricSplitGrid` for $0 < \Delta t < \min(t - t_a, t_b - t)$. -/
theorem strictMono_symmetricSplitGrid {t_a t t_b Δt : ℝ} (hΔ : 0 < Δt)
    (h1 : Δt < t - t_a) (h2 : Δt < t_b - t) :
    StrictMono (symmetricSplitGrid t_a t t_b Δt) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [symmetricSplitGrid_def] <;> linarith

/-- Continuous $\Delta t \to 0^+$ limit along `𝓝[>] 0` as $t \pm \Delta t \to t$. -/
theorem tendsto_discretePathIntegralCommutator_nhdsGT {ħ t_a t t_b : ℝ}
    (hħ : 0 < ħ) (ht₁ : t_a < t) (ht₂ : t < t_b) (x_a x_b : ℝ) :
    Tendsto (fun Δt ↦ discretePathIntegralCommutator ħ (symmetricSplitGrid t_a t t_b Δt)
      x_a x_b 1) (𝓝[>] 0) (𝓝 (ħ * freePropagator ħ (t_b - t_a) x_a x_b)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr ht₁) (sub_pos.mpr ht₂))] with Δt hΔ
  have hs : StrictMono (symmetricSplitGrid t_a t t_b Δt) :=
    strictMono_symmetricSplitGrid hΔ.1 (lt_of_lt_of_le hΔ.2 (min_le_left _ _))
      (lt_of_lt_of_le hΔ.2 (min_le_right _ _))
  simpa [symmetricSplitGrid_def] using (discretePathIntegralCommutator_eq hħ hs x_a x_b 1).symm

/-- Strict positivity (non-vanishing) of $\hbar K(x_b, t_b; x_a, t_a)$ for $\hbar > 0$,
$t_a < t_b$. -/
theorem commutator_freePropagator_pos {ħ t_a t_b : ℝ} (hħ : 0 < ħ) (htab : t_a < t_b)
    (x_a x_b : ℝ) : 0 < ħ * freePropagator ħ (t_b - t_a) x_a x_b :=
  mul_pos hħ (freePropagator_pos hħ (sub_pos.mpr htab) x_a x_b)

end DiscretePathIntegral

/-! ### 5. Contrast with Smoothly Differentiable Paths (eq. A.16) -/

section SmoothPathContrast

/-- Non-uniform discrete commutator insertion along a trajectory $x : \mathbb{R} \to \mathbb{R}$:
$x(t) \frac{x(t) - x(t - h_1)}{h_1} - x(t) \frac{x(t + h_2) - x(t)}{h_2}$. -/
noncomputable def nonuniformDiscreteCommutator (x : ℝ → ℝ) (t h₁ h₂ : ℝ) : ℝ :=
  x t * ((x t - x (t - h₁)) / h₁) - x t * ((x (t + h₂) - x t) / h₂)

/-- Definitional unfolding of `nonuniformDiscreteCommutator`. -/
theorem nonuniformDiscreteCommutator_def (x : ℝ → ℝ) (t h₁ h₂ : ℝ) :
    nonuniformDiscreteCommutator x t h₁ h₂ =
      x t * ((x t - x (t - h₁)) / h₁) - x t * ((x (t + h₂) - x t) / h₂) := rfl

/-- Pointwise evaluation of `nonuniformDiscreteCommutator`. -/
@[simp, grind =] theorem nonuniformDiscreteCommutator_apply (x : ℝ → ℝ) (t h₁ h₂ : ℝ) :
    nonuniformDiscreteCommutator x t h₁ h₂ =
      x t * ((x t - x (t - h₁)) / h₁) - x t * ((x (t + h₂) - x t) / h₂) := rfl

/-- On a uniform step $h_1 = h_2 = \Delta t$, `nonuniformDiscreteCommutator` agrees with
`discreteCommutator`. -/
@[simp, grind =] theorem nonuniformDiscreteCommutator_diag_eq (x : ℝ → ℝ) (t Δt : ℝ) :
    nonuniformDiscreteCommutator x t Δt Δt = discreteCommutator x t Δt := by
  rw [nonuniformDiscreteCommutator_def, discreteCommutator_def]

/-- Vanishing of `nonuniformDiscreteCommutator` along `𝓝[≠] 0 ×ˢ 𝓝[≠] 0` whenever $x$ has a
derivative at $t$. -/
theorem tendsto_nonuniformDiscreteCommutator_zero_nhdsNE {x : ℝ → ℝ} {v t : ℝ}
    (hx : HasDerivAt x v t) :
    Tendsto (fun h : ℝ × ℝ ↦ nonuniformDiscreteCommutator x t h.1 h.2)
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 0) := by
  have hfwd : Tendsto (fun h₂ : ℝ ↦ (x (t + h₂) - x t) / h₂) (𝓝[≠] 0) (𝓝 v) := by
    simpa only [div_eq_inv_mul, smul_eq_mul] using hx.tendsto_slope_zero
  have hneg_tendsto : Tendsto (fun h₁ : ℝ ↦ -h₁) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun _ h ↦ neg_ne_zero.mpr h⟩
    simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hbwd : Tendsto (fun h₁ : ℝ ↦ (x t - x (t - h₁)) / h₁) (𝓝[≠] 0) (𝓝 v) := by
    refine (hfwd.comp hneg_tendsto).congr fun h₁ ↦ ?_
    dsimp only [Function.comp_apply]; rw [← sub_eq_add_neg, div_neg, ← neg_div, neg_sub]
  simpa only [nonuniformDiscreteCommutator_apply, Function.comp_apply, sub_self] using
    ((hbwd.comp tendsto_fst).const_mul (x t)).sub ((hfwd.comp tendsto_snd).const_mul (x t))

/-- Vanishing of `nonuniformDiscreteCommutator` along `𝓝[>] 0 ×ˢ 𝓝[>] 0` whenever $x$ is
differentiable at $t$. -/
theorem tendsto_nonuniformDiscreteCommutator_zero {x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) :
    Tendsto (fun h : ℝ × ℝ ↦ nonuniformDiscreteCommutator x t h.1 h.2)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) :=
  (tendsto_nonuniformDiscreteCommutator_zero_nhdsNE hx.hasDerivAt).mono_left
    (Filter.prod_mono (nhdsGT_le_nhdsNE 0) (nhdsGT_le_nhdsNE 0))

/-- Vanishing of the path-space integral of `nonuniformDiscreteCommutator` for any ensemble of
trajectories differentiable on $(t - \delta, t + \delta)$ with $|x_\omega(t)| \cdot M(\omega) \in
L^1(P)$. -/
theorem tendsto_integral_nonuniformDiscreteCommutator_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (X : Ω → ℝ → ℝ) (t : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (M : Ω → ℝ)
    (hmeas : ∀ s : ℝ, Measurable (fun ω ↦ X ω s))
    (hdiff : ∀ ω : Ω, ∀ s ∈ Set.Ioo (t - δ) (t + δ), DifferentiableAt ℝ (X ω) s)
    (hbound : ∀ ω : Ω, ∀ s ∈ Set.Ioo (t - δ) (t + δ), |deriv (X ω) s| ≤ M ω)
    (hint : Integrable (fun ω ↦ |X ω t| * M ω) P) :
    Tendsto (fun h : ℝ × ℝ ↦ ∫ ω, nonuniformDiscreteCommutator (X ω) t h.1 h.2 ∂P)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun h : ℝ × ℝ ↦ ∫ ω, nonuniformDiscreteCommutator (X ω) t h.1 h.2 ∂P)
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (∫ _ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ 2 * (|X ω t| * M ω))
      (Filter.Eventually.of_forall fun h ↦
        (((hmeas t).mul (((hmeas t).sub (hmeas (t - h.1))).div_const h.1)).sub
          ((hmeas t).mul (((hmeas (t + h.2)).sub (hmeas t)).div_const h.2))).aestronglyMeasurable)
      ?_ (hint.const_mul 2) (Filter.Eventually.of_forall fun ω ↦
        tendsto_nonuniformDiscreteCommutator_zero (hdiff ω t ⟨by linarith, by linarith⟩))
    refine eventually_of_mem (Filter.prod_mem_prod (Ioo_mem_nhdsGT hδ) (Ioo_mem_nhdsGT hδ))
      fun h hh ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    rcases hh with ⟨⟨hh1_pos, hh1_lt⟩, ⟨hh2_pos, hh2_lt⟩⟩
    have hlip (a b : ℝ) (ha : a ∈ Set.Ioo (t - δ) (t + δ))
        (hb : b ∈ Set.Ioo (t - δ) (t + δ)) : |X ω b - X ω a| ≤ M ω * |b - a| := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
        (fun s hs ↦ hdiff ω s hs) (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hbound ω s hs)
        (convex_Ioo (t - δ) (t + δ)) ha hb
    have h1 : |(X ω t - X ω (t - h.1)) / h.1| ≤ M ω := by
      rw [abs_div, abs_of_pos hh1_pos, div_le_iff₀ hh1_pos]
      simpa only [sub_sub_cancel, abs_of_pos hh1_pos] using
        hlip (t - h.1) t ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have h2 : |(X ω (t + h.2) - X ω t) / h.2| ≤ M ω := by
      rw [abs_div, abs_of_pos hh2_pos, div_le_iff₀ hh2_pos]
      simpa only [add_sub_cancel_left, abs_of_pos hh2_pos] using
        hlip t (t + h.2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, nonuniformDiscreteCommutator_apply]
    calc |X ω t * ((X ω t - X ω (t - h.1)) / h.1) - X ω t * ((X ω (t + h.2) - X ω t) / h.2)|
        ≤ |X ω t| * |(X ω t - X ω (t - h.1)) / h.1| + |X ω t| * |(X ω (t + h.2) - X ω t) / h.2| :=
          (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ |X ω t| * M ω + |X ω t| * M ω := by gcongr
      _ = 2 * (|X ω t| * M ω) := by ring
  simpa only [integral_zero] using hlim

/-- Specialization of `tendsto_integral_nonuniformDiscreteCommutator_zero` to a neural network
with $C^1$ sample paths (`ContDiff ℝ 1`) and locally dominated derivatives around $t$. -/
theorem tendsto_integral_nonuniformDiscreteCommutator_zero_of_contDiff
    {Θ : Type*} [MeasurableSpace Θ] (nn : NeuralNetwork Θ) (t : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (M : Θ → ℝ)
    (hc1 : ∀ θ : Θ, ContDiff ℝ 1 (nn.arch θ))
    (hbound : ∀ θ : Θ, ∀ s ∈ Set.Ioo (t - δ) (t + δ), |deriv (nn.arch θ) s| ≤ M θ)
    (hint : Integrable (fun θ ↦ |nn.arch θ t| * M θ) nn.paramMeasure) :
    Tendsto (fun h : ℝ × ℝ ↦ ∫ θ, nonuniformDiscreteCommutator (nn.arch θ) t h.1 h.2
      ∂nn.paramMeasure) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) :=
  tendsto_integral_nonuniformDiscreteCommutator_zero nn.arch t hδ M nn.measurable_arch
    (fun θ s _ ↦ (hc1 θ).differentiable one_ne_zero s) hbound hint

/-- Uniform-step specialization for `discreteCommutator` under local $C^1$ domination. -/
theorem tendsto_integral_discreteCommutator_zero_of_contDiff
    {Θ : Type*} [MeasurableSpace Θ] (nn : NeuralNetwork Θ) (t : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (M : Θ → ℝ)
    (hc1 : ∀ θ : Θ, ContDiff ℝ 1 (nn.arch θ))
    (hbound : ∀ θ : Θ, ∀ s ∈ Set.Ioo (t - δ) (t + δ), |deriv (nn.arch θ) s| ≤ M θ)
    (hint : Integrable (fun θ ↦ |nn.arch θ t| * M θ) nn.paramMeasure) :
    Tendsto (fun Δt : ℝ ↦ ∫ θ, discreteCommutator (nn.arch θ) t Δt ∂nn.paramMeasure)
      (𝓝[>] 0) (𝓝 0) := by
  have h2 := (tendsto_integral_nonuniformDiscreteCommutator_zero_of_contDiff nn t hδ M hc1 hbound
    hint).comp (tendsto_id.prodMk tendsto_id)
  simpa only [Function.comp_def, id_eq, nonuniformDiscreteCommutator_diag_eq] using h2

end SmoothPathContrast

end Papers.arxiv_2504_05462
