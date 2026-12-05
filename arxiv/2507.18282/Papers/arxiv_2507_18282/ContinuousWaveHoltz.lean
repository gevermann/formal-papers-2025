module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Appelo, Jeffrey W. Banks, William D.
   Henshaw, Ngan Le, Donald W. Schwendeman, "EigenWave: An Optimal O(N) Method for Computing
   Eigenvalues and Eigenvectors by Time-Filtering the Wave Equation", arXiv:2507.18282,
   https://arxiv.org/abs/2507.18282. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.BoxSineBasis
public import PaperLib.Analysis.PDE.DirichletSemigroup.Basic
public import PaperLib.Analysis.SpecialFunctions.CosineFilterRange
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.PDE.DirichletProblem

/-!
# Continuous WaveHoltz Filter, Modal Wave Propagator, and Continuous EigenWave Operator

This module formalizes the continuous EigenWave operator and its spectral and convergence analysis
under standard Lean axioms:

1. The continuous WaveHoltz filter function `β(λ; ω)` over `N_p` carrier periods, its integral and
   three-sinc representations, scale invariance in `λ / ω`, sharp global range `[-1 / 2, 1]`, and
   strict global maximum at `|λ| = ω`.
2. The modal wave propagator `w(t; v)` solving the second-order wave IBVP `∂_t^2 w = L w`,
   `w(0) = v`, `∂_t w(0) = 0` on a real Hilbert space equipped with an orthonormal eigenbasis,
   together with strong continuity, exact modal ODEs, and the strong wave equation on each mode.
3. The continuous EigenWave operator `S = S(ω)` defined directly by the Bochner time-filtering
   integral, its spectral diagonalization, symmetry, contraction bound `‖S‖ ≤ 1`, and the main
   eigenvalue theorem.
4. Power iteration and Rayleigh quotient recovery, with explicit geometric convergence of the
   normalized iterates and quadratic-rate convergence of the Rayleigh quotients.
5. Concrete intended-domain PDE realization on the open unit square `(0, 1)^2` for the unbounded
   Dirichlet Laplacian `TauCeti.PDE.dirichletLaplacianL2`, including the strong wave PDE, exact
   Rayleigh recovery, and non-vacuous power-iteration convergence to the principal Dirichlet mode.

## Source correspondence

Corresponds to Section 2 (`tex/algorithm.tex`, `tex/eigenWaveAlgorithm.tex`) and Section 3
(`tex/analysis.tex`, Theorem 1) of `arXiv:2507.18282`.
-/

public section

namespace Papers.arxiv_2507_18282

open Filter MeasureTheory Real Set
open scoped InnerProductSpace Topology

/-! ### 1. Continuous WaveHoltz Filter Function -/

section FilterFunction

/-- Carrier oscillation period `T = 2 * π / ω` associated with target frequency `ω`. -/
noncomputable def waveHoltzPeriod (ω : ℝ) : ℝ :=
  2 * Real.pi / ω

/-- Definitional expansion of `waveHoltzPeriod`. -/
theorem waveHoltzPeriod_def (ω : ℝ) : waveHoltzPeriod ω = 2 * Real.pi / ω := by
  rfl

/-- Positivity of the carrier period for `ω > 0`. -/
theorem waveHoltzPeriod_pos {ω : ℝ} (hω : 0 < ω) : 0 < waveHoltzPeriod ω := by
  rw [waveHoltzPeriod_def]; positivity

/-- Final integration time `T_f = N_p * (2 * π / ω)` spanning `N_p` carrier periods. -/
noncomputable def waveHoltzFinalTime (N_p : ℕ) (ω : ℝ) : ℝ :=
  (N_p : ℝ) * (2 * Real.pi / ω)

/-- Definitional expansion of `waveHoltzFinalTime`. -/
theorem waveHoltzFinalTime_def (N_p : ℕ) (ω : ℝ) :
    waveHoltzFinalTime N_p ω = (N_p : ℝ) * (2 * Real.pi / ω) := by
  rfl

/-- Relation `T_f = N_p * T` between final time and carrier period. -/
theorem waveHoltzFinalTime_eq_mul_period (N_p : ℕ) (ω : ℝ) :
    waveHoltzFinalTime N_p ω = (N_p : ℝ) * waveHoltzPeriod ω := by
  rfl

/-- Positivity of the final time `T_f` when `N_p > 0` and `ω > 0`. -/
theorem waveHoltzFinalTime_pos {N_p : ℕ} {ω : ℝ} (hN : 0 < N_p) (hω : 0 < ω) :
    0 < waveHoltzFinalTime N_p ω := by
  rw [waveHoltzFinalTime_def]; positivity

/-- Nonvanishing of `T_f` whenever `N_p > 0` and `ω ≠ 0`. -/
theorem waveHoltzFinalTime_ne_zero {N_p : ℕ} {ω : ℝ} (hN : 0 < N_p) (hω : ω ≠ 0) :
    waveHoltzFinalTime N_p ω ≠ 0 := by
  rw [waveHoltzFinalTime_def]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (div_ne_zero (by positivity) hω)

/-- Integer-period phase identity `ω * T_f = 2 * π * N_p` for nonzero `ω`. -/
theorem mul_waveHoltzFinalTime {N_p : ℕ} {ω : ℝ} (hω : ω ≠ 0) :
    ω * waveHoltzFinalTime N_p ω = 2 * Real.pi * (N_p : ℝ) := by
  rw [waveHoltzFinalTime_def]; field_simp

/-- Continuous WaveHoltz filter function `β(λ; ω)` over `N_p` carrier periods, defined as the
canonical `α = 1 / 2` continuous cosine time-averaging filter on `[0, T_f]`. -/
noncomputable def waveHoltzBeta (N_p : ℕ) (ω lam : ℝ) : ℝ :=
  Real.cosineFilter ω (waveHoltzFinalTime N_p ω) (1 / 2) lam

/-- Definitional expansion of `waveHoltzBeta` via `Real.cosineFilter`. -/
theorem waveHoltzBeta_def (N_p : ℕ) (ω lam : ℝ) :
    waveHoltzBeta N_p ω lam = Real.cosineFilter ω (waveHoltzFinalTime N_p ω) (1 / 2) lam := by
  rfl

/-- Integral representation of the continuous WaveHoltz filter function. -/
theorem waveHoltzBeta_eq_integral (N_p : ℕ) (ω lam : ℝ) :
    waveHoltzBeta N_p ω lam =
      (2 / waveHoltzFinalTime N_p ω) *
        ∫ t in (0 : ℝ)..waveHoltzFinalTime N_p ω,
          (Real.cos (ω * t) - 1 / 4) * Real.cos (lam * t) := by
  rw [waveHoltzBeta_def, Real.cosineFilter_def]
  norm_num

/-- Three-sinc decomposition of the continuous WaveHoltz filter function. -/
theorem waveHoltzBeta_eq_three_sincs {N_p : ℕ} {ω : ℝ} (hN : 0 < N_p) (hω : ω ≠ 0) (lam : ℝ) :
    waveHoltzBeta N_p ω lam =
      Real.sinc ((ω - lam) * waveHoltzFinalTime N_p ω) +
        Real.sinc ((ω + lam) * waveHoltzFinalTime N_p ω) -
        (1 / 2) * Real.sinc (lam * waveHoltzFinalTime N_p ω) := by
  rw [waveHoltzBeta_def,
    Real.cosineFilter_eq_sinc ω (waveHoltzFinalTime_ne_zero hN hω) (1 / 2) lam]

/-- Scale invariance of the continuous WaveHoltz filter function in the frequency ratio `λ / ω`. -/
theorem waveHoltzBeta_scale {N_p : ℕ} {ω : ℝ} (hN : 0 < N_p) (hω : 0 < ω) (lam : ℝ) :
    waveHoltzBeta N_p ω lam = waveHoltzBeta N_p 1 (lam / ω) := by
  rw [waveHoltzBeta_def, waveHoltzBeta_def,
    Real.cosineFilter_half_scale hN (mul_waveHoltzFinalTime hω.ne') lam]
  congr 1
  rw [waveHoltzFinalTime_def, div_one, mul_comm]

/-- Global range bound `β(λ; ω) ∈ [-1 / 2, 1]` for every positive integer number of periods. -/
theorem waveHoltzBeta_mem_Icc {N_p : ℕ} {ω : ℝ} (hN : 0 < N_p) (hω : ω ≠ 0) (lam : ℝ) :
    waveHoltzBeta N_p ω lam ∈ Set.Icc (-(1 / 2) : ℝ) 1 :=
  Real.cosineFilter_half_mem_Icc hN (mul_waveHoltzFinalTime hω) lam

/-- Uniform magnitude bound `|β(λ; ω)| ≤ 1` for every positive integer number of periods. -/
theorem abs_waveHoltzBeta_le_one {N_p : ℕ} {ω : ℝ} (hN : 0 < N_p) (hω : ω ≠ 0) (lam : ℝ) :
    |waveHoltzBeta N_p ω lam| ≤ 1 := by
  have h := waveHoltzBeta_mem_Icc hN hω lam
  exact abs_le.mpr ⟨by linarith [h.1], h.2⟩

/-- Evaluation at the target frequency: `β(ω; ω) = 1`. -/
@[simp]
theorem waveHoltzBeta_self {N_p : ℕ} {ω : ℝ} (hN : 0 < N_p) (hω : ω ≠ 0) :
    waveHoltzBeta N_p ω ω = 1 :=
  Real.cosineFilter_self_of_mul_eq_two_pi_mul_nat hN (waveHoltzFinalTime_ne_zero hN hω)
    (mul_waveHoltzFinalTime hω) (1 / 2)

/-- Evaluation at zero frequency: `β(0; ω) = -1 / 2`. -/
@[simp]
theorem waveHoltzBeta_zero {N_p : ℕ} {ω : ℝ} (hN : 0 < N_p) (hω : ω ≠ 0) :
    waveHoltzBeta N_p ω 0 = -(1 / 2) :=
  Real.cosineFilter_half_zero hN (mul_waveHoltzFinalTime hω)

/-- Exact global range `Set.range (waveHoltzBeta N_p ω) = [-1 / 2, 1]`. -/
theorem range_waveHoltzBeta {N_p : ℕ} {ω : ℝ} (hN : 0 < N_p) (hω : ω ≠ 0) :
    Set.range (waveHoltzBeta N_p ω) = Set.Icc (-(1 / 2) : ℝ) 1 :=
  Real.range_cosineFilter_half hN (mul_waveHoltzFinalTime hω)

/-- Strict upper bound `β(λ; ω) < 1` away from the target frequency `|λ| = ω` (for `ω > 0`). -/
theorem waveHoltzBeta_lt_one_of_abs_ne {N_p : ℕ} {ω : ℝ} (hN : 0 < N_p) (hω : 0 < ω)
    {lam : ℝ} (hlam : |lam| ≠ ω) :
    waveHoltzBeta N_p ω lam < 1 :=
  Real.cosineFilter_half_lt_one_of_abs_ne hN (mul_waveHoltzFinalTime hω.ne')
    (by rwa [abs_of_pos hω])

/-- Strict lower bound `-1 / 2 < β(λ; ω)` for every nonzero frequency `λ ≠ 0`. -/
theorem neg_half_lt_waveHoltzBeta_of_ne_zero {N_p : ℕ} {ω : ℝ} (hN : 0 < N_p) (hω : ω ≠ 0)
    {lam : ℝ} (hlam : lam ≠ 0) :
    -(1 / 2) < waveHoltzBeta N_p ω lam :=
  Real.neg_half_lt_cosineFilter_half_of_ne_zero hN (mul_waveHoltzFinalTime hω) hlam

end FilterFunction

/-! ### 2. Modal Wave Propagator -/

section ModalWavePropagator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma memℓp_cos_mul (eigFreq : ℕ → ℝ) (t : ℝ) (c : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun j : ℕ ↦ Real.cos (eigFreq j * t) * c j) 2 :=
  c.prop.mono' fun j ↦ by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma norm_cos_mul_le (eigFreq : ℕ → ℝ) (t : ℝ) (c : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖(⟨fun j ↦ Real.cos (eigFreq j * t) * c j, memℓp_cos_mul eigFreq t c⟩ :
      lp (fun _ : ℕ ↦ ℝ) 2)‖ ≤ 1 * ‖c‖ := by
  rw [one_mul]
  exact lp.norm_mono two_ne_zero fun j ↦ by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

private noncomputable def waveCoordCLM (eigFreq : ℕ → ℝ) (t : ℝ) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ⟨fun j ↦ Real.cos (eigFreq j * t) * c j, memℓp_cos_mul eigFreq t c⟩
      map_add' := fun c d ↦ lp.ext (funext fun j ↦ mul_add (Real.cos (eigFreq j * t)) (c j) (d j))
      map_smul' := fun r c ↦
        lp.ext (funext fun j ↦ mul_left_comm (Real.cos (eigFreq j * t)) r (c j)) }
    1 (norm_cos_mul_le eigFreq t)

private lemma waveCoordCLM_apply_apply (eigFreq : ℕ → ℝ) (t : ℝ)
    (c : lp (fun _ : ℕ ↦ ℝ) 2) (j : ℕ) :
    waveCoordCLM eigFreq t c j = Real.cos (eigFreq j * t) * c j :=
  rfl

/-- Modal wave propagator `w(t; v) = ∑_j cos(λ_j t) ⟪φ_j, v⟫ φ_j` solving the second-order wave
IBVP `∂_t^2 w = L w`, `w(0) = v`, `∂_t w(0) = 0` relative to an orthonormal eigenbasis `(φ_j)` with
eigenfrequencies `(λ_j)`. -/
noncomputable def modalWavePropagator (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ) (t : ℝ) :
    H →L[ℝ] H :=
  basis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((waveCoordCLM eigFreq t).comp basis.repr.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma modalWavePropagator_eq_repr_symm (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (t : ℝ) (v : H) :
    modalWavePropagator basis eigFreq t v =
      basis.repr.symm (waveCoordCLM eigFreq t (basis.repr v)) :=
  rfl

/-- Unconditional eigenfunction expansion `w(t; v) = ∑_j (cos(λ_j t) ⟪φ_j, v⟫) φ_j`. -/
theorem hasSum_modalWavePropagator (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (t : ℝ) (v : H) :
    HasSum (fun j : ℕ ↦ (Real.cos (eigFreq j * t) * ⟪basis j, v⟫_ℝ) • basis j)
      (modalWavePropagator basis eigFreq t v) := by
  rw [modalWavePropagator_eq_repr_symm]
  refine (basis.hasSum_repr_symm (waveCoordCLM eigFreq t (basis.repr v))).congr_fun fun j ↦ ?_
  rw [waveCoordCLM_apply_apply, basis.repr_apply_apply]

/-- Generalized Fourier coordinate action `⟪φ_j, w(t; v)⟫ = cos(λ_j t) ⟪φ_j, v⟫`. -/
@[simp]
theorem inner_basis_modalWavePropagator (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (t : ℝ) (v : H) (j : ℕ) :
    ⟪basis j, modalWavePropagator basis eigFreq t v⟫_ℝ =
      Real.cos (eigFreq j * t) * ⟪basis j, v⟫_ℝ := by
  rw [← basis.repr_apply_apply, modalWavePropagator_eq_repr_symm,
    LinearIsometryEquiv.apply_symm_apply, waveCoordCLM_apply_apply, basis.repr_apply_apply]

/-- Diagonal eigenmode action `w(t; φ_j) = cos(λ_j t) φ_j`. -/
@[simp]
theorem modalWavePropagator_basis (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (t : ℝ) (j : ℕ) :
    modalWavePropagator basis eigFreq t (basis j) = Real.cos (eigFreq j * t) • basis j := by
  apply basis.repr.injective
  ext k
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basis.repr_apply_apply,
    inner_basis_modalWavePropagator, basis.repr_self]
  by_cases hkj : k = j
  · subst hkj; simp [basis.orthonormal.1 k]
  · simp [basis.orthonormal.2 hkj, hkj]

/-- Initial condition `w(0; v) = v` as an operator identity. -/
@[simp]
theorem modalWavePropagator_zero (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ) :
    modalWavePropagator basis eigFreq 0 = ContinuousLinearMap.id ℝ H := by
  ext v
  apply basis.repr.injective
  ext j
  rw [ContinuousLinearMap.id_apply, basis.repr_apply_apply, inner_basis_modalWavePropagator,
    basis.repr_apply_apply]
  simp

/-- Pointwise contraction estimate `‖w(t; v)‖ ≤ ‖v‖`. -/
theorem norm_modalWavePropagator_apply_le (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (t : ℝ) (v : H) :
    ‖modalWavePropagator basis eigFreq t v‖ ≤ ‖v‖ := by
  rw [modalWavePropagator_eq_repr_symm, LinearIsometryEquiv.norm_map]
  calc ‖waveCoordCLM eigFreq t (basis.repr v)‖
      ≤ 1 * ‖basis.repr v‖ := norm_cos_mul_le eigFreq t (basis.repr v)
    _ = ‖v‖ := by rw [one_mul, basis.repr.norm_map]

/-- Contraction bound `‖modalWavePropagator basis eigFreq t‖ ≤ 1`. -/
theorem opNorm_modalWavePropagator_le_one (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (t : ℝ) :
    ‖modalWavePropagator basis eigFreq t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [one_mul] using norm_modalWavePropagator_apply_le basis eigFreq t v

/-- Strong continuity of `t ↦ w(t; v)` on `ℝ` for every initial datum `v ∈ H`. -/
theorem continuous_modalWavePropagator_apply (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (v : H) :
    Continuous fun t : ℝ ↦ modalWavePropagator basis eigFreq t v := by
  let approx : ℕ → ℝ → H := fun N t ↦
    modalWavePropagator basis eigFreq t (∑ j ∈ Finset.range N, ⟪basis j, v⟫_ℝ • basis j)
  have hcont : ∀ N : ℕ, Continuous (approx N) := fun N ↦ by
    have heq : approx N = fun t : ℝ ↦
        ∑ j ∈ Finset.range N, (Real.cos (eigFreq j * t) * ⟪basis j, v⟫_ℝ) • basis j := by
      ext t
      simp only [approx, map_sum, map_smul, modalWavePropagator_basis, smul_smul, mul_comm]
    rw [heq]
    fun_prop
  have hunif : TendstoUniformly approx (fun t ↦ modalWavePropagator basis eigFreq t v) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hsum : HasSum (fun j : ℕ ↦ ⟪basis j, v⟫_ℝ • basis j) v :=
      (basis.hasSum_repr v).congr_fun fun j ↦ by rw [basis.repr_apply_apply]
    have hlim : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, ⟪basis j, v⟫_ℝ • basis j)
        atTop (𝓝 v) := hsum.tendsto_sum_nat
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with N hN t
    rw [dist_eq_norm, ← map_sub]
    calc ‖modalWavePropagator basis eigFreq t
          (v - ∑ j ∈ Finset.range N, ⟪basis j, v⟫_ℝ • basis j)‖
        ≤ ‖v - ∑ j ∈ Finset.range N, ⟪basis j, v⟫_ℝ • basis j‖ :=
          norm_modalWavePropagator_apply_le basis eigFreq t _
      _ = dist (∑ j ∈ Finset.range N, ⟪basis j, v⟫_ℝ • basis j) v := by
          rw [dist_eq_norm, norm_sub_rev]
      _ < ε := hN
  exact hunif.continuous (Filter.Eventually.of_forall hcont).frequently

/-- Exact first time derivative of each modal Fourier coefficient `w_hat_j(t)`. -/
theorem hasDerivAt_inner_basis_modalWavePropagator (basis : HilbertBasis ℕ ℝ H)
    (eigFreq : ℕ → ℝ) (v : H) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪basis j, modalWavePropagator basis eigFreq s v⟫_ℝ)
      (-eigFreq j * Real.sin (eigFreq j * t) * ⟪basis j, v⟫_ℝ) t := by
  have hfun : (fun s : ℝ ↦ ⟪basis j, modalWavePropagator basis eigFreq s v⟫_ℝ) =
      fun s : ℝ ↦ Real.cos (eigFreq j * s) * ⟪basis j, v⟫_ℝ :=
    funext fun s ↦ inner_basis_modalWavePropagator basis eigFreq s v j
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ eigFreq j * s) (eigFreq j) t := by
    simpa using (hasDerivAt_id' t).const_mul (eigFreq j)
  convert (h1.cos).mul_const ⟪basis j, v⟫_ℝ using 1
  ring

/-- Initial velocity condition `∂_t w_hat_j(0) = 0` for every modal Fourier coefficient. -/
theorem deriv_inner_basis_modalWavePropagator_zero (basis : HilbertBasis ℕ ℝ H)
    (eigFreq : ℕ → ℝ) (v : H) (j : ℕ) :
    deriv (fun t : ℝ ↦ ⟪basis j, modalWavePropagator basis eigFreq t v⟫_ℝ) 0 = 0 := by
  rw [(hasDerivAt_inner_basis_modalWavePropagator basis eigFreq v j 0).deriv]; simp

/-- Modal harmonic oscillator ODE `∂_t^2 w_hat_j(t) = -λ_j^2 w_hat_j(t)`. -/
theorem second_deriv_inner_basis_modalWavePropagator (basis : HilbertBasis ℕ ℝ H)
    (eigFreq : ℕ → ℝ) (v : H) (j : ℕ) (t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ ⟪basis j, modalWavePropagator basis eigFreq s v⟫_ℝ)) t =
      -(eigFreq j) ^ 2 * ⟪basis j, modalWavePropagator basis eigFreq t v⟫_ℝ := by
  have hderiv : deriv (fun s : ℝ ↦ ⟪basis j, modalWavePropagator basis eigFreq s v⟫_ℝ) =
      fun s : ℝ ↦ -eigFreq j * Real.sin (eigFreq j * s) * ⟪basis j, v⟫_ℝ :=
    funext fun s ↦ (hasDerivAt_inner_basis_modalWavePropagator basis eigFreq v j s).deriv
  rw [hderiv]
  have h1 : HasDerivAt (fun s : ℝ ↦ eigFreq j * s) (eigFreq j) t := by
    simpa using (hasDerivAt_id' t).const_mul (eigFreq j)
  have h2 := ((h1.sin).const_mul (-eigFreq j)).mul_const ⟪basis j, v⟫_ℝ
  rw [h2.deriv, inner_basis_modalWavePropagator]; ring

/-- Exact first time derivative of the wave solution initialized at an eigenmode `φ_j`. -/
theorem hasDerivAt_modalWavePropagator_basis (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (j : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ modalWavePropagator basis eigFreq s (basis j))
      ((-eigFreq j * Real.sin (eigFreq j * t)) • basis j) t := by
  have hfun : (fun s : ℝ ↦ modalWavePropagator basis eigFreq s (basis j)) =
      fun s : ℝ ↦ Real.cos (eigFreq j * s) • basis j :=
    funext fun s ↦ modalWavePropagator_basis basis eigFreq s j
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ eigFreq j * s) (eigFreq j) t := by
    simpa using (hasDerivAt_id' t).const_mul (eigFreq j)
  convert (h1.cos).smul_const (basis j) using 1
  ring_nf

/-- Zero initial velocity `∂_t w(0; φ_j) = 0` on every eigenmode `φ_j`. -/
theorem deriv_modalWavePropagator_basis_zero (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (j : ℕ) :
    deriv (fun s : ℝ ↦ modalWavePropagator basis eigFreq s (basis j)) 0 = 0 := by
  rw [(hasDerivAt_modalWavePropagator_basis basis eigFreq j 0).deriv]; simp

/-- Strong second-order wave equation `∂_t^2 w(t; φ_j) = -λ_j^2 w(t; φ_j)` on every eigenmode. -/
theorem second_deriv_modalWavePropagator_basis (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (j : ℕ) (t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ modalWavePropagator basis eigFreq s (basis j))) t =
      -(eigFreq j) ^ 2 • modalWavePropagator basis eigFreq t (basis j) := by
  have hderiv : deriv (fun s : ℝ ↦ modalWavePropagator basis eigFreq s (basis j)) =
      fun s : ℝ ↦ (-eigFreq j * Real.sin (eigFreq j * s)) • basis j :=
    funext fun s ↦ (hasDerivAt_modalWavePropagator_basis basis eigFreq j s).deriv
  rw [hderiv]
  have h1 : HasDerivAt (fun s : ℝ ↦ eigFreq j * s) (eigFreq j) t := by
    simpa using (hasDerivAt_id' t).const_mul (eigFreq j)
  have h2 := ((h1.sin).const_mul (-eigFreq j)).smul_const (basis j)
  rw [h2.deriv, modalWavePropagator_basis, smul_smul]; congr 1; ring

end ModalWavePropagator

/-! ### 3. Continuous EigenWave Operator and Spectral Theorem -/

section ContinuousEigenWaveOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma intervalIntegrable_waveFilterIntegrand (basis : HilbertBasis ℕ ℝ H)
    (eigFreq : ℕ → ℝ) (N_p : ℕ) (ω : ℝ) (v : H) :
    IntervalIntegrable
      (fun t : ℝ ↦ (Real.cos (ω * t) - 1 / 4) • modalWavePropagator basis eigFreq t v)
      volume 0 (waveHoltzFinalTime N_p ω) := by
  have hcont : Continuous
      (fun t : ℝ ↦ (Real.cos (ω * t) - 1 / 4) • modalWavePropagator basis eigFreq t v) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub continuous_const).smul
      (continuous_modalWavePropagator_apply basis eigFreq v)
  exact hcont.intervalIntegrable 0 (waveHoltzFinalTime N_p ω)

private lemma norm_waveFilter_le (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (N_p : ℕ) (ω : ℝ) (v : H) :
    ‖(2 / waveHoltzFinalTime N_p ω) •
        ∫ t in (0 : ℝ)..waveHoltzFinalTime N_p ω,
          (Real.cos (ω * t) - 1 / 4) • modalWavePropagator basis eigFreq t v‖ ≤
      (5 / 2 : ℝ) * ‖v‖ := by
  set T := waveHoltzFinalTime N_p ω
  by_cases hT : T = 0
  · simp [hT]
  · have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) T,
        ‖(Real.cos (ω * t) - 1 / 4) • modalWavePropagator basis eigFreq t v‖ ≤
          (5 / 4 : ℝ) * ‖v‖ := fun t _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      have hcos : |Real.cos (ω * t) - 1 / 4| ≤ 5 / 4 := by
        have h1 := abs_sub (Real.cos (ω * t)) (1 / 4 : ℝ)
        have h2 := Real.abs_cos_le_one (ω * t)
        have h3 : |(1 / 4 : ℝ)| = 1 / 4 := by norm_num
        linarith
      exact mul_le_mul hcos (norm_modalWavePropagator_apply_le basis eigFreq t v)
        (norm_nonneg _) (by norm_num)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [sub_zero] at hint
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hTpos : 0 < |T| := abs_pos.mpr hT
    calc 2 / |T| * ‖∫ t in (0 : ℝ)..T,
          (Real.cos (ω * t) - 1 / 4) • modalWavePropagator basis eigFreq t v‖
        ≤ 2 / |T| * (5 / 4 * ‖v‖ * |T|) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = (5 / 2 : ℝ) * ‖v‖ := by field_simp; ring

/-- Continuous EigenWave time-filtering operator
`S(ω) v = (2 / T_f) ∫_0^{T_f} (cos(ω t) - 1 / 4) w(t; v) dt`, defined directly via the Bochner
interval integral of the modal wave propagator. -/
noncomputable def continuousEigenWaveOp (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (N_p : ℕ) (ω : ℝ) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (2 / waveHoltzFinalTime N_p ω) •
        ∫ t in (0 : ℝ)..waveHoltzFinalTime N_p ω,
          (Real.cos (ω * t) - 1 / 4) • modalWavePropagator basis eigFreq t v
      map_add' := fun u v ↦ by
        simp only [map_add, smul_add]
        rw [intervalIntegral.integral_add
          (intervalIntegrable_waveFilterIntegrand basis eigFreq N_p ω u)
          (intervalIntegrable_waveFilterIntegrand basis eigFreq N_p ω v), smul_add]
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, map_smul]
        rw [show (fun t : ℝ ↦ (Real.cos (ω * t) - 1 / 4) • r •
            modalWavePropagator basis eigFreq t v) =
            fun t : ℝ ↦ r • (Real.cos (ω * t) - 1 / 4) • modalWavePropagator basis eigFreq t v from
          funext fun t ↦ smul_comm _ r _, intervalIntegral.integral_smul, smul_comm] }
    (5 / 2)
    (norm_waveFilter_le basis eigFreq N_p ω)

/-- Bochner integral evaluation formula for `continuousEigenWaveOp`. -/
theorem continuousEigenWaveOp_apply (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (N_p : ℕ) (ω : ℝ) (v : H) :
    continuousEigenWaveOp basis eigFreq N_p ω v =
      (2 / waveHoltzFinalTime N_p ω) •
        ∫ t in (0 : ℝ)..waveHoltzFinalTime N_p ω,
          (Real.cos (ω * t) - 1 / 4) • modalWavePropagator basis eigFreq t v := by
  rfl

variable [CompleteSpace H]

/-- Diagonal Fourier action `⟪φ_j, S(ω) v⟫ = β(λ_j; ω) ⟪φ_j, v⟫`, proved by commuting the inner
product functional with the Bochner integral. -/
@[simp]
theorem inner_basis_continuousEigenWaveOp (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (N_p : ℕ) (ω : ℝ) (v : H) (j : ℕ) :
    ⟪basis j, continuousEigenWaveOp basis eigFreq N_p ω v⟫_ℝ =
      waveHoltzBeta N_p ω (eigFreq j) * ⟪basis j, v⟫_ℝ := by
  rw [continuousEigenWaveOp_apply, real_inner_smul_right]
  have hcomm := (innerSL ℝ (basis j)).intervalIntegral_comp_comm
    (intervalIntegrable_waveFilterIntegrand basis eigFreq N_p ω v)
  simp only [innerSL_apply_apply] at hcomm
  rw [← hcomm]
  have hcongr :
      (∫ t in (0 : ℝ)..waveHoltzFinalTime N_p ω,
        ⟪basis j, (Real.cos (ω * t) - 1 / 4) • modalWavePropagator basis eigFreq t v⟫_ℝ) =
      (∫ t in (0 : ℝ)..waveHoltzFinalTime N_p ω,
        (Real.cos (ω * t) - 1 / 4) * Real.cos (eigFreq j * t)) * ⟪basis j, v⟫_ℝ := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [real_inner_smul_right, inner_basis_modalWavePropagator, mul_assoc]
  rw [hcongr, ← mul_assoc, ← waveHoltzBeta_eq_integral]

/-- Unconditional modal series expansion `S(ω) v = ∑_j (β(λ_j; ω) ⟪φ_j, v⟫) φ_j`. -/
theorem hasSum_continuousEigenWaveOp (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (N_p : ℕ) (ω : ℝ) (v : H) :
    HasSum (fun j : ℕ ↦ (waveHoltzBeta N_p ω (eigFreq j) * ⟪basis j, v⟫_ℝ) • basis j)
      (continuousEigenWaveOp basis eigFreq N_p ω v) := by
  refine (basis.hasSum_repr (continuousEigenWaveOp basis eigFreq N_p ω v)).congr_fun fun j ↦ ?_
  rw [basis.repr_apply_apply, inner_basis_continuousEigenWaveOp]

/-- Series identity `S(ω) v = ∑' j, (β(λ_j; ω) ⟪φ_j, v⟫) φ_j`. -/
theorem continuousEigenWaveOp_apply_eq_tsum (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (N_p : ℕ) (ω : ℝ) (v : H) :
    continuousEigenWaveOp basis eigFreq N_p ω v =
      ∑' j : ℕ, (waveHoltzBeta N_p ω (eigFreq j) * ⟪basis j, v⟫_ℝ) • basis j :=
  (hasSum_continuousEigenWaveOp basis eigFreq N_p ω v).tsum_eq.symm

/-- Eigenfunction identity `S(ω) φ_j = β(λ_j; ω) φ_j`. -/
@[simp]
theorem continuousEigenWaveOp_basis (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (N_p : ℕ) (ω : ℝ) (j : ℕ) :
    continuousEigenWaveOp basis eigFreq N_p ω (basis j) =
      waveHoltzBeta N_p ω (eigFreq j) • basis j := by
  apply basis.repr.injective
  ext k
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basis.repr_apply_apply,
    inner_basis_continuousEigenWaveOp, basis.repr_self]
  by_cases hkj : k = j
  · subst hkj; simp [basis.orthonormal.1 k]
  · simp [basis.orthonormal.2 hkj, hkj]

/-- Symmetry `⟪S(ω) u, v⟫ = ⟪u, S(ω) v⟫` of the continuous EigenWave operator. -/
theorem inner_continuousEigenWaveOp (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (N_p : ℕ) (ω : ℝ) (u v : H) :
    ⟪continuousEigenWaveOp basis eigFreq N_p ω u, v⟫_ℝ =
      ⟪u, continuousEigenWaveOp basis eigFreq N_p ω v⟫_ℝ := by
  rw [← basis.tsum_inner_mul_inner, ← basis.tsum_inner_mul_inner u]
  refine tsum_congr fun j ↦ ?_
  rw [real_inner_comm (basis j) (continuousEigenWaveOp basis eigFreq N_p ω u),
    inner_basis_continuousEigenWaveOp, inner_basis_continuousEigenWaveOp,
    real_inner_comm (basis j) u]
  ring

/-- `LinearMap.IsSymmetric` form of the symmetry of `continuousEigenWaveOp`. -/
theorem continuousEigenWaveOp_isSymmetric (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (N_p : ℕ) (ω : ℝ) :
    (continuousEigenWaveOp basis eigFreq N_p ω).toLinearMap.IsSymmetric :=
  inner_continuousEigenWaveOp basis eigFreq N_p ω

/-- Sharp contraction bound `‖S(ω)‖ ≤ 1` for every positive integer number of carrier periods. -/
theorem opNorm_continuousEigenWaveOp_le_one (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    {N_p : ℕ} {ω : ℝ} (hN : 0 < N_p) (hω : 0 < ω) :
    ‖continuousEigenWaveOp basis eigFreq N_p ω‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, ← basis.repr.norm_map, ← basis.repr.norm_map v]
  refine lp.norm_mono two_ne_zero fun j ↦ ?_
  rw [basis.repr_apply_apply, basis.repr_apply_apply, inner_basis_continuousEigenWaveOp,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_waveHoltzBeta_le_one hN hω.ne' (eigFreq j))

/-- Spectral characterization of the continuous EigenWave operator: for `N_p > 0` and `ω > 0`,
every eigenmode `φ_j` is an eigenfunction of `S(ω)` with eigenvalue `β(λ_j; ω) ∈ [-1 / 2, 1]`,
and `S(ω)` acts diagonally on modal expansions. -/
theorem theorem_eigenvalues_of_eigenWave_operator (basis : HilbertBasis ℕ ℝ H)
    (eigFreq : ℕ → ℝ) {N_p : ℕ} {ω : ℝ} (hN : 0 < N_p) (hω : 0 < ω) :
    (∀ j : ℕ, continuousEigenWaveOp basis eigFreq N_p ω (basis j) =
        waveHoltzBeta N_p ω (eigFreq j) • basis j) ∧
      (∀ j : ℕ, waveHoltzBeta N_p ω (eigFreq j) ∈ Set.Icc (-(1 / 2) : ℝ) 1) ∧
      (∀ v : H,
        HasSum (fun j : ℕ ↦ (waveHoltzBeta N_p ω (eigFreq j) * ⟪basis j, v⟫_ℝ) • basis j)
          (continuousEigenWaveOp basis eigFreq N_p ω v)) :=
  ⟨continuousEigenWaveOp_basis basis eigFreq N_p ω,
    fun j ↦ waveHoltzBeta_mem_Icc hN hω.ne' (eigFreq j),
    hasSum_continuousEigenWaveOp basis eigFreq N_p ω⟩

end ContinuousEigenWaveOp

/-! ### 4. Power Iteration and Rayleigh Quotient Recovery -/

section PowerIteration

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unnormalized `k`-th power iterate `S^k v0`. -/
noncomputable def eigenWavePowerIterate (S : H →L[ℝ] H) (v0 : H) (k : ℕ) : H :=
  (S ^ k) v0

/-- Definitional expansion of `eigenWavePowerIterate`. -/
theorem eigenWavePowerIterate_def (S : H →L[ℝ] H) (v0 : H) (k : ℕ) :
    eigenWavePowerIterate S v0 k = (S ^ k) v0 := by
  rfl

/-- Normalized `k`-th power iterate `‖S^k v0‖⁻¹ • S^k v0`. -/
noncomputable def eigenWaveNormalizedIterate (S : H →L[ℝ] H) (v0 : H) (k : ℕ) : H :=
  ‖(S ^ k) v0‖⁻¹ • (S ^ k) v0

/-- Definitional expansion of `eigenWaveNormalizedIterate`. -/
theorem eigenWaveNormalizedIterate_def (S : H →L[ℝ] H) (v0 : H) (k : ℕ) :
    eigenWaveNormalizedIterate S v0 k = ‖(S ^ k) v0‖⁻¹ • (S ^ k) v0 := by
  rfl

/-- Rayleigh quotient `⟪S v, v⟫` estimating an eigenvalue of `S` for a unit vector `v`. -/
noncomputable def eigenWaveRayleighBeta (S : H →L[ℝ] H) (v : H) : ℝ :=
  ⟪S v, v⟫_ℝ

/-- Definitional expansion of `eigenWaveRayleighBeta`. -/
theorem eigenWaveRayleighBeta_def (S : H →L[ℝ] H) (v : H) :
    eigenWaveRayleighBeta S v = ⟪S v, v⟫_ℝ := by
  rfl

/-- Exact Rayleigh quotient recovery of the eigenfrequency `λ ≥ 0` from a normalized eigenfunction
`φ` satisfying `L φ = -λ^2 φ` for an unbounded linear operator `L`. -/
theorem rayleigh_eigenfrequency_recovery {L : H →ₗ.[ℝ] H} {φ : L.domain} {lam : ℝ}
    (hlam : 0 ≤ lam) (hnorm : ‖(φ : H)‖ = 1) (heig : L φ = -(lam ^ 2) • (φ : H)) :
    Real.sqrt ⟪(φ : H), -(L φ)⟫_ℝ = lam := by
  rw [heig, ← neg_smul, neg_neg, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow,
    mul_one, Real.sqrt_sq hlam]

variable [CompleteSpace H]

/-- Exact Rayleigh quotient evaluation `⟪S(ω) φ_j, φ_j⟫ = β(λ_j; ω)` on each eigenmode. -/
@[simp]
theorem eigenWaveRayleighBeta_basis (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (N_p : ℕ) (ω : ℝ) (j : ℕ) :
    eigenWaveRayleighBeta (continuousEigenWaveOp basis eigFreq N_p ω) (basis j) =
      waveHoltzBeta N_p ω (eigFreq j) := by
  rw [eigenWaveRayleighBeta_def, continuousEigenWaveOp_basis, real_inner_smul_left,
    real_inner_self_eq_norm_sq, basis.orthonormal.1 j, one_pow, mul_one]

/-- Modal coordinate action of powers of the continuous EigenWave operator:
`⟪φ_j, S(ω)^k v0⟫ = β(λ_j; ω)^k ⟪φ_j, v0⟫`. -/
theorem inner_basis_continuousEigenWaveOp_pow (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (N_p : ℕ) (ω : ℝ) (v0 : H) (j k : ℕ) :
    ⟪basis j, (continuousEigenWaveOp basis eigFreq N_p ω ^ k) v0⟫_ℝ =
      waveHoltzBeta N_p ω (eigFreq j) ^ k * ⟪basis j, v0⟫_ℝ := by
  induction k with
  | zero =>
    simp [ContinuousLinearMap.one_def]
  | succ k ih =>
    rw [pow_succ']
    change ⟪basis j, continuousEigenWaveOp basis eigFreq N_p ω
      ((continuousEigenWaveOp basis eigFreq N_p ω ^ k) v0)⟫_ℝ = _
    rw [inner_basis_continuousEigenWaveOp, ih, ← mul_assoc, pow_succ']

private lemma sign_mul_abs_eq_self (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

private lemma abs_sign_eq_one {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> simp [h]

private lemma powerIterate_orthogonal_decomp (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (N_p : ℕ) (ω : ℝ) (v0 : H) (j₀ k : ℕ) :
    let S := continuousEigenWaveOp basis eigFreq N_p ω
    let β₀ := waveHoltzBeta N_p ω (eigFreq j₀)
    let c₀ := ⟪basis j₀, v0⟫_ℝ
    let e := (S ^ k) v0 - (β₀ ^ k * c₀) • basis j₀
    ⟪basis j₀, e⟫_ℝ = 0 ∧ ‖(S ^ k) v0‖ ^ 2 = (|β₀| ^ k * |c₀|) ^ 2 + ‖e‖ ^ 2 := by
  intro S β₀ c₀ e
  set p := (β₀ ^ k * c₀) • basis j₀
  have horth : ⟪basis j₀, e⟫_ℝ = 0 := by
    simp only [e, inner_sub_right, real_inner_smul_right, inner_basis_continuousEigenWaveOp_pow,
      real_inner_self_eq_norm_sq, basis.orthonormal.1 j₀, one_pow, mul_one, sub_self, S, β₀, c₀]
  have hpe : ⟪p, e⟫_ℝ = 0 := by simp only [p, real_inner_smul_left, horth, mul_zero]
  have hpyth : ‖(S ^ k) v0‖ ^ 2 = ‖p‖ ^ 2 + ‖e‖ ^ 2 := by
    rw [show (S ^ k) v0 = p + e by simp [e, p], norm_add_sq_real, hpe, mul_zero, add_zero]
  have hp : ‖p‖ = |β₀| ^ k * |c₀| := by
    simp only [p, norm_smul, Real.norm_eq_abs, basis.orthonormal.1 j₀, mul_one, abs_mul, abs_pow]
  exact ⟨horth, by rw [hpyth, hp]⟩

private lemma powerIterate_tail_div_le (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (N_p : ℕ) (ω : ℝ) (v0 : H) {j₀ : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hβ₀ : waveHoltzBeta N_p ω (eigFreq j₀) ≠ 0) (hc₀ : ⟪basis j₀, v0⟫_ℝ ≠ 0)
    (hgap : ∀ j ≠ j₀,
      |waveHoltzBeta N_p ω (eigFreq j)| ≤ r * |waveHoltzBeta N_p ω (eigFreq j₀)|) (k : ℕ) :
    ‖(continuousEigenWaveOp basis eigFreq N_p ω ^ k) v0 -
        (waveHoltzBeta N_p ω (eigFreq j₀) ^ k * ⟪basis j₀, v0⟫_ℝ) • basis j₀‖ /
      (|waveHoltzBeta N_p ω (eigFreq j₀)| ^ k * |⟪basis j₀, v0⟫_ℝ|) ≤
      (‖v0‖ / |⟪basis j₀, v0⟫_ℝ|) * r ^ k := by
  set S := continuousEigenWaveOp basis eigFreq N_p ω
  set β₀ := waveHoltzBeta N_p ω (eigFreq j₀)
  set c₀ := ⟪basis j₀, v0⟫_ℝ
  set e := (S ^ k) v0 - (β₀ ^ k * c₀) • basis j₀
  have hfac : 0 ≤ r ^ k * |β₀| ^ k := by positivity
  have ha_pos : 0 < |β₀| ^ k * |c₀| := mul_pos (pow_pos (abs_pos.mpr hβ₀) k) (abs_pos.mpr hc₀)
  have htail : ‖e‖ ≤ r ^ k * |β₀| ^ k * ‖v0‖ := by
    rw [← basis.repr.norm_map e, ← basis.repr.norm_map v0]
    calc ‖basis.repr e‖
        ≤ ‖(r ^ k * |β₀| ^ k) • basis.repr v0‖ := by
          refine lp.norm_mono two_ne_zero fun j ↦ ?_
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basis.repr_apply_apply,
            basis.repr_apply_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg hfac]
          by_cases hj : j = j₀
          · subst hj
            have h0 : ⟪basis j, e⟫_ℝ = 0 :=
              (powerIterate_orthogonal_decomp basis eigFreq N_p ω v0 j k).1
            rw [h0, abs_zero]; positivity
          · have hej : ⟪basis j, e⟫_ℝ =
                waveHoltzBeta N_p ω (eigFreq j) ^ k * ⟪basis j, v0⟫_ℝ := by
              simp only [e, inner_sub_right, real_inner_smul_right,
                inner_basis_continuousEigenWaveOp_pow, basis.orthonormal.2 hj, mul_zero,
                sub_zero, S]
            rw [hej, abs_mul, abs_pow]
            have hpow : |waveHoltzBeta N_p ω (eigFreq j)| ^ k ≤ r ^ k * |β₀| ^ k :=
              (pow_le_pow_left₀ (abs_nonneg _) (hgap j hj) k).trans_eq (mul_pow r |β₀| k)
            exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
      _ = r ^ k * |β₀| ^ k * ‖basis.repr v0‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hfac]
  calc ‖e‖ / (|β₀| ^ k * |c₀|)
      ≤ (r ^ k * |β₀| ^ k * ‖v0‖) / (|β₀| ^ k * |c₀|) :=
        div_le_div_of_nonneg_right htail ha_pos.le
    _ = (‖v0‖ / |c₀|) * r ^ k := by
        have hβk : |β₀| ^ k ≠ 0 := pow_ne_zero k (abs_ne_zero.mpr hβ₀)
        have hc : |c₀| ≠ 0 := abs_ne_zero.mpr hc₀
        field_simp

/-- Nonvanishing of every power iterate `S(ω)^k v0` when the dominant eigenmode `j₀` has nonzero
eigenvalue `β(λ_{j₀}; ω) ≠ 0` and nonzero initial component `⟪φ_{j₀}, v0⟫ ≠ 0`. -/
theorem eigenWavePowerIterate_norm_ne_zero (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (N_p : ℕ) (ω : ℝ) (v0 : H) {j₀ : ℕ}
    (hβ₀ : waveHoltzBeta N_p ω (eigFreq j₀) ≠ 0) (hc₀ : ⟪basis j₀, v0⟫_ℝ ≠ 0) (k : ℕ) :
    ‖eigenWavePowerIterate (continuousEigenWaveOp basis eigFreq N_p ω) v0 k‖ ≠ 0 := by
  have hpyth := (powerIterate_orthogonal_decomp basis eigFreq N_p ω v0 j₀ k).2
  have ha : 0 < |waveHoltzBeta N_p ω (eigFreq j₀)| ^ k * |⟪basis j₀, v0⟫_ℝ| :=
    mul_pos (pow_pos (abs_pos.mpr hβ₀) k) (abs_pos.mpr hc₀)
  exact sq_pos_iff.mp (by rw [eigenWavePowerIterate_def, hpyth]; positivity)

/-- Explicit geometric convergence bound for normalized power iterates toward the signed dominant
eigenmode `((sign β₀)^k * sign c₀) • φ_{j₀}`. -/
theorem eigenWaveNormalizedIterate_dist_le (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    (N_p : ℕ) (ω : ℝ) (v0 : H) {j₀ : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hβ₀ : waveHoltzBeta N_p ω (eigFreq j₀) ≠ 0) (hc₀ : ⟪basis j₀, v0⟫_ℝ ≠ 0)
    (hgap : ∀ j ≠ j₀,
      |waveHoltzBeta N_p ω (eigFreq j)| ≤ r * |waveHoltzBeta N_p ω (eigFreq j₀)|) (k : ℕ) :
    let S := continuousEigenWaveOp basis eigFreq N_p ω
    let β₀ := waveHoltzBeta N_p ω (eigFreq j₀)
    let c₀ := ⟪basis j₀, v0⟫_ℝ
    ‖eigenWaveNormalizedIterate S v0 k -
        ((Real.sign β₀) ^ k * Real.sign c₀) • basis j₀‖ ≤
      (‖v0‖ / |c₀|) * r ^ k := by
  intro S β₀ c₀
  have hβ₀' : β₀ ≠ 0 := hβ₀
  have hc₀' : c₀ ≠ 0 := hc₀
  set u := (S ^ k) v0
  set a := |β₀| ^ k * |c₀|
  set σ := (Real.sign β₀) ^ k * Real.sign c₀
  set q := σ • basis j₀
  set e := u - (β₀ ^ k * c₀) • basis j₀
  have ha_pos : 0 < a := mul_pos (pow_pos (abs_pos.mpr hβ₀') k) (abs_pos.mpr hc₀')
  have hσ_abs : |σ| = 1 := by
    rw [show σ = (Real.sign β₀) ^ k * Real.sign c₀ from rfl, abs_mul, abs_pow,
      abs_sign_eq_one hβ₀', abs_sign_eq_one hc₀', one_pow, mul_one]
  have hq_norm : ‖q‖ = 1 := by
    rw [show q = σ • basis j₀ from rfl, norm_smul, Real.norm_eq_abs, hσ_abs,
      basis.orthonormal.1 j₀, mul_one]
  have haσ : a * σ = β₀ ^ k * c₀ := by
    calc a * σ = (Real.sign β₀ * |β₀|) ^ k * (Real.sign c₀ * |c₀|) := by
          simp only [a, σ]; rw [mul_pow]; ring
      _ = β₀ ^ k * c₀ := by rw [sign_mul_abs_eq_self, sign_mul_abs_eq_self]
  obtain ⟨horth_b, hpyth⟩ := powerIterate_orthogonal_decomp basis eigFreq N_p ω v0 j₀ k
  change ⟪basis j₀, e⟫_ℝ = 0 at horth_b
  change ‖u‖ ^ 2 = a ^ 2 + ‖e‖ ^ 2 at hpyth
  have horth_qe : ⟪q, e⟫_ℝ = 0 := by rw [show q = σ • basis j₀ from rfl, real_inner_smul_left,
    horth_b, mul_zero]
  have hu_ge_a : a ≤ ‖u‖ :=
    (sq_le_sq₀ ha_pos.le (norm_nonneg u)).mp (by linarith [sq_nonneg ‖e‖])
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le ha_pos hu_ge_a
  have hdecomp : ‖u‖⁻¹ • u - q = (a * ‖u‖⁻¹ - 1) • q + ‖u‖⁻¹ • e := by
    have hu_eq : u = a • q + e := by simp only [q, smul_smul, haσ, e, add_sub_cancel]
    calc ‖u‖⁻¹ • u - q = ‖u‖⁻¹ • (a • q + e) - q := by nth_rw 2 [hu_eq]
      _ = (a * ‖u‖⁻¹ - 1) • q + ‖u‖⁻¹ • e := by
          rw [smul_add, smul_smul, mul_comm ‖u‖⁻¹ a, sub_smul, one_smul, sub_add_eq_add_sub,
            add_sub_right_comm]
  have hsq_err : ‖‖u‖⁻¹ • u - q‖ ^ 2 ≤ (‖e‖ / a) ^ 2 := by
    rw [hdecomp, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, horth_qe,
      mul_zero, mul_zero, mul_zero, add_zero, norm_smul (a * ‖u‖⁻¹ - 1) q, hq_norm, mul_one,
      norm_smul ‖u‖⁻¹ e, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      abs_of_pos (inv_pos.mpr hu_pos)]
    have h2 : (a * ‖u‖⁻¹ - 1) ^ 2 + (‖u‖⁻¹ * ‖e‖) ^ 2 = 2 * (‖u‖ - a) / ‖u‖ := by
      have hne : ‖u‖ ≠ 0 := hu_pos.ne'
      field_simp; linarith
    have hnum : ‖u‖ - a = ‖e‖ ^ 2 / (‖u‖ + a) := by
      have hne : ‖u‖ + a ≠ 0 := by linarith
      field_simp; linarith
    have hdiv : 2 * (‖e‖ ^ 2 / (‖u‖ + a)) / ‖u‖ = 2 * ‖e‖ ^ 2 / ((‖u‖ + a) * ‖u‖) := by
      have h1 : ‖u‖ + a ≠ 0 := by linarith
      have h2' : ‖u‖ ≠ 0 := hu_pos.ne'
      field_simp
    rw [h2, hnum, hdiv, div_pow, div_le_div_iff₀ (by positivity) (sq_pos_of_pos ha_pos)]
    have hmul : 2 * a ^ 2 ≤ (‖u‖ + a) * ‖u‖ := by nlinarith
    have hstep := mul_le_mul_of_nonneg_left hmul (sq_nonneg ‖e‖)
    linarith
  have herr_le : ‖‖u‖⁻¹ • u - q‖ ≤ ‖e‖ / a :=
    (sq_le_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg e) ha_pos.le)).mp hsq_err
  exact herr_le.trans (powerIterate_tail_div_le basis eigFreq N_p ω v0 hr0 hβ₀ hc₀ hgap k)

/-- Explicit quadratic-rate convergence bound `O(r^(2k))` for the Rayleigh quotients of the
normalized power iterates. -/
theorem eigenWaveRayleighBeta_dist_le (basis : HilbertBasis ℕ ℝ H) (eigFreq : ℕ → ℝ)
    {N_p : ℕ} {ω : ℝ} (hN : 0 < N_p) (hω : 0 < ω) (v0 : H) {j₀ : ℕ} {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (hβ₀ : waveHoltzBeta N_p ω (eigFreq j₀) ≠ 0)
    (hc₀ : ⟪basis j₀, v0⟫_ℝ ≠ 0)
    (hgap : ∀ j ≠ j₀,
      |waveHoltzBeta N_p ω (eigFreq j)| ≤ r * |waveHoltzBeta N_p ω (eigFreq j₀)|) (k : ℕ) :
    let S := continuousEigenWaveOp basis eigFreq N_p ω
    let β₀ := waveHoltzBeta N_p ω (eigFreq j₀)
    let c₀ := ⟪basis j₀, v0⟫_ℝ
    |eigenWaveRayleighBeta S (eigenWaveNormalizedIterate S v0 k) - β₀| ≤
      2 * (‖v0‖ / |c₀|) ^ 2 * r ^ (2 * k) := by
  intro S β₀ c₀
  have hβ₀' : β₀ ≠ 0 := hβ₀
  have hc₀' : c₀ ≠ 0 := hc₀
  set u := (S ^ k) v0
  set p := (β₀ ^ k * c₀) • basis j₀
  set e := u - p
  set a := |β₀| ^ k * |c₀|
  have ha_pos : 0 < a := mul_pos (pow_pos (abs_pos.mpr hβ₀') k) (abs_pos.mpr hc₀')
  obtain ⟨horth_b, hpyth⟩ := powerIterate_orthogonal_decomp basis eigFreq N_p ω v0 j₀ k
  change ⟪basis j₀, e⟫_ℝ = 0 at horth_b
  change ‖u‖ ^ 2 = a ^ 2 + ‖e‖ ^ 2 at hpyth
  have hu_ge_a : a ≤ ‖u‖ :=
    (sq_le_sq₀ ha_pos.le (norm_nonneg u)).mp (by linarith [sq_nonneg ‖e‖])
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le ha_pos hu_ge_a
  have hpe : ⟪p, e⟫_ℝ = 0 := by rw [show p = (β₀ ^ k * c₀) • basis j₀ from rfl,
    real_inner_smul_left, horth_b, mul_zero]
  have hSp : S p = β₀ • p := by
    simp only [p, map_smul, continuousEigenWaveOp_basis, smul_smul, mul_comm, S, β₀]
  have hSpe : ⟪S p, e⟫_ℝ = 0 := by rw [hSp, real_inner_smul_left, hpe, mul_zero]
  have hSep : ⟪S e, p⟫_ℝ = 0 := by
    rw [inner_continuousEigenWaveOp, hSp, real_inner_smul_right, real_inner_comm, hpe, mul_zero]
  have hu_eq : u = p + e := by simp [e]
  have hdiff : ⟪S u, u⟫_ℝ - β₀ * ‖u‖ ^ 2 = ⟪S e, e⟫_ℝ - β₀ * ‖e‖ ^ 2 := by
    have hSuu : ⟪S u, u⟫_ℝ = β₀ * ‖p‖ ^ 2 + ⟪S e, e⟫_ℝ := by
      conv_lhs => rw [hu_eq]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, hSpe, hSep, add_zero,
        zero_add, hSp, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hnorm_u : ‖u‖ ^ 2 = ‖p‖ ^ 2 + ‖e‖ ^ 2 := by
      conv_lhs => rw [hu_eq]
      rw [norm_add_sq_real, hpe, mul_zero, add_zero]
    rw [hSuu, hnorm_u]; ring
  have hrayleigh : eigenWaveRayleighBeta S (eigenWaveNormalizedIterate S v0 k) - β₀ =
      (⟪S e, e⟫_ℝ - β₀ * ‖e‖ ^ 2) / ‖u‖ ^ 2 := by
    change ⟪S (‖u‖⁻¹ • u), ‖u‖⁻¹ • u⟫_ℝ - β₀ = (⟪S e, e⟫_ℝ - β₀ * ‖e‖ ^ 2) / ‖u‖ ^ 2
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← hdiff]
    have hne : ‖u‖ ≠ 0 := hu_pos.ne'
    field_simp
  have hSe_norm : ‖S e‖ ≤ |β₀| * ‖e‖ := by
    have hrβ : 0 ≤ r * |β₀| := mul_nonneg hr.1 (abs_nonneg _)
    calc ‖S e‖ = ‖basis.repr (S e)‖ := (basis.repr.norm_map _).symm
      _ ≤ ‖(r * |β₀|) • basis.repr e‖ := by
          refine lp.norm_mono two_ne_zero fun j ↦ ?_
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basis.repr_apply_apply,
            basis.repr_apply_apply, inner_basis_continuousEigenWaveOp, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hrβ]
          by_cases hj : j = j₀
          · subst hj; rw [horth_b, abs_zero, mul_zero, mul_zero]
          · exact mul_le_mul_of_nonneg_right (hgap j hj) (abs_nonneg _)
      _ = r * |β₀| * ‖e‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hrβ, basis.repr.norm_map]
      _ ≤ |β₀| * ‖e‖ :=
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hr.2.le (abs_nonneg β₀)) (norm_nonneg e)).trans_eq
            (by ring)
  have hnum_le : |⟪S e, e⟫_ℝ - β₀ * ‖e‖ ^ 2| ≤ 2 * |β₀| * ‖e‖ ^ 2 := by
    have h1 : |⟪S e, e⟫_ℝ| ≤ |β₀| * ‖e‖ ^ 2 :=
      (abs_real_inner_le_norm (S e) e).trans
        ((mul_le_mul_of_nonneg_right hSe_norm (norm_nonneg e)).trans_eq (by ring))
    have h2 : |β₀ * ‖e‖ ^ 2| = |β₀| * ‖e‖ ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖e‖)]
    linarith [abs_sub (⟪S e, e⟫_ℝ) (β₀ * ‖e‖ ^ 2)]
  have hβ_le : |β₀| ≤ 1 := abs_waveHoltzBeta_le_one hN hω.ne' (eigFreq j₀)
  have hratio_sq : (‖e‖ / a) ^ 2 ≤ (‖v0‖ / |c₀|) ^ 2 * r ^ (2 * k) := by
    have hratio : ‖e‖ / a ≤ (‖v0‖ / |c₀|) * r ^ k :=
      powerIterate_tail_div_le basis eigFreq N_p ω v0 hr.1 hβ₀ hc₀ hgap k
    exact (pow_le_pow_left₀ (div_nonneg (norm_nonneg e) ha_pos.le) hratio 2).trans_eq
      (by rw [mul_pow, ← pow_mul, mul_comm k 2])
  rw [hrayleigh, abs_div, abs_of_pos (sq_pos_of_pos hu_pos)]
  calc |⟪S e, e⟫_ℝ - β₀ * ‖e‖ ^ 2| / ‖u‖ ^ 2
      ≤ (2 * |β₀| * ‖e‖ ^ 2) / a ^ 2 :=
        (div_le_div_of_nonneg_right hnum_le (sq_nonneg ‖u‖)).trans
          (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha_pos)
            (pow_le_pow_left₀ ha_pos.le hu_ge_a 2))
    _ = 2 * |β₀| * (‖e‖ / a) ^ 2 := by rw [div_pow]; ring
    _ ≤ 2 * 1 * ((‖v0‖ / |c₀|) ^ 2 * r ^ (2 * k)) :=
        mul_le_mul (by linarith) hratio_sq (sq_nonneg _) (by norm_num)
    _ = 2 * (‖v0‖ / |c₀|) ^ 2 * r ^ (2 * k) := by ring

/-- Power iteration convergence theorem for the continuous EigenWave operator: for an isolated
dominant eigenvalue `β₀ = β(λ_{j₀}; ω) ≠ 0` with spectral gap ratio `r ∈ [0, 1)` and nonzero
initial modal component `c₀ = ⟪φ_{j₀}, v0⟫ ≠ 0`, every iterate is nonzero, the normalized iterates
converge geometrically to `± φ_{j₀}` at rate `O(r^k)`, and the Rayleigh quotients converge
quadratically to `β₀` at rate `O(r^(2k))`. -/
theorem theorem_eigenWave_powerIteration_convergence (basis : HilbertBasis ℕ ℝ H)
    (eigFreq : ℕ → ℝ) {N_p : ℕ} {ω : ℝ} (hN : 0 < N_p) (hω : 0 < ω) (v0 : H) {j₀ : ℕ} {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (hβ₀ : waveHoltzBeta N_p ω (eigFreq j₀) ≠ 0)
    (hc₀ : ⟪basis j₀, v0⟫_ℝ ≠ 0)
    (hgap : ∀ j ≠ j₀,
      |waveHoltzBeta N_p ω (eigFreq j)| ≤ r * |waveHoltzBeta N_p ω (eigFreq j₀)|) :
    let S := continuousEigenWaveOp basis eigFreq N_p ω
    let β₀ := waveHoltzBeta N_p ω (eigFreq j₀)
    let c₀ := ⟪basis j₀, v0⟫_ℝ
    (∀ k : ℕ, ‖eigenWavePowerIterate S v0 k‖ ≠ 0) ∧
      (∀ k : ℕ,
        ‖eigenWaveNormalizedIterate S v0 k -
            ((Real.sign β₀) ^ k * Real.sign c₀) • basis j₀‖ ≤
          (‖v0‖ / |c₀|) * r ^ k) ∧
      Tendsto
        (fun k : ℕ ↦
          ‖eigenWaveNormalizedIterate S v0 k -
            ((Real.sign β₀) ^ k * Real.sign c₀) • basis j₀‖)
        atTop (𝓝 0) ∧
      (∀ k : ℕ,
        |eigenWaveRayleighBeta S (eigenWaveNormalizedIterate S v0 k) - β₀| ≤
          2 * (‖v0‖ / |c₀|) ^ 2 * r ^ (2 * k)) ∧
      Tendsto
        (fun k : ℕ ↦ eigenWaveRayleighBeta S (eigenWaveNormalizedIterate S v0 k))
        atTop (𝓝 β₀) := by
  intro S β₀ c₀
  have hpow0 : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2
  have hvec_bound := eigenWaveNormalizedIterate_dist_le basis eigFreq N_p ω v0 hr.1 hβ₀ hc₀ hgap
  have hvec_lim : Tendsto
      (fun k : ℕ ↦
        ‖eigenWaveNormalizedIterate S v0 k - ((Real.sign β₀) ^ k * Real.sign c₀) • basis j₀‖)
      atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ norm_nonneg _) hvec_bound
      (by simpa [mul_zero] using hpow0.const_mul (‖v0‖ / |c₀|))
  have hray_bound := eigenWaveRayleighBeta_dist_le basis eigFreq hN hω v0 hr hβ₀ hc₀ hgap
  have hray_lim : Tendsto
      (fun k : ℕ ↦ eigenWaveRayleighBeta S (eigenWaveNormalizedIterate S v0 k))
      atTop (𝓝 β₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow2 : Tendsto (fun k : ℕ ↦ r ^ (2 * k)) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) (by nlinarith [hr.1, hr.2])
      simpa [← pow_mul] using h
    exact squeeze_zero (fun k ↦ norm_nonneg _)
      (fun k ↦ by simpa [Real.norm_eq_abs] using hray_bound k)
      (by simpa [mul_zero] using hpow2.const_mul (2 * (‖v0‖ / |c₀|) ^ 2))
  exact ⟨eigenWavePowerIterate_norm_ne_zero basis eigFreq N_p ω v0 hβ₀ hc₀,
    hvec_bound, hvec_lim, hray_bound, hray_lim⟩

end PowerIteration

/-! ### 5. Concrete PDE Realization on the Unit Square Dirichlet Laplacian -/

section ConcretePDERealization

/-- The open unit square `(0, 1)^2` as an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable abbrev unitSquareOpens :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.PDE.openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))

private lemma dirichletLaplacianL2_eigenmode_of_w1p0
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Ω : TopologicalSpace.Opens E)
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (κ : ℕ → ℝ) (hκ_pos : ∀ j, 0 < κ j)
    (u : ℕ → TauCeti.W1p0 volume Ω 2)
    (hu_val : ∀ k, TauCeti.W1p.value (u k : TauCeti.W1p volume Ω 2) = basis k)
    (hu_eig : ∀ (k : ℕ) (v : TauCeti.W1p0 volume Ω 2),
      ⟪TauCeti.W1p.gradient (u k : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        κ k * ⟪TauCeti.W1p.value (u k : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)⟫_ℝ) (j : ℕ) :
    let eigFreq : ℕ → ℝ := fun i ↦ Real.sqrt (κ i)
    ∃ hmem : basis j ∈ (TauCeti.PDE.dirichletLaplacianL2 Ω).domain,
      TauCeti.PDE.dirichletLaplacianL2 Ω ⟨basis j, hmem⟩ = -(eigFreq j ^ 2) • basis j ∧
      Real.sqrt ⟪basis j, -(TauCeti.PDE.dirichletLaplacianL2 Ω ⟨basis j, hmem⟩)⟫_ℝ = eigFreq j ∧
      ∀ t : ℝ, ∃ hmem_t : modalWavePropagator basis eigFreq t (basis j) ∈
          (TauCeti.PDE.dirichletLaplacianL2 Ω).domain,
        deriv (deriv (fun s : ℝ ↦ modalWavePropagator basis eigFreq s (basis j))) t =
          TauCeti.PDE.dirichletLaplacianL2 Ω
            ⟨modalWavePropagator basis eigFreq t (basis j), hmem_t⟩ := by
  intro eigFreq
  have hres := TauCeti.PDE.dirichletResolventL2_basis Ω one_pos hu_val hu_eig j
  have h1κ : 1 + κ j ≠ 0 := (by linarith [hκ_pos j] : 0 < 1 + κ j).ne'
  have hpre : TauCeti.PDE.dirichletResolventL2 Ω one_pos ((1 + κ j) • basis j) = basis j := by
    rw [map_smul, hres, smul_smul, mul_inv_cancel₀ h1κ, one_smul]
  have hmem : basis j ∈ (TauCeti.PDE.dirichletLaplacianL2 Ω).domain :=
    hpre ▸ TauCeti.PDE.dirichletResolventL2_mem_domain Ω ((1 + κ j) • basis j)
  have hLap : TauCeti.PDE.dirichletLaplacianL2 Ω ⟨basis j, hmem⟩ = -(eigFreq j ^ 2) • basis j := by
    rw [TauCeti.PDE.dirichletLaplacianL2_def Ω hpre, add_smul, one_smul, sub_add_cancel_left,
      neg_smul, Real.sq_sqrt (hκ_pos j).le]
  have hmem_t : ∀ t : ℝ, modalWavePropagator basis eigFreq t (basis j) ∈
      (TauCeti.PDE.dirichletLaplacianL2 Ω).domain := fun t ↦ by
    rw [modalWavePropagator_basis]
    exact (TauCeti.PDE.dirichletLaplacianL2 Ω).domain.smul_mem
      (Real.cos (eigFreq j * t)) hmem
  refine ⟨hmem, hLap,
    rayleigh_eigenfrequency_recovery (Real.sqrt_nonneg _) (basis.orthonormal.1 j) hLap,
    fun t ↦ ⟨hmem_t t, ?_⟩⟩
  have hsub : (⟨modalWavePropagator basis eigFreq t (basis j), hmem_t t⟩ :
      (TauCeti.PDE.dirichletLaplacianL2 Ω).domain) =
      Real.cos (eigFreq j * t) • (⟨basis j, hmem⟩ :
        (TauCeti.PDE.dirichletLaplacianL2 Ω).domain) :=
    Subtype.ext (modalWavePropagator_basis basis eigFreq t j)
  rw [second_deriv_modalWavePropagator_basis, hsub,
    (TauCeti.PDE.dirichletLaplacianL2 Ω).map_smul, hLap,
    modalWavePropagator_basis, smul_smul, smul_smul, mul_comm]

private lemma unitSquare_dirichletEigenvalue_eq (k : Fin 2 → ℕ) :
    TauCeti.PDE.openBoxDirichletEigenvalue (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) k =
      (((k 0 + 1 : ℕ) : ℝ) ^ 2 + ((k 1 + 1 : ℕ) : ℝ) ^ 2) * Real.pi ^ 2 := by
  rw [TauCeti.PDE.openBoxDirichletEigenvalue_def, Fin.sum_univ_two]
  simp only [sub_zero, div_one]
  ring

private lemma unitSquare_dirichletEigenvalue_zero :
    TauCeti.PDE.openBoxDirichletEigenvalue (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) 0 =
      2 * Real.pi ^ 2 := by
  rw [unitSquare_dirichletEigenvalue_eq]; simp; ring

private lemma unitSquare_dirichletEigenvalue_ge_five {k : Fin 2 → ℕ} (hk : k ≠ 0) :
    5 * Real.pi ^ 2 ≤
      TauCeti.PDE.openBoxDirichletEigenvalue (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) k := by
  rw [unitSquare_dirichletEigenvalue_eq]
  have hne : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hk; ext i; fin_cases i
    · exact h.1
    · exact h.2
  have h5 : (5 : ℝ) ≤ ((k 0 + 1 : ℕ) : ℝ) ^ 2 + ((k 1 + 1 : ℕ) : ℝ) ^ 2 := by
    rcases hne with h0 | h1
    · have h0' : (2 : ℝ) ≤ ((k 0 + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.pos_of_ne_zero h0)
      have h1' : (1 : ℝ) ≤ ((k 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (k 1)
      nlinarith
    · have h0' : (1 : ℝ) ≤ ((k 0 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (k 0)
      have h1' : (2 : ℝ) ≤ ((k 1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.pos_of_ne_zero h1)
      nlinarith
  exact mul_le_mul_of_nonneg_right h5 (sq_nonneg Real.pi)

/-- Full intended-domain PDE realization of the continuous EigenWave theory on the open unit square
`Ω = (0, 1)^2` with the unbounded self-adjoint Dirichlet Laplacian
`TauCeti.PDE.dirichletLaplacianL2`: there exists a complete `L²(Ω)` orthonormal eigenbasis `(φ_j)`
with nondecreasing strictly positive eigenfrequencies `(λ_j)` starting at `λ_0 = √2 π` such that
every `φ_j` belongs to the operator domain, satisfies `Δ_{D,2} φ_j = -λ_j^2 φ_j`, generates a
strong solution of the wave PDE `∂_t^2 w = Δ_{D,2} w`, is an exact eigenfunction of
`continuousEigenWaveOp` with eigenvalue `β(λ_j; ω) ∈ [-1 / 2, 1]` and exact Rayleigh recovery
`√⟪φ_j, -Δ_{D,2} φ_j⟫ = λ_j`, and when targeting the principal frequency `ω = λ_0` exhibits a
uniform spectral gap `≤ 1 / 2` guaranteeing geometric power-iteration convergence for every initial
datum with `⟪φ_0, v0⟫ ≠ 0`. -/
theorem exists_unitSquare_dirichletLaplacian_eigenWave :
    ∃ (basis : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))))))
      (eigFreq : ℕ → ℝ),
      Monotone eigFreq ∧
      (∀ j : ℕ, 0 < eigFreq j) ∧
      eigFreq 0 = Real.sqrt 2 * Real.pi ∧
      (∀ j : ℕ, ∃ hmem : basis j ∈ (TauCeti.PDE.dirichletLaplacianL2 unitSquareOpens).domain,
        TauCeti.PDE.dirichletLaplacianL2 unitSquareOpens ⟨basis j, hmem⟩ =
          -(eigFreq j ^ 2) • basis j ∧
        Real.sqrt ⟪basis j,
            -(TauCeti.PDE.dirichletLaplacianL2 unitSquareOpens ⟨basis j, hmem⟩)⟫_ℝ = eigFreq j ∧
        (∀ t : ℝ, ∃ hmem_t : modalWavePropagator basis eigFreq t (basis j) ∈
            (TauCeti.PDE.dirichletLaplacianL2 unitSquareOpens).domain,
          deriv (deriv (fun s : ℝ ↦ modalWavePropagator basis eigFreq s (basis j))) t =
            TauCeti.PDE.dirichletLaplacianL2 unitSquareOpens
              ⟨modalWavePropagator basis eigFreq t (basis j), hmem_t⟩)) ∧
      (∀ {N_p : ℕ} {ω : ℝ}, 0 < N_p → 0 < ω → ∀ j : ℕ,
        continuousEigenWaveOp basis eigFreq N_p ω (basis j) =
          waveHoltzBeta N_p ω (eigFreq j) • basis j ∧
        waveHoltzBeta N_p ω (eigFreq j) ∈ Set.Icc (-(1 / 2) : ℝ) 1) ∧
      (∀ {N_p : ℕ}, 0 < N_p → ∀ j : ℕ, j ≠ 0 →
        |waveHoltzBeta N_p (eigFreq 0) (eigFreq j)| ≤
          (1 / 2 : ℝ) * |waveHoltzBeta N_p (eigFreq 0) (eigFreq 0)|) := by
  have hab : ∀ i : Fin 2, (fun _ : Fin 2 ↦ (0 : ℝ)) i < (fun _ : Fin 2 ↦ (1 : ℝ)) i :=
    fun _ ↦ zero_lt_one
  obtain ⟨e, basis, hmono_κ, _, hB, _⟩ :=
    TauCeti.PDE.exists_openBoxSineHilbertBasis_nat_monotone hab
  let κ : ℕ → ℝ := TauCeti.PDE.openBoxDirichletEigenvalue (fun _ : Fin 2 ↦ (0 : ℝ))
    (fun _ ↦ (1 : ℝ)) ∘ e
  let eigFreq : ℕ → ℝ := fun j ↦ Real.sqrt (κ j)
  have hκ_pos : ∀ j : ℕ, 0 < κ j := fun j ↦
    TauCeti.PDE.openBoxDirichletEigenvalue_pos hab (e j)
  have heig_pos : ∀ j : ℕ, 0 < eigFreq j := fun j ↦ Real.sqrt_pos.mpr (hκ_pos j)
  have heig_sq : ∀ j : ℕ, eigFreq j ^ 2 = κ j := fun j ↦ Real.sq_sqrt (hκ_pos j).le
  have hw1p : ∀ j : ℕ, ∃ u : TauCeti.W1p0 volume unitSquareOpens 2,
      TauCeti.W1p.value (u : TauCeti.W1p volume unitSquareOpens 2) = basis j ∧
      ∀ v : TauCeti.W1p0 volume unitSquareOpens 2,
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpens 2),
            TauCeti.W1p.gradient (v : TauCeti.W1p volume unitSquareOpens 2)⟫_ℝ =
          κ j * ⟪TauCeti.W1p.value (u : TauCeti.W1p volume unitSquareOpens 2),
            TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareOpens 2)⟫_ℝ := fun j ↦ by
    obtain ⟨u, hu_val, hu_eig⟩ := TauCeti.PDE.exists_w1p0_openBoxSineHilbertBasis hab (e j)
    refine ⟨u, hu_val.trans (hB j).symm, fun v ↦ ?_⟩
    rw [← TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner]
    exact hu_eig v
  choose u hu_val hu_eig using hw1p
  have he0 : e 0 = 0 := by
    by_contra hne
    have h5 : 5 * Real.pi ^ 2 ≤ κ 0 := unitSquare_dirichletEigenvalue_ge_five hne
    have hle : κ 0 ≤ κ (e.symm 0) := hmono_κ (Nat.zero_le _)
    have h0 : κ (e.symm 0) = 2 * Real.pi ^ 2 := by
      simp only [κ, Function.comp_apply, Equiv.apply_symm_apply]
      exact unitSquare_dirichletEigenvalue_zero
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    linarith
  have heig0 : eigFreq 0 = Real.sqrt 2 * Real.pi := by
    simp only [eigFreq, κ, Function.comp_apply, he0, unitSquare_dirichletEigenvalue_zero]
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq Real.pi_pos.le]
  refine ⟨basis, eigFreq, fun i j hij ↦ Real.sqrt_le_sqrt (hmono_κ hij), heig_pos, heig0,
    fun j ↦ dirichletLaplacianL2_eigenmode_of_w1p0 unitSquareOpens basis κ hκ_pos u hu_val hu_eig j,
    ?_, ?_⟩
  · intro N_p ω hN hω j
    exact ⟨continuousEigenWaveOp_basis basis eigFreq N_p ω j,
      waveHoltzBeta_mem_Icc hN hω.ne' (eigFreq j)⟩
  · intro N_p hN j hj
    have hej_ne : e j ≠ 0 := by rw [← he0]; exact e.injective.ne hj
    have h5 : 5 * Real.pi ^ 2 ≤ κ j := unitSquare_dirichletEigenvalue_ge_five hej_ne
    have hratio : 1 + 1 / (2 * (N_p : ℝ)) ≤ eigFreq j / eigFreq 0 := by
      have hN1 : (1 : ℝ) ≤ (N_p : ℝ) := by exact_mod_cast hN
      have hstep1 : 1 + 1 / (2 * (N_p : ℝ)) ≤ 3 / 2 := by
        have hinv : 1 / (2 * (N_p : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hstep2 : (3 / 2 : ℝ) ≤ eigFreq j / eigFreq 0 := by
        refine (sq_le_sq₀ (by norm_num) (div_nonneg (heig_pos j).le (heig_pos 0).le)).mp ?_
        rw [div_pow, div_pow, heig_sq j, heig_sq 0,
          show κ 0 = 2 * Real.pi ^ 2 by
            simp only [κ, Function.comp_apply, he0]; exact unitSquare_dirichletEigenvalue_zero]
        have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
        rw [le_div_iff₀ (by positivity)]; linarith
      exact hstep1.trans hstep2
    have hlt := Real.abs_cosineFilter_half_lt_half_of_ge hN hratio
    have hscale : waveHoltzBeta N_p (eigFreq 0) (eigFreq j) =
        Real.cosineFilter 1 (2 * Real.pi * (N_p : ℝ)) (1 / 2) (eigFreq j / eigFreq 0) := by
      rw [waveHoltzBeta_scale hN (heig_pos 0) (eigFreq j), waveHoltzBeta_def,
        waveHoltzFinalTime_def, div_one, mul_comm]
    rw [hscale, waveHoltzBeta_self hN (heig_pos 0).ne', abs_one, mul_one]
    exact hlt.le

end ConcretePDERealization

end Papers.arxiv_2507_18282
