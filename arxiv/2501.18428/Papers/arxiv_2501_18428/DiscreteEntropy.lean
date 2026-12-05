module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Papers.arxiv_2501_18428.NumericalScheme

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProgressionFourier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Discrete Gradient Entropy Estimate, Well-Posedness Theorem, and Alternative Kernel Bound

Formalizes Section 4.2, the discrete gradient entropy inequality in Theorem 1 (`\label{thm.scheme}`,
`\label{gradentdis}`), and Remark 8 (`\label{rem.alter2}`, `\label{est_N_NT}`) of
`arXiv:2501.18428` under standard Lean axioms:

1. Discrete gradient entropy constants `discreteEntropyZeta` and `discreteEntropyZeta0`
   (`\label{defzeta}`), with positivity and the `P`-uniform bound for `P ≥ 1`.
2. Discrete Parseval identity and nonpositivity of the nonlocal interaction term `J₃`
   (`fourier_gridPoint_eq_stdAddChar`, `dft_sigmaGrid_eq_sum`, `dft_sigmaGrid_im`,
   `dft_sigmaGrid_re_nonpos`, `discrete_entropy_J3_nonpos`, `discrete_entropy_J3_uNext_nonpos`).
3. One-step discrete gradient entropy inequality (`discreteGradientEntropy`,
   `discrete_entropy_step_le`, `\label{gradentdis.onesteptime}`).
4. Full trajectory discrete gradient entropy estimate and Theorem 1
   (`discrete_entropy_trajectory_le`, `thm_scheme`, `thm_scheme_periodicInitialData`).
5. Alternative cell-averaged kernel error estimate (`alternativeDiscreteVelocity`,
   `alternativeSchemeStepEqDt`, `fejerDerivBound`, `abs_circleFejerKernel_re_sub_le`,
   `abs_alternativeSigmaGrid_sub_sigmaGrid_le`, `discrete_entropy_step_alternative_le`).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Real ZMod

namespace Papers.arxiv_2501_18428

/-! ### Discrete Gradient Entropy Constants (`\label{defzeta}`) -/

/-- Discrete gradient entropy constant `ζ = 5 T ‖K‖_{L¹} exp(10 L^P T ‖K‖_{L¹}) (1/(e ln 2) + L^P)`
(`\label{defzeta}`). -/
noncomputable def discreteEntropyZeta (T LP : ℝ) (K : ℝ → ℝ) : ℝ :=
  5 * T * l1NormReal K * Real.exp (10 * LP * T * l1NormReal K) *
    (1 / (Real.exp 1 * Real.log 2) + LP)

/-- Definitional formula for `discreteEntropyZeta`. -/
theorem discreteEntropyZeta_def (T LP : ℝ) (K : ℝ → ℝ) :
    discreteEntropyZeta T LP K = 5 * T * l1NormReal K *
      Real.exp (10 * LP * T * l1NormReal K) * (1 / (Real.exp 1 * Real.log 2) + LP) := by
  rfl

/-- Nonnegativity of `discreteEntropyZeta` for `0 ≤ T` and `0 ≤ LP`. -/
theorem discreteEntropyZeta_nonneg {T LP : ℝ} (hT : 0 ≤ T) (hLP : 0 ≤ LP) (K : ℝ → ℝ) :
    0 ≤ discreteEntropyZeta T LP K := by
  rw [discreteEntropyZeta_def]
  have hK := l1NormReal_nonneg K
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

/-- Uniform-in-`P` discrete gradient entropy constant
`ζ₀ = 5 T ‖K‖_{L¹} exp(10 T ‖v₀‖_{L^∞} ‖K‖_{L¹}) (1/(e ln 2) + ‖v₀‖_{L^∞})` (`\label{defzeta}`). -/
noncomputable def discreteEntropyZeta0 (T : ℝ) (K v₀ : ℝ → ℝ) : ℝ :=
  5 * T * l1NormReal K * Real.exp (10 * T * linftyNormReal v₀ * l1NormReal K) *
    (1 / (Real.exp 1 * Real.log 2) + linftyNormReal v₀)

/-- Definitional formula for `discreteEntropyZeta0`. -/
theorem discreteEntropyZeta0_def (T : ℝ) (K v₀ : ℝ → ℝ) :
    discreteEntropyZeta0 T K v₀ = 5 * T * l1NormReal K *
      Real.exp (10 * T * linftyNormReal v₀ * l1NormReal K) *
      (1 / (Real.exp 1 * Real.log 2) + linftyNormReal v₀) := by
  rfl

/-- Nonnegativity of `discreteEntropyZeta0` for `0 ≤ T`. -/
theorem discreteEntropyZeta0_nonneg {T : ℝ} (hT : 0 ≤ T) (K v₀ : ℝ → ℝ) :
    0 ≤ discreteEntropyZeta0 T K v₀ := by
  rw [discreteEntropyZeta0_def]
  have hK := l1NormReal_nonneg K
  have hv := linftyNormReal_nonneg v₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

/-- Strict positivity of `discreteEntropyZeta0` when `0 < T` and `0 < l1NormReal K`. -/
theorem discreteEntropyZeta0_pos {T : ℝ} (hT : 0 < T) {K : ℝ → ℝ} (hK : 0 < l1NormReal K)
    (v₀ : ℝ → ℝ) : 0 < discreteEntropyZeta0 T K v₀ := by
  rw [discreteEntropyZeta0_def]
  have hv := linftyNormReal_nonneg v₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

/-- Uniform-in-`P ≥ 1` bound `discreteEntropyZeta T (periodicSlopeLP v₀ P) K ≤`
`discreteEntropyZeta0 T K v₀` under `(H1)`. -/
theorem discreteEntropyZeta_le_discreteEntropyZeta0 {v₀ dv₀ : ℝ → ℝ} (hv : IsInitialDataH1 v₀ dv₀)
    {P : ℝ} (hP : 1 ≤ P) {T : ℝ} (hT : 0 ≤ T) (K : ℝ → ℝ) :
    discreteEntropyZeta T (periodicSlopeLP v₀ P) K ≤ discreteEntropyZeta0 T K v₀ := by
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hLP_nn : 0 ≤ periodicSlopeLP v₀ P := periodicSlopeLP_nonneg hv hP0
  have hLP_le : periodicSlopeLP v₀ P ≤ linftyNormReal v₀ :=
    (periodicSlopeLP_le hv hP0).trans (div_le_self (linftyNormReal_nonneg v₀) hP)
  have hK := l1NormReal_nonneg K
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [discreteEntropyZeta_def, discreteEntropyZeta0_def]
  have hexp_arg : 10 * periodicSlopeLP v₀ P * T * l1NormReal K ≤
      10 * T * linftyNormReal v₀ * l1NormReal K := by
    rw [show 10 * periodicSlopeLP v₀ P * T * l1NormReal K =
      10 * T * periodicSlopeLP v₀ P * l1NormReal K by ring]
    gcongr
  gcongr

/-! ### Discrete Parseval Identity and Nonpositivity of `J₃` -/

/-- Discrete periodic convolution `(σ * θ)_i = ∑_{j} Δx σ_j θ_{i - j}` on `ZMod (2 * N)`. -/
noncomputable def discreteConvTheta {N : ℕ} (dx : ℝ) (σ θ : ZMod (2 * N) → ℝ)
    (i : ZMod (2 * N)) : ℝ :=
  ∑ j ∈ Finset.range (2 * N), dx * σ (j : ZMod (2 * N)) * θ (i - (j : ZMod (2 * N)))

/-- Function-level definitional formula for `discreteConvTheta`. -/
theorem discreteConvTheta_def {N : ℕ} (dx : ℝ) (σ θ : ZMod (2 * N) → ℝ) :
    discreteConvTheta dx σ θ = fun i ↦ ∑ j ∈ Finset.range (2 * N),
      dx * σ (j : ZMod (2 * N)) * θ (i - (j : ZMod (2 * N))) := by
  rfl

/-- Pointwise evaluation formula for `discreteConvTheta`. -/
@[simp, grind =]
theorem discreteConvTheta_apply {N : ℕ} (dx : ℝ) (σ θ : ZMod (2 * N) → ℝ)
    (i : ZMod (2 * N)) :
    discreteConvTheta dx σ θ i = ∑ j ∈ Finset.range (2 * N),
      dx * σ (j : ZMod (2 * N)) * θ (i - (j : ZMod (2 * N))) := by
  rfl

private lemma sum_range_zmod_eq {n : ℕ} [NeZero n] {α : Type*} [AddCommMonoid α]
    (f : ZMod n → α) : ∑ j ∈ Finset.range n, f (j : ZMod n) = ∑ j : ZMod n, f j := by
  refine Finset.sum_bij (fun k _ ↦ (k : ZMod n)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb h
    rw [Finset.mem_range] at ha hb
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  · intro b _
    exact ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
  · intro _ _
    rfl

/-- Summation over `ZMod (2 * N)` form of `discreteConvTheta`. -/
theorem discreteConvTheta_eq_sum {N : ℕ} [NeZero (2 * N)] (dx : ℝ) (σ θ : ZMod (2 * N) → ℝ)
    (i : ZMod (2 * N)) :
    discreteConvTheta dx σ θ i = ∑ j : ZMod (2 * N), dx * σ j * θ (i - j) :=
  sum_range_zmod_eq fun j ↦ dx * σ j * θ (i - j)

/-- Equivalence between `discreteConvTheta` and the real part of `ZMod.cyclicConv`. -/
theorem discreteConvTheta_eq_re_cyclicConv {N : ℕ} [NeZero (2 * N)] (dx : ℝ)
    (σ θ : ZMod (2 * N) → ℝ) (i : ZMod (2 * N)) :
    discreteConvTheta dx σ θ i =
      (ZMod.cyclicConv (fun j ↦ (dx * σ j : ℂ)) (fun j ↦ (θ j : ℂ)) i).re := by
  rw [discreteConvTheta_eq_sum, ZMod.cyclicConv_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Identification of `fourier (T := 2 * P) m` on grid points with `ZMod.stdAddChar`. -/
theorem fourier_gridPoint_eq_stdAddChar (P : ℝ) [h2P : Fact (0 < 2 * P)] {N : ℕ}
    [NeZero (2 * N)] (m : ℤ) (l : ZMod (2 * N)) :
    fourier (T := 2 * P) m (gridPoint P N l : AddCircle (2 * P)) =
      (ZMod.stdAddChar ((m : ZMod (2 * N)) * l) : ℂ) := by
  have hP : 0 < P := by linarith [h2P.out]
  have hN : 0 < N := by
    have hne := NeZero.ne (2 * N)
    omega
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [gridPoint_def, gridDx_def, fourier_coe_apply]
  have hcast : (m : ZMod (2 * N)) * l = ((m * (l.val : ℤ) : ℤ) : ZMod (2 * N)) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp [hP.ne', hNne]

/-- Explicit formula for the discrete Fourier transform of `sigmaGrid K P M N` in terms of
`fourierCoeff (cesaroKernel K P M)`. -/
theorem dft_sigmaGrid_eq_sum {K : ℝ → ℝ} (hK : IsKernelH2 K) {P : ℝ}
    [h2P : Fact (0 < 2 * P)] (M : ℕ) {N : ℕ} [NeZero (2 * N)] (k : ZMod (2 * N)) :
    ZMod.dft (fun l : ZMod (2 * N) ↦ (sigmaGrid K P M N l : ℂ)) k =
      (2 * N : ℂ) * ∑ m ∈ Finset.Ioo (-(M : ℤ)) M,
        if (m : ZMod (2 * N)) = k then fourierCoeff (cesaroKernel K P M) m else 0 := by
  have hP : 0 < P := by linarith [h2P.out]
  have hterm : ∀ l : ZMod (2 * N),
      (sigmaGrid K P M N l : ℂ) = ∑ m ∈ Finset.Ioo (-(M : ℤ)) M,
        fourierCoeff (cesaroKernel K P M) m *
          (ZMod.stdAddChar ((m : ZMod (2 * N)) * l) : ℂ) := fun l ↦ by
    rw [sigmaGrid_def, ofReal_cesaroRealKernel hK hP M (gridPoint P N l),
      cesaroKernel_apply_of_pos K M, AddCircle.circleCesaroMean_eq_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [fourierCoeff_cesaroKernel hK.integrable M m,
      ite_eq_left_iff.mpr fun h ↦ absurd hm h, smul_eq_mul, smul_eq_mul,
      fourier_gridPoint_eq_stdAddChar P m l]
    ring
  rw [ZMod.dft_apply]
  simp_rw [smul_eq_mul, hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfac : ∑ l : ZMod (2 * N),
      (ZMod.stdAddChar (-(l * k)) : ℂ) *
        (fourierCoeff (cesaroKernel K P M) m * (ZMod.stdAddChar ((m : ZMod (2 * N)) * l) : ℂ)) =
      fourierCoeff (cesaroKernel K P M) m * ∑ l : ZMod (2 * N),
        (ZMod.stdAddChar (((m : ZMod (2 * N)) - k) * l) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hmul : (ZMod.stdAddChar (-(l * k)) : ℂ) *
        (ZMod.stdAddChar ((m : ZMod (2 * N)) * l) : ℂ) =
        (ZMod.stdAddChar (((m : ZMod (2 * N)) - k) * l) : ℂ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 2
      ring
    rw [mul_left_comm (ZMod.stdAddChar (-(l * k)) : ℂ), hmul, mul_comm]
  rw [hfac, ZMod.sum_stdAddChar_mul]
  by_cases hmk : (m : ZMod (2 * N)) = k
  · simp [hmk, mul_comm]
  · simp [hmk, sub_eq_zero]

/-- Every discrete Fourier mode of `sigmaGrid K P M N` has zero imaginary part under `(H2)`. -/
theorem dft_sigmaGrid_im {K : ℝ → ℝ} (hK : IsKernelH2 K) {P : ℝ} (hP : 0 < P) (M : ℕ)
    {N : ℕ} [NeZero (2 * N)] (k : ZMod (2 * N)) :
    (ZMod.dft (fun l : ZMod (2 * N) ↦ (sigmaGrid K P M N l : ℂ)) k).im = 0 := by
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  rw [dft_sigmaGrid_eq_sum hK M k, Complex.mul_im,
    show (2 * N : ℂ) = ((2 * (N : ℝ) : ℝ) : ℂ) by push_cast; ring]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ ↦ ?_)
  split_ifs
  · exact fourierCoeff_cesaroKernel_im hK M m
  · simp

/-- Every discrete Fourier mode of `sigmaGrid K P M N` has nonpositive real part under `(H2)`. -/
theorem dft_sigmaGrid_re_nonpos {K : ℝ → ℝ} (hK : IsKernelH2 K) {P : ℝ} (hP : 0 < P) (M : ℕ)
    {N : ℕ} [NeZero (2 * N)] (k : ZMod (2 * N)) :
    (ZMod.dft (fun l : ZMod (2 * N) ↦ (sigmaGrid K P M N l : ℂ)) k).re ≤ 0 := by
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  rw [dft_sigmaGrid_eq_sum hK M k,
    show (2 * N : ℂ) = ((2 * (N : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun m _ ↦ ?_)
  split_ifs
  · exact fourierCoeff_cesaroKernel_re_nonpos hK M m
  · simp

/-- Nonpositivity of the quadratic form `∑ i, θ i * discreteConvTheta dx (sigmaGrid K P M N) θ i`
via discrete Parseval (`ZMod.sum_inner_dft_eq`, `\label{J3}`). -/
theorem discrete_entropy_J3_nonpos {K : ℝ → ℝ} (hK : IsKernelH2 K) {P dx : ℝ} (hP : 0 < P)
    (hdx : 0 ≤ dx) (M : ℕ) {N : ℕ} [NeZero (2 * N)] (θ : ZMod (2 * N) → ℝ) :
    ∑ i : ZMod (2 * N), θ i * discreteConvTheta dx (sigmaGrid K P M N) θ i ≤ 0 := by
  have hN : 0 < N := by
    have hne := NeZero.ne (2 * N)
    omega
  let f : ZMod (2 * N) → ℂ := fun j ↦ (θ j : ℂ)
  let σ₀ : ZMod (2 * N) → ℂ := fun j ↦ (sigmaGrid K P M N j : ℂ)
  let σC : ZMod (2 * N) → ℂ := fun j ↦ (dx : ℂ) * σ₀ j
  let g : ZMod (2 * N) → ℂ := ZMod.cyclicConv σC f
  have hpar := congrArg Complex.re (ZMod.sum_inner_dft_eq f g)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hpar
  have hdft_g : ∀ k : ZMod (2 * N),
      ZMod.dft g k = (dx : ℂ) * ZMod.dft σ₀ k * ZMod.dft f k := fun k ↦ by
    dsimp only [g]
    rw [ZMod.dft_cyclicConv_apply]
    have hσ : σC = fun j ↦ (dx : ℂ) * σ₀ j := rfl
    rw [hσ, ZMod.dft_const_mul]
  have hlhs : (∑ k : ZMod (2 * N), ⟪ZMod.dft f k, ZMod.dft g k⟫_ℂ).re ≤ 0 := by
    rw [Complex.re_sum]
    refine Finset.sum_nonpos fun k _ ↦ ?_
    rw [hdft_g k, RCLike.inner_apply']
    have hconj : starRingEnd ℂ (ZMod.dft f k) * ((dx : ℂ) * ZMod.dft σ₀ k * ZMod.dft f k) =
        ((dx * ‖ZMod.dft f k‖ ^ 2 : ℝ) : ℂ) * ZMod.dft σ₀ k := by
      have hsq : starRingEnd ℂ (ZMod.dft f k) * ZMod.dft f k =
          ((‖ZMod.dft f k‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc starRingEnd ℂ (ZMod.dft f k) * ((dx : ℂ) * ZMod.dft σ₀ k * ZMod.dft f k)
          = ((dx : ℂ) * (starRingEnd ℂ (ZMod.dft f k) * ZMod.dft f k)) * ZMod.dft σ₀ k := by
              ring
        _ = ((dx * ‖ZMod.dft f k‖ ^ 2 : ℝ) : ℂ) * ZMod.dft σ₀ k := by
            rw [hsq, Complex.ofReal_mul]
    rw [hconj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hdx (sq_nonneg _))
      (dft_sigmaGrid_re_nonpos hK hP M k)
  have hrhs : ((2 * (N : ℂ)) * ∑ i : ZMod (2 * N), ⟪f i, g i⟫_ℂ).re =
      (2 * (N : ℝ)) * ∑ i : ZMod (2 * N), θ i * discreteConvTheta dx (sigmaGrid K P M N) θ i := by
    rw [show (2 * (N : ℂ)) = ((2 * (N : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply']
    have hfi : starRingEnd ℂ (f i) = (θ i : ℂ) := Complex.conj_ofReal (θ i)
    rw [hfi, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    dsimp only [g]
    have heq : σC = fun j ↦ (dx * sigmaGrid K P M N j : ℂ) := rfl
    rw [heq, ← discreteConvTheta_eq_re_cyclicConv]
  have hprod_le : (2 * (N : ℝ)) *
      ∑ i : ZMod (2 * N), θ i * discreteConvTheta dx (sigmaGrid K P M N) θ i ≤ 0 := by
    linarith
  have h2N_pos : 0 < 2 * (N : ℝ) := by positivity
  exact nonpos_of_mul_nonpos_right hprod_le h2N_pos

/-- Nonpositivity of `J₃` in finite-difference `uNext` form (`\label{toto}`). -/
theorem discrete_entropy_J3_uNext_nonpos {K : ℝ → ℝ} (hK : IsKernelH2 K) {P : ℝ} (hP : 0 < P)
    (M : ℕ) {N : ℕ} [NeZero (2 * N)] (uNext : ZMod (2 * N) → ℝ) :
    ∑ i : ZMod (2 * N), (uNext (i + 1) - uNext i) / gridDx P N *
      ∑ j : ZMod (2 * N), sigmaGrid K P M N j * (uNext (i + 1 - j) - uNext (i - j)) ≤ 0 := by
  have hN : 0 < N := by
    have hne := NeZero.ne (2 * N)
    omega
  have hdx : 0 < gridDx P N := gridDx_pos hP hN
  let θ : ZMod (2 * N) → ℝ := discreteGrad P N uNext
  have hle := discrete_entropy_J3_nonpos hK hP hdx.le M θ
  refine hle.trans_eq' (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [discreteConvTheta_eq_sum]
  dsimp only [θ]
  rw [discreteGrad_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [discreteGrad_def, show i - j + 1 = i + 1 - j by ring]
  field_simp [hdx.ne']

/-! ### One-Step Discrete Gradient Entropy Inequality (`\label{gradentdis.onesteptime}`) -/

/-- Discrete gradient entropy `∑_i Δx f(θ_{i+1/2} + L^P)`. -/
noncomputable def discreteGradientEntropy {P : ℝ} {N : ℕ} (LP : ℝ) (v : ZMod (2 * N) → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (2 * N), gridDx P N * entropyF (discreteGrad P N v (i : ZMod (2 * N)) + LP)

/-- Definitional formula for `discreteGradientEntropy`. -/
theorem discreteGradientEntropy_def {P : ℝ} {N : ℕ} (LP : ℝ) (v : ZMod (2 * N) → ℝ) :
    discreteGradientEntropy (P := P) LP v = ∑ i ∈ Finset.range (2 * N),
      gridDx P N * entropyF (discreteGrad P N v (i : ZMod (2 * N)) + LP) := by
  rfl

/-- Summation over `ZMod (2 * N)` form of `discreteGradientEntropy`. -/
theorem discreteGradientEntropy_eq_sum {P : ℝ} {N : ℕ} [NeZero (2 * N)] (LP : ℝ)
    (v : ZMod (2 * N) → ℝ) :
    discreteGradientEntropy (P := P) LP v =
      ∑ i : ZMod (2 * N), gridDx P N * entropyF (discreteGrad P N v i + LP) :=
  sum_range_zmod_eq fun i ↦ gridDx P N * entropyF (discreteGrad P N v i + LP)

/-- Nonnegativity of `discreteGradientEntropy` for `0 ≤ P`. -/
theorem discreteGradientEntropy_nonneg {P : ℝ} (hP : 0 ≤ P) {N : ℕ} (LP : ℝ)
    (v : ZMod (2 * N) → ℝ) : 0 ≤ discreteGradientEntropy (P := P) LP v := by
  rw [discreteGradientEntropy_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (gridDx_nonneg hP N) (entropyF_nonneg _)

private lemma sum_abs_conv_vel_sub_le {P : ℝ} (hP : 0 < P) {N : ℕ} [NeZero (2 * N)]
    {σ : ZMod (2 * N) → ℝ} {C : ℝ} (hσ : ∑ j : ZMod (2 * N), gridDx P N * |σ j| ≤ C)
    (v : ZMod (2 * N) → ℝ) :
    ∑ i : ZMod (2 * N),
      |(∑ j : ZMod (2 * N), gridDx P N * σ j * v (i + 1 - j)) -
        (∑ j : ZMod (2 * N), gridDx P N * σ j * v (i - j))| ≤
      C * discreteTV v := by
  have hpt : ∀ i : ZMod (2 * N),
      |(∑ j : ZMod (2 * N), gridDx P N * σ j * v (i + 1 - j)) -
        (∑ j : ZMod (2 * N), gridDx P N * σ j * v (i - j))| ≤
        ∑ j : ZMod (2 * N), gridDx P N * |σ j| * |v (i + 1 - j) - v (i - j)| := fun i ↦ by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [show gridDx P N * σ j * v (i + 1 - j) - gridDx P N * σ j * v (i - j) =
      gridDx P N * σ j * (v (i + 1 - j) - v (i - j)) by ring,
      abs_mul, abs_mul, abs_of_nonneg (gridDx_nonneg hP.le N)]
  have hswap : ∑ i : ZMod (2 * N), ∑ j : ZMod (2 * N),
      gridDx P N * |σ j| * |v (i + 1 - j) - v (i - j)| =
      (∑ j : ZMod (2 * N), gridDx P N * |σ j|) * discreteTV v := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, discreteTV_eq_sum]
    exact congrArg _ (Fintype.sum_equiv (Equiv.subRight j) _ _ fun i ↦ by
      simp [sub_add_eq_add_sub])
  exact (Finset.sum_le_sum fun i _ ↦ hpt i).trans <|
    hswap ▸ mul_le_mul_of_nonneg_right hσ (discreteTV_nonneg v)

private lemma discrete_entropy_step_core {dt P LP B : ℝ} {K : ℝ → ℝ} {M N : ℕ}
    [NeZero (2 * N)] (hP : 0 < P) (hM : 0 < M) (hMN : M ≤ N) (hdt : 0 < dt) (hLP : 0 ≤ LP)
    {uPrev uNext vel : ZMod (2 * N) → ℝ}
    (hvel_bd : ∀ i, |vel i| ≤ 5 * l1NormReal K * B)
    (hvel_tv : (∑ i : ZMod (2 * N), |vel (i + 1) - vel i|) ≤
      5 * l1NormReal K * discreteTV uNext)
    (hcflR : 20 * B * l1NormReal K * (dt / gridDx P N) < 1)
    (hprev : ∀ i, 0 ≤ discreteGrad P N uPrev i + LP)
    (hstep : ∀ i : ZMod (2 * N), (uNext i - uPrev i) / dt =
      posPart (vel i) * discreteGrad P N uPrev i +
        (-negPart (vel i) * discreteGrad P N uPrev (i - 1)) + LP * vel i) :
    discreteGradientEntropy (P := P) LP uNext ≤
      discreteGradientEntropy (P := P) LP uPrev +
        5 * dt * l1NormReal K * discreteTV uNext * (1 / (Real.exp 1 * Real.log 2) + LP) +
        ∑ i : ZMod (2 * N), dt * discreteGrad P N uNext i * (vel (i + 1) - vel i) := by
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  have hdx : 0 < gridDx P N := gridDx_pos hP hN
  set dx : ℝ := gridDx P N
  set r : ℝ := dt / dx
  have hr_pos : 0 < r := div_pos hdt hdx
  have hvel_bound_half : ∀ i : ZMod (2 * N),
      r * (posPart (vel i) + negPart (vel (i + 1))) < 1 / 2 := fun i ↦ by
    have hsum : posPart (vel i) + negPart (vel (i + 1)) ≤ 10 * B * l1NormReal K := by
      linarith [posPart_le_abs (vel i), negPart_le_abs (vel (i + 1)), hvel_bd i, hvel_bd (i + 1)]
    have hmul := mul_le_mul_of_nonneg_left hsum hr_pos.le
    linarith
  have hvel_diff_half : ∀ i : ZMod (2 * N), r * |vel i - vel (i + 1)| < 1 / 2 := fun i ↦ by
    have hsum : |vel i - vel (i + 1)| ≤ 10 * B * l1NormReal K :=
      (abs_sub _ _).trans (by linarith [hvel_bd i, hvel_bd (i + 1)])
    have hmul := mul_le_mul_of_nonneg_left hsum hr_pos.le
    linarith
  let θPrev : ZMod (2 * N) → ℝ := fun k ↦ discreteGrad P N uPrev k + LP
  let θNext : ZMod (2 * N) → ℝ := fun k ↦ discreteGrad P N uNext k + LP
  let a₁ : ZMod (2 * N) → ℝ := fun i ↦ r * posPart (vel (i + 1))
  let a₂ : ZMod (2 * N) → ℝ := fun i ↦ r * negPart (vel i)
  let a₃ : ZMod (2 * N) → ℝ := fun i ↦ 1 - r * (posPart (vel i) + negPart (vel (i + 1)))
  let μ : ZMod (2 * N) → ℝ := fun i ↦ 1 - (a₁ i + a₂ i + a₃ i)
  have ha₁_nn : ∀ i, 0 ≤ a₁ i := fun i ↦ mul_nonneg hr_pos.le (posPart_nonneg _)
  have ha₂_nn : ∀ i, 0 ≤ a₂ i := fun i ↦ mul_nonneg hr_pos.le (negPart_nonneg _)
  have ha₃_pos : ∀ i, 0 < a₃ i := fun i ↦ by dsimp only [a₃]; linarith [hvel_bound_half i]
  have hμ_eq : ∀ i, μ i = r * (vel i - vel (i + 1)) := fun i ↦ by
    dsimp only [μ, a₁, a₂, a₃]
    rw [posPart_def, negPart_def, posPart_def, negPart_def]
    ring
  have h1μ_pos : ∀ i, 0 < 1 - μ i := fun i ↦ by
    have heq : 1 - μ i = a₁ i + a₂ i + a₃ i := by dsimp only [μ]; ring
    linarith [ha₁_nn i, ha₂_nn i, ha₃_pos i]
  have h1μ_lt2 : ∀ i, 1 - μ i < 2 := fun i ↦ by
    rw [hμ_eq i]
    have hlt1 : |r * (vel i - vel (i + 1))| < 1 := by
      rw [abs_mul, abs_of_pos hr_pos]
      exact (hvel_diff_half i).trans (by norm_num)
    linarith [(abs_lt.1 hlt1).1]
  have hstep_u : ∀ i : ZMod (2 * N), uNext i = uPrev i + dt * (
      posPart (vel i) * discreteGrad P N uPrev i -
        negPart (vel i) * discreteGrad P N uPrev (i - 1) + LP * vel i) := fun i ↦ by
    have hmul := congrArg (· * dt) (hstep i)
    rw [div_mul_cancel₀ _ hdt.ne'] at hmul
    linear_combination hmul
  have hcomb : ∀ i : ZMod (2 * N),
      θNext i = a₁ i * θPrev (i + 1) + a₂ i * θPrev (i - 1) + a₃ i * θPrev i := fun i ↦ by
    dsimp only [θNext, θPrev, a₁, a₂, a₃]
    rw [discreteGrad_def, hstep_u i, hstep_u (i + 1), add_sub_cancel_right]
    simp_rw [discreteGrad_def]
    rw [posPart_def, negPart_def, posPart_def, negPart_def]
    dsimp only [r, dx]
    field_simp [hdx.ne']
    ring
  have hnext_nn : ∀ i, 0 ≤ θNext i := fun i ↦ by
    rw [hcomb i]
    exact add_nonneg (add_nonneg (mul_nonneg (ha₁_nn i) (hprev (i + 1)))
      (mul_nonneg (ha₂_nn i) (hprev (i - 1)))) (mul_nonneg (ha₃_pos i).le (hprev i))
  have hjensen : ∀ i : ZMod (2 * N), entropyF (θNext i) ≤
      a₁ i * entropyF (θPrev (i + 1)) + a₂ i * entropyF (θPrev (i - 1)) +
        a₃ i * entropyF (θPrev i) -
        entropyScalingG (θNext i) (1 - μ i) * μ i := fun i ↦ by
    let a : Fin 3 → ℝ := ![a₁ i, a₂ i, a₃ i]
    let θ : Fin 3 → ℝ := ![θPrev (i + 1), θPrev (i - 1), θPrev i]
    have ha_nn : ∀ k ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ a k := fun k _ ↦ by
      fin_cases k <;> simp [a, ha₁_nn i, ha₂_nn i, (ha₃_pos i).le]
    have hθ_nn : ∀ k ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ θ k := fun k _ ↦ by
      fin_cases k <;> exact hprev _
    have hsum_a : ∑ k : Fin 3, a k = 1 - μ i := by
      simp [a, Fin.sum_univ_three, μ]
    have hsum_aθ : ∑ k : Fin 3, a k * θ k = θNext i := by
      simp [a, θ, Fin.sum_univ_three, hcomb i]
    have hsum_af : ∑ k : Fin 3, a k * entropyF (θ k) =
        a₁ i * entropyF (θPrev (i + 1)) + a₂ i * entropyF (θPrev (i - 1)) +
          a₃ i * entropyF (θPrev i) := by
      simp [a, θ, Fin.sum_univ_three, add_assoc]
    have hconv := entropyF_sum_mul_le Finset.univ a θ ha_nn hθ_nn (hsum_a ▸ h1μ_pos i)
    rw [hsum_a, hsum_aθ, hsum_af] at hconv
    have hlog : Real.log (1 - μ i) ≤ -μ i :=
      (Real.log_le_sub_one_of_pos (h1μ_pos i)).trans_eq (by ring)
    have hg_nn : 0 ≤ entropyScalingG (θNext i) (1 - μ i) :=
      entropyScalingG_nonneg (hnext_nn i) (h1μ_pos i)
    linarith [mul_le_mul_of_nonneg_left hlog hg_nn]
  have hshift_pos : ∑ i : ZMod (2 * N), r * posPart (vel (i + 1)) * entropyF (θPrev (i + 1)) =
      ∑ i : ZMod (2 * N), r * posPart (vel i) * entropyF (θPrev i) :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod (2 * N))) _ _ fun _ ↦ rfl
  have hshift_neg : ∑ i : ZMod (2 * N), r * negPart (vel i) * entropyF (θPrev (i - 1)) =
      ∑ i : ZMod (2 * N), r * negPart (vel (i + 1)) * entropyF (θPrev i) :=
    (Fintype.sum_equiv (Equiv.addRight (1 : ZMod (2 * N))) _ _ fun i ↦ by
      simp only [Equiv.coe_addRight, add_sub_cancel_right]).symm
  have hcons : ∑ i : ZMod (2 * N), dx * (a₁ i * entropyF (θPrev (i + 1)) +
      a₂ i * entropyF (θPrev (i - 1)) + a₃ i * entropyF (θPrev i)) =
      discreteGradientEntropy (P := P) LP uPrev := by
    have hsplit : ∀ i : ZMod (2 * N), dx * (a₁ i * entropyF (θPrev (i + 1)) +
        a₂ i * entropyF (θPrev (i - 1)) + a₃ i * entropyF (θPrev i)) =
        dx * entropyF (θPrev i) +
          dx * (r * posPart (vel (i + 1)) * entropyF (θPrev (i + 1)) -
            r * posPart (vel i) * entropyF (θPrev i)) +
          dx * (r * negPart (vel i) * entropyF (θPrev (i - 1)) -
            r * negPart (vel (i + 1)) * entropyF (θPrev i)) := fun i ↦ by
      dsimp only [a₁, a₂, a₃]
      ring
    have hz1 : ∑ i : ZMod (2 * N), dx * (r * posPart (vel (i + 1)) * entropyF (θPrev (i + 1)) -
        r * posPart (vel i) * entropyF (θPrev i)) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hshift_pos, sub_self, mul_zero]
    have hz2 : ∑ i : ZMod (2 * N), dx * (r * negPart (vel i) * entropyF (θPrev (i - 1)) -
        r * negPart (vel (i + 1)) * entropyF (θPrev i)) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hshift_neg, sub_self, mul_zero]
    simp_rw [hsplit, Finset.sum_add_distrib, hz1, hz2, add_zero]
    rw [discreteGradientEntropy_eq_sum]
  have hsum_jensen : discreteGradientEntropy (P := P) LP uNext ≤
      discreteGradientEntropy (P := P) LP uPrev -
        ∑ i : ZMod (2 * N), dx * entropyScalingG (θNext i) (1 - μ i) * μ i := by
    rw [discreteGradientEntropy_eq_sum, ← hcons]
    have hle : ∑ i : ZMod (2 * N), dx * entropyF (θNext i) ≤ ∑ i : ZMod (2 * N), dx * (
        a₁ i * entropyF (θPrev (i + 1)) + a₂ i * entropyF (θPrev (i - 1)) +
          a₃ i * entropyF (θPrev i) - entropyScalingG (θNext i) (1 - μ i) * μ i) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hjensen i) hdx.le
    refine hle.trans_eq ?_
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_assoc]
  let J₁ : ℝ := -∑ i : ZMod (2 * N),
      dx * (entropyScalingG (θNext i) (1 - μ i) - θNext i) * μ i
  let J₂ : ℝ := -LP * ∑ i : ZMod (2 * N), dx * μ i
  let J₃ : ℝ := -∑ i : ZMod (2 * N), dx * discreteGrad P N uNext i * μ i
  have hdecomp : -∑ i : ZMod (2 * N), dx * entropyScalingG (θNext i) (1 - μ i) * μ i =
      J₁ + J₂ + J₃ := by
    dsimp only [J₁, J₂, J₃]
    rw [Finset.mul_sum]
    simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [θNext]
    ring
  have hdx_μ : ∀ i : ZMod (2 * N), dx * μ i = -dt * (vel (i + 1) - vel i) := fun i ↦ by
    rw [hμ_eq i]
    dsimp only [r]
    rw [← mul_assoc, mul_div_cancel₀ _ hdx.ne']
    ring
  have hsum_dx_abs_μ :
      ∑ i : ZMod (2 * N), dx * |μ i| ≤ 5 * dt * l1NormReal K * discreteTV uNext := by
    have heq : ∑ i : ZMod (2 * N), dx * |μ i| = dt * ∑ i : ZMod (2 * N), |vel (i + 1) - vel i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← abs_of_pos hdx, ← abs_mul, hdx_μ i, abs_mul, abs_neg, abs_of_pos hdt]
    calc ∑ i : ZMod (2 * N), dx * |μ i|
        = dt * ∑ i : ZMod (2 * N), |vel (i + 1) - vel i| := heq
      _ ≤ dt * (5 * l1NormReal K * discreteTV uNext) :=
          mul_le_mul_of_nonneg_left hvel_tv hdt.le
      _ = 5 * dt * l1NormReal K * discreteTV uNext := by ring
  have hJ₁ : J₁ ≤ 5 * dt * l1NormReal K * discreteTV uNext * (1 / (Real.exp 1 * Real.log 2)) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hc_eq : (2 - 1 : ℝ) / (Real.exp 1 * Real.log 2) = 1 / (Real.exp 1 * Real.log 2) := by
      ring
    refine (le_abs_self J₁).trans ?_
    dsimp only [J₁]
    rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : ZMod (2 * N), |dx * (entropyScalingG (θNext i) (1 - μ i) - θNext i) * μ i|
        ≤ ∑ i : ZMod (2 * N), (1 / (Real.exp 1 * Real.log 2)) * (dx * |μ i|) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hbd := abs_sub_entropyScalingG_le one_lt_two (hnext_nn i) (h1μ_pos i) (h1μ_lt2 i)
          rw [abs_sub_comm, hc_eq] at hbd
          rw [abs_mul, abs_mul, abs_of_pos hdx]
          calc dx * |entropyScalingG (θNext i) (1 - μ i) - θNext i| * |μ i|
              ≤ dx * (1 / (Real.exp 1 * Real.log 2)) * |μ i| := by gcongr
            _ = (1 / (Real.exp 1 * Real.log 2)) * (dx * |μ i|) := by ring
      _ = (1 / (Real.exp 1 * Real.log 2)) * ∑ i : ZMod (2 * N), dx * |μ i| := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / (Real.exp 1 * Real.log 2)) * (5 * dt * l1NormReal K * discreteTV uNext) := by
          gcongr
      _ = 5 * dt * l1NormReal K * discreteTV uNext * (1 / (Real.exp 1 * Real.log 2)) := by ring
  have hJ₂ : J₂ ≤ 5 * dt * l1NormReal K * discreteTV uNext * LP := by
    have hzero : ∑ i : ZMod (2 * N), dx * μ i = 0 := by
      have hsh : ∑ i : ZMod (2 * N), vel (i + 1) = ∑ i : ZMod (2 * N), vel i :=
        Fintype.sum_equiv (Equiv.addRight (1 : ZMod (2 * N))) _ _ fun _ ↦ rfl
      simp_rw [hdx_μ]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsh, sub_self, mul_zero]
    have hJ₂0 : J₂ = 0 := by dsimp only [J₂]; rw [hzero, mul_zero]
    have hK := l1NormReal_nonneg K
    have htv := discreteTV_nonneg uNext
    rw [hJ₂0]
    positivity
  have hJ₃ : J₃ = ∑ i : ZMod (2 * N), dt * discreteGrad P N uNext i * (vel (i + 1) - vel i) := by
    dsimp only [J₃]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_right_comm, hdx_μ i]
    ring
  have hJ_sum : -∑ i : ZMod (2 * N), dx * entropyScalingG (θNext i) (1 - μ i) * μ i ≤
      5 * dt * l1NormReal K * discreteTV uNext * (1 / (Real.exp 1 * Real.log 2) + LP) +
        ∑ i : ZMod (2 * N), dt * discreteGrad P N uNext i * (vel (i + 1) - vel i) := by
    rw [hdecomp, ← hJ₃]
    linarith
  linarith

/-- One-step discrete gradient entropy inequality (`\label{gradentdis.onesteptime}`). -/
theorem discrete_entropy_step_le {dt P LP B : ℝ} {K : ℝ → ℝ} {M N : ℕ}
    (hK : IsKernelH2 K) (hP : 0 < P) (hM : 0 < M) (hMN : M ≤ N) (hdt : 0 < dt) (hLP : 0 ≤ LP)
    {uPrev uNext : ZMod (2 * N) → ℝ} (huNext : ∀ i, |uNext i| ≤ B)
    (hcflR : 20 * B * l1NormReal K * (dt / gridDx P N) < 1)
    (hprev : ∀ i, 0 ≤ discreteGrad P N uPrev i + LP)
    (hstep : schemeStepEqDt dt P LP K M N uPrev uNext) :
    discreteGradientEntropy (P := P) LP uNext ≤
      discreteGradientEntropy (P := P) LP uPrev +
        5 * dt * l1NormReal K * discreteTV uNext * (1 / (Real.exp 1 * Real.log 2) + LP) := by
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  let _ : NeZero (2 * N) := ⟨by omega⟩
  have hdx : 0 < gridDx P N := gridDx_pos hP hN
  let vel : ZMod (2 * N) → ℝ := discreteVelocity P K M N uNext
  have hvel_bd : ∀ i, |vel i| ≤ 5 * l1NormReal K * B :=
    fun i ↦ abs_discreteVelocity_le hK.integrable hP hM hMN huNext i
  have hvel_tv : (∑ i : ZMod (2 * N), |vel (i + 1) - vel i|) ≤
      5 * l1NormReal K * discreteTV uNext := by
    simp only [vel, discreteVelocity_eq_sum]
    exact sum_abs_conv_vel_sub_le hP (sum_abs_sigmaGrid_le hK.integrable hP hM hMN) uNext
  have hcore := discrete_entropy_step_core hP hM hMN hdt hLP hvel_bd hvel_tv hcflR hprev
    ((schemeStepEqDt_iff dt P LP K M N uPrev uNext).1 hstep)
  have hJ3_le : ∑ i : ZMod (2 * N), dt * discreteGrad P N uNext i * (vel (i + 1) - vel i) ≤ 0 := by
    have heq : ∑ i : ZMod (2 * N), dt * discreteGrad P N uNext i * (vel (i + 1) - vel i) =
        (dt * gridDx P N) * ∑ i : ZMod (2 * N),
          discreteGrad P N uNext i *
            discreteConvTheta (gridDx P N) (sigmaGrid K P M N) (discreteGrad P N uNext) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [vel]
      rw [discreteVelocity_eq_sum, discreteVelocity_eq_sum, ← Finset.sum_sub_distrib,
        discreteConvTheta_eq_sum]
      have hsum : ∑ j : ZMod (2 * N), (gridDx P N * sigmaGrid K P M N j * uNext (i + 1 - j) -
          gridDx P N * sigmaGrid K P M N j * uNext (i - j)) =
          ∑ j : ZMod (2 * N), gridDx P N * (gridDx P N * sigmaGrid K P M N j *
            discreteGrad P N uNext (i - j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [discreteGrad_def, show i - j + 1 = i + 1 - j by ring]
        field_simp [hdx.ne']
      rw [hsum, ← Finset.mul_sum]
      ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hdt.le hdx.le)
      (discrete_entropy_J3_nonpos hK hP hdx.le M (discreteGrad P N uNext))
  linarith

/-! ### Theorem 1: Trajectory Entropy Estimate and Well-Posedness (`\label{thm.scheme}`) -/

/-- Full-trajectory discrete gradient entropy estimate along any solution `u` satisfying the
a priori `L^∞`, gradient-nonnegativity, and `TV` bounds (`\label{gradentdis}`). -/
theorem discrete_entropy_trajectory_le {T P LP : ℝ} {K u₀ : ℝ → ℝ} {M N NT : ℕ}
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ}
    (hK : IsKernelH2 K) (hP : 0 < P) (hM : 0 < M) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hLP : 0 ≤ LP) (hcflR : SatisfiesCFLRatio T P LP K u₀ N NT)
    (hsol : IsSchemeSolution T P LP K u₀ M N NT u)
    (h_linf : ∀ n i, |u n i| ≤ linftyAlpha P LP T K u₀)
    (h_grad : ∀ n i, 0 ≤ discreteGrad P N (u n) i + LP)
    (h_tv : ∀ n, discreteTV (u n) ≤ periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K))
    (n : Fin (NT + 1)) :
    discreteGradientEntropy (P := P) LP (u n) ≤
      discreteGradientEntropy (P := P) LP (u 0) + discreteEntropyZeta T LP K * periodicTV P u₀ := by
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  have hdt : 0 < gridDt T NT := gridDt_pos hT hNT
  have hdx : 0 < gridDx P N := gridDx_pos hP hN
  have hcfl20 : 20 * linftyAlpha P LP T K u₀ * l1NormReal K * (gridDt T NT / gridDx P N) < 1 := by
    have hα := linftyAlpha_nonneg P LP T K u₀
    have hK_nn := l1NormReal_nonneg K
    have hr_nn : 0 ≤ gridDt T NT / gridDx P N := div_nonneg hdt.le hdx.le
    linarith [((satisfiesCFLRatio_iff T P LP K u₀ N NT).1 hcflR).2]
  let cstep : ℝ := 5 * gridDt T NT * l1NormReal K *
    (periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K)) *
    (1 / (Real.exp 1 * Real.log 2) + LP)
  have hind : ∀ (k : ℕ) (hk : k < NT + 1),
      discreteGradientEntropy (P := P) LP (u ⟨k, hk⟩) ≤
        discreteGradientEntropy (P := P) LP (u 0) + (k : ℝ) * cstep := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [show (⟨0, hk⟩ : Fin (NT + 1)) = 0 from Fin.ext rfl]
      simp
    | succ m ih =>
      intro hm1
      have hm_lt : m < NT := Nat.lt_of_succ_lt_succ hm1
      have hm_succ : m < NT + 1 := Nat.lt_succ_of_lt hm_lt
      let idx : Fin NT := ⟨m, hm_lt⟩
      have hstep_m : schemeStepEqDt (gridDt T NT) P LP K M N (u idx.castSucc) (u idx.succ) :=
        (schemeStepEqDt_iff _ _ _ _ _ _ _ _).2 ((schemeStepEq_iff _ _ _ _ _ _ _ _ _).1
          (((isSchemeSolution_iff T P LP K u₀ M N NT u).1 hsol).2 idx))
      have h_one := discrete_entropy_step_le hK hP hM hMN hdt hLP (h_linf idx.succ) hcfl20
        (h_grad idx.castSucc) hstep_m
      have htv_m : 5 * gridDt T NT * l1NormReal K * discreteTV (u idx.succ) *
          (1 / (Real.exp 1 * Real.log 2) + LP) ≤ cstep := by
        dsimp only [cstep]
        have hK_nn := l1NormReal_nonneg K
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        gcongr
        exact h_tv idx.succ
      have ih_m := ih hm_succ
      have hcast : u idx.castSucc = u ⟨m, hm_succ⟩ := rfl
      have hsucc : u idx.succ = u ⟨m + 1, hm1⟩ := rfl
      rw [hcast, hsucc] at h_one
      rw [hsucc] at htv_m
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
  have hcstep_nn : 0 ≤ cstep := by
    dsimp only [cstep]
    have hK_nn := l1NormReal_nonneg K
    have htv_nn := periodicTV_nonneg P u₀
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  have hn_le : (n.1 : ℝ) ≤ (NT : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp n.2)
  have hmul_le : (n.1 : ℝ) * cstep ≤ (NT : ℝ) * cstep :=
    mul_le_mul_of_nonneg_right hn_le hcstep_nn
  have hNT_eq : (NT : ℝ) * cstep = discreteEntropyZeta T LP K * periodicTV P u₀ := by
    dsimp only [cstep]
    rw [discreteEntropyZeta_def, gridDt_def]
    field_simp [Nat.cast_ne_zero.mpr hNT.ne']
  exact (hind n.1 n.2).trans (by linarith [hmul_le, hNT_eq])

/-- Well-posedness, uniform `L^∞`, gradient nonnegativity, `TV`, and discrete gradient entropy
bounds for `(H4)` initial data (`\label{thm.scheme}`, `\label{gradentdis}`). -/
theorem thm_scheme {T P LP : ℝ} {K u₀ du₀ : ℝ → ℝ} {M N NT : ℕ}
    (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P LP K u₀ NT) (hcflR : SatisfiesCFLRatio T P LP K u₀ N NT) :
    ∃! u : Fin (NT + 1) → ZMod (2 * N) → ℝ,
      IsSchemeSolution T P LP K u₀ M N NT u ∧
      (∀ n i, |u n i| ≤ linftyAlpha P LP T K u₀) ∧
      (∀ n i, 0 ≤ discreteGrad P N (u n) i + LP) ∧
      (∀ n, discreteTV (u n) ≤ periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K)) ∧
      (∀ n, discreteGradientEntropy (P := P) LP (u n) ≤
        discreteGradientEntropy (P := P) LP (u 0) +
          discreteEntropyZeta T LP K * periodicTV P u₀) := by
  obtain ⟨u, ⟨hsol, h_linf, h_grad, h_tv⟩, huniq⟩ :=
    scheme_wellposed hK h3 h4 hMN hT hNT hcflT hcflR
  obtain ⟨hP, hM⟩ := (isPeriodicParamsH3_iff P M).1 h3
  refine ⟨u, ⟨hsol, h_linf, h_grad, h_tv, fun n ↦
    discrete_entropy_trajectory_le hK hP hM hMN hT hNT h4.LP_nonneg hcflR hsol h_linf h_grad
      h_tv n⟩, ?_⟩
  rintro w ⟨hw_sol, hw_linf, hw_grad, hw_tv, _⟩
  exact huniq w ⟨hw_sol, hw_linf, hw_grad, hw_tv⟩

/-- Uniform-in-`P ≥ 1, M, N, NT` well-posedness and discrete gradient entropy bound for `(H1)`
initial data `periodicInitialData v₀ P` with `P`-independent constant `discreteEntropyZeta0`
(`\label{gradentdis}`). -/
theorem thm_scheme_periodicInitialData {T P : ℝ} {K v₀ dv₀ : ℝ → ℝ} {M N NT : ℕ}
    (hK : IsKernelH2 K) (hv : IsInitialDataH1 v₀ dv₀) (hP : 1 ≤ P) (hM : 0 < M)
    (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) NT)
    (hcflR : SatisfiesCFLRatio T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) N NT) :
    ∃! u : Fin (NT + 1) → ZMod (2 * N) → ℝ,
      IsSchemeSolution T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) M N NT u ∧
      (∀ n i, |u n i| ≤
        linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P)) ∧
      (∀ n i, 0 ≤ discreteGrad P N (u n) i + periodicSlopeLP v₀ P) ∧
      (∀ n, discreteTV (u n) ≤
        periodicTV P (periodicInitialData v₀ P) *
          Real.exp (10 * periodicSlopeLP v₀ P * T * l1NormReal K)) ∧
      (∀ n, discreteGradientEntropy (P := P) (periodicSlopeLP v₀ P) (u n) ≤
        discreteGradientEntropy (P := P) (periodicSlopeLP v₀ P) (u 0) +
          discreteEntropyZeta0 T K v₀ * periodicTV P (periodicInitialData v₀ P)) := by
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have h3 : IsPeriodicParamsH3 P M := (isPeriodicParamsH3_iff P M).2 ⟨hP0, hM⟩
  obtain ⟨h4, _, _⟩ := isPeriodicInitialDataH4_periodicInitialData hv hP
  obtain ⟨u, ⟨hsol, h_linf, h_grad, h_tv⟩, huniq⟩ :=
    scheme_wellposed hK h3 h4 hMN hT hNT hcflT hcflR
  have h_ent : ∀ n, discreteGradientEntropy (P := P) (periodicSlopeLP v₀ P) (u n) ≤
      discreteGradientEntropy (P := P) (periodicSlopeLP v₀ P) (u 0) +
        discreteEntropyZeta T (periodicSlopeLP v₀ P) K *
          periodicTV P (periodicInitialData v₀ P) :=
    fun n ↦ discrete_entropy_trajectory_le hK hP0 hM hMN hT hNT h4.LP_nonneg hcflR hsol h_linf
      h_grad h_tv n
  have hzeta_le := discreteEntropyZeta_le_discreteEntropyZeta0 hv hP hT.le K
  have htv_nn := periodicTV_nonneg P (periodicInitialData v₀ P)
  refine ⟨u, ⟨hsol, h_linf, h_grad, h_tv, fun n ↦ ?_⟩, ?_⟩
  · exact (h_ent n).trans (by gcongr)
  · rintro w ⟨hw_sol, hw_linf, hw_grad, hw_tv, _⟩
    exact huniq w ⟨hw_sol, hw_linf, hw_grad, hw_tv⟩

/-- Uniform `P`-independent bound on
`discreteEntropyZeta0 * periodicTV P (periodicInitialData v₀ P)` for `P ≥ 1`
(`\label{estimationL1P}`, `\label{defzeta}`). -/
theorem discreteEntropyZeta0_mul_periodicTV_le {T P : ℝ} {K v₀ dv₀ : ℝ → ℝ}
    (hv : IsInitialDataH1 v₀ dv₀) (hP : 1 ≤ P) (hT : 0 ≤ T) :
    discreteEntropyZeta0 T K v₀ * periodicTV P (periodicInitialData v₀ P) ≤
      4 * linftyNormReal v₀ * discreteEntropyZeta0 T K v₀ := by
  obtain ⟨_, _, htv_le⟩ := isPeriodicInitialDataH4_periodicInitialData hv hP
  have hz_nn := discreteEntropyZeta0_nonneg hT K v₀
  rw [mul_comm (4 * linftyNormReal v₀)]
  exact mul_le_mul_of_nonneg_left htv_le hz_nn

/-! ### Remark 8: Alternative Cell-Averaged Kernel Error Estimate (`\label{rem.alter2}`) -/

/-- Alternative discrete nonlocal velocity using `alternativeSigmaGrid`. -/
noncomputable def alternativeDiscreteVelocity (P : ℝ) (K : ℝ → ℝ) (M N : ℕ)
    (v : ZMod (2 * N) → ℝ) (i : ZMod (2 * N)) : ℝ :=
  ∑ j ∈ Finset.range (2 * N),
    gridDx P N * alternativeSigmaGrid K P M N (j : ZMod (2 * N)) * v (i - (j : ZMod (2 * N)))

/-- Definitional formula for `alternativeDiscreteVelocity`. -/
theorem alternativeDiscreteVelocity_def (P : ℝ) (K : ℝ → ℝ) (M N : ℕ)
    (v : ZMod (2 * N) → ℝ) (i : ZMod (2 * N)) :
    alternativeDiscreteVelocity P K M N v i = ∑ j ∈ Finset.range (2 * N),
      gridDx P N * alternativeSigmaGrid K P M N (j : ZMod (2 * N)) *
        v (i - (j : ZMod (2 * N))) := by
  rfl

/-- Summation over `ZMod (2 * N)` form of `alternativeDiscreteVelocity`. -/
theorem alternativeDiscreteVelocity_eq_sum (P : ℝ) (K : ℝ → ℝ) (M N : ℕ) [NeZero (2 * N)]
    (v : ZMod (2 * N) → ℝ) (i : ZMod (2 * N)) :
    alternativeDiscreteVelocity P K M N v i =
      ∑ j : ZMod (2 * N), gridDx P N * alternativeSigmaGrid K P M N j * v (i - j) :=
  sum_range_zmod_eq fun j ↦ gridDx P N * alternativeSigmaGrid K P M N j * v (i - j)

/-- Pointwise `L^∞` bound `|alternativeDiscreteVelocity P K M N v i| ≤ 5 ‖K‖_{L¹} B`
(`\label{rem.alter1}`). -/
theorem abs_alternativeDiscreteVelocity_le {K : ℝ → ℝ} (hK : Integrable K volume)
    {P : ℝ} (hP : 0 < P) {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N)
    {v : ZMod (2 * N) → ℝ} {B : ℝ} (hv : ∀ j, |v j| ≤ B) (i : ZMod (2 * N)) :
    |alternativeDiscreteVelocity P K M N v i| ≤ 5 * l1NormReal K * B := by
  have hB : 0 ≤ B := (abs_nonneg (v 0)).trans (hv 0)
  rw [alternativeDiscreteVelocity_def]
  calc |∑ j ∈ Finset.range (2 * N),
          gridDx P N * alternativeSigmaGrid K P M N (j : ZMod (2 * N)) *
            v (i - (j : ZMod (2 * N)))|
      ≤ ∑ j ∈ Finset.range (2 * N),
          |gridDx P N * alternativeSigmaGrid K P M N (j : ZMod (2 * N)) *
            v (i - (j : ZMod (2 * N)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ j ∈ Finset.range (2 * N),
          gridDx P N * |alternativeSigmaGrid K P M N (j : ZMod (2 * N))|) * B := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (gridDx_nonneg hP.le N)]
        exact mul_le_mul_of_nonneg_left (hv _) (mul_nonneg (gridDx_nonneg hP.le N) (abs_nonneg _))
    _ ≤ (5 * l1NormReal K) * B :=
        mul_le_mul_of_nonneg_right (sum_abs_alternativeSigmaGrid_range_le hK hP hM hMN) hB

/-- One-step semi-explicit equation using `alternativeDiscreteVelocity`
(`\label{def.alternative}`). -/
def alternativeSchemeStepEqDt (dt P LP : ℝ) (K : ℝ → ℝ) (M N : ℕ)
    (uPrev uNext : ZMod (2 * N) → ℝ) : Prop :=
  ∀ i : ZMod (2 * N), (uNext i - uPrev i) / dt =
    posPart (alternativeDiscreteVelocity P K M N uNext i) * discreteGrad P N uPrev i +
      (-negPart (alternativeDiscreteVelocity P K M N uNext i) *
        discreteGrad P N uPrev (i - 1)) +
      LP * alternativeDiscreteVelocity P K M N uNext i

/-- Logical characterization of `alternativeSchemeStepEqDt`. -/
@[simp]
theorem alternativeSchemeStepEqDt_iff (dt P LP : ℝ) (K : ℝ → ℝ) (M N : ℕ)
    (uPrev uNext : ZMod (2 * N) → ℝ) :
    alternativeSchemeStepEqDt dt P LP K M N uPrev uNext ↔
      ∀ i : ZMod (2 * N), (uNext i - uPrev i) / dt =
        posPart (alternativeDiscreteVelocity P K M N uNext i) * discreteGrad P N uPrev i +
          (-negPart (alternativeDiscreteVelocity P K M N uNext i) *
            discreteGrad P N uPrev (i - 1)) +
          LP * alternativeDiscreteVelocity P K M N uNext i := by
  exact Iff.rfl

/-- Derivative bound `∑_{|m| < M} |m| π / P` for `circleFejerKernel (T := 2 * P) M`. -/
noncomputable def fejerDerivBound (P : ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ioo (-(M : ℤ)) M, |(m : ℝ)| * Real.pi / P

/-- Definitional formula for `fejerDerivBound`. -/
theorem fejerDerivBound_def (P : ℝ) (M : ℕ) :
    fejerDerivBound P M = ∑ m ∈ Finset.Ioo (-(M : ℤ)) M, |(m : ℝ)| * Real.pi / P := by
  rfl

/-- Nonnegativity of `fejerDerivBound` for `0 ≤ P`. -/
theorem fejerDerivBound_nonneg {P : ℝ} (hP : 0 ≤ P) (M : ℕ) : 0 ≤ fejerDerivBound P M := by
  rw [fejerDerivBound_def]
  exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (mul_nonneg (abs_nonneg _) Real.pi_pos.le) hP

/-- Lipschitz bound on `x ↦ (circleFejerKernel (T := 2 * P) M (x : AddCircle (2 * P))).re`
(`‖∂_x F_M‖_{L^∞}`). -/
theorem abs_circleFejerKernel_re_sub_le {P : ℝ} (hP : 0 < P) (M : ℕ) (x y : ℝ) :
    |(AddCircle.circleFejerKernel (T := 2 * P) M (x : AddCircle (2 * P))).re -
        (AddCircle.circleFejerKernel (T := 2 * P) M (y : AddCircle (2 * P))).re| ≤
      fejerDerivBound P M * |x - y| := by
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  let g : ℝ → ℝ := fun t ↦
    (AddCircle.circleFejerKernel (T := 2 * P) M (t : AddCircle (2 * P))).re
  let g' : ℝ → ℝ := fun t ↦ ∑ m ∈ Finset.Ioo (-(M : ℤ)) M,
    (1 - |(m : ℝ)| / M) * (-(Real.pi * (m : ℝ) / P) * Real.sin (Real.pi * (m : ℝ) * t / P))
  have hg_eq : g = fun t ↦ ∑ m ∈ Finset.Ioo (-(M : ℤ)) M,
      (1 - |(m : ℝ)| / M) * Real.cos (Real.pi * (m : ℝ) * t / P) := by
    ext t
    dsimp only [g]
    rw [AddCircle.circleFejerKernel_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, fourier_coe_apply]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * m * t / ((2 * P : ℝ) : ℂ) =
        ((Real.pi * (m : ℝ) * t / P : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp [hP.ne']
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    rw [hg_eq]
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * (m : ℝ) * s / P) (Real.pi * (m : ℝ) / P) t := by
      simpa [mul_div_assoc] using ((hasDerivAt_id t).const_mul (Real.pi * (m : ℝ))).div_const P
    have hcos := (Real.hasDerivAt_cos _).comp t hlin
    exact (hcos.const_mul (1 - |(m : ℝ)| / M)).congr_deriv (by ring)
  have hbound : ∀ t : ℝ, ‖g' t‖ ≤ fejerDerivBound P M := fun t ↦ by
    rw [Real.norm_eq_abs]
    dsimp only [g']
    rw [fejerDerivBound_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    rw [abs_mul, abs_mul, abs_neg]
    have hM_pos : (0 : ℝ) < M := by
      rw [Finset.mem_Ioo] at hm
      exact_mod_cast (by omega : 0 < M)
    have hm_le : |(m : ℝ)| ≤ M := by
      rw [Finset.mem_Ioo] at hm
      exact abs_le.2 ⟨by exact_mod_cast hm.1.le, by exact_mod_cast hm.2.le⟩
    have hw_nn : 0 ≤ 1 - |(m : ℝ)| / M := sub_nonneg.2 ((div_le_one hM_pos).2 hm_le)
    have hw_le : |1 - |(m : ℝ)| / M| ≤ 1 := by
      rw [abs_of_nonneg hw_nn]
      linarith [div_nonneg (abs_nonneg (m : ℝ)) hM_pos.le]
    have hpi : |Real.pi * (m : ℝ) / P| = |(m : ℝ)| * Real.pi / P := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hP, mul_comm Real.pi]
    have hsin : |Real.sin (Real.pi * (m : ℝ) * t / P)| ≤ 1 := Real.abs_sin_le_one _
    calc |1 - |(m : ℝ)| / M| * (|Real.pi * (m : ℝ) / P| * |Real.sin (Real.pi * (m : ℝ) * t / P)|)
        ≤ 1 * ((|(m : ℝ)| * Real.pi / P) * 1) := by
          rw [hpi]
          gcongr
      _ = |(m : ℝ)| * Real.pi / P := by ring
  simpa [g, Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) (fun t _ ↦ hbound t) (mem_univ y) (mem_univ x)

private lemma periodic_modifiedPeriodicKernel_de (K : ℝ → ℝ) (P : ℝ) (M : ℕ) :
    Function.Periodic (fun x : ℝ ↦ modifiedPeriodicKernel K P M (x : AddCircle (2 * P)))
      (2 * P) := fun x ↦ by
  dsimp only
  rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]

private lemma intervalIntegrable_modifiedPeriodicKernel_de {K : ℝ → ℝ}
    (hK : Integrable K volume) {P : ℝ} (hP : 0 < P) (M : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ modifiedPeriodicKernel K P M (x : AddCircle (2 * P)))
      volume a b := by
  have hint_P : IntervalIntegrable (fun x : ℝ ↦ modifiedPeriodicKernel K P M
      (x : AddCircle (2 * P))) volume (-P) (-P + 2 * P) := by
    rw [show -P + 2 * P = P by ring, intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hpk : IntegrableOn (fun x : ℝ ↦ periodicKernel K P (x : AddCircle (2 * P)))
        (Ioc (-P) P) volume := (hK.ofReal.integrableOn).congr_fun
      (fun x hx ↦ (periodicKernel_coe_apply K hP hx).symm) measurableSet_Ioc
    have hfej : IntegrableOn (fun x : ℝ ↦ ((2 / P * kernelTailMass K P : ℝ) : ℂ) *
        AddCircle.circleFejerKernel (T := 2 * P) (2 * M) (x : AddCircle (2 * P)))
        (Ioc (-P) P) volume :=
      ((continuous_const.mul ((AddCircle.continuous_circleFejerKernel (T := 2 * P) (2 * M)).comp
        continuous_quotient_mk')).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    exact (hpk.sub hfej).congr_fun
      (fun _ _ ↦ by simp only [modifiedPeriodicKernel_def, Pi.sub_apply]) measurableSet_Ioc
  exact (periodic_modifiedPeriodicKernel_de K P M).intervalIntegrable (by linarith) hint_P a b

private lemma intervalIntegrable_re {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x ↦ (f x).re) volume a b :=
  ⟨Complex.reCLM.integrable_comp hf.1, Complex.reCLM.integrable_comp hf.2⟩

/-- Difference bound `|alternativeSigmaGrid K P M N j - sigmaGrid K P M N j|`
(`\label{est_N_NT}`). -/
theorem abs_alternativeSigmaGrid_sub_sigmaGrid_le {K : ℝ → ℝ} (hK : Integrable K volume)
    {P : ℝ} (hP : 0 < P) {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N) (j : ZMod (2 * N)) :
    |alternativeSigmaGrid K P M N j - sigmaGrid K P M N j| ≤
      (5 * gridDx P N / (4 * P)) * l1NormReal K * fejerDerivBound P M := by
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  have hdx : 0 < gridDx P N := gridDx_pos hP hN
  let _ : Fact (0 < 2 * P) := ⟨by linarith⟩
  let F := AddCircle.circleFejerKernel (T := 2 * P) M
  let modK := modifiedPeriodicKernel K P M
  let xj : ℝ := gridPoint P N j
  let dx : ℝ := gridDx P N
  have hmod_int := integrable_modifiedPeriodicKernel (P := P) hK M
  have h_re_prod : ∀ z w : AddCircle (2 * P), (F z * modK w).re = (F z).re * (modK w).re :=
    fun z w ↦ by rw [Complex.mul_re, AddCircle.circleFejerKernel_im, zero_mul, sub_zero]
  have h_integrand_int : ∀ (c a b : ℝ),
      IntervalIntegrable (fun x : ℝ ↦
        (F ((c : AddCircle (2 * P)) - (x : AddCircle (2 * P)))).re *
          (modK (x : AddCircle (2 * P))).re) volume a b := fun c a b ↦ by
    have hmk : Continuous (fun x : ℝ ↦ (x : AddCircle (2 * P))) := continuous_quotient_mk'
    have hcont : Continuous (fun x : ℝ ↦
        (F ((c : AddCircle (2 * P)) - (x : AddCircle (2 * P)))).re) :=
      Complex.continuous_re.comp
        ((AddCircle.continuous_circleFejerKernel M).comp (continuous_const.sub hmk))
    have hmod_re : IntervalIntegrable
        (fun x : ℝ ↦ (modK (x : AddCircle (2 * P))).re) volume a b :=
      intervalIntegrable_re (intervalIntegrable_modifiedPeriodicKernel_de hK hP M a b)
    exact hmod_re.continuousOn_mul hcont.continuousOn
  let c : ℕ → ℝ := fun k ↦ (k : ℝ) * dx - dx / 2
  have hc_eq : ∀ i ∈ Finset.range (2 * N),
      c i = gridPoint P N (i : ZMod (2 * N)) - dx / 2 ∧
        c (i + 1) = gridPoint P N (i : ZMod (2 * N)) + dx / 2 := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    rw [gridPoint_coe_natCast P hi]
    dsimp only [c, dx]
    constructor
    · rfl
    · push_cast; ring
  have hσ_rep : sigmaGrid K P M N j = (2 * P)⁻¹ * ∑ i ∈ Finset.range (2 * N),
      ∫ x in c i..c (i + 1),
        (F ((xj : AddCircle (2 * P)) - (x : AddCircle (2 * P)))).re *
          (modK (x : AddCircle (2 * P))).re := by
    rw [sigmaGrid_def, cesaroRealKernel_def, cesaroKernel_apply_of_pos,
      AddCircle.circleCesaroMean_eq_circleConv M hmod_int, AddCircle.circleConv_eq_swap]
    have hint_haar : Integrable
        (fun y : AddCircle (2 * P) ↦ F ((xj : AddCircle (2 * P)) - y) * modK y)
        AddCircle.haarAddCircle := by
      have hcont : Continuous (fun y : AddCircle (2 * P) ↦ F ((xj : AddCircle (2 * P)) - y)) :=
        (AddCircle.continuous_circleFejerKernel M).comp
          (continuous_const.sub (continuous_id : Continuous fun y : AddCircle (2 * P) ↦ y))
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
      refine (hmod_int.norm.const_mul (max C 0)).mono'
        (hcont.aestronglyMeasurable.mul hmod_int.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC y (mem_univ y)).trans (le_max_left _ _)) (norm_nonneg _)
    have hre_haar : (∫ y : AddCircle (2 * P),
          F ((xj : AddCircle (2 * P)) - y) * modK y ∂AddCircle.haarAddCircle).re =
        ∫ y : AddCircle (2 * P),
          (F ((xj : AddCircle (2 * P)) - y) * modK y).re ∂AddCircle.haarAddCircle :=
      (Complex.reCLM.integral_comp_comm hint_haar).symm
    have hpre := AddCircle.integral_preimage (2 * P) (-dx / 2)
      (fun y : AddCircle (2 * P) ↦ (F ((xj : AddCircle (2 * P)) - y) * modK y).re)
    have hhaar_real : ∫ y : AddCircle (2 * P),
          (F ((xj : AddCircle (2 * P)) - y) * modK y).re ∂AddCircle.haarAddCircle =
        (2 * P)⁻¹ * ∫ x in (-dx / 2)..(-dx / 2 + 2 * P),
          (F ((xj : AddCircle (2 * P)) - (x : AddCircle (2 * P)))).re *
            (modK (x : AddCircle (2 * P))).re := by
      rw [AddCircle.integral_haarAddCircle, smul_eq_mul, ← hpre,
        ← intervalIntegral.integral_of_le (by linarith : -dx / 2 ≤ -dx / 2 + 2 * P)]
      congr 1
      exact intervalIntegral.integral_congr fun x _ ↦ h_re_prod _ _
    have hsum_adj : ∑ i ∈ Finset.range (2 * N), ∫ x in c i..c (i + 1),
          (F ((xj : AddCircle (2 * P)) - (x : AddCircle (2 * P)))).re *
            (modK (x : AddCircle (2 * P))).re =
        ∫ x in (-dx / 2)..(-dx / 2 + 2 * P),
          (F ((xj : AddCircle (2 * P)) - (x : AddCircle (2 * P)))).re *
            (modK (x : AddCircle (2 * P))).re := by
      rw [intervalIntegral.sum_integral_adjacent_intervals
        (fun k _ ↦ h_integrand_int xj (c k) (c (k + 1))),
        show c 0 = -dx / 2 by dsimp only [c]; simp; ring,
        show c (2 * N) = -dx / 2 + 2 * P by
          dsimp only [c, dx]
          push_cast
          rw [gridDx_def]
          field_simp [Nat.cast_ne_zero.mpr hN.ne']
          ring]
    simp_rw [smul_eq_mul]
    rw [hre_haar, hhaar_real, hsum_adj]
  have halt_rep : alternativeSigmaGrid K P M N j = (2 * P)⁻¹ * ∑ i ∈ Finset.range (2 * N),
      ∫ x in c i..c (i + 1),
        (F ((xj - gridPoint P N (i : ZMod (2 * N)) : ℝ) : AddCircle (2 * P))).re *
          (modK (x : AddCircle (2 * P))).re := by
    rw [alternativeSigmaGrid_def]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hci, hci1⟩ := hc_eq i hi
    rw [hci, hci1, alternativeModifiedCellAvg_def, gridPoint_coe_sub, ← AddCircle.coe_sub,
      intervalIntegral.integral_const_mul]
    dsimp only [F, modK, dx, xj]
    rw [mul_comm (gridDx P N), mul_assoc _ (gridDx P N) _, mul_inv_cancel_left₀ hdx.ne']
  have hdiff : alternativeSigmaGrid K P M N j - sigmaGrid K P M N j =
      (2 * P)⁻¹ * ∑ i ∈ Finset.range (2 * N), ∫ x in c i..c (i + 1),
        ((F ((xj - gridPoint P N (i : ZMod (2 * N)) : ℝ) : AddCircle (2 * P))).re -
          (F ((xj - x : ℝ) : AddCircle (2 * P))).re) *
          (modK (x : AddCircle (2 * P))).re := by
    rw [halt_rep, hσ_rep, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h1 : IntervalIntegrable (fun x : ℝ ↦
        (F ((xj - gridPoint P N (i : ZMod (2 * N)) : ℝ) : AddCircle (2 * P))).re *
          (modK (x : AddCircle (2 * P))).re) volume (c i) (c (i + 1)) :=
      (intervalIntegrable_re (intervalIntegrable_modifiedPeriodicKernel_de hK hP M _ _)).const_mul _
    have h2 : IntervalIntegrable (fun x : ℝ ↦
        (F ((xj : AddCircle (2 * P)) - (x : AddCircle (2 * P)))).re *
          (modK (x : AddCircle (2 * P))).re) volume (c i) (c (i + 1)) :=
      h_integrand_int xj (c i) (c (i + 1))
    rw [← intervalIntegral.integral_sub h1 h2]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [← AddCircle.coe_sub (2 * P) xj x]; ring
  have hterm_le : ∀ i ∈ Finset.range (2 * N),
      |∫ x in c i..c (i + 1),
          ((F ((xj - gridPoint P N (i : ZMod (2 * N)) : ℝ) : AddCircle (2 * P))).re -
            (F ((xj - x : ℝ) : AddCircle (2 * P))).re) *
            (modK (x : AddCircle (2 * P))).re| ≤
        (fejerDerivBound P M * (dx / 2)) *
          ∫ x in c i..c (i + 1), ‖modK (x : AddCircle (2 * P))‖ := fun i hi ↦ by
    obtain ⟨hci, hci1⟩ := hc_eq i hi
    have hci_le : c i ≤ c (i + 1) := by rw [hci, hci1]; linarith
    refine (intervalIntegral.abs_integral_le_integral_abs hci_le).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    have hleft_int : IntervalIntegrable (fun x : ℝ ↦
        |((F ((xj - gridPoint P N (i : ZMod (2 * N)) : ℝ) : AddCircle (2 * P))).re -
          (F ((xj - x : ℝ) : AddCircle (2 * P))).re) *
          (modK (x : AddCircle (2 * P))).re|) volume (c i) (c (i + 1)) := by
      have h1 : IntervalIntegrable (fun x : ℝ ↦
          (F ((xj - gridPoint P N (i : ZMod (2 * N)) : ℝ) : AddCircle (2 * P))).re *
            (modK (x : AddCircle (2 * P))).re) volume (c i) (c (i + 1)) :=
        (intervalIntegrable_re
          (intervalIntegrable_modifiedPeriodicKernel_de hK hP M _ _)).const_mul _
      have h2 : IntervalIntegrable (fun x : ℝ ↦
          (F ((xj - x : ℝ) : AddCircle (2 * P))).re *
            (modK (x : AddCircle (2 * P))).re) volume (c i) (c (i + 1)) := by
        simpa only [AddCircle.coe_sub] using h_integrand_int xj (c i) (c (i + 1))
      refine (h1.sub h2).abs.congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      ring_nf
    have hright_int : IntervalIntegrable (fun x : ℝ ↦
        (fejerDerivBound P M * (dx / 2)) * ‖modK (x : AddCircle (2 * P))‖)
        volume (c i) (c (i + 1)) :=
      (intervalIntegrable_modifiedPeriodicKernel_de hK hP M _ _).norm.const_mul _
    refine intervalIntegral.integral_mono_on hci_le hleft_int hright_int fun x hx ↦ ?_
    rw [abs_mul]
    have hx_dist : |(xj - gridPoint P N (i : ZMod (2 * N))) - (xj - x)| ≤ dx / 2 := by
      rw [show (xj - gridPoint P N (i : ZMod (2 * N))) - (xj - x) =
        x - gridPoint P N (i : ZMod (2 * N)) by ring, abs_le]
      rw [hci, hci1] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hlip := (abs_circleFejerKernel_re_sub_le hP M _ _).trans
      (mul_le_mul_of_nonneg_left hx_dist (fejerDerivBound_nonneg hP.le M))
    exact mul_le_mul hlip (Complex.abs_re_le_norm _) (abs_nonneg _)
      (mul_nonneg (fejerDerivBound_nonneg hP.le M) (by linarith))
  have hsum_norm : ∑ i ∈ Finset.range (2 * N),
      ∫ x in c i..c (i + 1), ‖modK (x : AddCircle (2 * P))‖ ≤ 5 * l1NormReal K := by
    have hper_norm : Function.Periodic
        (fun x : ℝ ↦ ‖modK (x : AddCircle (2 * P))‖) (2 * P) := fun x ↦
      congrArg norm (periodic_modifiedPeriodicKernel_de K P M x)
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ (intervalIntegrable_modifiedPeriodicKernel_de hK hP M (c k) (c (k + 1))).norm),
      show c 0 = -dx / 2 by dsimp only [c]; simp; ring,
      show c (2 * N) = -dx / 2 + 2 * P by
        dsimp only [c, dx]; push_cast; rw [gridDx_def]
        field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring,
      hper_norm.intervalIntegral_add_eq (-dx / 2) (-P), show -P + 2 * P = P by ring]
    exact integral_norm_modifiedPeriodicKernel_le hK hP hM
  have h2P_inv_nn : 0 ≤ (2 * P)⁻¹ := inv_nonneg.2 (by linarith)
  have hfac_nn : 0 ≤ (2 * P)⁻¹ * (fejerDerivBound P M * (dx / 2)) :=
    mul_nonneg h2P_inv_nn (mul_nonneg (fejerDerivBound_nonneg hP.le M) (by linarith))
  rw [hdiff, abs_mul, abs_of_nonneg h2P_inv_nn]
  calc (2 * P)⁻¹ * |∑ i ∈ Finset.range (2 * N), ∫ x in c i..c (i + 1),
          ((F ((xj - gridPoint P N (i : ZMod (2 * N)) : ℝ) : AddCircle (2 * P))).re -
            (F ((xj - x : ℝ) : AddCircle (2 * P))).re) *
            (modK (x : AddCircle (2 * P))).re|
      ≤ (2 * P)⁻¹ * ∑ i ∈ Finset.range (2 * N), |∫ x in c i..c (i + 1),
          ((F ((xj - gridPoint P N (i : ZMod (2 * N)) : ℝ) : AddCircle (2 * P))).re -
            (F ((xj - x : ℝ) : AddCircle (2 * P))).re) *
            (modK (x : AddCircle (2 * P))).re| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) h2P_inv_nn
    _ ≤ (2 * P)⁻¹ * ∑ i ∈ Finset.range (2 * N), (fejerDerivBound P M * (dx / 2)) *
          ∫ x in c i..c (i + 1), ‖modK (x : AddCircle (2 * P))‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) h2P_inv_nn
    _ = (2 * P)⁻¹ * (fejerDerivBound P M * (dx / 2)) *
          ∑ i ∈ Finset.range (2 * N), ∫ x in c i..c (i + 1), ‖modK (x : AddCircle (2 * P))‖ := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (2 * P)⁻¹ * (fejerDerivBound P M * (dx / 2)) * (5 * l1NormReal K) :=
        mul_le_mul_of_nonneg_left hsum_norm hfac_nn
    _ = (5 * dx / (4 * P)) * l1NormReal K * fejerDerivBound P M := by ring

/-- One-step discrete gradient entropy estimate for the alternative cell-averaged scheme
`alternativeSchemeStepEqDt` (`\label{est_N_NT}`). -/
theorem discrete_entropy_step_alternative_le {dt P LP B : ℝ} {K : ℝ → ℝ} {M N : ℕ}
    (hK : IsKernelH2 K) (hP : 0 < P) (hM : 0 < M) (hMN : M ≤ N) (hdt : 0 < dt) (hLP : 0 ≤ LP)
    {uPrev uNext : ZMod (2 * N) → ℝ} (huNext : ∀ i, |uNext i| ≤ B)
    (hcflR : 20 * B * l1NormReal K * (dt / gridDx P N) < 1)
    (hprev : ∀ i, 0 ≤ discreteGrad P N uPrev i + LP)
    (hstep : alternativeSchemeStepEqDt dt P LP K M N uPrev uNext) :
    discreteGradientEntropy (P := P) LP uNext ≤
      discreteGradientEntropy (P := P) LP uPrev +
        5 * dt * l1NormReal K * discreteTV uNext * (1 / (Real.exp 1 * Real.log 2) + LP) +
        dt * (discreteTV uNext) ^ 2 *
          ((5 * gridDx P N / (4 * P)) * l1NormReal K * fejerDerivBound P M) := by
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  let _ : NeZero (2 * N) := ⟨by omega⟩
  have hdx : 0 < gridDx P N := gridDx_pos hP hN
  let vel : ZMod (2 * N) → ℝ := alternativeDiscreteVelocity P K M N uNext
  have hvel_bd : ∀ i, |vel i| ≤ 5 * l1NormReal K * B :=
    fun i ↦ abs_alternativeDiscreteVelocity_le hK.integrable hP hM hMN huNext i
  have hvel_tv : (∑ i : ZMod (2 * N), |vel (i + 1) - vel i|) ≤
      5 * l1NormReal K * discreteTV uNext := by
    simp only [vel, alternativeDiscreteVelocity_eq_sum]
    exact sum_abs_conv_vel_sub_le hP
      (sum_abs_alternativeSigmaGrid_le hK.integrable hP hM hMN) uNext
  have hcore := discrete_entropy_step_core hP hM hMN hdt hLP hvel_bd hvel_tv hcflR hprev
    ((alternativeSchemeStepEqDt_iff dt P LP K M N uPrev uNext).1 hstep)
  let err : ℝ := (5 * gridDx P N / (4 * P)) * l1NormReal K * fejerDerivBound P M
  let θ : ZMod (2 * N) → ℝ := discreteGrad P N uNext
  have hsplit : ∑ i : ZMod (2 * N), dt * discreteGrad P N uNext i * (vel (i + 1) - vel i) =
      (∑ i : ZMod (2 * N), dt * θ i * ∑ j : ZMod (2 * N),
        gridDx P N * (alternativeSigmaGrid K P M N j - sigmaGrid K P M N j) *
          (uNext (i + 1 - j) - uNext (i - j))) +
      (dt * gridDx P N) * ∑ i : ZMod (2 * N),
        θ i * discreteConvTheta (gridDx P N) (sigmaGrid K P M N) θ i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [vel]
    rw [alternativeDiscreteVelocity_eq_sum, alternativeDiscreteVelocity_eq_sum,
      ← Finset.sum_sub_distrib, discreteConvTheta_eq_sum]
    have h1 : ∑ j : ZMod (2 * N),
          (gridDx P N * alternativeSigmaGrid K P M N j * uNext (i + 1 - j) -
            gridDx P N * alternativeSigmaGrid K P M N j * uNext (i - j)) =
        (∑ j : ZMod (2 * N),
          gridDx P N * (alternativeSigmaGrid K P M N j - sigmaGrid K P M N j) *
            (uNext (i + 1 - j) - uNext (i - j))) +
        gridDx P N * ∑ j : ZMod (2 * N),
          gridDx P N * sigmaGrid K P M N j * θ (i - j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [θ]
      rw [discreteGrad_def, show i - j + 1 = i + 1 - j by ring]
      field_simp [hdx.ne']
      ring
    rw [h1]
    dsimp only [θ]
    ring
  have hJ32_le : (dt * gridDx P N) * ∑ i : ZMod (2 * N),
      θ i * discreteConvTheta (gridDx P N) (sigmaGrid K P M N) θ i ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hdt.le hdx.le)
      (discrete_entropy_J3_nonpos hK hP hdx.le M θ)
  have hJ31_le : ∑ i : ZMod (2 * N), dt * θ i * ∑ j : ZMod (2 * N),
      gridDx P N * (alternativeSigmaGrid K P M N j - sigmaGrid K P M N j) *
        (uNext (i + 1 - j) - uNext (i - j)) ≤
      dt * (discreteTV uNext) ^ 2 * err := by
    have hpt : ∀ i : ZMod (2 * N),
        dt * θ i * ∑ j : ZMod (2 * N),
          gridDx P N * (alternativeSigmaGrid K P M N j - sigmaGrid K P M N j) *
            (uNext (i + 1 - j) - uNext (i - j)) ≤
          dt * err * |uNext (i + 1) - uNext i| * discreteTV uNext := fun i ↦ by
      have hterm : ∑ j : ZMod (2 * N),
            |gridDx P N * (alternativeSigmaGrid K P M N j - sigmaGrid K P M N j) *
              (uNext (i + 1 - j) - uNext (i - j))| ≤
          gridDx P N * err * discreteTV uNext := by
        calc ∑ j : ZMod (2 * N),
              |gridDx P N * (alternativeSigmaGrid K P M N j - sigmaGrid K P M N j) *
                (uNext (i + 1 - j) - uNext (i - j))|
            ≤ ∑ j : ZMod (2 * N), gridDx P N * err * |uNext (i + 1 - j) - uNext (i - j)| := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_mul, abs_of_pos hdx]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (abs_alternativeSigmaGrid_sub_sigmaGrid_le hK.integrable hP hM hMN j) hdx.le)
                (abs_nonneg _)
          _ = gridDx P N * err * ∑ j : ZMod (2 * N), |uNext (i + 1 - j) - uNext (i - j)| := by
              rw [← Finset.mul_sum]
          _ = gridDx P N * err * discreteTV uNext := by
              rw [discreteTV_eq_sum]
              congr 1
              exact (Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j ↦ by
                simp only [Equiv.subLeft_apply, sub_sub_cancel]
                rw [show i + 1 - (i - j) = j + 1 by ring]).symm
      have habs := le_abs_self (dt * θ i * ∑ j : ZMod (2 * N),
        gridDx P N * (alternativeSigmaGrid K P M N j - sigmaGrid K P M N j) *
          (uNext (i + 1 - j) - uNext (i - j)))
      rw [abs_mul, abs_mul, abs_of_pos hdt] at habs
      have hθi : |θ i| * gridDx P N = |uNext (i + 1) - uNext i| := by
        dsimp only [θ]
        rw [discreteGrad_def, abs_div, abs_of_pos hdx, div_mul_cancel₀ _ hdx.ne']
      calc dt * θ i * ∑ j : ZMod (2 * N),
              gridDx P N * (alternativeSigmaGrid K P M N j - sigmaGrid K P M N j) *
                (uNext (i + 1 - j) - uNext (i - j))
          ≤ dt * |θ i| * ∑ j : ZMod (2 * N),
              |gridDx P N * (alternativeSigmaGrid K P M N j - sigmaGrid K P M N j) *
                (uNext (i + 1 - j) - uNext (i - j))| := by
            refine habs.trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (mul_nonneg hdt.le (abs_nonneg _)))
        _ ≤ dt * |θ i| * (gridDx P N * err * discreteTV uNext) :=
            mul_le_mul_of_nonneg_left hterm (mul_nonneg hdt.le (abs_nonneg _))
        _ = dt * err * (|θ i| * gridDx P N) * discreteTV uNext := by ring
        _ = dt * err * |uNext (i + 1) - uNext i| * discreteTV uNext := by rw [hθi]
    refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← discreteTV_eq_sum]
    ring
  have hJ3_tot : ∑ i : ZMod (2 * N), dt * discreteGrad P N uNext i * (vel (i + 1) - vel i) ≤
      dt * (discreteTV uNext) ^ 2 * err := by
    rw [hsplit]
    linarith
  dsimp only [err] at hJ3_tot
  linarith

end Papers.arxiv_2501_18428
