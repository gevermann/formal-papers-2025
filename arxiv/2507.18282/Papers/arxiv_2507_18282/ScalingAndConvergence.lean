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

public import PaperLib.Analysis.SpecialFunctions.CosineFilterRange
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2507_18282.ContinuousWaveHoltz

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Scaling, Complexity Bounds, and Simultaneous Iteration Convergence for EigenWave

This module formalizes the complexity scaling bounds, implicit-versus-explicit cost analysis,
Arnoldi memory and matrix-vector product bounds, simultaneous iteration algorithm, and
filter-width convergence-rate estimation for EigenWave under standard Lean axioms:

1. **Mesh-independent convergence and $O(N)$ scaling**: continuity of the continuous WaveHoltz
   filter `waveHoltzBeta` and convergence-rate ratios under mesh refinement, inverse-distance
   damping and uniform `< 1 / 2` suppression of poorly resolved high-frequency modes, and linear
   $O(N)$ total work scaling under fixed implicit time-steps per period and bounded wave-solves.
2. **Repaired implicit vs. explicit CPU ratio**: points per wavelength `N_PPW`, exact CPU-time
   ratio identity cancelling both `N` and `N_p` under the physical CFL condition
   `dt = K_CFL * h / c`, sharp break-even threshold, and vanishing ratio as `h → 0⁺`.
3. **Arnoldi storage and wave-solve lower bounds**: default subspace dimension
   `N_a = 2 * N_r + 1`, storage count `(2 * N_r + 1) * N`, and exact lower bound
   `N_mv / N_r ≥ 2` when `N_mv ≥ N_a - 1`.
4. **Simultaneous iteration and quantitative subspace convergence**: thin-QR simultaneous
   iteration steps, invariant-subspace characterization via zero Rayleigh–Ritz residual,
   column-space equivalence with block powers `A^k V_0`, explicit geometric error bound at rate
   `|β_{N_a + 1} / β_{N_r}|`, and a non-degenerate `Fin 3` witness.
5. **Filter-width inversion and asymptotic `N_p`-invariance**: unique inversion of
   `β(1 + δ; 1) = β_r` on `[0, 1 / (4 * N_p)]` for `β_r ∈ [7 / 10, 1]`, the estimated simultaneous
   iteration convergence rate `siEstimatedCR`, `O(N_p⁻²)` convergence to the limiting sinc
   profile, and `N_p`-independent asymptotic limits for `N_p * δ(β_r)` and `siEstimatedCR`.

## Source correspondence

Corresponds to Section 5 (`tex/usingExistingEigenvalueRoutines.tex`), Section 7
(`tex/optimalAlgorithm.tex`), and Appendix C (`tex/properties.tex`,
`tex/implicitVersusExplicit.tex`, `tex/convergenceProperties.tex`,
`tex/convergenceRateEstimation.tex`, `tex/simultaneousIterationAlgorithm.tex`) of
`arXiv:2507.18282`.
-/

public section

namespace Papers.arxiv_2507_18282

open Asymptotics Filter Matrix Real Set
open scoped Matrix Topology

/-! ### 1. Mesh-Independent Convergence, High-Frequency Damping, and $O(N)$ Work Scaling -/

section MeshIndependentAndScaling

private lemma waveHoltzBeta_one_eq (N_p : ℕ) (x : ℝ) :
    waveHoltzBeta N_p 1 x = Real.cosineFilter 1 (2 * Real.pi * (N_p : ℝ)) (1 / 2) x := by
  rw [waveHoltzBeta_def, waveHoltzFinalTime_def, div_one, mul_comm]

/-- Continuity of the continuous WaveHoltz filter function `λ ↦ β(λ; ω)`. -/
@[fun_prop]
theorem continuous_waveHoltzBeta (N_p : ℕ) (ω : ℝ) : Continuous (waveHoltzBeta N_p ω) := by
  have hfun : waveHoltzBeta N_p ω =
      Real.cosineFilter ω (waveHoltzFinalTime N_p ω) (1 / 2) :=
    funext (waveHoltzBeta_def N_p ω)
  rw [hfun]
  exact Real.continuous_cosineFilter ω (waveHoltzFinalTime N_p ω) (1 / 2)

/-- Mesh-independent filter convergence: if discrete eigenvalues `λ_h` converge to `λ`, then the
filtered eigenvalues `β(λ_h; ω)` converge to `β(λ; ω)`. -/
theorem tendsto_waveHoltzBeta_of_tendsto {N_p : ℕ} {ω lam : ℝ} {lam_h : ℕ → ℝ}
    (hlam : Tendsto lam_h atTop (𝓝 lam)) :
    Tendsto (fun k ↦ waveHoltzBeta N_p ω (lam_h k)) atTop (𝓝 (waveHoltzBeta N_p ω lam)) :=
  ((continuous_waveHoltzBeta N_p ω).tendsto lam).comp hlam

/-- Mesh-independent asymptotic convergence rate: if discrete eigenvalues `λ_{h,1} → λ_1` and
`λ_{h,2} → λ_2` with `β(λ_1; ω) ≠ 0`, then `|β(λ_{h,2}; ω) / β(λ_{h,1}; ω)|` converges to
`|β(λ_2; ω) / β(λ_1; ω)|`. -/
theorem tendsto_abs_waveHoltzBeta_div_of_tendsto {N_p : ℕ} {ω lam₁ lam₂ : ℝ}
    {lam_h₁ lam_h₂ : ℕ → ℝ} (h1 : Tendsto lam_h₁ atTop (𝓝 lam₁))
    (h2 : Tendsto lam_h₂ atTop (𝓝 lam₂)) (hβ₁ : waveHoltzBeta N_p ω lam₁ ≠ 0) :
    Tendsto (fun k ↦ |waveHoltzBeta N_p ω (lam_h₂ k) / waveHoltzBeta N_p ω (lam_h₁ k)|) atTop
      (𝓝 |waveHoltzBeta N_p ω lam₂ / waveHoltzBeta N_p ω lam₁|) :=
  ((tendsto_waveHoltzBeta_of_tendsto h2).div (tendsto_waveHoltzBeta_of_tendsto h1) hβ₁).abs

/-- Inverse-distance high-frequency damping bound for modes above the target frequency `ω`:
`|β(λ_h; ω)| ≤ 3 * ω / (4 * π * N_p * (λ_h - ω))` whenever `ω < λ_h`. -/
theorem abs_waveHoltzBeta_le_of_gt {N_p : ℕ} {ω lam_h : ℝ} (hN : 0 < N_p) (hω : 0 < ω)
    (hlam : ω < lam_h) :
    |waveHoltzBeta N_p ω lam_h| ≤ 3 * ω / (4 * Real.pi * (N_p : ℝ) * (lam_h - ω)) := by
  rw [waveHoltzBeta_scale hN hω lam_h, waveHoltzBeta_one_eq]
  have hle := Real.abs_cosineFilter_half_le_of_gt hN ((one_lt_div hω).mpr hlam)
  have heq : 3 / (4 * Real.pi * (N_p : ℝ) * (lam_h / ω - 1)) =
      3 * ω / (4 * Real.pi * (N_p : ℝ) * (lam_h - ω)) := by
    have hω' : ω ≠ 0 := hω.ne'
    have hsub : lam_h - ω ≠ 0 := sub_ne_zero.mpr hlam.ne'
    field_simp
  exact hle.trans_eq heq

/-- Uniform sidelobe suppression for high-frequency discrete modes: whenever
`(1 + 1 / (2 * N_p)) * ω ≤ λ_h`, the filter response satisfies `|β(λ_h; ω)| < 1 / 2`. -/
theorem abs_waveHoltzBeta_lt_half_of_ge {N_p : ℕ} {ω lam_h : ℝ} (hN : 0 < N_p) (hω : 0 < ω)
    (hlam : (1 + 1 / (2 * (N_p : ℝ))) * ω ≤ lam_h) :
    |waveHoltzBeta N_p ω lam_h| < 1 / 2 := by
  rw [waveHoltzBeta_scale hN hω lam_h, waveHoltzBeta_one_eq]
  exact Real.abs_cosineFilter_half_lt_half_of_ge hN ((le_div_iff₀ hω).mpr hlam)

/-- High-frequency decay: `β(λ; ω) → 0` as `λ → +∞`. -/
theorem tendsto_waveHoltzBeta_atTop {N_p : ℕ} {ω : ℝ} (hN : 0 < N_p) (hω : 0 < ω) :
    Tendsto (waveHoltzBeta N_p ω) atTop (𝓝 0) := by
  have hdom : Tendsto (fun x : ℝ ↦ 3 * ω / (4 * Real.pi * (N_p : ℝ) * (x - ω))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by positivity)
        (tendsto_atTop_add_const_right atTop (-ω) tendsto_id))
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_gt_atTop ω] with x hx
  rw [Real.norm_eq_abs]
  exact abs_waveHoltzBeta_le_of_gt hN hω hx

/-- High-frequency damping along any diverging sequence of poorly resolved discrete
eigenvalues. -/
theorem tendsto_waveHoltzBeta_zero_of_tendsto_atTop {N_p : ℕ} {ω : ℝ} {lam_h : ℕ → ℝ}
    (hN : 0 < N_p) (hω : 0 < ω) (hlam : Tendsto lam_h atTop atTop) :
    Tendsto (fun k ↦ waveHoltzBeta N_p ω (lam_h k)) atTop (𝓝 0) :=
  (tendsto_waveHoltzBeta_atTop hN hω).comp hlam

/-- Total computational work across `N_mv` wave-solves, each taking `N_p * N_ITS` implicit
time-steps at per-step cost `stepCost`. -/
def eigenWaveTotalWork (stepCost : ℝ) (N_p N_ITS N_mv : ℕ) : ℝ :=
  (N_mv : ℝ) * ((N_p : ℝ) * (N_ITS : ℝ)) * stepCost

/-- Definitional expansion of `eigenWaveTotalWork`. -/
theorem eigenWaveTotalWork_def (stepCost : ℝ) (N_p N_ITS N_mv : ℕ) :
    eigenWaveTotalWork stepCost N_p N_ITS N_mv =
      (N_mv : ℝ) * ((N_p : ℝ) * (N_ITS : ℝ)) * stepCost := by
  rfl

/-- Linear `O(N)` total work bound when each implicit solve costs at most `C_mg * N` and at most
`M` wave-solves are performed with fixed `N_p * N_ITS` time-steps per wave-solve. -/
theorem eigenWaveTotalWork_le_linear {stepCost C_mg : ℝ} {N N_p N_ITS N_mv M : ℕ}
    (hstep0 : 0 ≤ stepCost) (hmg : stepCost ≤ C_mg * (N : ℝ)) (hmv : N_mv ≤ M) :
    eigenWaveTotalWork stepCost N_p N_ITS N_mv ≤
      ((M : ℝ) * (N_p : ℝ) * (N_ITS : ℝ) * C_mg) * (N : ℝ) := by
  rw [eigenWaveTotalWork_def]
  have hmvR : (N_mv : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmv
  calc (N_mv : ℝ) * ((N_p : ℝ) * (N_ITS : ℝ)) * stepCost
      ≤ (M : ℝ) * ((N_p : ℝ) * (N_ITS : ℝ)) * stepCost :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmvR (by positivity)) hstep0
    _ ≤ (M : ℝ) * ((N_p : ℝ) * (N_ITS : ℝ)) * (C_mg * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hmg (by positivity)
    _ = ((M : ℝ) * (N_p : ℝ) * (N_ITS : ℝ) * C_mg) * (N : ℝ) := by ring

/-- Asymptotic `O(N)` scaling of total work along a family of refined meshes with uniformly
bounded wave-solve count and linear-cost implicit time-step solves. -/
theorem eigenWaveTotalWork_isBigO {C_mg : ℝ} {N_p N_ITS M : ℕ} {N N_mv : ℕ → ℕ}
    {stepCost : ℕ → ℝ} (hstep0 : ∀ k, 0 ≤ stepCost k)
    (hmg : ∀ k, stepCost k ≤ C_mg * (N k : ℝ)) (hmv : ∀ k, N_mv k ≤ M) :
    (fun k ↦ eigenWaveTotalWork (stepCost k) N_p N_ITS (N_mv k)) =O[atTop]
      (fun k ↦ (N k : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr
    ⟨(M : ℝ) * (N_p : ℝ) * (N_ITS : ℝ) * C_mg, Filter.Eventually.of_forall fun k ↦ ?_⟩
  have hnonneg : 0 ≤ eigenWaveTotalWork (stepCost k) N_p N_ITS (N_mv k) := by
    rw [eigenWaveTotalWork_def]; exact mul_nonneg (by positivity) (hstep0 k)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact eigenWaveTotalWork_le_linear (hstep0 k) (hmg k) (hmv k)

end MeshIndependentAndScaling

/-! ### 2. Repaired Implicit vs. Explicit CPU Ratio and Break-Even Scaling -/

section ImplicitVersusExplicit

/-- Number of grid points per wavelength `N_PPW = 2 * π * c / (ω * h)`. -/
noncomputable def pointsPerWavelength (c ω h : ℝ) : ℝ :=
  2 * Real.pi * c / (ω * h)

/-- Definitional expansion of `pointsPerWavelength`. -/
theorem pointsPerWavelength_def (c ω h : ℝ) :
    pointsPerWavelength c ω h = 2 * Real.pi * c / (ω * h) := by
  rfl

/-- Positivity of `pointsPerWavelength` for positive wave speed, frequency, and mesh spacing. -/
theorem pointsPerWavelength_pos {c ω h : ℝ} (hc : 0 < c) (hω : 0 < ω) (hh : 0 < h) :
    0 < pointsPerWavelength c ω h := by
  rw [pointsPerWavelength_def]; positivity

/-- Cost of one implicit wave-solve on an `N`-point grid taking `N_p * N_ITS` time-steps. -/
def implicitWaveSolveCost (C_imp : ℝ) (N N_p N_ITS : ℕ) : ℝ :=
  C_imp * (N : ℝ) * ((N_p : ℝ) * (N_ITS : ℝ))

/-- Definitional expansion of `implicitWaveSolveCost`. -/
theorem implicitWaveSolveCost_def (C_imp : ℝ) (N N_p N_ITS : ℕ) :
    implicitWaveSolveCost C_imp N N_p N_ITS = C_imp * (N : ℝ) * ((N_p : ℝ) * (N_ITS : ℝ)) := by
  rfl

/-- Cost of one explicit wave-solve on an `N`-point grid over final time `T_f` with step `dt`. -/
noncomputable def explicitWaveSolveCost (C_exp : ℝ) (N : ℕ) (T_f dt : ℝ) : ℝ :=
  C_exp * (N : ℝ) * (T_f / dt)

/-- Definitional expansion of `explicitWaveSolveCost`. -/
theorem explicitWaveSolveCost_def (C_exp : ℝ) (N : ℕ) (T_f dt : ℝ) :
    explicitWaveSolveCost C_exp N T_f dt = C_exp * (N : ℝ) * (T_f / dt) := by
  rfl

/-- Exact CPU-cost ratio between implicit and explicit wave-solves under the physical CFL
condition `dt = K_CFL * h / c` and final time `T_f = N_p * (2 * π / ω)`. Both `N` and `N_p`
cancel cleanly. -/
theorem implicitWaveSolveCost_div_explicitWaveSolveCost {C_imp C_exp c ω h K_CFL : ℝ}
    {N N_p N_ITS : ℕ} (hCexp : C_exp ≠ 0) (hN : 0 < N) (hNp : 0 < N_p) (hc : c ≠ 0)
    (hω : ω ≠ 0) (hh : h ≠ 0) (hK : K_CFL ≠ 0) :
    implicitWaveSolveCost C_imp N N_p N_ITS /
        explicitWaveSolveCost C_exp N (waveHoltzFinalTime N_p ω) (K_CFL * h / c) =
      (C_imp / C_exp) * ((N_ITS : ℝ) * K_CFL / pointsPerWavelength c ω h) := by
  rw [implicitWaveSolveCost_def, explicitWaveSolveCost_def, waveHoltzFinalTime_def,
    pointsPerWavelength_def]
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNpR : (N_p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNp.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Break-even threshold: for positive parameters, implicit time-stepping is strictly cheaper per
wave-solve than explicit time-stepping if and only if
`(C_imp / C_exp) * N_ITS * K_CFL < N_PPW`. -/
theorem implicitWaveSolveCost_lt_explicitWaveSolveCost_iff {C_imp C_exp c ω h K_CFL : ℝ}
    {N N_p N_ITS : ℕ} (hCexp : 0 < C_exp) (hN : 0 < N) (hNp : 0 < N_p) (hc : 0 < c)
    (hω : 0 < ω) (hh : 0 < h) (hK : 0 < K_CFL) :
    implicitWaveSolveCost C_imp N N_p N_ITS <
        explicitWaveSolveCost C_exp N (waveHoltzFinalTime N_p ω) (K_CFL * h / c) ↔
      (C_imp / C_exp) * (N_ITS : ℝ) * K_CFL < pointsPerWavelength c ω h := by
  have hexp_pos :
      0 < explicitWaveSolveCost C_exp N (waveHoltzFinalTime N_p ω) (K_CFL * h / c) := by
    rw [explicitWaveSolveCost_def, waveHoltzFinalTime_def]; positivity
  rw [← div_lt_one hexp_pos,
    implicitWaveSolveCost_div_explicitWaveSolveCost hCexp.ne' hN hNp hc.ne' hω.ne' hh.ne' hK.ne',
    mul_div_assoc', ← mul_assoc, div_lt_one (pointsPerWavelength_pos hc hω hh)]

/-- Under mesh refinement `h → 0⁺` at fixed `c > 0` and `ω > 0`, the number of points per
wavelength diverges to `+∞`. -/
theorem tendsto_pointsPerWavelength_atTop {c ω : ℝ} (hc : 0 < c) (hω : 0 < ω) :
    Tendsto (fun h : ℝ ↦ pointsPerWavelength c ω h) (𝓝[>] 0) atTop := by
  have hrew : (fun h : ℝ ↦ pointsPerWavelength c ω h) =
      fun h : ℝ ↦ (2 * Real.pi * c / ω) * h⁻¹ := by
    ext h; rw [pointsPerWavelength_def]; ring
  rw [hrew]
  exact Filter.Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero

/-- Under mesh refinement `h → 0⁺` at fixed `ω` and `c`, the implicit-to-explicit CPU cost ratio
tends to `0`. -/
theorem tendsto_implicit_div_explicit_zero {C_imp C_exp c ω K_CFL : ℝ} {N N_p N_ITS : ℕ}
    (hCexp : C_exp ≠ 0) (hN : 0 < N) (hNp : 0 < N_p) (hc : 0 < c) (hω : 0 < ω) (hK : K_CFL ≠ 0) :
    Tendsto
      (fun h : ℝ ↦ implicitWaveSolveCost C_imp N N_p N_ITS /
        explicitWaveSolveCost C_exp N (waveHoltzFinalTime N_p ω) (K_CFL * h / c))
      (𝓝[>] 0) (𝓝 0) := by
  let coeff : ℝ := (C_imp / C_exp) * (N_ITS : ℝ) * K_CFL * (ω / (2 * Real.pi * c))
  have hlin : Tendsto (fun h : ℝ ↦ coeff * h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul coeff
  refine hlin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [implicitWaveSolveCost_div_explicitWaveSolveCost hCexp hN hNp hc.ne' hω.ne' (ne_of_gt hh) hK,
    pointsPerWavelength_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc0 : c ≠ 0 := hc.ne'
  have hω0 : ω ≠ 0 := hω.ne'
  dsimp only [coeff]
  field_simp

/-- Under mesh refinement `h → 0⁺`, implicit time-stepping eventually becomes strictly cheaper per
wave-solve than explicit time-stepping. -/
theorem eventually_implicitWaveSolveCost_lt_explicitWaveSolveCost
    {C_imp C_exp c ω K_CFL : ℝ} {N N_p N_ITS : ℕ} (hCexp : 0 < C_exp) (hN : 0 < N)
    (hNp : 0 < N_p) (hc : 0 < c) (hω : 0 < ω) (hK : 0 < K_CFL) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      implicitWaveSolveCost C_imp N N_p N_ITS <
        explicitWaveSolveCost C_exp N (waveHoltzFinalTime N_p ω) (K_CFL * h / c) := by
  have hppw := (tendsto_pointsPerWavelength_atTop hc hω).eventually
    (eventually_gt_atTop ((C_imp / C_exp) * (N_ITS : ℝ) * K_CFL))
  filter_upwards [self_mem_nhdsWithin, hppw] with h hh hgt
  exact (implicitWaveSolveCost_lt_explicitWaveSolveCost_iff hCexp hN hNp hc hω hh hK).mpr hgt

end ImplicitVersusExplicit

/-! ### 3. Arnoldi Basis Storage and Wave-Solves per Eigenpair Bounds -/

section ArnoldiStorageAndWork

/-- Total number of Arnoldi vectors `N_a = N_r + N_e` for `N_r` requested and `N_e` extra
vectors. -/
def arnoldiBasisSize (N_r N_e : ℕ) : ℕ :=
  N_r + N_e

/-- Definitional expansion of `arnoldiBasisSize`. -/
theorem arnoldiBasisSize_def (N_r N_e : ℕ) : arnoldiBasisSize N_r N_e = N_r + N_e := by
  rfl

/-- Total floating-point storage count `N_a * N` for `N_a` Arnoldi vectors on `N` grid points. -/
def arnoldiStorage (N_a N : ℕ) : ℕ :=
  N_a * N

/-- Definitional expansion of `arnoldiStorage`. -/
theorem arnoldiStorage_def (N_a N : ℕ) : arnoldiStorage N_a N = N_a * N := by
  rfl

/-- With the default choice `N_e = N_r + 1`, the Arnoldi basis size is `N_a = 2 * N_r + 1`. -/
@[simp]
theorem arnoldiBasisSize_default (N_r : ℕ) :
    arnoldiBasisSize N_r (N_r + 1) = 2 * N_r + 1 := by
  rw [arnoldiBasisSize_def]; omega

/-- With `N_e = N_r + 1`, storing the Arnoldi basis on an `N`-point grid requires
`(2 * N_r + 1) * N` scalar entries. -/
theorem arnoldiStorage_default (N_r N : ℕ) :
    arnoldiStorage (arnoldiBasisSize N_r (N_r + 1)) N = (2 * N_r + 1) * N := by
  rw [arnoldiStorage_def, arnoldiBasisSize_default]

/-- Exact ratio `(N_a - 1) / N_r = 2` for `N_a = 2 * N_r + 1` and `1 ≤ N_r`. -/
theorem arnoldiBasisSize_sub_one_div_eq_two {N_r : ℕ} (hNr : 1 ≤ N_r) :
    ((arnoldiBasisSize N_r (N_r + 1) - 1 : ℕ) : ℝ) / (N_r : ℝ) = 2 := by
  rw [arnoldiBasisSize_default, Nat.add_sub_cancel]
  have hNr0 : (N_r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp

/-- Exact ratio `N_a / N_r = 2 + 1 / N_r` for `N_a = 2 * N_r + 1` and `1 ≤ N_r`. -/
theorem arnoldiBasisSize_div_eq {N_r : ℕ} (hNr : 1 ≤ N_r) :
    (arnoldiBasisSize N_r (N_r + 1) : ℝ) / (N_r : ℝ) = 2 + 1 / (N_r : ℝ) := by
  rw [arnoldiBasisSize_default]
  have hNr0 : (N_r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp

/-- Exact repaired lower bound on wave-solves per requested eigenpair: when `N_e = N_r + 1`,
`N_a = 2 * N_r + 1`, and an Arnoldi run performs at least `N_a - 1` wave-solves, the ratio
`N_mv / N_r` is at least `2`. -/
theorem waveSolvesPerEigenpair_ge_two {N_r N_mv : ℕ} (hNr : 1 ≤ N_r)
    (hNmv : arnoldiBasisSize N_r (N_r + 1) - 1 ≤ N_mv) :
    (2 : ℝ) ≤ (N_mv : ℝ) / (N_r : ℝ) := by
  have hNr_pos : (0 : ℝ) < (N_r : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← arnoldiBasisSize_sub_one_div_eq_two hNr]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hNmv) hNr_pos.le

end ArnoldiStorageAndWork

/-! ### 4. Simultaneous Iteration and Quantitative Subspace Convergence -/

section SimultaneousIteration

/-- Rayleigh–Ritz projected matrix `H = Vᵀ * A * V` in simultaneous iteration. -/
def simultaneousIterProj {n N_a : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin N_a) ℝ) : Matrix (Fin N_a) (Fin N_a) ℝ :=
  Vᵀ * A * V

/-- Definitional expansion of `simultaneousIterProj`. -/
theorem simultaneousIterProj_def {n N_a : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin N_a) ℝ) :
    simultaneousIterProj A V = Vᵀ * A * V := by
  rfl

/-- Subspace residual `W - V * H = A * V - V * (Vᵀ * A * V)` in simultaneous iteration. -/
def simultaneousIterResidual {n N_a : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin N_a) ℝ) : Matrix (Fin n) (Fin N_a) ℝ :=
  A * V - V * simultaneousIterProj A V

/-- Definitional expansion of `simultaneousIterResidual`. -/
theorem simultaneousIterResidual_def {n N_a : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin N_a) ℝ) :
    simultaneousIterResidual A V = A * V - V * simultaneousIterProj A V := by
  rfl

/-- Thin QR orthonormalization step `W = Q * R` built from
`Matrix.exists_thin_qr_factorization`. -/
noncomputable def simultaneousIterQRStep {n N_a : ℕ} (h : N_a ≤ n)
    (W : Matrix (Fin n) (Fin N_a) ℝ) :
    Matrix (Fin n) (Fin N_a) ℝ × Matrix (Fin N_a) (Fin N_a) ℝ :=
  let hqr := Matrix.exists_thin_qr_factorization h W
  (hqr.choose, hqr.choose_spec.choose)

/-- The left factor of `simultaneousIterQRStep` has orthonormal columns (`Qᵀ * Q = 1`). -/
theorem simultaneousIterQRStep_isUnitaryCols {n N_a : ℕ} (h : N_a ≤ n)
    (W : Matrix (Fin n) (Fin N_a) ℝ) :
    (simultaneousIterQRStep h W).1.IsUnitaryCols :=
  (Matrix.exists_thin_qr_factorization h W).choose_spec.choose_spec.1

/-- The right factor of `simultaneousIterQRStep` is upper triangular. -/
theorem simultaneousIterQRStep_isUpperTriangular {n N_a : ℕ} (h : N_a ≤ n)
    (W : Matrix (Fin n) (Fin N_a) ℝ) :
    (simultaneousIterQRStep h W).2.IsUpperTriangular :=
  (Matrix.exists_thin_qr_factorization h W).choose_spec.choose_spec.2.1

/-- The right factor of `simultaneousIterQRStep` has nonnegative diagonal entries. -/
theorem simultaneousIterQRStep_diag_nonneg {n N_a : ℕ} (h : N_a ≤ n)
    (W : Matrix (Fin n) (Fin N_a) ℝ) (j : Fin N_a) :
    0 ≤ (simultaneousIterQRStep h W).2 j j :=
  (Matrix.exists_thin_qr_factorization h W).choose_spec.choose_spec.2.2.1 j

/-- Factorization identity `W = Q * R` for `simultaneousIterQRStep`. -/
theorem simultaneousIterQRStep_mul {n N_a : ℕ} (h : N_a ≤ n)
    (W : Matrix (Fin n) (Fin N_a) ℝ) :
    W = (simultaneousIterQRStep h W).1 * (simultaneousIterQRStep h W).2 :=
  (Matrix.exists_thin_qr_factorization h W).choose_spec.choose_spec.2.2.2.1

/-- If `W` has full column rank `N_a`, the upper-triangular factor `R` in `simultaneousIterQRStep`
is invertible. -/
theorem simultaneousIterQRStep_isUnit_of_rank {n N_a : ℕ} (h : N_a ≤ n)
    {W : Matrix (Fin n) (Fin N_a) ℝ} (hrank : W.rank = N_a) :
    IsUnit (simultaneousIterQRStep h W).2 := by
  have htri : (simultaneousIterQRStep h W).2.IsUpperTriangular :=
    simultaneousIterQRStep_isUpperTriangular h W
  have hpos : ∀ j : Fin N_a, 0 < (simultaneousIterQRStep h W).2 j j :=
    (Matrix.exists_thin_qr_factorization h W).choose_spec.choose_spec.2.2.2.2 hrank
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular htri, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hpos j).ne'

/-- Recursive simultaneous iteration sequence `(V_k, R_k)` initialized by thin QR of `V₀` and
updated by thin QR of `A * V_k`. -/
noncomputable def simultaneousIterState {n N_a : ℕ} (h : N_a ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (V₀ : Matrix (Fin n) (Fin N_a) ℝ) :
    ℕ → Matrix (Fin n) (Fin N_a) ℝ × Matrix (Fin N_a) (Fin N_a) ℝ
  | 0 => simultaneousIterQRStep h V₀
  | k + 1 => simultaneousIterQRStep h (A * (simultaneousIterState h A V₀ k).1)

/-- Initial step of `simultaneousIterState`. -/
@[simp]
theorem simultaneousIterState_zero {n N_a : ℕ} (h : N_a ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (V₀ : Matrix (Fin n) (Fin N_a) ℝ) :
    simultaneousIterState h A V₀ 0 = simultaneousIterQRStep h V₀ := by
  rfl

/-- Inductive step of `simultaneousIterState`. -/
@[simp]
theorem simultaneousIterState_succ {n N_a : ℕ} (h : N_a ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (V₀ : Matrix (Fin n) (Fin N_a) ℝ) (k : ℕ) :
    simultaneousIterState h A V₀ (k + 1) =
      simultaneousIterQRStep h (A * (simultaneousIterState h A V₀ k).1) := by
  rfl

/-- Every iterate `V_k` produced by `simultaneousIterState` has orthonormal columns. -/
theorem simultaneousIterState_isUnitaryCols {n N_a : ℕ} (h : N_a ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (V₀ : Matrix (Fin n) (Fin N_a) ℝ) (k : ℕ) :
    (simultaneousIterState h A V₀ k).1.IsUnitaryCols := by
  cases k with
  | zero => exact simultaneousIterQRStep_isUnitaryCols h V₀
  | succ k => exact simultaneousIterQRStep_isUnitaryCols h _

/-- Invariant-subspace characterization: for an orthonormal basis `V` (`Vᵀ * V = 1`), the
simultaneous iteration residual `A * V - V * (Vᵀ * A * V)` vanishes if and only if the column
space of `V` is `A`-invariant. -/
theorem simultaneousIter_invariant_iff_res_zero {n N_a : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {V : Matrix (Fin n) (Fin N_a) ℝ} (hV : V.IsUnitaryCols) :
    simultaneousIterResidual A V = 0 ↔
      ∀ x : Fin N_a → ℝ, ∃ y : Fin N_a → ℝ, A *ᵥ (V *ᵥ x) = V *ᵥ y := by
  have hVtV : Vᵀ * V = 1 := by
    simpa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hV
  constructor
  · intro hres x
    have hAV : A * V = V * (Vᵀ * A * V) :=
      sub_eq_zero.mp (by simpa only [simultaneousIterResidual_def, simultaneousIterProj_def]
        using hres)
    refine ⟨(Vᵀ * A * V) *ᵥ x, ?_⟩
    rw [Matrix.mulVec_mulVec x A V, hAV, ← Matrix.mulVec_mulVec]
  · intro hinv
    rw [simultaneousIterResidual_def, simultaneousIterProj_def, sub_eq_zero]
    ext i j
    obtain ⟨y, hy⟩ := hinv (Pi.single j 1)
    have hproj : (Vᵀ * A * V) *ᵥ Pi.single j 1 = y := by
      calc (Vᵀ * A * V) *ᵥ Pi.single j 1
          = Vᵀ *ᵥ (A *ᵥ (V *ᵥ Pi.single j 1)) := by
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = Vᵀ *ᵥ (V *ᵥ y) := by rw [hy]
        _ = (Vᵀ * V) *ᵥ y := by rw [Matrix.mulVec_mulVec]
        _ = y := by rw [hVtV, Matrix.one_mulVec]
    have hvec : (A * V) *ᵥ Pi.single j 1 = (V * (Vᵀ * A * V)) *ᵥ Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec _ A V, hy, ← hproj, Matrix.mulVec_mulVec]
    simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] using
      congrFun hvec i

/-- Exact Rayleigh–Ritz eigenpairs at zero residual: if `simultaneousIterResidual A V = 0`, then
every eigenvector `y` of `H = Vᵀ * A * V` lifts to an eigenvector `V *ᵥ y` of `A` with the same
eigenvalue. -/
theorem simultaneousIter_ritz_eigenvector_of_res_zero {n N_a : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin n) (Fin N_a) ℝ}
    (hres : simultaneousIterResidual A V = 0) {y : Fin N_a → ℝ} {μ : ℝ}
    (hy : simultaneousIterProj A V *ᵥ y = μ • y) :
    A *ᵥ (V *ᵥ y) = μ • (V *ᵥ y) := by
  have hAV : A * V = V * simultaneousIterProj A V :=
    sub_eq_zero.mp (by simpa only [simultaneousIterResidual_def] using hres)
  rw [Matrix.mulVec_mulVec y A V, hAV, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul]

private lemma range_mulVecLin_mul_right_of_isUnit {n N_a : ℕ}
    (B : Matrix (Fin n) (Fin N_a) ℝ) {R : Matrix (Fin N_a) (Fin N_a) ℝ} (hR : IsUnit R) :
    LinearMap.range (B * R).mulVecLin = LinearMap.range B.mulVecLin := by
  rcases hR with ⟨u, rfl⟩
  ext v
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(u : Matrix (Fin N_a) (Fin N_a) ℝ) *ᵥ x, Matrix.mulVec_mulVec _ _ _⟩
  · rintro ⟨y, rfl⟩
    refine ⟨(↑u⁻¹ : Matrix (Fin N_a) (Fin N_a) ℝ) *ᵥ y, ?_⟩
    rw [Matrix.mulVec_mulVec y (B * (u : Matrix (Fin N_a) (Fin N_a) ℝ)), Matrix.mul_assoc,
      Units.mul_inv, Matrix.mul_one]

/-- Column-space invariance of simultaneous iteration: if `V (k + 1) * R (k + 1) = A * V k` with
invertible `R (k + 1)` at every step, then `range (V k) = range (A ^ k * V 0)` for all `k`. -/
theorem simultaneousIter_colSpace_eq_pow {n N_a : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (V : ℕ → Matrix (Fin n) (Fin N_a) ℝ) (R : ℕ → Matrix (Fin N_a) (Fin N_a) ℝ)
    (hstep : ∀ k, V (k + 1) * R (k + 1) = A * V k) (hunit : ∀ k, IsUnit (R (k + 1))) (k : ℕ) :
    LinearMap.range (V k).mulVecLin = LinearMap.range (A ^ k * V 0).mulVecLin := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : LinearMap.range (V (k + 1)).mulVecLin = LinearMap.range (A * V k).mulVecLin := by
      rw [← range_mulVecLin_mul_right_of_isUnit (V (k + 1)) (hunit k), hstep k]
    rw [h1, Matrix.mulVecLin_mul, LinearMap.range_comp, ih, ← LinearMap.range_comp,
      ← Matrix.mulVecLin_mul, ← Matrix.mul_assoc, ← pow_succ']

/-- Frobenius norm `‖M‖_F = √(∑_{i, j} M_{i, j} ^ 2)` of a finite real matrix. -/
noncomputable def matrixFrobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ℝ :=
  Real.sqrt (∑ i : m, ∑ j : n, (M i j) ^ 2)

/-- Definitional expansion of `matrixFrobeniusNorm`. -/
theorem matrixFrobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    matrixFrobeniusNorm M = Real.sqrt (∑ i : m, ∑ j : n, (M i j) ^ 2) := by
  rfl

/-- Nonnegativity of `matrixFrobeniusNorm`. -/
theorem matrixFrobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ matrixFrobeniusNorm M :=
  Real.sqrt_nonneg _

/-- Leading `N_a` columns `U₁` of an `n × n` matrix `U` (for `N_a ≤ n`). -/
def topBlockCols {n N_a : ℕ} (h : N_a ≤ n) (U : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin N_a) ℝ :=
  U.submatrix id (Fin.castLE h)

/-- Definitional expansion of `topBlockCols`. -/
theorem topBlockCols_def {n N_a : ℕ} (h : N_a ≤ n) (U : Matrix (Fin n) (Fin n) ℝ) :
    topBlockCols h U = U.submatrix id (Fin.castLE h) := by
  rfl

/-- Trailing `n - N_a` columns `U₂` of an `n × n` matrix `U`. -/
def bottomBlockCols {n N_a : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin (n - N_a)) ℝ :=
  U.submatrix id (fun r ↦ ⟨N_a + r.1, by omega⟩)

/-- Definitional expansion of `bottomBlockCols`. -/
theorem bottomBlockCols_def {n N_a : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) :
    bottomBlockCols (N_a := N_a) U = U.submatrix id (fun r ↦ ⟨N_a + r.1, by omega⟩) := by
  rfl

private lemma orth_diag_pow {n : ℕ} {A U : Matrix (Fin n) (Fin n) ℝ} {β : Fin n → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hA : A = U * Matrix.diagonal β * Uᵀ) (k : ℕ) :
    A ^ k = U * Matrix.diagonal (fun i ↦ β i ^ k) * Uᵀ := by
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  have hUUt : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU
  induction k with
  | zero => simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hUUt]
  | succ k ih =>
    rw [pow_succ, ih, hA]
    calc U * Matrix.diagonal (fun i ↦ β i ^ k) * Uᵀ * (U * Matrix.diagonal β * Uᵀ)
        = U * Matrix.diagonal (fun i ↦ β i ^ k) * (Uᵀ * U) * Matrix.diagonal β * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ β i ^ k) * Matrix.diagonal β) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ β i ^ (k + 1)) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]; simp_rw [← pow_succ]

private lemma orth_transpose_mul_pow {n N_a : ℕ} {A U : Matrix (Fin n) (Fin n) ℝ} {β : Fin n → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hA : A = U * Matrix.diagonal β * Uᵀ)
    (M : Matrix (Fin n) (Fin N_a) ℝ) (k : ℕ) :
    Uᵀ * (A ^ k * M) = Matrix.diagonal (fun i ↦ β i ^ k) * (Uᵀ * M) := by
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  rw [orth_diag_pow hU hA k]
  calc Uᵀ * (U * Matrix.diagonal (fun i ↦ β i ^ k) * Uᵀ * M)
      = (Uᵀ * U) * Matrix.diagonal (fun i ↦ β i ^ k) * (Uᵀ * M) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i ↦ β i ^ k) * (Uᵀ * M) := by rw [hUtU, Matrix.one_mul]

private lemma norm_toLp_transpose_mulVec_eq {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 (Uᵀ *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
  have hUUt : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU
  have hdot : (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) = v ⬝ᵥ v := by
    calc (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v)
        = (v ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ v) := by rw [← Matrix.mulVec_transpose]
      _ = v ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ v)) := by rw [← Matrix.dotProduct_mulVec]
      _ = v ⬝ᵥ ((U * Uᵀ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = v ⬝ᵥ v := by rw [hUUt, Matrix.one_mulVec]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs]
  simpa only [dotProduct, sq] using hdot

/-- Quantitative simultaneous iteration convergence rate: for a real orthogonally diagonalizable
matrix `A = U * diag(β) * Uᵀ` with `|β 0| ≥ |β 1| ≥ ... ≥ |β (n - 1)|`, `1 ≤ N_r ≤ N_a < n`,
`|β (N_r - 1)| > 0`, and invertible top projection `U₁ᵀ * V₀`, every target eigenvector
`U_col j` (`j < N_r`) is approximated within `range (A ^ k * V₀)` with error at most
`‖U₂ᵀ * V₀ * (U₁ᵀ * V₀)⁻¹‖_F * (|β N_a| / |β j|) ^ k ≤ C * (|β N_a| / |β (N_r - 1)|) ^ k`. -/
theorem simultaneousIter_convergence_rate {n N_r N_a : ℕ} (hNr : 1 ≤ N_r) (hNra : N_r ≤ N_a)
    (hNan : N_a < n) {A U : Matrix (Fin n) (Fin n) ℝ} {β : Fin n → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hA : A = U * Matrix.diagonal β * Uᵀ)
    (hβ_anti : Antitone (fun i : Fin n ↦ |β i|)) (hβ_pos : 0 < |β ⟨N_r - 1, by omega⟩|)
    (V₀ : Matrix (Fin n) (Fin N_a) ℝ)
    (hB₁ : IsUnit ((topBlockCols (show N_a ≤ n by omega) U)ᵀ * V₀)) (j : Fin N_a)
    (hj : (j : ℕ) < N_r) (k : ℕ) :
    let hle : N_a ≤ n := by omega
    let U₁ := topBlockCols hle U
    let U₂ := bottomBlockCols (N_a := N_a) U
    let Z := U₂ᵀ * V₀ * (U₁ᵀ * V₀)⁻¹
    let j' : Fin n := Fin.castLE hle j
    ∃ y ∈ LinearMap.range (A ^ k * V₀).mulVecLin,
      ‖WithLp.toLp 2 (y - fun i ↦ U i j')‖ ≤
          matrixFrobeniusNorm Z * (|β ⟨N_a, hNan⟩| / |β j'|) ^ k ∧
        matrixFrobeniusNorm Z * (|β ⟨N_a, hNan⟩| / |β j'|) ^ k ≤
          matrixFrobeniusNorm Z * (|β ⟨N_a, hNan⟩| / |β ⟨N_r - 1, by omega⟩|) ^ k := by
  intro hle U₁ U₂ Z j'
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  have hB₁_mul : (U₁ᵀ * V₀) * (U₁ᵀ * V₀)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB₁)
  have hβj_ge : |β ⟨N_r - 1, by omega⟩| ≤ |β j'| :=
    hβ_anti (show j' ≤ ⟨N_r - 1, by omega⟩ by change (j : ℕ) ≤ N_r - 1; omega)
  have hβj_pos : 0 < |β j'| := lt_of_lt_of_le hβ_pos hβj_ge
  have hβjk_ne : β j' ^ k ≠ 0 := pow_ne_zero k (abs_pos.mp hβj_pos)
  let c : Fin N_a → ℝ := (U₁ᵀ * V₀)⁻¹ *ᵥ ((β j' ^ k)⁻¹ • Pi.single j 1)
  let y : Fin n → ℝ := (A ^ k * V₀) *ᵥ c
  refine ⟨y, ⟨c, rfl⟩, ?_, ?_⟩
  · have hW_top : ∀ r : Fin N_a,
        (Uᵀ * V₀ * (U₁ᵀ * V₀)⁻¹) (Fin.castLE hle r) j = if r = j then 1 else 0 := by
      intro r
      have hrow : ∀ s : Fin N_a, (Uᵀ * V₀) (Fin.castLE hle r) s = (U₁ᵀ * V₀) r s := fun s ↦ by
        simp [U₁, topBlockCols_def, Matrix.mul_apply]
      rw [Matrix.mul_apply]; simp_rw [hrow]; rw [← Matrix.mul_apply, hB₁_mul, Matrix.one_apply]
    have hW_bot : ∀ r : Fin (n - N_a),
        (Uᵀ * V₀ * (U₁ᵀ * V₀)⁻¹) ⟨N_a + r.1, by omega⟩ j = Z r j := by
      intro r
      have hrow : ∀ s : Fin N_a, (Uᵀ * V₀) ⟨N_a + r.1, by omega⟩ s = (U₂ᵀ * V₀) r s := fun s ↦ by
        simp [U₂, bottomBlockCols_def, Matrix.mul_apply]
      rw [Matrix.mul_apply]; simp_rw [hrow]; rw [← Matrix.mul_apply]
    have hUty : Uᵀ *ᵥ y = Matrix.diagonal (fun i ↦ β i ^ k) *ᵥ
        ((Uᵀ * V₀ * (U₁ᵀ * V₀)⁻¹) *ᵥ ((β j' ^ k)⁻¹ • Pi.single j 1)) := by
      simp only [y, c]
      rw [Matrix.mulVec_mulVec _ Uᵀ (A ^ k * V₀), orth_transpose_mul_pow hU hA V₀ k,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hUtcol : Uᵀ *ᵥ (fun i ↦ U i j') = Pi.single j' 1 := by
      have hcol : (fun i ↦ U i j') = U *ᵥ Pi.single j' 1 := by
        ext i; simp [Matrix.mulVec_single]
      rw [hcol, Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
    have hcoord : ∀ i : Fin n,
        (Uᵀ *ᵥ (y - fun m ↦ U m j')) i =
          if hi : (i : ℕ) < N_a then 0
          else (β i / β j') ^ k * Z ⟨i.1 - N_a, by omega⟩ j := by
      intro i
      rw [Matrix.mulVec_sub, Pi.sub_apply, hUty, hUtcol, Matrix.mulVec_diagonal,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single, MulOpposite.op_one,
        one_smul, Matrix.col_apply]
      split_ifs with hi
      · let r : Fin N_a := ⟨i.1, hi⟩
        have hir : i = Fin.castLE hle r := Fin.ext rfl
        rw [hir, hW_top r]
        by_cases hrj : r = j
        · subst hrj
          have hjj : Fin.castLE hle r = j' := rfl
          simp [hjj, hβjk_ne]
        · have hne : Fin.castLE hle r ≠ j' := fun h ↦ hrj (Fin.castLE_injective hle h)
          simp [hrj, Pi.single_eq_of_ne hne]
      · let r : Fin (n - N_a) := ⟨i.1 - N_a, by omega⟩
        have hir : i = ⟨N_a + r.1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
        have hne : i ≠ j' := fun h ↦ hi (by rw [h]; exact j.isLt)
        have hWr : (Uᵀ * V₀ * (U₁ᵀ * V₀)⁻¹) i j = Z r j := by
          simpa only [← hir] using hW_bot r
        rw [Pi.single_eq_of_ne hne, sub_zero, hWr, div_pow]; ring
    have hnorm_eq : ‖WithLp.toLp 2 (y - fun m ↦ U m j')‖ =
        Real.sqrt (∑ i : Fin n, ((Uᵀ *ᵥ (y - fun m ↦ U m j')) i) ^ 2) := by
      rw [← norm_toLp_transpose_mulVec_eq hU, EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [hnorm_eq, matrixFrobeniusNorm_def]
    have hsum_nn : 0 ≤ ∑ r : Fin (n - N_a), ∑ s : Fin N_a, (Z r s) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [← Real.sqrt_sq (show 0 ≤ (|β ⟨N_a, hNan⟩| / |β j'|) ^ k by positivity),
      ← Real.sqrt_mul hsum_nn]
    refine Real.sqrt_le_sqrt ?_
    have hsum_split :
        ∑ i : Fin n, ((Uᵀ *ᵥ (y - fun m ↦ U m j')) i) ^ 2 =
          ∑ r : Fin (n - N_a), ((β ⟨N_a + r.1, by omega⟩ / β j') ^ k * Z r j) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun i : Fin n ↦ i.1 < N_a)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < N_a),
          ((Uᵀ *ᵥ (y - fun m ↦ U m j')) i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hlt : i.1 < N_a := (Finset.mem_filter.mp hi).2
          simp [hcoord i, hlt]
      rw [hzero, zero_add]
      refine Finset.sum_nbij' (fun i ↦ (⟨i.1 - N_a, by omega⟩ : Fin (n - N_a)))
        (fun r ↦ (⟨N_a + r.1, by omega⟩ : Fin n)) (fun _ _ ↦ Finset.mem_univ _)
        (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun i hi ↦ Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega))
        (fun r _ ↦ Fin.ext (by dsimp; omega)) fun i hi ↦ ?_
      have hnot : ¬ (i.1 < N_a) := (Finset.mem_filter.mp hi).2
      have hi_eq : (⟨N_a + (i.1 - N_a), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      simp only [hcoord i, hnot, ↓reduceDIte, hi_eq]
    rw [hsum_split]
    have hterm : ∀ r : Fin (n - N_a),
        ((β ⟨N_a + r.1, by omega⟩ / β j') ^ k * Z r j) ^ 2 ≤
          ((|β ⟨N_a, hNan⟩| / |β j'|) ^ k) ^ 2 * (Z r j) ^ 2 := fun r ↦ by
      rw [mul_pow, ← sq_abs ((β ⟨N_a + r.1, by omega⟩ / β j') ^ k), abs_pow, abs_div]
      have hle_idx : (⟨N_a, hNan⟩ : Fin n) ≤ ⟨N_a + r.1, by omega⟩ := by
        change N_a ≤ N_a + r.1; omega
      have hβr : |β ⟨N_a + r.1, by omega⟩| ≤ |β ⟨N_a, hNan⟩| := hβ_anti hle_idx
      have hpow : (|β ⟨N_a + r.1, by omega⟩| / |β j'|) ^ k ≤ (|β ⟨N_a, hNan⟩| / |β j'|) ^ k :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hβr hβj_pos.le) k
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hpow 2) (sq_nonneg _)
    calc ∑ r : Fin (n - N_a), ((β ⟨N_a + r.1, by omega⟩ / β j') ^ k * Z r j) ^ 2
        ≤ ∑ r : Fin (n - N_a), ((|β ⟨N_a, hNan⟩| / |β j'|) ^ k) ^ 2 * (Z r j) ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ hterm r
      _ = (∑ r : Fin (n - N_a), (Z r j) ^ 2) * ((|β ⟨N_a, hNan⟩| / |β j'|) ^ k) ^ 2 := by
          rw [← Finset.mul_sum, mul_comm]
      _ ≤ (∑ r : Fin (n - N_a), ∑ s : Fin N_a, (Z r s) ^ 2) *
            ((|β ⟨N_a, hNan⟩| / |β j'|) ^ k) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum fun r _ ↦
              Finset.single_le_sum (fun s _ ↦ sq_nonneg (Z r s)) (Finset.mem_univ j))
            (sq_nonneg _)
  · have hdiv_le : |β ⟨N_a, hNan⟩| / |β j'| ≤ |β ⟨N_a, hNan⟩| / |β ⟨N_r - 1, by omega⟩| :=
      div_le_div_of_nonneg_left (abs_nonneg _) hβ_pos hβj_ge
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv_le k)
      (matrixFrobeniusNorm_nonneg Z)

/-- Full-rank QR simultaneous iteration corollary: when all leading `N_a` eigenvalues are nonzero
and `U₁ᵀ * V₀` is invertible, every QR iterate `V_k` from `simultaneousIterState` spans
`range (A ^ k * V₀)` and satisfies the exact geometric convergence bound with rate
`|β N_a / β (N_r - 1)|`. -/
theorem simultaneousIterState_convergence_rate {n N_r N_a : ℕ} (hNr : 1 ≤ N_r) (hNra : N_r ≤ N_a)
    (hNan : N_a < n) {A U : Matrix (Fin n) (Fin n) ℝ} {β : Fin n → ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hA : A = U * Matrix.diagonal β * Uᵀ)
    (hβ_anti : Antitone (fun i : Fin n ↦ |β i|)) (hβ_pos : 0 < |β ⟨N_r - 1, by omega⟩|)
    (hβ_top : ∀ r : Fin N_a, β (Fin.castLE (show N_a ≤ n by omega) r) ≠ 0)
    (V₀ : Matrix (Fin n) (Fin N_a) ℝ)
    (hB₁ : IsUnit ((topBlockCols (show N_a ≤ n by omega) U)ᵀ * V₀)) (j : Fin N_a)
    (hj : (j : ℕ) < N_r) (k : ℕ) :
    let hle : N_a ≤ n := by omega
    let U₁ := topBlockCols hle U
    let U₂ := bottomBlockCols (N_a := N_a) U
    let Z := U₂ᵀ * V₀ * (U₁ᵀ * V₀)⁻¹
    let j' : Fin n := Fin.castLE hle j
    ∃ y ∈ LinearMap.range (simultaneousIterState hle A V₀ k).1.mulVecLin,
      ‖WithLp.toLp 2 (y - fun i ↦ U i j')‖ ≤
        matrixFrobeniusNorm Z * (|β ⟨N_a, hNan⟩| / |β ⟨N_r - 1, by omega⟩|) ^ k := by
  intro hle U₁ U₂ Z j'
  have htop_mul : ∀ m : ℕ,
      U₁ᵀ * (A ^ m * V₀) =
        Matrix.diagonal (fun r : Fin N_a ↦ β (Fin.castLE hle r) ^ m) * (U₁ᵀ * V₀) := by
    intro m; ext r s
    have h := congrFun (congrFun (orth_transpose_mul_pow hU hA V₀ m) (Fin.castLE hle r)) s
    rw [Matrix.diagonal_mul] at h
    rw [Matrix.diagonal_mul]
    simpa [U₁, topBlockCols_def, Matrix.mul_apply] using h
  have hrank_pow : ∀ m : ℕ, (A ^ m * V₀).rank = N_a := by
    intro m
    have hdiag_unit : IsUnit (Matrix.diagonal (fun r : Fin N_a ↦ β (Fin.castLE hle r) ^ m)) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero m (hβ_top r)
    rcases (htop_mul m ▸ hdiag_unit.mul hB₁ : IsUnit (U₁ᵀ * (A ^ m * V₀))) with ⟨u, hu⟩
    have hinj : Function.Injective (A ^ m * V₀).mulVecLin := fun x y hxy ↦ by
      have h1 : (u : Matrix (Fin N_a) (Fin N_a) ℝ) *ᵥ x =
          (u : Matrix (Fin N_a) (Fin N_a) ℝ) *ᵥ y := by
        rw [hu, ← Matrix.mulVec_mulVec x U₁ᵀ, ← Matrix.mulVec_mulVec y U₁ᵀ]
        exact congrArg U₁ᵀ.mulVec hxy
      simpa [Matrix.mulVec_mulVec] using
        congrArg ((↑u⁻¹ : Matrix (Fin N_a) (Fin N_a) ℝ).mulVec) h1
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hspan : ∀ m : ℕ,
      LinearMap.range (simultaneousIterState hle A V₀ m).1.mulVecLin =
        LinearMap.range (A ^ m * V₀).mulVecLin := by
    intro m
    induction m with
    | zero =>
      have hR0 : IsUnit (simultaneousIterQRStep hle V₀).2 :=
        simultaneousIterQRStep_isUnit_of_rank hle (by simpa using hrank_pow 0)
      rw [simultaneousIterState_zero, pow_zero, Matrix.one_mul,
        ← range_mulVecLin_mul_right_of_isUnit _ hR0, ← simultaneousIterQRStep_mul hle V₀]
    | succ m ih =>
      have hAV_range : LinearMap.range (A * (simultaneousIterState hle A V₀ m).1).mulVecLin =
          LinearMap.range (A ^ (m + 1) * V₀).mulVecLin := by
        rw [Matrix.mulVecLin_mul, LinearMap.range_comp, ih, ← LinearMap.range_comp,
          ← Matrix.mulVecLin_mul, ← Matrix.mul_assoc, ← pow_succ']
      have hRm :
          IsUnit (simultaneousIterQRStep hle (A * (simultaneousIterState hle A V₀ m).1)).2 :=
        simultaneousIterQRStep_isUnit_of_rank hle
          (by rw [Matrix.rank, hAV_range, ← Matrix.rank, hrank_pow (m + 1)])
      rw [simultaneousIterState_succ, ← range_mulVecLin_mul_right_of_isUnit _ hRm,
        ← simultaneousIterQRStep_mul hle _, hAV_range]
  obtain ⟨y, hy, h1, h2⟩ :=
    simultaneousIter_convergence_rate hNr hNra hNan hU hA hβ_anti hβ_pos V₀ hB₁ j hj k
  exact ⟨y, (hspan k).symm ▸ hy, h1.trans h2⟩

/-- Non-vacuity witness for `simultaneousIter_convergence_rate` on `ℝ³` with `N_r = 1`, `N_a = 2`,
eigenvalues `(1, 4 / 5, 2 / 5)`, and a coupled non-invariant starting block `V₀`. -/
theorem simultaneousIter_fin3_witness :
    let β : Fin 3 → ℝ := ![1, 4 / 5, 2 / 5]
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal β
    let V₀ : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 0]
    ∀ k : ℕ, ∃ y ∈ LinearMap.range (A ^ k * V₀).mulVecLin,
      ‖WithLp.toLp 2 (y - Pi.single (0 : Fin 3) 1)‖ ≤ (2 / 5 : ℝ) ^ k := by
  intro β A V₀ k
  have hU : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    Submonoid.one_mem _
  have hA : A = (1 : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal β *
      (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by simp [A]
  have hanti : Antitone (fun i : Fin 3 ↦ |β i|) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [β] <;> norm_num
  have hpos : 0 < |β ⟨0, by decide⟩| := by simp [β]
  have hB₁_eq : (topBlockCols (by decide : 2 ≤ 3) (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ * V₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [topBlockCols_def, V₀, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three,
        Fin.ext_iff]
  have hB₁ :
      IsUnit ((topBlockCols (by decide : 2 ≤ 3) (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ * V₀) := by
    rw [hB₁_eq]; exact isUnit_one
  obtain ⟨y, hy, h1, _⟩ := simultaneousIter_convergence_rate (N_r := 1) (N_a := 2) (n := 3)
    le_rfl (by decide) (by decide) hU hA hanti hpos V₀ hB₁ 0 (by decide) k
  have hZ : matrixFrobeniusNorm
      ((bottomBlockCols (N_a := 2) (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ * V₀ *
        ((topBlockCols (by decide : 2 ≤ 3) (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ * V₀)⁻¹) = 1 := by
    have hinv1 : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.mul_one 1)
    rw [hB₁_eq, hinv1, Matrix.mul_one, matrixFrobeniusNorm_def]
    have hsum : ∑ i : Fin (3 - 2), ∑ j : Fin 2,
        (((bottomBlockCols (N_a := 2) (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ * V₀) i j) ^ 2 = 1 := by
      simp [bottomBlockCols_def, V₀, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three,
        Fin.sum_univ_two, Fin.ext_iff]
    rw [hsum, Real.sqrt_one]
  have hcol : (fun i : Fin 3 ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i
        (Fin.castLE (by decide : 2 ≤ 3) (0 : Fin 2))) = Pi.single (0 : Fin 3) 1 := by
    ext i; fin_cases i <;> simp [Matrix.one_apply, Fin.ext_iff]
  have hβratio : |β ⟨2, by decide⟩| / |β (Fin.castLE (by decide) (0 : Fin 2))| = (2 / 5 : ℝ) := by
    simp [β]; norm_num
  rw [hZ, one_mul, hcol, hβratio] at h1
  exact ⟨y, hy, h1⟩

end SimultaneousIteration

/-! ### 5. Filter-Width Inversion and Asymptotic `N_p`-Invariance -/

section FilterWidthAndNpInvariance

/-- Existence and uniqueness of the main-peak half-width `δ ∈ [0, 1 / (4 * N_p)]` satisfying
`β(1 + δ; 1) = β_r` for every `N_p ≥ 1` and `β_r ∈ [7 / 10, 1]`. -/
theorem existsUnique_filterHalfWidth {N_p : ℕ} {β_r : ℝ} (hN : 0 < N_p)
    (hβ : β_r ∈ Set.Icc (7 / 10 : ℝ) 1) :
    ∃! δ : ℝ, δ ∈ Set.Icc (0 : ℝ) (1 / (4 * (N_p : ℝ))) ∧
      waveHoltzBeta N_p 1 (1 + δ) = β_r := by
  have hanti : StrictAntiOn (fun δ : ℝ ↦ waveHoltzBeta N_p 1 (1 + δ))
      (Set.Icc 0 (1 / (4 * (N_p : ℝ)))) := by
    intro δ₁ hδ₁ δ₂ hδ₂ hlt
    dsimp only
    rw [waveHoltzBeta_one_eq, waveHoltzBeta_one_eq]
    exact Real.strictAntiOn_cosineFilter_half_mainPeak hN
      ⟨by linarith [hδ₁.1], by linarith [hδ₁.2]⟩
      ⟨by linarith [hδ₂.1], by linarith [hδ₂.2]⟩ (by linarith)
  have h0 : waveHoltzBeta N_p 1 (1 + 0) = 1 := by
    rw [add_zero]; exact waveHoltzBeta_self hN one_ne_zero
  have hend : waveHoltzBeta N_p 1 (1 + 1 / (4 * (N_p : ℝ))) < 7 / 10 := by
    rw [waveHoltzBeta_one_eq]; exact Real.cosineFilter_half_mainPeak_end_lt hN
  have hcont : ContinuousOn (fun δ : ℝ ↦ waveHoltzBeta N_p 1 (1 + δ))
      (Set.Icc 0 (1 / (4 * (N_p : ℝ)))) :=
    ((continuous_waveHoltzBeta N_p 1).comp (continuous_const.add continuous_id)).continuousOn
  have hivt := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 / (4 * (N_p : ℝ)) by positivity) hcont
  have hmem : β_r ∈ Set.Icc (waveHoltzBeta N_p 1 (1 + 1 / (4 * (N_p : ℝ))))
      (waveHoltzBeta N_p 1 (1 + 0)) := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  obtain ⟨δ, hδ_mem, hδ_eq⟩ := hivt hmem
  exact ⟨δ, ⟨hδ_mem, hδ_eq⟩, fun δ' ⟨hδ'_mem, hδ'_eq⟩ ↦
    hanti.injOn hδ'_mem hδ_mem (hδ'_eq.trans hδ_eq.symm)⟩

/-- Main-peak half-width `δ = δ(N_p, β_r) ∈ [0, 1 / (4 * N_p)]` uniquely satisfying
`β(1 + δ; 1) = β_r` for `N_p ≥ 1` and `β_r ∈ [7 / 10, 1]` (and `0` outside that domain). -/
noncomputable def filterHalfWidth (N_p : ℕ) (β_r : ℝ) : ℝ :=
  if h : 0 < N_p ∧ β_r ∈ Set.Icc (7 / 10 : ℝ) 1 then
    (existsUnique_filterHalfWidth h.1 h.2).exists.choose
  else 0

/-- Definitional expansion of `filterHalfWidth`. -/
theorem filterHalfWidth_def (N_p : ℕ) (β_r : ℝ) :
    filterHalfWidth N_p β_r =
      if h : 0 < N_p ∧ β_r ∈ Set.Icc (7 / 10 : ℝ) 1 then
        (existsUnique_filterHalfWidth h.1 h.2).exists.choose
      else 0 := by
  rfl

/-- Interval membership `filterHalfWidth N_p β_r ∈ [0, 1 / (4 * N_p)]`. -/
theorem filterHalfWidth_mem_Icc {N_p : ℕ} {β_r : ℝ} (hN : 0 < N_p)
    (hβ : β_r ∈ Set.Icc (7 / 10 : ℝ) 1) :
    filterHalfWidth N_p β_r ∈ Set.Icc (0 : ℝ) (1 / (4 * (N_p : ℝ))) := by
  have h : 0 < N_p ∧ β_r ∈ Set.Icc (7 / 10 : ℝ) 1 := ⟨hN, hβ⟩
  simp only [filterHalfWidth_def, h]
  exact (existsUnique_filterHalfWidth h.1 h.2).exists.choose_spec.1

/-- Defining inversion equation `β(1 + δ(N_p, β_r); 1) = β_r`. -/
theorem waveHoltzBeta_one_add_filterHalfWidth {N_p : ℕ} {β_r : ℝ} (hN : 0 < N_p)
    (hβ : β_r ∈ Set.Icc (7 / 10 : ℝ) 1) :
    waveHoltzBeta N_p 1 (1 + filterHalfWidth N_p β_r) = β_r := by
  have h : 0 < N_p ∧ β_r ∈ Set.Icc (7 / 10 : ℝ) 1 := ⟨hN, hβ⟩
  simp only [filterHalfWidth_def, h]
  exact (existsUnique_filterHalfWidth h.1 h.2).exists.choose_spec.2

/-- Uniqueness characterization of `filterHalfWidth`. -/
theorem filterHalfWidth_eq_of_waveHoltzBeta_eq {N_p : ℕ} {β_r δ : ℝ} (hN : 0 < N_p)
    (hβ : β_r ∈ Set.Icc (7 / 10 : ℝ) 1) (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / (4 * (N_p : ℝ))))
    (heq : waveHoltzBeta N_p 1 (1 + δ) = β_r) :
    filterHalfWidth N_p β_r = δ :=
  (existsUnique_filterHalfWidth hN hβ).unique
    ⟨filterHalfWidth_mem_Icc hN hβ, waveHoltzBeta_one_add_filterHalfWidth hN hβ⟩ ⟨hδ, heq⟩

/-- At the peak value `β_r = 1`, the half-width vanishes: `filterHalfWidth N_p 1 = 0`. -/
@[simp]
theorem filterHalfWidth_one {N_p : ℕ} (hN : 0 < N_p) :
    filterHalfWidth N_p 1 = 0 :=
  filterHalfWidth_eq_of_waveHoltzBeta_eq hN ⟨by norm_num, le_rfl⟩
    ⟨le_rfl, by positivity⟩ (by rw [add_zero]; exact waveHoltzBeta_self hN one_ne_zero)

/-- Positivity of `filterHalfWidth` for `β_r ∈ [7 / 10, 1)`. -/
theorem filterHalfWidth_pos {N_p : ℕ} {β_r : ℝ} (hN : 0 < N_p)
    (hβ : β_r ∈ Set.Ico (7 / 10 : ℝ) 1) :
    0 < filterHalfWidth N_p β_r := by
  refine lt_of_le_of_ne (filterHalfWidth_mem_Icc hN ⟨hβ.1, hβ.2.le⟩).1 fun h0 ↦ ?_
  have hval := waveHoltzBeta_one_add_filterHalfWidth hN ⟨hβ.1, hβ.2.le⟩
  rw [← h0, add_zero, waveHoltzBeta_self hN one_ne_zero] at hval
  linarith [hβ.2]

/-- Strict monotonicity of `β_r ↦ filterHalfWidth N_p β_r` on `[7 / 10, 1]`. -/
theorem strictAntiOn_filterHalfWidth {N_p : ℕ} (hN : 0 < N_p) :
    StrictAntiOn (filterHalfWidth N_p) (Set.Icc (7 / 10 : ℝ) 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with heq | hgt
  · have h1 := waveHoltzBeta_one_add_filterHalfWidth hN hβ₁
    have h2 := waveHoltzBeta_one_add_filterHalfWidth hN hβ₂
    rw [heq] at h1; linarith
  · have hmem₁ := filterHalfWidth_mem_Icc hN hβ₁
    have hmem₂ := filterHalfWidth_mem_Icc hN hβ₂
    have hβ_lt : waveHoltzBeta N_p 1 (1 + filterHalfWidth N_p β₂) <
        waveHoltzBeta N_p 1 (1 + filterHalfWidth N_p β₁) := by
      rw [waveHoltzBeta_one_eq, waveHoltzBeta_one_eq]
      exact Real.strictAntiOn_cosineFilter_half_mainPeak hN
        ⟨by linarith [hmem₁.1], by linarith [hmem₁.2]⟩
        ⟨by linarith [hmem₂.1], by linarith [hmem₂.2]⟩ (by linarith)
    rw [waveHoltzBeta_one_add_filterHalfWidth hN hβ₁,
      waveHoltzBeta_one_add_filterHalfWidth hN hβ₂] at hβ_lt
    linarith

/-- Simultaneous iteration convergence-rate estimate
`CR(β_r) = β(1 + 2 * δ(N_p, β_r); 1) / β_r`. -/
noncomputable def siEstimatedCR (N_p : ℕ) (β_r : ℝ) : ℝ :=
  waveHoltzBeta N_p 1 (1 + 2 * filterHalfWidth N_p β_r) / β_r

/-- Definitional expansion of `siEstimatedCR`. -/
theorem siEstimatedCR_def (N_p : ℕ) (β_r : ℝ) :
    siEstimatedCR N_p β_r = waveHoltzBeta N_p 1 (1 + 2 * filterHalfWidth N_p β_r) / β_r := by
  rfl

/-- Ratio representation `siEstimatedCR N_p β_r = β(1 + 2 * δ; 1) / β(1 + δ; 1)` on
`[7 / 10, 1]`. -/
theorem siEstimatedCR_eq_ratio {N_p : ℕ} {β_r : ℝ} (hN : 0 < N_p)
    (hβ : β_r ∈ Set.Icc (7 / 10 : ℝ) 1) :
    siEstimatedCR N_p β_r =
      waveHoltzBeta N_p 1 (1 + 2 * filterHalfWidth N_p β_r) /
        waveHoltzBeta N_p 1 (1 + filterHalfWidth N_p β_r) := by
  rw [siEstimatedCR_def, waveHoltzBeta_one_add_filterHalfWidth hN hβ]

/-- Quantitative `O(N_p⁻²)` sinc approximation of the period-scaled WaveHoltz filter:
`|β(1 + t / N_p; 1) - sinc (2 * π * t)| ≤ t / (8 * π * N_p ^ 2)` for `N_p ≥ 1` and `t ≥ 0`. -/
theorem abs_waveHoltzBeta_one_add_div_sub_sinc_le {N_p : ℕ} (hN : 0 < N_p) {t : ℝ} (ht : 0 ≤ t) :
    |waveHoltzBeta N_p 1 (1 + t / (N_p : ℝ)) - Real.sinc (2 * Real.pi * t)| ≤
      t / (8 * Real.pi * (N_p : ℝ) ^ 2) := by
  rw [waveHoltzBeta_one_eq]
  exact Real.abs_cosineFilter_half_shifted_sub_sinc_le hN ht

private lemma tendsto_const_div_nat_sq (c a : ℝ) (ha : 0 < a) :
    Tendsto (fun N_p : ℕ ↦ c / (a * (N_p : ℝ) ^ 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Filter.Tendsto.const_mul_atTop ha
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop))

/-- Period-scaling limit: `β(1 + t / N_p; 1) → sinc (2 * π * t)` as `N_p → ∞` for `t ≥ 0`. -/
theorem tendsto_waveHoltzBeta_one_add_div {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N_p : ℕ ↦ waveHoltzBeta N_p 1 (1 + t / (N_p : ℝ))) atTop
      (𝓝 (Real.sinc (2 * Real.pi * t))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ (tendsto_const_div_nat_sq t (8 * Real.pi) (by positivity))
  filter_upwards [eventually_ge_atTop 1] with N_p hN
  rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs]
  exact abs_waveHoltzBeta_one_add_div_sub_sinc_le hN ht

private lemma scaled_filterHalfWidth_mem_Icc {N_p : ℕ} {β_r : ℝ} (hN : 0 < N_p)
    (hβ : β_r ∈ Set.Icc (7 / 10 : ℝ) 1) :
    (N_p : ℝ) * filterHalfWidth N_p β_r ∈ Set.Icc (0 : ℝ) (1 / 4) := by
  have hmem := filterHalfWidth_mem_Icc hN hβ
  have hNp_pos : (0 : ℝ) < (N_p : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨mul_nonneg hNp_pos.le hmem.1, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hmem.2 hNp_pos.le
  have heq : (N_p : ℝ) * (1 / (4 * (N_p : ℝ))) = 1 / 4 := by field_simp
  linarith

/-- Uniform `O(N_p⁻²)` sinc approximation for the scaled half-width `t_{N_p} = N_p * δ(N_p, β_r)`:
`|sinc (2 * π * (N_p * filterHalfWidth N_p β_r)) - β_r| ≤ 1 / (32 * π * N_p ^ 2)`. -/
theorem abs_sinc_two_pi_mul_scaled_filterHalfWidth_sub_le {N_p : ℕ} {β_r : ℝ} (hN : 0 < N_p)
    (hβ : β_r ∈ Set.Icc (7 / 10 : ℝ) 1) :
    |Real.sinc (2 * Real.pi * ((N_p : ℝ) * filterHalfWidth N_p β_r)) - β_r| ≤
      1 / (32 * Real.pi * (N_p : ℝ) ^ 2) := by
  set t : ℝ := (N_p : ℝ) * filterHalfWidth N_p β_r
  have ht_mem := scaled_filterHalfWidth_mem_Icc hN hβ
  have hNp0 : (N_p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have happrox := abs_waveHoltzBeta_one_add_div_sub_sinc_le hN ht_mem.1
  rw [show 1 + t / (N_p : ℝ) = 1 + filterHalfWidth N_p β_r by simp [t, hNp0],
    waveHoltzBeta_one_add_filterHalfWidth hN hβ, abs_sub_comm] at happrox
  calc |Real.sinc (2 * Real.pi * t) - β_r|
      ≤ t / (8 * Real.pi * (N_p : ℝ) ^ 2) := happrox
    _ ≤ (1 / 4) / (8 * Real.pi * (N_p : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right ht_mem.2 (by positivity)
    _ = 1 / (32 * Real.pi * (N_p : ℝ) ^ 2) := by ring

private lemma strictAntiOn_sinc_two_pi :
    StrictAntiOn (fun t : ℝ ↦ Real.sinc (2 * Real.pi * t)) (Set.Icc 0 (1 / 4)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  exact Real.strictAntiOn_sinc_Icc
    ⟨mul_nonneg (by positivity) ht₁.1, by nlinarith [ht₁.2, Real.pi_pos]⟩
    ⟨mul_nonneg (by positivity) ht₂.1, by nlinarith [ht₂.2, Real.pi_pos]⟩
    (mul_lt_mul_of_pos_left hlt (by positivity))

/-- Existence and uniqueness of the limiting scaled half-width `t_∞ ∈ [0, 1 / 4]` satisfying
`sinc (2 * π * t_∞) = β_r` for every `β_r ∈ [7 / 10, 1]`. -/
theorem existsUnique_limitScaledHalfWidth {β_r : ℝ} (hβ : β_r ∈ Set.Icc (7 / 10 : ℝ) 1) :
    ∃! t : ℝ, t ∈ Set.Icc (0 : ℝ) (1 / 4) ∧ Real.sinc (2 * Real.pi * t) = β_r := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.sinc (2 * Real.pi * t)) (Set.Icc 0 (1 / 4)) :=
    (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).continuousOn
  have h0 : Real.sinc (2 * Real.pi * 0) = 1 := by simp
  have hend : Real.sinc (2 * Real.pi * (1 / 4 : ℝ)) < 7 / 10 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sinc_pi_div_two,
      div_lt_div_iff₀ Real.pi_pos (by norm_num)]
    linarith [Real.pi_gt_three]
  have hivt := intermediate_value_Icc' (show (0 : ℝ) ≤ (1 / 4 : ℝ) by norm_num) hcont
  have hmem : β_r ∈ Set.Icc (Real.sinc (2 * Real.pi * (1 / 4 : ℝ)))
      (Real.sinc (2 * Real.pi * 0)) := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  obtain ⟨t, ht_mem, ht_eq⟩ := hivt hmem
  exact ⟨t, ⟨ht_mem, ht_eq⟩, fun t' ⟨ht'_mem, ht'_eq⟩ ↦
    strictAntiOn_sinc_two_pi.injOn ht'_mem ht_mem (ht'_eq.trans ht_eq.symm)⟩

/-- Asymptotic `1 / N_p` scaling of the half-width and `N_p`-invariance of `siEstimatedCR`: as
`N_p → ∞`, `N_p * filterHalfWidth N_p β_r` converges to the unique `t_∞ ∈ [0, 1 / 4]` with
`sinc (2 * π * t_∞) = β_r`, and `siEstimatedCR N_p β_r` converges to the `N_p`-independent limit
`sinc (4 * π * t_∞) / β_r`. -/
theorem tendsto_scaled_filterHalfWidth_and_siEstimatedCR {β_r : ℝ}
    (hβ : β_r ∈ Set.Icc (7 / 10 : ℝ) 1) {t_inf : ℝ} (ht_mem : t_inf ∈ Set.Icc (0 : ℝ) (1 / 4))
    (ht_eq : Real.sinc (2 * Real.pi * t_inf) = β_r) :
    Tendsto (fun N_p : ℕ ↦ (N_p : ℝ) * filterHalfWidth N_p β_r) atTop (𝓝 t_inf) ∧
      Tendsto (fun N_p : ℕ ↦ siEstimatedCR N_p β_r) atTop
        (𝓝 (Real.sinc (4 * Real.pi * t_inf) / β_r)) := by
  have hsinc_lim : Tendsto
      (fun N_p : ℕ ↦ Real.sinc (2 * Real.pi * ((N_p : ℝ) * filterHalfWidth N_p β_r)))
      atTop (𝓝 β_r) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ (tendsto_const_div_nat_sq 1 (32 * Real.pi) (by positivity))
    filter_upwards [eventually_ge_atTop 1] with N_p hN
    rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs]
    exact abs_sinc_two_pi_mul_scaled_filterHalfWidth_sub_le hN hβ
  have ht_lim : Tendsto (fun N_p : ℕ ↦ (N_p : ℝ) * filterHalfWidth N_p β_r) atTop (𝓝 t_inf) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlo : ∀ᶠ N_p : ℕ in atTop, t_inf - ε < (N_p : ℝ) * filterHalfWidth N_p β_r := by
      by_cases ha : t_inf - ε < 0
      · filter_upwards [eventually_ge_atTop 1] with N_p hN
        linarith [(scaled_filterHalfWidth_mem_Icc hN hβ).1]
      · push Not at ha
        have hgap : β_r < Real.sinc (2 * Real.pi * (t_inf - ε)) := by
          rw [← ht_eq]
          exact strictAntiOn_sinc_two_pi ⟨ha, by linarith [ht_mem.2]⟩ ht_mem (by linarith)
        filter_upwards [eventually_ge_atTop 1, hsinc_lim.eventually (Iio_mem_nhds hgap)] with
          N_p hN hs
        by_contra hle; push Not at hle
        have hge := strictAntiOn_sinc_two_pi.antitoneOn
          (scaled_filterHalfWidth_mem_Icc hN hβ) ⟨ha, by linarith [ht_mem.2]⟩ hle
        linarith [Set.mem_Iio.mp hs]
    have hhi : ∀ᶠ N_p : ℕ in atTop, (N_p : ℝ) * filterHalfWidth N_p β_r < t_inf + ε := by
      by_cases hb : (1 / 4 : ℝ) < t_inf + ε
      · filter_upwards [eventually_ge_atTop 1] with N_p hN
        linarith [(scaled_filterHalfWidth_mem_Icc hN hβ).2]
      · push Not at hb
        have hgap : Real.sinc (2 * Real.pi * (t_inf + ε)) < β_r := by
          rw [← ht_eq]
          exact strictAntiOn_sinc_two_pi ht_mem ⟨by linarith [ht_mem.1], hb⟩ (by linarith)
        filter_upwards [eventually_ge_atTop 1, hsinc_lim.eventually (Ioi_mem_nhds hgap)] with
          N_p hN hs
        by_contra hge; push Not at hge
        have hle := strictAntiOn_sinc_two_pi.antitoneOn
          ⟨by linarith [ht_mem.1], hb⟩ (scaled_filterHalfWidth_mem_Icc hN hβ) hge
        linarith [Set.mem_Ioi.mp hs]
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hlo.and hhi)
    refine ⟨M, fun N_p hN ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hM N_p hN
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  refine ⟨ht_lim, ?_⟩
  have hmain : Tendsto
      (fun N_p : ℕ ↦ Real.sinc (4 * Real.pi * ((N_p : ℝ) * filterHalfWidth N_p β_r)) / β_r)
      atTop (𝓝 (Real.sinc (4 * Real.pi * t_inf) / β_r)) :=
    ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).tendsto t_inf |>.comp
      ht_lim).div_const β_r
  have hdiff : Tendsto
      (fun N_p : ℕ ↦ siEstimatedCR N_p β_r -
        Real.sinc (4 * Real.pi * ((N_p : ℝ) * filterHalfWidth N_p β_r)) / β_r)
      atTop (𝓝 0) := by
    have hβ_pos : 0 < β_r := by linarith [hβ.1]
    refine squeeze_zero_norm' ?_
      (tendsto_const_div_nat_sq 1 (16 * Real.pi * β_r) (by positivity))
    filter_upwards [eventually_ge_atTop 1] with N_p hN
    rw [Real.norm_eq_abs, siEstimatedCR_def, ← sub_div, abs_div, abs_of_pos hβ_pos]
    set t : ℝ := (N_p : ℝ) * filterHalfWidth N_p β_r
    have ht_mem := scaled_filterHalfWidth_mem_Icc hN hβ
    have hNp0 : (N_p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2t0 : 0 ≤ 2 * t := by linarith [ht_mem.1]
    have h2t_le : 2 * t ≤ 1 / 2 := by linarith [ht_mem.2]
    have happrox := abs_waveHoltzBeta_one_add_div_sub_sinc_le hN h2t0
    have harg : 1 + (2 * t) / (N_p : ℝ) = 1 + 2 * filterHalfWidth N_p β_r := by
      simp only [t]; field_simp
    rw [harg, show 2 * Real.pi * (2 * t) = 4 * Real.pi * t by ring] at happrox
    have hnum : |waveHoltzBeta N_p 1 (1 + 2 * filterHalfWidth N_p β_r) -
        Real.sinc (4 * Real.pi * t)| ≤ 1 / (16 * Real.pi * (N_p : ℝ) ^ 2) :=
      happrox.trans ((div_le_div_of_nonneg_right h2t_le (by positivity)).trans_eq (by ring))
    exact (div_le_div_of_nonneg_right hnum hβ_pos.le).trans_eq (by ring)
  simpa only [sub_add_cancel, zero_add] using hdiff.add hmain

end FilterWidthAndNpInvariance

end Papers.arxiv_2507_18282
