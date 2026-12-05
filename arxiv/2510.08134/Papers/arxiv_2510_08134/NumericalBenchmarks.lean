module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sahu, Emanuele Macca, Rathan
   Samala, "Semi-Implicit Central scheme for Hyperbolic Systems of Balance Laws with Relaxed
   Source Term", arXiv:2510.08134, https://arxiv.org/abs/2510.08134, DOI:
   https://doi.org/10.1016/j.jcp.2026.115100. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08134.BalanceLaws
public import Papers.arxiv_2510_08134.BroadwellModel
public import Papers.arxiv_2510_08134.EulerModels
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Section 5 Numerical Benchmark CFL Spectral Radii and Initial-Data Specifications

Formalization of Section 5 (Numerical Examples, Sections 5.1–5.5) of S. Sahu, E. Macca, and
R. Samala, *Semi-Implicit Central scheme for Hyperbolic Systems of Balance Laws with Relaxed
Source Term* (`arXiv:2510.08134`, `manuscript.tex`), under standard Lean axioms:
CFL time-step feasibility for Courant numbers `0.9` and `1 / 3`, exact characteristic spectral
radii and real Jacobian eigenvalue enclosures for the Jin–Xin, shallow water, Broadwell, ideal-gas
Euler, and isentropic Euler systems, and well-prepared/unprepared smooth and Riemann initial-data
specifications (`\eqref{smoothdata:XinJin}`, `\eqref{smoothdata:Broadwell}`, Sec. 5.1–5.5).

## Main declarations

- **CFL time steps and model spectral radii (Section 5)**:
  `cflTimeStep_nine_tenths_satisfiesCFLCondition`, `cflTimeStep_one_third_satisfiesCFLCondition`,
  `jinXin_spectralRadius_eq_one`, `jinXinJacobian_eigenvalue_mem`, `shallowWaterMaxSpeed`,
  `shallowWater_maxSpeed`, `shallowWaterJacobian_eigenvalue_mem`, `broadwell_maxSpeed_eq_one`,
  `broadwellJacobian_eigenvalue_mem`, `idealGasEulerJacobian`, `hasFDerivAt_idealGasEulerFlux`,
  `idealGasSoundSpeed`, `idealGasEulerMaxSpeed`, `idealGasEuler_soundSpeed`,
  `idealGasEuler_maxSpeed`, `idealGasEulerJacobian_mulVec_vel`,
  `idealGasEulerJacobian_mulVec_pos`, `idealGasEulerJacobian_mulVec_neg`,
  `linearIndependent_idealGasEulerEigenvectors`, `idealGasEulerJacobian_eigenvalue_mem`,
  `isentropicEulerMaxSpeed`, `isentropicEuler_maxSpeed`, `isentropicEulerJacobian_eigenvalue_mem`.
- **Section 5.1–5.5 benchmark initial-data specifications**:
  `jinXinSmoothPreparedIC`, `jinXinSmoothPreparedIC_well_prepared`, `jinXinSmoothUnpreparedIC`,
  `jinXinSmoothUnpreparedIC_off_eq`, `jinXinSmoothUnpreparedIC_quarter_off_eq`,
  `jinXinRiemannIC`, `jinXinSource_jinXinRiemannIC`, `shallowWaterSmoothIC`,
  `shallowWaterSmoothIC_well_prepared`, `shallowWaterRiemannIC`,
  `shallowWaterRiemannIC_unprepared`, `broadwellSmoothIC`, `broadwellSmoothIC_well_prepared`,
  `broadwellRiemannIC`, `broadwellRiemannIC_pos_and_off_eq`, `eulerHeatRiemannIC`,
  `eulerHeatRiemannIC_pos_and_pressure`, `eulerFrictionRiemannIC`,
  `eulerFrictionRiemannIC_pos_pressure_zero_source`, `isentropicFrictionRiemannIC`,
  `isentropicFrictionRiemannIC_pos_pressure_zero_source`.

## Source correspondence

- `manuscript.tex` (Section 5, Sections 5.1–5.5):
  - CFL condition (`\text{CFL} = 0.9`, `1 / 3`) and maximum wave speeds:
    `cflTimeStep_nine_tenths_satisfiesCFLCondition`, `cflTimeStep_one_third_satisfiesCFLCondition`,
    `jinXin_spectralRadius_eq_one`, `jinXinJacobian_eigenvalue_mem`, `shallowWaterMaxSpeed`,
    `shallowWater_maxSpeed`, `shallowWaterJacobian_eigenvalue_mem`, `broadwell_maxSpeed_eq_one`,
    `broadwellJacobian_eigenvalue_mem`, `idealGasEulerJacobian`, `hasFDerivAt_idealGasEulerFlux`,
    `idealGasSoundSpeed`, `idealGasEulerMaxSpeed`, `idealGasEuler_soundSpeed`,
    `idealGasEuler_maxSpeed`, `idealGasEulerJacobian_eigenvalue_mem`, `isentropicEulerMaxSpeed`,
    `isentropicEuler_maxSpeed`, `isentropicEulerJacobian_eigenvalue_mem`.
  - Section 5.1 Jin–Xin (`\eqref{smoothdata:XinJin}`, Riemann problem): `jinXinSmoothPreparedIC`,
    `jinXinSmoothPreparedIC_well_prepared`, `jinXinSmoothUnpreparedIC`,
    `jinXinSmoothUnpreparedIC_off_eq`, `jinXinSmoothUnpreparedIC_quarter_off_eq`,
    `jinXinRiemannIC`, `jinXinSource_jinXinRiemannIC`.
  - Section 5.2 Shallow water: `shallowWaterSmoothIC`, `shallowWaterSmoothIC_well_prepared`,
    `shallowWaterRiemannIC`, `shallowWaterRiemannIC_unprepared`.
  - Section 5.3 Broadwell (`\eqref{smoothdata:Broadwell}`, Riemann problem): `broadwellSmoothIC`,
    `broadwellSmoothIC_well_prepared`, `broadwellRiemannIC`, `broadwellRiemannIC_pos_and_off_eq`.
  - Section 5.4 Euler with heat transfer: `eulerHeatRiemannIC`,
    `eulerHeatRiemannIC_pos_and_pressure`.
  - Section 5.5 Full and isentropic Euler with stiff friction: `eulerFrictionRiemannIC`,
    `eulerFrictionRiemannIC_pos_pressure_zero_source`, `isentropicFrictionRiemannIC`,
    `isentropicFrictionRiemannIC_pos_pressure_zero_source`.

-/

public section
namespace Papers.arxiv_2510_08134
noncomputable section

open NumericalAnalysis.FiniteVolume Matrix

/-! ### 1. Section 5 CFL Time Steps and Model Spectral Radii -/

section BenchmarkCFL

private lemma max_abs_add_sub_eq_abs_add (u : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    max |u + c| |u - c| = |u| + c := by
  refine le_antisymm (max_le ((abs_add_le u c).trans_eq (by rw [abs_of_nonneg hc]))
      ((abs_sub u c).trans_eq (by rw [abs_of_nonneg hc]))) ?_
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (add_nonneg hu hc)]; exact le_max_left _ _
  · rw [abs_of_nonpos hu, show |u - c| = -u + c by rw [abs_of_nonpos (by linarith)]; ring]
    exact le_max_right _ _

private lemma hyperbolic2x2_eigenvalue_mem {u cSq : ℝ} (hc : 0 ≤ cSq) {v : Fin 2 → ℝ} {μ : ℝ}
    (hv : v ≠ 0) (heig : Matrix.of ![![0, 1], ![cSq - u ^ 2, 2 * u]] *ᵥ v = μ • v) :
    μ = u + Real.sqrt cSq ∨ μ = u - Real.sqrt cSq := by
  have hrow0 : v 1 = μ * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun heig 0
  have hv0 : v 0 ≠ 0 := fun h ↦
    have hv1 : v 1 = 0 := by rw [hrow0, h, mul_zero]
    hv (funext fun i ↦ by fin_cases i <;> assumption)
  have hrow1 : (cSq - u ^ 2) * v 0 + (2 * u) * v 1 = μ * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun heig 1
  have hmul : ((μ - u) ^ 2 - cSq) * v 0 = 0 := by
    have h1 : (cSq - u ^ 2) * v 0 + (2 * u) * (μ * v 0) - μ * (μ * v 0) = 0 := by
      rw [← hrow0]; linarith
    calc ((μ - u) ^ 2 - cSq) * v 0 = -((cSq - u ^ 2) * v 0 + (2 * u) * (μ * v 0) -
          μ * (μ * v 0)) := by ring
      _ = 0 := by rw [h1, neg_zero]
  have hsq : (μ - u) ^ 2 = Real.sqrt cSq ^ 2 := by
    rw [Real.sq_sqrt hc]; exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hv0)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg <;> [left; right] <;> linarith

/-- CFL feasibility for the benchmark Courant number `0.9` (`9 / 10`). -/
theorem cflTimeStep_nine_tenths_satisfiesCFLCondition {dx maxWaveSpeed : ℝ}
    (hdx : 0 < dx) (hL : 0 < maxWaveSpeed) :
    SatisfiesCFLCondition (cflTimeStep (9 / 10) dx maxWaveSpeed) dx maxWaveSpeed (9 / 10) :=
  satisfiesCFLCondition_cflTimeStep (by norm_num) (by norm_num) hdx hL

/-- CFL feasibility for the classical Courant number `1 / 3`. -/
theorem cflTimeStep_one_third_satisfiesCFLCondition {dx maxWaveSpeed : ℝ}
    (hdx : 0 < dx) (hL : 0 < maxWaveSpeed) :
    SatisfiesCFLCondition (cflTimeStep (1 / 3) dx maxWaveSpeed) dx maxWaveSpeed (1 / 3) :=
  satisfiesCFLCondition_cflTimeStep (by norm_num) (by norm_num) hdx hL

/-- Exact spectral radius `Λ_max = 1` of the 1D Jin–Xin system from `jinXinEigenvalues`. -/
theorem jinXin_spectralRadius_eq_one : max |jinXinEigenvalues 0| |jinXinEigenvalues 1| = 1 := by
  simp [jinXinEigenvalues_zero, jinXinEigenvalues_one]

/-- Every real eigenvalue `μ` of `jinXinJacobian` belongs to `{1, -1}` and satisfies `|μ| ≤ 1`. -/
theorem jinXinJacobian_eigenvalue_mem {μ : ℝ} {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (heig : jinXinJacobian *ᵥ v = μ • v) : (μ = 1 ∨ μ = -1) ∧ |μ| ≤ 1 := by
  have h0 : v 1 = μ * v 0 := by
    simpa [jinXinJacobian_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun heig 0
  have h1 : v 0 = μ * v 1 := by
    simpa [jinXinJacobian_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun heig 1
  have hsq : μ ^ 2 = 1 := by
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 = 0 := by rw [h0, hv0, mul_zero]
      exact absurd (funext fun i ↦ by fin_cases i <;> assumption) hv
    · exact mul_right_cancel₀ hv0 (by calc μ ^ 2 * v 0 = μ * (μ * v 0) := by ring
        _ = μ * v 1 := by rw [← h0]
        _ = 1 * v 0 := by rw [← h1, one_mul])
  rcases sq_eq_one_iff.mp hsq with rfl | rfl <;> norm_num

/-- Maximum characteristic wave speed `|u| + √h` of the 1D shallow water system (`U = ![h, hu]`).
-/
def shallowWaterMaxSpeed (U : Fin 2 → ℝ) : ℝ := |U 1 / U 0| + Real.sqrt (U 0)
theorem shallowWaterMaxSpeed_def :
    shallowWaterMaxSpeed = fun U : Fin 2 → ℝ ↦ |U 1 / U 0| + Real.sqrt (U 0) := by rfl
@[simp, grind =] theorem shallowWaterMaxSpeed_apply (U : Fin 2 → ℝ) :
    shallowWaterMaxSpeed U = |U 1 / U 0| + Real.sqrt (U 0) := by rfl

/-- Exact maximum wave speed `|u| + √h` and positivity for shallow water when `0 < h`. -/
theorem shallowWater_maxSpeed {U : Fin 2 → ℝ} (h0 : 0 < U 0) :
    max |U 1 / U 0 + Real.sqrt (U 0)| |U 1 / U 0 - Real.sqrt (U 0)| = shallowWaterMaxSpeed U ∧
      0 < shallowWaterMaxSpeed U :=
  ⟨by simpa [shallowWaterMaxSpeed_apply] using
      max_abs_add_sub_eq_abs_add (U 1 / U 0) (Real.sqrt_nonneg (U 0)),
    add_pos_of_nonneg_of_pos (abs_nonneg _) (Real.sqrt_pos.mpr h0)⟩

/-- Every real eigenvalue `μ` of `shallowWaterJacobian U` (`0 < U 0`) is `U 1 / U 0 ± √(U 0)` and
satisfies `|μ| ≤ shallowWaterMaxSpeed U`. -/
theorem shallowWaterJacobian_eigenvalue_mem {U v : Fin 2 → ℝ} {μ : ℝ} (h0 : 0 < U 0)
    (hv : v ≠ 0) (heig : shallowWaterJacobian U *ᵥ v = μ • v) :
    (μ = U 1 / U 0 + Real.sqrt (U 0) ∨ μ = U 1 / U 0 - Real.sqrt (U 0)) ∧
      |μ| ≤ shallowWaterMaxSpeed U := by
  have heig' : Matrix.of ![![0, 1], ![U 0 - (U 1 / U 0) ^ 2, 2 * (U 1 / U 0)]] *ᵥ v = μ • v := by
    convert heig using 2; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  have hdisj := hyperbolic2x2_eigenvalue_mem h0.le hv heig'
  refine ⟨hdisj, ?_⟩; rw [← (shallowWater_maxSpeed h0).1]
  rcases hdisj with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _]

/-- Exact spectral radius `Λ_max = 1` of the 1D Broadwell system with eigenvalues `0, ±1`. -/
theorem broadwell_maxSpeed_eq_one : max |(0 : ℝ)| (max |(1 : ℝ)| |(-1 : ℝ)|) = 1 := by norm_num

/-- Every real eigenvalue `μ` of `broadwellJacobian` lies in `{0, 1, -1}` and satisfies `|μ| ≤ 1`.
-/
theorem broadwellJacobian_eigenvalue_mem {v : Fin 3 → ℝ} {μ : ℝ} (hv : v ≠ 0)
    (heig : broadwellJacobian *ᵥ v = μ • v) : (μ = 0 ∨ μ = 1 ∨ μ = -1) ∧ |μ| ≤ 1 := by
  have h0 : v 1 = μ * v 0 := by
    simpa [broadwellJacobian_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      congr_fun heig 0
  have h1 : v 2 = μ * v 1 := by
    simpa [broadwellJacobian_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      congr_fun heig 1
  have h2 : v 1 = μ * v 2 := by
    simpa [broadwellJacobian_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      congr_fun heig 2
  have hdisj : μ = 0 ∨ μ = 1 ∨ μ = -1 := by
    by_cases hv1 : v 1 = 0
    · have hv2 : v 2 = 0 := by rw [h1, hv1, mul_zero]
      have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
      left; exact (mul_eq_zero.mp (h0 ▸ hv1)).resolve_right hv0
    · right; exact sq_eq_one_iff.mp (mul_right_cancel₀ hv1 (by calc
        μ ^ 2 * v 1 = μ * (μ * v 1) := by ring
        _ = μ * v 2 := by rw [← h1]
        _ = 1 * v 1 := by rw [← h2, one_mul]))
  refine ⟨hdisj, ?_⟩; rcases hdisj with rfl | rfl | rfl <;> norm_num

/-- Flux Jacobian matrix of `idealGasEulerFlux γ` on conservative variables `U = ![ρ, ρ u, ρ E]`. -/
def idealGasEulerJacobian (γ : ℝ) (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := U 1 / U 0; let E := U 2 / U 0
  Matrix.of ![![0, 1, 0], ![((γ - 3) / 2) * u ^ 2, (3 - γ) * u, γ - 1],
    ![-γ * u * E + (γ - 1) * u ^ 3, γ * E - (3 * (γ - 1) / 2) * u ^ 2, γ * u]]

theorem idealGasEulerJacobian_def (γ : ℝ) (U : Fin 3 → ℝ) : idealGasEulerJacobian γ U =
    let u := U 1 / U 0; let E := U 2 / U 0
    Matrix.of ![![0, 1, 0], ![((γ - 3) / 2) * u ^ 2, (3 - γ) * u, γ - 1],
      ![-γ * u * E + (γ - 1) * u ^ 3, γ * E - (3 * (γ - 1) / 2) * u ^ 2, γ * u]] := by rfl

@[simp, grind =] theorem idealGasEulerJacobian_apply (γ : ℝ) (U : Fin 3 → ℝ) (i j : Fin 3) :
    idealGasEulerJacobian γ U i j =
      (let u := U 1 / U 0; let E := U 2 / U 0
      ![![0, 1, 0], ![((γ - 3) / 2) * u ^ 2, (3 - γ) * u, γ - 1],
        ![-γ * u * E + (γ - 1) * u ^ 3, γ * E - (3 * (γ - 1) / 2) * u ^ 2, γ * u]]) i j := by rfl

private lemma hasFDerivAt_eq_of_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' g' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) (h : ∀ v, f' v = g' v) : HasFDerivAt f g' x :=
  (ContinuousLinearMap.ext h) ▸ hf

/-- Exact Fréchet derivative of `idealGasEulerFlux γ` whenever `U 0 ≠ 0`. -/
theorem hasFDerivAt_idealGasEulerFlux {γ : ℝ} {U : Fin 3 → ℝ} (h0 : U 0 ≠ 0) :
    HasFDerivAt (idealGasEulerFlux γ)
      (Matrix.toLin' (idealGasEulerJacobian γ U)).toContinuousLinearMap U := by
  let pr (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have d0 := (pr 0).hasFDerivAt (x := U); have d1 := (pr 1).hasFDerivAt (x := U)
  have d2 := (pr 2).hasFDerivAt (x := U)
  have dinv := hasFDerivAt_eq_of_apply ((hasFDerivAt_inv h0).comp U d0)
    (fun v ↦ by simp [pr, mul_comm]) (g' := (-(U 0 ^ 2)⁻¹) • pr 0)
  have dq1 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 1 / q 0)
      (U 1 • ((-(U 0 ^ 2)⁻¹) • pr 0) + (U 0)⁻¹ • pr 1) U := by
    rw [show (fun q : Fin 3 → ℝ ↦ q 1 / q 0) = fun q ↦ q 1 * (q 0)⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _]; exact d1.mul dinv
  have dnum2 := hasFDerivAt_eq_of_apply (d1.pow 2) (fun v ↦ by simp [pr])
    (g' := (2 * U 1) • pr 1)
  have dq2 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 1 ^ 2 / q 0)
      ((U 1 ^ 2) • ((-(U 0 ^ 2)⁻¹) • pr 0) + (U 0)⁻¹ • ((2 * U 1) • pr 1)) U := by
    rw [show (fun q : Fin 3 → ℝ ↦ q 1 ^ 2 / q 0) = fun q ↦ q 1 ^ 2 * (q 0)⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _]; exact dnum2.mul dinv
  have hpi : HasFDerivAt (idealGasEulerFlux γ) (ContinuousLinearMap.pi fun i : Fin 3 ↦
      match i with
      | 0 => pr 1
      | 1 => (1 - (γ - 1) / 2) • ((U 1 ^ 2) • ((-(U 0 ^ 2)⁻¹) • pr 0) +
          (U 0)⁻¹ • ((2 * U 1) • pr 1)) + (γ - 1) • pr 2
      | 2 => (U 1 / U 0) • (γ • pr 2 - ((γ - 1) / 2) •
          ((U 1 ^ 2) • ((-(U 0 ^ 2)⁻¹) • pr 0) + (U 0)⁻¹ • ((2 * U 1) • pr 1))) +
          (γ * U 2 - ((γ - 1) / 2) * (U 1 ^ 2 / U 0)) •
            (U 1 • ((-(U 0 ^ 2)⁻¹) • pr 0) + (U 0)⁻¹ • pr 1)) U := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, idealGasEulerFlux_zero]; exact d1
    · simp only [Fin.mk_one, Fin.isValue, idealGasEulerFlux_one]
      exact hasFDerivAt_eq_of_apply
        ((dq2.const_mul (1 - (γ - 1) / 2)).add (d2.const_mul (γ - 1))) (fun v ↦ by simp [pr])
    · simp only [Fin.reduceFinMk, Fin.isValue, idealGasEulerFlux_two]
      exact hasFDerivAt_eq_of_apply
        (dq1.mul ((d2.const_mul γ).sub (dq2.const_mul ((γ - 1) / 2)))) (fun v ↦ by simp [pr])
  refine hasFDerivAt_eq_of_apply hpi fun v ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
  ext i; fin_cases i
  · simp [idealGasEulerJacobian_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, pr]
  · simp only [Fin.mk_one, Fin.isValue, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
      smul_eq_mul, ContinuousLinearMap.proj_apply, idealGasEulerJacobian_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val, pr]
    field_simp [h0]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, ContinuousLinearMap.pi_apply, add_apply, sub_apply,
      smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, idealGasEulerJacobian_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val, pr]
    field_simp [h0]; ring

/-- Ideal-gas acoustic sound speed `c = √(γ p / ρ)`. -/
def idealGasSoundSpeed (γ : ℝ) (U : Fin 3 → ℝ) : ℝ := Real.sqrt (γ * idealGasPressure γ U / U 0)
theorem idealGasSoundSpeed_def (γ : ℝ) :
    idealGasSoundSpeed γ = fun U ↦ Real.sqrt (γ * idealGasPressure γ U / U 0) := by rfl
@[simp, grind =] theorem idealGasSoundSpeed_apply (γ : ℝ) (U : Fin 3 → ℝ) :
    idealGasSoundSpeed γ U = Real.sqrt (γ * idealGasPressure γ U / U 0) := by rfl

/-- Maximum characteristic wave speed `|u| + c` of the 1D ideal-gas Euler equations. -/
def idealGasEulerMaxSpeed (γ : ℝ) (U : Fin 3 → ℝ) : ℝ := |U 1 / U 0| + idealGasSoundSpeed γ U
theorem idealGasEulerMaxSpeed_def (γ : ℝ) :
    idealGasEulerMaxSpeed γ = fun U ↦ |U 1 / U 0| + idealGasSoundSpeed γ U := by rfl
@[simp, grind =] theorem idealGasEulerMaxSpeed_apply (γ : ℝ) (U : Fin 3 → ℝ) :
    idealGasEulerMaxSpeed γ U = |U 1 / U 0| + idealGasSoundSpeed γ U := by rfl

/-- Positivity and square identity `c ^ 2 = γ p / ρ` for `idealGasSoundSpeed`. -/
theorem idealGasEuler_soundSpeed {γ : ℝ} {U : Fin 3 → ℝ} (hγ : 0 < γ) (h0 : 0 < U 0)
    (hp : 0 < idealGasPressure γ U) :
    0 < idealGasSoundSpeed γ U ∧ idealGasSoundSpeed γ U ^ 2 = γ * idealGasPressure γ U / U 0 := by
  have harg : 0 < γ * idealGasPressure γ U / U 0 := div_pos (mul_pos hγ hp) h0
  exact ⟨Real.sqrt_pos.mpr harg, Real.sq_sqrt harg.le⟩

/-- Exact spectral radius `|u| + c` and positivity over the Euler speeds `u, u ± c`. -/
theorem idealGasEuler_maxSpeed {γ : ℝ} {U : Fin 3 → ℝ} (hγ : 0 < γ) (h0 : 0 < U 0)
    (hp : 0 < idealGasPressure γ U) :
    max |U 1 / U 0|
        (max |U 1 / U 0 + idealGasSoundSpeed γ U| |U 1 / U 0 - idealGasSoundSpeed γ U|) =
      idealGasEulerMaxSpeed γ U ∧ 0 < idealGasEulerMaxSpeed γ U := by
  have hc := (idealGasEuler_soundSpeed hγ h0 hp).1
  rw [max_abs_add_sub_eq_abs_add (U 1 / U 0) hc.le, idealGasEulerMaxSpeed_apply]
  exact ⟨max_eq_right (le_add_of_nonneg_right hc.le), add_pos_of_nonneg_of_pos (abs_nonneg _) hc⟩

/-- Contact-wave right eigenvector `![1, u, u^2 / 2]` of `idealGasEulerJacobian γ U` with
eigenvalue `u = U 1 / U 0`. -/
theorem idealGasEulerJacobian_mulVec_vel (γ : ℝ) (U : Fin 3 → ℝ) :
    idealGasEulerJacobian γ U *ᵥ ![1, U 1 / U 0, (U 1 / U 0) ^ 2 / 2] =
      (U 1 / U 0) • ![1, U 1 / U 0, (U 1 / U 0) ^ 2 / 2] := by
  ext i; fin_cases i <;>
    simp [idealGasEulerJacobian_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma idealGasEulerJacobian_mulVec_acoustic_aux {γ : ℝ} {U : Fin 3 → ℝ} (h0 : U 0 ≠ 0)
    (s : ℝ) (hs : s ^ 2 = γ * idealGasPressure γ U / U 0) :
    let u := U 1 / U 0; let H := (U 2 + idealGasPressure γ U) / U 0
    idealGasEulerJacobian γ U *ᵥ ![1, u + s, H + u * s] = (u + s) • ![1, u + s, H + u * s] := by
  intro u H; ext i; fin_cases i
  · simp [idealGasEulerJacobian_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, u]
  · simp only [Fin.mk_one, Fin.isValue, idealGasEulerJacobian_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val, mul_one, Pi.smul_apply,
      smul_eq_mul, u, H]
    suffices ((γ - 3) / 2) * (U 1 / U 0) ^ 2 + (3 - γ) * (U 1 / U 0) * (U 1 / U 0 + s) +
        (γ - 1) * ((U 2 + idealGasPressure γ U) / U 0 + (U 1 / U 0) * s) -
        (U 1 / U 0 + s) * (U 1 / U 0 + s) = 0 by linarith
    calc ((γ - 3) / 2) * (U 1 / U 0) ^ 2 + (3 - γ) * (U 1 / U 0) * (U 1 / U 0 + s) +
          (γ - 1) * ((U 2 + idealGasPressure γ U) / U 0 + (U 1 / U 0) * s) -
          (U 1 / U 0 + s) * (U 1 / U 0 + s)
        = (γ - 1) * ((U 2 + idealGasPressure γ U) / U 0 - (U 1 / U 0) ^ 2 / 2) - s ^ 2 := by ring
      _ = 0 := by rw [hs, idealGasPressure_apply]; field_simp [h0]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, idealGasEulerJacobian_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val, mul_one,
      Pi.smul_apply, smul_eq_mul, u, H]
    suffices (-γ * (U 1 / U 0) * (U 2 / U 0) + (γ - 1) * (U 1 / U 0) ^ 3) +
        (γ * (U 2 / U 0) - (3 * (γ - 1) / 2) * (U 1 / U 0) ^ 2) * (U 1 / U 0 + s) +
        (γ * (U 1 / U 0)) * ((U 2 + idealGasPressure γ U) / U 0 + (U 1 / U 0) * s) -
        (U 1 / U 0 + s) * ((U 2 + idealGasPressure γ U) / U 0 + (U 1 / U 0) * s) = 0 by linarith
    calc (-γ * (U 1 / U 0) * (U 2 / U 0) + (γ - 1) * (U 1 / U 0) ^ 3) +
          (γ * (U 2 / U 0) - (3 * (γ - 1) / 2) * (U 1 / U 0) ^ 2) * (U 1 / U 0 + s) +
          (γ * (U 1 / U 0)) * ((U 2 + idealGasPressure γ U) / U 0 + (U 1 / U 0) * s) -
          (U 1 / U 0 + s) * ((U 2 + idealGasPressure γ U) / U 0 + (U 1 / U 0) * s)
        = (U 1 / U 0) * ((γ - 1) * ((U 2 + idealGasPressure γ U) / U 0 - (U 1 / U 0) ^ 2 / 2) -
            s ^ 2) + s * ((γ - 1) * (U 2 / U 0 - (U 1 / U 0) ^ 2 / 2) -
            idealGasPressure γ U / U 0) := by ring
      _ = 0 := by rw [hs, idealGasPressure_apply]; field_simp [h0]; ring

/-- Right-going acoustic eigenvector of `idealGasEulerJacobian γ U` with eigenvalue `u + c`. -/
theorem idealGasEulerJacobian_mulVec_pos {γ : ℝ} {U : Fin 3 → ℝ} (hγ : 0 < γ) (h0 : 0 < U 0)
    (hp : 0 < idealGasPressure γ U) :
    let u := U 1 / U 0; let c := idealGasSoundSpeed γ U
    let H := (U 2 + idealGasPressure γ U) / U 0
    idealGasEulerJacobian γ U *ᵥ ![1, u + c, H + u * c] = (u + c) • ![1, u + c, H + u * c] :=
  idealGasEulerJacobian_mulVec_acoustic_aux h0.ne' _ (idealGasEuler_soundSpeed hγ h0 hp).2

/-- Left-going acoustic eigenvector of `idealGasEulerJacobian γ U` with eigenvalue `u - c`. -/
theorem idealGasEulerJacobian_mulVec_neg {γ : ℝ} {U : Fin 3 → ℝ} (hγ : 0 < γ) (h0 : 0 < U 0)
    (hp : 0 < idealGasPressure γ U) :
    let u := U 1 / U 0; let c := idealGasSoundSpeed γ U
    let H := (U 2 + idealGasPressure γ U) / U 0
    idealGasEulerJacobian γ U *ᵥ ![1, u - c, H - u * c] = (u - c) • ![1, u - c, H - u * c] := by
  simpa [sub_eq_add_neg, mul_neg] using
    idealGasEulerJacobian_mulVec_acoustic_aux h0.ne' (-idealGasSoundSpeed γ U)
      (by rw [neg_sq]; exact (idealGasEuler_soundSpeed hγ h0 hp).2)

private lemma idealGasEuler_eigenvector_coords_eq_zero {γ : ℝ} {U : Fin 3 → ℝ}
    (hγ : 0 < γ) (h0 : 0 < U 0) (hp : 0 < idealGasPressure γ U) {a0 ap am : ℝ}
    (h : a0 • (![1, U 1 / U 0, (U 1 / U 0) ^ 2 / 2] : Fin 3 → ℝ) +
      ap • ![1, U 1 / U 0 + idealGasSoundSpeed γ U,
        (U 2 + idealGasPressure γ U) / U 0 + (U 1 / U 0) * idealGasSoundSpeed γ U] +
      am • ![1, U 1 / U 0 - idealGasSoundSpeed γ U,
        (U 2 + idealGasPressure γ U) / U 0 - (U 1 / U 0) * idealGasSoundSpeed γ U] = 0) :
    a0 = 0 ∧ ap = 0 ∧ am = 0 := by
  obtain ⟨hc, hcsq⟩ := idealGasEuler_soundSpeed hγ h0 hp
  set u := U 1 / U 0; set c := idealGasSoundSpeed γ U
  set H := (U 2 + idealGasPressure γ U) / U 0; set d := H - u ^ 2 / 2
  have hd_eq : (γ - 1) * d = c ^ 2 := by
    dsimp [d, H, u]; rw [hcsq, idealGasPressure_apply]; field_simp [h0.ne']; ring
  have hd_ne : d ≠ 0 := fun hd0 ↦ by
    rw [hd0, mul_zero] at hd_eq; exact (pow_pos hc 2).ne' hd_eq.symm
  have h0_eq : a0 + ap + am = 0 := by simpa using congr_fun h 0
  have h1_eq : a0 * u + ap * (u + c) + am * (u - c) = 0 := by
    simpa [mul_comm] using congr_fun h 1
  have h2_eq : a0 * (u ^ 2 / 2) + ap * (H + u * c) + am * (H - u * c) = 0 := by
    simpa [mul_comm] using congr_fun h 2
  have hdiff : c * (ap - am) = 0 := by linear_combination h1_eq - u * h0_eq
  have hsum : d * (ap + am) = 0 := by
    dsimp [d]; linear_combination h2_eq - u * h1_eq + (u ^ 2 / 2) * h0_eq
  have hap_sub : ap - am = 0 := (mul_eq_zero.mp hdiff).resolve_left hc.ne'
  have hap_add : ap + am = 0 := (mul_eq_zero.mp hsum).resolve_left hd_ne
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Linear independence of the three right eigenvectors of `idealGasEulerJacobian γ U` whenever
`0 < γ`, `0 < U 0`, and `0 < idealGasPressure γ U`. -/
theorem linearIndependent_idealGasEulerEigenvectors {γ : ℝ} {U : Fin 3 → ℝ}
    (hγ : 0 < γ) (h0 : 0 < U 0) (hp : 0 < idealGasPressure γ U) :
    let u := U 1 / U 0; let c := idealGasSoundSpeed γ U
    let H := (U 2 + idealGasPressure γ U) / U 0
    LinearIndependent ℝ ![ (![1, u, u ^ 2 / 2] : Fin 3 → ℝ),
      ![1, u + c, H + u * c], ![1, u - c, H - u * c] ] := by
  intro u c H; rw [Fintype.linearIndependent_iff]; intro α hα
  simp only [Fin.sum_univ_three, Fin.isValue, cons_val_zero, cons_val_one, cons_val] at hα
  obtain ⟨ha0, hap, ham⟩ := idealGasEuler_eigenvector_coords_eq_zero hγ h0 hp hα
  intro i; fin_cases i <;> simp [ha0, hap, ham]

/-- Every real eigenvalue `μ` of `idealGasEulerJacobian γ U` (`0 < γ`, `0 < U 0`,
`0 < idealGasPressure γ U`) equals `u`, `u + c`, or `u - c` (`u = U 1 / U 0`,
`c = idealGasSoundSpeed γ U`) and satisfies `|μ| ≤ idealGasEulerMaxSpeed γ U`. -/
theorem idealGasEulerJacobian_eigenvalue_mem {γ : ℝ} {U v : Fin 3 → ℝ} {μ : ℝ}
    (hγ : 0 < γ) (h0 : 0 < U 0) (hp : 0 < idealGasPressure γ U) (hv : v ≠ 0)
    (heig : idealGasEulerJacobian γ U *ᵥ v = μ • v) :
    (μ = U 1 / U 0 ∨ μ = U 1 / U 0 + idealGasSoundSpeed γ U ∨
        μ = U 1 / U 0 - idealGasSoundSpeed γ U) ∧
      |μ| ≤ idealGasEulerMaxSpeed γ U := by
  obtain ⟨hc, hcsq⟩ := idealGasEuler_soundSpeed hγ h0 hp
  set u := U 1 / U 0; set c := idealGasSoundSpeed γ U
  set H := (U 2 + idealGasPressure γ U) / U 0; set d := H - u ^ 2 / 2
  have hd_eq : (γ - 1) * d = c ^ 2 := by
    dsimp [d, H, u]; rw [hcsq, idealGasPressure_apply]; field_simp [h0.ne']; ring
  have hd_ne : d ≠ 0 := fun hd0 ↦ by
    rw [hd0, mul_zero] at hd_eq; exact (pow_pos hc 2).ne' hd_eq.symm
  set r0 : Fin 3 → ℝ := ![1, u, u ^ 2 / 2]
  set rp : Fin 3 → ℝ := ![1, u + c, H + u * c]
  set rm : Fin 3 → ℝ := ![1, u - c, H - u * c]
  set s_pm := (v 2 - u * v 1 + (u ^ 2 / 2) * v 0) / d
  set d_pm := (v 1 - u * v 0) / c
  set ap := (s_pm + d_pm) / 2; set am := (s_pm - d_pm) / 2; set a0 := v 0 - s_pm
  have hv_eq : v = a0 • r0 + ap • rp + am • rm := by
    ext i; fin_cases i <;>
      simp [r0, rp, rm, a0, ap, am, s_pm, d_pm] <;> field_simp [hc.ne', hd_ne] <;> ring
  have hJv : idealGasEulerJacobian γ U *ᵥ v =
      (a0 * u) • r0 + (ap * (u + c)) • rp + (am * (u - c)) • rm := by
    rw [hv_eq, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, idealGasEulerJacobian_mulVec_vel,
      idealGasEulerJacobian_mulVec_pos hγ h0 hp, idealGasEulerJacobian_mulVec_neg hγ h0 hp,
      smul_smul, smul_smul, smul_smul]
  have hzero : ((μ - u) * a0) • r0 + ((μ - (u + c)) * ap) • rp +
      ((μ - (u - c)) * am) • rm = 0 := by
    have hmu : μ • v = (μ * a0) • r0 + (μ * ap) • rp + (μ * am) • rm := by
      rw [hv_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    ext i; have hi := congr_fun (heig.symm.trans hJv) i; rw [hmu] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith
  obtain ⟨e0, ep, em⟩ := idealGasEuler_eigenvector_coords_eq_zero hγ h0 hp hzero
  have hdisj : μ = u ∨ μ = u + c ∨ μ = u - c := by
    by_contra hnot; push Not at hnot
    have ha0 : a0 = 0 := (mul_eq_zero.mp e0).resolve_left (sub_ne_zero.mpr hnot.1)
    have hap : ap = 0 := (mul_eq_zero.mp ep).resolve_left (sub_ne_zero.mpr hnot.2.1)
    have ham : am = 0 := (mul_eq_zero.mp em).resolve_left (sub_ne_zero.mpr hnot.2.2)
    exact hv (by simp [hv_eq, ha0, hap, ham])
  refine ⟨hdisj, ?_⟩
  rw [← (idealGasEuler_maxSpeed hγ h0 hp).1]
  rcases hdisj with rfl | rfl | rfl
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- Maximum characteristic wave speed `|u| + √(k γ ρ^(γ - 1))` of 1D isentropic Euler. -/
def isentropicEulerMaxSpeed (k γ : ℝ) (W : Fin 2 → ℝ) : ℝ :=
  |W 1 / W 0| + Real.sqrt (k * γ * W 0 ^ (γ - 1))
theorem isentropicEulerMaxSpeed_def (k γ : ℝ) :
    isentropicEulerMaxSpeed k γ = fun W ↦ |W 1 / W 0| + Real.sqrt (k * γ * W 0 ^ (γ - 1)) := by rfl
@[simp, grind =] theorem isentropicEulerMaxSpeed_apply (k γ : ℝ) (W : Fin 2 → ℝ) :
    isentropicEulerMaxSpeed k γ W = |W 1 / W 0| + Real.sqrt (k * γ * W 0 ^ (γ - 1)) := by rfl

/-- Exact maximum wave speed and positivity for isentropic Euler eigenvalues (`0 < k, γ, ρ`). -/
theorem isentropicEuler_maxSpeed {k γ : ℝ} {W : Fin 2 → ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (h0 : 0 < W 0) :
    max |W 1 / W 0 + Real.sqrt (k * γ * W 0 ^ (γ - 1))|
        |W 1 / W 0 - Real.sqrt (k * γ * W 0 ^ (γ - 1))| = isentropicEulerMaxSpeed k γ W ∧
      0 < isentropicEulerMaxSpeed k γ W := by
  have hc : 0 < Real.sqrt (k * γ * W 0 ^ (γ - 1)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos hk hγ) (Real.rpow_pos_of_pos h0 _))
  refine ⟨by simpa [isentropicEulerMaxSpeed_apply] using max_abs_add_sub_eq_abs_add _ hc.le,
    add_pos_of_nonneg_of_pos (abs_nonneg _) hc⟩

/-- Every real eigenvalue `μ` of `isentropicEulerJacobian k γ W` (`0 < k, γ, W 0`) equals
`W 1 / W 0 ± √(k γ W 0 ^ (γ - 1))` and satisfies `|μ| ≤ isentropicEulerMaxSpeed k γ W`. -/
theorem isentropicEulerJacobian_eigenvalue_mem {k γ : ℝ} {W v : Fin 2 → ℝ} {μ : ℝ}
    (hk : 0 < k) (hγ : 0 < γ) (h0 : 0 < W 0) (hv : v ≠ 0)
    (heig : isentropicEulerJacobian k γ W *ᵥ v = μ • v) :
    (μ = W 1 / W 0 + Real.sqrt (k * γ * W 0 ^ (γ - 1)) ∨
      μ = W 1 / W 0 - Real.sqrt (k * γ * W 0 ^ (γ - 1))) ∧
      |μ| ≤ isentropicEulerMaxSpeed k γ W := by
  have hc_arg : 0 ≤ k * γ * W 0 ^ (γ - 1) :=
    (mul_pos (mul_pos hk hγ) (Real.rpow_pos_of_pos h0 _)).le
  have heig' : Matrix.of ![![0, 1], ![k * γ * W 0 ^ (γ - 1) - (W 1 / W 0) ^ 2, 2 * (W 1 / W 0)]] *ᵥ
      v = μ • v := by
    convert heig using 2; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  have hdisj := hyperbolic2x2_eigenvalue_mem hc_arg hv heig'
  refine ⟨hdisj, ?_⟩; rw [← (isentropicEuler_maxSpeed hk hγ h0).1]
  rcases hdisj with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _]

end BenchmarkCFL

/-! ### 2. Section 5 Benchmark Initial-Data Specifications (Sec. 5.1–5.5) -/

section BenchmarkInitialData

/-- Smooth well-prepared Jin–Xin benchmark initial profile `(sin(2π x), a * sin(2π x))`. -/
def jinXinSmoothPreparedIC (a x : ℝ) : Fin 2 → ℝ :=
  ![Real.sin (2 * Real.pi * x), a * Real.sin (2 * Real.pi * x)]
theorem jinXinSmoothPreparedIC_def (a : ℝ) : jinXinSmoothPreparedIC a = fun x ↦
    ![Real.sin (2 * Real.pi * x), a * Real.sin (2 * Real.pi * x)] := by rfl
@[simp, grind =] theorem jinXinSmoothPreparedIC_apply (a x : ℝ) : jinXinSmoothPreparedIC a x =
    ![Real.sin (2 * Real.pi * x), a * Real.sin (2 * Real.pi * x)] := by rfl

/-- Smooth well-prepared Jin–Xin IC satisfies `jinXinSource a ε = 0` and `a = 0.7` satisfies the
subcharacteristic condition. -/
theorem jinXinSmoothPreparedIC_well_prepared (a ε x : ℝ) :
    jinXinSource a ε (jinXinSmoothPreparedIC a x) = 0 ∧
      (|(7 / 10 : ℝ)| < 1 ∧ jinXinEigenvalues 1 < (7 / 10 : ℝ) ∧
        (7 / 10 : ℝ) < jinXinEigenvalues 0) :=
  ⟨by ext i; fin_cases i <;> simp, by norm_num,
    (jinXin_subcharacteristic_iff (7 / 10)).mpr (by norm_num)⟩

/-- Smooth unprepared Jin–Xin benchmark initial profile `(sin(2π x), 0.1 * sin(2π x))`. -/
def jinXinSmoothUnpreparedIC (x : ℝ) : Fin 2 → ℝ :=
  ![Real.sin (2 * Real.pi * x), (1 / 10 : ℝ) * Real.sin (2 * Real.pi * x)]
theorem jinXinSmoothUnpreparedIC_def : jinXinSmoothUnpreparedIC = fun x ↦
    ![Real.sin (2 * Real.pi * x), (1 / 10 : ℝ) * Real.sin (2 * Real.pi * x)] := by rfl
@[simp, grind =] theorem jinXinSmoothUnpreparedIC_apply (x : ℝ) : jinXinSmoothUnpreparedIC x =
    ![Real.sin (2 * Real.pi * x), (1 / 10 : ℝ) * Real.sin (2 * Real.pi * x)] := by rfl

/-- At `a = 0.7`, `jinXinSmoothUnpreparedIC x` is off equilibrium whenever `sin(2π x) ≠ 0`. -/
theorem jinXinSmoothUnpreparedIC_off_eq {ε x : ℝ} (hε : 0 < ε)
    (hx : Real.sin (2 * Real.pi * x) ≠ 0) :
    jinXinSource (7 / 10) ε (jinXinSmoothUnpreparedIC x) ≠ 0 := by
  intro heq; have h1 := (jinXinSource_eq_zero_iff hε).mp heq
  simp only [jinXinSmoothUnpreparedIC_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  exact hx ((mul_eq_zero.mp (by linarith :
    (6 / 10 : ℝ) * Real.sin (2 * Real.pi * x) = 0)).resolve_left (by norm_num))

/-- Explicit off-equilibrium point `x = 1 / 4` for `jinXinSmoothUnpreparedIC`. -/
theorem jinXinSmoothUnpreparedIC_quarter_off_eq {ε : ℝ} (hε : 0 < ε) :
    jinXinSource (7 / 10) ε (jinXinSmoothUnpreparedIC (1 / 4)) ≠ 0 :=
  jinXinSmoothUnpreparedIC_off_eq hε (by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    exact one_ne_zero)

/-- Non-smooth Jin–Xin Riemann initial profile: `u = 2` on `(0.25, 0.5)` else `1`, `v = a * u`. -/
def jinXinRiemannIC (a x : ℝ) : Fin 2 → ℝ :=
  let u := if (1 / 4 : ℝ) < x ∧ x < (1 / 2 : ℝ) then (2 : ℝ) else 1; ![u, a * u]
theorem jinXinRiemannIC_def (a : ℝ) : jinXinRiemannIC a = fun x ↦
    (let u := if (1 / 4 : ℝ) < x ∧ x < (1 / 2 : ℝ) then (2 : ℝ) else 1; ![u, a * u]) := by rfl
@[simp, grind =] theorem jinXinRiemannIC_apply (a x : ℝ) : jinXinRiemannIC a x =
    (let u := if (1 / 4 : ℝ) < x ∧ x < (1 / 2 : ℝ) then (2 : ℝ) else 1; ![u, a * u]) := by rfl

/-- The Jin–Xin Riemann IC satisfies `jinXinSource a ε = 0` everywhere. -/
theorem jinXinSource_jinXinRiemannIC (a ε x : ℝ) :
    jinXinSource a ε (jinXinRiemannIC a x) = 0 := by ext i; fin_cases i <;> simp

/-- Smooth well-prepared shallow water initial profile: `h = 1 + 0.2 sin(8π x)`, `hu = h^2 / 2`. -/
def shallowWaterSmoothIC (x : ℝ) : Fin 2 → ℝ :=
  let h := 1 + (1 / 5 : ℝ) * Real.sin (8 * Real.pi * x); ![h, (1 / 2 : ℝ) * h ^ 2]
theorem shallowWaterSmoothIC_def : shallowWaterSmoothIC = fun x ↦
    (let h := 1 + (1 / 5 : ℝ) * Real.sin (8 * Real.pi * x); ![h, (1 / 2 : ℝ) * h ^ 2]) := by rfl
@[simp, grind =] theorem shallowWaterSmoothIC_apply (x : ℝ) : shallowWaterSmoothIC x =
    (let h := 1 + (1 / 5 : ℝ) * Real.sin (8 * Real.pi * x); ![h, (1 / 2 : ℝ) * h ^ 2]) := by rfl

/-- Water height bounds `0.8 ≤ h x ≤ 1.2` and zero source for `shallowWaterSmoothIC`. -/
theorem shallowWaterSmoothIC_well_prepared (ε x : ℝ) :
    (4 / 5 : ℝ) ≤ shallowWaterSmoothIC x 0 ∧ shallowWaterSmoothIC x 0 ≤ 6 / 5 ∧
      shallowWaterSource ε (shallowWaterSmoothIC x) = 0 := by
  have hs := Real.neg_one_le_sin (8 * Real.pi * x); have hs' := Real.sin_le_one (8 * Real.pi * x)
  refine ⟨by simp; linarith, by simp; linarith, by ext i; fin_cases i <;> simp⟩

/-- Non-smooth unprepared shallow water Riemann initial profile: `h = 1` on `(0, 0.2)` else `0.2`,
`hu = -(1 / 2) * h ^ 2`. -/
def shallowWaterRiemannIC (x : ℝ) : Fin 2 → ℝ :=
  let h := if (0 : ℝ) < x ∧ x < (1 / 5 : ℝ) then (1 : ℝ) else 1 / 5; ![h, -(1 / 2 : ℝ) * h ^ 2]
theorem shallowWaterRiemannIC_def : shallowWaterRiemannIC = fun x ↦
    (let h := if (0 : ℝ) < x ∧ x < (1 / 5 : ℝ) then (1 : ℝ) else 1 / 5
    ![h, -(1 / 2 : ℝ) * h ^ 2]) := by rfl
@[simp, grind =] theorem shallowWaterRiemannIC_apply (x : ℝ) : shallowWaterRiemannIC x =
    (let h := if (0 : ℝ) < x ∧ x < (1 / 5 : ℝ) then (1 : ℝ) else 1 / 5
    ![h, -(1 / 2 : ℝ) * h ^ 2]) := by rfl

/-- Positivity `0.2 ≤ h x` and everywhere non-equilibrium for `shallowWaterRiemannIC`. -/
theorem shallowWaterRiemannIC_unprepared {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (1 / 5 : ℝ) ≤ shallowWaterRiemannIC x 0 ∧
      shallowWaterSource ε (shallowWaterRiemannIC x) ≠ 0 := by
  refine ⟨by rw [shallowWaterRiemannIC_apply]; split_ifs <;> norm_num, fun heq ↦ ?_⟩
  have h1 := (shallowWaterSource_eq_zero_iff hε).mp heq
  rw [shallowWaterRiemannIC_apply] at h1; dsimp at h1
  have hsq : 0 < (if (0 : ℝ) < x ∧ x < (1 / 5 : ℝ) then (1 : ℝ) else 1 / 5) ^ 2 := by
    split_ifs <;> norm_num
  linarith

/-- Smooth well-prepared Broadwell initial profile: `ρ = 1 + 0.3 sin(2π x)`,
`u = 0.5 + 0.1 sin(2π x)`. -/
def broadwellSmoothIC (x : ℝ) : Fin 3 → ℝ :=
  let ρ := 1 + (3 / 10 : ℝ) * Real.sin (2 * Real.pi * x)
  let u := (1 / 2 : ℝ) + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * x)
  ![ρ, ρ * u, (1 / 2 : ℝ) * ρ * (1 + u ^ 2)]
theorem broadwellSmoothIC_def : broadwellSmoothIC = fun x ↦
    (let ρ := 1 + (3 / 10 : ℝ) * Real.sin (2 * Real.pi * x)
    let u := (1 / 2 : ℝ) + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * x)
    ![ρ, ρ * u, (1 / 2 : ℝ) * ρ * (1 + u ^ 2)]) := by rfl
@[simp, grind =] theorem broadwellSmoothIC_apply (x : ℝ) : broadwellSmoothIC x =
    (let ρ := 1 + (3 / 10 : ℝ) * Real.sin (2 * Real.pi * x)
    let u := (1 / 2 : ℝ) + (1 / 10 : ℝ) * Real.sin (2 * Real.pi * x)
    ![ρ, ρ * u, (1 / 2 : ℝ) * ρ * (1 + u ^ 2)]) := by rfl

/-- Density bounds `0.7 ≤ ρ x ≤ 1.3` and local equilibrium for `broadwellSmoothIC`. -/
theorem broadwellSmoothIC_well_prepared (ε x : ℝ) :
    (7 / 10 : ℝ) ≤ broadwellSmoothIC x 0 ∧ broadwellSmoothIC x 0 ≤ 13 / 10 ∧
      broadwellSource ε (broadwellSmoothIC x) = 0 := by
  have hs := Real.neg_one_le_sin (2 * Real.pi * x); have hs' := Real.sin_le_one (2 * Real.pi * x)
  refine ⟨by simp; linarith, by simp; linarith, ?_⟩
  ext i; match i with
  | 0 => simp | 1 => simp
  | 2 =>
    rw [broadwellSource_two, Pi.zero_apply, broadwellSmoothIC_apply]; dsimp
    set s := Real.sin (2 * Real.pi * x)
    rw [show ((1 + 3 / 10 * s) ^ 2 + ((1 + 3 / 10 * s) * (1 / 2 + 1 / 10 * s)) ^ 2 -
        2 * (1 + 3 / 10 * s) * (1 / 2 * (1 + 3 / 10 * s) * (1 + (1 / 2 + 1 / 10 * s) ^ 2))) / 2 =
        0 from by ring, mul_zero]

/-- Non-smooth Broadwell Riemann initial profile: `(2, 1, 1)` (`x ≤ 0.2`) and `(1, 0.13962, 1)`
(`x > 0.2`). -/
def broadwellRiemannIC (x : ℝ) : Fin 3 → ℝ :=
  if x ≤ (1 / 5 : ℝ) then ![2, 1, 1] else ![1, (13962 / 100000 : ℝ), 1]
theorem broadwellRiemannIC_def : broadwellRiemannIC = fun x ↦
    if x ≤ (1 / 5 : ℝ) then ![2, 1, 1] else ![1, (13962 / 100000 : ℝ), 1] := by rfl
@[simp, grind =] theorem broadwellRiemannIC_apply (x : ℝ) : broadwellRiemannIC x =
    if x ≤ (1 / 5 : ℝ) then ![2, 1, 1] else ![1, (13962 / 100000 : ℝ), 1] := by rfl

/-- Positivity `1 ≤ ρ x` and everywhere off-equilibrium for `broadwellRiemannIC`. -/
theorem broadwellRiemannIC_pos_and_off_eq {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    1 ≤ broadwellRiemannIC x 0 ∧ broadwellSource ε (broadwellRiemannIC x) ≠ 0 := by
  rw [broadwellRiemannIC_apply]; split_ifs <;>
    exact ⟨by norm_num, fun heq ↦ by
      have h2 := (broadwellSource_eq_zero_iff hε (by norm_num)).mp heq; norm_num at h2⟩

/-- Riemann initial profile for Euler equations with heat transfer in `![ρ, ρ u, ρ E]`
corresponding to primitive `(ρ, u, E) = (1, 0, 1)` on `x ≤ 1 / 2` and `(1 / 8, 0, 1)` on
`x > 1 / 2`. -/
def eulerHeatRiemannIC (x : ℝ) : Fin 3 → ℝ :=
  if x ≤ (1 / 2 : ℝ) then ![1, 0, 1] else ![1 / 8, 0, 1 / 8]
theorem eulerHeatRiemannIC_def : eulerHeatRiemannIC = fun x ↦
    if x ≤ (1 / 2 : ℝ) then ![1, 0, 1] else ![1 / 8, 0, 1 / 8] := by rfl
@[simp, grind =] theorem eulerHeatRiemannIC_apply (x : ℝ) : eulerHeatRiemannIC x =
    if x ≤ (1 / 2 : ℝ) then ![1, 0, 1] else ![1 / 8, 0, 1 / 8] := by rfl

/-- Positivity `1 / 8 ≤ ρ` and exact ideal-gas pressures `0.4` / `0.05` at `γ = 1.4`. -/
theorem eulerHeatRiemannIC_pos_and_pressure (x : ℝ) :
    (1 / 8 : ℝ) ≤ eulerHeatRiemannIC x 0 ∧
      idealGasPressure (7 / 5) (eulerHeatRiemannIC x) =
        (if x ≤ (1 / 2 : ℝ) then (2 / 5 : ℝ) else 1 / 20) ∧
      (1 / 20 : ℝ) ≤ idealGasPressure (7 / 5) (eulerHeatRiemannIC x) := by
  rw [eulerHeatRiemannIC_apply]; split_ifs <;> norm_num [idealGasPressure_apply]

/-- Riemann initial profile for full Euler with stiff friction (`γ = 1.4`, `u = 0`). -/
def eulerFrictionRiemannIC (x : ℝ) : Fin 3 → ℝ :=
  if x ≤ (1 / 4 : ℝ) then ![33 / 20, 0, (5039849068 / 1000000000 : ℝ) / ((7 / 5 : ℝ) - 1)]
  else ![1 / 100, 0, (3962233 / 1000000000 : ℝ) / ((7 / 5 : ℝ) - 1)]
theorem eulerFrictionRiemannIC_def : eulerFrictionRiemannIC = fun x ↦
    if x ≤ (1 / 4 : ℝ) then ![33 / 20, 0, (5039849068 / 1000000000 : ℝ) / ((7 / 5 : ℝ) - 1)]
    else ![1 / 100, 0, (3962233 / 1000000000 : ℝ) / ((7 / 5 : ℝ) - 1)] := by rfl
@[simp, grind =] theorem eulerFrictionRiemannIC_apply (x : ℝ) : eulerFrictionRiemannIC x =
    if x ≤ (1 / 4 : ℝ) then ![33 / 20, 0, (5039849068 / 1000000000 : ℝ) / ((7 / 5 : ℝ) - 1)]
    else ![1 / 100, 0, (3962233 / 1000000000 : ℝ) / ((7 / 5 : ℝ) - 1)] := by rfl

/-- Strict positivity, exact pressures, and zero friction source for `eulerFrictionRiemannIC`. -/
theorem eulerFrictionRiemannIC_pos_pressure_zero_source (α x : ℝ) :
    (1 / 100 : ℝ) ≤ eulerFrictionRiemannIC x 0 ∧
      idealGasPressure (7 / 5) (eulerFrictionRiemannIC x) =
        (if x ≤ (1 / 4 : ℝ) then (5039849068 / 1000000000 : ℝ) else 3962233 / 1000000000) ∧
      0 < idealGasPressure (7 / 5) (eulerFrictionRiemannIC x) ∧
      eulerFrictionSource α (eulerFrictionRiemannIC x) = 0 := by
  rw [eulerFrictionRiemannIC_apply]; split_ifs <;>
    exact ⟨by norm_num, by norm_num [idealGasPressure_apply], by norm_num [idealGasPressure_apply],
      by ext i; fin_cases i <;> simp⟩

/-- Riemann initial profile for isentropic Euler with stiff friction (`k = 1`, `γ = 1.4`, `u = 0`).
-/
def isentropicFrictionRiemannIC (x : ℝ) : Fin 2 → ℝ :=
  if x ≤ (1 / 4 : ℝ) then ![33 / 20, 0] else ![1 / 100, 0]
theorem isentropicFrictionRiemannIC_def : isentropicFrictionRiemannIC = fun x ↦
    if x ≤ (1 / 4 : ℝ) then ![33 / 20, 0] else ![1 / 100, 0] := by rfl
@[simp, grind =] theorem isentropicFrictionRiemannIC_apply (x : ℝ) :
    isentropicFrictionRiemannIC x =
      if x ≤ (1 / 4 : ℝ) then ![33 / 20, 0] else ![1 / 100, 0] := by rfl

/-- Strict density positivity, positive isentropic pressure `ρ^(7 / 5)`, and zero friction
source for `isentropicFrictionRiemannIC`. -/
theorem isentropicFrictionRiemannIC_pos_pressure_zero_source (α x : ℝ) :
    (1 / 100 : ℝ) ≤ isentropicFrictionRiemannIC x 0 ∧
      0 < (1 : ℝ) * isentropicFrictionRiemannIC x 0 ^ (7 / 5 : ℝ) ∧
      isentropicEulerFrictionSource α (isentropicFrictionRiemannIC x) = 0 := by
  rw [isentropicFrictionRiemannIC_apply]; split_ifs <;>
    exact ⟨by norm_num, mul_pos one_pos (Real.rpow_pos_of_pos (by norm_num) _),
      by ext i; fin_cases i <;> simp⟩

end BenchmarkInitialData

end
end Papers.arxiv_2510_08134
