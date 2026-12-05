module

/- Source paper attribution (adapted work):
Patrick Maheux and Vittoria Pierfelice,
"Revisiting the Blow-up Criterion and the Maximal Existence Time for Solutions of the
Parabolic-Elliptic Keller-Segel System in 2D-Euclidean Space", arXiv:2506.19582 (v1),
https://arxiv.org/abs/2506.19582 (DOI: https://doi.org/10.1016/j.na.2025.114035).
Copyright (c) 2025–2026 Patrick Maheux and Vittoria Pierfelice.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors is implied. -/

public import Papers.arxiv_2506_19582.PKSVirial
public import Papers.arxiv_2506_19582.ExitTimeODI
public import Papers.arxiv_2506_19582.GEstimates

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Main Blow-up Theorem, Maximal Existence Time Bounds, and Remarks for 2D PKS

Formalization of Theorem 2.1 (`\label{bupp}`), maximal existence time upper bounds, Section 1.2
classical comparison thresholds and blow-up times (`muStarCC`, `muDoubleStarKS`, `tStarCC`,
`tStarKS`, `tStarM`, `tStarV`), ball-indicator moment and variance identities, and Remarks 2.2–2.7
and 2.11 of Patrick Maheux and Vittoria Pierfelice, *Revisiting the Blow-up Criterion and the
Maximal Existence Time for Solutions of the Parabolic-Elliptic Keller-Segel System in 2D-Euclidean
Space* (`arXiv:2506.19582v1`), proved under standard Lean axioms.

## Main declarations

* `pksRhs`, `pksTheta`, `pksThetaInv`, `tStarAlpha`: ODE right-hand side
  `f(λ) = 4 - (M / (2π)) g₁(√(2 α λ))` and exit-time integral maps `Θ`, `Θ⁻¹`, `T*_α(n₀)`.
* `pks_blowup_theorem`, `pksMaximalTime_le_tStarAlpha`, `pksMaximalTime_le_ratio`: Theorem 2.1
  establishing finite-time blow-up `T* ≤ T*_α(n₀) ≤ 2π V₂(n₀) / (M g₁(√(2α V₂(n₀))) - 8π)` and
  pointwise upper bounds on `V(t)` and `V'(t)`.
* `muStarCC`, `muDoubleStarKS`, `tStarCC`, `tStarKS`, `tStarM`, `tStarV`: Section 1.2 classical
  second-moment blow-up thresholds and maximal time upper bounds.
* `integrable_indicator_ball`, `integral_indicator_ball`, `integrable_norm_sq_indicator_ball`,
  `integral_norm_sq_indicator_ball`, `totalMass_smul_indicator_ball`,
  `barycenter_smul_indicator_ball`, `variance2D_smul_indicator_ball`: moment and variance API for
  uniform ball densities in `ℝ²`.
* `remark_deriv_variance2D_le_four`, `variance2D_lt_gammaStar_iff`,
  `remark_secondMoment_le_gammaStar_counterexample`, `remark_tStarV_le_tStarM`,
  `tStarKS_eq_four_mul_tStarM`, `tendsto_tStarCC_zero_right`, `tendsto_tStarAlpha_zero_right`,
  `remark_alpha_zero_virial`, `remark_secondMoment_ge_barycenter`, `tStarAlpha_le_ratio`,
  `remark_alpha_interval_blowup`: formalization of Remarks 2.2–2.7 and 2.11.

## Source correspondence

* `arXiv:2506.19582v1` (`Vitt-Pat-art2-KS-Nonlinear-Arxiv.tex`):
  - Section 1.2 (`\label{known}`): `\eqref{lamc}`, `\eqref{tcc}`, `\eqref{muss}`, `\eqref{tks}`.
  - Section 2.2 (`\label{result}`): Theorem 2.1 (`\label{bupp}`, `\eqref{eqgamma}`,
    `\eqref{Tboundzero}`, `\eqref{Tbound}`, `\eqref{vtheta}`, `\eqref{vprime}`,
    `\eqref{weakboundks}`).
  - Remarks 2.2–2.7 and 2.11 (`\eqref{izerocond}`, `\eqref{varmom}`, `\eqref{bupbdp}`,
    `\eqref{bupbdp2}`, `\eqref{lower}`, `\eqref{interv}`).

## Formalization notes

* Remark 2.3 (`\eqref{izerocond}`) prints a non-strict inequality `I(0) ≤ M γ*(α, M) + M ‖B₀‖²`
  rather than the strict inequality `I(0) < M γ*(α, M) + M ‖B₀‖²` equivalent to
  `V₂(n₀) < γ*(α, M)`. We prove the exact `<` equivalence in `variance2D_lt_gammaStar_iff` and
  exhibit a uniform `ℝ²` ball counterexample at equality in
  `remark_secondMoment_le_gammaStar_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19582

open Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped Topology

/-! ### Main ODE right-hand side and exit-time maps -/

/-- Right-hand side of the scalar variance differential inequality:
`pksRhs α M lam = 4 - (M / (2π)) g₁(√(2 α lam))`. -/
def pksRhs (α M lam : ℝ) : ℝ :=
  4 - (M / (2 * π)) * gProfile 1 (√(2 * α * lam))

/-- Unfolds `pksRhs` to `4 - (M / (2π)) g₁(√(2 α lam))`. -/
theorem pksRhs_def (α M lam : ℝ) :
    pksRhs α M lam = 4 - (M / (2 * π)) * gProfile 1 (√(2 * α * lam)) := by rfl

/-- At `lam = 0`, `pksRhs α M 0 = 4 - M / (2π)`. -/
@[simp]
theorem pksRhs_zero (α M : ℝ) : pksRhs α M 0 = 4 - M / (2 * π) := by
  simp [pksRhs_def]

/-- Continuity of `lam ↦ pksRhs α M lam` on `[0, ∞)`. -/
theorem continuousOn_pksRhs (α M : ℝ) : ContinuousOn (pksRhs α M) (Ici 0) := by
  have hcont : Continuous (pksRhs α M) :=
    continuous_const.sub (continuous_const.mul
      ((continuous_gProfile zero_le_one).comp
        (continuous_sqrt.comp (continuous_const.mul continuous_id))))
  exact hcont.continuousOn

/-- For `α > 0` and `M > 0`, `lam ↦ pksRhs α M lam` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_pksRhs {α M : ℝ} (hα : 0 < α) (hM : 0 < M) :
    StrictMonoOn (pksRhs α M) (Ici 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  have harg1 : 0 ≤ 2 * α * lam₁ := mul_nonneg (by positivity) hlam₁
  have harg_lt : 2 * α * lam₁ < 2 * α * lam₂ := mul_lt_mul_of_pos_left hlt (by positivity)
  have hsqrt_lt : √(2 * α * lam₁) < √(2 * α * lam₂) := sqrt_lt_sqrt harg1 harg_lt
  have hg_lt : gProfile 1 (√(2 * α * lam₂)) < gProfile 1 (√(2 * α * lam₁)) :=
    strictAntiOn_gProfile one_pos (sqrt_nonneg _) (sqrt_nonneg _) hsqrt_lt
  have hcoef : 0 < M / (2 * π) := div_pos hM (by positivity)
  rw [pksRhs_def, pksRhs_def]
  linarith [mul_lt_mul_of_pos_left hg_lt hcoef]

/-- For `α > 0` and `M > 8π`, the critical variance threshold `γ*(α, M)` is strictly positive. -/
theorem gammaStar_pos {α M : ℝ} (hα : 0 < α) (hM : 8 * π < M) : 0 < gammaStar α M := by
  have hM0 : 0 < M := lt_trans (by positivity) hM
  have hρ : 8 * π / M ∈ Ioo 0 1 := ⟨div_pos (by positivity) hM0, (div_lt_one hM0).mpr hM⟩
  have hginv : 0 < gProfileInv 1 (8 * π / M) := gProfileInv_pos one_pos hρ
  rw [gammaStar_def]
  positivity

/-- The threshold `γ*(α, M)` is the zero of `lam ↦ pksRhs α M lam` for `α > 0` and `M > 8π`. -/
theorem pksRhs_gammaStar {α M : ℝ} (hα : 0 < α) (hM : 8 * π < M) :
    pksRhs α M (gammaStar α M) = 0 := by
  have hM0 : 0 < M := lt_trans (by positivity) hM
  have hρ : 8 * π / M ∈ Ioc 0 1 := ⟨div_pos (by positivity) hM0, (div_le_one hM0).mpr hM.le⟩
  have hnn : 0 ≤ gProfileInv 1 (8 * π / M) := gProfileInv_nonneg one_pos hρ
  have harg : 2 * α * gammaStar α M = (gProfileInv 1 (8 * π / M)) ^ 2 := by
    rw [gammaStar_def]
    field_simp [hα.ne']
  rw [pksRhs_def, harg, sqrt_sq hnn, gProfile_gProfileInv one_pos hρ]
  field_simp [hM0.ne', pi_pos.ne']
  ring

private lemma pksRhs_neg_of_lt_gammaStar {α M lam : ℝ} (hα : 0 < α) (hM : 8 * π < M)
    (hlam : lam < gammaStar α M) : pksRhs α M lam < 0 := by
  have hM0 : 0 < M := lt_trans (by positivity) hM
  rcases le_or_gt lam 0 with hle | hpos
  · have harg : 2 * α * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    rw [pksRhs_def, sqrt_eq_zero_of_nonpos harg, gProfile_zero_arg, mul_one]
    have hdiv : 4 < M / (2 * π) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  · have hlt := strictMonoOn_pksRhs hα hM0 hpos.le (gammaStar_pos hα hM).le hlam
    rwa [pksRhs_gammaStar hα hM] at hlt

private lemma variance2D_pos_of_mass_gt {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_nn : ∀ x, 0 ≤ n₀ x) (hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x))
    (hM : 8 * π < totalMass n₀) : 0 < variance2D n₀ := by
  have hM0 : 0 < totalMass n₀ := lt_trans (by positivity) hM
  have hn₀_int : Integrable n₀ := by
    by_contra hnot
    have hz : totalMass n₀ = 0 := by rw [totalMass_def, integral_undef hnot]
    linarith [pi_pos]
  exact variance2D_pos hn₀_nn hn₀_int hn₀_mom hM0

/-- Exit-time map `Θ(x) = thetaMap (pksRhs α (totalMass n₀)) (variance2D n₀) x`. -/
def pksTheta (α : ℝ) (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℝ) : ℝ :=
  thetaMap (pksRhs α (totalMass n₀)) (variance2D n₀) x

/-- Unfolds `pksTheta` to `thetaMap (pksRhs α (totalMass n₀)) (variance2D n₀)`. -/
theorem pksTheta_def (α : ℝ) (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℝ) :
    pksTheta α n₀ x = thetaMap (pksRhs α (totalMass n₀)) (variance2D n₀) x := by rfl

/-- Inverse exit-time profile `Θ⁻¹(t) = thetaInv (pksRhs α (totalMass n₀)) (variance2D n₀) t`. -/
def pksThetaInv (α : ℝ) (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) : ℝ :=
  thetaInv (pksRhs α (totalMass n₀)) (variance2D n₀) t

/-- Unfolds `pksThetaInv` to `thetaInv (pksRhs α (totalMass n₀)) (variance2D n₀)`. -/
theorem pksThetaInv_def (α : ℝ) (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (t : ℝ) :
    pksThetaInv α n₀ t = thetaInv (pksRhs α (totalMass n₀)) (variance2D n₀) t := by rfl

/-- Explicit blow-up time bound `T*_α(n₀) = pksTheta α n₀ 0`. -/
def tStarAlpha (α : ℝ) (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  pksTheta α n₀ 0

/-- Unfolds `tStarAlpha` to `pksTheta α n₀ 0`. -/
theorem tStarAlpha_def (α : ℝ) (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    tStarAlpha α n₀ = pksTheta α n₀ 0 := by rfl

private lemma inv_neg_pksRhs_eq (α M s : ℝ) :
    (-pksRhs α M s)⁻¹ = 2 * π * (M * gProfile 1 (√(2 * α * s)) - 8 * π)⁻¹ := by
  have hneg : -pksRhs α M s = (M * gProfile 1 (√(2 * α * s)) - 8 * π) / (2 * π) := by
    rw [pksRhs_def]
    field_simp [pi_pos.ne']
    ring
  rw [hneg, inv_div, div_eq_mul_inv]

/-- Integral representation of `pksTheta`:
`pksTheta α n₀ x = 2π ∫ s in x..V₂(n₀), (M g₁(√(2 α s)) - 8π)⁻¹`. -/
theorem pksTheta_eq_integral (α : ℝ) (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℝ) :
    pksTheta α n₀ x =
      2 * π * ∫ s in x..variance2D n₀,
        (totalMass n₀ * gProfile 1 (√(2 * α * s)) - 8 * π)⁻¹ := by
  rw [pksTheta_def, thetaMap_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  exact inv_neg_pksRhs_eq α (totalMass n₀) s

/-- Integral representation of `tStarAlpha`:
`tStarAlpha α n₀ = 2π ∫ s in 0..V₂(n₀), (M g₁(√(2 α s)) - 8π)⁻¹`. -/
theorem tStarAlpha_eq_integral (α : ℝ) (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    tStarAlpha α n₀ =
      2 * π * ∫ s in (0 : ℝ)..variance2D n₀,
        (totalMass n₀ * gProfile 1 (√(2 * α * s)) - 8 * π)⁻¹ :=
  pksTheta_eq_integral α n₀ 0

/-- Elementary quotient identity `V₀ / (-pksRhs α M V₀) = 2π V₀ / (M g₁(√(2α V₀)) - 8π)`. -/
theorem div_neg_pksRhs_eq (α M V₀ : ℝ) :
    V₀ / (-pksRhs α M V₀) =
      2 * π * V₀ / (M * gProfile 1 (√(2 * α * V₀)) - 8 * π) := by
  rw [div_eq_mul_inv, inv_neg_pksRhs_eq, div_eq_mul_inv]
  ring

/-- Nonnegativity of `tStarAlpha` when `0 ≤ variance2D n₀ < gammaStar α (totalMass n₀)`. -/
theorem tStarAlpha_nonneg {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : 0 < α) (hM : 8 * π < totalMass n₀) (hV_nn : 0 ≤ variance2D n₀)
    (hV : variance2D n₀ < gammaStar α (totalMass n₀)) :
    0 ≤ tStarAlpha α n₀ := by
  rcases eq_or_lt_of_le hV_nn with hzero | hVpos
  · rw [tStarAlpha_def, pksTheta_def, ← hzero, thetaMap_self]
  · have hM0 : 0 < totalMass n₀ := lt_trans (by positivity) hM
    have hneg : pksRhs α (totalMass n₀) (variance2D n₀) < 0 :=
      pksRhs_neg_of_lt_gammaStar hα hM hV
    exact (thetaMap_zero_pos ((continuousOn_pksRhs α (totalMass n₀)).mono Ioi_subset_Ici_self)
      ((strictMonoOn_pksRhs hα hM0).mono Ioi_subset_Ici_self) hVpos hneg).le

/-- Strict positivity of `tStarAlpha` when `0 < variance2D n₀ < gammaStar α (totalMass n₀)`. -/
theorem tStarAlpha_pos {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : 0 < α) (hM : 8 * π < totalMass n₀) (hV0 : 0 < variance2D n₀)
    (hV : variance2D n₀ < gammaStar α (totalMass n₀)) :
    0 < tStarAlpha α n₀ := by
  have hM0 : 0 < totalMass n₀ := lt_trans (by positivity) hM
  have hneg : pksRhs α (totalMass n₀) (variance2D n₀) < 0 :=
    pksRhs_neg_of_lt_gammaStar hα hM hV
  exact thetaMap_zero_pos ((continuousOn_pksRhs α (totalMass n₀)).mono Ioi_subset_Ici_self)
    ((strictMonoOn_pksRhs hα hM0).mono Ioi_subset_Ici_self) hV0 hneg

/-! ### Theorem 2.1 (`\label{bupp}`) and maximal existence time bounds -/

/-- **Theorem 2.1 (`\label{bupp}`)**: Finite-time blow-up, maximal existence time upper bounds,
and pointwise variance and variance-derivative bounds for classical solutions of the 2D PKS system
with `α > 0`, `T > 0`, nonnegative initial data `n₀` of finite second moment, supercritical mass
`M > 8π`, and subthreshold initial variance `V₂(n₀) < γ*(α, M)`. -/
theorem pks_blowup_theorem {α : ℝ} (hα : 0 < α)
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ENNReal}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n) (hT : 0 < T)
    (hn₀_nn : ∀ x, 0 ≤ n₀ x) (hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x))
    (hM : 8 * π < totalMass n₀) (hV : variance2D n₀ < gammaStar α (totalMass n₀)) :
    (T < ⊤ ∧ T ≤ ENNReal.ofReal (tStarAlpha α n₀)) ∧
    T ≤ ENNReal.ofReal (2 * π * variance2D n₀ /
      (totalMass n₀ * gProfile 1 (√(2 * α * variance2D n₀)) - 8 * π)) ∧
    (∀ t, 0 < t → ENNReal.ofReal t < T →
      variance2D (n t) ≤ pksThetaInv α n₀ t ∧
      deriv (fun s ↦ variance2D (n s)) t ≤ pksRhs α (totalMass n₀) (pksThetaInv α n₀ t)) ∧
    ((∀ t, 0 ≤ t → ENNReal.ofReal t < T →
      variance2D (n t) ≤ variance2D n₀ + t * pksRhs α (totalMass n₀) (variance2D n₀)) ∧
     (∀ t, 0 < t → ENNReal.ofReal t < T →
      0 < variance2D n₀ + t * pksRhs α (totalMass n₀) (variance2D n₀) ∧
      deriv (fun s ↦ variance2D (n s)) t ≤
        pksRhs α (totalMass n₀) (variance2D n₀ + t * pksRhs α (totalMass n₀) (variance2D n₀))) ∧
     pksRhs α (totalMass n₀) (variance2D n₀) < 0) := by
  have hdef := isPKSSolution_def.mp h
  have hM0 : 0 < totalMass n₀ := lt_trans (by positivity) hM
  have h0T : ENNReal.ofReal 0 < T := by simpa only [ENNReal.ofReal_zero] using hT
  have hn0_eq : n 0 = n₀ := funext hdef.1
  have hn₀_int : Integrable n₀ := by
    simpa only [hn0_eq] using h.integrable le_rfl h0T
  have hV0_pos : 0 < variance2D n₀ := variance2D_pos hn₀_nn hn₀_int hn₀_mom hM0
  have hV0_eq : variance2D (n 0) = variance2D n₀ := by rw [hn0_eq]
  have hV_cont : ContinuousOn (fun s ↦ variance2D (n s)) {t | 0 ≤ t ∧ ENNReal.ofReal t < T} :=
    h.continuousOn_variance2D hα
  let U : Set ℝ := {t | 0 < t ∧ ENNReal.ofReal t < T}
  have hU_open : IsOpen U :=
    isOpen_Ioi.inter (isOpen_Iio.preimage ENNReal.continuous_ofReal)
  have hV_c1 : ContDiffOn ℝ 1 (fun s ↦ variance2D (n s)) U := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hU_open]
    refine ⟨fun t ht ↦
      (h.hasDerivAt_variance2D hα hM0 ht.1 ht.2).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [contDiffOn_zero]
    refine ((continuousOn_const (c := (totalMass n₀)⁻¹)).mul
      (h.continuousOn_deriv_secondMoment hα)).congr fun t ht ↦ ?_
    exact (h.hasDerivAt_variance2D hα hM0 ht.1 ht.2).deriv
  have hV_nn : ∀ t, 0 ≤ t → ENNReal.ofReal t < T → 0 ≤ variance2D (n t) := fun t ht0 htT ↦ by
    rcases eq_or_lt_of_le ht0 with rfl | _
    · rw [hn0_eq]; exact hV0_pos.le
    · exact variance2D_nonneg (hdef.2.1 t ht0 htT)
  have hV_ineq : ∀ t, 0 < t → ENNReal.ofReal t < T →
      deriv (fun s ↦ variance2D (n s)) t ≤ pksRhs α (totalMass n₀) (variance2D (n t)) :=
    fun t ht0 htT ↦ h.deriv_variance2D_le hα hM0 ht0 htT
  obtain ⟨_, hT_lt_top, hT_le_th, hpt, hpos_part, hT_le_div, hlin_V, hlin_dV⟩ :=
    proposition_diffineq_of_continuousOn_Ici
      (continuousOn_pksRhs α (totalMass n₀)) (strictMonoOn_pksRhs hα hM0)
      (gammaStar_pos hα hM) (pksRhs_gammaStar hα hM)
      hV_cont hV_c1 hV_nn (by rwa [hV0_eq]) hV_ineq
  have hneg0 : pksRhs α (totalMass n₀) (variance2D n₀) < 0 := by
    rw [← hV0_eq]
    exact (hpos_part (by rwa [hV0_eq])).1
  rw [hV0_eq] at hT_le_th hpt hT_le_div hlin_V hlin_dV
  rw [div_neg_pksRhs_eq] at hT_le_div
  refine ⟨⟨hT_lt_top, hT_le_th⟩, hT_le_div, fun t ht0 htT ↦ hpt t ht0 htT,
    ⟨hlin_V, hlin_dV, hneg0⟩⟩

/-- Maximal existence time upper bound via the exit-time integral:
`pksMaximalTime α n₀ ≤ ENNReal.ofReal (tStarAlpha α n₀) < ⊤`. -/
theorem pksMaximalTime_le_tStarAlpha {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : 0 < α) (hn₀_nn : ∀ x, 0 ≤ n₀ x)
    (hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x))
    (hM : 8 * π < totalMass n₀)
    (hV : variance2D n₀ < gammaStar α (totalMass n₀)) :
    pksMaximalTime α n₀ ≤ ENNReal.ofReal (tStarAlpha α n₀) ∧ pksMaximalTime α n₀ < ⊤ := by
  have hle : pksMaximalTime α n₀ ≤ ENNReal.ofReal (tStarAlpha α n₀) :=
    pksMaximalTime_le fun T _ h ↦ by
      rcases eq_zero_or_pos T with rfl | hT
      · exact zero_le
      · exact (pks_blowup_theorem hα h hT hn₀_nn hn₀_mom hM hV).1.2
  exact ⟨hle, lt_of_le_of_lt hle ENNReal.ofReal_lt_top⟩

/-- Elementary upper bound on the maximal existence time:
`pksMaximalTime α n₀ ≤ ENNReal.ofReal (2π V₂(n₀) / (M g₁(√(2α V₂(n₀))) - 8π))`. -/
theorem pksMaximalTime_le_ratio {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : 0 < α) (hn₀_nn : ∀ x, 0 ≤ n₀ x)
    (hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x))
    (hM : 8 * π < totalMass n₀)
    (hV : variance2D n₀ < gammaStar α (totalMass n₀)) :
    pksMaximalTime α n₀ ≤
      ENNReal.ofReal (2 * π * variance2D n₀ /
        (totalMass n₀ * gProfile 1 (√(2 * α * variance2D n₀)) - 8 * π)) :=
  pksMaximalTime_le fun T _ h ↦ by
    rcases eq_zero_or_pos T with rfl | hT
    · exact zero_le
    · exact (pks_blowup_theorem hα h hT hn₀_nn hn₀_mom hM hV).2.1

/-! ### Section 1.2 classical comparison thresholds and time bounds -/

/-- Calvez–Corrias second-moment blow-up threshold
`μ*(C, α, M) = (M - 8π)² / (4 α C² M)`. -/
def muStarCC (C α M : ℝ) : ℝ :=
  (M - 8 * π) ^ 2 / (4 * α * C ^ 2 * M)

/-- Unfolds `muStarCC` to `(M - 8π)² / (4 α C² M)`. -/
theorem muStarCC_def (C α M : ℝ) :
    muStarCC C α M = (M - 8 * π) ^ 2 / (4 * α * C ^ 2 * M) := by rfl

/-- Relation between `muStarCC` and `gammaStarCC`: `μ*(C, α, M) = M γ*_{cc}(C, α, M)`. -/
theorem muStarCC_eq_mul_gammaStarCC (C α M : ℝ) :
    muStarCC C α M = M * gammaStarCC C α M := by
  rw [muStarCC_def, gammaStarCC_def]
  by_cases hM : M = 0
  · subst hM; simp
  · field_simp [hM]

/-- Kozono–Sugiyama second-moment blow-up threshold `μ**(α, M) = M γ*_{ks}(α, M)`. -/
def muDoubleStarKS (α M : ℝ) : ℝ :=
  M * gammaStarKS α M

/-- Unfolds `muDoubleStarKS` to `M * gammaStarKS α M`. -/
theorem muDoubleStarKS_def (α M : ℝ) :
    muDoubleStarKS α M = M * gammaStarKS α M := by rfl

/-- Formula matching `\eqref{muss}`: `μ**(α, M) = (1 / α) h₂(M / (8π))` where
`h₂(s) = π (s (s - 1) / (s + 1)) (log (2s / (s + 1)))²`. -/
theorem muDoubleStarKS_eq_h2 (α M : ℝ) :
    muDoubleStarKS α M =
      (1 / α) * (π * ((M / (8 * π)) * (M / (8 * π) - 1) / (M / (8 * π) + 1)) *
        (log (2 * (M / (8 * π)) / (M / (8 * π) + 1))) ^ 2) := by
  rw [muDoubleStarKS_def, gammaStarKS_def]
  by_cases hα : α = 0
  · subst hα; simp
  · by_cases hsum : M + 8 * π = 0
    · have hM_eq : M = -(8 * π) := by linarith
      have hdiv : M / (8 * π) + 1 = 0 := by
        rw [hM_eq]; field_simp [pi_pos.ne']; ring
      simp [hsum, hdiv]
    · have hdiv_ne : M / (8 * π) + 1 ≠ 0 := by
        intro hzero
        apply hsum
        have := congrArg (· * (8 * π)) hzero
        field_simp [pi_pos.ne'] at this
        linarith
      have harg : 2 * (M / (8 * π)) / (M / (8 * π) + 1) = 2 * M / (M + 8 * π) := by
        field_simp [pi_pos.ne', hsum, hdiv_ne]
      rw [harg]
      field_simp [hα, pi_pos.ne', hsum, hdiv_ne]

/-- Calvez–Corrias maximal existence time upper bound:
`T*_{cc}(C, α, M, I₀) = I₀ / (4 M (M / (8π) - 1) - (C / π) √α M^{3/2} √I₀)`. -/
def tStarCC (C α M I₀ : ℝ) : ℝ :=
  I₀ / (4 * M * (M / (8 * π) - 1) - (C / π) * √α * M ^ (3 / 2 : ℝ) * √I₀)

/-- Unfolds `tStarCC` to its defining expression. -/
theorem tStarCC_def (C α M I₀ : ℝ) :
    tStarCC C α M I₀ =
      I₀ / (4 * M * (M / (8 * π) - 1) - (C / π) * √α * M ^ (3 / 2 : ℝ) * √I₀) := by rfl

/-- Kozono–Sugiyama maximal existence time upper bound:
`T*_{ks}(M, I₀) = I₀ / (M (M / (8π) - 1))`. -/
def tStarKS (M I₀ : ℝ) : ℝ :=
  I₀ / (M * (M / (8 * π) - 1))

/-- Unfolds `tStarKS` to `I₀ / (M (M / (8π) - 1))`. -/
theorem tStarKS_def (M I₀ : ℝ) :
    tStarKS M I₀ = I₀ / (M * (M / (8 * π) - 1)) := by rfl

/-- Classical `α = 0` second-moment blow-up time bound:
`T*_m(M, I₀) = 2π I₀ / (M (M - 8π))`. -/
def tStarM (M I₀ : ℝ) : ℝ :=
  2 * π * I₀ / (M * (M - 8 * π))

/-- Unfolds `tStarM` to `2π I₀ / (M (M - 8π))`. -/
theorem tStarM_def (M I₀ : ℝ) :
    tStarM M I₀ = 2 * π * I₀ / (M * (M - 8 * π)) := by rfl

/-- Variance-based `α = 0` blow-up time bound:
`T*_v(M, V₀) = 2π V₀ / (M - 8π)`. -/
def tStarV (M V₀ : ℝ) : ℝ :=
  2 * π * V₀ / (M - 8 * π)

/-- Unfolds `tStarV` to `2π V₀ / (M - 8π)`. -/
theorem tStarV_def (M V₀ : ℝ) :
    tStarV M V₀ = 2 * π * V₀ / (M - 8 * π) := by rfl

/-! ### Ball-indicator moment and variance API -/

/-- The indicator function of any Euclidean ball in `ℝ²` is integrable. -/
theorem integrable_indicator_ball (b₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    Integrable ((Metric.ball b₀ R).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) := by
  rw [integrable_indicator_iff measurableSet_ball]
  exact integrableOn_const (hs := measure_ball_lt_top.ne)

/-- Integral of the indicator function of a Euclidean ball of radius `R ≥ 0` in `ℝ²` is `π R²`. -/
theorem integral_indicator_ball (b₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
      (Metric.ball b₀ R).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x = π * R ^ 2 := by
  rw [integral_indicator measurableSet_ball]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hR,
    ← ENNReal.ofReal_mul (sq_nonneg R)]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The function `x ↦ ‖x‖² 1_{B_R(b₀)}(x)` is integrable on `ℝ²`. -/
theorem integrable_norm_sq_indicator_ball (b₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖x‖ ^ 2 * (Metric.ball b₀ R).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x) := by
  set B : ℝ := (max R 0 + ‖b₀‖) ^ 2
  refine ((integrable_indicator_ball b₀ R).const_mul B).mono'
    (((continuous_norm.pow 2).aestronglyMeasurable).mul
      (integrable_indicator_ball b₀ R).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Metric.ball b₀ R
  · have hnorm : ‖x‖ ≤ max R 0 + ‖b₀‖ := by
      have h1 : ‖x - b₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have h2 := norm_le_norm_sub_add x b₀
      linarith [le_max_left R 0]
    have hsq : ‖x‖ ^ 2 ≤ B :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [indicator_of_mem hx, Pi.one_apply, mul_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
    exact hsq
  · rw [indicator_of_notMem hx, mul_zero, mul_zero, norm_zero]

/-- Second moment of the unit ball indicator centered at `0` in `ℝ²`:
`∫ ‖x‖² 1_{B_R(0)}(x) dx = π R⁴ / 2` for `R ≥ 0`. -/
theorem integral_norm_sq_indicator_ball {R : ℝ} (hR : 0 ≤ R) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
      ‖x‖ ^ 2 * (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x = π * R ^ 4 / 2 := by
  let f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t x ↦
    (2 * t) * (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) t).indicator
      (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x
  have hlayer : ∀ x : EuclideanSpace ℝ (Fin 2),
      (R ^ 2 - ‖x‖ ^ 2) * (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x = ∫ t in Ioc (0 : ℝ) R, f t x := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
    · have hx_lt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      rw [indicator_of_mem hx, Pi.one_apply, mul_one]
      have hcongr : Set.EqOn (fun t ↦ f t x) ((Ioc ‖x‖ R).indicator (fun t ↦ 2 * t))
          (Ioc (0 : ℝ) R) := by
        intro t ht
        dsimp only [f]
        by_cases hxt : ‖x‖ < t
        · have hx_mem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) t := by
            simpa [Metric.mem_ball, dist_zero_right] using hxt
          rw [indicator_of_mem hx_mem, Pi.one_apply, mul_one,
            indicator_of_mem (⟨hxt, ht.2⟩ : t ∈ Ioc ‖x‖ R)]
        · have hx_nmem : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) t := by
            simpa [Metric.mem_ball, dist_zero_right] using hxt
          rw [indicator_of_notMem hx_nmem, mul_zero,
            indicator_of_notMem (fun (h : t ∈ Ioc ‖x‖ R) ↦ hxt h.1)]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
        setIntegral_indicator measurableSet_Ioc,
        show Ioc (0 : ℝ) R ∩ Ioc ‖x‖ R = Ioc ‖x‖ R by
          ext t; exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨lt_of_le_of_lt (norm_nonneg _) h.1, h.2⟩, h⟩⟩,
        ← intervalIntegral.integral_of_le hx_lt.le]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ 2)
        (f' := fun t : ℝ ↦ 2 * t) (a := ‖x‖) (b := R)
        (fun t _ ↦ by simpa using hasDerivAt_pow 2 t)
        ((continuous_const.mul continuous_id :
          Continuous fun t : ℝ ↦ 2 * t).intervalIntegrable ‖x‖ R)
      exact hftc.symm
    · rw [indicator_of_notMem hx, mul_zero]
      have hx_le : R ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hzero : Set.EqOn (fun t ↦ f t x) (fun _ ↦ 0) (Ioc (0 : ℝ) R) := by
        intro t ht
        dsimp only [f]
        have hx_nmem : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) t := by
          simp only [Metric.mem_ball, dist_zero_right, not_lt]
          exact ht.2.trans hx_le
        rw [indicator_of_notMem hx_nmem, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioc hzero, integral_zero]
  have hf_eq_ite : ∀ p : ℝ × EuclideanSpace ℝ (Fin 2),
      Function.uncurry f p = if ‖p.2‖ < p.1 then 2 * p.1 else 0 := fun p ↦ by
    dsimp only [Function.uncurry, f]
    by_cases hp : ‖p.2‖ < p.1
    · have hmem : p.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) p.1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hp
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp)), indicator_of_mem hmem,
        Pi.one_apply, mul_one]
    · have hnmem : p.2 ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) p.1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hp
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hp h)), indicator_of_notMem hnmem, mul_zero]
  have hf_meas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Ioc (0 : ℝ) R)).prod volume) := by
    have hm : Measurable (Function.uncurry f) := by
      rw [show Function.uncurry f = fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          if ‖p.2‖ < p.1 then 2 * p.1 else 0 from funext hf_eq_ite]
      exact Measurable.ite (isOpen_lt continuous_snd.norm continuous_fst).measurableSet
        (continuous_const.mul continuous_fst).measurable measurable_const
    exact hm.aestronglyMeasurable
  have hf_prod : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc (0 : ℝ) R)).prod volume) := by
    rw [integrable_prod_iff hf_meas]
    refine ⟨Eventually.of_forall fun t ↦ (integrable_indicator_ball 0 t).const_mul (2 * t), ?_⟩
    have hcont : IntegrableOn (fun t : ℝ ↦ 2 * π * t ^ 3) (Ioc 0 R) volume :=
      ((continuous_const.mul (continuous_id.pow 3)).continuousOn.integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    refine hcont.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    have ht_pos : 0 < t := ht.1
    have hnn : ∀ x, 0 ≤ f t x := fun x ↦ by
      change 0 ≤ Function.uncurry f (t, x)
      rw [hf_eq_ite]; split_ifs with hlt
      · linarith
      · exact le_rfl
    have hnorm_eq : (∫ x, ‖Function.uncurry f (t, x)‖) = ∫ x, f t x :=
      integral_congr_ae (Eventually.of_forall fun x ↦ Real.norm_of_nonneg (hnn x))
    rw [hnorm_eq]
    dsimp only [f]
    rw [integral_const_mul, integral_indicator_ball 0 ht_pos.le]
    ring
  have hswap := integral_integral_swap hf_prod
  have hlhs : (∫ x, (R ^ 2 - ‖x‖ ^ 2) *
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
      π * R ^ 4 - ∫ x : EuclideanSpace ℝ (Fin 2),
        ‖x‖ ^ 2 * (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
    have hsub : ∀ x : EuclideanSpace ℝ (Fin 2),
        (R ^ 2 - ‖x‖ ^ 2) *
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
            (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x =
          R ^ 2 * (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
            (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x -
          ‖x‖ ^ 2 * (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
            (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x := fun x ↦ by ring
    simp_rw [hsub]
    rw [integral_sub ((integrable_indicator_ball 0 R).const_mul (R ^ 2))
      (integrable_norm_sq_indicator_ball 0 R), integral_const_mul,
      integral_indicator_ball 0 hR]
    ring
  have hrhs : (∫ t in Ioc (0 : ℝ) R, ∫ x, f t x) = π * R ^ 4 / 2 := by
    have hinner : Set.EqOn (fun t ↦ ∫ x, f t x) (fun t ↦ 2 * π * t ^ 3) (Ioc (0 : ℝ) R) := by
      intro t ht
      dsimp only [f]
      rw [integral_const_mul, integral_indicator_ball 0 ht.1.le]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hinner, ← intervalIntegral.integral_of_le hR]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ (π / 2) * t ^ 4) (f' := fun t : ℝ ↦ 2 * π * t ^ 3)
      (a := 0) (b := R)
      (fun t _ ↦ by
        have hd := (hasDerivAt_pow 4 t).const_mul (π / 2)
        refine hd.congr_deriv ?_
        push_cast; ring)
      ((continuous_const.mul (continuous_id.pow 3) :
        Continuous fun t : ℝ ↦ 2 * π * t ^ 3).intervalIntegrable 0 R)
    rw [hftc]; ring
  have heq : (∫ x, (R ^ 2 - ‖x‖ ^ 2) *
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
      ∫ t in Ioc (0 : ℝ) R, ∫ x, f t x := by
    rw [hswap]
    exact integral_congr_ae (Eventually.of_forall hlayer)
  rw [hlhs, hrhs] at heq
  linarith

/-- Total mass of a scaled ball indicator `c • 1_{B_R(b₀)}` on `ℝ²` (`R > 0`). -/
theorem totalMass_smul_indicator_ball (b₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    (c : ℝ) :
    totalMass (c • (Metric.ball b₀ R).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) =
      c * π * R ^ 2 := by
  rw [totalMass_smul, totalMass_def, integral_indicator_ball b₀ hR.le, mul_assoc]

/-- Center of mass of a nonzero scaled ball indicator `c • 1_{B_R(b₀)}` on `ℝ²` (`R > 0`) is
`b₀`. -/
theorem barycenter_smul_indicator_ball (b₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    {c : ℝ} (hc : c ≠ 0) :
    barycenter (c • (Metric.ball b₀ R).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) = b₀ := by
  rw [barycenter_smul hc, barycenter_def, totalMass_def, integral_indicator_ball b₀ hR.le]
  let χ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)
  have hχ_int : Integrable χ := integrable_indicator_ball 0 R
  have hχ_mom : Integrable (fun y ↦ ‖y‖ ^ 2 * χ y) := integrable_norm_sq_indicator_ball 0 R
  have hχ_nn : ∀ y, 0 ≤ χ y := fun y ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hχ_first : Integrable (fun y ↦ χ y • y) :=
    integrable_mul_id_of_secondMoment hχ_nn hχ_int hχ_mom
  have hχ_const : Integrable (fun y ↦ χ y • b₀) := hχ_int.smul_const b₀
  have hshift : (∫ x : EuclideanSpace ℝ (Fin 2),
      (Metric.ball b₀ R).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x • x) =
      (∫ y : EuclideanSpace ℝ (Fin 2), χ y • y) +
        ∫ y : EuclideanSpace ℝ (Fin 2), χ y • b₀ := by
    rw [← integral_add_right_eq_self (fun x ↦
      (Metric.ball b₀ R).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x • x) b₀]
    rw [← integral_add hχ_first hχ_const]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hmem : y + b₀ ∈ Metric.ball b₀ R ↔ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
      simp [Metric.mem_ball, dist_eq_norm]
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
    · have hy' : y + b₀ ∈ Metric.ball b₀ R := hmem.mpr hy
      simp only [χ, indicator_of_mem hy, indicator_of_mem hy', Pi.one_apply, one_smul, smul_add]
    · have hy' : y + b₀ ∉ Metric.ball b₀ R := fun h ↦ hy (hmem.mp h)
      simp only [χ, indicator_of_notMem hy, indicator_of_notMem hy', zero_smul, add_zero]
  have hodd : (∫ y : EuclideanSpace ℝ (Fin 2), χ y • y) = 0 := by
    set J := ∫ y : EuclideanSpace ℝ (Fin 2), χ y • y
    have hJ : J = -J := by
      calc J = ∫ y : EuclideanSpace ℝ (Fin 2), χ (-y) • (-y) :=
            (integral_neg_eq_self (fun y ↦ χ y • y) volume).symm
        _ = ∫ y : EuclideanSpace ℝ (Fin 2), -(χ y • y) := by
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            have hmem : -y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ↔
                y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
              simp [Metric.mem_ball, dist_zero_right]
            by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
            · simp [χ, indicator_of_mem hy, indicator_of_mem (hmem.mpr hy)]
            · simp [χ, indicator_of_notMem hy, indicator_of_notMem (mt hmem.mp hy)]
        _ = -J := integral_neg _
    have hadd : (2 : ℝ) • J = 0 := by
      rw [two_smul]
      nth_rw 2 [hJ]
      exact add_neg_cancel J
    exact (smul_eq_zero.mp hadd).resolve_left two_ne_zero
  have hconst_val : (∫ y : EuclideanSpace ℝ (Fin 2), χ y • b₀) = (π * R ^ 2) • b₀ := by
    rw [integral_smul_const, integral_indicator_ball 0 hR.le]
  rw [hshift, hodd, zero_add, hconst_val, smul_smul,
    inv_mul_cancel₀ (by positivity : π * R ^ 2 ≠ 0), one_smul]

/-- Variance `V₂` of any nonzero scaled ball indicator `c • 1_{B_R(b₀)}` on `ℝ²` (`R > 0`) is
`R² / 2`. -/
theorem variance2D_smul_indicator_ball (b₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    {c : ℝ} (hc : c ≠ 0) :
    variance2D (c • (Metric.ball b₀ R).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) =
      R ^ 2 / 2 := by
  rw [variance2D_smul hc, variance2D_def, totalMass_def, integral_indicator_ball b₀ hR.le]
  have hb : barycenter ((1 : ℝ) • (Metric.ball b₀ R).indicator
      (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) = b₀ :=
    barycenter_smul_indicator_ball b₀ hR one_ne_zero
  rw [one_smul] at hb
  rw [hb]
  have hshift : (∫ x : EuclideanSpace ℝ (Fin 2),
      ‖x - b₀‖ ^ 2 * (Metric.ball b₀ R).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x) =
      π * R ^ 4 / 2 := by
    rw [← integral_add_right_eq_self (fun x ↦
      ‖x - b₀‖ ^ 2 * (Metric.ball b₀ R).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x) b₀]
    have hcongr : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ‖y + b₀ - b₀‖ ^ 2 *
          (Metric.ball b₀ R).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (y + b₀)) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦
          ‖y‖ ^ 2 * (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
            (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y := by
      funext y
      have hmem :
          y + b₀ ∈ Metric.ball b₀ R ↔ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
        simp [Metric.mem_ball, dist_eq_norm]
      by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
      · simp [indicator_of_mem hy, indicator_of_mem (hmem.mpr hy)]
      · simp [indicator_of_notMem hy, indicator_of_notMem (mt hmem.mp hy)]
    rw [hcongr, integral_norm_sq_indicator_ball hR.le]
  rw [hshift]
  field_simp [pi_pos.ne', hR.ne']

/-- Variance `V₂` of the unit ball indicator `1_{B_R(b₀)}` on `ℝ²` (`R > 0`) is `R² / 2`. -/
theorem variance2D_indicator_ball (b₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) :
    variance2D ((Metric.ball b₀ R).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) = R ^ 2 / 2 := by
  simpa only [one_smul] using variance2D_smul_indicator_ball b₀ hR one_ne_zero

/-! ### Remarks 2.2–2.7 and 2.11 -/

/-- **Remark 2.2**: The variance growth rate satisfies `V'(t) ≤ 4` for all `t ∈ (0, T)`. -/
theorem remark_deriv_variance2D_le_four {α : ℝ} (hα : 0 < α)
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ENNReal}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n)
    (hM : 0 < totalMass n₀) :
    ∀ t, 0 < t → ENNReal.ofReal t < T → deriv (fun s ↦ variance2D (n s)) t ≤ 4 :=
  fun _ ht0 htT ↦ h.deriv_variance2D_le_four hα hM ht0 htT

/-- **Remark 2.3 (sharp `<` equivalence)**: for a nonnegative integrable density `n₀` with finite
second moment and positive mass `M`, `V₂(n₀) < γ*(α, M)` if and only if
`I(0) < M γ*(α, M) + M ‖B₀‖²`. -/
theorem variance2D_lt_gammaStar_iff {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_nn : ∀ x, 0 ≤ n₀ x) (hn₀_int : Integrable n₀)
    (hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x)) (hM : 0 < totalMass n₀) :
    variance2D n₀ < gammaStar α (totalMass n₀) ↔
      secondMoment n₀ <
        totalMass n₀ * gammaStar α (totalMass n₀) + totalMass n₀ * ‖barycenter n₀‖ ^ 2 := by
  rw [variance2D_eq_secondMoment_div_sub_norm_sq hn₀_nn hn₀_int hn₀_mom hM.ne', sub_lt_iff_lt_add,
    div_lt_iff₀ hM]
  constructor <;> intro h <;> linarith

/-- **Remark 2.3 (counterexample at equality for `\leq`)**: for every `α > 0` and `M > 8π`, the
uniform ball density `n₀ = (M / (π R²)) 1_{B_R(0)}` with `R = √(2 γ*(α, M))` satisfies the
non-strict second-moment inequality `I(0) ≤ M γ*(α, M) + M ‖B₀‖²` (with equality), while
`V₂(n₀) < γ*(α, M)` fails. -/
theorem remark_secondMoment_le_gammaStar_counterexample {α M : ℝ}
    (hα : 0 < α) (hM : 8 * π < M) :
    ∃ n₀ : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ x, 0 ≤ n₀ x) ∧
      Integrable n₀ ∧
      Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x) ∧
      totalMass n₀ = M ∧
      secondMoment n₀ ≤
        totalMass n₀ * gammaStar α (totalMass n₀) + totalMass n₀ * ‖barycenter n₀‖ ^ 2 ∧
      ¬ (variance2D n₀ < gammaStar α (totalMass n₀)) := by
  have hγ : 0 < gammaStar α M := gammaStar_pos hα hM
  set R : ℝ := √(2 * gammaStar α M)
  have hR_pos : 0 < R := sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 2 * gammaStar α M := sq_sqrt (by positivity)
  have hM0 : 0 < M := lt_trans (by positivity) hM
  set c : ℝ := M / (π * R ^ 2)
  have hc_pos : 0 < c := div_pos hM0 (by positivity)
  let n₀ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    c • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
      (1 : EuclideanSpace ℝ (Fin 2) → ℝ)
  have hn₀_nn : ∀ x, 0 ≤ n₀ x := fun x ↦ by
    dsimp only [n₀, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc_pos.le (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hn₀_int : Integrable n₀ := (integrable_indicator_ball 0 R).smul c
  have hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x) := by
    have heq : (fun x ↦ ‖x‖ ^ 2 * n₀ x) = fun x ↦
        c * (‖x‖ ^ 2 * (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x) := by
      funext x; dsimp only [n₀, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact (integrable_norm_sq_indicator_ball 0 R).const_mul c
  have hmass : totalMass n₀ = M := by
    rw [totalMass_smul_indicator_ball 0 hR_pos c]
    dsimp only [c]
    field_simp [pi_pos.ne', hR_pos.ne']
  have hvar : variance2D n₀ = gammaStar α M := by
    rw [variance2D_smul_indicator_ball 0 hR_pos hc_pos.ne', hR_sq]
    ring
  have hbar : barycenter n₀ = 0 := barycenter_smul_indicator_ball 0 hR_pos hc_pos.ne'
  have hmom_le : secondMoment n₀ ≤
      totalMass n₀ * gammaStar α (totalMass n₀) + totalMass n₀ * ‖barycenter n₀‖ ^ 2 := by
    have hdec := variance2D_eq_secondMoment_div_sub_norm_sq hn₀_nn hn₀_int hn₀_mom
      (hmass.symm ▸ hM0.ne')
    rw [hvar, hmass, hbar, norm_zero, zero_pow two_ne_zero, sub_zero] at hdec
    have hmom_eq : secondMoment n₀ = M * gammaStar α M := by
      have := congrArg (· * M) hdec.symm
      field_simp [hM0.ne'] at this
      linarith
    rw [hmass, hbar, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, hmom_eq]
  refine ⟨n₀, hn₀_nn, hn₀_int, hn₀_mom, hmass, hmom_le, ?_⟩
  rw [hvar, hmass]
  exact lt_irrefl _

/-- **Remark 2.4**: Comparison between the `α = 0` variance and second-moment blow-up time bounds:
`T*_v(M, V₂(n₀)) ≤ T*_m(M, I(0))`, with exact difference `-2π ‖B₀‖² / (M - 8π)` and strict
inequality whenever `B₀ ≠ 0`. -/
theorem remark_tStarV_le_tStarM {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_nn : ∀ x, 0 ≤ n₀ x) (hn₀_int : Integrable n₀)
    (hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x)) (hM : 8 * π < totalMass n₀) :
    tStarV (totalMass n₀) (variance2D n₀) ≤ tStarM (totalMass n₀) (secondMoment n₀) ∧
    tStarV (totalMass n₀) (variance2D n₀) - tStarM (totalMass n₀) (secondMoment n₀) =
      -(2 * π * ‖barycenter n₀‖ ^ 2) / (totalMass n₀ - 8 * π) ∧
    (barycenter n₀ ≠ 0 →
      tStarV (totalMass n₀) (variance2D n₀) < tStarM (totalMass n₀) (secondMoment n₀)) := by
  obtain ⟨hle, hdiff⟩ := alpha_zero_time_bound_variance_le_moment hn₀_nn hn₀_int hn₀_mom hM
  refine ⟨by simpa only [tStarV_def, tStarM_def] using hle,
    by simpa only [tStarV_def, tStarM_def] using hdiff, fun hb ↦ ?_⟩
  have hnorm_pos : 0 < ‖barycenter n₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
  have hneg : -(2 * π * ‖barycenter n₀‖ ^ 2) / (totalMass n₀ - 8 * π) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (sub_pos.mpr hM)
  rw [tStarV_def, tStarM_def]
  linarith

/-- **Remark 2.5 (Kozono–Sugiyama factor)**: `T*_{ks}(M, I₀) = 4 T*_m(M, I₀)` for `M > 8π`, so
`T*_{ks}(M, I₀) ≠ T*_m(M, I₀)` whenever `I₀ > 0`. -/
theorem tStarKS_eq_four_mul_tStarM {M I₀ : ℝ} (hM : 8 * π < M) :
    tStarKS M I₀ = 4 * tStarM M I₀ ∧ (0 < I₀ → tStarKS M I₀ ≠ tStarM M I₀) := by
  have hM0 : 0 < M := lt_trans (by positivity) hM
  have hsub : M - 8 * π ≠ 0 := (sub_pos.mpr hM).ne'
  have heq : tStarKS M I₀ = 4 * tStarM M I₀ := by
    rw [tStarKS_def, tStarM_def]
    have hfac : M * (M / (8 * π) - 1) = M * (M - 8 * π) / (8 * π) := by
      field_simp [pi_pos.ne']
    rw [hfac]
    field_simp [pi_pos.ne', hM0.ne', hsub]
    ring
  refine ⟨heq, fun hI₀ hsame ↦ ?_⟩
  have hm_pos : 0 < tStarM M I₀ := by
    rw [tStarM_def]
    exact div_pos (by positivity) (mul_pos hM0 (sub_pos.mpr hM))
  rw [heq] at hsame
  linarith

/-- **Remark 2.5 (`T*_{cc} → T*_m` as `α → 0⁺`)**: for `C > 0`, `M > 8π`, and `I₀ ≥ 0`,
`tStarCC C α M I₀ → tStarM M I₀` as `α → 0⁺`. -/
theorem tendsto_tStarCC_zero_right {C M I₀ : ℝ} (hC : 0 < C) (hM : 8 * π < M) (hI₀ : 0 ≤ I₀) :
    Tendsto (fun α ↦ tStarCC C α M I₀) (𝓝[>] 0) (𝓝 (tStarM M I₀)) := by
  rcases eq_or_lt_of_le hI₀ with rfl | hI₀_pos
  · simp [tStarCC_def, tStarM_def]
  · have hM0 : 0 < M := lt_trans (by positivity) hM
    have hsub : 0 < M - 8 * π := sub_pos.mpr hM
    set D₀ : ℝ := 4 * M * (M / (8 * π) - 1)
    have hD₀ : 0 < D₀ := by
      have hfrac : 0 < M / (8 * π) - 1 := sub_pos.mpr ((one_lt_div (by positivity)).mpr hM)
      dsimp [D₀]; positivity
    set K : ℝ := (C / π) * M ^ (3 / 2 : ℝ) * √I₀
    have hK : 0 < K :=
      mul_pos (mul_pos (div_pos hC pi_pos) (rpow_pos_of_pos hM0 _)) (sqrt_pos.mpr hI₀_pos)
    set δ : ℝ := (D₀ / (2 * K)) ^ 2
    have hδ : 0 < δ := sq_pos_of_pos (div_pos hD₀ (mul_pos two_pos hK))
    have hlim_eq : I₀ / D₀ = tStarM M I₀ := by
      rw [tStarM_def]
      have hfac : D₀ = M * (M - 8 * π) / (2 * π) := by
        dsimp [D₀]; field_simp [pi_pos.ne']; ring
      rw [hfac]
      field_simp [pi_pos.ne', hM0.ne', hsub.ne']
    have hsqrt : Tendsto (fun α : ℝ ↦ (2 * I₀ * K / D₀ ^ 2) * √α) (𝓝[>] 0) (𝓝 0) := by
      have hs : Tendsto (fun α : ℝ ↦ √α) (𝓝[>] 0) (𝓝 0) := by
        simpa only [sqrt_zero] using (continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := 2 * I₀ * K / D₀ ^ 2)).mul hs
    have hdiff : Tendsto (fun α ↦ tStarCC C α M I₀ - tStarM M I₀) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hsqrt
      · filter_upwards [Ioo_mem_nhdsGT hδ] with α hα
        have hsqrt_lt : √α < D₀ / (2 * K) := by
          have := sqrt_lt_sqrt hα.1.le hα.2
          rwa [sqrt_sq (div_pos hD₀ (mul_pos two_pos hK)).le] at this
        have hden_eq :
            4 * M * (M / (8 * π) - 1) - (C / π) * √α * M ^ (3 / 2 : ℝ) * √I₀ =
              D₀ - K * √α := by dsimp [D₀, K]; ring
        have hden_pos : 0 < D₀ - K * √α := by
          have : K * √α < K * (D₀ / (2 * K)) := mul_lt_mul_of_pos_left hsqrt_lt hK
          have h2 : K * (D₀ / (2 * K)) = D₀ / 2 := by field_simp [hK.ne']
          linarith
        have hden_le : D₀ - K * √α ≤ D₀ := by
          linarith [mul_nonneg hK.le (sqrt_nonneg α)]
        rw [tStarCC_def, hden_eq, ← hlim_eq, sub_nonneg]
        exact div_le_div_of_nonneg_left hI₀_pos.le hden_pos hden_le
      · filter_upwards [Ioo_mem_nhdsGT hδ] with α hα
        have hsqrt_lt : √α < D₀ / (2 * K) := by
          have := sqrt_lt_sqrt hα.1.le hα.2
          rwa [sqrt_sq (div_pos hD₀ (mul_pos two_pos hK)).le] at this
        have hden_eq :
            4 * M * (M / (8 * π) - 1) - (C / π) * √α * M ^ (3 / 2 : ℝ) * √I₀ =
              D₀ - K * √α := by dsimp [D₀, K]; ring
        have hden_half : D₀ / 2 ≤ D₀ - K * √α := by
          have : K * √α < K * (D₀ / (2 * K)) := mul_lt_mul_of_pos_left hsqrt_lt hK
          have h2 : K * (D₀ / (2 * K)) = D₀ / 2 := by field_simp [hK.ne']
          linarith
        have hden_pos : 0 < D₀ - K * √α := lt_of_lt_of_le (half_pos hD₀) hden_half
        rw [tStarCC_def, hden_eq, ← hlim_eq]
        calc I₀ / (D₀ - K * √α) - I₀ / D₀
            = I₀ * (K * √α) / ((D₀ - K * √α) * D₀) := by
              field_simp [hden_pos.ne', hD₀.ne']; ring
          _ ≤ I₀ * (K * √α) / ((D₀ / 2) * D₀) := by
              exact div_le_div_of_nonneg_left
                (mul_nonneg hI₀_pos.le (mul_nonneg hK.le (sqrt_nonneg _)))
                (by positivity) (mul_le_mul_of_nonneg_right hden_half hD₀.le)
          _ = (2 * I₀ * K / D₀ ^ 2) * √α := by
              field_simp [hD₀.ne']
    have hadd := (hdiff.add_const (tStarM M I₀)).congr (fun _ ↦ sub_add_cancel _ _)
    rwa [zero_add] at hadd

/-- **Remark 2.5 (`T*_α → T*_v` as `α → 0⁺`)**: for any nonnegative integrable initial datum `n₀`
with finite second moment and supercritical mass `M > 8π`, `tStarAlpha α n₀ → tStarV M V₂(n₀)` as
`α → 0⁺`. -/
theorem tendsto_tStarAlpha_zero_right {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_nn : ∀ x, 0 ≤ n₀ x) (hn₀_int : Integrable n₀)
    (hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x)) (hM : 8 * π < totalMass n₀) :
    Tendsto (fun α ↦ tStarAlpha α n₀) (𝓝[>] 0)
      (𝓝 (tStarV (totalMass n₀) (variance2D n₀))) := by
  set M : ℝ := totalMass n₀
  set V₀ : ℝ := variance2D n₀
  have hM0 : 0 < M := lt_trans (by positivity) hM
  have hV₀ : 0 < V₀ := variance2D_pos hn₀_nn hn₀_int hn₀_mom hM0
  have hsub_pos : 0 < M - 8 * π := sub_pos.mpr hM
  set ρ₁ : ℝ := (M + 8 * π) / (2 * M)
  have hρ₁ : ρ₁ ∈ Ioo 0 1 := ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  set r₁ : ℝ := gProfileInv 1 ρ₁
  have hr₁_pos : 0 < r₁ := gProfileInv_pos one_pos hρ₁
  set δ : ℝ := r₁ ^ 2 / (2 * V₀)
  have hδ_pos : 0 < δ := div_pos (sq_pos_of_pos hr₁_pos) (mul_pos two_pos hV₀)
  have hbound : ∀ α ∈ Ioo 0 δ, ∀ s ∈ uIoc 0 V₀,
      ‖(M * gProfile 1 (√(2 * α * s)) - 8 * π)⁻¹‖ ≤ 2 / (M - 8 * π) := by
    intro α hα s hs
    rw [uIoc_of_le hV₀.le] at hs
    have harg_le : 2 * α * s ≤ r₁ ^ 2 := by
      have h1 : 2 * α * s ≤ 2 * α * V₀ :=
        mul_le_mul_of_nonneg_left hs.2 (mul_nonneg two_pos.le hα.1.le)
      have h2 : 2 * α * V₀ ≤ 2 * δ * V₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα.2.le two_pos.le) hV₀.le
      have h3 : 2 * δ * V₀ = r₁ ^ 2 := by dsimp [δ]; field_simp [hV₀.ne']
      linarith
    have hsqrt_le : √(2 * α * s) ≤ r₁ := by
      calc √(2 * α * s) ≤ √(r₁ ^ 2) := sqrt_le_sqrt harg_le
        _ = r₁ := sqrt_sq hr₁_pos.le
    have hg_ge : ρ₁ ≤ gProfile 1 (√(2 * α * s)) := by
      have hanti := (strictAntiOn_gProfile one_pos).antitoneOn (sqrt_nonneg _) hr₁_pos.le hsqrt_le
      rwa [gProfile_gProfileInv one_pos ⟨hρ₁.1, hρ₁.2.le⟩] at hanti
    have hden_ge : (M - 8 * π) / 2 ≤ M * gProfile 1 (√(2 * α * s)) - 8 * π := by
      have hmul := mul_le_mul_of_nonneg_left hg_ge hM0.le
      have hcalc : M * ρ₁ - 8 * π = (M - 8 * π) / 2 := by
        dsimp [ρ₁]; field_simp [hM0.ne']; ring
      linarith
    have hden_pos : 0 < M * gProfile 1 (√(2 * α * s)) - 8 * π := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hden_pos.le)]
    calc (M * gProfile 1 (√(2 * α * s)) - 8 * π)⁻¹
        ≤ ((M - 8 * π) / 2)⁻¹ := inv_anti₀ (by linarith) hden_ge
      _ = 2 / (M - 8 * π) := by rw [inv_div]
  have hmeas : ∀ α ∈ Ioo 0 δ,
      AEStronglyMeasurable (fun s ↦ (M * gProfile 1 (√(2 * α * s)) - 8 * π)⁻¹)
        (volume.restrict (uIoc 0 V₀)) := fun α _ ↦
    Measurable.aestronglyMeasurable <|
      ((continuous_const.mul ((continuous_gProfile zero_le_one).comp
        (continuous_sqrt.comp (continuous_const.mul continuous_id)))).sub
        continuous_const).measurable.inv
  have hlim_int :
      Tendsto (fun α ↦ ∫ s in (0 : ℝ)..V₀, (M * gProfile 1 (√(2 * α * s)) - 8 * π)⁻¹)
        (𝓝[>] 0) (𝓝 (∫ _ in (0 : ℝ)..V₀, (M - 8 * π)⁻¹)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 2 / (M - 8 * π))
      (Eventually.mono (Ioo_mem_nhdsGT hδ_pos) hmeas)
      (Eventually.mono (Ioo_mem_nhdsGT hδ_pos) fun α hα ↦
        Eventually.of_forall (hbound α hα))
      intervalIntegrable_const
      (Eventually.of_forall fun s _ ↦ ?_)
    have hg_lim : Tendsto (fun α ↦ gProfile 1 (√(2 * α * s))) (𝓝[>] 0) (𝓝 1) := by
      have harg : Tendsto (fun α : ℝ ↦ √(2 * α * s)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun α : ℝ ↦ 2 * α * s) (𝓝[>] 0) (𝓝 0) := by
          have h0 : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 0) (𝓝 0) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul h0).mul
            (tendsto_const_nhds (x := s))
        simpa only [Function.comp_def, sqrt_zero] using (continuous_sqrt.tendsto 0).comp h1
      simpa only [Function.comp_def, gProfile_zero_arg] using
        ((continuous_gProfile zero_le_one).tendsto 0).comp harg
    have hden_lim : Tendsto (fun α ↦ M * gProfile 1 (√(2 * α * s)) - 8 * π)
        (𝓝[>] 0) (𝓝 (M - 8 * π)) := by
      simpa only [mul_one] using ((tendsto_const_nhds (x := M)).mul hg_lim).sub tendsto_const_nhds
    exact hden_lim.inv₀ hsub_pos.ne'
  have hmul_lim : Tendsto (fun α ↦
      2 * π * ∫ s in (0 : ℝ)..V₀, (M * gProfile 1 (√(2 * α * s)) - 8 * π)⁻¹)
      (𝓝[>] 0) (𝓝 (2 * π * ∫ _ in (0 : ℝ)..V₀, (M - 8 * π)⁻¹)) :=
    tendsto_const_nhds.mul hlim_int
  have hrhs_eq : 2 * π * (∫ _ in (0 : ℝ)..V₀, (M - 8 * π)⁻¹) = tStarV M V₀ := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, tStarV_def, div_eq_mul_inv]
    ring
  rw [hrhs_eq] at hmul_lim
  exact hmul_lim.congr fun α ↦ (tStarAlpha_eq_integral α n₀).symm

/-- **Remark 2.6**: limiting `α = 0` virial identity and finite-time blow-up bounds `T* ≤ T*_v ≤
T*_m`. -/
theorem remark_alpha_zero_virial {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_nn : ∀ x, 0 ≤ n₀ x) (hn₀_int : Integrable n₀)
    (hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x)) (hM : 8 * π < totalMass n₀)
    {T : ENNReal} {V : ℝ → ℝ} (hV0 : V 0 = variance2D n₀)
    (hV_cont : ContinuousOn V {t | 0 ≤ t ∧ ENNReal.ofReal t < T})
    (hV_nn : ∀ t, 0 ≤ t → ENNReal.ofReal t < T → 0 ≤ V t)
    (hV_deriv : ∀ t, 0 < t → ENNReal.ofReal t < T →
      HasDerivAt V (4 * (1 - totalMass n₀ / (8 * π))) t) :
    (∀ t, 0 ≤ t → ENNReal.ofReal t < T →
      V t = variance2D n₀ + 4 * (1 - totalMass n₀ / (8 * π)) * t) ∧
    T < ⊤ ∧
    T ≤ ENNReal.ofReal (tStarV (totalMass n₀) (variance2D n₀)) ∧
    tStarV (totalMass n₀) (variance2D n₀) ≤ tStarM (totalMass n₀) (secondMoment n₀) ∧
    T ≤ ENNReal.ofReal (tStarM (totalMass n₀) (secondMoment n₀)) := by
  have hlin : ∀ t, 0 ≤ t → ENNReal.ofReal t < T →
      V t = variance2D n₀ + 4 * (1 - totalMass n₀ / (8 * π)) * t := fun t ht0 htT ↦ by
    rw [← hV0]
    exact alpha_zero_variance_eq hV_cont hV_deriv ht0 htT
  obtain ⟨hT_le, hT_top⟩ := alpha_zero_virial_blowup_bound hM hV_cont hV_nn hV_deriv
  rw [hV0] at hT_le
  have hT_le_V : T ≤ ENNReal.ofReal (tStarV (totalMass n₀) (variance2D n₀)) := by
    simpa only [tStarV_def] using hT_le
  have hle_VM : tStarV (totalMass n₀) (variance2D n₀) ≤
      tStarM (totalMass n₀) (secondMoment n₀) :=
    (remark_tStarV_le_tStarM hn₀_nn hn₀_int hn₀_mom hM).1
  exact ⟨hlin, hT_top, hT_le_V, hle_VM, hT_le_V.trans (ENNReal.ofReal_le_ofReal hle_VM)⟩

/-- **Remark 2.7 (`\eqref{lower}`)**: lower bound on the initial second moment in terms of mass
and center of mass, `M ‖B₀‖² ≤ I(0)`. -/
theorem remark_secondMoment_ge_barycenter {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_nn : ∀ x, 0 ≤ n₀ x) (hn₀_int : Integrable n₀)
    (hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x)) :
    totalMass n₀ * ‖barycenter n₀‖ ^ 2 ≤ secondMoment n₀ :=
  secondMoment_ge_mass_mul_norm_sq_barycenter hn₀_nn hn₀_int hn₀_mom

/-- **Remark 2.7 (`T*_α ≤ 2π V₂(n₀) / (M g₁(√(2α V₂(n₀))) - 8π)`)**: upper bound comparing the
exact exit-time integral to the elementary ratio bound for nonnegative `n₀` with finite second
moment, `M > 8π`, and `V₂(n₀) < γ*(α, M)`. -/
theorem tStarAlpha_le_ratio {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : 0 < α) (hn₀_nn : ∀ x, 0 ≤ n₀ x)
    (hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x))
    (hM : 8 * π < totalMass n₀)
    (hV : variance2D n₀ < gammaStar α (totalMass n₀)) :
    tStarAlpha α n₀ ≤
      2 * π * variance2D n₀ /
        (totalMass n₀ * gProfile 1 (√(2 * α * variance2D n₀)) - 8 * π) := by
  have hM0 : 0 < totalMass n₀ := lt_trans (by positivity) hM
  have hVpos : 0 < variance2D n₀ := variance2D_pos_of_mass_gt hn₀_nn hn₀_mom hM
  have hneg : pksRhs α (totalMass n₀) (variance2D n₀) < 0 :=
    pksRhs_neg_of_lt_gammaStar hα hM hV
  have hlt := thetaMap_zero_lt_div_neg
    ((continuousOn_pksRhs α (totalMass n₀)).mono Ioi_subset_Ici_self)
    ((strictMonoOn_pksRhs hα hM0).mono Ioi_subset_Ici_self) hVpos hneg
  rw [div_neg_pksRhs_eq] at hlt
  exact hlt.le

/-- **Remark 2.11 (`\eqref{interv}`)**: for fixed nonnegative initial data `n₀` with finite second
moment and `M > 8π`, every `α ∈ (0, (g₁⁻¹(8π / M))² / (2 V₂(n₀)))` satisfies
`V₂(n₀) < γ*(α, M)` and finite-time blow-up `T* ≤ T*_α(n₀) < ∞`; consequently, any BCKZ
global-existence threshold `α` with `IsPKSSolution α n₀ ⊤ n` must satisfy
`(g₁⁻¹(8π / M))² / (2 V₂(n₀)) ≤ α`. -/
theorem remark_alpha_interval_blowup {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : 0 < α) (hn₀_nn : ∀ x, 0 ≤ n₀ x)
    (hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x))
    (hM : 8 * π < totalMass n₀) :
    (α < (gProfileInv 1 (8 * π / totalMass n₀)) ^ 2 / (2 * variance2D n₀) →
      variance2D n₀ < gammaStar α (totalMass n₀) ∧
        pksMaximalTime α n₀ ≤ ENNReal.ofReal (tStarAlpha α n₀) ∧
        pksMaximalTime α n₀ < ⊤) ∧
    ((∃ n, IsPKSSolution α n₀ ⊤ n) →
      (gProfileInv 1 (8 * π / totalMass n₀)) ^ 2 / (2 * variance2D n₀) ≤ α) := by
  have hV0 : 0 < variance2D n₀ := variance2D_pos_of_mass_gt hn₀_nn hn₀_mom hM
  have hpart1 : α < (gProfileInv 1 (8 * π / totalMass n₀)) ^ 2 / (2 * variance2D n₀) →
      variance2D n₀ < gammaStar α (totalMass n₀) ∧
        pksMaximalTime α n₀ ≤ ENNReal.ofReal (tStarAlpha α n₀) ∧
        pksMaximalTime α n₀ < ⊤ := by
    intro hα_lt
    have hV_lt : variance2D n₀ < gammaStar α (totalMass n₀) := by
      rw [gammaStar_def]
      have hmul : α * (2 * variance2D n₀) < (gProfileInv 1 (8 * π / totalMass n₀)) ^ 2 :=
        (lt_div_iff₀ (by positivity)).mp hα_lt
      calc variance2D n₀
          = (1 / (2 * α)) * (α * (2 * variance2D n₀)) := by field_simp [hα.ne']
        _ < (1 / (2 * α)) * (gProfileInv 1 (8 * π / totalMass n₀)) ^ 2 :=
            mul_lt_mul_of_pos_left hmul (by positivity)
    obtain ⟨hle, htop⟩ := pksMaximalTime_le_tStarAlpha hα hn₀_nn hn₀_mom hM hV_lt
    exact ⟨hV_lt, hle, htop⟩
  refine ⟨hpart1, fun ⟨n, hn⟩ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hV_lt := (hpart1 hlt).1
  have htop_lt := (pks_blowup_theorem hα hn ENNReal.zero_lt_top hn₀_nn hn₀_mom hM hV_lt).1.1
  exact (lt_irrefl (⊤ : ENNReal)) htop_lt

end Papers.arxiv_2506_19582

end
