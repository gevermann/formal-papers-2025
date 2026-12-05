module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C. Fetecau and Hansol Park,
   "Ground states and phase transitions for an aggregation model with fast diffusion on sphere",
   arXiv:2512.18358 (v1), https://arxiv.org/abs/2512.18358v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18358.CriticalPoints
public import Papers.arxiv_2512_18358.UniformStability

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The Auxiliary Functions `s(η)` and `H(η)`, Limits, and Explicit `κ₂`

Formalization of Section 3.1, Lemma 3.2, Remark 3.2, Remark 3.4, and Appendices B–D of
`arXiv:2512.18358v1`: zonal integrals `thetaIntegral0`/`thetaIntegral1`, `s(η)`, `H(η)`,
`κ₂ = H(1)⁻¹`, IBP and derivatives (`eqn:HpoverH`, `eqn:H1`), limits as `η → +∞` (`lem:Hlim`,
`rmk:kappac-ml1`, Appendix C) and `η ↘ 1`, and the Gamma formula and blow-up of `κ₂` (Appendix D).

## Main declarations

* `Papers.arxiv_2512_18358.thetaIntegral0`, `thetaIntegral1`, `sFun`, `HFun`, `kappa2`,
  `kappa2_mul_sBar`: zonal integrals, `s(η)`, `H(η)`, `κ₂`, positivity, `0 < s(η) < 1`,
  `s(1) = s̄`, and `κ₂ s̄`.
* `Papers.arxiv_2512_18358.thetaIntegral1_eq_ibp`, `HFun_eq_ibp`, `hasDerivAt_thetaIntegral0`,
  `hasDerivAt_thetaIntegral1`, `hasDerivAt_sFun`, `deriv_sFun_neg`, `sFun_strictAntiOn_Ioi`,
  `sFun_strictAntiOn_Ici`, `hasDerivAt_HFun`, `H1Expr`, `deriv_HFun_eq_mul_H1Expr`.
* `Papers.arxiv_2512_18358.integral_sin_pow_mul_cos_sq`, `tendsto_HFun_atTop`,
  `tendsto_HFun_inv_atTop`, `tendsto_sFun_atTop`, `tendsto_lambda_atTop`: Lemma 3.2, Appendix C,
  and Remark 3.2.
* `Papers.arxiv_2512_18358.tendsto_thetaIntegral0_nhdsGT_one_atTop`,
  `tendsto_HFun_nhdsGT_one_zero`, `tendsto_sFun_nhdsGT_one_one`, `continuousOn_thetaIntegral0_Ici`,
  `continuousOn_thetaIntegral1_Ici`, `continuousOn_sFun_Ici`, `continuousOn_HFun_Ici`.
* `Papers.arxiv_2512_18358.kappa2_eq_gammaFormula`, `tendsto_kappa2_atTop`: Remark 3.4 &
  Appendix D.

## Source correspondence

* `Sphere-fast_diffusion_Final.tex` (`arXiv:2512.18358v1`):
  `\label{eqn:s-eta}`,
  `\label{appendix:kappa2}`.

## Formalization Notes

* Appendix C (`\label{appendix:Hlim}`, line 1543 of `arXiv:2512.18358v1`) prints
  `\lim_{\eta \to \infty} H(-\eta) = \kappa_1^{-1}` with a typo `-η` for `η`; lines 1548–1573
  and Lemma 3.2 compute `\lim_{\eta \to \infty} H(\eta)`.
-/

public section
noncomputable section
namespace Papers.arxiv_2512_18358

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Core definitions, positivity, and algebraic relations -/

/-- Parametric zonal integral `I₀(d, p, η) = ∫_0^π (η - cos θ)^p sin^{d - 1} θ dθ`. -/
def thetaIntegral0 (d : ℕ) (p η : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1)
theorem thetaIntegral0_def (d : ℕ) (p η : ℝ) : thetaIntegral0 d p η =
    ∫ θ in (0 : ℝ)..Real.pi, (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) := by rfl

/-- Parametric first-moment integral `I₁(d, p, η) = ∫_0^π (η - cos θ)^p sin^{d - 1} θ cos θ dθ`. -/
def thetaIntegral1 (d : ℕ) (p η : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) * Real.cos θ
theorem thetaIntegral1_def (d : ℕ) (p η : ℝ) : thetaIntegral1 d p η =
    ∫ θ in (0 : ℝ)..Real.pi, (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) * Real.cos θ := by rfl

/-- Center-of-mass ratio `s(η) = I₁ / I₀` (`\eqref{eqn:s-eta}`). -/
def sFun (d : ℕ) (m η : ℝ) : ℝ :=
  thetaIntegral1 d (1 / (m - 1)) η / thetaIntegral0 d (1 / (m - 1)) η
theorem sFun_def (d : ℕ) (m η : ℝ) :
    sFun d m η = thetaIntegral1 d (1 / (m - 1)) η / thetaIntegral0 d (1 / (m - 1)) η := by rfl

/-- Auxiliary bifurcation function `H(η)` (`\eqref{eqn:H}`). -/
def HFun (d : ℕ) (m η : ℝ) : ℝ :=
  ((1 - m) / m) * Metric.unitSphereArea d ^ (m - 1) * thetaIntegral1 d (1 / (m - 1)) η *
    thetaIntegral0 d (1 / (m - 1)) η ^ (m - 2)
theorem HFun_def (d : ℕ) (m η : ℝ) : HFun d m η = ((1 - m) / m) * Metric.unitSphereArea d ^ (m - 1)
    * thetaIntegral1 d (1 / (m - 1)) η * thetaIntegral0 d (1 / (m - 1)) η ^ (m - 2) := by rfl

/-- Second critical interaction strength `κ₂ = H(1)⁻¹` (`\eqref{eqn:kappa2}`). -/
def kappa2 (d : ℕ) (m : ℝ) : ℝ := (HFun d m 1)⁻¹
theorem kappa2_def (d : ℕ) (m : ℝ) : kappa2 d m = (HFun d m 1)⁻¹ := by rfl

private lemma eta_sub_cos_pos {η : ℝ} (hη : 1 < η) (θ : ℝ) : 0 < η - Real.cos θ := by
  linarith [Real.cos_le_one θ]
private lemma sin_pos_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
private lemma one_sub_cos_pos_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) : 0 < 1 - Real.cos θ :=
  (Real.cos_le_one θ).lt_or_eq.elim (fun h ↦ by linarith) fun h ↦ by
    have := Real.sin_sq_add_cos_sq θ; rw [h, one_pow] at this
    exact absurd (sq_eq_zero_iff.mp (by linarith)) (sin_pos_Ioo hθ).ne'
private lemma cont_t0 (d : ℕ) (p : ℝ) {η : ℝ} (hη : 1 < η) :
    Continuous fun θ : ℝ ↦ (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) :=
  ((continuous_const.sub Real.continuous_cos).rpow_const fun θ ↦
    Or.inl (eta_sub_cos_pos hη θ).ne').mul (by fun_prop)
private lemma ii_t0 (d : ℕ) (p : ℝ) {η : ℝ} (hη : 1 < η) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1)) volume a b :=
  (cont_t0 d p hη).intervalIntegrable a b
private lemma ii_t1 (d : ℕ) (p : ℝ) {η : ℝ} (hη : 1 < η) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) * Real.cos θ)
      volume a b := ((cont_t0 d p hη).mul Real.continuous_cos).intervalIntegrable a b
private lemma m_sub_one_neg {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) : m - 1 < 0 :=
  by linarith [div_pos two_pos (Nat.cast_pos.mpr hd : (0 : ℝ) < (d : ℝ))]
private lemma neg_d2_lt_p {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    -(d : ℝ) / 2 < 1 / (m - 1) := by
  rw [lt_div_iff_of_neg (m_sub_one_neg hd hm)]
  linarith [(div_lt_iff₀ (Nat.cast_pos.mpr hd)).mp (by linarith : 2 / (d : ℝ) < 1 - m)]
private lemma rpow_mul_sub_two {x m : ℝ} (hx : 0 < x) : x * x ^ (m - 2) = x ^ (m - 1) := by
  rw [mul_comm, ← Real.rpow_add_one hx.ne']; congr 1; ring
private lemma rpow_inv_sub_one {x m : ℝ} (hx : 0 < x) : (x ^ (m - 1))⁻¹ = x ^ (1 - m) := by
  rw [← Real.rpow_neg hx.le]; congr 1; ring
private lemma rpow_le_max_ep {x a b p : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    x ^ p ≤ max (a ^ p) (b ^ p) :=
  (le_or_gt 0 p).elim
    (fun hp ↦ (Real.rpow_le_rpow (ha.le.trans hax) hxb hp).trans (le_max_right _ _))
    (fun hp ↦ (Real.rpow_le_rpow_of_nonpos ha hax hp.le).trans (le_max_left _ _))
private lemma t0_nn {d : ℕ} {p η θ : ℝ} (hη : 1 < η) (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    0 ≤ (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) :=
  mul_nonneg (Real.rpow_nonneg (eta_sub_cos_pos hη θ).le _)
    (pow_nonneg (Real.sin_nonneg_of_mem_Icc hθ) _)

/-- Strict positivity of `thetaIntegral0 d p η` for `η > 1`. -/
theorem thetaIntegral0_pos (d : ℕ) (p : ℝ) {η : ℝ} (hη : 1 < η) : 0 < thetaIntegral0 d p η :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (ii_t0 d p hη 0 Real.pi) (fun θ hθ ↦
    mul_pos (Real.rpow_pos_of_pos (eta_sub_cos_pos hη θ) _) (pow_pos (sin_pos_Ioo hθ) _))
    Real.pi_pos

/-- Strict positivity of `thetaIntegral0 d p 1` for `d ≥ 1` and `p > -d / 2`. -/
theorem thetaIntegral0_one_pos {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : -(d : ℝ) / 2 < p) :
    0 < thetaIntegral0 d p 1 := integral_one_sub_cos_rpow_mul_sin_pow_pos hd hp

/-- Strict positivity of `thetaIntegral1 d p η` for `p < 0` and `η > 1`, via reflection
`θ ↦ π - θ` on `[0, π / 2]` and `[π / 2, π]` (paper lines 1144–1152). -/
theorem thetaIntegral1_pos (d : ℕ) {p η : ℝ} (hp : p < 0) (hη : 1 < η) :
    0 < thetaIntegral1 d p η := by
  have hca : Continuous fun θ : ℝ ↦ (η + Real.cos θ) ^ p * Real.sin θ ^ (d - 1) * Real.cos θ :=
    (((continuous_const.add Real.continuous_cos).rpow_const fun θ ↦
      Or.inl (by linarith [Real.neg_one_le_cos θ] : η + Real.cos θ ≠ 0)).mul
      (by fun_prop)).mul Real.continuous_cos
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun θ : ℝ ↦ (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) * Real.cos θ)
    (a := (0 : ℝ)) (b := Real.pi / 2) Real.pi
  rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
  have hrefl : ∫ θ in (Real.pi / 2)..Real.pi, (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) *
      Real.cos θ = -∫ θ in (0 : ℝ)..(Real.pi / 2), (η + Real.cos θ) ^ p * Real.sin θ ^ (d - 1) *
      Real.cos θ := by
    rw [← hsub, ← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by
      rw [Real.cos_pi_sub, Real.sin_pi_sub, sub_neg_eq_add]; ring
  rw [thetaIntegral1_def, ← intervalIntegral.integral_add_adjacent_intervals
    (ii_t1 d p hη 0 (Real.pi / 2)) (ii_t1 d p hη (Real.pi / 2) Real.pi), hrefl, ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub (ii_t1 d p hη 0 (Real.pi / 2))
      (hca.intervalIntegrable 0 (Real.pi / 2))]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((((cont_t0 d p hη).mul Real.continuous_cos).sub hca).intervalIntegrable 0 (Real.pi / 2))
    (fun θ hθ ↦ ?_) (half_pos Real.pi_pos)
  rw [show (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) * Real.cos θ - (η + Real.cos θ) ^ p *
      Real.sin θ ^ (d - 1) * Real.cos θ = ((η - Real.cos θ) ^ p - (η + Real.cos θ) ^ p) *
      Real.sin θ ^ (d - 1) * Real.cos θ by ring]
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  exact mul_pos (mul_pos (sub_pos.mpr (Real.rpow_lt_rpow_of_neg (eta_sub_cos_pos hη θ)
    (by linarith) hp)) (pow_pos (sin_pos_Ioo ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩) _)) hcos

/-- Strict bound `thetaIntegral1 d p η < thetaIntegral0 d p η` for `η > 1`. -/
theorem thetaIntegral1_lt_thetaIntegral0 (d : ℕ) (p : ℝ) {η : ℝ} (hη : 1 < η) :
    thetaIntegral1 d p η < thetaIntegral0 d p η := by
  rw [thetaIntegral1_def, thetaIntegral0_def, ← sub_pos, ← intervalIntegral.integral_sub
    (ii_t0 d p hη 0 Real.pi) (ii_t1 d p hη 0 Real.pi)]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (((cont_t0 d p hη).sub
    ((cont_t0 d p hη).mul Real.continuous_cos)).intervalIntegrable 0 Real.pi) (fun θ hθ ↦ ?_)
    Real.pi_pos
  rw [show (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) - (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1)
      * Real.cos θ = (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) * (1 - Real.cos θ) by ring]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (eta_sub_cos_pos hη θ) _)
    (pow_pos (sin_pos_Ioo hθ) _)) (one_sub_cos_pos_Ioo hθ)

/-- Strict positivity `0 < sFun d m η` for `m < 1` and `η > 1`. -/
theorem sFun_pos (d : ℕ) {m η : ℝ} (hm₁ : m < 1) (hη : 1 < η) : 0 < sFun d m η :=
  div_pos (thetaIntegral1_pos d (div_neg_of_pos_of_neg one_pos (by linarith)) hη)
    (thetaIntegral0_pos d _ hη)

/-- Strict upper bound `sFun d m η < 1` for `η > 1`. -/
theorem sFun_lt_one (d : ℕ) (m : ℝ) {η : ℝ} (hη : 1 < η) : sFun d m η < 1 :=
  (div_lt_one (thetaIntegral0_pos d _ hη)).mpr (thetaIntegral1_lt_thetaIntegral0 d _ hη)

/-- At `η = 1`, `sFun d m 1 = sBar d m` for `d ≥ 1` and `m < 1 - 2 / d`. -/
theorem sFun_one_eq_sBar {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    sFun d m 1 = sBar d m := integral_one_sub_cos_rpow_mul_cos_div hd hm

/-- Strict positivity of `HFun d m η` for `d ≥ 1`, `0 < m < 1`, `η > 1`. -/
theorem HFun_pos {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hη : 1 < η) :
    0 < HFun d m η :=
  mul_pos (mul_pos (mul_pos (div_pos (sub_pos.mpr hm₁) hm₀)
    (Real.rpow_pos_of_pos (Metric.unitSphereArea_pos hd) _))
    (thetaIntegral1_pos d (div_neg_of_pos_of_neg one_pos (by linarith)) hη))
    (Real.rpow_pos_of_pos (thetaIntegral0_pos d _ hη) _)

private lemma HFun_one_eq_sBar {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    HFun d m 1 = ((1 - m) / m) * Metric.unitSphereArea d ^ (m - 1) * sBar d m *
      thetaIntegral0 d (1 / (m - 1)) 1 ^ (m - 1) := by
  have hI₀ := thetaIntegral0_one_pos hd (neg_d2_lt_p hd hm)
  have hI₁ : thetaIntegral1 d (1 / (m - 1)) 1 = sBar d m * thetaIntegral0 d (1 / (m - 1)) 1 := by
    rw [← sFun_one_eq_sBar hd hm, sFun_def, div_mul_cancel₀ _ hI₀.ne']
  rw [HFun_def, hI₁, mul_assoc (((1 - m) / m) * Metric.unitSphereArea d ^ (m - 1)),
    mul_assoc (sBar d m), rpow_mul_sub_two hI₀]; ring

/-- Strict positivity of `HFun d m 1` for `d ≥ 1`, `0 < m < 1 - 2 / d`. -/
theorem HFun_one_pos {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m) (hm : m < 1 - 2 / (d : ℝ)) :
    0 < HFun d m 1 := by
  rw [HFun_one_eq_sBar hd hm]
  exact mul_pos (mul_pos (mul_pos (div_pos (sub_pos.mpr (by linarith [m_sub_one_neg hd hm])) hm₀)
    (Real.rpow_pos_of_pos (Metric.unitSphereArea_pos hd) _)) (sBar_pos hd hm))
    (Real.rpow_pos_of_pos (thetaIntegral0_one_pos hd (neg_d2_lt_p hd hm)) _)

/-- Strict positivity of `kappa2 d m` for `d ≥ 1`, `0 < m < 1 - 2 / d`. -/
theorem kappa2_pos {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m) (hm : m < 1 - 2 / (d : ℝ)) :
    0 < kappa2 d m := inv_pos.mpr (HFun_one_pos hd hm₀ hm)

/-- Algebraic bridge between `\eqref{eqn:find-alpha}` and `\eqref{eqn:alpha-fg}`:
`κ₂ s̄ = (d ω_d)^{1 - m} (m / (1 - m)) I₀(1)^{1 - m}`. -/
theorem kappa2_mul_sBar {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m) (hm : m < 1 - 2 / (d : ℝ)) :
    kappa2 d m * sBar d m = Metric.unitSphereArea d ^ (1 - m) * (m / (1 - m)) *
      thetaIntegral0 d (1 / (m - 1)) 1 ^ (1 - m) := by
  rw [kappa2_def, HFun_one_eq_sBar hd hm, mul_inv, mul_inv, mul_inv, inv_div,
    rpow_inv_sub_one (Metric.unitSphereArea_pos hd),
    rpow_inv_sub_one (thetaIntegral0_one_pos hd (neg_d2_lt_p hd hm))]
  field_simp [(sBar_pos hd hm).ne', hm₀.ne', (by linarith [m_sub_one_neg hd hm] : 1 - m ≠ 0)]

/-! ### Integration by parts, derivatives, and monotonicity of `s(η)` -/

/-- Integration-by-parts identity from Appendix B (lines 1401–1406):
`I₁(d, p, η) = (-p / d) I₀(d + 2, p - 1, η)` for `d ≥ 1` and `η > 1`. -/
theorem thetaIntegral1_eq_ibp {d : ℕ} (hd : 1 ≤ d) (p : ℝ) {η : ℝ} (hη : 1 < η) :
    thetaIntegral1 d p η = (-p / (d : ℝ)) * thetaIntegral0 (d + 2) (p - 1) η := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let u : ℝ → ℝ := fun θ ↦ (η - Real.cos θ) ^ p
  let u' : ℝ → ℝ := fun θ ↦ p * (η - Real.cos θ) ^ (p - 1) * Real.sin θ
  let v : ℝ → ℝ := fun θ ↦ (1 / (d : ℝ)) * Real.sin θ ^ d
  let v' : ℝ → ℝ := fun θ ↦ Real.sin θ ^ (d - 1) * Real.cos θ
  have hu : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt u (u' θ) θ := fun θ _ ↦
    ((((hasDerivAt_const θ η).sub (Real.hasDerivAt_cos θ)).congr_deriv (by ring)).rpow_const
      (p := p) (Or.inl (eta_sub_cos_pos hη θ).ne')).congr_deriv
      (by dsimp only [u']; simp only [Pi.sub_apply]; ring)
  have hv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt v (v' θ) θ := fun θ _ ↦
    (((Real.hasDerivAt_sin θ).pow d).const_mul (1 / (d : ℝ))).congr_deriv
      (by dsimp only [v']; field_simp [hd_pos.ne'])
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (((continuous_const.mul ((continuous_const.sub Real.continuous_cos).rpow_const fun θ ↦
      Or.inl (eta_sub_cos_pos hη θ).ne')).mul Real.continuous_sin).intervalIntegrable 0 Real.pi)
    (((by fun_prop : Continuous fun θ : ℝ ↦ Real.sin θ ^ (d - 1)).mul
      Real.continuous_cos).intervalIntegrable 0 Real.pi)
  rw [show u Real.pi * v Real.pi - u 0 * v 0 = 0 by simp [v, zero_pow (by omega : d ≠ 0)],
    zero_sub] at hibp
  have hlhs : ∫ θ in (0 : ℝ)..Real.pi, u θ * v' θ = thetaIntegral1 d p η :=
    intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [u, v']; ring
  have hrhs : ∫ θ in (0 : ℝ)..Real.pi, u' θ * v θ = (p / (d : ℝ)) *
      thetaIntegral0 (d + 2) (p - 1) η := by
    rw [thetaIntegral0_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      dsimp only [u', v]; rw [show d + 2 - 1 = d + 1 by omega, pow_succ]; ring
  rw [← hlhs, hibp, hrhs]; ring

/-- Rewritten formula for `H(η)` after integration by parts (Appendix B, lines 1408–1411). -/
theorem HFun_eq_ibp {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hη : 1 < η) :
    HFun d m η = (1 / ((d : ℝ) * m)) * Metric.unitSphereArea d ^ (m - 1) *
      thetaIntegral0 (d + 2) (1 / (m - 1) - 1) η * thetaIntegral0 d (1 / (m - 1)) η ^ (m - 2) := by
  rw [HFun_def, thetaIntegral1_eq_ibp hd (1 / (m - 1)) hη,
    ← show ((1 - m) / m) * (-(1 / (m - 1)) / (d : ℝ)) = 1 / ((d : ℝ) * m) by
      field_simp [(Nat.cast_pos.mpr hd).ne', hm₀.ne', (sub_neg.mpr hm₁).ne]; ring]; ring

private lemma hasDerivAt_param_theta (p : ℝ) {η : ℝ} (hη : 1 < η) {w : ℝ → ℝ} (hw : Continuous w) :
    HasDerivAt (fun t : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi, (t - Real.cos θ) ^ p * w θ)
      (∫ θ in (0 : ℝ)..Real.pi, p * (η - Real.cos θ) ^ (p - 1) * w θ) η := by
  let a := (1 + η) / 2; have ha1 : 1 < a := by dsimp only [a]; linarith
  have hmem : Ioo a (η + 1) ∈ 𝓝 η := Ioo_mem_nhds (by dsimp only [a]; linarith) (by linarith)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := (0 : ℝ)) (b := Real.pi) (F := fun t θ ↦ (t - Real.cos θ) ^ p * w θ)
    (F' := fun t θ ↦ p * (t - Real.cos θ) ^ (p - 1) * w θ) (x₀ := η) (s := Ioo a (η + 1))
    (bound := fun θ ↦ |p| * max ((a - 1) ^ (p - 1)) ((η + 2) ^ (p - 1)) * ‖w θ‖) hmem
    (eventually_of_mem hmem fun t ht ↦ (((continuous_const.sub Real.continuous_cos).rpow_const
      fun θ ↦ Or.inl (eta_sub_cos_pos (ha1.trans ht.1) θ).ne').mul hw).aestronglyMeasurable)
    ((((continuous_const.sub Real.continuous_cos).rpow_const fun θ ↦
      Or.inl (eta_sub_cos_pos hη θ).ne').mul hw).intervalIntegrable 0 Real.pi)
    (((continuous_const.mul ((continuous_const.sub Real.continuous_cos).rpow_const fun θ ↦
      Or.inl (eta_sub_cos_pos hη θ).ne')).mul hw).aestronglyMeasurable)
    (Eventually.of_forall fun θ _ t ht ↦ by
      have hlow : a - 1 ≤ t - Real.cos θ := by linarith [ht.1, Real.cos_le_one θ]
      rw [norm_mul, norm_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rpow_le_max_ep (by linarith)
        hlow (by linarith [ht.2, Real.neg_one_le_cos θ])) (abs_nonneg p)) (norm_nonneg _))
    ((continuous_const.mul hw.norm).intervalIntegrable 0 Real.pi)
    (Eventually.of_forall fun θ _ t ht ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x - Real.cos θ) 1 t := (hasDerivAt_id t).sub_const _
      have h2 := ((Real.hasDerivAt_rpow_const (p := p)
        (Or.inl (eta_sub_cos_pos (ha1.trans ht.1) θ).ne')).comp t h1).mul_const (w θ)
      exact h2.congr_deriv (by ring))).2

/-- Exact derivative of `η ↦ thetaIntegral0 d p η` for `η > 1`. -/
theorem hasDerivAt_thetaIntegral0 (d : ℕ) (p : ℝ) {η : ℝ} (hη : 1 < η) :
    HasDerivAt (thetaIntegral0 d p) (p * thetaIntegral0 d (p - 1) η) η := by
  refine (hasDerivAt_param_theta p hη (w := fun θ ↦ Real.sin θ ^ (d - 1))
    (by fun_prop)).congr_deriv ?_
  rw [thetaIntegral0_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Exact derivative of `η ↦ thetaIntegral1 d p η` for `η > 1`. -/
theorem hasDerivAt_thetaIntegral1 (d : ℕ) (p : ℝ) {η : ℝ} (hη : 1 < η) :
    HasDerivAt (thetaIntegral1 d p) (p * thetaIntegral1 d (p - 1) η) η := by
  refine ((hasDerivAt_param_theta p hη (w := fun θ ↦ Real.sin θ ^ (d - 1) * Real.cos θ)
    (by fun_prop)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
      intervalIntegral.integral_congr fun _ _ ↦ by ring)).congr_deriv ?_
  rw [thetaIntegral1_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Exact derivative of `η ↦ sFun d m η` for `η > 1`. -/
theorem hasDerivAt_sFun (d : ℕ) (m : ℝ) {η : ℝ} (hη : 1 < η) :
    HasDerivAt (sFun d m)
      (((1 / (m - 1)) * thetaIntegral1 d (1 / (m - 1) - 1) η * thetaIntegral0 d (1 / (m - 1)) η -
        thetaIntegral1 d (1 / (m - 1)) η * ((1 / (m - 1)) * thetaIntegral0 d (1 / (m - 1) - 1) η)) /
        thetaIntegral0 d (1 / (m - 1)) η ^ 2) η :=
  (hasDerivAt_thetaIntegral1 d (1 / (m - 1)) hη).div
    (hasDerivAt_thetaIntegral0 d (1 / (m - 1)) hη) (thetaIntegral0_pos d (1 / (m - 1)) hη).ne'

/-- Strict negativity of `deriv (sFun d m) η` for `m < 1` and `η > 1`, via the positive variance
of `cos θ` under the weighted measure `(η - cos θ)^{p - 1} sin^{d - 1} θ dθ`. -/
theorem deriv_sFun_neg (d : ℕ) {m η : ℝ} (hm₁ : m < 1) (hη : 1 < η) :
    deriv (sFun d m) η < 0 := by
  set p := 1 / (m - 1); have hp : p < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
  rw [(hasDerivAt_sFun d m hη).deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (thetaIntegral0_pos d p hη))
  let A := thetaIntegral0 d (p - 1) η; let B := thetaIntegral1 d (p - 1) η
  let C := ∫ θ in (0 : ℝ)..Real.pi, (η - Real.cos θ) ^ (p - 1) * Real.sin θ ^ (d - 1) *
    Real.cos θ ^ 2
  have hA : 0 < A := thetaIntegral0_pos d (p - 1) hη
  have hcsq : IntervalIntegrable (fun θ : ℝ ↦ (η - Real.cos θ) ^ (p - 1) *
      Real.sin θ ^ (d - 1) * Real.cos θ ^ 2) volume 0 Real.pi :=
    ((cont_t0 d (p - 1) hη).mul (by fun_prop)).intervalIntegrable 0 Real.pi
  have hstep : ∀ θ, (η - Real.cos θ) ^ p = (η - Real.cos θ) ^ (p - 1) * (η - Real.cos θ) := fun θ ↦
    by simpa [sub_add_cancel] using Real.rpow_add_one (eta_sub_cos_pos hη θ).ne' (p - 1)
  have hI₀ : thetaIntegral0 d p η = η * A - B := by
    rw [thetaIntegral0_def]; dsimp only [A, B]; rw [thetaIntegral0_def, thetaIntegral1_def,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        ((ii_t0 d (p - 1) hη 0 Real.pi).const_mul η) (ii_t1 d (p - 1) hη 0 Real.pi)]
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [hstep θ]; ring
  have hI₁ : thetaIntegral1 d p η = η * B - C := by
    rw [thetaIntegral1_def]; dsimp only [B, C]; rw [thetaIntegral1_def,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        ((ii_t1 d (p - 1) hη 0 Real.pi).const_mul η) hcsq]
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [hstep θ]; ring
  rw [show p * thetaIntegral1 d (p - 1) η * thetaIntegral0 d p η -
      thetaIntegral1 d p η * (p * thetaIntegral0 d (p - 1) η) = p * (C * A - B ^ 2) by
    change p * B * thetaIntegral0 d p η - thetaIntegral1 d p η * (p * A) = _; rw [hI₀, hI₁]; ring]
  refine mul_neg_of_neg_of_pos hp ?_
  let c := B / A
  let g := fun θ : ℝ ↦ (η - Real.cos θ) ^ (p - 1) * Real.sin θ ^ (d - 1) * (Real.cos θ - c) ^ 2
  have hvar : 0 < ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    have hgnn : 0 ≤ᵐ[volume.restrict (uIoc (0 : ℝ) Real.pi)] g := by
      rw [EventuallyLE, uIoc_of_le Real.pi_pos.le]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦
        mul_nonneg (t0_nn hη ⟨hθ.1.le, hθ.2⟩) (sq_nonneg _)
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hgnn (((cont_t0 d (p - 1) hη).mul
      ((Real.continuous_cos.sub continuous_const).pow 2)).intervalIntegrable 0 Real.pi)]
    refine ⟨Real.pi_pos, ?_⟩
    rcases le_or_gt c 0 with hc | hc
    · refine ((Measure.measure_Ioo_pos volume).mpr (half_pos Real.pi_pos)).trans_le (measure_mono
        fun θ hθ ↦ ⟨Function.mem_support.mpr (mul_pos (mul_pos (Real.rpow_pos_of_pos
          (eta_sub_cos_pos hη θ) _) (pow_pos (sin_pos_Ioo
            ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩) _)) (sq_pos_of_pos (by
            linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩]))).ne',
          hθ.1, by linarith [hθ.2, Real.pi_pos]⟩)
    · refine ((Measure.measure_Ioo_pos (a := Real.pi / 2) (b := Real.pi) volume).mpr
        (by linarith [Real.pi_pos])).trans_le (measure_mono fun θ hθ ↦ ?_)
      have h1 := Real.cos_pos_of_mem_Ioo (x := Real.pi - θ)
        ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩
      rw [Real.cos_pi_sub] at h1
      exact ⟨Function.mem_support.mpr (mul_pos (mul_pos (Real.rpow_pos_of_pos
        (eta_sub_cos_pos hη θ) _) (pow_pos (sin_pos_Ioo
          ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩) _)) (sq_pos_of_ne_zero (by linarith))).ne',
        by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
  have heq : ∫ θ in (0 : ℝ)..Real.pi, g θ = C - 2 * c * B + c ^ 2 * A := by
    rw [intervalIntegral.integral_congr (g := fun θ ↦
        ((η - Real.cos θ) ^ (p - 1) * Real.sin θ ^ (d - 1) * Real.cos θ ^ 2 -
          (2 * c) * ((η - Real.cos θ) ^ (p - 1) * Real.sin θ ^ (d - 1) * Real.cos θ)) +
          c ^ 2 * ((η - Real.cos θ) ^ (p - 1) * Real.sin θ ^ (d - 1)))
        (fun _ _ ↦ by dsimp only [g]; ring),
      intervalIntegral.integral_add (hcsq.sub ((ii_t1 d (p - 1) hη 0 Real.pi).const_mul _))
        ((ii_t0 d (p - 1) hη 0 Real.pi).const_mul _),
      intervalIntegral.integral_sub hcsq ((ii_t1 d (p - 1) hη 0 Real.pi).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; rfl
  rw [heq] at hvar
  rw [show C * A - B ^ 2 = (C - 2 * c * B + c ^ 2 * A) * A by
    dsimp only [c]; field_simp [hA.ne']; ring]
  exact mul_pos hvar hA

/-- Strict antitone monotonicity of `sFun d m` on `(1, ∞)` for `m < 1`. -/
theorem sFun_strictAntiOn_Ioi (d : ℕ) {m : ℝ} (hm₁ : m < 1) :
    StrictAntiOn (sFun d m) (Ioi 1) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 1)
    (fun _ hη ↦ (hasDerivAt_sFun d m hη).differentiableAt.continuousAt.continuousWithinAt)
    (fun _ hη ↦ deriv_sFun_neg d hm₁ (by simpa [interior_Ioi] using hη))

/-- Exact derivative of `HFun d m` for `0 < m < 1`, `η > 1` (`\eqref{eqn:HpoverH}`). -/
theorem hasDerivAt_HFun (d : ℕ) {m η : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hη : 1 < η) :
    HasDerivAt (HFun d m)
      (HFun d m η * ((1 / (m - 1)) *
          (thetaIntegral1 d (1 / (m - 1) - 1) η / thetaIntegral1 d (1 / (m - 1)) η) +
        ((m - 2) / (m - 1)) *
          (thetaIntegral0 d (1 / (m - 1) - 1) η / thetaIntegral0 d (1 / (m - 1)) η))) η := by
  set p := 1 / (m - 1); have hI₀ := thetaIntegral0_pos d p hη
  have hI₁ : thetaIntegral1 d p η ≠ 0 :=
    (thetaIntegral1_pos d (div_neg_of_pos_of_neg one_pos (show m - 1 < 0 by linarith)) hη).ne'
  refine ((((hasDerivAt_thetaIntegral1 d p hη).mul ((Real.hasDerivAt_rpow_const (p := m - 2)
    (Or.inl hI₀.ne')).comp η (hasDerivAt_thetaIntegral0 d p hη))).const_mul (((1 - m) / m) *
      Metric.unitSphereArea d ^ (m - 1))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp only [HFun_def, Pi.mul_apply, comp_apply]; ring)).congr_deriv ?_
  have hpow : thetaIntegral0 d p η ^ (m - 2 - 1) =
      thetaIntegral0 d p η ^ (m - 2) / thetaIntegral0 d p η := by
    rw [eq_div_iff hI₀.ne', ← Real.rpow_add_one hI₀.ne']; congr 1; ring
  simp only [HFun_def, comp_apply, hpow]
  rw [show (m - 2) / (m - 1) = (m - 2) * p by dsimp only [p]; ring]
  change ((1 - m) / m * Metric.unitSphereArea d ^ (m - 1)) *
      (p * thetaIntegral1 d (p - 1) η * thetaIntegral0 d p η ^ (m - 2) + thetaIntegral1 d p η *
        ((m - 2) * (thetaIntegral0 d p η ^ (m - 2) / thetaIntegral0 d p η) *
          (p * thetaIntegral0 d (p - 1) η))) =
      ((1 - m) / m * Metric.unitSphereArea d ^ (m - 1) * thetaIntegral1 d p η *
        thetaIntegral0 d p η ^ (m - 2)) * (p * (thetaIntegral1 d (p - 1) η / thetaIntegral1 d p η) +
        ((m - 2) * p) * (thetaIntegral0 d (p - 1) η / thetaIntegral0 d p η))
  field_simp [hI₀.ne', hI₁, (by linarith : m - 1 ≠ 0), hm₀.ne']

/-- Sign-determining expression `mathcal{H}_1(η, m, d)` from Appendix B (`\eqref{eqn:H1}`). -/
def H1Expr (d : ℕ) (m η : ℝ) : ℝ :=
  thetaIntegral0 d (1 / (m - 1) - 1) η * thetaIntegral0 (d + 2) (1 / (m - 1) - 1) η -
    thetaIntegral0 (d + 2) (1 / (m - 1) - 2) η * thetaIntegral0 d (1 / (m - 1)) η
theorem H1Expr_def (d : ℕ) (m η : ℝ) : H1Expr d m η =
    thetaIntegral0 d (1 / (m - 1) - 1) η * thetaIntegral0 (d + 2) (1 / (m - 1) - 1) η -
      thetaIntegral0 (d + 2) (1 / (m - 1) - 2) η * thetaIntegral0 d (1 / (m - 1)) η := by rfl

/-- Exact reduction of `H'(η)` to `H1Expr` (Appendix B, lines 1413–1430). -/
theorem deriv_HFun_eq_mul_H1Expr {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (hη : 1 < η) :
    deriv (HFun d m) η = HFun d m η * ((m - 2) / (m - 1)) * H1Expr d m η /
      (thetaIntegral0 (d + 2) (1 / (m - 1) - 1) η * thetaIntegral0 d (1 / (m - 1)) η) := by
  set p := 1 / (m - 1)
  have hI₀ := thetaIntegral0_pos d p hη; have hId2 := thetaIntegral0_pos (d + 2) (p - 1) hη
  have hderiv : HasDerivAt (HFun d m) _ η :=
    (((hasDerivAt_thetaIntegral0 (d + 2) (p - 1) hη).mul
      ((Real.hasDerivAt_rpow_const (p := m - 2) (Or.inl hI₀.ne')).comp η
        (hasDerivAt_thetaIntegral0 d p hη))).const_mul ((1 / ((d : ℝ) * m)) *
      Metric.unitSphereArea d ^ (m - 1))).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hη) fun _ ht ↦ by
        simp only [Pi.mul_apply, comp_apply]; rw [HFun_eq_ibp hd hm₀ hm₁ ht]; ring)
  rw [hderiv.deriv, HFun_eq_ibp hd hm₀ hm₁ hη, H1Expr_def]; simp only [comp_apply]
  rw [show thetaIntegral0 d p η ^ (m - 2 - 1) = thetaIntegral0 d p η ^ (m - 2) /
      thetaIntegral0 d p η by rw [eq_div_iff hI₀.ne', ← Real.rpow_add_one hI₀.ne']; congr 1; ring,
    show p - 1 - 1 = p - 2 by ring]
  set I0 := thetaIntegral0 d p η; set I0' := thetaIntegral0 d (p - 1) η
  set J1 := thetaIntegral0 (d + 2) (p - 1) η; set J2 := thetaIntegral0 (d + 2) (p - 2) η
  set K := (1 / ((d : ℝ) * m)) * Metric.unitSphereArea d ^ (m - 1) * I0 ^ (m - 2)
  have hm1 : m - 1 ≠ 0 := by linarith
  rw [show (1 / ((d : ℝ) * m)) * Metric.unitSphereArea d ^ (m - 1) * ((p - 1) * J2 * I0 ^ (m - 2) +
        J1 * ((m - 2) * (I0 ^ (m - 2) / I0) * (p * I0'))) =
        K * ((p - 1) * J2 + (m - 2) * p * J1 * I0' / I0) by dsimp only [K]; ring,
    show (1 / ((d : ℝ) * m)) * Metric.unitSphereArea d ^ (m - 1) * J1 * I0 ^ (m - 2) *
        ((m - 2) / (m - 1)) * (I0' * J1 - J2 * I0) / (J1 * I0) =
        K * ((m - 2) / (m - 1)) * (I0' * J1 - J2 * I0) / I0 by
        dsimp only [K]; field_simp [hI₀.ne', hId2.ne'],
    show p - 1 = -((m - 2) / (m - 1)) by dsimp only [p]; field_simp [hm1]; ring,
    show (m - 2) * p = (m - 2) / (m - 1) by dsimp only [p]; ring]
  field_simp [hI₀.ne']; ring

/-! ### Asymptotic limits as `η → +∞` (Lemma 3.2, Remark 3.2, Appendix C) -/

/-- Zonal second-moment identity
`∫_0^π sin^{d - 1} θ cos² θ dθ = (1 / (d + 1)) ∫_0^π sin^{d - 1} θ dθ` for `d ≥ 1`. -/
theorem integral_sin_pow_mul_cos_sq {d : ℕ} (hd : 1 ≤ d) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) * Real.cos θ ^ 2 =
      (1 / ((d : ℝ) + 1)) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) := by
  let z : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    ⟨EuclideanSpace.single (0 : Fin (d + 1)) 1, by simp⟩
  have h1 := integral_comp_inner_toSphere_of_continuousOn hd z (φ := fun t ↦ t ^ 2)
    (continuous_pow 2).continuousOn
  have h2 := integral_inner_mul_inner_toSphere d (z : EuclideanSpace ℝ (Fin (d + 1)))
    (z : EuclideanSpace ℝ (Fin (d + 1)))
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow, mul_one] at h2
  have hsq : ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      inner ℝ (z : EuclideanSpace ℝ (Fin (d + 1))) (x : EuclideanSpace ℝ (Fin (d + 1))) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere =
      TauCeti.roundSphereVolume d / ((d : ℝ) + 1) := by simpa only [sq] using h2
  rw [hsq, roundSphereVolume_eq_unitSphereArea_mul_integral_sin_pow hd] at h1
  rw [show ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) * Real.cos θ ^ 2 =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 * Real.sin θ ^ (d - 1) from
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _]
  apply mul_left_cancel₀ (Metric.unitSphereArea_pos hd).ne'; rw [← h1]; ring

private lemma integral_sin_pow_pos (d : ℕ) : 0 < ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((by fun_prop : Continuous fun θ : ℝ ↦ Real.sin θ ^ (d - 1)).intervalIntegrable 0 Real.pi)
    (fun _ hθ ↦ pow_pos (sin_pos_Ioo hθ) _) Real.pi_pos

private lemma tendsto_scaled_thetaIntegral0_atTop (d : ℕ) (p : ℝ) :
    Tendsto (fun η : ℝ ↦ η ^ (-p) * thetaIntegral0 d p η) atTop
      (𝓝 (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1))) := by
  have hrew : ∀ᶠ η : ℝ in atTop, η ^ (-p) * thetaIntegral0 d p η =
      ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ / η) ^ p * Real.sin θ ^ (d - 1) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with η hη
    have hη0 : 0 < η := by linarith
    rw [thetaIntegral0_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have h1 : 0 < 1 - Real.cos θ / η := by
      linarith [div_le_div_of_nonneg_right (Real.cos_le_one θ) hη0.le, (div_lt_one hη0).mpr hη]
    rw [show η - Real.cos θ = η * (1 - Real.cos θ / η) by field_simp [hη0.ne'],
      Real.mul_rpow hη0.le h1.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hη0, neg_add_cancel,
      Real.rpow_zero, one_mul]
  refine (tendsto_congr' hrew).mpr ?_
  have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := fun η θ ↦ (1 - Real.cos θ / η) ^ p * Real.sin θ ^ (d - 1))
    (f := fun θ ↦ (1 : ℝ) ^ p * Real.sin θ ^ (d - 1)) (a := (0 : ℝ)) (b := Real.pi)
    (bound := fun _ ↦ max ((1 / 2 : ℝ) ^ p) ((3 / 2 : ℝ) ^ p))
    (eventually_of_mem (Ioi_mem_atTop (2 : ℝ)) fun η hη ↦
      (((continuous_const.sub (Real.continuous_cos.div_const η)).rpow_const fun θ ↦ Or.inl (by
        have : Real.cos θ / η ≤ 1 / 2 := (div_le_div_iff₀ (by linarith [mem_Ioi.mp hη])
          two_pos).mpr (by linarith [Real.cos_le_one θ, mem_Ioi.mp hη])
        change (1 : ℝ) - Real.cos θ / η ≠ 0; linarith)).mul (by fun_prop)).aestronglyMeasurable)
    (eventually_of_mem (Ioi_mem_atTop (2 : ℝ)) fun η hη ↦ Eventually.of_forall fun θ _ ↦ by
      have hη2 : (2 : ℝ) < η := mem_Ioi.mp hη
      have h1 : Real.cos θ / η ≤ 1 / 2 := (div_le_div_iff₀ (by linarith) two_pos).mpr
        (by linarith [Real.cos_le_one θ])
      have h2 : (-1 : ℝ) / 2 ≤ Real.cos θ / η := (div_le_div_iff₀ two_pos (by linarith)).mpr
        (by linarith [Real.neg_one_le_cos θ])
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.norm_eq_abs,
        abs_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ))
        (Real.rpow_nonneg (by linarith) _)).trans (by
          simpa using rpow_le_max_ep (by positivity) (by linarith : (1 / 2 : ℝ) ≤
            1 - Real.cos θ / η) (by linarith : 1 - Real.cos θ / η ≤ 3 / 2)))
    intervalIntegrable_const (Eventually.of_forall fun θ _ ↦ by
      have h1 : Tendsto (fun η : ℝ ↦ 1 - Real.cos θ / η) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at h1; exact (h1.rpow_const (Or.inl one_ne_zero)).mul tendsto_const_nhds)
  simpa only [Real.one_rpow, one_mul] using hlim

private lemma tendsto_scaled_thetaIntegral1_atTop {d : ℕ} (hd : 1 ≤ d) (p : ℝ) :
    Tendsto (fun η : ℝ ↦ η ^ (1 - p) * thetaIntegral1 d p η) atTop
      (𝓝 ((-p / ((d : ℝ) + 1)) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1))) := by
  have hrew : ∀ᶠ η : ℝ in atTop, η ^ (1 - p) * thetaIntegral1 d p η =
      (-p / (d : ℝ)) * (η ^ (-(p - 1)) * thetaIntegral0 (d + 2) (p - 1) η) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with η hη
    rw [thetaIntegral1_eq_ibp hd p hη, show -(p - 1) = 1 - p by ring]; ring
  refine (tendsto_congr' hrew).mpr ?_
  have hsin : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d + 2 - 1) =
      ((d : ℝ) / ((d : ℝ) + 1)) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) := by
    rw [intervalIntegral.integral_congr (g := fun θ ↦ Real.sin θ ^ (d - 1) -
        Real.sin θ ^ (d - 1) * Real.cos θ ^ 2) (fun θ _ ↦ by
          rw [show d + 2 - 1 = d - 1 + 2 by omega, pow_add,
            show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]; ring),
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun θ : ℝ ↦ Real.sin θ ^ (d - 1)).intervalIntegrable 0 Real.pi)
        ((by fun_prop : Continuous fun θ : ℝ ↦
          Real.sin θ ^ (d - 1) * Real.cos θ ^ 2).intervalIntegrable 0 Real.pi),
      integral_sin_pow_mul_cos_sq hd]
    field_simp [(by positivity : (d : ℝ) + 1 ≠ 0)]; ring
  have hlim := (tendsto_scaled_thetaIntegral0_atTop (d + 2) (p - 1)).const_mul (-p / (d : ℝ))
  rwa [hsin, show (-p / (d : ℝ)) * (((d : ℝ) / ((d : ℝ) + 1)) *
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1)) =
      (-p / ((d : ℝ) + 1)) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) by
    field_simp [(Nat.cast_pos.mpr hd).ne']] at hlim

/-- Lemma 3.2 (`\label{lem:Hlim}`, Appendix C): `lim_{η → ∞} H(η) = κ₁⁻¹`. -/
theorem tendsto_HFun_atTop {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) :
    Tendsto (HFun d m) atTop (𝓝 (kappa1 d m)⁻¹) := by
  set p := 1 / (m - 1); have hm1_ne : m - 1 ≠ 0 := by linarith
  have hrew : ∀ᶠ η : ℝ in atTop, HFun d m η =
      (((1 - m) / m) * Metric.unitSphereArea d ^ (m - 1)) * (η ^ (1 - p) * thetaIntegral1 d p η) *
        (η ^ (-p) * thetaIntegral0 d p η) ^ (m - 2) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with η hη
    have hη0 : 0 < η := by linarith
    rw [HFun_def, Real.mul_rpow (Real.rpow_nonneg hη0.le _) (thetaIntegral0_pos d p hη).le,
      ← Real.rpow_mul hη0.le]
    have hexp : η ^ (1 - p) * η ^ (-p * (m - 2)) = 1 := by
      rw [← Real.rpow_add hη0, show 1 - p + -p * (m - 2) = 0 by
        dsimp only [p]; field_simp [hm1_ne]; ring, Real.rpow_zero]
    rw [show (((1 - m) / m) * Metric.unitSphereArea d ^ (m - 1)) *
        (η ^ (1 - p) * thetaIntegral1 d p η) * (η ^ (-p * (m - 2)) *
          thetaIntegral0 d p η ^ (m - 2)) = ((1 - m) / m) * Metric.unitSphereArea d ^ (m - 1) *
          (η ^ (1 - p) * η ^ (-p * (m - 2))) * thetaIntegral1 d p η *
          thetaIntegral0 d p η ^ (m - 2) by ring, hexp, mul_one]
  refine (tendsto_congr' hrew).mpr ?_
  set J := ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1); have hJ : 0 < J := integral_sin_pow_pos d
  have hlim := ((tendsto_scaled_thetaIntegral1_atTop hd p).const_mul (((1 - m) / m) *
    Metric.unitSphereArea d ^ (m - 1))).mul ((tendsto_scaled_thetaIntegral0_atTop d p).rpow_const
    (p := m - 2) (Or.inl hJ.ne'))
  have hval : (((1 - m) / m) * Metric.unitSphereArea d ^ (m - 1)) * ((-p / ((d : ℝ) + 1)) * J) *
      J ^ (m - 2) = (kappa1 d m)⁻¹ := by
    rw [kappa1_def, inv_div, show (((1 - m) / m) * Metric.unitSphereArea d ^ (m - 1)) *
        ((-p / ((d : ℝ) + 1)) * J) * J ^ (m - 2) = (((1 - m) / m) * (-p / ((d : ℝ) + 1))) *
          (Metric.unitSphereArea d ^ (m - 1) * (J * J ^ (m - 2))) by ring, rpow_mul_sub_two hJ,
      ← Real.mul_rpow (Metric.unitSphereArea_pos hd).le hJ.le,
      ← roundSphereVolume_eq_unitSphereArea_mul_integral_sin_pow hd]
    dsimp only [p]; field_simp [hm₀.ne', hm1_ne, (by positivity : (d : ℝ) + 1 ≠ 0)]; ring
  rwa [hval] at hlim

/-- Corollary of Lemma 3.2: `lim_{η → ∞} H(η)⁻¹ = κ₁`. -/
theorem tendsto_HFun_inv_atTop {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) :
    Tendsto (fun η : ℝ ↦ (HFun d m η)⁻¹) atTop (𝓝 (kappa1 d m)) := by
  simpa only [inv_inv] using
    (tendsto_HFun_atTop hd hm₀ hm₁).inv₀ (inv_ne_zero (kappa1_pos d hm₀).ne')

private lemma tendsto_mul_sFun_atTop {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₁ : m < 1) :
    Tendsto (fun η : ℝ ↦ η * sFun d m η) atTop (𝓝 (1 / ((1 - m) * ((d : ℝ) + 1)))) := by
  set p := 1 / (m - 1)
  have hrew : ∀ᶠ η : ℝ in atTop, η * sFun d m η =
      (η ^ (1 - p) * thetaIntegral1 d p η) / (η ^ (-p) * thetaIntegral0 d p η) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with η hη
    have hη0 : 0 < η := by linarith
    rw [sFun_def, show η ^ (1 - p) = η * η ^ (-p) by
        rw [sub_eq_add_neg, Real.rpow_add hη0, Real.rpow_one],
      mul_assoc, mul_div_assoc, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hη0 _).ne']
  refine (tendsto_congr' hrew).mpr ?_
  have hJ := integral_sin_pow_pos d
  have hlim := (tendsto_scaled_thetaIntegral1_atTop hd p).div
    (tendsto_scaled_thetaIntegral0_atTop d p) hJ.ne'
  rwa [mul_div_cancel_right₀ _ hJ.ne', show -p / ((d : ℝ) + 1) = 1 / ((1 - m) * ((d : ℝ) + 1)) by
    dsimp only [p]; field_simp [(by linarith : m - 1 ≠ 0), (by linarith : 1 - m ≠ 0),
      (by positivity : (d : ℝ) + 1 ≠ 0)]; ring] at hlim

/-- Remark 3.2: `lim_{η → ∞} s(η) = 0`. -/
theorem tendsto_sFun_atTop {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₁ : m < 1) :
    Tendsto (sFun d m) atTop (𝓝 0) :=
  (tendsto_congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
                      change sFun d m η = η * sFun d m η / η; field_simp [hη.ne'])).mpr
    ((tendsto_mul_sFun_atTop hd hm₁).div_atTop tendsto_id)

/-- Remark 3.2: `lim_{η → ∞} (-H(η)⁻¹ s(η) η) = λ_uni`. -/
theorem tendsto_lambda_atTop {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) :
    Tendsto (fun η : ℝ ↦ -(HFun d m η)⁻¹ * sFun d m η * η) atTop (𝓝 (lambdaUni d m)) := by
  rw [show (fun η : ℝ ↦ -(HFun d m η)⁻¹ * sFun d m η * η) =
      fun η : ℝ ↦ -((HFun d m η)⁻¹ * (η * sFun d m η)) by ext η; ring]
  have hlim := ((tendsto_HFun_inv_atTop hd hm₀ hm₁).mul (tendsto_mul_sFun_atTop hd hm₁)).neg
  rwa [show -(kappa1 d m * (1 / ((1 - m) * ((d : ℝ) + 1)))) = lambdaUni d m by
    rw [kappa1_def, lambdaUni_def, div_eq_mul_inv (m * ((d : ℝ) + 1)),
      rpow_inv_sub_one (TauCeti.roundSphereVolume_pos d)]
    field_simp [(by linarith : m - 1 ≠ 0), (by linarith : 1 - m ≠ 0),
      (by positivity : (d : ℝ) + 1 ≠ 0)]; ring] at hlim

/-! ### Limits and continuity as `η ↘ 1` -/

/-- Divergence of `thetaIntegral0 d (1 / (m - 1)) η → +∞` as `η ↘ 1` in the singular regime
`1 - 2 / d ≤ m < 1`. -/
theorem tendsto_thetaIntegral0_nhdsGT_one_atTop {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₁ : m < 1)
    (hm_ge : 1 - 2 / (d : ℝ) ≤ m) :
    Tendsto (thetaIntegral0 d (1 / (m - 1))) (𝓝[>] 1) atTop := by
  set p := 1 / (m - 1); have hp : p < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
  have htop : ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal ((1 - Real.cos θ) ^ p * Real.sin θ ^ (d - 1)) = ⊤ := by
    by_contra hlt
    have hnot : ¬ IntegrableOn (fun θ : ℝ ↦ (1 - Real.cos θ) ^ p * Real.sin θ ^ (d - 1))
        (Ioo 0 Real.pi) := by
      rw [integrableOn_one_sub_cos_rpow_mul_sin_pow_iff hd]
      have hp_le : p ≤ -(d : ℝ) / 2 := by
        rw [div_le_iff_of_neg (by linarith : m - 1 < 0)]
        linarith [(le_div_iff₀ (Nat.cast_pos.mpr hd)).mp (by linarith : 1 - m ≤ 2 / (d : ℝ))]
      linarith
    refine hnot ⟨(((continuous_const.sub Real.continuous_cos).measurable.pow_const p).mul
      (by fun_prop : Measurable fun θ : ℝ ↦ Real.sin θ ^ (d - 1))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr_ae (((ae_restrict_mem measurableSet_Ioo).mono
      fun θ hθ ↦ mul_nonneg (Real.rpow_nonneg (by linarith [Real.cos_le_one θ]) _)
        (pow_nonneg (sin_pos_Ioo hθ).le _)).mono fun _ hθ ↦ Real.eNorm_eq_ofReal hθ)]
    exact lt_top_iff_ne_top.mpr hlt
  let u : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  have hu_gt : ∀ n, 1 < u n := fun n ↦ by
    dsimp only [u]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hu_lim : Tendsto u atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hlim0 : Tendsto (fun n : ℕ ↦ ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal ((u n - Real.cos θ) ^ p * Real.sin θ ^ (d - 1))) atTop (𝓝 ⊤) := by
    rw [← htop]
    exact lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (ENNReal.continuous_ofReal.comp (cont_t0 d p (hu_gt n))).measurable.aemeasurable)
      ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ a b hab ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (eta_sub_cos_pos (hu_gt b) θ)
          (sub_le_sub_right (by dsimp only [u]; gcongr) _) hp.le)
          (pow_nonneg (sin_pos_Ioo hθ).le _)))
      ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ ↦
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((hu_lim.sub
          tendsto_const_nhds).rpow_const (Or.inl (one_sub_cos_pos_Ioo hθ).ne')).mul
          tendsto_const_nhds))
  have hlint : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (thetaIntegral0 d p (u n))) atTop (𝓝 ⊤) :=
    hlim0.congr fun n ↦ by
      rw [thetaIntegral0_def, intervalIntegral.integral_of_le Real.pi_pos.le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp
            (ii_t0 d p (hu_gt n) 0 Real.pi))
          ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ ↦
            t0_nn (hu_gt n) ⟨hθ.1.le, hθ.2.le⟩)]
  rw [Filter.tendsto_atTop]; intro M
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlint.eventually (Ioi_mem_nhds
    (ENNReal.ofReal_lt_top (r := max M 0 + 1))))
  have hMN : M < thetaIntegral0 d p (u N) := by
    have := (ENNReal.ofReal_lt_ofReal_iff (thetaIntegral0_pos d p (hu_gt N))).mp (hN N le_rfl)
    linarith [le_max_left M 0]
  filter_upwards [Ioo_mem_nhdsGT (hu_gt N)] with η hη
  exact hMN.le.trans (intervalIntegral.integral_mono_on Real.pi_pos.le
    (ii_t0 d p (hu_gt N) 0 Real.pi) (ii_t0 d p hη.1 0 Real.pi) fun θ hθ ↦
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (eta_sub_cos_pos hη.1 θ)
      (sub_le_sub_right hη.2.le _) hp.le) (pow_nonneg (Real.sin_nonneg_of_mem_Icc hθ) _))

/-- Vanishing of `HFun d m η → 0` as `η ↘ 1` for `d ≥ 1`, `0 < m < 1`, `1 - 2 / d ≤ m`. -/
theorem tendsto_HFun_nhdsGT_one_zero {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (hm_ge : 1 - 2 / (d : ℝ) ≤ m) :
    Tendsto (HFun d m) (𝓝[>] 1) (𝓝 0) := by
  let C := ((1 - m) / m) * Metric.unitSphereArea d ^ (m - 1)
  have hC : 0 < C := mul_pos (div_pos (sub_pos.mpr hm₁) hm₀)
    (Real.rpow_pos_of_pos (Metric.unitSphereArea_pos hd) _)
  have hpow0 : Tendsto (fun η : ℝ ↦ C * thetaIntegral0 d (1 / (m - 1)) η ^ (m - 1))
      (𝓝[>] 1) (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (show 0 < 1 - m by linarith)).comp
      (tendsto_thetaIntegral0_nhdsGT_one_atTop hd hm₁ hm_ge)).const_mul C
    rw [mul_zero] at h1
    exact h1.congr fun _ ↦ by simp only [comp_apply]; congr 2; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow0
    (eventually_of_mem self_mem_nhdsWithin fun _ hη ↦ (HFun_pos hd hm₀ hm₁ hη).le)
    (eventually_of_mem self_mem_nhdsWithin fun η hη ↦ ?_)
  have hI₀ := thetaIntegral0_pos d (1 / (m - 1)) hη
  have hI₁ := thetaIntegral1_lt_thetaIntegral0 d (1 / (m - 1)) hη
  rw [HFun_def]
  calc C * thetaIntegral1 d (1 / (m - 1)) η * thetaIntegral0 d (1 / (m - 1)) η ^ (m - 2)
      ≤ C * thetaIntegral0 d (1 / (m - 1)) η * thetaIntegral0 d (1 / (m - 1)) η ^ (m - 2) := by
        gcongr
    _ = C * thetaIntegral0 d (1 / (m - 1)) η ^ (m - 1) := by rw [mul_assoc, rpow_mul_sub_two hI₀]

/-- Limit `sFun d m η → 1` as `η ↘ 1` in the singular regime `1 - 2 / d ≤ m < 1`. -/
theorem tendsto_sFun_nhdsGT_one_one {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₁ : m < 1)
    (hm_ge : 1 - 2 / (d : ℝ) ≤ m) :
    Tendsto (sFun d m) (𝓝[>] 1) (𝓝 1) := by
  set p := 1 / (m - 1); have hp : p < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_cos.continuousAt (x := (0 : ℝ))) (ε / 2) (half_pos hε)
  set δ := min (r / 2) (Real.pi / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hr0) (half_pos Real.pi_pos)
  have hδpi : δ < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  have h1c_δ : 0 < 1 - Real.cos δ := one_sub_cos_pos_Ioo ⟨hδ0, hδpi⟩
  let M := 2 * (1 - Real.cos δ) ^ p * Real.pi
  filter_upwards [self_mem_nhdsWithin, (tendsto_thetaIntegral0_nhdsGT_one_atTop hd hm₁ hm_ge
    ).eventually (eventually_gt_atTop (2 * M / ε))] with η hη hI₀_gt
  have hη1 : 1 < η := mem_Ioi.mp hη; have hI₀ := thetaIntegral0_pos d p hη1
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (sFun_lt_one d m hη1)), neg_sub,
    show 1 - sFun d m η = (∫ θ in (0 : ℝ)..Real.pi,
      (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) * (1 - Real.cos θ)) / thetaIntegral0 d p η by
      rw [sFun_def, one_sub_div hI₀.ne', thetaIntegral0_def, thetaIntegral1_def,
        ← intervalIntegral.integral_sub (ii_t0 d p hη1 0 Real.pi) (ii_t1 d p hη1 0 Real.pi)]
      congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring, div_lt_iff₀ hI₀]
  have hcm : Continuous fun θ : ℝ ↦ (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) *
      (1 - Real.cos θ) := (cont_t0 d p hη1).mul (continuous_const.sub Real.continuous_cos)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcm.intervalIntegrable 0 δ)
    (hcm.intervalIntegrable δ Real.pi)]
  have hp1 : ∫ θ in (0 : ℝ)..δ, (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) * (1 - Real.cos θ) ≤
      (ε / 2) * thetaIntegral0 d p η := by
    calc _ ≤ ∫ θ in (0 : ℝ)..δ, (ε / 2) * ((η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1)) := by
          refine intervalIntegral.integral_mono_on hδ0.le (hcm.intervalIntegrable 0 δ)
            ((ii_t0 d p hη1 0 δ).const_mul (ε / 2)) fun θ hθ ↦ ?_
          have hle := hr (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ.1]
                             exact hθ.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr0)))
          rw [Real.cos_zero, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (by linarith [Real.cos_le_one θ])] at hle
          rw [mul_comm (ε / 2)]
          exact mul_le_mul_of_nonneg_left hle.le (t0_nn hη1 ⟨hθ.1, hθ.2.trans hδpi.le⟩)
      _ = (ε / 2) * ∫ θ in (0 : ℝ)..δ, (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (ε / 2) * thetaIntegral0 d p η := by
          gcongr; rw [thetaIntegral0_def, ← intervalIntegral.integral_add_adjacent_intervals
            (ii_t0 d p hη1 0 δ) (ii_t0 d p hη1 δ Real.pi)]
          have hnn : 0 ≤ ∫ θ in δ..Real.pi, (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) :=
            intervalIntegral.integral_nonneg hδpi.le fun _ hθ ↦
              t0_nn hη1 ⟨hδ0.le.trans hθ.1, hθ.2⟩
          linarith
  have hp2 : ∫ θ in δ..Real.pi, (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) *
      (1 - Real.cos θ) ≤ M := by
    calc _ ≤ ∫ _ in δ..Real.pi, 2 * (1 - Real.cos δ) ^ p := by
          refine intervalIntegral.integral_mono_on hδpi.le (hcm.intervalIntegrable δ Real.pi)
            (intervalIntegrable_const (μ := volume)) fun θ hθ ↦ ?_
          have hcos := Real.strictAntiOn_cos.antitoneOn ⟨hδ0.le, hδpi.le⟩ ⟨hδ0.le.trans hθ.1, hθ.2⟩
            hθ.1
          have hsn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hδ0.le.trans hθ.1, hθ.2⟩
          have hrp : 0 ≤ (1 - Real.cos δ) ^ p := Real.rpow_nonneg h1c_δ.le _
          calc (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) * (1 - Real.cos θ)
              ≤ (1 - Real.cos δ) ^ p * 1 * 2 := mul_le_mul (mul_le_mul
                (Real.rpow_le_rpow_of_nonpos h1c_δ (by linarith) hp.le)
                (pow_le_one₀ hsn (Real.sin_le_one θ)) (pow_nonneg hsn _) hrp)
                (by linarith [Real.neg_one_le_cos θ]) (by linarith [Real.cos_le_one θ])
                (mul_nonneg hrp zero_le_one)
            _ = 2 * (1 - Real.cos δ) ^ p := by ring
      _ = (Real.pi - δ) * (2 * (1 - Real.cos δ) ^ p) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ M := by dsimp only [M]; nlinarith [Real.rpow_pos_of_pos h1c_δ p]
  linarith [(div_lt_iff₀ hε).mp hI₀_gt]

private lemma continuousOn_param_Ici {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : -(d : ℝ) / 2 < p)
    (hp0 : p ≤ 0) {w : ℝ → ℝ} (hw : Continuous w) (hw_le : ∀ θ, |w θ| ≤ 1) :
    ContinuousOn (fun η : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi,
      (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) * w θ) (Ici 1) := by
  have hcont : ContinuousOn (fun η : ℝ ↦ ∫ θ in Ioc (0 : ℝ) Real.pi,
      (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) * w θ) (Ici 1) :=
    continuousOn_of_dominated (fun _ _ ↦
        ((((continuous_const.sub Real.continuous_cos).measurable.pow_const p).mul
          (by fun_prop : Measurable fun θ : ℝ ↦ Real.sin θ ^ (d - 1))).mul
          hw.measurable).aestronglyMeasurable)
      (fun η hη ↦ ((ae_restrict_mem measurableSet_Ioc).and
        ((volume.restrict (Ioc 0 Real.pi)).ae_ne Real.pi)).mono fun θ ⟨hθ, hne⟩ ↦ by
        have hθo : θ ∈ Ioo (0 : ℝ) Real.pi := ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
        have h1c := one_sub_cos_pos_Ioo hθo; have hη1 : 1 ≤ η := mem_Ici.mp hη
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
          Real.norm_of_nonneg (pow_nonneg (sin_pos_Ioo hθo).le _), Real.norm_eq_abs]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos h1c (by linarith) hp0) (pow_nonneg (sin_pos_Ioo hθo).le _))
            (hw_le θ) (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg h1c.le _)
              (pow_nonneg (sin_pos_Ioo hθo).le _))).trans_eq (mul_one _))
      ((intervalIntegrable_one_sub_cos_rpow_mul_sin_pow_iff hd).mpr hp).1
      (((ae_restrict_mem measurableSet_Ioc).and
        ((volume.restrict (Ioc 0 Real.pi)).ae_ne Real.pi)).mono fun θ ⟨hθ, hne⟩ ↦ by
        have h1c := one_sub_cos_pos_Ioo ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
        exact (((continuousOn_id.sub continuousOn_const).rpow_const fun η hη ↦ Or.inl (by
          change η - Real.cos θ ≠ 0; linarith [mem_Ici.mp hη])).mul continuousOn_const).mul
          continuousOn_const)
  simpa only [intervalIntegral.integral_of_le Real.pi_pos.le] using hcont

/-- Continuity of `thetaIntegral0 d (1 / (m - 1))` on `[1, ∞)` when `d ≥ 1`, `m < 1 - 2 / d`. -/
theorem continuousOn_thetaIntegral0_Ici {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    ContinuousOn (thetaIntegral0 d (1 / (m - 1))) (Ici 1) :=
  (continuousOn_param_Ici hd (neg_d2_lt_p hd hm)
    (div_neg_of_pos_of_neg one_pos (m_sub_one_neg hd hm)).le (w := fun _ ↦ (1 : ℝ)) continuous_const
    (fun _ ↦ by norm_num)).congr fun _ _ ↦ by rw [thetaIntegral0_def]; simp only [mul_one]

/-- Continuity of `thetaIntegral1 d (1 / (m - 1))` on `[1, ∞)` when `d ≥ 1`, `m < 1 - 2 / d`. -/
theorem continuousOn_thetaIntegral1_Ici {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    ContinuousOn (thetaIntegral1 d (1 / (m - 1))) (Ici 1) :=
  continuousOn_param_Ici hd (neg_d2_lt_p hd hm)
    (div_neg_of_pos_of_neg one_pos (m_sub_one_neg hd hm)).le Real.continuous_cos Real.abs_cos_le_one

/-- Continuity of `sFun d m` on `[1, ∞)` when `d ≥ 1`, `m < 1 - 2 / d`. -/
theorem continuousOn_sFun_Ici {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    ContinuousOn (sFun d m) (Ici 1) :=
  (continuousOn_thetaIntegral1_Ici hd hm).div (continuousOn_thetaIntegral0_Ici hd hm) fun _ hη ↦
    (eq_or_lt_of_le (mem_Ici.mp hη)).elim
      (fun h ↦ h ▸ (thetaIntegral0_one_pos hd (neg_d2_lt_p hd hm)).ne')
      (fun h ↦ (thetaIntegral0_pos d _ h).ne')

/-- Continuity of `HFun d m` on `[1, ∞)` when `d ≥ 1`, `m < 1 - 2 / d`. -/
theorem continuousOn_HFun_Ici {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    ContinuousOn (HFun d m) (Ici 1) :=
  (continuousOn_const.mul (continuousOn_thetaIntegral1_Ici hd hm)).mul
    ((continuousOn_thetaIntegral0_Ici hd hm).rpow_const fun _ hη ↦ Or.inl
      ((eq_or_lt_of_le (mem_Ici.mp hη)).elim
        (fun h ↦ h ▸ (thetaIntegral0_one_pos hd (neg_d2_lt_p hd hm)).ne')
        (fun h ↦ (thetaIntegral0_pos d _ h).ne')))

/-- Strict antitone monotonicity of `sFun d m` on `[1, ∞)` when `d ≥ 1`, `m < 1 - 2 / d`. -/
theorem sFun_strictAntiOn_Ici {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    StrictAntiOn (sFun d m) (Ici 1) :=
  strictAntiOn_of_deriv_neg (convex_Ici 1) (continuousOn_sFun_Ici hd hm) fun _ hη ↦
    deriv_sFun_neg d (by linarith [m_sub_one_neg hd hm]) (by simpa [interior_Ici] using hη)

/-! ### Explicit Gamma formula for `κ₂` and blow-up as `m ↗ 1 - 2 / d` (Remark 3.4, Appendix D) -/

private lemma roundSphereVolume_eq_unitSphereArea_mul_Gamma {d : ℕ} (hd : 1 ≤ d) :
    TauCeti.roundSphereVolume d = Metric.unitSphereArea d *
      (Real.Gamma (1 / 2) * Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [unitSphereArea_eq_roundSphereVolume_pred hd,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma d,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (d - 1),
    Nat.cast_sub hd, Nat.cast_one, sub_add_cancel, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow,
    show Real.pi ^ (((d : ℝ) + 1) / 2) = Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ (1 / 2 : ℝ) by
      rw [← Real.rpow_add Real.pi_pos]; congr 1; ring]
  field_simp [(Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2)).ne',
    (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < ((d : ℝ) + 1) / 2)).ne']

/-- Remark 3.4 & Appendix D: explicit Gamma
formula for `κ₂ = H(1)⁻¹` for `d ≥ 1`, `0 < m < 1 - 2 / d`. -/
theorem kappa2_eq_gammaFormula {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm : m < 1 - 2 / (d : ℝ)) :
    kappa2 d m = (m * (1 / (m - 1) + (d : ℝ))) /
        ((2 : ℝ) ^ (1 + ((d : ℝ) - 1) * (m - 1)) * TauCeti.roundSphereVolume d ^ (m - 1)) *
      (Real.Gamma (1 / 2) * Real.Gamma (1 / (m - 1) + (d : ℝ)) /
        (Real.Gamma (1 / (m - 1) + (d : ℝ) / 2) * Real.Gamma (((d : ℝ) + 1) / 2))) ^ (m - 1) := by
  set p := 1 / (m - 1); have hm1 := m_sub_one_neg hd hm; have hp := neg_d2_lt_p hd hm
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; have hpd : 0 < p + (d : ℝ) := by linarith
  have hGh : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGd2 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGd12 : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGpd2 : 0 < Real.Gamma (p + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hGpd : 0 < Real.Gamma (p + (d : ℝ)) := Real.Gamma_pos_of_pos hpd
  let Q := Real.Gamma ((d : ℝ) / 2) * Real.Gamma (p + (d : ℝ) / 2) / Real.Gamma (p + (d : ℝ))
  let R := Real.Gamma (((d : ℝ) + 1) / 2) / (Real.Gamma (1 / 2) * Real.Gamma ((d : ℝ) / 2))
  let W := Real.Gamma (1 / 2) * Real.Gamma (p + (d : ℝ)) /
    (Real.Gamma (p + (d : ℝ) / 2) * Real.Gamma (((d : ℝ) + 1) / 2))
  have hRQ : R ^ (m - 1) * Q ^ (m - 1) = (W ^ (m - 1))⁻¹ := by
    rw [← Real.mul_rpow (div_pos hGd12 (mul_pos hGh hGd2)).le
        (div_pos (mul_pos hGd2 hGpd2) hGpd).le,
      ← Real.inv_rpow (div_pos (mul_pos hGh hGpd) (mul_pos hGpd2 hGd12)).le]
    congr 1; field_simp [hGh.ne', hGd2.ne', hGd12.ne', hGpd2.ne', hGpd.ne']
  have hH1 : HFun d m 1 = ((2 : ℝ) ^ (1 + ((d : ℝ) - 1) * (m - 1)) *
      TauCeti.roundSphereVolume d ^ (m - 1)) / (m * (p + (d : ℝ))) * (W ^ (m - 1))⁻¹ := by
    rw [HFun_one_eq_sBar hd hm, show sBar d m = 1 / ((1 - m) * (p + (d : ℝ))) by
        rw [sBar_def]; congr 1; dsimp only [p]; field_simp [hm1.ne]; ring,
      show thetaIntegral0 d p 1 = (2 : ℝ) ^ (p + (d : ℝ) - 1) * Q from
        integral_one_sub_cos_rpow_mul_sin_pow hd hp,
      show Metric.unitSphereArea d = TauCeti.roundSphereVolume d * R by
        rw [roundSphereVolume_eq_unitSphereArea_mul_Gamma hd]; dsimp only [R]
        field_simp [hGh.ne', hGd2.ne', hGd12.ne'],
      Real.mul_rpow (TauCeti.roundSphereVolume_pos d).le (div_pos hGd12 (mul_pos hGh hGd2)).le,
      Real.mul_rpow (Real.rpow_nonneg two_pos.le _) (div_pos (mul_pos hGd2 hGpd2) hGpd).le,
      show ((2 : ℝ) ^ (p + (d : ℝ) - 1)) ^ (m - 1) = (2 : ℝ) ^ (1 + ((d : ℝ) - 1) * (m - 1)) by
        rw [← Real.rpow_mul two_pos.le]; congr 1; dsimp only [p]; field_simp [hm1.ne]; ring,
      show ((1 - m) / m) * (TauCeti.roundSphereVolume d ^ (m - 1) * R ^ (m - 1)) *
          (1 / ((1 - m) * (p + (d : ℝ)))) * ((2 : ℝ) ^ (1 + ((d : ℝ) - 1) * (m - 1)) *
          Q ^ (m - 1)) = (((1 - m) / m) * (1 / ((1 - m) * (p + (d : ℝ))))) *
          ((2 : ℝ) ^ (1 + ((d : ℝ) - 1) * (m - 1)) * TauCeti.roundSphereVolume d ^ (m - 1)) *
          (R ^ (m - 1) * Q ^ (m - 1)) by ring, hRQ]
    field_simp [hm₀.ne', (by linarith : 1 - m ≠ 0), hpd.ne']
  rw [kappa2_def, hH1, mul_inv, inv_div, inv_inv]

/-- Remark 3.4: for `d ≥ 3`, `κ₂(d, m) → +∞` as `m ↗ 1 - 2 / d`. -/
theorem tendsto_kappa2_atTop {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (kappa2 d) (𝓝[<] (1 - 2 / (d : ℝ))) atTop := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  let m₀ := 1 - 2 / (d : ℝ)
  have hm₀_pos : 0 < m₀ := by
    have : (2 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 2 < d)
    dsimp only [m₀]; linarith [(div_lt_one hd_pos).mpr this]
  have hm₀_sub : m₀ - 1 = -(2 / (d : ℝ)) := by dsimp only [m₀]; ring
  have hmem : Ioo (0 : ℝ) m₀ ∈ 𝓝[<] m₀ := Ioo_mem_nhdsLT hm₀_pos
  have hGh : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGd12 : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hrew : ∀ᶠ m : ℝ in 𝓝[<] m₀, kappa2 d m =
      ((m * (1 / (m - 1) + (d : ℝ))) / ((2 : ℝ) ^ (1 + ((d : ℝ) - 1) * (m - 1)) *
        TauCeti.roundSphereVolume d ^ (m - 1)) * (Real.Gamma (1 / 2) * Real.Gamma (1 / (m - 1) +
        (d : ℝ)) / (Real.Gamma (1 / (m - 1) + (d : ℝ) / 2 + 1) *
        Real.Gamma (((d : ℝ) + 1) / 2))) ^ (m - 1)) * (1 / (m - 1) + (d : ℝ) / 2) ^ (m - 1) := by
    filter_upwards [hmem] with m hm
    have hpd2 : 0 < 1 / (m - 1) + (d : ℝ) / 2 := by linarith [neg_d2_lt_p hd1 hm.2]
    have hpd : 0 < 1 / (m - 1) + (d : ℝ) := by linarith
    have hG := Real.Gamma_add_one hpd2.ne'
    have hGp : 0 < Real.Gamma (1 / (m - 1) + (d : ℝ) / 2) := Real.Gamma_pos_of_pos hpd2
    rw [kappa2_eq_gammaFormula hd1 hm.1 hm.2]
    set x := 1 / (m - 1) + (d : ℝ) / 2
    rw [show Real.Gamma (1 / 2) * Real.Gamma (1 / (m - 1) + (d : ℝ)) /
          (Real.Gamma x * Real.Gamma (((d : ℝ) + 1) / 2)) = (Real.Gamma (1 / 2) *
          Real.Gamma (1 / (m - 1) + (d : ℝ)) / (Real.Gamma (x + 1) *
          Real.Gamma (((d : ℝ) + 1) / 2))) * x by
        rw [hG]; field_simp [hpd2.ne', hGp.ne', hGd12.ne'],
      Real.mul_rpow (div_pos (mul_pos hGh (Real.Gamma_pos_of_pos hpd))
        (mul_pos (Real.Gamma_pos_of_pos (by linarith)) hGd12)).le hpd2.le, mul_assoc]
  refine (tendsto_congr' hrew).mpr ?_
  have hId : Tendsto (fun m : ℝ ↦ m) (𝓝[<] m₀) (𝓝 m₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hm1_t : Tendsto (fun m : ℝ ↦ m - 1) (𝓝[<] m₀) (𝓝 (m₀ - 1)) := hId.sub tendsto_const_nhds
  have hp_t : Tendsto (fun m : ℝ ↦ 1 / (m - 1)) (𝓝[<] m₀) (𝓝 (-(d : ℝ) / 2)) := by
    rw [← show 1 / (m₀ - 1) = -(d : ℝ) / 2 by rw [hm₀_sub]; field_simp [hd_pos.ne']]
    exact tendsto_const_nhds.div hm1_t (by rw [hm₀_sub]; linarith [div_pos two_pos hd_pos])
  have hx_t : Tendsto (fun m : ℝ ↦ 1 / (m - 1) + (d : ℝ) / 2) (𝓝[<] m₀) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [neg_div] using hp_t.add (tendsto_const_nhds (x := (d : ℝ) / 2)))
      (eventually_of_mem hmem fun m hm ↦ by
        change 0 < 1 / (m - 1) + (d : ℝ) / 2; linarith [neg_d2_lt_p hd1 hm.2])
  have hGc : ∀ {x : ℝ}, 0 < x → ContinuousAt Real.Gamma x := fun hx ↦
    (Real.differentiableAt_Gamma fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]).continuousAt
  have hpd_t : Tendsto (fun m : ℝ ↦ 1 / (m - 1) + (d : ℝ)) (𝓝[<] m₀) (𝓝 ((d : ℝ) / 2)) := by
    have h := hp_t.add (tendsto_const_nhds (x := (d : ℝ)))
    rwa [show -(d : ℝ) / 2 + (d : ℝ) = (d : ℝ) / 2 by ring] at h
  have hGd2 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG1 : 0 < Real.Gamma 1 := Real.Gamma_pos_of_pos one_pos
  have hden : 0 < (2 : ℝ) ^ (1 + ((d : ℝ) - 1) * (m₀ - 1)) *
      TauCeti.roundSphereVolume d ^ (m₀ - 1) := mul_pos (Real.rpow_pos_of_pos two_pos _)
        (Real.rpow_pos_of_pos (TauCeti.roundSphereVolume_pos d) _)
  have hq : 0 < Real.Gamma (1 / 2) * Real.Gamma ((d : ℝ) / 2) /
      (Real.Gamma 1 * Real.Gamma (((d : ℝ) + 1) / 2)) :=
    div_pos (mul_pos hGh hGd2) (mul_pos hG1 hGd12)
  have hpref : Tendsto (fun m : ℝ ↦ (m * (1 / (m - 1) + (d : ℝ))) /
        ((2 : ℝ) ^ (1 + ((d : ℝ) - 1) * (m - 1)) * TauCeti.roundSphereVolume d ^ (m - 1)) *
        (Real.Gamma (1 / 2) * Real.Gamma (1 / (m - 1) + (d : ℝ)) /
          (Real.Gamma (1 / (m - 1) + (d : ℝ) / 2 + 1) * Real.Gamma (((d : ℝ) + 1) / 2))) ^ (m - 1))
      (𝓝[<] m₀) (𝓝 ((m₀ * ((d : ℝ) / 2)) / ((2 : ℝ) ^ (1 + ((d : ℝ) - 1) * (m₀ - 1)) *
        TauCeti.roundSphereVolume d ^ (m₀ - 1)) * (Real.Gamma (1 / 2) * Real.Gamma ((d : ℝ) / 2) /
        (Real.Gamma 1 * Real.Gamma (((d : ℝ) + 1) / 2))) ^ (m₀ - 1))) :=
    (((hId.mul hpd_t).div ((tendsto_const_nhds.rpow (tendsto_const_nhds.add
      (tendsto_const_nhds.mul hm1_t)) (Or.inl two_pos.ne')).mul
      (tendsto_const_nhds.rpow hm1_t (Or.inl (TauCeti.roundSphereVolume_pos d).ne'))) hden.ne').mul
      (((tendsto_const_nhds.mul ((hGc (by positivity)).tendsto.comp hpd_t)).div
        (((hGc one_pos).tendsto.comp (by simpa [zero_add] using
          (tendsto_nhds_of_tendsto_nhdsWithin hx_t).add (tendsto_const_nhds (x := (1 : ℝ))))).mul
          tendsto_const_nhds) (mul_pos hG1 hGd12).ne').rpow hm1_t (Or.inl hq.ne')))
  have hblow : Tendsto (fun m : ℝ ↦ (1 / (m - 1) + (d : ℝ) / 2) ^ (m - 1)) (𝓝[<] m₀) atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(1 / (d : ℝ)))) (𝓝[>] 0) atTop :=
      ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (d : ℝ))).comp
        tendsto_inv_nhdsGT_zero).congr' (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ by
          simp only [comp_apply, Real.inv_rpow (mem_Ioi.mp hx).le,
            ← Real.rpow_neg (mem_Ioi.mp hx).le])
    have hlt : m₀ - 1 < -(1 / (d : ℝ)) := by
      rw [hm₀_sub]; linarith [div_lt_div_of_pos_right one_lt_two hd_pos]
    exact tendsto_atTop_mono' _ (by
      filter_upwards [hmem, hm1_t.eventually (ge_mem_nhds hlt),
        (tendsto_nhds_of_tendsto_nhdsWithin hx_t).eventually (ge_mem_nhds zero_lt_one)]
        with m hm hme hx1
      exact Real.rpow_le_rpow_of_exponent_ge (by linarith [neg_d2_lt_p hd1 hm.2]) hx1 hme)
      (h1.comp hx_t)
  exact hpref.pos_mul_atTop (mul_pos (div_pos (mul_pos hm₀_pos (by positivity)) hden)
    (Real.rpow_pos_of_pos hq _)) hblow

end Papers.arxiv_2512_18358

end
