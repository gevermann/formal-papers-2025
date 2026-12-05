module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao V. Cavalcanti, Laurent Lessard, Ashia
   C. Wilson, "Adaptive Acceleration Without Strong Convexity Priors Or Restarts",
   arXiv:2506.13033v3, https://arxiv.org/abs/2506.13033v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13033.QuadraticModes

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Secant Curvature Dynamics and Neighborhood Entry on Quadratics

Formalization of rate bounds, `\sigma_\phi` asymptotics, and secant curvature dynamics
(`appendices/app_local_acceleration.tex`, lines 1068–1605, `\label{la:lem:ct}` at lines
1468–1482; `2 ≤ \gamma` precursor extended to `\gamma > 1` in `QuadraticSecantV3.lean`) of
*Adaptive Acceleration Without Strong Convexity Priors Or Restarts* (`arXiv:2506.13033v3`):

- `nagMinModulus`, `rDelta_le_accRate_of_sigma`, `nagSpectralRadius_le_accRate_of_sigma`,
  `tendsto_sigmaPhi_atTop`, and `exists_alphaPhi_phiRatio_sq_le_rpow_of_pos`.
- `effectiveCurvature_sq_eq_weighted_eigenvalues`, `quadSecantConst`,
  `quadratic_secant_sub_le_of_plateau`, `quadratic_tau_bound`, and
  `geometric_antitone_plateau_sum_lt`.
- `quadratic_reach_neighborhood` (`\label{la:lem:ct}`, `2 ≤ \gamma` precursor): accelerated entry
  of `m_t` into `[m / \gamma, (1 + \delta_m) m]`.
-/

public section

namespace Papers.arxiv_2506_13033

noncomputable section

open Filter InnerProductSpace Set Topology Finset
open scoped Gradient RealInnerProductSpace Matrix BigOperators

/-! ### Minimum Eigenvalue Modulus, `\delta_\sigma` Rate Bounds, and `\sigma_\phi` Asymptotics -/

/-- Minimum eigenvalue modulus `\varrho(LBar, s, ℓ)` (`\eqref{la:def:varrho}`). -/
def nagMinModulus (LBar s ℓ : ℝ) : ℝ :=
  min ‖nagEigPlus LBar s ℓ‖ ‖nagEigMinus LBar s ℓ‖

theorem nagMinModulus_def (LBar s ℓ : ℝ) :
    nagMinModulus LBar s ℓ = min ‖nagEigPlus LBar s ℓ‖ ‖nagEigMinus LBar s ℓ‖ := by rfl

theorem nagMinModulus_nonneg (LBar s ℓ : ℝ) : 0 ≤ nagMinModulus LBar s ℓ :=
  le_min (norm_nonneg _) (norm_nonneg _)

theorem nagMinModulus_le_nagSpectralRadius (LBar s ℓ : ℝ) :
    nagMinModulus LBar s ℓ ≤ nagSpectralRadius LBar s ℓ :=
  (min_le_left _ _).trans (norm_nagEigPlus_le_nagSpectralRadius LBar s ℓ)

/-- Forward `\delta_\sigma = (\sigma - 1)^2 / (4 \sigma)` direction of
`\label{la:lem:rhoeps-leq-racc}`. -/
theorem rDelta_le_accRate_of_sigma {σ σ' δ κ : ℝ} (hσ : 1 < σ) (hσσ' : σ ≤ σ')
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ (σ - 1) ^ 2 / (4 * σ)) (hκ : 1 + δ ≤ κ) :
    rDelta δ κ ≤ accRate (σ' * κ) := by
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  set δσ := (σ - 1) ^ 2 / (4 * σ)
  have h1 : Real.sqrt (1 + δσ) = (σ + 1) / (2 * Real.sqrt σ) := by
    rw [show 1 + δσ = ((σ + 1) / (2 * Real.sqrt σ)) ^ 2 by
      dsimp [δσ]; field_simp; nlinarith [Real.sq_sqrt hσ0.le], Real.sqrt_sq (by positivity)]
  have h2 : Real.sqrt δσ = (σ - 1) / (2 * Real.sqrt σ) := by
    rw [show δσ = ((σ - 1) / (2 * Real.sqrt σ)) ^ 2 by
      dsimp [δσ]; field_simp; nlinarith [Real.sq_sqrt hσ0.le],
      Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hσ.le) (by positivity))]
  refine rDelta_le_accRate_of_sqrt_bound hδ0 hκ ?_
  calc
    Real.sqrt (1 + δ) + Real.sqrt δ ≤ Real.sqrt (1 + δσ) + Real.sqrt δσ :=
      add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt hδ)
    _ = Real.sqrt σ := by rw [h1, h2]; field_simp; nlinarith [Real.sq_sqrt hσ0.le]
    _ ≤ Real.sqrt σ' := Real.sqrt_le_sqrt hσσ'

/-- Forward `\delta_\sigma = (\sigma - 1)^2 / (4 \sigma)` direction of
`\label{la:cor:rho-leq-racc}`. -/
theorem nagSpectralRadius_le_accRate_of_sigma {LBar m σ σ' δ s : ℝ} (hm : 0 < m)
    (hσ : 1 < σ) (hσσ' : σ ≤ σ') (hδ0 : 0 ≤ δ) (hδ : δ ≤ (σ - 1) ^ 2 / (4 * σ))
    (hms : m ≤ s) (hsδ : s ≤ (1 + δ) * m) (hL : (1 + δ) * m ≤ LBar) :
    nagSpectralRadius LBar s m ≤ accRate (σ' * (LBar / m)) :=
  (nagSpectralRadius_le_rDelta hm hδ0 hms hsδ hL).trans
    (rDelta_le_accRate_of_sigma hσ hσσ' hδ0 hδ ((le_div_iff₀ hm).mpr hL))

private lemma rPhi_eq_of_ge {δu δl κ : ℝ} (hδu : 0 < δu) (hδl : 0 < δl)
    (hκ : (1 + δu) * (1 + δl) ≤ κ) :
    rPhi δu δl κ =
      (κ - (1 + δl) + Real.sqrt ((κ - (1 + δl)) * δu * (1 + δl))) /
        (κ - 1 + Real.sqrt ((κ - 1) * (δu + δl + δu * δl))) := by
  have hκ1 : 1 < κ := by nlinarith
  have h1 := phiRatio_one_add_mul_eq_rPhi zero_lt_one hκ1 hδu.le hδl.le
    (by simpa [mul_one] using hκ)
  have h2 := phiRatio_mul_one_add_eq zero_lt_one hκ1 hδu.le (by linarith : (1 : ℝ) ≤ (1 + δl) * 1)
    (by simpa [mul_one] using hκ)
  rw [div_one] at h1; rw [← h1, h2]; simp only [mul_one]; congr 2; congr 1; congr 1; ring

private lemma sigmaPhi_eq_of_gt {δu δl κ : ℝ} (hδu : 0 < δu) (hδl : 0 < δl) (hκ : 1 + δl < κ) :
    sigmaPhi δu δl κ = 1 / ((1 - rPhi δu δl κ ^ 2) ^ 2 * κ) := by
  have hκ0 : 0 < κ := by linarith
  have hioo := rPhi_mem_Ioo hδu hδl hκ
  have h1mr : 0 < 1 - rPhi δu δl κ ^ 2 := by nlinarith [hioo.1, hioo.2]
  have heq := rPhi_sq_eq_accRate hδu hδl hκ.le
  rw [accRate_apply] at heq
  set z := sigmaPhi δu δl κ * κ
  have hz_pos : 0 < z := by
    by_contra hle; push Not at hle
    rw [Real.sqrt_eq_zero_of_nonpos hle, zero_sub, div_zero] at heq
    exact (sq_pos_of_pos hioo.1).ne' heq
  have hsqz_eq : Real.sqrt z = 1 / (1 - rPhi δu δl κ ^ 2) := by
    have hmul := (eq_div_iff (Real.sqrt_pos.mpr hz_pos).ne').mp heq
    exact (eq_div_iff h1mr.ne').mpr (by linarith)
  have hz_eq : z = 1 / (1 - rPhi δu δl κ ^ 2) ^ 2 := by
    have hsq := congr_arg (· ^ 2) hsqz_eq
    rwa [Real.sq_sqrt hz_pos.le, one_div_pow] at hsq
  dsimp [z] at hz_eq
  rw [eq_div_iff (mul_pos (sq_pos_of_pos h1mr) hκ0).ne']
  have hmul := congr_arg ((1 - rPhi δu δl κ ^ 2) ^ 2 * ·) hz_eq
  have hcancel := mul_one_div_cancel (sq_pos_of_pos h1mr).ne'
  linarith

/-- Asymptotic limit of `\sigma_\phi(\delta_u, \delta_\ell, \kappa)` as `\kappa \to +\infty`. -/
theorem tendsto_sigmaPhi_atTop {δu δl : ℝ} (hδu : 0 < δu) (hδl : 0 < δl) :
    Tendsto (sigmaPhi δu δl) atTop
      (𝓝 (1 / (4 * (Real.sqrt (δu * (1 + δl) + δl) - Real.sqrt (δu * (1 + δl))) ^ 2))) := by
  set a := δu * (1 + δl); set δs := δu + δl + δu * δl
  obtain ⟨ha_pos, hδs_pos⟩ : 0 < a ∧ 0 < δs := ⟨by dsimp [a]; positivity, by dsimp [δs]; positivity⟩
  rw [show δu * (1 + δl) + δl = δs by dsimp [δs]; ring]
  have hd_pos : 0 < Real.sqrt δs - Real.sqrt a :=
    sub_pos.mpr (Real.sqrt_lt_sqrt ha_pos.le (by dsimp [a, δs]; linarith))
  have hdiv_c : ∀ c : ℝ, Tendsto (fun κ : ℝ ↦ c / κ) atTop (𝓝 0) := fun c ↦ by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_zero : Tendsto Inv.inv atTop (𝓝 (0 : ℝ)))
  have hden_sc : Tendsto (fun κ : ℝ ↦ 1 - 1 / κ + Real.sqrt ((1 / κ - 1 / κ ^ 2) * δs))
      atTop (𝓝 1) := by
    have hsq : Tendsto (fun κ : ℝ ↦ 1 / κ ^ 2) atTop (𝓝 0) := by
      simpa using ((hdiv_c 1).mul (hdiv_c 1)).congr
        (fun κ ↦ by rw [sq, div_mul_div_comm, mul_one, one_div])
    have h2 : Tendsto (fun κ : ℝ ↦ (1 / κ - 1 / κ ^ 2) * δs) atTop (𝓝 0) := by
      simpa using ((hdiv_c 1).sub hsq).mul_const δs
    have h3 : Tendsto (fun κ : ℝ ↦ Real.sqrt ((1 / κ - 1 / κ ^ 2) * δs)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h2
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hdiv_c 1)).add h3
  have hrPhi : Tendsto (rPhi δu δl) atTop (𝓝 1) := by
    have hsq : Tendsto (fun κ : ℝ ↦ (1 + δl) / κ ^ 2) atTop (𝓝 0) := by
      simpa using ((hdiv_c (1 + δl)).mul (hdiv_c 1)).congr
        (fun κ ↦ by rw [sq, div_mul_div_comm, mul_one])
    have h2 : Tendsto (fun κ : ℝ ↦ (1 / κ - (1 + δl) / κ ^ 2) * a) atTop (𝓝 0) := by
      simpa using ((hdiv_c 1).sub hsq).mul_const a
    have h3 : Tendsto (fun κ : ℝ ↦ Real.sqrt ((1 / κ - (1 + δl) / κ ^ 2) * a)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp h2
    have hnum : Tendsto
        (fun κ : ℝ ↦ 1 - (1 + δl) / κ + Real.sqrt ((1 / κ - (1 + δl) / κ ^ 2) * a))
        atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hdiv_c (1 + δl))).add h3
    have hdiv := hnum.div hden_sc one_ne_zero; rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop ((1 + δu) * (1 + δl))] with κ hκ
    have hκ0 : 0 < κ := by nlinarith
    have hsq1 : Real.sqrt ((1 / κ - (1 + δl) / κ ^ 2) * a) =
        Real.sqrt ((κ - (1 + δl)) * δu * (1 + δl)) / κ := by
      rw [show (1 / κ - (1 + δl) / κ ^ 2) * a = ((κ - (1 + δl)) * δu * (1 + δl)) / κ ^ 2 by
        dsimp [a]; field_simp, Real.sqrt_div (by nlinarith), Real.sqrt_sq hκ0.le]
    have hsq2 : Real.sqrt ((1 / κ - 1 / κ ^ 2) * δs) = Real.sqrt ((κ - 1) * δs) / κ := by
      rw [show (1 / κ - 1 / κ ^ 2) * δs = ((κ - 1) * δs) / κ ^ 2 by field_simp,
        Real.sqrt_div (by nlinarith), Real.sqrt_sq hκ0.le]
    change (1 - (1 + δl) / κ + Real.sqrt ((1 / κ - (1 + δl) / κ ^ 2) * a)) /
      (1 - 1 / κ + Real.sqrt ((1 / κ - 1 / κ ^ 2) * δs)) = rPhi δu δl κ
    rw [rPhi_eq_of_ge hδu hδl hκ.le, hsq1, hsq2]; dsimp [δs]; field_simp
  have hscaled : Tendsto (fun κ : ℝ ↦ (1 - rPhi δu δl κ) * Real.sqrt κ) atTop
      (𝓝 (Real.sqrt δs - Real.sqrt a)) := by
    have hs1 : Tendsto (fun κ : ℝ ↦ Real.sqrt ((1 - 1 / κ) * δs)) atTop (𝓝 (Real.sqrt δs)) := by
      have hi : Tendsto (fun κ : ℝ ↦ (1 - 1 / κ) * δs) atTop (𝓝 ((1 - 0) * δs)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hdiv_c 1)).mul_const δs
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hi
    have hs2 : Tendsto (fun κ : ℝ ↦ Real.sqrt ((1 - (1 + δl) / κ) * a)) atTop
        (𝓝 (Real.sqrt a)) := by
      have hi : Tendsto (fun κ : ℝ ↦ (1 - (1 + δl) / κ) * a) atTop (𝓝 ((1 - 0) * a)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hdiv_c (1 + δl))).mul_const a
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hi
    have hnum_sc : Tendsto (fun κ : ℝ ↦ δl / Real.sqrt κ + Real.sqrt ((1 - 1 / κ) * δs) -
        Real.sqrt ((1 - (1 + δl) / κ) * a)) atTop (𝓝 (Real.sqrt δs - Real.sqrt a)) := by
      simpa using ((tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop).add hs1).sub hs2
    have hdiv := hnum_sc.div hden_sc one_ne_zero; rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop ((1 + δu) * (1 + δl))] with κ hκ
    have hκ0 : 0 < κ := by nlinarith
    have hnn1 : 0 ≤ (κ - (1 + δl)) * a := mul_nonneg (by nlinarith) ha_pos.le
    have hnn2 : 0 ≤ (κ - 1) * δs := mul_nonneg (by nlinarith) hδs_pos.le
    have hden_pos : 0 < κ - 1 + Real.sqrt ((κ - 1) * δs) :=
      add_pos_of_pos_of_nonneg (by nlinarith) (Real.sqrt_nonneg _)
    have h1m : 1 - rPhi δu δl κ =
        (δl + Real.sqrt ((κ - 1) * δs) - Real.sqrt ((κ - (1 + δl)) * a)) /
          (κ - 1 + Real.sqrt ((κ - 1) * δs)) := by
      rw [rPhi_eq_of_ge hδu hδl hκ.le]
      change 1 - (κ - (1 + δl) + Real.sqrt ((κ - (1 + δl)) * δu * (1 + δl))) /
        (κ - 1 + Real.sqrt ((κ - 1) * δs)) = _
      rw [show (κ - (1 + δl)) * δu * (1 + δl) = (κ - (1 + δl)) * a by dsimp [a]; ring]
      field_simp [hden_pos.ne']; ring
    have hsq1 : Real.sqrt ((1 - 1 / κ) * δs) =
        Real.sqrt ((κ - 1) * δs) * Real.sqrt κ / κ := by
      rw [show (1 - 1 / κ) * δs = ((κ - 1) * δs * κ) / κ ^ 2 by field_simp,
        Real.sqrt_div (mul_nonneg hnn2 hκ0.le), Real.sqrt_mul hnn2, Real.sqrt_sq hκ0.le]
    have hsq2 : Real.sqrt ((1 - (1 + δl) / κ) * a) =
        Real.sqrt ((κ - (1 + δl)) * a) * Real.sqrt κ / κ := by
      rw [show (1 - (1 + δl) / κ) * a = ((κ - (1 + δl)) * a * κ) / κ ^ 2 by field_simp,
        Real.sqrt_div (mul_nonneg hnn1 hκ0.le), Real.sqrt_mul hnn1, Real.sqrt_sq hκ0.le]
    have hsq3 : Real.sqrt ((1 / κ - 1 / κ ^ 2) * δs) = Real.sqrt ((κ - 1) * δs) / κ := by
      rw [show (1 / κ - 1 / κ ^ 2) * δs = ((κ - 1) * δs) / κ ^ 2 by field_simp,
        Real.sqrt_div hnn2, Real.sqrt_sq hκ0.le]
    have hδl_div : δl / Real.sqrt κ = δl * Real.sqrt κ / κ := by
      field_simp [(Real.sqrt_pos.mpr hκ0).ne']; nlinarith [Real.sq_sqrt hκ0.le]
    change (δl / Real.sqrt κ + Real.sqrt ((1 - 1 / κ) * δs) -
        Real.sqrt ((1 - (1 + δl) / κ) * a)) /
      (1 - 1 / κ + Real.sqrt ((1 / κ - 1 / κ ^ 2) * δs)) = (1 - rPhi δu δl κ) * Real.sqrt κ
    rw [h1m, hsq1, hsq2, hsq3, hδl_div]; field_simp [hden_pos.ne']
  have hprod : Tendsto (fun κ : ℝ ↦ ((1 + rPhi δu δl κ) * ((1 - rPhi δu δl κ) * Real.sqrt κ)) ^ 2)
      atTop (𝓝 (4 * (Real.sqrt δs - Real.sqrt a) ^ 2)) := by
    have h1p := (tendsto_const_nhds (x := (1 : ℝ))).add hrPhi
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h1p
    have hm := (h1p.mul hscaled).pow 2
    rwa [show (2 * (Real.sqrt δs - Real.sqrt a)) ^ 2 = 4 * (Real.sqrt δs - Real.sqrt a) ^ 2 by
      ring] at hm
  refine (tendsto_const_nhds.div hprod (by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop (1 + δl)] with κ hκ
  change 1 / ((1 + rPhi δu δl κ) * ((1 - rPhi δu δl κ) * Real.sqrt κ)) ^ 2 = sigmaPhi δu δl κ
  rw [sigmaPhi_eq_of_gt hδu hδl hκ]; congr 1; nlinarith [Real.sq_sqrt (by linarith : 0 ≤ κ)]

/-! ### Extended Secant Ratio Exponential Bound (`\delta_u > 0`, `\delta_\ell > 0`) -/

private def phiGenExpr (LBar m δ ℓ : ℝ) : ℝ :=
  (LBar - ℓ + Real.sqrt δ * Real.sqrt ((LBar - ℓ) * ℓ)) /
    (LBar - m + Real.sqrt (LBar - m) * Real.sqrt ((1 + δ) * ℓ - m))

private def phiGenDeriv (LBar m δ ℓ : ℝ) : ℝ :=
  ((-1 + Real.sqrt δ * ((LBar - 2 * ℓ) / (2 * Real.sqrt ((LBar - ℓ) * ℓ)))) *
      (LBar - m + Real.sqrt (LBar - m) * Real.sqrt ((1 + δ) * ℓ - m)) -
    (LBar - ℓ + Real.sqrt δ * Real.sqrt ((LBar - ℓ) * ℓ)) *
      (Real.sqrt (LBar - m) * ((1 + δ) / (2 * Real.sqrt ((1 + δ) * ℓ - m))))) /
    (LBar - m + Real.sqrt (LBar - m) * Real.sqrt ((1 + δ) * ℓ - m)) ^ 2

private lemma hasDerivAt_phiGenExpr_and_neg {LBar m δ ℓ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hℓm : m ≤ ℓ) (hℓL : (1 + δ) * ℓ ≤ LBar) :
    HasDerivAt (phiGenExpr LBar m δ) (phiGenDeriv LBar m δ ℓ) ℓ ∧ phiGenDeriv LBar m δ ℓ < 0 := by
  have hℓ0 : 0 < ℓ := hm.trans_le hℓm
  have hℓ_lt_L : ℓ < LBar := by nlinarith
  have hm_lt_L : m < LBar := hℓm.trans_lt hℓ_lt_L
  obtain ⟨hLℓ, hLm, hC0⟩ : 0 < LBar - ℓ ∧ 0 < LBar - m ∧ 0 < (1 + δ) * ℓ - m :=
    ⟨sub_pos.mpr hℓ_lt_L, sub_pos.mpr hm_lt_L, by nlinarith⟩
  set s := Real.sqrt δ; set A := Real.sqrt (LBar - ℓ); set B := Real.sqrt ℓ
  set C := Real.sqrt ((1 + δ) * ℓ - m); set M := Real.sqrt (LBar - m)
  have hv_pos : 0 < LBar - m + M * C := add_pos_of_pos_of_nonneg hLm (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.mpr hδ
  obtain ⟨hA0, hB0, hC0', hM0⟩ : 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < M :=
    ⟨Real.sqrt_pos.mpr hLℓ, Real.sqrt_pos.mpr hℓ0, Real.sqrt_pos.mpr hC0, Real.sqrt_pos.mpr hLm⟩
  obtain ⟨hs_sq, hA_sq, hB_sq⟩ : s ^ 2 = δ ∧ A ^ 2 = LBar - ℓ ∧ B ^ 2 = ℓ :=
    ⟨Real.sq_sqrt hδ.le, Real.sq_sqrt hLℓ.le, Real.sq_sqrt hℓ0.le⟩
  have hC_sq : C ^ 2 = (1 + s ^ 2) * B ^ 2 - m := by
    dsimp [C]; rw [Real.sq_sqrt hC0.le, hs_sq, hB_sq]
  have hM_sq : M ^ 2 = A ^ 2 + B ^ 2 - m := by
    dsimp [M]; rw [Real.sq_sqrt hLm.le, hA_sq, hB_sq]; ring
  have hsM_lt : s ^ 2 * M ^ 2 < (1 + s ^ 2) * A ^ 2 := by
    have : s ^ 2 * B ^ 2 ≤ A ^ 2 := by rw [hs_sq, hB_sq, hA_sq]; linarith
    nlinarith
  have hprod_sq_lt : (s * A ^ 2 * C * M) ^ 2 < ((1 + s ^ 2) * A ^ 3 * B) ^ 2 := by
    have h1 := mul_lt_mul'' (mul_lt_mul_of_pos_left (by linarith : C ^ 2 < (1 + s ^ 2) * B ^ 2)
      (pow_pos hA0 4)) hsM_lt (by positivity) (by positivity)
    linarith [show (s * A ^ 2 * C * M) ^ 2 = A ^ 4 * C ^ 2 * (s ^ 2 * M ^ 2) by ring,
      show ((1 + s ^ 2) * A ^ 3 * B) ^ 2 = A ^ 4 * ((1 + s ^ 2) * B ^ 2) * ((1 + s ^ 2) * A ^ 2)
        by ring]
  have hterm1 : 0 < (1 + s ^ 2) * A ^ 3 * B - s * A ^ 2 * C * M := by
    nlinarith [show 0 < s * A ^ 2 * C * M by positivity,
      show 0 < (1 + s ^ 2) * A ^ 3 * B by positivity]
  have hterm2 : 0 < s * (1 + s ^ 2) * A ^ 2 * B ^ 2 - s * A ^ 2 * C ^ 2 := by
    rw [hC_sq]; nlinarith [mul_pos (mul_pos hs0 (sq_pos_of_pos hA0)) hm]
  have hpoly : 0 < (1 + s ^ 2) * A ^ 3 * B + s * (1 + s ^ 2) * A ^ 2 * B ^ 2 +
      (2 * A * B - s * A ^ 2 + s * B ^ 2) * C * (M + C) := by
    rw [show (1 + s ^ 2) * A ^ 3 * B + s * (1 + s ^ 2) * A ^ 2 * B ^ 2 +
        (2 * A * B - s * A ^ 2 + s * B ^ 2) * C * (M + C) =
      ((1 + s ^ 2) * A ^ 3 * B - s * A ^ 2 * C * M) +
        (s * (1 + s ^ 2) * A ^ 2 * B ^ 2 - s * A ^ 2 * C ^ 2) +
        (2 * A * B * C * (M + C) + s * B ^ 2 * C * (M + C)) by ring]
    positivity
  have hneg : phiGenDeriv LBar m δ ℓ < 0 := by
    rw [phiGenDeriv, div_neg_iff]; right; refine ⟨?_, sq_pos_of_pos hv_pos⟩
    have hnum_id : ((-1 + s * ((A ^ 2 - B ^ 2) / (2 * (A * B)))) * (M ^ 2 + M * C) -
          (A ^ 2 + s * (A * B)) * (M * ((1 + s ^ 2) / (2 * C)))) * (2 * A * B * C) =
        -M * ((1 + s ^ 2) * A ^ 3 * B + s * (1 + s ^ 2) * A ^ 2 * B ^ 2 +
          (2 * A * B - s * A ^ 2 + s * B ^ 2) * C * (M + C)) := by field_simp; ring
    have hprod_neg : ((-1 + s * ((A ^ 2 - B ^ 2) / (2 * (A * B)))) * (M ^ 2 + M * C) -
          (A ^ 2 + s * (A * B)) * (M * ((1 + s ^ 2) / (2 * C)))) * (2 * A * B * C) < 0 :=
      hnum_id.trans_lt (by rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos hM0 hpoly))
    have hgoal : (-1 + s * ((A ^ 2 - B ^ 2) / (2 * (A * B)))) * (M ^ 2 + M * C) -
        (A ^ 2 + s * (A * B)) * (M * ((1 + s ^ 2) / (2 * C))) < 0 := by
      by_contra hge; push Not at hge
      linarith [mul_nonneg hge (show 0 ≤ 2 * A * B * C by positivity)]
    have hab : A * B = Real.sqrt ((LBar - ℓ) * ℓ) := (Real.sqrt_mul hLℓ.le ℓ).symm
    rw [show A ^ 2 - B ^ 2 = LBar - 2 * ℓ by linarith,
      show M ^ 2 = LBar - m from Real.sq_sqrt hLm.le, hA_sq, hs_sq, hab] at hgoal
    exact hgoal
  refine ⟨?_, hneg⟩
  have hq_d : HasDerivAt (fun x ↦ (LBar - x) * x) (LBar - 2 * ℓ) ℓ := by
    convert ((hasDerivAt_id ℓ).const_sub LBar).mul (hasDerivAt_id ℓ) using 1
    · ext x; simp
    · simp; ring
  have hu : HasDerivAt (fun x ↦ LBar - x + Real.sqrt δ * Real.sqrt ((LBar - x) * x))
      (-1 + Real.sqrt δ * ((LBar - 2 * ℓ) / (2 * Real.sqrt ((LBar - ℓ) * ℓ)))) ℓ := by
    convert ((hasDerivAt_id ℓ).const_sub LBar).add
      ((hq_d.sqrt (mul_pos hLℓ hℓ0).ne').const_mul (Real.sqrt δ)) using 1
    ext x; simp
  have hc : HasDerivAt (fun x ↦ (1 + δ) * x - m) (1 + δ) ℓ := by
    convert (((hasDerivAt_id ℓ).const_mul (1 + δ)).sub_const m) using 1 <;> [ext x; skip] <;> simp
  have hv : HasDerivAt (fun x ↦ LBar - m + Real.sqrt (LBar - m) * Real.sqrt ((1 + δ) * x - m))
      (Real.sqrt (LBar - m) * ((1 + δ) / (2 * Real.sqrt ((1 + δ) * ℓ - m)))) ℓ := by
    convert ((hc.sqrt hC0.ne').const_mul (Real.sqrt (LBar - m))).const_add (LBar - m) using 1
  exact hu.div hv hv_pos.ne'

/-- Generalization of `\label{la:lem:phi-sq-leq-racc-pwr}` to arbitrary positive
`\delta_u > 0` and `\delta_\ell > 0`. -/
theorem exists_alphaPhi_phiRatio_sq_le_rpow_of_pos {LBar m δu δl : ℝ} (hδu : 0 < δu)
    (hδl : 0 < δl) (hm : 0 < m) :
    ∃ αPhi > 0, ∀ ℓ ∈ Icc ((1 + δl) * m) (LBar / (1 + δu)),
      phiRatio LBar ((1 + δu) * ℓ) ℓ m ^ 2 ≤
        accRate (sigmaPhi δu δl (LBar / m) * (LBar / m)) ^ (1 + αPhi * (ℓ - (1 + δl) * m)) := by
  set a := (1 + δl) * m; set b := LBar / (1 + δu); set κ := LBar / m
  have hδu1 : 0 < 1 + δu := by linarith
  have hm_le_a : m ≤ a := by dsimp [a]; nlinarith
  have ha0 : 0 < a := hm.trans_le hm_le_a
  have hmul_b : ∀ ℓ : ℝ, ℓ ≤ b → (1 + δu) * ℓ ≤ LBar := fun ℓ hle ↦ by
    have hle' : ℓ ≤ LBar / (1 + δu) := hle; linarith [(le_div_iff₀ hδu1).mp hle']
  have hphi_eq : ∀ ℓ : ℝ, m < LBar → m ≤ ℓ → (1 + δu) * ℓ ≤ LBar →
      phiRatio LBar ((1 + δu) * ℓ) ℓ m = phiGenExpr LBar m δu ℓ := fun ℓ hmL hℓm hℓL ↦ by
    rw [phiRatio_mul_one_add_eq hm hmL hδu.le hℓm hℓL, phiGenExpr,
      show (LBar - ℓ) * δu * ℓ = δu * ((LBar - ℓ) * ℓ) by ring,
      Real.sqrt_mul hδu.le, Real.sqrt_mul (sub_nonneg.mpr hmL.le)]
  by_cases hab : b ≤ a
  · refine ⟨1, zero_lt_one, fun ℓ hℓ ↦ ?_⟩
    have hℓEq : ℓ = a := le_antisymm (hℓ.2.trans hab) hℓ.1
    have haL := hmul_b a (hℓEq ▸ hℓ.2)
    have hmL : m < LBar := by linarith [haL, mul_pos hδu ha0, hm_le_a]
    rw [hℓEq, sub_self, mul_zero, add_zero, Real.rpow_one,
      phiRatio_one_add_mul_eq_rPhi hm hmL hδu.le hδl.le haL]
    exact rPhi_sq_le_accRate hδu hδl (by rw [le_div_iff₀ hm]; linarith [haL, mul_pos hδu ha0])
  · push Not at hab
    have haL : (1 + δu) * a < LBar := by
      have hab' : a < LBar / (1 + δu) := hab; linarith [(lt_div_iff₀ hδu1).mp hab']
    have hmL : m < LBar := by dsimp [a] at haL; nlinarith
    have hκ_gt : 1 + δl < κ := by dsimp [κ]; rw [lt_div_iff₀ hm]; dsimp [a] at haL; nlinarith
    set r₀ := accRate (sigmaPhi δu δl κ * κ)
    have hr₀_eq : r₀ = rPhi δu δl κ ^ 2 := (rPhi_sq_eq_accRate hδu hδl hκ_gt.le).symm
    have hrPhi_ioo := rPhi_mem_Ioo hδu hδl hκ_gt
    have hr₀_pos : 0 < r₀ := by rw [hr₀_eq]; exact sq_pos_of_pos hrPhi_ioo.1
    have hlog_r₀_neg : Real.log r₀ < 0 :=
      Real.log_neg hr₀_pos (by rw [hr₀_eq]; nlinarith [hrPhi_ioo.1, hrPhi_ioo.2])
    set g : ℝ → ℝ := fun ℓ ↦ Real.log (phiGenExpr LBar m δu ℓ)
    set g' : ℝ → ℝ := fun ℓ ↦ phiGenDeriv LBar m δu ℓ / phiGenExpr LBar m δu ℓ
    have hphi_pos : ∀ ℓ ∈ Icc a b, 0 < phiGenExpr LBar m δu ℓ := fun ℓ hℓ ↦ by
      have hmul := hmul_b ℓ hℓ.2; have hℓ0 := ha0.trans_le hℓ.1
      rw [phiGenExpr]; exact div_pos (add_pos_of_pos_of_nonneg (by nlinarith) (by positivity))
        (add_pos_of_pos_of_nonneg (sub_pos.mpr hmL) (by positivity))
    have hderiv_g : ∀ ℓ ∈ Icc a b, HasDerivAt g (g' ℓ) ℓ ∧ g' ℓ < 0 := fun ℓ hℓ ↦ by
      have hd := hasDerivAt_phiGenExpr_and_neg hm hδu (hm_le_a.trans hℓ.1) (hmul_b ℓ hℓ.2)
      exact ⟨hd.1.log (hphi_pos ℓ hℓ).ne', div_neg_of_neg_of_pos hd.2 (hphi_pos ℓ hℓ)⟩
    have hcont_phi : ContinuousOn (phiGenExpr LBar m δu) (Icc a b) :=
      (Real.continuous_exp.comp_continuousOn
        (fun ℓ hℓ ↦ (hderiv_g ℓ hℓ).1.continuousAt.continuousWithinAt)).congr fun ℓ hℓ ↦
        (Real.exp_log (hphi_pos ℓ hℓ)).symm
    have hcont_g' : ContinuousOn g' (Icc a b) := by
      have hq_ne : ∀ ℓ ∈ Icc a b, 2 * Real.sqrt ((LBar - ℓ) * ℓ) ≠ 0 := fun ℓ hℓ ↦ by
        have hℓ0 := ha0.trans_le hℓ.1; have hmul := hmul_b ℓ hℓ.2
        exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (mul_pos (by nlinarith) hℓ0)).ne'
      have hc_ne : ∀ ℓ ∈ Icc a b, 2 * Real.sqrt ((1 + δu) * ℓ - m) ≠ 0 := fun ℓ hℓ ↦ by
        have hℓ_ge : a ≤ ℓ := hℓ.1
        exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by dsimp [a] at hℓ_ge; nlinarith)).ne'
      have hv_ne : ∀ ℓ ∈ Icc a b,
          (LBar - m + Real.sqrt (LBar - m) * Real.sqrt ((1 + δu) * ℓ - m)) ^ 2 ≠ 0 := fun _ _ ↦
        (sq_pos_of_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr hmL) (by positivity))).ne'
      dsimp [g', phiGenDeriv]
      refine ContinuousOn.div (ContinuousOn.div
        (((continuousOn_const.add (continuousOn_const.mul
          (ContinuousOn.div (by fun_prop) (by fun_prop) hq_ne))).mul (by fun_prop)).sub
          ((by fun_prop : ContinuousOn
            (fun ℓ ↦ LBar - ℓ + Real.sqrt δu * Real.sqrt ((LBar - ℓ) * ℓ)) (Icc a b)).mul
            (continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) hc_ne))))
        (by fun_prop) hv_ne) hcont_phi (fun ℓ hℓ ↦ (hphi_pos ℓ hℓ).ne')
    obtain ⟨ℓ₀, hℓ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcont_g'
    set cMax := g' ℓ₀; set αPhi := 2 * cMax / Real.log r₀
    refine ⟨αPhi, div_pos_of_neg_of_neg (by linarith [(hderiv_g ℓ₀ hℓ₀).2]) hlog_r₀_neg,
      fun ℓ hℓ ↦ ?_⟩
    have hm_le_ℓ := hm_le_a.trans hℓ.1; have hmul_le := hmul_b ℓ hℓ.2
    have hmvt : g ℓ - g a ≤ cMax * (ℓ - a) := by
      refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
        (fun x hx ↦ (hderiv_g x hx).1.continuousAt.continuousWithinAt)
        (by rw [interior_Icc]; exact fun x hx ↦
          (hderiv_g x ⟨hx.1.le, hx.2.le⟩).1.differentiableAt.differentiableWithinAt)
        ?_ a ⟨le_rfl, hab.le⟩ ℓ hℓ hℓ.1
      rw [interior_Icc]; intro x hx
      rw [(hderiv_g x ⟨hx.1.le, hx.2.le⟩).1.deriv]; exact hmax ⟨hx.1.le, hx.2.le⟩
    have hga : 2 * g a = Real.log r₀ := by
      dsimp [g]; rw [← hphi_eq a hmL hm_le_a haL.le,
        phiRatio_one_add_mul_eq_rPhi hm hmL hδu.le hδl.le haL.le, hr₀_eq, Real.log_pow]; ring
    have hgℓ : 2 * g ℓ = Real.log (phiRatio LBar ((1 + δu) * ℓ) ℓ m ^ 2) := by
      dsimp [g]; rw [hphi_eq ℓ hmL hm_le_ℓ hmul_le, Real.log_pow]; ring
    have hrhs_log : Real.log r₀ + 2 * cMax * (ℓ - a) = Real.log r₀ * (1 + αPhi * (ℓ - a)) := by
      dsimp [αPhi]; have : Real.log r₀ ≠ 0 := hlog_r₀_neg.ne; field_simp
    have hphi_ℓ_pos : 0 < phiRatio LBar ((1 + δu) * ℓ) ℓ m ^ 2 := by
      rw [hphi_eq ℓ hmL hm_le_ℓ hmul_le]; exact sq_pos_of_pos (hphi_pos ℓ hℓ)
    rw [← Real.exp_log hphi_ℓ_pos, Real.rpow_def_of_pos hr₀_pos]
    exact Real.exp_le_exp.mpr (by linarith)

/-! ### Weighted Secant Curvature, Plateau Contraction, and `\tau` Sum Bound -/

/-- Equation `\eqref{la:eq:curvature-weighted-average}`: on a quadratic objective, `c(u, v)^2` is
the weighted average of squared Hessian eigenvalues weighted by squared spectral coordinate
differences. -/
theorem effectiveCurvature_sq_eq_weighted_eigenvalues {d : ℕ}
    {f fBasis : EuclideanSpace ℝ (Fin d) → ℝ} {xStar u v : EuclideanSpace ℝ (Fin d)}
    (hSym : (hessianOp fBasis xStar).toLinearMap.IsSymmetric)
    (hgrad_sub : ∀ a b, ∇ f a - ∇ f b = hessianOp fBasis xStar (a - b))
    (hne : u ≠ v) :
    effectiveCurvature f u v ^ 2 =
      (∑ i : Fin d, hessianEigenvalues fBasis xStar i ^ 2 *
        eigenCoord fBasis xStar (u - v) i ^ 2) /
      (∑ i : Fin d, eigenCoord fBasis xStar (u - v) i ^ 2) := by
  have hden_ne : ∑ i : Fin d, eigenCoord fBasis xStar (u - v) i ^ 2 ≠ 0 := by
    rw [sum_eigenCoord_sq_eq_norm_sq]
    exact (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).ne'
  rw [eq_div_iff hden_ne, effectiveCurvature_def, div_pow, hgrad_sub u v,
    ← sum_eigenCoord_sq_eq_norm_sq fBasis xStar (hessianOp fBasis xStar (u - v)),
    ← sum_eigenCoord_sq_eq_norm_sq fBasis xStar (u - v), div_mul_cancel₀ _ hden_ne]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [eigenCoord_hessianOp hSym (u - v) i, mul_pow]

/-- Ratio constant `M_1 = \overline{C} / \underline{C}_1` in `\eqref{la:ineq:ct}`. -/
def quadSecantConst (LBar L m γ δLam : ℝ) : ℝ :=
  quadModeUpperConst LBar L m γ δLam / (m / LBar) ^ 2

theorem quadSecantConst_def (LBar L m γ δLam : ℝ) :
    quadSecantConst LBar L m γ δLam =
      quadModeUpperConst LBar L m γ δLam / (m / LBar) ^ 2 := by rfl

theorem quadSecantConst_pos {LBar L m γ δLam : ℝ} (hm : 0 < m) (hLBar : 0 < LBar) :
    0 < quadSecantConst LBar L m γ δLam :=
  div_pos (by linarith [quadModeUpperConst_ge_two LBar L m γ δLam])
    (sq_pos_of_pos (div_pos hm hLBar))

private lemma secant_weighted_excess_le {d : ℕ} [NeZero d] {L m ℓ₀ cVal : ℝ}
    {lam w : Fin d → ℝ} (hm : 0 < m) (hℓ₀_lo : m ≤ ℓ₀) (hc_nn : 0 ≤ cVal)
    (hlam : ∀ i : Fin d, lam i ∈ Icc m L) (hw_nn : ∀ i : Fin d, 0 ≤ w i)
    (hw0_pos : 0 < w 0)
    (hc_sq : cVal ^ 2 = (∑ i : Fin d, lam i ^ 2 * w i) / (∑ i : Fin d, w i)) :
    cVal - ℓ₀ ≤
      ℓ₀ * (L / m) ^ 2 *
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ℓ₀ < lam i), w i / w 0 := by
  have hℓ₀_pos : 0 < ℓ₀ := hm.trans_le hℓ₀_lo
  have hsum_w_ge : w 0 ≤ ∑ i : Fin d, w i :=
    Finset.single_le_sum (f := w) (fun i _ ↦ hw_nn i) (Finset.mem_univ 0)
  have hsum_w_pos : 0 < ∑ i : Fin d, w i := hw0_pos.trans_le hsum_w_ge
  set tailSet := Finset.univ.filter (fun i : Fin d ↦ ℓ₀ < lam i)
  have hnum_split : ∑ i : Fin d, (lam i ^ 2 - ℓ₀ ^ 2) * w i ≤ ∑ i ∈ tailSet, L ^ 2 * w i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ ℓ₀ < lam i)]
    have hneg_p : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ ℓ₀ < lam i),
        (lam i ^ 2 - ℓ₀ ^ 2) * w i ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonpos_of_nonneg
        (by nlinarith [not_lt.mp (Finset.mem_filter.mp hi).2, hm.le.trans (hlam i).1]) (hw_nn i)
    have hpos_p : ∑ i ∈ tailSet, (lam i ^ 2 - ℓ₀ ^ 2) * w i ≤ ∑ i ∈ tailSet, L ^ 2 * w i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (by nlinarith [(hlam i).1, (hlam i).2, hm]) (hw_nn i)
    linarith
  have hcsq_sub : cVal ^ 2 - ℓ₀ ^ 2 =
      (∑ i : Fin d, (lam i ^ 2 - ℓ₀ ^ 2) * w i) / (∑ i : Fin d, w i) := by
    rw [hc_sq, div_sub' hsum_w_pos.ne', Finset.sum_mul, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : cVal ^ 2 - ℓ₀ ^ 2 ≤ (∑ i ∈ tailSet, L ^ 2 * w i) / w 0 := by
    rw [hcsq_sub]
    exact (div_le_div_of_nonneg_right hnum_split hsum_w_pos.le).trans
      (div_le_div_of_nonneg_left (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (sq_nonneg L) (hw_nn i)) hw0_pos hsum_w_ge)
  have hsum_pos : 0 < cVal + ℓ₀ := by linarith
  rw [show cVal - ℓ₀ = (cVal ^ 2 - ℓ₀ ^ 2) / (cVal + ℓ₀) by field_simp [hsum_pos.ne']; ring]
  calc
    (cVal ^ 2 - ℓ₀ ^ 2) / (cVal + ℓ₀) ≤ ((∑ i ∈ tailSet, L ^ 2 * w i) / w 0) / ℓ₀ :=
      (div_le_div_of_nonneg_right h1 hsum_pos.le).trans (div_le_div_of_nonneg_left
        (div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg L) (hw_nn i))
          hw0_pos.le) hℓ₀_pos (by linarith))
    _ = (L ^ 2 / ℓ₀) * ∑ i ∈ tailSet, w i / w 0 := by
      rw [← Finset.mul_sum, ← Finset.sum_div]; ring
    _ ≤ (ℓ₀ * (L / m) ^ 2) * ∑ i ∈ tailSet, w i / w 0 := by
      refine mul_le_mul_of_nonneg_right ?_
        (Finset.sum_nonneg fun i _ ↦ div_nonneg (hw_nn i) hw0_pos.le)
      rw [div_pow, div_le_iff₀ hℓ₀_pos]
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg L) (sq_pos_of_pos hm)
        (pow_le_pow_left₀ hm.le hℓ₀_lo 2)
      calc L ^ 2 = L ^ 2 / ℓ₀ ^ 2 * ℓ₀ ^ 2 := by field_simp [hℓ₀_pos.ne']
        _ ≤ L ^ 2 / m ^ 2 * ℓ₀ ^ 2 := mul_le_mul_of_nonneg_right hdiv (sq_nonneg ℓ₀)
        _ = ℓ₀ * (L ^ 2 / m ^ 2) * ℓ₀ := by ring

/-- Reusable quadratic secant plateau bound (`\eqref{la:ineq:conv-2x-rate-aux1}`–
`\eqref{la:ineq:conv-2x-rate-aux2}`): valid for any open-loop or closed-loop trajectory `(x, y)`
driven by a nonincreasing sequence `mEst` on a plateau `[tStart, t]` where
`mEst k = (1 + \delta_u) \ell_0`. -/
theorem quadratic_secant_sub_le_of_plateau {d : ℕ} [NeZero d] {L m LBar γ δLam ω δu ℓ₀ : ℝ}
    {f fBasis : EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hmL : m ≤ L) (hLLBar : L < LBar)
    (hSym : (hessianOp fBasis xStar).toLinearMap.IsSymmetric)
    (hgrad_eq : ∀ z, ∇ f z = hessianOp fBasis xStar (z - xStar))
    (heig_mem : ∀ i : Fin d, hessianEigenvalues fBasis xStar i ∈ Icc m L)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ}
    (hy0 : y 0 = x 0) (hy_step : ∀ t, y (t + 1) = nagFreeDescentStep f LBar (x t))
    (hx_step : ∀ t, x (t + 1) = nagFreeExtrapStep LBar (mEst t) (y (t + 1)) (y t))
    (hant : Antitone mEst) (hm0 : mEst 0 ≤ L) (hgeom : SatisfiesGeometricUpdateWeak m γ mEst)
    (hsep : HasEigenvalueSeparation δLam L m fBasis xStar mEst)
    (hinit : HasInitialModeBound ω fBasis xStar (x 0)) (hx0 : x 0 ≠ xStar)
    (hδu : 0 < δu) (hℓ₀_lo : m ≤ ℓ₀) (hℓ₀_hi : (1 + δu) * ℓ₀ ≤ LBar)
    {tStart t : ℕ} (ht_le : tStart ≤ t)
    (hplat : ∀ k ∈ Finset.Icc tStart t, mEst k = (1 + δu) * ℓ₀) :
    x (t + 1) ≠ x t ∧
      effectiveCurvature f (x (t + 1)) (x t) - ℓ₀ ≤
        2 * (L / m) ^ 2 * quadSecantConst LBar L m γ δLam * ω *
          phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (t - tStart)) * ℓ₀ := by
  obtain ⟨hδLam, hLam0, hsep_all⟩ :=
    (hasEigenvalueSeparation_def δLam L m fBasis xStar mEst).mp hsep
  obtain ⟨hω, hinit_bd⟩ := (hasInitialModeBound_def ω fBasis xStar (x 0)).mp hinit
  have hL := hm.trans_le hmL; have hLBar := hL.trans hLLBar
  have hm_lt_LBar := hmL.trans_lt hLLBar; have hℓ₀_pos := hm.trans_le hℓ₀_lo
  have hξ0_sq_pos : 0 < eigenCoord fBasis xStar (x 0 - xStar) 0 ^ 2 := by
    have hnorm_pos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx0))
    by_contra hle; push Not at hle
    rw [le_antisymm hle (sq_nonneg _), mul_zero] at hinit_bd; linarith
  have hm_ge : ∀ k ≤ t, m ≤ mEst k := fun k hk ↦ by
    have hmt := hplat t (Finset.mem_Icc.mpr ⟨ht_le, le_rfl⟩)
    exact (by rw [hmt]; linarith [mul_pos hδu hℓ₀_pos] : m ≤ mEst t).trans (hant hk)
  set w : Fin d → ℝ := fun i ↦ eigenCoord fBasis xStar (x (t + 1) - x t) i ^ 2
  have hw0_lb := modeCoord_diff_sq_ge hm hm_lt_LBar hSym hgrad_eq hLam0 hy0 hy_step hx_step hant
    (hm0.trans hLLBar.le) t hm_ge
  have hρm_pos : ∀ k ≤ t, 0 < nagSpectralRadius LBar (mEst k) m := fun k hk ↦ by
    rw [nagSpectralRadius_of_le hLBar hm.le (hm_ge k hk)
      ((hant (Nat.zero_le k)).trans (hm0.trans hLLBar.le))]
    exact div_pos (mul_pos (div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hm_lt_LBar))
      (Real.sqrt_pos.mpr hLBar)) (add_pos_of_pos_of_nonneg
        (Real.sqrt_pos.mpr (sub_pos.mpr hm_lt_LBar)) (Real.sqrt_nonneg _)))
      (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hLBar) (Real.sqrt_nonneg _))
  have hprod_m_pos : 0 < ∏ k ∈ Finset.Ico 1 (t + 1), nagSpectralRadius LBar (mEst k) m ^ 2 :=
    Finset.prod_pos fun k hk ↦ sq_pos_of_pos (hρm_pos k (by
      have := (Finset.mem_Ico.mp hk).2; omega))
  have hw0_pos : 0 < w 0 :=
    (mul_pos (mul_pos (sq_pos_of_pos (div_pos hm hLBar)) hprod_m_pos) hξ0_sq_pos).trans_le hw0_lb
  have hsum_w_pos : 0 < ∑ i : Fin d, w i :=
    hw0_pos.trans_le (Finset.single_le_sum (f := w) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0))
  have hne_xt : x (t + 1) ≠ x t := fun hEq ↦ by
    dsimp only [w] at hsum_w_pos
    rw [sum_eigenCoord_sq_eq_norm_sq fBasis xStar (x (t + 1) - x t), hEq, sub_self, norm_zero,
      zero_pow two_ne_zero] at hsum_w_pos
    exact lt_irrefl 0 hsum_w_pos
  refine ⟨hne_xt, ?_⟩
  have hgrad_sub : ∀ a b, ∇ f a - ∇ f b = hessianOp fBasis xStar (a - b) := fun a b ↦ by
    rw [hgrad_eq a, hgrad_eq b, ← map_sub]; congr 1; abel
  have hc_nn : 0 ≤ effectiveCurvature f (x (t + 1)) (x t) := by
    rw [effectiveCurvature_def]; positivity
  have hc_diff := secant_weighted_excess_le hm hℓ₀_lo hc_nn heig_mem (fun _ ↦ sq_nonneg _)
    hw0_pos (effectiveCurvature_sq_eq_weighted_eigenvalues hSym hgrad_sub hne_xt)
  set tailSet := Finset.univ.filter (fun i : Fin d ↦ ℓ₀ < hessianEigenvalues fBasis xStar i)
  have hterm_ratio : ∀ i ∈ tailSet,
      w i / w 0 ≤ 2 * quadSecantConst LBar L m γ δLam *
        phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (t - tStart)) *
        (eigenCoord fBasis xStar (x 0 - xStar) i ^ 2 /
          eigenCoord fBasis xStar (x 0 - xStar) 0 ^ 2) := by
    intro i hi
    have hℓ_lt_i := (Finset.mem_filter.mp hi).2; have hm_lt_i := hℓ₀_lo.trans_lt hℓ_lt_i
    have hwi_le : w i ≤ 2 * modeNormSq (modeState fBasis xStar x i (t + 1)) := by
      dsimp [w]
      rw [show x (t + 1) - x t = (x (t + 1) - xStar) - (x t - xStar) by abel,
        eigenCoord_sub_eq, modeState_succ, modeNormSq_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      set a₁ := eigenCoord fBasis xStar (x (t + 1) - xStar) i
      set b₁ := eigenCoord fBasis xStar (x t - xStar) i
      linarith [sq_nonneg (a₁ + b₁), show 2 * (b₁ ^ 2 + a₁ ^ 2) - (a₁ - b₁) ^ 2 =
        (a₁ + b₁) ^ 2 by ring]
    have hmode_ub := modeState_norm_sq_le hm hmL hLLBar hSym hgrad_eq hy0 hy_step hx_step hant hm0
      hgeom ⟨hm.le.trans (heig_mem i).1, (heig_mem i).2⟩ hδLam.1 (by omega : 1 ≤ t + 1)
      (fun k _ ↦ (hsep_all k i hm_lt_i).le)
    have hwi_ub : w i ≤ 2 * quadModeUpperConst LBar L m γ δLam *
        (∏ k ∈ Finset.Ico 1 (t + 1),
          nagSpectralRadius LBar (mEst k) (hessianEigenvalues fBasis xStar i) ^ 2) *
        eigenCoord fBasis xStar (x 0 - xStar) i ^ 2 := by
      calc
        w i ≤ 2 * modeNormSq (modeState fBasis xStar x i (t + 1)) := hwi_le
        _ ≤ 2 * (quadModeUpperConst LBar L m γ δLam *
              (∏ k ∈ Finset.Ico 1 (t + 1),
                nagSpectralRadius LBar (mEst k) (hessianEigenvalues fBasis xStar i) ^ 2) *
              eigenCoord fBasis xStar (x 0 - xStar) i ^ 2) :=
            mul_le_mul_of_nonneg_left hmode_ub zero_le_two
        _ = 2 * quadModeUpperConst LBar L m γ δLam *
              (∏ k ∈ Finset.Ico 1 (t + 1),
                nagSpectralRadius LBar (mEst k) (hessianEigenvalues fBasis xStar i) ^ 2) *
              eigenCoord fBasis xStar (x 0 - xStar) i ^ 2 := by ring
    have hprod_ratio : (∏ k ∈ Finset.Ico 1 (t + 1),
          nagSpectralRadius LBar (mEst k) (hessianEigenvalues fBasis xStar i) ^ 2) /
        (∏ k ∈ Finset.Ico 1 (t + 1), nagSpectralRadius LBar (mEst k) m ^ 2) ≤
        phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (t - tStart)) := by
      rw [← Finset.prod_div_distrib]
      have hfactor_le1 : ∀ k ∈ Finset.Ico 1 (t + 1),
          nagSpectralRadius LBar (mEst k) (hessianEigenvalues fBasis xStar i) ^ 2 /
            nagSpectralRadius LBar (mEst k) m ^ 2 ≤ 1 := fun k hk ↦ by
        have hk_le : k ≤ t := by have := (Finset.mem_Ico.mp hk).2; omega
        have hle := nagSpectralRadius_le_of_le ⟨hm.trans_le (hm_ge k hk_le),
          (hant (Nat.zero_le k)).trans (hm0.trans hLLBar.le)⟩ hm.le hm_lt_i.le
          ((heig_mem i).2.trans hLLBar.le)
        exact (div_le_one (sq_pos_of_pos (hρm_pos k hk_le))).mpr
          (pow_le_pow_left₀ (nagSpectralRadius_nonneg _ _ _) hle 2)
      have hfactor_plat : ∀ k ∈ Finset.Ico (max 1 tStart) (t + 1),
          nagSpectralRadius LBar (mEst k) (hessianEigenvalues fBasis xStar i) ^ 2 /
            nagSpectralRadius LBar (mEst k) m ^ 2 ≤
            phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ 2 := fun k hk ↦ by
        obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ico.mp hk
        have hk_le : k ≤ t := by omega
        have hk_plat := hplat k (Finset.mem_Icc.mpr ⟨le_of_max_le_right hk_lo, hk_le⟩)
        have hs_pos : 0 < (1 + δu) * ℓ₀ := by positivity
        have hρ1 := nagSpectralRadius_le_of_le ⟨hs_pos, hℓ₀_hi⟩ hℓ₀_pos.le hℓ_lt_i.le
          ((heig_mem i).2.trans hLLBar.le)
        have hρm_s : 0 < nagSpectralRadius LBar ((1 + δu) * ℓ₀) m := by
          rw [← hk_plat]; exact hρm_pos k hk_le
        have hphi_eq : phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m =
            nagSpectralRadius LBar ((1 + δu) * ℓ₀) ℓ₀ /
              nagSpectralRadius LBar ((1 + δu) * ℓ₀) m := by
          have h1 := phiRatio_mul_one_add_eq hm hm_lt_LBar hδu.le hℓ₀_lo hℓ₀_hi
          have hs_ge_ℓ : ℓ₀ ≤ (1 + δu) * ℓ₀ := by linarith [mul_pos hδu hℓ₀_pos]
          have hsqL := Real.sqrt_pos.mpr hLBar; have hden := add_pos hsqL (Real.sqrt_pos.mpr hs_pos)
          have hform : ∀ x : ℝ, 0 ≤ x → x ≤ (1 + δu) * ℓ₀ →
              nagSpectralRadius LBar ((1 + δu) * ℓ₀) x =
                (LBar - x + Real.sqrt ((LBar - x) * ((1 + δu) * ℓ₀ - x))) /
                  (Real.sqrt LBar * (Real.sqrt LBar + Real.sqrt ((1 + δu) * ℓ₀))) :=
            fun x hx0 hxs ↦ by
              have hLx : 0 ≤ LBar - x := by linarith
              rw [nagSpectralRadius_of_le hLBar hx0 hxs hℓ₀_hi, Real.sqrt_mul hLx]
              field_simp [hsqL.ne', hden.ne']
              rw [mul_add, Real.mul_self_sqrt hLx]
          rw [h1, hform ℓ₀ hℓ₀_pos.le hs_ge_ℓ, hform m hm.le (hℓ₀_lo.trans hs_ge_ℓ),
            div_div_div_cancel_right₀ (mul_pos hsqL hden).ne',
            show (LBar - ℓ₀) * ((1 + δu) * ℓ₀ - ℓ₀) = (LBar - ℓ₀) * δu * ℓ₀ by ring]
        rw [hk_plat, ← div_pow, hphi_eq]
        exact pow_le_pow_left₀ (div_nonneg (nagSpectralRadius_nonneg _ _ _) hρm_s.le)
          (div_le_div_of_nonneg_right hρ1 hρm_s.le) 2
      have hsub_Ico : Finset.Ico (max 1 tStart) (t + 1) ⊆ Finset.Ico 1 (t + 1) := fun k hk ↦ by
        obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ico.mp hk
        exact Finset.mem_Ico.mpr ⟨le_of_max_le_left hk_lo, hk_hi⟩
      calc
        ∏ k ∈ Finset.Ico 1 (t + 1),
            nagSpectralRadius LBar (mEst k) (hessianEigenvalues fBasis xStar i) ^ 2 /
              nagSpectralRadius LBar (mEst k) m ^ 2 ≤
            ∏ k ∈ Finset.Ico (max 1 tStart) (t + 1),
              nagSpectralRadius LBar (mEst k) (hessianEigenvalues fBasis xStar i) ^ 2 /
                nagSpectralRadius LBar (mEst k) m ^ 2 :=
          Finset.prod_le_prod_of_subset_of_le_one₀ hsub_Ico
            (fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) fun k hk _ ↦ hfactor_le1 k hk
        _ ≤ ∏ _k ∈ Finset.Ico (max 1 tStart) (t + 1),
              phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) hfactor_plat
        _ ≤ phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (t - tStart)) := by
          simp only [Finset.prod_const, Nat.card_Ico]
          rw [pow_mul (phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m) 2 (t - tStart)]
          exact pow_le_pow_of_le_one (sq_nonneg _)
            (pow_le_one₀ (phiRatio_mem_Icc _ _ _ _).1 (phiRatio_mem_Icc _ _ _ _).2)
            (by have := le_max_right 1 tStart; omega)
    have hdiv1 := (div_le_div_of_nonneg_right hwi_ub hw0_pos.le).trans
      (div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg (by linarith [quadModeUpperConst_ge_two LBar L m γ δLam])
          (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _))
        (mul_pos (mul_pos (sq_pos_of_pos (div_pos hm hLBar)) hprod_m_pos) hξ0_sq_pos) hw0_lb)
    rw [show (2 * quadModeUpperConst LBar L m γ δLam *
          (∏ k ∈ Finset.Ico 1 (t + 1),
            nagSpectralRadius LBar (mEst k) (hessianEigenvalues fBasis xStar i) ^ 2) *
          eigenCoord fBasis xStar (x 0 - xStar) i ^ 2) /
        ((m / LBar) ^ 2 * (∏ k ∈ Finset.Ico 1 (t + 1), nagSpectralRadius LBar (mEst k) m ^ 2) *
          eigenCoord fBasis xStar (x 0 - xStar) 0 ^ 2) =
        2 * quadSecantConst LBar L m γ δLam *
          ((∏ k ∈ Finset.Ico 1 (t + 1),
            nagSpectralRadius LBar (mEst k) (hessianEigenvalues fBasis xStar i) ^ 2) /
            (∏ k ∈ Finset.Ico 1 (t + 1), nagSpectralRadius LBar (mEst k) m ^ 2)) *
          (eigenCoord fBasis xStar (x 0 - xStar) i ^ 2 /
            eigenCoord fBasis xStar (x 0 - xStar) 0 ^ 2) by rw [quadSecantConst_def]; ring] at hdiv1
    exact hdiv1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod_ratio
        (mul_nonneg zero_le_two (quadSecantConst_pos hm hLBar).le))
      (div_nonneg (sq_nonneg _) hξ0_sq_pos.le))
  have hsum_ratio : ∑ i ∈ tailSet, w i / w 0 ≤
      2 * quadSecantConst LBar L m γ δLam *
        phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (t - tStart)) * ω := by
    have hsum_sub : ∑ i ∈ tailSet, eigenCoord fBasis xStar (x 0 - xStar) i ^ 2 ≤
        ‖x 0 - xStar‖ ^ 2 := by
      rw [← sum_eigenCoord_sq_eq_norm_sq fBasis xStar (x 0 - xStar)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    calc
      ∑ i ∈ tailSet, w i / w 0 ≤ ∑ i ∈ tailSet,
          2 * quadSecantConst LBar L m γ δLam *
            phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (t - tStart)) *
            (eigenCoord fBasis xStar (x 0 - xStar) i ^ 2 /
              eigenCoord fBasis xStar (x 0 - xStar) 0 ^ 2) := Finset.sum_le_sum hterm_ratio
      _ = 2 * quadSecantConst LBar L m γ δLam *
            phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (t - tStart)) *
            ((∑ i ∈ tailSet, eigenCoord fBasis xStar (x 0 - xStar) i ^ 2) /
              eigenCoord fBasis xStar (x 0 - xStar) 0 ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
      _ ≤ 2 * quadSecantConst LBar L m γ δLam *
            phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (t - tStart)) * ω :=
          mul_le_mul_of_nonneg_left
            ((div_le_iff₀ hξ0_sq_pos).mpr (hsum_sub.trans hinit_bd))
            (mul_nonneg (mul_nonneg zero_le_two (quadSecantConst_pos hm hLBar).le)
              (pow_nonneg (phiRatio_mem_Icc _ _ _ _).1 _))
  exact (hc_diff.trans (mul_le_mul_of_nonneg_left hsum_ratio (by positivity))).trans_eq (by ring)

/-- Geometric-series upper bound on the finite complexity sum (`2 ≤ \gamma` precursor to
`\label{la:lem:ct}` and `\label{la:prop:main-quad}`, `appendices/app_local_acceleration.tex`,
lines 1468–1605). -/
theorem quadratic_tau_bound {γ α α₀ : ℝ} (hγ : 2 ≤ γ) (hα₀ : 0 < α₀) (hα : α₀ ≤ α)
    (N : ℕ) :
    ∑ j ∈ Finset.range N, 1 / (1 + α * (γ ^ j - 1)) ≤ 1 + γ / (α₀ * (γ - 1)) := by
  have hγ1 : 1 < γ := by linarith
  have hγ0 : 0 < γ := by linarith
  have hα_pos : 0 < α := hα₀.trans_le hα
  have hγ_sub : 0 < γ - 1 := sub_pos.mpr hγ1
  rcases N with _ | k
  · simp only [Finset.range_zero, Finset.sum_empty]
    linarith [div_nonneg hγ0.le (mul_pos hα₀ hγ_sub).le]
  · rw [Finset.sum_range_succ']
    simp only [pow_zero, sub_self, mul_zero, add_zero, div_one]
    have hpow_sub : ∀ j : ℕ, γ ^ j ≤ γ ^ (j + 1) - 1 := fun j ↦ by
      induction j with
      | zero => simp; linarith
      | succ j ih =>
        calc
          γ ^ (j + 1) = γ * γ ^ j := pow_succ' γ j
          _ ≤ γ * (γ ^ (j + 1) - 1) := mul_le_mul_of_nonneg_left ih hγ0.le
          _ ≤ γ * γ ^ (j + 1) - 1 := by rw [mul_sub, mul_one]; linarith
          _ = γ ^ (j + 2) - 1 := by rw [pow_succ' γ (j + 1)]
    have hterm_le : ∀ j ∈ Finset.range k,
        1 / (1 + α * (γ ^ (j + 1) - 1)) ≤ α₀⁻¹ * (γ⁻¹) ^ j := fun j _ ↦ by
      have hgj : 0 < γ ^ j := pow_pos hγ0 j
      have hden : α₀ * γ ^ j ≤ 1 + α * (γ ^ (j + 1) - 1) := by
        have := mul_le_mul hα (hpow_sub j) hgj.le hα_pos.le
        linarith
      calc
        1 / (1 + α * (γ ^ (j + 1) - 1)) ≤ 1 / (α₀ * γ ^ j) :=
          one_div_le_one_div_of_le (mul_pos hα₀ hgj) hden
        _ = α₀⁻¹ * (γ⁻¹) ^ j := by rw [one_div, mul_inv, inv_pow]
    have hgeom_id : ∀ n : ℕ,
        (∑ j ∈ Finset.range n, (γ⁻¹) ^ j) * (1 - γ⁻¹) = 1 - (γ⁻¹) ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
    have hgeom_le : ∑ j ∈ Finset.range k, (γ⁻¹) ^ j ≤ γ / (γ - 1) := by
      have h1m : 1 - γ⁻¹ = (γ - 1) / γ := by field_simp [hγ0.ne']
      have h1m_pos : 0 < 1 - γ⁻¹ := by rw [h1m]; exact div_pos hγ_sub hγ0
      have hprod_le : (∑ j ∈ Finset.range k, (γ⁻¹) ^ j) * (1 - γ⁻¹) ≤ 1 := by
        rw [hgeom_id k]; linarith [pow_nonneg (inv_nonneg.mpr hγ0.le) k]
      calc
        ∑ j ∈ Finset.range k, (γ⁻¹) ^ j ≤ 1 / (1 - γ⁻¹) := (le_div_iff₀ h1m_pos).mpr hprod_le
        _ = γ / (γ - 1) := by rw [h1m, one_div_div]
    have htail_le : ∑ j ∈ Finset.range k, 1 / (1 + α * (γ ^ (j + 1) - 1)) ≤
        γ / (α₀ * (γ - 1)) := by
      calc
        ∑ j ∈ Finset.range k, 1 / (1 + α * (γ ^ (j + 1) - 1)) ≤
            ∑ j ∈ Finset.range k, α₀⁻¹ * (γ⁻¹) ^ j := Finset.sum_le_sum hterm_le
        _ = α₀⁻¹ * ∑ j ∈ Finset.range k, (γ⁻¹) ^ j := (Finset.mul_sum _ _ _).symm
        _ ≤ α₀⁻¹ * (γ / (γ - 1)) := mul_le_mul_of_nonneg_left hgeom_le (inv_nonneg.mpr hα₀.le)
        _ = γ / (α₀ * (γ - 1)) := by field_simp [hα₀.ne', hγ_sub.ne']
    linarith

/-! ### Accelerated Convergence of Curvature Estimates -/

private lemma card_eq_sum_card_fiber {α β : Type*} [DecidableEq β]
    (s : Finset α) (g : α → β) :
    s.card = ∑ v ∈ s.image g, (s.filter (fun k ↦ g k = v)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.image_insert]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]
      have hhit : ((insert a s).filter (fun k ↦ g k = g a)).card =
          (s.filter (fun k ↦ g k = g a)).card + 1 := by
        rw [Finset.filter_insert]; simp [ha]
      have hmiss : ∀ v ∈ (s.image g).erase (g a),
          ((insert a s).filter (fun k ↦ g k = v)).card =
            (s.filter (fun k ↦ g k = v)).card := fun v hv ↦ by
        have hne : g a ≠ v := (Finset.mem_erase.mp hv).1.symm
        rw [Finset.filter_insert]; simp [hne]
      have hsplit : ∑ v ∈ s.image g, ((insert a s).filter (fun k ↦ g k = v)).card =
          1 + ∑ v ∈ s.image g, (s.filter (fun k ↦ g k = v)).card := by
        rw [← Finset.sum_erase_add _ _ hmem,
          ← Finset.sum_erase_add (s.image g) (fun v ↦ (s.filter (fun k ↦ g k = v)).card) hmem,
          hhit, Finset.sum_congr rfl hmiss]
        omega
      rw [hsplit, ← ih]; omega
    · have h1 : ((insert a s).filter (fun k ↦ g k = g a)).card = 1 := by
        have hemp : s.filter (fun k ↦ g k = g a) = ∅ := by
          ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hk, hgk⟩; exact hmem (hgk ▸ Finset.mem_image_of_mem g hk)
        rw [Finset.filter_insert]; simp [hemp]
      have hmiss : ∀ v ∈ s.image g,
          ((insert a s).filter (fun k ↦ g k = v)).card =
            (s.filter (fun k ↦ g k = v)).card := fun v hv ↦ by
        have hne : g a ≠ v := fun hEq ↦ hmem (hEq ▸ hv)
        rw [Finset.filter_insert]; simp [hne]
      rw [Finset.sum_insert hmem, h1, Finset.sum_congr rfl hmiss, ← ih]; omega

/-- Reusable plateau-fiber sum bound for any nonincreasing sequence `mEst` satisfying the
`2 ≤ \gamma` geometric-decay precursor `SatisfiesGeometricUpdate m γ mEst` (shared between
`\label{la:lem:ct}` and `\label{la:lem:ct-perturbed}`). -/
theorem geometric_antitone_plateau_sum_lt {L m γ δm δu C_log αPhi : ℝ}
    (hm : 0 < m) (hγ : 2 ≤ γ) (hδu : 0 < δu) (hδm : δu < δm)
    (hC_log : 0 < C_log) (hαPhi : 0 < αPhi)
    {mEst : ℕ → ℝ} (hant : Antitone mEst) (hm0_le : mEst 0 ≤ L)
    (hgeom : SatisfiesGeometricUpdate m γ mEst)
    {t : ℕ} (ht_pos : 1 ≤ t) (hgt_t : (1 + δm) * m < mEst t) :
    let δl := (1 + δm) / (1 + δu) - 1
    (∀ v ∈ (Finset.range t).image mEst,
      (((Finset.range t).filter (fun k ↦ mEst k = v)).card : ℝ) <
        C_log * (1 / (1 + αPhi * (v / (1 + δu) - (1 + δl) * m)))) →
    (t : ℝ) < C_log *
      ∑ j ∈ Finset.range (Nat.floor (Real.logb γ ((L / m) / (1 + δm))) + 1),
        1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1)) := by
  classical
  intro δl hdur
  have hγ1 : 1 < γ := by linarith
  have hγ0 : 0 < γ := by linarith
  have hδu1 : 0 < 1 + δu := by linarith
  have hδl_pos : 0 < δl := by dsimp [δl]; rw [sub_pos, lt_div_iff₀ hδu1]; linarith
  have h1p_prod : (1 + δu) * (1 + δl) = 1 + δm := by dsimp [δl]; field_simp [hδu1.ne']; ring
  obtain ⟨_, _, hm_dec⟩ := satisfiesGeometricUpdate_iff.mp hgeom
  set K_max := Nat.floor (Real.logb γ ((L / m) / (1 + δm)))
  set V := (Finset.range t).image mEst
  set F : ℝ → Finset ℕ := fun v ↦ (Finset.range t).filter (fun k ↦ mEst k = v)
  have hV_bounds : ∀ v ∈ V, (1 + δm) * m < v ∧ v ≤ L := fun v hv ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨hgt_t.trans_le (hant (Finset.mem_range.mp hk).le),
      (hant (Nat.zero_le k)).trans hm0_le⟩
  have hF_nonempty : ∀ v ∈ V, (F v).Nonempty := fun v hv ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
  set rk : ℝ → ℕ := fun v ↦ (V.filter (· < v)).card
  have hrk_pow : ∀ c : ℕ, ∀ v ∈ V, rk v = c → (1 + δm) * m * γ ^ c < v := by
    intro c; induction c with
    | zero =>
      intro v hv _; rw [pow_zero, mul_one]; exact (hV_bounds v hv).1
    | succ c ih =>
      intro v hv hc
      have hc' : (V.filter (· < v)).card = c + 1 := hc
      have hS_ne : (V.filter (· < v)).Nonempty := Finset.card_pos.mp (by omega)
      set w := (V.filter (· < v)).max' hS_ne
      have hw_mem_flt : w ∈ V.filter (· < v) := Finset.max'_mem _ hS_ne
      obtain ⟨hw_V, hw_lt_v⟩ := Finset.mem_filter.mp hw_mem_flt
      have hw_erase : V.filter (· < w) = (V.filter (· < v)).erase w := by
        ext u; simp only [Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun ⟨huV, huw⟩ ↦ ⟨ne_of_lt huw, huV, huw.trans hw_lt_v⟩,
          fun ⟨hune, huV, huv⟩ ↦ ⟨huV, lt_of_le_of_ne
            (Finset.le_max' _ u (Finset.mem_filter.mpr ⟨huV, huv⟩)) hune⟩⟩
      have hrk_w : rk w = c := by
        change (V.filter (· < w)).card = c
        rw [hw_erase, Finset.card_erase_of_mem hw_mem_flt]; omega
      have hFv := hF_nonempty v hv
      set bv := (F v).max' hFv
      have hbv_mem : bv ∈ F v := Finset.max'_mem (F v) hFv
      have hbv_eq : mEst bv = v := (Finset.mem_filter.mp hbv_mem).2
      obtain ⟨kw, hkw_r, hw_eq⟩ := Finset.mem_image.mp hw_V
      have hkw_lt_t : kw < t := Finset.mem_range.mp hkw_r
      have hbv_lt_kw : bv < kw := by
        by_contra hge; push Not at hge; have := hant hge; linarith
      have hbv1_lt_t : bv + 1 < t := by omega
      have hbv1_V : mEst (bv + 1) ∈ V :=
        Finset.mem_image_of_mem mEst (Finset.mem_range.mpr hbv1_lt_t)
      have hbv1_ne : mEst (bv + 1) ≠ v := fun hEq ↦ by
        have hin : bv + 1 ∈ F v := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbv1_lt_t, hEq⟩
        have := Finset.le_max' (F v) (bv + 1) hin; omega
      have hbv1_lt_v : mEst (bv + 1) < mEst bv :=
        lt_of_le_of_ne (hant (Nat.le_succ bv)) (hbv_eq ▸ hbv1_ne)
      have hdec_bv := (hm_dec bv hbv1_lt_v).2
      have hbv1_le_w : mEst (bv + 1) ≤ w :=
        Finset.le_max' _ (mEst (bv + 1)) (Finset.mem_filter.mpr ⟨hbv1_V, hbv_eq ▸ hbv1_lt_v⟩)
      have hw_le_bv1 : w ≤ mEst (bv + 1) := hw_eq ▸ hant (by omega : bv + 1 ≤ kw)
      have hw_mul : w * γ ≤ v := by
        have hw_bv1 : w = mEst (bv + 1) := le_antisymm hw_le_bv1 hbv1_le_w
        rw [hw_bv1, ← hbv_eq]; exact (le_div_iff₀ hγ0).mp hdec_bv
      have hih_w := ih w hw_V hrk_w
      rw [pow_succ]
      calc
        (1 + δm) * m * (γ ^ c * γ) = ((1 + δm) * m * γ ^ c) * γ := by ring
        _ < w * γ := mul_lt_mul_of_pos_right hih_w hγ0
        _ ≤ v := hw_mul
  have hrk_range : ∀ v ∈ V, rk v ∈ Finset.range (K_max + 1) := fun v hv ↦ by
    have hlt_v := (hrk_pow (rk v) v hv rfl).le.trans (hV_bounds v hv).2
    have hpow_le : γ ^ rk v ≤ (L / m) / (1 + δm) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + δm), le_div_iff₀ hm]
      linarith [show γ ^ rk v * (1 + δm) * m = (1 + δm) * m * γ ^ rk v by ring]
    have hlog := Real.logb_le_logb_of_le hγ1 (pow_pos hγ0 (rk v)) hpow_le
    rw [Real.logb_pow, Real.logb_self_eq_one hγ1, mul_one] at hlog
    have hfl : rk v ≤ K_max := Nat.le_floor hlog
    exact Finset.mem_range.mpr (by omega)
  have hrk_inj : Set.InjOn rk ↑V := by
    intro v₁ hv₁ v₂ hv₂ heq
    rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
    · have hsub : V.filter (· < v₁) ⊂ V.filter (· < v₂) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun u hu ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.trans hlt⟩, fun hEq ↦ ?_⟩
        have hv₁_in : v₁ ∈ V.filter (· < v₂) := Finset.mem_filter.mpr ⟨hv₁, hlt⟩
        rw [← hEq] at hv₁_in; exact lt_irrefl v₁ (Finset.mem_filter.mp hv₁_in).2
      exact absurd heq (ne_of_lt (Finset.card_lt_card hsub))
    · rfl
    · have hsub : V.filter (· < v₂) ⊂ V.filter (· < v₁) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun u hu ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.trans hgt⟩, fun hEq ↦ ?_⟩
        have hv₂_in : v₂ ∈ V.filter (· < v₁) := Finset.mem_filter.mpr ⟨hv₂, hgt⟩
        rw [← hEq] at hv₂_in; exact lt_irrefl v₂ (Finset.mem_filter.mp hv₂_in).2
      exact absurd heq.symm (ne_of_lt (Finset.card_lt_card hsub))
  have hV_nonempty : V.Nonempty :=
    ⟨mEst 0, Finset.mem_image_of_mem mEst (Finset.mem_range.mpr ht_pos)⟩
  have hterm_rk : ∀ v ∈ V,
      ((F v).card : ℝ) < C_log * (1 / (1 + αPhi * m * (1 + δl) * (γ ^ rk v - 1))) := by
    intro v hv
    have hv_pow := (hrk_pow (rk v) v hv rfl).le
    have hℓ_rk : (1 + δl) * m * γ ^ rk v ≤ v / (1 + δu) := by
      rw [le_div_iff₀ hδu1]
      have hprod_eq : (1 + δl) * m * γ ^ rk v * (1 + δu) = (1 + δm) * m * γ ^ rk v := by
        calc (1 + δl) * m * γ ^ rk v * (1 + δu) = ((1 + δu) * (1 + δl)) * m * γ ^ rk v := by ring
          _ = (1 + δm) * m * γ ^ rk v := by rw [h1p_prod]
      linarith
    have hden_ge : 1 + αPhi * m * (1 + δl) * (γ ^ rk v - 1) ≤
        1 + αPhi * (v / (1 + δu) - (1 + δl) * m) := by
      have hsub : m * (1 + δl) * (γ ^ rk v - 1) ≤ v / (1 + δu) - (1 + δl) * m := by linarith
      linarith [mul_le_mul_of_nonneg_left hsub hαPhi.le]
    have hden_pos : 0 < 1 + αPhi * m * (1 + δl) * (γ ^ rk v - 1) := by
      have : 1 ≤ γ ^ rk v := one_le_pow₀ hγ1.le; positivity
    exact (hdur v hv).trans_le
      (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hden_pos hden_ge) hC_log.le)
  have ht_eq_sum : (t : ℝ) = ∑ v ∈ V, ((F v).card : ℝ) := by
    have hc := card_eq_sum_card_fiber (Finset.range t) mEst
    rw [Finset.card_range] at hc; exact_mod_cast hc
  have hsum_strict : ∑ v ∈ V, ((F v).card : ℝ) <
      ∑ v ∈ V, C_log * (1 / (1 + αPhi * m * (1 + δl) * (γ ^ rk v - 1))) :=
    Finset.sum_lt_sum (fun v hv ↦ (hterm_rk v hv).le)
      (let ⟨v₀, hv₀⟩ := hV_nonempty; ⟨v₀, hv₀, hterm_rk v₀ hv₀⟩)
  have himg_sub : V.image rk ⊆ Finset.range (K_max + 1) := by
    intro j hj; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj; exact hrk_range v hv
  have hsum_le_τ : ∑ v ∈ V, C_log * (1 / (1 + αPhi * m * (1 + δl) * (γ ^ rk v - 1))) ≤
      C_log * ∑ j ∈ Finset.range (K_max + 1),
        1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1)) := by
    rw [← Finset.sum_image (f := fun j ↦ C_log * (1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1))))
        hrk_inj, Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun j _ _ ↦
      mul_nonneg hC_log.le (div_nonneg zero_le_one
        (by have : 1 ≤ γ ^ j := one_le_pow₀ hγ1.le; positivity))
  linarith

/-- Quadratic neighborhood entry (`\label{la:lem:ct}`, `appendices/app_local_acceleration.tex`,
lines 1468–1482, `2 ≤ \gamma` geometric-decay precursor): on any quadratic objective
`f ∈ \mathcal{S}(L, m)`, for any `\bar{L} > L`, `0 < \delta_u < \delta_m`, `\gamma ≥ 2`, and
`\delta_\lambda`, there exist `M_1, \alpha_\phi > 0` such that for any
`r_{\textup{NAG}}(\sigma_\phi \bar{\kappa}) ≤ r' < 1`, any `\omega > 0`, and any NAG-free
trajectory satisfying `SatisfiesGeometricUpdate`, `HasEigenvalueSeparation`, and
`HasInitialModeBound` with `x 0 ≠ minimizer f`, the curvature estimates `mEst t` lie in
`[m / \gamma, (1 + \delta_m) m]` for all `t ≥ \tau`. -/
theorem quadratic_reach_neighborhood {d : ℕ} [NeZero d] {L m LBar δu δm γ δLam : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f)
    (hq : IsQuadraticObjective f) (hLLBar : L < LBar) (hδu : 0 < δu) (hδm : δu < δm)
    (hγ : 2 ≤ γ) :
    let δl := (1 + δm) / (1 + δu) - 1
    ∃ M₁ > 0, ∃ αPhi > 0,
      ∀ {r' ω : ℝ},
        accRate (sigmaPhi δu δl (LBar / m) * (LBar / m)) ≤ r' → r' < 1 →
        ∀ {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ},
          IsNagFreeTrajectory L f LBar x y mEst →
          SatisfiesGeometricUpdate m γ mEst →
          HasEigenvalueSeparation δLam L m f (minimizer f) mEst →
          HasInitialModeBound ω f (minimizer f) (x 0) →
          x 0 ≠ minimizer f →
          ∀ t : ℕ,
            (-Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r') *
              (∑ j ∈ Finset.range (Nat.floor (Real.logb γ ((L / m) / (1 + δm))) + 1),
                1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1))) ≤ (t : ℝ) →
            mEst t ∈ Icc (m / γ) ((1 + δm) * m) := by
  classical
  have hm : 0 < m := hf.strong_pos; have hL : 0 < L := hf.smooth_pos
  have hmL : m ≤ L := hf.le_smooth; have hLBar : 0 < LBar := hL.trans hLLBar
  have hγ1 : 1 < γ := by linarith
  have hδu1 : 0 < 1 + δu := by linarith
  set δl := (1 + δm) / (1 + δu) - 1
  have hδl_pos : 0 < δl := by dsimp [δl]; rw [sub_pos, lt_div_iff₀ hδu1]; linarith
  have h1p_prod : (1 + δu) * (1 + δl) = 1 + δm := by dsimp [δl]; field_simp [hδu1.ne']; ring
  by_cases hL_reg : (1 + δm) * m ≤ L
  · obtain ⟨αPhi, hαPhi, hphi_pow⟩ := exists_alphaPhi_phiRatio_sq_le_rpow_of_pos hδu hδl_pos hm
    have hκBar_gt : 1 + δl < LBar / m := by
      rw [lt_div_iff₀ hm]
      have hlt_u : (1 + δl) * m < (1 + δu) * ((1 + δl) * m) :=
        lt_mul_of_one_lt_left (mul_pos (by linarith) hm) (by linarith)
      linarith [show (1 + δu) * ((1 + δl) * m) = (1 + δm) * m by rw [← mul_assoc, h1p_prod]]
    set r₀ := accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))
    have hr₀_eq : r₀ = rPhi δu δl (LBar / m) ^ 2 :=
      (rPhi_sq_eq_accRate hδu hδl_pos hκBar_gt.le).symm
    have hrPhi_ioo := rPhi_mem_Ioo hδu hδl_pos hκBar_gt
    have hr₀_pos : 0 < r₀ := by rw [hr₀_eq]; exact sq_pos_of_pos hrPhi_ioo.1
    have hr₀_lt1 : r₀ < 1 := by
      rw [hr₀_eq]; exact pow_lt_one₀ hrPhi_ioo.1.le hrPhi_ioo.2 two_ne_zero
    have hnlr₀ : 0 < -Real.log r₀ := neg_pos.mpr (Real.log_neg hr₀_pos hr₀_lt1)
    set M₁_raw := max 1 δu * quadSecantConst LBar L m γ δLam
    have hQ_ge2 : 2 ≤ quadSecantConst LBar L m γ δLam := by
      rw [quadSecantConst_def, le_div_iff₀ (sq_pos_of_pos (div_pos hm hLBar))]
      have hdiv_lt1 : (m / LBar) ^ 2 ≤ 1 :=
        pow_le_one₀ (div_nonneg hm.le hLBar.le) ((div_le_one hLBar).mpr (hmL.trans hLLBar.le))
      linarith [quadModeUpperConst_ge_two LBar L m γ δLam]
    have hM₁_raw_pos : 0 < M₁_raw :=
      mul_pos (lt_max_of_lt_left zero_lt_one) (quadSecantConst_pos hm hLBar)
    set pad := 2 * (-Real.log r₀) * (1 + αPhi * L)
    have hpad_pos : 0 < pad := by dsimp [pad]; positivity
    set M₁ := M₁_raw * Real.exp pad
    refine ⟨M₁, mul_pos hM₁_raw_pos (Real.exp_pos pad), αPhi, hαPhi, ?_⟩
    intro r' ω hr' hr'1 x y mEst htraj hgeom hsep hinit hx0 t hτ_le
    obtain ⟨hy0, hy_step, hx_step, hant, hm0_le, _, _, hm_upd⟩ :=
      (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
    obtain ⟨_, hm_lb, _⟩ := satisfiesGeometricUpdate_iff.mp hgeom
    refine ⟨hm_lb t, ?_⟩
    by_contra hgt_t; push Not at hgt_t
    set xStar := minimizer f
    have hSym := hq.isSymmetric_hessianOp_at xStar
    have hgrad_eq := hq.grad_eq_hessianOp_sub hf
    have heig_mem : ∀ i : Fin d, hessianEigenvalues f xStar i ∈ Icc m L :=
      fun i ↦ hf.hessianEigenvalues_mem_Icc (hq.differentiable_grad xStar) i
    obtain ⟨hω_pos, hinit_bd⟩ := (hasInitialModeBound_def ω f xStar (x 0)).mp hinit
    have hω_ge1 : 1 ≤ ω := by
      have h0_le : eigenCoord f xStar (x 0 - xStar) 0 ^ 2 ≤ ‖x 0 - xStar‖ ^ 2 := by
        rw [← sum_eigenCoord_sq_eq_norm_sq f xStar (x 0 - xStar)]
        exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
      have h0_pos : 0 < eigenCoord f xStar (x 0 - xStar) 0 ^ 2 := by
        have hn := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx0))
        by_contra hle; push Not at hle
        rw [le_antisymm hle (sq_nonneg _), mul_zero] at hinit_bd; linarith
      by_contra hlt; push Not at hlt
      linarith [mul_lt_mul_of_pos_right hlt h0_pos]
    have hκ_ge1 : 1 ≤ (L / m) ^ 2 := one_le_pow₀ ((one_le_div hm).mpr hmL)
    have harg_raw_ge : 8 ≤ 4 * (L / m) ^ 2 * M₁_raw * ω / δu := by
      rw [le_div_iff₀ hδu]
      have hM_δu : 2 * δu ≤ M₁_raw := by
        dsimp [M₁_raw]
        exact (by ring : 2 * δu = δu * 2).trans_le
          (mul_le_mul (le_max_right 1 δu) hQ_ge2 zero_le_two (lt_max_of_lt_left zero_lt_one).le)
      have h1 : 2 * δu ≤ (L / m) ^ 2 * M₁_raw * ω := by
        calc
          2 * δu = 1 * (2 * δu) * 1 := by ring
          _ ≤ (L / m) ^ 2 * M₁_raw * ω :=
            mul_le_mul (mul_le_mul hκ_ge1 hM_δu (by positivity) (by positivity))
              hω_ge1 zero_le_one (by positivity)
      linarith
    have hlog_arg_gt : pad < Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) := by
      rw [show 4 * (L / m) ^ 2 * M₁ * ω / δu =
          (4 * (L / m) ^ 2 * M₁_raw * ω / δu) * Real.exp pad by dsimp [M₁]; ring,
        Real.log_mul (by linarith) (Real.exp_pos pad).ne', Real.log_exp]
      linarith [Real.log_pos (by linarith : (1 : ℝ) < 4 * (L / m) ^ 2 * M₁_raw * ω / δu)]
    have hr'_pos : 0 < r' := hr₀_pos.trans_le hr'
    have hnlr' : 0 < -Real.log r' := neg_pos.mpr (Real.log_neg hr'_pos hr'1)
    have hnlr'_le : -Real.log r' ≤ -Real.log r₀ := neg_le_neg (Real.log_le_log hr₀_pos hr')
    set C_log := -Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r'
    have hC_log_pos : 0 < C_log := by
      dsimp [C_log]
      rw [show -Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r' =
        Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r') by ring]
      exact div_pos (hpad_pos.trans hlog_arg_gt) hnlr'
    set K_max := Nat.floor (Real.logb γ ((L / m) / (1 + δm)))
    have hsum_ge1 : 1 ≤ ∑ j ∈ Finset.range (K_max + 1),
        1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1)) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, sub_self, mul_zero, add_zero, div_one]
      have hnn : 0 ≤ ∑ k ∈ Finset.range K_max,
          1 / (1 + αPhi * m * (1 + δl) * (γ ^ (k + 1) - 1)) :=
        Finset.sum_nonneg fun k _ ↦ div_nonneg zero_le_one
          (by have : 1 ≤ γ ^ (k + 1) := one_le_pow₀ hγ1.le; positivity)
      linarith
    have ht_pos : 1 ≤ t := by
      have hτ_pos : 0 < C_log * ∑ j ∈ Finset.range (K_max + 1),
          1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1)) :=
        mul_pos hC_log_pos (zero_lt_one.trans_le hsum_ge1)
      exact Nat.succ_le_of_lt (Nat.cast_pos.mp (hτ_pos.trans_le hτ_le))
    set V := (Finset.range t).image mEst
    set F : ℝ → Finset ℕ := fun v ↦ (Finset.range t).filter (fun k ↦ mEst k = v)
    have hdur : ∀ v ∈ V, ((F v).card : ℝ) <
        C_log * (1 / (1 + αPhi * (v / (1 + δu) - (1 + δl) * m))) := by
      intro v hv
      obtain ⟨k_v, hkv_r, hkv_eq⟩ := Finset.mem_image.mp hv
      have hv_lo : (1 + δm) * m < v := hkv_eq ▸ hgt_t.trans_le (hant (Finset.mem_range.mp hkv_r).le)
      have hv_hi : v ≤ L := hkv_eq ▸ (hant (Nat.zero_le k_v)).trans hm0_le
      set ℓ := v / (1 + δu)
      have hℓ_mul : (1 + δu) * ℓ = v := mul_div_cancel₀ v hδu1.ne'
      have hℓ_lo : (1 + δl) * m ≤ ℓ := by
        dsimp [ℓ]; rw [le_div_iff₀ hδu1]
        linarith [show (1 + δl) * m * (1 + δu) = (1 + δm) * m by
          rw [mul_comm ((1 + δl) * m), ← mul_assoc, h1p_prod]]
      have hℓ_hi : ℓ ≤ LBar / (1 + δu) :=
        div_le_div_of_nonneg_right (hv_hi.trans hLLBar.le) hδu1.le
      have hm_le_ℓ : m ≤ ℓ := (by linarith [mul_pos hδl_pos hm] : m ≤ (1 + δl) * m).trans hℓ_lo
      have hℓ_pos : 0 < ℓ := hm.trans_le hm_le_ℓ
      set E_v := 1 + αPhi * (ℓ - (1 + δl) * m)
      have hEv_pos : 0 < E_v := by
        dsimp [E_v]; linarith [mul_nonneg hαPhi.le (sub_nonneg.mpr hℓ_lo)]
      have hEv_ub : E_v ≤ 1 + αPhi * L := by
        have hv_pos : 0 < v := hℓ_mul ▸ mul_pos hδu1 hℓ_pos
        have hℓ_le_L : ℓ ≤ L := (div_le_self hv_pos.le (by linarith)).trans hv_hi
        dsimp [E_v]
        linarith [mul_le_mul_of_nonneg_left
          (by linarith [mul_pos hδl_pos hm] : ℓ - (1 + δl) * m ≤ L) hαPhi.le]
      have hcard_log : ((F v).card : ℝ) * (E_v * (-Real.log r₀)) <
          Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) := by
        by_cases hcard1 : (F v).card ≤ 1
        · have hc_le1 : ((F v).card : ℝ) ≤ 1 := by exact_mod_cast hcard1
          have h1 : ((F v).card : ℝ) * (E_v * (-Real.log r₀)) ≤
              1 * ((1 + αPhi * L) * (-Real.log r₀)) :=
            mul_le_mul hc_le1 (mul_le_mul_of_nonneg_right hEv_ub hnlr₀.le)
              (mul_pos hEv_pos hnlr₀).le zero_le_one
          have h2 : 1 * ((1 + αPhi * L) * (-Real.log r₀)) < pad := by
            dsimp [pad]; linarith [mul_pos (show 0 < 1 + αPhi * L by positivity) hnlr₀]
          exact (h1.trans_lt h2).trans hlog_arg_gt
        · push Not at hcard1
          have hFv : (F v).Nonempty := ⟨k_v, Finset.mem_filter.mpr ⟨hkv_r, hkv_eq⟩⟩
          set a := (F v).min' hFv; set b := (F v).max' hFv
          have ha_eq : mEst a = v := (Finset.mem_filter.mp (Finset.min'_mem (F v) hFv)).2
          have hb_mem : b ∈ F v := Finset.max'_mem (F v) hFv
          have hb_eq : mEst b = v := (Finset.mem_filter.mp hb_mem).2
          have hb_lt_t : b < t := Finset.mem_range.mp (Finset.mem_filter.mp hb_mem).1
          have hFv_eq : F v = Finset.Icc a b := by
            ext k; simp only [F, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
            refine ⟨fun hk ↦ ⟨Finset.min'_le (F v) k (Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr hk.1, hk.2⟩),
              Finset.le_max' (F v) k (Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr hk.1, hk.2⟩)⟩,
              fun ⟨hak, hkb⟩ ↦ ⟨by omega,
                le_antisymm ((hant hak).trans_eq ha_eq) (hb_eq ▸ hant hkb)⟩⟩
          have hcard_eq : (F v).card = b + 1 - a := by rw [hFv_eq, Nat.card_Icc]
          set s := b - 1
          have has_le : a ≤ s := by omega
          have hs1_eq : s + 1 = b := by omega
          have hplat_s : ∀ k ∈ Finset.Icc a s, mEst k = (1 + δu) * ℓ := fun k hk ↦ by
            obtain ⟨hak, hks⟩ := Finset.mem_Icc.mp hk
            have hk_in : k ∈ F v := by rw [hFv_eq]; exact Finset.mem_Icc.mpr ⟨hak, by omega⟩
            rw [hℓ_mul]; exact (Finset.mem_filter.mp hk_in).2
          obtain ⟨hne_s, hsec_s⟩ := quadratic_secant_sub_le_of_plateau hm hmL hLLBar hSym hgrad_eq
            heig_mem hy0 hy_step hx_step hant hm0_le hgeom.toWeak hsep hinit hx0 hδu hm_le_ℓ
            (by rw [hℓ_mul]; exact hv_hi.trans hLLBar.le) has_le hplat_s
          have hs_eq_v : mEst s = v :=
            (hplat_s s (Finset.mem_Icc.mpr ⟨has_le, le_rfl⟩)).trans hℓ_mul
          have hc_ge_v : v ≤ effectiveCurvature f (x (s + 1)) (x s) := by
            by_contra hlt_c; push Not at hlt_c
            have hm_s1 : mEst (s + 1) = v := hs1_eq.symm ▸ hb_eq
            linarith [hm_upd s hne_s (hs_eq_v ▸ hlt_c)]
          have hδu_le_sec : δu * ℓ ≤
              2 * (L / m) ^ 2 * M₁_raw * ω * (r₀ ^ E_v) ^ (s - a) * ℓ := by
            have hdiff_ge : δu * ℓ ≤ effectiveCurvature f (x (s + 1)) (x s) - ℓ := by
              linarith [hℓ_mul]
            have hphi_le : phiRatio LBar ((1 + δu) * ℓ) ℓ m ^ (2 * (s - a)) ≤
                (r₀ ^ E_v) ^ (s - a) := by
              rw [pow_mul]
              exact pow_le_pow_left₀ (sq_nonneg _) (hphi_pow ℓ ⟨hℓ_lo, hℓ_hi⟩) (s - a)
            have hQ_le_M : quadSecantConst LBar L m γ δLam ≤ M₁_raw :=
              le_mul_of_one_le_left (quadSecantConst_pos hm hLBar).le (le_max_left 1 δu)
            refine hdiff_ge.trans (hsec_s.trans ?_)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hQ_le_M (by positivity)) hω_pos.le)
                hphi_le (pow_nonneg (phiRatio_mem_Icc _ _ _ _).1 _) (by positivity))
              hℓ_pos.le
          have hδu_div : 1 ≤ (2 * (L / m) ^ 2 * M₁_raw * ω / δu) * (r₀ ^ E_v) ^ (s - a) := by
            have h1 : δu ≤ 2 * (L / m) ^ 2 * M₁_raw * ω * (r₀ ^ E_v) ^ (s - a) :=
              le_of_mul_le_mul_right hδu_le_sec hℓ_pos
            rw [div_mul_eq_mul_div, one_le_div hδu]; exact h1
          have hrpow_pos : 0 < (r₀ ^ E_v) ^ (s - a) :=
            pow_pos (Real.rpow_pos_of_pos hr₀_pos E_v) (s - a)
          have hlog_ineq := Real.log_le_log zero_lt_one hδu_div
          rw [Real.log_one, Real.log_mul (by positivity) hrpow_pos.ne', Real.log_pow,
            Real.rpow_def_of_pos hr₀_pos, Real.log_exp] at hlog_ineq
          have hsa_eq : ((s - a : ℕ) : ℝ) = ((F v).card : ℝ) - 2 := by
            have : s - a + 2 = (F v).card := by omega
            have hcast : ((s - a + 2 : ℕ) : ℝ) = ((F v).card : ℝ) := by exact_mod_cast this
            push_cast at hcast; linarith
          have hmul_sa : (((F v).card : ℝ) - 2) * (E_v * (-Real.log r₀)) ≤
              Real.log (2 * (L / m) ^ 2 * M₁_raw * ω / δu) := by rw [← hsa_eq]; linarith
          have h2pad : 2 * (E_v * (-Real.log r₀)) ≤ pad := by
            dsimp [pad]; linarith [mul_le_mul_of_nonneg_right hEv_ub hnlr₀.le]
          have hsum_log : ((F v).card : ℝ) * (E_v * (-Real.log r₀)) ≤
              Real.log (2 * (L / m) ^ 2 * M₁_raw * ω / δu) + pad := by linarith
          have hlt4 : Real.log (2 * (L / m) ^ 2 * M₁_raw * ω / δu) + pad <
              Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) := by
            rw [← Real.log_exp pad, ← Real.log_mul (by positivity) (Real.exp_pos pad).ne']
            refine Real.log_lt_log (by positivity) ?_
            rw [show 4 * (L / m) ^ 2 * M₁ * ω / δu =
              2 * ((2 * (L / m) ^ 2 * M₁_raw * ω / δu) * Real.exp pad) by dsimp [M₁]; ring]
            linarith [mul_pos (show 0 < 2 * (L / m) ^ 2 * M₁_raw * ω / δu by positivity)
              (Real.exp_pos pad)]
          exact hsum_log.trans_lt hlt4
      have hdiv_r₀ : ((F v).card : ℝ) <
          (Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r₀)) * (1 / E_v) := by
        rw [div_mul_div_comm, mul_one, lt_div_iff₀ (mul_pos hnlr₀ hEv_pos), mul_comm (-Real.log r₀)]
        exact hcard_log
      have hmono_r : Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r₀) ≤ C_log := by
        dsimp [C_log]
        rw [show -Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r' =
          Real.log (4 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r') by ring]
        exact div_le_div_of_nonneg_left (hpad_pos.trans hlog_arg_gt).le hnlr' hnlr'_le
      exact hdiv_r₀.trans_le (mul_le_mul_of_nonneg_right hmono_r (by positivity))
    have ht_lt := geometric_antitone_plateau_sum_lt hm hγ hδu hδm hC_log_pos hαPhi
      hant hm0_le hgeom ht_pos hgt_t hdur
    linarith
  · push Not at hL_reg
    refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩
    intro _ _ _ _ _ _ mEst htraj hgeom _ _ _ t _
    obtain ⟨_, _, _, hant, hm0_le, _, _, _⟩ :=
      (isNagFreeTrajectory_def L f LBar _ _ mEst).mp htraj
    exact ⟨(satisfiesGeometricUpdate_iff.mp hgeom).2.1 t,
      (hant (Nat.zero_le t)).trans (hm0_le.trans hL_reg.le)⟩

end

end Papers.arxiv_2506_13033
