module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuli Chen, Junyong Eom, Gen Nakamura, Goro
   Nishimura, "Direct inversion scheme of time-domain fluorescence diffuse optical tomography by
   asymptotic analysis of peak time", arXiv:2502.01037, https://arxiv.org/abs/2502.01037.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01037.ForwardModel
public import Papers.arxiv_2502_01037.LargeLifetimePeak
public import Papers.arxiv_2502_01037.DistanceInversion
public import Papers.arxiv_2502_01037.LargeLifetimeInvAsymp
public import Papers.arxiv_2502_01037.InversionScheme
public import Papers.arxiv_2502_01037.Benchmark

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Large-Lifetime Three-S-D-Pair Target Reconstruction Convergence

Formalization of the end-to-end asymptotic error bound
`reconstructTarget_largeLifetime_relReconError_asymp` combining the sharp two-term large-lifetime
distance inversion (`largeLifetimeInvDistTwoTerm` from `DistanceInversion` and
`LargeLifetimeInvAsymp`), shifted boundary source-detector pairs (`shiftedPair`), sphere radii
(`sphereRadius`), and tetrahedron vertex recovery (`reconstructTarget` from `InversionScheme`),
together with `relReconError` (`\eqref{equ_relerr_xc}` from `Benchmark`), from Chen, Eom,
Nakamura, and Nishimura (`arXiv:2502.01037`, CC BY 4.0) in Lean with standard Lean axioms.

## Source correspondence (`arXiv.tex`)

- Sections 4–5 (`\eqref{ex_form_recover}`, `\eqref{equ_relerr_xc}`, lines 806–877, 894–898):
  `reconstructTarget_largeLifetime_relReconError_asymp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_01037

private lemma largeLifetimeCondition_of_le {k ℓ α₀ lam₁ lam₂ : ℝ} (hk : 0 < k)
    (hlam1 : 0 < lam₁) (hle : lam₁ ≤ lam₂) (hcond : LargeLifetimeCondition k lam₂ ℓ)
    (hα : α₀ ≤ largeLifetimeAlpha k lam₂ ℓ) :
    LargeLifetimeCondition k lam₁ ℓ ∧ α₀ ≤ largeLifetimeAlpha k lam₁ ℓ := by
  have hℓ : 0 < ℓ := largeLifetimeCondition_pos_ell hk hcond
  have hκ : 0 < k - ℓ⁻¹ := largeLifetimeCondition_sub_inv_pos hk hcond
  have hrpow : lam₁ ^ (1 / 2 : ℝ) ≤ lam₂ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hlam1.le hle (by norm_num)
  have hcond1 : LargeLifetimeCondition k lam₁ ℓ := by
    rw [largeLifetimeCondition_iff] at hcond ⊢
    refine ⟨hcond.1, lt_of_le_of_lt ?_ hcond.2⟩
    exact mul_le_mul_of_nonneg_left hrpow (by positivity)
  refine ⟨hcond1, hα.trans ?_⟩
  obtain ⟨hq1_pos, _⟩ := largeLifetimeCondition_ratio_mem_Ioo hk hlam1 hcond1
  have hq_le : Real.sqrt Real.pi * ℓ⁻¹ * (k - ℓ⁻¹) ^ (-(3 / 4 : ℝ)) * lam₁ ^ (1 / 2 : ℝ) ≤
      Real.sqrt Real.pi * ℓ⁻¹ * (k - ℓ⁻¹) ^ (-(3 / 4 : ℝ)) * lam₂ ^ (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_left hrpow (by positivity)
  have hlog : Real.log (Real.sqrt Real.pi * ℓ⁻¹ * (k - ℓ⁻¹) ^ (-(3 / 4 : ℝ)) * lam₁ ^ (1 / 2 : ℝ)) ≤
      Real.log (Real.sqrt Real.pi * ℓ⁻¹ * (k - ℓ⁻¹) ^ (-(3 / 4 : ℝ)) * lam₂ ^ (1 / 2 : ℝ)) :=
    Real.log_le_log hq1_pos hq_le
  rw [largeLifetimeAlpha_apply, largeLifetimeAlpha_apply]
  exact Real.sqrt_le_sqrt (by linarith only [hlog])

private lemma largeLifetimeAlpha_le_of_mul_le {k ℓ c A lam lam₁ : ℝ} (hk : 0 < k)
    (hlam : 0 < lam) (hc0 : 0 < c) (hle : c * lam ≤ lam₁)
    (hcond : LargeLifetimeCondition k lam ℓ) (hα : largeLifetimeAlpha k lam ℓ ≤ A) :
    largeLifetimeAlpha k lam₁ ℓ ≤ Real.sqrt (A ^ 2 + (1 / 2 : ℝ) * Real.log c⁻¹) := by
  have hℓ : 0 < ℓ := largeLifetimeCondition_pos_ell hk hcond
  have hκ : 0 < k - ℓ⁻¹ := largeLifetimeCondition_sub_inv_pos hk hcond
  have hlam1 : 0 < lam₁ := lt_of_lt_of_le (mul_pos hc0 hlam) hle
  have hrpow : (c * lam) ^ (1 / 2 : ℝ) ≤ lam₁ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hle (by norm_num)
  let p : ℝ := Real.sqrt Real.pi * ℓ⁻¹ * (k - ℓ⁻¹) ^ (-(3 / 4 : ℝ))
  have hp : 0 < p := by positivity
  have hq0_pos : 0 < p * lam ^ (1 / 2 : ℝ) := by positivity
  have hq_mul : c ^ (1 / 2 : ℝ) * (p * lam ^ (1 / 2 : ℝ)) ≤ p * lam₁ ^ (1 / 2 : ℝ) := by
    calc c ^ (1 / 2 : ℝ) * (p * lam ^ (1 / 2 : ℝ))
        = p * (c ^ (1 / 2 : ℝ) * lam ^ (1 / 2 : ℝ)) := by ring
      _ = p * (c * lam) ^ (1 / 2 : ℝ) := by rw [← Real.mul_rpow hc0.le hlam.le]
      _ ≤ p * lam₁ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hrpow hp.le
  have hlog_le : Real.log (c ^ (1 / 2 : ℝ) * (p * lam ^ (1 / 2 : ℝ))) ≤
      Real.log (p * lam₁ ^ (1 / 2 : ℝ)) :=
    Real.log_le_log (by positivity) hq_mul
  rw [Real.log_mul (Real.rpow_pos_of_pos hc0 _).ne' hq0_pos.ne', Real.log_rpow hc0] at hlog_le
  have hsq_lam : -Real.log (p * lam ^ (1 / 2 : ℝ)) = (largeLifetimeAlpha k lam ℓ) ^ 2 :=
    (sq_largeLifetimeAlpha hk hlam hcond).symm
  have hsq_lam_le : (largeLifetimeAlpha k lam ℓ) ^ 2 ≤ A ^ 2 :=
    pow_le_pow_left₀ (largeLifetimeAlpha_pos hk hlam hcond).le hα 2
  have hneg_log : -Real.log (p * lam₁ ^ (1 / 2 : ℝ)) ≤ A ^ 2 + (1 / 2 : ℝ) * Real.log c⁻¹ := by
    rw [Real.log_inv]; linarith only [hlog_le, hsq_lam, hsq_lam_le]
  rw [largeLifetimeAlpha_apply]
  exact Real.sqrt_le_sqrt hneg_log

private lemma largeLifetimeInvDistTwoTerm_err_le {k₀ k₁ α₀ A' : ℝ}
    (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hα₀ : 0 < α₀) (hA' : 0 ≤ A') :
    ∃ (M Λ₁ : ℝ), 0 < M ∧ 1 ≤ Λ₁ ∧
      ∀ {v D k β lam xc3 ℓ : ℝ},
        0 < v → 0 < D → 0 < k → 0 ≤ β → Λ₁ ≤ lam → 0 < xc3 →
        k₀ ≤ k - ℓ⁻¹ → k - ℓ⁻¹ ≤ k₁ →
        α₀ ≤ largeLifetimeAlpha k lam ℓ → largeLifetimeAlpha k lam ℓ ≤ A' →
        LargeLifetimeCondition k lam ℓ →
        let t := largeLifetimeApproxPeakTime v D k β lam xc3 ℓ
        0 < t ∧ |lam - largeLifetimeInvDistTwoTerm k ℓ t| ≤ M := by
  obtain ⟨C₀, Λ₁, hC₀, hΛ₁, htwo⟩ := largeLifetimeInvDistTwoTerm_asymp hk₀ hk₁ hα₀
  let M : ℝ := (1 / 2 : ℝ) * k₀ ^ (-(1 / 2 : ℝ)) + C₀ * (1 + A' ^ 3) * k₁ ^ (1 / 4 : ℝ) + 1
  refine ⟨M, Λ₁, by positivity, hΛ₁,
    fun {v D k β lam xc3 ℓ} hv hD hk hβ hlam hxc3 hκ_ge hκ_le hα_lo hα_hi hcond ↦ ?_⟩
  intro t
  have hlam1 : 1 ≤ lam := le_trans hΛ₁ hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  obtain ⟨ht, _, hαt_pos, herr⟩ := htwo hv hD hk hβ hlam hxc3 hκ_ge hκ_le hα_lo hcond
  have hκ_pos : 0 < k - ℓ⁻¹ := lt_of_lt_of_le hk₀ hκ_ge
  have hαt_le : largeLifetimeAlphaTilde k ℓ t ≤ A' :=
    (largeLifetimeAlphaTilde_le_alpha hv hD hk hβ hlam_pos hxc3 hcond).trans hα_hi
  have hκ_neg12 : (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) ≤ k₀ ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hk₀ hκ_ge (by norm_num)
  have ht_ge : k₁ ^ (-(1 / 2 : ℝ)) ≤ t := by
    have ht_gt := largeLifetimeApproxPeakTime_gt hv hD hk hβ hlam_pos hxc3 hcond
    have h1 : k₁ ^ (-(1 / 2 : ℝ)) ≤ (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hκ_pos hκ_le (by norm_num)
    have h2 : (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) ≤ lam * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) :=
      le_mul_of_one_le_left (Real.rpow_nonneg hκ_pos.le _) hlam1
    linarith only [ht_gt, h1, h2]
  have ht_rpow : t ^ (-(1 / 2 : ℝ)) ≤ k₁ ^ (1 / 4 : ℝ) := by
    calc t ^ (-(1 / 2 : ℝ)) ≤ (k₁ ^ (-(1 / 2 : ℝ))) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hk₁ _) ht_ge (by norm_num)
      _ = k₁ ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul hk₁.le]; norm_num
  have hcube : 1 + (largeLifetimeAlphaTilde k ℓ t) ^ 3 ≤ 1 + A' ^ 3 := by
    have := pow_le_pow_left₀ hαt_pos.le hαt_le 3; linarith only [this]
  refine ⟨ht, ?_⟩
  calc |lam - largeLifetimeInvDistTwoTerm k ℓ t|
      ≤ (1 / 2 : ℝ) * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) +
          C₀ * (1 + (largeLifetimeAlphaTilde k ℓ t) ^ 3) * t ^ (-(1 / 2 : ℝ)) := herr
    _ ≤ (1 / 2 : ℝ) * k₀ ^ (-(1 / 2 : ℝ)) + C₀ * (1 + A' ^ 3) * k₁ ^ (1 / 4 : ℝ) := by
        gcongr
    _ ≤ M := by dsimp [M]; linarith

private lemma reconstructTarget_exact_height_sq {v D : ℝ} (hv : 0 < v) (hD : 0 < D)
    {xd xs xc : EuclideanSpace ℝ (Fin 3)} (hxd : xd ∈ boundaryPlane) (hxs : xs ∈ boundaryPlane)
    (hxc : xc ∈ upperHalfSpace) {θ₁ θ₂ : ℝ} (hortho : Real.cos (θ₁ - θ₂) = 0) :
    let r := sphereRadius v D (distParam v D xd xs xc) xd xs
    let p₁ := shiftedPair xd xs r θ₁
    let p₂ := shiftedPair xd xs r θ₂
    let r₁ := sphereRadius v D (distParam v D p₁.1 p₁.2 xc) p₁.1 p₁.2
    let r₂ := sphereRadius v D (distParam v D p₂.1 p₂.2 xc) p₂.1 p₂.2
    r₁ ^ 2 + r₂ ^ 2 - (r₁ ^ 4 + r₂ ^ 4) / (4 * r ^ 2) - r ^ 2 = (xc 2) ^ 2 := by
  intro r p₁ p₂ r₁ r₂
  have hrec := reconstructTarget_eq_target hv hD hxd hxs hxc hortho
  have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hrec
  simp only [reconstructTarget_apply, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h2
  have hnn : 0 ≤ r₁ ^ 2 + r₂ ^ 2 - (r₁ ^ 4 + r₂ ^ 4) / (4 * r ^ 2) - r ^ 2 := by
    by_contra hneg
    have hz : Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - (r₁ ^ 4 + r₂ ^ 4) / (4 * r ^ 2) - r ^ 2) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (not_le.mp hneg).le
    rw [hz] at h2
    linarith [mem_upperHalfSpace_iff xc |>.mp hxc]
  rw [← Real.sq_sqrt hnn, h2]

private lemma sphereRadius_perturb_bounds {v D rLo rHi lamMax M_lam : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hrLo : 0 < rLo) (hrHi : rLo ≤ rHi)
    (hM : 0 ≤ M_lam) (hlamMax : 0 < lamMax)
    {xd' xs' : EuclideanSpace ℝ (Fin 3)} {lam lamHat : ℝ}
    (hlam_lo : 2 * M_lam ≤ lam) (hlam_hi : lam ≤ lamMax)
    (hr_lo : rLo ≤ sphereRadius v D lam xd' xs') (hr_hi : sphereRadius v D lam xd' xs' ≤ rHi)
    (herr : |lam - lamHat| ≤ M_lam)
    (hdom : 3 * v * D * lamMax * M_lam ≤ (3 / 4 : ℝ) * rLo ^ 2) :
    rLo / 2 ≤ sphereRadius v D lamHat xd' xs' ∧
      sphereRadius v D lamHat xd' xs' ≤ 2 * rHi ∧
      |sphereRadius v D lamHat xd' xs' - sphereRadius v D lam xd' xs'| ≤
        (4 * v * D * lamMax / rLo) * M_lam := by
  have hrHi_pos : 0 < rHi := lt_of_lt_of_le hrLo hrHi
  set r := sphereRadius v D lam xd' xs'
  set r' := sphereRadius v D lamHat xd' xs'
  set q := v * D * lam ^ 2 - ‖xd' - xs'‖ ^ 2 / 4
  set q' := v * D * lamHat ^ 2 - ‖xd' - xs'‖ ^ 2 / 4
  have hr_def : r = Real.sqrt q := sphereRadius_apply v D lam xd' xs'
  have hr'_def : r' = Real.sqrt q' := sphereRadius_apply v D lamHat xd' xs'
  have hr_pos : 0 < r := lt_of_lt_of_le hrLo hr_lo
  have hq_nn : 0 ≤ q := by
    by_contra hneg
    have hz : r = 0 := by
      rw [hr_def]; exact Real.sqrt_eq_zero_of_nonpos (not_le.mp hneg).le
    linarith
  have hr_sq : r ^ 2 = q := by rw [hr_def, Real.sq_sqrt hq_nn]
  have hlam_nn : 0 ≤ lam := by linarith
  have hM_le : M_lam ≤ lam / 2 := by linarith
  have habs_sub : |lamHat - lam| ≤ M_lam := by rwa [abs_sub_comm]
  have hlamHat_nn : 0 ≤ lamHat := by have := (abs_le.mp habs_sub).1; linarith
  have hlamHat_hi : lamHat ≤ 2 * lamMax := by
    have := (abs_le.mp habs_sub).2; linarith
  have hdiff_q : q' - q = v * D * (lamHat + lam) * (lamHat - lam) := by dsimp [q, q']; ring
  have hsum_le : lamHat + lam ≤ 3 * lamMax := by linarith
  have hq_err : |q' - q| ≤ 3 * v * D * lamMax * M_lam := by
    rw [hdiff_q, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ v * D),
      abs_of_nonneg (by linarith : 0 ≤ lamHat + lam)]
    calc v * D * (lamHat + lam) * |lamHat - lam|
        ≤ v * D * (3 * lamMax) * M_lam := by gcongr
      _ = 3 * v * D * lamMax * M_lam := by ring
  have hq'_err : |q' - r ^ 2| ≤ (3 / 4 : ℝ) * rLo ^ 2 := by
    rw [hr_sq]; exact hq_err.trans hdom
  have hq'_lo : (rLo / 2) ^ 2 ≤ q' := by
    have h1 := (abs_le.mp hq'_err).1
    have h2 : rLo ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hrLo.le hr_lo 2
    nlinarith only [h1, h2]
  have hr'_lo : rLo / 2 ≤ r' := by
    calc rLo / 2 = Real.sqrt ((rLo / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt q' := Real.sqrt_le_sqrt hq'_lo
      _ = r' := hr'_def.symm
  have hq'_hi : q' ≤ (2 * rHi) ^ 2 := by
    have h1 := (abs_le.mp hq'_err).2
    have h2 : r ^ 2 ≤ rHi ^ 2 := pow_le_pow_left₀ hr_pos.le hr_hi 2
    have h3 : rLo ^ 2 ≤ rHi ^ 2 := pow_le_pow_left₀ hrLo.le hrHi 2
    nlinarith only [h1, h2, h3, sq_nonneg rHi]
  have hr'_hi : r' ≤ 2 * rHi := by
    calc r' = Real.sqrt q' := hr'_def
      _ ≤ Real.sqrt ((2 * rHi) ^ 2) := Real.sqrt_le_sqrt hq'_hi
      _ = 2 * rHi := Real.sqrt_sq (by positivity)
  have hlip := abs_sphereRadius_sub_le (rMin := rLo / 2) (lamMax := 2 * lamMax)
    hv hD (by positivity) (by positivity) hlam_nn (by linarith) hlamHat_nn hlamHat_hi
    (by linarith) hr'_lo
  have hlip' : |r' - r| ≤ (4 * v * D * lamMax / rLo) * M_lam := by
    calc |r' - r| ≤ (v * D * (2 * lamMax) / (rLo / 2)) * |lamHat - lam| := hlip
      _ ≤ (v * D * (2 * lamMax) / (rLo / 2)) * M_lam :=
          mul_le_mul_of_nonneg_left habs_sub (by positivity)
      _ = (4 * v * D * lamMax / rLo) * M_lam := by field_simp [hrLo.ne']; ring
  exact ⟨hr'_lo, hr'_hi, hlip'⟩

/-- End-to-end asymptotic convergence of the large-lifetime three-S-D-pair target reconstruction
scheme (`\eqref{lambda_expan2}` corrected by `largeLifetimeInvDistTwoTerm`, combined with
`shiftedPair` at the computed radius `r̂` and `reconstructTarget` in `\eqref{ex_form_recover}`):
within any boundary-avoiding cone `x_{c3} ≥ θ ‖x_c‖` (`0 < θ ≤ 1`) and bounded initial S-D pairs
`‖x_d‖, ‖x_s‖ ≤ B₀`, under `k - ℓ⁻¹ ∈ [k₀, k₁]`, `α₀ ≤ α_{3λ}`, `α_λ ≤ A`, and large target
distance `‖x_c‖ ≥ R₀`, the reconstructed target satisfies `‖x_c^{inv} - x_c‖ ≤ C` and
`RelErr(x_c, x_c^{inv}) ≤ C / ‖x_c‖`. -/
theorem reconstructTarget_largeLifetime_relReconError_asymp
    {v D k₀ k₁ α₀ A θ B₀ : ℝ} (hv : 0 < v) (hD : 0 < D) (hk₀ : 0 < k₀) (hk₁ : 0 < k₁)
    (hα₀ : 0 < α₀) (hA : 0 ≤ A) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hB₀ : 0 ≤ B₀) :
    ∃ (C R₀ : ℝ), 0 < C ∧ 0 < R₀ ∧
      ∀ {k β ℓ θ₁ θ₂ : ℝ} {xd xs xc : EuclideanSpace ℝ (Fin 3)},
        0 < k → 0 ≤ β → k₀ ≤ k - ℓ⁻¹ → k - ℓ⁻¹ ≤ k₁ →
        xd ∈ boundaryPlane → xs ∈ boundaryPlane → ‖xd‖ ≤ B₀ → ‖xs‖ ≤ B₀ →
        xc ∈ upperHalfSpace → θ * ‖xc‖ ≤ xc 2 → R₀ ≤ ‖xc‖ →
        Real.cos (θ₁ - θ₂) = 0 →
        let lam := distParam v D xd xs xc
        LargeLifetimeCondition k (3 * lam) ℓ →
        α₀ ≤ largeLifetimeAlpha k (3 * lam) ℓ →
        largeLifetimeAlpha k lam ℓ ≤ A →
        let t := largeLifetimeApproxPeakTime v D k β lam (xc 2) ℓ
        let lamHat := largeLifetimeInvDistTwoTerm k ℓ t
        let rHat := sphereRadius v D lamHat xd xs
        let p₁ := shiftedPair xd xs rHat θ₁
        let p₂ := shiftedPair xd xs rHat θ₂
        let lam₁ := distParam v D p₁.1 p₁.2 xc
        let lam₂ := distParam v D p₂.1 p₂.2 xc
        let t₁ := largeLifetimeApproxPeakTime v D k β lam₁ (xc 2) ℓ
        let t₂ := largeLifetimeApproxPeakTime v D k β lam₂ (xc 2) ℓ
        let lam₁Hat := largeLifetimeInvDistTwoTerm k ℓ t₁
        let lam₂Hat := largeLifetimeInvDistTwoTerm k ℓ t₂
        let r₁Hat := sphereRadius v D lam₁Hat p₁.1 p₁.2
        let r₂Hat := sphereRadius v D lam₂Hat p₂.1 p₂.2
        let xcInv := reconstructTarget xd xs θ₁ θ₂ rHat r₁Hat r₂Hat
        0 < t ∧ 0 < t₁ ∧ 0 < t₂ ∧
          0 < rHat ∧ 0 < r₁Hat ∧ 0 < r₂Hat ∧
          ‖xcInv - xc‖ ≤ C ∧ relReconError xc xcInv ≤ C / ‖xc‖ := by
  let L_th : ℝ := (1 / 2 : ℝ) * Real.log (2 / θ)
  have hL_th_nn : 0 ≤ L_th :=
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hθ0).mpr (by linarith only [hθ1])))
  let A' : ℝ := A + Real.sqrt L_th
  have hA' : 0 ≤ A' := add_nonneg hA (Real.sqrt_nonneg L_th)
  obtain ⟨M_lam, Λ₁, hM_lam, hΛ₁, herr_lam⟩ :=
    largeLifetimeInvDistTwoTerm_err_le hk₀ hk₁ hα₀ hA'
  let s : ℝ := Real.sqrt (v * D)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = v * D := Real.sq_sqrt (by positivity)
  let M_r : ℝ := 8 * s * M_lam
  let M_r1 : ℝ := (16 * s / θ) * M_lam
  let M_sum : ℝ := 3 * M_r + 2 * M_r1
  let L_geom : ℝ :=
    4 * (1 + (6 : ℝ) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2) + (6 : ℝ) ^ 2 / (1 / 2 : ℝ) ^ 2) +
      (4 * 6 + 6 ^ 5 / (1 / 2 : ℝ) ^ 4) / (2 * (θ / 2))
  let C : ℝ := L_geom * M_sum
  let R₀ : ℝ := max (1 + 4 * B₀)
    (max (max (4 / 3 * s * Λ₁ / θ) (8 / 3 * s * M_lam / θ))
      (max (32 * s * M_lam) (max (16 * s * M_lam / θ ^ 2)
        (166000 * M_sum / θ ^ 2))))
  have hM_r : 0 < M_r := by positivity
  have hM_r1 : 0 < M_r1 := by positivity
  have hM_sum : 0 < M_sum := by positivity
  have hL_geom : 0 < L_geom := by positivity
  have hR₀ : 0 < R₀ := by
    have : 1 ≤ 1 + 4 * B₀ := by linarith only [hB₀]
    exact lt_of_lt_of_le (by linarith only [this]) (le_max_left _ _)
  refine ⟨C, R₀, by positivity, hR₀, ?_⟩
  intro k β ℓ θ₁ θ₂ xd xs xc hk hβ hκ_ge hκ_le hxd hxs hxd_bd hxs_bd hxc hcone hN_ge
    hortho lam hcond3 hα3 hα_hi t lamHat rHat p₁ p₂ lam₁ lam₂ t₁ t₂ lam₁Hat lam₂Hat
    r₁Hat r₂Hat xcInv
  set N : ℝ := ‖xc‖
  have hN_base : 1 + 4 * B₀ ≤ N := le_trans (le_max_left _ _) hN_ge
  have hN1 : 1 ≤ N := by linarith only [hB₀, hN_base]
  have hN_pos : 0 < N := by linarith only [hN1]
  have hN_B₀ : 4 * B₀ ≤ N := by linarith only [hN_base]
  have hN_Λ₁ : (4 / 3 : ℝ) * s * Λ₁ / θ ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN_ge))
  have hN_M : (8 / 3 : ℝ) * s * M_lam / θ ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN_ge))
  have hN_r : 32 * s * M_lam ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN_ge))
  have hN_r1 : 16 * s * M_lam / θ ^ 2 ≤ N :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN_ge)))
  have hN_H : 166000 * M_sum / θ ^ 2 ≤ N :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN_ge)))
  set m : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • (xd + xs)
  set r : ℝ := sphereRadius v D lam xd xs
  have hm_bd : ‖m‖ ≤ N / 4 := by
    have h1 : ‖xd + xs‖ ≤ 2 * B₀ := by
      calc ‖xd + xs‖ ≤ ‖xd‖ + ‖xs‖ := norm_add_le _ _
        _ ≤ B₀ + B₀ := add_le_add hxd_bd hxs_bd
        _ = 2 * B₀ := by ring
    calc ‖m‖ = |(1 / 2 : ℝ)| * ‖xd + xs‖ := norm_smul _ _
      _ = (1 / 2 : ℝ) * ‖xd + xs‖ := by rw [abs_of_pos (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (2 * B₀) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = B₀ := by ring
      _ ≤ N / 4 := by linarith only [hN_B₀]
  have hr_eq : r = ‖xc - m‖ := sphereRadius_exact hv hD xd xs xc
  have hr_lo : (3 / 4 : ℝ) * N ≤ r := by
    have := norm_sub_norm_le xc m; rw [hr_eq]; linarith only [this, hm_bd]
  have hr_hi : r ≤ (5 / 4 : ℝ) * N := by
    have := norm_sub_le xc m; rw [hr_eq]; linarith only [this, hm_bd]
  have hxdxs_bd : ‖xd - xs‖ ^ 2 / 4 ≤ N ^ 2 / 16 := by
    have h1 : ‖xd - xs‖ ≤ N / 2 := by
      calc ‖xd - xs‖ ≤ ‖xd‖ + ‖xs‖ := norm_sub_le _ _
        _ ≤ B₀ + B₀ := add_le_add hxd_bd hxs_bd
        _ = 2 * B₀ := by ring
        _ ≤ N / 2 := by linarith only [hN_B₀]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith only [hsq]
  have hlam_sq_eq : v * D * lam ^ 2 = r ^ 2 + ‖xd - xs‖ ^ 2 / 4 := by
    have hid := norm_sub_midpoint_sq_eq hv hD xd xs xc
    have hm_eq : m = (2 : ℝ)⁻¹ • (xd + xs) := by dsimp [m]; norm_num
    rw [hr_eq, hm_eq, hid]; ring
  have hlam_nn : 0 ≤ lam := distParam_nonneg v D xd xs xc
  have hlam_lo : (3 / 4 : ℝ) * N / s ≤ lam := by
    have hsq : ((3 / 4 : ℝ) * N / s) ^ 2 ≤ lam ^ 2 := by
      have h1 : ((3 / 4 : ℝ) * N) ^ 2 ≤ v * D * lam ^ 2 := by
        have := pow_le_pow_left₀ (by positivity : 0 ≤ (3 / 4 : ℝ) * N) hr_lo 2
        linarith only [this, hlam_sq_eq, sq_nonneg ‖xd - xs‖]
      rw [div_pow, hs_sq, div_le_iff₀ (by positivity)]; linarith only [h1]
    exact le_of_pow_le_pow_left₀ two_ne_zero hlam_nn hsq
  have hlam_hi : lam ≤ (3 / 2 : ℝ) * N / s := by
    have hsq : lam ^ 2 ≤ ((3 / 2 : ℝ) * N / s) ^ 2 := by
      have h1 : v * D * lam ^ 2 ≤ ((3 / 2 : ℝ) * N) ^ 2 := by
        have := pow_le_pow_left₀ (by linarith only [hr_lo, hN_pos] : 0 ≤ r) hr_hi 2
        nlinarith only [this, hlam_sq_eq, hxdxs_bd, sq_nonneg N]
      rw [div_pow, hs_sq, le_div_iff₀ (by positivity)]; linarith only [h1]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lo
  have hlam_Λ₁ : Λ₁ ≤ lam := by
    have h1 : Λ₁ ≤ θ * ((3 / 4 : ℝ) * N / s) := by
      calc Λ₁ = θ * ((4 / 3 : ℝ) * s * Λ₁ / θ) * (3 / 4) / s := by
            field_simp [hs.ne', hθ0.ne']
        _ ≤ θ * N * (3 / 4) / s := by gcongr
        _ = θ * ((3 / 4 : ℝ) * N / s) := by ring
    have h2 : θ * ((3 / 4 : ℝ) * N / s) ≤ 1 * ((3 / 4 : ℝ) * N / s) :=
      mul_le_mul_of_nonneg_right hθ1 (by positivity)
    linarith only [h1, h2, hlam_lo]
  have hlam_M : 2 * M_lam ≤ lam := by
    have h1 : 2 * M_lam ≤ θ * ((3 / 4 : ℝ) * N / s) := by
      calc 2 * M_lam = θ * ((8 / 3 : ℝ) * s * M_lam / θ) * (3 / 4) / s := by
            field_simp [hs.ne', hθ0.ne']; ring
        _ ≤ θ * N * (3 / 4) / s := by gcongr
        _ = θ * ((3 / 4 : ℝ) * N / s) := by ring
    have h2 : θ * ((3 / 4 : ℝ) * N / s) ≤ 1 * ((3 / 4 : ℝ) * N / s) :=
      mul_le_mul_of_nonneg_right hθ1 (by positivity)
    linarith only [h1, h2, hlam_lo]
  obtain ⟨hcond, hα_lo⟩ := largeLifetimeCondition_of_le hk hlam_pos
    (by linarith only [hlam_pos]) hcond3 hα3
  have hsq_A : Real.sqrt (A ^ 2 + L_th) ≤ A' := by
    have hsq : A ^ 2 + L_th ≤ A' ^ 2 := by
      dsimp [A']; rw [add_sq, Real.sq_sqrt hL_th_nn]
      nlinarith only [hA, Real.sqrt_nonneg L_th]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hA')
  have hα_hi' : largeLifetimeAlpha k lam ℓ ≤ A' := by
    have hsq1 : (largeLifetimeAlpha k lam ℓ) ^ 2 ≤ A ^ 2 :=
      pow_le_pow_left₀ (largeLifetimeAlpha_pos hk hlam_pos hcond).le hα_hi 2
    calc largeLifetimeAlpha k lam ℓ
        = Real.sqrt ((largeLifetimeAlpha k lam ℓ) ^ 2) :=
          (Real.sqrt_sq (largeLifetimeAlpha_pos hk hlam_pos hcond).le).symm
      _ ≤ Real.sqrt (A ^ 2 + L_th) := Real.sqrt_le_sqrt (by linarith only [hsq1, hL_th_nn])
      _ ≤ A' := hsq_A
  have hxc2 : 0 < xc 2 := (mem_upperHalfSpace_iff xc).mp hxc
  obtain ⟨ht, herr_lam0⟩ := herr_lam hv hD hk hβ hlam_Λ₁ hxc2 hκ_ge hκ_le hα_lo hα_hi' hcond
  have hdom0 : 3 * v * D * ((3 / 2 : ℝ) * N / s) * M_lam ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) * N) ^ 2 := by
    have h1 : 3 * v * D * ((3 / 2 : ℝ) * N / s) * M_lam = (9 / 2 : ℝ) * s * M_lam * N := by
      rw [show (3 : ℝ) * v * D * ((3 / 2 : ℝ) * N / s) * M_lam =
        (9 / 2 : ℝ) * (v * D) * N * M_lam / s by ring, ← hs_sq]
      field_simp [hs.ne']
    rw [h1]
    have h2 : (9 / 2 : ℝ) * s * M_lam ≤ (9 / 64 : ℝ) * N := by linarith only [hN_r]
    have h3 := mul_le_mul_of_nonneg_right h2 hN_pos.le
    nlinarith only [h3, sq_nonneg N]
  obtain ⟨_, hrHat_ub2, hrHat_err0⟩ := sphereRadius_perturb_bounds hv hD
    (by positivity : 0 < (3 / 4 : ℝ) * N) (by linarith only [hN_pos]) hM_lam.le
    (by positivity : 0 < (3 / 2 : ℝ) * N / s) hlam_M hlam_hi hr_lo hr_hi herr_lam0 hdom0
  have hrHat_err : |rHat - r| ≤ M_r := by
    have heq : 4 * v * D * ((3 / 2 : ℝ) * N / s) / ((3 / 4 : ℝ) * N) * M_lam = M_r := by
      rw [show 4 * v * D * ((3 / 2 : ℝ) * N / s) / ((3 / 4 : ℝ) * N) * M_lam =
        8 * (v * D) * N * M_lam / (s * N) by ring, ← hs_sq]
      dsimp [M_r]; field_simp [hs.ne', hN_pos.ne']
    rw [heq] at hrHat_err0
    exact hrHat_err0
  have hrHat_range : (1 / 2 : ℝ) * N ≤ rHat ∧ rHat ≤ (4 / 3 : ℝ) * r := by
    have hMr_le : M_r ≤ N / 4 := by dsimp [M_r]; linarith only [hN_r]
    have hMr_le_r : M_r ≤ r / 3 := by linarith only [hMr_le, hr_lo]
    have habs := abs_le.mp hrHat_err
    exact ⟨by linarith only [habs.1, hr_lo, hMr_le], by linarith only [habs.2, hMr_le_r]⟩
  have hrHat_pos : 0 < rHat := lt_of_lt_of_le (by positivity) hrHat_range.1
  have hrHat_hi : rHat ≤ 4 * N := by linarith only [hrHat_range.2, hr_hi, hN_pos]
  let p₁E := shiftedPair xd xs r θ₁
  let p₂E := shiftedPair xd xs r θ₂
  let r₁E := sphereRadius v D (distParam v D p₁E.1 p₁E.2 xc) p₁E.1 p₁E.2
  let r₂E := sphereRadius v D (distParam v D p₂E.1 p₂E.2 xc) p₂E.1 p₂E.2
  have hshift_bounds : ∀ {θi : ℝ},
      let pi := shiftedPair xd xs rHat θi
      let piE := shiftedPair xd xs r θi
      let lami := distParam v D pi.1 pi.2 xc
      let riE := sphereRadius v D (distParam v D piE.1 piE.2 xc) piE.1 piE.2
      let riT := sphereRadius v D lami pi.1 pi.2
      let ti := largeLifetimeApproxPeakTime v D k β lami (xc 2) ℓ
      let lamiHat := largeLifetimeInvDistTwoTerm k ℓ ti
      let riHat := sphereRadius v D lamiHat pi.1 pi.2
      0 < ti ∧ 0 < riHat ∧ riHat ≤ 6 * N ∧
        riE ≤ 3 * N ∧ 0 ≤ riE ∧ |riHat - riE| ≤ M_r1 + M_r := by
    intro θi pi piE lami riE riT ti lamiHat riHat
    have hpi_bd := shiftedPair_mem_boundaryPlane hxd hxs rHat θi
    have hpiE_bd := shiftedPair_mem_boundaryPlane hxd hxs r θi
    have hriE_eq : riE = ‖xc - (m + r • planarDir θi)‖ := by
      dsimp [riE, piE]
      rw [sphereRadius_exact hv hD, shiftedPair_midpoint]
    have hriT_eq : riT = ‖xc - (m + rHat • planarDir θi)‖ := by
      dsimp [riT, pi]
      rw [sphereRadius_exact hv hD, shiftedPair_midpoint]
    have hriE_lo : θ * N ≤ riE := by
      have hm2 : (m + r • planarDir θi) 2 = 0 := by
        rw [mem_boundaryPlane_iff] at hxd hxs; simp [m, hxd, hxs]
      have hcoord : xc 2 ≤ riE := by
        rw [hriE_eq]
        have := PiLp.norm_apply_le (xc - (m + r • planarDir θi)) 2
        simp only [PiLp.sub_apply, hm2, sub_zero, Real.norm_eq_abs] at this
        exact le_trans (le_abs_self _) this
      linarith only [hcone, hcoord]
    have hriE_hi : riE ≤ 3 * N := by
      rw [hriE_eq, show xc - (m + r • planarDir θi) = (xc - m) - r • planarDir θi by abel]
      have htri := norm_sub_le (xc - m) (r • planarDir θi)
      have hr_pos : 0 < r := by linarith only [hr_lo, hN_pos]
      rw [norm_smul, norm_planarDir, mul_one, Real.norm_eq_abs, abs_of_pos hr_pos,
        ← hr_eq] at htri
      linarith only [htri, hr_hi, hN_pos]
    have hriT_lo : θ * N ≤ riT := by
      have hm2 : (m + rHat • planarDir θi) 2 = 0 := by
        rw [mem_boundaryPlane_iff] at hxd hxs; simp [m, hxd, hxs]
      have hcoord : xc 2 ≤ riT := by
        rw [hriT_eq]
        have := PiLp.norm_apply_le (xc - (m + rHat • planarDir θi)) 2
        simp only [PiLp.sub_apply, hm2, sub_zero, Real.norm_eq_abs] at this
        exact le_trans (le_abs_self _) this
      linarith only [hcone, hcoord]
    have hriT_le3r : riT ≤ 3 * r := by
      rw [hriT_eq, show xc - (m + rHat • planarDir θi) = (xc - m) - rHat • planarDir θi by abel]
      have htri := norm_sub_le (xc - m) (rHat • planarDir θi)
      have hr_pos : 0 < r := by linarith only [hr_lo, hN_pos]
      rw [norm_smul, norm_planarDir, mul_one, Real.norm_eq_abs, abs_of_pos hrHat_pos,
        ← hr_eq] at htri
      linarith only [htri, hrHat_range.2, hr_pos]
    have hriT_hi3 : riT ≤ 3 * N := by
      rw [hriT_eq, show xc - (m + rHat • planarDir θi) = (xc - m) - rHat • planarDir θi by abel]
      have htri := norm_sub_le (xc - m) (rHat • planarDir θi)
      rw [norm_smul, norm_planarDir, mul_one, Real.norm_eq_abs, abs_of_pos hrHat_pos,
        ← hr_eq] at htri
      linarith only [htri, hr_hi, hrHat_range.2, hN_pos]
    have hriT_diff : |riT - riE| ≤ M_r := by
      have hid : (xc - (m + rHat • planarDir θi)) - (xc - (m + r • planarDir θi)) =
          (r - rHat) • planarDir θi := by
        rw [sub_sub_sub_cancel_left, add_sub_add_left_eq_sub, sub_smul]
      calc |riT - riE|
          ≤ ‖(xc - (m + rHat • planarDir θi)) - (xc - (m + r • planarDir θi))‖ := by
            rw [hriT_eq, hriE_eq]; exact abs_norm_sub_norm_le _ _
        _ = ‖(r - rHat) • planarDir θi‖ := by rw [hid]
        _ = |rHat - r| := by
            rw [norm_smul, norm_planarDir, mul_one, Real.norm_eq_abs, abs_sub_comm]
        _ ≤ M_r := hrHat_err
    have hlami_nn : 0 ≤ lami := distParam_nonneg v D pi.1 pi.2 xc
    have hlami_sq : v * D * lami ^ 2 = riT ^ 2 + ‖xd - xs‖ ^ 2 / 4 := by
      have hid := norm_sub_midpoint_sq_eq hv hD pi.1 pi.2 xc
      have hsub : pi.1 - pi.2 = xd - xs := by
        simp only [pi, shiftedPair_apply]; abel
      have hriT_sq : riT ^ 2 = ‖xc - (2 : ℝ)⁻¹ • (pi.1 + pi.2)‖ ^ 2 := by
        change (sphereRadius v D lami pi.1 pi.2) ^ 2 = _
        dsimp [lami]
        rw [sphereRadius_exact hv hD, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      rw [← hriT_sq, hsub] at hid
      dsimp [lami]
      linarith only [hid]
    have hlami_le3 : lami ≤ 3 * lam := by
      have hsq : lami ^ 2 ≤ (3 * lam) ^ 2 := by
        have hriT_nn : 0 ≤ riT := le_trans (by positivity : 0 ≤ θ * N) hriT_lo
        have h1 : riT ^ 2 ≤ (3 * r) ^ 2 := pow_le_pow_left₀ hriT_nn hriT_le3r 2
        have h2 : v * D * lami ^ 2 ≤ 9 * (v * D * lam ^ 2) := by
          nlinarith only [h1, hlami_sq, hlam_sq_eq, sq_nonneg ‖xd - xs‖]
        rw [mul_pow]
        nlinarith only [h2, show 0 < v * D by positivity]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    have hlami_lo_N : θ * N / s ≤ lami := by
      have hsq : (θ * N / s) ^ 2 ≤ lami ^ 2 := by
        have h1 : (θ * N) ^ 2 ≤ v * D * lami ^ 2 := by
          have h2 := pow_le_pow_left₀ (by positivity) hriT_lo 2
          linarith only [h2, hlami_sq, sq_nonneg ‖xd - xs‖]
        rw [div_pow, hs_sq, div_le_iff₀ (by positivity)]; linarith only [h1]
      exact le_of_pow_le_pow_left₀ two_ne_zero hlami_nn hsq
    have hlami_ge_half : (θ / 2 : ℝ) * lam ≤ lami := by
      have h1 : (θ / 2 : ℝ) * lam ≤ (θ / 2 : ℝ) * ((3 / 2 : ℝ) * N / s) :=
        mul_le_mul_of_nonneg_left hlam_hi (by positivity)
      have h2 : (θ / 2 : ℝ) * ((3 / 2 : ℝ) * N / s) ≤ θ * N / s := by
        rw [show (θ / 2 : ℝ) * ((3 / 2 : ℝ) * N / s) = (3 / 4 : ℝ) * (θ * N / s) by ring]
        linarith only [show 0 ≤ θ * N / s by positivity]
      linarith only [h1, h2, hlami_lo_N]
    have hlami_hi : lami ≤ 4 * N / s := by
      have hsq : lami ^ 2 ≤ (4 * N / s) ^ 2 := by
        have hriT_nn : 0 ≤ riT := le_trans (by positivity : 0 ≤ θ * N) hriT_lo
        have h1 : riT ^ 2 ≤ (3 * N) ^ 2 := pow_le_pow_left₀ hriT_nn hriT_hi3 2
        have h2 : v * D * lami ^ 2 ≤ (4 * N) ^ 2 := by
          linarith only [h1, hlami_sq, hxdxs_bd, sq_nonneg N]
        rw [div_pow, hs_sq, le_div_iff₀ (by positivity)]; linarith only [h2]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    have hlami_pos : 0 < lami := lt_of_lt_of_le (by positivity) hlami_lo_N
    have hlami_Λ₁ : Λ₁ ≤ lami := by
      have h1 : Λ₁ ≤ θ * N / s := by
        calc Λ₁ = θ * ((4 / 3 : ℝ) * s * Λ₁ / θ) * (3 / 4) / s := by
              field_simp [hs.ne', hθ0.ne']
          _ ≤ θ * N * (3 / 4) / s := by gcongr
          _ ≤ θ * N * 1 / s := by gcongr; norm_num
          _ = θ * N / s := by ring
      linarith only [h1, hlami_lo_N]
    have hlami_M : 2 * M_lam ≤ lami := by
      have h1 : 2 * M_lam ≤ θ * N / s := by
        calc 2 * M_lam = θ * ((8 / 3 : ℝ) * s * M_lam / θ) * (3 / 4) / s := by
              field_simp [hs.ne', hθ0.ne']; ring
          _ ≤ θ * N * (3 / 4) / s := by gcongr
          _ ≤ θ * N * 1 / s := by gcongr; norm_num
          _ = θ * N / s := by ring
      linarith only [h1, hlami_lo_N]
    obtain ⟨hcondi, hαi_lo⟩ := largeLifetimeCondition_of_le hk hlami_pos hlami_le3 hcond3 hα3
    have hαi_hi : largeLifetimeAlpha k lami ℓ ≤ A' := by
      have h := largeLifetimeAlpha_le_of_mul_le hk hlam_pos (by positivity : 0 < θ / 2)
        hlami_ge_half hcond hα_hi
      rw [inv_div] at h
      exact h.trans hsq_A
    obtain ⟨hti, herr_lami⟩ := herr_lam hv hD hk hβ hlami_Λ₁ hxc2 hκ_ge hκ_le hαi_lo hαi_hi hcondi
    have hdomi : 3 * v * D * (4 * N / s) * M_lam ≤ (3 / 4 : ℝ) * (θ * N) ^ 2 := by
      have h1 : 3 * v * D * (4 * N / s) * M_lam = 12 * s * M_lam * N := by
        rw [show (3 : ℝ) * v * D * (4 * N / s) * M_lam =
          12 * (v * D) * N * M_lam / s by ring, ← hs_sq]
        field_simp [hs.ne']
      rw [h1]
      have h2 : 12 * s * M_lam ≤ (3 / 4 : ℝ) * θ ^ 2 * N := by
        rw [show (3 / 4 : ℝ) * θ ^ 2 * N = N * ((3 / 4 : ℝ) * θ ^ 2) by ring,
          ← div_le_iff₀ (by positivity : 0 < (3 / 4 : ℝ) * θ ^ 2),
          show 12 * s * M_lam / ((3 / 4 : ℝ) * θ ^ 2) = 16 * s * M_lam / θ ^ 2 by ring]
        exact hN_r1
      have h3 := mul_le_mul_of_nonneg_right h2 hN_pos.le
      nlinarith only [h3]
    obtain ⟨hriHat_lo, hriHat_hi, hriHat_err⟩ := sphereRadius_perturb_bounds hv hD
      (by positivity : 0 < θ * N)
      (calc θ * N ≤ 1 * N := mul_le_mul_of_nonneg_right hθ1 hN_pos.le
        _ ≤ 3 * N := by linarith only [hN_pos])
      hM_lam.le (by positivity : 0 < 4 * N / s) hlami_M hlami_hi hriT_lo hriT_hi3 herr_lami hdomi
    have hriHat_err' : |riHat - riT| ≤ M_r1 := by
      have heq : 4 * v * D * (4 * N / s) / (θ * N) * M_lam = M_r1 := by
        rw [show 4 * v * D * (4 * N / s) / (θ * N) * M_lam =
          16 * (v * D) * N * M_lam / (s * θ * N) by ring, ← hs_sq]
        dsimp [M_r1]; field_simp [hs.ne', hN_pos.ne', hθ0.ne']
      rw [heq] at hriHat_err
      exact hriHat_err
    have hri_tot : |riHat - riE| ≤ M_r1 + M_r := by
      have := abs_sub_le riHat riT riE
      linarith only [this, hriHat_err', hriT_diff]
    have hriHat_lo' : θ * N / 2 ≤ riHat := hriHat_lo
    have hriHat_hi' : riHat ≤ 6 * N := by
      change sphereRadius v D lamiHat pi.1 pi.2 ≤ 6 * N
      linarith only [hriHat_hi]
    exact ⟨hti, lt_of_lt_of_le (by positivity) hriHat_lo', hriHat_hi', hriE_hi,
      le_trans (by positivity) hriE_lo, hri_tot⟩
  obtain ⟨ht1, hr1Hat_pos, hr1Hat_hi, hr1E_hi, hr1E_nn, hr1_err⟩ := hshift_bounds (θi := θ₁)
  obtain ⟨ht2, hr2Hat_pos, hr2Hat_hi, hr2E_hi, hr2E_nn, hr2_err⟩ := hshift_bounds (θi := θ₂)
  have hHE : (θ * N) ^ 2 ≤ r₁E ^ 2 + r₂E ^ 2 - (r₁E ^ 4 + r₂E ^ 4) / (4 * r ^ 2) - r ^ 2 := by
    rw [reconstructTarget_exact_height_sq hv hD hxd hxs hxc hortho]
    exact pow_le_pow_left₀ (by positivity) hcone 2
  have hH_lo : ((θ / 2 : ℝ) * N) ^ 2 ≤
      r₁E ^ 2 + r₂E ^ 2 - (r₁E ^ 4 + r₂E ^ 4) / (4 * r ^ 2) - r ^ 2 := by
    have h1 : ((θ / 2 : ℝ) * N) ^ 2 ≤ (θ * N) ^ 2 := by
      have : (θ / 2 : ℝ) * N ≤ θ * N := by linarith only [mul_pos hθ0 hN_pos]
      exact pow_le_pow_left₀ (by positivity) this 2
    exact h1.trans hHE
  have hH_lip := height_sq_lip_bound (rMin := (1 / 2 : ℝ) * N) (rMax := 6 * N)
    (r := r) (r₁ := r₁E) (r₂ := r₂E) (r' := rHat) (r₁' := r₁Hat) (r₂' := r₂Hat)
    (by positivity) (by linarith only [hN_pos]) (by linarith only [hr_lo, hN_pos])
    (by linarith only [hr_hi, hN_pos]) hrHat_range.1 (by linarith only [hrHat_hi, hN_pos])
    hr1E_nn (by linarith only [hr1E_hi, hN_pos]) hr1Hat_pos.le hr1Hat_hi
    hr2E_nn (by linarith only [hr2E_hi, hN_pos]) hr2Hat_pos.le hr2Hat_hi
  have hH'_lo : ((θ / 2 : ℝ) * N) ^ 2 ≤
      r₁Hat ^ 2 + r₂Hat ^ 2 - (r₁Hat ^ 4 + r₂Hat ^ 4) / (4 * rHat ^ 2) - rHat ^ 2 := by
    have hcoeff : 4 * (6 * N) + (6 * N) ^ 5 / ((1 / 2 : ℝ) * N) ^ 4 = 124440 * N := by
      field_simp [hN_pos.ne']; ring
    have hdiff_sum : |rHat - r| + |r₁Hat - r₁E| + |r₂Hat - r₂E| ≤ M_sum := by
      dsimp [M_sum]; linarith only [hrHat_err, hr1_err, hr2_err]
    have hdiff_H : |(r₁Hat ^ 2 + r₂Hat ^ 2 - (r₁Hat ^ 4 + r₂Hat ^ 4) / (4 * rHat ^ 2) - rHat ^ 2) -
        (r₁E ^ 2 + r₂E ^ 2 - (r₁E ^ 4 + r₂E ^ 4) / (4 * r ^ 2) - r ^ 2)| ≤
        (3 / 4 : ℝ) * θ ^ 2 * N ^ 2 := by
      have h1 : (4 * (6 * N) + (6 * N) ^ 5 / ((1 / 2 : ℝ) * N) ^ 4) *
          (|rHat - r| + |r₁Hat - r₁E| + |r₂Hat - r₂E|) ≤ 124440 * N * M_sum := by
        rw [hcoeff]
        exact mul_le_mul_of_nonneg_left hdiff_sum (by positivity)
      have h2 : 124440 * M_sum ≤ (3 / 4 : ℝ) * θ ^ 2 * N := by
        rw [show (3 / 4 : ℝ) * θ ^ 2 * N = N * ((3 / 4 : ℝ) * θ ^ 2) by ring,
          ← div_le_iff₀ (by positivity : 0 < (3 / 4 : ℝ) * θ ^ 2),
          show 124440 * M_sum / ((3 / 4 : ℝ) * θ ^ 2) = 165920 * M_sum / θ ^ 2 by ring]
        calc 165920 * M_sum / θ ^ 2 ≤ 166000 * M_sum / θ ^ 2 := by gcongr; norm_num
          _ ≤ N := hN_H
      have h3 := mul_le_mul_of_nonneg_right h2 hN_pos.le
      have h4 : 124440 * N * M_sum = 124440 * M_sum * N := by ring
      nlinarith only [hH_lip, h1, h3, h4]
    have h1 := (abs_le.mp hdiff_H).1
    linarith only [h1, hHE]
  have hlip := reconstructTarget_lipschitz_explicit (rMin := (1 / 2 : ℝ) * N) (rMax := 6 * N)
    (hMin := (θ / 2 : ℝ) * N) (xd := xd) (xs := xs) (θ₁ := θ₁) (θ₂ := θ₂)
    (r := r) (r₁ := r₁E) (r₂ := r₂E) (r' := rHat) (r₁' := r₁Hat) (r₂' := r₂Hat)
    (by positivity) (by linarith only [hN_pos]) (by positivity)
    (by linarith only [hr_lo, hN_pos]) (by linarith only [hr_hi, hN_pos])
    hrHat_range.1 (by linarith only [hrHat_hi, hN_pos])
    hr1E_nn (by linarith only [hr1E_hi, hN_pos]) hr1Hat_pos.le hr1Hat_hi
    hr2E_nn (by linarith only [hr2E_hi, hN_pos]) hr2Hat_pos.le hr2Hat_hi hH_lo hH'_lo
  have hL_eq : 4 * (1 + (6 * N) ^ 2 / (2 * ((1 / 2 : ℝ) * N) ^ 2) +
      (6 * N) ^ 2 / ((1 / 2 : ℝ) * N) ^ 2) +
      (4 * (6 * N) + (6 * N) ^ 5 / ((1 / 2 : ℝ) * N) ^ 4) / (2 * ((θ / 2 : ℝ) * N)) = L_geom := by
    dsimp [L_geom]; field_simp [hN_pos.ne', hθ0.ne']
  rw [hL_eq, reconstructTarget_eq_target hv hD hxd hxs hxc hortho] at hlip
  have hxcInv_err : ‖xcInv - xc‖ ≤ C := by
    calc ‖xcInv - xc‖ ≤ L_geom * (|rHat - r| + |r₁Hat - r₁E| + |r₂Hat - r₂E|) := hlip
      _ ≤ L_geom * M_sum :=
          mul_le_mul_of_nonneg_left (by dsimp [M_sum]; linarith only [hrHat_err, hr1_err, hr2_err])
            hL_geom.le
      _ = C := rfl
  refine ⟨ht, ht1, ht2, hrHat_pos, hr1Hat_pos, hr2Hat_pos, hxcInv_err, ?_⟩
  rw [relReconError_apply, norm_sub_rev]
  exact div_le_div_of_nonneg_right hxcInv_err hN_pos.le

end Papers.arxiv_2502_01037
