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
public import Papers.arxiv_2502_01037.ZeroLifetimePeak

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Lifetime Approximate Peak Time and Asymptotic Expansion

Formalization of Definition 2.2 (`\label{def_lzero}`, `\eqref{ellsmalldef}`), Theorem 2.3
(`\label{thm_lzero}`, `\eqref{asympofpeak1}`), and the asymptotic profile `t_{peak}^s`
(`\eqref{asymptotic1}`) from Chen, Eom, Nakamura, and Nishimura (`arXiv:2502.01037`, CC BY 4.0)
in Lean with standard axioms.

## Source correspondence & errata (`arXiv.tex`)

- Definition 2.2 (lines 353–361): `IsSmallLifetimePeakRoot`,
  `exists_smallLifetimePeakRoot_lt_zeroLifetimeApproxPeakTime`, `exists_two_smallLifetimePeakRoots`,
  `existsUnique_isSmallLifetimePeakRoot_gt`, `smallLifetimeApproxPeakTime`. Erratum: on `(0, ∞)`
  there is a second spurious root in `(0, t_0)` where `t^4 (P(t) - ℓ (P'(t) + P(t)^2))` changes
  sign from `-ℓ λ^4 < 0` at `0` to `-ℓ t_0^4 P'(t_0) > 0` at `t_0`; uniqueness holds on `(t_0, ∞)`.
- Theorem 2.3 (lines 363–478) & Section 3 (`\eqref{asymptotic1}`, lines 657–663):
  `smallLifetimeAsympProfile`, `smallLifetimeApproxPeakTime_sub_zeroLifetimeApproxPeakTime_asymp`,
  `smallLifetimeApproxPeakTime_asymp`, `smallLifetimeApproxPeakTime_asymp_of_horiz_bound`, and
  `smallLifetimeApproxPeakTime_asymp_counterexample_fixed_depth`. Erratum: `\eqref{asympofpeak1}`
  requires depth control `|x_{c3} - √(v D) λ| ≤ M` (automatic for bounded horizontal offsets);
  fixing `x_{c3} = 1` as `λ → ∞` leaves an error `> 1 / 8`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2502_01037

local notation "P" => asymptoticLogDeriv
local notation "t₀" => zeroLifetimeApproxPeakTime

/-! ### Small-lifetime critical-point equation (Definition 2.2) -/

/-- Critical-point condition `t > 0` and `P(t) = ℓ (P'(t) + P(t)²)` (`\eqref{ellsmalldef}`). -/
def IsSmallLifetimePeakRoot (v D k β lam xc3 ℓ t : ℝ) : Prop :=
  0 < t ∧ P v D k β lam xc3 t =
    ℓ * (deriv (P v D k β lam xc3) t + (P v D k β lam xc3 t) ^ 2)

/-- Defining formula for `IsSmallLifetimePeakRoot`. -/
theorem isSmallLifetimePeakRoot_def (v D k β lam xc3 ℓ t : ℝ) :
    IsSmallLifetimePeakRoot v D k β lam xc3 ℓ t =
      (0 < t ∧ P v D k β lam xc3 t =
        ℓ * (deriv (P v D k β lam xc3) t + (P v D k β lam xc3 t) ^ 2)) := by rfl

/-- Equivalence characterization for `IsSmallLifetimePeakRoot`. -/
@[simp]
theorem isSmallLifetimePeakRoot_iff (v D k β lam xc3 ℓ t : ℝ) :
    IsSmallLifetimePeakRoot v D k β lam xc3 ℓ t ↔
      0 < t ∧ P v D k β lam xc3 t =
        ℓ * (deriv (P v D k β lam xc3) t + (P v D k β lam xc3 t) ^ 2) := Iff.rfl

private def smallLifetimeResidual (v D k β lam xc3 ℓ t : ℝ) : ℝ :=
  P v D k β lam xc3 t - ℓ * (deriv (P v D k β lam xc3) t + (P v D k β lam xc3 t) ^ 2)

private lemma isSmallLifetimePeakRoot_iff_residual {v D k β lam xc3 ℓ t : ℝ} :
    IsSmallLifetimePeakRoot v D k β lam xc3 ℓ t ↔
      0 < t ∧ smallLifetimeResidual v D k β lam xc3 ℓ t = 0 := by
  rw [isSmallLifetimePeakRoot_iff, smallLifetimeResidual, sub_eq_zero]

private lemma mul_inv_pow_le_div {c a b : ℝ} {n : ℕ} (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b) :
    c * (b ^ n)⁻¹ ≤ c / a ^ n := by
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos ha n) (pow_le_pow_left₀ ha.le hab n)) hc

private lemma hasDerivAt_deriv_asymptoticLogDeriv (v D k β lam xc3 : ℝ) {t : ℝ} (ht : t ≠ 0)
    (hden : xc3 + β * v * D * t ≠ 0) :
    HasDerivAt (deriv (P v D k β lam xc3))
      (-3 * (t ^ 3)⁻¹ + 6 * lam ^ 2 * (t ^ 4)⁻¹ -
        4 * (β * v * D) ^ 3 * ((xc3 + β * v * D * t) ^ 3)⁻¹) t := by
  have hev : deriv (P v D k β lam xc3) =ᶠ[𝓝 t]
      fun τ ↦ (3 / 2 : ℝ) * (τ ^ 2)⁻¹ - 2 * lam ^ 2 * (τ ^ 3)⁻¹ +
        2 * (β * v * D) ^ 2 * ((xc3 + β * v * D * τ) ^ 2)⁻¹ := by
    filter_upwards [isOpen_ne.eventually_mem ht, (isOpen_ne.preimage
      (by fun_prop : Continuous fun τ ↦ xc3 + β * v * D * τ)).eventually_mem hden] with τ hτ hτd
    exact deriv_asymptoticLogDeriv v D k β lam xc3 hτ hτd
  have d1 : HasDerivAt (fun τ : ℝ ↦ (3 / 2 : ℝ) * (τ ^ 2)⁻¹) (-3 * (t ^ 3)⁻¹) t :=
    (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)).const_mul (3 / 2 : ℝ)).congr_deriv
      (by field_simp [ht]; ring)
  have d2 : HasDerivAt (fun τ : ℝ ↦ 2 * lam ^ 2 * (τ ^ 3)⁻¹) (-6 * lam ^ 2 * (t ^ 4)⁻¹) t :=
    (((hasDerivAt_pow 3 t).inv (pow_ne_zero 3 ht)).const_mul (2 * lam ^ 2)).congr_deriv
      (by field_simp [ht]; ring)
  have hd3 : HasDerivAt (fun τ : ℝ ↦ xc3 + β * v * D * τ) (β * v * D) t := by
    simpa using ((hasDerivAt_id' t).const_mul (β * v * D)).const_add xc3
  have d3 : HasDerivAt (fun τ : ℝ ↦ 2 * (β * v * D) ^ 2 * ((xc3 + β * v * D * τ) ^ 2)⁻¹)
      (-4 * (β * v * D) ^ 3 * ((xc3 + β * v * D * t) ^ 3)⁻¹) t :=
    (((hd3.pow 2).inv (pow_ne_zero 2 hden)).const_mul
      (2 * (β * v * D) ^ 2)).congr_deriv (by simp only [Pi.pow_apply]; field_simp [hden]; ring)
  exact (((d1.sub d2).add d3).congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma deriv_deriv_asymptoticLogDeriv (v D k β lam xc3 : ℝ) {t : ℝ} (ht : t ≠ 0)
    (hden : xc3 + β * v * D * t ≠ 0) :
    deriv (deriv (P v D k β lam xc3)) t =
      -3 * (t ^ 3)⁻¹ + 6 * lam ^ 2 * (t ^ 4)⁻¹ -
        4 * (β * v * D) ^ 3 * ((xc3 + β * v * D * t) ^ 3)⁻¹ :=
  (hasDerivAt_deriv_asymptoticLogDeriv v D k β lam xc3 ht hden).deriv

private lemma abs_deriv2_asymptoticLogDeriv_le {v D k β lam xc3 t : ℝ}
    (ha : 0 ≤ β * v * D) (ht : 0 < t) (hden : 0 < xc3 + β * v * D * t) :
    |deriv (deriv (P v D k β lam xc3)) t| ≤
      3 * (t ^ 3)⁻¹ + 6 * lam ^ 2 * (t ^ 4)⁻¹ +
        4 * (β * v * D) ^ 3 * ((xc3 + β * v * D * t) ^ 3)⁻¹ := by
  rw [deriv_deriv_asymptoticLogDeriv v D k β lam xc3 ht.ne' hden.ne']
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [show -3 * (t ^ 3)⁻¹ = -(3 * (t ^ 3)⁻¹) by ring, abs_neg]
    exact le_of_eq (abs_of_nonneg (by positivity))
  · exact le_of_eq (abs_of_nonneg (by positivity))
  · exact le_of_eq (abs_of_nonneg (by positivity))

private lemma hasDerivAt_smallLifetimeResidual (v D k β lam xc3 ℓ : ℝ) {t : ℝ} (ht : t ≠ 0)
    (hden : xc3 + β * v * D * t ≠ 0) :
    HasDerivAt (smallLifetimeResidual v D k β lam xc3 ℓ)
      (deriv (P v D k β lam xc3) t - ℓ * (deriv (deriv (P v D k β lam xc3)) t +
        2 * P v D k β lam xc3 t * deriv (P v D k β lam xc3) t)) t := by
  have dP := hasDerivAt_asymptoticLogDeriv v D k β lam xc3 ht hden
  rw [← deriv_asymptoticLogDeriv v D k β lam xc3 ht hden] at dP
  have dP2 := hasDerivAt_deriv_asymptoticLogDeriv v D k β lam xc3 ht hden
  rw [← deriv_deriv_asymptoticLogDeriv v D k β lam xc3 ht hden] at dP2
  have dPsq : HasDerivAt (fun τ ↦ (P v D k β lam xc3 τ) ^ 2)
      (2 * P v D k β lam xc3 t * deriv (P v D k β lam xc3) t) t :=
    (dP.pow 2).congr_deriv (by ring)
  exact (dP.sub ((dP2.add dPsq).const_mul ℓ)).congr_deriv (by ring)

private lemma continuousOn_smallLifetimeResidual_Ioi {v D k β lam xc3 ℓ : ℝ}
    (hv : 0 ≤ v) (hD : 0 ≤ D) (hβ : 0 ≤ β) (hxc3 : 0 < xc3) :
    ContinuousOn (smallLifetimeResidual v D k β lam xc3 ℓ) (Set.Ioi 0) := fun t (ht : 0 < t) ↦
  (hasDerivAt_smallLifetimeResidual v D k β lam xc3 ℓ ht.ne'
    (by positivity : 0 < xc3 + β * v * D * t).ne').continuousAt.continuousWithinAt

private lemma mvt_abs_sub_le_Icc {f f' : ℝ → ℝ} {a b M : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hf_bd : ∀ x ∈ Set.Icc a b, |f' x| ≤ M)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : |f y - f x| ≤ M * |y - x| := by
  have hcont : ContinuousOn f (Set.Icc a b) := fun z hz ↦ (hf z hz).continuousAt.continuousWithinAt
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope f f' hxy
      (hcont.mono (Set.Icc_subset_Icc hx.1 hy.2))
      fun z hz ↦ hf z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
    rw [(div_eq_iff (sub_ne_zero.mpr hxy.ne')).mp hξ_eq.symm, abs_mul, abs_of_pos (sub_pos.mpr hxy)]
    exact mul_le_mul_of_nonneg_right
      (hf_bd ξ ⟨hx.1.trans hξ.1.le, hξ.2.le.trans hy.2⟩) (sub_nonneg.mpr hxy.le)
  · simp
  · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope f f' hyx
      (hcont.mono (Set.Icc_subset_Icc hy.1 hx.2))
      fun z hz ↦ hf z ⟨hy.1.trans hz.1.le, hz.2.le.trans hx.2⟩
    rw [abs_sub_comm (f y), abs_sub_comm y, (div_eq_iff (sub_ne_zero.mpr hyx.ne')).mp hξ_eq.symm,
      abs_mul, abs_of_pos (sub_pos.mpr hyx)]
    exact mul_le_mul_of_nonneg_right
      (hf_bd ξ ⟨hy.1.trans hξ.1.le, hξ.2.le.trans hx.2⟩) (sub_nonneg.mpr hyx.le)

private lemma hasDerivAt_asymptoticLogDeriv_pos {v D k β lam xc3 t : ℝ}
    (hv : 0 ≤ v) (hD : 0 ≤ D) (hβ : 0 ≤ β) (hxc3 : 0 < xc3) (ht : 0 < t) :
    HasDerivAt (P v D k β lam xc3) (deriv (P v D k β lam xc3) t) t := by
  have hden : xc3 + β * v * D * t ≠ 0 := (by positivity : 0 < xc3 + β * v * D * t).ne'
  have dP := hasDerivAt_asymptoticLogDeriv v D k β lam xc3 ht.ne' hden
  rwa [← deriv_asymptoticLogDeriv v D k β lam xc3 ht.ne' hden] at dP

private lemma hasDerivAt_deriv_asymptoticLogDeriv_pos {v D k β lam xc3 t : ℝ}
    (hv : 0 ≤ v) (hD : 0 ≤ D) (hβ : 0 ≤ β) (hxc3 : 0 < xc3) (ht : 0 < t) :
    HasDerivAt (deriv (P v D k β lam xc3)) (deriv (deriv (P v D k β lam xc3)) t) t := by
  have hden : xc3 + β * v * D * t ≠ 0 := (by positivity : 0 < xc3 + β * v * D * t).ne'
  have d2 := hasDerivAt_deriv_asymptoticLogDeriv v D k β lam xc3 ht.ne' hden
  rwa [← deriv_deriv_asymptoticLogDeriv v D k β lam xc3 ht.ne' hden] at d2

private lemma mvt_asymptoticLogDeriv_slope_le {v D k β lam xc3 b c : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hb : t₀ v D k β lam xc3 < b)
    (hderiv : ∀ ξ ∈ Set.Ioo (t₀ v D k β lam xc3) b, deriv (P v D k β lam xc3) ξ ≤ -c) :
    P v D k β lam xc3 b ≤ -c * (b - t₀ v D k β lam xc3) := by
  have ht₀ := zeroLifetimeApproxPeakTime_pos hv hD hk hβ hlam hxc3
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (P v D k β lam xc3)
    (deriv (P v D k β lam xc3)) hb
    (fun τ hτ ↦ (hasDerivAt_asymptoticLogDeriv_pos hv.le hD.le hβ.le hxc3
      (lt_of_lt_of_le ht₀ hτ.1)).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ hasDerivAt_asymptoticLogDeriv_pos hv.le hD.le hβ.le hxc3 (lt_trans ht₀ hτ.1))
  rw [asymptoticLogDeriv_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc3, sub_zero] at hξ_eq
  rw [(div_eq_iff (sub_ne_zero.mpr hb.ne')).mp hξ_eq.symm]
  exact mul_le_mul_of_nonneg_right (hderiv ξ hξ) (sub_nonneg.mpr hb.le)

/-! ### Spurious root on `(0, t₀)` and non-uniqueness on `(0, ∞)` -/

/-- For every `ℓ > 0` and positive parameters, there exists a spurious root of `\eqref{ellsmalldef}`
strictly below the zero-lifetime peak time `t₀`. -/
theorem exists_smallLifetimePeakRoot_lt_zeroLifetimeApproxPeakTime {v D k β lam xc3 ℓ : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hℓ : 0 < ℓ) :
    ∃ t : ℝ, t < t₀ v D k β lam xc3 ∧ IsSmallLifetimePeakRoot v D k β lam xc3 ℓ t := by
  let a := β * v * D; have ha : 0 < a := by positivity
  have ht₀ : 0 < t₀ v D k β lam xc3 := zeroLifetimeApproxPeakTime_pos hv hD hk hβ hlam hxc3
  let Q : ℝ → ℝ := fun t ↦ -k * t ^ 2 - (3 / 2 : ℝ) * t + lam ^ 2 - 2 * a * t ^ 2 / (xc3 + a * t)
  let G : ℝ → ℝ := fun t ↦ t ^ 2 * Q t -
    ℓ * ((3 / 2 : ℝ) * t ^ 2 - 2 * lam ^ 2 * t + 2 * a ^ 2 * t ^ 4 / (xc3 + a * t) ^ 2 + Q t ^ 2)
  have hG_eq : ∀ t : ℝ, 0 < t → G t = t ^ 4 * smallLifetimeResidual v D k β lam xc3 ℓ t := by
    intro t ht; have hden : xc3 + a * t ≠ 0 := by positivity
    have hQt : Q t = t ^ 2 * P v D k β lam xc3 t :=
      (mul_sq_asymptoticLogDeriv_eq v D k β lam xc3 ht.ne').symm
    dsimp [G]; rw [hQt, smallLifetimeResidual, deriv_asymptoticLogDeriv v D k β lam xc3 ht.ne' hden]
    dsimp [a] at hden ⊢; field_simp [ht.ne', hden]
  have hG0 : G 0 < 0 := by dsimp [G, Q]; norm_num; positivity
  have hGt₀ : 0 < G (t₀ v D k β lam xc3) := by
    rw [hG_eq _ ht₀, smallLifetimeResidual,
      asymptoticLogDeriv_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc3]
    have hdP := deriv_asymptoticLogDeriv_zeroLifetimeApproxPeakTime_neg hv hD hk hβ hlam hxc3
    exact mul_pos (pow_pos ht₀ 4) (by nlinarith)
  have hcont : ContinuousOn G (Set.Icc 0 (t₀ v D k β lam xc3)) := by
    have hQ : ContinuousOn Q (Set.Icc 0 (t₀ v D k β lam xc3)) :=
      (Continuous.continuousOn (by fun_prop)).sub ((Continuous.continuousOn (by fun_prop)).div
        (Continuous.continuousOn (by fun_prop)) fun t ht ↦ by have := ht.1; positivity)
    exact ((Continuous.continuousOn (by fun_prop)).mul hQ).sub
      (ContinuousOn.const_smul (((Continuous.continuousOn (by fun_prop)).add
        ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
          fun t ht ↦ by have := ht.1; positivity)).add (hQ.pow 2)) ℓ)
  obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc ht₀.le hcont ⟨hG0.le, hGt₀.le⟩
  have ht_pos : 0 < t := ht_icc.1.lt_of_ne (by rintro rfl; linarith)
  refine ⟨t, ht_icc.2.lt_of_ne (by rintro rfl; linarith),
    isSmallLifetimePeakRoot_iff_residual.mpr ⟨ht_pos, ?_⟩⟩
  exact (mul_eq_zero.mp (by rw [← hG_eq t ht_pos, ht_eq])).resolve_left (pow_ne_zero 4 ht_pos.ne')

/-! ### Existence and uniqueness on `(t₀, ∞)` for small `ℓ > 0` -/

private lemma abs_deriv_asymptoticLogDeriv_sub_le {v D k β lam xc3 u t : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hβ : 0 < β) (hxc3 : 0 < xc3) (hu : 0 < u) (hle : u ≤ t) :
    |deriv (P v D k β lam xc3) t - deriv (P v D k β lam xc3) u| ≤
      (3 / u ^ 3 + 6 * lam ^ 2 / u ^ 4 + 4 * (β * v * D) ^ 3 / xc3 ^ 3) * (t - u) := by
  let a := β * v * D; have ha : 0 < a := by positivity
  have hmvt := mvt_abs_sub_le_Icc (M := 3 / u ^ 3 + 6 * lam ^ 2 / u ^ 4 + 4 * a ^ 3 / xc3 ^ 3)
    (fun τ hτ ↦ hasDerivAt_deriv_asymptoticLogDeriv_pos hv.le hD.le hβ.le hxc3
      (lt_of_lt_of_le hu hτ.1))
    (fun τ hτ ↦ by
      have hτ_pos : 0 < τ := lt_of_lt_of_le hu hτ.1
      have htri := abs_deriv2_asymptoticLogDeriv_le (v := v) (D := D) (k := k) (β := β)
        (lam := lam) ha.le hτ_pos (by positivity : 0 < xc3 + β * v * D * τ)
      have h1 := mul_inv_pow_le_div (c := 3) (a := u) (b := τ) (n := 3) (by norm_num) hu hτ.1
      have h2 := mul_inv_pow_le_div (c := 6 * lam ^ 2) (a := u) (b := τ) (n := 4)
        (by positivity) hu hτ.1
      have h3 := mul_inv_pow_le_div (c := 4 * a ^ 3) (a := xc3) (b := xc3 + a * τ) (n := 3)
        (by positivity) hxc3 (by linarith [mul_pos ha hτ_pos])
      dsimp [a] at h3; linarith)
    ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
  rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hmvt

private lemma deriv_asymptoticLogDeriv_ge_neg_two_mul_div {v D k β lam xc3 u t : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hβ : 0 < β) (hxc3 : 0 < xc3) (hu : 0 < u) (hle : u ≤ t) :
    -(2 * lam ^ 2 / u ^ 3) ≤ deriv (P v D k β lam xc3) t := by
  have ht : 0 < t := lt_of_lt_of_le hu hle
  rw [deriv_asymptoticLogDeriv v D k β lam xc3 ht.ne' (by positivity : 0 < xc3 + β * v * D * t).ne']
  have h3 := mul_inv_pow_le_div (c := 2 * lam ^ 2) (a := u) (b := t) (n := 3) (by positivity) hu hle
  linarith [show (0 : ℝ) ≤ (3 / 2 : ℝ) * (t ^ 2)⁻¹ by positivity,
    show (0 : ℝ) ≤ 2 * (β * v * D) ^ 2 * ((xc3 + β * v * D * t) ^ 2)⁻¹ by positivity]

/-- Existence and uniqueness of the small-lifetime approximate peak time root `t > t₀` of
`\eqref{ellsmalldef}` for sufficiently small `ℓ > 0`, localized in `(t₀, t₀ + 2 ℓ)`. -/
theorem existsUnique_isSmallLifetimePeakRoot_gt {v D k β lam xc3 : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3) :
    ∃ ℓ₀ > 0, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ →
      (∃! t : ℝ, t₀ v D k β lam xc3 < t ∧ IsSmallLifetimePeakRoot v D k β lam xc3 ℓ t) ∧
      ∃ t : ℝ, t₀ v D k β lam xc3 < t ∧ t < t₀ v D k β lam xc3 + 2 * ℓ ∧
        IsSmallLifetimePeakRoot v D k β lam xc3 ℓ t := by
  set a := β * v * D; set u := t₀ v D k β lam xc3
  have ha : 0 < a := by positivity
  have hu : 0 < u := zeroLifetimeApproxPeakTime_pos hv hD hk hβ hlam hxc3
  set m := -deriv (P v D k β lam xc3) u
  have hm : 0 < m := neg_pos.mpr
    (deriv_asymptoticLogDeriv_zeroLifetimeApproxPeakTime_neg hv hD hk hβ hlam hxc3)
  set L : ℝ := 3 / u ^ 3 + 6 * lam ^ 2 / u ^ 4 + 4 * a ^ 3 / xc3 ^ 3
  have hL : 0 < L := by positivity
  set δ₀ : ℝ := min 1 (m / (4 * L)); have hδ₀ : 0 < δ₀ := lt_min zero_lt_one (by positivity)
  set Tmax : ℝ := max (u + 2) ((4 / 3 : ℝ) * lam ^ 2 + 1)
  have hTmax_gt : u + δ₀ < Tmax :=
    lt_of_lt_of_le (by linarith [min_le_left 1 (m / (4 * L))] : u + δ₀ < u + 2) (le_max_left _ _)
  have hQ_neg : (u + δ₀) ^ 2 * P v D k β lam xc3 (u + δ₀) < 0 := mul_neg_of_pos_of_neg
    (by positivity) (asymptoticLogDeriv_neg_of_gt_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc3
      (by linarith))
  set c₀ : ℝ := -((u + δ₀) ^ 2 * P v D k β lam xc3 (u + δ₀)) / Tmax ^ 2
  have hc₀ : 0 < c₀ := div_pos (neg_pos.mpr hQ_neg) (by positivity)
  set ℓ₀ : ℝ := min (δ₀ / 2) (c₀ * u ^ 3 / (4 * lam ^ 2))
  refine ⟨ℓ₀, lt_min (by positivity) (by positivity), fun ℓ hℓ hℓ_le ↦ ?_⟩
  have hℓ_δ : 2 * ℓ ≤ δ₀ := by linarith [le_trans hℓ_le (min_le_left _ _)]
  have hℓ_c : ℓ ≤ c₀ * u ^ 3 / (4 * lam ^ 2) := le_trans hℓ_le (min_le_right _ _)
  have hdP_band : ∀ s : ℝ, u ≤ s → s ≤ u + δ₀ →
      -(5 / 4 : ℝ) * m ≤ deriv (P v D k β lam xc3) s ∧
        deriv (P v D k β lam xc3) s ≤ -(3 / 4 : ℝ) * m := by
    intro s hs1 hs2
    have hL_bd : L * (s - u) ≤ m / 4 := by
      calc L * (s - u) ≤ L * δ₀ := mul_le_mul_of_nonneg_left (by linarith) hL.le
        _ ≤ L * (m / (4 * L)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le
        _ = m / 4 := by field_simp [hL.ne']
    have habs := abs_le.mp
      ((abs_deriv_asymptoticLogDeriv_sub_le (k := k) hv hD hβ hxc3 hu hs1).trans hL_bd)
    dsimp [m] at habs ⊢; exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  have hF_u : 0 < smallLifetimeResidual v D k β lam xc3 ℓ u := by
    rw [smallLifetimeResidual, asymptoticLogDeriv_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc3]
    dsimp [m] at hm; nlinarith
  have hF_hi : smallLifetimeResidual v D k β lam xc3 ℓ (u + 2 * ℓ) < 0 := by
    have hP_mvt : P v D k β lam xc3 (u + 2 * ℓ) ≤ -(3 / 4 : ℝ) * m * (2 * ℓ) := by
      have hmvt := mvt_asymptoticLogDeriv_slope_le (c := 3 / 4 * m)
        hv hD hk hβ hlam hxc3 (by linarith : u < u + 2 * ℓ)
        fun ξ hξ ↦ ((hdP_band ξ hξ.1.le (by linarith [hξ.2])).2).trans_eq (by ring)
      rw [add_sub_cancel_left] at hmvt; exact hmvt.trans_eq (by ring)
    have hd_hi := (hdP_band (u + 2 * ℓ) (by linarith) (by linarith)).1
    rw [smallLifetimeResidual]
    have hsq_nn : 0 ≤ ℓ * (P v D k β lam xc3 (u + 2 * ℓ)) ^ 2 := by positivity
    nlinarith
  have hcont_F := continuousOn_smallLifetimeResidual_Ioi (k := k) (lam := lam) (ℓ := ℓ)
    hv.le hD.le hβ.le hxc3
  obtain ⟨t_root, ht_icc, ht_eq⟩ := intermediate_value_Icc' (by linarith : u ≤ u + 2 * ℓ)
    (hcont_F.mono fun τ hτ ↦ lt_of_lt_of_le hu hτ.1) ⟨hF_hi.le, hF_u.le⟩
  have ht_gt : u < t_root := ht_icc.1.lt_of_ne (by rintro rfl; linarith)
  have ht_lt : t_root < u + 2 * ℓ := ht_icc.2.lt_of_ne (by rintro rfl; linarith)
  have hroot_spec : IsSmallLifetimePeakRoot v D k β lam xc3 ℓ t_root :=
    isSmallLifetimePeakRoot_iff_residual.mpr ⟨lt_trans hu ht_gt, ht_eq⟩
  have hF_anti : StrictAntiOn (smallLifetimeResidual v D k β lam xc3 ℓ) (Set.Icc u (u + δ₀)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hcont_F.mono fun τ hτ ↦ lt_of_lt_of_le hu hτ.1) fun τ hτ ↦ ?_
    rw [interior_Icc] at hτ
    have hτ_pos : 0 < τ := lt_trans hu hτ.1; have hden : xc3 + a * τ ≠ 0 := by positivity
    rw [(hasDerivAt_smallLifetimeResidual v D k β lam xc3 ℓ hτ_pos.ne' hden).deriv]
    have hdP := hdP_band τ hτ.1.le hτ.2.le
    have hP_nonpos : P v D k β lam xc3 τ ≤ 0 :=
      (asymptoticLogDeriv_neg_of_gt_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc3 hτ.1).le
    have hd2P_lo : -L ≤ deriv (deriv (P v D k β lam xc3)) τ := by
      rw [deriv_deriv_asymptoticLogDeriv v D k β lam xc3 hτ_pos.ne' hden]
      have h1 := mul_inv_pow_le_div (c := 3) (a := u) (b := τ) (n := 3) (by norm_num) hu hτ.1.le
      have h3 := mul_inv_pow_le_div (c := 4 * a ^ 3) (a := xc3) (b := xc3 + a * τ) (n := 3)
        (by positivity) hxc3 (by linarith [mul_pos ha hτ_pos])
      dsimp [L]; linarith [show (0 : ℝ) ≤ 6 * lam ^ 2 * (τ ^ 4)⁻¹ by positivity,
        show (0 : ℝ) ≤ 6 * lam ^ 2 / u ^ 4 by positivity]
    have hℓ_L : -(m / 8) ≤ ℓ * deriv (deriv (P v D k β lam xc3)) τ := by
      have hm_le : ℓ * (-deriv (deriv (P v D k β lam xc3)) τ) ≤ m / 8 := by
        calc ℓ * (-deriv (deriv (P v D k β lam xc3)) τ) ≤ (δ₀ / 2) * L :=
              (mul_le_mul_of_nonneg_left (by linarith) hℓ.le).trans
                (mul_le_mul_of_nonneg_right (by linarith) hL.le)
          _ ≤ ((m / (4 * L)) / 2) * L :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
                hL.le
          _ = m / 8 := by field_simp [hL.ne']; ring
      linarith
    have hprod_ℓ : 0 ≤ ℓ * (2 * P v D k β lam xc3 τ * deriv (P v D k β lam xc3) τ) :=
      mul_nonneg hℓ.le (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos zero_le_two hP_nonpos) (by linarith [hdP.2]))
    linarith [hdP.2, hℓ_L, hprod_ℓ, show deriv (P v D k β lam xc3) τ -
        ℓ * (deriv (deriv (P v D k β lam xc3)) τ +
          2 * P v D k β lam xc3 τ * deriv (P v D k β lam xc3) τ) =
      deriv (P v D k β lam xc3) τ - ℓ * deriv (deriv (P v D k β lam xc3)) τ -
        ℓ * (2 * P v D k β lam xc3 τ * deriv (P v D k β lam xc3) τ) by ring,
      show -(3 / 4 : ℝ) * m + m / 8 = -(5 / 8 : ℝ) * m by ring,
      show (0 : ℝ) < (5 / 8 : ℝ) * m by positivity]
  have hF_neg_far : ∀ s : ℝ, u + δ₀ < s → smallLifetimeResidual v D k β lam xc3 ℓ s < 0 := by
    intro s hs
    have hs_pos : 0 < s := by linarith
    have hs_gt_u : u < s := by linarith
    have hPs_neg : P v D k β lam xc3 s < 0 :=
      asymptoticLogDeriv_neg_of_gt_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc3 hs_gt_u
    by_cases hs_big : Tmax ≤ s
    · have hden : xc3 + a * s ≠ 0 := by positivity
      have hdP_pos : 0 < deriv (P v D k β lam xc3) s := by
        rw [deriv_asymptoticLogDeriv v D k β lam xc3 hs_pos.ne' hden]
        have hs_lam : (4 / 3 : ℝ) * lam ^ 2 < s :=
          lt_of_lt_of_le (by linarith [le_max_right (u + 2) ((4 / 3 : ℝ) * lam ^ 2 + 1)]) hs_big
        have h12 : 2 * lam ^ 2 * (s ^ 3)⁻¹ < (3 / 2 : ℝ) * (s ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, ← div_eq_mul_inv,
            div_lt_div_iff₀ (pow_pos hs_pos 3) (sq_pos_of_pos hs_pos)]
          nlinarith [sq_pos_of_pos hs_pos]
        linarith [show (0 : ℝ) < 2 * a ^ 2 * ((xc3 + a * s) ^ 2)⁻¹ by positivity]
      rw [smallLifetimeResidual]
      have : 0 < ℓ * (deriv (P v D k β lam xc3) s + (P v D k β lam xc3 s) ^ 2) := by positivity
      linarith
    · push Not at hs_big
      have hQ_anti := strictAntiOn_sq_mul_asymptoticLogDeriv (lam := lam) hv.le hD.le hk.le
        hβ.le hxc3 (by linarith : 0 < u + δ₀) hs_pos hs
      dsimp only at hQ_anti
      have h1 : s ^ 2 * P v D k β lam xc3 s ≤ -c₀ * Tmax ^ 2 := by
        dsimp [c₀]
        rw [neg_mul, div_mul_cancel₀ _ (pow_ne_zero 2 (by linarith : (0 : ℝ) < Tmax).ne'), neg_neg]
        exact hQ_anti.le
      have hPs_bd : P v D k β lam xc3 s ≤ -c₀ := le_of_mul_le_mul_left
        (by nlinarith [pow_le_pow_left₀ hs_pos.le hs_big.le 2] :
          s ^ 2 * P v D k β lam xc3 s ≤ s ^ 2 * (-c₀)) (sq_pos_of_pos hs_pos)
      have hdP_lo := deriv_asymptoticLogDeriv_ge_neg_two_mul_div (k := k) (lam := lam)
        hv hD hβ hxc3 hu hs_gt_u.le
      have hℓ_term : ℓ * (-deriv (P v D k β lam xc3) s) ≤ c₀ / 2 := by
        rcases le_total 0 (-deriv (P v D k β lam xc3) s) with hnn | hnp
        · calc ℓ * (-deriv (P v D k β lam xc3) s)
              ≤ (c₀ * u ^ 3 / (4 * lam ^ 2)) * (2 * lam ^ 2 / u ^ 3) :=
                mul_le_mul hℓ_c (by linarith) hnn (by positivity)
            _ = c₀ / 2 := by field_simp [hu.ne', hlam.ne']; ring
        · exact (mul_nonpos_of_nonneg_of_nonpos hℓ.le hnp).trans (by positivity)
      rw [smallLifetimeResidual]
      have hsq_nn : 0 ≤ ℓ * (P v D k β lam xc3 s) ^ 2 := by positivity
      linarith
  refine ⟨⟨t_root, ⟨ht_gt, hroot_spec⟩, fun s hs ↦ ?_⟩, ⟨t_root, ht_gt, ht_lt, hroot_spec⟩⟩
  have hs_eq := (isSmallLifetimePeakRoot_iff_residual.mp hs.2).2
  by_cases hs_le : s ≤ u + δ₀
  · exact hF_anti.injOn ⟨hs.1.le, hs_le⟩ ⟨ht_gt.le, by linarith⟩ (hs_eq.trans ht_eq.symm)
  · push Not at hs_le; linarith [hF_neg_far s hs_le]

/-- Small-lifetime approximate peak time `t_0^p` (Definition 2.2, `\eqref{ellsmalldef}`), defined
as the supremum of roots `t > t₀` of `P(t) = ℓ (P'(t) + P(t)²)`. -/
def smallLifetimeApproxPeakTime (v D k β lam xc3 ℓ : ℝ) : ℝ :=
  sSup {t : ℝ | t₀ v D k β lam xc3 < t ∧ IsSmallLifetimePeakRoot v D k β lam xc3 ℓ t}

local notation "tₚ" => smallLifetimeApproxPeakTime

/-- Defining formula for `smallLifetimeApproxPeakTime`. -/
theorem smallLifetimeApproxPeakTime_def (v D k β lam xc3 ℓ : ℝ) :
    tₚ v D k β lam xc3 ℓ =
      sSup {t : ℝ | t₀ v D k β lam xc3 < t ∧ IsSmallLifetimePeakRoot v D k β lam xc3 ℓ t} := by
  rfl

/-- Uniqueness characterization of `smallLifetimeApproxPeakTime` whenever a unique root exists
above `t₀`. -/
theorem smallLifetimeApproxPeakTime_eq {v D k β lam xc3 ℓ t : ℝ}
    (huniq : ∃! s : ℝ, t₀ v D k β lam xc3 < s ∧ IsSmallLifetimePeakRoot v D k β lam xc3 ℓ s)
    (hgt : t₀ v D k β lam xc3 < t) (hroot : IsSmallLifetimePeakRoot v D k β lam xc3 ℓ t) :
    tₚ v D k β lam xc3 ℓ = t := by
  have hset : {s : ℝ | t₀ v D k β lam xc3 < s ∧
      IsSmallLifetimePeakRoot v D k β lam xc3 ℓ s} = {t} :=
    Set.ext fun s ↦ ⟨fun hs ↦ huniq.unique hs ⟨hgt, hroot⟩, fun hs ↦ hs ▸ ⟨hgt, hroot⟩⟩
  rw [smallLifetimeApproxPeakTime_def, hset, csSup_singleton]

/-- For sufficiently small `ℓ > 0`, `smallLifetimeApproxPeakTime` satisfies
`IsSmallLifetimePeakRoot` and lies strictly in `(t₀, t₀ + 2 ℓ)`. -/
theorem smallLifetimeApproxPeakTime_spec {v D k β lam xc3 : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3) :
    ∃ ℓ₀ > 0, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ →
      t₀ v D k β lam xc3 < tₚ v D k β lam xc3 ℓ ∧
        tₚ v D k β lam xc3 ℓ < t₀ v D k β lam xc3 + 2 * ℓ ∧
        IsSmallLifetimePeakRoot v D k β lam xc3 ℓ (tₚ v D k β lam xc3 ℓ) := by
  obtain ⟨ℓ₀, hℓ₀, hmain⟩ := existsUnique_isSmallLifetimePeakRoot_gt hv hD hk hβ hlam hxc3
  refine ⟨ℓ₀, hℓ₀, fun ℓ hℓ hℓ_le ↦ ?_⟩
  obtain ⟨huniq, t, ht_gt, ht_lt, ht_root⟩ := hmain ℓ hℓ hℓ_le
  rw [smallLifetimeApproxPeakTime_eq huniq ht_gt ht_root]; exact ⟨ht_gt, ht_lt, ht_root⟩

/-- Strict lower bound `t₀ < smallLifetimeApproxPeakTime` for small `ℓ > 0`. -/
theorem smallLifetimeApproxPeakTime_gt {v D k β lam xc3 : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3) :
    ∃ ℓ₀ > 0, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ → t₀ v D k β lam xc3 < tₚ v D k β lam xc3 ℓ := by
  obtain ⟨ℓ₀, hℓ₀, hspec⟩ := smallLifetimeApproxPeakTime_spec hv hD hk hβ hlam hxc3
  exact ⟨ℓ₀, hℓ₀, fun ℓ hℓ hℓ_le ↦ (hspec ℓ hℓ hℓ_le).1⟩

/-- Upper bound `smallLifetimeApproxPeakTime < t₀ + 2 ℓ` for small `ℓ > 0`. -/
theorem smallLifetimeApproxPeakTime_lt_add_two_mul {v D k β lam xc3 : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3) :
    ∃ ℓ₀ > 0, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ →
      tₚ v D k β lam xc3 ℓ < t₀ v D k β lam xc3 + 2 * ℓ := by
  obtain ⟨ℓ₀, hℓ₀, hspec⟩ := smallLifetimeApproxPeakTime_spec hv hD hk hβ hlam hxc3
  exact ⟨ℓ₀, hℓ₀, fun ℓ hℓ hℓ_le ↦ (hspec ℓ hℓ hℓ_le).2.1⟩

/-- Non-uniqueness of positive solutions to `\eqref{ellsmalldef}` on `(0, ∞)`: for sufficiently
small `ℓ > 0`, there exist at least two distinct positive roots `0 < t₁ < t₀ < t₂`. -/
theorem exists_two_smallLifetimePeakRoots {v D k β lam xc3 : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3) :
    ∃ ℓ₀ > 0, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ ℓ₀ →
      ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧
        IsSmallLifetimePeakRoot v D k β lam xc3 ℓ t₁ ∧
        IsSmallLifetimePeakRoot v D k β lam xc3 ℓ t₂ := by
  obtain ⟨ℓ₀, hℓ₀, hspec⟩ := smallLifetimeApproxPeakTime_spec hv hD hk hβ hlam hxc3
  refine ⟨ℓ₀, hℓ₀, fun ℓ hℓ hℓ_le ↦ ?_⟩
  obtain ⟨t₁, ht₁_lt, ht₁_root⟩ :=
    exists_smallLifetimePeakRoot_lt_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc3 hℓ
  obtain ⟨ht₂_gt, _, ht₂_root⟩ := hspec ℓ hℓ hℓ_le
  exact ⟨t₁, tₚ v D k β lam xc3 ℓ, lt_trans ht₁_lt ht₂_gt, ht₁_root, ht₂_root⟩

/-! ### Asymptotic expansion of `smallLifetimeApproxPeakTime` (Theorem 2.3 & Section 3) -/

/-- Asymptotic profile `t_{peak}^s` (`\eqref{asymptotic1}`) for the small-lifetime approximate
peak time. -/
def smallLifetimeAsympProfile (v D k β lam ℓ : ℝ) : ℝ :=
  k ^ (-(1 / 2 : ℝ)) * lam - 7 / (4 * k) +
    Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) / k + ℓ

/-- Defining formula for `smallLifetimeAsympProfile`. -/
theorem smallLifetimeAsympProfile_def (v D k β lam ℓ : ℝ) :
    smallLifetimeAsympProfile v D k β lam ℓ =
      k ^ (-(1 / 2 : ℝ)) * lam - 7 / (4 * k) +
        Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) / k + ℓ := by rfl

private lemma deriv_asymptoticLogDeriv_uniform_bounds {v D k β lam xc3 u₀ t : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hxc3 : 0 < xc3)
    (hu₀_eq : u₀ = (Real.sqrt k)⁻¹ * lam) (hu₀_lo : max 1 (448 / k) ≤ u₀)
    (ht_lo : u₀ / 4 ≤ t) (ht_hi : t ≤ 2 * u₀) :
    -(128 * k / u₀) ≤ deriv (P v D k β lam xc3) t ∧
      deriv (P v D k β lam xc3) t ≤ -(k / (8 * u₀)) ∧
      |deriv (deriv (P v D k β lam xc3)) t| ≤ (448 + 1536 * k) / u₀ ^ 2 := by
  let a := β * v * D; have ha : 0 < a := by positivity
  have hu₀_pos : 0 < u₀ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hu₀_lo)
  have ht_pos : 0 < t := by linarith
  have hlam_sq : lam ^ 2 = k * u₀ ^ 2 := by
    rw [hu₀_eq, mul_pow, inv_pow, Real.sq_sqrt hk.le]; field_simp [hk.ne']
  have hrob2 : 2 * a ^ 2 * ((xc3 + a * t) ^ 2)⁻¹ ≤ 2 / t ^ 2 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (sq_pos_of_pos ht_pos)]
    have hsq : a ^ 2 * t ^ 2 ≤ (xc3 + a * t) ^ 2 :=
      (pow_le_pow_left₀ (mul_nonneg ha.le ht_pos.le) (by linarith) 2).trans_eq' (by ring)
    nlinarith
  have hrob3 : 4 * a ^ 3 * ((xc3 + a * t) ^ 3)⁻¹ ≤ 4 / t ^ 3 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (pow_pos ht_pos 3)]
    have hcube : a ^ 3 * t ^ 3 ≤ (xc3 + a * t) ^ 3 :=
      (pow_le_pow_left₀ (mul_nonneg ha.le ht_pos.le) (by linarith) 3).trans_eq' (by ring)
    nlinarith
  have hinv2 : (t ^ 2)⁻¹ ≤ 16 / u₀ ^ 2 := by
    rw [← one_div, div_le_div_iff₀ (sq_pos_of_pos ht_pos) (sq_pos_of_pos hu₀_pos)]
    nlinarith [pow_le_pow_left₀ (by positivity) ht_lo 2]
  have hinv3 : (t ^ 3)⁻¹ ≤ 64 / u₀ ^ 3 := by
    rw [← one_div, div_le_div_iff₀ (pow_pos ht_pos 3) (pow_pos hu₀_pos 3)]
    nlinarith [pow_le_pow_left₀ (by positivity) ht_lo 3]
  have hd2_abs := abs_deriv2_asymptoticLogDeriv_le (v := v) (D := D) (k := k) (β := β)
    (lam := lam) ha.le ht_pos (by positivity : 0 < xc3 + β * v * D * t)
  rw [deriv_asymptoticLogDeriv v D k β lam xc3 ht_pos.ne'
    (by positivity : 0 < xc3 + β * v * D * t).ne']
  have hd_lo : -(128 * k / u₀) ≤ (3 / 2 : ℝ) * (t ^ 2)⁻¹ - 2 * lam ^ 2 * (t ^ 3)⁻¹ +
      2 * a ^ 2 * ((xc3 + a * t) ^ 2)⁻¹ := by
    have h3 : 2 * lam ^ 2 * (t ^ 3)⁻¹ ≤ 128 * k / u₀ := by
      rw [hlam_sq, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos ht_pos 3) hu₀_pos]
      nlinarith [pow_le_pow_left₀ (by positivity) ht_lo 3, sq_pos_of_pos hu₀_pos]
    linarith [show (0 : ℝ) ≤ (3 / 2 : ℝ) * (t ^ 2)⁻¹ by positivity,
      show (0 : ℝ) ≤ 2 * a ^ 2 * ((xc3 + a * t) ^ 2)⁻¹ by positivity]
  have hd_hi : (3 / 2 : ℝ) * (t ^ 2)⁻¹ - 2 * lam ^ 2 * (t ^ 3)⁻¹ +
      2 * a ^ 2 * ((xc3 + a * t) ^ 2)⁻¹ ≤ -(k / (8 * u₀)) := by
    have h2 : k / (4 * u₀) ≤ 2 * lam ^ 2 * (t ^ 3)⁻¹ := by
      rw [hlam_sq, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (pow_pos ht_pos 3)]
      nlinarith [pow_le_pow_left₀ ht_pos.le ht_hi 3, sq_pos_of_pos hu₀_pos]
    have h3 : 56 / u₀ ^ 2 ≤ k / (8 * u₀) := by
      have hmul := (div_le_iff₀ hk).mp (le_trans (le_max_right _ _) hu₀_lo)
      rw [div_le_div_iff₀ (sq_pos_of_pos hu₀_pos) (by positivity)]; nlinarith
    linarith [hrob2, hinv2, show 2 / t ^ 2 = 2 * (t ^ 2)⁻¹ by ring,
      show (3 / 2 : ℝ) * (16 / u₀ ^ 2) + 2 * (16 / u₀ ^ 2) = 56 / u₀ ^ 2 by ring,
      show k / (4 * u₀) = 2 * (k / (8 * u₀)) by ring]
  have hterm2 : 6 * lam ^ 2 * (t ^ 4)⁻¹ ≤ 1536 * k / u₀ ^ 2 := by
    rw [hlam_sq, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos ht_pos 4) (sq_pos_of_pos hu₀_pos)]
    nlinarith [pow_le_pow_left₀ (by positivity) ht_lo 4, sq_pos_of_pos hu₀_pos]
  have h448 : 448 / u₀ ^ 3 ≤ 448 / u₀ ^ 2 := by
    have hu1 : 1 ≤ u₀ := le_trans (le_max_left _ _) hu₀_lo
    rw [div_le_div_iff₀ (pow_pos hu₀_pos 3) (sq_pos_of_pos hu₀_pos)]
    nlinarith [sq_pos_of_pos hu₀_pos]
  refine ⟨hd_lo, hd_hi, hd2_abs.trans ?_⟩
  dsimp [a] at hrob3; linarith [hrob3, hinv3, hterm2, h448, show 4 / t ^ 3 = 4 * (t ^ 3)⁻¹ by ring,
    show 3 * (64 / u₀ ^ 3) + 4 * (64 / u₀ ^ 3) = 448 / u₀ ^ 3 by ring,
    show (448 + 1536 * k) / u₀ ^ 2 = 448 / u₀ ^ 2 + 1536 * k / u₀ ^ 2 by ring]

private lemma smallLifetimeResidual_unique_gt_uniform {v D k β lam xc3 u₀ ℓ : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hu₀_eq : u₀ = (Real.sqrt k)⁻¹ * lam)
    (hu₀_lo : max 1 (max (448 / k) (16 * (448 + 1536 * k) / k)) ≤ u₀)
    (hu_lo : u₀ / 2 ≤ t₀ v D k β lam xc3) (hu_hi : t₀ v D k β lam xc3 ≤ u₀)
    (hℓ : 0 < ℓ) (hℓ_le : ℓ ≤ 1 / 256) :
    ∀ s₁ s₂ : ℝ, t₀ v D k β lam xc3 < s₁ → t₀ v D k β lam xc3 < s₂ →
      smallLifetimeResidual v D k β lam xc3 ℓ s₁ = 0 →
      smallLifetimeResidual v D k β lam xc3 ℓ s₂ = 0 → s₁ = s₂ := by
  let a : ℝ := β * v * D; let u : ℝ := t₀ v D k β lam xc3
  change u₀ / 2 ≤ u at hu_lo; change u ≤ u₀ at hu_hi
  let M₂ : ℝ := 448 + 1536 * k; have ha : 0 < a := by positivity
  have hu_pos : 0 < u := zeroLifetimeApproxPeakTime_pos hv hD hk hβ hlam hxc3
  have hu1 : 1 ≤ u₀ := le_trans (le_max_left _ _) hu₀_lo; have hu₀_pos : 0 < u₀ := by linarith
  have hu₀_b : max 1 (448 / k) ≤ u₀ :=
    max_le hu1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hu₀_lo))
  have hband : ∀ s : ℝ, u₀ / 4 ≤ s → s ≤ 2 * u₀ →
      -(128 * k / u₀) ≤ deriv (P v D k β lam xc3) s ∧
        deriv (P v D k β lam xc3) s ≤ -(k / (8 * u₀)) ∧
        |deriv (deriv (P v D k β lam xc3)) s| ≤ M₂ / u₀ ^ 2 :=
    fun s hs1 hs2 ↦ deriv_asymptoticLogDeriv_uniform_bounds hv hD hk hβ hxc3 hu₀_eq hu₀_b hs1 hs2
  have hcont_F := continuousOn_smallLifetimeResidual_Ioi (k := k) (lam := lam) (ℓ := ℓ)
    hv.le hD.le hβ.le hxc3
  have hF_anti_1 :
      StrictAntiOn (smallLifetimeResidual v D k β lam xc3 ℓ) (Set.Icc u (u + 1)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hcont_F.mono fun τ hτ ↦ lt_of_lt_of_le hu_pos hτ.1) fun τ hτ ↦ ?_
    rw [interior_Icc] at hτ
    have hτ_pos : 0 < τ := lt_trans hu_pos hτ.1; have hden : xc3 + a * τ ≠ 0 := by positivity
    rw [(hasDerivAt_smallLifetimeResidual v D k β lam xc3 ℓ hτ_pos.ne' hden).deriv]
    have hdτ := hband τ (by linarith [hτ.1]) (by linarith [hτ.2])
    have hP_nonpos : P v D k β lam xc3 τ ≤ 0 :=
      (asymptoticLogDeriv_neg_of_gt_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc3 hτ.1).le
    have hprod_ℓ : 0 ≤ ℓ * (2 * P v D k β lam xc3 τ * deriv (P v D k β lam xc3) τ) :=
      mul_nonneg hℓ.le (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos zero_le_two hP_nonpos)
        (by linarith [hdτ.2.1, show (0 : ℝ) < k / (8 * u₀) by positivity]))
    have hℓ_M₂ : -(k / (16 * u₀)) ≤ ℓ * deriv (deriv (P v D k β lam xc3)) τ := by
      have hM₂_u : M₂ / u₀ ^ 2 ≤ k / (16 * u₀) := by
        have hmul := (div_le_iff₀ hk).mp
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hu₀_lo))
        rw [div_le_div_iff₀ (sq_pos_of_pos hu₀_pos) (by positivity)]; nlinarith
      have hmul : ℓ * (-deriv (deriv (P v D k β lam xc3)) τ) ≤ k / (16 * u₀) :=
        (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hdτ.2.2).1]) hℓ.le).trans
          ((mul_le_of_le_one_left (by positivity) (by linarith)).trans hM₂_u)
      linarith
    linarith [hdτ.2.1, hℓ_M₂, hprod_ℓ, show deriv (P v D k β lam xc3) τ -
        ℓ * (deriv (deriv (P v D k β lam xc3)) τ +
          2 * P v D k β lam xc3 τ * deriv (P v D k β lam xc3) τ) =
      deriv (P v D k β lam xc3) τ - ℓ * deriv (deriv (P v D k β lam xc3)) τ -
        ℓ * (2 * P v D k β lam xc3 τ * deriv (P v D k β lam xc3) τ) by ring,
      show -(k / (8 * u₀)) + k / (16 * u₀) = -(k / (16 * u₀)) by ring,
      show (0 : ℝ) < k / (16 * u₀) by positivity]
  have hP_u1 : P v D k β lam xc3 (u + 1) ≤ -(k / (8 * u₀)) := by
    have hmvt := mvt_asymptoticLogDeriv_slope_le hv hD hk hβ hlam hxc3 (by linarith : u < u + 1)
      fun ξ hξ ↦ by have := hξ.1; exact (hband ξ (by linarith) (by linarith [hξ.2])).2.1
    rwa [add_sub_cancel_left, mul_one] at hmvt
  have hF_neg_gt1 : ∀ s : ℝ, u + 1 < s → smallLifetimeResidual v D k β lam xc3 ℓ s < 0 := by
    intro s hs; have hs_pos : 0 < s := by linarith
    have hQ_anti := strictAntiOn_sq_mul_asymptoticLogDeriv (lam := lam) hv.le hD.le hk.le
      hβ.le hxc3 (by linarith : 0 < u + 1) hs_pos hs
    dsimp only at hQ_anti
    have hs2_P : s ^ 2 * P v D k β lam xc3 s ≤ -(k * u₀ / 32) := by
      have hsq : (u₀ / 2) ^ 2 ≤ (u + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h1 := mul_le_mul_of_nonneg_left hP_u1 (sq_nonneg (u + 1))
      have heq : (u₀ / 2) ^ 2 * (-(k / (8 * u₀))) = -(k * u₀ / 32) := by
        field_simp [hu₀_pos.ne']; ring
      nlinarith [show (0 : ℝ) < k / (8 * u₀) by positivity]
    have hlam_sq : lam ^ 2 = k * u₀ ^ 2 := by
      rw [hu₀_eq, mul_pow, inv_pow, Real.sq_sqrt hk.le]; field_simp [hk.ne']
    have hs2_dP : s ^ 2 * (-deriv (P v D k β lam xc3) s) ≤ 4 * k * u₀ := by
      rw [deriv_asymptoticLogDeriv v D k β lam xc3 hs_pos.ne'
        (by positivity : 0 < xc3 + β * v * D * s).ne']
      have h3' : s ^ 2 * (2 * lam ^ 2 * (s ^ 3)⁻¹) ≤ 4 * k * u₀ := by
        rw [hlam_sq, show s ^ 2 * (2 * (k * u₀ ^ 2) * (s ^ 3)⁻¹) = 2 * k * u₀ ^ 2 / s by
          field_simp [hs_pos.ne'], div_le_iff₀ hs_pos]; nlinarith
      nlinarith [sq_nonneg s, show (0 : ℝ) ≤ (3 / 2 : ℝ) * (s ^ 2)⁻¹ by positivity,
        show (0 : ℝ) ≤ 2 * (β * v * D) ^ 2 * ((xc3 + β * v * D * s) ^ 2)⁻¹ by positivity]
    have hℓ_bd : ℓ * (s ^ 2 * (-deriv (P v D k β lam xc3) s)) ≤ k * u₀ / 64 := by
      rcases le_total 0 (s ^ 2 * (-deriv (P v D k β lam xc3) s)) with hnn | hnp
      · exact (mul_le_mul hℓ_le hs2_dP hnn (by norm_num)).trans_eq (by ring)
      · exact (mul_nonpos_of_nonneg_of_nonpos hℓ.le hnp).trans (by positivity)
    have hs2_F : s ^ 2 * smallLifetimeResidual v D k β lam xc3 ℓ s < 0 := by
      rw [smallLifetimeResidual]
      have hsq_nn : 0 ≤ s ^ 2 * (ℓ * (P v D k β lam xc3 s) ^ 2) := by positivity
      nlinarith [show (0 : ℝ) < k * u₀ / 64 by positivity]
    exact neg_of_mul_neg_right hs2_F (sq_nonneg s)
  intro s₁ s₂ hs₁ hs₂ hF₁ hF₂
  have hs₁_le : s₁ ≤ u + 1 := by by_contra hgt; push Not at hgt; linarith [hF_neg_gt1 s₁ hgt]
  have hs₂_le : s₂ ≤ u + 1 := by by_contra hgt; push Not at hgt; linarith [hF_neg_gt1 s₂ hgt]
  exact hF_anti_1.injOn ⟨hs₁.le, hs₁_le⟩ ⟨hs₂.le, hs₂_le⟩ (hF₁.trans hF₂.symm)

private lemma smallLifetimeResidual_taylor_bound_uniform {v D k β lam xc3 u₀ ℓ δ : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hu₀_eq : u₀ = (Real.sqrt k)⁻¹ * lam) (hu₀_lo : max 1 (448 / k) ≤ u₀)
    (hu_lo : u₀ / 2 ≤ t₀ v D k β lam xc3) (hu_hi : t₀ v D k β lam xc3 ≤ u₀)
    (hℓ : 0 < ℓ) (hℓ_le : ℓ ≤ 1 / 256) (hδ : |δ| ≤ ℓ / 2) :
    |smallLifetimeResidual v D k β lam xc3 ℓ (t₀ v D k β lam xc3 + ℓ + δ) -
      deriv (P v D k β lam xc3) (t₀ v D k β lam xc3) * δ| ≤
      ((15 / 4 : ℝ) * (448 + 1536 * k) + (9 / 4 : ℝ) * (128 * k) ^ 2) * ℓ ^ 2 / u₀ ^ 2 := by
  let u : ℝ := t₀ v D k β lam xc3
  change u₀ / 2 ≤ u at hu_lo; change u ≤ u₀ at hu_hi
  let M₂ : ℝ := 448 + 1536 * k; let ε : ℝ := ℓ + δ; let t : ℝ := u + ε
  have hu1 : 1 ≤ u₀ := le_trans (le_max_left _ _) hu₀_lo
  have hu₀_pos : 0 < u₀ := by linarith
  have hM₂ : 0 < M₂ := by positivity
  have hε_abs : |ε| ≤ (3 / 2 : ℝ) * ℓ := by
    have := abs_le.mp hδ; rw [abs_le]; dsimp [ε]; constructor <;> linarith
  have ht_band : u₀ / 4 ≤ t ∧ t ≤ 2 * u₀ := by
    have := abs_le.mp (hε_abs.trans (by linarith : (3 / 2 : ℝ) * ℓ ≤ 1 / 4))
    dsimp [t]; constructor <;> linarith
  have hband : ∀ s : ℝ, u₀ / 4 ≤ s → s ≤ 2 * u₀ →
      -(128 * k / u₀) ≤ deriv (P v D k β lam xc3) s ∧
        deriv (P v D k β lam xc3) s ≤ -(k / (8 * u₀)) ∧
        |deriv (deriv (P v D k β lam xc3)) s| ≤ M₂ / u₀ ^ 2 :=
    fun s hs1 hs2 ↦ deriv_asymptoticLogDeriv_uniform_bounds hv hD hk hβ hxc3 hu₀_eq hu₀_lo hs1 hs2
  have hdP_lip : ∀ z ∈ Set.Icc (u₀ / 4) (2 * u₀),
      |deriv (P v D k β lam xc3) z - deriv (P v D k β lam xc3) u| ≤ (M₂ / u₀ ^ 2) * |z - u| :=
    fun z hz ↦ mvt_abs_sub_le_Icc
      (fun τ hτ ↦ hasDerivAt_deriv_asymptoticLogDeriv_pos (t := τ) hv.le hD.le hβ.le hxc3
        (by linarith [hτ.1]))
      (fun τ hτ ↦ (hband τ hτ.1 hτ.2).2.2) ⟨by linarith, by linarith⟩ hz
  have hdP_step : |deriv (P v D k β lam xc3) t - deriv (P v D k β lam xc3) u| ≤
      (M₂ / u₀ ^ 2) * |ε| := by simpa [t] using hdP_lip t ht_band
  have hP_quad : |P v D k β lam xc3 t - deriv (P v D k β lam xc3) u * ε| ≤
      (M₂ / u₀ ^ 2) * ε ^ 2 := by
    let g : ℝ → ℝ := fun τ ↦ P v D k β lam xc3 τ - deriv (P v D k β lam xc3) u * τ
    let g' : ℝ → ℝ := fun τ ↦ deriv (P v D k β lam xc3) τ - deriv (P v D k β lam xc3) u
    have hmvt := mvt_abs_sub_le_Icc (f := g) (f' := g')
      (fun τ hτ ↦ ((hasDerivAt_asymptoticLogDeriv_pos (t := τ) hv.le hD.le hβ.le hxc3
        (lt_of_lt_of_le (by positivity : 0 < u₀ / 4)
          ((le_min (by linarith : u₀ / 4 ≤ u) ht_band.1).trans hτ.1))).sub
          ((hasDerivAt_id' τ).const_mul _)).congr_deriv (by dsimp [g']; simp))
      (fun τ hτ ↦ by
        have hτ_lo : u₀ / 4 ≤ τ := (le_min (by linarith : u₀ / 4 ≤ u) ht_band.1).trans hτ.1
        have hτ_hi : τ ≤ 2 * u₀ := hτ.2.trans (max_le (by linarith : u ≤ 2 * u₀) ht_band.2)
        have hdist : |τ - u| ≤ |ε| := by
          have hmin : u - |ε| ≤ min u t :=
            le_min (by linarith [abs_nonneg ε]) (by dsimp [t]; linarith [neg_abs_le ε])
          have hmax : max u t ≤ u + |ε| :=
            max_le (by linarith [abs_nonneg ε]) (by dsimp [t]; linarith [le_abs_self ε])
          rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
        exact (hdP_lip τ ⟨hτ_lo, hτ_hi⟩).trans (mul_le_mul_of_nonneg_left hdist (by positivity)))
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    have hg_diff : g t - g u = P v D k β lam xc3 t - deriv (P v D k β lam xc3) u * ε := by
      dsimp [g, t]; rw [asymptoticLogDeriv_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc3]; ring
    rwa [hg_diff, show t - u = ε by dsimp [t]; ring, mul_assoc, ← sq, sq_abs] at hmvt
  have hP_lin : |P v D k β lam xc3 t| ≤ (128 * k / u₀) * |ε| := by
    have hmvt := mvt_abs_sub_le_Icc (f := P v D k β lam xc3) (f' := deriv (P v D k β lam xc3))
      (a := u₀ / 4) (b := 2 * u₀) (x := u) (y := t)
      (fun τ hτ ↦ hasDerivAt_asymptoticLogDeriv_pos (t := τ) hv.le hD.le hβ.le hxc3
        (by linarith [hτ.1]))
      (fun τ hτ ↦ by
        have hb := hband τ hτ.1 hτ.2; rw [abs_le]
        exact ⟨hb.1, hb.2.1.trans ((neg_nonpos.mpr (by positivity)).trans (by positivity))⟩)
      ⟨by linarith, by linarith⟩ ht_band
    rwa [asymptoticLogDeriv_zeroLifetimeApproxPeakTime hv hD hk hβ hlam hxc3, sub_zero,
      show t - u = ε by dsimp [t]; ring] at hmvt
  have hP_sq : (P v D k β lam xc3 t) ^ 2 ≤ (128 * k / u₀) ^ 2 * ε ^ 2 := by
    rw [← sq_abs (P v D k β lam xc3 t), ← sq_abs ε]
    exact (pow_le_pow_left₀ (abs_nonneg _) hP_lin 2).trans_eq (by ring)
  rw [show smallLifetimeResidual v D k β lam xc3 ℓ (u + ℓ + δ) -
        deriv (P v D k β lam xc3) u * δ =
      (P v D k β lam xc3 t - deriv (P v D k β lam xc3) u * ε) -
      ℓ * (deriv (P v D k β lam xc3) t - deriv (P v D k β lam xc3) u) -
      ℓ * (P v D k β lam xc3 t) ^ 2 by
    rw [show u + ℓ + δ = t by dsimp [t, ε]; ring, smallLifetimeResidual]; dsimp [ε]; ring]
  have htri : |(P v D k β lam xc3 t - deriv (P v D k β lam xc3) u * ε) -
      ℓ * (deriv (P v D k β lam xc3) t - deriv (P v D k β lam xc3) u) -
      ℓ * (P v D k β lam xc3 t) ^ 2| ≤
      |P v D k β lam xc3 t - deriv (P v D k β lam xc3) u * ε| +
      ℓ * |deriv (P v D k β lam xc3) t - deriv (P v D k β lam xc3) u| +
      ℓ * (P v D k β lam xc3 t) ^ 2 := by
    refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
    rw [abs_mul ℓ, abs_of_pos hℓ, abs_of_nonneg (by positivity : 0 ≤ ℓ * (P v D k β lam xc3 t) ^ 2)]
  have hε_sq : ε ^ 2 ≤ (9 / 4 : ℝ) * ℓ ^ 2 := by
    rw [← sq_abs ε]; exact (pow_le_pow_left₀ (abs_nonneg _) hε_abs 2).trans_eq (by ring)
  have h1 : |P v D k β lam xc3 t - deriv (P v D k β lam xc3) u * ε| ≤
      (9 / 4 : ℝ) * M₂ * ℓ ^ 2 / u₀ ^ 2 :=
    hP_quad.trans ((mul_le_mul_of_nonneg_left hε_sq (by positivity)).trans_eq (by ring))
  have h2 : ℓ * |deriv (P v D k β lam xc3) t - deriv (P v D k β lam xc3) u| ≤
      (3 / 2 : ℝ) * M₂ * ℓ ^ 2 / u₀ ^ 2 :=
    (mul_le_mul_of_nonneg_left hdP_step hℓ.le).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε_abs (by positivity)) hℓ.le).trans_eq
        (by ring))
  have h3 : ℓ * (P v D k β lam xc3 t) ^ 2 ≤ (9 / 4 : ℝ) * (128 * k) ^ 2 * ℓ ^ 2 / u₀ ^ 2 :=
    (mul_le_mul (by linarith : ℓ ≤ 1)
      (hP_sq.trans (mul_le_mul_of_nonneg_left hε_sq (sq_nonneg (128 * k / u₀))))
      (sq_nonneg _) zero_le_one).trans_eq (by ring)
  linarith [htri, h1, h2, h3,
    show (9 / 4 : ℝ) * M₂ * ℓ ^ 2 / u₀ ^ 2 + (3 / 2 : ℝ) * M₂ * ℓ ^ 2 / u₀ ^ 2 +
        (9 / 4 : ℝ) * (128 * k) ^ 2 * ℓ ^ 2 / u₀ ^ 2 =
      ((15 / 4 : ℝ) * M₂ + (9 / 4 : ℝ) * (128 * k) ^ 2) * ℓ ^ 2 / u₀ ^ 2 by ring]

/-- General arbitrary-depth asymptotic expansion of the shift `t_0^p - t_0`:
`|smallLifetimeApproxPeakTime v D k β lam xc3 ℓ - (zeroLifetimeApproxPeakTime v D k β lam xc3 + ℓ)|
≤ C * ℓ² / λ` uniformly for all `x_{c3} > 0`, `λ ≥ Λ₀`, and `0 < ℓ ≤ ℓ₀`. -/
theorem smallLifetimeApproxPeakTime_sub_zeroLifetimeApproxPeakTime_asymp {v D k β : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) :
    ∃ (C Λ₀ ℓ₀ : ℝ), 0 < C ∧ 0 < Λ₀ ∧ 0 < ℓ₀ ∧
      ∀ lam xc3 ℓ : ℝ, 0 < xc3 → Λ₀ ≤ lam → 0 < ℓ → ℓ ≤ ℓ₀ →
        |tₚ v D k β lam xc3 ℓ - (t₀ v D k β lam xc3 + ℓ)| ≤ C * ℓ ^ 2 / lam := by
  obtain ⟨C₀, Λ₁, hC₀, hΛ₁, hgen⟩ := zeroLifetimeApproxPeakTime_asymp_general hv hD hk hβ
  let M₂ : ℝ := 448 + 1536 * k; let K_rem : ℝ := (15 / 4 : ℝ) * M₂ + (9 / 4 : ℝ) * (128 * k) ^ 2
  let C_u : ℝ := 8 * K_rem / k + 1; let C : ℝ := C_u * Real.sqrt k
  let Λ_u : ℝ := max (max 4 (448 / k)) (max (16 * M₂ / k) (2 * C_u))
  let Λ₀ : ℝ := max Λ₁ (max (Real.sqrt k * Λ_u) (2 * Real.sqrt k * (7 / (4 * k) + C₀)))
  let ℓ₀ : ℝ := 1 / 256
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hM₂ : 0 < M₂ := by positivity
  have hK_rem : 0 < K_rem := by positivity
  have hC_u : 0 < C_u := by positivity
  have hC : 0 < C := by positivity
  have hΛ_u : 0 < Λ_u := by positivity
  have hΛ₀ : 0 < Λ₀ := by positivity
  refine ⟨C, Λ₀, ℓ₀, hC, hΛ₀, by dsimp [ℓ₀]; norm_num, fun lam xc3 ℓ hxc3 hlam hℓ hℓ_le ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hΛ₀ hlam
  let u₀ : ℝ := (Real.sqrt k)⁻¹ * lam
  have hu₀_ge : Λ_u ≤ u₀ := by
    have h1 : Real.sqrt k * Λ_u ≤ lam :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlam)
    dsimp [u₀]; rw [← div_eq_inv_mul, le_div_iff₀ hsk, mul_comm]; exact h1
  have hu₀_4 : 4 ≤ u₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu₀_ge
  have hu₀_pos : 0 < u₀ := by linarith
  have hlam1 : 1 ≤ lam := by
    have h1 : Real.sqrt k * Λ_u ≤ lam :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlam)
    have h4 := (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_left _ _))
      hsk.le).trans h1
    have h448 := (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_left _ _))
      hsk.le).trans h1
    have hprod : (Real.sqrt k * 4) * (Real.sqrt k * (448 / k)) = 1792 := by
      have : (Real.sqrt k * 4) * (Real.sqrt k * (448 / k)) =
          (Real.sqrt k) ^ 2 * 4 * (448 / k) := by ring
      rw [this, Real.sq_sqrt hk.le]; field_simp [hk.ne']; norm_num
    nlinarith [mul_nonneg (by positivity : 0 ≤ Real.sqrt k * 4)
      (by positivity : 0 ≤ Real.sqrt k * (448 / k))]
  have hu₀_lo : max 1 (max (448 / k) (16 * M₂ / k)) ≤ u₀ :=
    max_le (by linarith) (max_le (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hu₀_ge))
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hu₀_ge)))
  let a : ℝ := β * v * D; have ha : 0 < a := by positivity
  let u : ℝ := t₀ v D k β lam xc3
  have hu_pos : 0 < u := zeroLifetimeApproxPeakTime_pos hv hD hk hβ hlam_pos hxc3
  have hu_hi : u ≤ u₀ := by
    have hlt := zeroLifetimeApproxPeakTime_lt_rpow_mul hv hD hk hβ hlam_pos hxc3
    rw [Real.rpow_neg hk.le, ← Real.sqrt_eq_rpow] at hlt; exact hlt.le
  have hu_lo : u₀ / 2 ≤ u := by
    have h1 := (abs_le.mp (hgen lam xc3 hxc3 (le_trans (le_max_left _ _) hlam))).1
    have hrpow1 : k ^ (-(1 / 2 : ℝ)) * lam = u₀ := by
      rw [Real.rpow_neg hk.le, ← Real.sqrt_eq_rpow]
    simp only [mul_assoc, hrpow1] at h1
    have hrpow2 : (a * lam * k ^ (-(3 / 2 : ℝ))) / (xc3 + a * u₀) ≤ 1 / k := by
      rw [show -(3 / 2 : ℝ) = -1 + -(1 / 2 : ℝ) by norm_num, Real.rpow_add hk,
        Real.rpow_neg_one, Real.rpow_neg hk.le, ← Real.sqrt_eq_rpow,
        div_le_div_iff₀ (by positivity) hk]
      have heq : a * lam * (k⁻¹ * (Real.sqrt k)⁻¹) * k = a * u₀ := by
        dsimp [u₀]; field_simp [hk.ne']
      linarith
    simp only [a, mul_assoc] at hrpow2
    have htail : 7 / (4 * k) + C₀ ≤ u₀ / 2 := by
      have h2 : 2 * Real.sqrt k * (7 / (4 * k) + C₀) ≤ lam :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlam)
      dsimp [u₀]; rw [← div_eq_inv_mul, div_div, le_div_iff₀ (by positivity)]; linarith
    have h34 : 3 / (4 * k) + 1 / k = 7 / (4 * k) := by field_simp [hk.ne']; ring
    linarith [div_le_self hC₀.le hlam1]
  have hdP_u := (deriv_asymptoticLogDeriv_uniform_bounds (t := u) hv hD hk hβ hxc3 rfl
    (max_le (by linarith) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hu₀_ge)))
    (by linarith) (by linarith)).2.1
  let Δ : ℝ := C_u * ℓ ^ 2 / u₀; have hΔ_pos : 0 < Δ := by positivity
  have hΔ_half : Δ ≤ ℓ / 2 := by
    have h2C : 2 * C_u ≤ u₀ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hu₀_ge)
    have hℓ1 : ℓ ≤ 1 := by dsimp [ℓ₀] at hℓ_le; linarith
    dsimp [Δ]; rw [div_le_div_iff₀ hu₀_pos two_pos]
    nlinarith [mul_le_mul_of_nonneg_left hℓ1 (by positivity : 0 ≤ 2 * C_u * ℓ),
      mul_le_mul_of_nonneg_right h2C hℓ.le]
  have hΔ_eq : Δ = C * ℓ ^ 2 / lam := by dsimp [Δ, C, u₀]; field_simp [hsk.ne', hlam_pos.ne']
  have hrem := fun (δ : ℝ) (hδ : |δ| ≤ ℓ / 2) ↦
    smallLifetimeResidual_taylor_bound_uniform hv hD hk hβ hlam_pos hxc3 rfl
      (max_le (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _ |>.trans hu₀_ge)))
      hu_lo hu_hi hℓ hℓ_le hδ
  have hstep_gt : K_rem * ℓ ^ 2 / u₀ ^ 2 < (-deriv (P v D k β lam xc3) u) * Δ := by
    have h1 := mul_le_mul_of_nonneg_right
      (by linarith : k / (8 * u₀) ≤ -deriv (P v D k β lam xc3) u) hΔ_pos.le
    have h2 : (k / (8 * u₀)) * Δ = (K_rem + k / 8) * ℓ ^ 2 / u₀ ^ 2 := by
      dsimp [Δ, C_u]; field_simp [hk.ne', hu₀_pos.ne']
    linarith [show (0 : ℝ) < (k / 8) * ℓ ^ 2 / u₀ ^ 2 by positivity,
      show (K_rem + k / 8) * ℓ ^ 2 / u₀ ^ 2 =
        K_rem * ℓ ^ 2 / u₀ ^ 2 + (k / 8) * ℓ ^ 2 / u₀ ^ 2 by ring]
  have hF_lo : 0 < smallLifetimeResidual v D k β lam xc3 ℓ (u + ℓ - Δ) := by
    have hb := abs_le.mp (hrem (-Δ) (by rw [abs_neg, abs_of_pos hΔ_pos]; exact hΔ_half))
    rw [show u + ℓ + -Δ = u + ℓ - Δ by ring] at hb; nlinarith
  have hF_hi : smallLifetimeResidual v D k β lam xc3 ℓ (u + ℓ + Δ) < 0 := by
    have hb := abs_le.mp (hrem Δ (by rw [abs_of_pos hΔ_pos]; exact hΔ_half)); nlinarith
  have hcont_F := continuousOn_smallLifetimeResidual_Ioi (k := k) (lam := lam) (ℓ := ℓ)
    hv.le hD.le hβ.le hxc3
  obtain ⟨t_star, ht_icc, ht_eq⟩ := intermediate_value_Icc' (by linarith : u + ℓ - Δ ≤ u + ℓ + Δ)
    (hcont_F.mono fun τ hτ ↦ by have := hτ.1; exact show 0 < τ by linarith) ⟨hF_hi.le, hF_lo.le⟩
  have ht_gt : u < t_star := by linarith [ht_icc.1]
  have huniq : ∃! s : ℝ, u < s ∧ IsSmallLifetimePeakRoot v D k β lam xc3 ℓ s :=
    ⟨t_star, ⟨ht_gt, isSmallLifetimePeakRoot_iff_residual.mpr ⟨lt_trans hu_pos ht_gt, ht_eq⟩⟩,
      fun s hs ↦ smallLifetimeResidual_unique_gt_uniform hv hD hk hβ hlam_pos hxc3 rfl hu₀_lo
        hu_lo hu_hi hℓ hℓ_le s t_star hs.1 ht_gt
        (isSmallLifetimePeakRoot_iff_residual.mp hs.2).2 ht_eq⟩
  rw [smallLifetimeApproxPeakTime_eq huniq ht_gt
    (isSmallLifetimePeakRoot_iff_residual.mpr ⟨lt_trans hu_pos ht_gt, ht_eq⟩), ← hΔ_eq, abs_le]
  exact ⟨by linarith [ht_icc.1], by linarith [ht_icc.2]⟩

/-- Paper asymptotic expansion of `smallLifetimeApproxPeakTime` (`\eqref{asympofpeak1}`) under
depth control `|x_{c3} - √(v D) λ| ≤ M` as `λ → ∞` and `0 < ℓ ≤ ℓ₀`. -/
theorem smallLifetimeApproxPeakTime_asymp {v D k β M : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hM : 0 ≤ M) :
    ∃ (C Λ₀ ℓ₀ : ℝ), 0 < C ∧ 0 < Λ₀ ∧ 0 < ℓ₀ ∧
      ∀ lam xc3 ℓ : ℝ, 0 < xc3 → |xc3 - Real.sqrt (v * D) * lam| ≤ M →
        Λ₀ ≤ lam → 0 < ℓ → ℓ ≤ ℓ₀ →
        |tₚ v D k β lam xc3 ℓ - smallLifetimeAsympProfile v D k β lam ℓ| ≤ C / lam := by
  obtain ⟨C₁, Λ₁, ℓ₀, hC₁, hΛ₁, hℓ₀, hshift⟩ :=
    smallLifetimeApproxPeakTime_sub_zeroLifetimeApproxPeakTime_asymp hv hD hk hβ
  obtain ⟨C₂, Λ₂, hC₂, hΛ₂, hzero⟩ := zeroLifetimeApproxPeakTime_asymp hv hD hk hβ hM
  refine ⟨C₁ * ℓ₀ ^ 2 + C₂, max Λ₁ Λ₂, ℓ₀, by positivity, lt_max_of_lt_left hΛ₁, hℓ₀,
    fun lam xc3 ℓ hxc3 hdepth hlam hℓ hℓ_le ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le (lt_max_of_lt_left hΛ₁) hlam
  have h1 := hshift lam xc3 ℓ hxc3 (le_trans (le_max_left _ _) hlam) hℓ hℓ_le
  have h2 := hzero lam xc3 hxc3 hdepth (le_trans (le_max_right _ _) hlam)
  have h1' : C₁ * ℓ ^ 2 / lam ≤ C₁ * ℓ₀ ^ 2 / lam := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ.le hℓ_le 2) hC₁.le) hlam_pos.le
  rw [smallLifetimeAsympProfile_def]
  have htri : |tₚ v D k β lam xc3 ℓ - (k ^ (-(1 / 2 : ℝ)) * lam - 7 / (4 * k) +
      Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) / k + ℓ)| ≤
      |tₚ v D k β lam xc3 ℓ - (t₀ v D k β lam xc3 + ℓ)| +
      |t₀ v D k β lam xc3 - (k ^ (-(1 / 2 : ℝ)) * lam - 7 / (4 * k) +
        Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) / k)| := by
    convert abs_add_le (tₚ v D k β lam xc3 ℓ - (t₀ v D k β lam xc3 + ℓ))
      (t₀ v D k β lam xc3 - (k ^ (-(1 / 2 : ℝ)) * lam - 7 / (4 * k) +
        Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) / k)) using 2; ring
  linarith [htri, h1, h1', h2,
    show (C₁ * ℓ₀ ^ 2 + C₂) / lam = C₁ * ℓ₀ ^ 2 / lam + C₂ / lam by ring]

/-- Bounded-horizontal corollary: when `(x_d 0 - x_c 0)² + (x_d 1 - x_c 1)² +
(x_s 0 - x_c 0)² + (x_s 1 - x_c 1)² ≤ R²`, depth control holds automatically for large `λ`,
yielding the small-lifetime asymptotic peak-time expansion (`\eqref{asympofpeak1}`). -/
theorem smallLifetimeApproxPeakTime_asymp_of_horiz_bound {v D k β R : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hR : 0 ≤ R) :
    ∃ (C Λ₀ ℓ₀ : ℝ), 0 < C ∧ 0 < Λ₀ ∧ 0 < ℓ₀ ∧
      ∀ xd xs xc : EuclideanSpace ℝ (Fin 3), ∀ ℓ : ℝ,
        xd ∈ boundaryPlane → xs ∈ boundaryPlane → xc ∈ upperHalfSpace →
        (xd 0 - xc 0) ^ 2 + (xd 1 - xc 1) ^ 2 +
          (xs 0 - xc 0) ^ 2 + (xs 1 - xc 1) ^ 2 ≤ R ^ 2 →
        Λ₀ ≤ distParam v D xd xs xc → 0 < ℓ → ℓ ≤ ℓ₀ →
        |tₚ v D k β (distParam v D xd xs xc) (xc 2) ℓ -
          smallLifetimeAsympProfile v D k β (distParam v D xd xs xc) ℓ| ≤
          C / distParam v D xd xs xc := by
  let M : ℝ := R ^ 2 / (2 * Real.sqrt (v * D))
  have hM : 0 ≤ M := div_nonneg (pow_nonneg hR 2) (by positivity)
  obtain ⟨C, Λ₁, ℓ₀, hC, hΛ₁, hℓ₀, hasymp⟩ := smallLifetimeApproxPeakTime_asymp hv hD hk hβ hM
  refine ⟨C, max 1 Λ₁, ℓ₀, hC, by positivity, hℓ₀,
    fun xd xs xc ℓ hxd hxs hxc hhoriz hΛ hℓ hℓ_le ↦ ?_⟩
  let lam := distParam v D xd xs xc
  have hlam1 : 1 ≤ lam := le_trans (le_max_left _ _) hΛ
  have hxc2 : 0 < xc 2 := (mem_upperHalfSpace_iff xc).mp hxc
  have hdiff := mul_distParam_sq_sub_xc_two_sq hv hD hxd hxs xc
  have hle : xc 2 ≤ Real.sqrt (v * D) * lam := xc_two_le_sqrt_mul_distParam hv hD hxd hxs xc
  have hsq_eq : (Real.sqrt (v * D) * lam - xc 2) * (Real.sqrt (v * D) * lam + xc 2) =
      v * D * lam ^ 2 - (xc 2) ^ 2 := by
    have : (Real.sqrt (v * D) * lam - xc 2) * (Real.sqrt (v * D) * lam + xc 2) =
        Real.sqrt (v * D) ^ 2 * lam ^ 2 - (xc 2) ^ 2 := by ring
    rwa [Real.sq_sqrt (by positivity)] at this
  have hsum_ge : Real.sqrt (v * D) ≤ Real.sqrt (v * D) * lam + xc 2 := by
    linarith [le_mul_of_one_le_right (Real.sqrt_nonneg (v * D)) hlam1]
  have hdepth : |xc 2 - Real.sqrt (v * D) * lam| ≤ M := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hprod_le : (Real.sqrt (v * D) * lam - xc 2) * Real.sqrt (v * D) ≤ R ^ 2 / 2 := by
      linarith [mul_le_mul_of_nonneg_left hsum_ge (sub_nonneg.mpr hle)]
    exact ((le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr hprod_le).trans_eq
      (by dsimp [M]; ring)
  exact hasymp lam (xc 2) ℓ hxc2 hdepth (le_trans (le_max_right _ _) hΛ) hℓ hℓ_le

/-- Counterexample showing that `\eqref{asympofpeak1}` fails without depth control: fixing
`x_c = (0, 0, 1)` (`x_{c3} = 1`) and taking `x_d = x_s = (L, 0, 0)` with `L → ∞` sends `λ → ∞`
while the error from `t_{peak}^s` exceeds `1 / 8 > C / λ` even for arbitrarily small `ℓ > 0`. -/
theorem smallLifetimeApproxPeakTime_asymp_counterexample_fixed_depth :
    ∀ C Λ₀ ℓ₀ : ℝ, 0 < ℓ₀ → ∃ xd xs xc : EuclideanSpace ℝ (Fin 3), ∃ ℓ : ℝ,
      xd ∈ boundaryPlane ∧ xs ∈ boundaryPlane ∧ xc ∈ upperHalfSpace ∧ xc 2 = 1 ∧
      0 < ℓ ∧ ℓ ≤ ℓ₀ ∧ Λ₀ ≤ distParam 1 1 xd xs xc ∧
      C / distParam 1 1 xd xs xc <
        |tₚ 1 1 1 1 (distParam 1 1 xd xs xc) (xc 2) ℓ -
          smallLifetimeAsympProfile 1 1 1 1 (distParam 1 1 xd xs xc) ℓ| := by
  intro C Λ₀ ℓ₀ hℓ₀
  let L : ℝ := max (max Λ₀ (8 * C)) 11 + 1
  let xd : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![L, 0, 0]
  let xs : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![L, 0, 0]
  let xc : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hL_ge : (11 : ℝ) ≤ L := by have := le_max_right (max Λ₀ (8 * C)) 11; dsimp [L]; linarith
  have hlam_gt : L < distParam 1 1 xd xs xc := by
    have hsq : L ^ 2 < (distParam 1 1 xd xs xc) ^ 2 := by
      rw [distParam_sq one_pos one_pos, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [xd, xc, sq_abs]
    nlinarith [distParam_nonneg 1 1 xd xs xc]
  set lam := distParam 1 1 xd xs xc
  obtain ⟨ℓ₁, hℓ₁, hspec⟩ := smallLifetimeApproxPeakTime_spec one_pos one_pos one_pos one_pos
    (by linarith) one_pos
  let ℓ : ℝ := min (min ℓ₀ ℓ₁) (1 / 8)
  have hℓ_pos : 0 < ℓ := lt_min (lt_min hℓ₀ hℓ₁) (by norm_num)
  refine ⟨xd, xs, xc, ℓ, by simp [mem_boundaryPlane_iff, xd], by simp [mem_boundaryPlane_iff, xs],
    by simp [xc], by simp [xc], hℓ_pos,
    le_trans (min_le_left _ _) (min_le_left _ _), ?_, ?_⟩
  · have := le_trans (le_max_left Λ₀ (8 * C)) (le_max_left _ 11); dsimp [L] at *; linarith
  rw [show xc 2 = 1 by simp [xc]]
  obtain ⟨ht_gt, ht_lt, _⟩ := hspec ℓ hℓ_pos (le_trans (min_le_left _ _) (min_le_right _ _))
  have hshift_lt : |tₚ 1 1 1 1 lam 1 ℓ - (t₀ 1 1 1 1 lam 1 + ℓ)| < ℓ := by
    rw [abs_lt]; constructor <;> linarith
  have hgap := zeroLifetimeApproxPeakTime_asymp_fixed_depth_gap (lam := lam) (by linarith)
  have htri : |t₀ 1 1 1 1 lam 1 - ((1 : ℝ) ^ (-(1 / 2 : ℝ)) * lam - 7 / (4 * 1) +
      Real.sqrt 1 / (Real.sqrt 1 + 1 * Real.sqrt (1 * 1)) / 1)| ≤
      |tₚ 1 1 1 1 lam 1 ℓ - (t₀ 1 1 1 1 lam 1 + ℓ)| +
      |tₚ 1 1 1 1 lam 1 ℓ - smallLifetimeAsympProfile 1 1 1 1 lam ℓ| := by
    rw [smallLifetimeAsympProfile_def, abs_sub_comm (tₚ 1 1 1 1 lam 1 ℓ)]
    convert abs_add_le ((t₀ 1 1 1 1 lam 1 + ℓ) - tₚ 1 1 1 1 lam 1 ℓ)
      (tₚ 1 1 1 1 lam 1 ℓ - (((1 : ℝ) ^ (-(1 / 2 : ℝ)) * lam - 7 / (4 * 1) +
        Real.sqrt 1 / (Real.sqrt 1 + 1 * Real.sqrt (1 * 1)) / 1) + ℓ)) using 2; ring
  have hC_lt : C / lam < 1 / 8 := by
    have := le_trans (le_max_right Λ₀ (8 * C)) (le_max_left _ 11)
    rw [div_lt_iff₀ (by linarith)]; dsimp [L] at *; linarith
  have hℓ_le8 : ℓ ≤ 1 / 8 := min_le_right _ _
  linarith

end Papers.arxiv_2502_01037
