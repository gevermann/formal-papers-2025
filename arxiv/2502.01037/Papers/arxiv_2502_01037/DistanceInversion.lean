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
public import Papers.arxiv_2502_01037.SmallLifetimePeak
public import Papers.arxiv_2502_01037.LargeLifetimePeak
public import Papers.arxiv_2502_01037.LargeLifetimeAsymp

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Distance Inversion from Measured Peak Time

Formalization of the small-lifetime (`\eqref{lambda_expan1}`) and large-lifetime
(`\eqref{lambda_expan2}`, `\eqref{expanforlambda}`, `\eqref{lambdaexpansion}`,
`\eqref{defalphatilde}`) distance-inversion formulas from Sections 1 and 4 of Chen, Eom,
Nakamura, and Nishimura (`arXiv:2502.01037`, CC BY 4.0) in Lean with standard axioms, together with
the regime bounds required by `LargeLifetimeInvAsymp` and `LargeLifetimeInvCounterexamples`.

## Main declarations

- Small-lifetime distance inversion (`\eqref{lambda_expan1}`):
  `Papers.«arxiv-2502.01037».smallLifetimeInvDist`,
  `Papers.«arxiv-2502.01037».smallLifetimeInvDist_asymp`.
- Large-lifetime logarithmic parameter and inversion formulas (`\eqref{defalphatilde}`,
  `\eqref{lambda_expan2}`, `\eqref{expanforlambda}`):
  `Papers.«arxiv-2502.01037».largeLifetimeAlphaTilde`,
  `Papers.«arxiv-2502.01037».largeLifetimeInvDistPaper`,
  `Papers.«arxiv-2502.01037».largeLifetimeInvDistSharp`,
  `Papers.«arxiv-2502.01037».largeLifetimeInvDistTwoTerm`.
- Large-lifetime peak-time inversion bounds:
  `Papers.«arxiv-2502.01037».neg_log_tilde_ratio_eq`,
  `Papers.«arxiv-2502.01037».largeLifetime_moderate_bounds`,
  `Papers.«arxiv-2502.01037».largeLifetime_large_bounds`,
  `Papers.«arxiv-2502.01037».largeLifetimeAlphaTilde_bounds`.
  (The sharp inversion theorems and counterexamples to `\eqref{lambda_expan2}` live in
  `Papers.«arxiv-2502.01037».LargeLifetimeInvAsymp` and
  `Papers.«arxiv-2502.01037».LargeLifetimeInvCounterexamples`.)

## Source correspondence & errata (`arXiv.tex`)

- Section 1 (`\eqref{expanforlambda}`, `\eqref{def_alphatilde}`, lines 215–233) & Section 4
  (`\eqref{lambda_expan1}`, `\eqref{lambda_expan2}`, `\eqref{lambdaexpansion}`,
  `\eqref{defalphatilde}`, lines 756–805): `smallLifetimeInvDist`, `largeLifetimeAlphaTilde`,
  `largeLifetimeInvDistPaper`, `largeLifetimeInvDistSharp`, `largeLifetimeInvDistTwoTerm`,
  `smallLifetimeInvDist_asymp`, and auxiliary bounds (`neg_log_tilde_ratio_eq`,
  `largeLifetime_moderate_bounds`, `largeLifetime_large_bounds`, `largeLifetimeAlphaTilde_bounds`).
- Erratum: from `largeLifetimeApproxPeakTime_asymp_three_term`,
  `(k - ℓ⁻¹)^{1/2} t = λ + (k - ℓ⁻¹)^{-1/4} α_λ λ^{1/2} + (1/2)(k - ℓ⁻¹)^{-1/2}(α_λ^2 - c_R)
  + O(...)` and `α_λ t^{1/2} = (k - ℓ⁻¹)^{-1/4} α_λ λ^{1/2} + (1/2)(k - ℓ⁻¹)^{-1/2} α_λ^2 +
  O(...)`, so the `α_λ^2` terms cancel identically rather than leaving `+(1/2) \tilde\alpha_t^2
  (k - ℓ⁻¹)^{-1/2}`. Moreover, `(α_λ - \tilde\alpha_t) t^{1/2} = (1/4)(k - ℓ⁻¹)^{-1/2} + O(...)`
  and the Robin shift yields the exact constant `(k - ℓ⁻¹)^{-1/2}(c_R / 2 - 1 / 4)` where
  `c_R ∈ [3/2, 7/2]`. Consequently `\eqref{lambda_expan2}` fails to achieve `O(t^{-1/2})` error
  both when `\alpha_\lambda → ∞` (`ℓ = λ`) and when `\alpha_\lambda` is bounded
  (`ℓ = 4 √π λ^{1/2}`).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2502_01037

/-! ### Section 4: Distance inversion formulas from peak time -/

/-- Small-lifetime distance inversion formula (`\eqref{lambda_expan1}`). -/
def smallLifetimeInvDist (v D k β ℓ t : ℝ) : ℝ :=
  k ^ (1 / 2 : ℝ) * t + 7 / 4 * k ^ (-(1 / 2 : ℝ)) -
    Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) * k ^ (-(1 / 2 : ℝ)) -
    ℓ * k ^ (1 / 2 : ℝ)

/-- Defining formula for `smallLifetimeInvDist`. -/
theorem smallLifetimeInvDist_def (v D k β ℓ t : ℝ) :
    smallLifetimeInvDist v D k β ℓ t =
      k ^ (1 / 2 : ℝ) * t + 7 / 4 * k ^ (-(1 / 2 : ℝ)) -
        Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) * k ^ (-(1 / 2 : ℝ)) -
        ℓ * k ^ (1 / 2 : ℝ) := by rfl

/-- Evaluation lemma for `smallLifetimeInvDist`. -/
@[simp, grind =]
theorem smallLifetimeInvDist_apply (v D k β ℓ t : ℝ) :
    smallLifetimeInvDist v D k β ℓ t =
      k ^ (1 / 2 : ℝ) * t + 7 / 4 * k ^ (-(1 / 2 : ℝ)) -
        Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) * k ^ (-(1 / 2 : ℝ)) -
        ℓ * k ^ (1 / 2 : ℝ) := by rfl

/-- Peak-time logarithmic parameter `\tilde\alpha_t` (`\eqref{defalphatilde}`). -/
def largeLifetimeAlphaTilde (k ℓ t : ℝ) : ℝ :=
  Real.sqrt
    (-Real.log (Real.sqrt Real.pi * ℓ⁻¹ * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)))

/-- Defining formula for `largeLifetimeAlphaTilde`. -/
theorem largeLifetimeAlphaTilde_def (k ℓ t : ℝ) :
    largeLifetimeAlphaTilde k ℓ t =
      Real.sqrt
        (-Real.log (Real.sqrt Real.pi * ℓ⁻¹ * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ))) := by
  rfl

/-- Evaluation lemma for `largeLifetimeAlphaTilde`. -/
@[simp, grind =]
theorem largeLifetimeAlphaTilde_apply (k ℓ t : ℝ) :
    largeLifetimeAlphaTilde k ℓ t =
      Real.sqrt
        (-Real.log (Real.sqrt Real.pi * ℓ⁻¹ * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ))) := by
  rfl

/-- Paper large-lifetime distance inversion formula (`\eqref{lambda_expan2}`). -/
def largeLifetimeInvDistPaper (k ℓ t : ℝ) : ℝ :=
  (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * t - largeLifetimeAlphaTilde k ℓ t * t ^ (1 / 2 : ℝ) +
    (largeLifetimeAlphaTilde k ℓ t) ^ 2 / 2 * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ))

/-- Defining formula for `largeLifetimeInvDistPaper`. -/
theorem largeLifetimeInvDistPaper_def (k ℓ t : ℝ) :
    largeLifetimeInvDistPaper k ℓ t =
      (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * t - largeLifetimeAlphaTilde k ℓ t * t ^ (1 / 2 : ℝ) +
        (largeLifetimeAlphaTilde k ℓ t) ^ 2 / 2 * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Evaluation lemma for `largeLifetimeInvDistPaper`. -/
@[simp, grind =]
theorem largeLifetimeInvDistPaper_apply (k ℓ t : ℝ) :
    largeLifetimeInvDistPaper k ℓ t =
      (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * t - largeLifetimeAlphaTilde k ℓ t * t ^ (1 / 2 : ℝ) +
        (largeLifetimeAlphaTilde k ℓ t) ^ 2 / 2 * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Sharp three-term large-lifetime distance inversion formula, canceling the quadratic
`\tilde\alpha_t^2` term and restoring the `(k - \ell^{-1})^{-1/2}(c_R / 2 - 1 / 4)` shift. -/
def largeLifetimeInvDistSharp (k ℓ t cR : ℝ) : ℝ :=
  (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * t - largeLifetimeAlphaTilde k ℓ t * t ^ (1 / 2 : ℝ) +
    (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * (cR / 2 - 1 / 4)

/-- Defining formula for `largeLifetimeInvDistSharp`. -/
theorem largeLifetimeInvDistSharp_def (k ℓ t cR : ℝ) :
    largeLifetimeInvDistSharp k ℓ t cR =
      (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * t - largeLifetimeAlphaTilde k ℓ t * t ^ (1 / 2 : ℝ) +
        (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * (cR / 2 - 1 / 4) := by rfl

/-- Evaluation lemma for `largeLifetimeInvDistSharp`. -/
@[simp, grind =]
theorem largeLifetimeInvDistSharp_apply (k ℓ t cR : ℝ) :
    largeLifetimeInvDistSharp k ℓ t cR =
      (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * t - largeLifetimeAlphaTilde k ℓ t * t ^ (1 / 2 : ℝ) +
        (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * (cR / 2 - 1 / 4) := by rfl

/-- Target-independent large-lifetime distance inversion formula centering `c_R / 2 - 1 / 4` at `1`
(`|(c_R / 2 - 1 / 4) - 1| ≤ 1 / 2` for all `x_{c3} > 0`). -/
def largeLifetimeInvDistTwoTerm (k ℓ t : ℝ) : ℝ :=
  (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * t - largeLifetimeAlphaTilde k ℓ t * t ^ (1 / 2 : ℝ) +
    (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ))

/-- Defining formula for `largeLifetimeInvDistTwoTerm`. -/
theorem largeLifetimeInvDistTwoTerm_def (k ℓ t : ℝ) :
    largeLifetimeInvDistTwoTerm k ℓ t =
      (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * t - largeLifetimeAlphaTilde k ℓ t * t ^ (1 / 2 : ℝ) +
        (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Evaluation lemma for `largeLifetimeInvDistTwoTerm`. -/
@[simp, grind =]
theorem largeLifetimeInvDistTwoTerm_apply (k ℓ t : ℝ) :
    largeLifetimeInvDistTwoTerm k ℓ t =
      (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * t - largeLifetimeAlphaTilde k ℓ t * t ^ (1 / 2 : ℝ) +
        (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) := by rfl

/-! ### Small-lifetime distance inversion theorem (`\eqref{lambda_expan1}`) -/

private lemma rpow_half_mul_rpow_neg_half {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) = 1 := by
  rw [← Real.rpow_add hx]; norm_num

private lemma smallLifetimeInvDist_sub_eq {v D k β ℓ lam t : ℝ} (hk : 0 < k) :
    smallLifetimeInvDist v D k β ℓ t - lam =
      k ^ (1 / 2 : ℝ) * (t - smallLifetimeAsympProfile v D k β lam ℓ) := by
  rw [smallLifetimeInvDist_def, smallLifetimeAsympProfile_def]
  have h1 : k ^ (1 / 2 : ℝ) * (k ^ (-(1 / 2 : ℝ)) * lam) = lam := by
    rw [← mul_assoc, rpow_half_mul_rpow_neg_half hk, one_mul]
  have h2 : k ^ (1 / 2 : ℝ) * (7 / (4 * k)) = 7 / 4 * k ^ (-(1 / 2 : ℝ)) := by
    have hpow : k ^ (1 / 2 : ℝ) * k⁻¹ = k ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hk]; norm_num
    calc k ^ (1 / 2 : ℝ) * (7 / (4 * k)) = (7 / 4) * (k ^ (1 / 2 : ℝ) * k⁻¹) := by ring
      _ = 7 / 4 * k ^ (-(1 / 2 : ℝ)) := by rw [hpow]
  have h3 : k ^ (1 / 2 : ℝ) * (Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) / k) =
      Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) * k ^ (-(1 / 2 : ℝ)) := by
    have hpow : k ^ (1 / 2 : ℝ) * k⁻¹ = k ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hk]; norm_num
    calc k ^ (1 / 2 : ℝ) * (Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) / k)
        = (Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D))) * (k ^ (1 / 2 : ℝ) * k⁻¹) := by
            ring
      _ = Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) * k ^ (-(1 / 2 : ℝ)) := by
            rw [hpow]
  calc k ^ (1 / 2 : ℝ) * t + 7 / 4 * k ^ (-(1 / 2 : ℝ)) -
        Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) * k ^ (-(1 / 2 : ℝ)) -
        ℓ * k ^ (1 / 2 : ℝ) - lam
      = k ^ (1 / 2 : ℝ) * t + k ^ (1 / 2 : ℝ) * (7 / (4 * k)) -
          k ^ (1 / 2 : ℝ) * (Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) / k) -
          ℓ * k ^ (1 / 2 : ℝ) - k ^ (1 / 2 : ℝ) * (k ^ (-(1 / 2 : ℝ)) * lam) := by
        rw [h1, h2, h3]
    _ = k ^ (1 / 2 : ℝ) * (t - (k ^ (-(1 / 2 : ℝ)) * lam - 7 / (4 * k) +
          Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) / k + ℓ)) := by ring

/-- Small-lifetime distance inversion theorem (`\eqref{lambda_expan1}`): under depth control
`|x_{c3} - √(v D) λ| ≤ M` and small `ℓ > 0`, evaluating `smallLifetimeInvDist` at the
small-lifetime approximate peak time `t = smallLifetimeApproxPeakTime v D k β lam xc3 ℓ` recovers
`λ` to accuracy `O(t⁻¹)`. -/
theorem smallLifetimeInvDist_asymp {v D k β M : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 < β) (hM : 0 ≤ M) :
    ∃ (C Λ₀ ℓ₀ : ℝ), 0 < C ∧ 0 < Λ₀ ∧ 0 < ℓ₀ ∧
      ∀ lam xc3 ℓ : ℝ, 0 < xc3 → |xc3 - Real.sqrt (v * D) * lam| ≤ M →
        Λ₀ ≤ lam → 0 < ℓ → ℓ ≤ ℓ₀ →
        let t := smallLifetimeApproxPeakTime v D k β lam xc3 ℓ
        0 < t ∧ |lam - smallLifetimeInvDist v D k β ℓ t| ≤ C / t := by
  obtain ⟨C₀, Λ₁, ℓ₀, hC₀, hΛ₁, hℓ₀, hasymp⟩ :=
    smallLifetimeApproxPeakTime_asymp hv hD hk hβ hM
  let kh : ℝ := k ^ (1 / 2 : ℝ)
  let knh : ℝ := k ^ (-(1 / 2 : ℝ))
  have hkh : 0 < kh := Real.rpow_pos_of_pos hk _
  have hknh : 0 < knh := Real.rpow_pos_of_pos hk _
  let B : ℝ := 7 / (4 * k) + C₀ + 1
  have hB : 0 < B := by positivity
  let Λ₀ : ℝ := max Λ₁ (max 1 (2 * B / knh))
  let C : ℝ := kh * C₀ * (knh + 1 / k + ℓ₀ + C₀)
  refine ⟨C, Λ₀, ℓ₀, by positivity, by positivity, hℓ₀,
    fun lam xc3 ℓ hxc3 hdepth hlam hℓ hℓ_le ↦ ?_⟩
  intro t
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have h1 : 1 ≤ lam := le_trans (le_max_left 1 _) (le_trans (le_max_right _ _) hlam)
  have herr := hasymp lam xc3 ℓ hxc3 hdepth (le_trans (le_max_left _ _) hlam) hℓ hℓ_le
  have hts_lo : knh * lam - 7 / (4 * k) ≤ smallLifetimeAsympProfile v D k β lam ℓ := by
    rw [smallLifetimeAsympProfile_def]
    have hrob : 0 ≤ Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) / k := by positivity
    linarith
  have hts_hi : smallLifetimeAsympProfile v D k β lam ℓ ≤ knh * lam + 1 / k + ℓ₀ := by
    rw [smallLifetimeAsympProfile_def]
    have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
    have hrob_le : Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [show 0 < β * Real.sqrt (v * D) by positivity])
    have hrob_div : Real.sqrt k / (Real.sqrt k + β * Real.sqrt (v * D)) / k ≤ 1 / k :=
      div_le_div_of_nonneg_right hrob_le hk.le
    linarith [show (0 : ℝ) < 7 / (4 * k) by positivity]
  have ht_lo : (knh / 2) * lam ≤ t := by
    have h2B : 2 * B ≤ knh * lam := by
      have hdiv := (div_le_iff₀ hknh).mp
        (le_trans (le_max_right 1 _) (le_trans (le_max_right _ _) hlam))
      linarith
    have habs := (abs_le.mp herr).1
    have hC₀_le : C₀ / lam ≤ C₀ := div_le_self hC₀.le h1
    dsimp [B] at h2B
    linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
  have ht_hi : t ≤ (knh + 1 / k + ℓ₀ + C₀) * lam := by
    have habs := (abs_le.mp herr).2
    have hC₀_le : C₀ / lam ≤ C₀ := div_le_self hC₀.le h1
    have h1k : 1 / k ≤ (1 / k) * lam := le_mul_of_one_le_right (by positivity) h1
    have hℓ_mul : ℓ₀ ≤ ℓ₀ * lam := le_mul_of_one_le_right hℓ₀.le h1
    have hC_mul : C₀ ≤ C₀ * lam := le_mul_of_one_le_right hC₀.le h1
    nlinarith [show 0 ≤ knh by positivity]
  refine ⟨ht_pos, ?_⟩
  rw [abs_sub_comm, smallLifetimeInvDist_sub_eq hk, abs_mul, abs_of_pos hkh]
  have hinv_le : lam⁻¹ ≤ (knh + 1 / k + ℓ₀ + C₀) * t⁻¹ := by
    rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hlam_pos ht_pos, one_mul]
    exact ht_hi
  calc kh * |t - smallLifetimeAsympProfile v D k β lam ℓ|
      ≤ kh * (C₀ / lam) := mul_le_mul_of_nonneg_left herr hkh.le
    _ = kh * C₀ * lam⁻¹ := by rw [div_eq_mul_inv]; ring
    _ ≤ kh * C₀ * ((knh + 1 / k + ℓ₀ + C₀) * t⁻¹) :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = C / t := by dsimp [C]; rw [div_eq_mul_inv]; ring

/-! ### Large-lifetime distance inversion: sharp analysis & counterexamples -/

private lemma log_one_add_le_self_di {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x :=
  (Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)

private lemma abs_log_one_add_sub_self_le_di {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have h1 : 0 < 1 + x := by linarith
  have hlog : Real.log ((1 + x)⁻¹) ≤ (1 + x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at hlog
  have hfrac : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [h1.ne']; ring
  have hpoly : x - x ^ 2 ≤ x / (1 + x) := by
    rw [le_div_iff₀ h1]
    have : 0 ≤ x ^ 3 := pow_nonneg hx 3
    linarith [show (x - x ^ 2) * (1 + x) = x - x ^ 3 by ring]
  rw [abs_le]
  exact ⟨by linarith, by linarith [log_one_add_le_self_di hx, sq_nonneg x]⟩

private lemma log_three_lt_two : Real.log 3 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith

private lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx]; norm_num

private lemma rpow_quarter_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
  rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx]; norm_num

private lemma rpow_neg_quarter_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (-(1 / 4 : ℝ))) ^ 2 = x ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx]; norm_num

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  by_contra hgt
  push Not at hgt
  have h1 : 0 < a - b := sub_pos.mpr hgt
  have h2 : 0 < a + b := by linarith only [hb, hgt]
  have h3 : 0 < (a - b) * (a + b) := mul_pos h1 h2
  linarith only [h, h3, show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring]

/-- Relating `-log(√π ℓ⁻¹ (k - ℓ⁻¹)^{-1/2} t^{1/2})` at the large-lifetime peak time `t` to
`α_λ² - (1/2) log(t / t₀)` where `t₀ = λ (k - ℓ⁻¹)^{-1/2}`. -/
theorem neg_log_tilde_ratio_eq {v D k β lam xc3 ℓ : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hcond : LargeLifetimeCondition k lam ℓ) :
    let κ := k - ℓ⁻¹
    let t₀ := lam * κ ^ (-(1 / 2 : ℝ))
    let t := largeLifetimeApproxPeakTime v D k β lam xc3 ℓ;
    -Real.log (Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) =
      (largeLifetimeAlpha k lam ℓ) ^ 2 - (1 / 2 : ℝ) * Real.log (t / t₀) := by
  intro κ t₀ t
  have hℓ : 0 < ℓ := largeLifetimeCondition_pos_ell hk hcond
  have hκ : 0 < κ := largeLifetimeCondition_sub_inv_pos hk hcond
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  have ht : 0 < t := largeLifetimeApproxPeakTime_pos hv hD hk hβ hlam hxc3 hcond
  let q : ℝ := Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ)
  have hq : 0 < q := (largeLifetimeCondition_ratio_mem_Ioo hk hlam hcond).1
  have hκ_comb : κ ^ (-(1 / 2 : ℝ)) = κ ^ (-(3 / 4 : ℝ)) * κ ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hκ]; norm_num
  have hratio_sq : ((t / t₀) ^ (1 / 2 : ℝ)) =
      κ ^ (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ) * lam ^ (-(1 / 2 : ℝ)) := by
    rw [Real.div_rpow ht.le ht₀.le]
    have ht₀_rpow : t₀ ^ (1 / 2 : ℝ) = lam ^ (1 / 2 : ℝ) * κ ^ (-(1 / 4 : ℝ)) := by
      dsimp [t₀]
      rw [Real.mul_rpow hlam.le (Real.rpow_nonneg hκ.le _), ← Real.rpow_mul hκ.le]
      norm_num
    rw [ht₀_rpow, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hκ.le, ← Real.rpow_neg hlam.le]
    norm_num; ring
  have hq_t : Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) =
      q * (t / t₀) ^ (1 / 2 : ℝ) := by
    rw [hratio_sq, hκ_comb]
    have hlam_canc : lam ^ (1 / 2 : ℝ) * lam ^ (-(1 / 2 : ℝ)) = 1 :=
      rpow_half_mul_rpow_neg_half hlam
    calc Real.sqrt Real.pi * ℓ⁻¹ * (κ ^ (-(3 / 4 : ℝ)) * κ ^ (1 / 4 : ℝ)) * t ^ (1 / 2 : ℝ)
        = (Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(3 / 4 : ℝ))) *
            (κ ^ (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ)) * 1 := by ring
      _ = (Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(3 / 4 : ℝ))) *
            (κ ^ (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ)) * (lam ^ (1 / 2 : ℝ) * lam ^ (-(1 / 2 : ℝ))) := by
          rw [hlam_canc]
      _ = q * (κ ^ (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ) * lam ^ (-(1 / 2 : ℝ))) := by
          dsimp [q]; ring
  rw [hq_t, Real.log_mul hq.ne' (Real.rpow_pos_of_pos (div_pos ht ht₀) _).ne',
    Real.log_rpow (div_pos ht ht₀)]
  dsimp [q]
  rw [sq_largeLifetimeAlpha hk hlam hcond]
  ring

/-- Excess-time bounds in the moderate-`α_λ` regime `α_λ² ≤ (k - ℓ⁻¹)^{1/2} λ`. -/
theorem largeLifetime_moderate_bounds {v D k β lam xc3 ℓ : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hcond : LargeLifetimeCondition k lam ℓ)
    (hmod : (largeLifetimeAlpha k lam ℓ) ^ 2 ≤ (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * lam) :
    let κ := k - ℓ⁻¹
    let t₀ := lam * κ ^ (-(1 / 2 : ℝ))
    let t := largeLifetimeApproxPeakTime v D k β lam xc3 ℓ
    let ε := t - t₀
    let ε₀ := κ ^ (-(3 / 4 : ℝ)) * largeLifetimeAlpha k lam ℓ * lam ^ (1 / 2 : ℝ)
    0 < ε ∧ ε ≤ 2 * t₀ ∧ ε ≤ 2 * ε₀ ∧
      ε / t₀ ≤ 2 * κ ^ (-(1 / 4 : ℝ)) * largeLifetimeAlpha k lam ℓ * lam ^ (-(1 / 2 : ℝ)) ∧
      t ≤ 3 * κ ^ (-(1 / 2 : ℝ)) * lam := by
  intro κ t₀ t ε ε₀
  have hκ : 0 < κ := largeLifetimeCondition_sub_inv_pos hk hcond
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  have hα : 0 < largeLifetimeAlpha k lam ℓ := largeLifetimeAlpha_pos hk hlam hcond
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  obtain ⟨hε, hR_nn, _, hlog, _⟩ := largeLifetime_eps_bounds hv hD hk hβ hlam hxc3 hcond
  change 0 < ε at hε
  change 0 ≤ _ at hR_nn
  change κ * ε ^ 2 / (t₀ + ε) = (largeLifetimeAlpha k lam ℓ) ^ 2 - _ at hlog
  have hquad_le : κ * ε ^ 2 / (t₀ + ε) ≤ (largeLifetimeAlpha k lam ℓ) ^ 2 := by
    linarith only [hlog, hR_nn]
  have hκt₀ : κ * t₀ = κ ^ (1 / 2 : ℝ) * lam := by
    dsimp [t₀]
    calc κ * (lam * κ ^ (-(1 / 2 : ℝ)))
        = lam * (κ ^ (1 : ℝ) * κ ^ (-(1 / 2 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = κ ^ (1 / 2 : ℝ) * lam := by rw [← Real.rpow_add hκ]; norm_num; ring
  have hε_le_2t₀ : ε ≤ 2 * t₀ := by
    by_contra hgt; push Not at hgt
    have hmul := mul_le_mul_of_nonneg_right hquad_le (by positivity : 0 ≤ t₀ + ε)
    rw [div_mul_cancel₀ _ (by positivity : t₀ + ε ≠ 0)] at hmul
    have h1 : ε ^ 2 ≤ t₀ * (t₀ + ε) := le_of_mul_le_mul_left (by
      calc κ * ε ^ 2 ≤ (largeLifetimeAlpha k lam ℓ) ^ 2 * (t₀ + ε) := hmul
        _ ≤ (κ ^ (1 / 2 : ℝ) * lam) * (t₀ + ε) := mul_le_mul_of_nonneg_right hmod (by positivity)
        _ = κ * (t₀ * (t₀ + ε)) := by rw [← hκt₀]; ring) hκ
    nlinarith only [h1, hgt, ht₀]
  have hε₀_sq : ε₀ ^ 2 = t₀ * κ⁻¹ * (largeLifetimeAlpha k lam ℓ) ^ 2 := by
    dsimp [ε₀, t₀]
    have hκ_sq : (κ ^ (-(3 / 4 : ℝ))) ^ 2 = κ ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (κ ^ _), ← Real.rpow_mul hκ.le]; norm_num
    have hκ_pow : κ ^ (-(3 / 2 : ℝ)) = κ ^ (-(1 / 2 : ℝ)) * κ⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hκ]; norm_num
    rw [mul_pow, mul_pow, hκ_sq, rpow_half_sq hlam.le, hκ_pow]; ring
  have hε_sq_le : ε ^ 2 ≤ 3 * ε₀ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hquad_le (by positivity : 0 ≤ t₀ + ε)
    rw [div_mul_cancel₀ _ (by positivity : t₀ + ε ≠ 0)] at hmul
    have h2 : κ * ε ^ 2 ≤ 3 * t₀ * (largeLifetimeAlpha k lam ℓ) ^ 2 := by
      nlinarith only [hmul, hε_le_2t₀, sq_nonneg (largeLifetimeAlpha k lam ℓ)]
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hκ.le)
    rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at h3
    rw [hε₀_sq]; linarith only [h3]
  have hε_le_2ε₀ : ε ≤ 2 * ε₀ := by nlinarith only [hε_sq_le, hε, hε₀]
  have hε_div_t₀ :
      ε / t₀ ≤ 2 * κ ^ (-(1 / 4 : ℝ)) * largeLifetimeAlpha k lam ℓ * lam ^ (-(1 / 2 : ℝ)) := by
    have hκ_div : κ ^ (-(3 / 4 : ℝ)) / κ ^ (-(1 / 2 : ℝ)) = κ ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_sub hκ]; norm_num
    have hlam_div : lam ^ (1 / 2 : ℝ) / lam = lam ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hlam]; norm_num
    calc ε / t₀ ≤ (2 * ε₀) / t₀ := div_le_div_of_nonneg_right hε_le_2ε₀ ht₀.le
      _ = 2 * (κ ^ (-(3 / 4 : ℝ)) / κ ^ (-(1 / 2 : ℝ))) *
            largeLifetimeAlpha k lam ℓ * (lam ^ (1 / 2 : ℝ) / lam) := by
          dsimp [ε₀, t₀]; ring
      _ = 2 * κ ^ (-(1 / 4 : ℝ)) * largeLifetimeAlpha k lam ℓ * lam ^ (-(1 / 2 : ℝ)) := by
          rw [hκ_div, hlam_div]
  have ht_le : t ≤ 3 * κ ^ (-(1 / 2 : ℝ)) * lam := by
    have ht_eq : t = t₀ + ε := by dsimp [ε]; ring
    rw [ht_eq]
    calc t₀ + ε ≤ 3 * t₀ := by linarith only [hε_le_2t₀]
      _ = 3 * κ ^ (-(1 / 2 : ℝ)) * lam := by dsimp [t₀]; ring
  exact ⟨hε, hε_le_2t₀, hε_le_2ε₀, hε_div_t₀, ht_le⟩

/-- Peak-time upper bound and `λ^{1/2}` comparison in the large-`α_λ` regime
`(k - ℓ⁻¹)^{1/2} λ < α_λ²`. -/
theorem largeLifetime_large_bounds {v D k β lam xc3 ℓ : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hcond : LargeLifetimeCondition k lam ℓ)
    (hlarge : (k - ℓ⁻¹) ^ (1 / 2 : ℝ) * lam < (largeLifetimeAlpha k lam ℓ) ^ 2) :
    let κ := k - ℓ⁻¹
    let t := largeLifetimeApproxPeakTime v D k β lam xc3 ℓ
    t ≤ 3 * κ⁻¹ * (largeLifetimeAlpha k lam ℓ) ^ 2 ∧
      lam ^ (1 / 2 : ℝ) ≤ κ ^ (-(1 / 4 : ℝ)) * largeLifetimeAlpha k lam ℓ := by
  intro κ t
  have hκ : 0 < κ := largeLifetimeCondition_sub_inv_pos hk hcond
  set t₀ := lam * κ ^ (-(1 / 2 : ℝ))
  set ε := t - t₀
  have ht₀ : 0 < t₀ := by positivity
  obtain ⟨hε, hR_nn, _, hlog, _⟩ := largeLifetime_eps_bounds hv hD hk hβ hlam hxc3 hcond
  change 0 < ε at hε
  change 0 ≤ _ at hR_nn
  change κ * ε ^ 2 / (t₀ + ε) = (largeLifetimeAlpha k lam ℓ) ^ 2 - _ at hlog
  have hquad_le : κ * ε ^ 2 / (t₀ + ε) ≤ (largeLifetimeAlpha k lam ℓ) ^ 2 := by
    linarith only [hlog, hR_nn]
  have ht₀_lt : t₀ < κ⁻¹ * (largeLifetimeAlpha k lam ℓ) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hlarge (inv_pos.mpr hκ)
    have hid : κ⁻¹ * (κ ^ (1 / 2 : ℝ) * lam) = t₀ := by
      dsimp [t₀]
      rw [← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hκ]; norm_num; ring
    linarith only [hmul, hid]
  have hε_le : ε ≤ 2 * κ⁻¹ * (largeLifetimeAlpha k lam ℓ) ^ 2 := by
    by_contra hgt; push Not at hgt
    have hsum : t₀ + ε < (3 / 2 : ℝ) * ε := by linarith only [ht₀_lt, hgt]
    have hmul := mul_le_mul_of_nonneg_right hquad_le (by positivity : 0 ≤ t₀ + ε)
    rw [div_mul_cancel₀ _ (by positivity : t₀ + ε ≠ 0)] at hmul
    have hlt : κ * ε ^ 2 < (3 / 2 : ℝ) * (largeLifetimeAlpha k lam ℓ) ^ 2 * ε := by
      nlinarith only [hmul, hsum, sq_pos_of_pos (largeLifetimeAlpha_pos hk hlam hcond)]
    have hlt_step : κ * ε < (3 / 2 : ℝ) * (largeLifetimeAlpha k lam ℓ) ^ 2 :=
      lt_of_mul_lt_mul_right (by linarith only [hlt] : (κ * ε) * ε <
        ((3 / 2 : ℝ) * (largeLifetimeAlpha k lam ℓ) ^ 2) * ε) hε.le
    have hlt2 : ε < (3 / 2 : ℝ) * κ⁻¹ * (largeLifetimeAlpha k lam ℓ) ^ 2 := by
      have hm := mul_lt_mul_of_pos_left hlt_step (inv_pos.mpr hκ)
      rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at hm
      linarith only [hm]
    linarith only [hlt2, hgt, show 0 ≤ κ⁻¹ * (largeLifetimeAlpha k lam ℓ) ^ 2 by positivity]
  have hlam12 : lam ^ (1 / 2 : ℝ) ≤ κ ^ (-(1 / 4 : ℝ)) * largeLifetimeAlpha k lam ℓ := by
    have hadd : κ ^ (-(1 / 2 : ℝ)) * κ ^ (1 / 2 : ℝ) = 1 := by
      rw [mul_comm]; exact rpow_half_mul_rpow_neg_half hκ
    have hsq : lam ≤ κ ^ (-(1 / 2 : ℝ)) * (largeLifetimeAlpha k lam ℓ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hlarge.le (Real.rpow_nonneg hκ.le (-(1 / 2 : ℝ)))
      rwa [← mul_assoc, hadd, one_mul] at hmul
    have hsq2 : (lam ^ (1 / 2 : ℝ)) ^ 2 ≤
        (κ ^ (-(1 / 4 : ℝ)) * largeLifetimeAlpha k lam ℓ) ^ 2 := by
      rw [rpow_half_sq hlam.le, mul_pow, rpow_neg_quarter_sq hκ.le]; exact hsq
    have hα : 0 ≤ largeLifetimeAlpha k lam ℓ := (largeLifetimeAlpha_pos hk hlam hcond).le
    exact le_of_sq_le_sq_of_nonneg (by positivity) hsq2
  exact ⟨by dsimp [ε] at hε_le; linarith only [ht₀_lt, hε_le], hlam12⟩

/-- Uniform comparison between `\tilde\alpha_t` and `α_λ` and strict positivity of
`ℓ - √π (k - ℓ⁻¹)^{-1/2} t^{1/2}` at the large-lifetime peak time `t`. -/
theorem largeLifetimeAlphaTilde_bounds {k₀ α₀ v D k β lam xc3 ℓ : ℝ}
    (hk₀ : 0 < k₀) (hα₀ : 0 < α₀) (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β)
    (hlam : max (2 * k₀ ^ (-(1 / 2 : ℝ))) (4 * k₀ ^ (-(1 / 2 : ℝ)) / α₀ ^ 2) ≤ lam)
    (hxc3 : 0 < xc3) (hκ_ge : k₀ ≤ k - ℓ⁻¹) (hα_ge : α₀ ≤ largeLifetimeAlpha k lam ℓ)
    (hcond : LargeLifetimeCondition k lam ℓ) :
    let t := largeLifetimeApproxPeakTime v D k β lam xc3 ℓ
    Real.sqrt Real.pi * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) < ℓ ∧
      0 < largeLifetimeAlphaTilde k ℓ t ∧
      (1 / 2 : ℝ) * (largeLifetimeAlpha k lam ℓ) ^ 2 ≤ (largeLifetimeAlphaTilde k ℓ t) ^ 2 ∧
      (largeLifetimeAlphaTilde k ℓ t) ^ 2 ≤ (largeLifetimeAlpha k lam ℓ) ^ 2 := by
  intro t
  have hℓ : 0 < ℓ := largeLifetimeCondition_pos_ell hk hcond
  have hκ : 0 < k - ℓ⁻¹ := lt_of_lt_of_le hk₀ hκ_ge
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hα_pos : 0 < largeLifetimeAlpha k lam ℓ := lt_of_lt_of_le hα₀ hα_ge
  set κ := k - ℓ⁻¹
  set t₀ := lam * κ ^ (-(1 / 2 : ℝ))
  have ht₀_pos : 0 < t₀ := by positivity
  have ht_gt : t₀ < t := largeLifetimeApproxPeakTime_gt hv hD hk hβ hlam_pos hxc3 hcond
  have ht_pos : 0 < t := lt_trans ht₀_pos ht_gt
  have hneg_log := neg_log_tilde_ratio_eq hv hD hk hβ hlam_pos hxc3 hcond
  dsimp only at hneg_log
  have hlog_pos : 0 < Real.log (t / t₀) := Real.log_pos ((one_lt_div ht₀_pos).mpr ht_gt)
  have hhalf_le :
      (1 / 2 : ℝ) * Real.log (t / t₀) ≤ (1 / 2 : ℝ) * (largeLifetimeAlpha k lam ℓ) ^ 2 := by
    by_cases hmod : (largeLifetimeAlpha k lam ℓ) ^ 2 ≤ κ ^ (1 / 2 : ℝ) * lam
    · obtain ⟨hε, _, _, hε_div_t₀, _⟩ :=
        largeLifetime_moderate_bounds hv hD hk hβ hlam_pos hxc3 hcond hmod
      have hε_div : (t - t₀) / t₀ ≤
          2 * κ ^ (-(1 / 4 : ℝ)) * largeLifetimeAlpha k lam ℓ * lam ^ (-(1 / 2 : ℝ)) :=
        hε_div_t₀
      have hdiv_eq : t / t₀ = 1 + (t - t₀) / t₀ := by field_simp [ht₀_pos.ne']; ring
      have hlog_le : Real.log (t / t₀) ≤ (t - t₀) / t₀ := by
        rw [hdiv_eq]; exact log_one_add_le_self_di (div_nonneg hε.le ht₀_pos.le)
      have hk14 : κ ^ (-(1 / 4 : ℝ)) ≤ k₀ ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hk₀ hκ_ge (by norm_num)
      have hlam12_lo : 2 * k₀ ^ (-(1 / 4 : ℝ)) / α₀ ≤ lam ^ (1 / 2 : ℝ) := by
        have h1 : 4 * k₀ ^ (-(1 / 2 : ℝ)) / α₀ ^ 2 ≤ lam := le_trans (le_max_right _ _) hlam
        have hsq : (2 * k₀ ^ (-(1 / 4 : ℝ)) / α₀) ^ 2 ≤ (lam ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [rpow_half_sq hlam_pos.le, div_pow, mul_pow, rpow_neg_quarter_sq hk₀.le]
          linarith only [h1, show (2 : ℝ) ^ 2 * k₀ ^ (-(1 / 2 : ℝ)) / α₀ ^ 2 =
            4 * k₀ ^ (-(1 / 2 : ℝ)) / α₀ ^ 2 by ring]
        nlinarith only [hsq, Real.rpow_nonneg hlam_pos.le (1 / 2 : ℝ),
          Real.rpow_nonneg hk₀.le (-(1 / 4 : ℝ)), hα₀]
      have hk_lam_le : κ ^ (-(1 / 4 : ℝ)) * lam ^ (-(1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) * α₀ := by
        have hinv_le : lam ^ (-(1 / 2 : ℝ)) ≤ α₀ / (2 * k₀ ^ (-(1 / 4 : ℝ))) := by
          rw [Real.rpow_neg hlam_pos.le]
          have hinv := inv_anti₀ (by positivity : 0 < 2 * k₀ ^ (-(1 / 4 : ℝ)) / α₀) hlam12_lo
          rwa [inv_div] at hinv
        calc κ ^ (-(1 / 4 : ℝ)) * lam ^ (-(1 / 2 : ℝ))
            ≤ k₀ ^ (-(1 / 4 : ℝ)) * (α₀ / (2 * k₀ ^ (-(1 / 4 : ℝ)))) :=
              mul_le_mul hk14 hinv_le (by positivity) (by positivity)
          _ = (1 / 2 : ℝ) * α₀ := by field_simp [(Real.rpow_pos_of_pos hk₀ _).ne']
      calc (1 / 2 : ℝ) * Real.log (t / t₀)
          ≤ (1 / 2 : ℝ) * ((t - t₀) / t₀) := by linarith only [hlog_le]
        _ ≤ (κ ^ (-(1 / 4 : ℝ)) * lam ^ (-(1 / 2 : ℝ))) * largeLifetimeAlpha k lam ℓ := by
            linarith only [hε_div]
        _ ≤ ((1 / 2 : ℝ) * α₀) * largeLifetimeAlpha k lam ℓ :=
            mul_le_mul_of_nonneg_right hk_lam_le hα_pos.le
        _ ≤ ((1 / 2 : ℝ) * largeLifetimeAlpha k lam ℓ) * largeLifetimeAlpha k lam ℓ :=
            mul_le_mul_of_nonneg_right (by linarith only [hα_ge]) hα_pos.le
        _ = (1 / 2 : ℝ) * (largeLifetimeAlpha k lam ℓ) ^ 2 := by ring
    · push Not at hmod
      obtain ⟨ht_le, _⟩ := largeLifetime_large_bounds hv hD hk hβ hlam_pos hxc3 hcond hmod
      let x : ℝ := (largeLifetimeAlpha k lam ℓ) ^ 2 / (κ ^ (1 / 2 : ℝ) * lam)
      have hx_gt : 1 < x := (one_lt_div (by positivity)).mpr hmod
      have hratio_le : t / t₀ ≤ 3 * x := by
        rw [div_le_iff₀ ht₀_pos]
        have heq : 3 * x * t₀ = 3 * κ⁻¹ * (largeLifetimeAlpha k lam ℓ) ^ 2 := by
          dsimp [x, t₀]
          have hid : κ ^ (-(1 / 2 : ℝ)) / κ ^ (1 / 2 : ℝ) = κ⁻¹ := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hκ.le, ← Real.rpow_add hκ]; norm_num
            exact Real.rpow_neg_one κ
          calc 3 * ((largeLifetimeAlpha k lam ℓ) ^ 2 / (κ ^ (1 / 2 : ℝ) * lam)) *
                (lam * κ ^ (-(1 / 2 : ℝ)))
              = 3 * (κ ^ (-(1 / 2 : ℝ)) / κ ^ (1 / 2 : ℝ)) *
                  (lam / lam) * (largeLifetimeAlpha k lam ℓ) ^ 2 := by ring
            _ = 3 * κ⁻¹ * (largeLifetimeAlpha k lam ℓ) ^ 2 := by
                rw [hid, div_self hlam_pos.ne', mul_one]
        linarith only [ht_le, heq]
      have hlog_bd : Real.log (t / t₀) ≤ 2 * x := by
        have h1 : Real.log (t / t₀) ≤ Real.log (3 * x) :=
          Real.log_le_log (div_pos ht_pos ht₀_pos) hratio_le
        have h2 : Real.log (3 * x) = Real.log 3 + Real.log x :=
          Real.log_mul (by norm_num) (by linarith)
        have h3 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
        linarith only [h1, h2, h3, log_three_lt_two, hx_gt]
      have hκ_lam_ge : 2 ≤ κ ^ (1 / 2 : ℝ) * lam := by
        have hk12 : k₀ ^ (1 / 2 : ℝ) ≤ κ ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hk₀.le hκ_ge (by norm_num)
        have hlam_ge : 2 * k₀ ^ (-(1 / 2 : ℝ)) ≤ lam := le_trans (le_max_left _ _) hlam
        calc (2 : ℝ) = k₀ ^ (1 / 2 : ℝ) * (2 * k₀ ^ (-(1 / 2 : ℝ))) := by
              rw [mul_left_comm, rpow_half_mul_rpow_neg_half hk₀, mul_one]
          _ ≤ κ ^ (1 / 2 : ℝ) * lam :=
              mul_le_mul hk12 hlam_ge (by positivity) (Real.rpow_nonneg hκ.le _)
      have hx_le : x ≤ (1 / 2 : ℝ) * (largeLifetimeAlpha k lam ℓ) ^ 2 := by
        have h1 : (largeLifetimeAlpha k lam ℓ) ^ 2 / (κ ^ (1 / 2 : ℝ) * lam) ≤
            (largeLifetimeAlpha k lam ℓ) ^ 2 / 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_two hκ_lam_ge
        linarith only [h1]
      linarith only [hlog_bd, hx_le]
  have hneg_ge : (1 / 2 : ℝ) * (largeLifetimeAlpha k lam ℓ) ^ 2 ≤
      -Real.log (Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) := by
    linarith only [hneg_log, hhalf_le]
  have hneg_pos : 0 < -Real.log (Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) :=
    lt_of_lt_of_le (by positivity) hneg_ge
  have hneg_le : -Real.log (Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) ≤
      (largeLifetimeAlpha k lam ℓ) ^ 2 := by
    linarith only [hneg_log, hlog_pos]
  have hqt_lt1 : Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) < 1 := by
    by_contra hle; push Not at hle
    have hln := Real.log_nonneg hle
    linarith only [hln, hneg_pos]
  have hℓ_gt : Real.sqrt Real.pi * κ ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) < ℓ := by
    have hmul := mul_lt_mul_of_pos_right hqt_lt1 hℓ
    calc Real.sqrt Real.pi * κ ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)
        = (Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) * ℓ := by
            field_simp [hℓ.ne']
      _ < 1 * ℓ := hmul
      _ = ℓ := one_mul ℓ
  have hsq_eq : (largeLifetimeAlphaTilde k ℓ t) ^ 2 =
      -Real.log (Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) := by
    rw [largeLifetimeAlphaTilde_apply]; exact Real.sq_sqrt hneg_pos.le
  refine ⟨hℓ_gt, ?_, ?_, ?_⟩
  · rw [largeLifetimeAlphaTilde_apply, Real.sqrt_pos]; exact hneg_pos
  · rw [hsq_eq]; exact hneg_ge
  · rw [hsq_eq]; exact hneg_le

end Papers.arxiv_2502_01037
