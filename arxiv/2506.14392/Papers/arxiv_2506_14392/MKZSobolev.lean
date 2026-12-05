module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, Parvan Parvanov, Rumen
   Uluchev, "Higher Order Approximation of Continuous Functions by a Modified Meyer-König and
   Zeller-Type Operator", arXiv:2506.14392, https://arxiv.org/abs/2506.14392. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14392.MKZBasic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Sobolev `W^2(\varphi)` Estimates and Integration by Parts (`arXiv:2506.14392`)

Proves polynomial growth of the Durrmeyer coefficients `u_{n,k}(f)` for `IntervalIntegrable`
functions, logarithmic growth and integrability of functions in `W^2(\varphi)[0, 1)`, pointwise
Korovkin convergence `M_s(g, x) → g(x)` on `W^2(\varphi)[0, 1)`, and the integration-by-parts
identity expressing `u_{n,m}(\widetilde{D} g)` in terms of `u_{n, m ± 1}(g)` and `u_{n, m}(g)`.
-/

namespace Papers.arxiv_2506_14392

public section

open Filter MeasureTheory Topology
open scoped ENNReal

/-! ### 1. Polynomial Growth of Durrmeyer Coefficients and `W^2(\varphi)` Growth -/

/-- For any `IntervalIntegrable` function `f` on `[0, 1]` and `n ≥ 1`, the Durrmeyer coefficients
`u_{n,k}(f)` grow at most polynomially in `k` (with degree `n`). -/
theorem exists_poly_bound_mkzDurrmeyerCoeff {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    ∃ C : ℝ, ∀ k : ℕ, |mkzDurrmeyerCoeff n k f| ≤ C * ((k : ℝ) + 1) ^ n := by
  let I : ℝ := ∫ t in (0 : ℝ)..1, |f t|
  have hI_nn : 0 ≤ I :=
    intervalIntegral.integral_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (fun _ _ => abs_nonneg _)
  let C : ℝ := max |f 0| ((n : ℝ) * (((n : ℝ) + 1) ^ n * I))
  have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (le_max_left _ _)
  refine ⟨C, fun k => ?_⟩
  cases k with
  | zero =>
    rw [mkzDurrmeyerCoeff_zero]
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one]
    exact le_max_left _ _
  | succ k =>
    rw [mkzDurrmeyerCoeff_succ, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hch : ((n + k).choose k : ℝ) ≤ ((n : ℝ) + 1) ^ n * ((k : ℝ) + 1) ^ n := by
      have h1 : (n + k).choose k = (n + k).choose n := by
        simpa [Nat.add_sub_cancel_left] using Nat.choose_symm (Nat.le_add_right n k)
      have h2 : ((n + k).choose n : ℝ) ≤ ((n + k : ℕ) : ℝ) ^ n :=
        (Nat.choose_le_pow_div n (n + k)).trans
          (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos n))
      have h3 : (n + k : ℝ) ≤ ((n : ℝ) + 1) * ((k : ℝ) + 1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
      calc ((n + k).choose k : ℝ) = ((n + k).choose n : ℝ) := by exact_mod_cast h1
        _ ≤ ((n + k : ℕ) : ℝ) ^ n := h2
        _ = ((n : ℝ) + k) ^ n := by push_cast; rfl
        _ ≤ (((n : ℝ) + 1) * ((k : ℝ) + 1)) ^ n :=
          pow_le_pow_left₀ (by positivity) h3 n
        _ = ((n : ℝ) + 1) ^ n * ((k : ℝ) + 1) ^ n := mul_pow _ _ _
    have hint_le : |∫ t in (0 : ℝ)..1,
        ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * f t| ≤
        ((n + k).choose k : ℝ) * I := by
      calc |∫ t in (0 : ℝ)..1,
            ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * f t|
          ≤ ∫ t in (0 : ℝ)..1,
            |((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * f t| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ t in (0 : ℝ)..1, ((n + k).choose k : ℝ) * |f t| := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (intervalIntegrable_weight_mul (n := n) (k := k) hf).abs
              (hf.abs.const_mul _) fun t ht => ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
              abs_of_nonneg (pow_nonneg ht.1 _),
              abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
            have ht1 : t ^ k * (1 - t) ^ (n - 1) ≤ 1 := by
              calc t ^ k * (1 - t) ^ (n - 1)
                  ≤ 1 * 1 := mul_le_mul (pow_le_one₀ ht.1 ht.2)
                    (pow_le_one₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1]))
                    (pow_nonneg (sub_nonneg.mpr ht.2) _) zero_le_one
                _ = 1 := one_mul 1
            calc ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * |f t|
                = ((n + k).choose k : ℝ) * (t ^ k * (1 - t) ^ (n - 1)) * |f t| := by ring
              _ ≤ ((n + k).choose k : ℝ) * 1 * |f t| := by gcongr
              _ = ((n + k).choose k : ℝ) * |f t| := by ring
        _ = ((n + k).choose k : ℝ) * I := intervalIntegral.integral_const_mul _ _
    have hpow_mono : ((k : ℝ) + 1) ^ n ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ n := by
      refine pow_le_pow_left₀ (by positivity) ?_ n
      push_cast; linarith
    calc (n : ℝ) * |∫ t in (0 : ℝ)..1,
            ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * f t|
        ≤ (n : ℝ) * (((n + k).choose k : ℝ) * I) :=
          mul_le_mul_of_nonneg_left hint_le (Nat.cast_nonneg _)
      _ ≤ (n : ℝ) * (((n : ℝ) + 1) ^ n * ((k : ℝ) + 1) ^ n * I) := by gcongr
      _ = ((n : ℝ) * (((n : ℝ) + 1) ^ n * I)) * ((k : ℝ) + 1) ^ n := by ring
      _ ≤ C * (((k + 1 : ℕ) : ℝ) + 1) ^ n :=
          mul_le_mul (le_max_right _ _) hpow_mono (by positivity) hC_nn

private theorem w2Phi_ae_abs_wD_le {g : ℝ → ℝ} (hg : InW2Phi g) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), |wD g t| ≤ essSupIco (wD g) := by
  rw [inW2Phi_iff] at hg
  have hmem := hg.2.2.2
  have hne : eLpNorm (wD g) ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1)) ≠ ⊤ :=
    hmem.eLpNorm_lt_top.ne
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ‖wD g t‖ₑ ≤ eLpNorm (wD g) ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    rw [eLpNorm_exponent_top hmem.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
    exact ENNReal.ae_le_essSup _
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm] at hae
  have hne' : eLpNorm (wD g) ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≠ ⊤ := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ico]
  filter_upwards [hae] with t ht
  rw [essSupIco_def, ← Measure.restrict_congr_set Ioo_ae_eq_Ico]
  rw [Real.eNorm_eq_ofReal_abs] at ht
  have hle := ENNReal.toReal_mono hne' ht
  rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at hle

private theorem w2Phi_deriv_bound_left {g : ℝ → ℝ} (hg : InW2Phi g) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    |deriv g t| ≤ |deriv g (1 / 2)| + 4 * essSupIco (wD g) * |Real.log t| := by
  have hg' := (inW2Phi_iff g).mp hg
  have hsub : Set.Icc t (1 / 2) ⊆ Set.Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨lt_of_lt_of_le ht.1 hs.1, by linarith [hs.2]⟩
  have hac := locallyAbsolutelyContinuousOn_iff.mp hg'.2.2.1 ht.2 hsub
  have hftc : ∫ s in t..(1 / 2 : ℝ), deriv (deriv g) s = deriv g (1 / 2) - deriv g t :=
    hac.integral_deriv_eq_sub
  have hint_d2 : IntervalIntegrable (deriv (deriv g)) volume t (1 / 2) :=
    hac.intervalIntegrable_deriv
  have hae_Ioo := w2Phi_ae_abs_wD_le hg
  rw [ae_restrict_iff' measurableSet_Ioo] at hae_Ioo
  have hinv_int : IntervalIntegrable (fun s : ℝ => s⁻¹) volume t (1 / 2) :=
    ContinuousOn.intervalIntegrable_of_Icc ht.2
      (continuousOn_id.inv₀ fun s hs => by dsimp only [id]; linarith [ht.1, hs.1])
  have hmono : |∫ s in t..(1 / 2 : ℝ), deriv (deriv g) s| ≤
      ∫ s in t..(1 / 2 : ℝ), (4 * essSupIco (wD g)) * s⁻¹ := by
    calc |∫ s in t..(1 / 2 : ℝ), deriv (deriv g) s|
        ≤ ∫ s in t..(1 / 2 : ℝ), |deriv (deriv g) s| :=
          intervalIntegral.abs_integral_le_integral_abs ht.2
      _ ≤ ∫ s in t..(1 / 2 : ℝ), (4 * essSupIco (wD g)) * s⁻¹ := by
          refine intervalIntegral.integral_mono_ae_restrict ht.2 hint_d2.abs
            (hinv_int.const_mul _) ?_
          change ∀ᵐ s ∂(volume.restrict (Set.Icc t (1 / 2))),
            |deriv (deriv g) s| ≤ 4 * essSupIco (wD g) * s⁻¹
          rw [ae_restrict_iff' measurableSet_Icc]
          filter_upwards [hae_Ioo] with s hs hsIcc
          have hsIoo : s ∈ Set.Ioo (0 : ℝ) 1 := hsub hsIcc
          have hw := hs hsIoo
          rw [wD_apply, phiWeight_apply, abs_mul,
            abs_of_nonneg (by nlinarith [hsIoo.1] : 0 ≤ s * (1 - s) ^ 2)] at hw
          have h1s : (1 / 4 : ℝ) ≤ (1 - s) ^ 2 := by nlinarith [hsIcc.2]
          have hphi_pos : 0 < s * (1 - s) ^ 2 :=
            mul_pos hsIoo.1 (sq_pos_of_pos (by linarith [hsIoo.2]))
          have h1 : |deriv (deriv g) s| ≤ essSupIco (wD g) / (s * (1 - s) ^ 2) :=
            (le_div_iff₀' hphi_pos).mpr hw
          have h2 : essSupIco (wD g) / (s * (1 - s) ^ 2) ≤ (4 * essSupIco (wD g)) * s⁻¹ := by
            rw [div_le_iff₀ hphi_pos]
            have hM : 0 ≤ essSupIco (wD g) := essSupIco_nonneg _
            have hs_ne : s ≠ 0 := hsIoo.1.ne'
            have : (4 * essSupIco (wD g)) * s⁻¹ * (s * (1 - s) ^ 2) =
                essSupIco (wD g) * (4 * (1 - s) ^ 2) := by field_simp [hs_ne]
            rw [this]; nlinarith
          exact h1.trans h2
  have hint_inv : ∫ s in t..(1 / 2 : ℝ), (4 * essSupIco (wD g)) * s⁻¹ =
      4 * essSupIco (wD g) * (Real.log (1 / 2) - Real.log t) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => by
          rw [Set.uIcc_of_le ht.2] at hs
          exact Real.hasDerivAt_log (by linarith [ht.1, hs.1])) hinv_int]
  have hlog_le : Real.log (1 / 2) - Real.log t ≤ |Real.log t| := by
    have hlog12 : Real.log (1 / 2 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    have hlogt : Real.log t ≤ 0 := Real.log_nonpos ht.1.le (by linarith [ht.2])
    rw [abs_of_nonpos hlogt]; linarith
  have htri : |deriv g t| ≤ |deriv g (1 / 2)| + |deriv g (1 / 2) - deriv g t| := by
    have := abs_sub (deriv g (1 / 2)) (deriv g (1 / 2) - deriv g t)
    simpa [sub_sub_cancel] using this
  have hM := essSupIco_nonneg (wD g)
  rw [hftc, hint_inv] at hmono
  nlinarith

private theorem w2Phi_deriv_bound_right {g : ℝ → ℝ} (hg : InW2Phi g) {t : ℝ}
    (ht : t ∈ Set.Ico (1 / 2 : ℝ) 1) :
    |deriv g t| ≤ |deriv g (1 / 2)| + 2 * essSupIco (wD g) / (1 - t) := by
  have hg' := (inW2Phi_iff g).mp hg
  have hsub : Set.Icc (1 / 2 : ℝ) t ⊆ Set.Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 ht.2⟩
  have hac := locallyAbsolutelyContinuousOn_iff.mp hg'.2.2.1 ht.1 hsub
  have hftc : ∫ s in (1 / 2 : ℝ)..t, deriv (deriv g) s = deriv g t - deriv g (1 / 2) :=
    hac.integral_deriv_eq_sub
  have hint_d2 : IntervalIntegrable (deriv (deriv g)) volume (1 / 2) t :=
    hac.intervalIntegrable_deriv
  have hae_Ioo := w2Phi_ae_abs_wD_le hg
  rw [ae_restrict_iff' measurableSet_Ioo] at hae_Ioo
  have hderiv_antideriv : ∀ s ∈ Set.uIcc (1 / 2 : ℝ) t,
      HasDerivAt (fun u : ℝ => (1 - u)⁻¹) (((1 - s) ^ 2)⁻¹) s := by
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    have h1s : 1 - s ≠ 0 := by linarith [hs.2, ht.2]
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := (hasDerivAt_id s).const_sub (1 : ℝ)
    convert h1.inv h1s using 1
    field_simp [h1s]
  have hint_sq : IntervalIntegrable (fun s : ℝ => (2 * essSupIco (wD g)) * ((1 - s) ^ 2)⁻¹)
      volume (1 / 2) t := by
    refine (ContinuousOn.intervalIntegrable_of_Icc ht.1 ?_).const_mul _
    refine ContinuousOn.inv₀ (ContinuousOn.pow (continuousOn_const.sub continuousOn_id) 2) ?_
    intro s hs; exact pow_ne_zero 2 (by linarith [hs.2, ht.2])
  have hmono : |∫ s in (1 / 2 : ℝ)..t, deriv (deriv g) s| ≤
      ∫ s in (1 / 2 : ℝ)..t, (2 * essSupIco (wD g)) * ((1 - s) ^ 2)⁻¹ := by
    calc |∫ s in (1 / 2 : ℝ)..t, deriv (deriv g) s|
        ≤ ∫ s in (1 / 2 : ℝ)..t, |deriv (deriv g) s| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ s in (1 / 2 : ℝ)..t, (2 * essSupIco (wD g)) * ((1 - s) ^ 2)⁻¹ := by
          refine intervalIntegral.integral_mono_ae_restrict ht.1 hint_d2.abs hint_sq ?_
          change ∀ᵐ s ∂(volume.restrict (Set.Icc (1 / 2) t)),
            |deriv (deriv g) s| ≤ 2 * essSupIco (wD g) * ((1 - s) ^ 2)⁻¹
          rw [ae_restrict_iff' measurableSet_Icc]
          filter_upwards [hae_Ioo] with s hs hsIcc
          have hsIoo : s ∈ Set.Ioo (0 : ℝ) 1 := hsub hsIcc
          have hw := hs hsIoo
          rw [wD_apply, phiWeight_apply, abs_mul,
            abs_of_nonneg (by nlinarith [hsIoo.1] : 0 ≤ s * (1 - s) ^ 2)] at hw
          have hphi_pos : 0 < s * (1 - s) ^ 2 :=
            mul_pos hsIoo.1 (sq_pos_of_pos (by linarith [hsIoo.2]))
          have h1 : |deriv (deriv g) s| ≤ essSupIco (wD g) / (s * (1 - s) ^ 2) :=
            (le_div_iff₀' hphi_pos).mpr hw
          have h2 : essSupIco (wD g) / (s * (1 - s) ^ 2) ≤
              (2 * essSupIco (wD g)) * ((1 - s) ^ 2)⁻¹ := by
            rw [div_le_iff₀ hphi_pos]
            have hM : 0 ≤ essSupIco (wD g) := essSupIco_nonneg _
            have h1s_ne : 1 - s ≠ 0 := by linarith [hsIoo.2]
            have : (2 * essSupIco (wD g)) * ((1 - s) ^ 2)⁻¹ * (s * (1 - s) ^ 2) =
                essSupIco (wD g) * (2 * s) := by field_simp [h1s_ne]
            rw [this]; nlinarith [hsIcc.1]
          exact h1.trans h2
  have hint_eval : ∫ s in (1 / 2 : ℝ)..t, (2 * essSupIco (wD g)) * ((1 - s) ^ 2)⁻¹ =
      2 * essSupIco (wD g) * ((1 - t)⁻¹ - 2) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_antideriv
        (ContinuousOn.intervalIntegrable_of_Icc ht.1 (ContinuousOn.inv₀
          (ContinuousOn.pow (continuousOn_const.sub continuousOn_id) 2)
          fun s hs => pow_ne_zero 2 (by linarith [hs.2, ht.2])))]
    norm_num
  have htri : |deriv g t| ≤ |deriv g (1 / 2)| + |deriv g t - deriv g (1 / 2)| := by
    have := abs_add_le (deriv g (1 / 2)) (deriv g t - deriv g (1 / 2))
    simpa [add_sub_cancel] using this
  have hM := essSupIco_nonneg (wD g)
  rw [hftc, hint_eval] at hmono
  have hdiv : 2 * essSupIco (wD g) * ((1 - t)⁻¹ - 2) ≤ 2 * essSupIco (wD g) / (1 - t) := by
    rw [div_eq_mul_inv]; nlinarith
  linarith

private theorem w2Phi_val_bound_right {g : ℝ → ℝ} (hg : InW2Phi g) {t : ℝ}
    (ht : t ∈ Set.Ico (1 / 2 : ℝ) 1) :
    |g t| ≤ |g (1 / 2)| + |deriv g (1 / 2)| + 2 * essSupIco (wD g) * |Real.log (1 - t)| := by
  have hg' := (inW2Phi_iff g).mp hg
  have hsub : Set.Icc (1 / 2 : ℝ) t ⊆ Set.Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 ht.2⟩
  have hac := locallyAbsolutelyContinuousOn_iff.mp hg'.2.1 ht.1 hsub
  have hftc : ∫ s in (1 / 2 : ℝ)..t, deriv g s = g t - g (1 / 2) := hac.integral_deriv_eq_sub
  have hint_d1 : IntervalIntegrable (deriv g) volume (1 / 2) t := hac.intervalIntegrable_deriv
  have hint_rhs : IntervalIntegrable
      (fun s : ℝ => |deriv g (1 / 2)| + 2 * essSupIco (wD g) / (1 - s)) volume (1 / 2) t := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht.1 ?_
    refine continuousOn_const.add
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id) ?_)
    intro s hs; linarith [hs.2, ht.2]
  have hmono : |∫ s in (1 / 2 : ℝ)..t, deriv g s| ≤
      ∫ s in (1 / 2 : ℝ)..t, (|deriv g (1 / 2)| + 2 * essSupIco (wD g) / (1 - s)) := by
    calc |∫ s in (1 / 2 : ℝ)..t, deriv g s|
        ≤ ∫ s in (1 / 2 : ℝ)..t, |deriv g s| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ s in (1 / 2 : ℝ)..t, (|deriv g (1 / 2)| + 2 * essSupIco (wD g) / (1 - s)) :=
          intervalIntegral.integral_mono_on ht.1 hint_d1.abs hint_rhs fun s hs =>
            w2Phi_deriv_bound_right hg ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hderiv_log : ∀ s ∈ Set.uIcc (1 / 2 : ℝ) t,
      HasDerivAt (fun u : ℝ => -Real.log (1 - u)) ((1 - s)⁻¹) s := by
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    have h1s : 1 - s ≠ 0 := by linarith [hs.2, ht.2]
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := (hasDerivAt_id s).const_sub (1 : ℝ)
    convert (h1.log h1s).neg using 1
    field_simp [h1s]
  have hint_inv : ∫ s in (1 / 2 : ℝ)..t, (1 - s)⁻¹ = -Real.log (1 - t) + Real.log (1 / 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_log
      (ContinuousOn.intervalIntegrable_of_Icc ht.1 (ContinuousOn.inv₀
        (continuousOn_const.sub continuousOn_id) fun s hs => by linarith [hs.2, ht.2]))]
    norm_num
  have hint_eval : ∫ s in (1 / 2 : ℝ)..t, (|deriv g (1 / 2)| + 2 * essSupIco (wD g) / (1 - s)) =
      (t - 1 / 2) * |deriv g (1 / 2)| +
        2 * essSupIco (wD g) * (-Real.log (1 - t) + Real.log (1 / 2)) := by
    have hinv_int : IntervalIntegrable (fun s : ℝ => (1 - s)⁻¹) volume (1 / 2) t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.1 (ContinuousOn.inv₀
        (continuousOn_const.sub continuousOn_id) fun s hs => by linarith [hs.2, ht.2])
    have heq : (fun s : ℝ => |deriv g (1 / 2)| + 2 * essSupIco (wD g) / (1 - s)) =
        fun s : ℝ => |deriv g (1 / 2)| + (2 * essSupIco (wD g)) * (1 - s)⁻¹ := by
      ext s; ring
    rw [heq, intervalIntegral.integral_add intervalIntegrable_const (hinv_int.const_mul _),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, hint_inv]
  have hlog12 : Real.log (1 / 2 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  have hlog1t : Real.log (1 - t) ≤ 0 := Real.log_nonpos (by linarith [ht.2]) (by linarith [ht.1])
  have hM := essSupIco_nonneg (wD g)
  have htri : |g t| ≤ |g (1 / 2)| + |g t - g (1 / 2)| := by
    have := abs_add_le (g (1 / 2)) (g t - g (1 / 2))
    simpa [add_sub_cancel] using this
  rw [hftc, hint_eval] at hmono
  rw [abs_of_nonpos hlog1t]
  nlinarith [ht.1, ht.2, abs_nonneg (deriv g (1 / 2))]

/-- Logarithmic growth bound for `g ∈ W^2(\varphi)[0, 1)`. -/
theorem w2Phi_abs_bound_log {g : ℝ → ℝ} (hg : InW2Phi g) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t ∈ Set.Ico (0 : ℝ) 1, |g t| ≤ A + B * |Real.log (1 - t)| := by
  have hcont : ContinuousOn g (Set.Icc (0 : ℝ) (1 / 2)) :=
    ((inW2Phi_iff g).mp hg).1.mono (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let A : ℝ := max (max M0 0) (|g (1 / 2)| + |deriv g (1 / 2)|)
  let B : ℝ := 2 * essSupIco (wD g)
  have hA_nn : 0 ≤ A := le_trans (le_max_right _ _) (le_max_left _ _)
  have hB_nn : 0 ≤ B := by dsimp only [B]; linarith [essSupIco_nonneg (wD g)]
  refine ⟨A, B, hA_nn, hB_nn, fun t ht => ?_⟩
  by_cases hhalf : t ≤ 1 / 2
  · have hgt : |g t| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 t ⟨ht.1, hhalf⟩
    have hM0_le : M0 ≤ A := le_trans (le_max_left _ _) (le_max_left _ _)
    nlinarith [abs_nonneg (Real.log (1 - t))]
  · push Not at hhalf
    have h := w2Phi_val_bound_right hg ⟨hhalf.le, ht.2⟩
    have h1 : |g (1 / 2)| + |deriv g (1 / 2)| ≤ A := le_max_right _ _
    linarith

/-- Every `g ∈ W^2(\varphi)[0, 1)` is `IntervalIntegrable` on `[0, 1]`. -/
theorem w2Phi_intervalIntegrable {g : ℝ → ℝ} (hg : InW2Phi g) :
    IntervalIntegrable g volume 0 1 := by
  obtain ⟨A, B, hA, hB, hbd⟩ := w2Phi_abs_bound_log hg
  have hlog : IntervalIntegrable (fun t : ℝ => Real.log (1 - t)) volume 0 1 := by
    have h := intervalIntegral.intervalIntegrable_log' (a := (1 : ℝ)) (b := (0 : ℝ))
    simpa [sub_zero, sub_self] using h.comp_sub_left 1
  have hdom : IntervalIntegrable (fun t : ℝ => A + B * |Real.log (1 - t)|) volume 0 1 :=
    intervalIntegrable_const.add (hlog.abs.const_mul B)
  have hmeas : AEStronglyMeasurable g (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    rw [Set.uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (((inW2Phi_iff g).mp hg).1.mono Set.Ioo_subset_Ico_self).aestronglyMeasurable
      measurableSet_Ioo
  refine hdom.mono_fun hmeas ?_
  rw [Set.uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  change ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ‖g t‖ ≤ ‖A + B * |Real.log (1 - t)|‖
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards with t ht
  rw [Real.norm_eq_abs,
    Real.norm_of_nonneg (by nlinarith [abs_nonneg (Real.log (1 - t))])]
  exact hbd t (Set.Ioo_subset_Ico_self ht)

/-- Pointwise convergence `M_s(g, x) → g(x)` for every `g ∈ W^2(\varphi)[0, 1)` and `x ∈ [0, 1)`. -/
theorem tendsto_mkzGSOp_of_inW2Phi {g : ℝ → ℝ} (hg : InW2Phi g) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun s : ℕ => mkzGSOp s g x) atTop (𝓝 (g x)) := by
  obtain ⟨A, B, _, hB, hbd⟩ := w2Phi_abs_bound_log hg
  refine tendsto_mkzGSOp_of_continuousOn_inv_bound ((inW2Phi_iff g).mp hg).1
    (w2Phi_intervalIntegrable hg) (C := A) (B := B) (fun t ht => ?_) hx
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hlog : |Real.log (1 - t)| ≤ 1 / (1 - t) := by
    rw [abs_of_nonpos (Real.log_nonpos h1t.le (by linarith [ht.1])), ← Real.log_inv]
    have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
    rw [one_div]; linarith
  have := hbd t ht
  have : B * |Real.log (1 - t)| ≤ B / (1 - t) := by
    rw [div_eq_mul_inv]
    have h1 : |Real.log (1 - t)| ≤ (1 - t)⁻¹ := by simpa [one_div] using hlog
    exact mul_le_mul_of_nonneg_left h1 hB
  linarith

/-! ### 2. Integration by Parts for `u_{n,m}(\widetilde{D} g)` -/

private theorem tendsto_pow_mul_abs_log_nhdsGT_zero {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun ε : ℝ => ε ^ m * |Real.log ε|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun ε : ℝ => 2 * Real.sqrt ε) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hε.1.le _) (abs_nonneg _))]
    have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε.1
    have hlog : |Real.log ε| ≤ 2 / Real.sqrt ε := by
      rw [abs_of_nonpos (Real.log_nonpos hε.1.le hε.2.le)]
      have hsq : ε = (Real.sqrt ε) ^ 2 := (Real.sq_sqrt hε.1.le).symm
      have h1 : -Real.log ε = 2 * Real.log (Real.sqrt ε)⁻¹ := by
        conv_lhs => rw [hsq]
        rw [Real.log_pow, Real.log_inv]; push_cast; ring
      have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)
      rw [h1, div_eq_mul_inv]; linarith
    have hpow : ε ^ m ≤ ε := by
      calc ε ^ m ≤ ε ^ 1 := pow_le_pow_of_le_one hε.1.le hε.2.le hm
        _ = ε := pow_one ε
    calc ε ^ m * |Real.log ε| ≤ ε * (2 / Real.sqrt ε) :=
          mul_le_mul hpow hlog (abs_nonneg _) hε.1.le
      _ = 2 * Real.sqrt ε := by
          field_simp [hsqrt_pos.ne']
          rw [Real.sq_sqrt hε.1.le]
  · have hcont : ContinuousAt (fun ε : ℝ => 2 * Real.sqrt ε) 0 :=
      continuousAt_const.mul Real.continuous_sqrt.continuousAt
    simpa [Real.sqrt_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds

private theorem tendsto_integral_shrink {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 1) :
    Tendsto (fun ε : ℝ => ∫ t in ε..(1 - ε), F t) (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..1, F t)) := by
  have hIoo : IntegrableOn F (Set.Ioo (0 : ℝ) 1) volume := by
    have hIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hF
    exact hIoc.congr_set_ae Ioo_ae_eq_Ioc
  have hcont : ContinuousOn (fun x : ℝ => ∫ t in (0 : ℝ)..x, F t) (Set.Icc (0 : ℝ) 1) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hIoo
      ⟨le_rfl, zero_le_one⟩
  have h1 : Tendsto (fun ε : ℝ => ∫ t in (0 : ℝ)..(1 - ε), F t) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in (0 : ℝ)..1, F t)) := by
    have ht1 : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] (0 : ℝ)) (𝓝[Set.Icc 0 1] (1 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hsub : Tendsto (fun ε : ℝ => (1 : ℝ) - ε) (𝓝 (0 : ℝ)) (𝓝 ((1 : ℝ) - 0)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_zero] at hsub
        exact hsub.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
        exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
    exact Tendsto.comp (hcont 1 ⟨zero_le_one, le_rfl⟩) ht1
  have h2 : Tendsto (fun ε : ℝ => ∫ t in (0 : ℝ)..ε, F t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝[Set.Icc 0 1] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
      exact ⟨hε.1.le, hε.2.le⟩
    have h2' := Tendsto.comp (hcont 0 ⟨le_rfl, zero_le_one⟩) ht0
    simpa [Function.comp_def, intervalIntegral.integral_same] using h2'
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
  have hi1 : IntervalIntegrable F volume 0 ε :=
    hF.mono_set (Set.uIcc_subset_uIcc_left
      (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hε.1.le, by linarith [hε.2]⟩))
  have hi2 : IntervalIntegrable F volume ε (1 - ε) :=
    hF.mono_set (by
      rw [Set.uIcc_of_le (by linarith [hε.2]), Set.uIcc_of_le zero_le_one]
      exact fun t ht => ⟨by linarith [hε.1, ht.1], by linarith [hε.1, ht.2]⟩)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  linarith

private theorem hasDerivAt_pow_mul_one_sub_pow (m r : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => u ^ m * (1 - u) ^ r)
      ((m : ℝ) * t ^ (m - 1) * (1 - t) ^ r - (r : ℝ) * t ^ m * (1 - t) ^ (r - 1)) t := by
  have h1 := hasDerivAt_pow m t
  have h2 : HasDerivAt (fun u : ℝ => (1 - u) ^ r) (-(r : ℝ) * (1 - t) ^ (r - 1)) t := by
    have hb : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    convert hb.pow r using 1
    ring
  convert h1.mul h2 using 1; ring

private theorem hasDerivAt_deriv_pow_mul_one_sub_pow (m r : ℕ) (t : ℝ) :
    HasDerivAt (deriv (fun u : ℝ => u ^ m * (1 - u) ^ r))
      ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ (m - 2) * (1 - t) ^ r -
        2 * (m : ℝ) * (r : ℝ) * t ^ (m - 1) * (1 - t) ^ (r - 1) +
        (r : ℝ) * ((r - 1 : ℕ) : ℝ) * t ^ m * (1 - t) ^ (r - 2)) t := by
  have hfun : deriv (fun u : ℝ => u ^ m * (1 - u) ^ r) = fun u : ℝ =>
      (m : ℝ) * (u ^ (m - 1) * (1 - u) ^ r) - (r : ℝ) * (u ^ m * (1 - u) ^ (r - 1)) := by
    ext u; rw [(hasDerivAt_pow_mul_one_sub_pow m r u).deriv]; ring
  rw [hfun]
  have ha := (hasDerivAt_pow_mul_one_sub_pow (m - 1) r t).const_mul (m : ℝ)
  have hb := (hasDerivAt_pow_mul_one_sub_pow m (r - 1) t).const_mul (r : ℝ)
  convert ha.sub hb using 1
  simp only [Nat.sub_sub]; ring

private theorem binom_coeff_ibp (n k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * ((n + (k + 1)).choose (k + 1) : ℝ) =
      ((n : ℝ) + (k + 1 : ℕ)) * ((n + k).choose k : ℝ) := by
  have h := Nat.add_one_mul_choose_eq (n + k) k
  have h1 : n + k + 1 = n + (k + 1) := by omega
  rw [h1] at h
  have hR : ((n + (k + 1) : ℕ) : ℝ) * ((n + k).choose k : ℝ) =
      ((n + (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hR ⊢; linarith

/-- Key integration-by-parts identity for Durrmeyer coefficients of `\widetilde{D} g`
(`g ∈ W^2(\varphi)[0, 1)`, `n ≥ 1`, `m ≥ 1`). -/
theorem mkzDurrmeyerCoeff_wD_eq {g : ℝ → ℝ} (hg : InW2Phi g) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    mkzDurrmeyerCoeff n m (wD g) =
      (m : ℝ) * ((n : ℝ) + m + 1) * mkzDurrmeyerCoeff n (m + 1) g -
      2 * (m : ℝ) * ((n : ℝ) + m) * mkzDurrmeyerCoeff n m g +
      (m : ℝ) * ((n : ℝ) + m - 1) * mkzDurrmeyerCoeff n (m - 1) g := by
  have hg' := (inW2Phi_iff g).mp hg
  have hg_int : IntervalIntegrable g volume 0 1 := w2Phi_intervalIntegrable hg
  have hwD_int : IntervalIntegrable (wD g) volume 0 1 :=
    intervalIntegrable_of_memLp_top_Ico hg'.2.2.2
  let h : ℝ → ℝ := fun t => t ^ m * (1 - t) ^ (n + 1)
  have hh_deriv : ∀ t, deriv h t =
      (m : ℝ) * t ^ (m - 1) * (1 - t) ^ (n + 1) - ((n : ℝ) + 1) * t ^ m * (1 - t) ^ n := by
    intro t
    simpa [h, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      (hasDerivAt_pow_mul_one_sub_pow m (n + 1) t).deriv
  have hh_deriv2 : ∀ t, deriv (deriv h) t =
      (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ (m - 2) * (1 - t) ^ (n + 1) -
      2 * (m : ℝ) * ((n : ℝ) + 1) * t ^ (m - 1) * (1 - t) ^ n +
      ((n : ℝ) + 1) * (n : ℝ) * t ^ m * (1 - t) ^ (n - 1) := by
    intro t
    have hsub : n + 1 - 2 = n - 1 := by omega
    simpa [h, hsub, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      (hasDerivAt_deriv_pow_mul_one_sub_pow m (n + 1) t).deriv
  have hh_c1 : ContDiff ℝ 1 h :=
    (contDiff_id.pow m).mul ((contDiff_const.sub contDiff_id).pow (n + 1))
  have hdh_c1 : ContDiff ℝ 1 (deriv h) := by
    have heq : deriv h = fun t =>
        (m : ℝ) * t ^ (m - 1) * (1 - t) ^ (n + 1) - ((n : ℝ) + 1) * t ^ m * (1 - t) ^ n :=
      funext hh_deriv
    rw [heq]
    exact ((contDiff_const.mul (contDiff_id.pow _)).mul
        ((contDiff_const.sub contDiff_id).pow _)).sub
      ((contDiff_const.mul (contDiff_id.pow _)).mul
        ((contDiff_const.sub contDiff_id).pow _))
  have hibp_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4),
      ∫ t in ε..(1 - ε), h t * deriv (deriv g) t =
        (h (1 - ε) * deriv g (1 - ε) - h ε * deriv g ε) -
        (deriv h (1 - ε) * g (1 - ε) - deriv h ε * g ε) +
        ∫ t in ε..(1 - ε), deriv (deriv h) t * g t := by
    intro ε hε
    have hle : ε ≤ 1 - ε := by linarith [hε.2]
    have hsub : Set.Icc ε (1 - ε) ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht =>
      ⟨lt_of_lt_of_le hε.1 ht.1, by linarith [hε.1, ht.2]⟩
    have hg_ac := locallyAbsolutelyContinuousOn_iff.mp hg'.2.1 hle hsub
    have hdg_ac := locallyAbsolutelyContinuousOn_iff.mp hg'.2.2.1 hle hsub
    have hh_ac := hh_c1.contDiffOn.absolutelyContinuousOnInterval (a := ε) (b := 1 - ε)
    have hdh_ac := hdh_c1.contDiffOn.absolutelyContinuousOnInterval (a := ε) (b := 1 - ε)
    have h1 := hh_ac.integral_mul_deriv_eq_deriv_mul hdg_ac
    have h2 := hdh_ac.integral_mul_deriv_eq_deriv_mul hg_ac
    linarith
  have hLHS_eq : (fun t : ℝ => h t * deriv (deriv g) t) =
      (fun t : ℝ => t ^ (m - 1) * (1 - t) ^ (n - 1) * wD g t) := by
    ext t
    rw [wD_apply, phiWeight_apply]
    have hm_eq : m = (m - 1) + 1 := by omega
    have hn_eq : n + 1 = (n - 1) + 2 := by omega
    dsimp only [h]
    conv_lhs => rw [hm_eq, hn_eq, pow_succ, pow_add]
    ring
  have hLHS_int : IntervalIntegrable (fun t => h t * deriv (deriv g) t) volume 0 1 := by
    rw [hLHS_eq]
    have hcont : ContinuousOn (fun t : ℝ => t ^ (m - 1) * (1 - t) ^ (n - 1)) (Set.uIcc 0 1) :=
      ((continuous_pow (m - 1)).mul ((continuous_const.sub continuous_id).pow (n - 1))).continuousOn
    exact hwD_int.continuousOn_mul hcont
  have hd2h_cont : Continuous (deriv (deriv h)) := by
    have heq : deriv (deriv h) = fun t =>
        (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ (m - 2) * (1 - t) ^ (n + 1) -
        2 * (m : ℝ) * ((n : ℝ) + 1) * t ^ (m - 1) * (1 - t) ^ n +
        ((n : ℝ) + 1) * (n : ℝ) * t ^ m * (1 - t) ^ (n - 1) := funext hh_deriv2
    rw [heq]; fun_prop
  have hRHS_int : IntervalIntegrable (fun t => deriv (deriv h) t * g t) volume 0 1 :=
    hg_int.continuousOn_mul hd2h_cont.continuousOn
  have hb1 : Tendsto (fun ε : ℝ => h (1 - ε) * deriv g (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun ε : ℝ => ε ^ (n + 1) * |deriv g (1 / 2)| + 2 * essSupIco (wD g) * ε ^ n) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
      have h1e : 1 - ε ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
      have hdg := w2Phi_deriv_bound_right hg h1e
      have hsub1 : 1 - (1 - ε) = ε := by ring
      rw [hsub1] at hdg
      rw [Real.norm_eq_abs, abs_mul]
      dsimp only [h]
      rw [hsub1, abs_mul, abs_of_nonneg (pow_nonneg (by linarith [hε.2]) _),
        abs_of_nonneg (pow_nonneg hε.1.le _)]
      have hpow1 : (1 - ε) ^ m ≤ 1 := pow_le_one₀ (by linarith [hε.2]) (by linarith [hε.1])
      have hε0 : 0 ≤ ε := hε.1.le
      calc (1 - ε) ^ m * ε ^ (n + 1) * |deriv g (1 - ε)|
          ≤ 1 * ε ^ (n + 1) * (|deriv g (1 / 2)| + 2 * essSupIco (wD g) / ε) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hpow1 (pow_nonneg hε0 _)) hdg
              (abs_nonneg _) (by positivity)
        _ = ε ^ (n + 1) * |deriv g (1 / 2)| + 2 * essSupIco (wD g) * ε ^ n := by
            rw [pow_succ]; field_simp [hε.1.ne']
    · have hcont : ContinuousAt
          (fun ε : ℝ => ε ^ (n + 1) * |deriv g (1 / 2)| + 2 * essSupIco (wD g) * ε ^ n) 0 := by
        fun_prop
      simpa [zero_pow (by omega : n + 1 ≠ 0), zero_pow (by omega : n ≠ 0)] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hb2 : Tendsto (fun ε : ℝ => h ε * deriv g ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun ε : ℝ => ε ^ m * |deriv g (1 / 2)| +
        4 * essSupIco (wD g) * (ε ^ m * |Real.log ε|)) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
      have hdg := w2Phi_deriv_bound_left hg ⟨hε.1, by linarith [hε.2]⟩
      rw [Real.norm_eq_abs, abs_mul]
      dsimp only [h]
      rw [abs_mul, abs_of_nonneg (pow_nonneg hε.1.le _),
        abs_of_nonneg (pow_nonneg (by linarith [hε.2]) _)]
      have hpow1 : (1 - ε) ^ (n + 1) ≤ 1 := pow_le_one₀ (by linarith [hε.2]) (by linarith [hε.1])
      have hε0 : 0 ≤ ε := hε.1.le
      calc ε ^ m * (1 - ε) ^ (n + 1) * |deriv g ε|
          ≤ ε ^ m * 1 * (|deriv g (1 / 2)| + 4 * essSupIco (wD g) * |Real.log ε|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (pow_nonneg hε0 _)) hdg
              (abs_nonneg _) (by positivity)
        _ = ε ^ m * |deriv g (1 / 2)| + 4 * essSupIco (wD g) * (ε ^ m * |Real.log ε|) := by ring
    · have ht1 : Tendsto (fun ε : ℝ => ε ^ m * |deriv g (1 / 2)|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hcont : ContinuousAt (fun ε : ℝ => ε ^ m * |deriv g (1 / 2)|) 0 := by fun_prop
        simpa [zero_pow (by omega : m ≠ 0)] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 := (tendsto_pow_mul_abs_log_nhdsGT_zero hm).const_mul (4 * essSupIco (wD g))
      simpa using ht1.add ht2
  have hb3 : Tendsto (fun ε : ℝ => deriv h (1 - ε) * g (1 - ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    obtain ⟨A, B, hA, hB, hbd⟩ := w2Phi_abs_bound_log hg
    let K : ℝ := (m : ℝ) + ((n : ℝ) + 1)
    refine squeeze_zero_norm'
      (a := fun ε : ℝ => K * A * ε ^ n + K * B * (ε ^ n * |Real.log ε|)) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
      have h1e : 1 - ε ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
      have hge := hbd (1 - ε) h1e
      have hsub1 : 1 - (1 - ε) = ε := by ring
      rw [hsub1] at hge
      have hdh_le : |deriv h (1 - ε)| ≤ K * ε ^ n := by
        rw [hh_deriv, hsub1]
        have h1 : |(m : ℝ) * (1 - ε) ^ (m - 1) * ε ^ (n + 1)| ≤ (m : ℝ) * ε ^ n := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_nonneg (pow_nonneg (by linarith [hε.2]) _),
            abs_of_nonneg (pow_nonneg hε.1.le _)]
          have hp1 : (1 - ε) ^ (m - 1) ≤ 1 := pow_le_one₀ (by linarith [hε.2]) (by linarith [hε.1])
          have hp2 : ε ^ (n + 1) ≤ ε ^ n := by
            rw [pow_succ]; nlinarith [pow_nonneg hε.1.le n, hε.2]
          calc (m : ℝ) * (1 - ε) ^ (m - 1) * ε ^ (n + 1)
              ≤ (m : ℝ) * 1 * ε ^ n :=
                mul_le_mul (mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg _)) hp2
                  (pow_nonneg hε.1.le _) (by positivity)
            _ = (m : ℝ) * ε ^ n := by ring
        have h2 : |((n : ℝ) + 1) * (1 - ε) ^ m * ε ^ n| ≤ ((n : ℝ) + 1) * ε ^ n := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity),
            abs_of_nonneg (pow_nonneg (by linarith [hε.2]) _),
            abs_of_nonneg (pow_nonneg hε.1.le _)]
          have hp1 : (1 - ε) ^ m ≤ 1 := pow_le_one₀ (by linarith [hε.2]) (by linarith [hε.1])
          calc ((n : ℝ) + 1) * (1 - ε) ^ m * ε ^ n
              ≤ ((n : ℝ) + 1) * 1 * ε ^ n :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 (by positivity))
                  (pow_nonneg hε.1.le _)
            _ = ((n : ℝ) + 1) * ε ^ n := by ring
        calc |(m : ℝ) * (1 - ε) ^ (m - 1) * ε ^ (n + 1) - ((n : ℝ) + 1) * (1 - ε) ^ m * ε ^ n|
            ≤ |(m : ℝ) * (1 - ε) ^ (m - 1) * ε ^ (n + 1)| +
              |((n : ℝ) + 1) * (1 - ε) ^ m * ε ^ n| := abs_sub _ _
          _ ≤ (m : ℝ) * ε ^ n + ((n : ℝ) + 1) * ε ^ n := add_le_add h1 h2
          _ = K * ε ^ n := by dsimp only [K]; ring
      rw [Real.norm_eq_abs, abs_mul]
      have hε0 : 0 ≤ ε := hε.1.le
      calc |deriv h (1 - ε)| * |g (1 - ε)|
          ≤ (K * ε ^ n) * (A + B * |Real.log ε|) :=
            mul_le_mul hdh_le hge (abs_nonneg _) (by dsimp only [K]; positivity)
        _ = K * A * ε ^ n + K * B * (ε ^ n * |Real.log ε|) := by ring
    · have ht1 : Tendsto (fun ε : ℝ => K * A * ε ^ n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hcont : ContinuousAt (fun ε : ℝ => K * A * ε ^ n) 0 := by fun_prop
        simpa [zero_pow (by omega : n ≠ 0)] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 := (tendsto_pow_mul_abs_log_nhdsGT_zero hn).const_mul (K * B)
      simpa using ht1.add ht2
  have hb4 : Tendsto (fun ε : ℝ => deriv h ε * g ε) (𝓝[>] (0 : ℝ))
      (𝓝 ((if m = 1 then (1 : ℝ) else 0) * g 0)) := by
    have hdh0 : Tendsto (fun ε : ℝ => deriv h ε) (𝓝[>] (0 : ℝ))
        (𝓝 (if m = 1 then (1 : ℝ) else 0)) := by
      have hcont : Continuous (deriv h) := hdh_c1.continuous
      have hval : deriv h 0 = if m = 1 then (1 : ℝ) else 0 := by
        rw [hh_deriv]
        rcases eq_or_lt_of_le hm with rfl | hm2
        · simp
        · have hm1 : m - 1 ≠ 0 := by omega
          have hm0 : m ≠ 0 := by omega
          have hne1 : m ≠ 1 := by omega
          simp [hne1, zero_pow hm1, zero_pow hm0]
      rw [← hval]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hg0 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) := by
      have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Ico (0 : ℝ) 1] 0 := by
        rw [nhdsWithin_le_iff]
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
        exact ⟨ht.1.le, ht.2⟩
      exact (hg'.1 0 ⟨le_rfl, zero_lt_one⟩).mono_left hnhds
    exact hdh0.mul hg0
  have hibp : ∫ t in (0 : ℝ)..1, h t * deriv (deriv g) t =
      (if m = 1 then (1 : ℝ) else 0) * g 0 + ∫ t in (0 : ℝ)..1, deriv (deriv h) t * g t := by
    have ht_lhs := tendsto_integral_shrink hLHS_int
    have ht_rhs_raw := ((hb1.sub hb2).sub (hb3.sub hb4)).add (tendsto_integral_shrink hRHS_int)
    have ht_rhs : Tendsto (fun ε : ℝ =>
        (h (1 - ε) * deriv g (1 - ε) - h ε * deriv g ε) -
        (deriv h (1 - ε) * g (1 - ε) - deriv h ε * g ε) +
        ∫ t in ε..(1 - ε), deriv (deriv h) t * g t) (𝓝[>] (0 : ℝ))
        (𝓝 ((if m = 1 then (1 : ℝ) else 0) * g 0 +
          ∫ t in (0 : ℝ)..1, deriv (deriv h) t * g t)) := by
      simpa using ht_rhs_raw
    have ht_eq : Tendsto (fun ε : ℝ => ∫ t in ε..(1 - ε), h t * deriv (deriv g) t)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((if m = 1 then (1 : ℝ) else 0) * g 0 +
          ∫ t in (0 : ℝ)..1, deriv (deriv h) t * g t)) := by
      refine ht_rhs.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
      exact (hibp_eps ε hε).symm
    exact tendsto_nhds_unique ht_lhs ht_eq
  rcases m with _ | k
  · omega
  cases k with
  | zero =>
    simp only [Nat.reduceAdd, one_mul, tsub_self, mkzDurrmeyerCoeff_zero,
      mkzDurrmeyerCoeff_succ, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero]
    have hcoeff_lhs : ∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 1) * wD g t =
        ∫ t in (0 : ℝ)..1, h t * deriv (deriv g) t := by
      rw [hLHS_eq]; congr 1; ext t; simp
    rw [hcoeff_lhs, hibp]
    have hmul : (n : ℝ) * ((if 1 = 1 then (1 : ℝ) else 0) * g 0 +
        ∫ t in (0 : ℝ)..1, deriv (deriv h) t * g t) =
        (n : ℝ) * g 0 + (n : ℝ) * ∫ t in (0 : ℝ)..1, deriv (deriv h) t * g t := by simp; ring
    rw [hmul]
    have hchoose1 : ((n + 1).choose 1 : ℝ) = (n : ℝ) + 1 := by
      rw [Nat.choose_one_right]; push_cast; rfl
    have hfun : (fun t : ℝ => deriv (deriv h) t * g t) =
        fun t : ℝ => (((n : ℝ) + 1 + 1) *
          (((n + 1).choose 1 : ℝ) * t ^ 1 * (1 - t) ^ (n - 1) * g t) -
          2 * ((n : ℝ) + 1) * ((1 - t) ^ (n - 1) * g t)) := by
      ext t
      rw [hh_deriv2, hchoose1]
      have hn1 : (1 - t) ^ n = (1 - t) ^ (n - 1) * (1 - t) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [hn1]; simp only [tsub_self, Nat.cast_zero, mul_zero, zero_mul, zero_sub,
        pow_zero, pow_one]; ring
    have hi1 : IntervalIntegrable (fun t : ℝ =>
        ((n : ℝ) + 1 + 1) * (((n + 1).choose 1 : ℝ) * t ^ 1 * (1 - t) ^ (n - 1) * g t))
        volume 0 1 :=
      (intervalIntegrable_weight_mul (n := n) (k := 1) hg_int).const_mul _
    have hi2 : IntervalIntegrable (fun t : ℝ =>
        2 * ((n : ℝ) + 1) * ((1 - t) ^ (n - 1) * g t)) volume 0 1 := by
      have h0 := intervalIntegrable_weight_mul (n := n) (k := 0) hg_int
      simpa using h0.const_mul (2 * ((n : ℝ) + 1))
    rw [hfun, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  | succ k =>
    have hne1 : k + 1 + 1 ≠ 1 := by omega
    simp only [hne1, ↓reduceIte, zero_mul, zero_add] at hibp
    have hsub1 : k + 1 + 1 - 1 = k + 1 := by omega
    rw [mkzDurrmeyerCoeff_succ, mkzDurrmeyerCoeff_succ, mkzDurrmeyerCoeff_succ, hsub1,
      mkzDurrmeyerCoeff_succ]
    have hcoeff_lhs : ∫ t in (0 : ℝ)..1,
        ((n + (k + 1)).choose (k + 1) : ℝ) * t ^ (k + 1) * (1 - t) ^ (n - 1) * wD g t =
        ((n + (k + 1)).choose (k + 1) : ℝ) * ∫ t in (0 : ℝ)..1, h t * deriv (deriv g) t := by
      rw [hLHS_eq, ← intervalIntegral.integral_const_mul]
      congr 1; ext t; simp only [Nat.add_sub_cancel]; ring
    rw [hcoeff_lhs, hibp]
    have hb_dn := binom_coeff_ibp n k
    have hb_up := binom_coeff_ibp n (k + 1)
    have hfun : (fun t : ℝ => ((n + (k + 1)).choose (k + 1) : ℝ) * (deriv (deriv h) t * g t)) =
        fun t : ℝ =>
          (((k + 2 : ℕ) : ℝ) * ((n : ℝ) + (k + 2 : ℕ) + 1) *
            (((n + (k + 2)).choose (k + 2) : ℝ) * t ^ (k + 2) * (1 - t) ^ (n - 1) * g t) -
          2 * ((k + 2 : ℕ) : ℝ) * ((n : ℝ) + (k + 2 : ℕ)) *
            (((n + (k + 1)).choose (k + 1) : ℝ) * t ^ (k + 1) * (1 - t) ^ (n - 1) * g t)) +
          ((k + 2 : ℕ) : ℝ) * ((n : ℝ) + (k + 2 : ℕ) - 1) *
            (((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * g t) := by
      ext t
      rw [hh_deriv2]
      have hn1 : (1 - t) ^ n = (1 - t) ^ (n - 1) * (1 - t) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      have hn2 : (1 - t) ^ (n + 1) = (1 - t) ^ (n - 1) * (1 - t) ^ 2 := by
        conv_lhs => rw [show n + 1 = (n - 1) + 2 by omega, pow_add]
      have htk1 : t ^ (k + 1) = t ^ k * t := by rw [pow_succ]
      have htk2 : t ^ (k + 2) = t ^ k * t ^ 2 := by rw [pow_add]
      have hs1 : k + 1 + 1 - 2 = k := by omega
      have hs2 : k + 1 + 1 - 1 = k + 1 := by omega
      rw [hs1, hs2, hn2, hn1, htk2, htk1]
      push_cast at hb_dn hb_up ⊢
      linear_combination
        ((k : ℝ) + 2) * t ^ k * (1 - t) ^ (n - 1) * g t * hb_dn -
        ((n : ℝ) + (k : ℝ) + 3) * (t ^ k * t ^ 2) * (1 - t) ^ (n - 1) * g t * hb_up
    have hi1 : IntervalIntegrable (fun t : ℝ =>
        ((k + 2 : ℕ) : ℝ) * ((n : ℝ) + (k + 2 : ℕ) + 1) *
          (((n + (k + 2)).choose (k + 2) : ℝ) * t ^ (k + 2) * (1 - t) ^ (n - 1) * g t))
        volume 0 1 :=
      (intervalIntegrable_weight_mul (n := n) (k := k + 2) hg_int).const_mul _
    have hi2 : IntervalIntegrable (fun t : ℝ =>
        2 * ((k + 2 : ℕ) : ℝ) * ((n : ℝ) + (k + 2 : ℕ)) *
          (((n + (k + 1)).choose (k + 1) : ℝ) * t ^ (k + 1) * (1 - t) ^ (n - 1) * g t))
        volume 0 1 :=
      (intervalIntegrable_weight_mul (n := n) (k := k + 1) hg_int).const_mul _
    have hi3 : IntervalIntegrable (fun t : ℝ =>
        ((k + 2 : ℕ) : ℝ) * ((n : ℝ) + (k + 2 : ℕ) - 1) *
          (((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * g t))
        volume 0 1 :=
      (intervalIntegrable_weight_mul (n := n) (k := k) hg_int).const_mul _
    rw [← intervalIntegral.integral_const_mul, hfun,
      intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    push_cast; ring

end

end Papers.arxiv_2506_14392
