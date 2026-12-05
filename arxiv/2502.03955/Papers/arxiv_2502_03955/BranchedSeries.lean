module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rod Halburd, Risto Korhonen, Yan Liu,
   Techheang Meng, "On the extension of analytic solutions of first-order difference equations",
   arXiv:2502.03955, https://arxiv.org/abs/2502.03955, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130336. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03955.StripBanach
public import Papers.arxiv_2502_03955.NonAutonomous

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Branched Power Series Solution, Radius `rHat`, Singularity, and `w ^ N` Uniqueness

Formalization of Section 7 (`HalburdKLM.tex:559-687`, `898-908`) of `arXiv:2502.03955v1`, proved
under standard Lean axioms:

- **Mahler conjugation & repaired horizontal strip characterization** (`mahler_conjugation`,
  `norm_exp_neg_two_cpow_lt_one_iff`, `mahler_strip_im_iff`).
- **Formal `q`-difference power series `(7.2)` and Catalan majorant `(7.3)`** (`gCoeff`,
  `tildeG`, `gSeries`, positivity/negativity, majorization, and functional equation near `0`).
- **Finite positive convergence radius `rHat`** (`rHat`, `0 < rHat ≤ lam / 4 < lam`,
  `hasSum_gSeries_ball_rHat`, `analyticOnNhd_gSeries_ball_rHat`, maximality).
- **Singularity at `rHat`, Claim 1, local injectivity, and real monotonicity**
  (`gSeries_lam_mul_rHat`, `claim1_analytic_continuation_ne_rHat`,
  `claim1_branch_point_at_rHat`, `injOn_gSeries_ball_zero`, `strictAntiOn_re_gSeries_Ico`,
  `tendsto_re_gSeries_rHat_left`).
- **Repaired `rHat` pre-image formula & `w ^ N` uniqueness** (`cpow_eq_rHat_iff`,
  `auto_lambdasmall_riccati_eq_gSeries`, `gSeries_pow_unique`).
-/

public section

namespace Papers.arxiv_2502_03955

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal Polynomial

section MahlerConjugation

/-- Mahler conjugation (`HalburdKLM.tex:585-600`): if `u z = exp (-2 ^ z)` and `Y` satisfies
`Y (u z ^ 2) = Y (u z) ^ 2 + (lam / 2 - lam ^ 2 / 4)`, then `y z := Y (u z) - lam / 2` satisfies
`y (z + 1) = lam * y z + y z ^ 2`. -/
theorem mahler_conjugation (lam : ℝ) (Y : ℂ → ℂ) (z : ℂ)
    (hY : Y (Complex.exp (-(2 : ℂ) ^ z) ^ 2) =
      Y (Complex.exp (-(2 : ℂ) ^ z)) ^ 2 + ((lam : ℂ) / 2 - (lam : ℂ) ^ 2 / 4)) :
    let u : ℂ → ℂ := fun w ↦ Complex.exp (-(2 : ℂ) ^ w)
    let y : ℂ → ℂ := fun w ↦ Y (u w) - (lam : ℂ) / 2
    y (z + 1) = (lam : ℂ) * y z + y z ^ 2 := by
  intro u y
  have hu : u (z + 1) = u z ^ 2 := by
    dsimp only [u]
    rw [show (2 : ℂ) ^ (z + 1) = (2 : ℂ) ^ z + (2 : ℂ) ^ z by
      rw [Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]; ring,
      neg_add, Complex.exp_add, sq]
  dsimp only [y]; rw [hu, hY]; ring

/-- Unit-disk membership for Mahler's variable `u = exp (-2 ^ z)` (`HalburdKLM.tex:614-620`):
`‖exp (-2 ^ z)‖ < 1 ↔ 0 < Real.cos (z.im * Real.log 2)`. -/
theorem norm_exp_neg_two_cpow_lt_one_iff (z : ℂ) :
    ‖Complex.exp (-(2 : ℂ) ^ z)‖ < 1 ↔ 0 < Real.cos (z.im * Real.log 2) := by
  have hcpow : (2 : ℂ) ^ z = Complex.exp ((Real.log 2 : ℂ) * z) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0),
      show Complex.log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) by
        rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]]
  have hre : ((2 : ℂ) ^ z).re = Real.exp (Real.log 2 * z.re) * Real.cos (z.im * Real.log 2) := by
    rw [hcpow, Complex.exp_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero, mul_comm (Real.log 2) z.im]
  rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.neg_re, neg_lt_zero, hre]
  exact mul_pos_iff_of_pos_left (Real.exp_pos _)

/-- Repaired Mahler horizontal strip domain (`HalburdKLM.tex:619`): `‖exp (-2 ^ z)‖ < 1` if and
only if `z.im` lies in `((4n - 1)π / (2 log 2), (4n + 1)π / (2 log 2))` for some `n : ℤ`. -/
theorem mahler_strip_im_iff (z : ℂ) :
    ‖Complex.exp (-(2 : ℂ) ^ z)‖ < 1 ↔
      ∃ n : ℤ, (4 * (n : ℝ) - 1) * Real.pi / (2 * Real.log 2) < z.im ∧
        z.im < (4 * (n : ℝ) + 1) * Real.pi / (2 * Real.log 2) := by
  rw [norm_exp_neg_two_cpow_lt_one_iff]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcos : ∀ θ : ℝ, 0 < Real.cos θ ↔
      ∃ n : ℤ, (4 * (n : ℝ) - 1) * Real.pi / 2 < θ ∧ θ < (4 * (n : ℝ) + 1) * Real.pi / 2 := by
    intro θ; constructor
    · intro hpos
      let n : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋; have h2pi : 0 < 2 * Real.pi := by positivity
      have hlow : (2 * (n : ℝ) - 1) * Real.pi ≤ θ := by
        linarith [(le_div_iff₀ h2pi).mp (Int.floor_le ((θ + Real.pi) / (2 * Real.pi)))]
      have hhigh : θ < (2 * (n : ℝ) + 1) * Real.pi := by
        linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((θ + Real.pi) / (2 * Real.pi)))]
      let θ' : ℝ := θ - (n : ℤ) * (2 * Real.pi)
      have hpos' : 0 < Real.cos θ' := by simpa [θ', mul_assoc] using hpos
      have hlt_pi2 : -(Real.pi / 2) < θ' := by
        by_contra hle; push Not at hle
        linarith [Real.cos_neg θ', Real.cos_nonpos_of_pi_div_two_le_of_le (x := -θ')
          (by linarith) (by dsimp [θ']; linarith [Real.pi_pos])]
      have hgt_pi2 : θ' < Real.pi / 2 := by
        by_contra hle; push Not at hle
        linarith [Real.cos_nonpos_of_pi_div_two_le_of_le (x := θ') hle
          (by dsimp [θ']; linarith [Real.pi_pos])]
      exact ⟨n, by dsimp [θ'] at hlt_pi2; linarith, by dsimp [θ'] at hgt_pi2; linarith⟩
    · rintro ⟨n, h1, h2⟩
      rw [show Real.cos θ = Real.cos (θ - (n : ℤ) * (2 * Real.pi)) by simp]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [hcos (z.im * Real.log 2)]
  refine exists_congr fun n ↦ ?_
  rw [show (4 * (n : ℝ) - 1) * Real.pi / (2 * Real.log 2) =
      ((4 * (n : ℝ) - 1) * Real.pi / 2) / Real.log 2 by ring,
    show (4 * (n : ℝ) + 1) * Real.pi / (2 * Real.log 2) =
      ((4 * (n : ℝ) + 1) * Real.pi / 2) / Real.log 2 by ring,
    div_lt_iff₀ hl2, lt_div_iff₀ hl2]

end MahlerConjugation

section FormalSeriesAndMajorant

private lemma lam_sub_sq_pos {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) : 0 < lam - lam ^ 2 := by
  rw [sq, ← mul_one_sub]; exact mul_pos h0 (sub_pos.mpr h1)

private lemma lam_pow_lt_lam {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (m : ℕ) :
    lam ^ (m + 2) < lam :=
  (pow_le_pow_of_le_one h0.le h1.le (by omega : 2 ≤ m + 2)).trans_lt
    (by rw [sq]; exact (mul_lt_mul_of_pos_left h1 h0).trans_eq (mul_one lam))

/-- Taylor coefficients `g_n` of the formal `q`-difference solution `(7.2)`
(`HalburdKLM.tex:655`), with `g_0 = 0`, `g_1 = g₁`, and
`g_{n+2} = (λ^{n+2} - λ)⁻¹ ∑_{s=1}^{n+1} g_s g_{n+2-s}`. -/
noncomputable def gCoeff (lam : ℝ) (g₁ : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => g₁
  | n + 2 => (((lam : ℂ) ^ (n + 2) - (lam : ℂ))⁻¹) *
      ∑ s ∈ (Finset.Ico 1 (n + 2)).attach, gCoeff lam g₁ s.1 * gCoeff lam g₁ (n + 2 - s.1)
decreasing_by all_goals have hs := Finset.mem_Ico.mp s.2; omega

@[simp] theorem gCoeff_zero (lam : ℝ) (g₁ : ℂ) : gCoeff lam g₁ 0 = 0 := by rw [gCoeff]
@[simp] theorem gCoeff_one (lam : ℝ) (g₁ : ℂ) : gCoeff lam g₁ 1 = g₁ := by rw [gCoeff]

theorem gCoeff_succ_succ (lam : ℝ) (g₁ : ℂ) (n : ℕ) :
    gCoeff lam g₁ (n + 2) = (((lam : ℂ) ^ (n + 2) - (lam : ℂ))⁻¹) *
      ∑ s ∈ Finset.Ico 1 (n + 2), gCoeff lam g₁ s * gCoeff lam g₁ (n + 2 - s) := by
  rw [gCoeff]; congr 1
  exact Finset.sum_attach (Finset.Ico 1 (n + 2))
    fun s ↦ gCoeff lam g₁ s * gCoeff lam g₁ (n + 2 - s)

/-- Scaling homogeneity of `gCoeff` (`HalburdKLM.tex:645`):
`gCoeff lam g₁ n = (-g₁) ^ n * gCoeff lam (-1) n`. -/
theorem gCoeff_eq_mul_neg_one (lam : ℝ) (g₁ : ℂ) :
    ∀ n : ℕ, gCoeff lam g₁ n = (-g₁) ^ n * gCoeff lam (-1) n := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · rw [gCoeff_succ_succ, gCoeff_succ_succ]
      have hsum : ∑ s ∈ Finset.Ico 1 (m + 2), gCoeff lam g₁ s * gCoeff lam g₁ (m + 2 - s) =
          (-g₁) ^ (m + 2) * ∑ s ∈ Finset.Ico 1 (m + 2),
            gCoeff lam (-1) s * gCoeff lam (-1) (m + 2 - s) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
        obtain ⟨_, hs2⟩ := Finset.mem_Ico.mp hs
        rw [ih s hs2, ih (m + 2 - s) (by omega), mul_mul_mul_comm, ← pow_add,
          show s + (m + 2 - s) = m + 2 by omega]
      rw [hsum]; ring

/-- Every coefficient `gCoeff lam (-1) n` is real (`im = 0`). -/
theorem gCoeff_neg_one_im (lam : ℝ) : ∀ n : ℕ, (gCoeff lam (-1) n).im = 0 := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · rw [gCoeff_succ_succ, Complex.mul_im,
        show (((lam : ℂ) ^ (m + 2) - (lam : ℂ))⁻¹).im = 0 by
          rw [show ((lam : ℂ) ^ (m + 2) - (lam : ℂ))⁻¹ = (((lam ^ (m + 2) - lam)⁻¹ : ℝ) : ℂ)
            by push_cast; rfl, Complex.ofReal_im],
        Complex.im_sum, Finset.sum_eq_zero fun s hs ↦ by
          obtain ⟨_, hs2⟩ := Finset.mem_Ico.mp hs
          rw [Complex.mul_im, ih s hs2, ih (m + 2 - s) (by omega)]; ring]
      ring

/-- For `0 < lam < 1` and `n ≥ 1`, `(gCoeff lam (-1) n).re ≤ -1`. -/
theorem gCoeff_neg_one_re_le_neg_one {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∀ {n : ℕ}, 1 ≤ n → (gCoeff lam (-1) n).re ≤ -1 := fun {n} hn ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · omega
    · simp
    · rw [gCoeff_succ_succ]
      have hden_cast : (((lam : ℂ) ^ (m + 2) - (lam : ℂ))⁻¹) =
          ((-((lam - lam ^ (m + 2))⁻¹) : ℝ) : ℂ) := by
        rw [show (lam : ℂ) ^ (m + 2) - (lam : ℂ) = ((-(lam - lam ^ (m + 2)) : ℝ) : ℂ)
          by push_cast; ring, ← Complex.ofReal_inv, neg_inv]
      have hdiff_pos : 0 < lam - lam ^ (m + 2) := sub_pos.mpr (lam_pow_lt_lam h0 h1 m)
      have hinv_gt1 : 1 < (lam - lam ^ (m + 2))⁻¹ :=
        (one_lt_inv₀ hdiff_pos).mpr (by linarith [pow_pos h0 (m + 2)])
      have hsum_ge1 : 1 ≤ (∑ s ∈ Finset.Ico 1 (m + 2),
          gCoeff lam (-1) s * gCoeff lam (-1) (m + 2 - s)).re := by
        rw [Complex.re_sum]
        have hterm (s : ℕ) (hs : s ∈ Finset.Ico 1 (m + 2)) :
            (1 : ℝ) ≤ (gCoeff lam (-1) s * gCoeff lam (-1) (m + 2 - s)).re := by
          obtain ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hs
          rw [Complex.mul_re, gCoeff_neg_one_im lam s, gCoeff_neg_one_im lam (m + 2 - s),
            mul_zero, sub_zero, ← neg_mul_neg]
          have h1s : 1 ≤ -(gCoeff lam (-1) s).re := by linarith [ih s hs2 hs1]
          have h2s : 1 ≤ -(gCoeff lam (-1) (m + 2 - s)).re := by
            linarith [ih (m + 2 - s) (by omega) (by omega)]
          exact one_mul (1 : ℝ) ▸ mul_le_mul h1s h2s zero_le_one (by linarith)
        have h1_mem : 1 ∈ Finset.Ico 1 (m + 2) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
        exact (hterm 1 h1_mem).trans (Finset.single_le_sum
          (fun s hs ↦ zero_le_one.trans (hterm s hs)) h1_mem)
      rw [hden_cast, Complex.re_ofReal_mul]
      linarith [mul_le_mul hinv_gt1.le hsum_ge1 zero_le_one (by positivity)]

/-- For `0 < lam < 1` and `n ≥ 1`, `(gCoeff lam (-1) n).re < 0`. -/
theorem gCoeff_neg_one_re_neg {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {n : ℕ} (hn : 1 ≤ n) : (gCoeff lam (-1) n).re < 0 :=
  (gCoeff_neg_one_re_le_neg_one h0 h1 hn).trans_lt (by norm_num)

/-- For `0 < lam < 1` and `n ≥ 1`, `1 ≤ ‖gCoeff lam (-1) n‖`. -/
theorem one_le_norm_gCoeff_neg_one {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {n : ℕ} (hn : 1 ≤ n) : 1 ≤ ‖gCoeff lam (-1) n‖ :=
  (show (1 : ℝ) ≤ |(gCoeff lam (-1) n).re| by
    have := gCoeff_neg_one_re_le_neg_one h0 h1 hn
    rw [abs_of_nonpos (by linarith)]; linarith).trans (Complex.abs_re_le_norm _)

/-- Catalan-type majorant coefficients `(7.3)` (`HalburdKLM.tex:663-665`):
`tildeG a₁ 0 = 0`, `tildeG a₁ 1 = a₁`, and
`tildeG a₁ (n + 2) = ∑_{s=1}^{n+1} tildeG a₁ s * tildeG a₁ (n + 2 - s)`. -/
noncomputable def tildeG (a₁ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => a₁
  | n + 2 => ∑ s ∈ (Finset.Ico 1 (n + 2)).attach, tildeG a₁ s.1 * tildeG a₁ (n + 2 - s.1)
decreasing_by all_goals have hs := Finset.mem_Ico.mp s.2; omega

@[simp] theorem tildeG_zero (a₁ : ℝ) : tildeG a₁ 0 = 0 := by rw [tildeG]
@[simp] theorem tildeG_one (a₁ : ℝ) : tildeG a₁ 1 = a₁ := by rw [tildeG]

theorem tildeG_succ_succ (a₁ : ℝ) (n : ℕ) :
    tildeG a₁ (n + 2) = ∑ s ∈ Finset.Ico 1 (n + 2), tildeG a₁ s * tildeG a₁ (n + 2 - s) := by
  rw [tildeG]
  exact Finset.sum_attach (Finset.Ico 1 (n + 2)) fun s ↦ tildeG a₁ s * tildeG a₁ (n + 2 - s)

theorem tildeG_nonneg {a₁ : ℝ} (ha : 0 ≤ a₁) : ∀ n : ℕ, 0 ≤ tildeG a₁ n := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simpa using ha
    · rw [tildeG_succ_succ]; exact Finset.sum_nonneg fun s hs ↦
        have hs' := Finset.mem_Ico.mp hs
        mul_nonneg (ih s hs'.2) (ih (m + 2 - s) (by have := hs'.1; omega))

theorem tildeG_zero_eq_zero : ∀ n : ℕ, tildeG 0 n = 0 := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · rw [tildeG_succ_succ]
      exact Finset.sum_eq_zero fun s hs ↦ by rw [ih s (Finset.mem_Ico.mp hs).2, zero_mul]

private lemma mem_eball_of_norm_lt {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] {x : 𝕜} {r : ℝ≥0}
    (hx : ‖x‖ < (r : ℝ)) : x ∈ Metric.eball (0 : 𝕜) r := by
  rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
    ← NNReal.coe_lt_coe, coe_nnNorm]; exact hx

private lemma hasFPowerSeriesOnBall_of_forall_hasSum {𝕜 : Type*} [RCLike 𝕜]
    {f : 𝕜 → 𝕜} (c : ℕ → 𝕜) {R : ℝ≥0} (hR : 0 < R)
    (hsum : ∀ w : 𝕜, ‖w‖ < (R : ℝ) → HasSum (fun n ↦ c n * w ^ n) (f w))
    (habs : ∀ w : 𝕜, ‖w‖ < (R : ℝ) → Summable (fun n ↦ ‖c n * w ^ n‖)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars 𝕜 c) 0 R := by
  set p := FormalMultilinearSeries.ofScalars 𝕜 c
  refine ⟨ENNReal.le_of_forall_pos_nnreal_lt fun r _ hrR ↦ p.le_radius_of_summable ?_,
    ENNReal.coe_pos.mpr hR, fun {y} hy ↦ ?_⟩
  · have hw' : ‖((r : ℝ) : 𝕜)‖ < (R : ℝ) := by
      simpa [RCLike.norm_ofReal, Real.norm_of_nonneg r.2] using ENNReal.coe_lt_coe.mp hrR
    simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      RCLike.norm_ofReal, Real.norm_of_nonneg r.2] using habs ((r : ℝ) : 𝕜) hw'
  · rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe, coe_nnNorm] at hy
    simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add, mul_comm] using
      hsum y hy

/-- Generating function identity `(7.3)` for `tildeG` (`HalburdKLM.tex:663-665`):
for `0 < a₁` and `|x| < (4 * a₁)⁻¹`, `∑_{n=0}^∞ tildeG a₁ n * x ^ n = 1 / 2 - √(1 / 4 - a₁ * x)`.
-/
theorem hasSum_tildeG {a₁ : ℝ} (ha : 0 < a₁) {x : ℝ} (hx : |x| < (4 * a₁)⁻¹) :
    HasSum (fun n ↦ tildeG a₁ n * x ^ n) (1 / 2 - Real.sqrt (1 / 4 - a₁ * x)) := by
  let S : ℝ → ℝ := fun t ↦ 1 / 2 - Real.sqrt (1 / 4 - a₁ * t)
  let c : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else -(1 / 2 : ℝ) * Ring.choose (1 / 2 : ℝ) n * (-4 * a₁) ^ n
  have hS_hasSum (t : ℝ) (ht : ‖t‖ < (4 * a₁)⁻¹) :
      HasSum (fun n ↦ c n * t ^ n) (S t) ∧ Summable (fun n ↦ ‖c n * t ^ n‖) := by
    rw [Real.norm_eq_abs] at ht
    have heball : -4 * a₁ * t ∈ Metric.eball (0 : ℝ) (1 : ℝ≥0) := mem_eball_of_norm_lt (by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos ha, NNReal.coe_one]
      exact (mul_lt_mul_of_pos_left ht (by positivity)).trans_eq
        (mul_inv_cancel₀ (by positivity)))
    have hbin' : HasSum (fun n ↦ Ring.choose (1 / 2 : ℝ) n * (-4 * a₁ * t) ^ n)
        ((1 + (-4 * a₁ * t)) ^ (1 / 2 : ℝ)) := by
      simpa [binomialSeries, FormalMultilinearSeries.coeff_ofScalars, mul_comm, zero_add] using
        Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ)).hasSum heball
    have hbin_abs : Summable (fun n ↦ ‖Ring.choose (1 / 2 : ℝ) n * (-4 * a₁ * t) ^ n‖) :=
      ((binomialSeries ℝ (1 / 2 : ℝ)).summable_norm_apply
        (Metric.eball_subset_eball binomialSeries_radius_ge_one heball)).congr fun n ↦ by
        simp [binomialSeries, FormalMultilinearSeries.coeff_ofScalars, mul_comm]
    have hS_eq : S t = 1 / 2 - (1 / 2 : ℝ) * (1 + (-4 * a₁ * t)) ^ (1 / 2 : ℝ) := by
      dsimp only [S]
      rw [show 1 / 4 - a₁ * t = (1 / 4 : ℝ) * (1 + (-4 * a₁ * t)) by ring,
        Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_eq_rpow]
    have hshift := (hasSum_nat_add_iff' 1).mpr (hbin'.mul_left (-(1 / 2 : ℝ)))
    simp only [Finset.sum_range_one, Ring.choose_zero_right, pow_zero, mul_one] at hshift
    rw [show -(1 / 2 : ℝ) * (1 + -4 * a₁ * t) ^ (1 / 2 : ℝ) - -(1 / 2 : ℝ) = S t
      by rw [hS_eq]; ring] at hshift
    refine ⟨(hasSum_nat_add_iff' 1).mp ?_, Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hbin_abs.mul_left ‖-(1 / 2 : ℝ)‖)⟩
    · simp only [Finset.sum_range_one, c, ite_true, zero_mul, sub_zero]
      exact hshift.congr_fun fun n ↦ by simp only [Nat.succ_ne_zero, ite_false, mul_pow]; ring
    · by_cases hn : n = 0
      · simp [hn, c]
      · simp only [c, hn, ite_false, mul_pow, ← norm_mul]
        exact le_of_eq (congrArg norm (by ring))
  have hS_sq (t : ℝ) (ht : ‖t‖ < (4 * a₁)⁻¹) :
      HasSum (fun n ↦ (∑ s ∈ Finset.range (n + 1), c s * c (n - s)) * t ^ n) (S t ^ 2) ∧
      Summable (fun n ↦ ‖(∑ s ∈ Finset.range (n + 1), c s * c (n - s)) * t ^ n‖) := by
    obtain ⟨hs, ha_t⟩ := hS_hasSum t ht
    have hprod := hasSum_sum_range_mul_of_summable_norm ha_t ha_t
    rw [hs.tsum_eq, ← sq] at hprod
    have hterm (n : ℕ) : (∑ s ∈ Finset.range (n + 1), (c s * t ^ s) * (c (n - s) * t ^ (n - s))) =
        (∑ s ∈ Finset.range (n + 1), c s * c (n - s)) * t ^ n := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s hs_mem ↦ ?_
      rw [mul_mul_mul_comm, ← pow_add,
        Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_mem))]
    exact ⟨hprod.congr_fun fun n ↦ (hterm n).symm,
      (summable_norm_sum_mul_range_of_summable_norm ha_t ha_t).congr fun n ↦ by rw [hterm n]⟩
  let R : ℝ≥0 := ⟨(4 * a₁)⁻¹, by positivity⟩
  have hR_pos : 0 < R := by change 0 < (4 * a₁)⁻¹; positivity
  have hp1 := hasFPowerSeriesOnBall_of_forall_hasSum
    (fun n ↦ c n - ∑ s ∈ Finset.range (n + 1), c s * c (n - s)) hR_pos
    (fun t ht ↦ by simpa [sub_mul] using (hS_hasSum t ht).1.sub (hS_sq t ht).1)
    (fun t ht ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [sub_mul]; exact norm_sub_le _ _) ((hS_hasSum t ht).2.add (hS_sq t ht).2))
  have hp2 : HasFPowerSeriesOnBall (fun t : ℝ ↦ a₁ * t)
      (FormalMultilinearSeries.ofScalars ℝ (fun n ↦ if n = 1 then a₁ else 0)) 0 R :=
    hasFPowerSeriesOnBall_of_forall_hasSum _ hR_pos
      (fun t _ ↦ (hasSum_ite_eq 1 (a₁ * t)).congr_fun fun n ↦ by
        by_cases hn : n = 1 <;> simp [hn])
      (fun t _ ↦ summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by simp_all)
  have heq_fn : (fun t ↦ S t - S t ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ a₁ * t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < (4 * a₁)⁻¹)] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have hpos_sq : 0 ≤ 1 / 4 - a₁ * t := by
      have habs : |a₁ * t| < 1 / 4 := by
        rw [abs_mul, abs_of_pos ha]
        exact (mul_lt_mul_of_pos_left ht ha).trans_eq (by field_simp [ha.ne'])
      linarith [le_abs_self (a₁ * t)]
    dsimp only [S]
    linarith [Real.sq_sqrt hpos_sq, show (1 / 2 - Real.sqrt (1 / 4 - a₁ * t)) ^ 2 =
      1 / 4 - Real.sqrt (1 / 4 - a₁ * t) + Real.sqrt (1 / 4 - a₁ * t) ^ 2 by ring]
  have hc_rec := congrFun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    ((hp1.hasFPowerSeriesAt.congr heq_fn).eq_formalMultilinearSeries hp2.hasFPowerSeriesAt))
  have hc0 : c 0 = 0 := by simp [c]
  have hc_eq : ∀ n : ℕ, c n = tildeG a₁ n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | m
      · rw [hc0, tildeG_zero]
      · have hn' := hc_rec 1
        simp only [ite_true, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
          tsub_zero, tsub_self, hc0, zero_mul, mul_zero, add_zero] at hn'
        rwa [tildeG_one]
      · have hn := hc_rec (m + 2)
        simp only [show m + 2 ≠ 1 by omega, ite_false, sub_eq_zero] at hn
        rw [hn, tildeG_succ_succ, Finset.sum_range_eq_add_Ico _ (by omega), hc0, zero_mul,
          zero_add, Finset.sum_Ico_succ_top (by omega), tsub_self, hc0, mul_zero, add_zero]
        exact Finset.sum_congr rfl fun s hs ↦ by
          obtain ⟨_, hs2⟩ := Finset.mem_Ico.mp hs; rw [ih s hs2, ih (m + 2 - s) (by omega)]
  exact (hS_hasSum x (by simpa [Real.norm_eq_abs] using hx)).1.congr_fun fun n ↦ by rw [hc_eq n]

/-- Catalan bound for `tildeG`: `tildeG a₁ n ≤ (4 * a₁) ^ n` for all `0 ≤ a₁` and `n : ℕ`. -/
theorem tildeG_le_pow {a₁ : ℝ} (ha : 0 ≤ a₁) (n : ℕ) : tildeG a₁ n ≤ (4 * a₁) ^ n := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [tildeG_zero_eq_zero]; positivity
  · have hbd : ∀ᶠ t in 𝓝[<] ((4 * a₁)⁻¹), tildeG a₁ n * t ^ n ≤ 1 / 2 := by
      filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < (4 * a₁)⁻¹)] with t ht
      have hs := hasSum_tildeG ha_pos (by rw [abs_of_pos ht.1]; exact ht.2)
      linarith [Real.sqrt_nonneg (1 / 4 - a₁ * t), (hs.summable.le_tsum n
        (fun k _ ↦ mul_nonneg (tildeG_nonneg ha k) (pow_nonneg ht.1.le k))).trans_eq hs.tsum_eq]
    have hle := le_of_tendsto
      (((continuous_const.mul (continuous_pow n)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds) hbd
    dsimp only [Pi.mul_apply, Pi.pow_apply] at hle; rw [inv_pow] at hle
    have h4pow : 0 < (4 * a₁) ^ n := by positivity
    calc tildeG a₁ n = (tildeG a₁ n * ((4 * a₁) ^ n)⁻¹) * (4 * a₁) ^ n := by
          rw [mul_assoc, inv_mul_cancel₀ h4pow.ne', mul_one]
      _ ≤ 1 * (4 * a₁) ^ n := mul_le_mul_of_nonneg_right (by linarith) h4pow.le
      _ = (4 * a₁) ^ n := one_mul _

/-- Coefficient majorization (`HalburdKLM.tex:666`): for `0 < lam < 1` and `n ≥ 1`,
`‖gCoeff lam g₁ n‖ ≤ ((lam - lam ^ 2)⁻¹) ^ (n - 1) * tildeG ‖g₁‖ n`. -/
theorem norm_gCoeff_le_tildeG {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (g₁ : ℂ) :
    ∀ {n : ℕ}, 1 ≤ n →
      ‖gCoeff lam g₁ n‖ ≤ ((lam - lam ^ 2)⁻¹) ^ (n - 1) * tildeG ‖g₁‖ n := fun {n} hn ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · omega
    · simp
    · rw [gCoeff_succ_succ, tildeG_succ_succ, norm_mul, Finset.mul_sum]
      have hpow_le : lam ^ (m + 2) ≤ lam ^ 2 := pow_le_pow_of_le_one h0.le h1.le (by omega)
      have hdiff_pos := lam_sub_sq_pos h0 h1
      have hden_norm : ‖((lam : ℂ) ^ (m + 2) - (lam : ℂ))⁻¹‖ ≤ (lam - lam ^ 2)⁻¹ := by
        rw [show ((lam : ℂ) ^ (m + 2) - (lam : ℂ)) = ((-(lam - lam ^ (m + 2)) : ℝ) : ℂ)
          by push_cast; ring, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by linarith)]
        exact inv_anti₀ hdiff_pos (by linarith)
      have hsum_le : ‖∑ s ∈ Finset.Ico 1 (m + 2), gCoeff lam g₁ s * gCoeff lam g₁ (m + 2 - s)‖ ≤
          ((lam - lam ^ 2)⁻¹) ^ m *
            ∑ s ∈ Finset.Ico 1 (m + 2), tildeG ‖g₁‖ s * tildeG ‖g₁‖ (m + 2 - s) := by
        refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        obtain ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hs; rw [norm_mul]
        exact (mul_le_mul (ih s hs2 hs1) (ih (m + 2 - s) (by omega) (by omega)) (norm_nonneg _)
          (mul_nonneg (pow_nonneg (inv_nonneg.mpr hdiff_pos.le) _)
            (tildeG_nonneg (norm_nonneg g₁) _))).trans_eq
          (by rw [mul_mul_mul_comm, ← pow_add, show s - 1 + (m + 2 - s - 1) = m by omega])
      refine (mul_le_mul hden_norm hsum_le (norm_nonneg _)
        (inv_nonneg.mpr hdiff_pos.le)).trans_eq ?_
      rw [← Finset.mul_sum, ← mul_assoc, ← pow_succ', show m + 2 - 1 = m + 1 by omega]

/-- Exponential growth bound on `gCoeff lam g₁ n`:
`‖gCoeff lam g₁ n‖ ≤ (4 * ‖g₁‖ * (lam - lam ^ 2)⁻¹) ^ n`. -/
theorem norm_gCoeff_le_pow {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (g₁ : ℂ) (n : ℕ) :
    ‖gCoeff lam g₁ n‖ ≤ (4 * ‖g₁‖ * (lam - lam ^ 2)⁻¹) ^ n := by
  rcases n with _ | m
  · simp
  · have hdiff_pos := lam_sub_sq_pos h0 h1
    have hinv_ge1 : 1 ≤ (lam - lam ^ 2)⁻¹ :=
      (one_le_inv₀ hdiff_pos).mpr (by linarith [sq_nonneg lam])
    refine ((norm_gCoeff_le_tildeG h0 h1 g₁ (Nat.succ_le_succ (Nat.zero_le m))).trans
      (mul_le_mul (pow_le_pow_right₀ hinv_ge1 (Nat.le_succ m))
        (tildeG_le_pow (norm_nonneg g₁) (m + 1)) (tildeG_nonneg (norm_nonneg g₁) _)
        (pow_nonneg (inv_nonneg.mpr hdiff_pos.le) _))).trans_eq ?_
    simp only [mul_pow, Nat.succ_eq_add_one]; ring

/-- The formal power series sum `g(w) = ∑' n, gCoeff lam g₁ n * w ^ n` (`(7.1)`/`(7.2)`). -/
noncomputable def gSeries (lam : ℝ) (g₁ : ℂ) (w : ℂ) : ℂ := ∑' n : ℕ, gCoeff lam g₁ n * w ^ n

theorem gSeries_def (lam : ℝ) (g₁ w : ℂ) :
    gSeries lam g₁ w = ∑' n : ℕ, gCoeff lam g₁ n * w ^ n := by rw [gSeries]

@[simp] theorem gSeries_zero (lam : ℝ) (g₁ : ℂ) : gSeries lam g₁ 0 = 0 := by
  rw [gSeries_def, show (fun n : ℕ ↦ gCoeff lam g₁ n * (0 : ℂ) ^ n) = fun _ ↦ 0
    from funext fun n ↦ by rcases n with _ | n <;> simp, tsum_zero]

private noncomputable def gSeriesR0 {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (g₁ : ℂ) : ℝ≥0 :=
  ⟨(4 * ‖g₁‖ * (lam - lam ^ 2)⁻¹ + 1)⁻¹,
    inv_nonneg.mpr (by have := lam_sub_sq_pos h0 h1; positivity)⟩

private lemma gSeriesR0_pos {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (g₁ : ℂ) :
    0 < gSeriesR0 h0 h1 g₁ := by
  change 0 < (4 * ‖g₁‖ * (lam - lam ^ 2)⁻¹ + 1)⁻¹; have := lam_sub_sq_pos h0 h1; positivity

private lemma gSeries_hasFPowerSeriesOnBall {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (g₁ : ℂ) :
    HasFPowerSeriesOnBall (gSeries lam g₁)
      (FormalMultilinearSeries.ofScalars ℂ (gCoeff lam g₁)) 0 (gSeriesR0 h0 h1 g₁) := by
  have hdiff_pos := lam_sub_sq_pos h0 h1
  let K : ℝ := 4 * ‖g₁‖ * (lam - lam ^ 2)⁻¹ + 1; have hK_pos : 0 < K := by positivity
  have habs (w : ℂ) (hw : ‖w‖ < (gSeriesR0 h0 h1 g₁ : ℝ)) :
      Summable (fun n : ℕ ↦ ‖gCoeff lam g₁ n * w ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (by positivity)
        ((mul_lt_mul_of_pos_left (hw : ‖w‖ < K⁻¹) hK_pos).trans_eq (mul_inv_cancel₀ hK_pos.ne')))
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_right ((norm_gCoeff_le_pow h0 h1 g₁ n).trans
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) n))
      (pow_nonneg (norm_nonneg w) n)).trans_eq (mul_pow K ‖w‖ n).symm
  exact hasFPowerSeriesOnBall_of_forall_hasSum (gCoeff lam g₁) (gSeriesR0_pos h0 h1 g₁)
    (fun w hw ↦ (habs w hw).of_norm.hasSum) habs

/-- `gSeries lam g₁` has formal power series `ofScalars ℂ (gCoeff lam g₁)` at `0`. -/
theorem hasFPowerSeriesAt_gSeries_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (g₁ : ℂ) :
    HasFPowerSeriesAt (gSeries lam g₁)
      (FormalMultilinearSeries.ofScalars ℂ (gCoeff lam g₁)) 0 :=
  (gSeries_hasFPowerSeriesOnBall h0 h1 g₁).hasFPowerSeriesAt

/-- `gSeries lam g₁` is analytic at `0` for `0 < lam < 1`. -/
theorem analyticAt_gSeries_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (g₁ : ℂ) :
    AnalyticAt ℂ (gSeries lam g₁) 0 := (hasFPowerSeriesAt_gSeries_zero h0 h1 g₁).analyticAt

/-- The derivative of `gSeries lam g₁` at `0` equals `g₁`. -/
theorem deriv_gSeries_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (g₁ : ℂ) :
    deriv (gSeries lam g₁) 0 = g₁ := by
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    (hasFPowerSeriesAt_gSeries_zero h0 h1 g₁).hasDerivAt.deriv

/-- Scaling symmetry of `gSeries` (`HalburdKLM.tex:645`):
`gSeries lam g₁ w = gSeries lam (-1) ((-g₁) * w)`. -/
theorem gSeries_scale (lam : ℝ) (g₁ w : ℂ) :
    gSeries lam g₁ w = gSeries lam (-1) ((-g₁) * w) := by
  rw [gSeries_def, gSeries_def]
  exact tsum_congr fun n ↦ by rw [gCoeff_eq_mul_neg_one lam g₁ n, mul_pow]; ring

/-- Functional equation `(7.1)` for `gSeries` in a neighborhood of `0`:
`gSeries lam g₁ (lam * w) = lam * gSeries lam g₁ w + gSeries lam g₁ w ^ 2`. -/
theorem gSeries_functional_eq_nhds {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (g₁ : ℂ) :
    ∀ᶠ w in 𝓝 (0 : ℂ),
      gSeries lam g₁ ((lam : ℂ) * w) = (lam : ℂ) * gSeries lam g₁ w + gSeries lam g₁ w ^ 2 := by
  have hfps := gSeries_hasFPowerSeriesOnBall h0 h1 g₁
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (NNReal.coe_pos.mpr (gSeriesR0_pos h0 h1 g₁))]
    with w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  have habs_of (z : ℂ) (hz : ‖z‖ < (gSeriesR0 h0 h1 g₁ : ℝ)) :
      Summable (fun n ↦ ‖gCoeff lam g₁ n * z ^ n‖) := by
    have hrad := Metric.eball_subset_eball hfps.r_le (mem_eball_of_norm_lt hz)
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      (FormalMultilinearSeries.ofScalars ℂ (gCoeff lam g₁)).summable_norm_apply hrad
  have habs_w := habs_of w hw; have hsum_w := habs_w.of_norm.hasSum
  have hsum_lw := (habs_of ((lam : ℂ) * w) (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact (mul_le_of_le_one_left (norm_nonneg w) h1.le).trans_lt hw)).of_norm.hasSum
  have hsum_sq : HasSum (fun n ↦
      (∑ s ∈ Finset.range (n + 1), gCoeff lam g₁ s * gCoeff lam g₁ (n - s)) * w ^ n)
      (gSeries lam g₁ w ^ 2) := by
    have hprod := hasSum_sum_range_mul_of_summable_norm habs_w habs_w
    rw [hsum_w.tsum_eq, ← sq] at hprod; refine hprod.congr_fun fun n ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s hs_mem ↦ ?_
    rw [mul_mul_mul_comm, ← pow_add,
      Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_mem))]
  refine hsum_lw.unique (((hsum_w.mul_left (lam : ℂ)).add hsum_sq).congr_fun fun n ↦ ?_)
  rcases n with _ | _ | m
  · simp
  · simp [Finset.sum_range_succ]; ring
  · have hlt := lam_pow_lt_lam h0 h1 m
    have hne : (lam : ℂ) ^ (m + 2) - (lam : ℂ) ≠ 0 := by
      rw [show (lam : ℂ) ^ (m + 2) - (lam : ℂ) = ((lam ^ (m + 2) - lam : ℝ) : ℂ)
        by push_cast; rfl, Complex.ofReal_ne_zero]; linarith
    rw [Finset.sum_range_eq_add_Ico _ (by omega), gCoeff_zero, zero_mul, zero_add,
      Finset.sum_Ico_succ_top (by omega), tsub_self, gCoeff_zero, mul_zero, add_zero,
      show ∑ s ∈ Finset.Ico 1 (m + 2), gCoeff lam g₁ s * gCoeff lam g₁ (m + 2 - s) =
        ((lam : ℂ) ^ (m + 2) - (lam : ℂ)) * gCoeff lam g₁ (m + 2) by
        rw [gCoeff_succ_succ lam g₁ m, ← mul_assoc, mul_inv_cancel₀ hne, one_mul], mul_pow]
    ring

end FormalSeriesAndMajorant

section RadiusRHat

/-- Canonical normalized series `g₀(w) = gSeries lam (-1) w` (`HalburdKLM.tex:645`). -/
noncomputable abbrev g₀ (lam : ℝ) : ℂ → ℂ := gSeries lam (-1)

/-- Maximum radius of analyticity `rHat` of `gSeries lam (-1)` centered at `0`
(`HalburdKLM.tex:673`). -/
noncomputable def rHat (lam : ℝ) (_h0 : 0 < lam) (_h1 : lam < 1) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ ∃ F : ℂ → ℂ,
    AnalyticOnNhd ℂ F (Metric.ball 0 r) ∧ F =ᶠ[𝓝 0] gSeries lam (-1)}

theorem rHat_def (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    rHat lam h0 h1 = sSup {r : ℝ | 0 < r ∧ ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (Metric.ball 0 r) ∧ F =ᶠ[𝓝 0] gSeries lam (-1)} := by rw [rHat]

/-- Any function `F` analytic on `Metric.ball 0 r` agreeing with `gSeries lam (-1)` near `0`
is represented by the Taylor series `∑' n, gCoeff lam (-1) n * w ^ n` on ALL of `Metric.ball 0 r`.
-/
theorem hasSum_gCoeff_of_analyticOnNhd_ball {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.ball 0 r))
    (heq : F =ᶠ[𝓝 0] gSeries lam (-1)) :
    ∀ w ∈ Metric.ball (0 : ℂ) r, HasSum (fun n ↦ gCoeff lam (-1) n * w ^ n) (F w) := by
  intro w hw; rw [Metric.mem_ball, dist_zero_right] at hw
  let R : ℝ≥0 := ⟨(‖w‖ + r) / 2, by positivity⟩
  have hR_pos : 0 < R := by change 0 < (‖w‖ + r) / 2; linarith [norm_nonneg w]
  have hR_lt : (R : ℝ) < r := by change (‖w‖ + r) / 2 < r; linarith
  have hcauchy := (hF.differentiableOn.mono (fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]; exact hz.trans_lt hR_lt)).hasFPowerSeriesOnBall hR_pos
  obtain ⟨r₀, hr₀⟩ := (hasFPowerSeriesAt_gSeries_zero h0 h1 (-1)).congr heq.symm
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add, mul_comm] using
    (hr₀.exchange_radius hcauchy).hasSum
      (mem_eball_of_norm_lt (show ‖w‖ < (‖w‖ + r) / 2 by linarith))

/-- Any function `F` analytic on `Metric.ball 0 r` agreeing with `gSeries lam (-1)` near `0`
equals `gSeries lam (-1)` on all of `Metric.ball 0 r`. -/
theorem eqOn_gSeries_of_analyticOnNhd_ball {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.ball 0 r))
    (heq : F =ᶠ[𝓝 0] gSeries lam (-1)) :
    Set.EqOn F (gSeries lam (-1)) (Metric.ball 0 r) := fun w hw ↦ by
  rw [gSeries_def]; exact (hasSum_gCoeff_of_analyticOnNhd_ball h0 h1 hr hF heq w hw).tsum_eq.symm

private lemma rHatSet_has_pos {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∃ r > 0, r ∈ {r : ℝ | 0 < r ∧ ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (Metric.ball 0 r) ∧ F =ᶠ[𝓝 0] gSeries lam (-1)} :=
  let r₀ : ℝ := gSeriesR0 h0 h1 (-1)
  ⟨r₀, NNReal.coe_pos.mpr (gSeriesR0_pos h0 h1 (-1)),
    NNReal.coe_pos.mpr (gSeriesR0_pos h0 h1 (-1)),
    gSeries lam (-1), fun _ hw ↦ (gSeries_hasFPowerSeriesOnBall h0 h1 (-1)).analyticAt_of_mem
      (mem_eball_of_norm_lt (by simpa [r₀] using hw)), EventuallyEq.rfl⟩

private lemma one_mem_upperBounds_rHatSet {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    (1 : ℝ) ∈ upperBounds {r : ℝ | 0 < r ∧ ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (Metric.ball 0 r) ∧ F =ᶠ[𝓝 0] gSeries lam (-1)} := by
  rintro r ⟨hr, F, hF, heq⟩; by_contra hr1; push Not at hr1
  have hsum := hasSum_gCoeff_of_analyticOnNhd_ball h0 h1 hr hF heq 1
    (by rw [Metric.mem_ball, dist_zero_right, norm_one]; exact hr1)
  simp only [one_pow, mul_one] at hsum
  have hlim := hsum.summable.tendsto_atTop_zero.norm; rw [norm_zero] at hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos))
  linarith [one_le_norm_gCoeff_neg_one h0 h1 (Nat.le_add_left 1 N), hN (N + 1) (Nat.le_succ N)]

private lemma bddAbove_rHatSet {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    BddAbove {r : ℝ | 0 < r ∧ ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (Metric.ball 0 r) ∧ F =ᶠ[𝓝 0] gSeries lam (-1)} :=
  ⟨1, one_mem_upperBounds_rHatSet h0 h1⟩

/-- The radius of convergence `rHat lam h0 h1` is strictly positive. -/
theorem rHat_pos {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) : 0 < rHat lam h0 h1 := by
  obtain ⟨R₀, hR₀_pos, hR₀_mem⟩ := rHatSet_has_pos h0 h1
  rw [rHat_def]; exact lt_of_lt_of_le hR₀_pos (le_csSup (bddAbove_rHatSet h0 h1) hR₀_mem)

/-- `rHat lam h0 h1 ≤ 1`. -/
theorem rHat_le_one {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) : rHat lam h0 h1 ≤ 1 := by
  obtain ⟨R₀, _, hR₀_mem⟩ := rHatSet_has_pos h0 h1
  rw [rHat_def]; exact csSup_le ⟨R₀, hR₀_mem⟩ (one_mem_upperBounds_rHatSet h0 h1)

private lemma exists_analytic_lt_rHat {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) (rHat lam h0 h1)) :
    ∃ r > 0, w ∈ Metric.ball (0 : ℂ) r ∧
      ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball 0 r) ∧ F =ᶠ[𝓝 0] gSeries lam (-1) := by
  rw [Metric.mem_ball, dist_zero_right] at hw
  obtain ⟨R₀, _, hR₀_mem⟩ := rHatSet_has_pos h0 h1
  obtain ⟨r, ⟨hr, F, hF, heq⟩, hwr⟩ :=
    (lt_csSup_iff (bddAbove_rHatSet h0 h1) ⟨R₀, hR₀_mem⟩).mp hw
  exact ⟨r, hr, by rw [Metric.mem_ball, dist_zero_right]; exact hwr, F, hF, heq⟩

/-- On `Metric.ball 0 (rHat lam h0 h1)`, the Taylor series `∑' n, gCoeff lam (-1) n * w ^ n`
converges to `gSeries lam (-1) w`. -/
theorem hasSum_gSeries_ball_rHat {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∀ w ∈ Metric.ball (0 : ℂ) (rHat lam h0 h1),
      HasSum (fun n ↦ gCoeff lam (-1) n * w ^ n) (gSeries lam (-1) w) := fun w hw ↦ by
  obtain ⟨r, hr, hw_r, F, hF, heq⟩ := exists_analytic_lt_rHat h0 h1 hw
  have hs := hasSum_gCoeff_of_analyticOnNhd_ball h0 h1 hr hF heq w hw_r
  rwa [eqOn_gSeries_of_analyticOnNhd_ball h0 h1 hr hF heq hw_r] at hs

/-- `gSeries lam (-1)` is analytic on the entire open disk `Metric.ball 0 (rHat lam h0 h1)`. -/
theorem analyticOnNhd_gSeries_ball_rHat {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    AnalyticOnNhd ℂ (gSeries lam (-1)) (Metric.ball 0 (rHat lam h0 h1)) := fun w hw ↦ by
  obtain ⟨r, hr, hw_r, F, hF, heq⟩ := exists_analytic_lt_rHat h0 h1 hw
  refine (hF w hw_r).congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hw_r] with z hz
  exact eqOn_gSeries_of_analyticOnNhd_ball h0 h1 hr hF heq hz

/-- The `q`-difference equation `(7.1)` holds throughout `Metric.ball 0 (rHat lam h0 h1)`. -/
theorem gSeries_functional_eq_ball_rHat {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∀ w ∈ Metric.ball (0 : ℂ) (rHat lam h0 h1),
      gSeries lam (-1) ((lam : ℂ) * w) =
        (lam : ℂ) * gSeries lam (-1) w + gSeries lam (-1) w ^ 2 := by
  have han := analyticOnNhd_gSeries_ball_rHat h0 h1
  have hmaps : MapsTo (fun w : ℂ ↦ (lam : ℂ) * w) (Metric.ball 0 (rHat lam h0 h1))
      (Metric.ball 0 (rHat lam h0 h1)) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact (mul_le_of_le_one_left (norm_nonneg w) h1.le).trans_lt hw
  exact (han.comp (analyticOnNhd_const.mul analyticOnNhd_id)
    hmaps).eqOn_of_preconnected_of_eventuallyEq ((analyticOnNhd_const.mul han).add (han.pow 2))
    (convex_ball 0 (rHat lam h0 h1)).isPreconnected (Metric.mem_ball_self (rHat_pos h0 h1))
    (gSeries_functional_eq_nhds h0 h1 (-1))

/-- Maximality of `rHat`: no function analytic on `Metric.ball 0 r'` with `rHat < r'` can agree
with `gSeries lam (-1)` near `0`. -/
theorem not_analyticOnNhd_gt_rHat {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {r' : ℝ} (hr' : rHat lam h0 h1 < r') {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 r')) (heq : F =ᶠ[𝓝 0] gSeries lam (-1)) : False :=
  not_lt.mpr (le_csSup (bddAbove_rHatSet h0 h1) ⟨(rHat_pos h0 h1).trans hr', F, hF, heq⟩) hr'

end RadiusRHat

section SingularityAndClaim1

private lemma norm_ofReal_mul {b : ℝ} (hb : 0 ≤ b) (w : ℂ) : ‖(b : ℂ) * w‖ = b * ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb]

private lemma ofReal_mem_ball_rHat {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {x : ℝ}
    (hx : |x| < rHat lam h0 h1) : (x : ℂ) ∈ Metric.ball (0 : ℂ) (rHat lam h0 h1) := by
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hx

private lemma lam_mul_lt_rHat {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {x : ℝ}
    (hx1 : x ≤ rHat lam h0 h1) : lam * x < rHat lam h0 h1 :=
  (mul_le_mul_of_nonneg_left hx1 h0.le).trans_lt (mul_lt_of_lt_one_left (rHat_pos h0 h1) h1)

private lemma lam_mul_rHat_mem_ball {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ((lam * rHat lam h0 h1 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (rHat lam h0 h1) :=
  ofReal_mem_ball_rHat h0 h1 (by
    rw [abs_of_nonneg (mul_nonneg h0.le (rHat_pos h0 h1).le)]; exact lam_mul_lt_rHat h0 h1 le_rfl)

private lemma lam_mul_cast_rHat (lam r : ℝ) :
    (lam : ℂ) * (r : ℂ) = ((lam * r : ℝ) : ℂ) := by push_cast; rfl

/-- For real `x` with `|x| < rHat lam h0 h1`, `(gSeries lam (-1) x).im = 0`. -/
theorem gSeries_neg_one_ofReal_im {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {x : ℝ} (hx : |x| < rHat lam h0 h1) : (gSeries lam (-1) (x : ℂ)).im = 0 := by
  have hs := Complex.imCLM.hasSum
    (hasSum_gSeries_ball_rHat h0 h1 (x : ℂ) (ofReal_mem_ball_rHat h0 h1 hx))
  have hterm (n : ℕ) : Complex.imCLM (gCoeff lam (-1) n * (x : ℂ) ^ n) = 0 := by
    simp only [Complex.imCLM_apply, ← Complex.ofReal_pow, Complex.mul_im, gCoeff_neg_one_im,
      Complex.ofReal_im, mul_zero, zero_mul, add_zero]
  simp_rw [hterm] at hs; exact hs.unique hasSum_zero

private lemma gSeries_ofReal_functional_eq_re {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {x : ℝ} (hx : |x| < rHat lam h0 h1) :
    (gSeries lam (-1) ((lam * x : ℝ) : ℂ)).re + lam ^ 2 / 4 =
      ((gSeries lam (-1) (x : ℂ)).re + lam / 2) ^ 2 := by
  have hfe := congrArg Complex.re
    (gSeries_functional_eq_ball_rHat h0 h1 (x : ℂ) (ofReal_mem_ball_rHat h0 h1 hx))
  rw [lam_mul_cast_rHat] at hfe
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero, sq,
    gSeries_neg_one_ofReal_im h0 h1 hx, mul_zero] at hfe; linarith

private lemma gSeries_ofReal_sub_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hle : x₁ ≤ x₂) (hx₂ : x₂ < rHat lam h0 h1) :
    (gSeries lam (-1) (x₂ : ℂ)).re - (gSeries lam (-1) (x₁ : ℂ)).re ≤ -(x₂ - x₁) := by
  have hs1 := Complex.reCLM.hasSum (hasSum_gSeries_ball_rHat h0 h1 (x₁ : ℂ)
    (ofReal_mem_ball_rHat h0 h1 (by rw [abs_of_nonneg hx₁]; exact hle.trans_lt hx₂)))
  have hs2 := Complex.reCLM.hasSum (hasSum_gSeries_ball_rHat h0 h1 (x₂ : ℂ)
    (ofReal_mem_ball_rHat h0 h1 (by rw [abs_of_nonneg (hx₁.trans hle)]; exact hx₂)))
  refine hasSum_le (fun n ↦ ?_) (hs2.sub hs1) (hasSum_ite_eq 1 (-(x₂ - x₁)))
  dsimp only [Complex.reCLM_apply]; rw [← Complex.ofReal_pow, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rcases n with _ | _ | m
  · simp
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    linarith [mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx₁ hle (m + 2))
      (gCoeff_neg_one_re_neg h0 h1 (n := m + 2) (by omega)).le]

/-- `x ↦ (gSeries lam (-1) x).re` is strictly decreasing on `Set.Ico 0 (rHat lam h0 h1)`. -/
theorem strictAntiOn_re_gSeries_Ico {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    StrictAntiOn (fun x : ℝ ↦ (gSeries lam (-1) (x : ℂ)).re) (Set.Ico 0 (rHat lam h0 h1)) :=
  fun _ hx₁ _ hx₂ hlt ↦ by linarith [gSeries_ofReal_sub_le h0 h1 hx₁.1 hlt.le hx₂.2]

/-- For `x ∈ Set.Ico 0 (rHat lam h0 h1)`, `(deriv (gSeries lam (-1)) x).re ≤ -1` and `.im = 0`. -/
theorem deriv_gSeries_ofReal_re_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < rHat lam h0 h1) :
    (deriv (gSeries lam (-1)) (x : ℂ)).re ≤ -1 ∧
      (deriv (gSeries lam (-1)) (x : ℂ)).im = 0 := by
  have hdR := ((analyticOnNhd_gSeries_ball_rHat h0 h1 (x : ℂ) (ofReal_mem_ball_rHat h0 h1
    (by rw [abs_of_nonneg hx0]; exact hx1))).differentiableAt.hasDerivAt).comp_ofReal
  have hd_re : HasDerivAt (fun y : ℝ ↦ (gSeries lam (-1) (y : ℂ)).re)
      (deriv (gSeries lam (-1)) (x : ℂ)).re x := by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdR
  have hd_im : HasDerivAt (fun y : ℝ ↦ (gSeries lam (-1) (y : ℂ)).im)
      (deriv (gSeries lam (-1)) (x : ℂ)).im x := by
    simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hdR
  have him_zero : ∀ᶠ y : ℝ in 𝓝 x, (gSeries lam (-1) (y : ℂ)).im = 0 := by
    have hr := rHat_pos h0 h1
    filter_upwards [isOpen_Ioo.mem_nhds ⟨(by linarith : -(rHat lam h0 h1) < x), hx1⟩] with y hy
    exact gSeries_neg_one_ofReal_im h0 h1 (abs_lt.mpr hy)
  have hslope : Tendsto (fun y : ℝ ↦ (y - x)⁻¹ *
      ((gSeries lam (-1) (y : ℂ)).re - (gSeries lam (-1) (x : ℂ)).re))
      (𝓝[>] x) (𝓝 (deriv (gSeries lam (-1)) (x : ℂ)).re) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hd_re).mono_left (nhdsWithin_mono x
      (fun _ hy ↦ Set.mem_compl_singleton_iff.mpr (ne_of_gt (Set.mem_Ioi.mp hy))))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y _; simp [slope_def_field, div_eq_inv_mul]
  have hle_ev : ∀ᶠ y in 𝓝[>] x,
      (y - x)⁻¹ * ((gSeries lam (-1) (y : ℂ)).re - (gSeries lam (-1) (x : ℂ)).re) ≤ -1 := by
    filter_upwards [Ioo_mem_nhdsGT hx1] with y hy
    have hpos : 0 < y - x := sub_pos.mpr hy.1
    calc (y - x)⁻¹ * ((gSeries lam (-1) (y : ℂ)).re - (gSeries lam (-1) (x : ℂ)).re)
          ≤ (y - x)⁻¹ * -(y - x) := mul_le_mul_of_nonneg_left
            (gSeries_ofReal_sub_le h0 h1 hx0 hy.1.le hy.2) (inv_nonneg.mpr hpos.le)
      _ = -1 := by field_simp [hpos.ne']
  exact ⟨le_of_tendsto hslope hle_ev,
    hd_im.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq him_zero)⟩

/-- Sharp bound `rHat lam h0 h1 ≤ lam / 4`. -/
theorem rHat_le_lam_div_four {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    rHat lam h0 h1 ≤ lam / 4 := by
  have hx_bound (x : ℝ) (hx : x ∈ Set.Ico 0 (rHat lam h0 h1)) : x ≤ lam / 4 := by
    have h1_le := gSeries_ofReal_sub_le h0 h1 (le_refl 0) (mul_nonneg h0.le hx.1)
      (lam_mul_lt_rHat h0 h1 hx.2.le)
    rw [Complex.ofReal_zero, gSeries_zero, Complex.zero_re, sub_zero, sub_zero] at h1_le
    have hfe := gSeries_ofReal_functional_eq_re h0 h1 (by rw [abs_of_nonneg hx.1]; exact hx.2)
    have hcomb : lam * x ≤ lam ^ 2 / 4 := by
      linarith [sq_nonneg ((gSeries lam (-1) (x : ℂ)).re + lam / 2)]
    exact le_of_mul_le_mul_left (by linarith : lam * x ≤ lam * (lam / 4)) h0
  by_contra hgt; push Not at hgt
  linarith [hx_bound ((lam / 4 + rHat lam h0 h1) / 2) ⟨by linarith [rHat_pos h0 h1], by linarith⟩]

/-- `rHat lam h0 h1 < lam`. -/
theorem rHat_lt_lam {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) : rHat lam h0 h1 < lam :=
  (rHat_le_lam_div_four h0 h1).trans_lt (by linarith)

private lemma re_gSeries_lam_mul_rHat_ge {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    -(lam ^ 2 / 4) ≤ (gSeries lam (-1) ((lam * rHat lam h0 h1 : ℝ) : ℂ)).re := by
  have hcont : ContinuousAt (fun x : ℝ ↦ (gSeries lam (-1) ((lam * x : ℝ) : ℂ)).re)
      (rHat lam h0 h1) := Complex.continuous_re.continuousAt.comp
    (((analyticOnNhd_gSeries_ball_rHat h0 h1 _ (lam_mul_rHat_mem_ball h0 h1)).continuousAt.comp
      (Complex.continuous_ofReal.continuousAt (x := lam * rHat lam h0 h1))).comp
      (continuousAt_const.mul continuousAt_id))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (rHat lam h0 h1)))) ?_
  filter_upwards [Ioo_mem_nhdsLT (rHat_pos h0 h1)] with x hx
  linarith [gSeries_ofReal_functional_eq_re h0 h1 (by rw [abs_of_nonneg hx.1.le]; exact hx.2),
    sq_nonneg ((gSeries lam (-1) (x : ℂ)).re + lam / 2)]

/-- For every `w₀` on `Metric.sphere 0 (rHat lam h0 h1)` with `w₀ ≠ rHat lam h0 h1`,
`-(lam ^ 2 / 4) < (gSeries lam (-1) (lam * w₀)).re`. -/
theorem re_gSeries_lam_mul_gt_of_ne_rHat {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.sphere (0 : ℂ) (rHat lam h0 h1))
    (hne : w₀ ≠ (rHat lam h0 h1 : ℂ)) :
    -(lam ^ 2 / 4) < (gSeries lam (-1) ((lam : ℂ) * w₀)).re := by
  have hw₀_norm : ‖w₀‖ = rHat lam h0 h1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw₀
  have hre_lt : w₀.re < rHat lam h0 h1 := by
    by_contra hge; push Not at hge
    have hre_eq := le_antisymm ((Complex.re_le_norm w₀).trans_eq hw₀_norm) hge
    have hnsq := Complex.normSq_eq_norm_sq w₀
    rw [Complex.normSq_apply, hw₀_norm, sq, hre_eq] at hnsq
    exact hne (Complex.ext hre_eq (by
      simpa using mul_self_eq_zero.mp (by linarith : w₀.im * w₀.im = 0)))
  have hlw_mem : (lam : ℂ) * w₀ ∈ Metric.ball (0 : ℂ) (rHat lam h0 h1) := by
    rw [Metric.mem_ball, dist_zero_right, norm_ofReal_mul h0.le, hw₀_norm]
    exact lam_mul_lt_rHat h0 h1 le_rfl
  have hdiff :=
    (Complex.reCLM.hasSum (hasSum_gSeries_ball_rHat h0 h1 ((lam : ℂ) * w₀) hlw_mem)).sub
      (Complex.reCLM.hasSum (hasSum_gSeries_ball_rHat h0 h1 _ (lam_mul_rHat_mem_ball h0 h1)))
  have hterm_nn (n : ℕ) : 0 ≤ Complex.reCLM (gCoeff lam (-1) n * ((lam : ℂ) * w₀) ^ n) -
      Complex.reCLM (gCoeff lam (-1) n * ((lam * rHat lam h0 h1 : ℝ) : ℂ) ^ n) := by
    change 0 ≤ (gCoeff lam (-1) n * ((lam : ℂ) * w₀) ^ n).re -
        (gCoeff lam (-1) n * ((lam * rHat lam h0 h1 : ℝ) : ℂ) ^ n).re
    rcases n with _ | n
    · simp
    · have hnorm_pow : ‖((lam : ℂ) * w₀) ^ (n + 1)‖ = (lam * rHat lam h0 h1) ^ (n + 1) := by
        rw [norm_pow, norm_ofReal_mul h0.le, hw₀_norm]
      have hre_le := (Complex.re_le_norm _).trans_eq hnorm_pow
      rw [← Complex.ofReal_pow]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        gCoeff_neg_one_im lam (n + 1), zero_mul, sub_zero]
      have hcoef := (gCoeff_neg_one_re_neg h0 h1 (Nat.succ_pos n)).le
      linarith [mul_le_mul_of_nonpos_left hre_le hcoef]
  have hdiff_1 : 0 < Complex.reCLM (gCoeff lam (-1) 1 * ((lam : ℂ) * w₀) ^ 1) -
      Complex.reCLM (gCoeff lam (-1) 1 * ((lam * rHat lam h0 h1 : ℝ) : ℂ) ^ 1) := by
    change 0 < (gCoeff lam (-1) 1 * ((lam : ℂ) * w₀) ^ 1).re -
      (gCoeff lam (-1) 1 * ((lam * rHat lam h0 h1 : ℝ) : ℂ) ^ 1).re
    simp only [gCoeff_one, pow_one, neg_one_mul, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith [mul_lt_mul_of_pos_left hre_lt h0]
  have hsum_pos : 0 < (gSeries lam (-1) ((lam : ℂ) * w₀)).re -
      (gSeries lam (-1) ((lam * rHat lam h0 h1 : ℝ) : ℂ)).re :=
    hdiff_1.trans_le ((hdiff.summable.le_tsum 1 (fun n _ ↦ hterm_nn n)).trans_eq hdiff.tsum_eq)
  linarith [re_gSeries_lam_mul_rHat_ge h0 h1]

private lemma analyticOnNhd_phi {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    AnalyticOnNhd ℂ (fun w ↦ gSeries lam (-1) ((lam : ℂ) * w) + (lam : ℂ) ^ 2 / 4)
      (Metric.ball 0 (rHat lam h0 h1 / lam)) := by
  have hmaps : MapsTo (fun w : ℂ ↦ (lam : ℂ) * w) (Metric.ball 0 (rHat lam h0 h1 / lam))
      (Metric.ball 0 (rHat lam h0 h1)) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_ofReal_mul h0.le]; exact (lt_div_iff₀' h0).mp hw
  exact ((analyticOnNhd_gSeries_ball_rHat h0 h1).comp
    (analyticOnNhd_const.mul analyticOnNhd_id) hmaps).add analyticOnNhd_const

private lemma isOpen_posRePhi {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    IsOpen {w ∈ Metric.ball (0 : ℂ) (rHat lam h0 h1 / lam) |
      0 < (gSeries lam (-1) ((lam : ℂ) * w) + (lam : ℂ) ^ 2 / 4).re} :=
  isOpen_iff_mem_nhds.mpr fun w hw ↦ Filter.inter_mem (Metric.isOpen_ball.mem_nhds hw.1)
    ((Complex.continuous_re.continuousAt.comp
      ((analyticOnNhd_phi h0 h1 w hw.1).continuousAt)).eventually (lt_mem_nhds hw.2))

private lemma exists_analytic_sqrt_branch {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {U V : Set ℂ} (hU_sub : U ⊆ Metric.ball 0 (rHat lam h0 h1 / lam))
    (hU_re : ∀ w ∈ U, 0 < (gSeries lam (-1) ((lam : ℂ) * w) + (lam : ℂ) ^ 2 / 4).re)
    (hV_sub_U : V ⊆ U) (hV_sub_ball : V ⊆ Metric.ball 0 (rHat lam h0 h1))
    (hV_open : IsOpen V) (hV_conn : IsPreconnected V) (hV_ne : V.Nonempty) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F U ∧ Set.EqOn F (gSeries lam (-1)) V ∧
      ∀ w ∈ U, F w ^ 2 + (lam : ℂ) * F w = gSeries lam (-1) ((lam : ℂ) * w) := by
  let Φ : ℂ → ℂ := fun w ↦ gSeries lam (-1) ((lam : ℂ) * w) + (lam : ℂ) ^ 2 / 4
  have hΦ_an : AnalyticOnNhd ℂ Φ U := (analyticOnNhd_phi h0 h1).mono hU_sub
  let s : ℂ → ℂ := fun w ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log (Φ w))
  have hs_an : AnalyticOnNhd ℂ s U := fun w hw ↦
    ((analyticAt_const).mul ((hΦ_an w hw).clog
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hU_re w hw))))).cexp
  have hs_sq (w : ℂ) (hw : w ∈ U) : s w ^ 2 = Φ w := by
    have hne : Φ w ≠ 0 := fun h0_eq ↦ by
      have h : 0 < (Φ w).re := hU_re w hw; rw [h0_eq, Complex.zero_re] at h; exact lt_irrefl 0 h
    dsimp only [s]; rw [← Complex.exp_nat_mul]
    simpa [show (2 : ℂ) * ((1 / 2 : ℂ) * Complex.log (Φ w)) = Complex.log (Φ w) by ring] using
      Complex.exp_log hne
  obtain ⟨w₁, hw₁⟩ := hV_ne
  let σ : ℂ := if gSeries lam (-1) w₁ + (lam : ℂ) / 2 = s w₁ then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> ring
  have hσ0 : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
  have hval_w₁ : gSeries lam (-1) w₁ + (lam : ℂ) / 2 = σ * s w₁ := by
    have hsq_w₁ : (gSeries lam (-1) w₁ + (lam : ℂ) / 2) ^ 2 = s w₁ ^ 2 := by
      rw [hs_sq w₁ (hV_sub_U hw₁)]; dsimp only [Φ]
      rw [gSeries_functional_eq_ball_rHat h0 h1 w₁ (hV_sub_ball hw₁)]; ring
    dsimp only [σ]; split_ifs with h
    · rw [one_mul, h]
    · have hmul0 : (gSeries lam (-1) w₁ + (lam : ℂ) / 2 - s w₁) *
          (gSeries lam (-1) w₁ + (lam : ℂ) / 2 + s w₁) = 0 := by linear_combination hsq_w₁
      exact (mul_eq_zero.mp hmul0).elim (fun hs' ↦ absurd (sub_eq_zero.mp hs') h)
        (fun ha' ↦ by linear_combination ha')
  have hsum_ne_w₁ : gSeries lam (-1) w₁ + (lam : ℂ) / 2 + σ * s w₁ ≠ 0 := by
    rw [hval_w₁]; intro h0_eq
    have h2 : (2 : ℂ) * σ * s w₁ = 0 := by linear_combination h0_eq
    exact Complex.exp_ne_zero _ ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hσ0))
  have hV_an_g : AnalyticOnNhd ℂ (fun w ↦ gSeries lam (-1) w + (lam : ℂ) / 2) V :=
    ((analyticOnNhd_gSeries_ball_rHat h0 h1).mono hV_sub_ball).add analyticOnNhd_const
  have hV_an_s : AnalyticOnNhd ℂ (fun w ↦ σ * s w) V :=
    analyticOnNhd_const.mul (hs_an.mono hV_sub_U)
  have heq_V := hV_an_g.eqOn_of_preconnected_of_eventuallyEq hV_an_s hV_conn hw₁ (by
    have hcont := (hV_an_g w₁ hw₁).continuousAt.add (hV_an_s w₁ hw₁).continuousAt
    filter_upwards [hV_open.mem_nhds hw₁, hcont.eventually_ne hsum_ne_w₁] with w hw hne
    have hsq_w : (gSeries lam (-1) w + (lam : ℂ) / 2) ^ 2 = (σ * s w) ^ 2 := by
      rw [mul_pow, hσ_sq, one_mul, hs_sq w (hV_sub_U hw)]
      dsimp only [Φ]; rw [gSeries_functional_eq_ball_rHat h0 h1 w (hV_sub_ball hw)]; ring
    have hmul0 : (gSeries lam (-1) w + (lam : ℂ) / 2 - σ * s w) *
        (gSeries lam (-1) w + (lam : ℂ) / 2 + σ * s w) = 0 := by linear_combination hsq_w
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hne))
  refine ⟨fun w ↦ σ * s w - (lam : ℂ) / 2,
    (analyticOnNhd_const.mul hs_an).sub analyticOnNhd_const,
    fun w hw ↦ by linear_combination -(heq_V hw), fun w hw ↦ ?_⟩
  have hsq_w := hs_sq w hw; dsimp only [Φ] at hsq_w
  rw [show (σ * s w - (lam : ℂ) / 2) ^ 2 + (lam : ℂ) * (σ * s w - (lam : ℂ) / 2) =
    σ ^ 2 * s w ^ 2 - (lam : ℂ) ^ 2 / 4 by ring, hσ_sq, hsq_w]; ring

/-- Value of `g₀(lam * rHat)` (`HalburdKLM.tex:673`):
`gSeries lam (-1) (lam * rHat lam h0 h1) = -(lam : ℂ) ^ 2 / 4`. -/
theorem gSeries_lam_mul_rHat {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    gSeries lam (-1) ((lam : ℂ) * (rHat lam h0 h1 : ℂ)) = -(lam : ℂ) ^ 2 / 4 := by
  have hsq_c : ((lam : ℂ) ^ 2 / 4) = (((lam ^ 2 / 4 : ℝ) : ℂ)) := by push_cast; rfl
  have hnsq_c : (-(lam : ℂ) ^ 2 / 4) = (((-(lam ^ 2 / 4) : ℝ) : ℂ)) := by push_cast; ring
  rw [lam_mul_cast_rHat]; by_contra hne
  let r := rHat lam h0 h1; have hr_pos : 0 < r := rHat_pos h0 h1
  let U₀ := {w ∈ Metric.ball (0 : ℂ) (r / lam) |
    0 < (gSeries lam (-1) ((lam : ℂ) * w) + (lam : ℂ) ^ 2 / 4).re}
  have hsphere_sub : Metric.sphere (0 : ℂ) r ⊆ U₀ := fun w hw ↦ by
    have hw_norm : ‖w‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    refine ⟨by rw [Metric.mem_ball, dist_zero_right, hw_norm, lt_div_iff₀ h0]; exact
      mul_lt_of_lt_one_right hr_pos h1, ?_⟩
    by_cases hwr : w = (r : ℂ)
    · subst hwr
      have him := gSeries_neg_one_ofReal_im h0 h1 (by
        rw [abs_of_nonneg (mul_nonneg h0.le hr_pos.le)]; exact lam_mul_lt_rHat h0 h1 le_rfl)
      have hne_re : (gSeries lam (-1) ((lam * r : ℝ) : ℂ)).re ≠ -(lam ^ 2 / 4) := fun heq ↦
        hne (Complex.ext (by rw [heq, hnsq_c, Complex.ofReal_re])
          (by rw [him, hnsq_c, Complex.ofReal_im]))
      have hgt := lt_of_le_of_ne (re_gSeries_lam_mul_rHat_ge h0 h1) hne_re.symm
      rw [lam_mul_cast_rHat, Complex.add_re, hsq_c, Complex.ofReal_re]; linarith
    · rw [Complex.add_re, hsq_c, Complex.ofReal_re]
      linarith [re_gSeries_lam_mul_gt_of_ne_rHat h0 h1 hw hwr]
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    (isCompact_sphere (0 : ℂ) r).exists_thickening_subset_open (isOpen_posRePhi h0 h1) hsphere_sub
  let ε : ℝ := min (δ / 2) (r / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos hr_pos)
  let A : Set ℂ := {w : ℂ | r - ε < ‖w‖ ∧ ‖w‖ < r + ε}
  have hA_open : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hA_sub : A ⊆ U₀ := fun w hw ↦ hthick (Metric.mem_thickening_iff.mpr (by
    have hw_pos : 0 < ‖w‖ := by linarith [hw.1, min_le_right (δ / 2) (r / 2)]
    let p : ℂ := ((r / ‖w‖ : ℝ) : ℂ) * w
    have habs : |1 - r / ‖w‖| * ‖w‖ = |‖w‖ - r| := by
      rw [← abs_of_pos hw_pos, ← abs_mul, abs_of_pos hw_pos]; congr 1; field_simp [hw_pos.ne']
    refine ⟨p, by
      rw [Metric.mem_sphere, dist_zero_right, norm_ofReal_mul (div_nonneg hr_pos.le hw_pos.le),
        div_mul_cancel₀ _ hw_pos.ne'], ?_⟩
    rw [dist_eq_norm, show w - p = ((1 - r / ‖w‖ : ℝ) : ℂ) * w by dsimp [p]; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
    exact (abs_lt.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩).trans_le
      ((min_le_left (δ / 2) (r / 2)).trans (by linarith))))
  let V : Set ℂ := A ∩ Metric.ball 0 r
  have hV_conn : IsPreconnected V := by
    let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
    have hV_eq : V = φ '' (Set.Ioo (r - ε) r ×ˢ Set.univ) := by
      ext w; constructor
      · rintro ⟨hwA, hwB⟩; rw [Metric.mem_ball, dist_zero_right] at hwB
        exact ⟨(‖w‖, Complex.arg w), ⟨⟨hwA.1, hwB⟩, trivial⟩, Complex.norm_mul_exp_arg_mul_I w⟩
      · rintro ⟨⟨ρ, θ⟩, ⟨⟨hρ1, hρ2⟩, _⟩, rfl⟩
        have hnorm : ‖φ (ρ, θ)‖ = ρ := by
          dsimp [φ]
          rw [norm_ofReal_mul (by linarith [min_le_right (δ / 2) (r / 2)] : 0 ≤ ρ),
            Complex.norm_exp_ofReal_mul_I, mul_one]
        exact ⟨⟨by rw [hnorm]; exact hρ1, by rw [hnorm]; linarith⟩,
          by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hρ2⟩
    rw [hV_eq]
    exact ((convex_Ioo (r - ε) r).isPreconnected.prod isPreconnected_univ).image φ
      (((Complex.continuous_ofReal.comp continuous_fst).mul
        ((Complex.continuous_ofReal.comp continuous_snd).mul
          continuous_const).cexp).continuousOn)
  have hV_ne : V.Nonempty := ⟨((r - ε / 2 : ℝ) : ℂ), by
    have hnn : 0 ≤ r - ε / 2 := by linarith [min_le_right (δ / 2) (r / 2)]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [Complex.norm_real, Real.norm_of_nonneg hnn,
      Metric.mem_ball, dist_zero_right] <;> linarith⟩
  obtain ⟨F, hF_an, hF_eq, _⟩ := exists_analytic_sqrt_branch h0 h1
    (fun w hw ↦ (hA_sub hw).1) (fun w hw ↦ (hA_sub hw).2)
    Set.inter_subset_left Set.inter_subset_right (hA_open.inter Metric.isOpen_ball) hV_conn hV_ne
  let G : ℂ → ℂ := fun w ↦ if ‖w‖ < r then gSeries lam (-1) w else F w
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 (r + ε)) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    by_cases hwr : ‖w‖ < r
    · have hw_b : w ∈ Metric.ball (0 : ℂ) r := by rw [Metric.mem_ball, dist_zero_right]; exact hwr
      refine (analyticOnNhd_gSeries_ball_rHat h0 h1 w hw_b).congr ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hw_b] with z hz
      rw [Metric.mem_ball, dist_zero_right] at hz; simp [G, hz]
    · have hwA : w ∈ A := ⟨by linarith [not_lt.mp hwr], hw⟩
      refine (hF_an w hwA).congr ?_; filter_upwards [hA_open.mem_nhds hwA] with z hz
      by_cases hzr : ‖z‖ < r
      · simp [G, hzr, (hF_eq ⟨hz, by rw [Metric.mem_ball, dist_zero_right]; exact hzr⟩).symm]
      · simp [G, hzr]
  exact not_analyticOnNhd_gt_rHat h0 h1 (by linarith : r < r + ε) hG_an (by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr_pos] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw; simp [G, hw])

/-- Derivative at `lam * rHat` is strictly negative (`HalburdKLM.tex:673-687`). -/
theorem deriv_gSeries_lam_mul_rHat_neg {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    (deriv (gSeries lam (-1)) ((lam : ℂ) * (rHat lam h0 h1 : ℂ))).re ≤ -1 ∧
      (deriv (gSeries lam (-1)) ((lam : ℂ) * (rHat lam h0 h1 : ℂ))).im = 0 := by
  rw [lam_mul_cast_rHat]
  exact deriv_gSeries_ofReal_re_le h0 h1 (mul_nonneg h0.le (rHat_pos h0 h1).le)
    (lam_mul_lt_rHat h0 h1 le_rfl)

/-- Claim 1, regular part (`HalburdKLM.tex:680-687`): for every `w₀` on
`Metric.sphere 0 (rHat lam h0 h1)` with `w₀ ≠ rHat lam h0 h1`, we have
`‖gSeries lam (-1) (lam * w₀)‖ < lam ^ 2 / 4`, `gSeries lam (-1) (lam * w₀) + lam ^ 2 / 4 ≠ 0`,
and `gSeries lam (-1)` admits an analytic continuation to some open ball `Metric.ball w₀ δ`
satisfying `F w ^ 2 + lam * F w = gSeries lam (-1) (lam * w)`. -/
theorem claim1_analytic_continuation_ne_rHat {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.sphere (0 : ℂ) (rHat lam h0 h1))
    (hne : w₀ ≠ (rHat lam h0 h1 : ℂ)) :
    ‖gSeries lam (-1) ((lam : ℂ) * w₀)‖ < lam ^ 2 / 4 ∧
      gSeries lam (-1) ((lam : ℂ) * w₀) + (lam : ℂ) ^ 2 / 4 ≠ 0 ∧
      ∃ δ > 0, ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball w₀ δ) ∧
        Set.EqOn F (gSeries lam (-1)) (Metric.ball 0 (rHat lam h0 h1) ∩ Metric.ball w₀ δ) ∧
        ∀ w ∈ Metric.ball w₀ δ, F w ^ 2 + (lam : ℂ) * F w = gSeries lam (-1) ((lam : ℂ) * w) := by
  let r := rHat lam h0 h1; have hr_pos : 0 < r := rHat_pos h0 h1
  have hw₀_norm : ‖w₀‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hw₀
  have hlw_mem : (lam : ℂ) * w₀ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_ofReal_mul h0.le, hw₀_norm]
    exact lam_mul_lt_rHat h0 h1 le_rfl
  let a : ℕ → ℂ := fun n ↦ gCoeff lam (-1) n * ((lam : ℂ) * w₀) ^ n
  have hsum_a : HasSum a (gSeries lam (-1) ((lam : ℂ) * w₀)) := by
    rw [gSeries_def]; exact hasSum_gSeries_ball_rHat h0 h1 ((lam : ℂ) * w₀) hlw_mem
  have hnorm_a (n : ℕ) : ‖a n‖ = -(gCoeff lam (-1) n * ((lam * r : ℝ) : ℂ) ^ n).re := by
    rcases n with _ | m
    · simp [a]
    · have hc : gCoeff lam (-1) (m + 1) = ((gCoeff lam (-1) (m + 1)).re : ℂ) :=
        Complex.ext rfl (gCoeff_neg_one_im lam (m + 1))
      have hcre : ‖gCoeff lam (-1) (m + 1)‖ = -(gCoeff lam (-1) (m + 1)).re := by
        nth_rw 1 [hc]; rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (gCoeff_neg_one_re_neg h0 h1 (Nat.succ_pos m))]
      rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      dsimp only [a]; rw [norm_mul, norm_pow, hcre, norm_ofReal_mul h0.le, hw₀_norm]; ring
  have hsum_norm : HasSum (fun n ↦ ‖a n‖) (lam ^ 2 / 4) := by
    have hs := (Complex.reCLM.hasSum
      (hasSum_gSeries_ball_rHat h0 h1 _ (lam_mul_rHat_mem_ball h0 h1))).neg
    have hfe := gSeries_lam_mul_rHat h0 h1; rw [lam_mul_cast_rHat] at hfe
    have hval : -(gSeries lam (-1) ((lam * r : ℝ) : ℂ)).re = lam ^ 2 / 4 := by
      rw [hfe, show -(lam : ℂ) ^ 2 / 4 = (((-(lam ^ 2 / 4) : ℝ) : ℂ)) by push_cast; ring,
        Complex.ofReal_re, neg_neg]
    dsimp only [Complex.reCLM_apply] at hs; rw [hval] at hs; exact hs.congr_fun hnorm_a
  have hlt_norm : ‖gSeries lam (-1) ((lam : ℂ) * w₀)‖ < lam ^ 2 / 4 := by
    refine lt_of_le_of_ne (by
      rw [← hsum_a.tsum_eq, ← hsum_norm.tsum_eq]; exact norm_tsum_le_tsum_norm hsum_norm.summable)
      fun heq_n ↦ ?_
    set z := gSeries lam (-1) ((lam : ℂ) * w₀)
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [heq_n]; positivity)
    let c : ℂ := star z / ((‖z‖ : ℝ) : ℂ)
    have hc_norm : ‖c‖ = 1 := by
      dsimp only [c]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr hz0), norm_star, div_self (norm_pos_iff.mpr hz0).ne']
    have hcz : c * z = ((‖z‖ : ℝ) : ℂ) := by
      have hmul_star : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, ← Complex.normSq_eq_norm_sq]; apply Complex.ext <;>
          simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply] <;> ring
      dsimp only [c]; rw [div_mul_eq_mul_div, hmul_star, Complex.ofReal_pow, sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz0).ne')]
    have hdiff0 : HasSum (fun n ↦ ‖a n‖ - (c * a n).re) 0 := by
      simpa [show (c * z).re = lam ^ 2 / 4 by rw [hcz, Complex.ofReal_re, heq_n], sub_self] using
        hsum_norm.sub (Complex.reCLM.hasSum (hsum_a.mul_left c))
    have hnn (n : ℕ) : 0 ≤ ‖a n‖ - (c * a n).re := by
      have h1' : (c * a n).re ≤ ‖c * a n‖ := Complex.re_le_norm _
      rw [norm_mul, hc_norm, one_mul] at h1'; linarith
    have hca_eq (n : ℕ) : c * a n = ((‖a n‖ : ℝ) : ℂ) := by
      have hre_eq : (c * a n).re = ‖a n‖ := le_antisymm (by linarith [hnn n]) (by
        linarith [hnn n, (hdiff0.summable.le_tsum n fun k _ ↦ hnn k).trans_eq hdiff0.tsum_eq])
      have hnsq := Complex.normSq_eq_norm_sq (c * a n)
      rw [Complex.normSq_apply, norm_mul, hc_norm, one_mul, ← sq, ← sq, hre_eq] at hnsq
      exact Complex.ext (by rw [hre_eq, Complex.ofReal_re])
        (by rw [sq_eq_zero_iff.mp (by linarith : (c * a n).im ^ 2 = 0), Complex.ofReal_im])
    have hcw₀ : c * w₀ = -(r : ℂ) := by
      have h1 := hca_eq 1; rw [hnorm_a 1] at h1; dsimp only [a] at h1
      rw [gCoeff_one, pow_one, pow_one, neg_one_mul, neg_one_mul, Complex.neg_re,
        Complex.ofReal_re, neg_neg] at h1
      exact mul_left_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr h0.ne'))
        (by push_cast at h1; linear_combination h1)
    have hc2 := hca_eq 2; rw [hnorm_a 2] at hc2; dsimp only [a] at hc2
    have hg2_real : gCoeff lam (-1) 2 = ((gCoeff lam (-1) 2).re : ℂ) :=
      Complex.ext rfl (gCoeff_neg_one_im lam 2)
    have hg2_ne : gCoeff lam (-1) 2 ≠ 0 := fun hz ↦ by
      have h2 := gCoeff_neg_one_re_neg h0 h1 (by decide : 1 ≤ 2)
      rw [hz, Complex.zero_re] at h2; exact lt_irrefl 0 h2
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero] at hc2
    exact hne (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hg2_ne
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr h0.ne')))
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr_pos.ne'))) (by
        calc (gCoeff lam (-1) 2 * (lam : ℂ) ^ 2 * (-(r : ℂ))) * w₀
            = gCoeff lam (-1) 2 * (lam : ℂ) ^ 2 * (c * w₀) * w₀ := by rw [hcw₀]
          _ = c * (gCoeff lam (-1) 2 * ((lam : ℂ) * w₀) ^ 2) := by ring
          _ = ((-((gCoeff lam (-1) 2).re * (lam * r) ^ 2) : ℝ) : ℂ) := hc2
          _ = (gCoeff lam (-1) 2 * (lam : ℂ) ^ 2 * (-(r : ℂ))) * (r : ℂ) := by
            nth_rw 2 [hg2_real]; push_cast; ring))
  have hre_sq : ((lam : ℂ) ^ 2 / 4).re = lam ^ 2 / 4 := by
    rw [show (lam : ℂ) ^ 2 / 4 = ((lam ^ 2 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hre_pos : 0 < (gSeries lam (-1) ((lam : ℂ) * w₀) + (lam : ℂ) ^ 2 / 4).re := by
    rw [Complex.add_re, hre_sq]; linarith [re_gSeries_lam_mul_gt_of_ne_rHat h0 h1 hw₀ hne]
  have hphi_ne : gSeries lam (-1) ((lam : ℂ) * w₀) + (lam : ℂ) ^ 2 / 4 ≠ 0 := fun hz ↦ by
    rw [hz, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  obtain ⟨δ₀, hδ₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp (isOpen_posRePhi h0 h1) w₀ ⟨by
    rw [Metric.mem_ball, dist_zero_right, hw₀_norm, lt_div_iff₀ h0]
    exact mul_lt_of_lt_one_right hr_pos h1, hre_pos⟩
  let δ : ℝ := min δ₀ (r / 2); have hδ_pos : 0 < δ := by positivity
  have hU_sub : Metric.ball w₀ δ ⊆
      {w ∈ Metric.ball (0 : ℂ) (r / lam) |
        0 < (gSeries lam (-1) ((lam : ℂ) * w) + (lam : ℂ) ^ 2 / 4).re} :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball_sub
  obtain ⟨F, hF_an, hF_eq, hF_eqn⟩ := exists_analytic_sqrt_branch h0 h1
    (fun w hw ↦ (hU_sub hw).1) (fun w hw ↦ (hU_sub hw).2)
    Set.inter_subset_right Set.inter_subset_left (Metric.isOpen_ball.inter Metric.isOpen_ball)
    ((convex_ball 0 r).inter (convex_ball w₀ δ)).isPreconnected (by
      let t : ℝ := 1 - δ / (2 * r)
      have ht0 : 0 < t := by
        have : δ / (2 * r) ≤ 1 / 4 := by
          rw [div_le_iff₀ (by positivity : 0 < 2 * r)]; linarith [min_le_right δ₀ (r / 2)]
        linarith
      refine ⟨(t : ℂ) * w₀, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_ofReal_mul ht0.le, hw₀_norm]
        exact mul_lt_of_lt_one_left hr_pos (sub_lt_self 1 (div_pos hδ_pos (by positivity)))
      · rw [Metric.mem_ball, dist_eq_norm,
          show (t : ℂ) * w₀ - w₀ = ((-(δ / (2 * r)) : ℝ) : ℂ) * w₀ by dsimp [t]; push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_pos (div_pos hδ_pos (by positivity)), hw₀_norm]
        have : δ / (2 * r) * r = δ / 2 := by field_simp [hr_pos.ne']
        linarith)
  exact ⟨hlt_norm, hphi_ne, δ, hδ_pos, F, hF_an, hF_eq, hF_eqn⟩

/-- Claim 1, singular part (`HalburdKLM.tex:673-687`): at `w₀ = rHat lam h0 h1`,
`(g₀ w + lam / 2) ^ 2 = Φ w` on `Metric.ball 0 rHat`, where `Φ` is analytic at `rHat` with a
simple zero (`Φ rHat = 0` and `deriv Φ rHat ≠ 0`), so `g₀` has no analytic continuation to any
open neighborhood of `rHat`. -/
theorem claim1_branch_point_at_rHat {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    let r := rHat lam h0 h1
    let Φ : ℂ → ℂ := fun w ↦ gSeries lam (-1) ((lam : ℂ) * w) + (lam : ℂ) ^ 2 / 4
    (∀ w ∈ Metric.ball (0 : ℂ) r, (gSeries lam (-1) w + (lam : ℂ) / 2) ^ 2 = Φ w) ∧
    AnalyticAt ℂ Φ (r : ℂ) ∧ Φ (r : ℂ) = 0 ∧ deriv Φ (r : ℂ) ≠ 0 ∧
    (∀ (U : Set ℂ) (F : ℂ → ℂ), IsOpen U → (r : ℂ) ∈ U →
      AnalyticOnNhd ℂ F U → Set.EqOn F (gSeries lam (-1)) (U ∩ Metric.ball 0 r) → False) := by
  intro r Φ; have hr_pos : 0 < r := rHat_pos h0 h1
  have hΦ_an : AnalyticAt ℂ Φ (r : ℂ) := analyticOnNhd_phi h0 h1 (r : ℂ) (by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      lt_div_iff₀ h0]; exact mul_lt_of_lt_one_right hr_pos h1)
  have hΦ_zero : Φ (r : ℂ) = 0 := by dsimp only [Φ]; rw [gSeries_lam_mul_rHat h0 h1]; ring
  have hΦ_deriv :
      deriv Φ (r : ℂ) = deriv (gSeries lam (-1)) ((lam : ℂ) * (r : ℂ)) * (lam : ℂ) := by
    have hd_g := (analyticOnNhd_gSeries_ball_rHat h0 h1 _
      (lam_mul_rHat_mem_ball h0 h1)).differentiableAt.hasDerivAt
    rw [← lam_mul_cast_rHat] at hd_g
    exact ((hd_g.comp (r : ℂ) (by
      simpa using (hasDerivAt_id (r : ℂ)).const_mul (lam : ℂ))).add_const
      ((lam : ℂ) ^ 2 / 4)).deriv
  have hΦ_dne : deriv Φ (r : ℂ) ≠ 0 := by
    rw [hΦ_deriv]; refine mul_ne_zero (fun h0' ↦ ?_) (Complex.ofReal_ne_zero.mpr h0.ne')
    have hre := (deriv_gSeries_lam_mul_rHat_neg h0 h1).1
    rw [h0', Complex.zero_re] at hre; linarith
  refine ⟨fun w hw ↦ ?_, hΦ_an, hΦ_zero, hΦ_dne, fun U F hU_open hrU hF_an hEq ↦ ?_⟩
  · dsimp only [Φ]; rw [gSeries_functional_eq_ball_rHat h0 h1 w hw]; ring
  · obtain ⟨δ₀, hδ₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU_open (r : ℂ) hrU
    let δ : ℝ := min δ₀ (min (r / 2) ((r / lam - r) / 2))
    have hlt_rlam : r < r / lam := (lt_div_iff₀ h0).mpr (mul_lt_of_lt_one_right hr_pos h1)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min (by positivity) (by linarith))
    have hball_U : Metric.ball (r : ℂ) δ ⊆ U :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball_sub
    have hball_phi : Metric.ball (r : ℂ) δ ⊆ Metric.ball (0 : ℂ) (r / lam) := fun w hw ↦ by
      rw [Metric.mem_ball] at hw; rw [Metric.mem_ball, dist_zero_right]
      have h1' := norm_add_le (w - (r : ℂ)) (r : ℂ); rw [sub_add_cancel] at h1'
      rw [← dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at h1'
      linarith [((min_le_right _ _).trans (min_le_right _ _) : δ ≤ (r / lam - r) / 2)]
    let x₀ : ℂ := ((r - δ / 2 : ℝ) : ℂ)
    have hx₀_nn : 0 ≤ r - δ / 2 := by
      linarith [((min_le_right _ _).trans (min_le_left _ _) : δ ≤ r / 2)]
    have hx₀_ball_r : x₀ ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx₀_nn]
      linarith
    have hx₀_ball_d : x₀ ∈ Metric.ball (r : ℂ) δ := by
      rw [Metric.mem_ball, dist_eq_norm, show x₀ - (r : ℂ) = ((-(δ / 2) : ℝ) : ℂ) by
        dsimp [x₀]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos (half_pos hδ_pos)]; linarith
    have hsq_ev : (fun w ↦ (F w + (lam : ℂ) / 2) ^ 2) =ᶠ[𝓝 x₀] Φ := by
      filter_upwards [(Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds
        ⟨hx₀_ball_d, hx₀_ball_r⟩] with w hw
      rw [hEq ⟨hball_U hw.1, hw.2⟩]; dsimp only [Φ]
      rw [gSeries_functional_eq_ball_rHat h0 h1 w hw.2]; ring
    have hsq_ball := (((hF_an.mono hball_U).add analyticOnNhd_const).pow
      2).eqOn_of_preconnected_of_eventuallyEq ((analyticOnNhd_phi h0 h1).mono hball_phi)
      (convex_ball (r : ℂ) δ).isPreconnected hx₀_ball_d hsq_ev
    have hFr0 : F (r : ℂ) + (lam : ℂ) / 2 = 0 :=
      sq_eq_zero_iff.mp (by rw [← hΦ_zero]; exact hsq_ball (Metric.mem_ball_self hδ_pos))
    have hd_phi := (((hF_an (r : ℂ) hrU).differentiableAt.hasDerivAt.add_const
      ((lam : ℂ) / 2)).pow 2 |>.congr_of_eventuallyEq (by
        filter_upwards [Metric.ball_mem_nhds (r : ℂ) hδ_pos] with w hw
        exact (hsq_ball hw).symm)).deriv
    rw [hFr0] at hd_phi; exact hΦ_dne (by linear_combination hd_phi)

/-- Local injectivity of `gSeries lam (-1)` on a disk `Metric.ball 0 ε` (`0 < ε ≤ rHat`). -/
theorem injOn_gSeries_ball_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∃ ε > 0, ε ≤ rHat lam h0 h1 ∧ Set.InjOn (gSeries lam (-1)) (Metric.ball 0 ε) := by
  obtain ⟨ε₀, hε₀_pos, hleft⟩ := Metric.mem_nhds_iff.mp
    (((analyticAt_gSeries_zero h0 h1 (-1)).hasStrictDerivAt.congr_deriv
      (deriv_gSeries_zero h0 h1 (-1))).eventually_left_inverse (by norm_num : (-1 : ℂ) ≠ 0))
  refine ⟨min ε₀ (rHat lam h0 h1), lt_min hε₀_pos (rHat_pos h0 h1), min_le_right _ _,
    fun w₁ hw₁ w₂ hw₂ hfeq ↦ ?_⟩
  have h1' := hleft (Metric.ball_subset_ball (min_le_left _ _) hw₁)
  have h2' := hleft (Metric.ball_subset_ball (min_le_left _ _) hw₂)
  dsimp only at h1' h2'; rw [← h1', ← h2', hfeq]

/-- Left limit at `rHat`: `(gSeries lam (-1) x).re → -lam / 2` as `x → rHat⁻`. -/
theorem tendsto_re_gSeries_rHat_left {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    Tendsto (fun x : ℝ ↦ (gSeries lam (-1) (x : ℂ)).re)
      (𝓝[<] (rHat lam h0 h1)) (𝓝 (-lam / 2)) := by
  have hr_pos := rHat_pos h0 h1
  let φ : ℝ → ℝ := fun x ↦ (gSeries lam (-1) ((lam * x : ℝ) : ℂ)).re + lam ^ 2 / 4
  have hφ_lim : Tendsto φ (𝓝[<] (rHat lam h0 h1)) (𝓝 0) := by
    have hcont : ContinuousAt φ (rHat lam h0 h1) :=
      (Complex.continuous_re.continuousAt.comp
        (((analyticOnNhd_gSeries_ball_rHat h0 h1 _
          (lam_mul_rHat_mem_ball h0 h1)).continuousAt.comp
          (Complex.continuous_ofReal.continuousAt (x := lam * rHat lam h0 h1))).comp
          (continuousAt_const.mul continuousAt_id))).add continuousAt_const
    rw [show (0 : ℝ) = φ (rHat lam h0 h1) by
      have hfe := gSeries_lam_mul_rHat h0 h1; rw [lam_mul_cast_rHat] at hfe
      dsimp only [φ]; rw [hfe, show -(lam : ℂ) ^ 2 / 4 = (((-(lam ^ 2 / 4) : ℝ) : ℂ))
        by push_cast; ring, Complex.ofReal_re]; ring]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsq_lim : Tendsto (fun x : ℝ ↦ |(gSeries lam (-1) (x : ℂ)).re + lam / 2|)
      (𝓝[<] (rHat lam h0 h1)) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hφ_lim
    rw [Real.sqrt_zero] at hsqrt; refine hsqrt.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hr_pos] with x hx
    dsimp only [Function.comp_def, φ]
    rw [gSeries_ofReal_functional_eq_re h0 h1 (by rw [abs_of_nonneg hx.1.le]; exact hx.2),
      Real.sqrt_sq_eq_abs]
  have hzero : Tendsto (fun x : ℝ ↦ (gSeries lam (-1) (x : ℂ)).re + lam / 2)
      (𝓝[<] (rHat lam h0 h1)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hsq_lim)
  simpa [sub_eq_add_neg, neg_div] using hzero.sub_const (lam / 2)

/-- For `x ∈ Set.Ioo 0 (rHat lam h0 h1)`, `(gSeries lam (-1) x).re ∈ Set.Ioo (-lam / 2) 0`. -/
theorem gSeries_neg_one_ofReal_mem_Ioo {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < rHat lam h0 h1) :
    (gSeries lam (-1) (x : ℂ)).re ∈ Set.Ioo (-lam / 2) 0 := by
  refine ⟨?_, by
    simpa using strictAntiOn_re_gSeries_Ico h0 h1 ⟨le_rfl, rHat_pos h0 h1⟩ ⟨hx0.le, hx1⟩ hx0⟩
  by_contra hle; push Not at hle; set y : ℝ := (x + rHat lam h0 h1) / 2
  have hxy : x < y := by dsimp only [y]; linarith
  have hy_lt : y < rHat lam h0 h1 := by dsimp only [y]; linarith
  have hy0 : 0 ≤ y := by linarith
  have hval_y := strictAntiOn_re_gSeries_Ico h0 h1 ⟨hx0.le, hx1⟩ ⟨hy0, hy_lt⟩ hxy
  have hbd : ∀ᶠ t : ℝ in 𝓝[<] (rHat lam h0 h1),
      (gSeries lam (-1) (t : ℂ)).re ≤ (gSeries lam (-1) (y : ℂ)).re := by
    filter_upwards [Ioo_mem_nhdsLT hy_lt] with t ht
    exact (strictAntiOn_re_gSeries_Ico h0 h1
      ⟨hy0, hy_lt⟩ ⟨by linarith [hy0, ht.1], ht.2⟩ ht.1).le
  linarith [le_of_tendsto (tendsto_re_gSeries_rHat_left h0 h1) hbd]

end SingularityAndClaim1

section PreimageAndPowerUniqueness

/-- Pre-image formula (`HalburdKLM.tex:900`): `(lam : ℂ) ^ z = rHat lam h0 h1` iff
`z = log rHat / log lam + 2 * m * π * I / log lam` for some `m : ℤ`. -/
theorem cpow_eq_rHat_iff {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (z : ℂ) :
    (lam : ℂ) ^ z = (rHat lam h0 h1 : ℂ) ↔
      ∃ m : ℤ, z = (Real.log (rHat lam h0 h1) : ℂ) / (Real.log lam : ℂ) +
        2 * (m : ℂ) * Real.pi * Complex.I / (Real.log lam : ℂ) := by
  have hr_pos := rHat_pos h0 h1
  have hlog_lam_ne : (Real.log lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_neg h0 h1).ne
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h0.ne'), ← Complex.ofReal_log h0.le,
    show (rHat lam h0 h1 : ℂ) = Complex.exp (Real.log (rHat lam h0 h1) : ℂ) by
      rw [Complex.ofReal_log hr_pos.le, Complex.exp_log (Complex.ofReal_ne_zero.mpr hr_pos.ne')],
    Complex.exp_eq_exp_iff_exists_int]
  exact exists_congr fun m ↦ ⟨fun h ↦ mul_left_cancel₀ hlog_lam_ne (by
    rw [h]; field_simp [hlog_lam_ne]), fun h ↦ by rw [h]; field_simp [hlog_lam_ne]⟩

private lemma riccati_ratFunc_props (c : ℂ) :
    let R : RatFunc ℂ := RatFunc.C c * RatFunc.X + RatFunc.X ^ 2
    (∀ u : ℂ, R.denom.eval u ≠ 0) ∧ R.eval (RingHom.id ℂ) 0 = 0 ∧
      (∀ w : ℂ, ValueDistribution.evalRatFunc R w = c * w + w ^ 2) ∧
      deriv (ValueDistribution.evalRatFunc R) 0 = c := by
  set R : RatFunc ℂ := RatFunc.C c * RatFunc.X + RatFunc.X ^ 2
  have hR : R =
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C c * Polynomial.X + Polynomial.X ^ 2) := by
    simp [R, map_add, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hnum : R.num = Polynomial.C c * Polynomial.X + Polynomial.X ^ 2 := by
    rw [hR, RatFunc.num_algebraMap]
  have hden : R.denom = 1 := by rw [hR, RatFunc.denom_algebraMap]
  have hev (w : ℂ) : ValueDistribution.evalRatFunc R w = c * w + w ^ 2 := by
    simp [ValueDistribution.evalRatFunc_def, hnum, hden]
  refine ⟨fun u ↦ by simp [hden], by simp [RatFunc.eval, hnum, hden], hev, ?_⟩
  have hd := ((hasDerivAt_id (0 : ℂ)).const_mul c).add (hasDerivAt_pow 2 (0 : ℂ))
  rw [show ValueDistribution.evalRatFunc R =
    ((fun y : ℂ ↦ c * id y) + (fun x : ℂ ↦ x ^ 2)) from funext hev, hd.deriv]; ring

private lemma norm_ofReal_cpow {b : ℝ} (hb0 : 0 < b) (z : ℂ) : ‖(b : ℂ) ^ z‖ = b ^ z.re := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb0.ne'),
    Complex.norm_exp, ← Complex.ofReal_log hb0.le, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ← Real.rpow_def_of_pos hb0]

private lemma tendsto_ofReal_cpow_nhdsWithin_zero {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    Tendsto (fun z : ℂ ↦ (b : ℂ) ^ z) (stripPosFilter 1) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun z ↦
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hb0.ne'))⟩
  rw [tendsto_zero_iff_norm_tendsto_zero, tendsto_stripPosFilter_iff]
  intro s hs; obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop_of_base_lt_one b (by linarith) hb1).eventually (gt_mem_nhds hε))
  refine ⟨max R 1, by positivity, fun z hz ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), norm_ofReal_cpow hb0]
  exact hR z.re (le_trans (le_max_left R 1) (mem_posStrip_iff.mp hz).1.le)

/-- Connection between `auto_lambdasmall` and `gSeries` (`HalburdKLM.tex:638-646`, `902-908`):
any analytic solution `y` on `posStrip ρ 1` of `y (z + 1) = lam * y z + y z ^ 2` with
`y z * lam ^ (-z) → g₁` along `stripPosFilter 1` equals `gSeries lam g₁ (lam ^ z)` on
`posStrip ρ' 1` for sufficiently large `ρ' ≥ ρ`. -/
theorem auto_lambdasmall_riccati_eq_gSeries {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (g₁ : ℂ) {ρ : ℝ} {y : ℂ → ℂ} (hy_an : AnalyticOnNhd ℂ y (posStrip ρ 1))
    (hy_eq : ∀ z ∈ posStrip ρ 1, y (z + 1) = (lam : ℂ) * y z + y z ^ 2)
    (hy_lim : Tendsto (fun z ↦ y z * (lam : ℂ) ^ (-z)) (stripPosFilter 1) (𝓝 g₁)) :
    ∃ ρ' ≥ ρ, ∀ z ∈ posStrip ρ' 1, y z = gSeries lam g₁ ((lam : ℂ) ^ z) := by
  let R : RatFunc ℂ := RatFunc.C (lam : ℂ) * RatFunc.X + RatFunc.X ^ 2
  obtain ⟨hden, hfix, hev, hder⟩ := riccati_ratFunc_props (lam : ℂ)
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  obtain ⟨ρ₀, _, _, _, _, _, hy₀_uniq⟩ := auto_lambdasmall R 0 (hden 0) hfix (by rwa [hder])
    (by rwa [hder, Complex.norm_real, Real.norm_of_nonneg h0.le]) g₁ 1 zero_lt_one
  obtain ⟨δ₁, hδ₁_pos, hδ₁_eq⟩ :=
    Metric.eventually_nhds_iff.mp (gSeries_functional_eq_nhds h0 h1 g₁)
  let R₁ : ℝ := min δ₁ (gSeriesR0 h0 h1 g₁ : ℝ)
  have hR₁_pos : 0 < R₁ := lt_min hδ₁_pos (NNReal.coe_pos.mpr (gSeriesR0_pos h0 h1 g₁))
  obtain ⟨ρ₂, hρ₂⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop_of_base_lt_one lam (by linarith) h1).eventually (gt_mem_nhds hR₁_pos))
  let ρ' : ℝ := max (max ρ ρ₀) ρ₂
  have hpow_lt : ∀ z ∈ posStrip ρ' 1, ‖(lam : ℂ) ^ z‖ < R₁ := fun z hz ↦ by
    rw [norm_ofReal_cpow h0]
    exact hρ₂ z.re ((le_max_right _ _).trans (mem_posStrip_iff.mp hz).1.le)
  let y₂ : ℂ → ℂ := fun z ↦ gSeries lam g₁ ((lam : ℂ) ^ z)
  have heq1 := hy₀_uniq ρ' y (le_trans (le_max_right _ _) (le_max_left _ _))
    (hy_an.mono (posStrip_mono (le_trans (le_max_left _ _) (le_max_left _ _)) le_rfl))
    (fun z hz ↦ ⟨hden _, by rw [hev]; exact hy_eq z (posStrip_mono (le_trans (le_max_left _ _)
      (le_max_left _ _)) le_rfl hz)⟩) (by rw [hder]; simpa using hy_lim)
  have heq2 := hy₀_uniq ρ' y₂ (le_trans (le_max_right _ _) (le_max_left _ _))
    (fun z hz ↦ ((gSeries_hasFPowerSeriesOnBall h0 h1 g₁).analyticAt_of_mem
      (mem_eball_of_norm_lt ((hpow_lt z hz).trans_le (min_le_right _ _)))).comp
      (analyticAt_const.cpow analyticAt_id (Complex.mem_slitPlane_iff.mpr (Or.inl h0))))
    (fun z hz ↦ ⟨hden _, by
      dsimp only [y₂]
      rw [hev, Complex.cpow_add _ _ hlam0, Complex.cpow_one, mul_comm _ (lam : ℂ)]
      exact hδ₁_eq (by rw [dist_zero_right]; exact (hpow_lt z hz).trans_le (min_le_left _ _))⟩)
    (by
      have hslope : Tendsto (fun w : ℂ ↦ gSeries lam g₁ w / w) (𝓝[≠] 0) (𝓝 g₁) := by
        have hd := (hasFPowerSeriesAt_gSeries_zero h0 h1 g₁).hasDerivAt
        simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
          slope_def_field, gSeries_zero, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero
      rw [hder]; refine (hslope.comp (tendsto_ofReal_cpow_nhdsWithin_zero h0 h1)).congr' ?_
      exact Eventually.of_forall fun z ↦ by simp [y₂, div_eq_mul_inv, Complex.cpow_neg])
  exact ⟨ρ', le_trans (le_max_left _ _) (le_max_left _ _), fun z hz ↦ by rw [heq1 hz, ← heq2 hz]⟩

/-- `w ^ N` uniqueness (`HalburdKLM.tex:902-908`): if `0 < lam < 1`, `N ≥ 1`, `b > 0` satisfies
`b ^ N = lam`, and `G` is analytic at `0` solving `G (b * w) = lam * G w + G w ^ 2` near `0` with
`G w - g₁ * w ^ N = O(w ^ (N + 1))` as `w → 0`, then `G w = gSeries lam g₁ (w ^ N)` near `0`. -/
theorem gSeries_pow_unique {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb0 : 0 < b) (hb : b ^ N = lam)
    (g₁ : ℂ) {G : ℂ → ℂ} (hG_an : AnalyticAt ℂ G 0)
    (hG_eq : ∀ᶠ w in 𝓝 (0 : ℂ), G ((b : ℂ) * w) = (lam : ℂ) * G w + G w ^ 2)
    (hG_asymp : (fun w ↦ G w - g₁ * w ^ N) =O[𝓝 0] (fun w ↦ w ^ (N + 1))) :
    ∀ᶠ w in 𝓝 (0 : ℂ), G w = gSeries lam g₁ (w ^ N) := by
  have hb1 : b < 1 := by by_contra hle; push Not at hle; linarith [one_le_pow₀ hle (n := N)]
  obtain ⟨δ₁, hδ₁_pos, hG_an_ball⟩ := Metric.eventually_nhds_iff.mp hG_an.eventually_analyticAt
  obtain ⟨δ₂, hδ₂_pos, hG_eq_ball⟩ := Metric.eventually_nhds_iff.mp hG_eq
  obtain ⟨ρ, hρ⟩ := eventually_atTop.mp ((tendsto_rpow_atTop_of_base_lt_one b (by linarith)
    hb1).eventually (gt_mem_nhds (lt_min hδ₁_pos hδ₂_pos)))
  have hpow_ball (z : ℂ) (hz : z ∈ posStrip ρ 1) : ‖(b : ℂ) ^ z‖ < min δ₁ δ₂ := by
    rw [norm_ofReal_cpow hb0]; exact hρ z.re (mem_posStrip_iff.mp hz).1.le
  let y : ℂ → ℂ := fun z ↦ G ((b : ℂ) ^ z)
  have hpow_N (z : ℂ) : ((b : ℂ) ^ z) ^ N = (lam : ℂ) ^ z := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb0.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h0.ne'),
      ← Complex.ofReal_log hb0.le, ← Complex.ofReal_log h0.le, ← Complex.exp_nat_mul, ← hb,
      Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]; congr 1; ring
  have hy_lim : Tendsto (fun z ↦ y z * (lam : ℂ) ^ (-z)) (stripPosFilter 1) (𝓝 g₁) := by
    have hdiv_lim : Tendsto (fun w : ℂ ↦ G w / w ^ N) (𝓝[≠] 0) (𝓝 g₁) := by
      obtain ⟨C, hC⟩ := hG_asymp.bound
      have h0_lim : Tendsto (fun w : ℂ ↦ (G w - g₁ * w ^ N) / w ^ N) (𝓝[≠] 0) (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
            simpa using tendsto_const_nhds.mul
              (tendsto_norm_zero.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) :
            Tendsto (fun w : ℂ ↦ C * ‖w‖) (𝓝[≠] 0) (𝓝 0)))
        filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with w hw_bd hw_ne
        rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hw_ne) N)]
        rw [norm_pow, pow_succ] at hw_bd; linarith
      rw [show g₁ = g₁ + 0 by ring]; refine (tendsto_const_nhds.add h0_lim).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw_ne
      have hw0 : w ^ N ≠ 0 := pow_ne_zero N hw_ne; field_simp [hw0]; ring
    refine (hdiv_lim.comp (tendsto_ofReal_cpow_nhdsWithin_zero hb0 hb1)).congr' ?_
    exact Eventually.of_forall fun z ↦ by
      dsimp only [Function.comp_def, y]; rw [hpow_N z, div_eq_mul_inv, Complex.cpow_neg]
  obtain ⟨ρ', _, heq⟩ := auto_lambdasmall_riccati_eq_gSeries h0 h1 g₁
    (fun z hz ↦ (hG_an_ball (Metric.mem_ball.mpr (by
      rw [dist_zero_right]; exact (hpow_ball z hz).trans_le (min_le_left _ _)))).comp
      (analyticAt_const.cpow analyticAt_id (Complex.mem_slitPlane_iff.mpr (Or.inl hb0))))
    (fun z hz ↦ by
      change G ((b : ℂ) ^ (z + 1)) = (lam : ℂ) * G ((b : ℂ) ^ z) + G ((b : ℂ) ^ z) ^ 2
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hb0.ne'), Complex.cpow_one,
        mul_comm _ (b : ℂ)]
      exact hG_eq_ball (Metric.mem_ball.mpr (by
        rw [dist_zero_right]; exact (hpow_ball z hz).trans_le (min_le_right _ _)))) hy_lim
  refine (hG_an.frequently_eq_iff_eventually_eq
    ((analyticAt_gSeries_zero h0 h1 g₁).comp_of_eq (analyticAt_id.pow N)
      (by simp [Nat.ne_of_gt hN]))).mp ?_
  rw [Filter.frequently_iff]; intro U hU
  obtain ⟨ε, hε, hball_U⟩ := (nhdsWithin_hasBasis Metric.nhds_basis_ball {0}ᶜ).mem_iff.mp hU
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop_of_base_lt_one b (by linarith) hb1).eventually (gt_mem_nhds hε))
  let t : ℝ := max (ρ' + 1) T; have ht_pos : 0 < b ^ t := Real.rpow_pos_of_pos hb0 t
  refine ⟨((b ^ t : ℝ) : ℂ), hball_U ⟨by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact hT t (le_max_right _ _), Complex.ofReal_ne_zero.mpr ht_pos.ne'⟩, ?_⟩
  have hbt_c : ((b ^ t : ℝ) : ℂ) = (b : ℂ) ^ (t : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb0.ne'),
      ← Complex.ofReal_log hb0.le, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      ← Real.rpow_def_of_pos hb0]
  dsimp only [Function.comp_def, Pi.pow_apply, id_eq]
  rw [hbt_c, hpow_N (t : ℂ)]
  exact heq (t : ℂ) (by
    rw [mem_posStrip_iff, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
    exact ⟨by linarith [le_max_left (ρ' + 1) T], zero_lt_one⟩)

end PreimageAndPowerUniqueness

end Papers.arxiv_2502_03955
