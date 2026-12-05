module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Zhi Fu, Vadim Kaloshin,
   Zhiqiang Li, Carlangelo Liverani, "Normal distribution of Lyapunov exponents of periodic
   orbits for expanding circle maps", arXiv:2511.15662, https://arxiv.org/abs/2511.15662.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15662.Defs
public import Papers.arxiv_2511_15662.Partition
public import Papers.arxiv_2511_15662.Average
public import Papers.arxiv_2511_15662.Variance
public import PaperLib.Dynamics.Circle.ExpandingRigidity
public import PaperLib.Dynamics.Circle.TwistedTransferOperator
public import PaperLib.Dynamics.Circle.TwistedSpectralDecomp
public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic Function Estimates for Periodic Lyapunov Exponents

Section 5 (`\label{Eq:Psi}` through `I_1 + I_2`) of `Normal_distribution_final.tex`
(`arXiv:2511.15662`): quadratic Taylor approximation `Eq:Psi` of the empirical characteristic
function $\Psi_n(\lambda)$ near $\lambda = 0$, the near-zero Berry--Esseen integral $I_1 =
\mathcal{O}(n^{-3/2})$ (`Eq:Near0`), the twisted-transfer-operator fiber approximation
`Eq:E`, the spectral-perturbation integral bound $I_2 = \mathcal{O}(n^{-1/4})$, and the combined
truncated integral bound $\int_0^{\varepsilon n^{1/4}} \zeta^{-1}\mathcal{E}(\zeta)\,d\zeta =
\mathcal{O}(n^{-1/4})$.

## Main declarations

- `Papers.arxiv_2511_15662.norm_twistedEigenvalue_hHat_sub_quadratic_le`: identification of the
  Green--Kubo quadratic coefficient of `twistedEigenvalue f (hHat f) t` with `(sigma f) ^ 2`.
- `Papers.arxiv_2511_15662.norm_empiricalCharFun_sub_quadratic_le`: quadratic approximation
  `Eq:Psi` of $\Psi_n(\lambda)$.
- `Papers.arxiv_2511_15662.integrableOn_charFunError_div_Ioc`,
  `Papers.arxiv_2511_15662.integral_Ioc_charFunError_div_near_zero_le`: integrability on
  `(0, T]` and near-zero estimate `Eq:Near0` ($I_1 = \mathcal{O}(n^{-3/2})$).
- `Papers.arxiv_2511_15662.norm_empiricalCharFun_sub_twistedTransferOp_le`,
  `Papers.arxiv_2511_15662.charFunError_le_twistedTransferOp_add`: twisted transfer-operator
  approximation `Eq:E`.
- `Papers.arxiv_2511_15662.exists_cutoff_integral_Ioc_charFunError_div_far_le`,
  `Papers.arxiv_2511_15662.exists_cutoff_integral_charFunError_div_le`: spectral tail
  estimate $I_2 = \mathcal{O}(n^{-1/4})$ and full cutoff integral bound over
  $(0, \varepsilon n^{1/4}]$.

## Source correspondence

- `Normal_distribution_final.tex` (`arXiv:2511.15662`):
  - Section 5: `norm_empiricalCharFun_sub_quadratic_le`.
  - Section 5: `integrableOn_charFunError_div_Ioc`,
    `integral_Ioc_charFunError_div_near_zero_le`.
  - Section 5: `norm_empiricalCharFun_sub_twistedTransferOp_le`,
    `charFunError_le_twistedTransferOp_add`.
  - Section 5 (spectral expansion and $I_2$, lines 1247–1289):
    `norm_twistedEigenvalue_hHat_sub_quadratic_le`,
    `exists_cutoff_integral_Ioc_charFunError_div_far_le`,
    `exists_cutoff_integral_charFunError_div_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15662

open Dynamics Filter Function MeasureTheory Set
open scoped Topology

section Helpers

private lemma abs_exp_neg_sub_one_sub_neg_le {y : ℝ} (hy : 0 ≤ y) :
    |Real.exp (-y) - (1 - y)| ≤ y ^ 2 / 2 := by
  have h1 : 1 - y ≤ Real.exp (-y) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-y)
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t) - t ^ 2 / 2
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-Real.exp (-t) + 1 - t) t := fun t ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      ((hasDerivAt_id t).neg).exp
    have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by norm_num)
    have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (t ^ 1 * 2 / 2) t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 2)
    exact ((hd1.sub hd2).sub hd3).congr_deriv (by ring)
  have hg_antitone : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) fun t _ ↦ ?_
    have hexp := Real.add_one_le_exp (-t)
    linarith
  have hg_le : g y ≤ g 0 := hg_antitone (le_refl (0 : ℝ)) hy hy
  dsimp only [g] at hg_le
  simp only [neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at hg_le
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith

private lemma norm_pow_sub_pow_le {a b : ℂ} {M : ℝ} (hM : 0 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ∀ n : ℕ, 1 ≤ n → ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * M ^ (n - 1) * ‖a - b‖
  | 0, hn => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := norm_pow_sub_pow_le hM ha hb (n + 1) (by omega)
    have hsplit : a ^ (n + 2) - b ^ (n + 2) =
        a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1) := by ring
    rw [hsplit]
    have h1 : ‖a * (a ^ (n + 1) - b ^ (n + 1))‖ ≤ M * (((n + 1 : ℕ) : ℝ) * M ^ n * ‖a - b‖) := by
      rw [norm_mul]
      exact mul_le_mul ha (by simpa using ih) (norm_nonneg _) hM
    have h2 : ‖(a - b) * b ^ (n + 1)‖ ≤ ‖a - b‖ * M ^ (n + 1) := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb (n + 1)) (norm_nonneg _)
    calc ‖a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1)‖
        ≤ ‖a * (a ^ (n + 1) - b ^ (n + 1))‖ + ‖(a - b) * b ^ (n + 1)‖ := norm_add_le _ _
      _ ≤ M * (((n + 1 : ℕ) : ℝ) * M ^ n * ‖a - b‖) + ‖a - b‖ * M ^ (n + 1) := add_le_add h1 h2
      _ = ((n + 2 : ℕ) : ℝ) * M ^ ((n + 2) - 1) * ‖a - b‖ := by
          rw [show (n + 2) - 1 = n + 1 from rfl, pow_succ M n]
          push_cast
          ring

private lemma nat_mul_inv_deg_pow_sq_le_inv {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * ((expandingDeg f : ℝ)⁻¹ ^ n) ^ 2 ≤ (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnat : n ≤ expandingDeg f ^ n :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hf.two_le_expandingDeg n)
  have hinv_le : (expandingDeg f : ℝ)⁻¹ ^ n ≤ (n : ℝ)⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ hn_pos (by exact_mod_cast hnat)
  calc (n : ℝ) * ((expandingDeg f : ℝ)⁻¹ ^ n) ^ 2
      ≤ (n : ℝ) * ((n : ℝ)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv_le 2) hn_pos.le
    _ = (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']

private lemma rpow_three_halves_eq_sqrt_mul {n : ℕ} :
    (n : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt n * (n : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  conv_rhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_add' (Nat.cast_nonneg n) (by norm_num)]
  congr 1
  norm_num

private lemma rpow_neg_three_halves_eq {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(3 / 2 : ℝ)) = (Real.sqrt n * (n : ℝ))⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Real.rpow_neg hn_pos.le, rpow_three_halves_eq_sqrt_mul]

private lemma inv_deg_pow_le_inv_char {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) :
    (expandingDeg f : ℝ)⁻¹ ^ n ≤ (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnat : n ≤ expandingDeg f ^ n :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hf.two_le_expandingDeg n)
  rw [inv_pow]
  exact inv_anti₀ hn_pos (by exact_mod_cast hnat)

private lemma two_le_expandingDeg_pow_char {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ≤ (expandingDeg f : ℝ) ^ n := by
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
    _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    _ ≤ (expandingDeg f : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) hK2 n

private lemma sum_range_inv_pow_sub_le {lam : ℝ} (hlam : 1 < lam) (n : ℕ) :
    ∑ k ∈ Finset.range n, lam⁻¹ ^ (n - k) ≤ (lam - 1)⁻¹ := by
  have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr (zero_lt_one.trans hlam)
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  have hsum_eq : ∑ k ∈ Finset.range n, lam⁻¹ ^ (n - k) =
      ∑ m ∈ Finset.range n, lam⁻¹ ^ (m + 1) := by
    refine Finset.sum_bij' (fun k _ ↦ n - 1 - k) (fun m _ ↦ n - 1 - m)
      (fun k hk ↦ ?_) (fun m hm ↦ ?_) (fun k hk ↦ ?_) (fun m hm ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_range] at hk ⊢; omega
    · rw [Finset.mem_range] at hm ⊢; omega
    · rw [Finset.mem_range] at hk; omega
    · rw [Finset.mem_range] at hm; omega
    · rw [Finset.mem_range] at hk
      rw [show n - 1 - k + 1 = n - k by omega]
  rw [hsum_eq]
  simp_rw [pow_succ']
  rw [← Finset.mul_sum]
  have hgeom : ∑ m ∈ Finset.range n, lam⁻¹ ^ m ≤ (1 - lam⁻¹)⁻¹ :=
    (summable_geometric_of_lt_one hinv_pos.le hinv_lt).sum_le_tsum (Finset.range n)
      (fun _ _ ↦ pow_nonneg hinv_pos.le _) |>.trans_eq
      (tsum_geometric_of_lt_one hinv_pos.le hinv_lt)
  have hid : lam⁻¹ * (1 - lam⁻¹)⁻¹ = (lam - 1)⁻¹ := by
    field_simp [(zero_lt_one.trans hlam).ne', (sub_pos.mpr hlam).ne']
  exact (mul_le_mul_of_nonneg_left hgeom hinv_pos.le).trans_eq hid

private lemma bounded_nat_pow_two_mul_decay {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, (n : ℝ) ^ 2 * r ^ n ≤ M := by
  have htend := tendsto_pow_const_mul_const_pow_of_lt_one 2 hr0 hr1
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  let M₀ : ℝ := ∑ k ∈ Finset.range N, (k : ℝ) ^ 2 * r ^ k
  refine ⟨max M₀ 1 + 1, by positivity, fun n ↦ ?_⟩
  rcases lt_or_ge n N with hlt | hge
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hlt
    have hle : (n : ℝ) ^ 2 * r ^ n ≤ M₀ :=
      Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ) ^ 2 * r ^ k)
        (fun k _ ↦ by positivity) hmem
    linarith [le_max_left M₀ 1]
  · have hbd := hN n hge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbd
    linarith [le_max_right M₀ 1]

end Helpers

section TwistedEigenvalueGreenKubo

private lemma sigma_sq_eq_greenKubo_series {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) :
    (sigma f) ^ 2 =
      ∫ p : UnitAddCircle, ((hHat f).toCircle p) ^ 2 ∂(expandingCircleMME f) +
        2 * ∑' j : ℕ, ∫ p : UnitAddCircle,
          (hHat f).toCircle p * (hHat f).toCircle (f^[j + 1] p) ∂(expandingCircleMME f) := by
  rw [sigma_sq, sigmaSq_eq_circleAsymptoticVariance, circleAsymptoticVariance_def,
    dite_eq_left_of_eq_true (eq_true hf)]
  dsimp only
  rw [← hHat_eq_circleLogDeriv_sub_proj hf]

/-- Green--Kubo quadratic asymptotic expansion of `twistedEigenvalue f (hHat f) t` with exact
quadratic coefficient `-(sigma f) ^ 2 / 2`. -/
theorem norm_twistedEigenvalue_hHat_sub_quadratic_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) :
    ∃ C > 0, ∀ t : ℝ, |t| ≤ twistedPerturbRadius f (hHat f) →
      ‖twistedEigenvalue f (hHat f) t -
          (1 - (((sigma f : ℂ) ^ 2) * (t : ℂ) ^ 2 / 2))‖ ≤
        C * |t| ^ 3 := by
  obtain ⟨C, hC_pos, hbd⟩ := norm_twistedEigenvalue_sub_quadratic_le hf (integral_hHat_eq_zero f)
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  have h := hbd t ht
  rwa [← sigma_sq_eq_greenKubo_series hf, Complex.ofReal_pow] at h

end TwistedEigenvalueGreenKubo

section NearZeroAndEqPsi

/-- Quadratic Taylor approximation (`Eq:Psi`) of `empiricalCharFun f (sigma f) n lam` for all
$n \ge 1$ and $\lambda \in \mathbb{R}$. -/
theorem norm_empiricalCharFun_sub_quadratic_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (hσ : 0 < sigma f) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ lam : ℝ,
      ‖empiricalCharFun f (sigma f) n lam - (1 - (lam : ℂ) ^ 2 / 2)‖ ≤
        C * (|lam| * Real.sqrt n * (expandingDeg f : ℝ)⁻¹ ^ n +
          |lam| ^ 2 * (n : ℝ)⁻¹ + |lam| ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hE⟩ := abs_periodicExpectation_centered_le hf
  obtain ⟨C₂, hC₂_pos, hV⟩ := abs_scaledVariance_sub_sq_le hf
  let σ : ℝ := sigma f
  let M : ℝ := C₁ / σ + (C₂ + C₁ ^ 2) / (2 * σ ^ 2) + ‖hHat f‖ ^ 3 / (6 * σ ^ 3) + 1
  refine ⟨M, by positivity, fun {n} hn lam ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hfin := periodicFixPts_finite hf hn
  have hne : (periodicFixPts f n).Nonempty := periodicFixPts_nonempty hf
  have hcard_pos : 0 < hfin.toFinset.card := Finset.card_pos.mpr (hfin.toFinset_nonempty.mpr hne)
  have hcard_real_pos : (0 : ℝ) < (hfin.toFinset.card : ℝ) := by exact_mod_cast hcard_pos
  let u : UnitAddCircle → ℝ := fun p ↦ lam * (scaledPeriodicLyapunov f n p / σ)
  have hS_bound : ∀ p : UnitAddCircle,
      |scaledPeriodicLyapunov f n p| ≤ Real.sqrt n * ‖hHat f‖ := fun p ↦ by
    rw [scaledPeriodicLyapunov_eq_sum_hHat hf hn p, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
    have hsum_le : |∑ k ∈ Finset.range n, (hHat f).toCircle (f^[k] p)| ≤ (n : ℝ) * ‖hHat f‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.range n, |(hHat f).toCircle (f^[k] p)|
          ≤ ∑ _k ∈ Finset.range n, ‖hHat f‖ :=
            Finset.sum_le_sum fun k _ ↦ (hHat f).abs_toCircle_le_norm (f^[k] p)
        _ = (n : ℝ) * ‖hHat f‖ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (Real.sqrt n)⁻¹ * |∑ k ∈ Finset.range n, (hHat f).toCircle (f^[k] p)|
        ≤ (Real.sqrt n)⁻¹ * ((n : ℝ) * ‖hHat f‖) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hsqrt_pos.le)
      _ = (Real.sqrt n)⁻¹ * ((Real.sqrt n * Real.sqrt n) * ‖hHat f‖) := by
          rw [Real.mul_self_sqrt hn_pos.le]
      _ = Real.sqrt n * ‖hHat f‖ := by field_simp [hsqrt_pos.ne']
  have hu_bound : ∀ p : UnitAddCircle, |u p| ≤ |lam| * Real.sqrt n * ‖hHat f‖ / σ := fun p ↦ by
    dsimp only [u]
    rw [abs_mul, abs_div, abs_of_pos hσ]
    have hmul := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hS_bound p) hσ.le) (abs_nonneg lam)
    exact hmul.trans_eq (by ring)
  have hpoly_sum :
      ((hfin.toFinset.card : ℂ))⁻¹ *
          ∑ p ∈ hfin.toFinset,
            (1 + Complex.I * (u p : ℂ) + (Complex.I * (u p : ℂ)) ^ 2 / 2) =
        1 + Complex.I * (lam : ℂ) / (σ : ℂ) *
              ((Real.sqrt n * periodicExpectation f n (fun y ↦ y - chiBar f) : ℝ) : ℂ) -
            (lam : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2) *
              ((periodicExpectation f n (fun y ↦ (Real.sqrt n * (y - chiBar f)) ^ 2) : ℝ) : ℂ) := by
    have hm1 : periodicExpectation f n (fun y ↦ y - chiBar f) =
        (hfin.toFinset.card : ℝ)⁻¹ *
          ∑ p ∈ hfin.toFinset, centeredPeriodicLyapunov f n p := by
      rw [periodicExpectation_eq_sum hfin hne]
      simp_rw [centeredPeriodicLyapunov_apply]
    have hm2 : periodicExpectation f n (fun y ↦ (Real.sqrt n * (y - chiBar f)) ^ 2) =
        (hfin.toFinset.card : ℝ)⁻¹ *
          ∑ p ∈ hfin.toFinset, (scaledPeriodicLyapunov f n p) ^ 2 := by
      rw [periodicExpectation_eq_sum hfin hne]
      simp_rw [scaledPeriodicLyapunov_apply, centeredPeriodicLyapunov_apply]
    have hcard_c : (hfin.toFinset.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    have hterm_simp : ∀ p : UnitAddCircle,
        (1 : ℂ) + Complex.I * (u p : ℂ) + (Complex.I * (u p : ℂ)) ^ 2 / 2 =
          1 + (Complex.I * (lam : ℂ) / (σ : ℂ) * (Real.sqrt n : ℂ)) *
              (centeredPeriodicLyapunov f n p : ℂ) -
            ((lam : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) *
              ((scaledPeriodicLyapunov f n p : ℂ) ^ 2) := fun p ↦ by
      dsimp only [u]
      rw [scaledPeriodicLyapunov_apply]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [Finset.sum_congr rfl fun p _ ↦ hterm_simp p]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      mul_sub, mul_add, ← mul_assoc _ (hfin.toFinset.card : ℂ),
      inv_mul_cancel₀ hcard_c, one_mul, hm1, hm2]
    push_cast
    ring
  have htail_bound :
      ‖empiricalCharFun f σ n lam -
          ((hfin.toFinset.card : ℂ))⁻¹ *
            ∑ p ∈ hfin.toFinset,
              (1 + Complex.I * (u p : ℂ) + (Complex.I * (u p : ℂ)) ^ 2 / 2)‖ ≤
        ‖hHat f‖ ^ 3 / (6 * σ ^ 3) * (|lam| ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ)) := by
    rw [empiricalCharFun_eq_sum σ hfin hne lam, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul,
      norm_inv, Complex.norm_natCast]
    have hsum_le :
        ‖∑ p ∈ hfin.toFinset,
            (Complex.exp (Complex.I * (lam : ℂ) *
                ((scaledPeriodicLyapunov f n p : ℂ) / (σ : ℂ))) -
              (1 + Complex.I * (u p : ℂ) + (Complex.I * (u p : ℂ)) ^ 2 / 2))‖ ≤
          ∑ _p ∈ hfin.toFinset,
            (|lam| * Real.sqrt n * ‖hHat f‖ / σ) ^ 3 / 6 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      have harg : Complex.I * (lam : ℂ) * ((scaledPeriodicLyapunov f n p : ℂ) / (σ : ℂ)) =
          Complex.I * (u p : ℂ) := by
        dsimp only [u]
        push_cast
        ring
      have hsum2 : (∑ k ∈ Finset.range 3, (Complex.I * (u p : ℂ)) ^ k / (k.factorial : ℂ)) =
          1 + Complex.I * (u p : ℂ) + (Complex.I * (u p : ℂ)) ^ 2 / 2 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        norm_num
      rw [harg, ← hsum2]
      refine (ProbabilityTheory.norm_exp_I_mul_sub_sum_range_le 2 (u p)).trans ?_
      have h3 := pow_le_pow_left₀ (abs_nonneg (u p)) (hu_bound p) 3
      norm_num at h3 ⊢
      exact div_le_div_of_nonneg_right h3 (by norm_num)
    have havg : (hfin.toFinset.card : ℝ)⁻¹ *
        ∑ _p ∈ hfin.toFinset, (|lam| * Real.sqrt n * ‖hHat f‖ / σ) ^ 3 / 6 =
        ‖hHat f‖ ^ 3 / (6 * σ ^ 3) * (|lam| ^ 3 * (Real.sqrt n) ^ 3) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_real_pos.ne', one_mul]
      ring
    calc (hfin.toFinset.card : ℝ)⁻¹ *
          ‖∑ p ∈ hfin.toFinset,
              (Complex.exp (Complex.I * (lam : ℂ) *
                  ((scaledPeriodicLyapunov f n p : ℂ) / (σ : ℂ))) -
                (1 + Complex.I * (u p : ℂ) + (Complex.I * (u p : ℂ)) ^ 2 / 2))‖
        ≤ (hfin.toFinset.card : ℝ)⁻¹ *
            ∑ _p ∈ hfin.toFinset, (|lam| * Real.sqrt n * ‖hHat f‖ / σ) ^ 3 / 6 :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_real_pos.le)
      _ = ‖hHat f‖ ^ 3 / (6 * σ ^ 3) * (|lam| ^ 3 * (Real.sqrt n) ^ 3) := havg
      _ = ‖hHat f‖ ^ 3 / (6 * σ ^ 3) *
            (|lam| ^ 3 * (Real.sqrt n * (Real.sqrt n * Real.sqrt n))) := by ring
      _ = ‖hHat f‖ ^ 3 / (6 * σ ^ 3) * (|lam| ^ 3 * (Real.sqrt n * (n : ℝ))) := by
          rw [Real.mul_self_sqrt hn_pos.le]
      _ = ‖hHat f‖ ^ 3 / (6 * σ ^ 3) * (|lam| ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [rpow_three_halves_eq_sqrt_mul]
  have hm1_bound :
      ‖Complex.I * (lam : ℂ) / (σ : ℂ) *
          ((Real.sqrt n * periodicExpectation f n (fun y ↦ y - chiBar f) : ℝ) : ℂ)‖ ≤
        (C₁ / σ) * (|lam| * Real.sqrt n * (expandingDeg f : ℝ)⁻¹ ^ n) := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hσ,
      abs_mul, abs_of_nonneg hsqrt_pos.le]
    calc |lam| / sigma f * (Real.sqrt n * |periodicExpectation f n (fun y ↦ y - chiBar f)|)
        ≤ |lam| / σ * (Real.sqrt n * (C₁ * (expandingDeg f : ℝ)⁻¹ ^ n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hE hn) hsqrt_pos.le)
            (div_nonneg (abs_nonneg lam) hσ.le)
      _ = (C₁ / σ) * (|lam| * Real.sqrt n * (expandingDeg f : ℝ)⁻¹ ^ n) := by ring
  have hm2_bound :
      ‖(lam : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2) *
          ((periodicExpectation f n (fun y ↦ (Real.sqrt n * (y - chiBar f)) ^ 2) : ℝ) : ℂ) -
          (lam : ℂ) ^ 2 / 2‖ ≤
        ((C₂ + C₁ ^ 2) / (2 * σ ^ 2)) * (|lam| ^ 2 * (n : ℝ)⁻¹) := by
    have hvar_eq :
        periodicExpectation f n (fun y ↦ (Real.sqrt n * (y - chiBar f)) ^ 2) - σ ^ 2 =
          (periodicExpectation f n (fun x ↦ (Real.sqrt n * (x - chiBar f) -
            periodicExpectation f n (fun y ↦ Real.sqrt n * (y - chiBar f))) ^ 2) - σ ^ 2) +
            (n : ℝ) * (periodicExpectation f n (fun y ↦ y - chiBar f)) ^ 2 := by
      have hprob := isProbabilityMeasure_periodicMeasure hfin hne
      have hm_scale : periodicExpectation f n (fun y ↦ Real.sqrt n * (y - chiBar f)) =
          Real.sqrt n * periodicExpectation f n (fun y ↦ y - chiBar f) := by
        rw [periodicExpectation_apply, periodicExpectation_apply, integral_const_mul]
      have hsub_sq :
          periodicExpectation f n (fun x ↦ (Real.sqrt n * (x - chiBar f) -
            periodicExpectation f n (fun y ↦ Real.sqrt n * (y - chiBar f))) ^ 2) =
            periodicExpectation f n (fun y ↦ (Real.sqrt n * (y - chiBar f)) ^ 2) -
              (n : ℝ) * (periodicExpectation f n (fun y ↦ y - chiBar f)) ^ 2 := by
        set m := periodicExpectation f n (fun y ↦ Real.sqrt n * (y - chiBar f))
        have hfun : (fun x : ℝ ↦ (Real.sqrt n * (x - chiBar f) - m) ^ 2) =
            fun x : ℝ ↦ (Real.sqrt n * (x - chiBar f)) ^ 2 -
              (2 * m) * (Real.sqrt n * (x - chiBar f)) + m ^ 2 := funext fun x ↦ by ring
        have hi1 : Integrable (fun x : ℝ ↦ (Real.sqrt n * (x - chiBar f)) ^ 2)
            (periodicMeasure f n) := integrable_periodicMeasure f n _
        have hi2 : Integrable (fun x : ℝ ↦ (2 * m) * (Real.sqrt n * (x - chiBar f)))
            (periodicMeasure f n) := integrable_periodicMeasure f n _
        rw [periodicExpectation_apply, hfun,
          integral_add (f := fun x : ℝ ↦
              (Real.sqrt n * (x - chiBar f)) ^ 2 - (2 * m) * (Real.sqrt n * (x - chiBar f)))
            (g := fun _ : ℝ ↦ m ^ 2) (hi1.sub hi2) (integrable_const _),
          integral_sub hi1 hi2, integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
          one_mul, ← periodicExpectation_apply, ← periodicExpectation_apply]
        have hm_sq : m ^ 2 = (n : ℝ) * (periodicExpectation f n (fun y ↦ y - chiBar f)) ^ 2 := by
          rw [hm_scale, mul_pow, Real.sq_sqrt hn_pos.le]
        change periodicExpectation f n (fun y ↦ (Real.sqrt n * (y - chiBar f)) ^ 2) - 2 * m * m +
            m ^ 2 = _
        rw [show periodicExpectation f n (fun y ↦ (Real.sqrt n * (y - chiBar f)) ^ 2) -
            2 * m * m + m ^ 2 =
            periodicExpectation f n (fun y ↦ (Real.sqrt n * (y - chiBar f)) ^ 2) - m ^ 2 by ring,
          hm_sq]
      linarith
    have hmean_sq : (n : ℝ) * (periodicExpectation f n (fun y ↦ y - chiBar f)) ^ 2 ≤
        C₁ ^ 2 * (n : ℝ)⁻¹ := by
      have hpow2 : (periodicExpectation f n (fun y ↦ y - chiBar f)) ^ 2 ≤
          (C₁ * (expandingDeg f : ℝ)⁻¹ ^ n) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hE hn) 2
      have hmul := mul_le_mul_of_nonneg_left hpow2 hn_pos.le
      rw [mul_pow, ← mul_assoc, mul_comm (n : ℝ) (C₁ ^ 2), mul_assoc] at hmul
      exact hmul.trans
        (mul_le_mul_of_nonneg_left (nat_mul_inv_deg_pow_sq_le_inv hf hn) (sq_nonneg C₁))
    have hvar_diff :
        |periodicExpectation f n (fun y ↦ (Real.sqrt n * (y - chiBar f)) ^ 2) - σ ^ 2| ≤
          (C₂ + C₁ ^ 2) * (n : ℝ)⁻¹ := by
      rw [hvar_eq]
      refine (abs_add_le _ _).trans ?_
      have hV' := (hV hn).trans_eq (div_eq_mul_inv C₂ n)
      rw [abs_of_nonneg (mul_nonneg hn_pos.le (sq_nonneg _))]
      linarith
    have hrew :
        (lam : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2) *
            ((periodicExpectation f n (fun y ↦ (Real.sqrt n * (y - chiBar f)) ^ 2) : ℝ) : ℂ) -
          (lam : ℂ) ^ 2 / 2 =
          (lam : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2) *
            ((periodicExpectation f n (fun y ↦ (Real.sqrt n * (y - chiBar f)) ^ 2) - σ ^ 2 : ℝ) :
              ℂ) := by
      have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
      push_cast
      field_simp [hσc]
    have hσ' : 0 < σ := hσ
    rw [hrew]
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hσ']
    exact (mul_le_mul_of_nonneg_left hvar_diff (by positivity)).trans_eq (by ring)
  have hsplit :
      empiricalCharFun f σ n lam - (1 - (lam : ℂ) ^ 2 / 2) =
        (empiricalCharFun f σ n lam - ((hfin.toFinset.card : ℂ))⁻¹ * ∑ p ∈ hfin.toFinset,
            (1 + Complex.I * (u p : ℂ) + (Complex.I * (u p : ℂ)) ^ 2 / 2)) +
          Complex.I * (lam : ℂ) / (σ : ℂ) *
              ((Real.sqrt n * periodicExpectation f n (fun y ↦ y - chiBar f) : ℝ) : ℂ) -
            ((lam : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2) *
              ((periodicExpectation f n (fun y ↦ (Real.sqrt n * (y - chiBar f)) ^ 2) : ℝ) : ℂ) -
              (lam : ℂ) ^ 2 / 2) := by
    rw [hpoly_sum]
    ring
  rw [hsplit]
  have h1 : 0 ≤ |lam| * Real.sqrt n * (expandingDeg f : ℝ)⁻¹ ^ n := by positivity
  have h2 : 0 ≤ |lam| ^ 2 * (n : ℝ)⁻¹ := by positivity
  have h3 : 0 ≤ |lam| ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hc1 : C₁ / σ ≤ M := by
    dsimp only [M]
    linarith [show 0 ≤ (C₂ + C₁ ^ 2) / (2 * σ ^ 2) + ‖hHat f‖ ^ 3 / (6 * σ ^ 3) by positivity]
  have hc2 : (C₂ + C₁ ^ 2) / (2 * σ ^ 2) ≤ M := by
    dsimp only [M]
    linarith [show 0 ≤ C₁ / σ + ‖hHat f‖ ^ 3 / (6 * σ ^ 3) by positivity]
  have hc3 : ‖hHat f‖ ^ 3 / (6 * σ ^ 3) ≤ M := by
    dsimp only [M]
    linarith [show 0 ≤ C₁ / σ + (C₂ + C₁ ^ 2) / (2 * σ ^ 2) by positivity]
  have htri := (norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add htail_bound hm1_bound)) hm2_bound)
  linarith [htri, mul_le_mul_of_nonneg_right hc3 h3, mul_le_mul_of_nonneg_right hc1 h1,
    mul_le_mul_of_nonneg_right hc2 h2]

/-- Uniform trivial bound $\mathcal{E}(\lambda) \le 2$ for $n \ge 1$ and any
$\sigma \in \mathbb{R}$. -/
theorem abs_charFunError_le_two {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f)
    (σ : ℝ) {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) :
    charFunError f σ n lam ≤ 2 := by
  have hprob : IsProbabilityMeasure (standardizedMeasure f σ n) :=
    isProbabilityMeasure_standardizedMeasure σ (periodicFixPts_finite hf hn)
      (periodicFixPts_nonempty hf)
  rw [charFunError_apply, empiricalCharFun_apply]
  have h1 : ‖charFun (standardizedMeasure f σ n) lam‖ ≤ 1 := norm_charFun_le_one lam
  have h2 : ‖Complex.exp (-((lam : ℂ) ^ 2 / 2))‖ ≤ 1 := by
    rw [show -((lam : ℂ) ^ 2 / 2) = ((-(lam ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact (norm_sub_le _ _).trans (by linarith)

/-- Pointwise bound on $\mathcal{E}(\zeta) / \zeta$ on $(0, 1 / n]$ matching `Eq:Near0`. -/
theorem charFunError_div_le_near_zero {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (hσ : 0 < sigma f) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {ζ : ℝ}, 0 < ζ → ζ ≤ (n : ℝ)⁻¹ →
      charFunError f (sigma f) n ζ / ζ ≤
        C * (Real.sqrt n * (expandingDeg f : ℝ)⁻¹ ^ n + ζ * (n : ℝ)⁻¹ +
          ζ ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hpsi⟩ := norm_empiricalCharFun_sub_quadratic_le hf hσ
  refine ⟨C₀ + 1, by positivity, fun {n} hn {ζ} hζ_pos hζ_le ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hζ_le_one : ζ ≤ 1 := hζ_le.trans (inv_le_one_of_one_le₀ h1n)
  have hexp_quad : ‖Complex.exp (-((ζ : ℂ) ^ 2 / 2)) - (1 - (ζ : ℂ) ^ 2 / 2)‖ ≤
      ζ ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show -((ζ : ℂ) ^ 2 / 2) = ((-(ζ ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, show (1 - (ζ : ℂ) ^ 2 / 2) = ((1 - ζ ^ 2 / 2 : ℝ) : ℂ) by
        push_cast; ring,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hexp := abs_exp_neg_sub_one_sub_neg_le (y := ζ ^ 2 / 2) (by positivity)
    have h4 : (ζ ^ 2 / 2) ^ 2 / 2 ≤ ζ ^ 3 := by
      have hζ3_nn : 0 ≤ ζ ^ 3 := by positivity
      calc (ζ ^ 2 / 2) ^ 2 / 2 = ζ ^ 3 * (ζ / 8) := by ring
        _ ≤ ζ ^ 3 * 1 := mul_le_mul_of_nonneg_left (by linarith) hζ3_nn
        _ = ζ ^ 3 := mul_one _
    have hn32 : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow h1n (by norm_num)
    exact hexp.trans (h4.trans (le_mul_of_one_le_right (by positivity) hn32))
  have htri : charFunError f (sigma f) n ζ ≤
      ‖empiricalCharFun f (sigma f) n ζ - (1 - (ζ : ℂ) ^ 2 / 2)‖ +
        ‖Complex.exp (-((ζ : ℂ) ^ 2 / 2)) - (1 - (ζ : ℂ) ^ 2 / 2)‖ := by
    rw [charFunError_apply,
      show empiricalCharFun f (sigma f) n ζ - Complex.exp (-((ζ : ℂ) ^ 2 / 2)) =
        (empiricalCharFun f (sigma f) n ζ - (1 - (ζ : ℂ) ^ 2 / 2)) -
          (Complex.exp (-((ζ : ℂ) ^ 2 / 2)) - (1 - (ζ : ℂ) ^ 2 / 2)) by ring]
    exact norm_sub_le _ _
  have hpsi_ζ := hpsi hn ζ
  rw [abs_of_pos hζ_pos] at hpsi_ζ
  have hcomb : charFunError f (sigma f) n ζ ≤
      (C₀ + 1) * (ζ * Real.sqrt n * (expandingDeg f : ℝ)⁻¹ ^ n +
        ζ ^ 2 * (n : ℝ)⁻¹ + ζ ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ)) := by
    calc charFunError f (sigma f) n ζ
        ≤ C₀ * (ζ * Real.sqrt n * (expandingDeg f : ℝ)⁻¹ ^ n +
            ζ ^ 2 * (n : ℝ)⁻¹ + ζ ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ)) +
            ζ ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) := by linarith [htri, hpsi_ζ, hexp_quad]
      _ ≤ (C₀ + 1) * (ζ * Real.sqrt n * (expandingDeg f : ℝ)⁻¹ ^ n +
            ζ ^ 2 * (n : ℝ)⁻¹ + ζ ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ)) := by
          have hrem : 0 ≤ ζ * Real.sqrt n * (expandingDeg f : ℝ)⁻¹ ^ n + ζ ^ 2 * (n : ℝ)⁻¹ := by
            positivity
          nlinarith
  rw [div_le_iff₀ hζ_pos]
  exact hcomb.trans_eq (by ring)

/-- Lebesgue integrability of $\zeta \mapsto \mathcal{E}(\zeta) / \zeta$ on $(0, T]$ for any
$T \in \mathbb{R}$ and $n \ge 1$. -/
theorem integrableOn_charFunError_div_Ioc {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (hσ : 0 < sigma f) {n : ℕ} (hn : 1 ≤ n) (T : ℝ) :
    IntegrableOn (fun ζ : ℝ ↦ charFunError f (sigma f) n ζ / ζ) (Set.Ioc 0 T) := by
  obtain ⟨C, hC_pos, hnear⟩ := charFunError_div_le_near_zero hf hσ
  have hcont_err : Continuous (fun ζ : ℝ ↦ charFunError f (sigma f) n ζ) := by
    have : IsFiniteMeasure (standardizedMeasure f (sigma f) n) :=
      isFiniteMeasure_standardizedMeasure f (sigma f) n
    simp_rw [charFunError_def, empiricalCharFun_def]
    exact ((continuous_charFun (μ := standardizedMeasure f (sigma f) n)).sub
      (Complex.continuous_exp.comp (by fun_prop))).norm
  have hae : AEStronglyMeasurable (fun ζ : ℝ ↦ charFunError f (sigma f) n ζ / ζ)
      (volume.restrict (Set.Ioc 0 T)) :=
    (hcont_err.measurable.div measurable_id).aestronglyMeasurable
  let B : ℝ := max (C * (Real.sqrt n * (expandingDeg f : ℝ)⁻¹ ^ n + (n : ℝ)⁻¹ * (n : ℝ)⁻¹ +
      ((n : ℝ)⁻¹) ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ))) (2 * (n : ℝ))
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := B)).mono' hae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ζ hζ
  have herr_nn : 0 ≤ charFunError f (sigma f) n ζ := by
    rw [charFunError_apply]
    exact norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg herr_nn hζ.1.le)]
  rcases le_or_gt ζ (n : ℝ)⁻¹ with hle | hgt
  · have hmono : Real.sqrt n * (expandingDeg f : ℝ)⁻¹ ^ n + ζ * (n : ℝ)⁻¹ +
        ζ ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ) ≤
        Real.sqrt n * (expandingDeg f : ℝ)⁻¹ ^ n + (n : ℝ)⁻¹ * (n : ℝ)⁻¹ +
          ((n : ℝ)⁻¹) ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by
      have hsq : ζ ^ 2 ≤ ((n : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ hζ.1.le hle 2
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (by positivity)))
        (mul_le_mul_of_nonneg_right hsq (by positivity))
    exact ((hnear hn hζ.1 hle).trans (mul_le_mul_of_nonneg_left hmono hC_pos.le)).trans
      (le_max_left _ _)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have htriv : charFunError f (sigma f) n ζ / ζ ≤ 2 / (n : ℝ)⁻¹ :=
      div_le_div₀ zero_le_two (abs_charFunError_le_two hf (sigma f) hn ζ)
        (inv_pos.mpr hn_pos) hgt.le
    rw [div_inv_eq_mul] at htriv
    exact htriv.trans (le_max_right _ _)

/-- Near-zero integral estimate (`Eq:Near0`): $I_1 = \int_0^{1/n} \frac{\mathcal{E}(\zeta)}{\zeta}
\, d\zeta \le C n^{-3/2}$ for all $n \ge 1$. -/
theorem integral_Ioc_charFunError_div_near_zero_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (hσ : 0 < sigma f) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      ∫ ζ in Set.Ioc 0 (n : ℝ)⁻¹, charFunError f (sigma f) n ζ / ζ ≤
        C * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC_pos, hnear⟩ := charFunError_div_le_near_zero hf hσ
  refine ⟨C * (1 + 1 / 2 + 1 / 3), by positivity, fun {n} hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hinv_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hint_lhs :
      IntegrableOn (fun ζ : ℝ ↦ charFunError f (sigma f) n ζ / ζ) (Set.Ioc 0 (n : ℝ)⁻¹) :=
    integrableOn_charFunError_div_Ioc hf hσ hn (n : ℝ)⁻¹
  let c₀ : ℝ := Real.sqrt n * (expandingDeg f : ℝ)⁻¹ ^ n
  let g : ℝ → ℝ := fun ζ ↦ C * (c₀ + ζ * (n : ℝ)⁻¹ + ζ ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ))
  have hg_cont : Continuous g := by fun_prop
  have hint_g : IntegrableOn g (Set.Ioc 0 (n : ℝ)⁻¹) := hg_cont.integrableOn_Ioc
  have hmono :
      ∫ ζ in Set.Ioc 0 (n : ℝ)⁻¹, charFunError f (sigma f) n ζ / ζ ≤
        ∫ ζ in Set.Ioc 0 (n : ℝ)⁻¹, g ζ :=
    setIntegral_mono_on hint_lhs hint_g measurableSet_Ioc fun ζ hζ ↦ hnear hn hζ.1 hζ.2
  have hg_eval :
      ∫ ζ in Set.Ioc 0 (n : ℝ)⁻¹, g ζ =
        C * ((Real.sqrt n * (expandingDeg f : ℝ)⁻¹ ^ n) * (n : ℝ)⁻¹ +
          (((n : ℝ)⁻¹) ^ 2 / 2) * (n : ℝ)⁻¹ +
          (((n : ℝ)⁻¹) ^ 3 / 3) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_of_le hinv_pos.le]
    have h01 : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume 0 (n : ℝ)⁻¹ :=
      continuous_const.intervalIntegrable _ _
    have h02 : IntervalIntegrable (fun ζ : ℝ ↦ ζ * (n : ℝ)⁻¹) volume 0 (n : ℝ)⁻¹ :=
      (continuous_id.mul continuous_const).intervalIntegrable _ _
    have h03 : IntervalIntegrable (fun ζ : ℝ ↦ ζ ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ)) volume 0 (n : ℝ)⁻¹ :=
      ((continuous_pow 2).mul continuous_const).intervalIntegrable _ _
    dsimp only [g]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (h01.add h02) h03,
      intervalIntegral.integral_add h01 h02, intervalIntegral.integral_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      integral_id, integral_pow]
    dsimp only [c₀]
    simp only [sub_zero, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Nat.cast_ofNat]
    ring
  have hterm1 :
      (Real.sqrt n * (expandingDeg f : ℝ)⁻¹ ^ n) * (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [rpow_neg_three_halves_eq hn]
    have hsqrt_nn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
    calc (Real.sqrt n * (expandingDeg f : ℝ)⁻¹ ^ n) * (n : ℝ)⁻¹
        ≤ (Real.sqrt n * (n : ℝ)⁻¹) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (inv_deg_pow_le_inv_char hf hn) hsqrt_nn)
            (inv_nonneg.mpr hn_pos.le)
      _ = (Real.sqrt n * (Real.sqrt n * Real.sqrt n))⁻¹ := by
          have hsq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          calc (Real.sqrt n * (n : ℝ)⁻¹) * (n : ℝ)⁻¹
              = (Real.sqrt n * (Real.sqrt n * Real.sqrt n)⁻¹) *
                  (Real.sqrt n * Real.sqrt n)⁻¹ := by rw [Real.mul_self_sqrt hn_pos.le]
            _ = (Real.sqrt n * (Real.sqrt n * Real.sqrt n))⁻¹ := by field_simp [hsq]
      _ = (Real.sqrt n * (n : ℝ))⁻¹ := by rw [Real.mul_self_sqrt hn_pos.le]
  have hterm2 : (((n : ℝ)⁻¹) ^ 2 / 2) * (n : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [rpow_neg_three_halves_eq hn]
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) := by
      have : Real.sqrt n ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      simpa [Real.sqrt_sq hn_pos.le] using this
    have hinv_le : (n : ℝ)⁻¹ * (n : ℝ)⁻¹ ≤ (Real.sqrt n)⁻¹ * (n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr hn_pos) hsqrt_le) (by positivity)
    have hinv1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1n
    calc (((n : ℝ)⁻¹) ^ 2 / 2) * (n : ℝ)⁻¹
        = (1 / 2 : ℝ) * (((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * (n : ℝ)⁻¹) := by ring
      _ ≤ (1 / 2 : ℝ) * (((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv1 (by positivity)) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ((Real.sqrt n)⁻¹ * (n : ℝ)⁻¹) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left hinv_le (by norm_num)
      _ = (1 / 2 : ℝ) * (Real.sqrt n * (n : ℝ))⁻¹ := by rw [mul_inv]
  have hterm3 : (((n : ℝ)⁻¹) ^ 3 / 3) * (n : ℝ) ^ (3 / 2 : ℝ) =
      (1 / 3 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [rpow_neg_three_halves_eq hn, rpow_three_halves_eq_sqrt_mul]
    calc (((n : ℝ)⁻¹) ^ 3 / 3) * (Real.sqrt n * (n : ℝ))
        = (((Real.sqrt n * Real.sqrt n)⁻¹) ^ 3 / 3) *
            (Real.sqrt n * (Real.sqrt n * Real.sqrt n)) := by
          rw [Real.mul_self_sqrt hn_pos.le]
      _ = (1 / 3 : ℝ) * (Real.sqrt n * (Real.sqrt n * Real.sqrt n))⁻¹ := by
          field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
      _ = (1 / 3 : ℝ) * (Real.sqrt n * (n : ℝ))⁻¹ := by rw [Real.mul_self_sqrt hn_pos.le]
  calc ∫ ζ in Set.Ioc 0 (n : ℝ)⁻¹, charFunError f (sigma f) n ζ / ζ
      ≤ ∫ ζ in Set.Ioc 0 (n : ℝ)⁻¹, g ζ := hmono
    _ = C * ((Real.sqrt n * (expandingDeg f : ℝ)⁻¹ ^ n) * (n : ℝ)⁻¹ +
          (((n : ℝ)⁻¹) ^ 2 / 2) * (n : ℝ)⁻¹ +
          (((n : ℝ)⁻¹) ^ 3 / 3) * (n : ℝ) ^ (3 / 2 : ℝ)) := hg_eval
    _ ≤ C * ((n : ℝ) ^ (-(3 / 2 : ℝ)) + (1 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) +
          (1 / 3 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hterm1 hterm2) hterm3.le) hC_pos.le
    _ = C * (1 + 1 / 2 + 1 / 3) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by ring

end NearZeroAndEqPsi

section TwistedOperatorComparison

/-- Branch-comparison estimate (`Eq:E`) between the empirical characteristic function $\Psi_n$ and
the iterated twisted transfer operator
$\hat{\mathcal{L}}_{\lambda/(\sigma\sqrt{n})}^n(\mathbbm{1})(z)$. -/
theorem norm_empiricalCharFun_sub_twistedTransferOp_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (hσ : 0 < sigma f) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ (lam : ℝ) (z : UnitAddCircle),
      ‖empiricalCharFun f (sigma f) n lam -
          ((twistedTransferOp f (hHat f) (lam / (sigma f * Real.sqrt n)))^[n] 1).toCircle z‖ ≤
        C * |lam| / Real.sqrt n + 2 * (expandingDeg f : ℝ)⁻¹ ^ n := by
  let lamMin : ℝ := circleMinExpansion f
  have hlamMin : 1 < lamMin := one_lt_circleMinExpansion hf
  refine ⟨‖hHat f‖ / (sigma f * (lamMin - 1)) + 1,
    add_pos_of_nonneg_of_pos (div_nonneg (norm_nonneg _) (mul_pos hσ (sub_pos.mpr hlamMin)).le)
      zero_lt_one,
    fun {n} hn lam z ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hKn_ge2 : (2 : ℝ) ≤ (expandingDeg f : ℝ) ^ n := two_le_expandingDeg_pow_char hf hn
  have hKn_pos : (0 : ℝ) < (expandingDeg f : ℝ) ^ n := by linarith
  have hKn_sub_pos : (0 : ℝ) < (expandingDeg f : ℝ) ^ n - 1 := by linarith
  have hKn_sub_nat : 1 ≤ expandingDeg f ^ n :=
    Nat.one_le_pow n (expandingDeg f) (by linarith [hf.two_le_expandingDeg])
  have hfin := periodicFixPts_finite hf hn
  have hne : (periodicFixPts f n).Nonempty := periodicFixPts_nonempty hf
  have hcard_eq : (hfin.toFinset.card : ℝ) = (expandingDeg f : ℝ) ^ n - 1 := by
    rw [card_periodicFixPts hf hn hfin, Nat.cast_sub hKn_sub_nat]
    push_cast
    rfl
  let t : ℝ := lam / (sigma f * Real.sqrt n)
  let A : Fin (expandingDeg f ^ n - 1) → ℂ := fun j ↦
    Complex.exp (Complex.I * (t : ℂ) *
      ((∑ k ∈ Finset.range n, (hHat f).toCircle (f^[k] (partitionFixPt f n j.1)) : ℝ) : ℂ))
  let B : Fin (expandingDeg f ^ n - 1) → ℂ := fun j ↦
    Complex.exp (Complex.I * (t : ℂ) *
      ((∑ k ∈ Finset.range n,
        (hHat f).toCircle (f^[k] ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle)) : ℝ) : ℂ))
  let E_star : ℂ :=
    Complex.exp (Complex.I * (t : ℂ) *
      ((∑ k ∈ Finset.range n,
        (hHat f).toCircle (f^[k] ((partitionInvBranch f n (expandingDeg f ^ n - 1) z : ℝ) :
          UnitAddCircle)) : ℝ) : ℂ))
  have hPsi_eq :
      empiricalCharFun f (sigma f) n lam = (((expandingDeg f : ℝ) ^ n - 1 : ℂ))⁻¹ *
        ∑ j : Fin (expandingDeg f ^ n - 1), A j := by
    rw [empiricalCharFun_eq_sum (sigma f) hfin hne lam]
    have hcard_c : (hfin.toFinset.card : ℂ) = ((expandingDeg f : ℝ) ^ n - 1 : ℂ) := by
      exact_mod_cast hcard_eq
    rw [hcard_c, ← sum_partitionFixPt_eq_sum_periodicFixPts hf hn]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [A, t]
    congr 1
    rw [scaledPeriodicLyapunov_eq_sum_hHat hf hn]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hσ.ne', Complex.ofReal_ne_zero.mpr hsqrt_pos.ne']
  have hL_eq :
      ((twistedTransferOp f (hHat f) t)^[n] 1).toCircle z =
        (((expandingDeg f : ℝ) ^ n : ℂ))⁻¹ *
          (E_star + ∑ j : Fin (expandingDeg f ^ n - 1), B j) := by
    rw [twistedTransferOp_iterate_one_toCircle hf (hHat f) t n z,
      sum_preimage_iterate_eq_partition hf n z]
    dsimp only [E_star, B]
    push_cast
    rfl
  have hsplit :
      empiricalCharFun f (sigma f) n lam - ((twistedTransferOp f (hHat f) t)^[n] 1).toCircle z =
        ((((expandingDeg f : ℝ) ^ n - 1 : ℂ))⁻¹ - (((expandingDeg f : ℝ) ^ n : ℂ))⁻¹) *
            (∑ j : Fin (expandingDeg f ^ n - 1), A j) +
          (((expandingDeg f : ℝ) ^ n : ℂ))⁻¹ *
            (∑ j : Fin (expandingDeg f ^ n - 1), (A j - B j)) -
          (((expandingDeg f : ℝ) ^ n : ℂ))⁻¹ * E_star := by
    rw [hPsi_eq, hL_eq, Finset.sum_sub_distrib]
    ring
  have hA_norm : ∀ j : Fin (expandingDeg f ^ n - 1), ‖A j‖ = 1 := fun j ↦ by
    dsimp only [A]
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hE_star_norm : ‖E_star‖ = 1 := by
    dsimp only [E_star]
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hpiece1 :
      ‖((((expandingDeg f : ℝ) ^ n - 1 : ℂ))⁻¹ - (((expandingDeg f : ℝ) ^ n : ℂ))⁻¹) *
          (∑ j : Fin (expandingDeg f ^ n - 1), A j)‖ ≤
        (expandingDeg f : ℝ)⁻¹ ^ n := by
    rw [norm_mul,
      show (((expandingDeg f : ℝ) ^ n - 1 : ℂ))⁻¹ - (((expandingDeg f : ℝ) ^ n : ℂ))⁻¹ =
        ((((expandingDeg f : ℝ) ^ n - 1)⁻¹ - ((expandingDeg f : ℝ) ^ n)⁻¹ : ℝ) : ℂ) by
          push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
        (inv_anti₀ hKn_sub_pos (by linarith)))]
    have hsumA : ‖∑ j : Fin (expandingDeg f ^ n - 1), A j‖ ≤ (expandingDeg f : ℝ) ^ n - 1 := by
      refine (norm_sum_le _ _).trans ?_
      simp_rw [hA_norm]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hKn_sub_nat]
      push_cast
      rfl
    have hdiff_eq :
        (((expandingDeg f : ℝ) ^ n - 1)⁻¹ - ((expandingDeg f : ℝ) ^ n)⁻¹) *
          ((expandingDeg f : ℝ) ^ n - 1) = (expandingDeg f : ℝ)⁻¹ ^ n := by
      rw [inv_pow]
      field_simp [hKn_sub_pos.ne', hKn_pos.ne']
      ring
    exact (mul_le_mul_of_nonneg_left hsumA (sub_nonneg.mpr
      (inv_anti₀ hKn_sub_pos (by linarith)))).trans_eq hdiff_eq
  have hpiece3 : ‖(((expandingDeg f : ℝ) ^ n : ℂ))⁻¹ * E_star‖ = (expandingDeg f : ℝ)⁻¹ ^ n := by
    rw [norm_mul, hE_star_norm, mul_one, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _), inv_pow]
  have hpiece2_term : ∀ j : Fin (expandingDeg f ^ n - 1),
      ‖A j - B j‖ ≤ |t| * (‖hHat f‖ * (lamMin - 1)⁻¹) := fun j ↦ by
    let sa : ℝ := ∑ k ∈ Finset.range n, (hHat f).toCircle (f^[k] (partitionFixPt f n j.1))
    let sb : ℝ := ∑ k ∈ Finset.range n,
      (hHat f).toCircle (f^[k] ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle))
    have hB_norm : ‖B j‖ = 1 := by
      dsimp only [B]
      rw [show Complex.I * (t : ℂ) * (sb : ℂ) = ((t * sb : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hfac : A j - B j = B j * (Complex.exp (((t * (sa - sb) : ℝ) : ℂ) * Complex.I) - 1) := by
      dsimp only [A, B, sa, sb]
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hfac, norm_mul, hB_norm, one_mul]
    have hsin := (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * (sa - sb)))
    rw [mul_comm Complex.I] at hsin
    have hdiff_sum : |sa - sb| ≤ ‖hHat f‖ * (lamMin - 1)⁻¹ := by
      dsimp only [sa, sb]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ k ∈ Finset.range n,
          |(hHat f).toCircle (f^[k] (partitionFixPt f n j.1)) -
              (hHat f).toCircle (f^[k] ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle))| ≤
            ‖hHat f‖ * lamMin⁻¹ ^ (n - k) := fun k hk ↦
        abs_toCircle_iterate_partitionFixPt_sub_partitionInvBranch_le hf hn j z
          (Finset.mem_range.mp hk).le (hHat f)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_range_inv_pow_sub_le hlamMin n) (norm_nonneg _)
    calc ‖Complex.exp (((t * (sa - sb) : ℝ) : ℂ) * Complex.I) - 1‖
        ≤ |t * (sa - sb)| := by simpa only [Real.norm_eq_abs] using hsin
      _ = |t| * |sa - sb| := abs_mul _ _
      _ ≤ |t| * (‖hHat f‖ * (lamMin - 1)⁻¹) := mul_le_mul_of_nonneg_left hdiff_sum (abs_nonneg t)
  have hpiece2 :
      ‖(((expandingDeg f : ℝ) ^ n : ℂ))⁻¹ * ∑ j : Fin (expandingDeg f ^ n - 1), (A j - B j)‖ ≤
        (‖hHat f‖ / (sigma f * (lamMin - 1)) + 1) * |lam| / Real.sqrt n := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _)]
    have hsum_bd :
        ‖∑ j : Fin (expandingDeg f ^ n - 1), (A j - B j)‖ ≤
          ((expandingDeg f : ℝ) ^ n - 1) * (|t| * (‖hHat f‖ * (lamMin - 1)⁻¹)) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ ↦ hpiece2_term j).trans ?_
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hKn_sub_nat]
      push_cast
      rfl
    have hratio : ((expandingDeg f : ℝ) ^ n)⁻¹ * ((expandingDeg f : ℝ) ^ n - 1) ≤ 1 := by
      rw [inv_mul_eq_div, div_le_one hKn_pos]
      linarith
    have hdt : |t| = |lam| / (sigma f * Real.sqrt n) := by
      dsimp only [t]
      rw [abs_div, abs_of_pos (mul_pos hσ hsqrt_pos)]
    calc ((expandingDeg f : ℝ) ^ n)⁻¹ * ‖∑ j : Fin (expandingDeg f ^ n - 1), (A j - B j)‖
        ≤ ((expandingDeg f : ℝ) ^ n)⁻¹ *
            (((expandingDeg f : ℝ) ^ n - 1) * (|t| * (‖hHat f‖ * (lamMin - 1)⁻¹))) :=
          mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hKn_pos.le)
      _ = (((expandingDeg f : ℝ) ^ n)⁻¹ * ((expandingDeg f : ℝ) ^ n - 1)) *
            (|t| * (‖hHat f‖ * (lamMin - 1)⁻¹)) := by ring
      _ ≤ 1 * (|t| * (‖hHat f‖ * (lamMin - 1)⁻¹)) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = (‖hHat f‖ / (sigma f * (lamMin - 1))) * |lam| / Real.sqrt n := by
          rw [one_mul, hdt]
          field_simp [hσ.ne', hsqrt_pos.ne', (sub_pos.mpr hlamMin).ne']
      _ ≤ (‖hHat f‖ / (sigma f * (lamMin - 1)) + 1) * |lam| / Real.sqrt n :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg lam))
            hsqrt_pos.le
  rw [hsplit]
  exact ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hpiece1 hpiece2)) hpiece3.le)).trans_eq
    (by ring)

/-- Characteristic-error reduction (`Eq:E`): for $\zeta \ge 0$ and any $z \in \mathbb{T}$,
$\mathcal{E}(\zeta) \le \|\hat{\mathcal{L}}_{\zeta/(\sigma\sqrt{n})}^n(\mathbbm{1})(z) -
e^{-\zeta^2/2}\| + C \zeta / \sqrt{n} + 2 K^{-n}$. -/
theorem charFunError_le_twistedTransferOp_add {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (hσ : 0 < sigma f) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {ζ : ℝ}, 0 ≤ ζ → ∀ z : UnitAddCircle,
      charFunError f (sigma f) n ζ ≤
        ‖((twistedTransferOp f (hHat f) (ζ / (sigma f * Real.sqrt n)))^[n] 1).toCircle z -
            Complex.exp (-((ζ : ℂ) ^ 2 / 2))‖ +
          C * ζ / Real.sqrt n + 2 * (expandingDeg f : ℝ)⁻¹ ^ n := by
  obtain ⟨C, hC_pos, hE⟩ := norm_empiricalCharFun_sub_twistedTransferOp_le hf hσ
  refine ⟨C, hC_pos, fun {n} hn {ζ} hζ z ↦ ?_⟩
  rw [charFunError_apply]
  have htri := norm_sub_le
    (empiricalCharFun f (sigma f) n ζ -
      ((twistedTransferOp f (hHat f) (ζ / (sigma f * Real.sqrt n)))^[n] 1).toCircle z)
    (Complex.exp (-((ζ : ℂ) ^ 2 / 2)) -
      ((twistedTransferOp f (hHat f) (ζ / (sigma f * Real.sqrt n)))^[n] 1).toCircle z)
  have heq :
      empiricalCharFun f (sigma f) n ζ - Complex.exp (-((ζ : ℂ) ^ 2 / 2)) =
        (empiricalCharFun f (sigma f) n ζ -
          ((twistedTransferOp f (hHat f) (ζ / (sigma f * Real.sqrt n)))^[n] 1).toCircle z) -
        (Complex.exp (-((ζ : ℂ) ^ 2 / 2)) -
          ((twistedTransferOp f (hHat f) (ζ / (sigma f * Real.sqrt n)))^[n] 1).toCircle z) := by
    ring
  rw [← heq] at htri
  have hEζ := hE hn ζ z
  rw [abs_of_nonneg hζ] at hEζ
  rw [norm_sub_rev (Complex.exp _)] at htri
  linarith

end TwistedOperatorComparison

section SpectralTailAndFullIntegral

private lemma norm_twistedEigenvalue_pow_sub_exp_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (hσ : 0 < sigma f)
    {C_κ : ℝ} (hC_κ_pos : 0 < C_κ)
    (hκ : ∀ t : ℝ, |t| ≤ twistedPerturbRadius f (hHat f) →
      ‖twistedEigenvalue f (hHat f) t -
          (1 - (((sigma f : ℂ) ^ 2) * (t : ℂ) ^ 2 / 2))‖ ≤ C_κ * |t| ^ 3) :
    ∃ ε > 0, ε ≤ 1 / 2 ∧ ε ≤ twistedPerturbRadius f (hHat f) * sigma f ∧
      ∃ C_B > 0, ∀ {n : ℕ}, 2 ≤ n → ∀ {ζ : ℝ}, 0 < ζ → ζ ≤ ε * (n : ℝ) ^ (1 / 4 : ℝ) →
        ‖twistedEigenvalue f (hHat f) (ζ / (sigma f * Real.sqrt n))‖ ≤ 1 ∧
        ‖twistedEigenvalue f (hHat f) (ζ / (sigma f * Real.sqrt n)) ^ n -
            Complex.exp (-((ζ : ℂ) ^ 2 / 2))‖ / ζ ≤
          (C_B / Real.sqrt n) * Real.exp (-(1 / 16 : ℝ) * ζ ^ 2) := by
  let σ : ℝ := sigma f
  let δ : ℝ := twistedPerturbRadius f (hHat f)
  have hδ : 0 < δ := twistedPerturbRadius_pos hf _
  let ε : ℝ := min (1 / 2 : ℝ) (min (δ * σ) (σ ^ 3 / (4 * C_κ + 1)))
  have hε_pos : 0 < ε := by
    have h1 : 0 < δ * σ := mul_pos hδ hσ
    have h2 : 0 < σ ^ 3 / (4 * C_κ + 1) := by positivity
    exact lt_min (by norm_num) (lt_min h1 h2)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_δσ : ε ≤ δ * σ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_cub : ε ≤ σ ^ 3 / (4 * C_κ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  let C_ab : ℝ := C_κ / σ ^ 3 + 1 / 8
  refine ⟨ε, hε_pos, hε_half, hε_δσ, 16 * C_ab, by positivity, fun {n} hn {ζ} hζ hζ_le ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnrpow : (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h1n (by norm_num)
  have hζ_div_sqrt : ζ / Real.sqrt n ≤ ε := by
    rw [div_le_iff₀ hsqrt_pos]
    exact hζ_le.trans (mul_le_mul_of_nonneg_left hnrpow hε_pos.le)
  have hζ_div_sqrt_nn : 0 ≤ ζ / Real.sqrt n := by positivity
  let t : ℝ := ζ / (σ * Real.sqrt n)
  have ht_pos : 0 < t := by positivity
  have ht_le_δ : |t| ≤ δ := by
    rw [abs_of_pos ht_pos]
    dsimp only [t]
    rw [div_le_iff₀ (mul_pos hσ hsqrt_pos)]
    calc ζ ≤ ε * Real.sqrt n := (div_le_iff₀ hsqrt_pos).mp hζ_div_sqrt
      _ ≤ (δ * σ) * Real.sqrt n := mul_le_mul_of_nonneg_right hε_δσ hsqrt_pos.le
      _ = δ * (σ * Real.sqrt n) := by ring
  let u : ℝ := ζ ^ 2 / (2 * (n : ℝ))
  have hu_nn : 0 ≤ u := by positivity
  have hu_eq : σ ^ 2 * t ^ 2 / 2 = u := by
    dsimp only [t, u, σ]
    rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hσ.ne', hn_pos.ne']
  have hu_le_one : u ≤ 1 / 8 := by
    have hsq : (ζ / Real.sqrt n) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hζ_div_sqrt_nn hζ_div_sqrt 2
    have he2 : ε ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hε_pos.le hε_half 2
    have hu_rew : u = (ζ / Real.sqrt n) ^ 2 / 2 := by
      dsimp only [u]
      rw [div_pow, Real.sq_sqrt hn_pos.le]
      ring
    rw [hu_rew]
    linarith
  have hκ_quad := hκ t ht_le_δ
  rw [abs_of_pos ht_pos] at hκ_quad
  have hκ_c_err : C_κ * t ^ 3 ≤ u / 2 := by
    have hcoef : 2 * C_κ * (ζ / Real.sqrt n) ≤ σ ^ 3 / 2 := by
      have h1 : 2 * C_κ * ε ≤ 2 * C_κ * (σ ^ 3 / (4 * C_κ + 1)) :=
        mul_le_mul_of_nonneg_left hε_cub (by positivity)
      have h2 : 2 * C_κ / (4 * C_κ + 1) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      calc 2 * C_κ * (ζ / Real.sqrt n) ≤ 2 * C_κ * ε :=
            mul_le_mul_of_nonneg_left hζ_div_sqrt (by positivity)
        _ ≤ 2 * C_κ * (σ ^ 3 / (4 * C_κ + 1)) := h1
        _ = (2 * C_κ / (4 * C_κ + 1)) * σ ^ 3 := by ring
        _ ≤ (1 / 2 : ℝ) * σ ^ 3 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = σ ^ 3 / 2 := by ring
    have hmul := mul_le_mul_of_nonneg_right hcoef
      (show 0 ≤ ζ ^ 2 / (2 * (n : ℝ) * σ ^ 3) by positivity)
    calc C_κ * t ^ 3
        = 2 * C_κ * (ζ / Real.sqrt n) * (ζ ^ 2 / (2 * (n : ℝ) * σ ^ 3)) := by
          dsimp only [t, σ]
          rw [div_pow, mul_pow, pow_succ (Real.sqrt n) 2, Real.sq_sqrt hn_pos.le]
          field_simp [hσ.ne', hsqrt_pos.ne']
      _ ≤ (σ ^ 3 / 2) * (ζ ^ 2 / (2 * (n : ℝ) * σ ^ 3)) := hmul
      _ = u / 2 := by
          dsimp only [u, σ]
          field_simp [hσ.ne', hn_pos.ne']
  let a : ℂ := twistedEigenvalue f (hHat f) t
  let b : ℝ := Real.exp (-u)
  let M : ℝ := Real.exp (-(u / 2))
  have ha_le_M : ‖a‖ ≤ M := by
    have h1mu : 0 ≤ 1 - u := by linarith
    have hsub_norm : ‖(1 - ((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))‖ = 1 - u := by
      rw [show (1 - ((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)) = ((1 - u : ℝ) : ℂ) by
          rw [← hu_eq]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1mu]
    have hnorm_a : ‖a‖ ≤ 1 - u / 2 := by
      have htri := norm_add_le (a - (1 - ((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)))
        (1 - ((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2))
      rw [sub_add_cancel, hsub_norm] at htri
      linarith
    exact hnorm_a.trans (by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(u / 2)))
  have hM_le_one : M ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ha_le_one : ‖a‖ ≤ 1 := ha_le_M.trans hM_le_one
  have hb_le_M : ‖(b : ℂ)‖ ≤ M := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith)
  have hdiff_ab : ‖a - (b : ℂ)‖ ≤ C_ab * ζ ^ 3 / (n : ℝ) ^ (3 / 2 : ℝ) := by
    have hexp_u : ‖((1 - u : ℝ) : ℂ) - (b : ℂ)‖ ≤ u ^ 2 / 2 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact abs_exp_neg_sub_one_sub_neg_le hu_nn
    have hu_pow : u ^ 2 / 2 ≤ ζ ^ 3 / (8 * (n : ℝ) ^ (3 / 2 : ℝ)) := by
      have hζ_le_half : ζ / Real.sqrt n ≤ 1 := hζ_div_sqrt.trans (by linarith)
      calc u ^ 2 / 2 = (ζ / Real.sqrt n) * (ζ ^ 3 / (8 * (Real.sqrt n * (n : ℝ)))) := by
            dsimp only [u]
            rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 * (n : ℝ) ^ 2 =
              4 * ((n : ℝ) * (n : ℝ)) by ring]
            calc (ζ ^ 2) ^ 2 / (4 * ((n : ℝ) * (n : ℝ))) / 2
                = (ζ ^ 2) ^ 2 / (4 * ((Real.sqrt n * Real.sqrt n) * (n : ℝ))) / 2 := by
                  rw [Real.mul_self_sqrt hn_pos.le]
              _ = (ζ / Real.sqrt n) * (ζ ^ 3 / (8 * (Real.sqrt n * (n : ℝ)))) := by
                  field_simp [hsqrt_pos.ne']
                  ring
        _ ≤ 1 * (ζ ^ 3 / (8 * (Real.sqrt n * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_right hζ_le_half (by positivity)
        _ = ζ ^ 3 / (8 * (n : ℝ) ^ (3 / 2 : ℝ)) := by
            rw [one_mul, rpow_three_halves_eq_sqrt_mul]
    have ht3 : C_κ * t ^ 3 = (C_κ / σ ^ 3) * ζ ^ 3 / (n : ℝ) ^ (3 / 2 : ℝ) := by
      dsimp only [t, σ]
      rw [div_pow, mul_pow, rpow_three_halves_eq_sqrt_mul,
        show (Real.sqrt n) ^ 3 = Real.sqrt n * (Real.sqrt n * Real.sqrt n) by ring,
        Real.mul_self_sqrt hn_pos.le]
      field_simp [hσ.ne', hsqrt_pos.ne']
    have htri := norm_add_le (a - ((1 - u : ℝ) : ℂ)) (((1 - u : ℝ) : ℂ) - (b : ℂ))
    rw [sub_add_sub_cancel] at htri
    rw [show (1 - ((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)) = ((1 - u : ℝ) : ℂ) by
      rw [← hu_eq]; push_cast; ring] at hκ_quad
    calc ‖a - (b : ℂ)‖ ≤ C_κ * t ^ 3 + u ^ 2 / 2 := by linarith
      _ ≤ (C_κ / σ ^ 3) * ζ ^ 3 / (n : ℝ) ^ (3 / 2 : ℝ) +
            ζ ^ 3 / (8 * (n : ℝ) ^ (3 / 2 : ℝ)) := by linarith [ht3, hu_pow]
      _ = C_ab * ζ ^ 3 / (n : ℝ) ^ (3 / 2 : ℝ) := by dsimp only [C_ab]; ring
  have hb_pow : ((b : ℂ) ^ n) = Complex.exp (-((ζ : ℂ) ^ 2 / 2)) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    rw [show -((ζ : ℂ) ^ 2 / 2) = ((-(ζ ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    congr 2
    dsimp only [u]
    field_simp [hn_pos.ne']
  have hM_pow : M ^ (n - 1) ≤ Real.exp (-(1 / 8 : ℝ) * ζ ^ 2) := by
    dsimp only [M]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hrat : (1 / 8 : ℝ) * ζ ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * (u / 2) := by
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        simp
      rw [hsub]
      dsimp only [u]
      rw [show (((n : ℝ) - 1) * (ζ ^ 2 / (2 * (n : ℝ)) / 2)) =
        ((n : ℝ) - 1) * ζ ^ 2 / (4 * (n : ℝ)) by ring,
        le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ))]
      have hn_mul : 4 * (n : ℝ) ≤ 8 * ((n : ℝ) - 1) := by linarith
      have hsq_nn : 0 ≤ ζ ^ 2 := sq_nonneg ζ
      nlinarith
    linarith
  have hpow_bd := norm_pow_sub_pow_le (Real.exp_pos _).le ha_le_M hb_le_M n (by omega)
  rw [hb_pow] at hpow_bd
  have hgauss_bd' : ζ ^ 2 * Real.exp (-(1 / 8 : ℝ) * ζ ^ 2) ≤
      16 * Real.exp (-(1 / 16 : ℝ) * ζ ^ 2) := by
    have hexp_split : Real.exp (-(1 / 8 : ℝ) * ζ ^ 2) =
        Real.exp (-(1 / 16 : ℝ) * ζ ^ 2) * Real.exp (-(1 / 16 : ℝ) * ζ ^ 2) := by
      rw [← Real.exp_add]
      ring_nf
    have h16 : ζ ^ 2 * Real.exp (-(1 / 16 : ℝ) * ζ ^ 2) ≤ 16 := by
      have hlin : ζ ^ 2 / 16 ≤ Real.exp (ζ ^ 2 / 16) := by
        linarith [Real.add_one_le_exp (ζ ^ 2 / 16)]
      rw [show -(1 / 16 : ℝ) * ζ ^ 2 = -(ζ ^ 2 / 16) by ring, Real.exp_neg,
        mul_inv_le_iff₀ (Real.exp_pos _)]
      linarith
    rw [hexp_split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h16 (Real.exp_pos _).le
  refine ⟨ha_le_one, ?_⟩
  rw [div_le_iff₀ hζ]
  calc ‖a ^ n - Complex.exp (-((ζ : ℂ) ^ 2 / 2))‖
      ≤ (n : ℝ) * M ^ (n - 1) * ‖a - (b : ℂ)‖ := hpow_bd
    _ ≤ (n : ℝ) * Real.exp (-(1 / 8 : ℝ) * ζ ^ 2) * (C_ab * ζ ^ 3 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hM_pow hn_pos.le) hdiff_ab (norm_nonneg _)
          (by positivity)
    _ = (C_ab / Real.sqrt n) * (ζ ^ 2 * Real.exp (-(1 / 8 : ℝ) * ζ ^ 2)) * ζ := by
        rw [rpow_three_halves_eq_sqrt_mul]
        field_simp [hsqrt_pos.ne', hn_pos.ne']
    _ ≤ (C_ab / Real.sqrt n) * (16 * Real.exp (-(1 / 16 : ℝ) * ζ ^ 2)) * ζ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hgauss_bd' (by positivity)) hζ.le
    _ = ((16 * C_ab) / Real.sqrt n) * Real.exp (-(1 / 16 : ℝ) * ζ ^ 2) * ζ := by ring

/-- Spectral tail integral bound ($I_2$): for an explicit uniform $\varepsilon > 0$ and $C > 0$,
$\int_{1/n}^{\varepsilon n^{1/4}} \frac{\mathcal{E}(\zeta)}{\zeta}\, d\zeta \le C n^{-1/4}$
for all $n \ge 1$. -/
theorem exists_cutoff_integral_Ioc_charFunError_div_far_le
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) (hσ : 0 < sigma f) :
    ∃ ε > 0, ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      ∫ ζ in Set.Ioc (n : ℝ)⁻¹ (ε * (n : ℝ) ^ (1 / 4 : ℝ)),
        charFunError f (sigma f) n ζ / ζ ≤ C / (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C_κ, hC_κ_pos, hκ⟩ := norm_twistedEigenvalue_hHat_sub_quadratic_le hf
  obtain ⟨ε, hε_pos, hε_half, hε_δσ, C_B, hCB_pos, hκ_pow⟩ :=
    norm_twistedEigenvalue_pow_sub_exp_le hf hσ hC_κ_pos hκ
  obtain ⟨C_E, hCE_pos, hE⟩ := charFunError_le_twistedTransferOp_add hf hσ
  let D : ℝ := expandingDistortionConst f
  let C_Pi : ℝ := 128 * Real.exp D ^ 2 * ‖hHat f‖ / sigma f
  let C_Q : ℝ := 2 * (2 * Real.exp D + 1) ^ twistedDecayStep f
  let ξ : ℝ := twistedDecayRate f
  have hξ_mem := twistedDecayRate_mem_Ioo f
  obtain ⟨M_ξ, hMξ_pos, hMξ⟩ := bounded_nat_pow_two_mul_decay hξ_mem.1.le hξ_mem.2
  have hK2 : (1 : ℝ) < (expandingDeg f : ℝ) := by
    exact_mod_cast (by have := hf.two_le_expandingDeg; omega : 1 < expandingDeg f)
  obtain ⟨M_K, hMK_pos, hMK⟩ := bounded_nat_pow_two_mul_decay
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (expandingDeg f : ℝ)))
    (inv_lt_one_of_one_lt₀ hK2)
  let C_tot : ℝ := (C_E + C_Pi) * ε + C_B * (2 * Real.sqrt Real.pi) +
    C_Q * M_ξ * ε + 2 * M_K * ε
  refine ⟨ε, hε_pos, C_tot, by positivity, fun {n} hn ↦ ?_⟩
  let T : ℝ := ε * (n : ℝ) ^ (1 / 4 : ℝ)
  rcases le_or_gt T (n : ℝ)⁻¹ with hle | hlt
  · rw [Set.Ioc_eq_empty (not_lt_of_ge hle), setIntegral_empty]
    positivity
  · have hn2 : 2 ≤ n := by
      by_contra hlt2
      have hn1 : n = 1 := by omega
      subst hn1
      simp only [Nat.cast_one, inv_one, Real.one_rpow, mul_one, T] at hlt
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hint_lhs : IntegrableOn (fun ζ : ℝ ↦ charFunError f (sigma f) n ζ / ζ)
        (Set.Ioc (n : ℝ)⁻¹ T) :=
      (integrableOn_charFunError_div_Ioc hf hσ hn T).mono_set
        (Set.Ioc_subset_Ioc (inv_nonneg.mpr hn_pos.le) le_rfl)
    let C₀ : ℝ := (C_E + C_Pi) / Real.sqrt n + C_Q * ((n : ℝ) * ξ ^ n) +
      2 * ((n : ℝ) * (expandingDeg f : ℝ)⁻¹ ^ n)
    let g : ℝ → ℝ := fun ζ ↦ C₀ + (C_B / Real.sqrt n) * Real.exp (-(1 / 16 : ℝ) * ζ ^ 2)
    have hg_cont : Continuous g := by fun_prop
    have hint_g : IntegrableOn g (Set.Ioc (n : ℝ)⁻¹ T) := hg_cont.integrableOn_Ioc
    have hpt : ∀ ζ ∈ Set.Ioc (n : ℝ)⁻¹ T, charFunError f (sigma f) n ζ / ζ ≤ g ζ := by
      intro ζ hζ
      have hζ_gt : (n : ℝ)⁻¹ < ζ := hζ.1
      have hζ_pos : 0 < ζ := (inv_pos.mpr hn_pos).trans hζ_gt
      have hζ_le : ζ ≤ ε * (n : ℝ) ^ (1 / 4 : ℝ) := hζ.2
      have hnrpow : (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt n := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le h1n (by norm_num)
      have ht_le : |ζ / (sigma f * Real.sqrt n)| ≤ twistedPerturbRadius f (hHat f) := by
        rw [abs_of_pos (div_pos hζ_pos (mul_pos hσ hsqrt_pos)),
          div_le_iff₀ (mul_pos hσ hsqrt_pos)]
        calc ζ ≤ ε * (n : ℝ) ^ (1 / 4 : ℝ) := hζ_le
          _ ≤ (twistedPerturbRadius f (hHat f) * sigma f) * Real.sqrt n :=
            mul_le_mul hε_δσ hnrpow (Real.rpow_nonneg hn_pos.le _)
              (mul_nonneg (twistedPerturbRadius_pos hf _).le hσ.le)
          _ = twistedPerturbRadius f (hHat f) * (sigma f * Real.sqrt n) := by ring
      have hL_decomp := congrArg (fun φ : CircleC1ComplexMap ↦ φ.toCircle 0)
        (twistedTransferOp_iterate_eq f (hHat f) (ζ / (sigma f * Real.sqrt n)) hn 1)
      have hadd_toCircle : ∀ φ ψ : CircleC1ComplexMap,
          (φ + ψ).toCircle 0 = φ.toCircle 0 + ψ.toCircle 0 := fun φ ψ ↦ by
        rw [← AddCircle.coe_zero (1 : ℝ)]
        simp only [CircleC1ComplexMap.toCircle_coe, CircleC1ComplexMap.add_apply]
      have hsmul_toCircle : ∀ (c : ℂ) (φ : CircleC1ComplexMap),
          (c • φ).toCircle 0 = c * φ.toCircle 0 := fun c φ ↦ by
        rw [← AddCircle.coe_zero (1 : ℝ)]
        simp only [CircleC1ComplexMap.toCircle_coe, CircleC1ComplexMap.smul_apply]
      rw [hadd_toCircle, hsmul_toCircle] at hL_decomp
      have hsplit_L :
          ((twistedTransferOp f (hHat f) (ζ / (sigma f * Real.sqrt n)))^[n] 1).toCircle 0 -
              Complex.exp (-((ζ : ℂ) ^ 2 / 2)) =
            (twistedEigenvalue f (hHat f) (ζ / (sigma f * Real.sqrt n)) ^ n) *
                ((twistedSpectralProj f (hHat f) (ζ / (sigma f * Real.sqrt n)) 1).toCircle 0 - 1) +
              (twistedEigenvalue f (hHat f) (ζ / (sigma f * Real.sqrt n)) ^ n -
                Complex.exp (-((ζ : ℂ) ^ 2 / 2))) +
              ((twistedSpectralRem f (hHat f) (ζ / (sigma f * Real.sqrt n)))^[n] 1).toCircle 0 := by
        rw [hL_decomp]
        ring
      have hκ_step := hκ_pow hn2 hζ_pos hζ_le
      have hPi_bd :
          ‖(twistedSpectralProj f (hHat f) (ζ / (sigma f * Real.sqrt n)) 1).toCircle 0 - 1‖ ≤
            128 * Real.exp D ^ 2 * ‖hHat f‖ * (ζ / (sigma f * Real.sqrt n)) := by
        have hone_toCircle : (1 : CircleC1ComplexMap).toCircle 0 = 1 := by
          rw [← AddCircle.coe_zero (1 : ℝ)]
          simp only [CircleC1ComplexMap.toCircle_coe, CircleC1ComplexMap.one_apply]
        rw [← hone_toCircle,
          show (twistedSpectralProj f (hHat f) (ζ / (sigma f * Real.sqrt n)) 1).toCircle 0 -
            (1 : CircleC1ComplexMap).toCircle 0 =
            (twistedSpectralProj f (hHat f) (ζ / (sigma f * Real.sqrt n)) 1 - 1).toCircle 0 by
            rw [← AddCircle.coe_zero (1 : ℝ)]
            simp only [CircleC1ComplexMap.toCircle_coe, CircleC1ComplexMap.sub_apply]]
        refine ((twistedSpectralProj f (hHat f)
          (ζ / (sigma f * Real.sqrt n)) 1 - 1).norm_toCircle_le_norm 0).trans
          ((norm_twistedSpectralProj_one_sub_one_le hf ht_le).trans_eq ?_)
        rw [abs_of_pos (div_pos hζ_pos (mul_pos hσ hsqrt_pos))]
      have hQ_bd :
          ‖((twistedSpectralRem f (hHat f) (ζ / (sigma f * Real.sqrt n)))^[n] 1).toCircle 0‖ ≤
            C_Q * ξ ^ n := by
        refine (((twistedSpectralRem f (hHat f)
          (ζ / (sigma f * Real.sqrt n)))^[n] 1).norm_toCircle_le_norm 0).trans
          ((norm_twistedSpectralRem_iterate_le hf ht_le n 1).trans_eq ?_)
        rw [CircleC1ComplexMap.norm_one, mul_one]
      have hterm_A :
          ‖(twistedEigenvalue f (hHat f) (ζ / (sigma f * Real.sqrt n)) ^ n) *
              ((twistedSpectralProj f (hHat f) (ζ / (sigma f * Real.sqrt n)) 1).toCircle 0 - 1)‖ ≤
            (C_Pi / Real.sqrt n) * ζ := by
        rw [norm_mul, norm_pow]
        have hpow1 : ‖twistedEigenvalue f (hHat f) (ζ / (sigma f * Real.sqrt n))‖ ^ n ≤ 1 :=
          pow_le_one₀ (norm_nonneg _) hκ_step.1
        calc ‖twistedEigenvalue f (hHat f) (ζ / (sigma f * Real.sqrt n))‖ ^ n *
              ‖(twistedSpectralProj f (hHat f) (ζ / (sigma f * Real.sqrt n)) 1).toCircle 0 - 1‖
            ≤ 1 * (128 * Real.exp D ^ 2 * ‖hHat f‖ * (ζ / (sigma f * Real.sqrt n))) :=
              mul_le_mul hpow1 hPi_bd (norm_nonneg _) zero_le_one
          _ = (C_Pi / Real.sqrt n) * ζ := by
              dsimp only [C_Pi]
              ring
      have hE_bd := hE hn hζ_pos.le 0
      have hζ_inv : ζ⁻¹ ≤ (n : ℝ) := by
        rw [inv_le_comm₀ hζ_pos hn_pos]
        exact hζ_gt.le
      have hcomb :
          charFunError f (sigma f) n ζ ≤
            ((C_E + C_Pi) / Real.sqrt n) * ζ +
              ‖twistedEigenvalue f (hHat f) (ζ / (sigma f * Real.sqrt n)) ^ n -
                Complex.exp (-((ζ : ℂ) ^ 2 / 2))‖ +
              C_Q * ξ ^ n + 2 * (expandingDeg f : ℝ)⁻¹ ^ n := by
        rw [hsplit_L] at hE_bd
        have htri := (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add hterm_A
            (le_refl ‖twistedEigenvalue f (hHat f) (ζ / (sigma f * Real.sqrt n)) ^ n -
              Complex.exp (-((ζ : ℂ) ^ 2 / 2))‖))) hQ_bd)
        have hlin : C_Pi / Real.sqrt n * ζ + C_E * ζ / Real.sqrt n =
            ((C_E + C_Pi) / Real.sqrt n) * ζ := by ring
        linarith
      rw [div_le_iff₀ hζ_pos]
      have hdiv_pow :
          ‖twistedEigenvalue f (hHat f) (ζ / (sigma f * Real.sqrt n)) ^ n -
              Complex.exp (-((ζ : ℂ) ^ 2 / 2))‖ ≤
            ((C_B / Real.sqrt n) * Real.exp (-(1 / 16 : ℝ) * ζ ^ 2)) * ζ :=
        (div_le_iff₀ hζ_pos).mp hκ_step.2
      have hCQ_nn : 0 ≤ C_Q * ξ ^ n := by
        dsimp only [C_Q]
        exact mul_nonneg (mul_nonneg zero_le_two (pow_nonneg (by positivity) _))
          (pow_nonneg hξ_mem.1.le _)
      have hQ_mul : C_Q * ξ ^ n ≤ (C_Q * ((n : ℝ) * ξ ^ n)) * ζ := by
        calc C_Q * ξ ^ n
            ≤ (C_Q * ξ ^ n) * ((n : ℝ) * ζ) :=
              le_mul_of_one_le_right hCQ_nn (by
                rw [← div_le_iff₀ hζ_pos, one_div]
                exact hζ_inv)
          _ = (C_Q * ((n : ℝ) * ξ ^ n)) * ζ := by ring
      have hK_mul : 2 * (expandingDeg f : ℝ)⁻¹ ^ n ≤
          (2 * ((n : ℝ) * (expandingDeg f : ℝ)⁻¹ ^ n)) * ζ := by
        calc 2 * (expandingDeg f : ℝ)⁻¹ ^ n
            ≤ (2 * (expandingDeg f : ℝ)⁻¹ ^ n) * ((n : ℝ) * ζ) :=
              le_mul_of_one_le_right (by positivity) (by
                calc (1 : ℝ) = (n : ℝ) * (n : ℝ)⁻¹ := (mul_inv_cancel₀ hn_pos.ne').symm
                  _ ≤ (n : ℝ) * ζ := mul_le_mul_of_nonneg_left hζ_gt.le hn_pos.le)
          _ = (2 * ((n : ℝ) * (expandingDeg f : ℝ)⁻¹ ^ n)) * ζ := by ring
      calc charFunError f (sigma f) n ζ
          ≤ ((C_E + C_Pi) / Real.sqrt n) * ζ +
              ((C_B / Real.sqrt n) * Real.exp (-(1 / 16 : ℝ) * ζ ^ 2)) * ζ +
              (C_Q * ((n : ℝ) * ξ ^ n)) * ζ +
              (2 * ((n : ℝ) * (expandingDeg f : ℝ)⁻¹ ^ n)) * ζ := by
            nlinarith [hcomb, hdiv_pow, hQ_mul, hK_mul]
        _ = g ζ * ζ := by dsimp only [g, C₀]; ring
    have hC0_nn : 0 ≤ C₀ := by
      dsimp only [C₀, C_Pi, C_Q]
      have hPi_nn : 0 ≤ 128 * Real.exp D ^ 2 * ‖hHat f‖ / sigma f :=
        div_nonneg (by positivity) hσ.le
      have hQ_nn : 0 ≤ 2 * (2 * Real.exp D + 1) ^ twistedDecayStep f := by positivity
      exact add_nonneg (add_nonneg
        (div_nonneg (add_nonneg hCE_pos.le hPi_nn) hsqrt_pos.le)
        (mul_nonneg hQ_nn (mul_nonneg hn_pos.le (pow_nonneg hξ_mem.1.le _))))
        (by positivity)
    have hconst_int :
        ∫ _ζ in Set.Ioc (n : ℝ)⁻¹ T, C₀ ≤ C₀ * T := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hlt.le]
      have hlen : T - (n : ℝ)⁻¹ ≤ T := by linarith [inv_pos.mpr hn_pos]
      exact (mul_le_mul_of_nonneg_right hlen hC0_nn).trans_eq (mul_comm T C₀)
    have hexp_int :
        ∫ ζ in Set.Ioc (n : ℝ)⁻¹ T, (C_B / Real.sqrt n) * Real.exp (-(1 / 16 : ℝ) * ζ ^ 2) ≤
          (C_B / Real.sqrt n) * (2 * Real.sqrt Real.pi) := by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hint_exp := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 16)
      have hsub : Set.Ioc (n : ℝ)⁻¹ T ⊆ Set.Ioi (0 : ℝ) := fun ζ hζ ↦
        (inv_pos.mpr hn_pos).trans hζ.1
      have hle_ioi := setIntegral_mono_set hint_exp.integrableOn
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hsub.eventuallySubset
      have heval : ∫ ζ in Set.Ioi (0 : ℝ), Real.exp (-(1 / 16 : ℝ) * ζ ^ 2) =
          2 * Real.sqrt Real.pi := by
        rw [integral_gaussian_Ioi]
        have heq : Real.pi / (1 / 16 : ℝ) = 4 ^ 2 * Real.pi := by ring
        rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        ring
      exact hle_ioi.trans_eq heval
    have hmono :
        ∫ ζ in Set.Ioc (n : ℝ)⁻¹ T, charFunError f (sigma f) n ζ / ζ ≤
          (∫ _ζ in Set.Ioc (n : ℝ)⁻¹ T, C₀) +
            ∫ ζ in Set.Ioc (n : ℝ)⁻¹ T, (C_B / Real.sqrt n) * Real.exp (-(1 / 16 : ℝ) * ζ ^ 2) := by
      have hi1 : IntegrableOn (fun _ : ℝ ↦ C₀) (Set.Ioc (n : ℝ)⁻¹ T) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hi2 : IntegrableOn (fun ζ : ℝ ↦ (C_B / Real.sqrt n) * Real.exp (-(1 / 16 : ℝ) * ζ ^ 2))
          (Set.Ioc (n : ℝ)⁻¹ T) :=
        ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 16)).const_mul _).integrableOn
      have hadd := integral_add hi1 hi2
      have hmono0 := setIntegral_mono_on hint_lhs hint_g measurableSet_Ioc hpt
      exact hmono0.trans_eq hadd
    have hrpow_sqrt : (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt n = ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
      have hn14_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      rw [Real.sqrt_eq_rpow,
        show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.rpow_add hn_pos]
      field_simp [hn14_pos.ne']
    have hsqrt_le_14 : (Real.sqrt n)⁻¹ ≤ ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
      have hn14_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      exact inv_anti₀ hn14_pos (by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le h1n (by norm_num))
    have hterm1 : ((C_E + C_Pi) / Real.sqrt n) * T =
        ((C_E + C_Pi) * ε) / (n : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp only [T]
      calc ((C_E + C_Pi) / Real.sqrt n) * (ε * (n : ℝ) ^ (1 / 4 : ℝ))
          = ((C_E + C_Pi) * ε) * ((n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt n) := by ring
        _ = ((C_E + C_Pi) * ε) / (n : ℝ) ^ (1 / 4 : ℝ) := by
            rw [hrpow_sqrt]
            exact (div_eq_mul_inv _ _).symm
    have hterm2 : (C_B / Real.sqrt n) * (2 * Real.sqrt Real.pi) ≤
        (C_B * (2 * Real.sqrt Real.pi)) / (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [div_eq_mul_inv C_B, div_eq_mul_inv (C_B * (2 * Real.sqrt Real.pi))]
      calc C_B * (Real.sqrt n)⁻¹ * (2 * Real.sqrt Real.pi)
          = C_B * (2 * Real.sqrt Real.pi) * (Real.sqrt n)⁻¹ := by ring
        _ ≤ C_B * (2 * Real.sqrt Real.pi) * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hsqrt_le_14 (by positivity)
    have hinv_n_14 : (n : ℝ)⁻¹ * (n : ℝ) ^ (1 / 4 : ℝ) ≤ ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
      rw [inv_mul_eq_div, div_le_iff₀ hn_pos, mul_comm ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹,
        ← div_eq_mul_inv,
        show (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 - 1 / 4 : ℝ) by
          rw [Real.rpow_sub hn_pos, Real.rpow_one]]
      exact Real.rpow_le_rpow_of_exponent_le h1n (by norm_num)
    have hterm3 : (C_Q * ((n : ℝ) * ξ ^ n)) * T ≤ (C_Q * M_ξ * ε) / (n : ℝ) ^ (1 / 4 : ℝ) := by
      calc C_Q * ((n : ℝ) * ξ ^ n) * (ε * (n : ℝ) ^ (1 / 4 : ℝ))
          = C_Q * ε * ((n : ℝ) ^ 2 * ξ ^ n) * ((n : ℝ)⁻¹ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
            field_simp [hn_pos.ne']
        _ ≤ C_Q * ε * M_ξ * ((n : ℝ)⁻¹ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
            have hCQ_nn' : 0 ≤ C_Q := by dsimp only [C_Q]; positivity
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hMξ n) (mul_nonneg hCQ_nn' hε_pos.le))
              (by positivity)
        _ ≤ C_Q * ε * M_ξ * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
            have hCQ_nn' : 0 ≤ C_Q := by dsimp only [C_Q]; positivity
            exact mul_le_mul_of_nonneg_left hinv_n_14
              (mul_nonneg (mul_nonneg hCQ_nn' hε_pos.le) hMξ_pos.le)
        _ = (C_Q * M_ξ * ε) / (n : ℝ) ^ (1 / 4 : ℝ) := by rw [div_eq_mul_inv]; ring
    have hterm4 : (2 * ((n : ℝ) * (expandingDeg f : ℝ)⁻¹ ^ n)) * T ≤
        (2 * M_K * ε) / (n : ℝ) ^ (1 / 4 : ℝ) := by
      calc 2 * ((n : ℝ) * (expandingDeg f : ℝ)⁻¹ ^ n) * (ε * (n : ℝ) ^ (1 / 4 : ℝ))
          = 2 * ε * ((n : ℝ) ^ 2 * (expandingDeg f : ℝ)⁻¹ ^ n) *
              ((n : ℝ)⁻¹ * (n : ℝ) ^ (1 / 4 : ℝ)) := by
            field_simp [hn_pos.ne']
        _ ≤ 2 * ε * M_K * ((n : ℝ)⁻¹ * (n : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hMK n) (by positivity)) (by positivity)
        _ ≤ 2 * ε * M_K * ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_n_14 (by positivity)
        _ = (2 * M_K * ε) / (n : ℝ) ^ (1 / 4 : ℝ) := by rw [div_eq_mul_inv]; ring
    have hC0T : C₀ * T = ((C_E + C_Pi) / Real.sqrt n) * T +
        (C_Q * ((n : ℝ) * ξ ^ n)) * T +
        (2 * ((n : ℝ) * (expandingDeg f : ℝ)⁻¹ ^ n)) * T := by
      dsimp only [C₀]
      ring
    linarith [hmono, hconst_int, hexp_int, hC0T, hterm1, hterm2, hterm3, hterm4,
      show ((C_E + C_Pi) * ε) / (n : ℝ) ^ (1 / 4 : ℝ) +
          (C_B * (2 * Real.sqrt Real.pi)) / (n : ℝ) ^ (1 / 4 : ℝ) +
          (C_Q * M_ξ * ε) / (n : ℝ) ^ (1 / 4 : ℝ) +
          (2 * M_K * ε) / (n : ℝ) ^ (1 / 4 : ℝ) = C_tot / (n : ℝ) ^ (1 / 4 : ℝ) by
        dsimp only [C_tot]; ring]

/-- Full truncated Berry--Esseen characteristic-error integral bound: there exist $\varepsilon > 0$
and $C > 0$ such that $\int_0^{\varepsilon n^{1/4}} \frac{\mathcal{E}(\zeta)}{\zeta}\, d\zeta
\le C / n^{1/4}$ for every $n \ge 1$. -/
theorem exists_cutoff_integral_charFunError_div_le
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) (hσ : 0 < sigma f) :
    ∃ ε > 0, ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      ∫ ζ in Set.Ioc 0 (ε * (n : ℝ) ^ (1 / 4 : ℝ)),
        charFunError f (sigma f) n ζ / ζ ≤ C / (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hI₁⟩ := integral_Ioc_charFunError_div_near_zero_le hf hσ
  obtain ⟨ε, hε_pos, C₂, hC₂_pos, hI₂⟩ := exists_cutoff_integral_Ioc_charFunError_div_far_le hf hσ
  refine ⟨ε, hε_pos, C₁ + C₂, by positivity, fun {n} hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let T : ℝ := ε * (n : ℝ) ^ (1 / 4 : ℝ)
  have hI₁_le_14 : C₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ C₁ / (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [div_eq_mul_inv C₁, ← Real.rpow_neg hn_pos.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1n (by norm_num)) hC₁_pos.le
  rcases le_or_gt T (n : ℝ)⁻¹ with hle | hlt
  · have hsub : Set.Ioc 0 T ⊆ Set.Ioc 0 (n : ℝ)⁻¹ := Set.Ioc_subset_Ioc_right hle
    have hint1 : IntegrableOn (fun ζ : ℝ ↦ charFunError f (sigma f) n ζ / ζ)
        (Set.Ioc 0 (n : ℝ)⁻¹) :=
      integrableOn_charFunError_div_Ioc hf hσ hn (n : ℝ)⁻¹
    have hnn : ∀ ζ : ℝ, ζ ∈ Set.Ioc 0 (n : ℝ)⁻¹ →
        0 ≤ charFunError f (sigma f) n ζ / ζ := fun ζ hζ ↦ by
      rw [charFunError_apply]
      exact div_nonneg (norm_nonneg _) hζ.1.le
    have hle_I1 := setIntegral_mono_set hint1
      (ae_restrict_of_forall_mem measurableSet_Ioc hnn) hsub.eventuallySubset
    have hC2_nn : 0 ≤ C₂ / (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
    calc ∫ ζ in Set.Ioc 0 T, charFunError f (sigma f) n ζ / ζ
        ≤ ∫ ζ in Set.Ioc 0 (n : ℝ)⁻¹, charFunError f (sigma f) n ζ / ζ := hle_I1
      _ ≤ C₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := hI₁ hn
      _ ≤ C₁ / (n : ℝ) ^ (1 / 4 : ℝ) := hI₁_le_14
      _ ≤ (C₁ + C₂) / (n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [add_div]
          linarith
  · have hint_T : IntegrableOn (fun ζ : ℝ ↦ charFunError f (sigma f) n ζ / ζ)
        (Set.Ioc 0 T) :=
      integrableOn_charFunError_div_Ioc hf hσ hn T
    have hint1 : IntegrableOn (fun ζ : ℝ ↦ charFunError f (sigma f) n ζ / ζ)
        (Set.Ioc 0 (n : ℝ)⁻¹) :=
      hint_T.mono_set (Set.Ioc_subset_Ioc_right hlt.le)
    have hint2 : IntegrableOn (fun ζ : ℝ ↦ charFunError f (sigma f) n ζ / ζ)
        (Set.Ioc (n : ℝ)⁻¹ T) :=
      hint_T.mono_set (Set.Ioc_subset_Ioc_left (inv_nonneg.mpr hn_pos.le))
    have hunion : Set.Ioc (0 : ℝ) T = Set.Ioc 0 (n : ℝ)⁻¹ ∪ Set.Ioc (n : ℝ)⁻¹ T :=
      (Set.Ioc_union_Ioc_eq_Ioc (inv_nonneg.mpr hn_pos.le) hlt.le).symm
    have hsplit :
        ∫ ζ in Set.Ioc 0 T, charFunError f (sigma f) n ζ / ζ =
          (∫ ζ in Set.Ioc 0 (n : ℝ)⁻¹, charFunError f (sigma f) n ζ / ζ) +
            ∫ ζ in Set.Ioc (n : ℝ)⁻¹ T, charFunError f (sigma f) n ζ / ζ := by
      rw [hunion]
      exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2
    rw [hsplit]
    calc (∫ ζ in Set.Ioc 0 (n : ℝ)⁻¹, charFunError f (sigma f) n ζ / ζ) +
          ∫ ζ in Set.Ioc (n : ℝ)⁻¹ T, charFunError f (sigma f) n ζ / ζ
        ≤ C₁ * (n : ℝ) ^ (-(3 / 2 : ℝ)) + C₂ / (n : ℝ) ^ (1 / 4 : ℝ) :=
          add_le_add (hI₁ hn) (hI₂ hn)
      _ ≤ C₁ / (n : ℝ) ^ (1 / 4 : ℝ) + C₂ / (n : ℝ) ^ (1 / 4 : ℝ) :=
          add_le_add hI₁_le_14 le_rfl
      _ = (C₁ + C₂) / (n : ℝ) ^ (1 / 4 : ℝ) := (add_div C₁ C₂ _).symm

end SpectralTailAndFullIntegral

end Papers.arxiv_2511_15662

end
