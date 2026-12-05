module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Desmond A. Johnston,
   "Partition Function Zeros of Paths and Normalization Zeros of ASEPS", arXiv:2501.14953 (v1),
   https://arxiv.org/abs/2501.14953v1, DOI: https://doi.org/10.3390/e27020183. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14953.Defs
public import Papers.arxiv_2501_14953.DyckPaths
public import Papers.arxiv_2501_14953.DyckLimits

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Dyck Walk Critical and Supercritical Thermodynamic Limits

Thermodynamic limits `lim_{S → ∞} (ln Z_S(1/v)) / S = Re ψ_D(v)` and
`lim_{S → ∞} ⟨N⟩_{S,v} / S = m(v)` in the critical (`v = 1 / 2`) and supercritical (`v > 1 / 2`)
regimes, using central binomial bounds at `v = 1 / 2` and the exact ballot formula for
`canonicalPartition` weights at `v > 1 / 2`.

## Main declarations

- `dyckThermoPotential_tendsto_half`, `dyckOrderParam_tendsto_half`: critical limits at
  `v = 1 / 2`.
- `dyckThermoPotential_tendsto_gt_half`, `dyckOrderParam_tendsto_gt_half`: supercritical limits
  for `v > 1 / 2`.
- `canonicalPartition_dyck_le_dyadic`, `summable_succ_sq_mul_pow`, `dyck_ge_catalan_mul_inv`:
  ballot dyadic bound, geometric-square summability, and Catalan lower bound.

## Source correspondence

- `arxiv-final.tex` (`arXiv:2501.14953v1`), Section 1, Equation (3)
  (line 60), and Section 5, Equations (46)--(49) (lines 455--510).
-/

public section

namespace Papers.arxiv_2501_14953

open scoped BigOperators

/-! ### Critical Regime `v = 1 / 2` Thermodynamic Limits -/

private theorem real_log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]; norm_num
  linarith [Real.log_le_sub_one_of_pos hrt]

private theorem tendsto_inv_sqrt_zero :
    Filter.Tendsto (fun S : ℕ ↦ (Real.sqrt S)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private theorem sqrt_div_nat_eq {S : ℕ} (hS : 1 ≤ S) :
    Real.sqrt S / (S : ℝ) = (Real.sqrt S)⁻¹ := by
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
  have hrt : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
  calc Real.sqrt S / (S : ℝ)
      = Real.sqrt S / (Real.sqrt S * Real.sqrt S) := by rw [Real.mul_self_sqrt hSpos.le]
    _ = (Real.sqrt S)⁻¹ := by rw [div_mul_cancel_left₀ hrt.ne']

private theorem centralBinom_lower_bound (n : ℕ) :
    (4 : ℝ) ^ n / (2 * (n : ℝ) + 1) ≤ (Nat.choose (2 * n) n : ℝ) := by
  have hle : 2 ^ (2 * n) ≤ (2 * n + 1) * Nat.choose (2 * n) n := by
    calc 2 ^ (2 * n) = ∑ m ∈ Finset.range (2 * n + 1), (2 * n).choose m :=
          (Nat.sum_range_choose (2 * n)).symm
      _ ≤ ∑ _m ∈ Finset.range (2 * n + 1), (2 * n).choose n := Finset.sum_le_sum fun m _ ↦ by
          have hmid := Nat.choose_le_middle m (2 * n)
          rwa [show (2 * n) / 2 = n by omega] at hmid
      _ = (2 * n + 1) * Nat.choose (2 * n) n := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hle_r : (4 : ℝ) ^ n ≤ (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ) := by
    have hnat : 4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n := by
      calc 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
        _ ≤ (2 * n + 1) * Nat.choose (2 * n) n := hle
    exact_mod_cast hnat
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1)).mpr (by linarith)

private theorem centralBinom_sq_ge {S : ℕ} (hS : 1 ≤ S) :
    (1 / 4 : ℝ) ≤ (S : ℝ) * ((Nat.choose (2 * S) S : ℝ) / 4 ^ S) ^ 2 := by
  induction S, hS using Nat.le_induction with
  | base => norm_num [Nat.choose_two_right]
  | succ k hk ih =>
    let a0 : ℝ := (Nat.choose (2 * k) k : ℝ) / 4 ^ k
    let a1 : ℝ := (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / 4 ^ (k + 1)
    have hcb := Nat.succ_mul_centralBinom_succ k
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hcb
    have hcb_r : ((k + 1 : ℕ) : ℝ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by exact_mod_cast hcb
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hstep : a1 = (2 * (k : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ)) * a0 := by
      dsimp [a0, a1]; rw [pow_succ]
      have h1 : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
          2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        rw [eq_div_iff hk1]; linarith [hcb_r]
      rw [h1]; field_simp [hk1, h4k]; ring
    have hdiff : ((k + 1 : ℕ) : ℝ) * a1 ^ 2 - (k : ℝ) * a0 ^ 2 =
        a0 ^ 2 / (4 * ((k + 1 : ℕ) : ℝ)) := by
      rw [hstep, Nat.cast_add, Nat.cast_one]; field_simp [hk1]; ring
    have hnn : 0 ≤ a0 ^ 2 / (4 * ((k + 1 : ℕ) : ℝ)) := by positivity
    change (1 / 4 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * a1 ^ 2
    linarith [ih, hdiff, hnn]

/-- Critical thermodynamic limit `lim_{S → ∞} (ln Z_S(2)) / S = Re ψ_D(1/2) = ln 4` at
`v = 1 / 2` (Eqs. (3), (46)). -/
theorem dyckThermoPotential_tendsto_half :
    Filter.Tendsto
      (fun S : ℕ ↦
        Real.log
          (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S
            ((1 / 2 : ℝ)⁻¹ : ℂ)).re / (S : ℝ))
      Filter.atTop (nhds (dyckThermoPotential (1 / 2 : ℝ)).re) := by
  have hpot : (dyckThermoPotential (1 / 2 : ℝ)).re = Real.log 4 := by
    rw [dyckThermoPotential_def, ite_eq_right_iff.mpr (fun h ↦ by
      simp only [Complex.ofReal_re] at h; linarith [h.1]), Complex.ofReal_re]
  rw [hpot]
  have hlo : Filter.Tendsto (fun S : ℕ ↦ Real.log 4 - (2 * Real.sqrt 3) * (Real.sqrt S)⁻¹)
      Filter.atTop (nhds (Real.log 4)) := by
    simpa using (tendsto_const_nhds (x := Real.log 4)).sub
      ((tendsto_const_nhds (x := 2 * Real.sqrt 3)).mul tendsto_inv_sqrt_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    have hinv2 : ((1 / 2 : ℝ)⁻¹ : ℂ) = 2 := by norm_num
    rw [hinv2, fixedParticlePartition_dyck_two hS, Complex.natCast_re]
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
    have h2S1 : (0 : ℝ) < 2 * (S : ℝ) + 1 := by positivity
    have hlog_le := Real.log_le_log (by positivity) (centralBinom_lower_bound S)
    rw [Real.log_div (by positivity) h2S1.ne', Real.log_pow] at hlog_le
    have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
    have hrt_le : Real.sqrt (2 * (S : ℝ) + 1) ≤ Real.sqrt 3 * Real.sqrt S := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
    have hlog_bound : Real.log (2 * (S : ℝ) + 1) ≤ 2 * Real.sqrt 3 * Real.sqrt S := by
      linarith [real_log_le_two_sqrt h2S1]
    have hdiv_le : Real.log (2 * (S : ℝ) + 1) / (S : ℝ) ≤ 2 * Real.sqrt 3 * (Real.sqrt S)⁻¹ := by
      calc Real.log (2 * (S : ℝ) + 1) / (S : ℝ)
          ≤ (2 * Real.sqrt 3 * Real.sqrt S) / (S : ℝ) := by gcongr
        _ = 2 * Real.sqrt 3 * (Real.sqrt S)⁻¹ := by rw [mul_div_assoc, sqrt_div_nat_eq hS]
    have hdiv_main : Real.log 4 - Real.log (2 * (S : ℝ) + 1) / (S : ℝ) ≤
        Real.log (Nat.choose (2 * S) S : ℝ) / (S : ℝ) := by
      rw [le_div_iff₀ hSpos, sub_mul, div_mul_cancel₀ _ hSpos.ne']; linarith
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    have hinv2 : ((1 / 2 : ℝ)⁻¹ : ℂ) = 2 := by norm_num
    rw [hinv2, fixedParticlePartition_dyck_two hS, Complex.natCast_re]
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
    have hcb_pos : (0 : ℝ) < Nat.choose (2 * S) S :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hup : (Nat.choose (2 * S) S : ℝ) ≤ (4 : ℝ) ^ S := by
      exact_mod_cast le_trans (Nat.choose_le_two_pow (2 * S) S)
        (by rw [show (4 : ℕ) ^ S = 2 ^ (2 * S) by rw [pow_mul]; norm_num])
    have hlog_up := Real.log_le_log hcb_pos hup
    rw [Real.log_pow] at hlog_up
    exact (div_le_iff₀ hSpos).mpr (by linarith)

/-- Critical order parameter limit `lim_{S → ∞} ⟨N⟩_{S,1/2} / S = m(1/2) = 0` at `v = 1/2`
(Eqs. (47), (49)). -/
theorem dyckOrderParam_tendsto_half :
    Filter.Tendsto (fun S : ℕ ↦ dyckMeanExcursions S (1 / 2) / (S : ℝ)) Filter.atTop
      (nhds (dyckOrderParam (1 / 2))) := by
  have hm : dyckOrderParam (1 / 2) = 0 := by
    rw [dyckOrderParam_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]; norm_num
  rw [hm]
  have hup : Filter.Tendsto (fun S : ℕ ↦ 2 * (Real.sqrt S)⁻¹) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_sqrt_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    rw [dyckMeanExcursions_def]
    have hpos := fixedParticlePartition_dyck_pos hS (by norm_num : (0 : ℝ) < 1 / 2)
    have hnum : 0 ≤ ∑ N ∈ Finset.Icc 1 S,
        (N : ℝ) * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re *
          (1 / 2 : ℝ)⁻¹ ^ N := Finset.sum_nonneg fun N _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (canonicalPartition_dyck_re_nonneg S N))
        (by positivity)
    exact div_nonneg (div_nonneg hnum hpos.le) (Nat.cast_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
    have hcb_pos : (0 : ℝ) < Nat.choose (2 * S) S :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hinv2 : ((1 / 2 : ℝ)⁻¹ : ℂ) = 2 := by norm_num
    have hmean_eq : dyckMeanExcursions S (1 / 2) =
        ((4 : ℝ) ^ S - (Nat.choose (2 * S) S : ℝ)) / (Nat.choose (2 * S) S : ℝ) := by
      rw [dyckMeanExcursions_def, hinv2, fixedParticlePartition_dyck_two hS, Complex.natCast_re]
      congr 1; simpa [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] using dyck_sum_N_mul_two_pow S
    rw [hmean_eq]
    have hrtS : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
    have hhalf_sq : (1 / 2 : ℝ) ^ 2 ≤
        (Real.sqrt S * ((Nat.choose (2 * S) S : ℝ) / 4 ^ S)) ^ 2 := by
      calc (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
        _ ≤ (S : ℝ) * ((Nat.choose (2 * S) S : ℝ) / 4 ^ S) ^ 2 := centralBinom_sq_ge hS
        _ = (Real.sqrt S * ((Nat.choose (2 * S) S : ℝ) / 4 ^ S)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hSpos.le]
    have hle_half : 1 / 2 ≤ Real.sqrt S * ((Nat.choose (2 * S) S : ℝ) / 4 ^ S) := by
      nlinarith [mul_nonneg hrtS.le (div_nonneg hcb_pos.le (by positivity : (0 : ℝ) ≤ 4 ^ S))]
    have h4pos : (0 : ℝ) < 4 ^ S := by positivity
    have hprod_le : (4 : ℝ) ^ S ≤ 2 * Real.sqrt S * (Nat.choose (2 * S) S : ℝ) := by
      calc (4 : ℝ) ^ S = 2 * (1 / 2) * 4 ^ S := by ring
        _ ≤ 2 * (Real.sqrt S * ((Nat.choose (2 * S) S : ℝ) / 4 ^ S)) * 4 ^ S := by gcongr
        _ = 2 * Real.sqrt S * (Nat.choose (2 * S) S : ℝ) := by field_simp [h4pos.ne']
    calc ((4 : ℝ) ^ S - (Nat.choose (2 * S) S : ℝ)) / (Nat.choose (2 * S) S : ℝ) / (S : ℝ)
        ≤ (4 : ℝ) ^ S / ((Nat.choose (2 * S) S : ℝ) * (S : ℝ)) := by
            rw [div_div]
            exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg hcb_pos.le hSpos.le)
      _ ≤ (2 * Real.sqrt S * (Nat.choose (2 * S) S : ℝ)) /
            ((Nat.choose (2 * S) S : ℝ) * (S : ℝ)) := by gcongr
      _ = 2 * (Real.sqrt S)⁻¹ := by
            rw [show (2 * Real.sqrt S * (Nat.choose (2 * S) S : ℝ)) /
                ((Nat.choose (2 * S) S : ℝ) * (S : ℝ)) = 2 * (Real.sqrt S / (S : ℝ)) by
              field_simp [hcb_pos.ne', hSpos.ne'], sqrt_div_nat_eq hS]

/-! ### Supercritical Regime `1 / 2 < v` Thermodynamic Limits -/

private theorem canonicalPartition_dyck_self (S : ℕ) :
    canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S S = 1 := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [canonicalPartition_succ_boxes, Nat.add_sub_cancel_left, Finset.Icc_self,
      Finset.sum_singleton, Nat.add_sub_cancel, dyckExcursionWeight_succ, catalan_zero]
    simpa using ih

private theorem canonicalPartition_dyck_pascal {S p : ℕ} (hS : 1 ≤ S) (hp : 1 ≤ p) :
    canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S p =
      canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) (S - 1) (p - 1) +
        canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (p + 1) := by
  let wD : ℕ → ℂ := fun s ↦ (dyckExcursionWeight s : ℂ)
  let b : ℕ → ℂ := fun n ↦
    (if n = 0 then 0 else canonicalPartition wD (n - 1) (p - 1)) + canonicalPartition wD n (p + 1)
  have hb_eq : canonicalPartition wD S p = b S := by
    refine hasSum_pow_coeff_eq (r := 1 / 4) (by norm_num)
      (fun z hz ↦ hasSum_dyck_pow hz p) (fun z hz ↦ ?_) S
    have hshift : HasSum
        (fun n : ℕ ↦ (if n = 0 then 0 else canonicalPartition wD (n - 1) (p - 1)) * z ^ n)
        (z * dyckExcursionGenFun z ^ (p - 1)) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [Finset.sum_range_one, pow_succ', mul_left_comm, mul_assoc] using
        (hasSum_dyck_pow hz (p - 1)).mul_left z
    have hadd := hshift.add (hasSum_dyck_pow hz (p + 1))
    have hfun : z * dyckExcursionGenFun z ^ (p - 1) + dyckExcursionGenFun z ^ (p + 1) =
        dyckExcursionGenFun z ^ p := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
      rw [Nat.add_comm 1 q, Nat.add_sub_cancel]
      calc z * dyckExcursionGenFun z ^ q + dyckExcursionGenFun z ^ (q + 1 + 1)
          = dyckExcursionGenFun z ^ q * (z + dyckExcursionGenFun z ^ 2) := by
              rw [pow_add, pow_add]; ring
        _ = dyckExcursionGenFun z ^ q * dyckExcursionGenFun z := by rw [← dyckExcursionGenFun_quad]
        _ = dyckExcursionGenFun z ^ (q + 1) := by rw [pow_succ]
    rw [hfun] at hadd; exact hadd.congr_fun fun n ↦ by dsimp [b]; ring
  dsimp [b, wD] at hb_eq
  split_ifs at hb_eq with h0
  · omega
  · exact hb_eq

private theorem canonicalPartition_dyck_ballot_one {S : ℕ} (hS : 1 ≤ S) :
    (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S 1).re *
      ((S.factorial : ℝ) * ((S - 1).factorial : ℝ)) = ((2 * S - 2).factorial : ℝ) := by
  have hw : dyckExcursionWeight S = (catalan (S - 1) : ℝ) := by
    obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hS
    rw [Nat.add_comm 1 K, dyckExcursionWeight_succ, Nat.add_sub_cancel]
  rw [canonicalPartition_dyck_one hS, hw]
  have hcb := succ_mul_catalan_eq_centralBinom (S - 1)
  rw [Nat.sub_add_cancel hS, Nat.centralBinom_eq_two_mul_choose] at hcb
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : S - 1 ≤ 2 * (S - 1))
  rw [show 2 * (S - 1) - (S - 1) = S - 1 by omega, ← hcb] at hch
  have hfac : S * (S - 1).factorial = S.factorial := by
    conv_rhs => rw [← Nat.sub_add_cancel hS, Nat.factorial_succ, Nat.sub_add_cancel hS]
  have hnat : catalan (S - 1) * (S.factorial * (S - 1).factorial) = (2 * S - 2).factorial := by
    calc catalan (S - 1) * (S.factorial * (S - 1).factorial)
        = S * catalan (S - 1) * (S - 1).factorial * (S - 1).factorial := by rw [← hfac]; ring
      _ = (2 * (S - 1)).factorial := hch
      _ = (2 * S - 2).factorial := by rw [show 2 * (S - 1) = 2 * S - 2 by omega]
  exact_mod_cast hnat

private theorem canonicalPartition_dyck_ballot_nat_aux (m : ℕ) :
    ∀ k : ℕ, k ≤ m →
      let S := m + 1
      let p := S - k
      (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S p).re *
        ((S.factorial : ℝ) * ((S - p).factorial : ℝ)) =
          (p : ℝ) * ((2 * S - 1 - p).factorial : ℝ) := by
  induction m with
  | zero =>
    intro k hk; obtain rfl : k = 0 := by omega
    simp [canonicalPartition_dyck_self]
  | succ m ihm =>
    intro k hk
    induction k with
    | zero =>
      dsimp only
      rw [Nat.sub_zero, canonicalPartition_dyck_self, Complex.one_re, one_mul, Nat.sub_self,
        Nat.factorial_zero, Nat.cast_one, mul_one,
        show 2 * (m + 1 + 1) - 1 - (m + 1 + 1) = m + 1 by omega,
        Nat.factorial_succ (m + 1), Nat.cast_mul]
    | succ k ihk =>
      dsimp only; let S : ℕ := m + 2; let p : ℕ := S - (k + 1)
      change (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S p).re *
          ((S.factorial : ℝ) * ((S - p).factorial : ℝ)) =
        (p : ℝ) * ((2 * S - 1 - p).factorial : ℝ)
      by_cases hp_eq : p = 1
      · rw [hp_eq, Nat.cast_one, one_mul, show 2 * S - 1 - 1 = 2 * S - 2 by omega]
        exact canonicalPartition_dyck_ballot_one (by dsimp [S]; omega)
      · have hp1 : 1 ≤ p := by dsimp [p, S]; omega
        have hp2 : 2 ≤ p := by omega
        have hpS : p ≤ S := by dsimp [p, S]; omega
        have hpas := congrArg Complex.re
          (canonicalPartition_dyck_pascal (S := S) (p := p) (by dsimp [S]; omega) hp1)
        rw [Complex.add_re] at hpas
        have ih1 := ihm (k + 1) (by dsimp [p, S] at hp2; omega)
        dsimp only at ih1
        rw [show m + 1 = S - 1 by dsimp [S],
          show S - 1 - (k + 1) = p - 1 by dsimp [p, S]; omega,
          show 2 * (S - 1) - 1 - (p - 1) = 2 * S - 2 - p by dsimp [S]; omega,
          show S - 1 - (p - 1) = S - p by dsimp [p, S]; omega] at ih1
        have ih2 := ihk (by omega); dsimp only at ih2
        rw [show m + 1 + 1 = S by rfl, show S - k = p + 1 by dsimp [p, S]; omega,
          show 2 * S - 1 - (p + 1) = 2 * S - 2 - p by dsimp [S]; omega] at ih2
        have hSfac : (S.factorial : ℝ) = (S : ℝ) * ((S - 1).factorial : ℝ) := by
          have hn : S.factorial = S * (S - 1).factorial := by
            conv_lhs => rw [show S = (S - 1) + 1 by dsimp [S], Nat.factorial_succ,
              show S - 1 + 1 = S by dsimp [S]]
          exact_mod_cast hn
        have hDfac : ((S - p).factorial : ℝ) =
            ((S : ℝ) - (p : ℝ)) * ((S - (p + 1)).factorial : ℝ) := by
          have hn : (S - p).factorial = (S - p) * (S - (p + 1)).factorial := by
            conv_lhs => rw [show S - p = (S - (p + 1)) + 1 by dsimp [p, S]; omega,
              Nat.factorial_succ, show S - (p + 1) + 1 = S - p by dsimp [p, S]; omega]
          have hnr : ((S - p).factorial : ℝ) =
              ((S - p : ℕ) : ℝ) * ((S - (p + 1)).factorial : ℝ) := by exact_mod_cast hn
          rwa [Nat.cast_sub hpS] at hnr
        have hMfac : ((2 * S - 1 - p).factorial : ℝ) =
            (2 * (S : ℝ) - 1 - (p : ℝ)) * ((2 * S - 2 - p).factorial : ℝ) := by
          have hn : (2 * S - 1 - p).factorial =
              (2 * S - 1 - p) * (2 * S - 2 - p).factorial := by
            conv_lhs => rw [show 2 * S - 1 - p = (2 * S - 2 - p) + 1 by dsimp [p, S]; omega,
              Nat.factorial_succ, show 2 * S - 2 - p + 1 = 2 * S - 1 - p by dsimp [p, S]; omega]
          have hnr : ((2 * S - 1 - p).factorial : ℝ) =
              ((2 * S - 1 - p : ℕ) : ℝ) * ((2 * S - 2 - p).factorial : ℝ) := by exact_mod_cast hn
          rwa [Nat.cast_sub (by dsimp [p, S]; omega), Nat.cast_sub (by dsimp [S]; omega),
            Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hnr
        have hterm1 :
            (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) (S - 1) (p - 1)).re *
              ((S.factorial : ℝ) * ((S - p).factorial : ℝ)) =
            ((p : ℝ) - 1) * (S : ℝ) * ((2 * S - 2 - p).factorial : ℝ) := by
          calc _ = (S : ℝ) * ((canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ))
                (S - 1) (p - 1)).re * (((S - 1).factorial : ℝ) * ((S - p).factorial : ℝ))) := by
                  rw [hSfac]; ring
            _ = (S : ℝ) * (((p - 1 : ℕ) : ℝ) * ((2 * S - 2 - p).factorial : ℝ)) := by rw [ih1]
            _ = ((p : ℝ) - 1) * (S : ℝ) * ((2 * S - 2 - p).factorial : ℝ) := by
                  rw [Nat.cast_sub hp1, Nat.cast_one]; ring
        have hterm2 : (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (p + 1)).re *
            ((S.factorial : ℝ) * ((S - p).factorial : ℝ)) =
            ((p : ℝ) + 1) * ((S : ℝ) - (p : ℝ)) * ((2 * S - 2 - p).factorial : ℝ) := by
          calc _ = ((S : ℝ) - (p : ℝ)) * ((canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ))
                S (p + 1)).re * ((S.factorial : ℝ) * ((S - (p + 1)).factorial : ℝ))) := by
                  rw [hDfac]; ring
            _ = ((S : ℝ) - (p : ℝ)) *
                  (((p + 1 : ℕ) : ℝ) * ((2 * S - 2 - p).factorial : ℝ)) := by rw [ih2]
            _ = ((p : ℝ) + 1) * ((S : ℝ) - (p : ℝ)) * ((2 * S - 2 - p).factorial : ℝ) := by
                  push_cast; ring
        rw [hpas, add_mul, hterm1, hterm2, hMfac]; ring

private theorem canonicalPartition_dyck_ballot_nat {S p : ℕ} (hS : 1 ≤ S) (hp1 : 1 ≤ p)
    (hpS : p ≤ S) :
    (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S p).re *
      ((S.factorial : ℝ) * ((S - p).factorial : ℝ)) =
        (p : ℝ) * ((2 * S - 1 - p).factorial : ℝ) := by
  have h := canonicalPartition_dyck_ballot_nat_aux (S - 1) (S - p) (by omega)
  dsimp only at h
  rwa [show S - 1 + 1 = S by omega, show S - (S - p) = p by omega] at h

/-- Dyadic ballot bound `Z_{S,p} ≤ p * 2^{-(p-1)} * C_{S-1}` for `1 ≤ p ≤ S`. -/
theorem canonicalPartition_dyck_le_dyadic {S p : ℕ} (hS : 1 ≤ S) (hp1 : 1 ≤ p) (hpS : p ≤ S) :
    (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S p).re ≤
      (p : ℝ) * (2 : ℝ)⁻¹ ^ (p - 1) * (catalan (S - 1) : ℝ) := by
  induction p with
  | zero => omega
  | succ q ih =>
    by_cases hq0 : q = 0
    · subst hq0; rw [canonicalPartition_dyck_one hS]
      obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hS
      rw [Nat.add_comm 1 K, dyckExcursionWeight_succ, Nat.add_sub_cancel]; simp
    · have hq1 : 1 ≤ q := by omega
      have ihq := ih hq1 (by omega)
      have hb_q := canonicalPartition_dyck_ballot_nat hS hq1 (by omega)
      have hb_q1 := canonicalPartition_dyck_ballot_nat hS hp1 hpS
      have hDfac : ((S - q).factorial : ℝ) =
          ((S - q : ℕ) : ℝ) * ((S - (q + 1)).factorial : ℝ) := by
        have hn : (S - q).factorial = (S - q) * (S - (q + 1)).factorial := by
          conv_lhs => rw [show S - q = (S - (q + 1)) + 1 by omega, Nat.factorial_succ,
            show S - (q + 1) + 1 = S - q by omega]
        exact_mod_cast hn
      have hMfac : ((2 * S - 1 - q).factorial : ℝ) =
          ((2 * S - 1 - q : ℕ) : ℝ) * ((2 * S - 1 - (q + 1)).factorial : ℝ) := by
        have hn : (2 * S - 1 - q).factorial =
            (2 * S - 1 - q) * (2 * S - 1 - (q + 1)).factorial := by
          conv_lhs => rw [show 2 * S - 1 - q = (2 * S - 1 - (q + 1)) + 1 by omega,
            Nat.factorial_succ, show 2 * S - 1 - (q + 1) + 1 = 2 * S - 1 - q by omega]
        exact_mod_cast hn
      let F : ℝ := (S.factorial : ℝ) * ((S - (q + 1)).factorial : ℝ)
      have hFpos : 0 < F := by positivity
      have hprod_eq : ((q : ℝ) * ((2 * S - 1 - q : ℕ) : ℝ) *
          (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (q + 1)).re) * F =
          (((q + 1 : ℕ) : ℝ) * ((S - q : ℕ) : ℝ) *
            (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S q).re) * F := by
        calc _ = (q : ℝ) * ((2 * S - 1 - q : ℕ) : ℝ) *
              ((canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (q + 1)).re *
                ((S.factorial : ℝ) * ((S - (q + 1)).factorial : ℝ))) := by dsimp [F]; ring
          _ = (q : ℝ) * ((2 * S - 1 - q : ℕ) : ℝ) *
                (((q + 1 : ℕ) : ℝ) * ((2 * S - 1 - (q + 1)).factorial : ℝ)) := by rw [hb_q1]
          _ = ((q + 1 : ℕ) : ℝ) * ((q : ℝ) * ((2 * S - 1 - q).factorial : ℝ)) := by
                rw [hMfac]; ring
          _ = ((q + 1 : ℕ) : ℝ) * ((canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ))
                S q).re * ((S.factorial : ℝ) * ((S - q).factorial : ℝ))) := by rw [← hb_q]
          _ = _ := by rw [hDfac]; dsimp [F]; ring
      have hratio := mul_right_cancel₀ hFpos.ne' hprod_eq
      have hSq_le : 2 * ((S - q : ℕ) : ℝ) ≤ ((2 * S - 1 - q : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * (S - q) ≤ 2 * S - 1 - q)
      have hq_pow : (2 : ℝ)⁻¹ ^ q = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (q - 1) := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq1
        rw [Nat.add_comm 1 r, Nat.add_sub_cancel, pow_succ']
      have hprod_le : ((q : ℝ) * ((2 * S - 1 - q : ℕ) : ℝ)) *
          (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (q + 1)).re ≤
          ((q : ℝ) * ((2 * S - 1 - q : ℕ) : ℝ)) *
            (((q + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ q * (catalan (S - 1) : ℝ)) := by
        rw [hratio]
        have h1 : (((q + 1 : ℕ) : ℝ) * ((S - q : ℕ) : ℝ)) *
            (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S q).re ≤
            (((q + 1 : ℕ) : ℝ) * (((2 * S - 1 - q : ℕ) : ℝ) / 2)) *
              ((q : ℝ) * (2 : ℝ)⁻¹ ^ (q - 1) * (catalan (S - 1) : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) ihq
            (canonicalPartition_dyck_re_nonneg S q) (by positivity)
        refine h1.trans_eq ?_; rw [hq_pow]; ring
      simpa using le_of_mul_le_mul_left hprod_le
        (mul_pos (Nat.cast_pos.mpr hq1) (Nat.cast_pos.mpr (by omega : 0 < 2 * S - 1 - q)))

/-- Summability of `(m + 1)^2 r^m` for `0 ≤ r < 1`. -/
theorem summable_succ_sq_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * r ^ m := by
  have hrn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h0 := summable_geometric_of_lt_one hr0 hr1
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hrn
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hrn
  exact ((h2.add (h1.mul_left 2)).add h0).congr fun m ↦ by
    simp only [pow_one]; push_cast; ring

/-- Catalan lower bound `C_{S-1} v⁻¹ ≤ Z_S(1/v)` for `S ≥ 1` and `v > 0`. -/
theorem dyck_ge_catalan_mul_inv {S : ℕ} (hS : 1 ≤ S) {v : ℝ} (hv : 0 < v) :
    (catalan (S - 1) : ℝ) * v⁻¹ ≤
      (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (v⁻¹ : ℂ)).re := by
  rw [fixedParticlePartition_dyck_re]
  have h1 : (catalan (S - 1) : ℝ) * v⁻¹ =
      (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S 1).re * v⁻¹ ^ 1 := by
    rw [canonicalPartition_dyck_one hS, pow_one, ← Nat.sub_add_cancel hS, dyckExcursionWeight_succ,
      Nat.add_sub_cancel]
  rw [h1]
  exact Finset.single_le_sum (fun N _ ↦
    mul_nonneg (canonicalPartition_dyck_re_nonneg S N) (by positivity))
    (Finset.mem_Icc.mpr ⟨le_rfl, hS⟩)

private theorem dyck_gt_half_moment_le {S : ℕ} (hS : 1 ≤ S) {v : ℝ} (hv : 1 / 2 < v) :
    ∑ N ∈ Finset.Icc 1 S,
        (N : ℝ) * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * v⁻¹ ^ N ≤
      (catalan (S - 1) : ℝ) * v⁻¹ *
        ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 * (2 * v)⁻¹ ^ m := by
  let r : ℝ := (2 * v)⁻¹
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hsum := summable_succ_sq_mul_pow hr0 hr1
  calc ∑ N ∈ Finset.Icc 1 S,
        (N : ℝ) * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * v⁻¹ ^ N
      ≤ ∑ N ∈ Finset.Icc 1 S,
          ((catalan (S - 1) : ℝ) * v⁻¹) * (((N : ℝ) ^ 2) * r ^ (N - 1)) := by
          refine Finset.sum_le_sum fun N hN ↦ ?_
          obtain ⟨hN1, hNS⟩ := Finset.mem_Icc.mp hN
          have hle := canonicalPartition_dyck_le_dyadic hS hN1 hNS
          have hNpow : v⁻¹ ^ N = v⁻¹ * v⁻¹ ^ (N - 1) := by
            nth_rw 1 [← Nat.sub_add_cancel hN1]; rw [pow_succ']
          have hterm :
              (N : ℝ) * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re *
                v⁻¹ ^ N ≤
              (N : ℝ) * ((N : ℝ) * (2 : ℝ)⁻¹ ^ (N - 1) * (catalan (S - 1) : ℝ)) *
                v⁻¹ ^ N := by gcongr
          refine hterm.trans_eq ?_; rw [hNpow]; dsimp [r]; rw [mul_inv, mul_pow]; ring
    _ = ((catalan (S - 1) : ℝ) * v⁻¹) *
          ∑ N ∈ Finset.Icc 1 S, ((N : ℝ) ^ 2) * r ^ (N - 1) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((catalan (S - 1) : ℝ) * v⁻¹) *
          ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 * r ^ m := by
          gcongr
          have hsum_eq : ∑ N ∈ Finset.Icc 1 S, ((N : ℝ) ^ 2) * r ^ (N - 1) =
              ∑ m ∈ Finset.range S, ((m + 1 : ℕ) : ℝ) ^ 2 * r ^ m := by
            refine Finset.sum_nbij' (fun N ↦ N - 1) (fun m ↦ m + 1)
              (fun _ hN ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hN ⊢; omega)
              (fun _ hm ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
              (fun _ hN ↦ by simp only [Finset.mem_Icc] at hN; omega)
              (fun _ _ ↦ by omega) fun N hN ↦ by
                rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hN).1]
          rw [hsum_eq]
          exact hsum.sum_le_tsum (Finset.range S) fun _ _ ↦ by positivity

/-- Supercritical thermodynamic limit `lim_{S → ∞} (ln Z_S(1/v)) / S = Re ψ_D(v) = ln 4` for
`v > 1 / 2` (Eqs. (3), (46)). -/
theorem dyckThermoPotential_tendsto_gt_half {v : ℝ} (hv : 1 / 2 < v) :
    Filter.Tendsto
      (fun S : ℕ ↦
        Real.log (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (v⁻¹ : ℂ)).re /
          (S : ℝ))
      Filter.atTop (nhds (dyckThermoPotential v).re) := by
  have hv0 : 0 < v := by linarith
  have hpot : (dyckThermoPotential v).re = Real.log 4 := by
    rw [dyckThermoPotential_def, ite_eq_right_iff.mpr (fun h ↦ by
      simp only [Complex.ofReal_re] at h; linarith [h.1]), Complex.ofReal_re]
  rw [hpot]
  let B : ℝ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 * (2 * v)⁻¹ ^ m
  have hsum := summable_succ_sq_mul_pow (by positivity : 0 ≤ (2 * v)⁻¹)
    (inv_lt_one_of_one_lt₀ (by linarith))
  have hB1 : 1 ≤ B := by dsimp [B]; simpa using hsum.le_tsum 0 fun _ _ ↦ by positivity
  have hlo : Filter.Tendsto
      (fun S : ℕ ↦ Real.log 4 - (Real.log (8 * v) / (S : ℝ) + 4 * (Real.sqrt S)⁻¹))
      Filter.atTop (nhds (Real.log 4)) := by
    have ht1 : Filter.Tendsto (fun S : ℕ ↦ Real.log (8 * v) / (S : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht2 : Filter.Tendsto (fun S : ℕ ↦ 4 * (Real.sqrt S)⁻¹) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul tendsto_inv_sqrt_zero
    simpa using (tendsto_const_nhds (x := Real.log 4)).sub (ht1.add ht2)
  have hhi : Filter.Tendsto
      (fun S : ℕ ↦ Real.log 4 + Real.log (v⁻¹ * B) / (S : ℝ))
      Filter.atTop (nhds (Real.log 4)) := by
    simpa using (tendsto_const_nhds (x := Real.log 4)).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
    have hcb := succ_mul_catalan_eq_centralBinom (S - 1)
    rw [Nat.sub_add_cancel hS, Nat.centralBinom_eq_two_mul_choose] at hcb
    have hcb_r : (S : ℝ) * (catalan (S - 1) : ℝ) =
        (Nat.choose (2 * (S - 1)) (S - 1) : ℝ) := by exact_mod_cast hcb
    have hlow := centralBinom_lower_bound (S - 1)
    rw [← hcb_r] at hlow
    have hden_le : 2 * ((S - 1 : ℕ) : ℝ) + 1 ≤ 2 * (S : ℝ) := by
      exact_mod_cast (by omega : 2 * (S - 1) + 1 ≤ 2 * S)
    have h4pow : (4 : ℝ) ^ S = 4 * (4 : ℝ) ^ (S - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hS, pow_succ']
    have hcat_low : (4 : ℝ) ^ S / (8 * (S : ℝ) ^ 2 * v) ≤ (catalan (S - 1) : ℝ) * v⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((S - 1 : ℕ) : ℝ) + 1)).mp hlow
      have h4_le : (4 : ℝ) ^ (S - 1) ≤ (2 * (S : ℝ)) * ((S : ℝ) * (catalan (S - 1) : ℝ)) := by
        calc (4 : ℝ) ^ (S - 1)
            ≤ (S : ℝ) * (catalan (S - 1) : ℝ) * (2 * ((S - 1 : ℕ) : ℝ) + 1) := hmul
          _ ≤ (S : ℝ) * (catalan (S - 1) : ℝ) * (2 * (S : ℝ)) := by gcongr
          _ = (2 * (S : ℝ)) * ((S : ℝ) * (catalan (S - 1) : ℝ)) := by ring
      calc (4 : ℝ) ^ S = 4 * (4 : ℝ) ^ (S - 1) := h4pow
        _ ≤ 4 * ((2 * (S : ℝ)) * ((S : ℝ) * (catalan (S - 1) : ℝ))) := by gcongr
        _ = (catalan (S - 1) : ℝ) * v⁻¹ * (8 * (S : ℝ) ^ 2 * v) := by
              field_simp [hv0.ne']; ring
    have hlog_le := Real.log_le_log (by positivity)
      (le_trans hcat_low (dyck_ge_catalan_mul_inv hS hv0))
    have h8v_pos : 0 < 8 * (S : ℝ) ^ 2 * v := by positivity
    rw [Real.log_div (by positivity) h8v_pos.ne', Real.log_pow,
      show 8 * (S : ℝ) ^ 2 * v = (8 * v) * (S : ℝ) ^ 2 by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
    have hdiv_le : (2 * Real.log (S : ℝ)) / (S : ℝ) ≤ 4 * (Real.sqrt S)⁻¹ := by
      calc (2 * Real.log (S : ℝ)) / (S : ℝ)
          ≤ (4 * Real.sqrt S) / (S : ℝ) :=
              div_le_div_of_nonneg_right (by linarith [real_log_le_two_sqrt hSpos]) hSpos.le
        _ = 4 * (Real.sqrt S)⁻¹ := by rw [mul_div_assoc, sqrt_div_nat_eq hS]
    have hmain : Real.log 4 - (Real.log (8 * v) + 2 * Real.log (S : ℝ)) / (S : ℝ) ≤
        Real.log (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S
          (v⁻¹ : ℂ)).re / (S : ℝ) := by
      rw [le_div_iff₀ hSpos, sub_mul, div_mul_cancel₀ _ hSpos.ne']; linarith
    rw [add_div] at hmain; linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
    have hZpos := fixedParticlePartition_dyck_pos hS hv0
    have hZ_le_mom :
        (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (v⁻¹ : ℂ)).re ≤
          ∑ N ∈ Finset.Icc 1 S,
            (N : ℝ) * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re *
              v⁻¹ ^ N := by
      rw [fixedParticlePartition_dyck_re]
      refine Finset.sum_le_sum fun N hN ↦ ?_
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hN).1
      calc (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * v⁻¹ ^ N
          = 1 * ((canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re *
              v⁻¹ ^ N) := (one_mul _).symm
        _ ≤ (N : ℝ) * ((canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re *
              v⁻¹ ^ N) := by
              exact mul_le_mul_of_nonneg_right hN1
                (mul_nonneg (canonicalPartition_dyck_re_nonneg S N) (by positivity))
        _ = (N : ℝ) * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re *
              v⁻¹ ^ N := by ring
    have hcat : (catalan (S - 1) : ℝ) ≤ (4 : ℝ) ^ S := by
      exact_mod_cast le_trans (catalan_le_four_pow (S - 1))
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hZ_up :
        (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (v⁻¹ : ℂ)).re ≤
          (4 : ℝ) ^ S * (v⁻¹ * B) := by
      calc _ ≤ (catalan (S - 1) : ℝ) * v⁻¹ * B := le_trans hZ_le_mom (dyck_gt_half_moment_le hS hv)
        _ = (catalan (S - 1) : ℝ) * (v⁻¹ * B) := by ring
        _ ≤ (4 : ℝ) ^ S * (v⁻¹ * B) := by gcongr
    have hlog_up := Real.log_le_log hZpos hZ_up
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_up
    rw [div_le_iff₀ hSpos, add_mul, div_mul_cancel₀ _ hSpos.ne']; linarith

/-- Supercritical order parameter limit `lim_{S → ∞} ⟨N⟩_{S,v} / S = m(v) = 0` for `v > 1/2`
(Eqs. (47), (49)). -/
theorem dyckOrderParam_tendsto_gt_half {v : ℝ} (hv : 1 / 2 < v) :
    Filter.Tendsto (fun S : ℕ ↦ dyckMeanExcursions S v / (S : ℝ)) Filter.atTop
      (nhds (dyckOrderParam v)) := by
  have hv0 : 0 < v := by linarith
  have hm : dyckOrderParam v = 0 := by
    rw [dyckOrderParam_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hv))]
  rw [hm]
  let B : ℝ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 * (2 * v)⁻¹ ^ m
  have hup : Filter.Tendsto (fun S : ℕ ↦ B / (S : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    rw [dyckMeanExcursions_def]
    have hpos := fixedParticlePartition_dyck_pos hS hv0
    have hnum : 0 ≤ ∑ N ∈ Finset.Icc 1 S,
        (N : ℝ) * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re *
          v⁻¹ ^ N := Finset.sum_nonneg fun N _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (canonicalPartition_dyck_re_nonneg S N))
        (by positivity)
    exact div_nonneg (div_nonneg hnum hpos.le) (Nat.cast_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop 1] with S hS
    have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
    have hden_pos : 0 < (catalan (S - 1) : ℝ) * v⁻¹ :=
      mul_pos (Nat.cast_pos.mpr (catalan_pos (S - 1))) (inv_pos.mpr hv0)
    have hmean_le : dyckMeanExcursions S v ≤ B := by
      rw [dyckMeanExcursions_def]
      calc _ ≤ (((catalan (S - 1) : ℝ) * v⁻¹) * B) / ((catalan (S - 1) : ℝ) * v⁻¹) :=
            div_le_div₀ (by positivity) (dyck_gt_half_moment_le hS hv) hden_pos
              (dyck_ge_catalan_mul_inv hS hv0)
        _ = B := mul_div_cancel_left₀ B hden_pos.ne'
    exact div_le_div_of_nonneg_right hmean_le hSpos.le

end Papers.arxiv_2501_14953
