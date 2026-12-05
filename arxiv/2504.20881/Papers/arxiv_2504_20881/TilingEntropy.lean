module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, T. Kucherenko, A. Quas,
   "Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts",
   arXiv:2504.20881, https://arxiv.org/abs/2504.20881v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.ZdEntropy
public import PaperLib.Dynamics.Ergodic.GroupSystem
public import PaperLib.Dynamics.ThermodynamicFormalism.PartitionEntropy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Order.PiLex
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Analytic Shannon-Tail Bounds and Finitary Equivariant Box-Tiling Entropy Estimate

This module establishes the two core analytic and information-theoretic ingredients underlying
the entropy estimates in Chazottes–Kucherenko–Quas (arXiv:2504.20881):

1. **Analytic Shannon-tail inequalities**:
   * `negMulLog_le_inv_exp` and `strictMonoOn_negMulLog`: global upper bound
     $-x \log x \le e^{-1}$ and strict monotonicity on $[0, e^{-1}]$.
   * `two_div_exp_add_tsum_two_log_div_sq_lt_three` and `tsum_negMulLog_lt_three_add`:
     $\sum_{i \ge 0} (-p_i \log p_i) < 3 + \sum_{i \ge 0} 2 p_i \log^+ i$, used in Lemma 3.9.
   * `pi_sq_div_six_exp_lt_one` and `tsum_negMulLog_lt_one_add`:
     $\sum_{j \ge 1} (-q_j \log q_j) < 1 + \sum_{j \ge 1} 2 q_j \log j$, used in Theorems 5.1
     and 5.3.

2. **Unified finitary equivariant box-tiling entropy bound**:
   * `tiling_kac_identity`: Kac's return-time identity $\sum_i s_i^d \rho(E_i) = 1$ and
     positivity of $c = \rho(\bigcup_i E_i)$ for an almost-sure equivariant tiling of $\mathbb{Z}^d$
     by boxes $[0, s_i - 1]^d$.
   * `zdMeasureEntropy_le_tiling_bound`: for any measure-preserving $\mathbb{Z}^d$-system
     $(Z, \rho, T)$ factoring equivariantly onto $A^{\mathbb{Z}^d}$ via $\pi$ and admitting a
     measurable equivariant box tiling with at most $M_i$ allowed patterns on each tile type $E_i$,
     $$h(\pi_* \rho) \le c \sum_i (-p_i \log p_i) + \sum_i \rho(E_i) \log M_i.$$
     The proof is completely finitary, using finite box partitions on $[0, N - 1]^d$, a
     lexicographic chain rule for truncated tile anchors, conditional subadditivity for tile
     patterns and uncovered sites, and the multidimensional Fekete limit as $N \to \infty$ followed
     by cutoff removal $K \to \infty$.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift
open scoped Topology ENNReal BigOperators

namespace Papers.arxiv_2504_20881

/-! ### 1. Analytic Shannon-Tail Inequalities -/

section AnalyticBounds

/-- Global upper bound `-x * log x ≤ e⁻¹` for all `x ≥ 0`. -/
theorem negMulLog_le_inv_exp (x : ℝ) (hx : 0 ≤ x) :
    Real.negMulLog x ≤ (Real.exp 1)⁻¹ := by
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 := Real.negMulLog_le_one_sub_self (mul_nonneg hexp.le hx)
  rw [Real.negMulLog_mul, show Real.negMulLog (Real.exp 1) = -Real.exp 1 by
    simp [Real.negMulLog_def]] at h1
  rw [← one_div, le_div_iff₀' hexp]
  linarith

/-- `Real.negMulLog` is strictly increasing on `[0, e⁻¹]`. -/
theorem strictMonoOn_negMulLog :
    StrictMonoOn Real.negMulLog (Set.Icc 0 (Real.exp 1)⁻¹) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) Real.continuous_negMulLog.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [Real.deriv_negMulLog hx.1.ne']
  have hlog := Real.log_lt_log hx.1 hx.2
  rw [Real.log_inv, Real.log_exp] at hlog
  linarith

private lemma mul_negMulLog_div {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    c * Real.negMulLog (x / c) = Real.negMulLog x + x * Real.log c := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [Real.negMulLog_def]
    rw [Real.log_div hx hc]
    field_simp [hc]
    ring

/-- Summability equivalence between `Real.negMulLog (a i)` and `Real.negMulLog (a i / c)` when
`HasSum a c` with `c ≠ 0`. -/
theorem summable_negMulLog_div_iff {a : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0) (ha : HasSum a c) :
    Summable (fun i ↦ Real.negMulLog (a i / c)) ↔ Summable (fun i ↦ Real.negMulLog (a i)) := by
  have hlog : Summable (fun i ↦ a i * Real.log c) := ha.summable.mul_right (Real.log c)
  constructor
  · intro h
    refine ((h.mul_left c).sub hlog).congr fun i ↦ ?_
    rw [mul_negMulLog_div hc]; ring
  · intro h
    refine ((h.add hlog).mul_left c⁻¹).congr fun i ↦ ?_
    rw [← mul_negMulLog_div hc, inv_mul_cancel_left₀ hc]

private lemma antitoneOn_log_div_sq :
    AntitoneOn (fun t : ℝ ↦ Real.log t / t ^ 2) (Set.Ici 2) := by
  have hd : ∀ t ∈ Set.Ioi (2 : ℝ),
      HasDerivAt (fun x : ℝ ↦ Real.log x / x ^ 2) ((1 - 2 * Real.log t) / t ^ 3) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.out])
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hq := (Real.hasDerivAt_log ht0).div hpow (pow_ne_zero 2 ht0)
    convert hq using 1
    field_simp [ht0]
  refine antitoneOn_of_deriv_nonpos (convex_Ici 2) ?_ ?_ ?_
  · exact ContinuousOn.div
      (Real.continuousOn_log.mono fun t (ht : (2 : ℝ) ≤ t) ↦ ne_of_gt (by linarith))
      (continuous_pow 2).continuousOn
      fun t (ht : (2 : ℝ) ≤ t) ↦ pow_ne_zero 2 (ne_of_gt (by linarith))
  · intro t ht; rw [interior_Ici] at ht
    exact (hd t ht).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Ici] at ht; rw [(hd t ht).deriv]
    have ht0 : (0 : ℝ) < t := by linarith [ht.out]
    have hlog2 : (1 : ℝ) < 2 * Real.log 2 := by
      have h := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 4)
      rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
      push_cast at h; linarith
    have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.out.le
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg ht0.le 3)

private lemma log_div_sq_le_telescope {k : ℕ} (hk : 2 ≤ k) :
    Real.log (k + 1 : ℕ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
      (Real.log k + 1) / (k : ℝ) - (Real.log (k + 1 : ℕ) + 1) / ((k + 1 : ℕ) : ℝ) := by
  let g : ℝ → ℝ := fun t ↦ -(Real.log t + 1) / t
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1),
      HasDerivAt g (Real.log t / t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1])
    have hnum : HasDerivAt (fun x : ℝ ↦ -(Real.log x + 1)) (-t⁻¹) t :=
      ((Real.hasDerivAt_log ht0).add_const 1).neg
    convert hnum.div (hasDerivAt_id t) ht0 using 1
    · ext x; simp only [g, Pi.div_apply, id_eq]
    · simp only [id_eq]; field_simp [ht0]; ring
  have hcont : ContinuousOn g (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
    ContinuousOn.div
      (((Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (by linarith [ht.1])).add
        continuousOn_const).neg)
      continuousOn_id fun t ht ↦ ne_of_gt (by linarith [ht.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ (lt_add_one (k : ℝ)) hcont hderiv
  have hmono : Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2 ≤ Real.log c / c ^ 2 :=
    antitoneOn_log_div_sq (show (2 : ℝ) ≤ c by linarith [hc.1])
      (show (2 : ℝ) ≤ (k : ℝ) + 1 by linarith) hc.2.le
  rw [show ((k : ℝ) + 1) - (k : ℝ) = 1 by ring, div_one] at hslope
  rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
  have hgdiff : g ((k : ℝ) + 1) - g (k : ℝ) =
      (Real.log k + 1) / (k : ℝ) - (Real.log ((k : ℝ) + 1) + 1) / ((k : ℝ) + 1) := by
    simp only [g]; ring
  linarith

/-- Elementary bound `2 / e + ∑_{i ≥ 2} 2 log i / i^2 < 3` via telescoping MVT comparison. -/
theorem two_div_exp_add_tsum_two_log_div_sq_lt_three :
    Summable (fun i : ℕ ↦ if 2 ≤ i then 2 * Real.log i / (i : ℝ) ^ 2 else 0) ∧
      2 / Real.exp 1 +
        ∑' i : ℕ, (if 2 ≤ i then 2 * Real.log i / (i : ℝ) ^ 2 else 0) < 3 := by
  let f : ℕ → ℝ := fun k ↦ Real.log (k + 3 : ℕ) / ((k + 3 : ℕ) : ℝ) ^ 2
  have hf_nonneg : ∀ k, 0 ≤ f k := fun k ↦
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 3 by omega))) (sq_nonneg _)
  have hpart : ∀ m : ℕ, ∑ k ∈ Finset.range m, f k ≤
      (Real.log 2 + 1) / 2 - (Real.log (m + 2 : ℕ) + 1) / ((m + 2 : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hstep := log_div_sq_le_telescope (k := m + 2) (by omega)
      rw [show m + 2 + 1 = m + 3 by omega] at hstep
      rw [show m + 1 + 2 = m + 3 by omega]
      linarith
  have hpart_le : ∀ m : ℕ, ∑ k ∈ Finset.range m, f k ≤ (Real.log 2 + 1) / 2 := fun m ↦ by
    have hm1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 2 by omega)
    have hrem : 0 ≤ (Real.log (m + 2 : ℕ) + 1) / ((m + 2 : ℕ) : ℝ) :=
      div_nonneg (by linarith [Real.log_nonneg hm1]) (Nat.cast_nonneg _)
    linarith [hpart m]
  have hf_sum : Summable f := summable_of_sum_range_le hf_nonneg hpart_le
  have hf_tsum : ∑' k, f k ≤ (Real.log 2 + 1) / 2 := hf_sum.tsum_le_of_sum_range_le hpart_le
  let g : ℕ → ℝ := fun i ↦ if 2 ≤ i then 2 * Real.log i / (i : ℝ) ^ 2 else 0
  have hg_shift : (fun k ↦ g (k + 3)) = fun k ↦ 2 * f k := by
    ext k; simp only [g, f, show 2 ≤ k + 3 by omega, ↓reduceIte]; ring
  have hg_sum : Summable g := by rw [← summable_nat_add_iff 3, hg_shift]; exact hf_sum.mul_left 2
  refine ⟨hg_sum, ?_⟩
  have hdecomp := hg_sum.sum_add_tsum_nat_add 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hg_shift,
    tsum_mul_left] at hdecomp
  have hg012 : g 0 + g 1 + g 2 = Real.log 2 / 2 := by
    simp only [g, show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, le_refl, ↓reduceIte,
      Nat.cast_ofNat]
    ring
  have hexp_inv : 2 / Real.exp 1 < 2 / 2.71 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have hlog2 : Real.log 2 < 0.694 := by linarith [Real.log_two_lt_d9]
  linarith

/-- Shannon-tail upper bound `∑' i, negMulLog (p i) < 3 + ∑' i, 2 * p i * max (log i) 0`
for any probability distribution `p : ℕ → ℝ` with summable logarithmic moment. -/
theorem tsum_negMulLog_lt_three_add {p : ℕ → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp_sum : HasSum p 1)
    (hlog : Summable fun i ↦ p i * max (Real.log i) 0) :
    Summable (fun i ↦ Real.negMulLog (p i)) ∧
      ∑' i, Real.negMulLog (p i) < 3 + ∑' i, 2 * p i * max (Real.log i) 0 := by
  have hp1 : ∀ i, p i ≤ 1 := fun i ↦ le_hasSum hp_sum i fun j _ ↦ hp0 j
  have ⟨htail_sum, htail_lt⟩ := two_div_exp_add_tsum_two_log_div_sq_lt_three
  let a : ℕ → ℝ := fun i ↦ if i < 2 then (Real.exp 1)⁻¹ else 2 * Real.log i / (i : ℝ) ^ 2
  let b : ℕ → ℝ := fun i ↦ 2 * p i * max (Real.log i) 0
  have ha_shift : (fun k ↦ a (k + 2)) =
      fun k ↦ if 2 ≤ k + 2 then 2 * Real.log (k + 2 : ℕ) / ((k + 2 : ℕ) : ℝ) ^ 2 else 0 := by
    ext k; simp [a]
  have ha_sum : Summable a := by
    rw [← summable_nat_add_iff 2, ha_shift]; exact (summable_nat_add_iff 2).mpr htail_sum
  have hb_sum : Summable b := by simpa [b, mul_assoc] using hlog.mul_left 2
  have hle : ∀ i, Real.negMulLog (p i) ≤ a i + b i := by
    intro i
    have hb_nonneg : 0 ≤ b i := mul_nonneg (mul_nonneg (by norm_num) (hp0 i)) (le_max_right _ _)
    by_cases hi : i < 2
    · simp only [a, hi, ↓reduceIte]; linarith [negMulLog_le_inv_exp (p i) (hp0 i)]
    · have hi2 : 2 ≤ i := Nat.le_of_not_lt hi
      have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
      have hlog_nonneg : 0 ≤ Real.log i :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ i by omega))
      simp only [a, hi, ↓reduceIte]
      by_cases hpi : p i ≤ 1 / (i : ℝ) ^ 2
      · have hinv_le : 1 / (i : ℝ) ^ 2 ≤ (Real.exp 1)⁻¹ := by
          have hi4 : (4 : ℝ) ≤ (i : ℝ) ^ 2 := by
            have : (2 : ℝ) ≤ i := by exact_mod_cast hi2
            nlinarith
          rw [one_div]
          exact inv_anti₀ (Real.exp_pos 1) (le_trans (by linarith [Real.exp_one_lt_d9]) hi4)
        have hmono := strictMonoOn_negMulLog.monotoneOn
          ⟨hp0 i, hpi.trans hinv_le⟩ ⟨by positivity, hinv_le⟩ hpi
        have hval : Real.negMulLog (1 / (i : ℝ) ^ 2) = 2 * Real.log i / (i : ℝ) ^ 2 := by
          simp only [Real.negMulLog_def, one_div, Real.log_inv, Real.log_pow]; push_cast; ring
        linarith
      · push Not at hpi
        have hlog_le : -Real.log (p i) ≤ 2 * Real.log i := by
          have h := Real.log_le_log (by positivity) hpi.le
          rw [one_div, Real.log_inv, Real.log_pow] at h; push_cast at h; linarith
        have hneg : Real.negMulLog (p i) ≤ b i := by
          rw [Real.negMulLog_def, show b i = 2 * p i * Real.log i by
            simp [b, max_eq_left hlog_nonneg]]
          nlinarith [mul_le_mul_of_nonneg_left hlog_le (hp0 i)]
        have ha_nonneg : 0 ≤ 2 * Real.log i / (i : ℝ) ^ 2 := by positivity
        linarith
  have hsum_nml : Summable (fun i ↦ Real.negMulLog (p i)) :=
    Summable.of_nonneg_of_le (fun i ↦ Real.negMulLog_nonneg (hp0 i) (hp1 i)) hle (ha_sum.add hb_sum)
  refine ⟨hsum_nml, ?_⟩
  have htsum_a : ∑' i, a i =
      2 / Real.exp 1 + ∑' i : ℕ, (if 2 ≤ i then 2 * Real.log i / (i : ℝ) ^ 2 else 0) := by
    have h1 := ha_sum.sum_add_tsum_nat_add 2
    have h2 := htail_sum.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h1 h2
    have ha01 : a 0 + a 1 = 2 / Real.exp 1 := by simp [a]; ring
    rw [ha01, ha_shift] at h1
    simp only [show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte, zero_add] at h2
    linarith
  have htsum_le := hsum_nml.tsum_le_tsum hle (ha_sum.add hb_sum)
  rw [ha_sum.tsum_add hb_sum, htsum_a] at htsum_le
  linarith

/-- Numerical bound `π^2 / (6 * e) < 1`. -/
theorem pi_sq_div_six_exp_lt_one : Real.pi ^ 2 / (6 * Real.exp 1) < 1 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hexp : 2.71 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [div_lt_one (by positivity)]
  nlinarith

/-- First-return Shannon-tail bound `∑' j, negMulLog (q j) < 1 + ∑' j, 2 * q j * log j`
for a probability distribution `q : ℕ → ℝ` supported on `j ≥ 1`. -/
theorem tsum_negMulLog_lt_one_add {q : ℕ → ℝ} (hq0 : q 0 = 0) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : HasSum q 1) (hlog : Summable fun j ↦ q j * Real.log j) :
    Summable (fun j ↦ Real.negMulLog (q j)) ∧
      ∑' j, Real.negMulLog (q j) < 1 + ∑' j, 2 * q j * Real.log j := by
  have hq1 : ∀ j, q j ≤ 1 := fun j ↦ le_hasSum hq_sum j fun k _ ↦ hq_nonneg k
  let a : ℕ → ℝ := fun j ↦ (Real.exp 1)⁻¹ * (1 / (j : ℝ) ^ 2)
  let b : ℕ → ℝ := fun j ↦ 2 * q j * Real.log j
  have ha_hasSum : HasSum a (Real.pi ^ 2 / (6 * Real.exp 1)) := by
    convert hasSum_zeta_two.mul_left (Real.exp 1)⁻¹ using 1; ring
  have hb_sum : Summable b := by simpa [b, mul_assoc] using hlog.mul_left 2
  have hle : ∀ j, Real.negMulLog (q j) ≤ a j + b j := by
    intro j
    rcases j with _ | k
    · simp [hq0, a, b]
    · set n : ℝ := ((k + 1 : ℕ) : ℝ)
      have hn2_pos : 0 < n ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k))
      have hbound := negMulLog_le_inv_exp (n ^ 2 * q (k + 1)) (mul_nonneg hn2_pos.le (hq_nonneg _))
      rw [Real.negMulLog_mul, show Real.negMulLog (n ^ 2) = -(2 * n ^ 2 * Real.log n) by
        simp only [Real.negMulLog_def, Real.log_pow]; push_cast; ring] at hbound
      have hdiv := div_le_div_of_nonneg_right hbound hn2_pos.le
      rw [show (q (k + 1) * -(2 * n ^ 2 * Real.log n) + n ^ 2 * Real.negMulLog (q (k + 1))) /
          n ^ 2 = Real.negMulLog (q (k + 1)) - b (k + 1) by
        simp only [b, n]; field_simp [hn2_pos.ne']; ring,
        show (Real.exp 1)⁻¹ / n ^ 2 = a (k + 1) by simp only [a, n]; ring] at hdiv
      linarith
  have hsum_nml : Summable (fun j ↦ Real.negMulLog (q j)) :=
    Summable.of_nonneg_of_le (fun j ↦ Real.negMulLog_nonneg (hq_nonneg j) (hq1 j))
      hle (ha_hasSum.summable.add hb_sum)
  refine ⟨hsum_nml, ?_⟩
  have htsum_le := hsum_nml.tsum_le_tsum hle (ha_hasSum.summable.add hb_sum)
  rw [ha_hasSum.summable.tsum_add hb_sum, ha_hasSum.tsum_eq] at htsum_le
  linarith [pi_sq_div_six_exp_lt_one]

end AnalyticBounds

/-! ### 2. Finite Fiber-Partition Entropy Helpers -/

section FiberPartition

private def fiberPartition {Z ι : Type*} [Fintype ι] (f : Z → ι) : Finset (Set Z) :=
  @Finset.image ι (Set Z) (Classical.decEq _) (fun a ↦ f ⁻¹' {a}) Finset.univ

private lemma mem_fiberPartition {Z ι : Type*} [Fintype ι] {f : Z → ι} {C : Set Z} :
    C ∈ fiberPartition f ↔ ∃ a : ι, f ⁻¹' {a} = C := by
  classical
  simp [fiberPartition]

private lemma isMeasurablePartition_fiberPartition {Z ι : Type*} [MeasurableSpace Z] [Fintype ι]
    {f : Z → ι} (hf : ∀ a : ι, MeasurableSet (f ⁻¹' {a})) :
    IsMeasurablePartition (fiberPartition f) := by
  refine ⟨fun C hC ↦ ?_, fun C₁ hC₁ C₂ hC₂ hne ↦ ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := mem_fiberPartition.mp hC; exact hf a
  · obtain ⟨a₁, rfl⟩ := mem_fiberPartition.mp (Finset.mem_coe.mp hC₁)
    obtain ⟨a₂, rfl⟩ := mem_fiberPartition.mp (Finset.mem_coe.mp hC₂)
    rw [Function.onFun, id_eq, id_eq, Set.disjoint_left]
    intro z hz₁ hz₂
    exact hne (congrArg (fun a ↦ f ⁻¹' {a})
      ((Set.mem_singleton_iff.mp hz₁).symm.trans (Set.mem_singleton_iff.mp hz₂)))
  · ext z
    simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true, mem_fiberPartition]
    exact ⟨f ⁻¹' {f z}, ⟨f z, rfl⟩, rfl⟩

private lemma sum_fiberPartition {Z ι : Type*} [Fintype ι] (f : Z → ι) {φ : Set Z → ℝ}
    (hφ0 : φ ∅ = 0) :
    ∑ C ∈ fiberPartition f, φ C = ∑ a : ι, φ (f ⁻¹' {a}) := by
  classical
  have heq : fiberPartition f = (Finset.univ : Finset ι).image (fun a ↦ f ⁻¹' {a}) := by
    ext C; simp [mem_fiberPartition]
  rw [heq]
  refine (Finset.sum_congr rfl fun C hC ↦ ?_).trans
    (Finset.sum_fiberwise_of_maps_to (fun a ha ↦ Finset.mem_image_of_mem _ ha)
      (fun a ↦ φ (f ⁻¹' {a})))
  obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hC
  by_cases huniq : ∀ a : ι, f ⁻¹' {a} = f ⁻¹' {a₀} → a = a₀
  · have hfib : Finset.univ.filter (fun a : ι ↦ f ⁻¹' {a} = f ⁻¹' {a₀}) = {a₀} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨huniq a, fun h ↦ by subst h; rfl⟩
    rw [hfib, Finset.sum_singleton]
  · push Not at huniq
    obtain ⟨a₁, hpre, hne⟩ := huniq
    have hemp : f ⁻¹' {a₀} = ∅ := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hz
      have hz₁ : z ∈ f ⁻¹' {a₁} := hpre.symm ▸ (hz : z ∈ f ⁻¹' {a₀})
      exact hne ((Set.mem_singleton_iff.mp hz₁).symm.trans hz)
    rw [hemp, hφ0, Finset.sum_eq_zero]
    intro a ha; rw [(Finset.mem_filter.mp ha).2, hφ0]

private lemma condSetFamilyEntropy_fiberPartition {Z ι κ : Type*} [MeasurableSpace Z]
    [Fintype ι] [Fintype κ] (ρ : Measure Z) (g : Z → κ) (f : Z → ι) :
    condSetFamilyEntropy ρ (fiberPartition g) (fiberPartition f) =
      ∑ a : ι, ρ.real (f ⁻¹' {a}) *
        ∑ b : κ, Real.negMulLog (ρ.real (g ⁻¹' {b} ∩ f ⁻¹' {a}) / ρ.real (f ⁻¹' {a})) := by
  rw [condSetFamilyEntropy_def]
  refine (sum_fiberPartition f (by simp)).trans ?_
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (ρ.real (f ⁻¹' {a}) * ·) ?_
  exact sum_fiberPartition g (by simp)

private lemma partitionJoin_fiberPartition {Z ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : Z → κ) (f : Z → ι) :
    partitionJoin (fiberPartition g) (fiberPartition f) =
      fiberPartition (fun z ↦ (g z, f z)) := by
  ext C; simp only [mem_partitionJoin, mem_fiberPartition, Prod.exists]; constructor
  · rintro ⟨_, ⟨b, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact ⟨b, a, by ext z; simp [Prod.ext_iff]⟩
  · rintro ⟨b, a, rfl⟩
    exact ⟨g ⁻¹' {b}, ⟨b, rfl⟩, f ⁻¹' {a}, ⟨a, rfl⟩, by ext z; simp [Prod.ext_iff]⟩

private lemma isPartitionRefinement_fiberPartition_comp {Z ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : Z → ι) (h : ι → κ) :
    IsPartitionRefinement (fiberPartition f) (fiberPartition (fun z ↦ h (f z))) := by
  intro C hC; obtain ⟨a, rfl⟩ := mem_fiberPartition.mp hC
  refine ⟨(fun z ↦ h (f z)) ⁻¹' {h a}, mem_fiberPartition.mpr ⟨h a, rfl⟩, fun z hz ↦ ?_⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢; rw [hz]

private lemma condSetFamilyEntropy_join_left_le {Z : Type*} [MeasurableSpace Z]
    (ρ : Measure Z) [IsFiniteMeasure ρ] {P Q R : Finset (Set Z)}
    (hP : IsMeasurablePartition P) (hQ : IsMeasurablePartition Q) (hR : IsMeasurablePartition R) :
    condSetFamilyEntropy ρ (partitionJoin P Q) R ≤
      condSetFamilyEntropy ρ P R + condSetFamilyEntropy ρ Q R := by
  have h1 := setFamilyEntropy_join ρ (hP.partitionJoin hQ) hR
  have h2 := setFamilyEntropy_join ρ hP (hQ.partitionJoin hR)
  have h3 := setFamilyEntropy_join ρ hQ hR
  rw [partitionJoin_assoc] at h1
  linarith [condSetFamilyEntropy_anti_right ρ hP hR (hQ.partitionJoin hR)
    (isPartitionRefinement_partitionJoin_right Q R)]

private lemma fiberPartition_pi_congr {Z α κ : Type*} [DecidableEq α] [Fintype κ] (f : α → Z → κ)
    {S₁ S₂ : Finset α} (h : S₁ = S₂) :
    fiberPartition (fun z (u : S₁) ↦ f u.1 z) = fiberPartition (fun z (u : S₂) ↦ f u.1 z) := by
  subst h; rfl

private lemma fiberPartition_pi_insert {Z α κ : Type*} [DecidableEq α] [Fintype κ]
    (f : α → Z → κ) {a : α} {s : Finset α} (ha : a ∉ s) :
    fiberPartition (fun z (u : ↥(insert a s)) ↦ f u.1 z) =
      partitionJoin (fiberPartition (f a)) (fiberPartition (fun z (u : s) ↦ f u.1 z)) := by
  ext C; simp only [mem_fiberPartition, mem_partitionJoin]; constructor
  · rintro ⟨w, rfl⟩
    refine ⟨f a ⁻¹' {w ⟨a, Finset.mem_insert_self a s⟩}, ⟨_, rfl⟩,
      (fun z (u : s) ↦ f u.1 z) ⁻¹' {fun u ↦ w ⟨u.1, Finset.mem_insert_of_mem u.2⟩}, ⟨_, rfl⟩, ?_⟩
    ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
    exact ⟨fun ⟨h1, h2⟩ ⟨u, hu⟩ ↦ (Finset.mem_insert.mp hu).elim (· ▸ h1) fun hus ↦ h2 ⟨u, hus⟩,
      fun h ↦ ⟨h ⟨a, Finset.mem_insert_self a s⟩, fun u ↦ h ⟨u.1, Finset.mem_insert_of_mem u.2⟩⟩⟩
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    let w : ↥(insert a s) → κ := fun u ↦
      if h : u.1 = a then x else y ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩
    refine ⟨w, ?_⟩
    ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, funext_iff]
    constructor
    · intro h
      refine ⟨by simpa [w] using h ⟨a, Finset.mem_insert_self a s⟩, fun u ↦ ?_⟩
      have hne : u.1 ≠ a := fun heq ↦ ha (heq ▸ u.2)
      simpa [w, hne] using h ⟨u.1, Finset.mem_insert_of_mem u.2⟩
    · rintro ⟨h1, h2⟩ ⟨u, hu⟩
      by_cases hua : u = a
      · subst hua; simpa [w] using h1
      · simpa [w, hua] using h2 ⟨u, (Finset.mem_insert.mp hu).resolve_left hua⟩

private lemma measurableSet_pi_fiber {Z α κ : Type*} [MeasurableSpace Z]
    {f : α → Z → κ} {S : Finset α} (hf : ∀ u ∈ S, ∀ b, MeasurableSet (f u ⁻¹' {b}))
    (w : S → κ) :
    MeasurableSet ((fun z (u : S) ↦ f u.1 z) ⁻¹' {w}) := by
  rw [show (fun z (u : S) ↦ f u.1 z) ⁻¹' {w} = ⋂ u : S, f u.1 ⁻¹' {w u} by
    ext z; simp [funext_iff]]
  exact MeasurableSet.iInter fun u ↦ hf u.1 u.2 (w u)

private lemma condSetFamilyEntropy_fiberPartition_pi_le {Z α κ : Type*} [MeasurableSpace Z]
    [DecidableEq α] [Fintype κ] (ρ : Measure Z) [IsFiniteMeasure ρ]
    (f : α → Z → κ) {Q : Finset (Set Z)} (hQ : IsMeasurablePartition Q)
    {S : Finset α} (hf : ∀ u ∈ S, ∀ b, MeasurableSet (f u ⁻¹' {b})) :
    condSetFamilyEntropy ρ (fiberPartition (fun z (u : S) ↦ f u.1 z)) Q ≤
      ∑ u ∈ S, condSetFamilyEntropy ρ (fiberPartition (f u)) Q := by
  induction S using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    have hP := isMeasurablePartition_fiberPartition fun w ↦ measurableSet_pi_fiber hf w
    have href : IsPartitionRefinement Q (fiberPartition (fun z (u : (∅ : Finset α)) ↦ f u.1 z)) :=
      fun B _ ↦ ⟨Set.univ, mem_fiberPartition.mpr ⟨fun u ↦ absurd u.2 (Finset.notMem_empty u.1),
        by ext z; simp [funext_iff]⟩, Set.subset_univ B⟩
    rw [condSetFamilyEntropy_eq_zero_of_isPartitionRefinement ρ hP href]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fiberPartition_pi_insert f ha]
    have hPa := isMeasurablePartition_fiberPartition (hf a (Finset.mem_insert_self a s))
    have hfs : ∀ u ∈ s, ∀ b, MeasurableSet (f u ⁻¹' {b}) :=
      fun u hu ↦ hf u (Finset.mem_insert_of_mem hu)
    have hPs := isMeasurablePartition_fiberPartition fun w ↦ measurableSet_pi_fiber hfs w
    exact (condSetFamilyEntropy_join_left_le ρ hPa hPs hQ).trans (add_le_add_right (ih hfs) _)

private lemma mul_sum_negMulLog_div_le_log_card {Z κ : Type*} [MeasurableSpace Z] [Fintype κ]
    (ρ : Measure Z) [IsFiniteMeasure ρ] {g : Z → κ}
    (hg : ∀ b, MeasurableSet (g ⁻¹' {b})) {B : Set Z} (hB : MeasurableSet B)
    {W : Finset κ} (hW : W.Nonempty) (hsupp : ∀ b ∉ W, ρ (g ⁻¹' {b} ∩ B) = 0) :
    ρ.real B * ∑ b : κ, Real.negMulLog (ρ.real (g ⁻¹' {b} ∩ B) / ρ.real B) ≤
      ρ.real B * Real.log W.card := by
  by_cases hB0 : ρ.real B = 0
  · simp [hB0]
  · have hBpos : 0 < ρ.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm hB0)
    refine mul_le_mul_of_nonneg_left ?_ hBpos.le
    have hzero : ∀ b ∉ W, ρ.real (g ⁻¹' {b} ∩ B) = 0 := fun b hb ↦ by
      rw [measureReal_def, hsupp b hb, ENNReal.toReal_zero]
    have hsum_eq : ∑ b : κ, Real.negMulLog (ρ.real (g ⁻¹' {b} ∩ B) / ρ.real B) =
        ∑ b ∈ W, Real.negMulLog (ρ.real (g ⁻¹' {b} ∩ B) / ρ.real B) := by
      rw [← Finset.sum_subset (Finset.subset_univ W)]
      intro b _ hb; rw [hzero b hb, zero_div, Real.negMulLog_zero]
    have hpart_B : ∑ b : κ, ρ.real (g ⁻¹' {b} ∩ B) = ρ.real B := by
      have h1 := (isMeasurablePartition_fiberPartition hg).sum_measureReal_inter_eq ρ hB
      rwa [sum_fiberPartition g (by simp)] at h1
    have hsum_prob : ∑ b ∈ W, ρ.real (g ⁻¹' {b} ∩ B) / ρ.real B = 1 := by
      rw [← Finset.sum_div, Finset.sum_subset (Finset.subset_univ W) fun b _ hb ↦ hzero b hb,
        hpart_B, div_self hB0]
    have hWpos : (0 : ℝ) < W.card := Nat.cast_pos.mpr hW.card_pos
    have hj := Real.concaveOn_negMulLog.le_map_sum
      (t := W) (w := fun _ ↦ (W.card : ℝ)⁻¹)
      (p := fun b ↦ ρ.real (g ⁻¹' {b} ∩ B) / ρ.real B)
      (fun _ _ ↦ inv_nonneg.mpr hWpos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hWpos.ne'])
      (fun b _ ↦ Set.mem_Ici.mpr (div_nonneg measureReal_nonneg hBpos.le))
    have hrhs : Real.negMulLog ((W.card : ℝ)⁻¹) = (W.card : ℝ)⁻¹ * Real.log W.card := by
      simp [Real.negMulLog_def]
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum_prob, mul_one, hrhs] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hWpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hWpos.ne', one_mul, ← mul_assoc, mul_inv_cancel₀ hWpos.ne',
      one_mul] at hmul
    rwa [hsum_eq]

private lemma mul_sum_negMulLog_div_eq_zero_of_const {Z κ : Type*} [MeasurableSpace Z] [Fintype κ]
    (ρ : Measure Z) {g : Z → κ} {B : Set Z} {b₀ : κ} (hconst : ∀ z ∈ B, g z = b₀) :
    ρ.real B * ∑ b : κ, Real.negMulLog (ρ.real (g ⁻¹' {b} ∩ B) / ρ.real B) = 0 := by
  by_cases hB0 : ρ.real B = 0
  · simp [hB0]
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ ↦ ?_)
    by_cases hb : b = b₀
    · subst hb
      have hsub : B ⊆ g ⁻¹' {b} := fun z hz ↦ hconst z hz
      rw [Set.inter_eq_right.mpr hsub, div_self hB0, Real.negMulLog_one]
    · have hemp : g ⁻¹' {b} ∩ B = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; exact hb (h1.symm.trans (hconst z h2))
      simp [hemp]

end FiberPartition

/-! ### 3. Kac's Identity and Unified Finitary Box-Tiling Entropy Upper Bound -/

section TilingEntropy

private lemma pairwise_disjoint_of_tile_disj {Z : Type*} {d : ℕ}
    {T : (Fin d → ℤ) → Z → Z} (hT_zero : ∀ z, T 0 z = z)
    {E : ℕ → Set Z} {s : ℕ → ℕ} (hs_pos : ∀ i, 1 ≤ s i)
    (htile_disj : ∀ i₁ i₂ (v₁ : ergBox d (s i₁)) (v₂ : ergBox d (s i₂)),
      (i₁, v₁.1) ≠ (i₂, v₂.1) → Disjoint (T (-v₁.1) ⁻¹' E i₁) (T (-v₂.1) ⁻¹' E i₂)) :
    Pairwise (Disjoint on E) := by
  intro i₁ i₂ hne
  have hd := htile_disj i₁ i₂ ⟨0, zero_mem_ergBox (hs_pos i₁)⟩
    ⟨0, zero_mem_ergBox (hs_pos i₂)⟩ (by simp [hne])
  have hpre : ∀ i, T (-(0 : Fin d → ℤ)) ⁻¹' E i = E i := fun i ↦ by ext z; simp [hT_zero]
  rwa [hpre, hpre] at hd

private lemma tile_shell_measure {Z : Type*} [MeasurableSpace Z] {d : ℕ}
    {T : (Fin d → ℤ) → Z → Z} {ρ : Measure Z} (hT_mp : IsFamilyMeasurePreserving T ρ)
    {E : ℕ → Set Z} (hE_meas : ∀ i, MeasurableSet (E i)) {s : ℕ → ℕ}
    (htile_disj : ∀ i₁ i₂ (v₁ : ergBox d (s i₁)) (v₂ : ergBox d (s i₂)),
      (i₁, v₁.1) ≠ (i₂, v₂.1) → Disjoint (T (-v₁.1) ⁻¹' E i₁) (T (-v₂.1) ⁻¹' E i₂)) (i : ℕ) :
    ρ (⋃ v ∈ ergBox d (s i), T (-v) ⁻¹' E i) = ((s i) ^ d : ℝ≥0∞) * ρ (E i) := by
  have hpair : (ergBox d (s i) : Set (Fin d → ℤ)).PairwiseDisjoint (fun v ↦ T (-v) ⁻¹' E i) :=
    fun v₁ hv₁ v₂ hv₂ hne ↦
      htile_disj i i ⟨v₁, Finset.mem_coe.mp hv₁⟩ ⟨v₂, Finset.mem_coe.mp hv₂⟩ (by simp [hne])
  rw [measure_biUnion_finset hpair fun v _ ↦ (hT_mp (-v)).measurable (hE_meas i)]
  have hterm : ∀ v ∈ ergBox d (s i), ρ (T (-v) ⁻¹' E i) = ρ (E i) := fun v _ ↦
    (hT_mp (-v)).measure_preimage (hE_meas i).nullMeasurableSet
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_ergBox, nsmul_eq_mul, Nat.cast_pow]

/-- **Kac's identity for an equivariant `ℤ^d` box tiling**: if `{T (-v) ⁻¹' E i}` over `i : ℕ`
and `v ∈ ergBox d (s i)` is a pairwise-disjoint almost-sure cover of `(Z, ρ)`, then
`c = ρ.real (⋃ i, E i) > 0`, `∑' i, (s i)^d * ρ.real (E i) = 1`, `∑' i, ρ.real (E i) = c`,
and `p i = ρ.real (E i) / c` is a probability distribution. -/
theorem tiling_kac_identity
    {Z : Type*} [MeasurableSpace Z] {d : ℕ}
    {T : (Fin d → ℤ) → Z → Z} {ρ : Measure Z} [IsProbabilityMeasure ρ]
    (hT_zero : ∀ z, T 0 z = z)
    (hT_mp : IsFamilyMeasurePreserving T ρ)
    {E : ℕ → Set Z} (hE_meas : ∀ i, MeasurableSet (E i))
    {s : ℕ → ℕ} (hs_pos : ∀ i, 1 ≤ s i)
    (htile_disj : ∀ i₁ i₂ (v₁ : ergBox d (s i₁)) (v₂ : ergBox d (s i₂)),
      (i₁, v₁.1) ≠ (i₂, v₂.1) → Disjoint (T (-v₁.1) ⁻¹' E i₁) (T (-v₂.1) ⁻¹' E i₂))
    (htile_cover : ρ (⋃ i : ℕ, ⋃ v ∈ ergBox d (s i), T (-v) ⁻¹' E i)ᶜ = 0) :
    let c := ρ.real (⋃ i, E i)
    0 < c ∧
    HasSum (fun i ↦ (s i : ℝ) ^ d * ρ.real (E i)) 1 ∧
    HasSum (fun i ↦ ρ.real (E i)) c ∧
    HasSum (fun i ↦ ρ.real (E i) / c) 1 := by
  intro c
  have hE_disj := pairwise_disjoint_of_tile_disj hT_zero hs_pos htile_disj
  let S : ℕ → Set Z := fun i ↦ ⋃ v ∈ ergBox d (s i), T (-v) ⁻¹' E i
  have hS_meas : ∀ i, MeasurableSet (S i) := fun i ↦
    Finset.measurableSet_biUnion _ fun v _ ↦ (hT_mp (-v)).measurable (hE_meas i)
  have hS_disj : Pairwise (Disjoint on S) := by
    intro i₁ i₂ hne; rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂; simp only [S, Set.mem_iUnion, exists_prop] at hz₁ hz₂
    obtain ⟨v₁, hv₁, hzv₁⟩ := hz₁; obtain ⟨v₂, hv₂, hzv₂⟩ := hz₂
    exact Set.disjoint_left.mp (htile_disj i₁ i₂ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ (by simp [hne])) hzv₁ hzv₂
  have hS_real_eq : ∀ i, ρ.real (S i) = (s i : ℝ) ^ d * ρ.real (E i) := fun i ↦ by
    rw [measureReal_def, tile_shell_measure hT_mp hE_meas htile_disj i, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_natCast, measureReal_def]
  have hU_eq : ρ (⋃ i, S i) = 1 := by
    have hadd := measure_add_measure_compl (μ := ρ) (MeasurableSet.iUnion hS_meas)
    rw [htile_cover, add_zero, measure_univ] at hadd; exact hadd
  have hKac_enn : HasSum (fun i ↦ ρ (S i)) 1 := by
    rw [← hU_eq, measure_iUnion hS_disj hS_meas]; exact CompleteLattice.summable.hasSum
  have hKac : HasSum (fun i ↦ (s i : ℝ) ^ d * ρ.real (E i)) 1 := by
    have h := ENNReal.hasSum_toReal (f := fun i ↦ ρ (S i))
      (by rw [hKac_enn.tsum_eq]; exact ENNReal.one_ne_top)
    rw [← ENNReal.tsum_toReal_eq (fun i ↦ measure_ne_top ρ _), hKac_enn.tsum_eq,
      ENNReal.toReal_one] at h
    simpa only [← measureReal_def, hS_real_eq] using h
  have hc_enn : HasSum (fun i ↦ ρ (E i)) (ρ (⋃ i, E i)) := by
    rw [measure_iUnion hE_disj hE_meas]; exact CompleteLattice.summable.hasSum
  have hc_sum : HasSum (fun i ↦ ρ.real (E i)) c := by
    have h := ENNReal.hasSum_toReal (f := fun i ↦ ρ (E i))
      (by rw [hc_enn.tsum_eq]; exact measure_ne_top ρ _)
    rw [← ENNReal.tsum_toReal_eq (fun i ↦ measure_ne_top ρ _), hc_enn.tsum_eq] at h
    simpa [c, measureReal_def] using h
  have hc_pos : 0 < c := by
    refine lt_of_le_of_ne measureReal_nonneg fun hc0 ↦ ?_
    have hzero : ∀ i, ρ.real (E i) = 0 := fun i ↦
      le_antisymm (by rw [hc0]; exact le_hasSum hc_sum i fun j _ ↦ measureReal_nonneg)
        measureReal_nonneg
    exact zero_ne_one ((by simp [hzero] :
      HasSum (fun i ↦ (s i : ℝ) ^ d * ρ.real (E i)) 0).unique hKac)
  exact ⟨hc_pos, hKac, hc_sum, by simpa [div_self hc_pos.ne'] using hc_sum.div_const c⟩

private lemma isZdShiftInvariant_map {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    {d : ℕ} {T : (Fin d → ℤ) → Z → Z} {ρ : Measure Z} (hT_mp : IsFamilyMeasurePreserving T ρ)
    {π : Z → (Fin d → ℤ) → A} (hπ_meas : Measurable π)
    (hπ_equiv : ∀ v z, π (T v z) = shift v (π z)) :
    IsZdShiftInvariant (ρ.map π) := by
  rw [isZdShiftInvariant_iff]; intro v
  have hshift_meas : Measurable (shift (A := A) v) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (v + k)
  refine ⟨hshift_meas, ?_⟩
  rw [Measure.map_map hshift_meas hπ_meas,
    show shift v ∘ π = π ∘ T v from funext fun z ↦ (hπ_equiv v z).symm,
    ← Measure.map_map hπ_meas (hT_mp v).measurable, (hT_mp v).map_eq]

private lemma measurableSet_pattern_mem {A Z : Type*} [MeasurableSpace A]
    [DiscreteMeasurableSpace A] [MeasurableSpace Z] {d : ℕ}
    {π : Z → (Fin d → ℤ) → A} (hπ_meas : Measurable π)
    (Λ : Finset (Fin d → ℤ)) (W : Finset (Λ → A)) :
    MeasurableSet {z : Z | (fun w : Λ ↦ π z w.1) ∈ W} := by
  have heq : {z : Z | (fun w : Λ ↦ π z w.1) ∈ W} =
      ⋃ pat ∈ W, ⋂ w : Λ, (fun z ↦ π z w.1) ⁻¹' {pat w} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, exists_prop]
    exact ⟨fun h ↦ ⟨_, h, fun _ ↦ rfl⟩,
      fun ⟨pat, hW, hz⟩ ↦ (show (fun w : Λ ↦ π z w.1) = pat from funext hz) ▸ hW⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun pat _ ↦ MeasurableSet.iInter fun w ↦
    ((measurable_pi_apply w.1).comp hπ_meas) MeasurableSet.of_discrete

private lemma tiling_step1_interior_site_eq
    {Z : Type*} [MeasurableSpace Z] {d : ℕ}
    {T : (Fin d → ℤ) → Z → Z} {ρ : Measure Z} [IsProbabilityMeasure ρ]
    (hT_zero : ∀ z, T 0 z = z)
    (hT_sub : ∀ u v z, T (-v) (T u z) = T (u - v) z)
    (hT_mp : IsFamilyMeasurePreserving T ρ)
    {E : ℕ → Set Z} (hE_meas : ∀ i, MeasurableSet (E i))
    {s : ℕ → ℕ} (hs_pos : ∀ i, 1 ≤ s i)
    (htile_disj : ∀ i₁ i₂ (v₁ : ergBox d (s i₁)) (v₂ : ergBox d (s i₂)),
      (i₁, v₁.1) ≠ (i₂, v₂.1) → Disjoint (T (-v₁.1) ⁻¹' E i₁) (T (-v₂.1) ⁻¹' E i₂))
    {K N : ℕ} (α0 : (Fin d → ℤ) → Z → Option (Fin K))
    (hα0_some : ∀ u z (i : Fin K), α0 u z = some i ↔ T u z ∈ E i.1)
    (hα0_none : ∀ u z, α0 u z = none ↔ ∀ i : Fin K, T u z ∉ E i.1)
    (hα0_meas : ∀ u a, MeasurableSet (α0 u ⁻¹' {a}))
    {BK : Set Z} (hBK_meas : MeasurableSet BK)
    (hBK_def : BK = ⋃ i ∈ Finset.range K, ⋃ v ∈ ergBox d (s i), T (-v) ⁻¹' E i)
    {cK ηK qK EK : ℝ}
    (hcK_def : cK = ∑ i ∈ Finset.range K, ρ.real (E i))
    (hBK_compl_real : ρ.real BKᶜ = ηK)
    (hqK_def : qK = cK + ηK)
    (hqK_pos : 0 < qK)
    (hEK_def : EK = (∑ i ∈ Finset.range K, Real.negMulLog (ρ.real (E i))) +
      Real.negMulLog ηK + qK * Real.log qK)
    {u : Fin d → ℤ}
    (hinter_u : ∀ {v : Fin d → ℤ} {i : ℕ}, i < K → v ∈ ergBox d (s i) → u - v ∈ ergBox d N)
    (pastU : Finset (Fin d → ℤ))
    (hpastU_mem : ∀ w : Fin d → ℤ, w ∈ pastU ↔ w ∈ ergBox d N ∧ toLex w < toLex u) :
    condSetFamilyEntropy ρ (fiberPartition (α0 u))
        (fiberPartition (fun z (w : pastU) ↦ α0 w.1 z)) ≤ EK := by
  classical
  have hPu := isMeasurablePartition_fiberPartition (hα0_meas u)
  have hPpast : IsMeasurablePartition
      (fiberPartition (fun z (w : pastU) ↦ α0 w.1 z)) :=
    isMeasurablePartition_fiberPartition fun w ↦
      measurableSet_pi_fiber (fun x _ ↦ hα0_meas x) w
  let fPast : (pastU → Option (Fin K)) → Bool := fun a ↦
    decide (∃ w : pastU, ∃ i : Fin K, a w = some i ∧ u - w.1 ∈ ergBox d (s i.1))
  let indF : Z → Bool := fun z ↦ fPast (fun w : pastU ↦ α0 w.1 z)
  let Fu : Set Z := indF ⁻¹' {true}
  have hFu_mem : ∀ z, z ∈ Fu ↔ ∃ w : pastU, ∃ i : Fin K,
      α0 w.1 z = some i ∧ u - w.1 ∈ ergBox d (s i.1) := fun z ↦ by
    simp [Fu, indF, fPast]
  have hFu_meas : MeasurableSet Fu := by
    rw [show Fu = ⋃ w : pastU, ⋃ i : Fin K,
        if u - w.1 ∈ ergBox d (s i.1) then α0 w.1 ⁻¹' {some i} else ∅ by
      ext z; simp only [hFu_mem, Set.mem_iUnion]
      refine ⟨fun ⟨w, i, hα, hv⟩ ↦ ⟨w, i, by simp [hv, hα]⟩, fun ⟨w, i, h⟩ ↦ ?_⟩
      by_cases hv : u - w.1 ∈ ergBox d (s i.1)
      · simp only [hv, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff] at h
        exact ⟨w, i, h, hv⟩
      · simp [hv] at h]
    refine MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun i ↦ ?_
    split_ifs
    · exact hα0_meas w.1 (some i)
    · exact MeasurableSet.empty
  have hfalse_set : indF ⁻¹' {false} = Fuᶜ := by ext z; simp [Fu]
  have hPindF := isMeasurablePartition_fiberPartition fun b : Bool ↦ by
    cases b
    · rw [hfalse_set]; exact hFu_meas.compl
    · exact hFu_meas
  refine (condSetFamilyEntropy_anti_right ρ hPu hPindF hPpast
    (isPartitionRefinement_fiberPartition_comp _ fPast)).trans_eq ?_
  have hFu_const : ∀ z ∈ Fu, α0 u z = none := fun z hz ↦ by
    rw [hα0_none]; intro i' hEi'
    obtain ⟨w, i, hαw, hv⟩ := (hFu_mem z).mp hz
    have hw_lt : toLex w.1 < toLex u := ((hpastU_mem w.1).mp w.2).2
    have hw_ne : w.1 ≠ u := fun h ↦ hw_lt.ne (congrArg toLex h)
    have hdisj := htile_disj i.1 i'.1 ⟨u - w.1, hv⟩
      ⟨0, zero_mem_ergBox (hs_pos i'.1)⟩ (by simp [sub_ne_zero.mpr hw_ne.symm])
    exact Set.disjoint_left.mp hdisj
      (by rw [Set.mem_preimage, hT_sub, sub_sub_cancel]; exact (hα0_some _ _ _).mp hαw)
      (by rw [Set.mem_preimage, neg_zero, hT_zero]; exact hEi')
  have hnone_inter : α0 u ⁻¹' {none} ∩ Fuᶜ = T u ⁻¹' BKᶜ := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_compl_iff, hα0_none, hFu_mem, hBK_def, Set.mem_iUnion, Finset.mem_range,
      exists_prop, not_exists, not_and]
    constructor
    · rintro ⟨h1, h2⟩ i hi v hv hTv
      have hTw0 : T (u - v) z ∈ E i := by rw [← hT_sub u v z]; exact hTv
      by_cases hv0 : v = 0
      · exact h1 ⟨i, hi⟩ (by simpa [hv0] using hTw0)
      · have hw0_lt : u - v < u := lt_of_le_of_ne
          (fun j ↦ by have := (mem_ergBox.mp hv) j; simp only [Pi.sub_apply]; omega)
          (fun h ↦ hv0 (sub_eq_self.mp h))
        have hw0_past : u - v ∈ pastU :=
          (hpastU_mem (u - v)).mpr ⟨hinter_u hi hv, Pi.toLex_strictMono hw0_lt⟩
        exact h2 ⟨u - v, hw0_past⟩ ⟨i, hi⟩ ((hα0_some _ _ _).mpr hTw0)
          (by simpa using hv)
    · intro h
      refine ⟨fun i hEi ↦ h i.1 i.2 0 (zero_mem_ergBox (hs_pos i.1))
          (by rw [neg_zero, hT_zero]; exact hEi),
        fun w i hαw hv ↦ h i.1 i.2 (u - w.1) hv
          (by rw [hT_sub, sub_sub_cancel]; exact (hα0_some _ _ _).mp hαw)⟩
  have hsome_inter : ∀ i : Fin K, α0 u ⁻¹' {some i} ∩ Fuᶜ = T u ⁻¹' E i.1 := fun i ↦ by
    ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_compl_iff, hα0_some]
    exact ⟨fun h ↦ h.1, fun hEi ↦ ⟨hEi, fun hzF ↦
      (hα0_none u z).mp (hFu_const z hzF) i hEi⟩⟩
  have hFu_compl_real : ρ.real Fuᶜ = qK := by
    have hsum := hPu.sum_measureReal_inter_eq ρ hFu_meas.compl
    rw [sum_fiberPartition (α0 u) (by simp), Fintype.sum_option, hnone_inter,
      (hT_mp u).measureReal_preimage hBK_meas.compl.nullMeasurableSet, hBK_compl_real] at hsum
    have hsome_sum : ∑ i : Fin K, ρ.real (α0 u ⁻¹' {some i} ∩ Fuᶜ) = cK := by
      rw [Finset.sum_congr rfl fun i _ ↦ by
        rw [hsome_inter i, (hT_mp u).measureReal_preimage (hE_meas i.1).nullMeasurableSet],
        hcK_def]
      exact Fin.sum_univ_eq_sum_range (fun j ↦ ρ.real (E j)) K
    rw [hsome_sum] at hsum; linarith [hqK_def]
  rw [condSetFamilyEntropy_fiberPartition, Fintype.sum_bool,
    mul_sum_negMulLog_div_eq_zero_of_const ρ hFu_const, zero_add, hfalse_set, hFu_compl_real,
    Fintype.sum_option, hnone_inter,
    (hT_mp u).measureReal_preimage hBK_meas.compl.nullMeasurableSet, hBK_compl_real,
    mul_add, Finset.mul_sum, mul_negMulLog_div hqK_pos.ne']
  have hfin_sum : ∑ i : Fin K, qK *
      Real.negMulLog (ρ.real (α0 u ⁻¹' {some i} ∩ Fuᶜ) / qK) =
      (∑ i ∈ Finset.range K, Real.negMulLog (ρ.real (E i))) + cK * Real.log qK := by
    rw [Finset.sum_congr rfl fun i _ ↦ by
        rw [hsome_inter i, (hT_mp u).measureReal_preimage (hE_meas i.1).nullMeasurableSet,
          mul_negMulLog_div hqK_pos.ne'],
      Finset.sum_add_distrib, ← Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun j ↦ Real.negMulLog (ρ.real (E j))) K,
      Fin.sum_univ_eq_sum_range (fun j ↦ ρ.real (E j)) K, hcK_def]
  rw [hfin_sum, hEK_def, hqK_def]; ring

private lemma setFamilyEntropy_fiberPartition_lex_eq_chain
    {Z κ : Type*} [MeasurableSpace Z] [Fintype κ] {d : ℕ}
    [DecidableLT (Lex (Fin d → ℤ))]
    (ρ : Measure Z) [IsProbabilityMeasure ρ]
    (f : (Fin d → ℤ) → Z → κ)
    (S : Finset (Fin d → ℤ))
    (hf : ∀ u ∈ S, ∀ b, MeasurableSet (f u ⁻¹' {b})) :
    setFamilyEntropy ρ (fiberPartition (fun z (u : S) ↦ f u.1 z)) =
      ∑ u ∈ S, condSetFamilyEntropy ρ (fiberPartition (f u))
        (fiberPartition (fun z (w : S.filter (fun x ↦ toLex x < toLex u)) ↦ f w.1 z)) := by
  classical
  induction hcard : S.card generalizing S with
  | zero =>
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
    have htriv : fiberPartition (fun z (u : (∅ : Finset (Fin d → ℤ))) ↦ f u.1 z) = {Set.univ} := by
      ext C; simp only [mem_fiberPartition, Finset.mem_singleton]; constructor
      · rintro ⟨_, rfl⟩; ext z; simp [funext_iff]
      · rintro rfl
        exact ⟨fun u ↦ absurd u.2 (Finset.notMem_empty u.1), by ext z; simp [funext_iff]⟩
    rw [htriv, setFamilyEntropy_singleton_univ]
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let mLex : Lex (Fin d → ℤ) := (S.image toLex).max' (hne.image toLex)
    let m : Fin d → ℤ := ofLex mLex
    have hmS : m ∈ S := by
      obtain ⟨x, hx, hxm⟩ := Finset.mem_image.mp (Finset.max'_mem (S.image toLex) (hne.image toLex))
      have hmx : m = x := by simp [m, mLex, ← hxm]
      rwa [hmx]
    have hle_m : ∀ x ∈ S, toLex x ≤ toLex m := fun x hx ↦
      Finset.le_max' (S.image toLex) (toLex x) (Finset.mem_image_of_mem toLex hx)
    let s : Finset (Fin d → ℤ) := S.erase m
    have hms : m ∉ s := Finset.notMem_erase m S
    have hS_eq : insert m s = S := Finset.insert_erase hmS
    have hlt_m : ∀ x ∈ s, toLex x < toLex m := fun x hx ↦
      lt_of_le_of_ne (hle_m x (Finset.mem_of_mem_erase hx))
        (fun heq ↦ Finset.ne_of_mem_erase hx (toLex.injective heq))
    have hfs : ∀ u ∈ s, ∀ b, MeasurableSet (f u ⁻¹' {b}) :=
      fun u hu ↦ hf u (Finset.mem_of_mem_erase hu)
    have hs_card : s.card = n := by
      have h := Finset.card_erase_of_mem hmS
      change s.card = S.card - 1 at h; omega
    have hfilt_m : S.filter (fun x ↦ toLex x < toLex m) = s := by
      ext x; simp only [Finset.mem_filter, s, Finset.mem_erase]
      exact ⟨fun ⟨hxS, hxm⟩ ↦ ⟨fun heq ↦ hxm.ne (congrArg toLex heq), hxS⟩,
        fun ⟨hne', hxS⟩ ↦ ⟨hxS, lt_of_le_of_ne (hle_m x hxS)
          (fun heq ↦ hne' (toLex.injective heq))⟩⟩
    have hfilt_s : ∀ u ∈ s, S.filter (fun x ↦ toLex x < toLex u) =
        s.filter (fun x ↦ toLex x < toLex u) := by
      intro u hu; ext x; simp only [Finset.mem_filter, s, Finset.mem_erase]
      refine ⟨fun ⟨hxS, hxu⟩ ↦ ⟨⟨?_, hxS⟩, hxu⟩, fun ⟨⟨_, hxS⟩, hxu⟩ ↦ ⟨hxS, hxu⟩⟩
      rintro rfl; exact not_lt_of_gt (hlt_m u hu) hxu
    have hjoin : fiberPartition (fun z (u : S) ↦ f u.1 z) =
        partitionJoin (fiberPartition (f m)) (fiberPartition (fun z (u : s) ↦ f u.1 z)) := by
      rw [fiberPartition_pi_congr f hS_eq.symm, fiberPartition_pi_insert f hms]
    have hPm := isMeasurablePartition_fiberPartition (hf m hmS)
    have hPs := isMeasurablePartition_fiberPartition fun w ↦ measurableSet_pi_fiber hfs w
    rw [hjoin, setFamilyEntropy_join ρ hPm hPs, ih s hfs hs_card, ← hS_eq, Finset.sum_insert hms,
      add_comm]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun u hu ↦ ?_)
    · exact congrArg (condSetFamilyEntropy ρ _)
        (fiberPartition_pi_congr f (by rw [hS_eq]; exact hfilt_m)).symm
    · exact congrArg (condSetFamilyEntropy ρ _)
        (fiberPartition_pi_congr f (by rw [hS_eq]; exact hfilt_s u hu)).symm

private lemma tiling_step1_alpha_bound
    {Z : Type*} [MeasurableSpace Z] {d : ℕ}
    {T : (Fin d → ℤ) → Z → Z} {ρ : Measure Z} [IsProbabilityMeasure ρ]
    (hT_zero : ∀ z, T 0 z = z)
    (hT_sub : ∀ u v z, T (-v) (T u z) = T (u - v) z)
    (hT_mp : IsFamilyMeasurePreserving T ρ)
    {E : ℕ → Set Z} (hE_meas : ∀ i, MeasurableSet (E i))
    {s : ℕ → ℕ} (hs_pos : ∀ i, 1 ≤ s i)
    (htile_disj : ∀ i₁ i₂ (v₁ : ergBox d (s i₁)) (v₂ : ergBox d (s i₂)),
      (i₁, v₁.1) ≠ (i₂, v₂.1) → Disjoint (T (-v₁.1) ⁻¹' E i₁) (T (-v₂.1) ⁻¹' E i₂))
    {K N : ℕ} (α0 : (Fin d → ℤ) → Z → Option (Fin K))
    (hα0_some : ∀ u z (i : Fin K), α0 u z = some i ↔ T u z ∈ E i.1)
    (hα0_none : ∀ u z, α0 u z = none ↔ ∀ i : Fin K, T u z ∉ E i.1)
    (hα0_meas : ∀ u a, MeasurableSet (α0 u ⁻¹' {a}))
    {BK : Set Z} (hBK_meas : MeasurableSet BK)
    (hBK_def : BK = ⋃ i ∈ Finset.range K, ⋃ v ∈ ergBox d (s i), T (-v) ⁻¹' E i)
    {cK ηK qK EK : ℝ}
    (hcK_def : cK = ∑ i ∈ Finset.range K, ρ.real (E i))
    (hBK_compl_real : ρ.real BKᶜ = ηK)
    (hqK_def : qK = cK + ηK)
    (hqK_pos : 0 < qK)
    (hEK_def : EK = (∑ i ∈ Finset.range K, Real.negMulLog (ρ.real (E i))) +
      Real.negMulLog ηK + qK * Real.log qK)
    (hEK_nonneg : 0 ≤ EK)
    {interior boundary : Finset (Fin d → ℤ)}
    (hinter_sub : ∀ {u v : Fin d → ℤ} {i : ℕ}, u ∈ interior → i < K → v ∈ ergBox d (s i) →
      u - v ∈ ergBox d N)
    (hsum_split : ∀ (C₁ C₂ : ℝ), 0 ≤ C₁ →
      ∑ u ∈ ergBox d N, (if u ∈ interior then C₁ else C₂) ≤
        (N : ℝ) ^ d * C₁ + (boundary.card : ℝ) * C₂) :
    setFamilyEntropy ρ (fiberPartition (fun z (u : ergBox d N) ↦ α0 u.1 z)) ≤
      (N : ℝ) ^ d * EK + (boundary.card : ℝ) * Real.log (K + 1 : ℕ) := by
  classical
  refine (setFamilyEntropy_fiberPartition_lex_eq_chain ρ α0 (ergBox d N)
    (fun u _ ↦ hα0_meas u)).trans_le ?_
  refine (Finset.sum_le_sum fun u _ ↦ ?_).trans
    (hsum_split EK (Real.log (K + 1 : ℕ)) hEK_nonneg)
  by_cases hu_int : u ∈ interior
  · simp only [hu_int, ↓reduceIte]
    exact tiling_step1_interior_site_eq hT_zero hT_sub hT_mp hE_meas hs_pos htile_disj α0
      hα0_some hα0_none hα0_meas hBK_meas hBK_def hcK_def hBK_compl_real hqK_def hqK_pos hEK_def
      (fun hi hv ↦ hinter_sub hu_int hi hv) ((ergBox d N).filter (fun x ↦ toLex x < toLex u))
      (fun w ↦ by simp [Finset.mem_filter])
  · simp only [hu_int, ↓reduceIte]
    have hPu := isMeasurablePartition_fiberPartition (hα0_meas u)
    have hPpast : IsMeasurablePartition
        (fiberPartition (fun z (w : (ergBox d N).filter (fun x ↦ toLex x < toLex u)) ↦
          α0 w.1 z)) :=
      isMeasurablePartition_fiberPartition fun w ↦
        measurableSet_pi_fiber (fun x _ ↦ hα0_meas x) w
    refine ((condSetFamilyEntropy_le_setFamilyEntropy ρ hPu hPpast).trans
      (setFamilyEntropy_le_log_card ρ hPu)).trans ?_
    have hcard : (fiberPartition (α0 u)).card ≤ K + 1 :=
      Finset.card_image_le.trans_eq (by simp)
    have hne_part : (fiberPartition (α0 u)).Nonempty :=
      ⟨α0 u ⁻¹' {none}, mem_fiberPartition.mpr ⟨none, rfl⟩⟩
    exact Real.log_le_log (Nat.cast_pos.mpr hne_part.card_pos) (by exact_mod_cast hcard)

private lemma tiling_step2_beta_bound
    {A Z : Type*} [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace Z] {d : ℕ}
    {T : (Fin d → ℤ) → Z → Z} {ρ : Measure Z} [IsProbabilityMeasure ρ]
    (hT_mp : IsFamilyMeasurePreserving T ρ)
    {π : Z → (Fin d → ℤ) → A} (hπ_meas : Measurable π)
    {E : ℕ → Set Z} (hE_meas : ∀ i, MeasurableSet (E i))
    {s M : ℕ → ℕ}
    (W' : (i : ℕ) → Finset (ergBox d (s i) → A))
    (hW'ne : ∀ i, (W' i).Nonempty)
    (hW'card : ∀ i, (W' i).card ≤ M i)
    (hW'null : ∀ i, ρ ({z : Z | (fun w : ergBox d (s i) ↦ π z w.1) ∉ W' i} ∩ E i) = 0)
    {K N : ℕ}
    (α0 : (Fin d → ℤ) → Z → Option (Fin K))
    (hα0_some : ∀ u z (i : Fin K), α0 u z = some i ↔ T u z ∈ E i.1)
    (hα0_meas : ∀ u a, MeasurableSet (α0 u ⁻¹' {a}))
    (β0 : (Fin d → ℤ) → Z → Option (Σ i : Fin K, ergBox d (s i.1) → A))
    (hβ0_def : ∀ u z, β0 u z = match α0 u z with
      | none => none
      | some i => some ⟨i, fun w : ergBox d (s i.1) ↦ π (T u z) w.1⟩)
    (hβ0_meas : ∀ u b, MeasurableSet (β0 u ⁻¹' {b}))
    (hPα : IsMeasurablePartition (fiberPartition (fun z (u : ergBox d N) ↦ α0 u.1 z))) :
    condSetFamilyEntropy ρ
        (fiberPartition (fun z (u : ergBox d N) ↦ β0 u.1 z))
        (fiberPartition (fun z (u : ergBox d N) ↦ α0 u.1 z)) ≤
      (N : ℝ) ^ d * ∑ i ∈ Finset.range K, ρ.real (E i) * Real.log (M i) := by
  classical
  let αN : Z → (ergBox d N → Option (Fin K)) := fun z u ↦ α0 u.1 z
  refine (condSetFamilyEntropy_fiberPartition_pi_le ρ β0 hPα (fun u _ ↦ hβ0_meas u)).trans ?_
  refine (Finset.sum_le_sum fun u hu ↦ ?_).trans_eq
    (by rw [Finset.sum_const, card_ergBox, nsmul_eq_mul, Nat.cast_pow])
  have hPβu := isMeasurablePartition_fiberPartition (hβ0_meas u)
  have hPαu := isMeasurablePartition_fiberPartition (hα0_meas u)
  refine (condSetFamilyEntropy_anti_right ρ hPβu hPαu hPα
    (isPartitionRefinement_fiberPartition_comp αN fun a ↦ a ⟨u, hu⟩)).trans ?_
  rw [condSetFamilyEntropy_fiberPartition, Fintype.sum_option,
    mul_sum_negMulLog_div_eq_zero_of_const ρ (b₀ := none) (fun z hz ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz; rw [hβ0_def, hz]),
    zero_add, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let Wi : Finset (Option (Σ j : Fin K, ergBox d (s j.1) → A)) :=
    (W' i.1).image fun pat ↦ some ⟨i, pat⟩
  have hWine : Wi.Nonempty := (hW'ne i.1).image _
  have hsupp : ∀ b ∉ Wi, ρ (β0 u ⁻¹' {b} ∩ α0 u ⁻¹' {some i}) = 0 := fun b hb ↦ by
    refine measure_mono_null
      (t := T u ⁻¹' ({z | (fun w ↦ π z w.1) ∈ W' i.1}ᶜ ∩ E i.1))
      (fun z ⟨hzβ, hzα⟩ ↦ ?_) ?_
    · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hzβ hzα
      refine ⟨fun hmem ↦ hb ?_, (hα0_some u z i).mp hzα⟩
      rw [show b = some ⟨i, fun w ↦ π (T u z) w.1⟩ by
        rw [hβ0_def, hzα] at hzβ; exact hzβ.symm]
      exact Finset.mem_image_of_mem _ hmem
    · rw [(hT_mp u).measure_preimage
        (((measurableSet_pattern_mem hπ_meas _ (W' i.1)).compl).inter
          (hE_meas i.1)).nullMeasurableSet]
      exact hW'null i.1
  have hbound := mul_sum_negMulLog_div_le_log_card ρ (hβ0_meas u) (hα0_meas u (some i))
    hWine hsupp
  have hα_real : ρ.real (α0 u ⁻¹' {some i}) = ρ.real (E i.1) := by
    rw [show α0 u ⁻¹' {some i} = T u ⁻¹' E i.1 by ext z; simp [hα0_some],
      (hT_mp u).measureReal_preimage (hE_meas i.1).nullMeasurableSet]
  have hWi_card : Wi.card ≤ M i.1 := Finset.card_image_le.trans (hW'card i.1)
  exact hbound.trans (by
    rw [hα_real]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (Nat.cast_pos.mpr hWine.card_pos) (Nat.cast_le.mpr hWi_card))
      measureReal_nonneg)

private lemma tiling_step3_gamma_bound
    {A Z : Type*} [Fintype A] [Nonempty A] [MeasurableSpace Z] {d : ℕ}
    {T : (Fin d → ℤ) → Z → Z} {ρ : Measure Z} [IsProbabilityMeasure ρ]
    (hT_sub : ∀ u v z, T (-v) (T u z) = T (u - v) z)
    (hT_mp : IsFamilyMeasurePreserving T ρ)
    (π : Z → (Fin d → ℤ) → A)
    {E : ℕ → Set Z} {s : ℕ → ℕ}
    {K N : ℕ}
    (α0 : (Fin d → ℤ) → Z → Option (Fin K))
    (hα0_some : ∀ u z (i : Fin K), α0 u z = some i ↔ T u z ∈ E i.1)
    {BK : Set Z} (hBK_meas : MeasurableSet BK)
    (hBK_def : BK = ⋃ i ∈ Finset.range K, ⋃ v ∈ ergBox d (s i), T (-v) ⁻¹' E i)
    {ηK : ℝ} (hηK_nonneg : 0 ≤ ηK) (hBK_compl_real : ρ.real BKᶜ = ηK)
    {interior boundary : Finset (Fin d → ℤ)}
    (hinter_sub : ∀ {u v : Fin d → ℤ} {i : ℕ}, u ∈ interior → i < K → v ∈ ergBox d (s i) →
      u - v ∈ ergBox d N)
    (hsum_split : ∀ (C₁ C₂ : ℝ), 0 ≤ C₁ →
      ∑ u ∈ ergBox d N, (if u ∈ interior then C₁ else C₂) ≤
        (N : ℝ) ^ d * C₁ + (boundary.card : ℝ) * C₂)
    (Cov : (Fin d → ℤ) → Set Z)
    (hCov_def : ∀ v, Cov v = {z : Z | ∃ u ∈ ergBox d N, ∃ i : Fin K,
      α0 u z = some i ∧ v - u ∈ ergBox d (s i.1)})
    (hCov_meas : ∀ v, MeasurableSet (Cov v))
    (γ0 : (Fin d → ℤ) → Z → Option A)
    (hγ0_cov : ∀ v z, z ∈ Cov v → γ0 v z = none)
    (hγ0_not_cov : ∀ v z, z ∉ Cov v → γ0 v z = some (π z v))
    (hγ0_meas : ∀ v c, MeasurableSet (γ0 v ⁻¹' {c}))
    (hPα : IsMeasurablePartition (fiberPartition (fun z (u : ergBox d N) ↦ α0 u.1 z))) :
    condSetFamilyEntropy ρ
        (fiberPartition (fun z (v : ergBox d N) ↦ γ0 v.1 z))
        (fiberPartition (fun z (u : ergBox d N) ↦ α0 u.1 z)) ≤
      (N : ℝ) ^ d * (ηK * Real.log (Fintype.card A)) +
        (boundary.card : ℝ) * Real.log (Fintype.card A) := by
  classical
  let αN : Z → (ergBox d N → Option (Fin K)) := fun z u ↦ α0 u.1 z
  have hlogA_nonneg : 0 ≤ Real.log (Fintype.card A) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A))
  refine (condSetFamilyEntropy_fiberPartition_pi_le ρ γ0 hPα (fun v _ ↦ hγ0_meas v)).trans ?_
  refine (Finset.sum_le_sum fun v _ ↦ ?_).trans
    (hsum_split (ηK * Real.log (Fintype.card A)) (Real.log (Fintype.card A))
      (mul_nonneg hηK_nonneg hlogA_nonneg))
  let fCov : (ergBox d N → Option (Fin K)) → Bool := fun a ↦
    decide (∃ u : ergBox d N, ∃ i : Fin K, a u = some i ∧ v - u.1 ∈ ergBox d (s i.1))
  let indCov : Z → Bool := fun z ↦ fCov (αN z)
  have hindCov_true : indCov ⁻¹' {true} = Cov v := by
    ext z; simp only [indCov, fCov, αN, hCov_def, Set.mem_preimage, Set.mem_singleton_iff,
      decide_eq_true_eq, Set.mem_ofPred_eq, Subtype.exists, exists_prop]
  have hindCov_false : indCov ⁻¹' {false} = (Cov v)ᶜ := by
    ext z; rw [← hindCov_true]; cases indCov z <;> simp
  have hPγv := isMeasurablePartition_fiberPartition (hγ0_meas v)
  have hPcov := isMeasurablePartition_fiberPartition fun b : Bool ↦ by
    cases b
    · rw [hindCov_false]; exact (hCov_meas v).compl
    · rw [hindCov_true]; exact hCov_meas v
  refine (condSetFamilyEntropy_anti_right ρ hPγv hPcov hPα
    (isPartitionRefinement_fiberPartition_comp αN fCov)).trans ?_
  rw [condSetFamilyEntropy_fiberPartition, Fintype.sum_bool, hindCov_true, hindCov_false,
    mul_sum_negMulLog_div_eq_zero_of_const ρ (b₀ := none) (fun z hz ↦ hγ0_cov v z hz),
    zero_add]
  have hfalse_le := mul_sum_negMulLog_div_le_log_card ρ (hγ0_meas v) (hCov_meas v).compl
    (Finset.univ_nonempty.image some) (fun c hc ↦ by
      have hc_none : c = none := by
        cases c with
        | none => rfl
        | some a => exact absurd (Finset.mem_image_of_mem some (Finset.mem_univ a)) hc
      subst hc_none
      rw [show γ0 v ⁻¹' {none} ∩ (Cov v)ᶜ = ∅ by
        ext z; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; rw [hγ0_not_cov v z h2] at h1; exact Option.some_ne_none _ h1, measure_empty])
  rw [Finset.card_image_of_injective _ (Option.some_injective A), Finset.card_univ] at hfalse_le
  by_cases hv_int : v ∈ interior
  · simp only [hv_int, ↓reduceIte]
    have hCov_eq : (Cov v)ᶜ = T v ⁻¹' BKᶜ := by
      ext z; simp only [Set.mem_compl_iff, hCov_def, Set.mem_ofPred_eq, Set.mem_preimage, hBK_def,
        Set.mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and]
      exact ⟨fun h i hi w hw hTw ↦
          h (v - w) (hinter_sub hv_int hi hw) ⟨i, hi⟩
            ((hα0_some _ _ _).mpr (by rw [← hT_sub v w z]; exact hTw)) (by simpa using hw),
        fun h u _ i hα hvu ↦ h i.1 i.2 (v - u) hvu
          (by rw [hT_sub, sub_sub_cancel]; exact (hα0_some _ _ _).mp hα)⟩
    have hCov_real : ρ.real (Cov v)ᶜ = ηK := by
      rw [hCov_eq, (hT_mp v).measureReal_preimage hBK_meas.compl.nullMeasurableSet,
        hBK_compl_real]
    exact hfalse_le.trans_eq (by rw [hCov_real])
  · simp only [hv_int, ↓reduceIte]
    exact hfalse_le.trans (by nlinarith [measureReal_le_one (μ := ρ) (s := (Cov v)ᶜ)])

/-- **Unified finitary equivariant box-tiling entropy upper bound**: for any measure-preserving
`ℤ^d`-system `(Z, ρ, T)` equivariantly factoring via `π` onto `A^(ℤ^d)` with a measurable
almost-sure equivariant tiling into boxes `ergBox d (s i)` anchored on `E i` and at most `M i`
allowed patterns on `E i`, the measure-theoretic entropy `zdMeasureEntropy (ρ.map π)` satisfies
`h(ρ.map π) ≤ c * ∑' i, negMulLog (p i) + ∑' i, ρ.real (E i) * log (M i)`. -/
theorem zdMeasureEntropy_le_tiling_bound
    {A Z : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace Z] {d : ℕ}
    {T : (Fin d → ℤ) → Z → Z} {ρ : Measure Z} [IsProbabilityMeasure ρ]
    (hT_zero : ∀ z, T 0 z = z)
    (hT_add : ∀ u v z, T (u + v) z = T u (T v z))
    (hT_mp : IsFamilyMeasurePreserving T ρ)
    {π : Z → (Fin d → ℤ) → A} (hπ_meas : Measurable π)
    (hπ_equiv : ∀ v z, π (T v z) = shift v (π z))
    {E : ℕ → Set Z} (hE_meas : ∀ i, MeasurableSet (E i))
    {s : ℕ → ℕ} (hs_pos : ∀ i, 1 ≤ s i)
    (htile_disj : ∀ i₁ i₂ (v₁ : ergBox d (s i₁)) (v₂ : ergBox d (s i₂)),
      (i₁, v₁.1) ≠ (i₂, v₂.1) → Disjoint (T (-v₁.1) ⁻¹' E i₁) (T (-v₂.1) ⁻¹' E i₂))
    (htile_cover : ρ (⋃ i : ℕ, ⋃ v ∈ ergBox d (s i), T (-v) ⁻¹' E i)ᶜ = 0)
    {M : ℕ → ℕ} (hM_pos : ∀ i, 1 ≤ M i)
    (hpat : ∀ i, ∃ W : Finset (ergBox d (s i) → A),
      W.card ≤ M i ∧ ∀ᵐ z ∂(ρ.restrict (E i)),
        (fun w : ergBox d (s i) ↦ π z w.1) ∈ W)
    (hsum_ent : Summable fun i ↦ Real.negMulLog (ρ.real (E i)))
    (hsum_logM : Summable fun i ↦ ρ.real (E i) * Real.log (M i)) :
    let c := ρ.real (⋃ i, E i)
    let p := fun i ↦ ρ.real (E i) / c
    0 < c ∧
    HasSum (fun i ↦ (s i : ℝ) ^ d * ρ.real (E i)) 1 ∧
    HasSum p 1 ∧
    zdMeasureEntropy (ρ.map π) ≤
      c * (∑' i, Real.negMulLog (p i)) + ∑' i, ρ.real (E i) * Real.log (M i) := by
  classical
  intro c p
  obtain ⟨hc_pos, hKac, hc_sum, hp_sum⟩ :=
    tiling_kac_identity hT_zero hT_mp hE_meas hs_pos htile_disj htile_cover
  refine ⟨hc_pos, hKac, hp_sum, ?_⟩
  have hprob_map : IsProbabilityMeasure (ρ.map π) :=
    ⟨by rw [Measure.map_apply hπ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hinv : IsZdShiftInvariant (ρ.map π) := isZdShiftInvariant_map hT_mp hπ_meas hπ_equiv
  have hE_disj := pairwise_disjoint_of_tile_disj hT_zero hs_pos htile_disj
  have hT_sub : ∀ u v z, T (-v) (T u z) = T (u - v) z := fun u v z ↦ by
    rw [← hT_add, show -v + u = u - v by abel]
  have hpat' : ∀ i, ∃ W : Finset (ergBox d (s i) → A),
      W.Nonempty ∧ W.card ≤ M i ∧
        ρ ({z : Z | (fun w : ergBox d (s i) ↦ π z w.1) ∉ W} ∩ E i) = 0 := by
    intro i; obtain ⟨W, hWcard, hWae⟩ := hpat i
    let W' : Finset (ergBox d (s i) → A) :=
      if W.Nonempty then W else {fun _ ↦ Classical.arbitrary A}
    have hW'ne : W'.Nonempty := by by_cases h : W.Nonempty <;> simp [W', h]
    have hW'card : W'.card ≤ M i := by
      by_cases h : W.Nonempty
      · simpa [W', h] using hWcard
      · simpa [W', h] using hM_pos i
    have hsubW : W ⊆ W' := by
      by_cases h : W.Nonempty
      · simp [W', h]
      · simp [Finset.not_nonempty_iff_eq_empty.mp h]
    have hnull : (ρ.restrict (E i)) {z : Z | (fun w : ergBox d (s i) ↦ π z w.1) ∉ W'} = 0 := by
      rw [← ae_iff]; filter_upwards [hWae] with z hz using hsubW hz
    change (ρ.restrict (E i)) {z : Z | (fun w : ergBox d (s i) ↦ π z w.1) ∈ W'}ᶜ = 0 at hnull
    rw [Measure.restrict_apply (measurableSet_pattern_mem hπ_meas _ W').compl] at hnull
    exact ⟨W', hW'ne, hW'card, hnull⟩
  choose W' hW'ne hW'card hW'null using hpat'
  let cK : ℕ → ℝ := fun K ↦ ∑ i ∈ Finset.range K, ρ.real (E i)
  let ηK : ℕ → ℝ := fun K ↦ 1 - ∑ i ∈ Finset.range K, (s i : ℝ) ^ d * ρ.real (E i)
  let qK : ℕ → ℝ := fun K ↦ cK K + ηK K
  let EK : ℕ → ℝ := fun K ↦
    (∑ i ∈ Finset.range K, Real.negMulLog (ρ.real (E i))) +
      Real.negMulLog (ηK K) + qK K * Real.log (qK K)
  have hηK_nonneg : ∀ K, 0 ≤ ηK K := fun K ↦ by
    linarith [sum_le_hasSum (Finset.range K)
      (fun i _ ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) measureReal_nonneg) hKac]
  have hqK_pos : ∀ K, 0 < qK K := fun K ↦ by
    have htc := hc_sum.summable.sum_add_tsum_nat_add K
    have htη := hKac.summable.sum_add_tsum_nat_add K
    rw [hc_sum.tsum_eq] at htc; rw [hKac.tsum_eq] at htη
    have hle : ∑' i, ρ.real (E (i + K)) ≤
        ∑' i, (s (i + K) : ℝ) ^ d * ρ.real (E (i + K)) := by
      refine ((summable_nat_add_iff K).mpr hc_sum.summable).tsum_le_tsum (fun i ↦ ?_)
        ((summable_nat_add_iff K).mpr hKac.summable)
      have hs1 : (1 : ℝ) ≤ (s (i + K) : ℝ) ^ d :=
        one_le_pow₀ (by exact_mod_cast hs_pos (i + K))
      nlinarith [measureReal_nonneg (μ := ρ) (s := E (i + K))]
    linarith
  have hEK_nonneg : ∀ K, 0 ≤ EK K := fun K ↦ by
    have hq_pos := hqK_pos K
    have hsum_id : EK K = qK K * (Real.negMulLog (ηK K / qK K) +
        ∑ i ∈ Finset.range K, Real.negMulLog (ρ.real (E i) / qK K)) := by
      rw [mul_add, Finset.mul_sum, mul_negMulLog_div hq_pos.ne']
      simp_rw [mul_negMulLog_div hq_pos.ne', Finset.sum_add_distrib, ← Finset.sum_mul]
      simp only [EK, qK, cK]; ring
    rw [hsum_id]
    refine mul_nonneg hq_pos.le (add_nonneg ?_ (Finset.sum_nonneg fun i hi ↦ ?_))
    · refine Real.negMulLog_nonneg (div_nonneg (hηK_nonneg K) hq_pos.le)
        ((div_le_one hq_pos).mpr ?_)
      linarith [Finset.sum_nonneg fun (j : ℕ) (_ : j ∈ Finset.range K) ↦
        measureReal_nonneg (μ := ρ) (s := E j)]
    · refine Real.negMulLog_nonneg (div_nonneg measureReal_nonneg hq_pos.le)
        ((div_le_one hq_pos).mpr ?_)
      linarith [Finset.single_le_sum (fun j _ ↦ measureReal_nonneg (μ := ρ) (s := E j)) hi,
        hηK_nonneg K]
  have hbound_K : ∀ K : ℕ,
      zdMeasureEntropy (ρ.map π) ≤
        EK K + (∑ i ∈ Finset.range K, ρ.real (E i) * Real.log (M i)) +
          ηK K * Real.log (Fintype.card A) := by
    intro K
    let SK : ℕ := (Finset.range K).sup s
    let BK : Set Z := ⋃ i ∈ Finset.range K, ⋃ v ∈ ergBox d (s i), T (-v) ⁻¹' E i
    have hBK_meas : MeasurableSet BK := Finset.measurableSet_biUnion _ fun i _ ↦
      Finset.measurableSet_biUnion _ fun v _ ↦ (hT_mp (-v)).measurable (hE_meas i)
    have hBK_compl_real : ρ.real BKᶜ = ηK K := by
      have hS_disj : (Finset.range K : Set ℕ).PairwiseDisjoint
          (fun i ↦ ⋃ v ∈ ergBox d (s i), T (-v) ⁻¹' E i) := by
        intro i₁ _ i₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro z hz₁ hz₂
        simp only [Set.mem_iUnion, exists_prop] at hz₁ hz₂
        obtain ⟨v₁, hv₁, hzv₁⟩ := hz₁; obtain ⟨v₂, hv₂, hzv₂⟩ := hz₂
        exact Set.disjoint_left.mp (htile_disj i₁ i₂ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ (by simp [hne])) hzv₁ hzv₂
      rw [probReal_compl_eq_one_sub hBK_meas]
      dsimp only [BK, ηK]
      rw [measureReal_biUnion_finset hS_disj
        (fun i _ ↦ Finset.measurableSet_biUnion _ fun v _ ↦ (hT_mp (-v)).measurable (hE_meas i))
        (fun i _ ↦ measure_ne_top ρ _)]
      have hterm : ∀ i ∈ Finset.range K,
          ρ.real (⋃ v ∈ ergBox d (s i), T (-v) ⁻¹' E i) = (s i : ℝ) ^ d * ρ.real (E i) :=
        fun i _ ↦ by
          rw [measureReal_def, tile_shell_measure hT_mp hE_meas htile_disj i, ENNReal.toReal_mul,
            ENNReal.toReal_pow, ENNReal.toReal_natCast, measureReal_def]
      rw [Finset.sum_congr rfl hterm]
    let α0 : (Fin d → ℤ) → Z → Option (Fin K) := fun u z ↦
      if h : ∃ i : Fin K, T u z ∈ E i.1 then some h.choose else none
    have hα0_some : ∀ u z (i : Fin K), α0 u z = some i ↔ T u z ∈ E i.1 := fun u z i ↦ by
      simp only [α0]
      by_cases h : ∃ j : Fin K, T u z ∈ E j.1
      · simp only [h, ↓reduceDIte, Option.some.injEq]
        refine ⟨fun heq ↦ heq ▸ h.choose_spec, fun hi ↦ ?_⟩
        by_contra hne
        exact Set.disjoint_left.mp (hE_disj (Fin.val_ne_of_ne hne)) h.choose_spec hi
      · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
        exact fun hi ↦ h ⟨i, hi⟩
    have hα0_none : ∀ u z, α0 u z = none ↔ ∀ i : Fin K, T u z ∉ E i.1 := fun u z ↦ by
      simp only [α0]
      by_cases h : ∃ j : Fin K, T u z ∈ E j.1
      · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff, not_forall, not_not]
      · simp only [h, ↓reduceDIte, true_iff]
        exact fun i hi ↦ h ⟨i, hi⟩
    have hα0_meas : ∀ u a, MeasurableSet (α0 u ⁻¹' {a}) := by
      intro u a; cases a with
      | none =>
        rw [show α0 u ⁻¹' {none} = (⋃ i : Fin K, T u ⁻¹' E i.1)ᶜ by ext z; simp [hα0_none]]
        exact (MeasurableSet.iUnion fun i : Fin K ↦ (hT_mp u).measurable (hE_meas i.1)).compl
      | some i =>
        rw [show α0 u ⁻¹' {some i} = T u ⁻¹' E i.1 by ext z; simp [hα0_some]]
        exact (hT_mp u).measurable (hE_meas i.1)
    let β0 : (Fin d → ℤ) → Z → Option (Σ i : Fin K, ergBox d (s i.1) → A) :=
      fun u z ↦ match α0 u z with
        | none => none
        | some i => some ⟨i, fun w : ergBox d (s i.1) ↦ π (T u z) w.1⟩
    have hβ0_meas : ∀ u b, MeasurableSet (β0 u ⁻¹' {b}) := by
      intro u b; cases b with
      | none =>
        rw [show β0 u ⁻¹' {none} = α0 u ⁻¹' {none} by
          ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, β0]; cases α0 u z <;> simp]
        exact hα0_meas u none
      | some p =>
        rcases p with ⟨i, pat⟩
        have heq : β0 u ⁻¹' {some ⟨i, pat⟩} =
            (T u ⁻¹' E i.1) ∩ ⋂ w : ergBox d (s i.1), (fun z ↦ π (T u z) w.1) ⁻¹' {pat w} := by
          ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
            Set.mem_iInter, β0]
          constructor
          · intro h; cases hα : α0 u z with
            | none => simp [hα] at h
            | some j =>
              simp only [hα, Option.some.injEq, Sigma.mk.inj_iff] at h
              rcases h with ⟨rfl, hp⟩
              exact ⟨(hα0_some u z j).mp hα, fun w ↦ congrFun (eq_of_heq hp) w⟩
          · rintro ⟨hEi, hp⟩; rw [(hα0_some u z i).mpr hEi]
            simp only [Option.some.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
            ext w; exact hp w
        rw [heq]
        exact ((hT_mp u).measurable (hE_meas i.1)).inter (MeasurableSet.iInter fun w ↦
          ((measurable_pi_apply w.1).comp (hπ_meas.comp (hT_mp u).measurable))
            MeasurableSet.of_discrete)
    let rhsN : ℕ → ℝ := fun N ↦
      EK K + (∑ i ∈ Finset.range K, ρ.real (E i) * Real.log (M i)) +
        ηK K * Real.log (Fintype.card A) +
        (1 - (1 - (SK : ℝ) / (N : ℝ)) ^ d) * (Real.log (K + 1 : ℕ) + Real.log (Fintype.card A))
    have hrhsN_tendsto : Tendsto rhsN atTop
        (𝓝 (EK K + (∑ i ∈ Finset.range K, ρ.real (E i) * Real.log (M i)) +
          ηK K * Real.log (Fintype.card A))) := by
      have hdiv : Tendsto (fun N : ℕ ↦ (SK : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hpow : Tendsto (fun N : ℕ ↦ 1 - (1 - (SK : ℝ) / (N : ℝ)) ^ d) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).pow d)
      simpa [rhsN] using (tendsto_const_nhds (x := EK K +
        (∑ i ∈ Finset.range K, ρ.real (E i) * Real.log (M i)) +
        ηK K * Real.log (Fintype.card A))).add
        (hpow.mul_const (Real.log (K + 1 : ℕ) + Real.log (Fintype.card A)))
    refine le_of_tendsto_of_tendsto (tendsto_boxEntropy_div_zdMeasureEntropy hinv) hrhsN_tendsto ?_
    filter_upwards [eventually_ge_atTop (max 1 SK)] with N hN
    have hN1 : 1 ≤ N := le_trans (le_max_left 1 SK) hN
    have hNSK : SK ≤ N := le_trans (le_max_right 1 SK) hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos hN_pos d
    let interior : Finset (Fin d → ℤ) :=
      (ergBox d N).filter fun u ↦ ∀ j : Fin d, (SK : ℤ) ≤ u j
    let boundary : Finset (Fin d → ℤ) := ergBox d N \ interior
    have hsub_inter : interior ⊆ ergBox d N := Finset.filter_subset _ _
    have hinter_card : interior.card = (N - SK) ^ d := by
      have heq : interior = Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (SK : ℤ) N := by
        ext u; simp only [interior, Finset.mem_filter, mem_ergBox, Fintype.mem_piFinset,
          Finset.mem_Ico]
        exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨h2 j, (h1 j).2⟩, fun h ↦
          ⟨fun j ↦ ⟨le_trans (Int.natCast_nonneg SK) (h j).1, (h j).2⟩, fun j ↦ (h j).1⟩⟩
      rw [heq, Fintype.card_piFinset]
      simp [show (Finset.Ico (SK : ℤ) N).card = N - SK by rw [Int.card_Ico]; omega]
    have hbdry_ratio : (boundary.card : ℝ) / (N : ℝ) ^ d =
        1 - (1 - (SK : ℝ) / (N : ℝ)) ^ d := by
      have hpow_le : (N - SK) ^ d ≤ N ^ d := Nat.pow_le_pow_left (Nat.sub_le N SK) d
      rw [Finset.card_sdiff_of_subset hsub_inter, card_ergBox, hinter_card, Nat.cast_sub hpow_le,
        Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hNSK, sub_div, div_self hNd_pos.ne', ← div_pow,
        sub_div, div_self hN_pos.ne']
    have hinter_sub : ∀ {u v : Fin d → ℤ} {i : ℕ}, u ∈ interior → i < K → v ∈ ergBox d (s i) →
        u - v ∈ ergBox d N := by
      intro u v i hu hi hv
      have hs_le : s i ≤ SK := Finset.le_sup (Finset.mem_range.mpr hi)
      rw [mem_ergBox]; intro j
      have hvj := (mem_ergBox.mp hv) j
      have huj := (mem_ergBox.mp (hsub_inter hu)) j
      have hSKj := (Finset.mem_filter.mp hu).2 j
      simp only [Pi.sub_apply]; omega
    have hsum_split : ∀ (C₁ C₂ : ℝ), 0 ≤ C₁ →
        ∑ u ∈ ergBox d N, (if u ∈ interior then C₁ else C₂) ≤
          (N : ℝ) ^ d * C₁ + (boundary.card : ℝ) * C₂ := fun C₁ C₂ hC₁ ↦ by
      rw [← Finset.sum_sdiff hsub_inter]
      have h1 : ∑ u ∈ interior, (if u ∈ interior then C₁ else C₂) = (interior.card : ℝ) * C₁ := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ C₁) (fun u hu ↦ by simp [hu]),
          Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ u ∈ boundary, (if u ∈ interior then C₁ else C₂) = (boundary.card : ℝ) * C₂ := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ C₂)
          (fun u hu ↦ by simp [(Finset.mem_sdiff.mp hu).2]), Finset.sum_const, nsmul_eq_mul]
      have hcard_le : (interior.card : ℝ) ≤ (N : ℝ) ^ d := by
        rw [← Nat.cast_pow, ← card_ergBox d N]; exact_mod_cast Finset.card_le_card hsub_inter
      rw [h1, h2, add_comm]
      exact add_le_add_left (mul_le_mul_of_nonneg_right hcard_le hC₁) _
    let αN : Z → (ergBox d N → Option (Fin K)) := fun z u ↦ α0 u.1 z
    let βN : Z → (ergBox d N → Option (Σ i : Fin K, ergBox d (s i.1) → A)) :=
      fun z u ↦ β0 u.1 z
    let Cov : (Fin d → ℤ) → Set Z := fun v ↦
      {z : Z | ∃ u ∈ ergBox d N, ∃ i : Fin K, α0 u z = some i ∧ v - u ∈ ergBox d (s i.1)}
    let γ0 : (Fin d → ℤ) → Z → Option A := fun v z ↦ if z ∈ Cov v then none else some (π z v)
    let γN : Z → (ergBox d N → Option A) := fun z v ↦ γ0 v.1 z
    have hCov_meas : ∀ v, MeasurableSet (Cov v) := fun v ↦ by
      rw [show Cov v = ⋃ u ∈ ergBox d N, ⋃ i : Fin K,
          if v - u ∈ ergBox d (s i.1) then α0 u ⁻¹' {some i} else ∅ by
        ext z; simp only [Cov, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        refine ⟨fun ⟨u, hu, i, hα, hv⟩ ↦ ⟨u, hu, i, by simp [hv, hα]⟩, fun ⟨u, hu, i, h⟩ ↦ ?_⟩
        by_cases hv : v - u ∈ ergBox d (s i.1)
        · simp only [hv, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff] at h
          exact ⟨u, hu, i, h, hv⟩
        · simp [hv] at h]
      refine Finset.measurableSet_biUnion _ fun u _ ↦ MeasurableSet.iUnion fun i ↦ ?_
      split_ifs
      · exact hα0_meas u (some i)
      · exact MeasurableSet.empty
    have hγ0_meas : ∀ v c, MeasurableSet (γ0 v ⁻¹' {c}) := fun v c ↦ by
      cases c with
      | none =>
        rw [show γ0 v ⁻¹' {none} = Cov v by ext z; by_cases hz : z ∈ Cov v <;> simp [γ0, hz]]
        exact hCov_meas v
      | some a =>
        rw [show γ0 v ⁻¹' {some a} = (Cov v)ᶜ ∩ (fun z ↦ π z v) ⁻¹' {a} by
          ext z; by_cases hz : z ∈ Cov v <;> simp [γ0, hz]]
        exact (hCov_meas v).compl.inter
          (((measurable_pi_apply v).comp hπ_meas) MeasurableSet.of_discrete)
    have hPα : IsMeasurablePartition (fiberPartition αN) :=
      isMeasurablePartition_fiberPartition fun w ↦ measurableSet_pi_fiber (fun u _ ↦ hα0_meas u) w
    have hPβ : IsMeasurablePartition (fiberPartition βN) :=
      isMeasurablePartition_fiberPartition fun w ↦ measurableSet_pi_fiber (fun u _ ↦ hβ0_meas u) w
    have hPγ : IsMeasurablePartition (fiberPartition γN) :=
      isMeasurablePartition_fiberPartition fun w ↦ measurableSet_pi_fiber (fun v _ ↦ hγ0_meas v) w
    let πN : Z → (ergBox d N → A) := fun z v ↦ π z v.1
    have hPπN_eq : partitionPreimage π (boxPartition A d (ergBox d N)) = fiberPartition πN := by
      ext C; simp only [mem_partitionPreimage, mem_boxPartition, mem_fiberPartition]; constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨w, by ext z; simp [πN, funext_iff]⟩
      · rintro ⟨w, rfl⟩
        exact ⟨boxCylinder (ergBox d N) w, ⟨w, rfl⟩, by ext z; simp [πN, funext_iff]⟩
    let recon : (ergBox d N → Option (Fin K)) ×
        ((ergBox d N → Option (Σ i : Fin K, ergBox d (s i.1) → A)) ×
          (ergBox d N → Option A)) → (ergBox d N → A) := fun ⟨a, b, c⟩ v ↦
      if h : ∃ u : ergBox d N, ∃ i : Fin K, a u = some i ∧ v.1 - u.1 ∈ ergBox d (s i.1) then
        match b h.choose with
        | some ⟨j, pat⟩ =>
          if hij : j = h.choose_spec.choose then
            pat ⟨v.1 - h.choose.1, hij ▸ h.choose_spec.choose_spec.2⟩
          else Classical.arbitrary A
        | none => Classical.arbitrary A
      else (c v).getD (Classical.arbitrary A)
    have hrecon : ∀ z, πN z = recon (αN z, (βN z, γN z)) := fun z ↦ by
      ext v; simp only [recon]
      by_cases hcov : ∃ u : ergBox d N, ∃ i : Fin K,
          αN z u = some i ∧ v.1 - u.1 ∈ ergBox d (s i.1)
      · simp only [hcov, ↓reduceDIte]
        have huα : α0 hcov.choose.1 z = some hcov.choose_spec.choose :=
          hcov.choose_spec.choose_spec.1
        rw [show βN z hcov.choose =
            some ⟨hcov.choose_spec.choose, fun w ↦ π (T hcov.choose.1 z) w.1⟩ by
          dsimp only [βN, β0]; rw [huα]]
        simp only [↓reduceDIte, πN, hπ_equiv, shift_apply,
          show hcov.choose.1 + (v.1 - hcov.choose.1) = v.1 by abel]
      · simp only [hcov, ↓reduceDIte]
        have hnotCov : z ∉ Cov v.1 := fun ⟨u, hu, i, hα, hv⟩ ↦ hcov ⟨⟨u, hu⟩, i, hα, hv⟩
        simp [γN, γ0, hnotCov, πN]
    have hH_split : setFamilyEntropy (ρ.map π) (boxPartition A d (ergBox d N)) ≤
        setFamilyEntropy ρ (fiberPartition αN) +
          condSetFamilyEntropy ρ (fiberPartition βN) (fiberPartition αN) +
          condSetFamilyEntropy ρ (fiberPartition γN) (fiberPartition αN) := by
      have hmp : MeasurePreserving π ρ (ρ.map π) := ⟨hπ_meas, rfl⟩
      rw [← setFamilyEntropy_preimage hmp (isMeasurablePartition_boxPartition d (ergBox d N)),
        hPπN_eq]
      have hPπN : IsMeasurablePartition (fiberPartition πN) := by
        rw [← hPπN_eq]
        exact (isMeasurablePartition_boxPartition (A := A) d (ergBox d N)).partitionPreimage hπ_meas
      have href : IsPartitionRefinement
          (fiberPartition (fun z ↦ (αN z, (βN z, γN z)))) (fiberPartition πN) := by
        simpa [← hrecon] using
          isPartitionRefinement_fiberPartition_comp (fun z ↦ (αN z, (βN z, γN z))) recon
      have hPfull : IsMeasurablePartition (fiberPartition (fun z ↦ (αN z, (βN z, γN z)))) := by
        rw [← partitionJoin_fiberPartition, ← partitionJoin_fiberPartition]
        exact hPα.partitionJoin (hPβ.partitionJoin hPγ)
      have h1 := setFamilyEntropy_mono_of_isPartitionRefinement ρ hPfull hPπN href
      rw [← partitionJoin_fiberPartition, ← partitionJoin_fiberPartition, partitionJoin_comm,
        setFamilyEntropy_join ρ (hPβ.partitionJoin hPγ) hPα] at h1
      linarith [condSetFamilyEntropy_join_left_le ρ hPβ hPγ hPα]
    have hH_α := tiling_step1_alpha_bound hT_zero hT_sub hT_mp hE_meas hs_pos htile_disj α0
      hα0_some hα0_none hα0_meas hBK_meas rfl rfl hBK_compl_real rfl (hqK_pos K) rfl
      (hEK_nonneg K) hinter_sub hsum_split
    have hH_β := tiling_step2_beta_bound hT_mp hπ_meas hE_meas W' hW'ne hW'card hW'null α0
      hα0_some hα0_meas β0 (fun _ _ ↦ rfl) hβ0_meas hPα
    have hH_γ := tiling_step3_gamma_bound hT_sub hT_mp π α0 hα0_some hBK_meas rfl (hηK_nonneg K)
      hBK_compl_real hinter_sub hsum_split Cov (fun _ ↦ rfl) hCov_meas γ0
      (fun v z hz ↦ by simp [γ0, hz]) (fun v z hz ↦ by simp [γ0, hz]) hγ0_meas hPα
    have htotal : setFamilyEntropy (ρ.map π) (boxPartition A d (ergBox d N)) ≤
        (N : ℝ) ^ d * (EK K + (∑ i ∈ Finset.range K, ρ.real (E i) * Real.log (M i)) +
          ηK K * Real.log (Fintype.card A)) +
          (boundary.card : ℝ) * (Real.log (K + 1 : ℕ) + Real.log (Fintype.card A)) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right htotal hNd_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hNd_pos.ne', mul_div_right_comm, hbdry_ratio] at hdiv
    exact hdiv
  -- Pass to the limit `K → ∞`
  have hη_tendsto : Tendsto ηK atTop (𝓝 0) := by
    simpa [ηK] using (tendsto_const_nhds (x := (1 : ℝ))).sub hKac.tendsto_sum_nat
  have hEK_tendsto : Tendsto EK atTop
      (𝓝 ((∑' i, Real.negMulLog (ρ.real (E i))) + c * Real.log c)) := by
    have h2 : Tendsto (fun K ↦ Real.negMulLog (ηK K)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_negMulLog.tendsto 0).comp hη_tendsto
    have h3 : Tendsto (fun K ↦ qK K * Real.log (qK K)) atTop (𝓝 (c * Real.log c)) :=
      (Real.continuous_mul_log.tendsto c).comp
        (by simpa [qK] using hc_sum.tendsto_sum_nat.add hη_tendsto)
    simpa [EK] using (hsum_ent.hasSum.tendsto_sum_nat.add h2).add h3
  have hbound_tendsto : Tendsto (fun K ↦
      EK K + (∑ i ∈ Finset.range K, ρ.real (E i) * Real.log (M i)) +
        ηK K * Real.log (Fintype.card A)) atTop
      (𝓝 (((∑' i, Real.negMulLog (ρ.real (E i))) + c * Real.log c) +
        ∑' i, ρ.real (E i) * Real.log (M i))) := by
    simpa using (hEK_tendsto.add hsum_logM.hasSum.tendsto_sum_nat).add
      (hη_tendsto.mul_const (Real.log (Fintype.card A)))
  have hlim := ge_of_tendsto hbound_tendsto (Eventually.of_forall hbound_K)
  have hscale : c * ∑' i, Real.negMulLog (p i) =
      (∑' i, Real.negMulLog (ρ.real (E i))) + c * Real.log c := by
    rw [← tsum_mul_left,
      show (fun i ↦ c * Real.negMulLog (p i)) =
          fun i ↦ Real.negMulLog (ρ.real (E i)) + ρ.real (E i) * Real.log c from
        funext fun i ↦ mul_negMulLog_div hc_pos.ne' (ρ.real (E i)),
      hsum_ent.tsum_add (hc_sum.summable.mul_right (Real.log c)), tsum_mul_right, hc_sum.tsum_eq]
  linarith

end TilingEntropy

end Papers.arxiv_2504_20881
