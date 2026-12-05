module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang Tong, Christian Grussler, Michelle S.
   Chong, "Self-sustained oscillations in discrete-time relay feedback systems",
   arXiv:2504.05941, https://arxiv.org/abs/2504.05941. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2504_05941/README.md.
-/

public import Papers.arxiv_2504_05941.DelayedCorollaries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Data.Fin.Basic

/-!
# Examples and Numerical Case Studies for Discrete-Time Relay Feedback Systems

This module formalizes the non-oscillation example of parallel first-order lags and the two
numerical delayed-oscillation case studies from Section 5 of Kang Tong, Christian Grussler, and
Michelle S. Chong, *Self-sustained oscillations in discrete-time relay feedback systems*
(`arXiv:2504.05941`):

* Parallel interconnection of first-order lags (`main.tex:268-272`):
  `firstOrderLagSumImpulse` (`g(t) = ∑ i, k_i p_i^t` for `t ≥ 0`), its transfer function
  `G(z) = ∑ i, k_i z / (z - p_i)`, `IsMonoDecImpulse`, `0 < g 0`, and nonexistence of unimodal
  self-sustained oscillations (`firstOrderLagSumImpulse_non_oscillation`).
* Closed-form periodic summations and convolutions for `geomImpulse a` against two-block and
  four-block sign waves (`periodicSum_geomImpulse`, `conv_geomImpulse_fourBlockSign_eval`,
  `conv_geomImpulse_twoBlockSign`), together with a unimodal delayed oscillation constructor
  (`exists_isDelayedSelfOscillation_twoBlockSign_of_le`) and nonexistence criteria
  (`unique_two_mul_period_of_settlingTime_eq_one`, `no_oscillation_nine_tenths_of_ge`).
* Example 1 (`main.tex:356-506`, Figure 3a–b): `G₀(z) = z / (z - 0.1)`, period-`2 * P_d`
  existence for all `1 ≤ P_d`, all pairs plotted in Figure 3a (`example1_fig3a_pairs`), and the
  coexisting periods `2`, `6`, `18` for `P_d = 9` (`example1_Pd9_periods`).
* Example 2 (`main.tex:520-595`, Figure 4): `G₀₁(z) = z / (z - 0.1)` and
  `G₀₂(z) = z / (z - 0.9)`, settling times `1` and `7`, period uniqueness `P = 2 * P_d` for
  `G₀₁`, and both the realized periods and exact largest periods for `G₀₂` at `1 ≤ P_d ≤ 8`.

## Source correspondence

* `main.tex`:
  - Parallel first-order lags (`main.tex:268-272`) -> `firstOrderLagSumImpulse`,
    `transferFun_firstOrderLagSumImpulse`, `firstOrderLagSumImpulse_non_oscillation`
  - Example 1 (`main.tex:356-506`, Figures 3a–b) -> `example1_transferFun`,
    `example1_two_mul_exists`, `example1_fig3a_pairs`, `example1_Pd9_periods`
  - Example 2 (`main.tex:520-595`, Figure 4) -> `example2_g1_unique_period`,
    `example2_g2_four_mul_sub_two_le_three`, `example2_g2_fig4_disproof`,
    `example2_g2_fig4_actual_largest_periods`, `example2_g2_fig4_all_realized_periods`

## Formalization Notes

* In Example 2 (`main.tex:564-580`, Figure 4 `fig:plot_osci_max`), the red curve for
  `G₀₂(z) = z / (z - 0.9)` plots `(P_d, 4 * P_d - 2)` for `1 ≤ P_d ≤ 8`, i.e., `(1, 2), (2, 6),
  (3, 10), (4, 14), (5, 18), (6, 22), (7, 26), (8, 30)`. While `(1, 2)`, `(2, 6)`, and `(3, 10)`
  hold (`example2_g2_four_mul_sub_two_le_three`), for `P_d ∈ {4, 5, 6, 7, 8}` no unimodal delayed
  self-oscillation of period `4 * P_d - 2` (`14, 18, 22, 26, 30`) exists for `g₀₂(t) = 0.9^t`
  (`example2_g2_fig4_disproof`, since `1 + 0.9^(2 * P_d - 1) > 2 * 0.9^(P_d - 1)` for
  `4 ≤ P_d ≤ 8` and no zero-padded four-block sign pattern exists). The true largest periods
  satisfying `P ≥ P_d` for `1 ≤ P_d ≤ 8` are `2, 6, 10, 12, 16, 18, 20, 24`, all of which satisfy
  the convex upper and lower bounds `2 * P_d ≤ P ≤ 4 * P_d + 2`
  (`example2_g2_fig4_actual_largest_periods`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2504_05941

/-! ### 1. Parallel Interconnection of First-Order Lags (`main.tex:268-272`) -/

section FirstOrderLags

/-- Causal impulse response `g(t) = ∑ i, k_i p_i^t` (`t ≥ 0`) of a parallel interconnection of
`n` first-order lag systems (`main.tex:268-272`). -/
def firstOrderLagSumImpulse {n : ℕ} (k p : Fin n → ℝ) (t : ℤ) : ℝ :=
  ∑ i : Fin n, k i * geomImpulse (p i) t

theorem firstOrderLagSumImpulse_def {n : ℕ} (k p : Fin n → ℝ) :
    firstOrderLagSumImpulse k p = fun t ↦ ∑ i : Fin n, k i * geomImpulse (p i) t := by
  unfold firstOrderLagSumImpulse; rfl

@[simp]
theorem firstOrderLagSumImpulse_apply {n : ℕ} (k p : Fin n → ℝ) (t : ℤ) :
    firstOrderLagSumImpulse k p t = ∑ i : Fin n, k i * geomImpulse (p i) t := by
  unfold firstOrderLagSumImpulse; rfl

theorem firstOrderLagSumImpulse_nat {n : ℕ} (k p : Fin n → ℝ) (m : ℕ) :
    firstOrderLagSumImpulse k p (m : ℤ) = ∑ i : Fin n, k i * p i ^ m := by
  simp [firstOrderLagSumImpulse_apply]

theorem firstOrderLagSumImpulse_of_neg {n : ℕ} (k p : Fin n → ℝ) {t : ℤ} (ht : t < 0) :
    firstOrderLagSumImpulse k p t = 0 := by
  simp [firstOrderLagSumImpulse_apply, ht]

private lemma summable_abs_of_memℓp_one_local {g : ℤ → ℝ} (hg : Memℓp g 1) :
    Summable fun t : ℤ ↦ |g t| := by
  have hg' := (memℓp_gen_iff (ENNReal.toReal_one.symm ▸ zero_lt_one)).mp hg
  simpa [ENNReal.toReal_one, Real.norm_eq_abs] using hg'

theorem memℓp_firstOrderLagSumImpulse {n : ℕ} (k p : Fin n → ℝ)
    (hp : ∀ i : Fin n, 0 ≤ p i ∧ p i < 1) :
    Memℓp (firstOrderLagSumImpulse k p) 1 := by
  rw [memℓp_gen_iff (ENNReal.toReal_one.symm ▸ zero_lt_one)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  have hsum : Summable fun t : ℤ ↦ ∑ i : Fin n, |k i| * |geomImpulse (p i) t| :=
    summable_sum fun i _ ↦
      (summable_abs_of_memℓp_one_local (memℓp_geomImpulse (hp i).1 (hp i).2)).mul_left |k i|
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun t ↦ ?_) hsum
  calc
    |firstOrderLagSumImpulse k p t|
        ≤ ∑ i : Fin n, |k i * geomImpulse (p i) t| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |k i| * |geomImpulse (p i) t| :=
      Finset.sum_congr rfl fun i _ ↦ abs_mul _ _

/-- Transfer function `G(z) = ∑ i, k_i z / (z - p_i)` of a parallel interconnection of first-order
lags for `‖(p i : ℂ)‖ < ‖z‖` (`main.tex:270`). -/
theorem transferFun_firstOrderLagSumImpulse {n : ℕ} (k p : Fin n → ℝ) {z : ℂ}
    (hz : ∀ i : Fin n, ‖(p i : ℂ)‖ < ‖z‖) :
    transferFun (firstOrderLagSumImpulse k p) z =
      ∑ i : Fin n, (k i : ℂ) * z / (z - (p i : ℂ)) := by
  have hsumm : ∀ i : Fin n,
      Summable fun t : ℕ ↦ (k i : ℂ) * ((geomImpulse (p i) (t : ℤ) : ℂ) * z⁻¹ ^ t) := by
    intro i
    have hz_i := hz i
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz_i
      exact not_lt_of_ge (norm_nonneg _) hz_i
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hnorm : ‖(p i : ℂ) * z⁻¹‖ < 1 := by
      rw [norm_mul, norm_inv]
      calc
        ‖(p i : ℂ)‖ * ‖z‖⁻¹ < ‖z‖ * ‖z‖⁻¹ := mul_lt_mul_of_pos_right hz_i (inv_pos.mpr hzpos)
        _ = 1 := mul_inv_cancel₀ hzpos.ne'
    have hgeom : Summable fun t : ℕ ↦ ((p i : ℂ) * z⁻¹) ^ t :=
      summable_geometric_of_norm_lt_one hnorm
    have hrew : (fun t : ℕ ↦ (k i : ℂ) * ((geomImpulse (p i) (t : ℤ) : ℂ) * z⁻¹ ^ t)) =
        fun t : ℕ ↦ (k i : ℂ) * ((p i : ℂ) * z⁻¹) ^ t := by
      ext t; simp [mul_pow]
    rw [hrew]
    exact hgeom.mul_left (k i : ℂ)
  rw [transferFun_def]
  have hfn : (fun t : ℕ ↦ ((firstOrderLagSumImpulse k p (t : ℤ) : ℝ) : ℂ) * z⁻¹ ^ t) =
      fun t : ℕ ↦ ∑ i : Fin n, (k i : ℂ) * ((geomImpulse (p i) (t : ℤ) : ℂ) * z⁻¹ ^ t) := by
    ext t
    simp only [firstOrderLagSumImpulse_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfn, Summable.tsum_finsetSum (fun i _ ↦ hsumm i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tsum_mul_left, ← transferFun_def (geomImpulse (p i)) z, transferFun_geomImpulse (hz i),
    mul_div_assoc]

theorem firstOrderLagSumImpulse_zero_pos {n : ℕ} (hn : 0 < n) {k p : Fin n → ℝ}
    (hk : ∀ i : Fin n, 0 < k i) :
    0 < firstOrderLagSumImpulse k p 0 := by
  have hzero : firstOrderLagSumImpulse k p 0 = ∑ i : Fin n, k i := by
    have h0 := firstOrderLagSumImpulse_nat k p 0
    simpa using h0
  rw [hzero]
  exact Finset.sum_pos (fun i _ ↦ hk i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

theorem firstOrderLagSumImpulse_isMonoDecImpulse {n : ℕ} (hn : 0 < n) {k p : Fin n → ℝ}
    (hk : ∀ i : Fin n, 0 < k i) (hp : ∀ i : Fin n, 0 < p i ∧ p i < 1) :
    IsMonoDecImpulse (firstOrderLagSumImpulse k p) := by
  rw [isMonoDecImpulse_def]
  refine ⟨memℓp_firstOrderLagSumImpulse k p (fun i ↦ ⟨(hp i).1.le, (hp i).2⟩),
    0, fun t ↦ ?_, fun s t hs hst ↦ ?_⟩
  · rcases le_or_gt 0 t with ht | ht
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ht
      rw [firstOrderLagSumImpulse_nat]
      have hpos : 0 < ∑ i : Fin n, k i * p i ^ m :=
        Finset.sum_pos (fun i _ ↦ mul_pos (hk i) (pow_pos (hp i).1 m))
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      exact ⟨fun _ ↦ Int.natCast_nonneg m, fun _ ↦ hpos.ne'⟩
    · simp only [firstOrderLagSumImpulse_of_neg k p ht, ne_eq, not_true_eq_false, Nat.cast_zero,
        false_iff, not_le]
      exact ht
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (hs.trans hst.le)
    have hmr : m < r := by exact_mod_cast hst
    rw [firstOrderLagSumImpulse_nat, firstOrderLagSumImpulse_nat]
    exact Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ ↦
      mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ (hp i).1 (hp i).2 hmr) (hk i)

/-- Parallel interconnections of strictly stable positive-gain first-order lags (`p_i ∈ (0, 1)`,
`k_i > 0`) admit no unimodal self-sustained oscillations (`main.tex:268-272`). -/
theorem firstOrderLagSumImpulse_non_oscillation {n : ℕ} (hn : 0 < n) {k p : Fin n → ℝ}
    (hk : ∀ i : Fin n, 0 < k i) (hp : ∀ i : Fin n, 0 < p i ∧ p i < 1) :
    ¬ ∃ (P : ℕ) (u : ℤ → ℝ),
      IsUnimodalOscillationPattern P u ∧
        ∀ t : ℤ, u t = -conv (firstOrderLagSumImpulse k p) (fun s ↦ relay (u s)) t :=
  thm_non_oscillation (firstOrderLagSumImpulse_isMonoDecImpulse hn hk hp)
    (firstOrderLagSumImpulse_zero_pos hn hk)

end FirstOrderLags

/-! ### 2. Closed-Form Geometric Periodic Sums and Block Convolutions -/

section GeometricConvolution

private lemma geomImpulse_zero (a : ℝ) : geomImpulse a 0 = 1 := by
  simpa using geomImpulse_nat a 0

/-- Exact closed form `\overline{g_a}(r) = a^r / (1 - a^P)` for `0 ≤ r < P` and `0 ≤ a < 1`. -/
theorem periodicSum_geomImpulse {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    {P : ℕ} (hP : 0 < P) {r : ℕ} (hr : r < P) :
    periodicSum (geomImpulse a) P (r : ℤ) = a ^ r / (1 - a ^ P) := by
  rw [periodicSum_def]
  have hnat : (∑' m : ℕ, geomImpulse a ((r + m * P : ℕ) : ℤ)) =
      ∑' m : ℤ, geomImpulse a ((r : ℤ) + m * (P : ℤ)) := by
    refine (Nat.cast_injective (R := ℤ)).tsum_eq
      (f := fun m : ℤ ↦ geomImpulse a ((r : ℤ) + m * (P : ℤ))) fun m hm ↦ ?_
    have hge : 0 ≤ (r : ℤ) + m * (P : ℤ) := by
      by_contra hlt
      push Not at hlt
      exact hm (geomImpulse_of_neg hlt)
    have hm_nn : 0 ≤ m := by
      have hrP : (r : ℤ) < (P : ℤ) := by exact_mod_cast hr
      nlinarith
    exact ⟨m.toNat, Int.toNat_of_nonneg hm_nn⟩
  rw [← hnat]
  have hpow : (fun m : ℕ ↦ geomImpulse a ((r + m * P : ℕ) : ℤ)) =
      fun m : ℕ ↦ a ^ r * (a ^ P) ^ m := by
    ext m
    rw [geomImpulse_nat, pow_add, mul_comm m P, pow_mul]
  have haP0 : 0 ≤ a ^ P := pow_nonneg ha0 P
  have haP1 : a ^ P < 1 := pow_lt_one₀ ha0 ha1 hP.ne'
  rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one haP0 haP1, div_eq_mul_inv]

private lemma periodic_add_mul_local {x : ℤ → ℝ} {P : ℕ} (hx : Function.Periodic x (P : ℤ))
    (t m : ℤ) : x (t + m * (P : ℤ)) = x t := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have heq : t + (k + 1) * (P : ℤ) = (t + k * (P : ℤ)) + (P : ℤ) := by ring
    rw [heq, hx]
    exact ih
  | pred k ih =>
    have hstep := hx (t + (-k - 1) * (P : ℤ))
    have heq : t + (-k - 1) * (P : ℤ) + (P : ℤ) = t + (-k) * (P : ℤ) := by ring
    rw [heq] at hstep
    exact hstep.symm.trans ih

private lemma geom_sum_Ico_mul {a : ℝ} (m n : ℕ) (hmn : m ≤ n) :
    (∑ r ∈ Finset.Ico m n, a ^ r) * (1 - a) = a ^ m - a ^ n := by
  have h1 := geom_sum_mul a m
  have h2 := geom_sum_mul a n
  have hsplit : (∑ r ∈ Finset.range m, a ^ r) + ∑ r ∈ Finset.Ico m n, a ^ r =
      ∑ r ∈ Finset.range n, a ^ r := Finset.sum_range_add_sum_Ico (fun r ↦ a ^ r) hmn
  have hmul := congrArg (· * (1 - a)) hsplit
  rw [add_mul] at hmul
  linarith

/-- Closed-form convolution `C_{g_a}(s_{p,z₁,p,z₂})(r)` for `0 ≤ r < p` (`z₁, z₂ ≤ 1`). -/
theorem conv_geomImpulse_fourBlockSign_eval {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    {p z₁ z₂ : ℕ} (hp : 1 ≤ p) (hz1 : z₁ ≤ 1) (hz2 : z₂ ≤ 1) {r : ℕ} (hr : r < p) :
    let P := p + z₁ + p + z₂
    let s := periodicExt (by omega : 0 < P) (fourBlockSign p z₁ p z₂)
    conv (geomImpulse a) s (r : ℤ) =
      (1 - a ^ P - a ^ (r + 1) * (1 + a ^ z₂ - a ^ (p + z₂) * (1 + a ^ z₁))) /
        ((1 - a) * (1 - a ^ P)) := by
  intro P s
  have hP : 0 < P := by dsimp [P]; omega
  have hs_per : Function.Periodic s (P : ℤ) := periodic_periodicExt hP (fourBlockSign p z₁ p z₂)
  have hg_mem : Memℓp (geomImpulse a) 1 := memℓp_geomImpulse ha0 ha1
  have hgbar_per : Function.Periodic (periodicSum (geomImpulse a) P) (P : ℤ) :=
    periodic_periodicSum (geomImpulse a) P
  rw [conv_eq_sum_periodicSum hg_mem hP hs_per (r : ℤ)]
  have hs_val : ∀ j : Fin P, s (j : ℤ) = fourBlockSign p z₁ p z₂ j := fun j ↦ by
    simpa [s, truncation_apply] using
      congrFun (truncation_periodicExt hP (fourBlockSign p z₁ p z₂)) j
  have hsplit_fin :
      (∑ j : Fin P, s (j : ℤ) * periodicSum (geomImpulse a) P ((r : ℤ) - (j : ℤ))) =
        (∑ j ∈ Finset.range p, periodicSum (geomImpulse a) P ((r : ℤ) - (j : ℤ))) -
          ∑ j ∈ Finset.range p,
            periodicSum (geomImpulse a) P ((r : ℤ) - ((p + z₁ + j : ℕ) : ℤ)) := by
    let f : ℕ → ℝ := fun j ↦
      (if j < p then (1 : ℝ) else if j < p + z₁ then 0
        else if j < p + z₁ + p then -1 else 0) *
        periodicSum (geomImpulse a) P ((r : ℤ) - (j : ℤ))
    have hcongr :
        (∑ j : Fin P, s (j : ℤ) * periodicSum (geomImpulse a) P ((r : ℤ) - (j : ℤ))) =
          ∑ j ∈ Finset.range P, f j := by
      rw [← Fin.sum_univ_eq_sum_range f P]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hs_val j, fourBlockSign_apply]
    have hPsplit : P = (p + z₁) + (p + z₂) := by dsimp [P]; omega
    conv_lhs =>
      rw [hcongr, hPsplit, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
    have h1 : (∑ j ∈ Finset.range p, f j) =
        ∑ j ∈ Finset.range p, periodicSum (geomImpulse a) P ((r : ℤ) - (j : ℤ)) :=
      Finset.sum_congr rfl fun j hj ↦ by dsimp [f]; simp [Finset.mem_range.mp hj]
    have h2 : (∑ j ∈ Finset.range z₁, f (p + j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have := Finset.mem_range.mp hj
        dsimp [f]; simp [show ¬ p + j < p by omega, show p + j < p + z₁ by omega]
    have h3 : (∑ j ∈ Finset.range p, f (p + z₁ + j)) =
        -∑ j ∈ Finset.range p,
          periodicSum (geomImpulse a) P ((r : ℤ) - ((p + z₁ + j : ℕ) : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := Finset.mem_range.mp hj
      dsimp [f]
      simp [show ¬ p + z₁ + j < p by omega, show ¬ p + z₁ + j < p + z₁ by omega,
        show p + z₁ + j < p + z₁ + p by omega]
    have h4 : (∑ j ∈ Finset.range z₂, f (p + z₁ + (p + j))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        dsimp [f]
        simp [show ¬ p + z₁ + (p + j) < p by omega,
          show ¬ p + z₁ + (p + j) < p + z₁ by omega,
          show ¬ p + z₁ + (p + j) < p + z₁ + p by omega]
    rw [h1, h2, h3, h4, add_zero, add_zero, sub_eq_add_neg]
  rw [hsplit_fin, ← Finset.sum_range_add_sum_Ico _ (by omega : r + 1 ≤ p)]
  let denom : ℝ := 1 - a ^ P
  have hS1 : (∑ j ∈ Finset.range (r + 1), periodicSum (geomImpulse a) P ((r : ℤ) - (j : ℤ))) =
      (∑ k ∈ Finset.range (r + 1), a ^ k) / denom := by
    have hcongr :
        (∑ j ∈ Finset.range (r + 1), periodicSum (geomImpulse a) P ((r : ℤ) - (j : ℤ))) =
          ∑ j ∈ Finset.range (r + 1), a ^ (r - j) / denom := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      rw [show (r : ℤ) - (j : ℤ) = ((r - j : ℕ) : ℤ) by omega]
      exact periodicSum_geomImpulse ha0 ha1 hP (by dsimp [P]; omega)
    rw [hcongr, ← Finset.sum_div]
    congr 1
    simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun k ↦ a ^ k) (r + 1)
  have hS2 : (∑ j ∈ Finset.Ico (r + 1) p, periodicSum (geomImpulse a) P ((r : ℤ) - (j : ℤ))) =
      (∑ k ∈ Finset.Ico (p + z₁ + z₂ + r + 1) P, a ^ k) / denom := by
    have hcongr : (∑ j ∈ Finset.Ico (r + 1) p, periodicSum (geomImpulse a) P ((r : ℤ) - (j : ℤ))) =
        ∑ j ∈ Finset.Ico (r + 1) p, a ^ (P + r - j) / denom := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      have hshift : (r : ℤ) - (j : ℤ) = ((P + r - j : ℕ) : ℤ) + (-1 : ℤ) * (P : ℤ) := by
        dsimp [P]; omega
      rw [hshift, periodic_add_mul_local hgbar_per]
      exact periodicSum_geomImpulse ha0 ha1 hP (by dsimp [P]; omega)
    rw [hcongr, ← Finset.sum_div]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ P + r - j)
      (fun j hj ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
        exact Finset.mem_Ico.mpr ⟨by dsimp [P]; omega, by dsimp [P]; omega⟩)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        obtain ⟨_, hj₁2⟩ := Finset.mem_Ico.mp hj₁
        obtain ⟨_, hj₂2⟩ := Finset.mem_Ico.mp hj₂
        dsimp [P] at *; omega)
      (fun k hk ↦ by
        obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
        exact ⟨P + r - k, Finset.mem_Ico.mpr ⟨by dsimp [P]; omega, by dsimp [P]; omega⟩,
          by dsimp [P]; omega⟩)
      (fun _ _ ↦ rfl)
  have hS3 : (∑ j ∈ Finset.range p,
        periodicSum (geomImpulse a) P ((r : ℤ) - ((p + z₁ + j : ℕ) : ℤ))) =
      (∑ k ∈ Finset.Ico (z₂ + r + 1) (p + z₂ + r + 1), a ^ k) / denom := by
    have hcongr : (∑ j ∈ Finset.range p,
          periodicSum (geomImpulse a) P ((r : ℤ) - ((p + z₁ + j : ℕ) : ℤ))) =
        ∑ j ∈ Finset.range p, a ^ (p + z₂ + r - j) / denom := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      have hshift : (r : ℤ) - ((p + z₁ + j : ℕ) : ℤ) =
          ((p + z₂ + r - j : ℕ) : ℤ) + (-1 : ℤ) * (P : ℤ) := by
        dsimp [P]; omega
      rw [hshift, periodic_add_mul_local hgbar_per]
      exact periodicSum_geomImpulse ha0 ha1 hP (by dsimp [P]; omega)
    rw [hcongr, ← Finset.sum_div]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ p + z₂ + r - j)
      (fun j hj ↦ by
        have := Finset.mem_range.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
      (fun k hk ↦ by
        obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
        exact ⟨p + z₂ + r - k, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun _ _ ↦ rfl)
  rw [hS1, hS2, hS3, ← add_div, ← sub_div]
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.ne'
  have hdenom_ne : denom ≠ 0 := (sub_pos.mpr (pow_lt_one₀ ha0 ha1 hP.ne')).ne'
  have hg1 : (∑ k ∈ Finset.range (r + 1), a ^ k) * (1 - a) = 1 - a ^ (r + 1) := by
    have := geom_sum_mul a (r + 1); linarith
  have hg2 : (∑ k ∈ Finset.Ico (p + z₁ + z₂ + r + 1) P, a ^ k) * (1 - a) =
      a ^ (p + z₁ + z₂ + r + 1) - a ^ P :=
    geom_sum_Ico_mul (p + z₁ + z₂ + r + 1) P (by dsimp [P]; omega)
  have hg3 : (∑ k ∈ Finset.Ico (z₂ + r + 1) (p + z₂ + r + 1), a ^ k) * (1 - a) =
      a ^ (z₂ + r + 1) - a ^ (p + z₂ + r + 1) :=
    geom_sum_Ico_mul (z₂ + r + 1) (p + z₂ + r + 1) (by omega)
  have hp1 : a ^ (p + z₁ + z₂ + r + 1) = a ^ (r + 1) * (a ^ (p + z₂) * a ^ z₁) := by
    rw [show p + z₁ + z₂ + r + 1 = (r + 1) + ((p + z₂) + z₁) by omega, pow_add,
      pow_add a (p + z₂) z₁]
  have hp2 : a ^ (z₂ + r + 1) = a ^ (r + 1) * a ^ z₂ := by
    rw [show z₂ + r + 1 = (r + 1) + z₂ by omega, pow_add]
  have hp3 : a ^ (p + z₂ + r + 1) = a ^ (r + 1) * a ^ (p + z₂) := by
    rw [show p + z₂ + r + 1 = (r + 1) + (p + z₂) by omega, pow_add]
  rw [eq_div_iff (mul_ne_zero h1a hdenom_ne)]
  calc
    ((∑ k ∈ Finset.range (r + 1), a ^ k) + (∑ k ∈ Finset.Ico (p + z₁ + z₂ + r + 1) P, a ^ k) -
          ∑ k ∈ Finset.Ico (z₂ + r + 1) (p + z₂ + r + 1), a ^ k) / denom * ((1 - a) * denom)
        = ((∑ k ∈ Finset.range (r + 1), a ^ k) +
              (∑ k ∈ Finset.Ico (p + z₁ + z₂ + r + 1) P, a ^ k) -
            ∑ k ∈ Finset.Ico (z₂ + r + 1) (p + z₂ + r + 1), a ^ k) * (1 - a) := by
      field_simp [hdenom_ne]
    _ = (1 - a ^ (r + 1)) + (a ^ (p + z₁ + z₂ + r + 1) - a ^ P) -
          (a ^ (z₂ + r + 1) - a ^ (p + z₂ + r + 1)) := by
      rw [sub_mul, add_mul, hg1, hg2, hg3]
    _ = 1 - a ^ P - a ^ (r + 1) * (1 + a ^ z₂ - a ^ (p + z₂) * (1 + a ^ z₁)) := by
      rw [hp1, hp2, hp3]; ring

private lemma periodicExt_fourBlockSign_zero_zero {h : ℕ} (hh : 0 < h) :
    periodicExt (by omega : 0 < h + 0 + h + 0) (fourBlockSign h 0 h 0) =
      periodicExt (by omega : 0 < h + h) (twoBlockSign h h) := by
  have heq_fb : fourBlockSign h 0 h 0 = twoBlockSign h h := by
    ext z
    simp only [fourBlockSign_apply, twoBlockSign_apply]
    rcases lt_or_ge z.1 h with hlt | hge
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn]
    · have hn1 : ¬ z.1 < h := not_lt_of_ge hge
      have hn2 : ¬ z.1 < h + 0 := by omega
      have h3 : z.1 < h + 0 + h := by have := z.2; omega
      rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hn1,
        ite_eq_right_iff.mpr fun hn ↦ absurd hn hn2,
        ite_eq_left_iff.mpr fun hn ↦ absurd h3 hn,
        ite_eq_right_iff.mpr fun hn ↦ absurd hn hn1]
  ext t
  have hP0_eq : h + 0 + h + 0 = h + h := by omega
  have hPz1 : (0 : ℤ) < ((h + 0 + h + 0 : ℕ) : ℤ) := by
    exact_mod_cast (by omega : 0 < h + 0 + h + 0)
  have hPz2 : (0 : ℤ) < ((h + h : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < h + h)
  rw [periodicExt_apply (by omega : 0 < h + 0 + h + 0) _ _
    ((Int.toNat_lt (Int.emod_nonneg _ hPz1.ne')).mpr (Int.emod_lt_of_pos _ hPz1))]
  rw [periodicExt_apply (by omega : 0 < h + h) _ _
    ((Int.toNat_lt (Int.emod_nonneg _ hPz2.ne')).mpr (Int.emod_lt_of_pos _ hPz2))]
  simp only [hP0_eq, heq_fb]

/-- Closed-form convolution `C_{g_a}(s_h)(t)` for `0 ≤ t < h`, where `s_h` is the `2h`-periodic
square wave `twoBlockSign h h` and `g_a = geomImpulse a` (`0 ≤ a < 1`). -/
theorem conv_geomImpulse_twoBlockSign {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    {h : ℕ} (hh : 0 < h) {t : ℕ} (ht : t < h) :
    conv (geomImpulse a) (periodicExt (by omega : 0 < h + h) (twoBlockSign h h)) (t : ℤ) =
      (1 + a ^ h - 2 * a ^ (t + 1)) / ((1 - a) * (1 + a ^ h)) := by
  rw [← periodicExt_fourBlockSign_zero_zero hh,
    conv_geomImpulse_fourBlockSign_eval ha0 ha1 hh (by omega) (by omega) ht]
  have hP_eq : h + 0 + h + 0 = h + h := by omega
  have hadd : a ^ (h + 0 + h + 0) = a ^ h * a ^ h := by rw [hP_eq, pow_add]
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.ne'
  have h1ah : 1 - a ^ h ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ ha0 ha1 hh.ne').ne'
  have h1ahp : 1 + a ^ h ≠ 0 := by linarith [pow_nonneg ha0 h]
  rw [hadd, pow_zero, add_zero]
  have hnum : 1 - a ^ h * a ^ h - a ^ (t + 1) * (1 + 1 - a ^ h * (1 + 1)) =
      (1 - a ^ h) * (1 + a ^ h - 2 * a ^ (t + 1)) := by ring
  have hden : (1 - a) * (1 - a ^ h * a ^ h) = (1 - a ^ h) * ((1 - a) * (1 + a ^ h)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ h1ah]

theorem conv_geomImpulse_twoBlockSign_pos_iff {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    {h : ℕ} (hh : 0 < h) {t : ℕ} (ht : t < h) :
    0 < conv (geomImpulse a) (periodicExt (by omega : 0 < h + h) (twoBlockSign h h)) (t : ℤ) ↔
      2 * a ^ (t + 1) < 1 + a ^ h := by
  rw [conv_geomImpulse_twoBlockSign ha0 ha1 hh ht]
  have hden : 0 < (1 - a) * (1 + a ^ h) :=
    mul_pos (sub_pos.mpr ha1) (by linarith [pow_nonneg ha0 h])
  rw [div_pos_iff_of_pos_right hden]
  constructor <;> intro hlt <;> linarith

theorem conv_geomImpulse_twoBlockSign_neg_iff {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    {h : ℕ} (hh : 0 < h) {t : ℕ} (ht : t < h) :
    conv (geomImpulse a) (periodicExt (by omega : 0 < h + h) (twoBlockSign h h)) (t : ℤ) < 0 ↔
      1 + a ^ h < 2 * a ^ (t + 1) := by
  rw [conv_geomImpulse_twoBlockSign ha0 ha1 hh ht]
  have hden : 0 < (1 - a) * (1 + a ^ h) :=
    mul_pos (sub_pos.mpr ha1) (by linarith [pow_nonneg ha0 h])
  rw [div_neg_iff]
  constructor
  · rintro (⟨_, hden_neg⟩ | ⟨hneg, _⟩)
    · exact absurd hden_neg (not_lt_of_gt hden)
    · linarith
  · intro hlt
    exact Or.inr ⟨by linarith, hden⟩

private lemma periodicExt_fourBlockSign_shift_neg {p z₁ z₂ : ℕ} (hp : 1 ≤ p) (t : ℤ) :
    periodicExt (by omega : 0 < p + z₁ + p + z₂) (fourBlockSign p z₁ p z₂)
        (t + ((p + z₁ : ℕ) : ℤ)) =
      -periodicExt (by omega : 0 < p + z₂ + p + z₁) (fourBlockSign p z₂ p z₁) t := by
  let P₁ := p + z₁ + p + z₂
  let P₂ := p + z₂ + p + z₁
  have hP1 : 0 < P₁ := by dsimp [P₁]; omega
  have hP2 : 0 < P₂ := by dsimp [P₂]; omega
  have hPeq : P₁ = P₂ := by dsimp [P₁, P₂]; omega
  have hP10 : (P₁ : ℤ) ≠ 0 := by omega
  have hP20 : (P₂ : ℤ) ≠ 0 := by omega
  have hP1z : (0 : ℤ) < (P₁ : ℤ) := by exact_mod_cast hP1
  have hP2z : (0 : ℤ) < (P₂ : ℤ) := by exact_mod_cast hP2
  let a := (t % (P₂ : ℤ)).toNat
  let b := ((t + ((p + z₁ : ℕ) : ℤ)) % (P₁ : ℤ)).toNat
  have ha_lt : a < P₂ := (Int.toNat_lt (Int.emod_nonneg _ hP20)).mpr (Int.emod_lt_of_pos _ hP2z)
  have hb_lt : b < P₁ := (Int.toNat_lt (Int.emod_nonneg _ hP10)).mpr (Int.emod_lt_of_pos _ hP1z)
  have ha_eq : (a : ℤ) = t % (P₂ : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hP20)
  have ha_eq' : (a : ℤ) = t % (P₁ : ℤ) := by
    rw [show (P₁ : ℤ) = (P₂ : ℤ) by exact_mod_cast hPeq]; exact ha_eq
  have hb_eq : b = (a + p + z₁) % P₁ := by
    have hmod_a : (a : ℤ) % (P₁ : ℤ) = (a : ℤ) := by rw [ha_eq', Int.emod_emod]
    have h1 : (t + ((p + z₁ : ℕ) : ℤ)) % (P₁ : ℤ) =
        ((a + p + z₁ : ℕ) : ℤ) % (P₁ : ℤ) := by
      rw [Int.add_emod, ← ha_eq', ← hmod_a, ← Int.add_emod]
      congr 1; push_cast; ring
    change ((t + ((p + z₁ : ℕ) : ℤ)) % (P₁ : ℤ)).toNat = (a + p + z₁) % P₁
    rw [h1]
    exact_mod_cast (rfl : ((((a + p + z₁ : ℕ) : ℤ) % (P₁ : ℤ)).toNat) = (a + p + z₁) % P₁)
  rw [periodicExt_apply hP1 _ _ hb_lt, periodicExt_apply hP2 _ _ ha_lt,
    fourBlockSign_apply, fourBlockSign_apply]
  change (if b < p then (1 : ℝ) else if b < p + z₁ then 0
      else if b < p + z₁ + p then -1 else 0) =
    -(if a < p then (1 : ℝ) else if a < p + z₂ then 0
      else if a < p + z₂ + p then -1 else 0)
  rw [hb_eq]
  rcases lt_or_ge a p with h1 | h1
  · rw [Nat.mod_eq_of_lt (by dsimp [P₁]; omega)]
    split_ifs <;> first | (norm_num; done) | omega
  · rcases lt_or_ge a (p + z₂) with h2 | h2
    · rw [Nat.mod_eq_of_lt (by dsimp [P₁]; omega)]
      split_ifs <;> first | (norm_num; done) | omega
    · rcases lt_or_ge a (p + z₂ + p) with h3 | h3
      · rw [show (a + p + z₁) % P₁ = a - (p + z₂) by
          rw [show a + p + z₁ = (a - (p + z₂)) + P₁ by dsimp [P₁]; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
        split_ifs <;> first | (norm_num; done) | omega
      · rw [show (a + p + z₁) % P₁ = p + (a - (p + z₂ + p)) by
          rw [show a + p + z₁ = (p + (a - (p + z₂ + p))) + P₁ by dsimp [P₁]; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by dsimp [P₁, P₂] at *; omega)]]
        dsimp [P₂] at ha_lt
        split_ifs <;> first | (norm_num; done) | omega

private lemma periodicExt_twoBlockSign_anti_local {h : ℕ} (hh : 0 < h) (t : ℤ) :
    periodicExt (by omega : 0 < h + h) (twoBlockSign h h) (t + (h : ℤ)) =
      -periodicExt (by omega : 0 < h + h) (twoBlockSign h h) t := by
  rw [← periodicExt_fourBlockSign_zero_zero hh]
  simpa using periodicExt_fourBlockSign_shift_neg (p := h) (z₁ := 0) (z₂ := 0) hh t

private lemma twoBlockSign_isUnimodalOscillationPattern {h : ℕ} (hh : 0 < h) :
    IsUnimodalOscillationPattern (h + h)
      (periodicExt (by omega : 0 < h + h) (twoBlockSign h h)) := by
  let P := h + h
  have hP : 0 < P := by omega
  have htb_uni : Matrix.IsCyclicUnimodal (twoBlockSign h h) := by
    rw [Matrix.isCyclicUnimodal_def]
    refine Or.inr ⟨⟨0, hP⟩, ⟨h - 1, by omega⟩, ?_, ?_⟩
    · intro i j hij hjm
      simp only [pow_zero, Equiv.Perm.coe_one, Function.comp_id, twoBlockSign_apply]
      have hi_le_j : i.1 ≤ j.1 := hij
      have hi : i.1 < h := by change j.1 ≤ h - 1 at hjm; omega
      have hj : j.1 < h := by change j.1 ≤ h - 1 at hjm; omega
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hi hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hj hn]
    · intro i j _ hij
      simp only [pow_zero, Equiv.Perm.coe_one, Function.comp_id, twoBlockSign_apply]
      have hij' : i.1 ≤ j.1 := hij
      split_ifs <;> first | (norm_num; done) | omega
  have hs_le : Matrix.cyclicWeakSignChanges (twoBlockSign h h) ≤ 2 :=
    htb_uni.cyclicWeakSignChanges_le_two
  have hs_ge : 2 ≤ Matrix.cyclicWeakSignChanges (twoBlockSign h h) :=
    (Matrix.two_le_cyclicWeakSignChanges_iff (twoBlockSign h h)).mpr
      ⟨⟨0, hP⟩, ⟨h, by omega⟩, 1,
        by simp [twoBlockSign_apply, hh], by simp [twoBlockSign_apply]⟩
  have hs2 : Matrix.cyclicStrongSignChanges (twoBlockSign h h) = 2 := by
    rw [Matrix.cyclicStrongSignChanges_eq_weakSignChanges_of_forall_ne_zero (fun i ↦ by
      simp [twoBlockSign_apply]; split_ifs <;> norm_num)]
    exact le_antisymm hs_le hs_ge
  have hdiff_le :
      Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff (twoBlockSign h h)) ≤ 2 :=
    (Matrix.cyclicWeakSignChanges_cyclicForwardDiff_le_two_iff_isCyclicUnimodal _).mpr htb_uni
  have hdiff_ge :
      2 ≤ Matrix.cyclicWeakSignChanges (Matrix.cyclicForwardDiff (twoBlockSign h h)) := by
    have : NeZero P := ⟨hP.ne'⟩
    let i0 : Fin P := ⟨h - 1, by dsimp [P]; omega⟩
    let i1 : Fin P := ⟨h + h - 1, by dsimp [P]; omega⟩
    have hrot0 : finRotate P i0 = ⟨h, by dsimp [P]; omega⟩ := by
      ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp [i0, P]; omega)]
      dsimp [i0]; omega
    have hrot1 : finRotate P i1 = ⟨0, hP⟩ := by
      ext
      have h1 := Fin.coe_finRotate_pow 1 i1
      simp only [pow_one] at h1
      rw [h1]; dsimp [i1, P]; rw [show h + h - 1 + 1 = h + h by omega, Nat.mod_self]
    have hd0 : Matrix.cyclicForwardDiff (twoBlockSign h h) i0 = -2 := by
      rw [Matrix.cyclicForwardDiff_apply, hrot0]
      simp [twoBlockSign_apply, i0, hh]
      norm_num
    have hd1 : Matrix.cyclicForwardDiff (twoBlockSign h h) i1 = 2 := by
      rw [Matrix.cyclicForwardDiff_apply, hrot1]
      have hnot : ¬ h + h - 1 < h := by omega
      simp [twoBlockSign_apply, i1, hh, hnot]
      norm_num
    exact (Matrix.two_le_cyclicWeakSignChanges_iff _).mpr ⟨i1, i0, 1,
      by rw [hd1]; norm_num, by rw [hd0]; norm_num⟩
  rw [isUnimodalOscillationPattern_def]
  refine ⟨hP, periodic_periodicExt hP (twoBlockSign h h), ?_, ?_⟩
  · rw [truncation_periodicExt]; exact le_antisymm hdiff_le hdiff_ge
  · rw [truncation_periodicExt]; exact hs2

private lemma periodic_relay_eq_of_relayVec {P : ℕ} (hP : 0 < P) {u : ℤ → ℝ}
    (hu_per : Function.Periodic u (P : ℤ)) {v : Fin P → ℝ}
    (hrel : relayVec (truncation P u) = v) (t : ℤ) :
    relay (u t) = periodicExt hP v t := by
  have hr_per : Function.Periodic (fun r ↦ relay (u r)) (P : ℤ) :=
    fun r ↦ congrArg relay (hu_per r)
  have hs_per : Function.Periodic (periodicExt hP v) (P : ℤ) := periodic_periodicExt hP v
  rw [periodic_eq_mod hr_per t, periodic_eq_mod hs_per t]
  have hP0 : (P : ℤ) ≠ 0 := by omega
  have hPz : (0 : ℤ) < (P : ℤ) := by exact_mod_cast hP
  have hnn := Int.emod_nonneg t hP0
  let i : Fin P := ⟨(t % (P : ℤ)).toNat, (Int.toNat_lt hnn).mpr (Int.emod_lt_of_pos t hPz)⟩
  have hi_eq : (i : ℤ) = t % (P : ℤ) := Int.toNat_of_nonneg hnn
  rw [← hi_eq]
  have h1 := congrFun hrel i
  have h2 := congrFun (truncation_periodicExt hP v) i
  simp only [relayVec_apply, truncation_apply] at h1 h2
  exact h1.trans h2.symm

/-- Sufficient inequality criterion for a `2 * h`-periodic square-wave delayed self-oscillation of
`geomImpulse a` when `1 ≤ P_d ≤ h` (`0 < a < 1`). -/
theorem exists_isDelayedSelfOscillation_twoBlockSign_of_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {h P_d : ℕ} (hPd : 1 ≤ P_d) (hPdh : P_d ≤ h)
    (hlow : 2 * a ^ (h - P_d + 1) < 1 + a ^ h)
    (hup : P_d < h → 1 + a ^ h < 2 * a ^ (h - P_d)) :
    let s := periodicExt (by omega : 0 < h + h) (twoBlockSign h h)
    let u : ℤ → ℝ := fun t ↦ -conv (geomImpulse a) s (t - (P_d : ℤ))
    IsDelayedSelfOscillation (2 * h) P_d (geomImpulse a) u ∧
      IsUnimodalOscillationPattern (2 * h) u ∧
      relayVec (truncation (2 * h) u) = twoBlockSign h h ∘ Fin.cast (two_mul h) := by
  intro s u
  let P := h + h
  have hh : 0 < h := lt_of_lt_of_le hPd hPdh
  have hP : 0 < P := by omega
  have hP1 : 1 < P := by omega
  have hg₀ : IsMonoDecImpulse (geomImpulse a) := geomImpulse_isMonoDecImpulse ha0 ha1
  let y : ℤ → ℝ := conv (geomImpulse a) s
  have hy_anti : ∀ t : ℤ, y (t + (h : ℤ)) = -y t := fun t ↦ by
    have hs_fn : (fun r : ℤ ↦ s (r + (h : ℤ))) = -s :=
      funext (periodicExt_twoBlockSign_anti_local hh)
    dsimp [y]
    rw [← conv_shift_input (geomImpulse a) s (h : ℤ) t, hs_fn, conv_neg_right]
  have hu_anti : ∀ t : ℤ, u (t + (h : ℤ)) = -u t := fun t ↦ by
    change -y (t + (h : ℤ) - (P_d : ℤ)) = -(-y (t - (P_d : ℤ)))
    rw [show t + (h : ℤ) - (P_d : ℤ) = (t - (P_d : ℤ)) + (h : ℤ) by ring, hy_anti, neg_neg]
  have hu_pos_lt_h : ∀ i : ℕ, i < h → 0 < u (i : ℤ) := fun i hi ↦ by
    dsimp [u, y]
    rcases lt_or_ge i P_d with hiPd | hiPd
    · have hshift : (i : ℤ) - (P_d : ℤ) = ((i + h - P_d : ℕ) : ℤ) - (h : ℤ) := by omega
      have hy_sub : conv (geomImpulse a) s (((i + h - P_d : ℕ) : ℤ) - (h : ℤ)) =
          -conv (geomImpulse a) s ((i + h - P_d : ℕ) : ℤ) := by
        have h1 := hy_anti (((i + h - P_d : ℕ) : ℤ) - (h : ℤ))
        rw [sub_add_cancel] at h1
        linarith
      rw [hshift, hy_sub, neg_neg]
      rw [conv_geomImpulse_twoBlockSign_pos_iff ha0.le ha1 hh (by omega)]
      have hpow_le : a ^ (i + h - P_d + 1) ≤ a ^ (h - P_d + 1) :=
        pow_le_pow_of_le_one ha0.le ha1.le (by omega)
      linarith
    · have hlt_Pd : P_d < h := lt_of_le_of_lt hiPd hi
      have hup' := hup hlt_Pd
      rw [show (i : ℤ) - (P_d : ℤ) = ((i - P_d : ℕ) : ℤ) by omega, neg_pos,
        conv_geomImpulse_twoBlockSign_neg_iff ha0.le ha1 hh (by omega)]
      have hpow_le : a ^ (h - P_d) ≤ a ^ (i - P_d + 1) :=
        pow_le_pow_of_le_one ha0.le ha1.le (by omega)
      linarith
  have hs_per : Function.Periodic s (P : ℤ) := periodic_periodicExt hP (twoBlockSign h h)
  have hu_per : Function.Periodic u (P : ℤ) := by
    have hy_per : Function.Periodic y (P : ℤ) := periodic_conv hg₀.memℓp hP hs_per
    intro t
    change -y (t + (P : ℤ) - (P_d : ℤ)) = -y (t - (P_d : ℤ))
    rw [show t + (P : ℤ) - (P_d : ℤ) = (t - (P_d : ℤ)) + (P : ℤ) by ring, hy_per]
  have hrel_u : relayVec (truncation P u) = twoBlockSign h h := by
    ext i
    simp only [relayVec_apply, truncation_apply, twoBlockSign_apply]
    rcases lt_or_ge i.1 h with hlt | hge
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn, relay_of_pos (hu_pos_lt_h i.1 hlt)]
    · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn (not_lt_of_ge hge)]
      have hi_eq : (i : ℤ) = ((i.1 - h : ℕ) : ℤ) + (h : ℤ) := by omega
      rw [hi_eq, hu_anti]
      exact relay_of_neg (neg_lt_zero.mpr (hu_pos_lt_h (i.1 - h) (by dsimp [P] at *; omega)))
  have hrel_eq_s : ∀ t : ℤ, relay (u t) = s t :=
    periodic_relay_eq_of_relayVec hP hu_per hrel_u
  have hs_rel_eq : ∀ t : ℤ, relay (s t) = s t := fun t ↦ by
    rw [← hrel_eq_s t]
    rcases lt_trichotomy (u t) 0 with h | h | h <;> simp [h]
  have hs_uni : IsUnimodalOscillationPattern P s := twoBlockSign_isUnimodalOscillationPattern hh
  have hbal : posCount (truncation P s) = negCount (truncation P s) := by
    rw [truncation_periodicExt]
    classical
    rw [posCount_def, negCount_def]
    have hp_filt : Finset.univ.filter (fun i : Fin P ↦ 0 < twoBlockSign h h i) =
        Finset.univ.filter (fun i : Fin P ↦ i.1 < h) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, twoBlockSign_apply]
      split_ifs <;> constructor <;> intro hz <;> linarith
    have hn_filt : Finset.univ.filter (fun i : Fin P ↦ twoBlockSign h h i < 0) =
        Finset.univ.filter (fun i : Fin P ↦ h ≤ i.1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, twoBlockSign_apply]
      split_ifs <;> constructor <;> intro hz <;> first | omega | linarith
    rw [hp_filt, hn_filt]
    refine Finset.card_bij
      (fun i hi ↦ ⟨i.1 + h, by have := (Finset.mem_filter.mp hi).2; dsimp [P]; omega⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
      fun j hj ↦ ?_
    have hjP : j.1 < P := j.2
    have hj_ge : h ≤ j.1 := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.1 - h, by dsimp [P] at hjP; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
  have ho_uni : IsUnimodalOscillationPattern P (openLoop (geomImpulse a) s) :=
    ((lem_Mickey_pres hP1 hg₀ hs_uni).2 hbal).2
  have hu_eq_open : u = fun t ↦ openLoop (geomImpulse a) s (t + (-(P_d : ℤ))) := by
    ext t
    have hfn : (fun r : ℤ ↦ relay (s r)) = s := funext hs_rel_eq
    dsimp [u]
    rw [openLoop_apply, hfn, sub_eq_add_neg]
  have hu_uni_P : IsUnimodalOscillationPattern P u := by
    rw [hu_eq_open]
    exact ho_uni.shift (-(P_d : ℤ))
  have hu_fp : ∀ t : ℤ, u t = -conv (geomImpulse a) (fun r ↦ relay (u r)) (t - (P_d : ℤ)) :=
    fun t ↦ by
      have hfn : (fun r : ℤ ↦ relay (u r)) = s := funext hrel_eq_s
      rw [hfn]
  have hu_del_P : IsDelayedSelfOscillation P P_d (geomImpulse a) u := by
    rw [isDelayedSelfOscillation_def]
    exact ⟨hP, hu_per, hu_fp, hu_uni_P.cyclicWeakSignChanges_diff.ge⟩
  have h2 : P = 2 * h := (two_mul h).symm
  have hu_del : IsDelayedSelfOscillation (2 * h) P_d (geomImpulse a) u := by
    rw [← h2]; exact hu_del_P
  have hu_uni : IsUnimodalOscillationPattern (2 * h) u := by
    rw [← h2]; exact hu_uni_P
  refine ⟨hu_del, hu_uni, ?_⟩
  ext i
  have hi := congrFun hrel_u (Fin.cast h2.symm i)
  simpa [Function.comp_apply, relayVec_apply, truncation_apply, twoBlockSign_apply] using hi

private lemma conv_geomImpulse_fourBlockSign_ne_zero_nine_tenths {p z₂ r : ℕ}
    (hp : 1 ≤ p) (hz2 : z₂ ≤ 1) (hr : r < p) :
    conv (geomImpulse (9 / 10))
      (periodicExt (by omega : 0 < p + 1 + p + z₂) (fourBlockSign p 1 p z₂)) (r : ℤ) ≠ 0 := by
  let P := p + 1 + p + z₂
  rw [conv_geomImpulse_fourBlockSign_eval (by norm_num) (by norm_num) hp (le_refl 1) hz2 hr]
  change (1 - (9 / 10 : ℝ) ^ P -
      (9 / 10 : ℝ) ^ (r + 1) * (1 + (9 / 10 : ℝ) ^ z₂ -
        (9 / 10 : ℝ) ^ (p + z₂) * (1 + (9 / 10 : ℝ) ^ 1))) /
      ((1 - 9 / 10 : ℝ) * (1 - (9 / 10 : ℝ) ^ P)) ≠ 0
  have hP : 1 ≤ P := by dsimp [P]; omega
  have hden : (1 - (9 / 10 : ℝ)) * (1 - (9 / 10 : ℝ) ^ P) ≠ 0 :=
    mul_ne_zero (by norm_num)
      (sub_ne_zero.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)).ne')
  intro hdiv0
  have hnum0 : 1 - (9 / 10 : ℝ) ^ P - (9 / 10 : ℝ) ^ (r + 1) - (9 / 10 : ℝ) ^ (r + 1 + z₂) +
      (9 / 10 : ℝ) ^ (r + 1 + p + z₂) + (9 / 10 : ℝ) ^ (r + 1 + p + z₂ + 1) = 0 := by
    have h0 : 1 - (9 / 10 : ℝ) ^ P - (9 / 10 : ℝ) ^ (r + 1) * (1 + (9 / 10 : ℝ) ^ z₂ -
        (9 / 10 : ℝ) ^ (p + z₂) * (1 + 9 / 10 : ℝ)) = 0 := by simpa [hden] using hdiv0
    calc
      1 - (9 / 10 : ℝ) ^ P - (9 / 10 : ℝ) ^ (r + 1) - (9 / 10 : ℝ) ^ (r + 1 + z₂) +
          (9 / 10 : ℝ) ^ (r + 1 + p + z₂) + (9 / 10 : ℝ) ^ (r + 1 + p + z₂ + 1)
          = 1 - (9 / 10 : ℝ) ^ P - (9 / 10 : ℝ) ^ (r + 1) * (1 + (9 / 10 : ℝ) ^ z₂ -
              (9 / 10 : ℝ) ^ (p + z₂) * (1 + 9 / 10 : ℝ)) := by
        simp only [pow_add, pow_one]; ring
      _ = 0 := h0
  have hclear : ∀ k : ℕ, k ≤ P →
      (9 / 10 : ℝ) ^ k * (10 : ℝ) ^ P = ((9 ^ k * 10 ^ (P - k) : ℤ) : ℝ) := fun k hk ↦ by
    have hPsplit : (10 : ℝ) ^ P = (10 : ℝ) ^ k * (10 : ℝ) ^ (P - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [hPsplit, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero k (by norm_num))]
    push_cast; rfl
  have hmul := congrArg (· * (10 : ℝ) ^ P) hnum0
  rw [zero_mul, add_mul, add_mul, sub_mul, sub_mul, sub_mul, one_mul,
    hclear P le_rfl, hclear (r + 1) (by dsimp [P]; omega),
    hclear (r + 1 + z₂) (by dsimp [P]; omega),
    hclear (r + 1 + p + z₂) (by dsimp [P]; omega),
    hclear (r + 1 + p + z₂ + 1) (by dsimp [P]; omega)] at hmul
  have hint : (10 : ℤ) ^ P =
      9 ^ P * 10 ^ (P - P) + 9 ^ (r + 1) * 10 ^ (P - (r + 1)) +
        9 ^ (r + 1 + z₂) * 10 ^ (P - (r + 1 + z₂)) -
        9 ^ (r + 1 + p + z₂) * 10 ^ (P - (r + 1 + p + z₂)) -
        9 ^ (r + 1 + p + z₂ + 1) * 10 ^ (P - (r + 1 + p + z₂ + 1)) := by
    have hcast : ((10 ^ P - 9 ^ P * 10 ^ (P - P) - 9 ^ (r + 1) * 10 ^ (P - (r + 1)) -
        9 ^ (r + 1 + z₂) * 10 ^ (P - (r + 1 + z₂)) +
        9 ^ (r + 1 + p + z₂) * 10 ^ (P - (r + 1 + p + z₂)) +
        9 ^ (r + 1 + p + z₂ + 1) * 10 ^ (P - (r + 1 + p + z₂ + 1)) : ℤ) : ℝ) = 0 := by
      push_cast at hmul ⊢; exact hmul
    linarith [Int.cast_eq_zero.mp hcast]
  have h9 : ∀ k : ℕ, 1 ≤ k → (3 : ℤ) ∣ (9 : ℤ) ^ k := fun k hk ↦ by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_succ]; exact dvd_mul_of_dvd_right (by norm_num) _
  have hdvd3 : (3 : ℤ) ∣ (10 : ℤ) ^ P := by
    rw [hint]
    exact dvd_sub (dvd_sub (dvd_add (dvd_add
      (dvd_mul_of_dvd_left (h9 P hP) _)
      (dvd_mul_of_dvd_left (h9 _ (by omega)) _))
      (dvd_mul_of_dvd_left (h9 _ (by omega)) _))
      (dvd_mul_of_dvd_left (h9 _ (by omega)) _))
      (dvd_mul_of_dvd_left (h9 _ (by omega)) _)
  have hmod10 : ((10 : ℤ) ^ P) % 3 = 1 := by
    induction P with
    | zero => simp
    | succ k ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
  have hmod0 : ((10 : ℤ) ^ P) % 3 = 0 := Int.emod_eq_zero_of_dvd hdvd3
  omega

end GeometricConvolution

/-! ### 3. Example 1: `G₀(z) = z / (z - 0.1)` (`main.tex:356-506`, Figure 3) -/

section Example1

/-- Closed-form transfer function for `G₀(z) = z / (z - 0.1)` (`main.tex:359`). -/
theorem example1_transferFun {z : ℂ} (hz : ‖((1 / 10 : ℝ) : ℂ)‖ < ‖z‖) :
    transferFun (geomImpulse (1 / 10)) z = z / (z - (1 / 10 : ℂ)) := by
  simpa using transferFun_geomImpulse (a := (1 / 10 : ℝ)) hz

theorem example1_isMonoDecImpulse : IsMonoDecImpulse (geomImpulse (1 / 10)) :=
  geomImpulse_isMonoDecImpulse (by norm_num) (by norm_num)

theorem example1_isConvexImpulse : IsConvexImpulse (geomImpulse (1 / 10)) :=
  geomImpulse_isConvexImpulse (by norm_num) (by norm_num)

/-- In Example 1 (`g₀(t) = 0.1^t`), a unimodal delayed self-oscillation of period `2 * P_d` with
square-wave relay pattern `[1_{P_d}, -1_{P_d}]` exists for every `1 ≤ P_d` (`main.tex:361`,
red points in Figure 3a). -/
theorem example1_two_mul_exists {P_d : ℕ} (hPd : 1 ≤ P_d) :
    ∃ u : ℤ → ℝ,
      IsDelayedSelfOscillation (2 * P_d) P_d (geomImpulse (1 / 10)) u ∧
        IsUnimodalOscillationPattern (2 * P_d) u ∧
        ∀ i : Fin (2 * P_d), relay (truncation (2 * P_d) u i) = if i.1 < P_d then 1 else -1 := by
  have hg₀0 : 0 < geomImpulse (1 / 10) 0 := by rw [geomImpulse_zero]; norm_num
  let s := periodicExt (by omega : 0 < P_d + P_d) (twoBlockSign P_d P_d)
  have hs_pos : 0 < conv (geomImpulse (1 / 10)) s 0 := by
    change 0 < conv (geomImpulse (1 / 10))
      (periodicExt (by omega : 0 < P_d + P_d) (twoBlockSign P_d P_d)) ((0 : ℕ) : ℤ)
    rw [conv_geomImpulse_twoBlockSign_pos_iff (by norm_num) (by norm_num) hPd hPd]
    have hpow_pos : (0 : ℝ) < (1 / 10 : ℝ) ^ P_d := pow_pos (by norm_num) P_d
    norm_num
    linarith
  obtain ⟨hdel, huni, hrel⟩ := exists_isDelayedSelfOscillation_two_mul_of_conv_pos hPd
    example1_isMonoDecImpulse hg₀0 hs_pos
  refine ⟨_, hdel, huni, fun i ↦ ?_⟩
  have hi := congrFun hrel i
  simpa [relayVec_apply, twoBlockSign_apply] using hi

/-- Every point `(P_d, P)` plotted in Figure 3a (`main.tex:387-417`) — both the red pairs
`(P_d, 2 * P_d)` (`1 ≤ P_d ≤ 12`) and the blue subharmonic pairs `(3, 2), (5, 2), (6, 4), (7, 2),
(9, 2), (9, 6), (10, 4), (11, 2), (12, 8)` — admits a unimodal delayed self-oscillation for
`g₀(t) = 0.1^t` with sign pattern `[1_{P/2}, -1_{P/2}]`. -/
theorem example1_fig3a_pairs :
    (∀ P_d ∈ Finset.Icc 1 12,
      ∃ u : ℤ → ℝ,
        IsDelayedSelfOscillation (2 * P_d) P_d (geomImpulse (1 / 10)) u ∧
          IsUnimodalOscillationPattern (2 * P_d) u ∧
          ∀ i : Fin (2 * P_d),
            relay (truncation (2 * P_d) u i) = if i.1 < P_d then 1 else -1) ∧
    (∀ p ∈ ([ (3, 2), (5, 2), (6, 4), (7, 2), (9, 2), (9, 6), (10, 4), (11, 2), (12, 8) ] :
        List (ℕ × ℕ)),
      ∃ u : ℤ → ℝ,
        IsDelayedSelfOscillation p.2 p.1 (geomImpulse (1 / 10)) u ∧
          IsUnimodalOscillationPattern p.2 u ∧
          ∀ i : Fin p.2, relay (truncation p.2 u i) = if i.1 < p.2 / 2 then 1 else -1) := by
  refine ⟨fun P_d hPd ↦ example1_two_mul_exists (Finset.mem_Icc.mp hPd).1, ?_⟩
  have hg₀0 : 0 < geomImpulse (1 / 10) 0 := by rw [geomImpulse_zero]; norm_num
  have hsub : ∀ {P_d n P : ℕ}, 1 ≤ P_d → 0 < P → (2 * n + 1) * P = 2 * P_d →
      ∃ u : ℤ → ℝ,
        IsDelayedSelfOscillation P P_d (geomImpulse (1 / 10)) u ∧
          IsUnimodalOscillationPattern P u ∧
          ∀ i : Fin P, relay (truncation P u i) = if i.1 < P / 2 then 1 else -1 :=
    fun {P_d n P} hPd hP hdiv ↦ by
      obtain ⟨u₀, hdel₀, huni₀, _⟩ := example1_two_mul_exists hPd
      exact (cor_max_per_to_other hPd example1_isMonoDecImpulse hg₀0 ⟨u₀, hdel₀, huni₀⟩ hP hdiv).2
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hsub (n := 1) (by omega) (by omega) (by norm_num)
  · exact hsub (n := 2) (by omega) (by omega) (by norm_num)
  · exact hsub (n := 1) (by omega) (by omega) (by norm_num)
  · exact hsub (n := 3) (by omega) (by omega) (by norm_num)
  · exact hsub (n := 4) (by omega) (by omega) (by norm_num)
  · exact hsub (n := 1) (by omega) (by omega) (by norm_num)
  · exact hsub (n := 2) (by omega) (by omega) (by norm_num)
  · exact hsub (n := 5) (by omega) (by omega) (by norm_num)
  · exact hsub (n := 1) (by omega) (by omega) (by norm_num)

/-- For `P_d = 9` and `g₀(t) = 0.1^t`, unimodal delayed self-oscillations coexist at periods `2`,
`6`, and `18` (`main.tex:362`, Figure 3b). -/
theorem example1_Pd9_periods :
    ∀ P ∈ ({2, 6, 18} : Finset ℕ),
      ∃ u : ℤ → ℝ,
        IsDelayedSelfOscillation P 9 (geomImpulse (1 / 10)) u ∧
          IsUnimodalOscillationPattern P u ∧
          ∀ i : Fin P, relay (truncation P u i) = if i.1 < P / 2 then 1 else -1 := by
  have hg₀0 : 0 < geomImpulse (1 / 10) 0 := by rw [geomImpulse_zero]; norm_num
  obtain ⟨u₀, hdel₀, huni₀, _⟩ := example1_two_mul_exists (P_d := 9) (by omega)
  intro P hP
  simp only [Finset.mem_insert, Finset.mem_singleton] at hP
  rcases hP with rfl | rfl | rfl
  · exact (cor_max_per_to_other (P_d := 9) (by omega) example1_isMonoDecImpulse hg₀0
      ⟨u₀, hdel₀, huni₀⟩ (n := 4) (P := 2) (by omega) (by norm_num)).2
  · exact (cor_max_per_to_other (P_d := 9) (by omega) example1_isMonoDecImpulse hg₀0
      ⟨u₀, hdel₀, huni₀⟩ (n := 1) (P := 6) (by omega) (by norm_num)).2
  · exact (cor_max_per_to_other (P_d := 9) (by omega) example1_isMonoDecImpulse hg₀0
      ⟨u₀, hdel₀, huni₀⟩ (n := 0) (P := 18) (by omega) (by norm_num)).2

end Example1

/-! ### 4. Settling Times and Uniqueness / Nonexistence Criteria -/

section SettlingTimeAndNonexistence

private lemma tsum_tail_geomImpulse {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (t : ℕ) :
    (∑' k : ℕ, geomImpulse a ((t + k : ℕ) : ℤ)) = a ^ t / (1 - a) := by
  have hfn : (fun k : ℕ ↦ geomImpulse a ((t + k : ℕ) : ℤ)) = fun k : ℕ ↦ a ^ t * a ^ k := by
    ext k; rw [geomImpulse_nat, pow_add]
  rw [hfn, tsum_mul_left, tsum_geometric_of_lt_one ha0 ha1, div_eq_mul_inv]

private lemma sum_prefix_geomImpulse {a : ℝ} (ha1 : a < 1) (t : ℕ) :
    (∑ k ∈ Finset.range t, geomImpulse a (k : ℤ)) = (1 - a ^ t) / (1 - a) := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.ne'
  have hcongr : (∑ k ∈ Finset.range t, geomImpulse a (k : ℤ)) = ∑ k ∈ Finset.range t, a ^ k :=
    Finset.sum_congr rfl fun k _ ↦ geomImpulse_nat a k
  rw [hcongr, eq_div_iff h1a]
  have := geom_sum_mul a t
  linarith

/-- Settling time `P_s = 1` for `g₀₁(t) = 0.1^t`. -/
theorem settlingTime_geomImpulse_one_tenth : settlingTime (geomImpulse (1 / 10)) = 1 := by
  have hg : IsMonoDecImpulse (geomImpulse (1 / 10)) := example1_isMonoDecImpulse
  have hg0 : 0 < geomImpulse (1 / 10) 0 := by rw [geomImpulse_zero]; norm_num
  refine le_antisymm (settlingTime_le_of_lt ?_) (one_le_settlingTime hg hg0)
  rw [tsum_tail_geomImpulse (by norm_num) (by norm_num) 1,
    sum_prefix_geomImpulse (by norm_num) 1]
  norm_num

/-- Settling time `P_s = 7` for `g₀₂(t) = 0.9^t`. -/
theorem settlingTime_geomImpulse_nine_tenths : settlingTime (geomImpulse (9 / 10)) = 7 := by
  have hg : IsMonoDecImpulse (geomImpulse (9 / 10)) :=
    geomImpulse_isMonoDecImpulse (by norm_num) (by norm_num)
  have hg0 : 0 < geomImpulse (9 / 10) 0 := by rw [geomImpulse_zero]; norm_num
  refine le_antisymm (settlingTime_le_of_lt ?_) ?_
  · rw [tsum_tail_geomImpulse (by norm_num) (by norm_num) 7,
      sum_prefix_geomImpulse (by norm_num) 7]
    norm_num
  · by_contra hlt
    have hle6 : settlingTime (geomImpulse (9 / 10)) ≤ 6 := by omega
    have hlt_s := settlingTime_lt hg hg0
    rw [tsum_tail_geomImpulse (by norm_num) (by norm_num),
      sum_prefix_geomImpulse (by norm_num)] at hlt_s
    norm_num at hlt_s
    have hpow : (9 / 10 : ℝ) ^ 6 ≤ (9 / 10 : ℝ) ^ settlingTime (geomImpulse (9 / 10)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle6
    have hnum : (1 : ℝ) < 2 * (9 / 10 : ℝ) ^ 6 := by norm_num
    linarith

private lemma periodicSum_tail_lt_zero_of_settlingTime_eq_one {g : ℤ → ℝ}
    (hg : IsMonoDecImpulse g) (hg0 : 0 < g 0) (hs : settlingTime g = 1)
    {P : ℕ} (hP : 2 ≤ P) :
    let zeroFin : Fin P := ⟨0, by omega⟩
    (∑ k ∈ Finset.univ.erase zeroFin, periodicSum g P (k.1 : ℤ)) < periodicSum g P 0 := by
  intro zeroFin
  have hP0 : 0 < P := by omega
  have htail_lt := settlingTime_lt hg hg0
  rw [hs] at htail_lt
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero] at htail_lt
  have hgbar0 : g 0 ≤ periodicSum g P 0 := by
    rw [periodicSum_def]
    have hsum := summable_periodicSum hg.memℓp hP0 0
    simpa using hsum.le_tsum (0 : ℤ) fun m _ ↦ hg.nonneg _
  have hnat_sum : ∀ i : Fin P,
      periodicSum g P (i.1 : ℤ) = ∑' m : ℕ, g ((i.1 + m * P : ℕ) : ℤ) := fun i ↦ by
    rw [periodicSum_def]
    have hnat_eq : ∑' m : ℕ, g ((i.1 : ℤ) + (m : ℤ) * (P : ℤ)) =
        ∑' z : ℤ, g ((i.1 : ℤ) + z * (P : ℤ)) := by
      refine (Nat.cast_injective (R := ℤ)).tsum_eq
        (f := fun z : ℤ ↦ g ((i.1 : ℤ) + z * (P : ℤ))) fun z hz ↦ ?_
      have hge0 : (0 : ℤ) ≤ (i.1 : ℤ) + z * (P : ℤ) := by
        by_contra hlt; push Not at hlt; exact hz (hg.zero_of_lt_zero hlt)
      have hz_nn : 0 ≤ z := by
        have hiP : (i.1 : ℤ) < (P : ℤ) := by exact_mod_cast i.2
        nlinarith
      exact ⟨z.toNat, Int.toNat_of_nonneg hz_nn⟩
    rw [← hnat_eq]
    refine tsum_congr fun m ↦ ?_
    congr 1
  let NZ := {k : Fin P // k ≠ zeroFin}
  have hsum_eq : (∑ k ∈ Finset.univ.erase zeroFin, periodicSum g P (k.1 : ℤ)) =
      ∑ k : NZ, ∑' m : ℕ, g ((k.1.1 + m * P : ℕ) : ℤ) := by
    have h1 : (∑ k ∈ Finset.univ.erase zeroFin, periodicSum g P (k.1 : ℤ)) =
        ∑ k : NZ, periodicSum g P (k.1.1 : ℤ) :=
      Finset.sum_bij (fun k hk ↦ (⟨k, (Finset.mem_erase.mp hk).1⟩ : NZ))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
    rw [h1]
    exact Finset.sum_congr rfl fun k _ ↦ hnat_sum k.1
  let e : NZ × ℕ → ℕ := fun q ↦ (q.1.1.1 - 1) + q.2 * P
  have he_inj : Function.Injective e := by
    rintro ⟨⟨k₁, hk₁⟩, m₁⟩ ⟨⟨k₂, hk₂⟩, m₂⟩ heq
    dsimp [e] at heq
    have hk₁_pos : 1 ≤ k₁.1 :=
      Nat.pos_of_ne_zero fun h0 ↦ hk₁ (Fin.ext (by simpa [zeroFin] using h0))
    have hk₂_pos : 1 ≤ k₂.1 :=
      Nat.pos_of_ne_zero fun h0 ↦ hk₂ (Fin.ext (by simpa [zeroFin] using h0))
    have hk₁P := k₁.2
    have hk₂P := k₂.2
    have hmod := congrArg (· % P) heq
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    have hk_eq : k₁ = k₂ := Fin.ext (by omega)
    have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_right hP0 (by omega)
    cases hk_eq; subst hm_eq; rfl
  have hshift_sum : Summable (fun n : ℕ ↦ g ((1 + n : ℕ) : ℤ)) :=
    hg.summable_nat.comp_injective fun n₁ n₂ h ↦ by omega
  have hprod_sum : Summable (fun q : NZ × ℕ ↦ g ((1 + e q : ℕ) : ℤ)) :=
    hshift_sum.comp_injective he_inj
  have htsum_eq : ∑ k : NZ, ∑' m : ℕ, g ((k.1.1 + m * P : ℕ) : ℤ) =
      ∑' q : NZ × ℕ, g ((1 + e q : ℕ) : ℤ) := by
    rw [hprod_sum.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; ext m
    have hk_pos : 1 ≤ k.1.1 :=
      Nat.pos_of_ne_zero fun h0 ↦ k.2 (Fin.ext (by simpa [zeroFin] using h0))
    dsimp [e]
    congr 1
    omega
  have hle_tail : (∑' q : NZ × ℕ, g ((1 + e q : ℕ) : ℤ)) ≤
      ∑' n : ℕ, g ((1 + n : ℕ) : ℤ) := by
    refine hprod_sum.tsum_le_of_sum_le fun s ↦ ?_
    rw [← Finset.sum_image (f := fun n : ℕ ↦ g ((1 + n : ℕ) : ℤ))
      (fun _ _ _ _ h ↦ he_inj h)]
    exact hshift_sum.sum_le_tsum (s.image e) fun n _ ↦ hg.nonneg _
  rw [hsum_eq, htsum_eq]
  linarith

/-- Whenever `settlingTime g = 1` (e.g., `g₀₁(t) = 0.1^t`), every unimodal delayed
self-oscillation with `1 ≤ P_d ≤ P` has period `P = 2 * P_d`. -/
theorem unique_two_mul_period_of_settlingTime_eq_one {P P_d : ℕ} (hPd : 1 ≤ P_d)
    {g u : ℤ → ℝ} (hg : IsMonoDecImpulse g) (hg0 : 0 < g 0) (hs : settlingTime g = 1)
    (hu_del : IsDelayedSelfOscillation P P_d g u)
    (hu_uni : IsUnimodalOscillationPattern P u) (hPdP : P_d ≤ P) :
    P = 2 * P_d := by
  have hbounds := thm_bound_max_osc hPd hg hg0 hu_del hu_uni hPdP
  rw [hs] at hbounds
  by_contra hne
  have hgt : 2 * P_d < P := by omega
  obtain ⟨k, p, z₁, z₂, hsum, hp, hz1, hz2, hu_del', _, hsign⟩ :=
    exists_fourBlockSign_of_isDelayedSelfOscillation hg hu_del hu_uni
  subst hsum
  let P' := p + z₁ + p + z₂
  have hP' : 2 ≤ P' := by dsimp [P']; omega
  have hP'_pos : 0 < P' := by omega
  have : NeZero P' := ⟨hP'_pos.ne'⟩
  have hsign' : relayVec (truncation P' (fun t ↦ u (t + (k.1 : ℤ)))) = fourBlockSign p z₁ p z₂ := by
    ext i; exact congrFun hsign i
  let u' : ℤ → ℝ := fun t ↦ u (t + (k.1 : ℤ))
  let s' : ℤ → ℝ := periodicExt hP'_pos (fourBlockSign p z₁ p z₂)
  have hs'_eq : ∀ t : ℤ, relay (u' t) = s' t :=
    periodic_relay_eq_of_relayVec hP'_pos hu_del'.periodic hsign'
  have hs'_bound : ∀ r : ℤ, |s' r| ≤ 1 := fun r ↦ by
    rw [← hs'_eq r]; exact abs_relay_le_one _
  have hconv_eval : ∀ m : Fin P',
      u' ((m.1 + P_d : ℕ) : ℤ) =
        -(∑ j : Fin P', s' (((m - j : Fin P').1 : ℕ) : ℤ) *
            periodicSum g P' (j.1 : ℤ)) := fun m ↦ by
    have hfp := hu_del'.fixed_point ((m.1 + P_d : ℕ) : ℤ)
    have hfn : (fun r : ℤ ↦ relay (u' r)) = s' := funext hs'_eq
    have hsub : ((m.1 + P_d : ℕ) : ℤ) - (P_d : ℤ) = (m.1 : ℤ) := by omega
    change u' ((m.1 + P_d : ℕ) : ℤ) = -_
    change u' ((m.1 + P_d : ℕ) : ℤ) = -conv g (fun r ↦ relay (u' r)) _ at hfp
    rw [hfp, hfn, hsub, conv_eq_sum_periodicSum hg.memℓp hP'_pos
      (periodic_periodicExt hP'_pos (fourBlockSign p z₁ p z₂)) (m.1 : ℤ)]
    congr 1
    refine Fintype.sum_equiv (Equiv.subLeft m) _ _ fun i ↦ ?_
    have hgbar_eq : periodicSum g P' ((m.1 : ℤ) - (i.1 : ℤ)) =
        periodicSum g P' (((m - i : Fin P').1 : ℕ) : ℤ) := by
      have hper_g := periodic_periodicSum g P'
      rw [periodic_eq_mod hper_g ((m.1 : ℤ) - (i.1 : ℤ)),
        periodic_eq_mod hper_g (((m - i : Fin P').1 : ℕ) : ℤ)]
      congr 1
      have hlt : (((m - i : Fin P').1 : ℕ) : ℤ) < (P' : ℤ) := by exact_mod_cast (m - i).2
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]
      rcases le_or_gt i m with him | hmi
      · rw [Fin.coe_sub_iff_le.mpr him]
        have h1 : ((m.1 - i.1 : ℕ) : ℤ) = (m.1 : ℤ) - (i.1 : ℤ) := by
          have : i.1 ≤ m.1 := him; omega
        rw [h1, Int.emod_eq_of_lt (by omega) (by have := m.2; omega)]
      · rw [Fin.coe_sub_iff_lt.mpr hmi]
        have h1 : ((P' + m.1 - i.1 : ℕ) : ℤ) = (P' : ℤ) + ((m.1 : ℤ) - (i.1 : ℤ)) := by
          have := i.2; have : m.1 < i.1 := hmi; omega
        have hmod : ((m.1 : ℤ) - (i.1 : ℤ)) % (P' : ℤ) =
            ((P' : ℤ) + ((m.1 : ℤ) - (i.1 : ℤ))) % (P' : ℤ) := by
          rw [Int.add_emod, Int.emod_self, zero_add, Int.emod_emod]
        rw [h1, hmod, Int.emod_eq_of_lt (by have := i.2; have : m.1 < i.1 := hmi; omega)
          (by have := i.2; have : m.1 < i.1 := hmi; omega)]
    rw [hgbar_eq, Equiv.subLeft_apply, sub_sub_cancel]
  let z₀ : Fin P' := ⟨0, hP'_pos⟩
  have htail := periodicSum_tail_lt_zero_of_settlingTime_eq_one hg hg0 hs hP'
  dsimp only at htail
  have hconv_pos : ∀ m : Fin P', fourBlockSign p z₁ p z₂ m = 1 →
      u' ((m.1 + P_d : ℕ) : ℤ) < 0 := fun m hm ↦ by
    rw [hconv_eval m, neg_lt_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀)]
    have h0 : s' (((m - z₀ : Fin P').1 : ℕ) : ℤ) * periodicSum g P' (z₀.1 : ℤ) =
        periodicSum g P' 0 := by
      have hm_sub : m - z₀ = m := by ext; simp [z₀]
      have hz0_val : (z₀.1 : ℤ) = 0 := rfl
      have h1 := congrFun (truncation_periodicExt hP'_pos (fourBlockSign p z₁ p z₂)) m
      simp only [truncation_apply] at h1
      have hs0 : s' (m.1 : ℤ) = 1 := h1.trans hm
      rw [hm_sub, hs0, hz0_val, one_mul]
    have hrest : -(∑ k ∈ Finset.univ.erase z₀, periodicSum g P' (k.1 : ℤ)) ≤
        ∑ j ∈ Finset.univ.erase z₀,
          s' (((m - j : Fin P').1 : ℕ) : ℤ) * periodicSum g P' (j.1 : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hgb_pos := (hg.periodicSum_pos hP'_pos (j.1 : ℤ)).le
      have hs_neg1 : -1 ≤ s' (((m - j : Fin P').1 : ℕ) : ℤ) := (abs_le.mp (hs'_bound _)).1
      simpa using mul_le_mul_of_nonneg_right hs_neg1 hgb_pos
    rw [h0]; linarith
  have hconv_neg : ∀ m : Fin P', fourBlockSign p z₁ p z₂ m = -1 →
      0 < u' ((m.1 + P_d : ℕ) : ℤ) := fun m hm ↦ by
    rw [hconv_eval m, neg_pos]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀)]
    have h0 : s' (((m - z₀ : Fin P').1 : ℕ) : ℤ) * periodicSum g P' (z₀.1 : ℤ) =
        -periodicSum g P' 0 := by
      have hm_sub : m - z₀ = m := by ext; simp [z₀]
      have hz0_val : (z₀.1 : ℤ) = 0 := rfl
      have h1 := congrFun (truncation_periodicExt hP'_pos (fourBlockSign p z₁ p z₂)) m
      simp only [truncation_apply] at h1
      have hs0 : s' (m.1 : ℤ) = -1 := h1.trans hm
      rw [hm_sub, hs0, hz0_val, neg_one_mul]
    have hrest : ∑ j ∈ Finset.univ.erase z₀,
          s' (((m - j : Fin P').1 : ℕ) : ℤ) * periodicSum g P' (j.1 : ℤ) ≤
        ∑ k ∈ Finset.univ.erase z₀, periodicSum g P' (k.1 : ℤ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hgb_pos := (hg.periodicSum_pos hP'_pos (j.1 : ℤ)).le
      have hs_pos1 : s' (((m - j : Fin P').1 : ℕ) : ℤ) ≤ 1 := (abs_le.mp (hs'_bound _)).2
      simpa using mul_le_mul_of_nonneg_right hs_pos1 hgb_pos
    rw [h0]; linarith
  have hfb0 : fourBlockSign p z₁ p z₂ z₀ = 1 := by
    simp [fourBlockSign_apply, show z₀.1 < p by dsimp [z₀]; omega]
  rcases lt_or_ge P_d p with hlt_p | hge_p
  · have hu_neg := hconv_pos z₀ hfb0
    have hz0_eq : ((z₀.1 + P_d : ℕ) : ℤ) = (P_d : ℤ) := by simp [z₀]
    rw [hz0_eq] at hu_neg
    have hu_pos : 0 < u' (P_d : ℤ) := by
      have h1 := congrFun hsign' ⟨P_d, by dsimp [P']; omega⟩
      simp only [relayVec_apply, truncation_apply, fourBlockSign_apply, hlt_p, ↓reduceIte] at h1
      exact relay_pos_iff.mp (h1 ▸ zero_lt_one)
    linarith
  · have hpPd : p = P_d := by omega
    subst hpPd
    rcases (by omega : z₁ = 1 ∨ (z₁ = 0 ∧ z₂ = 1)) with rfl | ⟨rfl, rfl⟩
    · have hu_neg := hconv_pos z₀ hfb0
      have hz0_eq : ((z₀.1 + p : ℕ) : ℤ) = (p : ℤ) := by simp [z₀]
      rw [hz0_eq] at hu_neg
      have hu_zero : u' (p : ℤ) = 0 := by
        have h1 := congrFun hsign' ⟨p, by dsimp [P']; omega⟩
        simp only [relayVec_apply, truncation_apply, fourBlockSign_apply] at h1
        split_ifs at h1 <;> first | omega | exact relay_eq_zero_iff.mp h1
      linarith
    · have hm_lt : p < P' := by dsimp [P']; omega
      have hfb_m : fourBlockSign p 0 p 1 ⟨p, hm_lt⟩ = -1 := by
        simp only [fourBlockSign_apply]
        split_ifs <;> first | rfl | omega
      have hu_pos := hconv_neg ⟨p, hm_lt⟩ hfb_m
      have hu_zero : u' ((p + p : ℕ) : ℤ) = 0 := by
        have h1 := congrFun hsign' ⟨p + p, by dsimp [P']; omega⟩
        simp only [relayVec_apply, truncation_apply, fourBlockSign_apply] at h1
        split_ifs at h1 <;> first | omega | exact relay_eq_zero_iff.mp h1
      change 0 < u' ((p + p : ℕ) : ℤ) at hu_pos
      linarith

/-- For `g₀₂(t) = 0.9^t`, every unimodal delayed self-oscillation of period `P > 2 * P_d` must have
`z₁ = z₂ = 0`, hence even period `P = 2 * p` with `P_d < p`, and satisfies
`1 + 0.9^p < 2 * 0.9^(p - P_d)`. -/
private lemma nine_tenths_period_reduction {P P_d : ℕ} (hPd : 1 ≤ P_d) (hgt : 2 * P_d < P)
    {u : ℤ → ℝ}
    (hu_del : IsDelayedSelfOscillation P P_d (geomImpulse (9 / 10)) u)
    (hu_uni : IsUnimodalOscillationPattern P u) :
    ∃ p : ℕ, P = 2 * p ∧ P_d < p ∧ 1 + (9 / 10 : ℝ) ^ p < 2 * (9 / 10 : ℝ) ^ (p - P_d) := by
  have hg : IsMonoDecImpulse (geomImpulse (9 / 10)) :=
    geomImpulse_isMonoDecImpulse (by norm_num) (by norm_num)
  obtain ⟨k, p, z₁, z₂, hsum, hp, hz1, hz2, hu_del', _, hsign⟩ :=
    exists_fourBlockSign_of_isDelayedSelfOscillation hg hu_del hu_uni
  subst hsum
  let P' := p + z₁ + p + z₂
  have hP'_pos : 0 < P' := by omega
  have hPd_le_p : P_d ≤ p := by omega
  let u' : ℤ → ℝ := fun t ↦ u (t + (k.1 : ℤ))
  let s' : ℤ → ℝ := periodicExt hP'_pos (fourBlockSign p z₁ p z₂)
  have hsign' : relayVec (truncation P' u') = fourBlockSign p z₁ p z₂ := by
    ext i; exact congrFun hsign i
  have hs'_eq : ∀ t : ℤ, relay (u' t) = s' t :=
    periodic_relay_eq_of_relayVec hP'_pos hu_del'.periodic hsign'
  have hu'_eval : ∀ t : ℤ, u' t = -conv (geomImpulse (9 / 10)) s' (t - (P_d : ℤ)) := fun t ↦ by
    have hfn : (fun r : ℤ ↦ relay (u' r)) = s' := funext hs'_eq
    have hfp := hu_del'.fixed_point t
    change u' t = -conv (geomImpulse (9 / 10)) (fun r ↦ relay (u' r)) (t - (P_d : ℤ)) at hfp
    rwa [hfn] at hfp
  have hz1_zero : z₁ = 0 := by
    by_contra hz1_nz
    have hz1_eq : z₁ = 1 := by omega
    subst hz1_eq
    have hu_zero : u' (p : ℤ) = 0 := by
      have h1 := congrFun hsign' ⟨p, by dsimp [P']; omega⟩
      simp only [relayVec_apply, truncation_apply, fourBlockSign_apply] at h1
      split_ifs at h1 <;> first | omega | exact relay_eq_zero_iff.mp h1
    rw [hu'_eval (p : ℤ), neg_eq_zero,
      show (p : ℤ) - (P_d : ℤ) = ((p - P_d : ℕ) : ℤ) by omega] at hu_zero
    exact conv_geomImpulse_fourBlockSign_ne_zero_nine_tenths hp hz2 (by omega) hu_zero
  subst hz1_zero
  have hz2_zero : z₂ = 0 := by
    by_contra hz2_nz
    have hz2_eq : z₂ = 1 := by omega
    subst hz2_eq
    have hu_zero : u' ((p + p : ℕ) : ℤ) = 0 := by
      have h1 := congrFun hsign' ⟨p + p, by dsimp [P']; omega⟩
      simp only [relayVec_apply, truncation_apply, fourBlockSign_apply] at h1
      split_ifs at h1 <;> first | omega | exact relay_eq_zero_iff.mp h1
    have hshift_eq : conv (geomImpulse (9 / 10)) s' (((p + p : ℕ) : ℤ) - (P_d : ℤ)) =
        -conv (geomImpulse (9 / 10))
          (periodicExt (by omega : 0 < p + 1 + p + 0) (fourBlockSign p 1 p 0))
          ((p - P_d : ℕ) : ℤ) := by
      have hs_fn : (fun r : ℤ ↦ s' (r + (p : ℤ))) =
          -periodicExt (by omega : 0 < p + 1 + p + 0) (fourBlockSign p 1 p 0) := by
        ext r
        simpa [s'] using periodicExt_fourBlockSign_shift_neg (z₁ := 0) (z₂ := 1) hp r
      have hconv_s := conv_shift_input (geomImpulse (9 / 10)) s' (p : ℤ) ((p - P_d : ℕ) : ℤ)
      rw [hs_fn, conv_neg_right] at hconv_s
      have heq_arg : ((p - P_d : ℕ) : ℤ) + (p : ℤ) = ((p + p : ℕ) : ℤ) - (P_d : ℤ) := by
        rw [Int.ofNat_sub hPd_le_p]; push_cast; ring
      rw [heq_arg] at hconv_s
      exact hconv_s.symm
    rw [hu'_eval ((p + p : ℕ) : ℤ), hshift_eq, neg_neg] at hu_zero
    exact conv_geomImpulse_fourBlockSign_ne_zero_nine_tenths hp (by omega) (by omega) hu_zero
  subst hz2_zero
  have hp_gt : P_d < p := by omega
  have hP_eq : p + 0 + p + 0 = 2 * p := by omega
  refine ⟨p, hP_eq, hp_gt, ?_⟩
  have hu_pos : 0 < u' ((p - 1 : ℕ) : ℤ) := by
    have h1 := congrFun hsign' ⟨p - 1, by dsimp [P']; omega⟩
    simp only [relayVec_apply, truncation_apply, fourBlockSign_apply] at h1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : p - 1 < p) h] at h1
    exact relay_pos_iff.mp (h1 ▸ zero_lt_one)
  rw [hu'_eval ((p - 1 : ℕ) : ℤ), neg_pos,
    show ((p - 1 : ℕ) : ℤ) - (P_d : ℤ) = ((p - 1 - P_d : ℕ) : ℤ) by omega] at hu_pos
  have hs'_tb : s' = periodicExt (by omega : 0 < p + p) (twoBlockSign p p) :=
    periodicExt_fourBlockSign_zero_zero hp
  rw [hs'_tb, conv_geomImpulse_twoBlockSign_neg_iff (by norm_num) (by norm_num) hp
    (by omega)] at hu_pos
  rwa [show p - 1 - P_d + 1 = p - P_d by omega] at hu_pos

/-- Monotone threshold criterion for `geomImpulse (9 / 10)`: if `P_d ≤ p₀` and
`2 * (9 / 10)^ (p₀ - P_d) ≤ 1 + (9 / 10)^p₀`, then no unimodal delayed self-oscillation of
period `P > 2 * P_d` with `P ≥ 2 * p₀ - 1` exists. -/
theorem no_oscillation_nine_tenths_of_ge {P_d p₀ P : ℕ} (hPd : 1 ≤ P_d)
    (hPdp0 : P_d ≤ p₀) (hP_gt : 2 * P_d < P) (hP_ge : 2 * p₀ - 1 ≤ P)
    (hthresh : 2 * (9 / 10 : ℝ) ^ (p₀ - P_d) ≤ 1 + (9 / 10 : ℝ) ^ p₀) :
    ¬ ∃ u : ℤ → ℝ,
      IsDelayedSelfOscillation P P_d (geomImpulse (9 / 10)) u ∧
        IsUnimodalOscillationPattern P u := by
  rintro ⟨u, hu_del, hu_uni⟩
  obtain ⟨p, hP_eq, _, hcond⟩ := nine_tenths_period_reduction hPd hP_gt hu_del hu_uni
  have hp_ge : p₀ ≤ p := by omega
  have ha0 : (0 : ℝ) < 9 / 10 := by norm_num
  have ha1 : (9 / 10 : ℝ) ≤ 1 := by norm_num
  have h1 : 0 ≤ 2 * (9 / 10 : ℝ) ^ (p₀ - P_d) - (9 / 10 : ℝ) ^ p₀ := by
    have hpow := pow_le_pow_of_le_one ha0.le ha1 (show p₀ - P_d ≤ p₀ by omega)
    have hnn := pow_nonneg ha0.le (p₀ - P_d)
    linarith
  have h2 : (9 / 10 : ℝ) ^ (p - p₀) ≤ 1 := pow_le_one₀ ha0.le ha1
  have hmul_le : (9 / 10 : ℝ) ^ (p - p₀) *
      (2 * (9 / 10 : ℝ) ^ (p₀ - P_d) - (9 / 10 : ℝ) ^ p₀) ≤ 1 := by
    calc
      (9 / 10 : ℝ) ^ (p - p₀) * (2 * (9 / 10 : ℝ) ^ (p₀ - P_d) - (9 / 10 : ℝ) ^ p₀)
          ≤ 1 * (2 * (9 / 10 : ℝ) ^ (p₀ - P_d) - (9 / 10 : ℝ) ^ p₀) :=
        mul_le_mul_of_nonneg_right h2 h1
      _ ≤ 1 := by linarith
  have hexp1 : (9 / 10 : ℝ) ^ (p - p₀) * (9 / 10 : ℝ) ^ (p₀ - P_d) =
      (9 / 10 : ℝ) ^ (p - P_d) := by
    rw [← pow_add, show p - p₀ + (p₀ - P_d) = p - P_d by omega]
  have hexp2 : (9 / 10 : ℝ) ^ (p - p₀) * (9 / 10 : ℝ) ^ p₀ = (9 / 10 : ℝ) ^ p := by
    rw [← pow_add, Nat.sub_add_cancel hp_ge]
  have hdiff : 2 * (9 / 10 : ℝ) ^ (p - P_d) - (9 / 10 : ℝ) ^ p ≤ 1 := by
    calc
      2 * (9 / 10 : ℝ) ^ (p - P_d) - (9 / 10 : ℝ) ^ p
          = (9 / 10 : ℝ) ^ (p - p₀) * (2 * (9 / 10 : ℝ) ^ (p₀ - P_d) - (9 / 10 : ℝ) ^ p₀) := by
        rw [mul_sub, ← mul_assoc, mul_comm ((9 / 10 : ℝ) ^ (p - p₀)) 2, mul_assoc, hexp1, hexp2]
      _ ≤ 1 := hmul_le
  linarith

end SettlingTimeAndNonexistence

/-! ### 5. Example 2: `G₀₁(z) = z / (z - 0.1)` vs. `G₀₂(z) = z / (z - 0.9)` (`main.tex:520-595`) -/

section Example2

theorem example2_g1_isConvexImpulse : IsConvexImpulse (geomImpulse (1 / 10)) :=
  example1_isConvexImpulse

theorem example2_g2_isConvexImpulse : IsConvexImpulse (geomImpulse (9 / 10)) :=
  geomImpulse_isConvexImpulse (by norm_num) (by norm_num)

theorem example2_convex_bounds {P P_d : ℕ} (hPd : 1 < P_d) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {u : ℤ → ℝ} (hu_del : IsDelayedSelfOscillation P P_d (geomImpulse a) u)
    (hu_uni : IsUnimodalOscillationPattern P u) (hPdP : P_d ≤ P) :
    2 * P_d ≤ P ∧ P ≤ 4 * P_d + 2 :=
  cor_convex_bound hPd (geomImpulse_isConvexImpulse ha0 ha1) (by simp [geomImpulse_zero])
    hu_del hu_uni hPdP

/-- For `g₀₁(t) = 0.1^t` and any `1 ≤ P_d`, period `P = 2 * P_d` exists and is the unique
unimodal delayed self-oscillation period satisfying `P ≥ P_d` (`main.tex:546-562`, Figure 4 blue
points). -/
theorem example2_g1_unique_period {P_d : ℕ} (hPd : 1 ≤ P_d) :
    (∃ u : ℤ → ℝ,
      IsDelayedSelfOscillation (2 * P_d) P_d (geomImpulse (1 / 10)) u ∧
        IsUnimodalOscillationPattern (2 * P_d) u) ∧
      ∀ {P : ℕ} {u : ℤ → ℝ}, P_d ≤ P →
        IsDelayedSelfOscillation P P_d (geomImpulse (1 / 10)) u →
        IsUnimodalOscillationPattern P u → P = 2 * P_d := by
  refine ⟨?_, fun {P u} hPdP hu_del hu_uni ↦ ?_⟩
  · obtain ⟨u, hdel, huni, _⟩ := example1_two_mul_exists hPd
    exact ⟨u, hdel, huni⟩
  · exact unique_two_mul_period_of_settlingTime_eq_one hPd example1_isMonoDecImpulse
      (by rw [geomImpulse_zero]; norm_num) settlingTime_geomImpulse_one_tenth hu_del hu_uni hPdP

/-- All blue points `(P_d, 2 * P_d)` for `1 ≤ P_d ≤ 8` in Figure 4 (`main.tex:551-561`) are
realized and satisfy `2 * P_d ≤ P ≤ 4 * P_d + 2`. -/
theorem example2_g1_fig4_pairs :
    ∀ P_d ∈ Finset.Icc 1 8,
      (∃ u : ℤ → ℝ,
        IsDelayedSelfOscillation (2 * P_d) P_d (geomImpulse (1 / 10)) u ∧
          IsUnimodalOscillationPattern (2 * P_d) u ∧
          ∀ i : Fin (2 * P_d),
            relay (truncation (2 * P_d) u i) = if i.1 < P_d then 1 else -1) ∧
      (∀ {P : ℕ} {u : ℤ → ℝ}, P_d ≤ P →
        IsDelayedSelfOscillation P P_d (geomImpulse (1 / 10)) u →
        IsUnimodalOscillationPattern P u → P = 2 * P_d) ∧
      (2 * P_d ≤ 2 * P_d ∧ 2 * P_d ≤ 4 * P_d + 2) := by
  intro P_d hPd
  have h1 : 1 ≤ P_d := (Finset.mem_Icc.mp hPd).1
  refine ⟨example1_two_mul_exists h1, (example2_g1_unique_period h1).2, ⟨le_rfl, by omega⟩⟩

private lemma nine_tenths_twoBlock_exists {P_d P : ℕ} (hPd : 1 ≤ P_d) (hP : P % 2 = 0)
    (hPd_le : P_d ≤ P / 2)
    (hlow : 2 * (9 / 10 : ℝ) ^ (P / 2 - P_d + 1) < 1 + (9 / 10 : ℝ) ^ (P / 2))
    (hup : P_d < P / 2 → 1 + (9 / 10 : ℝ) ^ (P / 2) < 2 * (9 / 10 : ℝ) ^ (P / 2 - P_d)) :
    ∃ u : ℤ → ℝ,
      IsDelayedSelfOscillation P P_d (geomImpulse (9 / 10)) u ∧
        IsUnimodalOscillationPattern P u ∧
        ∀ i : Fin P, relay (truncation P u i) = if i.1 < P / 2 then 1 else -1 := by
  let h := P / 2
  have hP_eq : 2 * h = P := by omega
  obtain ⟨hdel, huni, hrel⟩ :=
    exists_isDelayedSelfOscillation_twoBlockSign_of_le (a := 9 / 10) (by norm_num) (by norm_num)
      (h := h) (P_d := P_d) hPd hPd_le hlow hup
  refine ⟨_, hP_eq ▸ hdel, hP_eq ▸ huni, fun i ↦ ?_⟩
  have hi := congrFun hrel (Fin.cast hP_eq.symm i)
  simp only [Function.comp_apply, relayVec_apply, truncation_apply, twoBlockSign_apply,
    Fin.val_cast] at hi
  rw [truncation_apply]
  exact hi

/-- The first three red points `(1, 2)`, `(2, 6)`, `(3, 10)` of Figure 4 (`main.tex:572-574`) are
realized for `g₀₂(t) = 0.9^t` with `P = 4 * P_d - 2`. -/
theorem example2_g2_four_mul_sub_two_le_three :
    ∀ P_d ∈ ({1, 2, 3} : Finset ℕ),
      ∃ u : ℤ → ℝ,
        IsDelayedSelfOscillation (4 * P_d - 2) P_d (geomImpulse (9 / 10)) u ∧
          IsUnimodalOscillationPattern (4 * P_d - 2) u ∧
          ∀ i : Fin (4 * P_d - 2),
            relay (truncation (4 * P_d - 2) u i) =
              if i.1 < (4 * P_d - 2) / 2 then 1 else -1 := by
  intro P_d hPd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hPd
  rcases hPd with rfl | rfl | rfl
  · exact nine_tenths_twoBlock_exists (P_d := 1) (P := 2) (by omega) (by omega) (by omega)
      (by norm_num) (fun h ↦ by omega)
  · exact nine_tenths_twoBlock_exists (P_d := 2) (P := 6) (by omega) (by omega) (by omega)
      (by norm_num) (fun _ ↦ by norm_num)
  · exact nine_tenths_twoBlock_exists (P_d := 3) (P := 10) (by omega) (by omega) (by omega)
      (by norm_num) (fun _ ↦ by norm_num)

/-- Disproof of the plotted red pairs `(4, 14)`, `(5, 18)`, `(6, 22)`, `(7, 26)`, `(8, 30)` in
Figure 4 (`main.tex:575-579`): for `g₀₂(t) = 0.9^t` and `P_d ∈ {4, 5, 6, 7, 8}`, no unimodal
delayed self-oscillation of period `4 * P_d - 2` exists. -/
theorem example2_g2_fig4_disproof :
    ∀ P_d ∈ ({4, 5, 6, 7, 8} : Finset ℕ),
      ¬ ∃ u : ℤ → ℝ,
        IsDelayedSelfOscillation (4 * P_d - 2) P_d (geomImpulse (9 / 10)) u ∧
          IsUnimodalOscillationPattern (4 * P_d - 2) u := by
  intro P_d hPd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hPd
  rcases hPd with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact no_oscillation_nine_tenths_of_ge (P_d := 4) (p₀ := 7) (P := 14)
        (by omega) (by omega) (by omega) (by omega) (by norm_num)
    | exact no_oscillation_nine_tenths_of_ge (P_d := 5) (p₀ := 9) (P := 18)
        (by omega) (by omega) (by omega) (by omega) (by norm_num)
    | exact no_oscillation_nine_tenths_of_ge (P_d := 6) (p₀ := 10) (P := 22)
        (by omega) (by omega) (by omega) (by omega) (by norm_num)
    | exact no_oscillation_nine_tenths_of_ge (P_d := 7) (p₀ := 11) (P := 26)
        (by omega) (by omega) (by omega) (by omega) (by norm_num)
    | exact no_oscillation_nine_tenths_of_ge (P_d := 8) (p₀ := 13) (P := 30)
        (by omega) (by omega) (by omega) (by omega) (by norm_num)

/-- Exact largest periods of `g₀₂(t) = 0.9^t` for `1 ≤ P_d ≤ 8` (`main.tex:520-595`): for each
`(P_d, P_max)` in `[(1, 2), (2, 6), (3, 10), (4, 12), (5, 16), (6, 18), (7, 20), (8, 24)]`, period
`P_max` is realized with square-wave sign pattern `[1_{P_max/2}, -1_{P_max/2}]`, no unimodal
delayed self-oscillation of period `P > P_max` exists, and `2 * P_d ≤ P_max ≤ 4 * P_d + 2`. -/
theorem example2_g2_fig4_actual_largest_periods :
    ∀ pair ∈ ([ (1, 2), (2, 6), (3, 10), (4, 12), (5, 16), (6, 18), (7, 20), (8, 24) ] :
        List (ℕ × ℕ)),
      (∃ u : ℤ → ℝ,
        IsDelayedSelfOscillation pair.2 pair.1 (geomImpulse (9 / 10)) u ∧
          IsUnimodalOscillationPattern pair.2 u ∧
          ∀ i : Fin pair.2,
            relay (truncation pair.2 u i) = if i.1 < pair.2 / 2 then 1 else -1) ∧
      (∀ P : ℕ, pair.2 < P →
        ¬ ∃ u : ℤ → ℝ,
          IsDelayedSelfOscillation P pair.1 (geomImpulse (9 / 10)) u ∧
            IsUnimodalOscillationPattern P u) ∧
      (2 * pair.1 ≤ pair.2 ∧ pair.2 ≤ 4 * pair.1 + 2) := by
  have hmax : ∀ {P_d Pmax : ℕ}, 1 ≤ P_d → Pmax % 2 = 0 → P_d ≤ Pmax / 2 →
      2 * (9 / 10 : ℝ) ^ (Pmax / 2 - P_d + 1) < 1 + (9 / 10 : ℝ) ^ (Pmax / 2) →
      (P_d < Pmax / 2 → 1 + (9 / 10 : ℝ) ^ (Pmax / 2) < 2 * (9 / 10 : ℝ) ^ (Pmax / 2 - P_d)) →
      2 * (9 / 10 : ℝ) ^ (Pmax / 2 + 1 - P_d) ≤ 1 + (9 / 10 : ℝ) ^ (Pmax / 2 + 1) →
      2 * P_d ≤ Pmax → Pmax ≤ 4 * P_d + 2 →
      (∃ u : ℤ → ℝ, IsDelayedSelfOscillation Pmax P_d (geomImpulse (9 / 10)) u ∧
          IsUnimodalOscillationPattern Pmax u ∧
          ∀ i : Fin Pmax, relay (truncation Pmax u i) = if i.1 < Pmax / 2 then 1 else -1) ∧
        (∀ P : ℕ, Pmax < P → ¬ ∃ u : ℤ → ℝ,
          IsDelayedSelfOscillation P P_d (geomImpulse (9 / 10)) u ∧
            IsUnimodalOscillationPattern P u) ∧
        (2 * P_d ≤ Pmax ∧ Pmax ≤ 4 * P_d + 2) :=
    fun h1 h2 h3 h4 h5 h6 h7 h8 ↦
      ⟨nine_tenths_twoBlock_exists h1 h2 h3 h4 h5,
        fun _ hP ↦ no_oscillation_nine_tenths_of_ge h1 (by omega) (by omega) (by omega) h6,
        h7, h8⟩
  intro pair hpair
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
  rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hmax (by omega) (by omega) (by omega) (by norm_num)
      (fun _ ↦ by first | omega | norm_num) (by norm_num) (by omega) (by omega)

/-- Complete list of all realized periods `P ≥ P_d` for `g₀₂(t) = 0.9^t` and `1 ≤ P_d ≤ 8`. -/
theorem example2_g2_fig4_all_realized_periods :
    ∀ pair ∈ ([ (1, 2), (2, 4), (2, 6), (3, 8), (3, 10), (4, 12),
        (5, 14), (5, 16), (6, 18), (7, 20), (8, 22), (8, 24) ] : List (ℕ × ℕ)),
      ∃ u : ℤ → ℝ,
        IsDelayedSelfOscillation pair.2 pair.1 (geomImpulse (9 / 10)) u ∧
          IsUnimodalOscillationPattern pair.2 u ∧
          ∀ i : Fin pair.2,
            relay (truncation pair.2 u i) = if i.1 < pair.2 / 2 then 1 else -1 := by
  intro pair hpair
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
  rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact nine_tenths_twoBlock_exists (by omega) (by omega) (by omega)
      (by norm_num) (fun h ↦ by first | omega | norm_num)

end Example2

end Papers.arxiv_2504_05941
