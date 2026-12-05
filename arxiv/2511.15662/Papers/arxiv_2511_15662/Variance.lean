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
public import PaperLib.Dynamics.Circle.ExpandingRigidity
public import PaperLib.Dynamics.Circle.ExpandingTransferOperator
public import PaperLib.Dynamics.Circle.SmoothExpandingMap

import Mathlib.Analysis.Calculus.MeanValue
import PaperLib.Dynamics.Circle.CircleC1Complex

/-!
# Periodic Variance Asymptotics (`Lem:Variance`)

Section 4 of `Normal_distribution_final.tex` (`arXiv:2511.15662`): bridge from the centered
log-derivative observable $\hat{h}$ to the Green--Kubo asymptotic variance $\sigma^2 > 0$,
combinatorial Birkhoff-sum expansion (`Eq:Var1`), transfer-operator branch comparisons
(`Eq:Var2`), spectral remainder reduction (`Eq:Var3`), exponential correlation-sum convergence
(`Eq:Var4` and `Eq:Var5`), and the main centered variance estimate (`Lem:Variance`,
`eq:upper_bound_of_the_variance`).

## Main declarations

- `Papers.arxiv_2511_15662.lyapunovObservable_eq_circleLogDeriv`,
  `Papers.arxiv_2511_15662.hHat_eq_circleLogDeriv_sub_proj`,
  `Papers.arxiv_2511_15662.sigmaSq`, `Papers.arxiv_2511_15662.sigma`: bridge from
  `lyapunovObservable` and `hHat` to `Dynamics.circleLogDeriv` and
  `Dynamics.circleAsymptoticVariance`, together with positivity `sigmaSq_pos` and `sigma_pos` for
  $C^r$ ($r \ge 2$) maps not $C^r$-conjugate to `circleMulMap`.
- `Papers.arxiv_2511_15662.sum_partitionFixPt_sq_birkhoff_hHat`,
  `Papers.arxiv_2511_15662.periodicVariance_eq_var1`: combinatorial square-of-Birkhoff-sum
  identity and $\mathcal{O}(K^{-2n})$ variance expansion (`Eq:Var1`).
- `Papers.arxiv_2511_15662.abs_expandingTransferOp_iterate_hHat_mul_comp_sub_partition_sum_le`,
  `Papers.arxiv_2511_15662.abs_expandingTransferOp_iterate_hHat_sq_sub_partition_sum_le`,
  `Papers.arxiv_2511_15662.eq_var2`,
  `Papers.arxiv_2511_15662.expandingTransferOp_iterate_hHat_mul_comp_eq`,
  `Papers.arxiv_2511_15662.eq_var3`: transfer-operator branch bounds and spectral reduction
  (`Eq:Var2`, `Eq:Var3`).
- `Papers.arxiv_2511_15662.eq_var4`, `Papers.arxiv_2511_15662.eq_var5`,
  `Papers.arxiv_2511_15662.scaledVariance_eq_nat_mul_periodicVariance`,
  `Papers.arxiv_2511_15662.abs_periodicVariance_sub_sq_div_le`,
  `Papers.arxiv_2511_15662.lem_variance`: asymptotic variance convergence and the headline
  estimate $\mathrm{Var}(\hat{\chi}_n) = \sigma^2 / n + \mathcal{O}(n^{-2})$ (`Lem:Variance`).

## Source correspondence

- `Normal_distribution_final.tex` (`arXiv:2511.15662`):
  - Section 4: `sum_partitionFixPt_sq_birkhoff_hHat`,
    `periodicVariance_eq_var1`.
  - Section 4:
    `abs_expandingTransferOp_iterate_hHat_mul_comp_sub_partition_sum_le`,
    `abs_expandingTransferOp_iterate_hHat_sq_sub_partition_sum_le`, `eq_var2`.
  - Section 4: `expandingTransferOp_iterate_hHat_mul_comp_eq`,
    `expandingTransferOp_iterate_hHat_mul_comp_eq_mme_add_rem`, `eq_var3`.
  - Section 4: `eq_var4`, `eq_var5`, `sigmaSq_pos`,
    `sigma_pos`.
  - `\label{Lem:Variance}` and `\label{eq:upper_bound_of_the_variance}`:
    `abs_periodicVariance_sub_sq_div_le`, `scaledVariance_eq_nat_mul_periodicVariance`,
    `lem_variance`, `lem_variance_exists`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15662

open Dynamics Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology

section Helpers

private lemma circle_funext_coe {E : Type*} {g h : UnitAddCircle → E}
    (hcoe : ∀ x : ℝ, g (x : UnitAddCircle) = h (x : UnitAddCircle)) : g = h :=
  funext fun p ↦ by induction p using QuotientAddGroup.induction_on with | H x => exact hcoe x

private lemma toCircle_add (φ ψ : CircleC1VectorField) :
    (φ + ψ).toCircle = fun p ↦ φ.toCircle p + ψ.toCircle p :=
  circle_funext_coe fun _ ↦ by simp

private lemma toCircle_const (c : ℝ) : (CircleC1VectorField.const c).toCircle = fun _ ↦ c :=
  circle_funext_coe fun _ ↦ by simp

private lemma toCircle_mul (φ ψ : CircleC1VectorField) :
    (φ.mul ψ).toCircle = fun p ↦ φ.toCircle p * ψ.toCircle p :=
  circle_funext_coe fun _ ↦ by simp

private lemma toCircle_circleFieldComp (ψ : CircleC1VectorField)
    {f : UnitAddCircle → UnitAddCircle} (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f) :
    (circleFieldComp ψ hf).toCircle = fun p ↦ ψ.toCircle (f p) :=
  circle_funext_coe fun _ ↦ by simp

private lemma integrable_circle_of_continuous (f : UnitAddCircle → UnitAddCircle)
    {g : UnitAddCircle → ℝ} (hg : Continuous g) : Integrable g (expandingCircleMME f) :=
  have : IsProbabilityMeasure (expandingCircleMME f) := isProbabilityMeasure_expandingCircleMME f
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private lemma abs_integral_circle_le (f : UnitAddCircle → UnitAddCircle)
    {g : UnitAddCircle → ℝ} (hg : Continuous g) {C : ℝ}
    (hbound : ∀ p : UnitAddCircle, |g p| ≤ C) :
    |∫ p : UnitAddCircle, g p ∂(expandingCircleMME f)| ≤ C := by
  have hprob : IsProbabilityMeasure (expandingCircleMME f) :=
    isProbabilityMeasure_expandingCircleMME f
  have hconst : ∫ _ : UnitAddCircle, C ∂(expandingCircleMME f) = C := by
    rw [integral_const, probReal_univ, one_smul]
  exact (abs_integral_le_integral_abs (f := g)).trans
    ((integral_mono (integrable_circle_of_continuous f hg).abs
      (integrable_circle_of_continuous f (continuous_const : Continuous fun _ ↦ C))
      hbound).trans_eq hconst)

private lemma nat_sq_le_two_mul_two_pow : ∀ n : ℕ, n ^ 2 ≤ 2 * 2 ^ n
  | 0 | 1 | 2 | 3 => by decide
  | n + 4 => by
    have ih := nat_sq_le_two_mul_two_pow (n + 3)
    calc (n + 4) ^ 2
        ≤ 2 * (n + 3) ^ 2 := by nlinarith [show 3 ≤ n + 3 by omega]
      _ ≤ 2 * (2 * 2 ^ (n + 3)) := by linarith
      _ = 2 * 2 ^ (n + 4) := by rw [pow_succ 2 (n + 3)]; ring

private lemma two_le_expandingDeg_pow {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ≤ (expandingDeg f : ℝ) ^ n := by
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
    _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    _ ≤ (expandingDeg f : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) hK2 n

private lemma inv_deg_pow_le_inv {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) :
    (expandingDeg f : ℝ)⁻¹ ^ n ≤ (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hn_le_pow : (n : ℝ) ≤ (expandingDeg f : ℝ) ^ n := by
    have hnat : n ≤ expandingDeg f ^ n :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hf.two_le_expandingDeg n)
    exact_mod_cast hnat
  rw [inv_pow]
  exact inv_anti₀ hn_pos hn_le_pow

private lemma inv_deg_pow_le_two_div_sq {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) :
    (expandingDeg f : ℝ)⁻¹ ^ n ≤ 2 / (n : ℝ) ^ 2 := by
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hpow_pos : (0 : ℝ) < (expandingDeg f : ℝ) ^ n := by positivity
  have hnat : n ^ 2 ≤ 2 * expandingDeg f ^ n :=
    (nat_sq_le_two_mul_two_pow n).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hf.two_le_expandingDeg n))
  have hreal : (n : ℝ) ^ 2 ≤ 2 * (expandingDeg f : ℝ) ^ n := by exact_mod_cast hnat
  rw [inv_pow, inv_le_iff_one_le_mul₀ hpow_pos, div_mul_eq_mul_div, le_div_iff₀ hn2_pos]
  linarith

private lemma sum_range_add_one_mul_half_pow (m : ℕ) :
    ∑ k ∈ Finset.range m, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ (k + 1) =
      2 - ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    push_cast
    ring

private lemma sum_Ico_mul_inv_deg_pow_le_two {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 n, (k : ℝ) * (expandingDeg f : ℝ)⁻¹ ^ k ≤ 2 := by
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hinv_le : (expandingDeg f : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hK2
  have hle_half :
      ∑ k ∈ Finset.Ico 1 n, (k : ℝ) * (expandingDeg f : ℝ)⁻¹ ^ k ≤
        ∑ k ∈ Finset.Ico 1 n, (k : ℝ) * (1 / 2 : ℝ) ^ k :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hinv_le k) (Nat.cast_nonneg k)
  rcases n with _ | m
  · simp
  · have hshift :
        ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) * (1 / 2 : ℝ) ^ k =
          ∑ k ∈ Finset.range m, ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [← Finset.sum_Ico_add' (fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ k) 0 m 1,
        Nat.Ico_zero_eq_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      rfl
    refine hle_half.trans ?_
    rw [hshift, sum_range_add_one_mul_half_pow m]
    have hrem : 0 ≤ ((m : ℝ) + 2) * (1 / 2 : ℝ) ^ m := by positivity
    linarith

private lemma sum_Ico_one_sub_div_mul_deg_pow_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / (n : ℝ)) * (expandingDeg f : ℝ) ^ m ≤
      2 * (expandingDeg f : ℝ) ^ n / (n : ℝ) := by
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hK0 : (expandingDeg f : ℝ) ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ m ∈ Finset.Ico 1 n,
      (1 - (m : ℝ) / (n : ℝ)) * (expandingDeg f : ℝ) ^ m =
        ((expandingDeg f : ℝ) ^ n / (n : ℝ)) *
          (((n - m : ℕ) : ℝ) * (expandingDeg f : ℝ)⁻¹ ^ (n - m)) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hmn : m ≤ n := hm.2.le
    rw [Nat.cast_sub hmn]
    have hpow : (expandingDeg f : ℝ) ^ n * (expandingDeg f : ℝ)⁻¹ ^ (n - m) =
        (expandingDeg f : ℝ) ^ m := by
      have hadd : m + (n - m) = n := Nat.add_sub_cancel' hmn
      conv_lhs => arg 1; rw [← hadd, pow_add]
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hK0, one_pow, mul_one]
    calc (1 - (m : ℝ) / (n : ℝ)) * (expandingDeg f : ℝ) ^ m
        = (((n : ℝ) - (m : ℝ)) / (n : ℝ)) * (expandingDeg f : ℝ) ^ m := by
            field_simp [hn0]
      _ = (((n : ℝ) - (m : ℝ)) / (n : ℝ)) *
            ((expandingDeg f : ℝ) ^ n * (expandingDeg f : ℝ)⁻¹ ^ (n - m)) := by
            rw [hpow]
      _ = ((expandingDeg f : ℝ) ^ n / (n : ℝ)) *
            (((n : ℝ) - (m : ℝ)) * (expandingDeg f : ℝ)⁻¹ ^ (n - m)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbij :
      ∑ m ∈ Finset.Ico 1 n, (((n - m : ℕ) : ℝ) * (expandingDeg f : ℝ)⁻¹ ^ (n - m)) =
        ∑ k ∈ Finset.Ico 1 n, (k : ℝ) * (expandingDeg f : ℝ)⁻¹ ^ k := by
    refine Finset.sum_bij' (fun m _ ↦ n - m) (fun k _ ↦ n - k)
      (fun m hm ↦ ?_) (fun k hk ↦ ?_) (fun m hm ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_Ico] at hm ⊢; omega
    · rw [Finset.mem_Ico] at hk ⊢; omega
    · rw [Finset.mem_Ico] at hm; omega
    · rw [Finset.mem_Ico] at hk; omega
  rw [hbij]
  have hfac_nonneg : 0 ≤ (expandingDeg f : ℝ) ^ n / (n : ℝ) := by positivity
  calc ((expandingDeg f : ℝ) ^ n / (n : ℝ)) *
          ∑ k ∈ Finset.Ico 1 n, (k : ℝ) * (expandingDeg f : ℝ)⁻¹ ^ k
      ≤ ((expandingDeg f : ℝ) ^ n / (n : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left (sum_Ico_mul_inv_deg_pow_le_two hf n) hfac_nonneg
    _ = 2 * (expandingDeg f : ℝ) ^ n / (n : ℝ) := by ring

end Helpers

section BridgeAndAsymptoticVariance

/-- Identification of the paper's log-derivative observable `lyapunovObservable f` with
`Dynamics.circleLogDeriv f`. -/
theorem lyapunovObservable_eq_circleLogDeriv (f : UnitAddCircle → UnitAddCircle) :
    lyapunovObservable f = circleLogDeriv f := by
  by_cases hf : IsExpandingCircleMap 2 f
  · refine DFunLike.ext _ _ fun x ↦ ?_
    rw [lyapunovObservable_apply hf x, circleLogDeriv_apply hf x]
  · rw [lyapunovObservable_of_not_isExpandingCircleMap hf,
      circleLogDeriv_of_not_isExpandingCircleMap hf]

/-- Spectral-projection identity $\hat{h} = \log f' - \Pi_f(\log f')$ for any $C^2$ expanding
circle map $f$. -/
theorem hHat_eq_circleLogDeriv_sub_proj {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) :
    hHat f = circleLogDeriv f - expandingSpectralProj f (circleLogDeriv f) := by
  rw [expandingSpectralProj_apply hf, ← lyapunovObservable_eq_circleLogDeriv f]
  refine DFunLike.ext _ _ fun x ↦ ?_
  rw [hHat_apply, CircleC1VectorField.sub_apply, CircleC1VectorField.const_apply, chiBar_def]

/-- Asymptotic variance $\sigma^2 = \sigma_f^2(h)$ of the log-derivative observable
`lyapunovObservable f` with respect to `expandingCircleMME f`. -/
noncomputable def sigmaSq (f : UnitAddCircle → UnitAddCircle) : ℝ :=
  circleAsymptoticVariance f (lyapunovObservable f)

/-- Definitional equality for `sigmaSq`. -/
lemma sigmaSq_def (f : UnitAddCircle → UnitAddCircle) :
    sigmaSq f = circleAsymptoticVariance f (lyapunovObservable f) := by
  rw [sigmaSq]

/-- Compatibility identity `sigmaSq f = circleAsymptoticVariance f (circleLogDeriv f)`. -/
theorem sigmaSq_eq_circleAsymptoticVariance (f : UnitAddCircle → UnitAddCircle) :
    sigmaSq f = circleAsymptoticVariance f (circleLogDeriv f) := by
  rw [sigmaSq_def, lyapunovObservable_eq_circleLogDeriv f]

/-- Nonnegativity $0 \le \sigma^2$ for every circle map $f$. -/
theorem sigmaSq_nonneg (f : UnitAddCircle → UnitAddCircle) : 0 ≤ sigmaSq f := by
  rw [sigmaSq_def]
  exact circleAsymptoticVariance_nonneg f (lyapunovObservable f)

/-- Strict positivity $0 < \sigma^2$ for any $C^r$ ($r \ge 2$) expanding circle map $f$ not
$C^r$-conjugate to the linear multiplication map `circleMulMap (expandingDeg f)`. -/
theorem sigmaSq_pos {r : ℕ∞ω} (hr : (2 : ℕ∞ω) ≤ r) {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f)
    (hnc : ¬ IsSmoothlyConjugateCircleMap r f (circleMulMap (expandingDeg f))) :
    0 < sigmaSq f := by
  rw [sigmaSq_eq_circleAsymptoticVariance]
  exact circleAsymptoticVariance_circleLogDeriv_pos hr hf hnc

/-- Asymptotic standard deviation $\sigma = \sqrt{\sigma^2}$ of the log-derivative observable. -/
noncomputable def sigma (f : UnitAddCircle → UnitAddCircle) : ℝ :=
  Real.sqrt (sigmaSq f)

/-- Definitional equality for `sigma`. -/
lemma sigma_def (f : UnitAddCircle → UnitAddCircle) : sigma f = Real.sqrt (sigmaSq f) := by
  rw [sigma]

/-- Nonnegativity $0 \le \sigma(f)$ for every circle map $f$. -/
theorem sigma_nonneg (f : UnitAddCircle → UnitAddCircle) : 0 ≤ sigma f := by
  rw [sigma_def]
  exact Real.sqrt_nonneg _

/-- Squaring identity `sigma f ^ 2 = sigmaSq f`. -/
theorem sigma_sq (f : UnitAddCircle → UnitAddCircle) : sigma f ^ 2 = sigmaSq f := by
  rw [sigma_def]
  exact Real.sq_sqrt (sigmaSq_nonneg f)

/-- Strict positivity $0 < \sigma(f)$ for any $C^r$ ($r \ge 2$) expanding circle map $f$ not
$C^r$-conjugate to `circleMulMap (expandingDeg f)`. -/
theorem sigma_pos {r : ℕ∞ω} (hr : (2 : ℕ∞ω) ≤ r) {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap r f)
    (hnc : ¬ IsSmoothlyConjugateCircleMap r f (circleMulMap (expandingDeg f))) :
    0 < sigma f := by
  rw [sigma_def]
  exact Real.sqrt_pos.mpr (sigmaSq_pos hr hf hnc)

end BridgeAndAsymptoticVariance

section Var1CombinatorialAndExpectation

private lemma sq_sum_range_eq (n : ℕ) (x : ℕ → ℝ) :
    (∑ k ∈ Finset.range n, x k) ^ 2 =
      ∑ k ∈ Finset.range n, x k ^ 2 +
        2 * ∑ m ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - m), x k * x (k + m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Finset.sum_range_succ, add_sq, ih, Finset.sum_range_succ]
      rw [Finset.sum_Ico_succ_top hn]
      have hsub_nn : n + 1 - n = 1 := by omega
      rw [hsub_nn, Finset.sum_range_one, zero_add]
      have hterm : ∀ m ∈ Finset.Ico 1 n,
          ∑ k ∈ Finset.range (n + 1 - m), x k * x (k + m) =
            ∑ k ∈ Finset.range (n - m), x k * x (k + m) + x (n - m) * x n := fun m hm ↦ by
        rw [Finset.mem_Ico] at hm
        rw [show n + 1 - m = (n - m) + 1 by omega, Finset.sum_range_succ,
          show n - m + m = n by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hreflect : ∑ m ∈ Finset.Ico 1 n, x (n - m) * x n =
          ∑ k ∈ Finset.Ico 1 n, x k * x n := by
        refine Finset.sum_bij' (fun m _ ↦ n - m) (fun k _ ↦ n - k)
          (fun m hm ↦ ?_) (fun k hk ↦ ?_) (fun m hm ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
        · rw [Finset.mem_Ico] at hm ⊢; omega
        · rw [Finset.mem_Ico] at hk ⊢; omega
        · rw [Finset.mem_Ico] at hm; omega
        · rw [Finset.mem_Ico] at hk; omega
      have hbot : x 0 * x n + ∑ k ∈ Finset.Ico 1 n, x k * x n =
          (∑ k ∈ Finset.range n, x k) * x n := by
        rw [← Finset.sum_mul, ← add_mul, Finset.range_eq_Ico,
          ← Finset.sum_eq_sum_Ico_succ_bot hn]
      rw [hreflect]
      linarith [hbot]

/-- Combinatorial square-of-Birkhoff-sum identity over `partitionFixPt` for $n \ge 1$. -/
theorem sum_partitionFixPt_sq_birkhoff_hHat {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j : Fin (expandingDeg f ^ n - 1),
        (∑ k ∈ Finset.range n, (hHat f).toCircle (f^[k] (partitionFixPt f n j.1))) ^ 2 =
      ∑ j : Fin (expandingDeg f ^ n - 1),
        ((n : ℝ) * (hHat f).toCircle (partitionFixPt f n j.1) ^ 2 +
          2 * ∑ m ∈ Finset.Ico 1 n, ((n : ℝ) - m) *
            ((hHat f).toCircle (partitionFixPt f n j.1) *
              (hHat f).toCircle (f^[m] (partitionFixPt f n j.1)))) := by
  have hsq : ∀ j : Fin (expandingDeg f ^ n - 1),
      (∑ k ∈ Finset.range n, (hHat f).toCircle (f^[k] (partitionFixPt f n j.1))) ^ 2 =
        ∑ k ∈ Finset.range n, (hHat f).toCircle (f^[k] (partitionFixPt f n j.1)) ^ 2 +
          2 * ∑ m ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - m),
            (hHat f).toCircle (f^[k] (partitionFixPt f n j.1)) *
              (hHat f).toCircle (f^[k + m] (partitionFixPt f n j.1)) := fun j ↦
    sq_sum_range_eq n (fun k ↦ (hHat f).toCircle (f^[k] (partitionFixPt f n j.1)))
  rw [Finset.sum_congr rfl fun j _ ↦ hsq j, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdiag :
      ∑ j : Fin (expandingDeg f ^ n - 1),
          ∑ k ∈ Finset.range n, (hHat f).toCircle (f^[k] (partitionFixPt f n j.1)) ^ 2 =
        ∑ j : Fin (expandingDeg f ^ n - 1),
          (n : ℝ) * (hHat f).toCircle (partitionFixPt f n j.1) ^ 2 := by
    rw [Finset.sum_comm]
    have hterm : ∀ k ∈ Finset.range n,
        ∑ j : Fin (expandingDeg f ^ n - 1),
            (hHat f).toCircle (f^[k] (partitionFixPt f n j.1)) ^ 2 =
          ∑ j : Fin (expandingDeg f ^ n - 1),
            (hHat f).toCircle (partitionFixPt f n j.1) ^ 2 := fun k _ ↦
      sum_partitionFixPt_comp_iterate hf hn k (fun p ↦ (hHat f).toCircle p ^ 2)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.mul_sum]
  have hoff :
      ∑ j : Fin (expandingDeg f ^ n - 1),
          ∑ m ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - m),
            (hHat f).toCircle (f^[k] (partitionFixPt f n j.1)) *
              (hHat f).toCircle (f^[k + m] (partitionFixPt f n j.1)) =
        ∑ j : Fin (expandingDeg f ^ n - 1),
          ∑ m ∈ Finset.Ico 1 n, ((n : ℝ) - m) *
            ((hHat f).toCircle (partitionFixPt f n j.1) *
              (hHat f).toCircle (f^[m] (partitionFixPt f n j.1))) := by
    rw [Finset.sum_comm]
    calc ∑ m ∈ Finset.Ico 1 n, ∑ j : Fin (expandingDeg f ^ n - 1),
            ∑ k ∈ Finset.range (n - m),
              (hHat f).toCircle (f^[k] (partitionFixPt f n j.1)) *
                (hHat f).toCircle (f^[k + m] (partitionFixPt f n j.1))
        = ∑ m ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - m),
            ∑ j : Fin (expandingDeg f ^ n - 1),
              (hHat f).toCircle (f^[k] (partitionFixPt f n j.1)) *
                (hHat f).toCircle (f^[m] (f^[k] (partitionFixPt f n j.1))) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [add_comm k m, Function.iterate_add_apply]
      _ = ∑ m ∈ Finset.Ico 1 n, ((n : ℝ) - m) *
            ∑ j : Fin (expandingDeg f ^ n - 1),
              (hHat f).toCircle (partitionFixPt f n j.1) *
                (hHat f).toCircle (f^[m] (partitionFixPt f n j.1)) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_Ico] at hm
          have hinner : ∀ k ∈ Finset.range (n - m),
              ∑ j : Fin (expandingDeg f ^ n - 1),
                  (hHat f).toCircle (f^[k] (partitionFixPt f n j.1)) *
                    (hHat f).toCircle (f^[m] (f^[k] (partitionFixPt f n j.1))) =
                ∑ j : Fin (expandingDeg f ^ n - 1),
                  (hHat f).toCircle (partitionFixPt f n j.1) *
                    (hHat f).toCircle (f^[m] (partitionFixPt f n j.1)) := fun k _ ↦
            sum_partitionFixPt_comp_iterate hf hn k
              (fun p ↦ (hHat f).toCircle p * (hHat f).toCircle (f^[m] p))
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Nat.cast_sub hm.2.le]
      _ = ∑ m ∈ Finset.Ico 1 n, ∑ j : Fin (expandingDeg f ^ n - 1),
            ((n : ℝ) - m) * ((hHat f).toCircle (partitionFixPt f n j.1) *
              (hHat f).toCircle (f^[m] (partitionFixPt f n j.1))) := by
          refine Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
      _ = ∑ j : Fin (expandingDeg f ^ n - 1), ∑ m ∈ Finset.Ico 1 n,
            ((n : ℝ) - m) * ((hHat f).toCircle (partitionFixPt f n j.1) *
              (hHat f).toCircle (f^[m] (partitionFixPt f n j.1))) := Finset.sum_comm
  rw [hdiag, hoff, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- Variance expansion (`Eq:Var1`): `periodicVariance f n` equals the normalized partition
autocorrelation sum up to an error $\mathcal{O}(K^{-2n})$. -/
theorem periodicVariance_eq_var1 {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      |periodicVariance f n - ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
        ∑ j : Fin (expandingDeg f ^ n - 1),
          ((hHat f).toCircle (partitionFixPt f n j.1) ^ 2 +
            2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) *
              ((hHat f).toCircle (partitionFixPt f n j.1) *
                (hHat f).toCircle (f^[m] (partitionFixPt f n j.1))))| ≤
        C * (expandingDeg f : ℝ)⁻¹ ^ (2 * n) := by
  obtain ⟨C₀, hC₀_pos, hE⟩ := abs_periodicExpectation_centered_le hf
  refine ⟨C₀ ^ 2, sq_pos_of_pos hC₀_pos, fun {n} hn ↦ ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ j : Fin (expandingDeg f ^ n - 1),
      (birkhoffLogDerivAvg f n (partitionFixPt f n j.1) - chiBar f) ^ 2 =
        (n : ℝ)⁻¹ ^ 2 *
          (∑ k ∈ Finset.range n, (hHat f).toCircle (f^[k] (partitionFixPt f n j.1))) ^ 2 :=
    fun j ↦ by
    have hdiff : birkhoffLogDerivAvg f n (partitionFixPt f n j.1) - chiBar f =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (hHat f).toCircle (f^[k] (partitionFixPt f n j.1)) := by
      rw [← periodicLyapunov_eq_birkhoffLogDerivAvg hf n (partitionFixPt f n j.1),
        ← centeredPeriodicLyapunov_apply, centeredPeriodicLyapunov_eq_birkhoff_hHat hf hn]
    rw [hdiff, mul_pow]
  have hE2 :
      periodicExpectation f n (fun x ↦ (x - chiBar f) ^ 2) =
        ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
          ∑ j : Fin (expandingDeg f ^ n - 1),
            ((hHat f).toCircle (partitionFixPt f n j.1) ^ 2 +
              2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) *
                ((hHat f).toCircle (partitionFixPt f n j.1) *
                  (hHat f).toCircle (f^[m] (partitionFixPt f n j.1)))) := by
    rw [periodicExpectation_eq_partition_sum hf hn (fun x ↦ (x - chiBar f) ^ 2),
      Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum,
      sum_partitionFixPt_sq_birkhoff_hHat hf hn, Finset.mul_sum]
    conv_rhs => rw [mul_assoc ((expandingDeg f : ℝ) ^ n - 1)⁻¹ (n : ℝ)⁻¹, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_add, mul_add (n : ℝ)⁻¹]
    congr 1
    · rw [← mul_assoc, sq (n : ℝ)⁻¹, mul_assoc (n : ℝ)⁻¹ (n : ℝ)⁻¹ (n : ℝ),
        inv_mul_cancel₀ hn0, mul_one]
    · rw [mul_left_comm ((n : ℝ)⁻¹ ^ 2) 2 _, mul_left_comm (n : ℝ)⁻¹ 2 _]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hcoeff : (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) - m) = (n : ℝ)⁻¹ * (1 - (m : ℝ) / n) := by
        field_simp [hn0]
      rw [← mul_assoc, hcoeff, mul_assoc]
  rw [periodicVariance_eq_sub_sq, hE2, sub_sub_cancel_left, abs_neg, abs_pow]
  have hpow_le := pow_le_pow_left₀ (abs_nonneg _) (hE hn) 2
  refine hpow_le.trans_eq ?_
  rw [mul_pow, ← pow_mul, mul_comm n 2]

end Var1CombinatorialAndExpectation

section TransferOperatorVar2Var3

/-- Uniform branch-comparison bound between $\mathcal{L}^n(\hat{h} \cdot (\hat{h} \circ f^m))(z)$
and $\sum_{\mathfrak{p} \in \mathbb{P}_n} \hat{h}(x_{\mathfrak{p}})
\hat{h}(f^m(x_{\mathfrak{p}}))$ for any $n \ge 1$, $m \in \mathbb{N}$, and $z \in \mathbb{T}$. -/
theorem abs_expandingTransferOp_iterate_hHat_mul_comp_sub_partition_sum_le
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (z : UnitAddCircle) :
    |((expandingTransferOp f)^[n]
          ((hHat f).mul (circleFieldComp (hHat f) (hf.contMDiff_one.iterate m)))).toCircle z -
        ∑ j : Fin (expandingDeg f ^ n - 1),
          (hHat f).toCircle (partitionFixPt f n j.1) *
            (hHat f).toCircle (f^[m] (partitionFixPt f n j.1))| ≤
      ‖hHat f‖ ^ 2 * (2 + (expandingDeg f : ℝ) ^ m) := by
  let ψ : CircleC1VectorField :=
    (hHat f).mul (circleFieldComp (hHat f) (hf.contMDiff_one.iterate m))
  have hψ_toCircle : ∀ p : UnitAddCircle,
      ψ.toCircle p = (hHat f).toCircle p * (hHat f).toCircle (f^[m] p) := fun p ↦ by
    dsimp only [ψ]
    rw [toCircle_mul, toCircle_circleFieldComp]
  have hL :
      ((expandingTransferOp f)^[n] ψ).toCircle z =
        ψ.toCircle ((partitionInvBranch f n (expandingDeg f ^ n - 1) z : ℝ) : UnitAddCircle) +
          ∑ j : Fin (expandingDeg f ^ n - 1),
            ψ.toCircle ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle) := by
    rw [expandingTransferOp_iterate_toCircle hf n ψ z,
      sum_preimage_iterate_eq_partition hf n z ψ.toCircle]
  have hexcept :
      |ψ.toCircle ((partitionInvBranch f n (expandingDeg f ^ n - 1) z : ℝ) : UnitAddCircle)| ≤
        ‖hHat f‖ ^ 2 := by
    rw [hψ_toCircle, abs_mul, sq]
    exact mul_le_mul ((hHat f).abs_toCircle_le_norm _) ((hHat f).abs_toCircle_le_norm _)
      (abs_nonneg _) (norm_nonneg _)
  have hFm := (isCircleMapLift_circleMapLift hf.continuous).iterate m
  have hterm1 : ∀ j : Fin (expandingDeg f ^ n - 1),
      |((hHat f).toCircle ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle) -
          (hHat f).toCircle (partitionFixPt f n j.1)) *
          (hHat f).toCircle (f^[m] ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle))| ≤
        ‖hHat f‖ ^ 2 * |partitionFixPtLift f n j.1 - partitionInvBranch f n j.1 z| := fun j ↦ by
    rw [abs_mul, partitionFixPt_apply, CircleC1VectorField.toCircle_coe,
      CircleC1VectorField.toCircle_coe, abs_sub_comm (partitionFixPtLift f n j.1)]
    have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := ⇑(hHat f))
      (fun t _ ↦ (hHat f).differentiable_coe t)
      (fun t _ ↦ by simpa only [Real.norm_eq_abs] using (hHat f).abs_deriv_le_norm t)
      (mem_univ (partitionFixPtLift f n j.1)) (mem_univ (partitionInvBranch f n j.1 z))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hbd := mul_le_mul hmvt
      ((hHat f).abs_toCircle_le_norm (f^[m] ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle)))
      (abs_nonneg _) (by positivity)
    exact hbd.trans_eq (by ring)
  have hterm2 : ∀ j : Fin (expandingDeg f ^ n - 1),
      |(hHat f).toCircle (partitionFixPt f n j.1) *
          ((hHat f).toCircle (f^[m] ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle)) -
            (hHat f).toCircle (f^[m] (partitionFixPt f n j.1)))| ≤
        ‖hHat f‖ ^ 2 *
          |(circleMapLift f)^[m] (partitionFixPtLift f n j.1) -
            (circleMapLift f)^[m] (partitionInvBranch f n j.1 z)| := fun j ↦ by
    rw [abs_mul, partitionFixPt_apply, ← hFm.semiconj, ← hFm.semiconj]
    simp_rw [CircleC1VectorField.toCircle_coe]
    rw [abs_sub_comm ((circleMapLift f)^[m] (partitionFixPtLift f n j.1))]
    have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := ⇑(hHat f))
      (fun t _ ↦ (hHat f).differentiable_coe t)
      (fun t _ ↦ by simpa only [Real.norm_eq_abs] using (hHat f).abs_deriv_le_norm t)
      (mem_univ ((circleMapLift f)^[m] (partitionFixPtLift f n j.1)))
      (mem_univ ((circleMapLift f)^[m] (partitionInvBranch f n j.1 z)))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hbd := mul_le_mul
      ((hHat f).abs_toCircle_le_norm (partitionFixPtLift f n j.1 : UnitAddCircle))
      hmvt (abs_nonneg _) (norm_nonneg _)
    exact hbd.trans_eq (by ring)
  have hsum1 :
      ∑ j : Fin (expandingDeg f ^ n - 1),
          |((hHat f).toCircle ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle) -
              (hHat f).toCircle (partitionFixPt f n j.1)) *
            (hHat f).toCircle (f^[m] ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle))| ≤
        ‖hHat f‖ ^ 2 := by
    refine (Finset.sum_le_sum fun j _ ↦ hterm1 j).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left
      (sum_abs_partitionFixPtLift_sub_partitionInvBranch_le_one hf hn z) (sq_nonneg _)).trans_eq
      (mul_one _)
  have hsum2 :
      ∑ j : Fin (expandingDeg f ^ n - 1),
          |(hHat f).toCircle (partitionFixPt f n j.1) *
            ((hHat f).toCircle (f^[m] ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle)) -
              (hHat f).toCircle (f^[m] (partitionFixPt f n j.1)))| ≤
        ‖hHat f‖ ^ 2 * (expandingDeg f : ℝ) ^ m := by
    refine (Finset.sum_le_sum fun j _ ↦ hterm2 j).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_abs_iterate_circleMapLift_partitionFixPtLift_sub_partitionInvBranch_le hf hn z m)
      (sq_nonneg _)
  have hsplit :
      ∑ j : Fin (expandingDeg f ^ n - 1),
          (ψ.toCircle ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle) -
            (hHat f).toCircle (partitionFixPt f n j.1) *
              (hHat f).toCircle (f^[m] (partitionFixPt f n j.1))) =
        ∑ j : Fin (expandingDeg f ^ n - 1),
          ((hHat f).toCircle ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle) -
              (hHat f).toCircle (partitionFixPt f n j.1)) *
            (hHat f).toCircle (f^[m] ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle)) +
          ∑ j : Fin (expandingDeg f ^ n - 1),
            (hHat f).toCircle (partitionFixPt f n j.1) *
              ((hHat f).toCircle (f^[m] ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle)) -
                (hHat f).toCircle (f^[m] (partitionFixPt f n j.1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hψ_toCircle]
    ring
  rw [hL, add_sub_assoc, ← Finset.sum_sub_distrib, hsplit]
  refine (abs_add_le _ _).trans ?_
  have htri :
      |∑ j : Fin (expandingDeg f ^ n - 1),
          ((hHat f).toCircle ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle) -
              (hHat f).toCircle (partitionFixPt f n j.1)) *
            (hHat f).toCircle (f^[m] ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle)) +
          ∑ j : Fin (expandingDeg f ^ n - 1),
            (hHat f).toCircle (partitionFixPt f n j.1) *
              ((hHat f).toCircle (f^[m] ((partitionInvBranch f n j.1 z : ℝ) : UnitAddCircle)) -
                (hHat f).toCircle (f^[m] (partitionFixPt f n j.1)))| ≤
        ‖hHat f‖ ^ 2 + ‖hHat f‖ ^ 2 * (expandingDeg f : ℝ) ^ m := by
    refine (abs_add_le _ _).trans (add_le_add
      ((Finset.abs_sum_le_sum_abs _ _).trans hsum1)
      ((Finset.abs_sum_le_sum_abs _ _).trans hsum2))
  linarith [hexcept, htri]

/-- Uniform branch-comparison bound between $\mathcal{L}^n(\hat{h}^2)(z)$ and
$\sum_{\mathfrak{p} \in \mathbb{P}_n} \hat{h}(x_{\mathfrak{p}})^2$ for $n \ge 1$ and
$z \in \mathbb{T}$. -/
theorem abs_expandingTransferOp_iterate_hHat_sq_sub_partition_sum_le
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f)
    {n : ℕ} (hn : 1 ≤ n) (z : UnitAddCircle) :
    |((expandingTransferOp f)^[n] ((hHat f).mul (hHat f))).toCircle z -
        ∑ j : Fin (expandingDeg f ^ n - 1), (hHat f).toCircle (partitionFixPt f n j.1) ^ 2| ≤
      ‖hHat f‖ ^ 2 := by
  have hbd := abs_expandingTransferOp_iterate_toCircle_sub_partitionFixPt_sum_le
    hf hn ((hHat f).mul (hHat f)) z
  simp_rw [toCircle_mul, ← sq] at hbd
  exact hbd.trans (((hHat f).norm_mul_le (hHat f)).trans_eq (sq ‖hHat f‖).symm)

/-- Transfer-operator approximation (`Eq:Var2`) of `periodicVariance f n` up to
$\mathcal{O}(n^{-2})$. -/
theorem eq_var2 {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ z : UnitAddCircle,
      |periodicVariance f n - ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
        (((expandingTransferOp f)^[n] ((hHat f).mul (hHat f))).toCircle z +
          2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) *
            ((expandingTransferOp f)^[n]
              ((hHat f).mul (circleFieldComp (hHat f) (hf.contMDiff_one.iterate m)))).toCircle
                z)| ≤
        C / (n : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hvar1⟩ := periodicVariance_eq_var1 hf
  refine ⟨C₁ + 26 * ‖hHat f‖ ^ 2, by positivity, fun {n} hn z ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow2 : (2 : ℝ) ≤ (expandingDeg f : ℝ) ^ n := two_le_expandingDeg_pow hf hn
  have hinv_nn : 0 ≤ ((expandingDeg f : ℝ) ^ n - 1)⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv_le := inv_expandingDeg_pow_sub_one_le hf hn
  have hdeg_le_inv := inv_deg_pow_le_inv hf hn
  have hdeg_le_sq := inv_deg_pow_le_two_div_sq hf hn
  have hrew1 :
      ∑ j : Fin (expandingDeg f ^ n - 1),
          ((hHat f).toCircle (partitionFixPt f n j.1) ^ 2 +
            2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) *
              ((hHat f).toCircle (partitionFixPt f n j.1) *
                (hHat f).toCircle (f^[m] (partitionFixPt f n j.1)))) =
        ∑ j : Fin (expandingDeg f ^ n - 1), (hHat f).toCircle (partitionFixPt f n j.1) ^ 2 +
          2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) *
            ∑ j : Fin (expandingDeg f ^ n - 1),
              (hHat f).toCircle (partitionFixPt f n j.1) *
                (hHat f).toCircle (f^[m] (partitionFixPt f n j.1)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
  let S₀ : ℝ := ∑ j : Fin (expandingDeg f ^ n - 1),
    (hHat f).toCircle (partitionFixPt f n j.1) ^ 2
  let S : ℕ → ℝ := fun m ↦ ∑ j : Fin (expandingDeg f ^ n - 1),
    (hHat f).toCircle (partitionFixPt f n j.1) *
      (hHat f).toCircle (f^[m] (partitionFixPt f n j.1))
  let T₀ : ℝ := ((expandingTransferOp f)^[n] ((hHat f).mul (hHat f))).toCircle z
  let T : ℕ → ℝ := fun m ↦ ((expandingTransferOp f)^[n]
    ((hHat f).mul (circleFieldComp (hHat f) (hf.contMDiff_one.iterate m)))).toCircle z
  have hsum_diff :
      |(S₀ + 2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * S m) -
          (T₀ + 2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * T m)| ≤
        ‖hHat f‖ ^ 2 + 2 * ‖hHat f‖ ^ 2 *
          (2 * (n : ℝ) + 2 * (expandingDeg f : ℝ) ^ n / (n : ℝ)) := by
    have hsplit :
        (S₀ + 2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * S m) -
            (T₀ + 2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * T m) =
          (S₀ - T₀) +
            2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * (S m - T m) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    have hsum_m :
        ∑ m ∈ Finset.Ico 1 n, |(1 - (m : ℝ) / n) * (S m - T m)| ≤
          ‖hHat f‖ ^ 2 * (2 * (n : ℝ) + 2 * (expandingDeg f : ℝ) ^ n / (n : ℝ)) := by
      have hterm_le : ∀ m ∈ Finset.Ico 1 n,
          |(1 - (m : ℝ) / n) * (S m - T m)| ≤
            ‖hHat f‖ ^ 2 * ((1 - (m : ℝ) / n) * 2 +
              (1 - (m : ℝ) / n) * (expandingDeg f : ℝ) ^ m) := fun m hm ↦ by
        rw [Finset.mem_Ico] at hm
        have hwm_nn : 0 ≤ 1 - (m : ℝ) / n := by
          have hm_le : (m : ℝ) ≤ n := by exact_mod_cast hm.2.le
          rw [sub_nonneg, div_le_one hn_pos]
          exact hm_le
        rw [abs_mul, abs_of_nonneg hwm_nn, abs_sub_comm (S m) (T m)]
        have hbd := abs_expandingTransferOp_iterate_hHat_mul_comp_sub_partition_sum_le hf hn m z
        have hbd' := mul_le_mul_of_nonneg_left hbd hwm_nn
        exact hbd'.trans_eq (by ring)
      have hconst_sum : ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) ≤ (n : ℝ) := by
        have h1 : ∀ m ∈ Finset.Ico 1 n, 1 - (m : ℝ) / n ≤ (1 : ℝ) := fun m _ ↦ by
          have : 0 ≤ (m : ℝ) / n := by positivity
          linarith
        refine (Finset.sum_le_sum h1).trans ?_
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        exact_mod_cast Nat.sub_le n 1
      calc ∑ m ∈ Finset.Ico 1 n, |(1 - (m : ℝ) / n) * (S m - T m)|
          ≤ ∑ m ∈ Finset.Ico 1 n, ‖hHat f‖ ^ 2 * ((1 - (m : ℝ) / n) * 2 +
              (1 - (m : ℝ) / n) * (expandingDeg f : ℝ) ^ m) :=
            Finset.sum_le_sum hterm_le
        _ = ‖hHat f‖ ^ 2 * (2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) +
              ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * (expandingDeg f : ℝ) ^ m) := by
            conv_rhs =>
              rw [Finset.mul_sum (a := (2 : ℝ)), mul_add, Finset.mul_sum, Finset.mul_sum,
                ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ ≤ ‖hHat f‖ ^ 2 * (2 * (n : ℝ) + 2 * (expandingDeg f : ℝ) ^ n / (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact add_le_add (mul_le_mul_of_nonneg_left hconst_sum zero_le_two)
              (sum_Ico_one_sub_div_mul_deg_pow_le hf hn)
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (2 : ℝ), show |(2 : ℝ)| = 2 from abs_of_nonneg zero_le_two]
    have h0 : |S₀ - T₀| ≤ ‖hHat f‖ ^ 2 := by
      rw [abs_sub_comm]
      exact abs_expandingTransferOp_iterate_hHat_sq_sub_partition_sum_le hf hn z
    have h2 : 2 * |∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * (S m - T m)| ≤
        2 * ‖hHat f‖ ^ 2 * (2 * (n : ℝ) + 2 * (expandingDeg f : ℝ) ^ n / (n : ℝ)) := by
      rw [mul_assoc 2 (‖hHat f‖ ^ 2) _]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans hsum_m) zero_le_two
    exact add_le_add h0 h2
  have hmid :
      |((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
            (S₀ + 2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * S m) -
          ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
            (T₀ + 2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * T m)| ≤
        26 * ‖hHat f‖ ^ 2 / (n : ℝ) ^ 2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hinv_nn (inv_nonneg.mpr hn_pos.le))]
    have hpref : ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ ≤
        2 * (expandingDeg f : ℝ)⁻¹ ^ n * (n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr hn_pos.le)
    have hmul :
        (((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹) *
            |(S₀ + 2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * S m) -
              (T₀ + 2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * T m)| ≤
          (2 * (expandingDeg f : ℝ)⁻¹ ^ n * (n : ℝ)⁻¹) *
            (‖hHat f‖ ^ 2 + 2 * ‖hHat f‖ ^ 2 *
              (2 * (n : ℝ) + 2 * (expandingDeg f : ℝ) ^ n / (n : ℝ))) :=
      mul_le_mul hpref hsum_diff (abs_nonneg _) (by positivity)
    have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
    have hK_ne : (expandingDeg f : ℝ) ≠ 0 := by linarith
    have hexpand :
        (2 * (expandingDeg f : ℝ)⁻¹ ^ n * (n : ℝ)⁻¹) *
            (‖hHat f‖ ^ 2 + 2 * ‖hHat f‖ ^ 2 *
              (2 * (n : ℝ) + 2 * (expandingDeg f : ℝ) ^ n / (n : ℝ))) =
          2 * ‖hHat f‖ ^ 2 * ((expandingDeg f : ℝ)⁻¹ ^ n * (n : ℝ)⁻¹) +
            8 * ‖hHat f‖ ^ 2 * (expandingDeg f : ℝ)⁻¹ ^ n +
            8 * ‖hHat f‖ ^ 2 / (n : ℝ) ^ 2 := by
      have hcancel : (expandingDeg f : ℝ)⁻¹ ^ n * (expandingDeg f : ℝ) ^ n = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hK_ne, one_pow]
      calc (2 * (expandingDeg f : ℝ)⁻¹ ^ n * (n : ℝ)⁻¹) *
              (‖hHat f‖ ^ 2 + 2 * ‖hHat f‖ ^ 2 *
                (2 * (n : ℝ) + 2 * (expandingDeg f : ℝ) ^ n / (n : ℝ)))
          = 2 * ‖hHat f‖ ^ 2 * ((expandingDeg f : ℝ)⁻¹ ^ n * (n : ℝ)⁻¹) +
              8 * ‖hHat f‖ ^ 2 * (expandingDeg f : ℝ)⁻¹ ^ n * ((n : ℝ)⁻¹ * (n : ℝ)) +
              8 * ‖hHat f‖ ^ 2 * ((expandingDeg f : ℝ)⁻¹ ^ n * (expandingDeg f : ℝ) ^ n) *
                ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by ring
        _ = _ := by
            rw [inv_mul_cancel₀ hn_pos.ne', mul_one, hcancel, mul_one, ← sq (n : ℝ)⁻¹,
              inv_pow (n : ℝ) 2, ← div_eq_mul_inv (8 * ‖hHat f‖ ^ 2) ((n : ℝ) ^ 2)]
    have ht1 : 2 * ‖hHat f‖ ^ 2 * ((expandingDeg f : ℝ)⁻¹ ^ n * (n : ℝ)⁻¹) ≤
        2 * ‖hHat f‖ ^ 2 / (n : ℝ) ^ 2 := by
      have h1 : (expandingDeg f : ℝ)⁻¹ ^ n * (n : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ * (n : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hdeg_le_inv (inv_nonneg.mpr hn_pos.le)
      rw [← sq (n : ℝ)⁻¹, inv_pow (n : ℝ) 2, ← one_div ((n : ℝ) ^ 2)] at h1
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    have ht2 : 8 * ‖hHat f‖ ^ 2 * (expandingDeg f : ℝ)⁻¹ ^ n ≤
        16 * ‖hHat f‖ ^ 2 / (n : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left hdeg_le_sq (by positivity)).trans_eq (by ring)
    calc (((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹) *
            |(S₀ + 2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * S m) -
              (T₀ + 2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * T m)|
        ≤ 2 * ‖hHat f‖ ^ 2 * ((expandingDeg f : ℝ)⁻¹ ^ n * (n : ℝ)⁻¹) +
            8 * ‖hHat f‖ ^ 2 * (expandingDeg f : ℝ)⁻¹ ^ n +
            8 * ‖hHat f‖ ^ 2 / (n : ℝ) ^ 2 := hmul.trans_eq hexpand
      _ ≤ 2 * ‖hHat f‖ ^ 2 / (n : ℝ) ^ 2 + 16 * ‖hHat f‖ ^ 2 / (n : ℝ) ^ 2 +
            8 * ‖hHat f‖ ^ 2 / (n : ℝ) ^ 2 := add_le_add (add_le_add ht1 ht2) le_rfl
      _ = 26 * ‖hHat f‖ ^ 2 / (n : ℝ) ^ 2 := by ring
  have hC1_term : C₁ * (expandingDeg f : ℝ)⁻¹ ^ (2 * n) ≤ C₁ / (n : ℝ) ^ 2 := by
    have hpow_sq : (expandingDeg f : ℝ)⁻¹ ^ (2 * n) = ((expandingDeg f : ℝ)⁻¹ ^ n) ^ 2 := by
      rw [mul_comm, pow_mul]
    have hle_inv_sq : ((expandingDeg f : ℝ)⁻¹ ^ n) ^ 2 ≤ (1 / (n : ℝ) ^ 2) := by
      rw [one_div, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) hdeg_le_inv 2
    rw [hpow_sq]
    exact (mul_le_mul_of_nonneg_left hle_inv_sq hC₁_pos.le).trans_eq (by ring)
  have hv1 := hvar1 hn
  rw [hrew1] at hv1
  have htri := abs_add_le
    (periodicVariance f n - ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
      (S₀ + 2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * S m))
    (((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
      (S₀ + 2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * S m) -
      ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
        (T₀ + 2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * T m))
  rw [sub_add_sub_cancel] at htri
  calc |periodicVariance f n - ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
          (T₀ + 2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * T m)|
      ≤ C₁ * (expandingDeg f : ℝ)⁻¹ ^ (2 * n) + 26 * ‖hHat f‖ ^ 2 / (n : ℝ) ^ 2 := by
        linarith [htri, hv1, hmid]
    _ ≤ C₁ / (n : ℝ) ^ 2 + 26 * ‖hHat f‖ ^ 2 / (n : ℝ) ^ 2 := add_le_add hC1_term le_rfl
    _ = (C₁ + 26 * ‖hHat f‖ ^ 2) / (n : ℝ) ^ 2 := by ring

/-- Exact spectral shift identity
$\mathcal{L}^n(\hat{h} \cdot (\hat{h} \circ f^m)) =
\mathcal{L}^{n - m}(Q^m(\hat{h}) \cdot \hat{h})$ for $1 \le m \le n$. -/
theorem expandingTransferOp_iterate_hHat_mul_comp_eq
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (expandingTransferOp f)^[n]
        ((hHat f).mul (circleFieldComp (hHat f) (hf.contMDiff_one.iterate m))) =
      (expandingTransferOp f)^[n - m] (((expandingSpectralRem f)^[m] (hHat f)).mul (hHat f)) := by
  have hLm : (expandingTransferOp f)^[m] (hHat f) = (expandingSpectralRem f)^[m] (hHat f) := by
    rw [expandingTransferOp_iterate_eq_mme_add_rem hf hm (hHat f), integral_hHat_eq_zero,
      mul_zero, ← CircleC1VectorField.zero_eq_const, zero_add]
  have hsplit : n = (n - m) + m := (Nat.sub_add_cancel hmn).symm
  conv_lhs => rw [hsplit, Function.iterate_add_apply]
  rw [expandingTransferOp_iterate_mul_comp hf m (hHat f) (hHat f), hLm]

/-- Spectral decomposition of $\mathcal{L}^n(\hat{h} \cdot (\hat{h} \circ f^m))$ for
$1 \le m < n$. -/
theorem expandingTransferOp_iterate_hHat_mul_comp_eq_mme_add_rem
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (expandingTransferOp f)^[n]
        ((hHat f).mul (circleFieldComp (hHat f) (hf.contMDiff_one.iterate m))) =
      CircleC1VectorField.const ((expandingDeg f : ℝ) ^ n *
        ∫ p : UnitAddCircle, (hHat f).toCircle p * (hHat f).toCircle (f^[m] p)
          ∂(expandingCircleMME f)) +
        (expandingSpectralRem f)^[n - m]
          (((expandingSpectralRem f)^[m] (hHat f)).mul (hHat f)) := by
  let ψ : CircleC1VectorField := ((expandingSpectralRem f)^[m] (hHat f)).mul (hHat f)
  have hnm : 1 ≤ n - m := Nat.sub_pos_of_lt hmn
  rw [expandingTransferOp_iterate_hHat_mul_comp_eq hf hm hmn.le,
    expandingTransferOp_iterate_eq_mme_add_rem hf hnm ψ]
  congr 1
  congr 1
  let χ : CircleC1VectorField :=
    (hHat f).mul (circleFieldComp (hHat f) (hf.contMDiff_one.iterate m))
  have hLm : (expandingTransferOp f)^[m] (hHat f) = (expandingSpectralRem f)^[m] (hHat f) := by
    rw [expandingTransferOp_iterate_eq_mme_add_rem hf hm (hHat f), integral_hHat_eq_zero,
      mul_zero, ← CircleC1VectorField.zero_eq_const, zero_add]
  have hχ_eq : (expandingTransferOp f)^[m] χ = ψ := by
    dsimp only [χ, ψ]
    rw [expandingTransferOp_iterate_mul_comp hf m (hHat f) (hHat f), hLm]
  have hint := integral_expandingTransferOp_iterate hf m χ
  rw [hχ_eq] at hint
  simp_rw [show χ.toCircle = fun p ↦ (hHat f).toCircle p * (hHat f).toCircle (f^[m] p) from by
    dsimp only [χ]; rw [toCircle_mul, toCircle_circleFieldComp]] at hint
  rw [hint, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hmn.le]

/-- Uniform $C^1$ remainder bound
$\|Q^k(Q^m(\hat{h}) \cdot \hat{h})\|_1 \le 4 e^{2 D(f)} \|\hat{h}\|_1^2$. -/
theorem norm_expandingSpectralRem_iterate_hHat_mul_le (f : UnitAddCircle → UnitAddCircle)
    (k m : ℕ) :
    ‖(expandingSpectralRem f)^[k] (((expandingSpectralRem f)^[m] (hHat f)).mul (hHat f))‖ ≤
      4 * Real.exp (2 * expandingDistortionConst f) * ‖hHat f‖ ^ 2 := by
  let ψ : CircleC1VectorField := ((expandingSpectralRem f)^[m] (hHat f)).mul (hHat f)
  have hψ_le : ‖ψ‖ ≤ 2 * Real.exp (expandingDistortionConst f) * ‖hHat f‖ ^ 2 := by
    calc ‖ψ‖ ≤ ‖(expandingSpectralRem f)^[m] (hHat f)‖ * ‖hHat f‖ :=
          CircleC1VectorField.norm_mul_le _ _
      _ ≤ (2 * Real.exp (expandingDistortionConst f) * ‖hHat f‖) * ‖hHat f‖ :=
          mul_le_mul_of_nonneg_right (norm_expandingSpectralRem_iterate_le f m (hHat f))
            (norm_nonneg _)
      _ = 2 * Real.exp (expandingDistortionConst f) * ‖hHat f‖ ^ 2 := by ring
  calc ‖(expandingSpectralRem f)^[k] ψ‖
      ≤ 2 * Real.exp (expandingDistortionConst f) * ‖ψ‖ :=
        norm_expandingSpectralRem_iterate_le f k ψ
    _ ≤ 2 * Real.exp (expandingDistortionConst f) *
          (2 * Real.exp (expandingDistortionConst f) * ‖hHat f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hψ_le (by positivity)
    _ = 4 * (Real.exp (expandingDistortionConst f) * Real.exp (expandingDistortionConst f)) *
          ‖hHat f‖ ^ 2 := by ring
    _ = 4 * Real.exp (2 * expandingDistortionConst f) * ‖hHat f‖ ^ 2 := by
        rw [← Real.exp_add, ← two_mul]

/-- Spectral transfer-operator approximation (`Eq:Var3`) dropping the $m / n$ weights up to
$\mathcal{O}(n^{-2})$. -/
theorem eq_var3 {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ z : UnitAddCircle,
      |periodicVariance f n - ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
        (((expandingTransferOp f)^[n] ((hHat f).mul (hHat f))).toCircle z +
          2 * ∑ m ∈ Finset.Ico 1 n,
            ((expandingTransferOp f)^[n]
              ((hHat f).mul (circleFieldComp (hHat f) (hf.contMDiff_one.iterate m)))).toCircle
                z)| ≤
        C / (n : ℝ) ^ 2 := by
  obtain ⟨C₂, hC₂_pos, hvar2⟩ := eq_var2 hf
  let D : ℝ := expandingDistortionConst f
  let M : ℝ := 4 * Real.exp (2 * D) * ‖hHat f‖ ^ 2
  refine ⟨C₂ + 8 * M, by positivity, fun {n} hn z ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow2 : (2 : ℝ) ≤ (expandingDeg f : ℝ) ^ n := two_le_expandingDeg_pow hf hn
  have hinv_nn : 0 ≤ ((expandingDeg f : ℝ) ^ n - 1)⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv_le := inv_expandingDeg_pow_sub_one_le hf hn
  have hK_ne : (expandingDeg f : ℝ) ≠ 0 := by
    have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
    linarith
  let T₀ : ℝ := ((expandingTransferOp f)^[n] ((hHat f).mul (hHat f))).toCircle z
  let T : ℕ → ℝ := fun m ↦ ((expandingTransferOp f)^[n]
    ((hHat f).mul (circleFieldComp (hHat f) (hf.contMDiff_one.iterate m)))).toCircle z
  have hTm_le : ∀ m ∈ Finset.Ico 1 n, |T m| ≤ M * (expandingDeg f : ℝ) ^ (n - m) := fun m hm ↦ by
    rw [Finset.mem_Ico] at hm
    dsimp only [T]
    rw [expandingTransferOp_iterate_hHat_mul_comp_eq hf hm.1 hm.2.le]
    let ψ : CircleC1VectorField := ((expandingSpectralRem f)^[m] (hHat f)).mul (hHat f)
    have hψ_le : ‖ψ‖ ≤ 2 * Real.exp D * ‖hHat f‖ ^ 2 := by
      calc ‖ψ‖ ≤ ‖(expandingSpectralRem f)^[m] (hHat f)‖ * ‖hHat f‖ :=
            CircleC1VectorField.norm_mul_le _ _
        _ ≤ (2 * Real.exp D * ‖hHat f‖) * ‖hHat f‖ :=
            mul_le_mul_of_nonneg_right (norm_expandingSpectralRem_iterate_le f m (hHat f))
              (norm_nonneg _)
        _ = 2 * Real.exp D * ‖hHat f‖ ^ 2 := by ring
    have hexp1 : 1 ≤ Real.exp D := Real.one_le_exp (expandingDistortionConst_nonneg f)
    have hpow1 : (1 : ℝ) ≤ (expandingDeg f : ℝ) ^ (n - m) := by
      have hK1 : (1 : ℝ) ≤ expandingDeg f := by
        have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
        linarith
      exact one_le_pow₀ hK1
    have hfac_le : (expandingDeg f : ℝ) ^ (n - m) + Real.exp D ≤
        2 * Real.exp D * (expandingDeg f : ℝ) ^ (n - m) := by
      nlinarith [hexp1, hpow1]
    calc |((expandingTransferOp f)^[n - m] ψ).toCircle z|
        ≤ ‖(expandingTransferOp f)^[n - m] ψ‖ :=
          ((expandingTransferOp f)^[n - m] ψ).abs_toCircle_le_norm z
      _ ≤ ((expandingDeg f : ℝ) ^ (n - m) + Real.exp D) * ‖ψ‖ :=
          norm_expandingTransferOp_iterate_le f (n - m) ψ
      _ ≤ (2 * Real.exp D * (expandingDeg f : ℝ) ^ (n - m)) *
            (2 * Real.exp D * ‖hHat f‖ ^ 2) :=
          mul_le_mul hfac_le hψ_le (norm_nonneg _) (by positivity)
      _ = 4 * (Real.exp D * Real.exp D) * ‖hHat f‖ ^ 2 * (expandingDeg f : ℝ) ^ (n - m) := by
          ring
      _ = M * (expandingDeg f : ℝ) ^ (n - m) := by
          dsimp only [M]; rw [← Real.exp_add, ← two_mul]
  have hdiff :
      |((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
            (T₀ + 2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * T m) -
          ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
            (T₀ + 2 * ∑ m ∈ Finset.Ico 1 n, T m)| ≤
        8 * M / (n : ℝ) ^ 2 := by
    have heq :
        ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
            (T₀ + 2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * T m) -
          ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
            (T₀ + 2 * ∑ m ∈ Finset.Ico 1 n, T m) =
          -(((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
            (2 * ∑ m ∈ Finset.Ico 1 n, ((m : ℝ) / n) * T m)) := by
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
      ring
    rw [heq, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hinv_nn (inv_nonneg.mpr hn_pos.le)),
      abs_mul, abs_of_nonneg zero_le_two]
    have hsum_bd :
        |∑ m ∈ Finset.Ico 1 n, ((m : ℝ) / n) * T m| ≤
          (M * (expandingDeg f : ℝ) ^ n / (n : ℝ)) * 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_bd : ∀ m ∈ Finset.Ico 1 n,
          |((m : ℝ) / n) * T m| ≤
            (M * (expandingDeg f : ℝ) ^ n / (n : ℝ)) *
              ((m : ℝ) * (expandingDeg f : ℝ)⁻¹ ^ m) := fun m hm ↦ by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) / n)]
        have hmn : m ≤ n := (Finset.mem_Ico.mp hm).2.le
        have hpow_eq : (expandingDeg f : ℝ) ^ n * (expandingDeg f : ℝ)⁻¹ ^ m =
            (expandingDeg f : ℝ) ^ (n - m) := by
          have hsub : (n - m) + m = n := Nat.sub_add_cancel hmn
          conv_lhs => arg 1; rw [← hsub, pow_add]
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hK_ne, one_pow, mul_one]
        calc ((m : ℝ) / n) * |T m|
            ≤ ((m : ℝ) / n) * (M * (expandingDeg f : ℝ) ^ (n - m)) :=
              mul_le_mul_of_nonneg_left (hTm_le m hm) (by positivity)
          _ = ((m : ℝ) / n) * (M * ((expandingDeg f : ℝ) ^ n * (expandingDeg f : ℝ)⁻¹ ^ m)) := by
              rw [hpow_eq]
          _ = (M * (expandingDeg f : ℝ) ^ n / (n : ℝ)) *
                ((m : ℝ) * (expandingDeg f : ℝ)⁻¹ ^ m) := by ring
      refine (Finset.sum_le_sum hterm_bd).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_Ico_mul_inv_deg_pow_le_two hf n) (by positivity)
    have hcancel : (expandingDeg f : ℝ)⁻¹ ^ n * (expandingDeg f : ℝ) ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hK_ne, one_pow]
    calc ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
            (2 * |∑ m ∈ Finset.Ico 1 n, ((m : ℝ) / n) * T m|)
        ≤ (2 * (expandingDeg f : ℝ)⁻¹ ^ n * (n : ℝ)⁻¹) *
            (2 * ((M * (expandingDeg f : ℝ) ^ n / (n : ℝ)) * 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr hn_pos.le))
            (mul_le_mul_of_nonneg_left hsum_bd zero_le_two) (by positivity) (by positivity)
      _ = 8 * M * ((expandingDeg f : ℝ)⁻¹ ^ n * (expandingDeg f : ℝ) ^ n) /
            (n : ℝ) ^ 2 := by ring
      _ = 8 * M / (n : ℝ) ^ 2 := by rw [hcancel, mul_one]
  have htri := abs_add_le
    (periodicVariance f n - ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
      (T₀ + 2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * T m))
    (((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
      (T₀ + 2 * ∑ m ∈ Finset.Ico 1 n, (1 - (m : ℝ) / n) * T m) -
      ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
        (T₀ + 2 * ∑ m ∈ Finset.Ico 1 n, T m))
  rw [sub_add_sub_cancel] at htri
  calc |periodicVariance f n - ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
          (T₀ + 2 * ∑ m ∈ Finset.Ico 1 n, T m)|
      ≤ C₂ / (n : ℝ) ^ 2 + 8 * M / (n : ℝ) ^ 2 := by
        linarith [htri, hvar2 hn z, hdiff]
    _ = (C₂ + 8 * M) / (n : ℝ) ^ 2 := by ring

end TransferOperatorVar2Var3

section AsymptoticVarianceAndLemVariance

private lemma abs_partial_correlation_sum_hHat_sub_sigmaSq_le
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) :
    ∃ C > 0, ∀ n : ℕ,
      |(∫ p : UnitAddCircle, ((hHat f).toCircle p ^ 2 +
          2 * ∑ m ∈ Finset.Ico 1 n, (hHat f).toCircle p * (hHat f).toCircle (f^[m] p))
          ∂(expandingCircleMME f)) - sigmaSq f| ≤
        C * (expandingDeg f : ℝ)⁻¹ ^ n := by
  obtain ⟨C, hC_pos, hbd⟩ :=
    abs_partial_correlation_sum_sub_circleAsymptoticVariance_le hf (circleLogDeriv f)
  refine ⟨C, hC_pos, fun n ↦ ?_⟩
  have hbd_n := hbd n
  rwa [← hHat_eq_circleLogDeriv_sub_proj hf, ← sigmaSq_eq_circleAsymptoticVariance f] at hbd_n

/-- Convergence of finite MME correlation sums to $\sigma^2$ (`Eq:Var4`). -/
theorem eq_var4 {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ p : UnitAddCircle, ((hHat f).toCircle p ^ 2 +
        2 * ∑ m ∈ Finset.Ico 1 n, (hHat f).toCircle p * (hHat f).toCircle (f^[m] p))
        ∂(expandingCircleMME f))
      Filter.atTop (𝓝 (sigmaSq f)) := by
  obtain ⟨C, -, hbd⟩ := abs_partial_correlation_sum_hHat_sub_sigmaSq_le hf
  have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  have hpow : Tendsto (fun n : ℕ ↦ C * (expandingDeg f : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ (by linarith))).const_mul C
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (fun n ↦ ?_) hpow
  simpa only [Real.norm_eq_abs] using hbd n

/-- Quantitative $\mathcal{O}(n^{-1})$ rate of convergence of finite MME correlation sums to
$\sigma^2$ (`Eq:Var5`). -/
theorem eq_var5 {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |(∫ p : UnitAddCircle, ((hHat f).toCircle p ^ 2 +
          2 * ∑ m ∈ Finset.Ico 1 n, (hHat f).toCircle p * (hHat f).toCircle (f^[m] p))
          ∂(expandingCircleMME f)) - sigmaSq f| ≤ C / (n : ℝ) := by
  obtain ⟨C, hC_pos, hbd⟩ := abs_partial_correlation_sum_hHat_sub_sigmaSq_le hf
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  exact (hbd n).trans
    ((mul_le_mul_of_nonneg_left (inv_deg_pow_le_inv hf hn) hC_pos.le).trans_eq
      (div_eq_mul_inv C (n : ℝ)).symm)

/-- Variance scaling identity $\mathrm{Var}(\sqrt{n} \hat{\chi}_n) = n \cdot
\mathrm{Var}(\hat{\chi}_n)$. -/
theorem scaledVariance_eq_nat_mul_periodicVariance (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    periodicExpectation f n
        (fun x ↦ (Real.sqrt n * (x - chiBar f) -
          periodicExpectation f n (fun y ↦ Real.sqrt n * (y - chiBar f))) ^ 2) =
      (n : ℝ) * periodicVariance f n := by
  have hm : periodicExpectation f n (fun y ↦ Real.sqrt n * (y - chiBar f)) =
      Real.sqrt n * periodicExpectation f n (fun y ↦ y - chiBar f) := by
    rw [periodicExpectation_apply, periodicExpectation_apply, integral_const_mul]
  have hfun :
      (fun x : ℝ ↦ (Real.sqrt n * (x - chiBar f) -
          periodicExpectation f n (fun y ↦ Real.sqrt n * (y - chiBar f))) ^ 2) =
        fun x : ℝ ↦
          (n : ℝ) * (x - chiBar f - periodicExpectation f n (fun y ↦ y - chiBar f)) ^ 2 :=
    funext fun x ↦ by
      rw [hm, ← mul_sub, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [periodicExpectation_apply, hfun, integral_const_mul, ← periodicExpectation_apply,
    ← periodicVariance_def]

/-- Quantitative variance rate $|\mathrm{Var}(\hat{\chi}_n) - \sigma^2 / n| \le C / n^2$ for all
$n \ge 1$. -/
theorem abs_periodicVariance_sub_sq_div_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      |periodicVariance f n - (sigma f) ^ 2 / (n : ℝ)| ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨C₃, hC₃_pos, hvar3⟩ := eq_var3 hf
  obtain ⟨C₅, hC₅_pos, hvar5⟩ := eq_var5 hf
  let D : ℝ := expandingDistortionConst f
  let M : ℝ := 4 * Real.exp (2 * D) * ‖hHat f‖ ^ 2
  have hC_pos : 0 < C₃ + 20 * M + 2 * C₅ + 4 * sigmaSq f := by
    have hM_nn : 0 ≤ M := by positivity
    have hsig_nn : 0 ≤ sigmaSq f := sigmaSq_nonneg f
    linarith [hC₃_pos, hC₅_pos]
  refine ⟨C₃ + 20 * M + 2 * C₅ + 4 * sigmaSq f, hC_pos, fun {n} hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow2 : (2 : ℝ) ≤ (expandingDeg f : ℝ) ^ n := two_le_expandingDeg_pow hf hn
  have hsub_pos : (0 : ℝ) < (expandingDeg f : ℝ) ^ n - 1 := by linarith
  have hinv_nn : 0 ≤ ((expandingDeg f : ℝ) ^ n - 1)⁻¹ := hsub_pos.le.trans_eq rfl |> fun _ ↦
    inv_nonneg.mpr hsub_pos.le
  have hinv_le := inv_expandingDeg_pow_sub_one_le hf hn
  have hdeg_le_sq := inv_deg_pow_le_two_div_sq hf hn
  have hexp1 : 1 ≤ Real.exp D := Real.one_le_exp (expandingDistortionConst_nonneg f)
  have hK_ne : (expandingDeg f : ℝ) ≠ 0 := by
    have hK2 : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
    linarith
  let z : UnitAddCircle := 0
  let Iₙ : ℝ := ∫ p : UnitAddCircle, ((hHat f).toCircle p ^ 2 +
    2 * ∑ m ∈ Finset.Ico 1 n, (hHat f).toCircle p * (hHat f).toCircle (f^[m] p))
    ∂(expandingCircleMME f)
  have hint_sq : Integrable (fun p : UnitAddCircle ↦ (hHat f).toCircle p ^ 2)
      (expandingCircleMME f) :=
    integrable_circle_of_continuous f ((hHat f).continuous_toCircle.pow 2)
  have hint_prod : ∀ m : ℕ, Integrable
      (fun p : UnitAddCircle ↦ (hHat f).toCircle p * (hHat f).toCircle (f^[m] p))
      (expandingCircleMME f) := fun m ↦
    integrable_circle_of_continuous f
      ((hHat f).continuous_toCircle.mul
        ((hHat f).continuous_toCircle.comp (hf.continuous.iterate m)))
  have hint_sum : Integrable
      (fun p : UnitAddCircle ↦
        2 * ∑ m ∈ Finset.Ico 1 n, (hHat f).toCircle p * (hHat f).toCircle (f^[m] p))
      (expandingCircleMME f) :=
    (integrable_finsetSum _ fun m _ ↦ hint_prod m).const_mul 2
  have hI_eq : Iₙ =
      ∫ p : UnitAddCircle, (hHat f).toCircle p ^ 2 ∂(expandingCircleMME f) +
        2 * ∑ m ∈ Finset.Ico 1 n,
          ∫ p : UnitAddCircle, (hHat f).toCircle p * (hHat f).toCircle (f^[m] p)
            ∂(expandingCircleMME f) := by
    dsimp only [Iₙ]
    rw [integral_add hint_sq hint_sum, integral_const_mul,
      integral_finsetSum _ fun m _ ↦ hint_prod m]
  let R₀ : ℝ := ((expandingSpectralRem f)^[n] ((hHat f).mul (hHat f))).toCircle z
  let R : ℕ → ℝ := fun m ↦
    ((expandingSpectralRem f)^[n - m]
      (((expandingSpectralRem f)^[m] (hHat f)).mul (hHat f))).toCircle z
  have hT₀ :
      ((expandingTransferOp f)^[n] ((hHat f).mul (hHat f))).toCircle z =
        (expandingDeg f : ℝ) ^ n *
          ∫ p : UnitAddCircle, (hHat f).toCircle p ^ 2 ∂(expandingCircleMME f) + R₀ := by
    have heq := congrArg (fun φ : CircleC1VectorField ↦ φ.toCircle z)
      (expandingTransferOp_iterate_eq_mme_add_rem hf hn ((hHat f).mul (hHat f)))
    rw [toCircle_add, toCircle_const] at heq
    simp_rw [toCircle_mul, ← sq] at heq
    exact heq
  have hTm : ∀ m ∈ Finset.Ico 1 n,
      ((expandingTransferOp f)^[n]
          ((hHat f).mul (circleFieldComp (hHat f) (hf.contMDiff_one.iterate m)))).toCircle z =
        (expandingDeg f : ℝ) ^ n *
          ∫ p : UnitAddCircle, (hHat f).toCircle p * (hHat f).toCircle (f^[m] p)
            ∂(expandingCircleMME f) + R m := fun m hm ↦ by
    rw [Finset.mem_Ico] at hm
    have heq := congrArg (fun φ : CircleC1VectorField ↦ φ.toCircle z)
      (expandingTransferOp_iterate_hHat_mul_comp_eq_mme_add_rem hf hm.1 hm.2)
    rw [toCircle_add, toCircle_const] at heq
    exact heq
  have hR₀_le : |R₀| ≤ M := by
    have hnorm : ‖(expandingSpectralRem f)^[n] ((hHat f).mul (hHat f))‖ ≤
        2 * Real.exp D * ‖hHat f‖ ^ 2 := by
      refine (norm_expandingSpectralRem_iterate_le f n ((hHat f).mul (hHat f))).trans ?_
      exact mul_le_mul_of_nonneg_left
        (((hHat f).norm_mul_le (hHat f)).trans_eq (sq ‖hHat f‖).symm) (by positivity)
    have hle : 2 * Real.exp D * ‖hHat f‖ ^ 2 ≤ M := by
      dsimp only [M]
      have hexp_le : Real.exp D ≤ Real.exp (2 * D) :=
        Real.exp_le_exp.mpr (by linarith [expandingDistortionConst_nonneg f])
      nlinarith [sq_nonneg ‖hHat f‖]
    exact (((expandingSpectralRem f)^[n] ((hHat f).mul (hHat f))).abs_toCircle_le_norm z).trans
      (hnorm.trans hle)
  have hRm_le : ∀ m ∈ Finset.Ico 1 n, |R m| ≤ M := fun m _ ↦
    (((expandingSpectralRem f)^[n - m]
      (((expandingSpectralRem f)^[m] (hHat f)).mul (hHat f))).abs_toCircle_le_norm z).trans
      (norm_expandingSpectralRem_iterate_hHat_mul_le f (n - m) m)
  let Tsum : ℝ := ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
    (((expandingTransferOp f)^[n] ((hHat f).mul (hHat f))).toCircle z +
      2 * ∑ m ∈ Finset.Ico 1 n,
        ((expandingTransferOp f)^[n]
          ((hHat f).mul (circleFieldComp (hHat f) (hf.contMDiff_one.iterate m)))).toCircle z)
  have hTsum_eq :
      Tsum = ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
        ((expandingDeg f : ℝ) ^ n * Iₙ + (R₀ + 2 * ∑ m ∈ Finset.Ico 1 n, R m)) := by
    dsimp only [Tsum]
    rw [hT₀, Finset.sum_congr rfl hTm, Finset.sum_add_distrib, ← Finset.mul_sum, hI_eq]
    ring
  have hR_bd : |R₀ + 2 * ∑ m ∈ Finset.Ico 1 n, R m| ≤ 5 * M * (n : ℝ) := by
    have hsum_R : |∑ m ∈ Finset.Ico 1 n, R m| ≤ M * (n : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun m hm ↦ hRm_le m hm).trans ?_
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm _ M]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n 1) (by positivity)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (2 : ℝ), show |(2 : ℝ)| = 2 from abs_of_nonneg zero_le_two]
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hM_nn : 0 ≤ M := by positivity
    nlinarith
  have hrem_bd :
      |((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ * (R₀ + 2 * ∑ m ∈ Finset.Ico 1 n, R m)| ≤
        20 * M / (n : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hinv_nn (inv_nonneg.mpr hn_pos.le))]
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr hn_pos.le))
      hR_bd (abs_nonneg _) (by positivity)
    have heq1 : (2 * (expandingDeg f : ℝ)⁻¹ ^ n * (n : ℝ)⁻¹) * (5 * M * (n : ℝ)) =
        10 * M * (expandingDeg f : ℝ)⁻¹ ^ n := by
      field_simp [hn_pos.ne']
      ring
    rw [heq1] at hmul
    exact hmul.trans ((mul_le_mul_of_nonneg_left hdeg_le_sq (by positivity)).trans_eq (by ring))
  have hratio_le : (expandingDeg f : ℝ) ^ n / ((expandingDeg f : ℝ) ^ n - 1) ≤ 2 := by
    rw [div_le_iff₀ hsub_pos]
    linarith
  have hmain_split :
      ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ * ((expandingDeg f : ℝ) ^ n * Iₙ) -
          (sigma f) ^ 2 / (n : ℝ) =
        ((expandingDeg f : ℝ) ^ n / ((expandingDeg f : ℝ) ^ n - 1)) * (n : ℝ)⁻¹ *
            (Iₙ - sigmaSq f) +
          ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ * sigmaSq f := by
    rw [sigma_sq]
    field_simp [hsub_pos.ne', hn_pos.ne']
    ring
  have hmain1 :
      |((expandingDeg f : ℝ) ^ n / ((expandingDeg f : ℝ) ^ n - 1)) * (n : ℝ)⁻¹ *
          (Iₙ - sigmaSq f)| ≤ 2 * C₅ / (n : ℝ) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (by positivity) hsub_pos.le),
      abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    have h2 :
        ((expandingDeg f : ℝ) ^ n / ((expandingDeg f : ℝ) ^ n - 1)) * (n : ℝ)⁻¹ *
            |Iₙ - sigmaSq f| ≤ 2 * (n : ℝ)⁻¹ * (C₅ / (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hratio_le (inv_nonneg.mpr hn_pos.le))
        (abs_nonneg (Iₙ - sigmaSq f))
      have hmul2 := mul_le_mul_of_nonneg_left (hvar5 n hn)
        (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)⁻¹)
      exact hmul.trans hmul2
    exact h2.trans_eq (by field_simp [hn_pos.ne'])
  have hmain2 :
      |((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ * sigmaSq f| ≤
        4 * sigmaSq f / (n : ℝ) ^ 2 := by
    have h1n_inv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    rw [abs_mul, abs_mul, abs_of_nonneg hinv_nn, abs_of_nonneg (inv_nonneg.mpr hn_pos.le),
      abs_of_nonneg (sigmaSq_nonneg f)]
    calc ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ * sigmaSq f
        ≤ (2 * (expandingDeg f : ℝ)⁻¹ ^ n) * 1 * sigmaSq f :=
          mul_le_mul_of_nonneg_right (mul_le_mul hinv_le h1n_inv (by positivity) (by positivity))
            (sigmaSq_nonneg f)
      _ ≤ 2 * (2 / (n : ℝ) ^ 2) * 1 * sigmaSq f := by
          refine mul_le_mul_of_nonneg_right ?_ (sigmaSq_nonneg f)
          nlinarith [hdeg_le_sq]
      _ = 4 * sigmaSq f / (n : ℝ) ^ 2 := by ring
  have hT_to_sig :
      |Tsum - (sigma f) ^ 2 / (n : ℝ)| ≤
        (20 * M + 2 * C₅ + 4 * sigmaSq f) / (n : ℝ) ^ 2 := by
    have hsplit_all :
        Tsum - (sigma f) ^ 2 / (n : ℝ) =
          (((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ * ((expandingDeg f : ℝ) ^ n * Iₙ) -
            (sigma f) ^ 2 / (n : ℝ)) +
            ((expandingDeg f : ℝ) ^ n - 1)⁻¹ * (n : ℝ)⁻¹ *
              (R₀ + 2 * ∑ m ∈ Finset.Ico 1 n, R m) := by
      rw [hTsum_eq]
      ring
    rw [hsplit_all, hmain_split]
    have htri := (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hmain1 hmain2)) hrem_bd)
    exact htri.trans_eq (by ring)
  have htri := abs_add_le (periodicVariance f n - Tsum) (Tsum - (sigma f) ^ 2 / (n : ℝ))
  rw [sub_add_sub_cancel] at htri
  calc |periodicVariance f n - (sigma f) ^ 2 / (n : ℝ)|
      ≤ C₃ / (n : ℝ) ^ 2 + (20 * M + 2 * C₅ + 4 * sigmaSq f) / (n : ℝ) ^ 2 := by
        linarith [htri, hvar3 hn z, hT_to_sig]
    _ = (C₃ + 20 * M + 2 * C₅ + 4 * sigmaSq f) / (n : ℝ) ^ 2 := by ring

/-- Quantitative rate $|\mathrm{Var}(\sqrt{n} \hat{\chi}_n) - \sigma^2| \le C / n$ for all
$n \ge 1$. -/
theorem abs_scaledVariance_sub_sq_le {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      |periodicExpectation f n
          (fun x ↦ (Real.sqrt n * (x - chiBar f) -
            periodicExpectation f n (fun y ↦ Real.sqrt n * (y - chiBar f))) ^ 2) -
          (sigma f) ^ 2| ≤ C / (n : ℝ) := by
  obtain ⟨C, hC_pos, hbd⟩ := abs_periodicVariance_sub_sq_div_le hf
  refine ⟨C, hC_pos, fun {n} hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [scaledVariance_eq_nat_mul_periodicVariance]
  have hrew : (n : ℝ) * periodicVariance f n - (sigma f) ^ 2 =
      (n : ℝ) * (periodicVariance f n - (sigma f) ^ 2 / (n : ℝ)) := by
    field_simp [hn_pos.ne']
  rw [hrew, abs_mul, abs_of_nonneg hn_pos.le]
  calc (n : ℝ) * |periodicVariance f n - (sigma f) ^ 2 / (n : ℝ)|
      ≤ (n : ℝ) * (C / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hbd hn) hn_pos.le
    _ = C / (n : ℝ) := by field_simp [hn_pos.ne']

/-- Asymptotic convergence $\lim_{n \to \infty} n \cdot \mathrm{Var}(\hat{\chi}_n) = \sigma^2$. -/
theorem tendsto_nat_mul_periodicVariance {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * periodicVariance f n) Filter.atTop
      (𝓝 ((sigma f) ^ 2)) := by
  obtain ⟨C, -, hbd⟩ := abs_scaledVariance_sub_sq_le hf
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
  simpa only [Real.norm_eq_abs, scaledVariance_eq_nat_mul_periodicVariance] using hbd hn

/-- Asymptotic convergence
$\lim_{n \to \infty} \mathrm{Var}(\sqrt{n} \hat{\chi}_n) = \sigma^2$. -/
theorem tendsto_scaledVariance {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) :
    Filter.Tendsto
      (fun n : ℕ ↦ periodicExpectation f n
        (fun x ↦ (Real.sqrt n * (x - chiBar f) -
          periodicExpectation f n (fun y ↦ Real.sqrt n * (y - chiBar f))) ^ 2))
      Filter.atTop (𝓝 ((sigma f) ^ 2)) := by
  simpa only [scaledVariance_eq_nat_mul_periodicVariance] using
    tendsto_nat_mul_periodicVariance hf

/-- Centered variance estimate (`Lem:Variance`, `eq:upper_bound_of_the_variance`): for any $C^r$
($r \ge 2$) expanding circle map $f$ not $C^r$-conjugate to a linear multiplication map,
$\sigma(f) > 0$, $\mathrm{Var}(\hat{\chi}_n) = \sigma(f)^2 / n + \mathcal{O}(n^{-2})$,
$\mathrm{Var}(\sqrt{n} \hat{\chi}_n) = \sigma(f)^2 + \mathcal{O}(n^{-1})$, and
$\lim_{n \to \infty} \mathrm{Var}(\sqrt{n} \hat{\chi}_n) = \sigma(f)^2$. -/
theorem lem_variance {r : ℕ∞ω} (hr : (2 : ℕ∞ω) ≤ r)
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f)
    (hnc : ¬ IsSmoothlyConjugateCircleMap r f (circleMulMap (expandingDeg f))) :
    0 < sigma f ∧
    (∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      |periodicVariance f n - (sigma f) ^ 2 / (n : ℝ)| ≤ C / (n : ℝ) ^ 2) ∧
    (∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
      |periodicExpectation f n (fun x ↦ (Real.sqrt n * (x - chiBar f) -
          periodicExpectation f n (fun y ↦ Real.sqrt n * (y - chiBar f))) ^ 2) -
        (sigma f) ^ 2| ≤ C / (n : ℝ)) ∧
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * periodicVariance f n) Filter.atTop
      (𝓝 ((sigma f) ^ 2)) ∧
    Filter.Tendsto
      (fun n : ℕ ↦ periodicExpectation f n (fun x ↦ (Real.sqrt n * (x - chiBar f) -
        periodicExpectation f n (fun y ↦ Real.sqrt n * (y - chiBar f))) ^ 2))
      Filter.atTop (𝓝 ((sigma f) ^ 2)) := by
  have hf2 : IsExpandingCircleMap 2 f := hf.mono_regularity (by decide) hr
  exact ⟨sigma_pos hr hf hnc, abs_periodicVariance_sub_sq_div_le hf2,
    abs_scaledVariance_sub_sq_le hf2, tendsto_nat_mul_periodicVariance hf2,
    tendsto_scaledVariance hf2⟩

/-- Existential form of `Lem:Variance`: there exists $\sigma > 0$ such that
$\mathrm{Var}(\hat{\chi}_n) = \sigma^2 / n + \mathcal{O}(n^{-2})$,
$\mathrm{Var}(\sqrt{n}\hat{\chi}_n) = \sigma^2 + \mathcal{O}(n^{-1})$, and
$\lim_{n \to \infty} \mathrm{Var}(\sqrt{n}\hat{\chi}_n) = \sigma^2$. -/
theorem lem_variance_exists {r : ℕ∞ω} (hr : (2 : ℕ∞ω) ≤ r)
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap r f)
    (hnc : ¬ IsSmoothlyConjugateCircleMap r f (circleMulMap (expandingDeg f))) :
    ∃ σ > 0,
      (∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
        |periodicVariance f n - σ ^ 2 / (n : ℝ)| ≤ C / (n : ℝ) ^ 2) ∧
      (∃ C > 0, ∀ {n : ℕ}, 1 ≤ n →
        |periodicExpectation f n (fun x ↦ (Real.sqrt n * (x - chiBar f) -
            periodicExpectation f n (fun y ↦ Real.sqrt n * (y - chiBar f))) ^ 2) -
          σ ^ 2| ≤ C / (n : ℝ)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ periodicExpectation f n (fun x ↦ (Real.sqrt n * (x - chiBar f) -
          periodicExpectation f n (fun y ↦ Real.sqrt n * (y - chiBar f))) ^ 2))
        Filter.atTop (𝓝 (σ ^ 2)) := by
  obtain ⟨hpos, hrate, hsrate, _, hlim⟩ := lem_variance hr hf hnc
  exact ⟨sigma f, hpos, hrate, hsrate, hlim⟩

/-- Non-vacuity witness for `lem_variance` on the analytic non-linearizable map
`Dynamics.sinCosExpandingMap`. -/
theorem sigma_sinCosExpandingMap_pos : 0 < sigma Dynamics.sinCosExpandingMap :=
  sigma_pos le_rfl isExpandingCircleMap_two_sinCosExpandingMap
    not_isSmoothlyConjugateCircleMap_two_sinCosExpandingMap.1

end AsymptoticVarianceAndLemVariance

end Papers.arxiv_2511_15662

end
