module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bonafini, Giulia Cavagnari, Antonio
   Marigonda, "Optimal control for multiagent systems with simultaneous aggregation",
   arXiv:2503.09168, https://arxiv.org/abs/2503.09168v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09168.DynamicProgramming
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2503_09168.ButtazzoLSC
import Papers.arxiv_2503_09168.ExistenceCounterexample
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness

/-!
# Counterexample for Literal Theorem 4.3 Without Closed Subinterval Graphs

This module formalizes a counterexample to the literal statement of Theorem 4.3 (`\label{thm:dpp}`,
Dynamic Programming Principle) in Mauro Bonafini, Giulia Cavagnari, and Antonio Marigonda,
*"Optimal control for multiagent systems with simultaneous aggregation"* (`arXiv:2503.09168v1`),
establishing under standard Lean axioms why `HasClosedSolutionGraphOnSubintervals` is necessary.

## Main declarations

- `Papers.arxiv_2503_09168.dppCurve`, `dppCurveDeriv`, `dppPlan`, `dppExampleF`: data on
  $[0, 2]$ in $\mathbb{R}^2$ where all lifted solution sets $\boldsymbol{S}_{[a',b']}(\mu')$ are
  $W_2$-compact and $S^{\boldsymbol{\theta}}_{[0,2]}$ has a closed graph, yet
  `HasClosedSolutionGraphOnSubintervals` fails on $[1, 2]$.
- `Papers.arxiv_2503_09168.counterexample_thm_dpp_without_closed_graph`: simultaneous
  disproof of the dynamic programming equation, monotonicity of
  $\ell_{\boldsymbol{\eta}}$, and constancy characterization of optimality in Theorem 4.3 without
  `HasClosedSolutionGraphOnSubintervals`.
-/

public section

namespace Papers.arxiv_2503_09168

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## Counterexample 2: Disproof of Literal Theorem 4.3 Without Closed Subinterval Graphs -/

/-- Piecewise-linear tent/ramp curve
$\gamma_n(t) = (\max(0, 1 - |2 n t - 1|), \frac{\min(t, 1)}{n}) \in \mathbb{R}^2$
for the second counterexample. -/
noncomputable def dppCurveFun (n : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[max 0 (1 - |2 * (n : ℝ) * t - 1|), min t 1 / (n : ℝ)]

/-- Explicit piecewise derivative of `dppCurveFun n` on
$[0, 2] \setminus \{0, \frac{1}{2n}, \frac{1}{n}, 1, 2\}$. -/
noncomputable def dppCurveDeriv (n : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[if t < 0 then 0 else if t < 1 / (2 * (n : ℝ)) then 2 * (n : ℝ)
      else if t < 1 / (n : ℝ) then -(2 * (n : ℝ)) else 0,
    if t < 1 then 1 / (n : ℝ) else 0]

@[simp] theorem dppCurveFun_apply_zero (n : ℕ) (t : ℝ) :
    dppCurveFun n t 0 = max 0 (1 - |2 * (n : ℝ) * t - 1|) := by rfl
@[simp] theorem dppCurveFun_apply_one (n : ℕ) (t : ℝ) :
    dppCurveFun n t 1 = min t 1 / (n : ℝ) := by rfl
@[simp] theorem dppCurveDeriv_apply_zero (n : ℕ) (t : ℝ) :
    dppCurveDeriv n t 0 =
      if t < 0 then 0 else if t < 1 / (2 * (n : ℝ)) then 2 * (n : ℝ)
      else if t < 1 / (n : ℝ) then -(2 * (n : ℝ)) else 0 := by rfl
@[simp] theorem dppCurveDeriv_apply_one (n : ℕ) (t : ℝ) :
    dppCurveDeriv n t 1 = if t < 1 then 1 / (n : ℝ) else 0 := by rfl

theorem dppCurveDeriv_one_nonneg (n : ℕ) (t : ℝ) : 0 ≤ dppCurveDeriv n t 1 := by
  rw [dppCurveDeriv_apply_one]; split_ifs <;> positivity

theorem lipschitzWith_dppCurveFun (n : ℕ) :
    LipschitzWith ⟨2 * (n : ℝ) + 1, by positivity⟩ (dppCurveFun n) := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [dppCurveFun_apply_zero, dppCurveFun_apply_one, Real.dist_eq]
  have h0 : |max 0 (1 - |2 * (n : ℝ) * t₁ - 1|) - max 0 (1 - |2 * (n : ℝ) * t₂ - 1|)| ≤
      2 * (n : ℝ) * |t₁ - t₂| := by
    rw [max_comm 0 _, max_comm 0 _]
    refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
    calc |(1 - |2 * (n : ℝ) * t₁ - 1|) - (1 - |2 * (n : ℝ) * t₂ - 1|)|
        = abs (|2 * (n : ℝ) * t₂ - 1| - |2 * (n : ℝ) * t₁ - 1|) := by congr 1; ring
      _ ≤ |(2 * (n : ℝ) * t₂ - 1) - (2 * (n : ℝ) * t₁ - 1)| := abs_abs_sub_abs_le _ _
      _ = 2 * (n : ℝ) * |t₁ - t₂| := by
          rw [show (2 * (n : ℝ) * t₂ - 1) - (2 * (n : ℝ) * t₁ - 1) =
              -(2 * (n : ℝ) * (t₁ - t₂)) by ring, abs_neg, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))]
  have h1 : |min t₁ 1 / (n : ℝ) - min t₂ 1 / (n : ℝ)| ≤ |t₁ - t₂| := by
    rw [← sub_div, abs_div, abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n)]
    have hmin : |min t₁ 1 - min t₂ 1| ≤ |t₁ - t₂| := by
      cases le_total t₁ 1 <;> cases le_total t₂ 1 <;>
        simp only [min_eq_left, min_eq_right, *] <;> rw [abs_le] <;> constructor <;>
        first
        | exact neg_le_of_abs_le (le_refl _)
        | linarith [le_abs_self (t₁ - t₂), neg_le_abs (t₁ - t₂)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (div_le_self (abs_nonneg _) (by exact_mod_cast hn)).trans hmin
  have hsq0 : |max 0 (1 - |2 * (n : ℝ) * t₁ - 1|) - max 0 (1 - |2 * (n : ℝ) * t₂ - 1|)| ^ 2 ≤
      (2 * (n : ℝ) * |t₁ - t₂|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hsq1 : |min t₁ 1 / (n : ℝ) - min t₂ 1 / (n : ℝ)| ^ 2 ≤ |t₁ - t₂| ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h1 2
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (NNReal.coe_nonneg _) (abs_nonneg _), ?_⟩
  have hquad : (2 * (n : ℝ) * |t₁ - t₂|) ^ 2 + |t₁ - t₂| ^ 2 ≤
      ((2 * (n : ℝ) + 1) * |t₁ - t₂|) ^ 2 := by
    have hdiff : ((2 * (n : ℝ) + 1) * |t₁ - t₂|) ^ 2 -
        ((2 * (n : ℝ) * |t₁ - t₂|) ^ 2 + |t₁ - t₂| ^ 2) = 4 * (n : ℝ) * |t₁ - t₂| ^ 2 := by ring
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ)) (sq_nonneg |t₁ - t₂|)]
  exact (add_le_add hsq0 hsq1).trans hquad

/-- The continuous curve $\gamma_n \in \Gamma_{[0, 2]}$ in $\mathbb{R}^2$ for the second
counterexample. -/
noncomputable def dppCurve (n : ℕ) : PathSpace 0 2 2 where
  toFun t := dppCurveFun n t.1
  continuous_toFun := (lipschitzWith_dppCurveFun n).continuous.comp continuous_subtype_val

theorem dppCurve_apply (n : ℕ) (t : Set.Icc (0 : ℝ) 2) :
    dppCurve n t = dppCurveFun n t.1 := by rfl

theorem dppCurve_zero (n : ℕ) :
    dppCurve n ⟨0, Set.left_mem_Icc.mpr zero_le_two⟩ = (0 : EuclideanSpace ℝ (Fin 2)) := by
  ext i; fin_cases i <;> simp [dppCurve_apply]

private theorem euc2_eq_sum_single (a b : ℝ) :
    (!₂[a, b] : Euc 2) =
      a • EuclideanSpace.single (0 : Fin 2) 1 + b • EuclideanSpace.single (1 : Fin 2) 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Differentiability of `dppCurveFun n` on
$[0, 2] \setminus \{0, \frac{1}{2n}, \frac{1}{n}, 1, 2\}$. -/
theorem hasDerivAt_dppCurveFun {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 2 \ {0, 1 / (2 * (n : ℝ)), 1 / (n : ℝ), 1, 2}) :
    HasDerivAt (dppCurveFun n) (dppCurveDeriv n t) t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases ht with ⟨htIcc, ht_not⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht_not
  rcases ht_not with ⟨ht0, ht_half, ht_inv, ht1, _⟩
  have ht_pos : 0 < t := lt_of_le_of_ne htIcc.1 (Ne.symm ht0)
  have h0 : HasDerivAt (fun s : ℝ ↦ max 0 (1 - |2 * (n : ℝ) * s - 1|)) (dppCurveDeriv n t 0) t := by
    rw [dppCurveDeriv_apply_zero,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt_of_ge ht_pos.le h))]
    by_cases h_lt_half : t < 1 / (2 * (n : ℝ))
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h_lt_half))]
      have hder : HasDerivAt (fun s : ℝ ↦ 2 * (n : ℝ) * s) (2 * (n : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * (n : ℝ))
      refine hder.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht_pos h_lt_half] with s hs
      have harg : 2 * (n : ℝ) * s - 1 < 0 := by linarith [(lt_div_iff₀ (by positivity)).mp hs.2]
      have hpos : 0 < 2 * (n : ℝ) * s := mul_pos (by positivity) hs.1
      rw [abs_of_neg harg, max_eq_right (by linarith)]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h_lt_half h))]
      have h_gt_half := lt_of_le_of_ne (le_of_not_gt h_lt_half) (Ne.symm ht_half)
      by_cases h_lt_inv : t < 1 / (n : ℝ)
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h_lt_inv))]
        have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (n : ℝ) * s) (2 * (n : ℝ)) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * (n : ℝ))
        have hder : HasDerivAt (fun s : ℝ ↦ 2 - 2 * (n : ℝ) * s) (-(2 * (n : ℝ))) t :=
          ((hasDerivAt_const t (2 : ℝ)).sub hlin).congr_deriv (by ring)
        refine hder.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds h_gt_half h_lt_inv] with s hs
        have harg_pos : 0 ≤ 2 * (n : ℝ) * s - 1 := by
          linarith [(div_le_iff₀ (by positivity)).mp hs.1.le]
        have hnn : 0 ≤ 1 - |2 * (n : ℝ) * s - 1| := by
          rw [abs_of_nonneg harg_pos]; linarith [(le_div_iff₀ hn_pos).mp hs.2.le]
        rw [max_eq_right hnn, abs_of_nonneg harg_pos]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h_lt_inv h))]
        refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds
          (lt_of_le_of_ne (le_of_not_gt h_lt_inv) (Ne.symm ht_inv))] with s hs
        have harg_ge : 1 ≤ 2 * (n : ℝ) * s - 1 := by linarith [(div_lt_iff₀ hn_pos).mp hs]
        exact max_eq_left
          (by rw [abs_of_nonneg (by linarith : 0 ≤ 2 * (n : ℝ) * s - 1)]; linarith)
  have h1 : HasDerivAt (fun s : ℝ ↦ min s 1 / (n : ℝ)) (dppCurveDeriv n t 1) t := by
    rw [dppCurveDeriv_apply_one]
    by_cases h_lt1 : t < 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h_lt1))]
      have hder : HasDerivAt (fun s : ℝ ↦ s / (n : ℝ)) (1 / (n : ℝ)) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const ((n : ℝ)⁻¹)
      refine hder.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h_lt1] with s hs; rw [min_eq_left (le_of_lt hs)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h_lt1 h))]
      refine (hasDerivAt_const t (1 / (n : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (lt_of_le_of_ne (le_of_not_gt h_lt1) (Ne.symm ht1))] with s hs
      rw [min_eq_right (le_of_lt hs)]
  have hsum := (h0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (h1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  rw [← euc2_eq_sum_single] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Pi.add_apply, dppCurveFun, euc2_eq_sum_single]

private theorem hasDerivAt_extendCurve_dppCurve {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 2 \ {0, 1 / (2 * (n : ℝ)), 1 / (n : ℝ), 1, 2}) :
    HasDerivAt (extendCurve 0 2 zero_le_two (dppCurve n)) (dppCurveDeriv n t) t := by
  rcases ht with ⟨htIcc, ht_not⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht_not
  refine (hasDerivAt_dppCurveFun hn ⟨htIcc, by simpa using ht_not⟩).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (lt_of_le_of_ne htIcc.1 (Ne.symm ht_not.1))
    (lt_of_le_of_ne htIcc.2 ht_not.2.2.2.2)] with s hs
  rw [extendCurve_of_mem 0 2 zero_le_two _ hs, dppCurve_apply]

private theorem dppCurve_one_injective {t : ℝ} (ht : 0 < t) {m n : ℕ}
    (h : min t 1 / ((m + 1 : ℕ) : ℝ) = min t 1 / ((n + 1 : ℕ) : ℝ)) : m = n := by
  have hmin : min t 1 ≠ 0 := (lt_min ht zero_lt_one).ne'
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have heq : ((m + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
    have hmul : min t 1 / ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) =
        min t 1 / ((n + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by rw [h]
    field_simp [hm1, hn1] at hmul; exact hmul.symm
  exact Nat.succ_injective (Nat.cast_injective heq)

private theorem norm_dppCurve_le {n : ℕ} (hn : 1 ≤ n) : ‖dppCurve n‖ ≤ 2 := by
  refine (ContinuousMap.norm_le (dppCurve n) (by norm_num)).mpr fun t ↦ ?_
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [dppCurve_apply, dppCurveFun_apply_zero, dppCurveFun_apply_one, Real.norm_eq_abs]
  have h0 : |max 0 (1 - |2 * (n : ℝ) * t.1 - 1|)| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [abs_nonneg (2 * (n : ℝ) * t.1 - 1)])
  have h1 : |min t.1 1 / (n : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (le_min t.2.1 zero_le_one) (Nat.cast_nonneg n)),
      div_le_one (Nat.cast_pos.mpr hn)]
    exact (min_le_right _ _).trans (by exact_mod_cast hn)
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  nlinarith [abs_nonneg (max 0 (1 - |2 * (n : ℝ) * t.1 - 1|)), abs_nonneg (min t.1 1 / (n : ℝ))]

private theorem isClosed_range_dppCurve : IsClosed (Set.range fun n : ℕ ↦ dppCurve (n + 1)) := by
  refine IsSeqClosed.isClosed fun u γ hu hγ ↦ ?_
  choose k hk using hu
  by_cases hbd : ∃ N M : ℕ, ∀ m ≥ N, k m ≤ M
  · rcases hbd with ⟨N, M, hM⟩
    have hfreq : ∃ n ∈ Finset.range (M + 1), ∃ᶠ m in atTop, k m = n := by
      by_contra! hnot
      have hall := Filter.eventually_all_finset (Finset.range (M + 1)) |>.mpr hnot
      obtain ⟨m, hm⟩ := (hall.and (eventually_ge_atTop N)).exists
      exact hm.1 (k m) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hM m hm.2))) rfl
    rcases hfreq with ⟨n, _, hfreq_n⟩
    exact ⟨n, (tendsto_nhds_unique_of_frequently_eq hγ tendsto_const_nhds
      (hfreq_n.mono fun m hm ↦ by rw [← hk m, hm])).symm⟩
  · push Not at hbd
    have hγ_pos : ∀ t : Set.Icc (0 : ℝ) 2, 0 < (t : ℝ) → γ t = 0 := fun t ht_pos ↦ by
      refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
      rw [zero_add]
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hγ (ε / 2) (half_pos hε)
      obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt ht_pos
      obtain ⟨M₂, hM₂⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨m, hmN, hm_gt⟩ := hbd N (max M₁ M₂)
      have hm_inv : 1 / ((k m : ℝ) + 1) < (t : ℝ) :=
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ ((le_max_left M₁ M₂).trans hm_gt.le))).trans_lt hM₁
      have hm_eps : 1 / ((k m : ℝ) + 1) < ε / 2 :=
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ ((le_max_right M₁ M₂).trans hm_gt.le))).trans_lt hM₂
      have hu_norm : ‖dppCurve (k m + 1) t‖ < ε / 2 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [dppCurve_apply, dppCurveFun_apply_zero, dppCurveFun_apply_one, Real.norm_eq_abs]
        have h1 : 1 ≤ t.1 * ((k m : ℝ) + 1) := (div_le_iff₀ (by positivity)).mp hm_inv.le
        have h0_eq : max 0 (1 - |2 * ((k m + 1 : ℕ) : ℝ) * t.1 - 1|) = 0 := by
          push_cast; rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
        rw [h0_eq, abs_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (abs_nonneg _),
          abs_of_nonneg (div_nonneg (le_min t.2.1 zero_le_one) (by positivity))]
        push_cast
        exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans_lt
          (by simpa [one_div] using hm_eps)
      have hdist : ‖u m t - γ t‖ < ε / 2 :=
        (ContinuousMap.norm_coe_le_norm (u m - γ) t).trans_lt
          (by simpa [dist_eq_norm] using hN m hmN)
      rw [← hk m] at hdist
      calc ‖γ t‖ = ‖dppCurve (k m + 1) t - (dppCurve (k m + 1) t - γ t)‖ := by abel_nf
        _ ≤ ‖dppCurve (k m + 1) t‖ + ‖dppCurve (k m + 1) t - γ t‖ := norm_sub_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add hu_norm.le hdist.le
        _ = ε := add_halves ε
    have hγ_eq0 : γ = 0 := eq_at_left_of_eq_pos zero_lt_two fun t ht ↦ hγ_pos t ht
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hγ (1 / 2) (by norm_num)
    have hdistN := hN N le_rfl; rw [← hk N, hγ_eq0, dist_zero_right] at hdistN
    let t₀ : Set.Icc (0 : ℝ) 2 := ⟨1 / (2 * ((k N : ℝ) + 1)),
      ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩⟩
    have hnorm_ge : 1 ≤ ‖dppCurve (k N + 1) t₀‖ := by
      have hcoord : (dppCurve (k N + 1) t₀) 0 = 1 := by
        simp only [dppCurve_apply, dppCurveFun_apply_zero]; push_cast
        have hprod : 2 * ((k N : ℝ) + 1) * (1 / (2 * ((k N : ℝ) + 1))) = 1 := by field_simp
        rw [hprod, sub_self, abs_zero, sub_zero, max_eq_right zero_le_one]
      calc (1 : ℝ) = ‖(dppCurve (k N + 1) t₀) 0‖ := by rw [hcoord, norm_one]
        _ ≤ ‖dppCurve (k N + 1) t₀‖ := PiLp.norm_apply_le _ 0
    linarith [ContinuousMap.norm_coe_le_norm (dppCurve (k N + 1)) t₀]

private theorem tsum_half_pow_add_one : (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1)) = 1 := by
  simp only [one_div]
  rw [ENNReal.tsum_geometric_add_one,
    show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ from by
      rw [← ENNReal.inv_two_add_inv_two,
        ENNReal.add_sub_cancel_right (ENNReal.inv_ne_top.mpr two_ne_zero)],
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private noncomputable def dppPlanMeasure : Measure (PathSpace 0 2 2) :=
  Measure.sum fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1) • Measure.dirac (dppCurve (n + 1))

private theorem isProbabilityMeasure_dppPlanMeasure : IsProbabilityMeasure dppPlanMeasure :=
  ⟨by rw [dppPlanMeasure, Measure.sum_apply _ MeasurableSet.univ]
      simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, tsum_half_pow_add_one]⟩

/-- The multiagent plan $\boldsymbol{\eta}^* = \sum_{n=0}^{\infty} 2^{-(n+1)} \delta_{\gamma_{n+1}}$
on $\Gamma_{[0, 2]}$ for the second counterexample. -/
noncomputable def dppPlan : ProbabilityMeasure (PathSpace 0 2 2) :=
  ⟨dppPlanMeasure, isProbabilityMeasure_dppPlanMeasure⟩

theorem dppPlan_toMeasure :
    (dppPlan : Measure (PathSpace 0 2 2)) =
      Measure.sum fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1) • Measure.dirac (dppCurve (n + 1)) := by rfl

private theorem evalPushforward_dppPlan_toMeasure (t : Set.Icc (0 : ℝ) 2) :
    ((evalPushforward 0 2 t dppPlan : ProbabilityMeasure (Euc 2)) : Measure (Euc 2)) =
      Measure.sum fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1) • Measure.dirac (dppCurve (n + 1) t) := by
  rw [evalPushforward_toMeasure, dppPlan_toMeasure,
    Measure.map_sum (measurable_evalMap 0 2 2 t).aemeasurable]
  congr 1; funext n
  rw [Measure.map_smul _ (measurable_evalMap 0 2 2 t).aemeasurable, Measure.map_dirac,
    evalMap_apply]

private theorem hasFiniteMoment_evalPushforward_dppPlan (t : Set.Icc (0 : ℝ) 2) :
    TauCeti.HasFiniteMoment 2
      ((evalPushforward 0 2 t dppPlan : ProbabilityMeasure (Euc 2)) : Measure (Euc 2)) := by
  refine hasFiniteMoment_of_norm_ae_le _ ?_
  rw [evalPushforward_dppPlan_toMeasure, ae_iff]
  change (Measure.sum fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1) • Measure.dirac (dppCurve (n + 1) t))
      {a : Euc 2 | ‖a‖ ≤ 2}ᶜ = 0
  rw [Measure.sum_apply _ (measurableSet_le measurable_norm measurable_const).compl]
  refine tsum_eq_zero_iff.mpr fun n ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _
    (measurableSet_le measurable_norm measurable_const).compl]
  have hnorm : ‖dppCurve (n + 1) t‖ ≤ 2 :=
    (ContinuousMap.norm_coe_le_norm (dppCurve (n + 1)) t).trans (norm_dppCurve_le (Nat.succ_pos n))
  simp [hnorm]

private theorem evalPushforward_dppPlan_singleton {t : Set.Icc (0 : ℝ) 2} (ht : 0 < (t : ℝ))
    (n : ℕ) :
    ((evalPushforward 0 2 t dppPlan : ProbabilityMeasure (Euc 2)) : Measure (Euc 2))
        {dppCurve (n + 1) t} = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
  rw [evalPushforward_dppPlan_toMeasure, Measure.sum_apply _ (measurableSet_singleton _)]
  have hterm : ∀ m : ℕ, ((1 / 2 : ℝ≥0∞) ^ (m + 1) • Measure.dirac (dppCurve (m + 1) t))
      {dppCurve (n + 1) t} = if m = n then (1 / 2 : ℝ≥0∞) ^ (n + 1) else 0 := fun m ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hmn : m = n
    · subst hmn; simp
    · have hne : dppCurve (m + 1) t ≠ dppCurve (n + 1) t := fun heq ↦ hmn <| by
        have h1 := congr_arg (fun v : Euc 2 ↦ v 1) heq
        simp only [dppCurve_apply, dppCurveFun_apply_one] at h1
        exact dppCurve_one_injective ht h1
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hmn h)), Set.indicator_of_notMem hne, mul_zero]
  simp_rw [hterm]; exact tsum_ite_eq n (fun _ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1))

/-- Dynamics multifunction $F$ for the second counterexample on $[0, 2] \times \mathbb{R}^2$. -/
noncomputable def dppExampleF :
    Set.Icc (0 : ℝ) 2 → EuclideanSpace ℝ (Fin 2) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)) :=
  fun t x θ ↦ {v | (θ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) =
      evalPushforward 0 2 t dppPlan ∧
    ∃ n : ℕ, 1 ≤ n ∧ x = dppCurve n t ∧ v = dppCurveDeriv n t.1}

theorem dppExampleF_def :
    dppExampleF = fun (t : Set.Icc (0 : ℝ) 2) (x : EuclideanSpace ℝ (Fin 2))
        (θ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))) ↦
      {v | (θ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) =
          evalPushforward 0 2 t dppPlan ∧
        ∃ n : ℕ, 1 ≤ n ∧ x = dppCurve n t ∧ v = dppCurveDeriv n t.1} := by rfl

@[simp] theorem mem_dppExampleF_iff (t : Set.Icc (0 : ℝ) 2) (x : EuclideanSpace ℝ (Fin 2))
    (θ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ dppExampleF t x θ ↔
      (θ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) = evalPushforward 0 2 t dppPlan ∧
        ∃ n : ℕ, 1 ≤ n ∧ x = dppCurve n t ∧ v = dppCurveDeriv n t.1 := by rfl

private theorem tendsto_restrictCurve_dppCurve_zero {a' b' : ℝ} (ha_pos : 0 < a')
    (ha : 0 ≤ a') (hb' : b' ≤ 2) :
    Tendsto (fun n : ℕ ↦ restrictCurve ha hb' (dppCurve (n + 1))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt ha_pos
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hε
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ : 1 / ((n : ℝ) + 1) < a' :=
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ ((le_max_left N₁ N₂).trans hn))).trans_lt hN₁
  have hn₂ : 1 / ((n : ℝ) + 1) < ε :=
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ ((le_max_right N₁ N₂).trans hn))).trans_lt hN₂
  have hle : dist (restrictCurve ha hb' (dppCurve (n + 1))) 0 ≤ 1 / ((n : ℝ) + 1) := by
    rw [ContinuousMap.dist_le (by positivity)]; intro t
    rw [ContinuousMap.zero_apply, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [restrictCurve_apply, dppCurve_apply, dppCurveFun_apply_zero, dppCurveFun_apply_one,
      Real.norm_eq_abs]
    have h1 : 1 ≤ t.1 * ((n : ℝ) + 1) := (div_le_iff₀ (by positivity)).mp (hn₁.le.trans t.2.1)
    have h0_eq : max 0 (1 - |2 * ((n + 1 : ℕ) : ℝ) * t.1 - 1|) = 0 := by
      push_cast; rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
    rw [h0_eq, abs_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (abs_nonneg _),
      abs_of_nonneg (div_nonneg (le_min (ha.trans t.2.1) zero_le_one) (by positivity))]
    push_cast; exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  exact hle.trans_lt hn₂

private theorem trajectorySolutions_dppExampleF_pos_lt {a' b' : ℝ} (ha_pos : 0 < a')
    (ha : 0 ≤ a') (hab' : a' < b') (hb' : b' ≤ 2)
    (θ : Set.Icc a' b' → TauCeti.WassersteinSpace 2 (Euc 2)) (x : Euc 2) {γ : PathSpace a' b' 2}
    (hγ : γ ∈ trajectorySolutions a' b' hab'.le (restrictDynamics ha hb' dppExampleF) θ x) :
    ∃ n : ℕ, γ = restrictCurve ha hb' (dppCurve (n + 1)) := by
  let S_pos : Set (PathSpace a' b' 2) :=
    Set.insert 0 (Set.range fun n : ℕ ↦ restrictCurve ha hb' (dppCurve (n + 1)))
  rcases (mem_trajectorySolutions_iff a' b' hab'.le _ _ _ γ).mp hγ with ⟨_, _, hF⟩
  have hall := forall_eval_mem_of_ae_mem_compact hab'
    (tendsto_restrictCurve_dppCurve_zero ha_pos ha hb').isCompact_insert_range γ <| by
      filter_upwards [hF] with t ht htIcc
      have hmem := ht htIcc; simp only [restrictDynamics_apply, mem_dppExampleF_iff] at hmem
      rcases hmem.2 with ⟨m, hm, hx_eq, _⟩
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm) with ⟨n, rfl⟩
      exact ⟨restrictCurve ha hb' (dppCurve (n + 1)), Or.inr ⟨n, rfl⟩,
        by rw [restrictCurve_apply]; exact hx_eq⟩
  let ρ : ℝ → ℝ := fun t ↦ extendCurve a' b' hab'.le γ t 1 / min t 1
  have hmin_pos : ∀ t ∈ Set.Icc a' b', 0 < min t 1 := fun t ht ↦
    lt_min (ha_pos.trans_le ht.1) zero_lt_one
  have hρ_cont : ContinuousOn ρ (Set.Icc a' b') :=
    ((EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).continuous.comp
      (continuous_extendCurve a' b' hab'.le γ)).continuousOn.div
      (continuous_id.min continuous_const).continuousOn fun t ht ↦ (hmin_pos t ht).ne'
  have hρ_val : ∀ t ∈ Set.Icc a' b', ρ t = 0 ∨ ∃ n : ℕ, ρ t = 1 / ((n : ℝ) + 1) := fun t ht ↦ by
    rcases hall ⟨t, ht⟩ with ⟨γ₀, hγ₀S, hγt⟩
    dsimp only [ρ]; rw [extendCurve_of_mem a' b' hab'.le γ ht, hγt]
    rcases hγ₀S with rfl | ⟨n, rfl⟩
    · left; simp
    · right; refine ⟨n, ?_⟩
      simp only [restrictCurve_apply, dppCurve_apply, dppCurveFun_apply_one]
      push_cast; field_simp [(hmin_pos t ht).ne']
  have hconst := constant_of_continuous_mem_recip_zero isPreconnected_Icc hρ_cont hρ_val
  have ha_mem : a' ∈ Set.Icc a' b' := ⟨le_rfl, hab'.le⟩
  rcases hρ_val a' ha_mem with hzero | ⟨n, hn⟩
  · exfalso
    have hγ_zero : ∀ t : Set.Icc a' b', γ t = 0 := fun t ↦ by
      have ht0 := (hconst t.1 t.2 a' ha_mem).trans hzero
      rcases hall t with ⟨γ₀, hγ₀S, hγt⟩
      rcases hγ₀S with rfl | ⟨n, rfl⟩
      · exact hγt
      · exfalso
        have hval : ρ t.1 = 1 / ((n : ℝ) + 1) := by
          dsimp only [ρ]
          rw [extendCurve_coe, hγt, restrictCurve_apply, dppCurve_apply, dppCurveFun_apply_one]
          push_cast; field_simp [(hmin_pos t.1 t.2).ne']
        rw [hval] at ht0; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hnull : volume.restrict (Set.Icc a' b') (Set.Icc a' b') = 0 := by
      refine nonpos_iff_eq_zero.mp ((measure_mono fun t ht ↦ ?_).trans (ae_iff.mp hF).le)
      intro hforall
      have hmem := hforall ht; simp only [restrictDynamics_apply, mem_dppExampleF_iff] at hmem
      rcases hmem.2 with ⟨m, hm, hx_eq, _⟩; rw [hγ_zero ⟨t, ht⟩] at hx_eq
      have h1 := congr_arg (fun v : Euc 2 ↦ v 1) hx_eq
      simp only [PiLp.zero_apply, dppCurve_apply, dppCurveFun_apply_one] at h1
      linarith [div_pos (hmin_pos t ht) (Nat.cast_pos.mpr hm)]
    rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc] at hnull
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab')).ne' hnull
  · refine ⟨n, ContinuousMap.ext fun t ↦ ?_⟩
    have hρt := (hconst t.1 t.2 a' ha_mem).trans hn
    rcases hall t with ⟨γ₀, hγ₀S, hγt⟩
    rcases hγ₀S with rfl | ⟨m, rfl⟩
    · have h0 : ρ t.1 = 0 := by simp [ρ, hγt]
      rw [h0] at hρt; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · have hdist : ρ t.1 = 1 / ((m : ℝ) + 1) := by
        dsimp only [ρ]
        rw [extendCurve_coe, hγt, restrictCurve_apply, dppCurve_apply, dppCurveFun_apply_one]
        push_cast; field_simp [(hmin_pos t.1 t.2).ne']
      rw [hdist] at hρt
      have hmn : m = n := by
        have hne1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hne2 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne1, hne2] at hρt; exact_mod_cast (by linarith : (m : ℝ) = n)
      subst hmn; exact hγt

private theorem trajectorySolutions_dppExampleF_zero_lt {b' : ℝ} (hb'_pos : 0 < b') (hb' : b' ≤ 2)
    (θ : Set.Icc (0 : ℝ) b' → TauCeti.WassersteinSpace 2 (Euc 2)) (x : Euc 2) {γ : PathSpace 0 b' 2}
    (hγ : γ ∈ trajectorySolutions 0 b' hb'_pos.le
      (restrictDynamics (le_refl 0) hb' dppExampleF) θ x) :
    ∃ n : ℕ, γ = restrictCurve (le_refl 0) hb' (dppCurve (n + 1)) := by
  let δ : ℕ → ℝ := fun k ↦ b' / ((k : ℝ) + 2)
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
  have hδ_lt : ∀ k : ℕ, δ k < b' := fun k ↦ div_lt_self hb'_pos (by linarith)
  have hres_ex : ∀ k : ℕ, ∃ n : ℕ,
      restrictCurve (hδ_pos k).le (le_refl b') γ =
        restrictCurve (hδ_pos k).le hb' (dppCurve (n + 1)) := fun k ↦ by
    have hmem := restrictCurve_mem_trajectorySolutions (hδ_pos k).le (hδ_lt k).le (le_refl b') hγ
    rw [restrictDynamics_restrictDynamics] at hmem
    exact trajectorySolutions_dppExampleF_pos_lt (hδ_pos k) (hδ_pos k).le (hδ_lt k) hb' _ _ hmem
  choose n_seq hn_seq using hres_ex
  have hn_const : ∀ k : ℕ, n_seq k = n_seq 0 := fun k ↦ by
    have hb_k := congr_arg (fun f : PathSpace (δ k) b' 2 ↦
      (f ⟨b', Set.right_mem_Icc.mpr (hδ_lt k).le⟩) 1) (hn_seq k)
    have hb_0 := congr_arg (fun f : PathSpace (δ 0) b' 2 ↦
      (f ⟨b', Set.right_mem_Icc.mpr (hδ_lt 0).le⟩) 1) (hn_seq 0)
    simp only [restrictCurve_apply, dppCurve_apply, dppCurveFun_apply_one] at hb_k hb_0
    exact dppCurve_one_injective hb'_pos (hb_k.symm.trans hb_0)
  refine ⟨n_seq 0, eq_at_left_of_eq_pos hb'_pos fun t ht ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < t.1 / b' from div_pos ht hb'_pos)
  have hδ_le : δ k ≤ t.1 := by
    have h1 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hδ_lt_t : δ k < t.1 := by
      dsimp only [δ]; rw [div_eq_inv_mul, ← one_div]
      exact (lt_div_iff₀ hb'_pos).mp (h1.trans_lt hk)
    exact hδ_lt_t.le
  have hpt := congr_arg (fun f : PathSpace (δ k) b' 2 ↦ f ⟨t.1, hδ_le, t.2.2⟩) (hn_seq k)
  simp only [restrictCurve_apply, hn_const k] at hpt
  rw [restrictCurve_apply]; exact hpt

private theorem dppCurve_mem_trajectorySolutions
    (θ : Set.Icc (0 : ℝ) 2 → TauCeti.WassersteinSpace 2 (Euc 2))
    (hae_θ : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 2), ∀ ht : t ∈ Set.Icc (0 : ℝ) 2,
      (θ ⟨t, ht⟩ : ProbabilityMeasure (Euc 2)) = evalPushforward 0 2 ⟨t, ht⟩ dppPlan)
    (n : ℕ) : dppCurve (n + 1) ∈ trajectorySolutions 0 2 zero_le_two dppExampleF θ 0 := by
  rw [mem_trajectorySolutions_iff]
  have hAC : AbsolutelyContinuousOnInterval
      (extendCurve 0 2 zero_le_two (dppCurve (n + 1))) 0 2 :=
    (lipschitzWith_dppCurveFun (n + 1)).lipschitzOnWith.absolutelyContinuousOnInterval.congr
      fun s hs ↦ by
        rw [Set.uIcc_of_le zero_le_two] at hs
        rw [extendCurve_of_mem 0 2 zero_le_two _ hs, dppCurve_apply]
  refine ⟨hAC, dppCurve_zero (n + 1), ?_⟩
  let E : Set ℝ := {0, 1 / (2 * ((n + 1 : ℕ) : ℝ)), 1 / ((n + 1 : ℕ) : ℝ), 1, 2}
  have hE_fin : E.Finite := by simp [E]
  have hae_E : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 2), t ∉ E := ae_iff.mpr <| by
    simpa [Measure.restrict_apply hE_fin.measurableSet] using
      (hE_fin.subset Set.inter_subset_left).measure_zero volume
  filter_upwards [hae_E, hae_θ, self_mem_ae_restrict measurableSet_Icc] with t htE htθ htIcc ht
  rw [derivEval_eq_of_hasDerivWithinAt zero_lt_two ⟨t, ht⟩ (dppCurve (n + 1))
    (hasDerivAt_extendCurve_dppCurve (Nat.succ_pos n) ⟨htIcc, htE⟩).hasDerivWithinAt]
  exact (mem_dppExampleF_iff ⟨t, ht⟩ _ _ _).mpr ⟨htθ ht, n + 1, Nat.succ_pos n, rfl, rfl⟩

/-- **Counterexample existence**: the plan `dppPlan` belongs to $\boldsymbol{S}_{[0, 2]}(\delta_0)$
for the dynamics `dppExampleF`. -/
theorem dppPlan_mem_liftedSolutions :
    dppPlan ∈ liftedSolutions 0 2 zero_le_two dppExampleF
      (TauCeti.WassersteinSpace.mk (diracProba (0 : EuclideanSpace ℝ (Fin 2)))
        (TauCeti.hasFiniteMoment_dirac 2 (0 : EuclideanSpace ℝ (Fin 2)))) := by
  rw [mem_liftedSolutions_iff]
  refine ⟨hasFiniteMoment_evalPushforward_dppPlan, ?_, ?_⟩
  · have hcoe : ((TauCeti.WassersteinSpace.mk (diracProba (0 : Euc 2))
        (TauCeti.hasFiniteMoment_dirac 2 (0 : Euc 2)) :
        TauCeti.WassersteinSpace 2 (Euc 2)) : ProbabilityMeasure (Euc 2)) = diracProba 0 :=
      TauCeti.WassersteinSpace.coe_mk _ _
    rw [hcoe]
    apply ProbabilityMeasure.toMeasure_injective; rw [evalPushforward_dppPlan_toMeasure]
    change Measure.sum _ = Measure.dirac (0 : Euc 2)
    ext s hs; rw [Measure.sum_apply _ hs]
    simp only [dppCurve_zero, smul_apply, smul_eq_mul, ENNReal.tsum_mul_right,
      tsum_half_pow_add_one, one_mul]
  · let θ : Set.Icc (0 : ℝ) 2 → TauCeti.WassersteinSpace 2 (Euc 2) := fun t ↦
      TauCeti.WassersteinSpace.mk (evalPushforward 0 2 t dppPlan)
        (hasFiniteMoment_evalPushforward_dppPlan t)
    let G_closed : Set (Euc 2 × PathSpace 0 2 2) :=
      {(0 : Euc 2)} ×ˢ Set.range (fun n : ℕ ↦ dppCurve (n + 1))
    have hG_closed : IsClosed G_closed := isClosed_singleton.prod isClosed_range_dppCurve
    let φ : PathSpace 0 2 2 → Euc 2 × PathSpace 0 2 2 :=
      fun γ ↦ (evalMap 0 2 2 ⟨0, Set.left_mem_Icc.mpr zero_le_two⟩ γ, γ)
    have hφ_cont : Continuous φ :=
      (continuous_evalMap 0 2 2 ⟨0, Set.left_mem_Icc.mpr zero_le_two⟩).prodMk continuous_id
    have hG_meas : MeasurableSet G_closed := hG_closed.measurableSet
    have hae_G : ∀ᵐ p ∂((dppPlan : Measure (PathSpace 0 2 2)).map φ), p ∈ G_closed := by
      refine (ae_map_iff (p := (· ∈ G_closed)) hφ_cont.measurable.aemeasurable hG_meas).mpr
        (ae_iff.mpr ?_)
      change (dppPlan : Measure (PathSpace 0 2 2)) (φ ⁻¹' G_closed)ᶜ = 0
      rw [dppPlan_toMeasure, Measure.sum_apply _ (hG_meas.preimage hφ_cont.measurable).compl]
      refine tsum_eq_zero_iff.mpr fun n ↦ ?_
      rw [smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (hG_meas.preimage hφ_cont.measurable).compl]
      have hmem : φ (dppCurve (n + 1)) ∈ G_closed := ⟨by simp [φ, dppCurve_zero], ⟨n, rfl⟩⟩
      simp [hmem]
    refine (Measure.support_subset_of_isClosed hG_closed hae_G).trans ?_
    rintro ⟨x, γ⟩ ⟨hx0, n, rfl⟩
    dsimp only at hx0; rw [Set.mem_singleton_iff] at hx0; subst hx0
    rw [Set.mem_ofPred_eq]
    exact dppCurve_mem_trajectorySolutions θ
      (Filter.Eventually.of_forall fun t ht ↦ TauCeti.WassersteinSpace.coe_mk _ _) n

/-- Even on the full interval $[0, 2]$, `dppExampleF` has a closed trajectory solution graph
(showing the failure of Theorem 4.3 comes genuinely from subinterval graph failure on $[1, 2]$). -/
theorem hasClosedSolutionGraph_dppExampleF :
    HasClosedSolutionGraph 0 2 zero_le_two dppExampleF := by
  rw [hasClosedSolutionGraph_iff]; intro θ _hθ
  let B : Set ℝ := {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 2,
    (θ ⟨t, ht⟩ : ProbabilityMeasure (Euc 2)) ≠ evalPushforward 0 2 ⟨t, ht⟩ dppPlan}
  by_cases hB : volume.restrict (Set.Icc (0 : ℝ) 2) B = 0
  · have hset : {t : ℝ | ¬ t ∉ B} = B := by ext t; exact not_not
    have hae_B : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 2), t ∉ B := by
      rw [ae_iff, hset]; exact hB
    have hae_θ : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 2), ∀ ht : t ∈ Set.Icc (0 : ℝ) 2,
        (θ ⟨t, ht⟩ : ProbabilityMeasure (Euc 2)) = evalPushforward 0 2 ⟨t, ht⟩ dppPlan := by
      filter_upwards [hae_B] with t ht htIcc
      by_contra hne; exact ht ⟨htIcc, hne⟩
    have heq : {p : Euc 2 × PathSpace 0 2 2 |
        p.2 ∈ trajectorySolutions 0 2 zero_le_two dppExampleF θ p.1} =
        {(0 : Euc 2)} ×ˢ Set.range (fun n : ℕ ↦ dppCurve (n + 1)) := by
      ext ⟨x, γ⟩; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff]
      refine ⟨fun hγ ↦ ?_, ?_⟩
      · have hinit := ((mem_trajectorySolutions_iff 0 2 zero_le_two dppExampleF θ x γ).mp hγ).2.1
        obtain ⟨n, hn⟩ := trajectorySolutions_dppExampleF_zero_lt zero_lt_two (le_refl 2) θ x
          (by simpa [restrictDynamics_id] using hγ)
        rw [restrictCurve_id] at hn; rw [hn, dppCurve_zero] at hinit; exact ⟨hinit.symm, n, hn.symm⟩
      · rintro ⟨rfl, n, rfl⟩; exact dppCurve_mem_trajectorySolutions θ hae_θ n
    rw [heq]; exact isClosed_singleton.prod isClosed_range_dppCurve
  · have heq : {p : Euc 2 × PathSpace 0 2 2 |
        p.2 ∈ trajectorySolutions 0 2 zero_le_two dppExampleF θ p.1} = ∅ := by
      ext ⟨x, γ⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro hγ
      rcases (mem_trajectorySolutions_iff 0 2 zero_le_two dppExampleF θ x γ).mp hγ with ⟨_, _, hF⟩
      have hsub : B ⊆ {t : ℝ | ¬ ∀ ht : t ∈ Set.Icc (0 : ℝ) 2,
          derivEval 0 2 zero_le_two ⟨t, ht⟩ γ ∈
            dppExampleF ⟨t, ht⟩ (γ ⟨t, ht⟩) (θ ⟨t, ht⟩)} := fun t ⟨ht, hne⟩ hforall ↦
        hne ((mem_dppExampleF_iff ⟨t, ht⟩ _ _ _).mp (hforall ht)).1
      exact hB (nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (ae_iff.mp hF).le))
    rw [heq]; exact isClosed_empty

private theorem evalPushforward_eq_dppPlan_of_mem_liftedSolutions {a' b' : ℝ}
    (ha : 0 ≤ a') (hab' : a' < b') (hb' : b' ≤ 2) {μ' : TauCeti.WassersteinSpace 2 (Euc 2)}
    {η : ProbabilityMeasure (PathSpace a' b' 2)}
    (hη : η ∈ liftedSolutions a' b' hab'.le (restrictDynamics ha hb' dppExampleF) μ') :
    ∀ t : Set.Icc a' b',
      evalPushforward a' b' t η =
        evalPushforward 0 2 ⟨t.1, ha.trans t.2.1, t.2.2.trans hb'⟩ dppPlan := by
  obtain ⟨γ, hγ⟩ := (liftedSolutions_subset_ae hη
    (hasFiniteMoment_evalPushforward_of_mem_liftedSolutions hη)).exists
  rcases (mem_trajectorySolutions_iff a' b' hab'.le _ _ _ γ).mp hγ with ⟨_, _, hF⟩
  have hA : IsClosed {t : Set.Icc a' b' | evalPushforward a' b' t η =
      evalPushforward 0 2 ⟨t.1, ha.trans t.2.1, t.2.2.trans hb'⟩ dppPlan} :=
    isClosed_eq (continuous_evalPushforward_time a' b' η)
      ((continuous_evalPushforward_time 0 2 dppPlan).comp
        (Continuous.subtype_mk continuous_subtype_val _))
  exact forall_Icc_of_isClosed_ae hab' hA <| by
    filter_upwards [hF] with t ht htIcc
    have hmem := ht htIcc
    simp only [restrictDynamics_apply, mem_dppExampleF_iff, TauCeti.WassersteinSpace.coe_mk] at hmem
    exact hmem.1

private theorem dpp_atom_mass {a' b' : ℝ} (ha : 0 ≤ a') (hab' : a' < b') (hb' : b' ≤ 2)
    {μ' : TauCeti.WassersteinSpace 2 (Euc 2)} {η : ProbabilityMeasure (PathSpace a' b' 2)}
    (hη : η ∈ liftedSolutions a' b' hab'.le (restrictDynamics ha hb' dppExampleF) μ')
    (h_ae_sub : ∀ᵐ γ ∂(η : Measure (PathSpace a' b' 2)),
      ∃ n : ℕ, γ = restrictCurve ha hb' (dppCurve (n + 1)))
    (t₀ : Set.Icc a' b') (ht₀ : 0 < (t₀ : ℝ)) (n : ℕ) :
    (η : Measure (PathSpace a' b' 2)) {restrictCurve ha hb' (dppCurve (n + 1))} =
      (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
  have hep := evalPushforward_eq_dppPlan_of_mem_liftedSolutions ha hab' hb' hη
  let E_n : Set (PathSpace a' b' 2) :=
    evalMap a' b' 2 t₀ ⁻¹' {restrictCurve ha hb' (dppCurve (n + 1)) t₀}
  have hE_eq : (η : Measure (PathSpace a' b' 2)) E_n =
      (η : Measure (PathSpace a' b' 2)) {restrictCurve ha hb' (dppCurve (n + 1))} := by
    refine measure_congr ?_; filter_upwards [h_ae_sub] with γ ⟨m, hm⟩
    constructor
    · intro hγE; rw [hm] at hγE ⊢
      simp only [E_n, Set.mem_preimage, evalMap_apply, Set.mem_singleton_iff,
        restrictCurve_apply] at hγE
      have h1 := congr_arg (fun v : Euc 2 ↦ v 1) hγE
      simp only [dppCurve_apply, dppCurveFun_apply_one] at h1
      rw [dppCurve_one_injective ht₀ h1]; exact Set.mem_singleton _
    · intro hγ_eq; rw [Set.mem_singleton_iff.mp hγ_eq]; simp [E_n]
  have hE_mass : (η : Measure (PathSpace a' b' 2)) E_n = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
    rw [← Measure.map_apply (measurable_evalMap a' b' 2 t₀) (measurableSet_singleton _),
      ← evalPushforward_toMeasure, hep t₀]
    simpa [restrictCurve_apply] using
      evalPushforward_dppPlan_singleton (t := ⟨t₀.1, ha.trans t₀.2.1, t₀.2.2.trans hb'⟩) ht₀ n
  exact hE_eq.symm.trans hE_mass

private theorem liftedSolutions_dppExampleF_pos_lt_eq_empty {a' b' : ℝ} (ha_pos : 0 < a')
    (ha : 0 ≤ a') (hab' : a' < b') (hb' : b' ≤ 2) (μ' : TauCeti.WassersteinSpace 2 (Euc 2)) :
    liftedSolutions a' b' hab'.le (restrictDynamics ha hb' dppExampleF) μ' = ∅ := by
  ext η; simp only [Set.mem_empty_iff_false, iff_false]; intro hη
  let γ_sub : ℕ → PathSpace a' b' 2 := fun n ↦ restrictCurve ha hb' (dppCurve (n + 1))
  have h_ae_sub : ∀ᵐ γ ∂(η : Measure (PathSpace a' b' 2)), ∃ n : ℕ, γ = γ_sub n :=
    (liftedSolutions_subset_ae hη
      (hasFiniteMoment_evalPushforward_of_mem_liftedSolutions hη)).mono fun γ hγ ↦
      trajectorySolutions_dppExampleF_pos_lt ha_pos ha hab' hb' _ _ hγ
  let φ : PathSpace a' b' 2 → Euc 2 × PathSpace a' b' 2 :=
    fun γ ↦ (evalMap a' b' 2 ⟨a', Set.left_mem_Icc.mpr hab'.le⟩ γ, γ)
  have hsupp0 : ((0 : Euc 2), (0 : PathSpace a' b' 2)) ∈
      Measure.support ((η : Measure (PathSpace a' b' 2)).map φ) := by
    rw [Measure.mem_support_iff, Filter.frequently_smallSets]; intro U hU_nhds
    obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := mem_nhds_iff.mp hU_nhds
    have hφ_cont : Continuous φ :=
      (continuous_evalMap a' b' 2 ⟨a', Set.left_mem_Icc.mpr hab'.le⟩).prodMk continuous_id
    have hφ0 : φ 0 = ((0 : Euc 2), (0 : PathSpace a' b' 2)) := by
      simp [φ, evalMap_apply]
    have h_ev : Tendsto (fun n : ℕ ↦ φ (γ_sub n)) atTop
        (𝓝 ((0 : Euc 2), (0 : PathSpace a' b' 2))) := by
      rw [← hφ0]
      exact (hφ_cont.tendsto 0).comp (tendsto_restrictCurve_dppCurve_zero ha_pos ha hb')
    obtain ⟨n₀, hn₀⟩ := (h_ev.eventually (hV_open.mem_nhds hV_mem)).exists
    refine ⟨V, hV_sub, ?_⟩
    rw [Measure.map_apply hφ_cont.measurable hV_open.measurableSet]
    have h_pos : 0 < (η : Measure (PathSpace a' b' 2)) {γ_sub n₀} := by
      rw [dpp_atom_mass ha hab' hb' hη h_ae_sub ⟨a', Set.left_mem_Icc.mpr hab'.le⟩ ha_pos n₀]
      exact ENNReal.pow_pos (by norm_num) _
    exact lt_of_lt_of_le h_pos (measure_mono fun γ hγ_eq ↦ by
      rw [Set.mem_singleton_iff.mp hγ_eq]; exact hn₀)
  rcases (mem_liftedSolutions_iff a' b' hab'.le _ μ' η).mp hη with ⟨_, _, hsupp⟩
  obtain ⟨n, hn⟩ := trajectorySolutions_dppExampleF_pos_lt ha_pos ha hab' hb' _ _ (hsupp hsupp0)
  have hb_eq := congr_arg (fun f : PathSpace a' b' 2 ↦ (f ⟨b', Set.right_mem_Icc.mpr hab'.le⟩) 1) hn
  simp only [ContinuousMap.zero_apply, PiLp.zero_apply, restrictCurve_apply, dppCurve_apply,
    dppCurveFun_apply_one] at hb_eq
  linarith [div_pos (lt_min (ha_pos.trans hab') zero_lt_one)
    (by positivity : (0 : ℝ) < (n + 1 : ℕ))]

private theorem liftedSolutions_dppExampleF_zero_lt_subsingleton {b' : ℝ} (hb'_pos : 0 < b')
    (hb' : b' ≤ 2) (μ' : TauCeti.WassersteinSpace 2 (Euc 2))
    {η : ProbabilityMeasure (PathSpace 0 b' 2)}
    (hη : η ∈ liftedSolutions 0 b' hb'_pos.le (restrictDynamics (le_refl 0) hb' dppExampleF) μ') :
    η = restrictMeasure (le_refl 0) hb' dppPlan := by
  classical
  let γ_sub : ℕ → PathSpace 0 b' 2 := fun n ↦ restrictCurve (le_refl 0) hb' (dppCurve (n + 1))
  have h_ae_sub : ∀ᵐ γ ∂(η : Measure (PathSpace 0 b' 2)), ∃ n : ℕ, γ = γ_sub n :=
    (liftedSolutions_subset_ae hη
      (hasFiniteMoment_evalPushforward_of_mem_liftedSolutions hη)).mono fun γ hγ ↦
      trajectorySolutions_dppExampleF_zero_lt hb'_pos hb' _ _ hγ
  have hγ_sub_inj : Function.Injective γ_sub := fun m n hmn ↦ by
    have h1 := congr_arg (fun f : PathSpace 0 b' 2 ↦
      (f ⟨b', Set.right_mem_Icc.mpr hb'_pos.le⟩) 1) hmn
    simp only [γ_sub, restrictCurve_apply, dppCurve_apply, dppCurveFun_apply_one] at h1
    exact dppCurve_one_injective hb'_pos h1
  apply ProbabilityMeasure.toMeasure_injective; ext s hs
  let R : Set (PathSpace 0 b' 2) := Set.range γ_sub
  have hR_null : (η : Measure (PathSpace 0 b' 2)) Rᶜ = 0 := by
    rw [Set.compl_def, ← ae_iff]; exact h_ae_sub.mono fun γ ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩
  have hs_eq : (η : Measure (PathSpace 0 b' 2)) s = (η : Measure (PathSpace 0 b' 2)) (s ∩ R) := by
    have h1 := measure_inter_add_sdiff s (Set.countable_range γ_sub).measurableSet
      (μ := (η : Measure (PathSpace 0 b' 2)))
    have hsub : s \ R ⊆ Rᶜ := fun _ hx ↦ hx.2
    have h2 : (η : Measure (PathSpace 0 b' 2)) (s \ R) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono hsub).trans hR_null.le)
    rw [h2, add_zero] at h1; exact h1.symm
  have h_union : s ∩ R = ⋃ n : ℕ, if γ_sub n ∈ s then {γ_sub n} else ∅ := by
    ext γ; simp only [Set.mem_inter_iff, Set.mem_iUnion, R, Set.mem_range]; constructor
    · rintro ⟨hγs, n, rfl⟩; exact ⟨n, by simp [hγs]⟩
    · rintro ⟨n, hn⟩
      by_cases hns : γ_sub n ∈ s
      · simp only [hns, ↓reduceIte, Set.mem_singleton_iff] at hn; rw [hn]; exact ⟨hns, n, rfl⟩
      · simp only [hns, ↓reduceIte, Set.mem_empty_iff_false] at hn
  have h_disj : Pairwise fun m n ↦
      Disjoint (if γ_sub m ∈ s then ({γ_sub m} : Set _) else ∅)
        (if γ_sub n ∈ s then {γ_sub n} else ∅) := fun m n hmn ↦ by
    dsimp only; rw [Set.disjoint_left]; intro γ hm hn
    by_cases hms : γ_sub m ∈ s <;> by_cases hns : γ_sub n ∈ s <;>
      simp only [hms, hns, ↓reduceIte, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hm hn
    exact hmn (hγ_sub_inj (hm.symm.trans hn))
  rw [hs_eq, h_union, measure_iUnion h_disj (fun n ↦ by split_ifs <;> simp),
    restrictMeasure_toMeasure, Measure.map_apply (measurable_restrictCurve (le_refl 0) hb') hs,
    dppPlan_toMeasure, Measure.sum_apply _ ((measurable_restrictCurve (le_refl 0) hb') hs)]
  refine tsum_congr fun n ↦ ?_
  rw [smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ ((measurable_restrictCurve (le_refl 0) hb') hs)]
  have h_atom := dpp_atom_mass (le_refl 0) hb'_pos hb' hη h_ae_sub
    ⟨b', Set.right_mem_Icc.mpr hb'_pos.le⟩ hb'_pos n
  by_cases hns : γ_sub n ∈ s <;> simp [hns, h_atom, γ_sub]

private theorem dppExampleF_liftedSolutions_compact ⦃a' b' : ℝ⦄ (ha : 0 ≤ a') (hab' : a' ≤ b')
    (hb' : b' ≤ 2) (μ' : TauCeti.WassersteinSpace 2 (Euc 2)) :
    (∀ η ∈ liftedSolutions a' b' hab' (restrictDynamics ha hb' dppExampleF) μ',
      TauCeti.HasFiniteMoment 2 (η : Measure (PathSpace a' b' 2))) ∧
    IsCompact {w : TauCeti.WassersteinSpace 2 (PathSpace a' b' 2) |
      (w : ProbabilityMeasure (PathSpace a' b' 2)) ∈
        liftedSolutions a' b' hab' (restrictDynamics ha hb' dppExampleF) μ'} := by
  rcases eq_or_lt_of_le hab' with rfl | hab_lt
  · let c_const : Euc 2 → PathSpace a' a' 2 := fun x ↦ ContinuousMap.const (Set.Icc a' a') x
    have hc_isom : Isometry c_const := fun x y ↦ by
      rw [edist_dist, edist_dist]; congr 1
      exact le_antisymm ((ContinuousMap.dist_le dist_nonneg).mpr fun _ ↦ le_rfl)
        (ContinuousMap.dist_apply_le_dist (f := c_const x) (g := c_const y)
          ⟨a', Set.left_mem_Icc.mpr le_rfl⟩)
    have hη_eq : ∀ η ∈ liftedSolutions a' a' (le_refl a')
        (restrictDynamics ha hb' dppExampleF) μ',
        (η : Measure (PathSpace a' a' 2)) =
          ((μ' : ProbabilityMeasure (Euc 2)) : Measure (Euc 2)).map c_const := fun η hη ↦ by
      have hcomp : c_const ∘ evalMap a' a' 2 ⟨a', Set.left_mem_Icc.mpr (le_refl a')⟩ = id := by
        ext γ t i
        have ht : t = ⟨a', Set.left_mem_Icc.mpr (le_refl a')⟩ :=
          Subtype.ext (le_antisymm t.2.2 t.2.1)
        simp [c_const, evalMap_apply, ht]
      calc (η : Measure (PathSpace a' a' 2))
          = (η : Measure _).map (c_const ∘ evalMap a' a' 2 ⟨a', Set.left_mem_Icc.mpr le_rfl⟩) := by
            rw [hcomp, Measure.map_id]
        _ = ((η : Measure _).map (evalMap a' a' 2 ⟨a', Set.left_mem_Icc.mpr le_rfl⟩)).map
              c_const := by
            rw [← Measure.map_map hc_isom.continuous.measurable (measurable_evalMap a' a' 2 _)]
        _ = ((μ' : ProbabilityMeasure (Euc 2)) : Measure (Euc 2)).map c_const := by
            rw [← evalPushforward_toMeasure, evalPushforward_initial_of_mem_liftedSolutions hη]
    have hfin : ∀ η ∈ liftedSolutions a' a' (le_refl a')
        (restrictDynamics ha hb' dppExampleF) μ',
        TauCeti.HasFiniteMoment 2 (η : Measure (PathSpace a' a' 2)) := fun η hη ↦ by
      rw [hη_eq η hη, TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (c_const 0),
        lintegral_map (by fun_prop) hc_isom.continuous.measurable]
      simp only [ENNReal.toReal_ofNat, hc_isom.edist_eq]
      have hμ := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) 0 _).mp μ'.hasFiniteMoment
      simpa only [ENNReal.toReal_ofNat] using hμ
    have hsub : {w : TauCeti.WassersteinSpace 2 (PathSpace a' a' 2) |
        (w : ProbabilityMeasure (PathSpace a' a' 2)) ∈
          liftedSolutions a' a' (le_refl a')
            (restrictDynamics ha hb' dppExampleF) μ'}.Subsingleton := fun w₁ hw₁ w₂ hw₂ ↦
      TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
        rw [hη_eq w₁ hw₁, hη_eq w₂ hw₂]
    exact ⟨hfin, hsub.isCompact⟩
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hfin : ∀ η ∈ liftedSolutions 0 b' hab' (restrictDynamics (le_refl 0) hb' dppExampleF) μ',
          TauCeti.HasFiniteMoment 2 (η : Measure (PathSpace 0 b' 2)) := fun η hη ↦ by
        rw [liftedSolutions_dppExampleF_zero_lt_subsingleton hab_lt hb' μ' hη]
        refine hasFiniteMoment_of_norm_ae_le _ ?_
        rw [restrictMeasure_toMeasure, dppPlan_toMeasure, ae_iff]
        change (Measure.map (restrictCurve (le_refl 0) hb')
            (Measure.sum fun n : ℕ ↦
              (1 / 2 : ℝ≥0∞) ^ (n + 1) • Measure.dirac (dppCurve (n + 1))))
            {γ : PathSpace 0 b' 2 | ‖γ‖ ≤ 2}ᶜ = 0
        rw [Measure.map_apply (measurable_restrictCurve (le_refl 0) hb')
            (measurableSet_le measurable_norm measurable_const).compl,
          Measure.sum_apply _ ((measurableSet_le measurable_norm measurable_const).compl.preimage
            (measurable_restrictCurve (le_refl 0) hb'))]
        refine tsum_eq_zero_iff.mpr fun n ↦ ?_
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _
          ((measurableSet_le measurable_norm measurable_const).compl.preimage
            (measurable_restrictCurve (le_refl 0) hb'))]
        have hbd : ‖restrictCurve (le_refl 0) hb' (dppCurve (n + 1))‖ ≤ 2 :=
          (ContinuousMap.norm_le _ (by norm_num)).mpr fun t ↦ by
            rw [restrictCurve_apply]
            exact (ContinuousMap.norm_coe_le_norm (dppCurve (n + 1)) _).trans
              (norm_dppCurve_le (Nat.succ_pos n))
        simp [hbd]
      have hsub : {w : TauCeti.WassersteinSpace 2 (PathSpace 0 b' 2) |
          (w : ProbabilityMeasure (PathSpace 0 b' 2)) ∈
            liftedSolutions 0 b' hab'
              (restrictDynamics (le_refl 0) hb' dppExampleF) μ'}.Subsingleton :=
        fun w₁ hw₁ w₂ hw₂ ↦ TauCeti.WassersteinSpace.ext <|
          (liftedSolutions_dppExampleF_zero_lt_subsingleton hab_lt hb' μ' hw₁).trans
            (liftedSolutions_dppExampleF_zero_lt_subsingleton hab_lt hb' μ' hw₂).symm
      exact ⟨hfin, hsub.isCompact⟩
    · have hemp := liftedSolutions_dppExampleF_pos_lt_eq_empty ha_pos ha hab_lt hb' μ'
      refine ⟨fun η hη ↦ False.elim (by rw [hemp] at hη; exact hη), ?_⟩
      rw [show {w : TauCeti.WassersteinSpace 2 (PathSpace a' b' 2) |
          (w : ProbabilityMeasure (PathSpace a' b' 2)) ∈
            liftedSolutions a' b' hab' (restrictDynamics ha hb' dppExampleF) μ'} = ∅ from by
        ext w; simp [hemp]]
      exact isCompact_empty

/-- **Counterexample to literal Theorem 4.3 without `HasClosedSolutionGraphOnSubintervals`**:
There exist admissible data $(F, \psi, \phi, L, G, \mu)$ on $[0, 2]$ in $\mathbb{R}^2$ and an
admissible plan $\boldsymbol{\eta}^* \in \boldsymbol{S}_{[0, 2]}(\mu)$ such that
`HasClosedSolutionGraph 0 2 zero_le_two F` holds and for every subinterval
$[a', b'] \subseteq [0, 2]$ and every $\mu' \in \mathscr{P}_2(\mathbb{R}^2)$ the lifted solution
set $\boldsymbol{S}_{[a', b']}(\mu')$ has finite second moments and is $W_2$-compact, yet at
$s = 1$:
1. the Dynamic Programming equation fails ($V_2(0, \mu) = 0 \neq \top$),
2. monotonicity of $s \mapsto \ell_{\boldsymbol{\eta}^*}(s)$ fails on $[1, 2]$
   ($\top \not\le 0$), and
3. $V_2(0, \mu) = \mathscr{E}_{\psi,\phi}(\boldsymbol{\eta}^*)$ holds even though
   $s \mapsto \ell_{\boldsymbol{\eta}^*}(s)$ is not constant on $[0, 2]$. -/
theorem counterexample_thm_dpp_without_closed_graph :
    ∃ (F : Set.Icc (0 : ℝ) 2 → EuclideanSpace ℝ (Fin 2) →
        TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)))
      (ψ phi : ℝ → ℝ≥0∞)
      (L : Set.Icc (0 : ℝ) 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞)
      (G : EuclideanSpace ℝ (Fin 2) × ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞)
      (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)))
      (η : ProbabilityMeasure (PathSpace 0 2 2))
      (hη : η ∈ liftedSolutions 0 2 zero_le_two F μ),
      IsAdmissibleWeight ψ ∧ IsAdmissibleWeight phi ∧
      IsAdmissibleRunningCost 0 2 2 L ∧ IsAdmissibleFinalCost 2 G ∧
      HasClosedSolutionGraph 0 2 zero_le_two F ∧
      (∀ ⦃a' b' : ℝ⦄ (ha : 0 ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ 2)
        (μ' : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))),
        (∀ η' ∈ liftedSolutions a' b' hab' (restrictDynamics ha hb' F) μ',
          TauCeti.HasFiniteMoment 2 (η' : Measure (PathSpace a' b' 2))) ∧
        IsCompact {w : TauCeti.WassersteinSpace 2 (PathSpace a' b' 2) |
          (w : ProbabilityMeasure (PathSpace a' b' 2)) ∈
            liftedSolutions a' b' hab' (restrictDynamics ha hb' F) μ'}) ∧
      valueFunction 0 2 zero_le_two F ψ phi L G μ ≠
        ⨅ (η' : ProbabilityMeasure (PathSpace 0 2 2))
          (hη' : η' ∈ liftedSolutions 0 2 zero_le_two F μ),
          dppStepCost ψ phi L G 1 zero_le_one one_le_two hη' ∧
      ¬ (dppStepCost ψ phi L G 1 zero_le_one one_le_two hη ≤
        dppStepCost ψ phi L G 2 zero_le_two (le_refl 2) hη) ∧
      valueFunction 0 2 zero_le_two F ψ phi L G μ =
        totalCost 0 2 zero_le_two ψ phi L G η ∧
      ¬ (∀ (s₁ s₂ : ℝ) (hτs₁ : 0 ≤ s₁) (hs₁T : s₁ ≤ 2)
          (hτs₂ : 0 ≤ s₂) (hs₂T : s₂ ≤ 2),
          dppStepCost ψ phi L G s₁ hτs₁ hs₁T hη =
          dppStepCost ψ phi L G s₂ hτs₂ hs₂T hη) := by
  let ψ : ℝ → ℝ≥0∞ := fun _ ↦ 1
  let L : Set.Icc (0 : ℝ) 2 → Euc 2 → Euc 2 → ProbabilityMeasure (Euc 2) → ℝ≥0∞ := fun _ _ _ _ ↦ 0
  let G : Euc 2 × ProbabilityMeasure (Euc 2) → ℝ≥0∞ := fun _ ↦ 0
  let μ : TauCeti.WassersteinSpace 2 (Euc 2) := diracW2 2
  have hψ : IsAdmissibleWeight ψ :=
    ⟨continuous_const.lowerSemicontinuous.lowerSemicontinuousOn _, fun _ _ _ _ _ ↦ le_rfl⟩
  have hL : IsAdmissibleRunningCost 0 2 2 L :=
    { measurable := measurable_const
      ae_seq_lsc := Filter.Eventually.of_forall fun _ _ ↦
        LowerSemicontinuous.isSeqLowerSemicontinuous continuous_const.lowerSemicontinuous
      aemeasurable_time := fun _ _ _ ↦ measurable_const.aemeasurable
      convex_velocity := fun _ _ _ ↦ isConvexENNReal_iff.mpr fun _ _ _ _ _ _ _ ↦ by simp [L] }
  have hG : IsAdmissibleFinalCost 2 G :=
    ⟨measurable_const,
      LowerSemicontinuous.isSeqLowerSemicontinuous continuous_const.lowerSemicontinuous⟩
  have hμ_eq : μ = TauCeti.WassersteinSpace.mk (diracProba (0 : Euc 2))
      (TauCeti.hasFiniteMoment_dirac 2 (0 : Euc 2)) :=
    TauCeti.WassersteinSpace.ext
      ((diracW2_coe 2).trans (TauCeti.WassersteinSpace.coe_mk _ _).symm)
  have hPlan : dppPlan ∈ liftedSolutions 0 2 zero_le_two dppExampleF μ :=
    hμ_eq ▸ dppPlan_mem_liftedSolutions
  have htot_zero : ∀ η' : ProbabilityMeasure (PathSpace 0 2 2),
      totalCost 0 2 zero_le_two ψ ψ L G η' = 0 := fun η' ↦ by
    simp [totalCost_def, runningCost_def, finalCost_def, L, G]
  have hval_zero : valueFunction 0 2 zero_le_two dppExampleF ψ ψ L G μ = 0 :=
    le_antisymm
      ((valueFunction_le_totalCost zero_le_two ψ ψ L G hPlan).trans_eq (htot_zero dppPlan)) bot_le
  have hstep_one_top : ∀ (η' : ProbabilityMeasure (PathSpace 0 2 2))
      (hη' : η' ∈ liftedSolutions 0 2 zero_le_two dppExampleF μ),
      dppStepCost ψ ψ L G 1 zero_le_one one_le_two hη' = ⊤ := fun η' hη' ↦ by
    have hemp := liftedSolutions_dppExampleF_pos_lt_eq_empty zero_lt_one zero_le_one one_lt_two
      (le_refl 2) (evalWasserstein hη' ⟨1, zero_le_one, one_le_two⟩)
    rw [dppStepCost_def, valueFunction_def, hemp]; simp [runningCost_def, L]
  have hdpp_inf_top :
      (⨅ (η' : ProbabilityMeasure (PathSpace 0 2 2))
        (hη' : η' ∈ liftedSolutions 0 2 zero_le_two dppExampleF μ),
        dppStepCost ψ ψ L G 1 zero_le_one one_le_two hη') = ⊤ :=
    eq_top_iff.mpr (le_iInf₂ fun η' hη' ↦ by rw [hstep_one_top η' hη'])
  have hstep_two_zero : dppStepCost ψ ψ L G 2 zero_le_two (le_refl 2) hPlan = 0 := by
    have hPlan_fin : TauCeti.HasFiniteMoment 2 (dppPlan : Measure (PathSpace 0 2 2)) :=
      (dppExampleF_liftedSolutions_compact (le_refl 0) zero_le_two (le_refl 2) μ).1 dppPlan
        (by simpa [restrictDynamics_id] using hPlan)
    rw [dppStepCost_terminal zero_le_two hψ L hG hPlan hPlan_fin, htot_zero dppPlan]
  refine ⟨dppExampleF, ψ, ψ, L, G, μ, dppPlan, hPlan, hψ, hψ, hL, hG,
    hasClosedSolutionGraph_dppExampleF, dppExampleF_liftedSolutions_compact, ?_, ?_, ?_, ?_⟩
  · rw [hval_zero, hdpp_inf_top]; exact ENNReal.zero_ne_top
  · rw [hstep_one_top dppPlan hPlan, hstep_two_zero]; exact not_le_of_gt ENNReal.zero_lt_top
  · rw [hval_zero, htot_zero dppPlan]
  · intro hconst
    have h12 := hconst 1 2 zero_le_one one_le_two zero_le_two (le_refl 2)
    rw [hstep_one_top dppPlan hPlan, hstep_two_zero] at h12
    exact ENNReal.top_ne_zero h12

end Papers.arxiv_2503_09168

end
