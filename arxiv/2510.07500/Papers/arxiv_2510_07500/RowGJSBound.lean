module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuangyi Chen, Ashish Khisti, "Black-Box
   Detection of LLM-Generated Text Using Generalized Jensen-Shannon Divergence",
   arXiv:2510.07500 (v1), https://arxiv.org/abs/2510.07500. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07500.MissingMass
public import Papers.arxiv_2510_07500.Quantization
public import Papers.arxiv_2510_07500.TransitionError

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Papers.arxiv_2510_07500.MarkovQuantization

/-!
# Row-Wise GJS Perspective Perturbation and Expected Row Statistical Error

Row-wise perturbation bounds for the generalized Jensen-Shannon perspective function and expected
row-wise estimation error bounds combining `L¹` transition concentration and burn-in missing-mass
control for `arXiv:2510.07500v1`, proved under standard Lean axioms.

## Main declarations

* **Analytic and integrability helpers**: `half_lt_log_two`, `log_two_lt_one`,
  `u_mul_exp_neg_le_one`, `exp_neg_le_inv`, `mul_max_one_log_inv_le_one`,
  `stochastic_row_isProbDist`, `stochastic_le_one`, `integrable_prefix_func`,
  `integrable_prefix_prod`, and `mixingTime_pos_of_two_le`.
* **GJS perspective and divergence bounds**: `gjsPerspective_symm`,
  `abs_gjsPerspective_sub_left_le`, `gjsDiv_le_log_two_subprob`, `abs_markovGJS_emp_sub_le_one`,
  and `row_gjsPerspective_sub_left_le`.
* **Expected row statistical error and rate-comparison lemmas**: `expected_row_gjs_stat_bound`,
  `stat_aux_ineq`, `k_le_k3_log_div`, and `div_min_pi_le`.

## Source correspondence

* `example_paper.tex`:
  - Appendix D.2.3 (`\label{sec:proof-sta-error}`, L1541–1693).

## Formalization notes

* None in these row-wise perturbation and expectation lemmas (see `StatisticalErrorBound.lean` and
  `OptimalBinScaling.lean` for Theorem 3.2 errata).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2510_07500

/-! ### 1. Analytic, Stochastic, and Prefix-Integrability Helpers -/

section Helpers

theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : (1 / 2 : ℝ) < (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg, show -(1 / 2 : ℝ) = -1 / 2 by ring]
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _)
    ((inv_lt_inv₀ zero_lt_two (Real.exp_pos _)).mp (by simpa [one_div] using h1))

theorem log_two_lt_one : Real.log 2 < 1 := by
  have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h3
  simpa [Real.log_exp] using Real.log_lt_log zero_lt_two (by linarith : (2 : ℝ) < Real.exp 1)

theorem u_mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u] : u ≤ Real.exp u)
    (Real.exp_pos (-u)).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h

theorem exp_neg_le_inv {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 1 / u :=
  (le_div_iff₀ hu).mpr ((mul_comm _ _).trans_le (u_mul_exp_neg_le_one u))

theorem mul_max_one_log_inv_le_one {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    p * max 1 (Real.log (1 / p)) ≤ 1 := by
  have hm := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.mpr hp.1)) hp.1.le
  rw [mul_sub, mul_one, mul_one_div_cancel hp.1.ne'] at hm
  rw [mul_max_of_nonneg _ _ hp.1.le]
  exact max_le (by linarith [hp.2]) (by linarith [hp.1])

theorem stochastic_row_isProbDist {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsStochasticMatrix M) (s : Fin k) : IsProbDist (M s) :=
  isProbDist_iff.mpr ⟨hM.nonneg s, hM.row_sum s⟩

theorem stochastic_le_one {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : IsStochasticMatrix M) (s a : Fin k) : M s a ≤ 1 :=
  (Finset.single_le_sum (fun b _ ↦ hM.nonneg s b) (Finset.mem_univ a)).trans_eq (hM.row_sum s)

theorem integrable_prefix_func {k N : ℕ} (hk : 0 < k) (P : Measure (ℕ → Fin k))
    [IsFiniteMeasure P] (F : (Fin (N + 1) → Fin k) → ℝ) :
    Integrable (fun ω ↦ F (fun i : Fin (N + 1) ↦ ω i.1)) P := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hm : Measurable (fun ω : ℕ → Fin k ↦ F (fun i : Fin (N + 1) ↦ ω i.1)) :=
    Measurable.of_discrete.comp (measurable_prefix N)
  refine Integrable.of_bound hm.aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty fun q : Fin (N + 1) → Fin k ↦ |F q|)
    (Filter.Eventually.of_forall fun ω ↦ Finset.le_sup'
      (f := fun q : Fin (N + 1) → Fin k ↦ |F q|) (Finset.mem_univ _))

theorem integrable_prefix_prod {k N : ℕ} (hk : 0 < k) (P Q : Measure (ℕ → Fin k))
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (F : (Fin (N + 1) → Fin k) → (Fin (N + 1) → Fin k) → ℝ) :
    Integrable (fun p : (ℕ → Fin k) × (ℕ → Fin k) ↦
      F (fun i : Fin (N + 1) ↦ p.1 i.1) (fun i : Fin (N + 1) ↦ p.2 i.1)) (P.prod Q) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hm₁ : Measurable (fun p : (ℕ → Fin k) × (ℕ → Fin k) ↦
      ((fun i : Fin (N + 1) ↦ p.1 i.1), (fun i : Fin (N + 1) ↦ p.2 i.1))) :=
    ((measurable_prefix N).comp measurable_fst).prodMk ((measurable_prefix N).comp measurable_snd)
  have hm := (Measurable.of_discrete (f := fun q : (Fin (N + 1) → Fin k) × (Fin (N + 1) → Fin k) ↦
    F q.1 q.2)).comp hm₁
  refine Integrable.of_bound hm.aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty
      fun q : (Fin (N + 1) → Fin k) × (Fin (N + 1) → Fin k) ↦ |F q.1 q.2|)
    (Filter.Eventually.of_forall fun p ↦ Finset.le_sup'
      (f := fun q : (Fin (N + 1) → Fin k) × (Fin (N + 1) → Fin k) ↦ |F q.1 q.2|)
      (Finset.mem_univ ((fun i ↦ p.1 i.1), (fun i ↦ p.2 i.1))))

theorem mixingTime_pos_of_two_le {k : ℕ} (hk : 2 ≤ k) {M : Matrix (Fin k) (Fin k) ℝ}
    {π : Fin k → ℝ} (hπ : IsProbDist π) (hmix : ∃ t, M.maxTvDist π t ≤ 1 / 8) :
    0 < M.mixingTime π (1 / 8) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (by omega)
  have hex : ∃ s₀ : Fin k, π s₀ ≤ 1 / 2 := by
    by_contra! hgt
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : (k : ℝ) * (1 / 2 : ℝ) < ∑ s : Fin k, π s := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ ↦ hgt s
    linarith [hπ.sum_eq_one]
  obtain ⟨s₀, hs₀⟩ := hex
  let ν : Fin k → ℝ := fun s ↦ if s = s₀ then 1 else 0
  have hν : IsProbDist ν :=
    isProbDist_iff.mpr ⟨fun s ↦ by dsimp [ν]; split_ifs <;> norm_num, by simp [ν]⟩
  have hle1 : π s₀ ≤ 1 :=
    (Finset.single_le_sum (fun x _ ↦ hπ.nonneg x) (Finset.mem_univ s₀)).trans_eq hπ.sum_eq_one
  have htv : 1 / 2 ≤ tvDistVec (ν ᵥ* M ^ 0) π := by
    rw [pow_zero, Matrix.vecMul_one, tvDistVec_apply]
    have hadd := Finset.add_sum_erase Finset.univ (fun s ↦ |ν s - π s|) (Finset.mem_univ s₀)
    have hother : ∑ s ∈ Finset.univ.erase s₀, |ν s - π s| = ∑ s ∈ Finset.univ.erase s₀, π s :=
      Finset.sum_congr rfl fun s hs ↦ by
        simp [ν, (Finset.mem_erase.mp hs).1, abs_of_nonneg (hπ.nonneg s)]
    have hpi := Finset.add_sum_erase Finset.univ π (Finset.mem_univ s₀)
    simp only [ν, ↓reduceIte, abs_of_nonneg (sub_nonneg.mpr hle1)] at hadd
    linarith [hπ.sum_eq_one]
  have hmax : (1 / 8 : ℝ) < M.maxTvDist π 0 :=
    lt_of_lt_of_le (by norm_num) (htv.trans (Matrix.tvDistVec_vecMul_pow_le_maxTvDist M π 0 hν))
  by_contra! h0
  have hle := Matrix.maxTvDist_mixingTime_le hmix
  rw [Nat.eq_zero_of_le_zero h0] at hle; linarith

end Helpers

/-! ### 2. GJS Perspective Perturbation and Expected Row Statistical Bound -/

section RowBounds

theorem gjsPerspective_symm (w p q : ℝ) :
    gjsPerspective w p q = gjsPerspective (1 - w) q p := by
  rw [gjsPerspective_def, gjsPerspective_def, show 1 - (1 - w) = w by ring,
    show (1 - w) * q + w * p = w * p + (1 - w) * q by ring]; ring

theorem abs_gjsPerspective_sub_left_le {w p p' q : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hp : p ∈ Set.Icc 0 1) (hp' : p' ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hmax : 0 < max p p') :
    |gjsPerspective w p' q - gjsPerspective w p q| ≤
      (max 1 (Real.log (1 / max p p')) + 2) * |p' - p| := by
  have hwlog : w * Real.log (1 / w) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.mpr hw0)) hw0.le
    rw [mul_sub, mul_one, mul_one_div_cancel hw0.ne'] at h; linarith
  have hw_nn : 0 ≤ w * Real.log (1 / w) :=
    mul_nonneg hw0.le (Real.log_nonneg ((one_le_div hw0).mpr hw1.le))
  rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
  · have hzr (u : ℝ) (hu : 0 ≤ u) : gjsPerspective w u 0 = w * Real.log (1 / w) * u := by
      rw [gjsPerspective_def]
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · simp
      · simp only [mul_zero, add_zero, zero_div, Real.log_zero]
        rw [show u / (w * u) = 1 / w by field_simp [hw0.ne', hu_pos.ne']]; ring
    rw [hzr p' hp'.1, hzr p hp.1, ← mul_sub, abs_mul, abs_of_nonneg hw_nn]
    exact mul_le_mul_of_nonneg_right (by linarith [le_max_left (1 : ℝ) (Real.log (1 / max p p'))])
      (abs_nonneg _)
  · have hlip := gjsPerspective_approx_lipschitz hw0 hw1 hp hp' hq hq hmax (by simpa using hq_pos)
    rw [sub_self, abs_zero, mul_zero, add_zero, abs_sub_comm p p'] at hlip
    refine hlip.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    have hm1 : 0 ≤ max 1 (Real.log (1 / max p p')) + 1 := by
      linarith [le_max_left (1 : ℝ) (Real.log (1 / max p p'))]
    nlinarith [max_le hwlog hw1.le]

theorem gjsDiv_le_log_two_subprob {X : Type*} [Fintype X] {p q : X → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp1 : ∑ x : X, p x ≤ 1) (hq1 : ∑ x : X, q x ≤ 1) :
    0 ≤ gjsDiv p q α ∧ gjsDiv p q α ≤ Real.log 2 := by
  refine ⟨gjsDiv_nonneg hα hp0 hq0, ?_⟩
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [gjsDiv_eq_sum_gjsPerspective]
    have h0 : ∑ x : X, gjsPerspective (gjsWeight 0) (p x) (q x) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [gjsWeight_apply, zero_div, gjsPerspective_def]
        by_cases hqx : q x = 0 <;> simp [hqx]
    exact h0.le.trans (Real.log_nonneg one_le_two)
  · set w := gjsWeight α
    have hw0 : 0 < w := gjsWeight_pos hα_pos; have hw1 : w < 1 := gjsWeight_lt_one hα
    have hw_c : 0 ≤ -(w * Real.log w) := by nlinarith [Real.log_neg hw0 hw1]
    have h1w_c : 0 ≤ -((1 - w) * Real.log (1 - w)) := by
      nlinarith [Real.log_neg (sub_pos.mpr hw1) (by linarith : 1 - w < 1)]
    rw [gjsDiv_eq_sum_gjsPerspective]
    calc ∑ x : X, gjsPerspective w (p x) (q x)
        ≤ ∑ x : X, (-(w * Real.log w) * p x + -((1 - w) * Real.log (1 - w)) * q x) :=
          Finset.sum_le_sum fun x _ ↦ gjsPerspective_le_linear hw0 hw1 (hp0 x) (hq0 x)
      _ = -(w * Real.log w) * ∑ x : X, p x + -((1 - w) * Real.log (1 - w)) * ∑ x : X, q x := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ -(w * Real.log w + (1 - w) * Real.log (1 - w)) := by
          nlinarith [mul_le_mul_of_nonneg_left hp1 hw_c, mul_le_mul_of_nonneg_left hq1 h1w_c]
      _ ≤ Real.log 2 := binEntropy_le_log_two hw0.le hw1.le

theorem abs_markovGJS_emp_sub_le_one {k N : ℕ} (hN : 0 < N)
    {M_P M_Q : Matrix (Fin k) (Fin k) ℝ} {π_Q : Fin k → ℝ}
    (hMP : IsStochasticMatrix M_P) (hMQ : IsStochasticMatrix M_Q) (hπQ : IsProbDist π_Q)
    {α : ℝ} (hα : 0 ≤ α) (a_P a_Q : Fin (N + 1) → Fin k) :
    |markovGJS (empTransitionMatrix a_P) (empTransitionMatrix a_Q) α (empStateFreq a_Q) -
      markovGJS M_P M_Q α π_Q| ≤ 1 := by
  have h1_b (s : Fin k) := gjsDiv_le_log_two_subprob hα (empTransitionMatrix_nonneg a_P s)
    (empTransitionMatrix_nonneg a_Q s) (empTransitionMatrix_row_sum_le_one a_P s)
    (empTransitionMatrix_row_sum_le_one a_Q s)
  have h1_nn : 0 ≤ markovGJS (empTransitionMatrix a_P) (empTransitionMatrix a_Q) α
      (empStateFreq a_Q) := by
    rw [markovGJS_def]
    exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (empStateFreq_nonneg a_Q s) (h1_b s).1
  have h1_ub : markovGJS (empTransitionMatrix a_P) (empTransitionMatrix a_Q) α
      (empStateFreq a_Q) ≤ 1 := by
    rw [markovGJS_def]
    have hs := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (h1_b s).2 (empStateFreq_nonneg a_Q s)
    rw [← Finset.sum_mul, (isProbDist_empStateFreq hN a_Q).sum_eq_one, one_mul] at hs
    exact hs.trans log_two_lt_one.le
  have h2_nn : 0 ≤ markovGJS M_P M_Q α π_Q := by
    rw [markovGJS_def]
    exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hπQ.nonneg s)
      (gjsDiv_nonneg hα (hMP.nonneg s) (hMQ.nonneg s))
  have h2_ub : markovGJS M_P M_Q α π_Q ≤ 1 := by
    rw [markovGJS_def]
    have hs := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_left
      (gjsDiv_le_log_two hα (stochastic_row_isProbDist hMP s) (stochastic_row_isProbDist hMQ s))
      (hπQ.nonneg s)
    rw [← Finset.sum_mul, hπQ.sum_eq_one, one_mul] at hs
    exact hs.trans log_two_lt_one.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem row_gjsPerspective_sub_left_le {k N : ℕ} (hN : 2 ≤ N) {w : ℝ} (hw0 : 0 < w)
    (hw1 : w < 1) (a : Fin (N + 1) → Fin k) (s : Fin k) {p q : Fin k → ℝ}
    (hp : ∀ b, p b ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ b, q b ∈ Set.Icc (0 : ℝ) 1) :
    ∑ b : Fin k, |gjsPerspective w (empTransitionMatrix a s b) (q b) -
        gjsPerspective w (p b) (q b)| ≤
      6 * Real.log (N : ℝ) * ∑ b : Fin k, |empTransitionMatrix a s b - p b| +
        3 * ∑ b : Fin k, if empTransitionMatrix a s b = 0 ∧ 0 < p b then
          p b * max 1 (Real.log (1 / p b)) else 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 1 / 2 < Real.log (N : ℝ) :=
    half_lt_log_two.trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hN))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have he_Icc : empTransitionMatrix a s b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨empTransitionMatrix_nonneg a s b, empTransitionMatrix_le_one a s b⟩
  by_cases he0 : empTransitionMatrix a s b = 0
  · rcases eq_or_lt_of_le (hp b).1 with hp0 | hp_pos
    · rw [he0, ← hp0, sub_self, abs_zero]; positivity
    · have hlip := abs_gjsPerspective_sub_left_le hw0 hw1 (hp b) he_Icc (hq b)
        (lt_of_lt_of_le hp_pos (le_max_left _ _))
      rw [he0, max_eq_left hp_pos.le, zero_sub, abs_neg, abs_of_pos hp_pos] at hlip
      have hbd : (max 1 (Real.log (1 / p b)) + 2) * p b ≤
          3 * (p b * max 1 (Real.log (1 / p b))) := by
        nlinarith [hp_pos, le_max_left (1 : ℝ) (Real.log (1 / p b))]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨he0, hp_pos⟩ h, he0]
      linarith [hlip.trans hbd, show 0 ≤ 6 * Real.log (N : ℝ) * |0 - p b| by positivity]
  · have he_pos := lt_of_le_of_ne (empTransitionMatrix_nonneg a s b) (Ne.symm he0)
    have hmax_pos := lt_of_lt_of_le he_pos (le_max_right (p b) _)
    have hlip := abs_gjsPerspective_sub_left_le hw0 hw1 (hp b) he_Icc (hq b) hmax_pos
    have hinv_max : 1 / max (p b) (empTransitionMatrix a s b) ≤ (N : ℝ) := by
      rw [div_le_iff₀ hmax_pos]
      have h1 := (div_le_iff₀ hN_pos).mp (empTransitionMatrix_pos_ge_inv a he_pos)
      nlinarith [le_max_right (p b) (empTransitionMatrix a s b)]
    have hlog_le := Real.log_le_log (one_div_pos.mpr hmax_pos) hinv_max
    have hcoef : max 1 (Real.log (1 / max (p b) (empTransitionMatrix a s b))) + 2 ≤
        6 * Real.log (N : ℝ) := by
      have := max_le (by linarith : (1 : ℝ) ≤ 2 * Real.log (N : ℝ)) (by linarith); linarith
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 he0, mul_zero, add_zero]
    exact hlip.trans (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))

theorem expected_row_gjs_stat_bound {k N T : ℕ} (hk : 0 < k) (hN : 2 ≤ N) (hT : 0 < T)
    (hN_burn : 2 * (Nat.log 2 N + 1) * T ≤ N) {M : Matrix (Fin k) (Fin k) ℝ}
    {π φ : Fin k → ℝ} {c₀ : ℝ} (h : IsErgodicBoundedChain M π c₀ T) (hφ : IsProbDist φ)
    (s : Fin k) :
    ∫ ω, (6 * Real.log (N : ℝ) *
        (∑ a : Fin k, |empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a - M s a|) +
      3 * ∑ a : Fin k, if empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a = 0 ∧ 0 < M s a
        then M s a * max 1 (Real.log (1 / M s a)) else 0) ∂(markovPathLaw hφ h.stochastic) ≤
      12 * Real.log (N : ℝ) * Real.sqrt ((k : ℝ) / c₀) *
          Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ))) +
        84 * Real.log (N : ℝ) * Real.sqrt ((k : ℝ) / (π s * (N : ℝ))) +
        3264 * ((T + 1 : ℕ) : ℝ) * (k : ℝ) * (2 + Real.log (1 + (N : ℝ))) / ((N : ℝ) * π s) +
        6 * (k : ℝ) / (N : ℝ) := by
  let P := markovPathLaw hφ h.stochastic
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hT1_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have hps : 0 < π s := h.stationary_pos s
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlog1N_nn : 0 ≤ Real.log (1 + (N : ℝ)) := Real.log_nonneg (by linarith)
  let L1 (ω : ℕ → Fin k) : ℝ :=
    ∑ a : Fin k, |empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a - M s a|
  let MM (ω : ℕ → Fin k) : ℝ :=
    ∑ a : Fin k, if empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a = 0 ∧ 0 < M s a then
      M s a * max 1 (Real.log (1 / M s a)) else 0
  have hint_L1 : Integrable L1 P :=
    integrable_prefix_func (N := N) hk P fun q ↦ ∑ a : Fin k, |empTransitionMatrix q s a - M s a|
  have hint_a (a : Fin k) : Integrable (fun ω : ℕ → Fin k ↦
      if empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a = 0 ∧ 0 < M s a then
        M s a * max 1 (Real.log (1 / M s a)) else 0) P :=
    integrable_prefix_func (N := N) hk P fun q ↦
      if empTransitionMatrix q s a = 0 ∧ 0 < M s a then
        M s a * max 1 (Real.log (1 / M s a)) else 0
  have hint_MM : Integrable MM P := integrable_finsetSum Finset.univ fun a _ ↦ hint_a a
  have hnorm : piNorm π φ ≤ Real.sqrt ((k : ℝ) / c₀) := by
    refine (piNorm_le_inv_sqrt_min hφ (div_pos h.c₀_pos hk_real) h.min_stationary).trans_eq ?_
    rw [one_div, ← Real.sqrt_inv, inv_div]
  have hL1_bd : 6 * Real.log (N : ℝ) * ∫ ω, L1 ω ∂P ≤
      12 * Real.log (N : ℝ) * Real.sqrt ((k : ℝ) / c₀) *
          Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ))) +
        84 * Real.log (N : ℝ) * Real.sqrt ((k : ℝ) / (π s * (N : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left (expected_row_l1_le hk hN_pos h.stochastic h.probDist
      h.stationary h.stationary_pos hφ hT h.mix_le s) (by positivity : 0 ≤ 6 * Real.log (N : ℝ))
    have hpi_bd : 12 * Real.log (N : ℝ) * piNorm π φ *
          Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ))) ≤
        12 * Real.log (N : ℝ) * Real.sqrt ((k : ℝ) / c₀) *
          Real.exp (-π s * (N : ℝ) / (4352 * (T : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (by positivity))
        (Real.exp_pos _).le
    linarith
  let r : ℕ := Nat.log 2 N + 1
  have hrem_ge : (N : ℝ) / 2 ≤ ((N - r * T : ℕ) : ℝ) := by
    have h1 : 2 * (r * T) ≤ N := by dsimp only [r]; linarith
    rw [Nat.cast_sub (by omega : r * T ≤ N)]
    have h2 : 2 * ((r * T : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  have hfour_pow : (1 / 4 : ℝ) ^ r ≤ 1 / (N : ℝ) := by
    have hr_pow : (N : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two N
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    have hmul : (N : ℝ) ≤ (4 : ℝ) ^ r := by
      rw [show (4 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r by rw [← mul_pow]; norm_num]; nlinarith
    rw [one_div, one_div, inv_pow]; exact inv_anti₀ hN_real hmul
  have hMM_bd : ∫ ω, MM ω ∂P ≤
      (k : ℝ) * (1088 * ((T + 1 : ℕ) : ℝ) * (2 + Real.log (1 + (N : ℝ))) / ((N : ℝ) * π s) +
        2 / (N : ℝ)) := by
    rw [integral_finsetSum _ fun a _ ↦ hint_a a]
    refine (Finset.sum_le_sum fun a _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    by_cases ha : 0 < M s a
    · let E_fin : Set (Fin (N + 1) → Fin k) := {q | empTransitionMatrix q s a = 0}
      let E : Set (ℕ → Fin k) := {ω | (fun i : Fin (N + 1) ↦ ω i.1) ∈ E_fin}
      have hE_ms : MeasurableSet E := (measurable_prefix N) (MeasurableSet.of_discrete (s := E_fin))
      let c_a : ℝ := M s a * max 1 (Real.log (1 / M s a))
      have hrew (ω : ℕ → Fin k) :
          (if empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a = 0 ∧ 0 < M s a then
            M s a * max 1 (Real.log (1 / M s a)) else 0) = E.indicator (fun _ ↦ c_a) ω := by
        by_cases hω : ω ∈ E
        · have hm : empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a = 0 := hω
          rw [Set.indicator_of_mem hω, ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hm, ha⟩ hn]
        · have hm : empTransitionMatrix (fun i : Fin (N + 1) ↦ ω i.1) s a ≠ 0 := hω
          rw [Set.indicator_of_notMem hω, ite_eq_right_iff.mpr fun hy ↦ absurd hy.1 hm]
      rw [integral_congr_ae (Filter.Eventually.of_forall hrew), integral_indicator_const _ hE_ms,
        smul_eq_mul]
      have hMa_le1 := stochastic_le_one h.stochastic s a
      have hca_nn : 0 ≤ c_a := mul_nonneg ha.le (le_trans zero_le_one (le_max_left _ _))
      have hca_le1 : c_a ≤ 1 := mul_max_one_log_inv_le_one ⟨ha, hMa_le1⟩
      have hmm := missing_mass_burnin_single_le (N := N) hT h.stochastic h.probDist h.stationary
        h.mix_le hφ r s a
      set Γ : ℝ := (N : ℝ) * π s / (1088 * ((T + 1 : ℕ) : ℝ))
      have hΓ_pos : 0 < Γ := by positivity
      have hπs_le1 : π s ≤ 1 :=
        (Finset.single_le_sum (fun b _ ↦ h.probDist.nonneg b) (Finset.mem_univ s)).trans_eq
          h.probDist.sum_eq_one
      have hΓ_leN : Γ ≤ (N : ℝ) := by
        dsimp [Γ]; rw [div_le_iff₀ (by positivity)]
        have hT_ge : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos T
        nlinarith [mul_le_of_le_one_right hN_real.le hπs_le1]
      have hexp_le :
          Real.exp (-((N - r * T : ℕ) : ℝ) * π s * M s a / (544 * ((T + 1 : ℕ) : ℝ))) ≤
            Real.exp (-Γ * M s a) := by
        refine Real.exp_le_exp.mpr ?_
        have hdiv := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrem_ge hps.le) ha.le)
          (by positivity : (0 : ℝ) ≤ 544 * ((T + 1 : ℕ) : ℝ))
        have hrew_l : -((N - r * T : ℕ) : ℝ) * π s * M s a / (544 * ((T + 1 : ℕ) : ℝ)) =
            -(((N - r * T : ℕ) : ℝ) * π s * M s a / (544 * ((T + 1 : ℕ) : ℝ))) := by ring
        have hrew_r : -Γ * M s a = -(((N : ℝ) / 2) * π s * M s a /
            (544 * ((T + 1 : ℕ) : ℝ))) := by dsimp [Γ]; ring
        rw [hrew_l, hrew_r]
        linarith
      have hlog_ΓN : Real.log (1 + Γ) ≤ Real.log (1 + (N : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      have hterm1 : c_a * Real.exp (-Γ * M s a) ≤
          1088 * ((T + 1 : ℕ) : ℝ) * (2 + Real.log (1 + (N : ℝ))) / ((N : ℝ) * π s) := by
        calc c_a * Real.exp (-Γ * M s a)
            ≤ (2 + Real.log (1 + Γ)) / (Real.exp 1 * Γ) :=
              uniform_log_exp_bound hΓ_pos ⟨ha, hMa_le1⟩
          _ ≤ (2 + Real.log (1 + (N : ℝ))) / (1 * Γ) :=
              div_le_div₀ (by linarith) (by linarith) (by positivity)
                (mul_le_mul_of_nonneg_right (Real.one_le_exp zero_le_one) hΓ_pos.le)
          _ = 1088 * ((T + 1 : ℕ) : ℝ) * (2 + Real.log (1 + (N : ℝ))) / ((N : ℝ) * π s) := by
              rw [one_mul]; dsimp [Γ]; field_simp [hN_real.ne', hps.ne', hT1_pos.ne']
      have hterm2 : c_a * (2 * (1 / 4 : ℝ) ^ r) ≤ 2 / (N : ℝ) :=
        (mul_le_mul hca_le1 (mul_le_mul_of_nonneg_left hfour_pow zero_le_two)
          (by positivity) zero_le_one).trans_eq (by ring)
      calc P.real E * c_a ≤ (Real.exp (-Γ * M s a) + 2 * (1 / 4 : ℝ) ^ r) * c_a :=
            mul_le_mul_of_nonneg_right (hmm.trans (add_le_add hexp_le le_rfl)) hca_nn
        _ = c_a * Real.exp (-Γ * M s a) + c_a * (2 * (1 / 4 : ℝ) ^ r) := by ring
        _ ≤ _ := add_le_add hterm1 hterm2
    · simp only [ha, and_false, ↓reduceIte, integral_zero]; positivity
  rw [integral_add (hint_L1.const_mul _) (hint_MM.const_mul _),
    integral_const_mul, integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left hMM_bd (by norm_num : (0 : ℝ) ≤ 3),
    show 3 * ((k : ℝ) * (1088 * ((T + 1 : ℕ) : ℝ) * (2 + Real.log (1 + (N : ℝ))) /
        ((N : ℝ) * π s) + 2 / (N : ℝ))) =
      3264 * ((T + 1 : ℕ) : ℝ) * (k : ℝ) * (2 + Real.log (1 + (N : ℝ))) / ((N : ℝ) * π s) +
        6 * (k : ℝ) / (N : ℝ) by ring]

theorem stat_aux_ineq {k N : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N) (hkN : k ^ 2 ≤ N) :
    2 + Real.log (1 + (N : ℝ)) ≤ 5 * (k : ℝ) * Real.log (1 + (N : ℝ) / (k : ℝ)) ∧
      (1 : ℝ) ≤ Real.log (1 + (N : ℝ) / (k : ℝ)) ∧
      (k : ℝ) / Real.sqrt (N : ℝ) ≤
        Real.sqrt ((k : ℝ) ^ 3 * Real.log ((k : ℝ) * (N : ℝ)) / (N : ℝ)) ∧
      (k : ℝ) * Real.sqrt (k : ℝ) / (N : ℝ) ≤
        Real.sqrt ((k : ℝ) ^ 3 * Real.log ((k : ℝ) * (N : ℝ)) / (N : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_div : (1 : ℝ) ≤ Real.log (1 + (N : ℝ) / (k : ℝ)) := by
    have hkN' : (k : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hkN
    have hdiv2 : (2 : ℝ) ≤ (N : ℝ) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr (by nlinarith)
    have hexp3 : Real.exp 1 < 3 := by
      have hb := (abs_sub_le_iff.mp
        (Real.exp_bound (x := (1 : ℝ)) (by norm_num) (by norm_num : 0 < 4))).1
      norm_num [Finset.sum_range_succ, Nat.factorial] at hb; linarith
    simpa [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ 1 + (N : ℝ) / (k : ℝ))
  have hlog_prod : 1 ≤ Real.log ((k : ℝ) * (N : ℝ)) := by
    have hlog4 : 1 < Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [half_lt_log_two]
    exact hlog4.le.trans
      (Real.log_le_log (by norm_num) (by nlinarith : (4 : ℝ) ≤ (k : ℝ) * (N : ℝ)))
  have hlog_1N : Real.log (1 + (N : ℝ)) ≤ Real.log (k : ℝ) + Real.log (1 + (N : ℝ) / (k : ℝ)) := by
    rw [← Real.log_mul hk_pos.ne' (by positivity)]
    exact Real.log_le_log (by positivity)
      (by rw [mul_add, mul_one, mul_div_cancel₀ _ hk_pos.ne']; linarith [hk_pos])
  have h2_bd : 2 + Real.log (1 + (N : ℝ)) ≤ 5 * (k : ℝ) * Real.log (1 + (N : ℝ) / (k : ℝ)) := by
    have hlog_k : Real.log (k : ℝ) ≤ (k : ℝ) :=
      (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
    nlinarith [hlog_div, hk2, hlog_1N]
  have hk23 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  refine ⟨h2_bd, hlog_div, ?_, ?_⟩
  · rw [show (k : ℝ) / Real.sqrt (N : ℝ) = Real.sqrt ((k : ℝ) ^ 2 / (N : ℝ)) by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hk_pos.le]]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (by nlinarith [hk23, hlog_prod] :
        (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 * Real.log ((k : ℝ) * (N : ℝ))) hN_pos.le)
  · rw [show (k : ℝ) * Real.sqrt (k : ℝ) / (N : ℝ) = Real.sqrt ((k : ℝ) ^ 3 / (N : ℝ) ^ 2) by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hN_pos.le,
        show (k : ℝ) ^ 3 = (k : ℝ) ^ 2 * (k : ℝ) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hk_pos.le]]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by positivity) hN_pos]
    have h2 : (N : ℝ) ≤ Real.log ((k : ℝ) * (N : ℝ)) * (N : ℝ) ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left h2 (pow_nonneg hk_pos.le 3)).trans_eq (by ring)

theorem k_le_k3_log_div {k N : ℕ} (hk : 2 ≤ k) (hN : 2 ≤ N) (hkN : k ^ 2 ≤ N) :
    (k : ℝ) / (N : ℝ) ≤ ((k : ℝ) ^ 3 / (N : ℝ)) * Real.log (1 + (N : ℝ) / (k : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hk13 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
    have hk12 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith
  simpa [div_mul_eq_mul_div] using div_le_div_of_nonneg_right
    (mul_le_mul hk13 (stat_aux_ineq hk hN hkN).2.1 zero_le_one (by positivity))
    (Nat.cast_nonneg N)

theorem div_min_pi_le {k N T : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {π : Fin k → ℝ}
    {c₀ : ℝ} (h : IsErgodicBoundedChain M π c₀ T) (hN : 0 < N) (s : Fin k) :
    (k : ℝ) / ((N : ℝ) * π s) ≤ (k : ℝ) ^ 2 / (c₀ * (N : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr h.k_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc0 : 0 < c₀ := h.c₀_pos
  exact (div_le_div_of_nonneg_left hk_pos.le (by positivity)
    (mul_le_mul_of_nonneg_left (h.min_stationary s) hN_pos.le)).trans_eq
    (by field_simp [hk_pos.ne', hc0.ne', hN_pos.ne'])

end RowBounds

end Papers.arxiv_2510_07500
