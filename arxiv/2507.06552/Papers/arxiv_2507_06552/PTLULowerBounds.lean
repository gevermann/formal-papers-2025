module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyi Dong, Zixuan Liu, Yongyi Mao, "On the
   Hardness of Unsupervised Domain Adaptation: Optimal Learners and Information-Theoretic
   Perspective", arXiv:2507.06552 (v1), https://arxiv.org/abs/2507.06552. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06552.OptimalLearner
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.Probability.Concentration.BoundedDifferences

/-!
# PTLU Risk Lower Bounds for Unsupervised Domain Adaptation

This module formalizes the information-theoretic lower bounds from Section 3.3 and Appendices D–E
of Dong, Liu, and Mao (`arXiv:2507.06552v1`) under standard Lean axioms, both in full
measurable-space generality (`[MeasurableSpace X]`) and on discrete `UDAClass` models, together
with an explicit counterexample showing the optimal-risk repair needed in Theorem 3
(`sec/3opt.tex:155`). Theorem 4 (`thm:finite to infinite wrt xt and q`) and its counterexamples
live in `Papers.arxiv_2507_06552.EPTLULowerBounds`.

## Main declarations

- `binEntropy_le_two_mul_log_two_mul_sqrt`, `binEntropyBits_le_two_mul_sqrt`: binary entropy
  bound $H_{\mathrm{b},2}(p) \le 2\sqrt{p(1-p)}$ on $[0, 1]$.
- `posteriorDisagreement_ge_of_card_gt_two`, `posteriorDisagreement_ge_of_card_two`: general `PMF`
  Fano lower bounds on `posteriorDisagreement`.
- `measureSampleWiseRisk_ge_ptluMeas_sub_one_div_log`,
  `measureSampleWiseRisk_ge_ptluMeas_sq_div_four_add_optimal_sq`: general measurable-space
  Theorem 2 (`thm:LB_mn`) and Corollary 2 (`coro:LB_infty`) lower bounds for `[MeasurableSpace X]`.
- `sampleWiseRisk_ge_ptlu_sub_one_div_log`, `sampleWiseRisk_ge_ptlu_sq_div_four_add_optimal_sq`:
  discrete `UDAClass` Theorem 2 (`thm:LB_mn`) sample-wise risk lower bounds.
- `infiniteSampleWiseRisk_ge_infinitePtlu_sub_one_div_log`,
  `infiniteSampleWiseRisk_ge_infinitePtlu_sq_div_four_add_optimal_sq`:
  discrete `UDAClass` Corollary 2 (`coro:LB_infty`).
- `measureReal_integral_sub_sqrt_div_le`, `prob_targetRisk_ge_ptlu_sub_one_div_log_sub_sqrt`,
  `prob_targetRisk_ge_ptlu_sq_div_four_add_optimal_sq_sub_sqrt`,
  `exists_targetRisk_lt_literal_thm3`: Chebyshev tail, Theorem 3 (`thm:R(g)`), and Eq. (155)
  counterexample.

## Formalization Notes

- Literal Eq. (155) in Theorem 3 (`sec/3opt.tex:155`) uses $e^*(p, q, f_p)^2$ instead of
  $e^*(s_{m,n}, q)^2$; `exists_targetRisk_lt_literal_thm3` refutes it.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2507_06552

variable {α X Y : Type*} {m n : ℕ}

/-! ### Binary Entropy Upper Bound -/

private lemma aux_entropy_diff_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp12 : p ≤ 1 / 2) :
    0 ≤ Real.negMulLog p - Real.negMulLog (1 - p) := by
  let h : ℝ → ℝ := fun x ↦ Real.negMulLog x - Real.negMulLog (1 - x)
  let h' : ℝ → ℝ := fun x ↦ -Real.log x - 1 - (Real.log (1 - x) + 1)
  let h'' : ℝ → ℝ := fun x ↦ (2 * x - 1) / (x * (1 - x))
  have hc : ContinuousOn h (Set.Icc 0 (1 / 2)) :=
    (Real.continuous_negMulLog.sub (Real.continuous_negMulLog.comp
      (continuous_const.sub continuous_id))).continuousOn
  have hd1 : ∀ x ∈ interior (Set.Icc (0 : ℝ) (1 / 2)),
      HasDerivWithinAt h (h' x) (interior (Set.Icc (0 : ℝ) (1 / 2))) x := by
    intro x hx; rw [interior_Icc] at hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have d2 : HasDerivAt (fun y : ℝ ↦ Real.negMulLog (1 - y)) (Real.log (1 - x) + 1) x :=
      ((Real.hasDerivAt_negMulLog hx1).comp x ((hasDerivAt_id x).const_sub 1)).congr_deriv
        (by ring)
    exact ((Real.hasDerivAt_negMulLog hx0).sub d2).hasDerivWithinAt
  have hd2 : ∀ x ∈ interior (Set.Icc (0 : ℝ) (1 / 2)),
      HasDerivWithinAt h' (h'' x) (interior (Set.Icc (0 : ℝ) (1 / 2))) x := by
    intro x hx; rw [interior_Icc] at hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have d1 : HasDerivAt (fun y : ℝ ↦ -Real.log y - 1) (-(x⁻¹)) x :=
      ((Real.hasDerivAt_log hx0).neg).sub_const 1
    have d2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y) + 1) (-(1 - x)⁻¹) x :=
      (((Real.hasDerivAt_log hx1).comp x ((hasDerivAt_id x).const_sub 1)).add_const
        1).congr_deriv (by ring)
    exact ((d1.sub d2).congr_deriv (by dsimp [h'']; field_simp [hx0, hx1]; ring)).hasDerivWithinAt
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) h :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 (1 / 2)) hc hd1 hd2 fun x hx ↦ by
      rw [interior_Icc] at hx
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2])
        (mul_pos hx.1 (by linarith [hx.2])).le
  have h0 : h 0 = 0 := by simp [h]
  have h12 : h (1 / 2) = 0 := by simp [h]; norm_num
  have hcomb := hconc.2 (show (0 : ℝ) ∈ Set.Icc 0 (1 / 2) by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2) by norm_num)
    (show 0 ≤ 1 - 2 * p by linarith) (show 0 ≤ 2 * p by linarith) (by ring)
  have hpt : (1 - 2 * p) • (0 : ℝ) + (2 * p) • (1 / 2 : ℝ) = p := by
    rw [smul_eq_mul, smul_eq_mul]; ring
  rw [hpt, smul_eq_mul, smul_eq_mul, h0, h12, mul_zero, mul_zero, add_zero] at hcomb
  exact hcomb

/-- Natural-log binary entropy satisfies
$H_{\mathrm{b}}(p) \le 2 (\ln 2) \sqrt{p(1 - p)}$ for every $p \in [0, 1]$. -/
theorem binEntropy_le_two_mul_log_two_mul_sqrt {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Real.binEntropy p ≤ 2 * Real.log 2 * Real.sqrt (p * (1 - p)) := by
  wlog hp12 : p ≤ 1 / 2
  · have hq : 1 - p ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp.2, sub_le_self 1 hp.1⟩
    have h := this hq (by linarith)
    rw [Real.binEntropy_one_sub] at h
    simpa [sub_sub_cancel, mul_comm p (1 - p)] using h
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · simp
  let q : ℝ → ℝ := fun x ↦ (Real.binEntropy x) ^ 2 / (x * (1 - x))
  have hcont : ContinuousOn q (Set.Ioc 0 (1 / 2)) :=
    (Real.binEntropy_continuous.pow 2).continuousOn.div
      (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn fun x hx ↦
        (mul_pos hx.1 (by linarith [hx.2])).ne'
  have hderiv : ∀ x ∈ interior (Set.Ioc (0 : ℝ) (1 / 2)),
      HasDerivAt q ((2 * Real.binEntropy x * (Real.log (1 - x) - Real.log x) * (x * (1 - x)) -
        (Real.binEntropy x) ^ 2 * (1 - 2 * x)) / (x * (1 - x)) ^ 2) x := by
    intro x hx; rw [interior_Ioc] at hx
    have hx1 : x ≠ 1 := by linarith [hx.2]
    have hbin : HasDerivAt (fun y : ℝ ↦ (Real.binEntropy y) ^ 2)
        (2 * Real.binEntropy x * (Real.log (1 - x) - Real.log x)) x :=
      ((Real.hasDerivAt_binEntropy hx.1.ne' hx1).pow 2).congr_deriv (by ring)
    have hprod : HasDerivAt (fun y : ℝ ↦ y * (1 - y)) (1 - 2 * x) x :=
      ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)).congr_deriv (by ring)
    exact hbin.div hprod (mul_pos hx.1 (by linarith [hx.2])).ne'
  have hmono : MonotoneOn q (Set.Ioc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 2)) hcont
      (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hderiv x hx).deriv]; rw [interior_Ioc] at hx
    have hnum : 2 * Real.binEntropy x * (Real.log (1 - x) - Real.log x) * (x * (1 - x)) -
        (Real.binEntropy x) ^ 2 * (1 - 2 * x) =
        Real.binEntropy x * (Real.negMulLog x - Real.negMulLog (1 - x)) := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
      ring
    rw [hnum]
    exact div_nonneg (mul_nonneg (Real.binEntropy_nonneg hx.1.le (by linarith [hx.2]))
      (aux_entropy_diff_nonneg hx.1.le hx.2.le)) (sq_nonneg _)
  have hle := hmono ⟨hp0, hp12⟩ (show (1 / 2 : ℝ) ∈ Set.Ioc 0 (1 / 2) by norm_num) hp12
  have hhalf : q (1 / 2) = 4 * (Real.log 2) ^ 2 := by
    dsimp [q]; rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]; ring
  rw [hhalf] at hle
  have h1 := (div_le_iff₀ (mul_pos hp0 (by linarith))).mp hle
  have h2 : (2 * Real.log 2 * Real.sqrt (p * (1 - p))) ^ 2 =
      4 * (Real.log 2) ^ 2 * (p * (1 - p)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hp.1 (by linarith))]; ring
  calc
    Real.binEntropy p = Real.sqrt ((Real.binEntropy p) ^ 2) :=
      (Real.sqrt_sq (Real.binEntropy_nonneg hp.1 hp.2)).symm
    _ ≤ Real.sqrt ((2 * Real.log 2 * Real.sqrt (p * (1 - p))) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [h1, h2])
    _ = 2 * Real.log 2 * Real.sqrt (p * (1 - p)) :=
      Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (Real.log_pos one_lt_two).le)
        (Real.sqrt_nonneg _))

/-- Base-$2$ binary entropy satisfies $H_{\mathrm{b},2}(p) \le 2 \sqrt{p(1 - p)}$ for every
$p \in [0, 1]$. -/
theorem binEntropyBits_le_two_mul_sqrt {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    binEntropyBits p ≤ 2 * Real.sqrt (p * (1 - p)) := by
  rw [binEntropyBits_def, div_le_iff₀ (Real.log_pos one_lt_two)]
  linarith [binEntropy_le_two_mul_log_two_mul_sqrt hp]

/-! ### General Posterior Fano Inequalities, Theorem 2, and Corollary 2 -/

private lemma prob_prod_measure_set_eq {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace (X → Y)] [MeasurableSingletonClass (X → Y)]
    (q : PMF X) (ρ μ : PMF (X → Y)) (S : Set (X × (X → Y) × (X → Y))) :
    (q.toMeasure.prod (ρ.toMeasure.prod μ.toMeasure)).real S =
      ∑ x : X, ∑ f : X → Y, ∑ g : X → Y,
        S.indicator (fun ω ↦ (q ω.1).toReal * (ρ ω.2.1).toReal * (μ ω.2.2).toReal) (x, f, g) := by
  classical
  let P : Measure (X × (X → Y) × (X → Y)) := q.toMeasure.prod (ρ.toMeasure.prod μ.toMeasure)
  have hs : P S = ∑ ω ∈ Finset.univ.filter (· ∈ S), P {ω} := by
    conv_lhs => rw [show S = ((Finset.univ.filter (· ∈ S) : Finset _) : Set _) by ext ω; simp,
      ← sum_measure_singleton]
  have hsing : ∀ (x : X) (f g : X → Y),
      (P {(x, f, g)}).toReal = (q x).toReal * (ρ f).toReal * (μ g).toReal := fun x f g ↦ by
    rw [show ({(x, f, g)} : Set _) = {x} ×ˢ ({(f, g)} : Set _) by
        ext ⟨a, b, c⟩; simp [Prod.ext_iff],
      Measure.prod_prod, show ({(f, g)} : Set _) = {f} ×ˢ {g} by ext ⟨b, c⟩; simp,
      Measure.prod_prod, PMF.toMeasure_apply_singleton q x (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton ρ f (measurableSet_singleton f),
      PMF.toMeasure_apply_singleton μ g (measurableSet_singleton g),
      ENNReal.toReal_mul, ENNReal.toReal_mul, mul_assoc]
  rw [Measure.real, hs, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _), Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun f _ ↦
    Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases hmem : (x, f, g) ∈ S
  · simp only [hmem, ite_true, Set.indicator_of_mem]; exact hsing x f g
  · simp [hmem]

private lemma posteriorDisagreement_harden_le
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (ρ μ : PMF (X → Y)) (q : PMF X) :
    posteriorDisagreement ρ (PMF.pure (hardenClassifier (aggregateClassifier ρ))) q ≤
      posteriorDisagreement ρ μ q := by
  rw [posteriorDisagreement_eq_one_sub_aggregateClassifier,
    posteriorDisagreement_eq_one_sub_aggregateClassifier]
  refine sub_le_sub_left (Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg) 1
  conv_rhs =>
    rw [Finset.sum_eq_single (hardenClassifier (aggregateClassifier ρ))
      (fun g _ hg ↦ by simp [PMF.pure_apply, hg]) (fun h ↦ (h (Finset.mem_univ _)).elim),
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hardenClassifier_prob_eq_sup']
  calc
    ∑ g : X → Y, (μ g).toReal * (aggregateClassifier ρ x (g x)).toReal ≤
        ∑ g : X → Y, (μ g).toReal *
          Finset.univ.sup' Finset.univ_nonempty (fun y ↦ (aggregateClassifier ρ x y).toReal) :=
      Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun y ↦ (aggregateClassifier ρ x y).toReal) (Finset.mem_univ (g x)))
        ENNReal.toReal_nonneg
    _ = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ (aggregateClassifier ρ x y).toReal) := by
      rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]

private lemma posteriorDisagreement_nonneg
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (ρ μ : PMF (X → Y)) (q : PMF X) :
    0 ≤ posteriorDisagreement ρ μ q := by
  rw [posteriorDisagreement_eq_sum_targetRisk]
  exact Finset.sum_nonneg fun f _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun g _ ↦ mul_nonneg ENNReal.toReal_nonneg (targetRisk_nonneg q f g))

private lemma posteriorDisagreement_bridge
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace (X → Y)] [MeasurableSingletonClass (X → Y)]
    (ρ μ : PMF (X → Y)) (q : PMF X) :
    Measurable (fun ω : X × (X → Y) × (X → Y) ↦ ω.2.1 ω.1) ∧
    Measurable (fun ω : X × (X → Y) × (X → Y) ↦ (ω.1, ω.2.2)) ∧
    Measurable (fun v : X × (X → Y) ↦ v.2 v.1) ∧
    InformationTheory.condEntropyRVReal
        (fun ω : X × (X → Y) × (X → Y) ↦ ω.2.1 ω.1)
        (fun ω : X × (X → Y) × (X → Y) ↦ (ω.1, ω.2.2))
        (q.toMeasure.prod (ρ.toMeasure.prod μ.toMeasure)) =
      Real.log 2 * ∑ x : X, (q x).toReal * shannonEntropyBits (aggregateClassifier ρ x) ∧
    (q.toMeasure.prod (ρ.toMeasure.prod μ.toMeasure)).real
        {ω : X × (X → Y) × (X → Y) |
          (fun v : X × (X → Y) ↦ v.2 v.1) (ω.1, ω.2.2) ≠ ω.2.1 ω.1} =
      posteriorDisagreement ρ μ q := by
  let P : Measure (X × (X → Y) × (X → Y)) := q.toMeasure.prod (ρ.toMeasure.prod μ.toMeasure)
  let U : X × (X → Y) × (X → Y) → Y := fun ω ↦ ω.2.1 ω.1
  let V : X × (X → Y) × (X → Y) → X × (X → Y) := fun ω ↦ (ω.1, ω.2.2)
  let gHat : X × (X → Y) → Y := fun v ↦ v.2 v.1
  have hU : Measurable U := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hV : Measurable V := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hgHat : Measurable gHat := fun _ _ ↦ (Set.toFinite _).measurableSet
  refine ⟨hU, hV, hgHat, ?_, ?_⟩
  · change InformationTheory.condEntropyRVReal U V P = _
    have hM_sing : ∀ (y : Y) (x : X) (g : X → Y),
        (P.map fun ω ↦ (U ω, V ω)).real {(y, (x, g))} =
          (q x).toReal * (μ g).toReal * (aggregateClassifier ρ x y).toReal := fun y x g ↦ by
      rw [Measure.real, Measure.map_apply (hU.prodMk hV) (measurableSet_singleton _),
        ← Measure.real, prob_prod_measure_set_eq]
      rw [Finset.sum_eq_single x _ (fun h ↦ (h (Finset.mem_univ x)).elim)]
      · rw [Finset.sum_comm]
        rw [Finset.sum_eq_single g _ (fun h ↦ (h (Finset.mem_univ g)).elim)]
        · rw [aggregateClassifier_toReal_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f' _ ↦ ?_
          by_cases hf' : f' x = y <;> simp [U, V, hf']; ring
        · intro g' _ hg'; simp [V, hg']
      · intro x' _ hx'; simp [V, hx']
    have hMsnd : ∀ (x : X) (g : X → Y),
        (P.map fun ω ↦ (U ω, V ω)).snd.real {(x, g)} = (q x).toReal * (μ g).toReal := fun x g ↦ by
      rw [Measure.snd_map_prodMk₀ hU.aemeasurable hV.aemeasurable, Measure.real,
        Measure.map_apply hV (measurableSet_singleton _), ← Measure.real,
        prob_prod_measure_set_eq]
      rw [Finset.sum_eq_single x _ (fun h ↦ (h (Finset.mem_univ x)).elim)]
      · rw [Finset.sum_comm]
        rw [Finset.sum_eq_single g _ (fun h ↦ (h (Finset.mem_univ g)).elim)]
        · simp [V, mul_comm _ (μ g).toReal, ← Finset.mul_sum, sum_pmf_toReal]
        · intro g' _ hg'; simp [V, hg']
      · intro x' _ hx'; simp [V, hx']
    rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def,
      Fintype.sum_prod_type]
    have hterm : ∀ (x : X) (g : X → Y) (y : Y),
        (P.map fun ω ↦ (U ω, V ω)).real {(y, (x, g))} *
          Real.log ((P.map fun ω ↦ (U ω, V ω)).snd.real {(x, g)} /
            (P.map fun ω ↦ (U ω, V ω)).real {(y, (x, g))}) =
        (q x).toReal * (μ g).toReal * Real.negMulLog (aggregateClassifier ρ x y).toReal := by
      intro x g y; rw [hM_sing y x g, hMsnd x g]
      set c := (q x).toReal * (μ g).toReal; set a := (aggregateClassifier ρ x y).toReal
      by_cases hc : c = 0
      · simp [hc]
      · by_cases ha : a = 0
        · simp [ha]
        · rw [show c / (c * a) = a⁻¹ by field_simp [hc, ha], Real.log_inv, Real.negMulLog]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_g : ∀ x : X,
        (∑ g : X → Y, (q x).toReal * (μ g).toReal *
          ∑ y : Y, Real.negMulLog (aggregateClassifier ρ x y).toReal) =
        (q x).toReal *
          InformationTheory.pmfShannonEntropyReal (aggregateClassifier ρ x) := fun x ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← InformationTheory.pmfShannonEntropyReal_def]
      rw [← Finset.sum_mul, sum_pmf_toReal]; simp
    simp_rw [hsum_g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [shannonEntropyBits_def]; field_simp [(Real.log_pos one_lt_two).ne']
  · change P.real {ω | gHat (V ω) ≠ U ω} = _
    rw [prob_prod_measure_set_eq, posteriorDisagreement_def]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hne : g x ≠ f x <;> simp [U, V, gHat, hne]; ring

/-- General $q$-ary Fano lower bound on `posteriorDisagreement` when $3 \le |\mathcal{Y}|$. -/
theorem posteriorDisagreement_ge_of_card_gt_two
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hcard : 3 ≤ Fintype.card Y) (ρ μ : PMF (X → Y)) (q : PMF X) :
    ((∑ x : X, (q x).toReal * shannonEntropyBits (aggregateClassifier ρ x)) - 1) /
        (Real.log (Fintype.card Y - 1 : ℝ) / Real.log 2) ≤
      posteriorDisagreement ρ μ q := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (X → Y) := ⊤
  have _ : MeasurableSingletonClass (X → Y) := ⟨fun _ ↦ trivial⟩
  let P : Measure (X × (X → Y) × (X → Y)) := q.toMeasure.prod (ρ.toMeasure.prod μ.toMeasure)
  obtain ⟨hU, hV, hgHat, hEnt, hErr⟩ := posteriorDisagreement_bridge ρ μ q
  have hFano := InformationTheory.div_log_card_sub_one_le_error hcard
    (hU.aemeasurable (μ := P)) (hV.aemeasurable (μ := P)) hgHat
  change (InformationTheory.condEntropyRVReal _ _ P - Real.log 2) / _ ≤ P.real _ at hFano
  rw [hEnt, hErr] at hFano
  refine hFano.trans_eq' ?_; field_simp [(Real.log_pos one_lt_two).ne']

/-- General binary Fano lower bound on `posteriorDisagreement` when $|\mathcal{Y}| = 2$. -/
theorem posteriorDisagreement_ge_of_card_two
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (hcard : Fintype.card Y = 2) (ρ μ : PMF (X → Y)) (q : PMF X) :
    (∑ x : X, (q x).toReal * shannonEntropyBits (aggregateClassifier ρ x)) ^ 2 / 4 +
        (posteriorDisagreement ρ (PMF.pure (hardenClassifier (aggregateClassifier ρ))) q) ^ 2 ≤
      posteriorDisagreement ρ μ q := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (X → Y) := ⊤
  have _ : MeasurableSingletonClass (X → Y) := ⟨fun _ ↦ trivial⟩
  let P : Measure (X × (X → Y) × (X → Y)) := q.toMeasure.prod (ρ.toMeasure.prod μ.toMeasure)
  obtain ⟨hU, hV, hgHat, hEnt, hErr⟩ := posteriorDisagreement_bridge ρ μ q
  have hFano := InformationTheory.condEntropyRVReal_le_binEntropy_of_card_two hcard
    (hU.aemeasurable (μ := P)) (hV.aemeasurable (μ := P)) hgHat
  change InformationTheory.condEntropyRVReal _ _ P ≤ Real.binEntropy (P.real _) at hFano
  rw [hEnt, hErr] at hFano
  set U_bits := ∑ x : X, (q x).toReal * shannonEntropyBits (aggregateClassifier ρ x)
  set e := posteriorDisagreement ρ μ q
  set e_opt := posteriorDisagreement ρ (PMF.pure (hardenClassifier (aggregateClassifier ρ))) q
  have he_nn : 0 ≤ e := posteriorDisagreement_nonneg ρ μ q
  have he_le1 : e ≤ 1 := by
    rw [← hErr]; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hU_nn : 0 ≤ U_bits :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (shannonEntropyBits_nonneg _)
  have hU_le : U_bits ≤ binEntropyBits e := by
    rw [binEntropyBits_def, le_div_iff₀ (Real.log_pos one_lt_two)]; linarith [hFano]
  have hbin := hU_le.trans (binEntropyBits_le_two_mul_sqrt ⟨he_nn, he_le1⟩)
  have hU_sq : U_bits ^ 2 ≤ 4 * (e * (1 - e)) := by
    have hsq := pow_le_pow_left₀ hU_nn hbin 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg he_nn (sub_nonneg.mpr he_le1))] at hsq; linarith
  have he_opt_sq : e_opt ^ 2 ≤ e ^ 2 :=
    pow_le_pow_left₀ (posteriorDisagreement_nonneg _ _ _)
      (posteriorDisagreement_harden_le ρ μ q) 2
  linarith

section TheoremTwo
variable [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- Theorem 2 (`thm:LB_mn`), $k > 2$: for $|\mathcal{Y}| \ge 3$, every learner
$\mathscr{A}_{m,n}$, sample $s_{m,n}$, and target distribution $q$,
$\frac{U(s_{m,n}, q) - 1}{\log_2(|\mathcal{Y}| - 1)} \le e(\mathscr{A}_{m,n}; s_{m,n}, q)$. -/
theorem sampleWiseRisk_ge_ptlu_sub_one_div_log (hcard : 3 ≤ Fintype.card Y)
    (π : UDAClass α X Y) (A : Learner X Y m n) (s : UDASample X Y m n) (q : PMF X) :
    (ptlu π s q - 1) / (Real.log (Fintype.card Y - 1 : ℝ) / Real.log 2) ≤
      sampleWiseRisk π A s q := by
  rw [ptlu_def, sampleWiseRisk_def]
  exact posteriorDisagreement_ge_of_card_gt_two hcard (posteriorClassifier π s) (A s) q

/-- Theorem 2 (`thm:LB_mn`), $k = 2$: for $|\mathcal{Y}| = 2$, every learner
$\mathscr{A}_{m,n}$, sample $s_{m,n}$, and target distribution $q$,
$\frac{U(s_{m,n}, q)^2}{4} + e^*(s_{m,n}, q)^2 \le e(\mathscr{A}_{m,n}; s_{m,n}, q)$. -/
theorem sampleWiseRisk_ge_ptlu_sq_div_four_add_optimal_sq (hcard : Fintype.card Y = 2)
    (π : UDAClass α X Y) (A : Learner X Y m n) (s : UDASample X Y m n) (q : PMF X) :
    (ptlu π s q) ^ 2 / 4 + (optimalSampleWiseRisk π s q) ^ 2 ≤
      sampleWiseRisk π A s q := by
  rw [ptlu_def, optimalSampleWiseRisk_def, sampleWiseRisk_def, sampleWiseRisk_def,
    optimalLearner_def, posteriorHardenedClassifier_def, posteriorAggregatedClassifier_def]
  exact posteriorDisagreement_ge_of_card_two hcard (posteriorClassifier π s) (A s) q

end TheoremTwo

section CorollaryTwo
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- Corollary 2 (`coro:LB_infty`), $k > 2$: for $|\mathcal{Y}| \ge 3$, every infinite-sample
learner $\mathscr{A}_\infty$ and observation $(a, \hat{f})$,
$\frac{U(p_a, q_a, \hat{f}) - 1}{\log_2(|\mathcal{Y}| - 1)} \le
e(\mathscr{A}_\infty; p_a, q_a, \hat{f})$. -/
theorem infiniteSampleWiseRisk_ge_infinitePtlu_sub_one_div_log (hcard : 3 ≤ Fintype.card Y)
    (π : UDAClass α X Y) (A : InfiniteLearner α π.sourceDist Y) (a : α)
    (fp : RestrictedClassifier (π.sourceDist a) Y) :
    (infinitePtlu π a fp (π.targetDist a) - 1) /
        (Real.log (Fintype.card Y - 1 : ℝ) / Real.log 2) ≤
      infiniteSampleWiseRisk π A a fp := by
  rw [infinitePtlu_def, infiniteSampleWiseRisk_def]
  exact posteriorDisagreement_ge_of_card_gt_two hcard
    (infinitePosteriorClassifier π a fp) (A a fp) (π.targetDist a)

/-- Corollary 2 (`coro:LB_infty`), $k = 2$: for $|\mathcal{Y}| = 2$, every infinite-sample
learner $\mathscr{A}_\infty$ and observation $(a, \hat{f})$,
$\frac{U(p_a, q_a, \hat{f})^2}{4} + e^*(p_a, q_a, \hat{f})^2 \le
e(\mathscr{A}_\infty; p_a, q_a, \hat{f})$. -/
theorem infiniteSampleWiseRisk_ge_infinitePtlu_sq_div_four_add_optimal_sq
    (hcard : Fintype.card Y = 2) (π : UDAClass α X Y) (A : InfiniteLearner α π.sourceDist Y)
    (a : α) (fp : RestrictedClassifier (π.sourceDist a) Y) :
    (infinitePtlu π a fp (π.targetDist a)) ^ 2 / 4 +
        (optimalInfiniteSampleWiseRisk π a fp) ^ 2 ≤
      infiniteSampleWiseRisk π A a fp := by
  rw [infinitePtlu_def, optimalInfiniteSampleWiseRisk_def, infiniteSampleWiseRisk_def,
    infiniteSampleWiseRisk_def, optimalInfiniteLearner_def,
    infinitePosteriorHardenedClassifier_def, infinitePosteriorAggregatedClassifier_def]
  exact posteriorDisagreement_ge_of_card_two hcard
    (infinitePosteriorClassifier π a fp) (A a fp) (π.targetDist a)

end CorollaryTwo

section MeasureTheoremTwo

private theorem measureReal_ne_eq_one_sub_aggregateClassifierMeas_local
    {Θ X Y : Type*} [MeasurableSpace Θ] [Fintype Y]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (F : Θ → X → Y)
    (hF : ∀ x : X, ∀ y : Y, MeasurableSet {θ : Θ | F θ x = y}) (x : X) (y : Y) :
    μ.real {θ : Θ | F θ x ≠ y} = 1 - (aggregateClassifierMeas μ F hF x y).toReal := by
  have hcompl : {θ : Θ | F θ x ≠ y} = {θ : Θ | F θ x = y}ᶜ := by ext θ; simp
  rw [hcompl, Measure.real, measure_compl (hF x y) (measure_ne_top μ _), measure_univ,
    ENNReal.toReal_sub_of_le ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
      ENNReal.one_ne_top,
    ENNReal.toReal_one, aggregateClassifierMeas_toReal, Measure.real]

private lemma pmf_fano_equiv_aux [Fintype Y] [DecidableEq Y] [Nonempty Y] (p r : PMF Y) :
    let e : (Unit → Y) ≃ Y :=
      { toFun := fun f ↦ f ()
        invFun := fun y _ ↦ y
        left_inv := fun _ ↦ funext fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let ρ : PMF (Unit → Y) := p.map e.symm
    let μ : PMF (Unit → Y) := r.map e.symm
    aggregateClassifier ρ () = p ∧
    posteriorDisagreement ρ μ (PMF.pure ()) =
      1 - ∑ y : Y, (r y).toReal * (p y).toReal ∧
    posteriorDisagreement ρ (PMF.pure (hardenClassifier (aggregateClassifier ρ)))
        (PMF.pure ()) =
      1 - Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ (p y).toReal) := by
  intro e ρ μ
  have hagg : aggregateClassifier ρ () = p := by
    rw [aggregateClassifier_apply]; dsimp [ρ]; rw [PMF.map_comp]
    exact PMF.map_id p
  have hμ : ∀ g : Unit → Y, μ g = r (e g) := fun g ↦ by
    dsimp [μ]; rw [PMF.map_apply]
    rw [tsum_eq_single (e g)]
    · simp [e.symm_apply_apply]
    · intro y hy; have hne : g ≠ e.symm y := fun h ↦ hy (by rw [h, e.apply_symm_apply])
      simp [hne]
  refine ⟨hagg, ?_, ?_⟩
  · rw [posteriorDisagreement_eq_one_sub_aggregateClassifier, Finset.univ_unique,
      Finset.sum_singleton, PUnit.default_eq_unit, PMF.pure_apply_self, ENNReal.toReal_one,
      one_mul, hagg]
    simp_rw [hμ]
    change 1 - ∑ g : Unit → Y, (r (e g)).toReal * (p (e g)).toReal = _
    rw [Fintype.sum_equiv e _ (fun y ↦ (r y).toReal * (p y).toReal) (fun _ ↦ rfl)]
  · rw [posteriorDisagreement_eq_one_sub_aggregateClassifier, Finset.univ_unique,
      Finset.sum_singleton, PUnit.default_eq_unit, PMF.pure_apply_self, ENNReal.toReal_one,
      one_mul]
    rw [Finset.sum_eq_single (hardenClassifier (aggregateClassifier ρ))
      (fun g _ hg ↦ by simp [PMF.pure_apply, hg]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hardenClassifier_prob_eq_sup', hagg]

/-- Pointwise $q$-ary Fano lower bound on a single `PMF Y` distribution when $3 \le |\mathcal{Y}|$.
-/
theorem pmf_fano_ge_of_card_gt_two [Fintype Y] (hcard : 3 ≤ Fintype.card Y) (p r : PMF Y) :
    (shannonEntropyBits p - 1) / (Real.log (Fintype.card Y - 1 : ℝ) / Real.log 2) ≤
      1 - ∑ y : Y, (r y).toReal * (p y).toReal := by
  classical
  have hne : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  let e : (Unit → Y) ≃ Y :=
    { toFun := fun f ↦ f ()
      invFun := fun y _ ↦ y
      left_inv := fun _ ↦ funext fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  obtain ⟨hagg, hpd, _⟩ := pmf_fano_equiv_aux p r
  have hFano := posteriorDisagreement_ge_of_card_gt_two hcard
    (p.map e.symm) (r.map e.symm) (PMF.pure ())
  rw [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, PMF.pure_apply_self,
    ENNReal.toReal_one, one_mul] at hFano
  change (shannonEntropyBits (aggregateClassifier (p.map e.symm) ()) - 1) / _ ≤ _ at hFano
  rwa [hagg, hpd] at hFano

/-- Pointwise binary Fano lower bound on a `PMF Y` distribution when $|\mathcal{Y}| = 2$. -/
theorem pmf_binary_fano_ge [Fintype Y] [Nonempty Y] (hcard : Fintype.card Y = 2)
    (p r : PMF Y) :
    (shannonEntropyBits p) ^ 2 / 4 +
        (1 - Finset.univ.sup' Finset.univ_nonempty (fun y : Y ↦ (p y).toReal)) ^ 2 ≤
      1 - ∑ y : Y, (r y).toReal * (p y).toReal := by
  classical
  let e : (Unit → Y) ≃ Y :=
    { toFun := fun f ↦ f ()
      invFun := fun y _ ↦ y
      left_inv := fun _ ↦ funext fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  obtain ⟨hagg, hpd, hopt⟩ := pmf_fano_equiv_aux p r
  have hFano := posteriorDisagreement_ge_of_card_two hcard
    (p.map e.symm) (r.map e.symm) (PMF.pure ())
  rw [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, PMF.pure_apply_self,
    ENNReal.toReal_one, one_mul] at hFano
  change (shannonEntropyBits (aggregateClassifier (p.map e.symm) ())) ^ 2 / 4 + _ ≤ _
    at hFano
  rwa [hagg, hpd, hopt] at hFano

private lemma pointwise_measureSampleWiseRisk_eq
    {Θ Ξ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ] [Fintype Y] [Nonempty Y]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (F : Θ → X → Y)
    (hF : ∀ x : X, ∀ y : Y, MeasurableSet {θ : Θ | F θ x = y})
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (G : Ξ → X → Y) (x : X)
    (hMeasG : Integrable (fun ξ ↦ μ.real {θ : Θ | F θ x ≠ G ξ x}) ν) :
    ∃ r : PMF Y,
      (∫ ξ, μ.real {θ : Θ | F θ x ≠ G ξ x} ∂ν) =
        1 - ∑ y : Y, (r y).toReal * (aggregateClassifierMeas μ F hF x y).toReal := by
  classical
  let p : PMF Y := aggregateClassifierMeas μ F hF x
  let φ : Ξ → ℝ := fun ξ ↦ μ.real {θ : Θ | F θ x ≠ G ξ x}
  let φ₀ : Ξ → ℝ := hMeasG.aestronglyMeasurable.mk φ
  have hφ₀_meas : Measurable φ₀ := hMeasG.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hφ_ae : φ =ᵐ[ν] φ₀ := hMeasG.aestronglyMeasurable.ae_eq_mk
  let S : Finset ℝ := Finset.univ.image (fun y : Y ↦ 1 - (p y).toReal)
  let pickY : ℝ → Y := fun s ↦
    if hs : s ∈ (S : Set ℝ) then (Finset.mem_image.mp hs).choose else Classical.arbitrary Y
  let G' : Ξ → Y := fun ξ ↦ pickY (φ₀ ξ)
  have hG'm : ∀ (_u : Unit) (y : Y), MeasurableSet {ξ : Ξ | G' ξ = y} := fun _ y ↦ by
    have hset : MeasurableSet {s : ℝ | pickY s = y} := by
      by_cases hy : y = Classical.arbitrary Y
      · have hsub : {s : ℝ | pickY s = y}ᶜ ⊆ (S : Set ℝ) := fun s hs ↦ by
          by_contra hsS
          have hp : pickY s = Classical.arbitrary Y := by
            dsimp only [pickY]; exact dite_eq_right hsS
          exact hs (by simp [hp, hy])
        exact ((S.finite_toSet.subset hsub).measurableSet).of_compl
      · have hsub : {s : ℝ | pickY s = y} ⊆ (S : Set ℝ) := fun s hs ↦ by
          by_contra hsS
          have hp : pickY s = Classical.arbitrary Y := by
            dsimp only [pickY]; exact dite_eq_right hsS
          exact hy (hs.symm.trans hp)
        exact (S.finite_toSet.subset hsub).measurableSet
    exact hset.preimage hφ₀_meas
  let r : PMF Y := aggregateClassifierMeas ν (fun ξ (_ : Unit) ↦ G' ξ) hG'm ()
  refine ⟨r, ?_⟩
  have hφ_eq : φ =ᵐ[ν] fun ξ ↦ 1 - (p (G' ξ)).toReal := by
    filter_upwards [hφ_ae] with ξ hξ
    have hmem : φ ξ ∈ (S : Set ℝ) :=
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨G ξ x, Finset.mem_univ _,
        (measureReal_ne_eq_one_sub_aggregateClassifierMeas_local μ F hF x (G ξ x)).symm⟩)
    rw [hξ] at hmem
    have hpick : 1 - (p (pickY (φ₀ ξ))).toReal = φ₀ ξ := by
      dsimp only [pickY]; rw [dite_eq_left hmem]
      exact (Finset.mem_image.mp hmem).choose_spec.2
    change φ ξ = 1 - (p (pickY (φ₀ ξ))).toReal
    rw [hpick, hξ]
  have hsum_ind : ∀ ξ : Ξ,
      (p (G' ξ)).toReal =
        ∑ y : Y, ({ξ' : Ξ | G' ξ' = y}).indicator (fun _ ↦ (p y).toReal) ξ := fun ξ ↦ by
    rw [Finset.sum_eq_single (G' ξ)
      (fun y _ hy ↦ by simp [Set.indicator_of_notMem, hy.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  have hint_ind : ∀ y : Y,
      Integrable (({ξ' : Ξ | G' ξ' = y}).indicator (fun _ ↦ (p y).toReal)) ν := fun y ↦
    (integrable_const ((p y).toReal)).indicator (hG'm () y)
  have hint_p : Integrable (fun ξ ↦ (p (G' ξ)).toReal) ν := by
    have hfun : (fun ξ ↦ (p (G' ξ)).toReal) =
        fun ξ ↦ ∑ y : Y, ({ξ' : Ξ | G' ξ' = y}).indicator (fun _ ↦ (p y).toReal) ξ :=
      funext hsum_ind
    rw [hfun]; exact integrable_finsetSum Finset.univ fun y _ ↦ hint_ind y
  have hint_sum : (∫ ξ, (p (G' ξ)).toReal ∂ν) = ∑ y : Y, (r y).toReal * (p y).toReal := by
    simp_rw [hsum_ind]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun y _ ↦ hint_ind y]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [MeasureTheory.integral_indicator (hG'm () y), setIntegral_const, smul_eq_mul,
      ← aggregateClassifierMeas_toReal ν (fun ξ (_ : Unit) ↦ G' ξ) hG'm () y]
  calc
    ∫ ξ, μ.real {θ : Θ | F θ x ≠ G ξ x} ∂ν = ∫ ξ, φ ξ ∂ν := rfl
    _ = ∫ ξ, (1 - (p (G' ξ)).toReal) ∂ν := integral_congr_ae hφ_eq
    _ = (∫ _ : Ξ, (1 : ℝ) ∂ν) - ∫ ξ, (p (G' ξ)).toReal ∂ν :=
      integral_sub (integrable_const 1) hint_p
    _ = 1 - ∑ y : Y, (r y).toReal * (p y).toReal := by
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul, hint_sum]

/-- General measurable-space Theorem 2 (`thm:LB_mn`) and Corollary 2 (`coro:LB_infty`), $k > 2$:
for arbitrary measurable spaces `Θ`, `Ξ`, `X`, finite label type `Y` with $3 \le |\mathcal{Y}|$,
and any probability measures `μ` on `Θ`, `ν` on `Ξ`, and `q` on `X`,
$\frac{U(\mu, q) - 1}{\log_2(|\mathcal{Y}| - 1)} \le e(\nu; \mu, q)$. -/
theorem measureSampleWiseRisk_ge_ptluMeas_sub_one_div_log
    {Θ Ξ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ] [MeasurableSpace X]
    [Fintype Y] [Nonempty Y] (hcard : 3 ≤ Fintype.card Y)
    (μ : Measure Θ) [IsProbabilityMeasure μ] (F : Θ → X → Y)
    (hF : ∀ x : X, ∀ y : Y, MeasurableSet {θ : Θ | F θ x = y})
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (G : Ξ → X → Y)
    (q : Measure X) [IsProbabilityMeasure q]
    (hIntPtlu : Integrable (fun x ↦ shannonEntropyBits (aggregateClassifierMeas μ F hF x)) q)
    (hIntG : Integrable (fun x ↦ ∫ ξ, μ.real {θ : Θ | F θ x ≠ G ξ x} ∂ν) q)
    (hMeasG : ∀ x : X, Integrable (fun ξ ↦ μ.real {θ : Θ | F θ x ≠ G ξ x}) ν) :
    (ptluMeas μ F hF q - 1) / (Real.log (Fintype.card Y - 1 : ℝ) / Real.log 2) ≤
      measureSampleWiseRisk μ F ν G q := by
  let den : ℝ := Real.log (Fintype.card Y - 1 : ℝ) / Real.log 2
  have hpt : ∀ x : X,
      (shannonEntropyBits (aggregateClassifierMeas μ F hF x) - 1) / den ≤
        ∫ ξ, μ.real {θ : Θ | F θ x ≠ G ξ x} ∂ν := fun x ↦ by
    obtain ⟨r, hr⟩ := pointwise_measureSampleWiseRisk_eq μ F hF ν G x (hMeasG x)
    rw [hr]
    exact pmf_fano_ge_of_card_gt_two hcard (aggregateClassifierMeas μ F hF x) r
  have hint_lhs : Integrable
      (fun x ↦ (shannonEntropyBits (aggregateClassifierMeas μ F hF x) - 1) / den) q :=
    (hIntPtlu.sub (integrable_const 1)).div_const den
  have hmono := integral_mono hint_lhs hIntG hpt
  rw [integral_div, integral_sub hIntPtlu (integrable_const 1), integral_const, smul_eq_mul,
    probReal_univ, mul_one] at hmono
  rw [ptluMeas_def, measureSampleWiseRisk_def]
  exact hmono

/-- General measurable-space Theorem 2 (`thm:LB_mn`) and Corollary 2 (`coro:LB_infty`), $k = 2$:
for arbitrary measurable spaces `Θ`, `Ξ`, `X`, binary label type `Y` ($|\mathcal{Y}| = 2$), and
any probability measures `μ` on `Θ`, `ν` on `Ξ`, and `q` on `X`,
$\frac{U(\mu, q)^2}{4} + e^*(\mu, q)^2 \le e(\nu; \mu, q)$. -/
theorem measureSampleWiseRisk_ge_ptluMeas_sq_div_four_add_optimal_sq
    {Θ Ξ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ] [MeasurableSpace X]
    [Fintype Y] [Nonempty Y] (hcard : Fintype.card Y = 2)
    (μ : Measure Θ) [IsProbabilityMeasure μ] (F : Θ → X → Y)
    (hF : ∀ x : X, ∀ y : Y, MeasurableSet {θ : Θ | F θ x = y})
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (G : Ξ → X → Y)
    (q : Measure X) [IsProbabilityMeasure q]
    (hIntPtlu : Integrable (fun x ↦ shannonEntropyBits (aggregateClassifierMeas μ F hF x)) q)
    (hIntOpt : Integrable (fun x ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun y ↦ (aggregateClassifierMeas μ F hF x y).toReal)) q)
    (hIntG : Integrable (fun x ↦ ∫ ξ, μ.real {θ : Θ | F θ x ≠ G ξ x} ∂ν) q)
    (hMeasG : ∀ x : X, Integrable (fun ξ ↦ μ.real {θ : Θ | F θ x ≠ G ξ x}) ν) :
    (ptluMeas μ F hF q) ^ 2 / 4 + (measureOptimalSampleWiseRisk μ F hF q) ^ 2 ≤
      measureSampleWiseRisk μ F ν G q := by
  let u : X → ℝ := fun x ↦ shannonEntropyBits (aggregateClassifierMeas μ F hF x)
  let v : X → ℝ := fun x ↦ 1 - Finset.univ.sup' Finset.univ_nonempty
    (fun y ↦ (aggregateClassifierMeas μ F hF x y).toReal)
  have hu_bound : ∀ x : X, ‖u x‖ ≤ 1 := fun x ↦ by
    have hnn := shannonEntropyBits_nonneg (aggregateClassifierMeas μ F hF x)
    have hle := shannonEntropyBits_le_log_card (aggregateClassifierMeas μ F hF x)
    rw [hcard, Nat.cast_ofNat, div_self (Real.log_pos one_lt_two).ne'] at hle
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hle
  have hv_bound : ∀ x : X, ‖v x‖ ≤ 1 := fun x ↦ by
    have hprob_nn : ∀ y : Y, 0 ≤ (aggregateClassifierMeas μ F hF x y).toReal :=
      fun _ ↦ ENNReal.toReal_nonneg
    have hprob_le : ∀ y : Y, (aggregateClassifierMeas μ F hF x y).toReal ≤ 1 := fun y ↦ by
      rw [aggregateClassifierMeas_toReal]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun y ↦ (aggregateClassifierMeas μ F hF x y).toReal) :=
      le_trans (hprob_nn (Classical.arbitrary Y))
        (Finset.le_sup' (fun y ↦ (aggregateClassifierMeas μ F hF x y).toReal) (Finset.mem_univ _))
    have hsup_le : Finset.univ.sup' Finset.univ_nonempty
        (fun y ↦ (aggregateClassifierMeas μ F hF x y).toReal) ≤ 1 :=
      Finset.sup'_le _ _ fun y _ ↦ hprob_le y
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsup_le)]
    linarith
  have hu_mem : MemLp u 2 q := MemLp.of_bound hIntPtlu.aestronglyMeasurable 1 (ae_of_all _ hu_bound)
  have hv_int : Integrable v q := (integrable_const (1 : ℝ)).sub hIntOpt
  have hv_mem : MemLp v 2 q := MemLp.of_bound hv_int.aestronglyMeasurable 1 (ae_of_all _ hv_bound)
  have hu_jensen : (∫ x, u x ∂q) ^ 2 ≤ ∫ x, (u x) ^ 2 ∂q := by
    have hvar : 0 ≤ Var[u; q] := variance_nonneg u q
    rw [variance_eq_sub hu_mem] at hvar
    simp only [Pi.pow_apply] at hvar
    linarith
  have hv_jensen : (∫ x, v x ∂q) ^ 2 ≤ ∫ x, (v x) ^ 2 ∂q := by
    have hvar : 0 ≤ Var[v; q] := variance_nonneg v q
    rw [variance_eq_sub hv_mem] at hvar
    simp only [Pi.pow_apply] at hvar
    linarith
  have hv_eq : (∫ x, v x ∂q) = measureOptimalSampleWiseRisk μ F hF q := by
    rw [measureOptimalSampleWiseRisk_def, integral_sub (integrable_const (1 : ℝ)) hIntOpt,
      integral_const, smul_eq_mul, probReal_univ, mul_one]
  have hpt : ∀ x : X, (u x) ^ 2 / 4 + (v x) ^ 2 ≤ ∫ ξ, μ.real {θ : Θ | F θ x ≠ G ξ x} ∂ν :=
    fun x ↦ by
      obtain ⟨r, hr⟩ := pointwise_measureSampleWiseRisk_eq μ F hF ν G x (hMeasG x)
      rw [hr]
      exact pmf_binary_fano_ge hcard (aggregateClassifierMeas μ F hF x) r
  have hint_sq : Integrable (fun x ↦ (u x) ^ 2 / 4 + (v x) ^ 2) q :=
    (hu_mem.integrable_sq.div_const 4).add hv_mem.integrable_sq
  have hmono := integral_mono hint_sq hIntG hpt
  rw [integral_add (hu_mem.integrable_sq.div_const 4) hv_mem.integrable_sq, integral_div] at hmono
  calc
    (ptluMeas μ F hF q) ^ 2 / 4 + (measureOptimalSampleWiseRisk μ F hF q) ^ 2
        = (∫ x, u x ∂q) ^ 2 / 4 + (∫ x, v x ∂q) ^ 2 := by rw [ptluMeas_def, hv_eq]
    _ ≤ (∫ x, (u x) ^ 2 ∂q) / 4 + (∫ x, (v x) ^ 2 ∂q) :=
      add_le_add (div_le_div_of_nonneg_right hu_jensen (by norm_num)) hv_jensen
    _ ≤ measureSampleWiseRisk μ F ν G q := by rw [measureSampleWiseRisk_def]; exact hmono

end MeasureTheoremTwo

/-! ### Theorem 3 (`thm:R(g)`): Chebyshev Lower Tail and Literal Eq. (155) Counterexample -/

/-- One-sided Chebyshev lower-tail inequality for any $L^2$ measurable real random variable `Z` on
a probability space: $\Pr(Z \ge \mathbb{E}[Z] - \sqrt{\mathrm{Var}(Z)/\delta}) \ge 1 - \delta$
for $\delta > 0$. -/
theorem measureReal_integral_sub_sqrt_div_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) (hZm : Measurable Z) {δ : ℝ}
    (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | (∫ ω', Z ω' ∂μ) - Real.sqrt (Var[Z; μ] / δ) ≤ Z ω} := by
  set E := ∫ ω', Z ω' ∂μ
  set V := Var[Z; μ]
  set T : Set Ω := {ω | Z ω < E - Real.sqrt (V / δ)}
  have hT_meas : MeasurableSet T := hZm measurableSet_Iio
  have hcompl : {ω | E - Real.sqrt (V / δ) ≤ Z ω} = Tᶜ := by ext ω; simp [T]
  rw [hcompl, Measure.real, measure_compl hT_meas (measure_ne_top μ _), measure_univ,
    ENNReal.toReal_sub_of_le ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
      ENNReal.one_ne_top,
    ENNReal.toReal_one]
  refine sub_le_sub_left ?_ 1
  rcases eq_or_lt_of_le (variance_nonneg Z μ) with hV0 | hVpos
  · have hae : ∀ᵐ ω ∂μ, Z ω = E := ae_eq_integral_of_variance_eq_zero hZ hV0.symm
    have hnull : μ T = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
      have hlt : Z ω < E := by
        dsimp only [T, V] at hω; rw [← hV0, zero_div, Real.sqrt_zero, sub_zero] at hω; exact hω
      exact ne_of_lt hlt
    rw [hnull, ENNReal.toReal_zero]; exact hδ.le
  · set c := Real.sqrt (V / δ)
    have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hVpos hδ)
    have hsub : T ⊆ {ω | c ≤ |Z ω - E|} := fun ω hω ↦ by
      rw [Set.mem_ofPred_eq] at hω ⊢
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    have hcheb := (measure_mono hsub).trans (meas_ge_le_variance_div_sq hZ hc)
    have hcheb' : (μ T).toReal ≤ (ENNReal.ofReal (Var[Z; μ] / c ^ 2)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    have hvc : Var[Z; μ] / c ^ 2 = δ := by
      dsimp only [c, V]
      rw [Real.sq_sqrt (div_pos hVpos hδ).le]
      field_simp [hVpos.ne', hδ.ne']
    rwa [hvc, ENNReal.toReal_ofReal hδ.le] at hcheb'

private lemma pmf_integral_eq_sum {β : Type*} [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (p : PMF β) (φ : β → ℝ) :
    (∫ b, φ b ∂p.toMeasure) = ∑ b : β, (p b).toReal * φ b := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [smul_eq_mul, Measure.real, PMF.toMeasure_apply_singleton p b (measurableSet_singleton b)]

private lemma pmf_measureReal_set_eq_sum {β : Type*} [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (p : PMF β) (S : Set β) :
    p.toMeasure.real S = ∑ b : β, S.indicator (fun b ↦ (p b).toReal) b := by
  classical
  have hs : S = ((Finset.univ.filter (· ∈ S) : Finset β) : Set β) := by ext b; simp
  rw [Measure.real, hs, ← sum_measure_singleton,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top p.toMeasure _), Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b ∈ S <;>
    simp [hb, PMF.toMeasure_apply_singleton p b (measurableSet_singleton b)]

section TheoremThree
variable [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
variable [MeasurableSpace (X → Y)] [MeasurableSingletonClass (X → Y)]

/-- Posterior expectation of `f ↦ targetRisk q f g` under `(posteriorClassifier π s).toMeasure`
equals the sample-wise risk of the deterministic learner returning `g`. -/
theorem integral_targetRisk_posteriorClassifier (π : UDAClass α X Y)
    (s : UDASample X Y m n) (q : PMF X) (g : X → Y) :
    (∫ f, targetRisk q f g ∂(posteriorClassifier π s).toMeasure) =
      sampleWiseRisk π (fun _ ↦ PMF.pure g) s q := by
  rw [pmf_integral_eq_sum, sampleWiseRisk_eq_sum_targetRisk]
  refine Finset.sum_congr rfl fun f _ ↦ congr_arg ((posteriorClassifier π s f).toReal * ·) ?_
  rw [Finset.sum_eq_single g (fun g' _ hg' ↦ by simp [PMF.pure_apply, hg'])
    (fun h ↦ (h (Finset.mem_univ g)).elim)]
  simp

/-- Chebyshev one-sided lower tail for the target risk `targetRisk q f g` under the posterior
distribution `(posteriorClassifier π s).toMeasure`. -/
theorem prob_targetRisk_ge_expectation_sub_sqrt (π : UDAClass α X Y)
    (s : UDASample X Y m n) (q : PMF X) (g : X → Y) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (posteriorClassifier π s).toMeasure.real
      {f : X → Y |
        (∫ f', targetRisk q f' g ∂(posteriorClassifier π s).toMeasure) -
          Real.sqrt (Var[fun f' ↦ targetRisk q f' g; (posteriorClassifier π s).toMeasure] / δ)
        ≤ targetRisk q f g} := by
  have hmeas : Measurable (fun f' : X → Y ↦ targetRisk q f' g) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have hmemLp : MemLp (fun f' : X → Y ↦ targetRisk q f' g) 2
      (posteriorClassifier π s).toMeasure :=
    MemLp.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun f' ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (targetRisk_nonneg q f' g)]
      exact targetRisk_le_one q f' g)
  exact measureReal_integral_sub_sqrt_div_le (posteriorClassifier π s).toMeasure hmemLp hmeas hδ

/-- Repaired Theorem 3 (`thm:R(g)`), $k > 2$: for $|\mathcal{Y}| \ge 3$, every classifier
$g : \mathcal{X} \to \mathcal{Y}$, and $\delta > 0$. -/
theorem prob_targetRisk_ge_ptlu_sub_one_div_log_sub_sqrt (hcard : 3 ≤ Fintype.card Y)
    (π : UDAClass α X Y) (s : UDASample X Y m n) (q : PMF X) (g : X → Y)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (posteriorClassifier π s).toMeasure.real
      {f : X → Y |
        (ptlu π s q - 1) / (Real.log (Fintype.card Y - 1 : ℝ) / Real.log 2) -
          Real.sqrt (Var[fun f' ↦ targetRisk q f' g; (posteriorClassifier π s).toMeasure] / δ)
        ≤ targetRisk q f g} := by
  refine (prob_targetRisk_ge_expectation_sub_sqrt π s q g hδ).trans (measureReal_mono ?_)
  intro f hf
  have hlb := sampleWiseRisk_ge_ptlu_sub_one_div_log hcard π (fun _ ↦ PMF.pure g) s q
  rw [← integral_targetRisk_posteriorClassifier] at hlb
  exact le_trans (sub_le_sub_right hlb _) hf

/-- Repaired Theorem 3 (`thm:R(g)`), $k = 2$: for $|\mathcal{Y}| = 2$, every classifier
$g : \mathcal{X} \to \mathcal{Y}$, and $\delta > 0$, using `optimalSampleWiseRisk π s q`
($e^*(s_{m,n}, q)$). -/
theorem prob_targetRisk_ge_ptlu_sq_div_four_add_optimal_sq_sub_sqrt
    (hcard : Fintype.card Y = 2) (π : UDAClass α X Y) (s : UDASample X Y m n) (q : PMF X)
    (g : X → Y) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (posteriorClassifier π s).toMeasure.real
      {f : X → Y |
        (ptlu π s q) ^ 2 / 4 + (optimalSampleWiseRisk π s q) ^ 2 -
          Real.sqrt (Var[fun f' ↦ targetRisk q f' g; (posteriorClassifier π s).toMeasure] / δ)
        ≤ targetRisk q f g} := by
  refine (prob_targetRisk_ge_expectation_sub_sqrt π s q g hδ).trans (measureReal_mono ?_)
  intro f hf
  have hlb := sampleWiseRisk_ge_ptlu_sq_div_four_add_optimal_sq hcard π (fun _ ↦ PMF.pure g) s q
  rw [← integral_targetRisk_posteriorClassifier] at hlb
  exact le_trans (sub_le_sub_right hlb _) hf

end TheoremThree

/-! #### Counterexample Refuting Literal Eq. (155) in Theorem 3 -/

private def ce3SourceW : Fin 3 → ℝ := ![(1 : ℝ) / 2, 1 / 2, 0]

private def ce3SourceDist : PMF (Fin 3) :=
  pmfOfRealWeights ce3SourceW (fun i ↦ by fin_cases i <;> norm_num [ce3SourceW])
    (by simp [Fin.sum_univ_three, ce3SourceW]; norm_num)

private def ce3F1 : Fin 3 → Fin 2 := ![0, 0, 0]
private def ce3F2 : Fin 3 → Fin 2 := ![0, 0, 1]
private def ce3F3 : Fin 3 → Fin 2 := ![0, 1, 0]

private lemma ce3_f_ne : ce3F1 ≠ ce3F2 ∧ ce3F1 ≠ ce3F3 ∧ ce3F2 ≠ ce3F3 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 := congr_fun h 2; revert h2; decide
  · have h1 := congr_fun h 1; revert h1; decide
  · have h1 := congr_fun h 1; revert h1; decide

private def ce3PriorW (p : Unit × (Fin 3 → Fin 2)) : ℝ :=
  if p.2 = ce3F1 then 1 / 50 else if p.2 = ce3F2 then 1 / 50 else if p.2 = ce3F3 then 24 / 25
    else 0

private lemma ce3PriorW_split (f : Fin 3 → Fin 2) :
    ce3PriorW ((), f) = (if f = ce3F1 then (1 / 50 : ℝ) else 0) +
      (if f = ce3F2 then (1 / 50 : ℝ) else 0) + (if f = ce3F3 then (24 / 25 : ℝ) else 0) := by
  dsimp [ce3PriorW]
  by_cases h1 : f = ce3F1
  · subst h1; simp [ce3_f_ne.1, ce3_f_ne.2.1]
  · by_cases h2 : f = ce3F2
    · subst h2; simp [ce3_f_ne.1.symm, ce3_f_ne.2.2]
    · by_cases h3 : f = ce3F3
      · subst h3; simp [ce3_f_ne.2.1.symm, ce3_f_ne.2.2.symm]
      · simp [h1, h2, h3]

private lemma ce3PriorW_nonneg (p : Unit × (Fin 3 → Fin 2)) : 0 ≤ ce3PriorW p := by
  dsimp [ce3PriorW]; split_ifs <;> norm_num

private lemma sum_ce3PriorW : ∑ p : Unit × (Fin 3 → Fin 2), ce3PriorW p = 1 := by
  rw [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  simp_rw [ce3PriorW_split, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]; norm_num

private def ce3UDAClass : UDAClass Unit (Fin 3) (Fin 2) where
  sourceDist := fun _ ↦ ce3SourceDist
  targetDist := fun _ ↦ PMF.pure 2
  prior := pmfOfRealWeights ce3PriorW ce3PriorW_nonneg sum_ce3PriorW

private def ce3Sample : UDASample (Fin 3) (Fin 2) 1 1 :=
  (fun _ ↦ 0, fun _ ↦ 2, fun _ ↦ 0)

private lemma ce3_sampleProb_of_zero {f : Fin 3 → Fin 2} (hf0 : f 0 = 0) :
    sampleProb (ce3UDAClass.sourceDist ()) (ce3UDAClass.targetDist ()) f ce3Sample = 1 / 2 := by
  have hlbl : ce3Sample.2.2 = labelVec f ce3Sample.1 := by
    funext i; rw [Subsingleton.elim i 0, labelVec_apply]; exact hf0.symm
  simp only [sampleProb_def, hlbl, ↓reduceIte, vecProb_def, Fin.prod_univ_one]
  change (ce3SourceDist 0).toReal * ((PMF.pure (2 : Fin 3)) 2).toReal = 1 / 2
  simp [ce3SourceDist, ce3SourceW]

private lemma ce3_posterior_apply (f : Fin 3 → Fin 2) :
    (posteriorClassifier ce3UDAClass ce3Sample f).toReal = ce3PriorW ((), f) := by
  have hjw : ∀ g : Fin 3 → Fin 2,
      jointSampleWeight ce3UDAClass () g ce3Sample = (1 / 2 : ℝ) * ce3PriorW ((), g) := fun g ↦ by
    rw [jointSampleWeight_def]
    by_cases h1 : g = ce3F1
    · subst h1; rw [ce3_sampleProb_of_zero (by decide)]; simp [ce3UDAClass, mul_comm]
    · by_cases h2 : g = ce3F2
      · subst h2; rw [ce3_sampleProb_of_zero (by decide)]; simp [ce3UDAClass, mul_comm]
      · by_cases h3 : g = ce3F3
        · subst h3; rw [ce3_sampleProb_of_zero (by decide)]; simp [ce3UDAClass, mul_comm]
        · have h0 : ce3PriorW ((), g) = 0 := by simp [ce3PriorW, h1, h2, h3]
          simp [ce3UDAClass, h0]
  have hsum1 : ∑ g : Fin 3 → Fin 2, ce3PriorW ((), g) = 1 := by
    simpa [Fintype.sum_prod_type] using sum_ce3PriorW
  have hm : sampleMarginalWeight ce3UDAClass ce3Sample = 1 / 2 := by
    rw [sampleMarginalWeight_def, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
    simp_rw [hjw]; rw [← Finset.mul_sum, hsum1, mul_one]
  rw [posteriorClassifier_toReal_of_pos ce3UDAClass (by rw [hm]; norm_num), posteriorWeight_def,
    Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, hjw, hm]
  ring

private lemma ce3_infOpt_sq :
    (optimalInfiniteSampleWiseRisk ce3UDAClass ()
      (restrictToSupport (ce3UDAClass.sourceDist ()) ce3F1)) ^ 2 = 1 / 4 := by
  let fp := restrictToSupport (ce3UDAClass.sourceDist ()) ce3F1
  have hr21 : restrictToSupport (ce3UDAClass.sourceDist ()) ce3F2 = fp := by
    rw [restrictToSupport_eq_iff]; intro x hx; change x ∈ ce3SourceDist.support at hx
    rw [mem_support_iff_toReal_pos, ce3SourceDist, pmfOfRealWeights_toReal] at hx
    fin_cases x <;> simp [ce3SourceW] at hx <;> decide
  have hr31 : restrictToSupport (ce3UDAClass.sourceDist ()) ce3F3 ≠ fp := by
    intro h
    have h1mem : (1 : Fin 3) ∈ (ce3UDAClass.sourceDist ()).support := by
      change (1 : Fin 3) ∈ ce3SourceDist.support
      rw [mem_support_iff_toReal_pos, ce3SourceDist, pmfOfRealWeights_toReal]
      norm_num [ce3SourceW]
    have h1 := (restrictToSupport_eq_iff _ _ _).mp h 1 h1mem
    revert h1; decide
  have hjw : ∀ f : Fin 3 → Fin 2, infiniteJointWeight ce3UDAClass () fp f =
      (if f = ce3F1 then (1 / 50 : ℝ) else 0) +
        (if f = ce3F2 then (1 / 50 : ℝ) else 0) := fun f ↦ by
    by_cases h1 : f = ce3F1
    · subst h1; rw [infiniteJointWeight_of_eq ce3UDAClass rfl]
      simp [ce3UDAClass, ce3PriorW, ce3_f_ne.1]
    · by_cases h2 : f = ce3F2
      · subst h2; rw [infiniteJointWeight_of_eq ce3UDAClass hr21]
        simp [ce3UDAClass, ce3PriorW, ce3_f_ne.1.symm]
      · by_cases h3 : f = ce3F3
        · subst h3; rw [infiniteJointWeight_of_ne ce3UDAClass hr31]; simp [h1, h2]
        · by_cases hfp : restrictToSupport (ce3UDAClass.sourceDist ()) f = fp
          · rw [infiniteJointWeight_of_eq ce3UDAClass hfp]
            simp [ce3UDAClass, ce3PriorW, h1, h2, h3]
          · rw [infiniteJointWeight_of_ne ce3UDAClass hfp]; simp [h1, h2]
  have him : infiniteMarginalWeight ce3UDAClass () fp = 1 / 25 := by
    rw [infiniteMarginalWeight_def]; simp_rw [hjw, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]; norm_num
  have hpost : ∀ f : Fin 3 → Fin 2,
      (infinitePosteriorClassifier ce3UDAClass () fp f).toReal =
        (if f = ce3F1 then (1 / 2 : ℝ) else 0) + (if f = ce3F2 then 1 / 2 else 0) := fun f ↦ by
    rw [infinitePosteriorClassifier_toReal_of_pos ce3UDAClass (by rw [him]; norm_num),
      infinitePosteriorWeight_def, hjw, him]
    by_cases h1 : f = ce3F1
    · subst h1; simp [ce3_f_ne.1]; norm_num
    · by_cases h2 : f = ce3F2
      · subst h2; simp [ce3_f_ne.1.symm]; norm_num
      · simp [h1, h2]
  have hagg : ∀ y : Fin 2,
      (aggregateClassifier (infinitePosteriorClassifier ce3UDAClass () fp) 2 y).toReal =
        1 / 2 := fun y ↦ by
    rw [aggregateClassifier_toReal_apply]; simp_rw [hpost]
    have hsplit : ∀ f : Fin 3 → Fin 2,
        (if f 2 = y then (if f = ce3F1 then (1 / 2 : ℝ) else 0) +
          (if f = ce3F2 then 1 / 2 else 0) else 0) =
        (if f = ce3F1 then (if ce3F1 2 = y then (1 / 2 : ℝ) else 0) else 0) +
          (if f = ce3F2 then (if ce3F2 2 = y then 1 / 2 else 0) else 0) := fun f ↦ by
      by_cases h1 : f = ce3F1
      · subst h1; simp [ce3_f_ne.1]
      · by_cases h2 : f = ce3F2
        · subst h2; simp [ce3_f_ne.1.symm]
        · simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]; fin_cases y <;> norm_num [ce3F1, ce3F2]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun y : Fin 2 ↦ (aggregateClassifier (infinitePosteriorClassifier ce3UDAClass ()
        (restrictToSupport (ce3UDAClass.sourceDist ()) ce3F1)) 2 y).toReal) = 1 / 2 :=
    le_antisymm (Finset.sup'_le _ _ fun y _ ↦ (hagg y).le)
      (le_trans (by rw [hagg 0]) (Finset.le_sup' (fun y : Fin 2 ↦
        (aggregateClassifier (infinitePosteriorClassifier ce3UDAClass () fp) 2 y).toReal)
        (Finset.mem_univ 0)))
  rw [optimalInfiniteSampleWiseRisk_eq]
  change (1 - ∑ x : Fin 3, ((PMF.pure (2 : Fin 3)) x).toReal *
    Finset.univ.sup' Finset.univ_nonempty (fun y : Fin 2 ↦
      (aggregateClassifier (infinitePosteriorClassifier ce3UDAClass ()
        (restrictToSupport (ce3UDAClass.sourceDist ()) ce3F1)) x y).toReal)) ^ 2 = 1 / 4
  rw [Finset.sum_eq_single 2 (fun x _ hx ↦ by simp [PMF.pure_apply, hx])
    (fun h ↦ (h (Finset.mem_univ 2)).elim), hsup]
  simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]; norm_num

private lemma ce3_targetRisk_apply (f : Fin 3 → Fin 2) :
    targetRisk (ce3UDAClass.targetDist ()) f ce3F1 = if f 2 = 0 then 0 else 1 := by
  change targetRisk (PMF.pure (2 : Fin 3)) f ce3F1 = _
  rw [targetRisk_def, Finset.sum_eq_single 2 (fun x _ hx ↦ by simp [PMF.pure_apply, hx])
    (fun h ↦ (h (Finset.mem_univ 2)).elim)]
  simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, ce3F1]
  have hf : f 2 = 0 ∨ f 2 = 1 := by omega
  rcases hf with h | h <;> simp [h]

private lemma ce3_var_div_delta :
    Var[fun f ↦ targetRisk (ce3UDAClass.targetDist ()) f ce3F1;
      (posteriorClassifier ce3UDAClass ce3Sample).toMeasure] / (1 / 2 : ℝ) = 49 / 1250 := by
  have hmeas : Measurable
      (fun f : Fin 3 → Fin 2 ↦ targetRisk (ce3UDAClass.targetDist ()) f ce3F1) :=
    fun _ _ ↦ (Set.toFinite _).measurableSet
  have hZ_memLp : MemLp (fun f : Fin 3 → Fin 2 ↦ targetRisk (ce3UDAClass.targetDist ()) f ce3F1)
      2 (posteriorClassifier ce3UDAClass ce3Sample).toMeasure :=
    MemLp.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun f ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (targetRisk_nonneg _ _ _)]
      exact targetRisk_le_one _ _ _)
  have hmom : ∀ k : ℕ, 1 ≤ k →
      (∫ f, (targetRisk (ce3UDAClass.targetDist ()) f ce3F1) ^ k
        ∂(posteriorClassifier ce3UDAClass ce3Sample).toMeasure) = 1 / 50 := fun k hk ↦ by
    rw [pmf_integral_eq_sum]; simp_rw [ce3_posterior_apply, ce3_targetRisk_apply]
    have hsplit : ∀ f : Fin 3 → Fin 2,
        ce3PriorW ((), f) * (if f 2 = 0 then (0 : ℝ) else 1) ^ k =
          if f = ce3F2 then 1 / 50 else 0 := fun f ↦ by
      rw [ce3PriorW_split]
      by_cases h1 : f = ce3F1
      · subst h1; simp [show ce3F1 2 = 0 by decide, zero_pow (by omega : k ≠ 0), ce3_f_ne.1]
      · by_cases h2 : f = ce3F2
        · subst h2; simp [show ce3F2 2 = 1 by decide, ce3_f_ne.1.symm, ce3_f_ne.2.2]
        · by_cases h3 : f = ce3F3
          · subst h3; simp [show ce3F3 2 = 0 by decide, zero_pow (by omega : k ≠ 0), h2]
          · simp [h1, h2, h3]
    simp_rw [hsplit, Finset.sum_ite_eq']; simp
  rw [variance_eq_sub hZ_memLp]
  have h1 := hmom 1 le_rfl; simp only [pow_one] at h1
  have h2 := hmom 2 (by norm_num)
  change ((∫ x, (targetRisk (ce3UDAClass.targetDist ()) x ce3F1) ^ 2
      ∂(posteriorClassifier ce3UDAClass ce3Sample).toMeasure) -
    (∫ x, targetRisk (ce3UDAClass.targetDist ()) x ce3F1
      ∂(posteriorClassifier ce3UDAClass ce3Sample).toMeasure) ^ 2) / (1 / 2) = _
  rw [h2, h1]; norm_num

/-- Exact 3-classifier counterexample refuting the literal Eq. (155) inequality in Theorem 3
(`sec/3opt.tex:155`), where replacing $e^*(s_{m,n}, q)$ by $e^*(p, q, f_p)$ yields a strictly
false lower bound. -/
theorem exists_targetRisk_lt_literal_thm3 :
    ∃ (π : UDAClass Unit (Fin 3) (Fin 2)) (f₁ : Fin 3 → Fin 2)
      (s : UDASample (Fin 3) (Fin 2) 1 1) (g : Fin 3 → Fin 2) (δ : ℝ),
      0 < δ ∧ δ < 1 ∧ 0 < (π.prior ((), f₁)).toReal ∧
      0 < sampleProb (π.sourceDist ()) (π.targetDist ()) f₁ s ∧
      g ∈ consistentClassifiers s.1 s.2.2 ∧
      (optimalInfiniteSampleWiseRisk π ()
        (restrictToSupport (π.sourceDist ()) f₁)) ^ 2 = 1 / 4 ∧
      Var[fun f ↦ targetRisk (π.targetDist ()) f g;
        (posteriorClassifier π s).toMeasure] / δ = 49 / 1250 ∧
      let rhs : ℝ :=
        (ptlu π s (π.targetDist ())) ^ 2 / 4 +
          (optimalInfiniteSampleWiseRisk π ()
            (restrictToSupport (π.sourceDist ()) f₁)) ^ 2 -
          Real.sqrt (Var[fun f ↦ targetRisk (π.targetDist ()) f g;
            (posteriorClassifier π s).toMeasure] / δ)
      0 < rhs ∧
      (posteriorClassifier π s).toMeasure.real
        {f : Fin 3 → Fin 2 | rhs ≤ targetRisk (π.targetDist ()) f g} ≤ 1 / 50 ∧
      (posteriorClassifier π s).toMeasure.real
        {f : Fin 3 → Fin 2 | rhs ≤ targetRisk (π.targetDist ()) f g} < 1 - δ := by
  refine ⟨ce3UDAClass, ce3F1, ce3Sample, ce3F1, 1 / 2, by norm_num, by norm_num, ?_, ?_, ?_,
    ce3_infOpt_sq, ce3_var_div_delta, ?_⟩
  · rw [ce3UDAClass, pmfOfRealWeights_toReal]; norm_num [ce3PriorW]
  · rw [ce3_sampleProb_of_zero (by decide)]; norm_num
  · rw [mem_consistentClassifiers]; intro i; rw [Subsingleton.elim i 0]; decide
  · dsimp only
    set rhs : ℝ :=
      (ptlu ce3UDAClass ce3Sample (ce3UDAClass.targetDist ())) ^ 2 / 4 +
        (optimalInfiniteSampleWiseRisk ce3UDAClass ()
          (restrictToSupport (ce3UDAClass.sourceDist ()) ce3F1)) ^ 2 -
        Real.sqrt (Var[fun f ↦ targetRisk (ce3UDAClass.targetDist ()) f ce3F1;
          (posteriorClassifier ce3UDAClass ce3Sample).toMeasure] / (1 / 2))
    have hsqrt : Real.sqrt (49 / 1250) < 1 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hrhs_pos : 0 < rhs := by
      dsimp only [rhs]; rw [ce3_infOpt_sq, ce3_var_div_delta]
      have hptlu := ptlu_nonneg ce3UDAClass ce3Sample (ce3UDAClass.targetDist ())
      nlinarith
    have hprob_le : (posteriorClassifier ce3UDAClass ce3Sample).toMeasure.real
        {f : Fin 3 → Fin 2 | rhs ≤ targetRisk (ce3UDAClass.targetDist ()) f ce3F1} ≤ 1 / 50 := by
      rw [pmf_measureReal_set_eq_sum]
      calc
        (∑ f : Fin 3 → Fin 2,
            {f | rhs ≤ targetRisk (ce3UDAClass.targetDist ()) f ce3F1}.indicator
              (fun f ↦ (posteriorClassifier ce3UDAClass ce3Sample f).toReal) f)
          ≤ ∑ f : Fin 3 → Fin 2, if f = ce3F2 then (1 / 50 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun f _ ↦ ?_
              by_cases hmem : rhs ≤ targetRisk (ce3UDAClass.targetDist ()) f ce3F1
              · simp only [Set.indicator, Set.mem_ofPred_eq, hmem, ite_true, ce3_posterior_apply]
                by_cases hf2 : f = ce3F2
                · subst hf2; simp [ce3PriorW, ce3_f_ne.1.symm]
                · rw [ce3_targetRisk_apply] at hmem
                  by_cases h1 : f = ce3F1
                  · subst h1; simp [show ce3F1 2 = 0 by decide] at hmem; linarith
                  · by_cases h3 : f = ce3F3
                    · subst h3; simp [show ce3F3 2 = 0 by decide] at hmem; linarith
                    · simp [ce3PriorW, h1, hf2, h3]
              · simp only [Set.indicator, Set.mem_ofPred_eq, hmem, ite_false]
                split_ifs <;> norm_num
        _ = 1 / 50 := by simp
    exact ⟨hrhs_pos, hprob_le, lt_of_le_of_lt hprob_le (by norm_num)⟩

end Papers.arxiv_2507_06552

end
