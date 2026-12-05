module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaocong Ma, Heng Huang, "On the Optimal
   Construction of Unbiased Gradient Estimators for Zeroth-Order Optimization", arXiv:2510.19953
   (v1), https://arxiv.org/abs/2510.19953. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19953.VarianceAnalysis
public import Papers.arxiv_2510_19953.BiasAnalysis
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Calculus.Gradient

/-!
# Specific Variance Analyses, Counterexamples, and Repairs for `P_1`--`P_3`

This module formalizes the variance analyses of the one-, two-, and three-evaluation zeroth-order
gradient estimators (`estimatorP1`, `estimatorP2`, `estimatorP3`) from Shaocong Ma and Heng Huang,
"On the Optimal Construction of Unbiased Gradient Estimators for Zeroth-Order Optimization",
`arXiv:2510.19953v1`, verified under standard Lean axioms, together with genuine-carrier
counterexamples and sharp repaired bounds for the unguarded and coefficient-mismatched bounds in the
source paper.

## Main declarations

* `Papers.arxiv_2510_19953.estimatorVarianceENNReal_estimatorP1_eq_top_of_ne_zero`,
  `Papers.arxiv_2510_19953.estimatorVarianceENNReal_rawEstimatorP1_eq_top_of_ne_zero`,
  `Papers.arxiv_2510_19953.not_memLp_two_estimatorP1_of_ne_zero`,
  `Papers.arxiv_2510_19953.lemma_variance_p1_repaired`,
  `Papers.arxiv_2510_19953.thm_variance_p1`,
  `Papers.arxiv_2510_19953.counterexample_lemma_variance_p1` (`P_1` divergence, repair,
  and `x = 0` counterexample).
* `Papers.arxiv_2510_19953.memLp_two_estimatorP3`,
  `Papers.arxiv_2510_19953.integral_joint_estimatorP3`,
  `Papers.arxiv_2510_19953.lemma_variance_p3_repaired`,
  `Papers.arxiv_2510_19953.thm_variance_p3_repaired`,
  `Papers.arxiv_2510_19953.counterexample_lemma_variance_p3` (`P_3` square-integrability,
  repaired relative/standalone bounds, and counterexample).
* `Papers.arxiv_2510_19953.estimatorVarianceENNReal_estimatorP2_eq_top_of_grad_ne_zero`,
  `Papers.arxiv_2510_19953.estimatorVarianceENNReal_rawEstimatorP2_eq_top_of_grad_ne_zero`,
  `Papers.arxiv_2510_19953.not_memLp_two_estimatorP2_of_grad_ne_zero`,
  `Papers.arxiv_2510_19953.counterexample_lemma_variance_p2`,
  `Papers.arxiv_2510_19953.lemma_variance_p2_at_critical_point` (`P_2` divergence at `∇ f x ≠ 0`,
  counterexample, and critical-point bound).

## Source correspondence

* `tex/main.tex` (`\label{thm:variance}` (a)) and `tex/appendix.tex`
  (`\label{thm:variance-appendix}` (a)):
  `estimatorVarianceENNReal_estimatorP1_eq_top_of_ne_zero`,
  `estimatorVarianceENNReal_rawEstimatorP1_eq_top_of_ne_zero`,
  `not_memLp_two_estimatorP1_of_ne_zero`, `lemma_variance_p1_repaired`, `thm_variance_p1`,
  `counterexample_lemma_variance_p1`.
* `tex/main.tex` (`\label{thm:variance}` (b)) and `tex/appendix.tex`
  (`\label{thm:variance-appendix}` (c)):
  `memLp_two_estimatorP3`, `integral_joint_estimatorP3`, `lemma_variance_p3_repaired`,
  `thm_variance_p3_repaired`, `counterexample_lemma_variance_p3`.
* `tex/main.tex` (`\label{thm:variance}` (b)) and `tex/appendix.tex`
  (`\label{thm:variance-appendix}` (b)):
  `estimatorVarianceENNReal_estimatorP2_eq_top_of_grad_ne_zero`,
  `estimatorVarianceENNReal_rawEstimatorP2_eq_top_of_grad_ne_zero`,
  `not_memLp_two_estimatorP2_of_grad_ne_zero`, `counterexample_lemma_variance_p2`,
  `lemma_variance_p2_at_critical_point`.

## Formalization Notes

* In `tex/appendix.tex`, the condition `f x ≠ 0` from
  `\label{thm:variance}` (a) and `\label{thm:variance-appendix}` (a) was omitted: on
  `f y = ‖y‖^2 / 2` at `x = 0` (`f 0 = 0`, Hessian `I`), `estimatorP1` has finite variance
  (`counterexample_lemma_variance_p1`). Conversely, `f x ≠ 0` suffices for variance `⊤`
  (`estimatorVarianceENNReal_estimatorP1_eq_top_of_ne_zero`, `lemma_variance_p1_repaired`).
* In `\label{thm:variance}` (b), `\label{thm:variance-appendix}` (c), and
  `\label{lemma:variance-p3}`, the bound for `estimatorP3` retains only difference remainders
  instead of full difference quotients; at `x = EuclideanSpace.single 0 10` on `‖y‖^2 / 2` the
  conditional excess exceeds the stated bound (`counterexample_lemma_variance_p3`), repaired by
  `lemma_variance_p3_repaired` and `thm_variance_p3_repaired`.
* In `\label{thm:variance}` (b), `\label{thm:variance-appendix}` (b), and
  `\label{lemma:variance-p2}`, dropping `⟪∇ f x, v⟫` leads to an invalid finite bound: whenever
  `∇ f x ≠ 0`, `estimatorP2` has variance `⊤` even when `varrho < ∞` and `varphi < ∞`
  (`estimatorVarianceENNReal_estimatorP2_eq_top_of_grad_ne_zero`,
  `counterexample_lemma_variance_p2`), while a finite bound holds when `∇ f x = 0`
  (`lemma_variance_p2_at_critical_point`).
-/

public section

namespace Papers.arxiv_2510_19953

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

/-! ### 0. Shared Measure, Smoothness, and Quadratic-Witness Helpers -/

private lemma fin2_cases (u : Fin 2) : u = 0 ∨ u = 1 := by fin_cases u <;> simp

private lemma fin3_cases (u : Fin 3) : u = 0 ∨ u = 1 ∨ u = 2 := by fin_cases u <;> simp

private lemma fin4_cases (u : Fin 4) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
  fin_cases u <;> simp

private lemma continuous_diffQuotient {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (x : EuclideanSpace ℝ (Fin d)) (m : ℝ) :
    Continuous (fun v ↦ diffQuotient f x v m) := by
  simp_rw [diffQuotient_apply]
  exact ((hf.comp (continuous_const.add
    ((continuous_const (y := m)).smul continuous_id))).sub continuous_const).div_const m

private lemma measurable_slice_estimatorP2 {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (μ : ℕ+ → ℝ) (p : PMF ℕ+) (x : EuclideanSpace ℝ (Fin d))
    (n : ℕ+) (u : Fin 3) :
    Measurable (fun v ↦ estimatorP2 f μ p x n v u) := by
  have hcont : Continuous (fun v ↦ estimatorP2 f μ p x n v u) := by
    rcases fin3_cases u with rfl | rfl | rfl
    · simp_rw [estimatorP2_zero]
      exact continuous_const.mul (continuous_diffQuotient hf x (μ 1))
    · simp_rw [estimatorP2_one]
      exact continuous_const.mul ((continuous_diffQuotient hf x (μ (n + 1))).div_const _)
    · simp_rw [estimatorP2_two]
      exact continuous_const.mul ((continuous_diffQuotient hf x (μ n)).neg.div_const _)
  exact hcont.measurable

private lemma remainder_c_facts {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    (x v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ ^ 2 = (d : ℝ)) :
    Integrable (fun n : ℕ+ ↦
        (diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) / (p n).toReal)
        p.toMeasure ∧
      ∫ n, (diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) / (p n).toReal
          ∂p.toMeasure = -diffRemainder f x v (μ 1) ∧
      Integrable (fun n : ℕ+ ↦
        ((diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) / (p n).toReal) ^ 2)
        p.toMeasure ∧
      ∫ n, ((diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) / (p n).toReal) ^ 2
          ∂p.toMeasure ≤ L ^ 2 * (d : ℝ) ^ 2 / 4 * varrho μ p := by
  let c : ℕ+ → ℝ := fun n ↦
    (diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) / (p n).toReal
  have htel := hasSum_diffRemainder_sub hfL hμ_pos hμ_sum x v
  have hc_sum : Summable (fun n : ℕ+ ↦ (p n).toReal * ‖c n‖) := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) (fun n ↦ ?_)
      htel.summable.norm
    have hp_pos := hp.toReal_pos n
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp_pos, mul_div_cancel₀ _ hp_pos.ne']
    exact le_rfl
  have hc_int : Integrable c p.toMeasure := integrable_pmf_of_summable hc_sum
  have hc_int_eq : ∫ n, c n ∂p.toMeasure = -diffRemainder f x v (μ 1) := by
    rw [PMF.integral_eq_tsum p _ hc_int]
    exact (htel.congr_fun fun n ↦ by
      simp [c, smul_eq_mul, mul_div_cancel₀ _ (hp.toReal_ne_zero n)]).tsum_eq
  have hle : ∀ n : ℕ+, (p n).toReal * (c n) ^ 2 ≤
      L ^ 2 * (d : ℝ) ^ 2 / 4 * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal) := fun n ↦ by
    have hp_pos := hp.toReal_pos n
    have h1 := abs_diffRemainder_sub_le hfL x v (hμ_pos (n + 1)) (hμ_pos n)
    rw [hv] at h1
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at hsq
    have hsq' : (diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) ^ 2 ≤
        L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ (n + 1) - μ n) ^ 2 := by
      linarith [show (L / 2 * |μ (n + 1) - μ n| * (d : ℝ)) ^ 2 =
        L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ (n + 1) - μ n) ^ 2 by rw [mul_pow, mul_pow, sq_abs]; ring]
    have hdiv := div_le_div_of_nonneg_right hsq' hp_pos.le
    dsimp [c]
    rwa [div_pow, show (p n).toReal * ((diffRemainder f x v (μ (n + 1)) -
        diffRemainder f x v (μ n)) ^ 2 / (p n).toReal ^ 2) =
      (diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) ^ 2 / (p n).toReal by
      field_simp [hp_pos.ne'], ← mul_div_assoc]
  have hc2_sum : Summable (fun n : ℕ+ ↦ (p n).toReal * ‖(c n) ^ 2‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
      (fun n ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle n) (hvarrho.mul_left _)
  have hc2_int : Integrable (fun n ↦ (c n) ^ 2) p.toMeasure := integrable_pmf_of_summable hc2_sum
  have hc2_le : ∫ n, (c n) ^ 2 ∂p.toMeasure ≤ L ^ 2 * (d : ℝ) ^ 2 / 4 * varrho μ p := by
    rw [PMF.integral_eq_tsum p _ hc2_int, varrho_def, ← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun n ↦ by simpa [smul_eq_mul] using hle n)
      (hc2_sum.congr fun n ↦ by rw [Real.norm_of_nonneg (sq_nonneg _), smul_eq_mul])
      (hvarrho.mul_left _)
  exact ⟨hc_int, hc_int_eq, hc2_int, hc2_le⟩

private lemma memLp_two_scalar_of_smul {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {p : PMF ℕ+} {Q : Measure Ω}
    {P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hP_L2 : MemLp (fun q ↦ P q.1 q.2.1 q.2.2 • q.2.1) 2
      (estimatorJointMeasure p (scaledSphereMeasure d) Q)) :
    MemLp (fun q ↦ P q.1 q.2.1 q.2.2) 2
      (estimatorJointMeasure p (scaledSphereMeasure d) Q) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  let μJ := estimatorJointMeasure p (scaledSphereMeasure d) Q
  have hmeas_v : Measurable (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦ q.2.1) :=
    measurable_fst.comp measurable_snd
  have haesm_rec : AEStronglyMeasurable
      (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦
        ⟪P q.1 q.2.1 q.2.2 • q.2.1, q.2.1⟫_ℝ / (d : ℝ)) μJ :=
    (continuous_id.div_const (d : ℝ)).comp_aestronglyMeasurable
      (continuous_inner.comp_aestronglyMeasurable
        (hP_L2.aestronglyMeasurable.prodMk hmeas_v.aestronglyMeasurable))
  have hae_eq : (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦
        ⟪P q.1 q.2.1 q.2.2 • q.2.1, q.2.1⟫_ℝ / (d : ℝ)) =ᵐ[μJ] fun q ↦ P q.1 q.2.1 q.2.2 := by
    filter_upwards [ae_norm_sq_estimatorJointMeasure p Q] with q hq
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hq, mul_div_cancel_right₀ _ hd]
  rw [memLp_two_iff_integrable_sq (haesm_rec.congr hae_eq)]
  have hint_vec : Integrable (fun q ↦ ‖P q.1 q.2.1 q.2.2 • q.2.1‖ ^ 2 / (d : ℝ)) μJ := by
    simpa using (hP_L2.integrable_norm_pow two_ne_zero).div_const (d : ℝ)
  refine hint_vec.congr ?_
  filter_upwards [ae_norm_sq_estimatorJointMeasure p Q] with q hq
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hq, mul_div_cancel_right₀ _ hd]

private lemma memLp_two_smul_of_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {p : PMF ℕ+} {V : Measure (EuclideanSpace ℝ (Fin d))} {Q : Measure Ω}
    [IsProbabilityMeasure V] [IsProbabilityMeasure Q]
    {P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hmeas : Measurable
      (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦ P q.1 q.2.1 q.2.2 • q.2.1))
    {B : ℕ+ → ℝ} (hB_nn : ∀ n : ℕ+, 0 ≤ B n)
    (hsumB : Summable (fun n : ℕ+ ↦ (p n).toReal * B n))
    (hbound : ∀ᵐ q ∂estimatorJointMeasure p V Q, ‖P q.1 q.2.1 q.2.2 • q.2.1‖ ^ 2 ≤ B q.1) :
    MemLp (fun q ↦ P q.1 q.2.1 q.2.2 • q.2.1) 2 (estimatorJointMeasure p V Q) := by
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  have hintB_p : Integrable B p.toMeasure :=
    integrable_pmf_of_summable (hsumB.congr fun n ↦ by rw [Real.norm_of_nonneg (hB_nn n)])
  have hintB : Integrable (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦ B q.1)
      (estimatorJointMeasure p V Q) := by
    rw [estimatorJointMeasure_def]; exact hintB_p.comp_fst (ν := V.prod Q)
  refine hintB.mono' (hmeas.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hbound] with q hq; rwa [Real.norm_of_nonneg (sq_nonneg _)]

private lemma memLp_two_telescopingTerm_joint {d k : ℕ} [NeZero d] [NeZero k]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    {μ : ℕ+ → ℝ} {p : PMF ℕ+} {x : EuclideanSpace ℝ (Fin d)}
    (hP4_L2 : MemLp (fun q ↦ estimatorP4 f μ p x q.1 q.2.1 q.2.2 • q.2.1) 2
      (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 1))) :
    MemLp (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin k ↦ telescopingTerm f μ p x q.1 q.2.1) 2
      (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure k)) := by
  let V := scaledSphereMeasure d
  have hscal4 := memLp_two_scalar_of_smul hP4_L2
  have hmeas_tel_nv : Measurable (fun nv : ℕ+ × EuclideanSpace ℝ (Fin d) ↦
      telescopingTerm f μ p x nv.1 nv.2) := by
    have hmeas_q1 : Measurable (fun nv : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 1 ↦
        telescopingTerm f μ p x nv.1 nv.2.1) := by
      refine measurable_joint_of_measurable fun n _ ↦ ?_
      simp_rw [telescopingTerm_apply]
      exact ((continuous_diffQuotient hf_cont x (μ 1)).add
        (((continuous_diffQuotient hf_cont x (μ (n + 1))).sub
          (continuous_diffQuotient hf_cont x (μ n))).div_const (p n).toReal)).measurable
    exact hmeas_q1.comp
      (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := (0 : Fin 1)))))
  have hmap : ∀ (m : ℕ) [NeZero m],
      (estimatorJointMeasure p V (uniformFinMeasure m)).map
        (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin m ↦ (q.1, q.2.1)) =
        p.toMeasure.prod V := fun m _ ↦ by
    rw [estimatorJointMeasure_def]
    have hcomp : (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin m ↦ (q.1, q.2.1)) =
        Prod.map id Prod.fst := rfl
    rw [hcomp, ← Measure.map_prod_map p.toMeasure (V.prod (uniformFinMeasure m))
      measurable_id measurable_fst, Measure.map_id,
      show (V.prod (uniformFinMeasure m)).map Prod.fst = V from Measure.fst_prod]
  have hmeas_proj : ∀ m : ℕ, Measurable
      (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin m ↦ (q.1, q.2.1)) := fun _ ↦
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hnv : MemLp (fun nv ↦ telescopingTerm f μ p x nv.1 nv.2) 2 (p.toMeasure.prod V) := by
    rw [← hmap 1, memLp_map_measure_iff hmeas_tel_nv.aestronglyMeasurable
      (hmeas_proj 1).aemeasurable]
    have hcongr : (fun nv ↦ telescopingTerm f μ p x nv.1 nv.2) ∘ (fun q ↦ (q.1, q.2.1)) =
        fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 1 ↦ estimatorP4 f μ p x q.1 q.2.1 q.2.2 := by
      ext q; simp [estimatorP4_apply]
    simpa only [hcongr] using hscal4
  rwa [← hmap k, memLp_map_measure_iff hmeas_tel_nv.aestronglyMeasurable
    (hmeas_proj k).aemeasurable] at hnv

private lemma diffRemainder_sq_le {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f)) (x v : EuclideanSpace ℝ (Fin d))
    {m : ℝ} (hm : 0 < m) (hv : ‖v‖ ^ 2 = (d : ℝ)) :
    (diffRemainder f x v m) ^ 2 ≤ L ^ 2 * (d : ℝ) ^ 2 / 4 * m ^ 2 := by
  have h1 := abs_diffRemainder_le hfL x v hm.ne'
  rw [hv, abs_of_pos hm] at h1
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at hsq
  linarith [show (L / 2 * m * (d : ℝ)) ^ 2 = L ^ 2 * (d : ℝ) ^ 2 / 4 * m ^ 2 by ring]

private lemma diffRemainder_sub_div_sq_le {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f)) (x v : EuclideanSpace ℝ (Fin d))
    {m₁ m₂ q : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hv : ‖v‖ ^ 2 = (d : ℝ)) :
    ((diffRemainder f x v m₁ - diffRemainder f x v m₂) / q) ^ 2 ≤
      L ^ 2 * (d : ℝ) ^ 2 / 4 * ((m₁ - m₂) ^ 2 / q ^ 2) := by
  rw [div_pow, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg q)
  have h1 := abs_diffRemainder_sub_le hfL x v hm₁ hm₂
  rw [hv] at h1
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at hsq
  linarith [show (L / 2 * |m₁ - m₂| * (d : ℝ)) ^ 2 =
    L ^ 2 * (d : ℝ) ^ 2 / 4 * (m₁ - m₂) ^ 2 by rw [mul_pow, mul_pow, sq_abs]; ring]

private lemma integrable_inner_sq_scaledSphereMeasure {d : ℕ} [NeZero d]
    (g : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪g, v⟫_ℝ * ⟪g, v⟫_ℝ)
      (scaledSphereMeasure d) := by
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪g, v⟫_ℝ * ⟪g, v⟫_ℝ) :=
    ((innerSL ℝ g).continuous).mul ((innerSL ℝ g).continuous)
  refine (hasIsotropicSecondMoment_scaledSphereMeasure.integrable_norm_sq.const_mul
      (‖g‖ ^ 2)).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, ← sq]
  calc |⟪g, v⟫_ℝ| ^ 2 ≤ (‖g‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = ‖g‖ ^ 2 * ‖v‖ ^ 2 := by ring

private lemma integral_quad_inner_scaledSphereMeasure {d : ℕ} [NeZero d]
    (a b c : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    ∫ v : EuclideanSpace ℝ (Fin d),
        (a * (⟪g, v⟫_ℝ * ⟪g, v⟫_ℝ) + b * ⟪g, v⟫_ℝ + c) ∂scaledSphereMeasure d =
      a * ‖g‖ ^ 2 + c := by
  let V := scaledSphereMeasure d
  have hint_sq := (integrable_inner_sq_scaledSphereMeasure g).const_mul a
  have hint_lin_raw : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪g, v⟫_ℝ) V :=
    (innerSL ℝ g).integrable_comp
      (hasIsotropicSecondMoment_scaledSphereMeasure.memLp_id.integrable one_le_two)
  have hint_lin := hint_lin_raw.const_mul b
  have hiso := (hasIsotropicSecondMoment_iff.mp
    (hasIsotropicSecondMoment_scaledSphereMeasure (d := d))).2.2
  have hlin_zero : ∫ v, ⟪g, v⟫_ℝ ∂V = 0 := by
    have hcomm := (innerSL ℝ g).integral_comp_comm
      (hasIsotropicSecondMoment_scaledSphereMeasure.memLp_id.integrable one_le_two)
    dsimp only [innerSL_apply_apply, id_eq] at hcomm
    rw [integral_id_scaledSphereMeasure, inner_zero_right] at hcomm
    exact hcomm
  have heq : ∫ v : EuclideanSpace ℝ (Fin d),
      (a * (⟪g, v⟫_ℝ * ⟪g, v⟫_ℝ) + b * ⟪g, v⟫_ℝ + c) ∂V =
      (∫ v, a * (⟪g, v⟫_ℝ * ⟪g, v⟫_ℝ) + b * ⟪g, v⟫_ℝ ∂V) + ∫ _ : EuclideanSpace ℝ (Fin d), c ∂V :=
    integral_add (hint_sq.add hint_lin) (integrable_const c)
  change (∫ v : EuclideanSpace ℝ (Fin d),
      (a * (⟪g, v⟫_ℝ * ⟪g, v⟫_ℝ) + b * ⟪g, v⟫_ℝ + c) ∂V) = a * ‖g‖ ^ 2 + c
  rw [heq, integral_add hint_sq hint_lin, integral_const_mul, integral_const_mul,
    hiso g g, real_inner_self_eq_norm_sq, hlin_zero, mul_zero, add_zero,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma forall_of_ae_positivePMF {p : PMF ℕ+} (hp : IsPositivePMF p)
    {P : ℕ+ → Prop} (h : ∀ᵐ n ∂p.toMeasure, P n) : ∀ n : ℕ+, P n := fun n ↦ by
  by_contra hnot
  have hle : p.toMeasure {n} ≤ p.toMeasure {m : ℕ+ | ¬ P m} :=
    measure_mono (Set.singleton_subset_iff.mpr hnot)
  rw [ae_iff.mp h, p.toMeasure_apply_singleton n MeasurableSet.of_discrete] at hle
  exact (isPositivePMF_iff.mp hp n) (nonpos_iff_eq_zero.mp hle)

private lemma lintegral_norm_sq_lt_top_of_estimatorVarianceENNReal_ne_top {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : PMF ℕ+} {V : Measure (EuclideanSpace ℝ (Fin d))} {Q : Measure Ω}
    [IsProbabilityMeasure V] [IsProbabilityMeasure Q] {x : EuclideanSpace ℝ (Fin d)}
    {P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hne : estimatorVarianceENNReal f p V Q x P ≠ ⊤) :
    ∫⁻ q, (‖P q.1 q.2.1 q.2.2 • q.2.1‖₊ : ℝ≥0∞) ^ 2 ∂estimatorJointMeasure p V Q < ⊤ := by
  let μJ := estimatorJointMeasure p V Q
  let w : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ P q.1 q.2.1 q.2.2 • q.2.1
  let g := ∇ f x
  have hpt : ∀ q, (‖w q‖₊ : ℝ≥0∞) ^ 2 ≤ 2 * (‖w q - g‖₊ : ℝ≥0∞) ^ 2 + 2 * (‖g‖₊ : ℝ≥0∞) ^ 2 :=
    fun q ↦ by
      have htri : (‖w q‖₊ : ℝ≥0∞) ≤ ‖w q - g‖₊ + ‖g‖₊ := by
        exact_mod_cast norm_le_norm_sub_add (w q) g
      have hsq : (‖w q‖₊ : ℝ≥0∞) ^ 2 ≤ ((‖w q - g‖₊ : ℝ≥0∞) + ‖g‖₊) ^ 2 :=
        pow_le_pow_left' htri 2
      have h2 : ∀ a b : ℝ≥0∞, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
        rcases eq_or_ne a ⊤ with rfl | ha <;> rcases eq_or_ne b ⊤ with rfl | hb <;> try simp
        lift a to ℝ≥0 using ha; lift b to ℝ≥0 using hb
        exact_mod_cast (by nlinarith [sq_nonneg ((a : ℝ) - b)] :
          ((a : ℝ) + b) ^ 2 ≤ 2 * (a : ℝ) ^ 2 + 2 * (b : ℝ) ^ 2)
      exact hsq.trans (h2 _ _)
  have h1 : ∫⁻ q, (‖w q‖₊ : ℝ≥0∞) ^ 2 ∂μJ ≤
      2 * (∫⁻ q, (‖w q - g‖₊ : ℝ≥0∞) ^ 2 ∂μJ) + 2 * (‖g‖₊ : ℝ≥0∞) ^ 2 := by
    calc ∫⁻ q, (‖w q‖₊ : ℝ≥0∞) ^ 2 ∂μJ
        ≤ ∫⁻ q, (2 * (‖w q - g‖₊ : ℝ≥0∞) ^ 2 + 2 * (‖g‖₊ : ℝ≥0∞) ^ 2) ∂μJ :=
          lintegral_mono hpt
      _ = 2 * (∫⁻ q, (‖w q - g‖₊ : ℝ≥0∞) ^ 2 ∂μJ) + 2 * (‖g‖₊ : ℝ≥0∞) ^ 2 := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp),
            lintegral_const, measure_univ, mul_one]
  rw [← estimatorVarianceENNReal_def] at h1
  exact lt_of_le_of_lt h1 (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by norm_num) (lt_top_iff_ne_top.mpr hne),
      ENNReal.mul_lt_top (by norm_num) (by simp)⟩)

private lemma contDiff_two_half_norm_sq {d : ℕ} :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 2) :=
  (contDiff_norm_sq ℝ).div_const 2

private lemma gradient_half_norm_sq {d : ℕ} :
    ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 2) = id := by
  ext y i
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 / 2) =
      fun z : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 + 0 := by ext z; ring
  rw [hfun, TauCeti.gradient_mul_norm_sq_add 1 0 y, one_smul, id_eq]

private lemma hasLipschitzGrad_half_norm_sq {d : ℕ} :
    TauCeti.HasLipschitzGrad 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 2)
      (∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 2)) := by
  rw [gradient_half_norm_sq]
  exact TauCeti.hasLipschitzGrad_half_norm_sq

private lemma isPosDef_hessian_half_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (Optimization.hessianMatrix (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 2) x).PosDef := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  have hdiff_fderiv : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((contDiff_two_half_norm_sq.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero)
  have hH_eq_one : Optimization.hessianMatrix f x = 1 := by
    ext j k
    rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff_fderiv j k, gradient_half_norm_sq]
    change (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y) x
      (EuclideanSpace.single j (1 : ℝ))).ofLp k = (1 : Matrix (Fin d) (Fin d) ℝ) j k
    rw [fderiv_fun_id]
    simp [Matrix.one_apply, eq_comm]
  rw [hH_eq_one]
  exact Matrix.PosDef.one

private lemma pnat_sub_one_succ (n : ℕ+) : ((n + 1 : ℕ+) : ℕ) - 1 = ((n : ℕ) - 1) + 1 := by
  have := n.pos
  rw [PNat.add_coe, PNat.one_coe]
  omega

private lemma pos_geometricStepsize {μ₁ c : ℝ} (hμ₁ : 0 < μ₁) (hc0 : 0 < c) (n : ℕ+) :
    0 < geometricStepsize μ₁ c n := by
  rw [geometricStepsize_apply]; positivity

private lemma summable_geometricStepsize {μ₁ c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Summable (geometricStepsize μ₁ c) := by
  have hnat : Summable (fun k : ℕ ↦ geometricStepsize μ₁ c (Equiv.pnatEquivNat.symm k)) := by
    refine ((summable_geometric_of_lt_one hc0.le hc1).mul_left μ₁).congr fun k ↦ ?_
    rw [geometricStepsize_apply]; change μ₁ * c ^ k = μ₁ * c ^ ((k + 1) - 1); simp
  exact Equiv.pnatEquivNat.symm.summable_iff.mp hnat

private lemma varrho_geometric_eq {μ₁ c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Summable (fun n : ℕ+ ↦
      (geometricStepsize μ₁ c (n + 1) - geometricStepsize μ₁ c n) ^ 2 /
        (geometricPMF c hc0 hc1 n).toReal) ∧
      varrho (geometricStepsize μ₁ c) (geometricPMF c hc0 hc1) = μ₁ ^ 2 := by
  have hterm : (fun n : ℕ+ ↦
      (geometricStepsize μ₁ c (n + 1) - geometricStepsize μ₁ c n) ^ 2 /
        (geometricPMF c hc0 hc1 n).toReal) =
      fun n : ℕ+ ↦ μ₁ ^ 2 * (geometricPMF c hc0 hc1 n).toReal := by
    ext n
    rw [geometricStepsize_apply, geometricStepsize_apply, geometricPMF_toReal_apply,
      pnat_sub_one_succ n, pow_succ]
    have hc_ne : c ^ ((n : ℕ) - 1) ≠ 0 := (pow_pos hc0 _).ne'
    have h1c : 1 - c ≠ 0 := by linarith
    field_simp; ring
  have hhasSum : HasSum (fun n : ℕ+ ↦
      (geometricStepsize μ₁ c (n + 1) - geometricStepsize μ₁ c n) ^ 2 /
        (geometricPMF c hc0 hc1 n).toReal) (μ₁ ^ 2) := by
    rw [hterm]
    simpa [mul_one] using (hasSum_pmf_toReal (geometricPMF c hc0 hc1)).mul_left (μ₁ ^ 2)
  exact ⟨hhasSum.summable, by rw [varrho_def, hhasSum.tsum_eq]⟩

private lemma varphi_geometric_eq {μ₁ c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Summable (fun n : ℕ+ ↦
      (geometricStepsize μ₁ c n) ^ 2 / (geometricPMF c hc0 hc1 n).toReal) ∧
      varphi (geometricStepsize μ₁ c) (geometricPMF c hc0 hc1) = μ₁ ^ 2 / (1 - c) ^ 2 := by
  have hterm : (fun n : ℕ+ ↦
      (geometricStepsize μ₁ c n) ^ 2 / (geometricPMF c hc0 hc1 n).toReal) =
      fun n : ℕ+ ↦ (μ₁ ^ 2 / (1 - c)) * (c ^ ((n : ℕ) - 1)) := by
    ext n
    rw [geometricStepsize_apply, geometricPMF_toReal_apply]
    have hc_ne : c ^ ((n : ℕ) - 1) ≠ 0 := (pow_pos hc0 _).ne'
    have h1c : 1 - c ≠ 0 := by linarith
    field_simp
  have hnat : HasSum (fun k : ℕ ↦ (μ₁ ^ 2 / (1 - c)) * c ^ k) (μ₁ ^ 2 / (1 - c) ^ 2) := by
    have h1c : 1 - c ≠ 0 := by linarith
    rw [show μ₁ ^ 2 / (1 - c) ^ 2 = (μ₁ ^ 2 / (1 - c)) * (1 - c)⁻¹ by field_simp]
    exact (hasSum_geometric_of_lt_one hc0.le hc1).mul_left (μ₁ ^ 2 / (1 - c))
  have hpnat : HasSum (fun n : ℕ+ ↦ (μ₁ ^ 2 / (1 - c)) * c ^ ((n : ℕ) - 1))
      (μ₁ ^ 2 / (1 - c) ^ 2) := by
    have heq : (fun n : ℕ+ ↦ (μ₁ ^ 2 / (1 - c)) * c ^ ((n : ℕ) - 1)) =
        (fun k : ℕ ↦ (μ₁ ^ 2 / (1 - c)) * c ^ k) ∘ OrderIso.pnatIsoNat := by
      ext n
      have hsymm : Nat.succPNat (OrderIso.pnatIsoNat n) = n := by
        rw [← OrderIso.pnatIsoNat_symm_apply, OrderIso.symm_apply_apply]
      have hval : (OrderIso.pnatIsoNat n : ℕ) + 1 = (n : ℕ) := congrArg Subtype.val hsymm
      have hk : (OrderIso.pnatIsoNat n : ℕ) = (n : ℕ) - 1 := by omega
      dsimp only [Function.comp_apply]; rw [hk]
    rw [heq]; exact OrderIso.pnatIsoNat.toEquiv.hasSum_iff.mpr hnat
  exact ⟨by rw [hterm]; exact hpnat.summable, by rw [varphi_def, hterm, hpnat.tsum_eq]⟩

private lemma geometricPMF_half_toReal (n : ℕ+) :
    (geometricPMF (1 / 2) (by norm_num) (by norm_num) n).toReal = (1 / 2 : ℝ) ^ (n : ℕ) := by
  rw [geometricPMF_toReal_apply]
  have hn : (n : ℕ) = ((n : ℕ) - 1) + 1 := by have := n.pos; omega
  conv_rhs => rw [hn, pow_succ]
  ring

private lemma geometricStepsize_half_ratios (n : ℕ+) :
    geometricStepsize 1 (1 / 2) n /
        (geometricPMF (1 / 2) (by norm_num) (by norm_num) n).toReal = 2 ∧
      geometricStepsize 1 (1 / 2) (n + 1) /
        (geometricPMF (1 / 2) (by norm_num) (by norm_num) n).toReal = 1 := by
  have hpow : (1 / 2 : ℝ) ^ ((n : ℕ) - 1) ≠ 0 := by positivity
  have hpow_succ : (1 / 2 : ℝ) ^ (n : ℕ) = (1 / 2 : ℝ) ^ ((n : ℕ) - 1) * (1 / 2) := by
    have hn : (n : ℕ) = ((n : ℕ) - 1) + 1 := by have := n.pos; omega
    conv_lhs => rw [hn, pow_succ]
  refine ⟨?_, ?_⟩
  · rw [geometricStepsize_apply, geometricPMF_half_toReal, hpow_succ]; field_simp
  · rw [geometricStepsize_apply, geometricPMF_half_toReal, pnat_sub_one_succ n, pow_succ,
      hpow_succ]
    field_simp

private lemma half_norm_sq_geom_facts :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
    let p : PMF ℕ+ := geometricPMF (1 / 2) (by norm_num) (by norm_num)
    let μ : ℕ+ → ℝ := geometricStepsize 1 (1 / 2)
    ContDiff ℝ 2 f ∧ TauCeti.HasLipschitzGrad 1 f (∇ f) ∧ (∀ n : ℕ+, 0 < μ n) ∧
      Summable μ ∧ IsPositivePMF p :=
  ⟨contDiff_two_half_norm_sq, hasLipschitzGrad_half_norm_sq,
    pos_geometricStepsize (by norm_num) (by norm_num),
    summable_geometricStepsize (by norm_num) (by norm_num),
    isPositivePMF_geometricPMF (1 / 2) (by norm_num) (by norm_num)⟩

/-! ### 1. Variance of `P_1` (`\label{thm:variance}` (a) & `\label{lemma:variance-p1}`) -/

private lemma tsum_ite_one_eq_top (N : ℕ+) :
    (∑' n : ℕ+, if N ≤ n then (1 : ℝ≥0∞) else 0) = ⊤ := by
  by_contra hne_top
  let fnn : ℕ+ → ℝ≥0 := fun n ↦ if N ≤ n then 1 else 0
  have hcoe : (fun n : ℕ+ ↦ if N ≤ n then (1 : ℝ≥0∞) else 0) = fun n ↦ (fnn n : ℝ≥0∞) := by
    ext n; by_cases h : N ≤ n <;> simp [fnn, h]
  rw [hcoe, ← ne_eq, ENNReal.tsum_coe_ne_top_iff_summable] at hne_top
  have htend : Tendsto (fun k : ℕ ↦ (fnn (Nat.succPNat k) : ℝ)) atTop (𝓝 0) :=
    (NNReal.summable_coe.mpr hne_top).comp_injective Nat.succPNat_injective |>.tendsto_atTop_zero
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (htend.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)))
  let m : ℕ := max K (N : ℕ)
  have hge_N : N ≤ Nat.succPNat m := by
    change (N : ℕ) ≤ m + 1
    exact le_trans (le_max_right K (N : ℕ)) (Nat.le_succ m)
  have hval := hK m (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, show (fnn (Nat.succPNat m) : ℝ) = 1 by simp [fnn, hge_N],
    abs_one] at hval
  norm_num at hval

private lemma estimatorVarianceENNReal_p1_scale_eq_top {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousAt f x) {μ : ℕ+ → ℝ} (hμ : IsStepsizeSeq μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p) (hfx : f x ≠ 0) (c : ℝ) (hc : c ≠ 0)
    (P : ℕ+ → EuclideanSpace ℝ (Fin d) → Fin 4 → ℝ)
    (hP3 : ∀ n v, P n v 3 = c * (-(f (x + μ n • v) / μ n) / (p n).toReal)) :
    estimatorVarianceENNReal f p (scaledSphereMeasure d) (uniformFinMeasure 4) x P = ⊤ := by
  let V := scaledSphereMeasure d
  let Q := uniformFinMeasure 4
  by_contra hne_top
  have hlint_w_lt_top := lintegral_norm_sq_lt_top_of_estimatorVarianceENNReal_ne_top hne_top
  obtain ⟨δ, _, hδ⟩ := Metric.continuousAt_iff.mp hf (|f x| / 2) (half_pos (abs_pos.mpr hfx))
  have hd_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  let C : ℝ := min (δ / (2 * Real.sqrt (d : ℝ))) (|c| * |f x| * Real.sqrt (d : ℝ) / 4)
  have hC_pos : 0 < C :=
    lt_min (by positivity) (by have := abs_pos.mpr hc; have := abs_pos.mpr hfx; positivity)
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hμ.tendsto_zero.eventually (Metric.ball_mem_nhds 0 hC_pos))
  let S : Set (EuclideanSpace ℝ (Fin d)) := {v | ‖v‖ = Real.sqrt (d : ℝ)}
  have hS_meas : MeasurableSet S := (isClosed_eq continuous_norm continuous_const).measurableSet
  have hV_S : V S = 1 := by
    have hcompl : V Sᶜ = 0 := ae_iff.mp ae_norm_scaledSphereMeasure
    rw [← compl_compl S, measure_compl hS_meas.compl (measure_ne_top V _), hcompl, measure_univ,
      tsub_zero]
  have hQ3 : Q {(3 : Fin 4)} = 1 / 4 := by
    dsimp [Q]; rw [uniformFinMeasure_def, ProbabilityTheory.uniformOn_univ]
    simp only [Fintype.card_fin]; norm_num
  have hprod_ge : (V.prod Q) (S ×ˢ {(3 : Fin 4)}) = 1 / 4 := by
    rw [Measure.prod_prod, hV_S, hQ3, one_mul]
  let lower : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 4 → ℝ≥0∞ :=
    fun q ↦ if N ≤ q.1 ∧ q.2.1 ∈ S ∧ q.2.2 = 3 then ENNReal.ofReal (4 / (p q.1).toReal) else 0
  have hlower_meas : Measurable lower := by
    let T : Set (ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 4) := {n : ℕ+ | N ≤ n} ×ˢ (S ×ˢ {(3 : Fin 4)})
    have hT_meas : MeasurableSet T :=
      MeasurableSet.of_discrete.prod (hS_meas.prod MeasurableSet.of_discrete)
    have hfun : lower = T.indicator (fun q ↦ ENNReal.ofReal (4 / (p q.1).toReal)) := by
      ext ⟨n, v, u⟩; simp [lower, T, Set.indicator_apply]
    rw [hfun]
    exact ((Measurable.of_discrete (f := fun n ↦ ENNReal.ofReal (4 / (p n).toReal))).comp
      measurable_fst).indicator hT_meas
  have hlower_le : ∀ q, lower q ≤ (‖P q.1 q.2.1 q.2.2 • q.2.1‖₊ : ℝ≥0∞) ^ 2 := by
    rintro ⟨n, v, u⟩
    by_cases hq : N ≤ n ∧ v ∈ S ∧ u = 3
    · rcases hq with ⟨hn, hv, rfl⟩
      have hμn_lt : μ n < C := by
        have hdist := hN n hn; rwa [Real.dist_eq, sub_zero, abs_of_pos (hμ.pos n)] at hdist
      have hμn_δ : μ n * Real.sqrt (d : ℝ) < δ := by
        linarith [(lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hμn_lt (min_le_left _ _))]
      have hμn_fx : μ n ≤ |c| * |f x| * Real.sqrt (d : ℝ) / 4 :=
        le_of_lt (lt_of_lt_of_le hμn_lt (min_le_right _ _))
      have hv_norm : ‖v‖ = Real.sqrt (d : ℝ) := hv
      have hdist_x : dist (x + μ n • v) x < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hμ.pos n),
          hv_norm]; exact hμn_δ
      have hfx_lb : |f x| / 2 ≤ |f (x + μ n • v)| := by
        have hf_diff := hδ hdist_x; rw [Real.dist_eq] at hf_diff
        have htri : |f x| - |f (x + μ n • v)| ≤ |f (x + μ n • v) - f x| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
        linarith
      have hp_pos : 0 < (p n).toReal := hp.toReal_pos n
      have hnorm_ge : 2 / (p n).toReal ≤ ‖P n v 3 • v‖ := by
        rw [norm_smul, Real.norm_eq_abs, hP3 n v, abs_mul, abs_div, abs_neg, abs_div,
          abs_of_pos (hμ.pos n), abs_of_pos hp_pos, hv_norm]
        have hnum : |c| * (|f x| / 2) * Real.sqrt (d : ℝ) ≤
            |c| * |f (x + μ n • v)| * Real.sqrt (d : ℝ) := by gcongr
        rw [show |c| * (|f (x + μ n • v)| / μ n / (p n).toReal) * Real.sqrt (d : ℝ) =
          (|c| * |f (x + μ n • v)| * Real.sqrt (d : ℝ)) / μ n / (p n).toReal by ring]
        exact div_le_div_of_nonneg_right ((le_div_iff₀ (hμ.pos n)).mpr (by linarith)) hp_pos.le
      have hsq_ge : 4 / (p n).toReal ≤ ‖P n v 3 • v‖ ^ 2 := by
        have hsq1 := pow_le_pow_left₀ (by positivity) hnorm_ge 2
        have hp_le : (p n).toReal ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one n)
        have hsq2 : 4 / (p n).toReal ≤ 4 / (p n).toReal ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hp_pos) (by nlinarith)
        linarith [show (2 / (p n).toReal) ^ 2 = 4 / (p n).toReal ^ 2 by ring]
      have hcoe_sq : ENNReal.ofReal (‖P n v 3 • v‖ ^ 2) = (‖P n v 3 • v‖₊ : ℝ≥0∞) ^ 2 := by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
      simpa [lower, hn, hv] using (ENNReal.ofReal_le_ofReal hsq_ge).trans_eq hcoe_sq
    · simp [lower, hq]
  have hlower_top : ∫⁻ q, lower q ∂estimatorJointMeasure p V Q = ⊤ := by
    rw [estimatorJointMeasure_def, lintegral_prod _ hlower_meas.aemeasurable, lintegral_countable']
    have hterm : ∀ n : ℕ+, (∫⁻ vu, lower (n, vu.1, vu.2) ∂(V.prod Q)) * p.toMeasure {n} =
        if N ≤ n then 1 else 0 := fun n ↦ by
      rw [p.toMeasure_apply_singleton n MeasurableSet.of_discrete, mul_comm]
      by_cases hn : N ≤ n
      · have hslice : (fun vu : EuclideanSpace ℝ (Fin d) × Fin 4 ↦ lower (n, vu.1, vu.2)) =
            (S ×ˢ {(3 : Fin 4)}).indicator (fun _ ↦ ENNReal.ofReal (4 / (p n).toReal)) := by
          ext ⟨v, u⟩; by_cases hvu : v ∈ S ∧ u = 3 <;> simp [lower, hn, hvu]
        rw [hslice, lintegral_indicator (hS_meas.prod MeasurableSet.of_discrete),
          setLIntegral_const, hprod_ge]
        have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        rw [h14, ← ENNReal.ofReal_mul (by positivity),
          show 4 / (p n).toReal * (1 / 4) = ((p n).toReal)⁻¹ by ring,
          ENNReal.ofReal_inv_of_pos (hp.toReal_pos n), ENNReal.ofReal_toReal (p.apply_ne_top n),
          ENNReal.mul_inv_cancel (hp.pos n).ne' (p.apply_ne_top n), ite_eq_left_iff.mpr]
        exact fun hnot ↦ absurd hn hnot
      · have hslice : (fun vu : EuclideanSpace ℝ (Fin d) × Fin 4 ↦ lower (n, vu.1, vu.2)) =
            fun _ ↦ 0 := by ext ⟨v, u⟩; simp [lower, hn]
        rw [hslice, lintegral_zero, mul_zero, ite_eq_right_iff.mpr]
        exact fun hle ↦ absurd hle hn
    simp_rw [hterm]; exact tsum_ite_one_eq_top N
  exact hlint_w_lt_top.ne (top_unique (hlower_top ▸ lintegral_mono hlower_le))

/-- Sharp infinite-variance theorem for `estimatorP1`: whenever `f` is continuous at `x` with
`f x ≠ 0`, `μ` is a positive vanishing stepsize sequence, and `p` is a positive PMF on `ℕ+`, the
extended nonnegative variance of `estimatorP1 f μ p x` equals `⊤`. -/
theorem estimatorVarianceENNReal_estimatorP1_eq_top_of_ne_zero {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousAt f x) {μ : ℕ+ → ℝ} (hμ : IsStepsizeSeq μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p) (hfx : f x ≠ 0) :
    estimatorVarianceENNReal f p (scaledSphereMeasure d) (uniformFinMeasure 4) x
      (estimatorP1 f μ p x) = ⊤ :=
  estimatorVarianceENNReal_p1_scale_eq_top hf hμ hp hfx 4 (by norm_num) (estimatorP1 f μ p x)
    fun n v ↦ estimatorP1_three f μ p x n v

/-- Companion divergence theorem for the unrescaled selection formula `rawEstimatorP1`: whenever
`f` is continuous at `x` with `f x ≠ 0`, its extended nonnegative variance equals `⊤`. -/
theorem estimatorVarianceENNReal_rawEstimatorP1_eq_top_of_ne_zero {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousAt f x) {μ : ℕ+ → ℝ} (hμ : IsStepsizeSeq μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p) (hfx : f x ≠ 0) :
    estimatorVarianceENNReal f p (scaledSphereMeasure d) (uniformFinMeasure 4) x
      (rawEstimatorP1 f μ p x) = ⊤ :=
  estimatorVarianceENNReal_p1_scale_eq_top hf hμ hp hfx 1 one_ne_zero (rawEstimatorP1 f μ p x)
    fun n v ↦ by simp [rawEstimatorP1_three]

/-- Failure of square-integrability for `estimatorP1` whenever `f` is continuous at `x` with
`f x ≠ 0`. -/
theorem not_memLp_two_estimatorP1_of_ne_zero {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousAt f x) {μ : ℕ+ → ℝ} (hμ : IsStepsizeSeq μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p) (hfx : f x ≠ 0) :
    ¬ MemLp (fun q ↦ estimatorP1 f μ p x q.1 q.2.1 q.2.2 • q.2.1) 2
      (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 4)) := by
  intro hmem
  have hfin := estimatorVarianceENNReal_eq_ofReal f p (scaledSphereMeasure d)
    (uniformFinMeasure 4) x (estimatorP1 f μ p x) hmem
  rw [estimatorVarianceENNReal_estimatorP1_eq_top_of_ne_zero hf hμ hp hfx] at hfin
  exact ENNReal.top_ne_ofReal hfin

/-- Repaired infinite-variance lemma for `estimatorP1`: under second-order smoothness, positive
summable stepsizes, a positive PMF `p`, and `f x ≠ 0`, `estimatorP1` belongs to `InUnbiasedFamily`
yet has extended nonnegative variance `⊤` and is not square-integrable. -/
theorem lemma_variance_p1_repaired {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f)) {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n)
    (hμ_sum : Summable μ) {p : PMF ℕ+} (hp : IsPositivePMF p)
    {x : EuclideanSpace ℝ (Fin d)} (hfx : f x ≠ 0) :
    InUnbiasedFamily f μ p (scaledSphereMeasure d) (uniformFinMeasure 4) x
        (estimatorP1 f μ p x) ∧
      estimatorVarianceENNReal f p (scaledSphereMeasure d) (uniformFinMeasure 4) x
        (estimatorP1 f μ p x) = ⊤ ∧
      ¬ MemLp (fun q ↦ estimatorP1 f μ p x q.1 q.2.1 q.2.2 • q.2.1) 2
        (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 4)) := by
  have hseq := isStepsizeSeq_of_summable hμ_pos hμ_sum
  exact ⟨inUnbiasedFamily_estimatorP1 hfC2 hfL hμ_pos hμ_sum hp (scaledSphereMeasure d) x,
    estimatorVarianceENNReal_estimatorP1_eq_top_of_ne_zero hfC2.continuous.continuousAt hseq hp hfx,
    not_memLp_two_estimatorP1_of_ne_zero hfC2.continuous.continuousAt hseq hp hfx⟩

/-- Main infinite-variance theorem for `estimatorP1`: whenever there exists `x` with positive
definite Hessian and `f x ≠ 0`, `estimatorP1` at `x` is unbiased with variance `⊤`. -/
theorem thm_variance_p1 {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f)) {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n)
    (hμ_sum : Summable μ) {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hex : ∃ x : EuclideanSpace ℝ (Fin d), (Optimization.hessianMatrix f x).PosDef ∧ f x ≠ 0) :
    ∃ x : EuclideanSpace ℝ (Fin d),
      (Optimization.hessianMatrix f x).PosDef ∧ f x ≠ 0 ∧
      InUnbiasedFamily f μ p (scaledSphereMeasure d) (uniformFinMeasure 4) x
        (estimatorP1 f μ p x) ∧
      estimatorVarianceENNReal f p (scaledSphereMeasure d) (uniformFinMeasure 4) x
        (estimatorP1 f μ p x) = ⊤ := by
  rcases hex with ⟨x, hpos, hfx⟩
  rcases lemma_variance_p1_repaired hfC2 hfL hμ_pos hμ_sum hp hfx with ⟨hunb, htop, _⟩
  exact ⟨x, hpos, hfx, hunb, htop⟩

/-- Genuine-carrier counterexample disproving the unguarded `P_1` infinite-variance lemma when the
condition `f x ≠ 0` is omitted: on `EuclideanSpace ℝ (Fin 2)` with `f y = ‖y‖ ^ 2 / 2` at `x = 0`,
`p = geometricPMF (1 / 2)`, and `μ = geometricStepsize 1 (1 / 2)`, the Hessian at `0` is positive
definite yet `estimatorP1` is square-integrable with finite variance. -/
theorem counterexample_lemma_variance_p1 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
    let p : PMF ℕ+ := geometricPMF (1 / 2) (by norm_num) (by norm_num)
    let μ : ℕ+ → ℝ := geometricStepsize 1 (1 / 2)
    ContDiff ℝ 2 f ∧ TauCeti.HasLipschitzGrad 1 f (∇ f) ∧ (∀ n : ℕ+, 0 < μ n) ∧
      Summable μ ∧ IsPositivePMF p ∧ (Optimization.hessianMatrix f 0).PosDef ∧
      MemLp (fun q ↦ estimatorP1 f μ p 0 q.1 q.2.1 q.2.2 • q.2.1) 2
        (estimatorJointMeasure p (scaledSphereMeasure 2) (uniformFinMeasure 4)) ∧
      estimatorVarianceENNReal f p (scaledSphereMeasure 2) (uniformFinMeasure 4) 0
        (estimatorP1 f μ p 0) ≠ ⊤ := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let p : PMF ℕ+ := geometricPMF (1 / 2) (by norm_num) (by norm_num)
  let μ : ℕ+ → ℝ := geometricStepsize 1 (1 / 2)
  have hfC2 : ContDiff ℝ 2 f := contDiff_two_half_norm_sq
  have hfL : TauCeti.HasLipschitzGrad 1 f (∇ f) := hasLipschitzGrad_half_norm_sq
  have hμ_pos : ∀ n : ℕ+, 0 < μ n := pos_geometricStepsize (by norm_num) (by norm_num)
  have hμ_sum : Summable μ := summable_geometricStepsize (by norm_num) (by norm_num)
  have hp : IsPositivePMF p := isPositivePMF_geometricPMF (1 / 2) (by norm_num) (by norm_num)
  have hposdef : (Optimization.hessianMatrix f 0).PosDef := isPosDef_hessian_half_norm_sq 0
  have hmeas : Measurable (fun q : ℕ+ × EuclideanSpace ℝ (Fin 2) × Fin 4 ↦
      estimatorP1 f μ p 0 q.1 q.2.1 q.2.2 • q.2.1) := by
    refine measurable_joint_of_measurable (h := fun q : ℕ+ × EuclideanSpace ℝ (Fin 2) × Fin 4 ↦
      estimatorP1 f μ p 0 q.1 q.2.1 q.2.2 • q.2.1) fun n u ↦ ?_
    have hP_cont : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ estimatorP1 f μ p 0 n v u) := by
      have hterm : ∀ m : ℕ+, Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ f (0 + μ m • v)) :=
        fun m ↦ hfC2.continuous.comp (continuous_const.add
          ((continuous_const (y := μ m)).smul continuous_id))
      rcases fin4_cases u with rfl | rfl | rfl | rfl
      · simpa [estimatorP1_zero] using continuous_const
      · simp_rw [estimatorP1_one]; exact continuous_const.mul ((hterm 1).div_const _)
      · simp_rw [estimatorP1_two]
        exact continuous_const.mul (((hterm (n + 1)).div_const _).div_const _)
      · simp_rw [estimatorP1_three]
        exact continuous_const.mul ((((hterm n).div_const _).neg).div_const _)
    exact (hP_cont.smul continuous_id).measurable
  have hbound : ∀ᵐ q ∂estimatorJointMeasure p (scaledSphereMeasure 2) (uniformFinMeasure 4),
      ‖estimatorP1 f μ p 0 q.1 q.2.1 q.2.2 • q.2.1‖ ^ 2 ≤ 128 := by
    filter_upwards [ae_norm_sq_estimatorJointMeasure p (uniformFinMeasure 4)] with ⟨n, v, u⟩ hq
    dsimp only at hq; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hq]
    have hf_eval : ∀ m : ℕ+, f (0 + μ m • v) = (μ m) ^ 2 := fun m ↦ by
      simp only [f, zero_add, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hq]; ring
    have hrat := geometricStepsize_half_ratios n
    have hP_sq_le : (estimatorP1 f μ p 0 n v u) ^ 2 ≤ 64 := by
      rcases fin4_cases u with rfl | rfl | rfl | rfl
      · simp [estimatorP1_zero, f]
      · rw [estimatorP1_one, hf_eval 1, show μ 1 = 1 by simp [μ]]; norm_num
      · rw [estimatorP1_two, hf_eval (n + 1),
          show (μ (n + 1)) ^ 2 / μ (n + 1) = μ (n + 1) by
            have := (hμ_pos (n + 1)).ne'; field_simp, hrat.2]; norm_num
      · rw [estimatorP1_three, hf_eval n,
          show (μ n) ^ 2 / μ n = μ n by have := (hμ_pos n).ne'; field_simp,
          neg_div, hrat.1]; norm_num
    nlinarith [show (2 : ℝ) = ↑(2 : ℕ) by norm_num]
  have hmemLp := memLp_two_smul_of_bound hmeas (fun _ ↦ by norm_num)
    ((summable_pmf_toReal p).mul_right 128) hbound
  have hne_top : estimatorVarianceENNReal f p (scaledSphereMeasure 2) (uniformFinMeasure 4) 0
      (estimatorP1 f μ p 0) ≠ ⊤ := by
    rw [estimatorVarianceENNReal_eq_ofReal f p (scaledSphereMeasure 2) (uniformFinMeasure 4) 0
      (estimatorP1 f μ p 0) hmemLp]
    exact ENNReal.ofReal_ne_top
  exact ⟨hfC2, hfL, hμ_pos, hμ_sum, hp, hposdef, hmemLp, hne_top⟩

/-! ### 2. Variance of `P_3` (`\label{thm:variance}` (b) & `\label{lemma:variance-p3}`) -/

/-- Square-integrability of the three-evaluation estimator `estimatorP3` under `ContDiff ℝ 2 f`,
`L`-Lipschitz gradient, positive stepsizes, a positive PMF, and finite `varrho`. -/
theorem memLp_two_estimatorP3 {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun q ↦ estimatorP3 f μ p x q.1 q.2.1 q.2.2 • q.2.1) 2
      (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 2)) := by
  have hmeas : Measurable (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 2 ↦
      estimatorP3 f μ p x q.1 q.2.1 q.2.2 • q.2.1) := by
    refine measurable_joint_of_measurable (h := fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 2 ↦
      estimatorP3 f μ p x q.1 q.2.1 q.2.2 • q.2.1) fun n u ↦ ?_
    have hcont : Continuous (fun v ↦ estimatorP3 f μ p x n v u) := by
      rcases fin2_cases u with rfl | rfl
      · simp_rw [estimatorP3_zero]
        exact continuous_const.mul (((continuous_diffQuotient hfC2.continuous x (μ (n + 1))).sub
          (continuous_diffQuotient hfC2.continuous x (μ n))).div_const _)
      · simp_rw [estimatorP3_one]
        exact continuous_const.mul (continuous_diffQuotient hfC2.continuous x (μ 1))
    exact (hcont.smul continuous_id).measurable
  let B : ℕ+ → ℝ := fun n ↦
    (d : ℝ) * (8 * ‖∇ f x‖ ^ 2 * (d : ℝ) + 2 * L ^ 2 * (d : ℝ) ^ 2 * (μ 1) ^ 2 +
      L ^ 2 * (d : ℝ) ^ 2 * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal ^ 2))
  have hsumB : Summable (fun n : ℕ+ ↦ (p n).toReal * B n) := by
    have heq : (fun n : ℕ+ ↦ (p n).toReal * B n) = fun n ↦
        (p n).toReal * ((d : ℝ) * (8 * ‖∇ f x‖ ^ 2 * (d : ℝ) +
          2 * L ^ 2 * (d : ℝ) ^ 2 * (μ 1) ^ 2)) +
        ((d : ℝ) * L ^ 2 * (d : ℝ) ^ 2) * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal) := by
      ext n; have hp_ne := hp.toReal_ne_zero n; dsimp [B]; field_simp [hp_ne]
    rw [heq]; exact ((summable_pmf_toReal p).mul_right _).add (hvarrho.mul_left _)
  refine memLp_two_smul_of_bound hmeas (fun n ↦ by dsimp [B]; positivity) hsumB ?_
  filter_upwards [ae_norm_sq_estimatorJointMeasure p (uniformFinMeasure 2)] with ⟨n, v, u⟩ hq
  dsimp only at hq; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hq, mul_comm _ (d : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
  have ha : ⟪∇ f x, v⟫_ℝ ^ 2 ≤ ‖∇ f x‖ ^ 2 * (d : ℝ) := by
    calc ⟪∇ f x, v⟫_ℝ ^ 2 = |⟪∇ f x, v⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖∇ f x‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖∇ f x‖ ^ 2 * (d : ℝ) := by rw [mul_pow, hq]
  have hb := diffRemainder_sq_le hfL x v (hμ_pos 1) hq
  have hc := diffRemainder_sub_div_sq_le hfL x v (hμ_pos (n + 1)) (hμ_pos n) hq (q := (p n).toReal)
  have hnn1 : 0 ≤ ‖∇ f x‖ ^ 2 * (d : ℝ) := by positivity
  have hnn2 : 0 ≤ L ^ 2 * (d : ℝ) ^ 2 * (μ 1) ^ 2 := by positivity
  have hnn3 : 0 ≤ L ^ 2 * (d : ℝ) ^ 2 * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal ^ 2) := by positivity
  rcases fin2_cases u with rfl | rfl
  · rw [estimatorP3_zero, diffQuotient_sub_diffQuotient f x v (hμ_pos (n + 1)).ne' (hμ_pos n).ne',
      show (2 * ((diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) /
        (p n).toReal)) ^ 2 = 4 * ((diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) /
          (p n).toReal) ^ 2 by ring]; linarith
  · rw [estimatorP3_one, diffQuotient_eq_inner_add_diffRemainder f x v (hμ_pos 1).ne']
    have h8 : (2 * (⟪∇ f x, v⟫_ℝ + diffRemainder f x v (μ 1))) ^ 2 ≤
        8 * ⟪∇ f x, v⟫_ℝ ^ 2 + 8 * (diffRemainder f x v (μ 1)) ^ 2 := by
      nlinarith [sq_nonneg (⟪∇ f x, v⟫_ℝ - diffRemainder f x v (μ 1))]
    linarith

/-- Joint unbiasedness of `estimatorP3` under `ContDiff ℝ 2 f`, `L`-Lipschitz gradient, positive
summable stepsizes, a positive PMF, and finite `varrho`. -/
theorem integral_joint_estimatorP3 {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ q, estimatorP3 f μ p x q.1 q.2.1 q.2.2 • q.2.1
      ∂estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 2) = ∇ f x :=
  thm_unbiased_gradient_joint
    (inUnbiasedFamily_estimatorP3 hfC2 hfL hμ_pos hμ_sum hp (scaledSphereMeasure d) x)
    hasIsotropicSecondMoment_scaledSphereMeasure
    ((memLp_two_estimatorP3 hfC2 hfL hμ_pos hp hvarrho x).integrable one_le_two)

private lemma estimatorP3_sub_telescopingTerm_sq {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℕ+ → ℝ) (p : PMF ℕ+)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)) (u : Fin 2) :
    (estimatorP3 f μ p x n v u - telescopingTerm f μ p x n v) ^ 2 =
      (diffQuotient f x v (μ 1) -
        (diffQuotient f x v (μ (n + 1)) - diffQuotient f x v (μ n)) / (p n).toReal) ^ 2 := by
  rcases fin2_cases u with rfl | rfl <;>
    simp only [estimatorP3_zero, estimatorP3_one, telescopingTerm_apply] <;> ring

/-- Sharp repaired relative variance bound for `estimatorP3` in terms of `estimatorP4`:
`Var[P_3 v] ≤ Var[P_4 v] + 2 d ‖∇ f x‖^2 + (7 / 4) L^2 d^3 μ_1^2 + (1 / 4) L^2 d^3 ϱ`. -/
theorem lemma_variance_p3_repaired {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    (x : EuclideanSpace ℝ (Fin d)) :
    estimatorVariance f p (scaledSphereMeasure d) (uniformFinMeasure 2) x
        (estimatorP3 f μ p x) ≤
      estimatorVariance f p (scaledSphereMeasure d) (uniformFinMeasure 1) x
          (estimatorP4 f μ p x) +
        2 * (d : ℝ) * ‖∇ f x‖ ^ 2 + 7 * L ^ 2 / 4 * (d : ℝ) ^ 3 * (μ 1) ^ 2 +
        L ^ 2 / 4 * (d : ℝ) ^ 3 * varrho μ p := by
  let V := scaledSphereMeasure d; let Q₂ := uniformFinMeasure 2
  let μJ := estimatorJointMeasure p V Q₂
  have hP3_unb := inUnbiasedFamily_estimatorP3 hfC2 hfL hμ_pos hμ_sum hp V x
  have hP3_L2 := memLp_two_estimatorP3 hfC2 hfL hμ_pos hp hvarrho x
  have hP4_L2 := memLp_two_estimatorP4 hfC2 hfL hμ_pos hp hvarrho x
  have hP3_mean := integral_joint_estimatorP3 hfC2 hfL hμ_pos hμ_sum hp hvarrho x
  have hP4_mean := integral_joint_estimatorP4 hfC2 hfL hμ_pos hμ_sum hp hvarrho x
  rw [estimatorVariance_eq_add_estimatorP4 hP3_unb hP3_L2 hP4_L2 hP3_mean hP4_mean]
  have hdiff_L2 := (memLp_two_scalar_of_smul hP3_L2).sub
    (memLp_two_telescopingTerm_joint hfC2.continuous hP4_L2)
  have hint_diff_sq : Integrable (fun q ↦
      (estimatorP3 f μ p x q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) ^ 2)
      (p.toMeasure.prod (V.prod Q₂)) := by
    simpa [μJ, estimatorJointMeasure_def] using
      (memLp_two_iff_integrable_sq hdiff_L2.aestronglyMeasurable).mp hdiff_L2
  have hexcess_vu : ∀ (v : EuclideanSpace ℝ (Fin d)) (u : Fin 2), ‖v‖ ^ 2 = (d : ℝ) →
      ∫ n, (estimatorP3 f μ p x n v u - telescopingTerm f μ p x n v) ^ 2 ∂p.toMeasure ≤
        2 * ⟪∇ f x, v⟫_ℝ ^ 2 + (7 * L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2 +
          L ^ 2 * (d : ℝ) ^ 2 / 4 * varrho μ p) := by
    intro v u hv
    let a := ⟪∇ f x, v⟫_ℝ; let b := diffRemainder f x v (μ 1)
    let c : ℕ+ → ℝ := fun n ↦
      (diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) / (p n).toReal
    rcases remainder_c_facts hfL hμ_pos hμ_sum hp hvarrho x v hv with
      ⟨hc_int, hc_int_eq, hc2_int, hc2_le⟩
    have hexp : (fun n : ℕ+ ↦ (estimatorP3 f μ p x n v u - telescopingTerm f μ p x n v) ^ 2) =
        fun n ↦ ((a + b) ^ 2 - 2 * (a + b) * c n) + (c n) ^ 2 := by
      ext n
      rw [estimatorP3_sub_telescopingTerm_sq,
        diffQuotient_eq_inner_add_diffRemainder f x v (hμ_pos 1).ne',
        diffQuotient_sub_diffQuotient f x v (hμ_pos (n + 1)).ne' (hμ_pos n).ne']
      dsimp [a, b, c]; ring
    have hint1 : Integrable (fun _ : ℕ+ ↦ (a + b) ^ 2) p.toMeasure := integrable_const _
    have hint2 : Integrable (fun n : ℕ+ ↦ 2 * (a + b) * c n) p.toMeasure :=
      hc_int.const_mul (2 * (a + b))
    have hsplit1 : ∫ n, ((a + b) ^ 2 - 2 * (a + b) * c n) + (c n) ^ 2 ∂p.toMeasure =
        (∫ n, (a + b) ^ 2 - 2 * (a + b) * c n ∂p.toMeasure) + ∫ n, (c n) ^ 2 ∂p.toMeasure :=
      integral_add (hint1.sub hint2) hc2_int
    have hsplit2 : ∫ n, (a + b) ^ 2 - 2 * (a + b) * c n ∂p.toMeasure =
        (∫ _ : ℕ+, (a + b) ^ 2 ∂p.toMeasure) - ∫ n, 2 * (a + b) * c n ∂p.toMeasure :=
      integral_sub hint1 hint2
    rw [hexp, hsplit1, hsplit2, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, hc_int_eq]
    have hb_sq := diffRemainder_sq_le hfL x v (hμ_pos 1) hv
    have hpoly : (a + b) ^ 2 - 2 * (a + b) * (-b) ≤ 2 * a ^ 2 + 7 * b ^ 2 := by
      nlinarith [sq_nonneg (a - 2 * b)]
    linarith
  let C0 := 7 * L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2 + L ^ 2 * (d : ℝ) ^ 2 / 4 * varrho μ p
  have hint_dom_vu : Integrable (fun vu : EuclideanSpace ℝ (Fin d) × Fin 2 ↦
      2 * (⟪∇ f x, vu.1⟫_ℝ * ⟪∇ f x, vu.1⟫_ℝ) + 0 * ⟪∇ f x, vu.1⟫_ℝ + C0) (V.prod Q₂) :=
    ((((integrable_inner_sq_scaledSphereMeasure (∇ f x)).const_mul 2).add
      (((innerSL ℝ (∇ f x)).integrable_comp
        (hasIsotropicSecondMoment_scaledSphereMeasure.memLp_id.integrable one_le_two)).const_mul
        0)).comp_fst (ν := Q₂)).add (integrable_const _)
  have hae_vu : ∀ᵐ vu ∂(V.prod Q₂),
      (∫ n, (estimatorP3 f μ p x n vu.1 vu.2 - telescopingTerm f μ p x n vu.1) ^ 2 ∂p.toMeasure) ≤
        2 * (⟪∇ f x, vu.1⟫_ℝ * ⟪∇ f x, vu.1⟫_ℝ) + 0 * ⟪∇ f x, vu.1⟫_ℝ + C0 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_norm_sq_scaledSphereMeasure] with
      ⟨v, u⟩ hv
    simpa [sq, zero_mul, add_zero, C0, add_assoc] using hexcess_vu v u hv
  have hexcess_int_le :
      ∫ q, (estimatorP3 f μ p x q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) ^ 2 ∂μJ ≤
        2 * ‖∇ f x‖ ^ 2 + C0 := by
    rw [show μJ = p.toMeasure.prod (V.prod Q₂) from estimatorJointMeasure_def p V Q₂,
      integral_prod_symm _ hint_diff_sq]
    calc ∫ vu, (∫ n, (estimatorP3 f μ p x n vu.1 vu.2 -
            telescopingTerm f μ p x n vu.1) ^ 2 ∂p.toMeasure) ∂(V.prod Q₂)
        ≤ ∫ vu, (2 * (⟪∇ f x, vu.1⟫_ℝ * ⟪∇ f x, vu.1⟫_ℝ) + 0 * ⟪∇ f x, vu.1⟫_ℝ + C0)
            ∂(V.prod Q₂) :=
          integral_mono_ae hint_diff_sq.integral_prod_right hint_dom_vu hae_vu
      _ = 2 * ‖∇ f x‖ ^ 2 + C0 := by
          rw [integral_prod _ hint_dom_vu]
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
          exact integral_quad_inner_scaledSphereMeasure 2 0 C0 (∇ f x)
  have hmul_le := mul_le_mul_of_nonneg_left hexcess_int_le (Nat.cast_nonneg d)
  linarith [show (d : ℝ) * (2 * ‖∇ f x‖ ^ 2 + C0) =
      2 * (d : ℝ) * ‖∇ f x‖ ^ 2 + 7 * L ^ 2 / 4 * (d : ℝ) ^ 3 * (μ 1) ^ 2 +
        L ^ 2 / 4 * (d : ℝ) ^ 3 * varrho μ p by dsimp [C0]; ring]

/-- Sharp repaired standalone variance upper bound for `estimatorP3`:
`Var[P_3 v] ≤ (3 d - 1) ‖∇ f x‖^2 + (7 / 4) L^2 d^3 μ_1^2 + (1 / 2) L^2 d^3 ϱ`. -/
theorem thm_variance_p3_repaired {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    (x : EuclideanSpace ℝ (Fin d)) :
    estimatorVariance f p (scaledSphereMeasure d) (uniformFinMeasure 2) x
        (estimatorP3 f μ p x) ≤
      (3 * (d : ℝ) - 1) * ‖∇ f x‖ ^ 2 + 7 * L ^ 2 / 4 * (d : ℝ) ^ 3 * (μ 1) ^ 2 +
        L ^ 2 / 2 * (d : ℝ) ^ 3 * varrho μ p := by
  have hrel := lemma_variance_p3_repaired hfC2 hfL hμ_pos hμ_sum hp hvarrho x
  have hp4 := lemma_variance_p4_sharp hfL hμ_pos hμ_sum hp hvarrho x; linarith

/-- Genuine-carrier counterexample disproving the paper's stated relative variance inequality for
`estimatorP3`: on `EuclideanSpace ℝ (Fin 2)` (`d = 2`) with `f y = ‖y‖ ^ 2 / 2` (`L = 1`),
`x = EuclideanSpace.single 0 10`, `p = geometricPMF (1 / 2)`, and `μ = geometricStepsize 1 (1 / 2)`,
all standing hypotheses hold, yet `Var[P_3 v] = Var[P_4 v] + 208 > Var[P_4 v] + 2`. -/
theorem counterexample_lemma_variance_p3 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 10
    let p : PMF ℕ+ := geometricPMF (1 / 2) (by norm_num) (by norm_num)
    let μ : ℕ+ → ℝ := geometricStepsize 1 (1 / 2)
    ContDiff ℝ 2 f ∧ TauCeti.HasLipschitzGrad 1 f (∇ f) ∧ (∀ n : ℕ+, 0 < μ n) ∧
      Summable μ ∧ IsPositivePMF p ∧
      Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal) ∧
      ¬ (estimatorVariance f p (scaledSphereMeasure 2) (uniformFinMeasure 2) x
            (estimatorP3 f μ p x) ≤
          estimatorVariance f p (scaledSphereMeasure 2) (uniformFinMeasure 1) x
            (estimatorP4 f μ p x) +
            1 ^ 2 / 8 * (2 : ℝ) ^ 3 * (μ 1) ^ 2 + 1 ^ 2 / 8 * (2 : ℝ) ^ 3 * varrho μ p) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 10
  let p : PMF ℕ+ := geometricPMF (1 / 2) (by norm_num) (by norm_num)
  let μ : ℕ+ → ℝ := geometricStepsize 1 (1 / 2)
  let V := scaledSphereMeasure 2; let Q₂ := uniformFinMeasure 2
  let μJ := estimatorJointMeasure p V Q₂
  have hfC2 : ContDiff ℝ 2 f := contDiff_two_half_norm_sq
  have hfL : TauCeti.HasLipschitzGrad 1 f (∇ f) := hasLipschitzGrad_half_norm_sq
  have hμ_pos : ∀ n : ℕ+, 0 < μ n := pos_geometricStepsize (by norm_num) (by norm_num)
  have hμ_sum : Summable μ := summable_geometricStepsize (by norm_num) (by norm_num)
  have hp : IsPositivePMF p := isPositivePMF_geometricPMF (1 / 2) (by norm_num) (by norm_num)
  have hvar := varrho_geometric_eq (μ₁ := 1) (c := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨hfC2, hfL, hμ_pos, hμ_sum, hp, hvar.1, fun hbad ↦ ?_⟩
  have hdecomp := estimatorVariance_eq_add_estimatorP4
    (inUnbiasedFamily_estimatorP3 hfC2 hfL hμ_pos hμ_sum hp V x)
    (memLp_two_estimatorP3 hfC2 hfL hμ_pos hp hvar.1 x)
    (memLp_two_estimatorP4 hfC2 hfL hμ_pos hp hvar.1 x)
    (integral_joint_estimatorP3 hfC2 hfL hμ_pos hμ_sum hp hvar.1 x)
    (integral_joint_estimatorP4 hfC2 hfL hμ_pos hμ_sum hp hvar.1 x)
  have hae_excess : (fun q : ℕ+ × EuclideanSpace ℝ (Fin 2) × Fin 2 ↦
      (estimatorP3 f μ p x q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) ^ 2) =ᵐ[μJ]
      fun q ↦ (⟪x, q.2.1⟫_ℝ + 2) ^ 2 := by
    filter_upwards [ae_norm_sq_estimatorJointMeasure p Q₂] with ⟨n, v, u⟩ hq
    dsimp only at hq; rw [estimatorP3_sub_telescopingTerm_sq]
    have hdq : ∀ m : ℝ, m ≠ 0 → diffQuotient f x v m = ⟪x, v⟫_ℝ + m := fun m hm ↦ by
      rw [diffQuotient_apply]
      have hnorm : ‖x + m • v‖ ^ 2 = ‖x‖ ^ 2 + 2 * m * ⟪x, v⟫_ℝ + m ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [show f (x + m • v) - f x = m * ⟪x, v⟫_ℝ + m ^ 2 by
        dsimp [f]; rw [hnorm, hq]; norm_num; ring]
      field_simp
    have hrat := geometricStepsize_half_ratios n
    have hμ_step : (μ (n + 1) - μ n) / (p n).toReal = -1 := by
      dsimp [μ, p]; rw [sub_div, hrat.1, hrat.2]; norm_num
    rw [hdq (μ 1) (hμ_pos 1).ne', hdq (μ (n + 1)) (hμ_pos (n + 1)).ne',
      hdq (μ n) (hμ_pos n).ne',
      show (⟪x, v⟫_ℝ + μ (n + 1)) - (⟪x, v⟫_ℝ + μ n) = μ (n + 1) - μ n by ring,
      hμ_step, show μ 1 = 1 by simp [μ]]; ring
  have hint_prod_vq : Integrable (fun vu : EuclideanSpace ℝ (Fin 2) × Fin 2 ↦
      (⟪x, vu.1⟫_ℝ + 2) ^ 2) (V.prod Q₂) := by
    have heq : (fun vu : EuclideanSpace ℝ (Fin 2) × Fin 2 ↦ (⟪x, vu.1⟫_ℝ + 2) ^ 2) =
        fun vu ↦ 1 * (⟪x, vu.1⟫_ℝ * ⟪x, vu.1⟫_ℝ) + 4 * ⟪x, vu.1⟫_ℝ + 4 := by ext vu; ring
    rw [heq]
    exact ((((integrable_inner_sq_scaledSphereMeasure x).const_mul 1).add
      (((innerSL ℝ x).integrable_comp
        (hasIsotropicSecondMoment_scaledSphereMeasure.memLp_id.integrable one_le_two)).const_mul
        4)).comp_fst (ν := Q₂)).add (integrable_const 4)
  have hint_excess_eq :
      ∫ q, (estimatorP3 f μ p x q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) ^ 2 ∂μJ =
        104 := by
    rw [integral_congr_ae hae_excess, show μJ = p.toMeasure.prod (V.prod Q₂) from
        estimatorJointMeasure_def p V Q₂,
      integral_prod _ (hint_prod_vq.comp_snd (μ := p.toMeasure))]
    simp_rw [integral_prod _ hint_prod_vq]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [show (fun v : EuclideanSpace ℝ (Fin 2) ↦ (⟪x, v⟫_ℝ + 2) ^ 2) =
        fun v ↦ 1 * (⟪x, v⟫_ℝ * ⟪x, v⟫_ℝ) + 4 * ⟪x, v⟫_ℝ + 4 by ext v; ring,
      integral_quad_inner_scaledSphereMeasure 1 4 4 x,
      show ‖x‖ ^ 2 = 100 by simp [x]; norm_num]; norm_num
  change estimatorVariance f p (scaledSphereMeasure 2) (uniformFinMeasure 2) x
      (estimatorP3 f μ p x) ≤
    estimatorVariance f p (scaledSphereMeasure 2) (uniformFinMeasure 1) x
      (estimatorP4 f μ p x) +
      1 ^ 2 / 8 * (2 : ℝ) ^ 3 * (μ 1) ^ 2 + 1 ^ 2 / 8 * (2 : ℝ) ^ 3 * varrho μ p at hbad
  have hvarrho_one : varrho μ p = 1 := by simpa [μ, p, one_pow] using hvar.2
  rw [hdecomp, hint_excess_eq, show μ 1 = 1 by simp [μ], hvarrho_one] at hbad
  linarith

/-! ### 3. Variance of `P_2` (`\label{thm:variance}` (b) & `\label{lemma:variance-p2}`) -/

private lemma estimatorVarianceENNReal_p2_scale_eq_top {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ : IsStepsizeSeq μ) {p : PMF ℕ+} (hp : IsPositivePMF p)
    {x : EuclideanSpace ℝ (Fin d)} (hgrad : ∇ f x ≠ 0) (c : ℝ) (hc : c ≠ 0)
    (P : ℕ+ → EuclideanSpace ℝ (Fin d) → Fin 3 → ℝ)
    (hP_meas : ∀ n u, Measurable (fun v ↦ P n v u))
    (hP2 : ∀ n v, P n v 2 = c * (-diffQuotient f x v (μ n) / (p n).toReal)) :
    estimatorVarianceENNReal f p (scaledSphereMeasure d) (uniformFinMeasure 3) x P = ⊤ := by
  let V := scaledSphereMeasure d
  let Q := uniformFinMeasure 3
  let μJ := estimatorJointMeasure p V Q
  by_contra hne_top
  have hlint_w_lt_top := lintegral_norm_sq_lt_top_of_estimatorVarianceENNReal_ne_top hne_top
  let g := ∇ f x
  have hmeas_w : Measurable (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 3 ↦
      P q.1 q.2.1 q.2.2 • q.2.1) :=
    (measurable_joint_of_measurable (h := fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 3 ↦
      P q.1 q.2.1 q.2.2) hP_meas).smul (measurable_fst.comp measurable_snd)
  have hmem_w : MemLp (fun q ↦ P q.1 q.2.1 q.2.2 • q.2.1) 2 μJ := by
    rw [memLp_two_iff_integrable_sq_norm hmeas_w.aestronglyMeasurable]
    refine ⟨(hmeas_w.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have heq : (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 3 ↦
        ENNReal.ofReal ‖‖P q.1 q.2.1 q.2.2 • q.2.1‖ ^ 2‖) =
        fun q ↦ (‖P q.1 q.2.1 q.2.2 • q.2.1‖₊ : ℝ≥0∞) ^ 2 := by
      ext q
      rw [Real.norm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ← coe_nnNorm,
        ENNReal.ofReal_coe_nnreal]
    simpa only [heq] using hlint_w_lt_top
  have hscal_L2 := memLp_two_scalar_of_smul hmem_w
  have hint_sq : Integrable (fun q ↦ (P q.1 q.2.1 q.2.2) ^ 2) (p.toMeasure.prod (V.prod Q)) := by
    simpa [μJ, estimatorJointMeasure_def] using
      (memLp_two_iff_integrable_sq hscal_L2.aestronglyMeasurable).mp hscal_L2
  have htend_zero : Tendsto (fun k : ℕ ↦ (p (Nat.succPNat k)).toReal *
      ∫ vu, (P (Nat.succPNat k) vu.1 vu.2) ^ 2 ∂(V.prod Q)) atTop (𝓝 0) :=
    (((integrable_pmf_toMeasure_iff p _).mp hint_sq.integral_prod_left).comp_injective
      Nat.succPNat_injective).tendsto_atTop_zero
  have hint_dq_sq : ∀ n : ℕ+, Integrable (fun v ↦ (diffQuotient f x v (μ n)) ^ 2) V := fun n ↦ by
    refine (integrable_const ((‖g‖ * Real.sqrt (d : ℝ) + L * (d : ℝ) / 2 * μ n) ^ 2)).mono'
      ((continuous_diffQuotient hfL.continuous x (μ n)).pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_norm_scaledSphereMeasure (d := d)] with v hv
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hrem := abs_diffRemainder_le hfL x v (hμ.ne_zero n)
    rw [show ‖v‖ ^ 2 = (d : ℝ) by rw [hv, Real.sq_sqrt (Nat.cast_nonneg d)],
      abs_of_pos (hμ.pos n)] at hrem
    have hdq : |diffQuotient f x v (μ n)| ≤ ‖g‖ * Real.sqrt (d : ℝ) + L * (d : ℝ) / 2 * μ n := by
      rw [diffQuotient_eq_inner_add_diffRemainder f x v (hμ.ne_zero n)]
      calc |⟪g, v⟫_ℝ + diffRemainder f x v (μ n)|
          ≤ |⟪g, v⟫_ℝ| + |diffRemainder f x v (μ n)| := abs_add_le _ _
        _ ≤ ‖g‖ * ‖v‖ + L / 2 * μ n * (d : ℝ) := add_le_add (abs_real_inner_le_norm _ _) hrem
        _ = ‖g‖ * Real.sqrt (d : ℝ) + L * (d : ℝ) / 2 * μ n := by rw [hv]; ring
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hdq 2)
  have hinner_sq := integrable_inner_sq_scaledSphereMeasure g
  have hslice_int := forall_of_ae_positivePMF hp hint_sq.prod_right_ae
  have hslice_lb : ∀ n : ℕ+,
      (c ^ 2 / 3) * (‖g‖ ^ 2 / 2 - (L * (d : ℝ) / 2 * μ n) ^ 2) ≤
        (p n).toReal * ∫ vu, (P n vu.1 vu.2) ^ 2 ∂(V.prod Q) := fun n ↦ by
    have hlow_v : ∀ v : EuclideanSpace ℝ (Fin d),
        (c ^ 2 / (3 * (p n).toReal ^ 2)) * (diffQuotient f x v (μ n)) ^ 2 ≤
          ∫ u, (P n v u) ^ 2 ∂Q := fun v ↦ by
      rw [integral_uniformFinMeasure, Fin.sum_univ_three]
      simp only [Nat.cast_ofNat, smul_eq_mul]
      have hterm2 : (P n v 2) ^ 2 =
          (c ^ 2 / (p n).toReal ^ 2) * (diffQuotient f x v (μ n)) ^ 2 := by
        rw [hP2 n v]; ring
      rw [hterm2]
      have hsum_le : (c ^ 2 / (p n).toReal ^ 2) * (diffQuotient f x v (μ n)) ^ 2 ≤
          P n v 0 ^ 2 + P n v 1 ^ 2 +
            (c ^ 2 / (p n).toReal ^ 2) * (diffQuotient f x v (μ n)) ^ 2 := by
        linarith [sq_nonneg (P n v 0), sq_nonneg (P n v 1)]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹)
      linarith [show (3 : ℝ)⁻¹ * ((c ^ 2 / (p n).toReal ^ 2) * (diffQuotient f x v (μ n)) ^ 2) =
        c ^ 2 / (3 * (p n).toReal ^ 2) * (diffQuotient f x v (μ n)) ^ 2 by ring]
    have hmono1 :=
      integral_mono ((hint_dq_sq n).const_mul _) (hslice_int n).integral_prod_left hlow_v
    rw [integral_const_mul] at hmono1
    have hlow_dq : ‖g‖ ^ 2 / 2 - (L * (d : ℝ) / 2 * μ n) ^ 2 ≤
        ∫ v, (diffQuotient f x v (μ n)) ^ 2 ∂V := by
      have hae_dq : ∀ᵐ v ∂V,
          (1 / 2 : ℝ) * (⟪g, v⟫_ℝ * ⟪g, v⟫_ℝ) + 0 * ⟪g, v⟫_ℝ +
            -(L * (d : ℝ) / 2 * μ n) ^ 2 ≤ (diffQuotient f x v (μ n)) ^ 2 := by
        filter_upwards [ae_norm_sq_scaledSphereMeasure (d := d)] with v hv
        rw [diffQuotient_eq_inner_add_diffRemainder f x v (hμ.ne_zero n)]
        have hrem_sq := diffRemainder_sq_le hfL x v (hμ.pos n) hv
        have hquad : ⟪g, v⟫_ℝ ^ 2 / 2 - (diffRemainder f x v (μ n)) ^ 2 ≤
            (⟪g, v⟫_ℝ + diffRemainder f x v (μ n)) ^ 2 := by
          nlinarith [sq_nonneg (⟪g, v⟫_ℝ + 2 * diffRemainder f x v (μ n))]
        linarith [show (1 / 2 : ℝ) * (⟪g, v⟫_ℝ * ⟪g, v⟫_ℝ) + 0 * ⟪g, v⟫_ℝ +
            -(L * (d : ℝ) / 2 * μ n) ^ 2 = ⟪g, v⟫_ℝ ^ 2 / 2 - L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ n) ^ 2
          by ring]
      have hdom_lhs : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          (1 / 2 : ℝ) * (⟪g, v⟫_ℝ * ⟪g, v⟫_ℝ) + 0 * ⟪g, v⟫_ℝ +
            -(L * (d : ℝ) / 2 * μ n) ^ 2) V :=
        (((hinner_sq.const_mul _).add (((innerSL ℝ g).integrable_comp
          (hasIsotropicSecondMoment_scaledSphereMeasure.memLp_id.integrable one_le_two)).const_mul
          0)).add (integrable_const _))
      have hmono2 := integral_mono_ae hdom_lhs (hint_dq_sq n) hae_dq
      have heq_int :=
        integral_quad_inner_scaledSphereMeasure (1 / 2) 0 (-(L * (d : ℝ) / 2 * μ n) ^ 2) g
      linarith [heq_int]
    have hp_pos := hp.toReal_pos n
    have hp_le : (p n).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one n)
    have h1 : (c ^ 2 / (3 * (p n).toReal ^ 2)) * (‖g‖ ^ 2 / 2 - (L * (d : ℝ) / 2 * μ n) ^ 2) ≤
        ∫ vu, (P n vu.1 vu.2) ^ 2 ∂(V.prod Q) := by
      rw [integral_prod _ (hslice_int n)]
      exact (mul_le_mul_of_nonneg_left hlow_dq (by positivity)).trans hmono1
    have hmul_p := mul_le_mul_of_nonneg_left h1 hp_pos.le
    rw [show (p n).toReal * ((c ^ 2 / (3 * (p n).toReal ^ 2)) *
          (‖g‖ ^ 2 / 2 - (L * (d : ℝ) / 2 * μ n) ^ 2)) =
        (c ^ 2 / (3 * (p n).toReal)) * (‖g‖ ^ 2 / 2 - (L * (d : ℝ) / 2 * μ n) ^ 2) by
      field_simp [hp_pos.ne']] at hmul_p
    have hc_lower : c ^ 2 / 3 ≤ c ^ 2 / (3 * (p n).toReal) :=
      div_le_div_of_nonneg_left (sq_nonneg c) (by positivity) (by nlinarith)
    by_cases hnonneg : 0 ≤ ‖g‖ ^ 2 / 2 - (L * (d : ℝ) / 2 * μ n) ^ 2
    · exact (mul_le_mul_of_nonneg_right hc_lower hnonneg).trans hmul_p
    · push Not at hnonneg
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonneg.le).trans
        (mul_nonneg hp_pos.le (integral_nonneg fun _ ↦ sq_nonneg _))
  have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad)
  have hlim_lb : Tendsto
      (fun k : ℕ ↦ (c ^ 2 / 3) * (‖g‖ ^ 2 / 2 - (L * (d : ℝ) / 2 * μ (Nat.succPNat k)) ^ 2))
      atTop (𝓝 ((c ^ 2 / 3) * (‖g‖ ^ 2 / 2))) := by
    have hμ_nat := hμ.tendsto_zero.comp OrderIso.pnatIsoNat.symm.tendsto_atTop
    simpa using tendsto_const_nhds.mul
      (tendsto_const_nhds.sub ((hμ_nat.const_mul (L * (d : ℝ) / 2)).pow 2))
  have hle_lim := le_of_tendsto_of_tendsto hlim_lb htend_zero
    (Filter.Eventually.of_forall fun k ↦ hslice_lb (Nat.succPNat k))
  have hpos_lim : 0 < (c ^ 2 / 3) * (‖g‖ ^ 2 / 2) := by positivity
  linarith

/-- Infinite-variance theorem for `estimatorP2`: at any non-critical point `∇ f x ≠ 0`, the
extended nonnegative variance of `estimatorP2 f μ p x` equals `⊤` (regardless of whether `varrho`
or `varphi` converges). -/
theorem estimatorVarianceENNReal_estimatorP2_eq_top_of_grad_ne_zero {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    {x : EuclideanSpace ℝ (Fin d)} (hgrad : ∇ f x ≠ 0) :
    estimatorVarianceENNReal f p (scaledSphereMeasure d) (uniformFinMeasure 3) x
      (estimatorP2 f μ p x) = ⊤ :=
  estimatorVarianceENNReal_p2_scale_eq_top hfL (isStepsizeSeq_of_summable hμ_pos hμ_sum)
    hp hgrad 3 (by norm_num) (estimatorP2 f μ p x)
    (measurable_slice_estimatorP2 hfL.continuous μ p x)
    (fun n v ↦ estimatorP2_two f μ p x n v)

/-- Companion divergence theorem for the unrescaled selection formula `rawEstimatorP2`: at any
non-critical point `∇ f x ≠ 0`, its extended nonnegative variance equals `⊤`. -/
theorem estimatorVarianceENNReal_rawEstimatorP2_eq_top_of_grad_ne_zero {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    {x : EuclideanSpace ℝ (Fin d)} (hgrad : ∇ f x ≠ 0) :
    estimatorVarianceENNReal f p (scaledSphereMeasure d) (uniformFinMeasure 3) x
      (rawEstimatorP2 f μ p x) = ⊤ := by
  refine estimatorVarianceENNReal_p2_scale_eq_top hfL (isStepsizeSeq_of_summable hμ_pos hμ_sum)
    hp hgrad 1 one_ne_zero (rawEstimatorP2 f μ p x) (fun n u ↦ ?_)
    (fun n v ↦ by simp [rawEstimatorP2_two])
  rcases fin3_cases u with rfl | rfl | rfl
  · simp_rw [rawEstimatorP2_zero]; exact (continuous_diffQuotient hfL.continuous x (μ 1)).measurable
  · simp_rw [rawEstimatorP2_one]
    exact ((continuous_diffQuotient hfL.continuous x (μ (n + 1))).div_const _).measurable
  · simp_rw [rawEstimatorP2_two]
    exact ((continuous_diffQuotient hfL.continuous x (μ n)).neg.div_const _).measurable

/-- Failure of square-integrability for `estimatorP2` at every non-critical point `∇ f x ≠ 0`. -/
theorem not_memLp_two_estimatorP2_of_grad_ne_zero {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    {x : EuclideanSpace ℝ (Fin d)} (hgrad : ∇ f x ≠ 0) :
    ¬ MemLp (fun q ↦ estimatorP2 f μ p x q.1 q.2.1 q.2.2 • q.2.1) 2
      (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 3)) := by
  intro hmem
  have hfin := estimatorVarianceENNReal_eq_ofReal f p (scaledSphereMeasure d)
    (uniformFinMeasure 3) x (estimatorP2 f μ p x) hmem
  rw [estimatorVarianceENNReal_estimatorP2_eq_top_of_grad_ne_zero hfL hμ_pos hμ_sum hp hgrad]
    at hfin
  exact ENNReal.top_ne_ofReal hfin

/-- Genuine-carrier counterexample disproving the paper's finite-variance bound for `estimatorP2`:
on `EuclideanSpace ℝ (Fin 2)` with `f y = ‖y‖ ^ 2 / 2`, `x = EuclideanSpace.single 0 1`
(`∇ f x ≠ 0`), `p = geometricPMF (1 / 2)`, and `μ = geometricStepsize 1 (1 / 2)`, all smoothness,
positivity, summability, `varrho`, and `varphi` hypotheses hold, yet the variance of `estimatorP2`
is `⊤` and `estimatorP2` is not square-integrable. -/
theorem counterexample_lemma_variance_p2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let p : PMF ℕ+ := geometricPMF (1 / 2) (by norm_num) (by norm_num)
    let μ : ℕ+ → ℝ := geometricStepsize 1 (1 / 2)
    ContDiff ℝ 2 f ∧ TauCeti.HasLipschitzGrad 1 f (∇ f) ∧ (∀ n : ℕ+, 0 < μ n) ∧
      Summable μ ∧ IsPositivePMF p ∧
      Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal) ∧
      Summable (fun n : ℕ+ ↦ (μ n) ^ 2 / (p n).toReal) ∧ ∇ f x ≠ 0 ∧
      estimatorVarianceENNReal f p (scaledSphereMeasure 2) (uniformFinMeasure 3) x
        (estimatorP2 f μ p x) = ⊤ ∧
      ¬ MemLp (fun q ↦ estimatorP2 f μ p x q.1 q.2.1 q.2.2 • q.2.1) 2
        (estimatorJointMeasure p (scaledSphereMeasure 2) (uniformFinMeasure 3)) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let p : PMF ℕ+ := geometricPMF (1 / 2) (by norm_num) (by norm_num)
  let μ : ℕ+ → ℝ := geometricStepsize 1 (1 / 2)
  rcases half_norm_sq_geom_facts with ⟨hfC2, hfL, hμ_pos, hμ_sum, hp⟩
  have hvarrho := (varrho_geometric_eq (μ₁ := 1) (c := 1 / 2) (by norm_num) (by norm_num)).1
  have hvarphi := (varphi_geometric_eq (μ₁ := 1) (c := 1 / 2) (by norm_num) (by norm_num)).1
  have hgrad : ∇ f x ≠ 0 := by
    rw [gradient_half_norm_sq, id_eq]; intro h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0; simp [x] at hval
  exact ⟨hfC2, hfL, hμ_pos, hμ_sum, hp, hvarrho, hvarphi, hgrad,
    estimatorVarianceENNReal_estimatorP2_eq_top_of_grad_ne_zero hfL hμ_pos hμ_sum hp hgrad,
    not_memLp_two_estimatorP2_of_grad_ne_zero hfL hμ_pos hμ_sum hp hgrad⟩

/-- Repaired finite-variance bound for `estimatorP2` at critical points `∇ f x = 0`: when `varrho`
and `varphi` are both summable, `estimatorP2` is square-integrable, jointly unbiased, and satisfies
`Var[P_2 v] ≤ Var[P_4 v] + (3 / 4) L^2 d^3 μ_1^2 + (3 / 2) L^2 d^3 ϱ + (9 / 4) L^2 d^3 φ`. -/
theorem lemma_variance_p2_at_critical_point {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    (hvarphi : Summable (fun n : ℕ+ ↦ (μ n) ^ 2 / (p n).toReal))
    {x : EuclideanSpace ℝ (Fin d)} (hgrad : ∇ f x = 0) :
    MemLp (fun q ↦ estimatorP2 f μ p x q.1 q.2.1 q.2.2 • q.2.1) 2
        (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 3)) ∧
      ∫ q, estimatorP2 f μ p x q.1 q.2.1 q.2.2 • q.2.1
        ∂estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 3) = ∇ f x ∧
      estimatorVariance f p (scaledSphereMeasure d) (uniformFinMeasure 3) x
          (estimatorP2 f μ p x) ≤
        estimatorVariance f p (scaledSphereMeasure d) (uniformFinMeasure 1) x
            (estimatorP4 f μ p x) +
          3 * L ^ 2 / 4 * (d : ℝ) ^ 3 * (μ 1) ^ 2 +
          3 * L ^ 2 / 2 * (d : ℝ) ^ 3 * varrho μ p +
          9 * L ^ 2 / 4 * (d : ℝ) ^ 3 * varphi μ p := by
  let V := scaledSphereMeasure d
  let Q₃ := uniformFinMeasure 3
  let μJ := estimatorJointMeasure p V Q₃
  have hdq_eq : ∀ (m : ℝ), m ≠ 0 → ∀ (v : EuclideanSpace ℝ (Fin d)),
      diffQuotient f x v m = diffRemainder f x v m := fun m hm v ↦ by
    rw [diffQuotient_eq_inner_add_diffRemainder f x v hm, hgrad, inner_zero_left, zero_add]
  have hshift_varphi : Summable (fun n : ℕ+ ↦ (μ (n + 1)) ^ 2 / (p n).toReal) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((hvarrho.mul_left 2).add (hvarphi.mul_left 2))
    have hsq : (μ (n + 1)) ^ 2 ≤ 2 * (μ (n + 1) - μ n) ^ 2 + 2 * (μ n) ^ 2 := by
      nlinarith [sq_nonneg ((μ (n + 1) - μ n) - μ n)]
    calc (μ (n + 1)) ^ 2 / (p n).toReal
        ≤ (2 * (μ (n + 1) - μ n) ^ 2 + 2 * (μ n) ^ 2) / (p n).toReal :=
          div_le_div_of_nonneg_right hsq (hp.toReal_pos n).le
      _ = 2 * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal) + 2 * ((μ n) ^ 2 / (p n).toReal) := by ring
  have hmeas : Measurable (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 3 ↦
      estimatorP2 f μ p x q.1 q.2.1 q.2.2 • q.2.1) :=
    (measurable_joint_of_measurable (h := fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 3 ↦
      estimatorP2 f μ p x q.1 q.2.1 q.2.2)
      (measurable_slice_estimatorP2 hfC2.continuous μ p x)).smul
      (measurable_fst.comp measurable_snd)
  let B : ℕ+ → ℝ := fun n ↦
    (d : ℝ) * (9 * L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2 +
      9 * L ^ 2 * (d : ℝ) ^ 2 / 4 * ((μ (n + 1)) ^ 2 / (p n).toReal ^ 2) +
      9 * L ^ 2 * (d : ℝ) ^ 2 / 4 * ((μ n) ^ 2 / (p n).toReal ^ 2))
  have hsumB : Summable (fun n : ℕ+ ↦ (p n).toReal * B n) := by
    have heq : (fun n : ℕ+ ↦ (p n).toReal * B n) = fun n ↦
        (p n).toReal * ((d : ℝ) * (9 * L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2)) +
        ((d : ℝ) * (9 * L ^ 2 * (d : ℝ) ^ 2 / 4)) * ((μ (n + 1)) ^ 2 / (p n).toReal) +
        ((d : ℝ) * (9 * L ^ 2 * (d : ℝ) ^ 2 / 4)) * ((μ n) ^ 2 / (p n).toReal) := by
      ext n; have hp_ne := hp.toReal_ne_zero n; dsimp [B]; field_simp [hp_ne]
    rw [heq]
    exact (((summable_pmf_toReal p).mul_right _).add (hshift_varphi.mul_left _)).add
      (hvarphi.mul_left _)
  have hP2_memLp : MemLp (fun q ↦ estimatorP2 f μ p x q.1 q.2.1 q.2.2 • q.2.1) 2 μJ := by
    refine memLp_two_smul_of_bound hmeas (fun n ↦ by dsimp [B]; positivity) hsumB ?_
    filter_upwards [ae_norm_sq_estimatorJointMeasure p Q₃] with ⟨n, v, u⟩ hq
    dsimp only at hq; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hq, mul_comm _ (d : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
    have hrem_sq : ∀ m : ℕ+, (diffQuotient f x v (μ m)) ^ 2 ≤
        L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ m) ^ 2 := fun m ↦ by
      rw [hdq_eq (μ m) (hμ_pos m).ne' v]; exact diffRemainder_sq_le hfL x v (hμ_pos m) hq
    have hp_sq_nn : 0 ≤ (p n).toReal ^ 2 := sq_nonneg _
    have hnn1 : 0 ≤ 9 * L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2 := by positivity
    have hnn2 : 0 ≤ 9 * L ^ 2 * (d : ℝ) ^ 2 / 4 * ((μ (n + 1)) ^ 2 / (p n).toReal ^ 2) := by
      positivity
    have hnn3 : 0 ≤ 9 * L ^ 2 * (d : ℝ) ^ 2 / 4 * ((μ n) ^ 2 / (p n).toReal ^ 2) := by positivity
    rcases fin3_cases u with rfl | rfl | rfl
    · rw [estimatorP2_zero]
      linarith [hrem_sq 1, show (3 * diffQuotient f x v (μ 1)) ^ 2 =
        9 * (diffQuotient f x v (μ 1)) ^ 2 by ring]
    · rw [estimatorP2_one]
      have hdiv := div_le_div_of_nonneg_right (hrem_sq (n + 1)) hp_sq_nn
      linarith [show (3 * (diffQuotient f x v (μ (n + 1)) / (p n).toReal)) ^ 2 =
        9 * ((diffQuotient f x v (μ (n + 1))) ^ 2 / (p n).toReal ^ 2) by ring,
        show 9 * (L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ (n + 1)) ^ 2 / (p n).toReal ^ 2) =
          9 * L ^ 2 * (d : ℝ) ^ 2 / 4 * ((μ (n + 1)) ^ 2 / (p n).toReal ^ 2) by ring]
    · rw [estimatorP2_two]
      have hdiv := div_le_div_of_nonneg_right (hrem_sq n) hp_sq_nn
      linarith [show (3 * (-diffQuotient f x v (μ n) / (p n).toReal)) ^ 2 =
        9 * ((diffQuotient f x v (μ n)) ^ 2 / (p n).toReal ^ 2) by ring,
        show 9 * (L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ n) ^ 2 / (p n).toReal ^ 2) =
          9 * L ^ 2 * (d : ℝ) ^ 2 / 4 * ((μ n) ^ 2 / (p n).toReal ^ 2) by ring]
  have hP2_unb := inUnbiasedFamily_estimatorP2 hfC2 hfL hμ_pos hμ_sum hp V x
  have hP2_mean : ∫ q, estimatorP2 f μ p x q.1 q.2.1 q.2.2 • q.2.1 ∂μJ = ∇ f x :=
    thm_unbiased_gradient_joint hP2_unb hasIsotropicSecondMoment_scaledSphereMeasure
      (hP2_memLp.integrable one_le_two)
  refine ⟨hP2_memLp, hP2_mean, ?_⟩
  have hP4_L2 := memLp_two_estimatorP4 hfC2 hfL hμ_pos hp hvarrho x
  have hP4_mean := integral_joint_estimatorP4 hfC2 hfL hμ_pos hμ_sum hp hvarrho x
  rw [estimatorVariance_eq_add_estimatorP4 hP2_unb hP2_memLp hP4_L2 hP2_mean hP4_mean]
  have hdiff_L2 := (memLp_two_scalar_of_smul hP2_memLp).sub
    (memLp_two_telescopingTerm_joint hfC2.continuous hP4_L2)
  have hint_diff_sq : Integrable (fun q ↦
      (estimatorP2 f μ p x q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) ^ 2)
      (p.toMeasure.prod (V.prod Q₃)) := by
    simpa [μJ, estimatorJointMeasure_def] using
      (memLp_two_iff_integrable_sq hdiff_L2.aestronglyMeasurable).mp hdiff_L2
  let D : ℕ+ → ℝ := fun n ↦
    3 * L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2 +
      3 * L ^ 2 * (d : ℝ) ^ 2 / 2 * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal ^ 2) +
      9 * L ^ 2 * (d : ℝ) ^ 2 / 4 * ((μ n) ^ 2 / (p n).toReal ^ 2)
  have hcond_u : ∀ (n : ℕ+) (v : EuclideanSpace ℝ (Fin d)), ‖v‖ ^ 2 = (d : ℝ) →
      ∫ u, (estimatorP2 f μ p x n v u - telescopingTerm f μ p x n v) ^ 2 ∂Q₃ ≤ D n := by
    intro n v hv; rw [integral_uniformFinMeasure, Fin.sum_univ_three]
    simp only [Nat.cast_ofNat, smul_eq_mul]
    let d1 := diffRemainder f x v (μ 1); let dn := diffRemainder f x v (μ n)
    let delta := diffRemainder f x v (μ (n + 1)) - dn
    have h0 : (estimatorP2 f μ p x n v 0 - telescopingTerm f μ p x n v) ^ 2 =
        (2 * d1 - delta / (p n).toReal) ^ 2 := by
      rw [estimatorP2_zero, telescopingTerm_apply, hdq_eq (μ 1) (hμ_pos 1).ne',
        hdq_eq (μ n) (hμ_pos n).ne', hdq_eq (μ (n + 1)) (hμ_pos (n + 1)).ne']
      dsimp [d1, dn, delta]; ring
    have h1 : (estimatorP2 f μ p x n v 1 - telescopingTerm f μ p x n v) ^ 2 =
        (-d1 + (3 * dn + 2 * delta) / (p n).toReal) ^ 2 := by
      rw [estimatorP2_one, telescopingTerm_apply, hdq_eq (μ 1) (hμ_pos 1).ne',
        hdq_eq (μ n) (hμ_pos n).ne', hdq_eq (μ (n + 1)) (hμ_pos (n + 1)).ne']
      dsimp [d1, dn, delta]; ring
    have h2 : (estimatorP2 f μ p x n v 2 - telescopingTerm f μ p x n v) ^ 2 =
        (-d1 - (3 * dn + delta) / (p n).toReal) ^ 2 := by
      rw [estimatorP2_two, telescopingTerm_apply, hdq_eq (μ 1) (hμ_pos 1).ne',
        hdq_eq (μ n) (hμ_pos n).ne', hdq_eq (μ (n + 1)) (hμ_pos (n + 1)).ne']
      dsimp [d1, dn, delta]; ring
    rw [h0, h1, h2]
    have hsos : (3 : ℝ)⁻¹ * ((2 * d1 - delta / (p n).toReal) ^ 2 +
          (-d1 + (3 * dn + 2 * delta) / (p n).toReal) ^ 2 +
          (-d1 - (3 * dn + delta) / (p n).toReal) ^ 2) =
        3 * d1 ^ 2 + 6 * (delta ^ 2 / (p n).toReal ^ 2) + 9 * (dn ^ 2 / (p n).toReal ^ 2) -
          ((d1 + delta / (p n).toReal) ^ 2 + 3 * ((delta - dn) / (p n).toReal) ^ 2) := by ring
    have hquad_le : (3 : ℝ)⁻¹ * ((2 * d1 - delta / (p n).toReal) ^ 2 +
          (-d1 + (3 * dn + 2 * delta) / (p n).toReal) ^ 2 +
          (-d1 - (3 * dn + delta) / (p n).toReal) ^ 2) ≤
        3 * d1 ^ 2 + 6 * (delta ^ 2 / (p n).toReal ^ 2) + 9 * (dn ^ 2 / (p n).toReal ^ 2) := by
      rw [hsos]; linarith [show 0 ≤ (d1 + delta / (p n).toReal) ^ 2 +
        3 * ((delta - dn) / (p n).toReal) ^ 2 by positivity]
    have hd1_sq := diffRemainder_sq_le hfL x v (hμ_pos 1) hv
    have hdn_div : dn ^ 2 / (p n).toReal ^ 2 ≤
        L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ n) ^ 2 / (p n).toReal ^ 2 :=
      div_le_div_of_nonneg_right (diffRemainder_sq_le hfL x v (hμ_pos n) hv) (sq_nonneg _)
    have hdelta_div : delta ^ 2 / (p n).toReal ^ 2 ≤
        L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ (n + 1) - μ n) ^ 2 / (p n).toReal ^ 2 := by
      simpa [delta, dn, div_pow, mul_div_assoc] using
        diffRemainder_sub_div_sq_le hfL x v (hμ_pos (n + 1)) (hμ_pos n) hv (q := (p n).toReal)
    linarith [show 3 * (L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2) +
        6 * (L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ (n + 1) - μ n) ^ 2 / (p n).toReal ^ 2) +
        9 * (L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ n) ^ 2 / (p n).toReal ^ 2) = D n by dsimp [D]; ring]
  have hsum_D : Summable (fun n : ℕ+ ↦ (p n).toReal * D n) := by
    have heq : (fun n : ℕ+ ↦ (p n).toReal * D n) = fun n ↦
        (p n).toReal * (3 * L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2) +
        (3 * L ^ 2 * (d : ℝ) ^ 2 / 2) * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal) +
        (9 * L ^ 2 * (d : ℝ) ^ 2 / 4) * ((μ n) ^ 2 / (p n).toReal) := by
      ext n; have hp_ne := hp.toReal_ne_zero n; dsimp [D]; field_simp [hp_ne]
    rw [heq]
    exact (((summable_pmf_toReal p).mul_right _).add (hvarrho.mul_left _)).add (hvarphi.mul_left _)
  have hint_D : Integrable D p.toMeasure :=
    integrable_pmf_of_summable (hsum_D.congr fun n ↦ by
      rw [Real.norm_of_nonneg (by dsimp [D]; positivity)])
  have hslice_int := forall_of_ae_positivePMF hp hint_diff_sq.prod_right_ae
  have hae_n : ∀ n : ℕ+,
      (∫ vu, (estimatorP2 f μ p x n vu.1 vu.2 - telescopingTerm f μ p x n vu.1) ^ 2
        ∂(V.prod Q₃)) ≤ D n := fun n ↦ by
    rw [integral_prod _ (hslice_int n)]
    have hae_v : ∀ᵐ v ∂V,
        (∫ u, (estimatorP2 f μ p x n v u - telescopingTerm f μ p x n v) ^ 2 ∂Q₃) ≤ D n := by
      filter_upwards [ae_norm_sq_scaledSphereMeasure] with v hv; exact hcond_u n v hv
    calc ∫ v, (∫ u, (estimatorP2 f μ p x n v u - telescopingTerm f μ p x n v) ^ 2 ∂Q₃) ∂V
        ≤ ∫ _ : EuclideanSpace ℝ (Fin d), D n ∂V :=
          integral_mono_ae (hslice_int n).integral_prod_left (integrable_const _) hae_v
      _ = D n := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hexcess_int_le :
      ∫ q, (estimatorP2 f μ p x q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) ^ 2 ∂μJ ≤
        3 * L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2 +
          3 * L ^ 2 * (d : ℝ) ^ 2 / 2 * varrho μ p +
          9 * L ^ 2 * (d : ℝ) ^ 2 / 4 * varphi μ p := by
    rw [show μJ = p.toMeasure.prod (V.prod Q₃) from estimatorJointMeasure_def p V Q₃,
      integral_prod _ hint_diff_sq]
    have hle1 := integral_mono hint_diff_sq.integral_prod_left hint_D hae_n
    have hD_eq : ∫ n, D n ∂p.toMeasure =
        3 * L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2 +
          3 * L ^ 2 * (d : ℝ) ^ 2 / 2 * varrho μ p +
          9 * L ^ 2 * (d : ℝ) ^ 2 / 4 * varphi μ p := by
      rw [PMF.integral_eq_tsum p _ hint_D]
      have htsum_eq : ∑' n : ℕ+, (p n).toReal • D n =
          ∑' n : ℕ+, ((p n).toReal * (3 * L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2) +
            (3 * L ^ 2 * (d : ℝ) ^ 2 / 2) * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal) +
            (9 * L ^ 2 * (d : ℝ) ^ 2 / 4) * ((μ n) ^ 2 / (p n).toReal)) := by
        refine tsum_congr fun n ↦ ?_
        have hp_ne := hp.toReal_ne_zero n; rw [smul_eq_mul]; dsimp [D]; field_simp [hp_ne]
      rw [htsum_eq, Summable.tsum_add (((summable_pmf_toReal p).mul_right _).add
          (hvarrho.mul_left _)) (hvarphi.mul_left _),
        Summable.tsum_add ((summable_pmf_toReal p).mul_right _) (hvarrho.mul_left _),
        tsum_mul_right, tsum_pmf_toReal, one_mul, tsum_mul_left, tsum_mul_left,
        ← varrho_def, ← varphi_def]
    exact hle1.trans_eq hD_eq
  have hmul_le := mul_le_mul_of_nonneg_left hexcess_int_le (Nat.cast_nonneg d)
  linarith [show (d : ℝ) * (3 * L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2 +
        3 * L ^ 2 * (d : ℝ) ^ 2 / 2 * varrho μ p +
        9 * L ^ 2 * (d : ℝ) ^ 2 / 4 * varphi μ p) =
      3 * L ^ 2 / 4 * (d : ℝ) ^ 3 * (μ 1) ^ 2 +
        3 * L ^ 2 / 2 * (d : ℝ) ^ 3 * varrho μ p +
        9 * L ^ 2 / 4 * (d : ℝ) ^ 3 * varphi μ p by ring]

end Papers.arxiv_2510_19953
