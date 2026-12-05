module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Meza, Rahul Singh, "Canonical
   correlation regression with noisy data", arXiv:2512.22697 (v1),
   https://arxiv.org/abs/2512.22697v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22697.Defs
public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.InformationTheory.Hamming

import PaperLib.InformationTheory.Coding.SpherePacking
import PaperLib.InformationTheory.Coding.CoveringRate
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.CompMap
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Hilbert-Space Fano Inequality, Gilbert-Varshamov Hypercube, and Rank-One KL Minimization

This module establishes the information-theoretic, combinatorial, and variational building blocks
for the minimax lower bound in noisy instrumental variable regression under standard Lean axioms:
squared Hilbert-norm Fano lower bounds with the sharp $d^2 / 2$ constant, the Gilbert-Varshamov
hypercube packing for all $r \ge 1$, rank-one Gaussian KL variational minimization, and existence
of exact positive rank-$r$ compact SVDs.

## Main declarations

* `Papers.arxiv_2512_22697.sqEuclideanLoss`,
  `Papers.arxiv_2512_22697.fano_hilbert_sq_minimax_lower_bound_anchor`,
  `Papers.arxiv_2512_22697.fano_hilbert_sq_minimax_lower_bound`,
  `Papers.arxiv_2512_22697.fano_hilbert_sq_deterministic_lower_bound`.
* `Papers.arxiv_2512_22697.exists_gilbertVarshamov_hypercube`.
* `Papers.arxiv_2512_22697.klOptSignal`, `Papers.arxiv_2512_22697.klOptCovariate`,
  `Papers.arxiv_2512_22697.klOptCovariate_foc`,
  `Papers.arxiv_2512_22697.klOptCovariate_le_of_any`,
  `Papers.arxiv_2512_22697.klOptCovariate_objective_eq`,
  `Papers.arxiv_2512_22697.exists_isRankCompactSVD`,
  `Papers.arxiv_2512_22697.klOptCovariate_rank_le_of_mem_col_V`.

## Source correspondence

Corresponds to `arXiv:2512.22697v1`, Appendix `\label{sec:lower-bound-proof}` (`A_proofs.tex`):
Lemma `\label{lem:fano}` (`A_proofs.tex:446-455`), Gilbert-Varshamov hypercube and Remark
(`A_proofs.tex:493-498, 586-593`), and Equation `\label{eq:KL-foc}` (`A_proofs.tex:504-529`).
-/

public section

namespace Papers.arxiv_2512_22697

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Fano's Inequality for Squared Hilbert Norm with Sharp $d^2 / 2$ Constant -/

/-- Squared Hilbert-norm estimation loss $\ell(\theta, y) = \|y - \beta(\theta)\|_2^2$ valued in
`ℝ≥0∞` for `ProbabilityTheory.minimaxRisk`. -/
noncomputable def sqEuclideanLoss {Θ E : Type*} [SeminormedAddCommGroup E] (β : Θ → E) (θ : Θ)
    (y : E) : ℝ≥0∞ :=
  ENNReal.ofReal (‖y - β θ‖ ^ 2)

theorem sqEuclideanLoss_def {Θ E : Type*} [SeminormedAddCommGroup E] (β : Θ → E) :
    sqEuclideanLoss β = fun θ y ↦ ENNReal.ofReal (‖y - β θ‖ ^ 2) := by rfl

@[simp] theorem sqEuclideanLoss_apply {Θ E : Type*} [SeminormedAddCommGroup E] (β : Θ → E) (θ : Θ)
    (y : E) : sqEuclideanLoss β θ y = ENNReal.ofReal (‖y - β θ‖ ^ 2) := by rfl

theorem measurable_sqEuclideanLoss {Θ E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (β : Θ → E) (θ : Θ) : Measurable (sqEuclideanLoss β θ) :=
  ENNReal.measurable_ofReal.comp (((continuous_id.sub continuous_const).norm).pow 2).measurable

private theorem weighted_sum_norm_sub_sq_ge {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : Finset ι} {w : ι → ℝ} {β : ι → E} {d : ℝ}
    (hw_nn : ∀ i ∈ M, 0 ≤ w i) (hw_sum : ∑ i ∈ M, w i = 1)
    (hsep : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → d ^ 2 ≤ ‖β i - β j‖ ^ 2)
    {k : ι} (hw_max : ∀ i ∈ M, w i ≤ w k) (y : E) :
    (d ^ 2 / 2) * (1 - w k) ≤ ∑ i ∈ M, w i * ‖y - β i‖ ^ 2 := by
  classical
  let v : ι → E := fun i ↦ y - β i
  let u : E := ∑ i ∈ M, w i • v i
  have hbv : ∑ i ∈ M, ∑ j ∈ M, w i * w j * ‖β i - β j‖ ^ 2 =
      2 * (∑ i ∈ M, w i * ‖y - β i‖ ^ 2) - 2 * ‖u‖ ^ 2 := by
    have hexp : ∀ i ∈ M, ∀ j ∈ M, w i * w j * ‖β i - β j‖ ^ 2 = (w i * ‖v i‖ ^ 2) * w j -
        2 * ⟪w i • v i, w j • v j⟫_ℝ + w i * (w j * ‖v j‖ ^ 2) := fun i _ j _ ↦ by
      have hdiff : β i - β j = v j - v i := by dsimp [v]; abel
      rw [hdiff, norm_sub_rev, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]; ring
    have hu : ‖u‖ ^ 2 = ∑ i ∈ M, ∑ j ∈ M, ⟪w i • v i, w j • v j⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, sum_inner (𝕜 := ℝ)]
      exact Finset.sum_congr rfl fun _ _ ↦ inner_sum (𝕜 := ℝ) _ _ _
    have hs1 : ∑ i ∈ M, ∑ j ∈ M, (w i * ‖v i‖ ^ 2) * w j = ∑ i ∈ M, w i * ‖y - β i‖ ^ 2 := by
      simp_rw [← Finset.mul_sum, hw_sum, mul_one, v]
    have hs2 : ∑ i ∈ M, ∑ j ∈ M, w i * (w j * ‖v j‖ ^ 2) = ∑ j ∈ M, w j * ‖y - β j‖ ^ 2 := by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hw_sum, one_mul, v]
    calc ∑ i ∈ M, ∑ j ∈ M, w i * w j * ‖β i - β j‖ ^ 2
        = (∑ i ∈ M, ∑ j ∈ M, (w i * ‖v i‖ ^ 2) * w j) -
            2 * (∑ i ∈ M, ∑ j ∈ M, ⟪w i • v i, w j • v j⟫_ℝ) +
            (∑ i ∈ M, ∑ j ∈ M, w i * (w j * ‖v j‖ ^ 2)) := by
          rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hexp i hi j hj]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 2 * (∑ i ∈ M, w i * ‖y - β i‖ ^ 2) - 2 * ‖u‖ ^ 2 := by rw [hs1, hs2, hu]; ring
  have hpair : d ^ 2 * (1 - ∑ i ∈ M, w i ^ 2) ≤
      ∑ i ∈ M, ∑ j ∈ M, w i * w j * ‖β i - β j‖ ^ 2 := by
    have hle : ∑ i ∈ M, ∑ j ∈ M, (if i = j then 0 else w i * w j * d ^ 2) ≤
        ∑ i ∈ M, ∑ j ∈ M, w i * w j * ‖β i - β j‖ ^ 2 := by
      refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
      split_ifs with hij
      · subst hij; simp
      · exact mul_le_mul_of_nonneg_left (hsep i hi j hj hij) (mul_nonneg (hw_nn i hi) (hw_nn j hj))
    have heq : ∑ i ∈ M, ∑ j ∈ M, (if i = j then 0 else w i * w j * d ^ 2) =
        d ^ 2 * (1 - ∑ i ∈ M, w i ^ 2) := by
      have hrew : ∀ i ∈ M, (∑ j ∈ M, if i = j then (0 : ℝ) else w i * w j * d ^ 2) =
          d ^ 2 * (w i * (∑ j ∈ M, w j) - w i ^ 2) := fun i hi ↦ by
        have hsub : ∀ j ∈ M, (if i = j then (0 : ℝ) else w i * w j * d ^ 2) =
            d ^ 2 * (w i * w j - if i = j then w i ^ 2 else 0) := fun j _ ↦ by
          split_ifs with hij
          · subst hij; ring
          · ring
        rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_ite_eq M i (fun _ ↦ w i ^ 2), ite_eq_left_iff.mpr fun hnot ↦ (hnot hi).elim]
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]; congr 1
      simp_rw [hw_sum, mul_one, Finset.sum_sub_distrib, hw_sum]
    linarith
  have hsq_le : ∑ i ∈ M, w i ^ 2 ≤ w k := by
    calc ∑ i ∈ M, w i ^ 2 = ∑ i ∈ M, w i * w i := by simp only [sq]
      _ ≤ ∑ i ∈ M, w k * w i :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hw_max i hi) (hw_nn i hi)
      _ = w k := by rw [← Finset.mul_sum, hw_sum, mul_one]
  nlinarith [sq_nonneg ‖u‖, sq_nonneg d]

private def tieBrokenArgmaxSet {Y : Type*} {m : ℕ} (f : Fin m → Y → ℝ) (k : Fin m) : Set Y :=
  {y : Y | (∀ j : Fin m, f j y ≤ f k y) ∧ (∀ j : Fin m, j < k → f j y < f k y)}

private theorem measurableSet_tieBrokenArgmaxSet {Y : Type*} [MeasurableSpace Y] {m : ℕ}
    {f : Fin m → Y → ℝ} (hf : ∀ j, Measurable (f j)) (k : Fin m) :
    MeasurableSet (tieBrokenArgmaxSet f k) := by
  have h1 : MeasurableSet {y : Y | ∀ j : Fin m, f j y ≤ f k y} := by
    simpa only [Set.ofPred_forall] using MeasurableSet.iInter fun j ↦ measurableSet_le (hf j) (hf k)
  have h2 : MeasurableSet {y : Y | ∀ j : Fin m, j < k → f j y < f k y} := by
    have heq : {y : Y | ∀ j : Fin m, j < k → f j y < f k y} =
        ⋂ j : Fin m, ⋂ (_ : j < k), {y : Y | f j y < f k y} := by ext y; simp
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt (hf j) (hf k)
  exact h1.inter h2

private theorem pairwiseDisjoint_tieBrokenArgmaxSet {Y : Type*} {m : ℕ} (f : Fin m → Y → ℝ) :
    (Set.univ : Set (Fin m)).PairwiseDisjoint (tieBrokenArgmaxSet f) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro y hy₁ hy₂
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact not_lt_of_ge (hy₁.1 k₂) (hy₂.2 k₁ hlt)
  · exact hne rfl
  · exact not_lt_of_ge (hy₂.1 k₁) (hy₁.2 k₂ hgt)

private theorem iUnion_tieBrokenArgmaxSet_eq_univ {Y : Type*} {m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → Y → ℝ) : (⋃ k : Fin m, tieBrokenArgmaxSet f k) = Set.univ := by
  ext y; simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ (fun j ↦ f j y)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
  let S : Finset (Fin m) := Finset.univ.filter fun k ↦ ∀ j : Fin m, f j y ≤ f k y
  have hS_ne : S.Nonempty :=
    ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hk₀ j (Finset.mem_univ j)⟩⟩
  let k := S.min' hS_ne
  refine ⟨k, (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2, fun j hjk ↦ ?_⟩
  by_contra hnot
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j,
    fun l ↦ ((Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2 l).trans (le_of_not_gt hnot)⟩
  exact not_le_of_gt hjk (Finset.min'_le S j hjS)

private theorem isFiniteMeasure_finset_sum {Y ι : Type*} [MeasurableSpace Y] (S : Finset ι)
    {Q : ι → Measure Y} (hQ : ∀ i ∈ S, IsProbabilityMeasure (Q i)) :
    IsFiniteMeasure (∑ i ∈ S, Q i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; infer_instance
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have : IsProbabilityMeasure (Q a) := hQ a (Finset.mem_insert_self a s)
    have : IsFiniteMeasure (∑ i ∈ s, Q i) := ih fun i hi ↦ hQ i (Finset.mem_insert_of_mem hi)
    infer_instance

private theorem rnDeriv_finset_sum_ae {Y ι : Type*} [MeasurableSpace Y] (S : Finset ι)
    {Q : ι → Measure Y} (hQ : ∀ i ∈ S, IsProbabilityMeasure (Q i))
    (μ : Measure Y) [IsFiniteMeasure μ] :
    (∑ i ∈ S, Q i).rnDeriv μ =ᵐ[μ] fun y ↦ ∑ i ∈ S, (Q i).rnDeriv μ y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (Measure.rnDeriv_zero μ).trans (Filter.Eventually.of_forall fun _ ↦ by simp)
  | insert a s ha ih =>
    have haP : IsProbabilityMeasure (Q a) := hQ a (Finset.mem_insert_self a s)
    have hsP : ∀ i ∈ s, IsProbabilityMeasure (Q i) := fun i hi ↦ hQ i (Finset.mem_insert_of_mem hi)
    have hsF : IsFiniteMeasure (∑ i ∈ s, Q i) := isFiniteMeasure_finset_sum s hsP
    rw [Finset.sum_insert ha]
    filter_upwards [Measure.rnDeriv_add (Q a) (∑ i ∈ s, Q i) μ, ih hsP] with y hadd hsum
    rw [Pi.add_apply] at hadd; rw [hadd, hsum, Finset.sum_insert ha]

private theorem finset_sum_measure_apply {Y ι : Type*} [MeasurableSpace Y] (S : Finset ι)
    (Q : ι → Measure Y) (s : Set Y) : (∑ i ∈ S, Q i) s = ∑ i ∈ S, Q i s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

private theorem lintegral_finset_sum_meas {Y ι : Type*} [MeasurableSpace Y] (S : Finset ι)
    {f : ι → Y → ℝ≥0∞} (hf : ∀ i ∈ S, Measurable (f i)) (μ : Measure Y) :
    ∫⁻ y, (∑ i ∈ S, f i y) ∂μ = ∑ i ∈ S, ∫⁻ y, f i y ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [show (fun y ↦ ∑ i ∈ insert a t, f i y) = fun y ↦ f a y + ∑ i ∈ t, f i y from
        funext fun _ ↦ Finset.sum_insert ha,
      lintegral_add_left (hf a (Finset.mem_insert_self a t)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- **Anchor-measure Fano minimax lower bound for squared Hilbert norm** (sharp $d^2 / 2$
prefactor) over all Markov kernels against any reference probability measure $P_0$. -/
theorem fano_hilbert_sq_minimax_lower_bound_anchor {Θ Obs E : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Obs] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {P : Kernel Θ Obs} [IsMarkovKernel P] {β : Θ → E} {M : Finset Θ}
    (hM : 2 ≤ M.card) {d : ℝ} (hsep : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → d ^ 2 ≤ ‖β i - β j‖ ^ 2)
    (P₀ : Measure Obs) [IsProbabilityMeasure P₀] (hkl : ∀ i ∈ M, klDiv (P i) P₀ ≠ ⊤) :
    ENNReal.ofReal ((d ^ 2 / 2) * max (1 - (((∑ i ∈ M, (klDiv (P i) P₀).toReal) / M.card +
        Real.log 2) / Real.log M.card)) 0) ≤ minimaxRisk (sqEuclideanLoss β) P := by
  classical
  refine le_minimaxRisk_iff.mpr fun κ hκ ↦ ?_
  let Q : Θ → Measure E := fun i ↦ (κ ∘ₖ P) i
  let ν : Measure E := κ ∘ₘ P₀
  have hQP : ∀ i ∈ M, IsProbabilityMeasure (Q i) := fun _ _ ↦ inferInstance
  let μ : Measure E := ∑ i ∈ M, Q i
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_finset_sum M hQP
  have hQ_ac : ∀ i ∈ M, Q i ≪ μ := fun i hi ↦
    Measure.absolutelyContinuous_of_le (Measure.le_iff.mpr fun s _ ↦ by
      rw [finset_sum_measure_apply]
      exact Finset.single_le_sum (f := fun j ↦ Q j s) (fun _ _ ↦ by positivity) hi)
  let w : Θ → E → ℝ := fun i y ↦ ((Q i).rnDeriv μ y).toReal
  have hw_meas : ∀ i, Measurable (w i) :=
    fun i ↦ (Measure.measurable_rnDeriv (Q i) μ).ennreal_toReal
  let e : Fin M.card ≃ M := (Finset.equivFin M).symm
  let A : Fin M.card → Set E := tieBrokenArgmaxSet (fun k y ↦ w (e k).1 y)
  have hA_meas : ∀ k, MeasurableSet (A k) :=
    measurableSet_tieBrokenArgmaxSet (fun k ↦ hw_meas (e k).1)
  have hA_disj : (Set.univ : Set (Fin M.card)).PairwiseDisjoint A :=
    pairwiseDisjoint_tieBrokenArgmaxSet _
  have hA_univ : (⋃ k : Fin M.card, A k) = Set.univ :=
    iUnion_tieBrokenArgmaxSet_eq_univ (by omega) _
  have hrn_sum : ∀ᵐ y ∂μ, (∀ i ∈ M, (Q i).rnDeriv μ y < ⊤) ∧ ∑ i ∈ M, (Q i).rnDeriv μ y = 1 := by
    have hlt : ∀ᵐ y ∂μ, ∀ i ∈ M, (Q i).rnDeriv μ y < ⊤ := by
      rw [Filter.eventually_all_finset]; intro i hi
      have : IsProbabilityMeasure (Q i) := hQP i hi
      exact Measure.rnDeriv_lt_top (Q i) μ
    filter_upwards [hlt, rnDeriv_finset_sum_ae M hQP μ, Measure.rnDeriv_self μ] with y hfin h1 h2
    exact ⟨hfin, h1.symm.trans h2⟩
  let g : E → ℝ≥0∞ := fun y ↦ ∑ i ∈ M, (Q i).rnDeriv μ y * sqEuclideanLoss β i y
  have hsum_risk : ∑ i ∈ M, estimatorRisk (sqEuclideanLoss β) P κ i = ∫⁻ y, g y ∂μ := by
    have hterm : ∀ i ∈ M, estimatorRisk (sqEuclideanLoss β) P κ i =
        ∫⁻ y, (Q i).rnDeriv μ y * sqEuclideanLoss β i y ∂μ := fun i hi ↦ by
      have : IsProbabilityMeasure (Q i) := hQP i hi
      rw [estimatorRisk_def]
      exact (lintegral_rnDeriv_mul (hQ_ac i hi) (measurable_sqEuclideanLoss β i).aemeasurable).symm
    rw [Finset.sum_congr rfl hterm, ← lintegral_finset_sum_meas M]
    exact fun i _ ↦ (Measure.measurable_rnDeriv (Q i) μ).mul (measurable_sqEuclideanLoss β i)
  have hpart : ∫⁻ y, g y ∂μ = ∑ k : Fin M.card, ∫⁻ y in A k, g y ∂μ := by
    have hunion := lintegral_biUnion_finset (μ := μ) (s := Finset.univ) (t := A) (f := g)
      (fun i _ j _ hij ↦ hA_disj (mem_univ i) (mem_univ j) hij) (fun k _ ↦ hA_meas k)
    have hcov : (⋃ k ∈ (Finset.univ : Finset (Fin M.card)), A k) = Set.univ := by
      simpa using hA_univ
    rwa [hcov, Measure.restrict_univ] at hunion
  have hcell : ∀ k : Fin M.card,
      ENNReal.ofReal ((d ^ 2 / 2) * (μ.real (A k) - (Q (e k).1).real (A k))) ≤
        ∫⁻ y in A k, g y ∂μ := fun k ↦ by
    have hae_cell : ∀ᵐ y ∂(μ.restrict (A k)),
        ENNReal.ofReal (d ^ 2 / 2) * (1 - (Q (e k).1).rnDeriv μ y) ≤ g y := by
      rw [ae_restrict_iff' (hA_meas k)]
      filter_upwards [hrn_sum] with y ⟨hfin, hsum1⟩ hyA
      have hw_sum : ∑ i ∈ M, w i y = 1 := by
        have htoR : (∑ i ∈ M, (Q i).rnDeriv μ y).toReal = ∑ i ∈ M, w i y :=
          ENNReal.toReal_sum fun i hi ↦ (hfin i hi).ne
        rw [hsum1, ENNReal.toReal_one] at htoR; exact htoR.symm
      have hw_max : ∀ i ∈ M, w i y ≤ w (e k).1 y := fun i hi ↦ by
        have hej : (e (e.symm ⟨i, hi⟩)).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
        simpa [hej] using hyA.1 (e.symm ⟨i, hi⟩)
      have hbv := weighted_sum_norm_sub_sq_ge (fun _ _ ↦ ENNReal.toReal_nonneg) hw_sum hsep hw_max y
      have h1sub : ENNReal.ofReal (1 - w (e k).1 y) = 1 - (Q (e k).1).rnDeriv μ y := by
        dsimp [w]; rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
          ENNReal.ofReal_toReal (hfin (e k).1 (e k).2).ne]
      have hg_eq : ENNReal.ofReal (∑ i ∈ M, w i y * ‖y - β i‖ ^ 2) = g y := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin i hi).ne,
          sqEuclideanLoss_apply]
      calc ENNReal.ofReal (d ^ 2 / 2) * (1 - (Q (e k).1).rnDeriv μ y)
          = ENNReal.ofReal ((d ^ 2 / 2) * (1 - w (e k).1 y)) := by
            rw [ENNReal.ofReal_mul (by positivity), h1sub]
        _ ≤ ENNReal.ofReal (∑ i ∈ M, w i y * ‖y - β i‖ ^ 2) := ENNReal.ofReal_le_ofReal hbv
        _ = g y := hg_eq
    have hlint := lintegral_mono_ae hae_cell
    have hconst_mul : ∫⁻ y in A k, ENNReal.ofReal (d ^ 2 / 2) * (1 - (Q (e k).1).rnDeriv μ y) ∂μ =
        ENNReal.ofReal (d ^ 2 / 2) * ∫⁻ y in A k, (1 - (Q (e k).1).rnDeriv μ y) ∂μ :=
      lintegral_const_mul (ENNReal.ofReal (d ^ 2 / 2))
        (measurable_const.sub (Measure.measurable_rnDeriv _ _))
    rw [hconst_mul] at hlint
    have hrn_le_one : ∀ᵐ y ∂(μ.restrict (A k)), (Q (e k).1).rnDeriv μ y ≤ 1 := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hrn_sum] with y ⟨_, hsum1⟩
      rw [← hsum1]
      exact Finset.single_le_sum (f := fun j ↦ (Q j).rnDeriv μ y) (fun _ _ ↦ by positivity) (e k).2
    have hrn_int : ∫⁻ y in A k, (Q (e k).1).rnDeriv μ y ∂μ = (Q (e k).1) (A k) := by
      have : IsProbabilityMeasure (Q (e k).1) := hQP (e k).1 (e k).2
      exact Measure.setLIntegral_rnDeriv' (hQ_ac (e k).1 (e k).2) (hA_meas k)
    rw [lintegral_sub (Measure.measurable_rnDeriv _ _)
      (by rw [hrn_int]; exact measure_ne_top _ _) hrn_le_one, setLIntegral_one, hrn_int] at hlint
    calc ENNReal.ofReal ((d ^ 2 / 2) * (μ.real (A k) - (Q (e k).1).real (A k)))
        = ENNReal.ofReal (d ^ 2 / 2) * (μ (A k) - (Q (e k).1) (A k)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sub _ measureReal_nonneg,
            ofReal_measureReal (measure_ne_top μ (A k)),
            ofReal_measureReal (measure_ne_top (Q (e k).1) (A k))]
      _ ≤ ∫⁻ y in A k, g y ∂μ := hlint
  have hμ_sum_real : ∑ k : Fin M.card, μ.real (A k) = M.card := by
    have hunion : μ.real (⋃ k ∈ (Finset.univ : Finset (Fin M.card)), A k) =
        ∑ k ∈ (Finset.univ : Finset (Fin M.card)), μ.real (A k) :=
      measureReal_biUnion_finset (fun i _ j _ hij ↦ hA_disj (mem_univ i) (mem_univ j) hij)
        (fun k _ ↦ hA_meas k)
    have hcov : (⋃ k ∈ (Finset.univ : Finset (Fin M.card)), A k) = Set.univ := by
      simpa using hA_univ
    have hμ_univ : μ Set.univ = M.card := by
      rw [finset_sum_measure_apply]
      have h1 : ∀ i ∈ M, Q i Set.univ = 1 := fun i hi ↦ by
        have : IsProbabilityMeasure (Q i) := hQP i hi; exact measure_univ
      rw [Finset.sum_congr rfl h1]; simp
    rw [hcov] at hunion; rw [← hunion, measureReal_def, hμ_univ, ENNReal.toReal_natCast]
  have hcell_nn : ∀ k ∈ (Finset.univ : Finset (Fin M.card)),
      0 ≤ (d ^ 2 / 2) * (μ.real (A k) - (Q (e k).1).real (A k)) := fun k _ ↦
    mul_nonneg (by positivity) (sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top μ (A k)) (by
      rw [finset_sum_measure_apply]
      exact Finset.single_le_sum (f := fun j ↦ Q j (A k)) (fun _ _ ↦ by positivity) (e k).2)))
  set pBar : ℝ := (∑ k : Fin M.card, (Q (e k).1).real (A k)) / M.card
  have hMpos : (0 : ℝ) < M.card := by exact_mod_cast (by omega : 0 < M.card)
  have htotal_eq : ∑ k : Fin M.card, (d ^ 2 / 2) * (μ.real (A k) - (Q (e k).1).real (A k)) =
      (M.card : ℝ) * ((d ^ 2 / 2) * (1 - pBar)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hμ_sum_real]; dsimp [pBar]; field_simp [hMpos.ne']
  set Rsup : ℝ≥0∞ := ⨆ θ : Θ, estimatorRisk (sqEuclideanLoss β) P κ θ
  have hMcard_ne0 : (M.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : M.card ≠ 0)
  have havg_le : ENNReal.ofReal ((d ^ 2 / 2) * (1 - pBar)) ≤ Rsup := by
    refine (ENNReal.mul_le_mul_iff_right hMcard_ne0 (ENNReal.natCast_ne_top M.card)).mp ?_
    calc (M.card : ℝ≥0∞) * ENNReal.ofReal ((d ^ 2 / 2) * (1 - pBar))
        = ∑ k : Fin M.card,
            ENNReal.ofReal ((d ^ 2 / 2) * (μ.real (A k) - (Q (e k).1).real (A k))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← htotal_eq,
            ENNReal.ofReal_sum_of_nonneg hcell_nn]
      _ ≤ ∑ k : Fin M.card, ∫⁻ y in A k, g y ∂μ := Finset.sum_le_sum fun k _ ↦ hcell k
      _ = ∑ i ∈ M, estimatorRisk (sqEuclideanLoss β) P κ i := by rw [← hpart, ← hsum_risk]
      _ ≤ ∑ _i ∈ M, Rsup := Finset.sum_le_sum fun i _ ↦ le_iSup _ i
      _ = (M.card : ℝ≥0∞) * Rsup := by simp
  have hkl_dp : ∀ k : Fin M.card, klDiv (Q (e k).1) ν ≤ klDiv (P (e k).1) P₀ :=
    fun k ↦ klDiv_comp_right_le (P (e k).1) P₀ κ
  have hkl_Qfin : ∀ k ∈ (Finset.univ : Finset (Fin M.card)), klDiv (Q (e k).1) ν ≠ ⊤ :=
    fun k _ ↦ ne_top_of_le_ne_top (hkl (e k).1 (e k).2) (hkl_dp k)
  have hfano := InformationTheory.one_sub_avg_klDiv_add_log_two_div_log_le
    (I := (Finset.univ : Finset (Fin M.card))) (by simpa using hM) (by simpa using hA_disj)
    (fun k _ ↦ hA_meas k) (fun k _ ↦ hQP (e k).1 (e k).2) ν hkl_Qfin
  simp only [Finset.card_univ, Fintype.card_fin] at hfano
  have hsum_kl_eq : ∑ k : Fin M.card, (klDiv (P (e k).1) P₀).toReal =
      ∑ i ∈ M, (klDiv (P i) P₀).toReal := by
    rw [e.sum_comp (fun x : M ↦ (klDiv (P x.1) P₀).toReal), ← Finset.sum_coe_sort M]
  have hd_le : (∑ k : Fin M.card, (klDiv (Q (e k).1) ν).toReal) / M.card ≤
      (∑ i ∈ M, (klDiv (P i) P₀).toReal) / M.card := by
    rw [← hsum_kl_eq]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun k _ ↦ ENNReal.toReal_mono (hkl (e k).1 (e k).2) (hkl_dp k))
      (Nat.cast_nonneg _)
  have hpBar_le_one : pBar ≤ 1 := by
    rw [div_le_one hMpos]
    calc ∑ k : Fin M.card, (Q (e k).1).real (A k)
        ≤ ∑ _k : Fin M.card, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
          have : IsProbabilityMeasure (Q (e k).1) := hQP (e k).1 (e k).2
          exact (measureReal_mono (subset_univ (A k))).trans_eq probReal_univ
      _ = M.card := by simp
  have hlog_pos : 0 < Real.log M.card := Real.log_pos (by exact_mod_cast (by omega : 1 < M.card))
  have hmax_le : max (1 - (((∑ i ∈ M, (klDiv (P i) P₀).toReal) / M.card + Real.log 2) /
      Real.log M.card)) 0 ≤ 1 - pBar := by
    refine max_le ?_ (sub_nonneg.mpr hpBar_le_one)
    have hdiv_le : ((∑ k : Fin M.card, (klDiv (Q (e k).1) ν).toReal) / M.card + Real.log 2) /
        Real.log M.card ≤ ((∑ i ∈ M, (klDiv (P i) P₀).toReal) / M.card + Real.log 2) /
          Real.log M.card := by gcongr
    linarith
  exact (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hmax_le (by positivity))).trans havg_le

/-- **Fano's inequality for squared Hilbert norm** (`\label{lem:fano}`, with sharp $d^2 / 2$
prefactor): if $M \subseteq \Theta$ has size $|M| \ge 2$, pairwise squared separation
$\|\beta(i) - \beta(j)\|_2^2 \ge d^2$ ($i \ne j$), and KL divergences bounded by $\alpha \ge 0$
against an anchor $i_0 \in \Theta$, then
$\inf_\kappa \sup_\theta \mathbb{E}[\|\hat\beta - \beta(\theta)\|_2^2] \ge
\frac{d^2}{2} \max(1 - \frac{\alpha + \log 2}{\log |M|}, 0)$. -/
theorem fano_hilbert_sq_minimax_lower_bound {Θ Obs E : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Obs] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {P : Kernel Θ Obs} [IsMarkovKernel P] {β : Θ → E} {M : Finset Θ}
    (hM : 2 ≤ M.card) {d : ℝ} (hsep : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → d ^ 2 ≤ ‖β i - β j‖ ^ 2)
    {α : ℝ} (hα : 0 ≤ α) (i₀ : Θ) (hkl : ∀ i ∈ M, klDiv (P i) (P i₀) ≤ ENNReal.ofReal α) :
    ENNReal.ofReal ((d ^ 2 / 2) * max (1 - (α + Real.log 2) / Real.log M.card) 0) ≤
      minimaxRisk (sqEuclideanLoss β) P := by
  have hkl_fin : ∀ i ∈ M, klDiv (P i) (P i₀) ≠ ⊤ :=
    fun i hi ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl i hi)
  have hMpos : (0 : ℝ) < M.card := by exact_mod_cast (by omega : 0 < M.card)
  have hlog_pos : 0 < Real.log M.card := Real.log_pos (by exact_mod_cast (by omega : 1 < M.card))
  have hd_le : (∑ i ∈ M, (klDiv (P i) (P i₀)).toReal) / M.card ≤ α := by
    rw [div_le_iff₀ hMpos]
    calc ∑ i ∈ M, (klDiv (P i) (P i₀)).toReal
        ≤ ∑ _i ∈ M, α := Finset.sum_le_sum fun i hi ↦ by
          simpa [ENNReal.toReal_ofReal hα] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl i hi)
      _ = α * M.card := by simp [mul_comm]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))).trans
    (fano_hilbert_sq_minimax_lower_bound_anchor hM hsep (P i₀) hkl_fin)
  gcongr

/-- Deterministic-estimator specialization of Fano's squared Hilbert-norm inequality: for any
measurable square-integrable estimator $\hat\beta : \mathrm{Obs} \to
E$, its worst-case MSE is at least $\frac{d^2}{2} (1 - \frac{\alpha + \log 2}{\log |M|})$. -/
theorem fano_hilbert_sq_deterministic_lower_bound {Θ Obs E : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Obs] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {P : Kernel Θ Obs} [IsMarkovKernel P] {β : Θ → E} {M : Finset Θ}
    (hM : 2 ≤ M.card) {d : ℝ} (hsep : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → d ^ 2 ≤ ‖β i - β j‖ ^ 2)
    {α : ℝ} (hα : 0 ≤ α) (hkl : ∀ i ∈ M, ∀ j ∈ M, klDiv (P i) (P j) ≤ ENNReal.ofReal α)
    {hatβ : Obs → E} (hmeas : Measurable hatβ)
    (hint : ∀ θ : Θ, Integrable (fun x ↦ ‖hatβ x - β θ‖ ^ 2) (P θ))
    (hbd : BddAbove (Set.range fun θ : Θ ↦ ∫ x, ‖hatβ x - β θ‖ ^ 2 ∂(P θ))) :
    (d ^ 2 / 2) * (1 - (α + Real.log 2) / Real.log M.card) ≤
      ⨆ θ : Θ, ∫ x, ‖hatβ x - β θ‖ ^ 2 ∂(P θ) := by
  obtain ⟨i₀, hi₀⟩ : M.Nonempty := Finset.card_pos.mp (by omega)
  let κ : Kernel Obs E := Kernel.deterministic hatβ hmeas
  have hmin := (fano_hilbert_sq_minimax_lower_bound hM hsep hα i₀
    (fun i hi ↦ hkl i hi i₀ hi₀)).trans (minimaxRisk_le_iSup_estimatorRisk (sqEuclideanLoss β) P κ)
  obtain ⟨C, hC⟩ := hbd
  have hsup_le : (⨆ θ : Θ, estimatorRisk (sqEuclideanLoss β) P κ θ) ≤
      ENNReal.ofReal (⨆ θ : Θ, ∫ x, ‖hatβ x - β θ‖ ^ 2 ∂(P θ)) := by
    refine iSup_le fun θ ↦ ?_
    have hcomp : (κ ∘ₖ P) θ = (P θ).map hatβ := by
      rw [Kernel.deterministic_comp_eq_map, Kernel.map_apply _ hmeas]
    rw [estimatorRisk_def, hcomp, lintegral_map (measurable_sqEuclideanLoss β θ) hmeas]
    simp only [sqEuclideanLoss_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint θ)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_ciSup ⟨C, hC⟩ θ)
  have hsup_nn : 0 ≤ ⨆ θ : Θ, ∫ x, ‖hatβ x - β θ‖ ^ 2 ∂(P θ) :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (le_ciSup ⟨C, hC⟩ i₀)
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans
    ((ENNReal.ofReal_le_ofReal_iff hsup_nn).mp (hmin.trans hsup_le))

/-! ### 2. Gilbert-Varshamov Pruned Hypercube -/

private theorem qaryEntropyBase_two_one_eighth_le : Real.qaryEntropyBase 2 (1 / 8) ≤ 5 / 8 := by
  rw [Real.qaryEntropyBase_eq_logb]; push_cast
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.logb 2 ((2 : ℝ) - 1) = 0 := by norm_num
  have h2 : Real.logb 2 (1 / 8 : ℝ) = -3 := by
    rw [Real.logb, show (1 / 8 : ℝ) = (2 : ℝ)⁻¹ ^ 3 by norm_num, Real.log_pow, Real.log_inv]
    field_simp [hlog2_pos.ne']; ring
  have h3 : Real.logb 2 (1 - 1 / 8 : ℝ) = (Real.log 7 - 3 * Real.log 2) / Real.log 2 := by
    rw [Real.logb, show (1 - 1 / 8 : ℝ) = 7 / (2 : ℝ) ^ 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; rfl
  rw [h1, h2, h3]
  have hlog_ineq : 19 * Real.log 2 ≤ 7 * Real.log 7 := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) (by norm_num : (2 : ℝ) ^ 19 ≤ 7 ^ 7)
  rw [show (1 / 8 : ℝ) * 0 - 1 / 8 * (-3) - (1 - 1 / 8) *
      ((Real.log 7 - 3 * Real.log 2) / Real.log 2) =
      (24 * Real.log 2 - 7 * Real.log 7) / (8 * Real.log 2) by field_simp [hlog2_pos.ne']; ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **Gilbert-Varshamov pruned hypercube** (for all $r \ge 1$, proving both the $r \ge 8$ bound
$|\mathcal{M}| \ge 2^{r / 8}$ and the all-$r$ refinement $|\mathcal{M}| \ge 2^{3 r / 8}$ with
pairwise Hamming distance $\ge \lceil r / 8 \rceil \ge r / 8$). -/
theorem exists_gilbertVarshamov_hypercube {r : ℕ} (hr : 1 ≤ r) :
    ∃ M : Finset (Fin r → Bool), (fun _ ↦ false) ∈ M ∧ 2 ≤ M.card ∧
      (∀ ω ∈ M, ∀ ω' ∈ M, ω ≠ ω' → ⌈(r : ℝ) / 8⌉₊ ≤ hammingDist ω ω') ∧
      (∀ ω ∈ M, ∀ ω' ∈ M, ω ≠ ω' → (r : ℝ) / 8 ≤ (hammingDist ω ω' : ℝ)) ∧
      (2 : ℝ) ^ (3 * (r : ℝ) / 8) ≤ (M.card : ℝ) ∧
      (2 : ℝ) ^ ((r : ℝ) / 8) ≤ (M.card : ℝ) := by
  classical
  let d : ℕ := (r + 7) / 8
  obtain ⟨C, ⟨c₀, hc₀C⟩, hC_sep, -, hC_card⟩ :=
    TauCeti.exists_code_gilbert_bound (ι := Fin r) (α := Bool) (d := d) (by omega)
  simp only [Fintype.card_bool, Fintype.card_fin] at hC_card
  let tr : (Fin r → Bool) → (Fin r → Bool) := fun c i ↦ xor (c i) (c₀ i)
  have htr_inv : Function.Involutive tr := fun c ↦ by
    ext i; dsimp [tr]; cases c i <;> cases c₀ i <;> rfl
  let M : Finset (Fin r → Bool) := C.toFinset.image tr
  have hM_card : M.card = Nat.card C := by
    rw [Finset.card_image_of_injective _ htr_inv.injective, Set.toFinset_card,
      Nat.card_eq_fintype_card]
  have hzero_mem : (fun _ ↦ false) ∈ M := Finset.mem_image.mpr
    ⟨c₀, Set.mem_toFinset.mpr hc₀C, by ext i; dsimp [tr]; cases c₀ i <;> rfl⟩
  have htr_dist : ∀ x y : Fin r → Bool, hammingDist (tr x) (tr y) = hammingDist x y := fun x y ↦ by
    simp only [hammingDist]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, tr]
    cases x i <;> cases y i <;> cases c₀ i <;> decide
  have hceil_le_d : ⌈(r : ℝ) / 8⌉₊ ≤ d := Nat.ceil_le.mpr (by
    have hmulR : (r : ℝ) ≤ 8 * (d : ℝ) := by exact_mod_cast (by omega : r ≤ 8 * d)
    linarith)
  have hd_sep : ∀ ω ∈ M, ∀ ω' ∈ M, ω ≠ ω' → d ≤ hammingDist ω ω' := by
    intro ω hω ω' hω' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hω
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hω'
    rw [htr_dist]
    exact hC_sep x (Set.mem_toFinset.mp hx) y (Set.mem_toFinset.mp hy) fun hxy ↦ hne (hxy ▸ rfl)
  have hratio : ((d - 1 : ℕ) : ℝ) / (r : ℝ) ≤ 1 / 8 := by
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
    rw [div_le_div_iff₀ hr_pos (by positivity)]
    have hreal : (8 : ℝ) * ((d - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (by omega : 8 * (d - 1) ≤ r)
    linarith
  have hvol_le : (TauCeti.hammingBallVolume 2 r (d - 1) : ℝ) ≤ (2 : ℝ) ^ (5 * (r : ℝ) / 8) := by
    have h12 : ((d - 1 : ℕ) : ℝ) / (r : ℝ) ≤ 1 - 1 / (2 : ℝ) := by linarith
    have hb := TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase (q := 2) (n := r) (r := d - 1)
      (by norm_num) hr h12
    have hmono := (Real.qaryEntropyBase_strictMonoOn (q := 2) (by norm_num)).monotoneOn
      ⟨by positivity, h12⟩ ⟨by norm_num, by norm_num⟩ hratio
    have hent_le := hmono.trans qaryEntropyBase_two_one_eighth_le
    exact hb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) r]))
  have hcard_38 : (2 : ℝ) ^ (3 * (r : ℝ) / 8) ≤ (M.card : ℝ) := by
    have hcast : ((2 : ℝ) ^ r : ℝ) ≤
        (M.card : ℝ) * (TauCeti.hammingBallVolume 2 r (d - 1) : ℝ) := by
      rw [hM_card]; exact_mod_cast hC_card
    have hprod_le := hcast.trans (mul_le_mul_of_nonneg_left hvol_le (Nat.cast_nonneg _))
    have hsplit : (2 : ℝ) ^ (3 * (r : ℝ) / 8) * (2 : ℝ) ^ (5 * (r : ℝ) / 8) = (2 : ℝ) ^ r := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf; exact Real.rpow_natCast 2 r
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (5 * (r : ℝ) / 8)]
  have hcard_18 : (2 : ℝ) ^ ((r : ℝ) / 8) ≤ (M.card : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) r])).trans hcard_38
  have hM2 : 2 ≤ M.card := by
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (3 * (r : ℝ) / 8) :=
      Real.one_lt_rpow (by norm_num) (by linarith)
    have hlt_nat : 1 < M.card := by exact_mod_cast hgt1.trans_le hcard_38
    omega
  exact ⟨M, hzero_mem, hM2, fun ω hω ω' hω' hne ↦ hceil_le_d.trans (hd_sep ω hω ω' hω' hne),
    fun ω hω ω' hω' hne ↦ (Nat.le_ceil _).trans
      (by exact_mod_cast hceil_le_d.trans (hd_sep ω hω ω' hω' hne)), hcard_38, hcard_18⟩

/-! ### 3. Rank-One KL Variational Minimization and Exact Positive Compact SVDs -/

/-- Optimal projected signal vector solving the rank-one KL variational problem. -/
noncomputable def klOptSignal {n p q : ℕ} (X₀ : Matrix (Fin n) (Fin p) ℝ)
    (W₀ : Matrix (Fin n) (Fin q) ℝ) (β : EuclideanSpace ℝ (Fin p)) (σ_ε σ_X : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (1 + (σ_X ^ 2 / σ_ε ^ 2) * ‖β‖ ^ 2)⁻¹ • (colProj W₀ * X₀).toEuclideanLin β

theorem klOptSignal_def {n p q : ℕ} (X₀ : Matrix (Fin n) (Fin p) ℝ)
    (W₀ : Matrix (Fin n) (Fin q) ℝ) (β : EuclideanSpace ℝ (Fin p)) (σ_ε σ_X : ℝ) :
    klOptSignal X₀ W₀ β σ_ε σ_X =
      (1 + (σ_X ^ 2 / σ_ε ^ 2) * ‖β‖ ^ 2)⁻¹ • (colProj W₀ * X₀).toEuclideanLin β := by rfl

/-- Rank-one perturbed covariate $X_* = X_0 - (\sigma_X^2 / \sigma_\varepsilon^2) S_* \beta^\top$
minimizing the Gaussian KL quadratic objective. -/
noncomputable def klOptCovariate {n p q : ℕ} (X₀ : Matrix (Fin n) (Fin p) ℝ)
    (W₀ : Matrix (Fin n) (Fin q) ℝ) (β : EuclideanSpace ℝ (Fin p)) (σ_ε σ_X : ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  X₀ - (σ_X ^ 2 / σ_ε ^ 2) • Matrix.vecMulVec (klOptSignal X₀ W₀ β σ_ε σ_X).ofLp β.ofLp

theorem klOptCovariate_def {n p q : ℕ} (X₀ : Matrix (Fin n) (Fin p) ℝ)
    (W₀ : Matrix (Fin n) (Fin q) ℝ) (β : EuclideanSpace ℝ (Fin p)) (σ_ε σ_X : ℝ) :
    klOptCovariate X₀ W₀ β σ_ε σ_X = X₀ - (σ_X ^ 2 / σ_ε ^ 2) •
      Matrix.vecMulVec (klOptSignal X₀ W₀ β σ_ε σ_X).ofLp β.ofLp := by rfl

private theorem mul_toEuclideanLin_eq {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec v.ofLp A B) i).symm

private theorem colProj_klOptSignal {n p q : ℕ} (X₀ : Matrix (Fin n) (Fin p) ℝ)
    (W₀ : Matrix (Fin n) (Fin q) ℝ) (β : EuclideanSpace ℝ (Fin p)) (σ_ε σ_X : ℝ) :
    (colProj W₀).toEuclideanLin (klOptSignal X₀ W₀ β σ_ε σ_X) = klOptSignal X₀ W₀ β σ_ε σ_X := by
  rw [klOptSignal_def, map_smul, ← mul_toEuclideanLin_eq, ← Matrix.mul_assoc, colProj_mul_colProj]

/-- Subspace preservation: if $\mathrm{Col}(X_0) \subseteq \mathrm{Col}(W_0)$, then
$\mathrm{Col}(X_*) \subseteq \mathrm{Col}(W_0)$. -/
theorem colProj_mul_klOptCovariate_eq {n p q : ℕ} {X₀ : Matrix (Fin n) (Fin p) ℝ}
    {W₀ : Matrix (Fin n) (Fin q) ℝ} (hcol : colProj W₀ * X₀ = X₀)
    (β : EuclideanSpace ℝ (Fin p)) (σ_ε σ_X : ℝ) :
    colProj W₀ * klOptCovariate X₀ W₀ β σ_ε σ_X = klOptCovariate X₀ W₀ β σ_ε σ_X := by
  rw [klOptCovariate_def, Matrix.mul_sub, hcol, Matrix.mul_smul]; congr 2
  have hs := congrArg WithLp.ofLp (colProj_klOptSignal X₀ W₀ β σ_ε σ_X)
  ext i j
  have hi : ∑ k, colProj W₀ i k * (klOptSignal X₀ W₀ β σ_ε σ_X).ofLp k =
      (klOptSignal X₀ W₀ β σ_ε σ_X).ofLp i := congrFun hs i
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]; simp_rw [← mul_assoc, ← Finset.sum_mul, hi]

private theorem vecMulVec_toEuclideanLin_self {n p : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin p)) :
    (Matrix.vecMulVec u.ofLp β.ofLp).toEuclideanLin β = ‖β‖ ^ 2 • u := by
  ext i; change (Matrix.vecMulVec u.ofLp β.ofLp *ᵥ β.ofLp) i = ‖β‖ ^ 2 * u.ofLp i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  simp_rw [← sq]; ring

private theorem frobenius_norm_sq_eq {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]; norm_num

private theorem frobenius_norm_sq_vecMulVec {n p : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin p)) :
    ‖Matrix.vecMulVec u.ofLp β.ofLp‖ ^ 2 = ‖u‖ ^ 2 * ‖β‖ ^ 2 := by
  rw [frobenius_norm_sq_eq]
  simp only [Matrix.vecMulVec_apply, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

/-- Fixed-point identity $\mathrm{proj}_{W_0} X_* \beta = S_*$ for the rank-one KL minimizer. -/
theorem colProj_mul_klOptCovariate_apply {n p q : ℕ} (X₀ : Matrix (Fin n) (Fin p) ℝ)
    (W₀ : Matrix (Fin n) (Fin q) ℝ) (β : EuclideanSpace ℝ (Fin p)) {σ_ε : ℝ} (hε : 0 < σ_ε)
    (σ_X : ℝ) : (colProj W₀ * klOptCovariate X₀ W₀ β σ_ε σ_X).toEuclideanLin β =
      klOptSignal X₀ W₀ β σ_ε σ_X := by
  set S := klOptSignal X₀ W₀ β σ_ε σ_X
  set γ : ℝ := σ_X ^ 2 / σ_ε ^ 2
  have hden_pos : 0 < 1 + γ * ‖β‖ ^ 2 := by
    have : 0 ≤ γ := div_nonneg (sq_nonneg _) (sq_pos_of_pos hε).le; nlinarith [sq_nonneg ‖β‖]
  rw [klOptCovariate_def, Matrix.mul_sub, Matrix.mul_smul, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply,
    mul_toEuclideanLin_eq (colProj W₀) (Matrix.vecMulVec S.ofLp β.ofLp),
    vecMulVec_toEuclideanLin_self, map_smul, colProj_klOptSignal, smul_smul]
  have h0 : (colProj W₀ * X₀).toEuclideanLin β = (1 + γ * ‖β‖ ^ 2) • S := by
    dsimp [S]; rw [klOptSignal_def, smul_smul, mul_inv_cancel₀ hden_pos.ne', one_smul]
  rw [h0, ← sub_smul, show 1 + γ * ‖β‖ ^ 2 - γ * ‖β‖ ^ 2 = 1 by ring, one_smul]

/-- **First-order condition**:
$X_* - X_0 = -(\sigma_X^2 / \sigma_\varepsilon^2) (\mathrm{proj}_{W_0} X_* \beta) \beta^\top$. -/
theorem klOptCovariate_foc {n p q : ℕ} (X₀ : Matrix (Fin n) (Fin p) ℝ)
    (W₀ : Matrix (Fin n) (Fin q) ℝ) (β : EuclideanSpace ℝ (Fin p)) {σ_ε : ℝ} (hε : 0 < σ_ε)
    (σ_X : ℝ) : klOptCovariate X₀ W₀ β σ_ε σ_X - X₀ = -(σ_X ^ 2 / σ_ε ^ 2) •
      Matrix.vecMulVec ((colProj W₀ * klOptCovariate X₀ W₀ β σ_ε σ_X).toEuclideanLin β).ofLp
        β.ofLp := by
  rw [colProj_mul_klOptCovariate_apply X₀ W₀ β hε σ_X, klOptCovariate_def, sub_sub_cancel_left,
    neg_smul]

/-- **Exact minimum value** of the rank-one KL variational problem. -/
theorem klOptCovariate_objective_eq {n p q : ℕ} (X₀ : Matrix (Fin n) (Fin p) ℝ)
    (W₀ : Matrix (Fin n) (Fin q) ℝ) (β : EuclideanSpace ℝ (Fin p)) {σ_ε σ_X : ℝ}
    (hε : 0 < σ_ε) (hX : 0 < σ_X) :
    ‖(colProj W₀ * klOptCovariate X₀ W₀ β σ_ε σ_X).toEuclideanLin β‖ ^ 2 / (2 * σ_ε ^ 2) +
        ‖klOptCovariate X₀ W₀ β σ_ε σ_X - X₀‖ ^ 2 / (2 * σ_X ^ 2) =
      (1 / 2) * (‖(colProj W₀ * X₀).toEuclideanLin β‖ ^ 2 / (σ_ε ^ 2 + σ_X ^ 2 * ‖β‖ ^ 2)) := by
  rw [colProj_mul_klOptCovariate_apply X₀ W₀ β hε σ_X]
  set S := klOptSignal X₀ W₀ β σ_ε σ_X
  have hfrob : ‖klOptCovariate X₀ W₀ β σ_ε σ_X - X₀‖ ^ 2 =
      (σ_X ^ 2 / σ_ε ^ 2) ^ 2 * (‖S‖ ^ 2 * ‖β‖ ^ 2) := by
    rw [klOptCovariate_def, sub_sub_cancel_left, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, frobenius_norm_sq_vecMulVec]
  have hSnorm : ‖S‖ ^ 2 = (1 + (σ_X ^ 2 / σ_ε ^ 2) * ‖β‖ ^ 2)⁻¹ ^ 2 *
      ‖(colProj W₀ * X₀).toEuclideanLin β‖ ^ 2 := by
    dsimp [S]; rw [klOptSignal_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hε2 : σ_ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
  have hX2 : σ_X ^ 2 ≠ 0 := (sq_pos_of_pos hX).ne'
  have hden : σ_ε ^ 2 + σ_X ^ 2 * ‖β‖ ^ 2 ≠ 0 :=
    (by positivity : 0 < σ_ε ^ 2 + σ_X ^ 2 * ‖β‖ ^ 2).ne'
  have hden1 : 1 + σ_X ^ 2 / σ_ε ^ 2 * ‖β‖ ^ 2 ≠ 0 :=
    (by positivity : 0 < 1 + σ_X ^ 2 / σ_ε ^ 2 * ‖β‖ ^ 2).ne'
  rw [hfrob, hSnorm]; field_simp [hε2, hX2, hden, hden1]

/-- **Global optimality** of $X_* = \mathrm{klOptCovariate}$ over all $X$. -/
theorem klOptCovariate_le_of_any {n p q : ℕ} (X₀ X : Matrix (Fin n) (Fin p) ℝ)
    (W₀ : Matrix (Fin n) (Fin q) ℝ) (β : EuclideanSpace ℝ (Fin p)) {σ_ε σ_X : ℝ}
    (hε : 0 < σ_ε) (hX : 0 < σ_X) :
    ‖(colProj W₀ * klOptCovariate X₀ W₀ β σ_ε σ_X).toEuclideanLin β‖ ^ 2 / (2 * σ_ε ^ 2) +
        ‖klOptCovariate X₀ W₀ β σ_ε σ_X - X₀‖ ^ 2 / (2 * σ_X ^ 2) ≤
      ‖(colProj W₀ * X).toEuclideanLin β‖ ^ 2 / (2 * σ_ε ^ 2) + ‖X - X₀‖ ^ 2 / (2 * σ_X ^ 2) := by
  set X_opt := klOptCovariate X₀ W₀ β σ_ε σ_X
  set S := klOptSignal X₀ W₀ β σ_ε σ_X
  let D : Matrix (Fin n) (Fin p) ℝ := X - X_opt
  have hS_eq : (colProj W₀ * X_opt).toEuclideanLin β = S :=
    colProj_mul_klOptCovariate_apply X₀ W₀ β hε σ_X
  have hY_sq : ‖(colProj W₀ * X).toEuclideanLin β‖ ^ 2 =
      ‖S‖ ^ 2 + 2 * ⟪S, (colProj W₀ * D).toEuclideanLin β⟫_ℝ +
        ‖(colProj W₀ * D).toEuclideanLin β‖ ^ 2 := by
    have hX_eq : X = X_opt + D := (add_sub_cancel X_opt X).symm
    rw [hX_eq, Matrix.mul_add, map_add, LinearMap.add_apply, hS_eq, norm_add_sq_real]
  have hF_sq : ‖X - X₀‖ ^ 2 =
      ‖X_opt - X₀‖ ^ 2 + 2 * (∑ i, ∑ j, (X_opt - X₀) i j * D i j) + ‖D‖ ^ 2 := by
    rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq, frobenius_norm_sq_eq]
    have hpt : ∀ i j, (X - X₀) i j ^ 2 =
        (X_opt - X₀) i j ^ 2 + 2 * ((X_opt - X₀) i j * D i j) + D i j ^ 2 := fun i j ↦ by
      dsimp [D, Matrix.sub_apply]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcross1 : ⟪S, (colProj W₀ * D).toEuclideanLin β⟫_ℝ = ⟪S, D.toEuclideanLin β⟫_ℝ := by
    have hadj : (colProj W₀).toEuclideanLin.adjoint = (colProj W₀).toEuclideanLin := by
      have hconj : (colProj W₀)ᴴ = colProj W₀ :=
        (by ext i j; simp [Matrix.conjTranspose_apply] : (colProj W₀)ᴴ = (colProj W₀)ᵀ).trans
          (colProj_transpose W₀)
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hconj]
    rw [mul_toEuclideanLin_eq, ← LinearMap.adjoint_inner_left, hadj, colProj_klOptSignal]
  have hcross2 : ∑ i, ∑ j, (X_opt - X₀) i j * D i j =
      -(σ_X ^ 2 / σ_ε ^ 2) * ⟪S, D.toEuclideanLin β⟫_ℝ := by
    have hdiff : X_opt - X₀ = -(σ_X ^ 2 / σ_ε ^ 2) • Matrix.vecMulVec S.ofLp β.ofLp := by
      dsimp [X_opt]; rw [klOptCovariate_def, sub_sub_cancel_left, neg_smul]
    rw [hdiff]
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    congr 1; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmulv : ((Matrix.toEuclideanLin D) β).ofLp i = ∑ j, D i j * β.ofLp j := rfl
    rw [RCLike.inner_apply, conj_trivial, hmulv]; simp only [mul_comm (β.ofLp _)]; ring
  rw [hS_eq, hY_sq, hF_sq, hcross1, hcross2]
  have hε2 : (0 : ℝ) < σ_ε ^ 2 := sq_pos_of_pos hε
  have hX2 : (0 : ℝ) < σ_X ^ 2 := sq_pos_of_pos hX
  have hrew : (‖S‖ ^ 2 + 2 * ⟪S, D.toEuclideanLin β⟫_ℝ +
        ‖(colProj W₀ * D).toEuclideanLin β‖ ^ 2) / (2 * σ_ε ^ 2) +
      (‖X_opt - X₀‖ ^ 2 + 2 * (-(σ_X ^ 2 / σ_ε ^ 2) * ⟪S, D.toEuclideanLin β⟫_ℝ) +
        ‖D‖ ^ 2) / (2 * σ_X ^ 2) =
      ‖S‖ ^ 2 / (2 * σ_ε ^ 2) + ‖X_opt - X₀‖ ^ 2 / (2 * σ_X ^ 2) +
        ‖(colProj W₀ * D).toEuclideanLin β‖ ^ 2 / (2 * σ_ε ^ 2) +
        ‖D‖ ^ 2 / (2 * σ_X ^ 2) := by field_simp [hε2.ne', hX2.ne']; ring
  rw [hrew]
  have hnn1 : 0 ≤ ‖(colProj W₀ * D).toEuclideanLin β‖ ^ 2 / (2 * σ_ε ^ 2) := by positivity
  have hnn2 : 0 ≤ ‖D‖ ^ 2 / (2 * σ_X ^ 2) := by positivity
  linarith

/-- If $\beta \in \mathrm{Col}(D_X.V)$ where $D_X$ is a rank-$k$ compact SVD of $X_0$, then
$\mathrm{klOptCovariate}\; X_0\; W_0\; \beta\; \sigma_\varepsilon\; \sigma_X$ has rank $\le k$. -/
theorem klOptCovariate_rank_le_of_mem_col_V {n p q k : ℕ} {X₀ : Matrix (Fin n) (Fin p) ℝ}
    {DX : Matrix.CompactSVD n p k} (hDX : IsRankCompactSVD DX X₀)
    (W₀ : Matrix (Fin n) (Fin q) ℝ) {v : EuclideanSpace ℝ (Fin k)} (σ_ε σ_X : ℝ) :
    (klOptCovariate X₀ W₀ (DX.V.toEuclideanLin v) σ_ε σ_X).rank ≤ k := by
  set β := DX.V.toEuclideanLin v
  set S := klOptSignal X₀ W₀ β σ_ε σ_X
  have hfac : klOptCovariate X₀ W₀ β σ_ε σ_X =
      (DX.U * Matrix.diagonal DX.s - (σ_X ^ 2 / σ_ε ^ 2) • Matrix.vecMulVec S.ofLp v.ofLp) *
        DX.Vᵀ := by
    rw [klOptCovariate_def, Matrix.sub_mul]
    nth_rw 1 [hDX.eq_eval]
    rw [Matrix.CompactSVD.eval_def]
    congr 1; rw [Matrix.smul_mul]; congr 1; ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have hβj : β.ofLp j = ∑ l : Fin k, DX.V j l * v.ofLp l := rfl
    rw [hβj, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfac]
  exact (Matrix.rank_mul_le_right _ _).trans (by simpa using Matrix.rank_le_height DX.Vᵀ)

end Papers.arxiv_2512_22697
