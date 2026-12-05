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

public import Papers.arxiv_2507_06552.PTLULowerBounds

/-!
# Empirical PTLU Lower Bounds and Theorem 4 Counterexamples

This module formalizes Section 5.1 and Appendix G of Dong, Liu, and Mao (`arXiv:2507.06552v1`)
under standard Lean axioms: the McDiarmid/Hoeffding empirical-vs-population PTLU concentration
bound (`thm:finite to infinite wrt xt and q`), the repaired single-target Theorem 4 lower bounds,
and explicit counterexamples refuting both the untruncated $k = 2$ square and multi-target
independence.

## Main declarations

- `sourceOnlyJointWeight`, `sourceOnlyMarginalWeight`, `sourceOnlyWeight`, `sourceOnlyPosterior`:
  source-only posterior factoring out target samples when `π.targetDist` is constant across `α`.
- `posteriorClassifier_eq_sourceOnlyPosterior_of_targetDist_eq`: a.s. factorization identity
  under `∀ a, π.targetDist a = q`.
- `prob_sampleWiseRisk_ge_eptlu_sub_t_sub_one_div_log`,
  `prob_sampleWiseRisk_ge_max_eptlu_sub_t_sq_div_four_add_optimal_sq`: repaired Theorem 4
  (`thm:finite to infinite wrt xt and q`) for $k > 2$ and $k = 2$.
- `exists_thm4_literal_sq_fails_of_t_gt_eptlu`, `exists_thm4_multiTarget_counterexample`:
  explicit finite-domain counterexamples to literal Theorem 4.

## Source correspondence

- Section 5.1 (`sec/5EPTLU.tex:38-48`) and Appendix G (`sec/Apdx.tex:375-396`).

## Formalization Notes

- Literal Theorem 4 (`sec/5EPTLU.tex:38-48`) omits `max 0` before squaring when $k = 2$ and
  omits $\forall a, q_a = q$; both omissions are refuted explicitly.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2507_06552

variable {α X Y : Type*} {m n : ℕ}

/-! ### Theorem 4 (`thm:finite to infinite wrt xt and q`) and Counterexamples -/

/-- Source-only unnormalized joint weight $(p_a, f, {\bf x}_{\mathrm{s}}, {\bf y}_{\mathrm{s}})
\mapsto \pi_{PQF}(p_a, q_a, f)\, \mathbbm{1}\{{\bf y}_{\mathrm{s}} = f({\bf x}_{\mathrm{s}})\}\,
p_a^m({\bf x}_{\mathrm{s}})$. -/
def sourceOnlyJointWeight [DecidableEq Y] (π : UDAClass α X Y) (a : α) (f : X → Y)
    (xs : Fin m → X) (ys : Fin m → Y) : ℝ :=
  (π.prior (a, f)).toReal *
    (if ys = labelVec f xs then vecProb (π.sourceDist a) xs else 0)

/-- Definitional unfolding of `sourceOnlyJointWeight`. -/
theorem sourceOnlyJointWeight_def [DecidableEq Y] (π : UDAClass α X Y) (a : α) (f : X → Y)
    (xs : Fin m → X) (ys : Fin m → Y) :
    sourceOnlyJointWeight π a f xs ys = (π.prior (a, f)).toReal *
      (if ys = labelVec f xs then vecProb (π.sourceDist a) xs else 0) := by rfl

/-- `sourceOnlyJointWeight` is nonnegative. -/
theorem sourceOnlyJointWeight_nonneg [DecidableEq Y] (π : UDAClass α X Y) (a : α) (f : X → Y)
    (xs : Fin m → X) (ys : Fin m → Y) :
    0 ≤ sourceOnlyJointWeight π a f xs ys := by
  rw [sourceOnlyJointWeight_def]
  refine mul_nonneg ENNReal.toReal_nonneg ?_
  split_ifs
  · exact vecProb_nonneg (π.sourceDist a) xs
  · exact le_rfl

section SourceOnlyPosterior
variable [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Source-only marginal weight $\sum_{a, f} \text{sourceOnlyJointWeight}(\pi, a, f,
{\bf x}_{\mathrm{s}}, {\bf y}_{\mathrm{s}})$. -/
def sourceOnlyMarginalWeight (π : UDAClass α X Y) (xs : Fin m → X) (ys : Fin m → Y) : ℝ :=
  ∑ a : α, ∑ f : X → Y, sourceOnlyJointWeight π a f xs ys

/-- Definitional unfolding of `sourceOnlyMarginalWeight`. -/
theorem sourceOnlyMarginalWeight_def (π : UDAClass α X Y) (xs : Fin m → X) (ys : Fin m → Y) :
    sourceOnlyMarginalWeight π xs ys =
      ∑ a : α, ∑ f : X → Y, sourceOnlyJointWeight π a f xs ys := by rfl

/-- `sourceOnlyMarginalWeight` is nonnegative. -/
theorem sourceOnlyMarginalWeight_nonneg (π : UDAClass α X Y) (xs : Fin m → X)
    (ys : Fin m → Y) :
    0 ≤ sourceOnlyMarginalWeight π xs ys :=
  Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun f _ ↦
    sourceOnlyJointWeight_nonneg π a f xs ys

/-- Source-only posterior weight of classifier `f` given source sample `(xs, ys)`. -/
def sourceOnlyWeight (π : UDAClass α X Y) (xs : Fin m → X) (ys : Fin m → Y) (f : X → Y) : ℝ :=
  (∑ a : α, sourceOnlyJointWeight π a f xs ys) / sourceOnlyMarginalWeight π xs ys

/-- Definitional unfolding of `sourceOnlyWeight`. -/
theorem sourceOnlyWeight_def (π : UDAClass α X Y) (xs : Fin m → X) (ys : Fin m → Y)
    (f : X → Y) :
    sourceOnlyWeight π xs ys f =
      (∑ a : α, sourceOnlyJointWeight π a f xs ys) / sourceOnlyMarginalWeight π xs ys := by rfl

/-- `sourceOnlyWeight` is nonnegative. -/
theorem sourceOnlyWeight_nonneg (π : UDAClass α X Y) (xs : Fin m → X) (ys : Fin m → Y)
    (f : X → Y) :
    0 ≤ sourceOnlyWeight π xs ys f :=
  div_nonneg (Finset.sum_nonneg fun a _ ↦ sourceOnlyJointWeight_nonneg π a f xs ys)
    (sourceOnlyMarginalWeight_nonneg π xs ys)

/-- Source-only posterior weights sum to `1` when `0 < sourceOnlyMarginalWeight π xs ys`. -/
theorem sum_sourceOnlyWeight (π : UDAClass α X Y) {xs : Fin m → X} {ys : Fin m → Y}
    (hs : 0 < sourceOnlyMarginalWeight π xs ys) :
    ∑ f : X → Y, sourceOnlyWeight π xs ys f = 1 := by
  simp only [sourceOnlyWeight_def, ← Finset.sum_div]; rw [Finset.sum_comm]; exact div_self hs.ne'

/-- Source-only posterior classifier distribution given source sample `(xs, ys)` (matching
`posteriorClassifier` whenever `π.targetDist` is constant across `α` and `0 < vecProb q xt`). -/
def sourceOnlyPosterior [Nonempty Y] (π : UDAClass α X Y) (xs : Fin m → X)
    (ys : Fin m → Y) : PMF (X → Y) :=
  if hs : 0 < sourceOnlyMarginalWeight π xs ys then
    pmfOfRealWeights (sourceOnlyWeight π xs ys) (sourceOnlyWeight_nonneg π xs ys)
      (sum_sourceOnlyWeight π hs)
  else
    PMF.pure (fun _ ↦ Classical.arbitrary Y)

/-- Definitional unfolding of `sourceOnlyPosterior`. -/
theorem sourceOnlyPosterior_def [Nonempty Y] (π : UDAClass α X Y) (xs : Fin m → X)
    (ys : Fin m → Y) :
    sourceOnlyPosterior π xs ys =
      if hs : 0 < sourceOnlyMarginalWeight π xs ys then
        pmfOfRealWeights (sourceOnlyWeight π xs ys) (sourceOnlyWeight_nonneg π xs ys)
          (sum_sourceOnlyWeight π hs)
      else
        PMF.pure (fun _ ↦ Classical.arbitrary Y) := by rfl

/-- When `∀ a, π.targetDist a = q` and `0 < vecProb q xt`, `posteriorClassifier π (xs, xt, ys)`
equals `sourceOnlyPosterior π xs ys` independently of `xt`. -/
theorem posteriorClassifier_eq_sourceOnlyPosterior_of_targetDist_eq [Nonempty Y]
    (π : UDAClass α X Y) (q : PMF X) (hq : ∀ a : α, π.targetDist a = q)
    (xs : Fin m → X) {xt : Fin n → X} (hxt : 0 < vecProb q xt) (ys : Fin m → Y) :
    posteriorClassifier π (xs, xt, ys) = sourceOnlyPosterior π xs ys := by
  have hjw : ∀ (a : α) (f : X → Y),
      jointSampleWeight π a f (xs, xt, ys) =
        vecProb q xt * sourceOnlyJointWeight π a f xs ys := fun a f ↦ by
    rw [jointSampleWeight_def, sourceOnlyJointWeight_def, sampleProb_def, hq a]; dsimp only
    by_cases hlbl : ys = labelVec f xs
    · simp only [hlbl, ite_true]; ring
    · simp [hlbl]
  have hm : sampleMarginalWeight π (xs, xt, ys) =
      vecProb q xt * sourceOnlyMarginalWeight π xs ys := by
    rw [sampleMarginalWeight_def, sourceOnlyMarginalWeight_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ ↦ hjw a f
  by_cases hs : 0 < sourceOnlyMarginalWeight π xs ys
  · have hm_pos : 0 < sampleMarginalWeight π (xs, xt, ys) := hm ▸ mul_pos hxt hs
    ext f
    rw [← ENNReal.toReal_eq_toReal_iff' ((posteriorClassifier π _).apply_ne_top f)
        ((sourceOnlyPosterior π xs ys).apply_ne_top f),
      posteriorClassifier_toReal_of_pos π hm_pos, sourceOnlyPosterior_def, dite_eq_left hs,
      pmfOfRealWeights_toReal, posteriorWeight_def, sourceOnlyWeight_def, hm]
    simp_rw [hjw, ← Finset.mul_sum]; exact mul_div_mul_left _ _ hxt.ne'
  · have hm0 : ¬ 0 < sampleMarginalWeight π (xs, xt, ys) := by
      have hle : sourceOnlyMarginalWeight π xs ys = 0 :=
        le_antisymm (not_lt.mp hs) (sourceOnlyMarginalWeight_nonneg π xs ys)
      rw [hm, hle, mul_zero]; exact lt_irrefl 0
    rw [posteriorClassifier_def, sourceOnlyPosterior_def, dite_eq_right hm0, dite_eq_right hs]

end SourceOnlyPosterior

private lemma ae_vecProb_pos_pi [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (q : PMF X) (n : ℕ) :
    ∀ᵐ xt : Fin n → X ∂Measure.pi (fun _ : Fin n ↦ q.toMeasure), 0 < vecProb q xt := by
  let μ : Fin n → Measure X := fun _ ↦ q.toMeasure
  have hnull_coord : ∀ i : Fin n, Measure.pi μ {xt : Fin n → X | xt i ∉ q.support} = 0 := by
    intro i
    have hpre : {xt : Fin n → X | xt i ∉ q.support} =
        (fun xt : Fin n → X ↦ xt i) ⁻¹' (q.supportᶜ) := rfl
    rw [hpre, (measurePreserving_eval μ i).measure_preimage
        (Set.Finite.measurableSet (Set.toFinite _)).nullMeasurableSet,
      PMF.toMeasure_apply q (Set.Finite.measurableSet (Set.toFinite _))]
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    by_cases hx : x ∈ q.support
    · simp [hx]
    · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]
  have hsub : {xt : Fin n → X | ¬ 0 < vecProb q xt} ⊆
      ⋃ i : Fin n, {xt : Fin n → X | xt i ∉ q.support} := by
    intro xt hxt; rw [Set.mem_ofPred_eq, vecProb_pos_iff, not_forall] at hxt
    obtain ⟨i, hi⟩ := hxt; exact Set.mem_iUnion.mpr ⟨i, hi⟩
  exact ae_iff.mpr (measure_mono_null hsub (measure_iUnion_null hnull_coord))

section TheoremFour
variable [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
variable [MeasurableSpace X] [MeasurableSingletonClass X]

private lemma prob_eptlu_sub_ptlu_lt (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (π : UDAClass α X Y) (q : PMF X) (hq : ∀ a : α, π.targetDist a = q)
    (xs : Fin m → X) (ys : Fin m → Y) :
    1 - Real.exp (-2 * n * t ^ 2 / (Real.log (Fintype.card Y) / Real.log 2) ^ 2) ≤
      (Measure.pi (fun _ : Fin n ↦ q.toMeasure)).real
        {xt : Fin n → X | eptlu π (xs, xt, ys) - t ≤ ptlu π (xs, xt, ys) q} := by
  let μ : Fin n → Measure X := fun _ ↦ q.toMeasure
  let ρ₀ := sourceOnlyPosterior π xs ys
  let g : X → ℝ := fun x ↦ (n : ℝ)⁻¹ * shannonEntropyBits (aggregateClassifier ρ₀ x)
  let Φ : (Fin n → X) → ℝ := fun xt ↦ ∑ i : Fin n, g (xt i)
  let c : Fin n → ℝ := fun _ ↦ Real.log (Fintype.card Y) / (n * Real.log 2)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbd : HasBoundedDifferences Φ c := by
    refine hasBoundedDifferences_sum_coord fun i y y' ↦ ?_
    have hy0 := shannonEntropyBits_nonneg (aggregateClassifier ρ₀ y)
    have hy'0 := shannonEntropyBits_nonneg (aggregateClassifier ρ₀ y')
    have hyM := shannonEntropyBits_le_log_card (aggregateClassifier ρ₀ y)
    have hy'M := shannonEntropyBits_le_log_card (aggregateClassifier ρ₀ y')
    have hdiff : |shannonEntropyBits (aggregateClassifier ρ₀ y) -
        shannonEntropyBits (aggregateClassifier ρ₀ y')| ≤
        Real.log (Fintype.card Y) / Real.log 2 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc
      |g y - g y'| = (n : ℝ)⁻¹ * |shannonEntropyBits (aggregateClassifier ρ₀ y) -
          shannonEntropyBits (aggregateClassifier ρ₀ y')| := by
        dsimp [g]; rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      _ ≤ (n : ℝ)⁻¹ * (Real.log (Fintype.card Y) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hn_pos.le)
      _ = c i := by dsimp [c]; ring
  have hΦ_meas : Measurable Φ := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hmcd := hbd.measureReal_sub_integral_ge_le μ hΦ_meas ht.le
  have hsum_c : ∑ i : Fin n, c i ^ 2 = (Real.log (Fintype.card Y) / Real.log 2) ^ 2 / n := by
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne', hlog2_pos.ne']
  have hexp_eq : -2 * t ^ 2 / ∑ i : Fin n, c i ^ 2 =
      -2 * n * t ^ 2 / (Real.log (Fintype.card Y) / Real.log 2) ^ 2 := by
    rw [hsum_c]
    by_cases hlogY : Real.log (Fintype.card Y) = 0
    · simp [hlogY]
    · field_simp [hn_pos.ne', hlog2_pos.ne', hlogY]
  rw [hexp_eq] at hmcd
  let U₀ : ℝ := ∑ x : X, (q x).toReal * shannonEntropyBits (aggregateClassifier ρ₀ x)
  have hg_meas : Measurable g := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hInt : (∫ xt, Φ xt ∂Measure.pi μ) = U₀ := by
    change (∫ xt, ∑ i : Fin n, g (xt i) ∂Measure.pi μ) = U₀
    rw [integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
    have hcoord : ∀ i : Fin n, (∫ xt, g (xt i) ∂Measure.pi μ) = (n : ℝ)⁻¹ * U₀ := fun i ↦ by
      rw [integral_comp_eval hg_meas.aestronglyMeasurable]
      dsimp only [μ]
      rw [integral_fintype Integrable.of_finite]
      simp only [g, U₀, Finset.mul_sum, smul_eq_mul, Measure.real,
        PMF.toMeasure_apply_singleton q _ (measurableSet_singleton _)]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  rw [hInt] at hmcd
  have hS_meas : MeasurableSet {xt : Fin n → X | t ≤ Φ xt - U₀} := (Set.toFinite _).measurableSet
  have hcompl_prob :
      1 - Real.exp (-2 * n * t ^ 2 / (Real.log (Fintype.card Y) / Real.log 2) ^ 2) ≤
        (Measure.pi μ).real {xt : Fin n → X | Φ xt - t < U₀} := by
    have hcompl : {xt : Fin n → X | Φ xt - t < U₀} = {xt : Fin n → X | t ≤ Φ xt - U₀}ᶜ := by
      ext xt; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]; constructor <;>
        intro h <;> linarith
    rw [hcompl, Measure.real, measure_compl hS_meas (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
        ENNReal.one_ne_top,
      ENNReal.toReal_one]
    rw [Measure.real] at hmcd; linarith
  refine hcompl_prob.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [ae_vecProb_pos_pi q n] with xt hxt hlt
  have hpost := posteriorClassifier_eq_sourceOnlyPosterior_of_targetDist_eq π q hq xs hxt ys
  have hept : eptlu π (xs, xt, ys) = Φ xt := by rw [eptlu_def, hpost, Finset.mul_sum]
  have hptl : ptlu π (xs, xt, ys) q = U₀ := by rw [ptlu_def, hpost]
  change eptlu π (xs, xt, ys) - t ≤ ptlu π (xs, xt, ys) q
  rw [hept, hptl]; linarith

/-- Repaired Theorem 4 (`thm:finite to infinite wrt xt and q`), $k > 2$: for a single target
distribution `q` shared across $\alpha$ (`∀ a, π.targetDist a = q`), `0 < n`, `0 < t`, and any
source sample `(xs, ys)`, with `Measure.pi (fun _ : Fin n ↦ q.toMeasure)` probability at least
$1 - \exp(-2 n t^2 / (\log_2 |\mathcal{Y}|)^2)$,
$(\widetilde{U}(s_{m,n}) - t - 1) / \log_2(|\mathcal{Y}| - 1) \le
e(\mathscr{A}_{m,n}; s_{m,n}, q)$. -/
theorem prob_sampleWiseRisk_ge_eptlu_sub_t_sub_one_div_log (hcard : 3 ≤ Fintype.card Y)
    (hn : 0 < n) {t : ℝ} (ht : 0 < t) (π : UDAClass α X Y) (A : Learner X Y m n)
    (q : PMF X) (hq : ∀ a : α, π.targetDist a = q) (xs : Fin m → X) (ys : Fin m → Y) :
    1 - Real.exp (-2 * n * t ^ 2 / (Real.log (Fintype.card Y) / Real.log 2) ^ 2) ≤
      (Measure.pi (fun _ : Fin n ↦ q.toMeasure)).real
        {xt : Fin n → X |
          (eptlu π (xs, xt, ys) - t - 1) / (Real.log (Fintype.card Y - 1 : ℝ) / Real.log 2) ≤
            sampleWiseRisk π A (xs, xt, ys) q} := by
  refine (prob_eptlu_sub_ptlu_lt hn ht π q hq xs ys).trans (measureReal_mono ?_)
  intro xt hxt; rw [Set.mem_ofPred_eq] at hxt ⊢
  have hc : (3 : ℝ) ≤ Fintype.card Y := by exact_mod_cast hcard
  have hden : 0 < Real.log (Fintype.card Y - 1 : ℝ) / Real.log 2 :=
    div_pos (Real.log_pos (by linarith)) (Real.log_pos one_lt_two)
  exact le_trans (div_le_div_of_nonneg_right (sub_le_sub_right hxt 1) hden.le)
    (sampleWiseRisk_ge_ptlu_sub_one_div_log hcard π A (xs, xt, ys) q)

/-- Repaired Theorem 4 (`thm:finite to infinite wrt xt and q`), $k = 2$: for a single target
distribution `q` shared across $\alpha$ (`∀ a, π.targetDist a = q`), `0 < n`, `0 < t`, and any
source sample `(xs, ys)`, with `Measure.pi (fun _ : Fin n ↦ q.toMeasure)` probability at least
$1 - \exp(-2 n t^2 / (\log_2 2)^2)$,
$\max(0, \widetilde{U}(s_{m,n}) - t)^2 / 4 + e^*(s_{m,n}, q)^2 \le
e(\mathscr{A}_{m,n}; s_{m,n}, q)$. -/
theorem prob_sampleWiseRisk_ge_max_eptlu_sub_t_sq_div_four_add_optimal_sq
    (hcard : Fintype.card Y = 2) (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (π : UDAClass α X Y) (A : Learner X Y m n) (q : PMF X)
    (hq : ∀ a : α, π.targetDist a = q) (xs : Fin m → X) (ys : Fin m → Y) :
    1 - Real.exp (-2 * n * t ^ 2 / (Real.log (Fintype.card Y) / Real.log 2) ^ 2) ≤
      (Measure.pi (fun _ : Fin n ↦ q.toMeasure)).real
        {xt : Fin n → X |
          (max 0 (eptlu π (xs, xt, ys) - t)) ^ 2 / 4 +
              (optimalSampleWiseRisk π (xs, xt, ys) q) ^ 2 ≤
            sampleWiseRisk π A (xs, xt, ys) q} := by
  refine (prob_eptlu_sub_ptlu_lt hn ht π q hq xs ys).trans (measureReal_mono ?_)
  intro xt hxt; rw [Set.mem_ofPred_eq] at hxt ⊢
  have hmax := max_le (ptlu_nonneg π (xs, xt, ys) q) hxt
  have hsq : (max 0 (eptlu π (xs, xt, ys) - t)) ^ 2 / 4 ≤ (ptlu π (xs, xt, ys) q) ^ 2 / 4 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_left 0 _) hmax 2) (by norm_num)
  exact le_trans (add_le_add hsq le_rfl)
    (sampleWiseRisk_ge_ptlu_sq_div_four_add_optimal_sq hcard π A (xs, xt, ys) q)

end TheoremFour

/-! #### Counterexample 4a: Missing `max 0` in Theorem 4 ($k = 2$) -/

/-- Counterexample showing that omitting `max 0` in Theorem 4 (`sec/5EPTLU.tex:44`) fails even for
a deterministic single-instance UDA class when $t > \widetilde{U}(s_{m,n})$: here
$(\widetilde{U}(s) - t)^2 / 4 + e^*(s, q)^2 = 1/4 > 0 = e(\mathscr{A}^*; s, q)$ with
probability `1`. -/
theorem exists_thm4_literal_sq_fails_of_t_gt_eptlu :
    ∃ (π : UDAClass Unit Unit (Fin 2)) (f₀ : Unit → Fin 2) (t : ℝ),
      0 < t ∧ (π.prior ((), f₀)).toReal = 1 ∧
      (∀ s : UDASample Unit (Fin 2) 1 1,
        0 < sampleProb (π.sourceDist ()) (π.targetDist ()) f₀ s →
          (eptlu π s - t) ^ 2 / 4 + (optimalSampleWiseRisk π s (π.targetDist ())) ^ 2 = 1 / 4 ∧
          sampleWiseRisk π (optimalLearner π) s (π.targetDist ()) = 0) ∧
      ∀ (xs : Fin 1 → Unit) (ys : Fin 1 → Fin 2), ys = labelVec f₀ xs →
        (Measure.pi (fun _ : Fin 1 ↦ (π.targetDist ()).toMeasure)).real
          {xt : Fin 1 → Unit |
            (eptlu π (xs, xt, ys) - t) ^ 2 / 4 +
                (optimalSampleWiseRisk π (xs, xt, ys) (π.targetDist ())) ^ 2 ≤
              sampleWiseRisk π (optimalLearner π) (xs, xt, ys) (π.targetDist ())} = 0 := by
  let f₀ : Unit → Fin 2 := fun _ ↦ 0
  let π : UDAClass Unit Unit (Fin 2) :=
    { sourceDist := fun _ ↦ PMF.pure (), targetDist := fun _ ↦ PMF.pure ()
      prior := PMF.pure ((), f₀) }
  have hpost : ∀ (s : UDASample Unit (Fin 2) 1 1), s.2.2 = (fun _ ↦ 0) →
      posteriorClassifier π s = PMF.pure f₀ := fun s hys ↦ by
    have hlbl : s.2.2 = labelVec f₀ s.1 := by funext i; simp [hys, labelVec_apply, f₀]
    have hsprob : sampleProb (π.sourceDist ()) (π.targetDist ()) f₀ s = 1 := by
      simp [π, sampleProb_def, hlbl, vecProb_def]
    have hm : sampleMarginalWeight π s = 1 := by
      rw [sampleMarginalWeight_def, Finset.univ_unique, Finset.sum_singleton]
      simp_rw [jointSampleWeight_def]
      rw [Finset.sum_eq_single f₀ (fun g _ hg ↦ by
          simp [π, PMF.pure_apply,
            show ((), g) ≠ ((), f₀) from fun h ↦ hg (congr_arg Prod.snd h)])
        (fun h ↦ (h (Finset.mem_univ f₀)).elim)]
      simp [π, hsprob]
    ext f; rw [← ENNReal.toReal_eq_toReal_iff' ((posteriorClassifier π s).apply_ne_top f)
        ((PMF.pure f₀).apply_ne_top f),
      posteriorClassifier_toReal_of_pos π (by rw [hm]; norm_num), posteriorWeight_def, hm,
      div_one, Finset.univ_unique, Finset.sum_singleton, jointSampleWeight_def]
    by_cases hf : f = f₀
    · subst hf; simp [π, hsprob]
    · simp [π, PMF.pure_apply, show ((), f) ≠ ((), f₀) from fun h ↦ hf (congr_arg Prod.snd h), hf]
  have heval : ∀ (s : UDASample Unit (Fin 2) 1 1), s.2.2 = (fun _ ↦ 0) →
      eptlu π s = 0 ∧ optimalSampleWiseRisk π s (π.targetDist ()) = 0 := fun s hys ↦ by
    have hagg : aggregateClassifier (posteriorClassifier π s) () = PMF.pure 0 := by
      rw [aggregateClassifier_apply, hpost s hys, PMF.pure_map]
    refine ⟨?_, ?_⟩
    · rw [eptlu_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul,
        show s.2.1 0 = () from rfl, hagg, shannonEntropyBits_def,
        InformationTheory.pmfShannonEntropyReal_def, Fin.sum_univ_two]; simp
    · rw [optimalSampleWiseRisk_eq, Finset.univ_unique, Finset.sum_singleton]
      have hsup : Finset.univ.sup' Finset.univ_nonempty
          (fun y : Fin 2 ↦ (aggregateClassifier (posteriorClassifier π s) () y).toReal) = 1 := by
        rw [hagg]; exact le_antisymm (Finset.sup'_le _ _ fun y _ ↦ by fin_cases y <;> simp)
          (le_trans (by simp) (Finset.le_sup' (fun y : Fin 2 ↦ (PMF.pure (0 : Fin 2) y).toReal)
            (Finset.mem_univ 0)))
      rw [hsup]; simp [π]
  refine ⟨π, f₀, 1, by norm_num, by simp [π], fun s hs ↦ ?_, fun xs ys hys ↦ ?_⟩
  · have hlbl : s.2.2 = labelVec f₀ s.1 := by
      by_contra hne; rw [sampleProb_eq_zero_of_ne _ _ _ _ hne] at hs; exact lt_irrefl 0 hs
    obtain ⟨hept, hopt⟩ := heval s (by funext i; rw [hlbl, labelVec_apply])
    have hopt' := hopt; rw [optimalSampleWiseRisk_def] at hopt'; rw [hept, hopt, hopt']; norm_num
  · have hys0 : ys = (fun _ ↦ 0) := by funext i; rw [hys, labelVec_apply]
    have hempty : {xt : Fin 1 → Unit |
        (eptlu π (xs, xt, ys) - 1) ^ 2 / 4 +
            (optimalSampleWiseRisk π (xs, xt, ys) (π.targetDist ())) ^ 2 ≤
          sampleWiseRisk π (optimalLearner π) (xs, xt, ys) (π.targetDist ())} = ∅ := by
      ext xt; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      obtain ⟨hept, hopt⟩ := heval (xs, xt, ys) hys0
      have hopt' := hopt; rw [optimalSampleWiseRisk_def] at hopt'
      rw [hept, hopt, hopt']; norm_num
    simp [hempty]

/-! #### Counterexample 4b: Multi-Target Breakdown of Theorem 4 -/

private def mtF0 : Fin 13 → Fin 2 := fun _ ↦ 0
private def mtF (i : Fin 12) : Fin 13 → Fin 2 := fun x ↦ if x = i.succ then 1 else 0

private lemma mtF0_ne_mtF (i : Fin 12) : mtF0 ≠ mtF i := fun h ↦ by
  have h1 := congr_fun h i.succ; simp [mtF0, mtF] at h1

private def mtTargetNoneW : Fin 13 → ℝ := fun x ↦ if x = 0 then 0 else (1 : ℝ) / 12

private def mtTargetNone : PMF (Fin 13) :=
  pmfOfRealWeights mtTargetNoneW (fun x ↦ by dsimp [mtTargetNoneW]; split_ifs <;> norm_num) (by
    rw [Fin.sum_univ_succ]; simp only [mtTargetNoneW, ite_true, zero_add]
    simp_rw [show ∀ i : Fin 12, (if i.succ = (0 : Fin 13) then (0 : ℝ) else 1 / 12) = 1 / 12 from
      fun i ↦ by simp [Fin.succ_ne_zero], Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num)

private def mtPriorW (p : Option (Fin 12) × (Fin 13 → Fin 2)) : ℝ :=
  match p.1 with
  | none => if p.2 = mtF0 then 1 / 5 else 0
  | some i => if p.2 = mtF0 ∨ p.2 = mtF i then 1 / 30 else 0

private lemma mtPriorW_some_split (i : Fin 12) (f : Fin 13 → Fin 2) :
    mtPriorW (some i, f) =
      (if f = mtF0 then (1 / 30 : ℝ) else 0) + (if f = mtF i then (1 / 30 : ℝ) else 0) := by
  dsimp [mtPriorW]
  by_cases h0 : f = mtF0
  · subst h0; simp [mtF0_ne_mtF i]
  · by_cases hi : f = mtF i
    · subst hi; simp [Ne.symm (mtF0_ne_mtF i)]
    · simp [h0, hi]

private lemma mtPriorW_nonneg (p : Option (Fin 12) × (Fin 13 → Fin 2)) : 0 ≤ mtPriorW p := by
  rcases p with ⟨a, f⟩; cases a <;> dsimp [mtPriorW] <;> split_ifs <;> norm_num

private lemma sum_mtPriorW : ∑ p : Option (Fin 12) × (Fin 13 → Fin 2), mtPriorW p = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  have hnone : ∑ f : Fin 13 → Fin 2, mtPriorW (none, f) = 1 / 5 := by simp [mtPriorW]
  have hsome : ∀ i : Fin 12, ∑ f : Fin 13 → Fin 2, mtPriorW (some i, f) = 1 / 15 := fun i ↦ by
    simp_rw [mtPriorW_some_split i, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]; norm_num
  rw [hnone]; simp_rw [hsome, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num

private def mtUDAClass : UDAClass (Option (Fin 12)) (Fin 13) (Fin 2) where
  sourceDist := fun _ ↦ PMF.pure 0
  targetDist := fun a ↦ match a with | none => mtTargetNone | some i => PMF.pure i.succ
  prior := pmfOfRealWeights mtPriorW mtPriorW_nonneg sum_mtPriorW

private def mtSample (j : Fin 12) : UDASample (Fin 13) (Fin 2) 1 1 :=
  (fun _ ↦ 0, fun _ ↦ j.succ, fun _ ↦ 0)

private lemma mt_sampleProb_none (f : Fin 13 → Fin 2) (j : Fin 12) (hf0 : f 0 = 0) :
    sampleProb (mtUDAClass.sourceDist none) (mtUDAClass.targetDist none) f (mtSample j) =
      1 / 12 := by
  have hlbl : (mtSample j).2.2 = labelVec f (mtSample j).1 := by
    funext k; rw [Subsingleton.elim k 0, labelVec_apply]; exact hf0.symm
  simp only [sampleProb_def, hlbl, ↓reduceIte, vecProb_def, Fin.prod_univ_one]
  change ((PMF.pure (0 : Fin 13)) 0).toReal * (mtTargetNone j.succ).toReal = 1 / 12
  rw [mtTargetNone, pmfOfRealWeights_toReal]; simp [mtTargetNoneW, Fin.succ_ne_zero]

private lemma mt_sampleProb_some (i j : Fin 12) (f : Fin 13 → Fin 2) (hf0 : f 0 = 0) :
    sampleProb (mtUDAClass.sourceDist (some i)) (mtUDAClass.targetDist (some i)) f (mtSample j) =
      if i = j then 1 else 0 := by
  have hlbl : (mtSample j).2.2 = labelVec f (mtSample j).1 := by
    funext k; rw [Subsingleton.elim k 0, labelVec_apply]; exact hf0.symm
  simp only [sampleProb_def, hlbl, ↓reduceIte, vecProb_def, Fin.prod_univ_one]
  change ((PMF.pure (0 : Fin 13)) 0).toReal * ((PMF.pure i.succ) j.succ).toReal = _
  simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  by_cases hij : i = j
  · subst hij; simp
  · simp [PMF.pure_apply, show j.succ ≠ i.succ from fun h ↦ hij (Fin.succ_inj.mp h).symm, hij]

private lemma mt_posterior_apply (j : Fin 12) (f : Fin 13 → Fin 2) :
    (posteriorClassifier mtUDAClass (mtSample j) f).toReal =
      (if f = mtF0 then (3 / 5 : ℝ) else 0) + (if f = mtF j then 2 / 5 else 0) := by
  have hjw_none : ∀ g : Fin 13 → Fin 2,
      jointSampleWeight mtUDAClass none g (mtSample j) =
        if g = mtF0 then (1 / 60 : ℝ) else 0 := fun g ↦ by
    rw [jointSampleWeight_def]
    by_cases hg : g = mtF0
    · subst hg; rw [mt_sampleProb_none mtF0 j rfl]
      rw [mtUDAClass, pmfOfRealWeights_toReal]; simp [mtPriorW]; norm_num
    · rw [mtUDAClass, pmfOfRealWeights_toReal]; simp [mtPriorW, hg]
  have hjw_some : ∀ (i : Fin 12) (g : Fin 13 → Fin 2),
      jointSampleWeight mtUDAClass (some i) g (mtSample j) =
        if i = j then (if g = mtF0 then (1 / 30 : ℝ) else 0) +
          (if g = mtF j then (1 / 30 : ℝ) else 0) else 0 := fun i g ↦ by
    rw [jointSampleWeight_def]
    by_cases h0 : g = mtF0
    · subst h0; rw [mt_sampleProb_some i j mtF0 rfl]
      rw [mtUDAClass, pmfOfRealWeights_toReal, mtPriorW_some_split]
      by_cases hij : i = j
      · subst hij; simp [mtF0_ne_mtF i]
      · simp [hij]
    · by_cases hi : g = mtF i
      · subst hi; rw [mt_sampleProb_some i j (mtF i) (by simp [mtF, (Fin.succ_ne_zero i).symm])]
        rw [mtUDAClass, pmfOfRealWeights_toReal, mtPriorW_some_split]
        by_cases hij : i = j
        · subst hij; simp [h0]
        · simp [hij]
      · rw [mtUDAClass, pmfOfRealWeights_toReal, mtPriorW_some_split]
        by_cases hij : i = j
        · subst hij; simp [h0, hi]
        · simp [h0, hi, hij]
  have hm : sampleMarginalWeight mtUDAClass (mtSample j) = 1 / 12 := by
    rw [sampleMarginalWeight_def, Fintype.sum_option]; simp_rw [hjw_none, hjw_some]
    have hsome_sum : ∀ i : Fin 12,
        (∑ g : Fin 13 → Fin 2,
          if i = j then (if g = mtF0 then (1 / 30 : ℝ) else 0) +
            (if g = mtF j then (1 / 30 : ℝ) else 0) else 0) =
          if i = j then 1 / 15 else 0 := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp_rw [ite_true, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp; norm_num
      · simp [hij]
    simp_rw [hsome_sum, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ite_true]; norm_num
  rw [posteriorClassifier_toReal_of_pos mtUDAClass (by rw [hm]; norm_num), posteriorWeight_def,
    Fintype.sum_option]
  simp_rw [hjw_none, hjw_some, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ite_true, hm]
  by_cases h0 : f = mtF0
  · subst h0; simp [mtF0_ne_mtF j]; norm_num
  · by_cases hj : f = mtF j
    · subst hj; simp [Ne.symm (mtF0_ne_mtF j)]; norm_num
    · simp [h0, hj]

private lemma mt_agg_apply (j : Fin 12) (x : Fin 13) (y : Fin 2) :
    (aggregateClassifier (posteriorClassifier mtUDAClass (mtSample j)) x y).toReal =
      if x = j.succ then (if y = 0 then (3 / 5 : ℝ) else 2 / 5)
      else (if y = 0 then (1 : ℝ) else 0) := by
  rw [aggregateClassifier_toReal_apply]; simp_rw [mt_posterior_apply]
  have hsplit : ∀ f : Fin 13 → Fin 2,
      (if f x = y then (if f = mtF0 then (3 / 5 : ℝ) else 0) +
        (if f = mtF j then 2 / 5 else 0) else 0) =
      (if f = mtF0 then (if mtF0 x = y then (3 / 5 : ℝ) else 0) else 0) +
        (if f = mtF j then (if mtF j x = y then (2 / 5 : ℝ) else 0) else 0) := fun f ↦ by
    by_cases h0 : f = mtF0
    · subst h0; simp [mtF0_ne_mtF j]
    · by_cases hj : f = mtF j
      · subst hj; simp [h0]
      · simp [h0, hj]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hxj : x = j.succ
  · subst hxj; fin_cases y <;> simp [mtF0, mtF]
  · fin_cases y <;> simp [mtF0, mtF, hxj]; norm_num

private lemma mt_eptlu_and_opt (j : Fin 12) :
    eptlu mtUDAClass (mtSample j) = binEntropyBits (2 / 5) ∧
      optimalSampleWiseRisk mtUDAClass (mtSample j) mtTargetNone = 1 / 30 := by
  have hept : eptlu mtUDAClass (mtSample j) = binEntropyBits (2 / 5) := by
    rw [eptlu_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, shannonEntropyBits_def,
      InformationTheory.pmfShannonEntropyReal_def, Fin.sum_univ_two, binEntropyBits_def,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    change (Real.negMulLog (aggregateClassifier (posteriorClassifier mtUDAClass (mtSample j))
        j.succ 0).toReal +
      Real.negMulLog (aggregateClassifier (posteriorClassifier mtUDAClass (mtSample j))
        j.succ 1).toReal) / Real.log 2 = _
    rw [mt_agg_apply j j.succ 0, mt_agg_apply j j.succ 1]
    simp only [ite_true, Fin.isValue, one_ne_zero, ite_false]
    rw [show (1 - (2 / 5 : ℝ)) = 3 / 5 by norm_num, add_comm]
  have hsup_j : Finset.univ.sup' Finset.univ_nonempty (fun y : Fin 2 ↦
      (aggregateClassifier (posteriorClassifier mtUDAClass (mtSample j)) j.succ y).toReal) =
      3 / 5 := by
    refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ by
      rw [mt_agg_apply]; fin_cases y <;> simp; norm_num) ?_
    have h0 : (aggregateClassifier (posteriorClassifier mtUDAClass (mtSample j)) j.succ 0).toReal
        = 3 / 5 := by rw [mt_agg_apply]; simp
    exact le_trans h0.symm.le (Finset.le_sup' (fun y : Fin 2 ↦
      (aggregateClassifier (posteriorClassifier mtUDAClass (mtSample j)) j.succ y).toReal)
      (Finset.mem_univ 0))
  have hsup_ne : ∀ i : Fin 12, i ≠ j →
      Finset.univ.sup' Finset.univ_nonempty (fun y : Fin 2 ↦
        (aggregateClassifier (posteriorClassifier mtUDAClass (mtSample j)) i.succ y).toReal) =
        1 := fun i hij ↦ by
    have hne : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_inj.mp h)
    refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ by
      rw [mt_agg_apply, ite_eq_right hne]; split_ifs <;> norm_num) ?_
    have h0 : (aggregateClassifier (posteriorClassifier mtUDAClass (mtSample j)) i.succ 0).toReal
        = 1 := by rw [mt_agg_apply, ite_eq_right hne]; simp
    exact le_trans h0.symm.le (Finset.le_sup' (fun y : Fin 2 ↦
      (aggregateClassifier (posteriorClassifier mtUDAClass (mtSample j)) i.succ y).toReal)
      (Finset.mem_univ 0))
  have hopt : optimalSampleWiseRisk mtUDAClass (mtSample j) mtTargetNone = 1 / 30 := by
    rw [optimalSampleWiseRisk_eq, Fin.sum_univ_succ]
    have h0 : (mtTargetNone 0).toReal = 0 := by
      rw [mtTargetNone, pmfOfRealWeights_toReal]; simp [mtTargetNoneW]
    have hi : ∀ i : Fin 12, (mtTargetNone i.succ).toReal = 1 / 12 := fun i ↦ by
      rw [mtTargetNone, pmfOfRealWeights_toReal]; simp [mtTargetNoneW, Fin.succ_ne_zero]
    simp_rw [h0, zero_mul, zero_add, hi, ← Finset.mul_sum]
    have hsum : (∑ i : Fin 12, Finset.univ.sup' Finset.univ_nonempty (fun y : Fin 2 ↦
        (aggregateClassifier (posteriorClassifier mtUDAClass (mtSample j)) i.succ y).toReal)) =
        (3 / 5 : ℝ) + 11 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hsup_j]
      rw [Finset.sum_congr rfl fun i hi ↦ hsup_ne i (Finset.ne_of_mem_erase hi)]
      simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
    rw [hsum]; norm_num
  exact ⟨hept, hopt⟩

private lemma nine_tenths_lt_binEntropyBits_two_fifths :
    (9 / 10 : ℝ) < binEntropyBits (2 / 5) := by
  rw [binEntropyBits_def, lt_div_iff₀ (Real.log_pos one_lt_two)]
  have hlog : Real.log ((2 : ℝ) ^ 9) < Real.log ((5 / 2 : ℝ) ^ 4 * (5 / 3) ^ 6) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at hlog
  have hbin : Real.binEntropy (2 / 5 : ℝ) =
      (2 / 5) * Real.log (5 / 2) + (3 / 5) * Real.log (5 / 3) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    rw [show (1 - (2 / 5 : ℝ)) = 3 / 5 by norm_num,
      show Real.log (2 / 5 : ℝ) = -Real.log (5 / 2) by rw [← Real.log_inv]; norm_num,
      show Real.log (3 / 5 : ℝ) = -Real.log (5 / 3) by rw [← Real.log_inv]; norm_num]; ring
  linarith

/-- Multi-target counterexample refuting literal Theorem 4 (`sec/5EPTLU.tex:38-48`) when target
distributions vary across $\alpha$: for every target `xt` in the support of $q_{\mathrm{none}}$
(`Measure.pi` probability `1`), the literal binary lower bound strictly exceeds the optimal
sample-wise risk. -/
theorem exists_thm4_multiTarget_counterexample :
    ∃ (π : UDAClass (Option (Fin 12)) (Fin 13) (Fin 2)) (a₀ : Option (Fin 12))
      (f₀ : Fin 13 → Fin 2) (xs : Fin 1 → Fin 13) (ys : Fin 1 → Fin 2) (t : ℝ),
      0 < t ∧ 0 < (π.prior (a₀, f₀)).toReal ∧ ys = labelVec f₀ xs ∧
      (∀ xt : Fin 1 → Fin 13, 0 < vecProb (π.targetDist a₀) xt →
        0 < sampleProb (π.sourceDist a₀) (π.targetDist a₀) f₀ (xs, xt, ys) ∧
        sampleWiseRisk π (optimalLearner π) (xs, xt, ys) (π.targetDist a₀) <
          (max 0 (eptlu π (xs, xt, ys) - t)) ^ 2 / 4 +
            (optimalSampleWiseRisk π (xs, xt, ys) (π.targetDist a₀)) ^ 2) ∧
      (Measure.pi (fun _ : Fin 1 ↦ (π.targetDist a₀).toMeasure)).real
        {xt : Fin 1 → Fin 13 |
          (max 0 (eptlu π (xs, xt, ys) - t)) ^ 2 / 4 +
              (optimalSampleWiseRisk π (xs, xt, ys) (π.targetDist a₀)) ^ 2 ≤
            sampleWiseRisk π (optimalLearner π) (xs, xt, ys) (π.targetDist a₀)} = 0 ∧
      1 - Real.exp (-2 * (1 : ℕ) * t ^ 2 / (Real.log (Fintype.card (Fin 2)) / Real.log 2) ^ 2) <
        (Measure.pi (fun _ : Fin 1 ↦ (π.targetDist a₀).toMeasure)).real
          {xt : Fin 1 → Fin 13 |
            sampleWiseRisk π (optimalLearner π) (xs, xt, ys) (π.targetDist a₀) <
              (max 0 (eptlu π (xs, xt, ys) - t)) ^ 2 / 4 +
                (optimalSampleWiseRisk π (xs, xt, ys) (π.targetDist a₀)) ^ 2} := by
  let xs : Fin 1 → Fin 13 := fun _ ↦ 0
  let ys : Fin 1 → Fin 2 := labelVec mtF0 xs
  have hys0 : ys = (fun _ ↦ 0) := by funext i; dsimp only [ys]; rw [labelVec_apply]; rfl
  have hpt : ∀ xt : Fin 1 → Fin 13, 0 < vecProb (mtUDAClass.targetDist none) xt →
      0 < sampleProb (mtUDAClass.sourceDist none) (mtUDAClass.targetDist none) mtF0
        (xs, xt, ys) ∧
      sampleWiseRisk mtUDAClass (optimalLearner mtUDAClass) (xs, xt, ys)
          (mtUDAClass.targetDist none) <
        (max 0 (eptlu mtUDAClass (xs, xt, ys) - 1 / 2)) ^ 2 / 4 +
          (optimalSampleWiseRisk mtUDAClass (xs, xt, ys) (mtUDAClass.targetDist none)) ^ 2 := by
    intro xt hxt; rw [vecProb_pos_iff] at hxt
    have h0 := hxt 0; change xt 0 ∈ mtTargetNone.support at h0
    rw [mem_support_iff_toReal_pos, mtTargetNone, pmfOfRealWeights_toReal] at h0
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr
      (show xt 0 ≠ 0 from fun hz ↦ by simp [mtTargetNoneW, hz] at h0)
    have hxt_eq : xt = fun _ ↦ j.succ := by funext i; rw [Subsingleton.elim i 0, hj]
    have hs_eq : (xs, xt, ys) = mtSample j := by ext <;> simp [xs, hxt_eq, hys0, mtSample]
    rw [hs_eq]; obtain ⟨hept, hopt⟩ := mt_eptlu_and_opt j
    refine ⟨by rw [mt_sampleProb_none mtF0 j rfl]; norm_num, ?_⟩
    change sampleWiseRisk mtUDAClass (optimalLearner mtUDAClass) (mtSample j) mtTargetNone < _
    rw [← optimalSampleWiseRisk_def, hept, hopt]
    have hbin := nine_tenths_lt_binEntropyBits_two_fifths
    have hmax : (4 / 10 : ℝ) < max 0 (binEntropyBits (2 / 5) - 1 / 2) :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    nlinarith
  let μπ := Measure.pi (fun _ : Fin 1 ↦ (mtUDAClass.targetDist none).toMeasure)
  let E : Set (Fin 1 → Fin 13) :=
    {xt | sampleWiseRisk mtUDAClass (optimalLearner mtUDAClass) (xs, xt, ys)
        (mtUDAClass.targetDist none) <
      (max 0 (eptlu mtUDAClass (xs, xt, ys) - 1 / 2)) ^ 2 / 4 +
        (optimalSampleWiseRisk mtUDAClass (xs, xt, ys) (mtUDAClass.targetDist none)) ^ 2}
  have hE : μπ.real E = 1 := by
    refine le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) ?_
    conv_lhs => rw [← probReal_univ (μ := μπ)]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_vecProb_pos_pi (mtUDAClass.targetDist none) 1] with xt hxt _
    exact (hpt xt hxt).2
  have hEc : μπ.real (Eᶜ) = 0 := by
    rw [Measure.real, measure_compl (Set.Finite.measurableSet (Set.toFinite _))
        (measure_ne_top μπ _), measure_univ,
      ENNReal.toReal_sub_of_le ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
        ENNReal.one_ne_top, ENNReal.toReal_one]
    rw [Measure.real] at hE; linarith
  have hset : {xt : Fin 1 → Fin 13 |
      (max 0 (eptlu mtUDAClass (xs, xt, ys) - 1 / 2)) ^ 2 / 4 +
          (optimalSampleWiseRisk mtUDAClass (xs, xt, ys) (mtUDAClass.targetDist none)) ^ 2 ≤
        sampleWiseRisk mtUDAClass (optimalLearner mtUDAClass) (xs, xt, ys)
          (mtUDAClass.targetDist none)} = Eᶜ := by ext xt; simp [E, not_lt]
  refine ⟨mtUDAClass, none, mtF0, xs, ys, 1 / 2, by norm_num, ?_, rfl, hpt, hset ▸ hEc, ?_⟩
  · rw [mtUDAClass, pmfOfRealWeights_toReal]; norm_num [mtPriorW]
  · rw [hE, Fintype.card_fin, show ((2 : ℕ) : ℝ) = 2 by norm_num,
      div_self (Real.log_pos one_lt_two).ne', one_pow, div_one]
    linarith [Real.exp_pos (-2 * ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2)]

end Papers.arxiv_2507_06552

end
