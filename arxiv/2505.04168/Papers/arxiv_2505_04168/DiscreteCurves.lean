module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Warren, Anton Afanassiev, Forest
   Kobayashi, Young-Heon Kim, Geoffrey Schiebinger, "Principal Curves In Metric Spaces And The
   Space Of Probability Measures", arXiv:2505.04168, https://arxiv.org/abs/2505.04168v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Papers.arxiv_2505_04168.PrincipalCurves

/-! # Discrete Principal Curves and Discrete-to-Continuum Consistency
Section 2.1 & Appendix C.1 (`arXiv:2505.04168`, `main.tex:679-980`, `2737-2878`): discrete
objective `ppcDiscrete`, existence of discrete minimizers, Voronoi partition & empirical sum,
Algorithm 1 (`alg:coupled-lloyd`) descent & convergence, and `thm:discrete-to-continuum` under
standard Lean axioms. -/

public section
namespace Papers.arxiv_2505_04168
open MeasureTheory ProbabilityTheory Set Filter Function TauCeti TauCeti.Probability
open scoped NNReal ENNReal unitInterval Topology

section DiscreteObjective

/-- Discrete polygonal arc length of a sequence of `K + 1` knots (`main.tex:921-922`). -/
noncomputable def discreteLen {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) : ℝ :=
  ∑ k : Fin K, dist (knots k.castSucc) (knots k.succ)

theorem discreteLen_def {X : Type*} [PseudoMetricSpace X] {K : ℕ} :
    (discreteLen (X := X) (K := K)) =
      fun knots ↦ ∑ k : Fin K, dist (knots k.castSucc) (knots k.succ) := by
  rfl

@[simp] theorem discreteLen_apply {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) :
    discreteLen knots = ∑ k : Fin K, dist (knots k.castSucc) (knots k.succ) := by
  rfl

theorem discreteLen_nonneg {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) : 0 ≤ discreteLen knots := by
  rw [discreteLen_apply]
  exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg

theorem discreteLen_zero {X : Type*} [PseudoMetricSpace X] (knots : Fin 1 → X) :
    discreteLen knots = 0 := by
  simp [discreteLen_apply]

theorem discreteLen_const {X : Type*} [PseudoMetricSpace X] {K : ℕ} (x : X) :
    discreteLen (fun _ : Fin (K + 1) ↦ x) = 0 := by
  simp [discreteLen_apply]

theorem discreteLen_comp_rev {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) : discreteLen (knots ∘ Fin.rev) = discreteLen knots := by
  rw [discreteLen_apply, discreteLen_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
  simp only [comp_apply, Fin.revPerm_apply, Fin.rev_castSucc, Fin.rev_succ]
  exact dist_comm _ _

@[fun_prop] theorem continuous_discreteLen {X : Type*} [PseudoMetricSpace X] {K : ℕ} :
    Continuous (discreteLen (X := X) (K := K)) := by
  simp_rw [discreteLen_def]
  exact continuous_finsetSum _ fun k _ ↦
    (continuous_apply k.castSucc).dist (continuous_apply k.succ)

/-- Discrete penalized principal curve objective `PPC^K(Λ)(knots)` (`main.tex:920-923`). -/
noncomputable def ppcDiscrete {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ} (knots : Fin (K + 1) → X) : ℝ :=
  ppcFitSet Λ (Set.range knots) + β * discreteLen knots

theorem ppcDiscrete_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ} :
    (ppcDiscrete Λ β (K := K)) =
      fun knots ↦ ppcFitSet Λ (Set.range knots) + β * discreteLen knots := by
  rfl

@[simp] theorem ppcDiscrete_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ} (knots : Fin (K + 1) → X) :
    ppcDiscrete Λ β knots = ppcFitSet Λ (Set.range knots) + β * discreteLen knots := by
  rfl

theorem ppcDiscrete_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) {β : ℝ} (hβ : 0 ≤ β) {K : ℕ}
    (knots : Fin (K + 1) → X) : 0 ≤ ppcDiscrete Λ β knots := by
  rw [ppcDiscrete_apply]
  exact add_nonneg (ppcFitSet_nonneg Λ _) (mul_nonneg hβ (discreteLen_nonneg knots))

theorem ppcDiscrete_const {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ} (x : X) :
    ppcDiscrete Λ β (fun _ : Fin (K + 1) ↦ x) = ppcFitSet Λ {x} := by
  rw [ppcDiscrete_apply, discreteLen_const, mul_zero, add_zero, Set.range_const]

theorem ppcDiscrete_le_diam_sq {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ} (x : X) :
    ppcDiscrete Λ β (fun _ : Fin (K + 1) ↦ x) ≤ (Metric.diam (Set.univ : Set X)) ^ 2 := by
  rw [ppcDiscrete_const]
  exact ppcFitSet_le_diam_sq Λ {x}

theorem ppcDiscrete_comp_rev {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ} (knots : Fin (K + 1) → X) :
    ppcDiscrete Λ β (knots ∘ Fin.rev) = ppcDiscrete Λ β knots := by
  rw [ppcDiscrete_apply, ppcDiscrete_apply, discreteLen_comp_rev,
    Fin.rev_surjective.range_comp]

private lemma abs_infDist_sq_sub_range_le {ι X : Type*} [Nonempty ι] [PseudoMetricSpace X]
    [CompactSpace X] (f g : ι → X) {ε : ℝ} (h : ∀ i, dist (f i) (g i) ≤ ε) (x : X) :
    |Metric.infDist x (Set.range f) ^ 2 - Metric.infDist x (Set.range g) ^ 2| ≤
      2 * Metric.diam (Set.univ : Set X) * ε + ε ^ 2 := by
  set a := Metric.infDist x (Set.range f)
  set b := Metric.infDist x (Set.range g)
  have hab : a ≤ b + ε := sub_le_iff_le_add.mp <|
    (Metric.le_infDist (Set.range_nonempty g)).mpr fun _ ⟨i, hi⟩ ↦
      sub_le_iff_le_add.mpr <| (Metric.infDist_le_dist_of_mem (Set.mem_range_self i)).trans <|
        (dist_triangle x (g i) (f i)).trans (add_le_add (hi ▸ le_rfl)
          (dist_comm (g i) (f i) ▸ h i))
  have hba : b ≤ a + ε := sub_le_iff_le_add.mp <|
    (Metric.le_infDist (Set.range_nonempty f)).mpr fun _ ⟨i, hi⟩ ↦
      sub_le_iff_le_add.mpr <| (Metric.infDist_le_dist_of_mem (Set.mem_range_self i)).trans <|
        (dist_triangle x (f i) (g i)).trans (add_le_add (hi ▸ le_rfl) (h i))
  have hdiff : |a - b| ≤ ε := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hbd : Bornology.IsBounded (Set.univ : Set X) := IsCompact.isBounded isCompact_univ
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have haD : a ≤ Metric.diam (Set.univ : Set X) :=
    (Metric.infDist_le_dist_of_mem (Set.mem_range_self i₀)).trans
      (Metric.dist_le_diam_of_mem hbd (mem_univ x) (mem_univ _))
  have hbD : b ≤ Metric.diam (Set.univ : Set X) :=
    (Metric.infDist_le_dist_of_mem (Set.mem_range_self i₀)).trans
      (Metric.dist_le_diam_of_mem hbd (mem_univ x) (mem_univ _))
  calc |a ^ 2 - b ^ 2|
      = (a + b) * |a - b| := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg Metric.infDist_nonneg
          Metric.infDist_nonneg)]
    _ ≤ (2 * Metric.diam (Set.univ : Set X)) * ε :=
        mul_le_mul (by linarith) hdiff (abs_nonneg _)
          (mul_nonneg two_pos.le Metric.diam_nonneg)
    _ ≤ 2 * Metric.diam (Set.univ : Set X) * ε + ε ^ 2 := le_add_of_nonneg_right (sq_nonneg ε)

@[fun_prop] theorem continuous_ppcFitSet_range {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) {K : ℕ} :
    Continuous (fun knots : Fin (K + 1) → X ↦ ppcFitSet Λ (Set.range knots)) := by
  rw [Metric.continuous_iff]
  intro knots₀ ε hε
  let D := Metric.diam (Set.univ : Set X)
  have hD : 0 ≤ D := Metric.diam_nonneg
  let δ : ℝ := min 1 (ε / (4 * D + 4))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  have hδ_bound : 2 * D * δ + δ ^ 2 < ε := by
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ ε / (4 * D + 4) := min_le_right _ _
    have hsq : δ ^ 2 ≤ δ := by nlinarith
    have h1 : 2 * D * δ + δ ^ 2 ≤ (2 * D + 1) * δ := by linarith
    have h2 : (2 * D + 1) * δ ≤ (2 * D + 1) * (ε / (4 * D + 4)) :=
      mul_le_mul_of_nonneg_left hδ2 (by linarith)
    have h3 : (2 * D + 1) * (ε / (4 * D + 4)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  refine ⟨δ, hδ_pos, fun knots hdist ↦ ?_⟩
  rw [Real.dist_eq, ppcFitSet_apply, ppcFitSet_apply,
    ← integral_sub (integrable_infDist_sq Λ _) (integrable_infDist_sq Λ _), ← Real.norm_eq_abs]
  have hle : ∫ x, ‖Metric.infDist x (Set.range knots) ^ 2 -
      Metric.infDist x (Set.range knots₀) ^ 2‖ ∂(Λ : Measure X) ≤
      ∫ _ : X, (2 * D * δ + δ ^ 2) ∂(Λ : Measure X) :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const _) (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [Real.norm_eq_abs]
        exact abs_infDist_sq_sub_range_le knots knots₀
          (fun k ↦ (dist_le_pi_dist knots knots₀ k).trans hdist.le) x)
  refine (norm_integral_le_integral_norm _).trans_lt (hle.trans_lt ?_)
  rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
  exact hδ_bound

@[fun_prop] theorem continuous_ppcDiscrete {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ} :
    Continuous (ppcDiscrete Λ β (K := K)) := by
  simp_rw [ppcDiscrete_def]
  exact (continuous_ppcFitSet_range Λ).add (continuous_const.mul continuous_discreteLen)

/-- Existence of minimizers for the discrete principal curve objective (`main.tex:930-933`). -/
theorem exists_ppcDiscrete_minimizer {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ)
    (K : ℕ) : ∃ knots_star : Fin (K + 1) → X, IsMinOn (ppcDiscrete Λ β) Set.univ knots_star := by
  obtain ⟨x₀⟩ := Λ.nonempty
  obtain ⟨knots_star, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨fun _ ↦ x₀, trivial⟩
    (continuous_ppcDiscrete Λ β).continuousOn
  exact ⟨knots_star, hmin⟩

end DiscreteObjective

section VoronoiAlgorithm

theorem exists_voronoiIndex {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) (x : X) :
    ∃ k : Fin (K + 1), (∀ j : Fin (K + 1), dist x (knots k) ≤ dist x (knots j)) ∧
      (∀ j : Fin (K + 1), j < k → dist x (knots k) < dist x (knots j)) := by
  classical
  let S : Finset (Fin (K + 1)) :=
    Finset.univ.filter fun k ↦ ∀ j : Fin (K + 1), dist x (knots k) ≤ dist x (knots j)
  have hS : S.Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.univ.exists_min_image (fun k ↦ dist x (knots k))
      Finset.univ_nonempty
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun j ↦ hk j (Finset.mem_univ j)⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2, fun j hj ↦ ?_⟩
  by_contra! hle
  have hj_mem : j ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, fun i ↦ hle.trans ((Finset.mem_filter.mp (Finset.min'_mem S hS)).2 i)⟩
  exact hj.not_ge (Finset.min'_le S j hj_mem)

/-- Smallest knot index minimizing distance to `x` (`main.tex:691-693, 765`). -/
noncomputable def voronoiIndex {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) (x : X) : Fin (K + 1) :=
  Classical.choose (exists_voronoiIndex knots x)

theorem voronoiIndex_def {X : Type*} [PseudoMetricSpace X] {K : ℕ} :
    (voronoiIndex (X := X) (K := K)) =
      fun knots x ↦ Classical.choose (exists_voronoiIndex knots x) := by
  rfl

theorem voronoiIndex_apply {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) (x : X) :
    voronoiIndex knots x = Classical.choose (exists_voronoiIndex knots x) := by
  rfl

theorem dist_voronoiIndex_le {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) (x : X) (j : Fin (K + 1)) :
    dist x (knots (voronoiIndex knots x)) ≤ dist x (knots j) :=
  (Classical.choose_spec (exists_voronoiIndex knots x)).1 j

theorem voronoiIndex_le_of_dist_le {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) (x : X) {k : Fin (K + 1)}
    (hk : ∀ j : Fin (K + 1), dist x (knots k) ≤ dist x (knots j)) :
    voronoiIndex knots x ≤ k := by
  by_contra! hlt
  exact ((Classical.choose_spec (exists_voronoiIndex knots x)).2 k hlt).not_ge
    (hk (voronoiIndex knots x))

theorem voronoiIndex_eq_iff {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) (x : X) (k : Fin (K + 1)) :
    voronoiIndex knots x = k ↔
      (∀ j : Fin (K + 1), dist x (knots k) ≤ dist x (knots j)) ∧
        (∀ j : Fin (K + 1), j < k → dist x (knots k) < dist x (knots j)) := by
  constructor
  · rintro rfl
    refine ⟨dist_voronoiIndex_le knots x, fun j hj ↦ ?_⟩
    by_contra! hle
    have hj_min : ∀ i, dist x (knots j) ≤ dist x (knots i) :=
      fun i ↦ hle.trans (dist_voronoiIndex_le knots x i)
    exact hj.not_ge (voronoiIndex_le_of_dist_le knots x hj_min)
  · rintro ⟨hk1, hk2⟩
    refine le_antisymm (voronoiIndex_le_of_dist_le knots x hk1) ?_
    by_contra! hlt
    exact (hk2 _ hlt).not_ge (dist_voronoiIndex_le knots x k)

theorem dist_voronoiIndex_eq_infDist {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) (x : X) :
    dist x (knots (voronoiIndex knots x)) = Metric.infDist x (Set.range knots) := by
  refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem (Set.mem_range_self _))
  exact (Metric.le_infDist (Set.range_nonempty knots)).mpr fun _ ⟨j, hj⟩ ↦
    hj ▸ dist_voronoiIndex_le knots x j

/-- Voronoi cell `I_k` of points mapped to knot `k` (`main.tex:702-708`). -/
def voronoiCell {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) (k : Fin (K + 1)) : Set X :=
  {x | voronoiIndex knots x = k}

theorem voronoiCell_def {X : Type*} [PseudoMetricSpace X] {K : ℕ} :
    (voronoiCell (X := X) (K := K)) = fun knots k ↦ {x | voronoiIndex knots x = k} := by
  rfl

@[simp] theorem voronoiCell_apply {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) (k : Fin (K + 1)) :
    voronoiCell knots k = {x | voronoiIndex knots x = k} := by
  rfl

theorem mem_voronoiCell {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) (k : Fin (K + 1)) (x : X) :
    x ∈ voronoiCell knots k ↔ voronoiIndex knots x = k := by
  rfl

theorem measurableSet_voronoiCell {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {K : ℕ} (knots : Fin (K + 1) → X) (k : Fin (K + 1)) :
    MeasurableSet (voronoiCell knots k) := by
  have heq : voronoiCell knots k =
      (⋂ j : Fin (K + 1), {x | dist x (knots k) ≤ dist x (knots j)}) ∩
        (⋂ j : {j : Fin (K + 1) // j < k}, {x | dist x (knots k) < dist x (knots j.1)}) := by
    ext x
    simp only [mem_voronoiCell, voronoiIndex_eq_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq,
      Subtype.forall]
  rw [heq]
  refine MeasurableSet.inter (MeasurableSet.iInter fun j ↦ ?_) (MeasurableSet.iInter fun j ↦ ?_)
  · exact (isClosed_le (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).measurableSet
  · exact (isOpen_lt (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).measurableSet

theorem measurable_voronoiIndex {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {K : ℕ} (knots : Fin (K + 1) → X) :
    Measurable (voronoiIndex knots) := by
  intro s _
  have heq : voronoiIndex knots ⁻¹' s = ⋃ k ∈ s, voronoiCell knots k := by
    ext x
    simp
  rw [heq]
  exact MeasurableSet.biUnion s.to_countable fun k _ ↦ measurableSet_voronoiCell knots k

theorem pairwise_disjoint_voronoiCell {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) : Pairwise (Disjoint on voronoiCell knots) := by
  intro i j hij
  rw [onFun, Set.disjoint_left]
  intro x hxi hxj
  rw [mem_voronoiCell] at hxi hxj
  exact hij (hxi.symm.trans hxj)

theorem iUnion_voronoiCell {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) : (⋃ k : Fin (K + 1), voronoiCell knots k) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_voronoiCell, mem_univ, iff_true]
  exact ⟨voronoiIndex knots x, rfl⟩

/-- Decomposition of the unpenalized fit over the Voronoi cells (`main.tex:711-713`). -/
theorem ppcFitSet_range_eq_sum_voronoi {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) {K : ℕ}
    (knots : Fin (K + 1) → X) :
    ppcFitSet Λ (Set.range knots) =
      ∑ k : Fin (K + 1), ∫ x in voronoiCell knots k, dist x (knots k) ^ 2 ∂(Λ : Measure X) := by
  rw [ppcFitSet_apply]
  have hsum_fn : (fun x : X ↦ Metric.infDist x (Set.range knots) ^ 2) =
      fun x ↦ ∑ k : Fin (K + 1),
        (voronoiCell knots k).indicator (fun y ↦ dist y (knots k) ^ 2) x := by
    ext x
    rw [← dist_voronoiIndex_eq_infDist knots x,
      Finset.sum_eq_single (voronoiIndex knots x)]
    · rw [Set.indicator_of_mem (by rw [mem_voronoiCell])]
    · intro k _ hk
      rw [Set.indicator_of_notMem (by rw [mem_voronoiCell]; exact hk.symm)]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hint : ∀ k : Fin (K + 1),
      Integrable ((voronoiCell knots k).indicator (fun y ↦ dist y (knots k) ^ 2))
        (Λ : Measure X) := by
    intro k
    refine Integrable.indicator ?_ (measurableSet_voronoiCell knots k)
    exact ((continuous_id.dist continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hsum_fn, integral_finsetSum _ fun k _ ↦ hint k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_indicator (measurableSet_voronoiCell knots k)]

/-- Exact empirical Voronoi double-sum identity (`main.tex:711-720, 926-928, 1127-1137`). -/
theorem ppcDiscrete_empirical_eq_voronoi_sum {ι X : Type*} [Fintype ι] [Nonempty ι]
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (pts : ι → X) (β : ℝ) {K : ℕ} (knots : Fin (K + 1) → X) :
    ppcDiscrete (empiricalMeasureOfFintype pts) β knots =
      (Fintype.card ι : ℝ)⁻¹ * ∑ k : Fin (K + 1),
        ∑ i ∈ Finset.univ.filter (fun i ↦ voronoiIndex knots (pts i) = k),
          dist (pts i) (knots k) ^ 2 + β * discreteLen knots := by
  have hint :
      ∫ y, Metric.infDist y (Set.range knots) ^ 2 ∂(empiricalMeasureOfFintype pts : Measure X) =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, Metric.infDist (pts i) (Set.range knots) ^ 2 := by
    simpa [smul_eq_mul] using integral_empiricalMeasureOfFintype (x := pts)
      (f := fun y ↦ Metric.infDist y (Set.range knots) ^ 2)
      ((Metric.continuous_infDist_pt (s := Set.range knots)).pow 2).stronglyMeasurable
  rw [ppcDiscrete_apply, ppcFitSet_apply, hint]
  congr 2
  have hterm : ∑ i : ι, Metric.infDist (pts i) (Set.range knots) ^ 2 =
      ∑ i : ι, dist (pts i) (knots (voronoiIndex knots (pts i))) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [dist_voronoiIndex_eq_infDist]
  rw [hterm, ← Finset.sum_fiberwise Finset.univ (fun i ↦ voronoiIndex knots (pts i))
    (fun i ↦ dist (pts i) (knots (voronoiIndex knots (pts i))) ^ 2)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- Objective with fixed Voronoi assignment `part` (`alg:coupled-lloyd` Line 5). -/
noncomputable def voronoiAssignedObj {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ} (part : X → Fin (K + 1))
    (knots : Fin (K + 1) → X) : ℝ :=
  (∑ k : Fin (K + 1), ∫ x in {x | part x = k}, dist x (knots k) ^ 2 ∂(Λ : Measure X)) +
    β * discreteLen knots

theorem voronoiAssignedObj_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ} (part : X → Fin (K + 1)) :
    (voronoiAssignedObj Λ β part) = fun knots ↦
      (∑ k : Fin (K + 1), ∫ x in {x | part x = k}, dist x (knots k) ^ 2 ∂(Λ : Measure X)) +
        β * discreteLen knots := by
  rfl

@[simp] theorem voronoiAssignedObj_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ} (part : X → Fin (K + 1))
    (knots : Fin (K + 1) → X) :
    voronoiAssignedObj Λ β part knots =
      (∑ k : Fin (K + 1), ∫ x in {x | part x = k}, dist x (knots k) ^ 2 ∂(Λ : Measure X)) +
        β * discreteLen knots := by
  rfl

theorem ppcDiscrete_le_voronoiAssignedObj {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ}
    {part : X → Fin (K + 1)} (hpart : Measurable part) (knots : Fin (K + 1) → X) :
    ppcDiscrete Λ β knots ≤ voronoiAssignedObj Λ β part knots := by
  rw [ppcDiscrete_apply, voronoiAssignedObj_apply]
  refine add_le_add ?_ le_rfl
  have hcell_meas : ∀ k : Fin (K + 1), MeasurableSet {x | part x = k} :=
    fun k ↦ hpart (MeasurableSet.singleton k)
  have hsum_fn : (fun x : X ↦ Metric.infDist x (Set.range knots) ^ 2) =
      fun x ↦ ∑ k : Fin (K + 1), ({y | part y = k} : Set X).indicator
        (fun y ↦ Metric.infDist y (Set.range knots) ^ 2) x := by
    ext x
    rw [Finset.sum_eq_single (part x)]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hint1 : ∀ k : Fin (K + 1),
      Integrable (({y | part y = k} : Set X).indicator
        (fun y ↦ Metric.infDist y (Set.range knots) ^ 2)) (Λ : Measure X) :=
    fun k ↦ (integrable_infDist_sq Λ _).indicator (hcell_meas k)
  have hint2 : ∀ k : Fin (K + 1),
      Integrable (({y | part y = k} : Set X).indicator
        (fun y ↦ dist y (knots k) ^ 2)) (Λ : Measure X) :=
    fun k ↦ ((continuous_id.dist continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.indicator (hcell_meas k)
  rw [ppcFitSet_apply, hsum_fn, integral_finsetSum _ fun k _ ↦ hint1 k]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← integral_indicator (hcell_meas k)]
  refine integral_mono (hint1 k) (hint2 k) fun x ↦ ?_
  by_cases hx : part x = k
  · simp only [Set.indicator_of_mem (show x ∈ {y | part y = k} from hx)]
    exact pow_le_pow_left₀ Metric.infDist_nonneg
      (Metric.infDist_le_dist_of_mem (Set.mem_range_self k)) 2
  · simp [Set.indicator_of_notMem (show x ∉ {y | part y = k} from hx)]

theorem ppcDiscrete_eq_voronoiAssignedObj {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ}
    (knots : Fin (K + 1) → X) :
    ppcDiscrete Λ β knots = voronoiAssignedObj Λ β (voronoiIndex knots) knots := by
  rw [ppcDiscrete_apply, voronoiAssignedObj_apply, ppcFitSet_range_eq_sum_voronoi]
  rfl

private lemma abs_dist_sq_sub_le {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (x y₁ y₂ : X) :
    |dist x y₁ ^ 2 - dist x y₂ ^ 2| ≤ 2 * Metric.diam (Set.univ : Set X) * dist y₁ y₂ := by
  have hbd : Bornology.IsBounded (Set.univ : Set X) := IsCompact.isBounded isCompact_univ
  have h1 : dist x y₁ ≤ Metric.diam (Set.univ : Set X) :=
    Metric.dist_le_diam_of_mem hbd (mem_univ x) (mem_univ y₁)
  have h2 : dist x y₂ ≤ Metric.diam (Set.univ : Set X) :=
    Metric.dist_le_diam_of_mem hbd (mem_univ x) (mem_univ y₂)
  calc |dist x y₁ ^ 2 - dist x y₂ ^ 2|
      = (dist x y₁ + dist x y₂) * |dist x y₁ - dist x y₂| := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    _ ≤ (2 * Metric.diam (Set.univ : Set X)) * dist y₁ y₂ :=
        mul_le_mul (by linarith) (by simpa [dist_comm] using abs_dist_sub_le y₁ y₂ x)
          (abs_nonneg _) (mul_nonneg two_pos.le Metric.diam_nonneg)

@[fun_prop] theorem continuous_voronoiAssignedObj {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ} (part : X → Fin (K + 1)) :
    Continuous (voronoiAssignedObj Λ β part) := by
  simp_rw [voronoiAssignedObj_def]
  refine (continuous_finsetSum _ fun k _ ↦ ?_).add (continuous_const.mul continuous_discreteLen)
  let μ : Measure X := (Λ : Measure X).restrict {x | part x = k}
  have hμ : IsFiniteMeasure μ := ⟨((Measure.restrict_apply_le _ _).trans_eq measure_univ).trans_lt
    ENNReal.one_lt_top⟩
  refine Continuous.comp (g := fun y ↦ ∫ x, dist x y ^ 2 ∂μ) ?_ (continuous_apply k)
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  let D := Metric.diam (Set.univ : Set X)
  have hD : 0 ≤ D := Metric.diam_nonneg
  refine ⟨ε / (2 * D + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
  have hint : ∀ z : X, Integrable (fun x ↦ dist x z ^ 2) μ :=
    fun z ↦ ((continuous_id.dist continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Real.dist_eq, ← integral_sub (hint y) (hint y₀), ← Real.norm_eq_abs]
  have hle : ∫ x, ‖dist x y ^ 2 - dist x y₀ ^ 2‖ ∂μ ≤ ∫ _ : X, (2 * D * dist y y₀) ∂μ :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const _) (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [Real.norm_eq_abs]
        exact abs_dist_sq_sub_le x y y₀)
  refine (norm_integral_le_integral_norm _).trans_lt (hle.trans_lt ?_)
  rw [integral_const, smul_eq_mul, Measure.real_def]
  have hμ_le : (μ Set.univ).toReal ≤ 1 := by
    simpa [μ] using ENNReal.toReal_mono ENNReal.one_ne_top
      ((Measure.restrict_apply_le _ _).trans_eq measure_univ)
  have hbound : (μ Set.univ).toReal * (2 * D * dist y y₀) ≤ 1 * (2 * D * dist y y₀) :=
    mul_le_mul_of_nonneg_right hμ_le (mul_nonneg (mul_nonneg two_pos.le hD) dist_nonneg)
  have hlt : 2 * D * dist y y₀ < ε := by
    have hmul : 2 * D * dist y y₀ ≤ (2 * D + 1) * dist y y₀ :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    exact hmul.trans_lt ((lt_div_iff₀' (by linarith)).mp hy)
  linarith

/-- Optimal TSP permutation minimizing discrete curve length (`alg:coupled-lloyd` Line 3). -/
noncomputable def tspOrder {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) : Equiv.Perm (Fin (K + 1)) :=
  Classical.choose <|
    Finset.univ.exists_min_image (fun (π : Equiv.Perm (Fin (K + 1))) ↦ discreteLen (knots ∘ π))
      Finset.univ_nonempty

theorem tspOrder_isMin {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) (π : Equiv.Perm (Fin (K + 1))) :
    discreteLen (knots ∘ tspOrder knots) ≤ discreteLen (knots ∘ π) :=
  (Classical.choose_spec
    (Finset.univ.exists_min_image (fun (τ : Equiv.Perm (Fin (K + 1))) ↦ discreteLen (knots ∘ τ))
      Finset.univ_nonempty)).2 π (Finset.mem_univ π)

theorem discreteLen_tspOrder_le {X : Type*} [PseudoMetricSpace X] {K : ℕ}
    (knots : Fin (K + 1) → X) : discreteLen (knots ∘ tspOrder knots) ≤ discreteLen knots :=
  tspOrder_isMin knots 1

theorem ppcDiscrete_tspOrder_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (Λ : ProbabilityMeasure X) {β : ℝ} (hβ : 0 ≤ β) {K : ℕ} (knots : Fin (K + 1) → X) :
    ppcDiscrete Λ β (knots ∘ tspOrder knots) ≤ ppcDiscrete Λ β knots := by
  rw [ppcDiscrete_apply, ppcDiscrete_apply, (tspOrder knots).surjective.range_comp]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (discreteLen_tspOrder_le knots) hβ)

/-- Knot update minimizing `voronoiAssignedObj Λ β part` (`alg:coupled-lloyd` Line 5). -/
noncomputable def updateKnots {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ)
    {K : ℕ} (part : X → Fin (K + 1)) : Fin (K + 1) → X :=
  Classical.choose <|
    isCompact_univ.exists_isMinOn ⟨fun _ ↦ Λ.nonempty.some, trivial⟩
      (continuous_voronoiAssignedObj Λ β part).continuousOn

theorem updateKnots_isMin {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ)
    {K : ℕ} (part : X → Fin (K + 1)) :
    IsMinOn (voronoiAssignedObj Λ β part) Set.univ (updateKnots Λ β part) :=
  (Classical.choose_spec <|
    isCompact_univ.exists_isMinOn ⟨fun _ ↦ Λ.nonempty.some, trivial⟩
      (continuous_voronoiAssignedObj Λ β part).continuousOn).2

/-- One iteration of Coupled Lloyd's Algorithm (`alg:coupled-lloyd` Lines 3–5). -/
noncomputable def coupledLloydStep {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ)
    {K : ℕ} (knots : Fin (K + 1) → X) : Fin (K + 1) → X :=
  updateKnots Λ β (voronoiIndex (knots ∘ tspOrder knots))

theorem coupledLloydStep_def {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ} :
    (coupledLloydStep Λ β (K := K)) =
      fun knots ↦ updateKnots Λ β (voronoiIndex (knots ∘ tspOrder knots)) := by
  rfl

theorem coupledLloydStep_apply {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ}
    (knots : Fin (K + 1) → X) :
    coupledLloydStep Λ β knots = updateKnots Λ β (voronoiIndex (knots ∘ tspOrder knots)) := by
  rfl

/-- `n`-th iterate of Coupled Lloyd's Algorithm starting from `knots₀` (`alg:coupled-lloyd`). -/
noncomputable def coupledLloydIter {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ)
    {K : ℕ} (knots₀ : Fin (K + 1) → X) (n : ℕ) : Fin (K + 1) → X :=
  (coupledLloydStep Λ β)^[n] knots₀

theorem coupledLloydIter_def {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ} :
    (coupledLloydIter Λ β (K := K)) = fun knots₀ n ↦ (coupledLloydStep Λ β)^[n] knots₀ := by
  rfl

@[simp] theorem coupledLloydIter_apply {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) (β : ℝ)
    {K : ℕ} (knots₀ : Fin (K + 1) → X) (n : ℕ) :
    coupledLloydIter Λ β knots₀ n = (coupledLloydStep Λ β)^[n] knots₀ := by
  rfl

theorem coupledLloydStep_descent {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) {β : ℝ}
    (hβ : 0 ≤ β) {K : ℕ} (knots : Fin (K + 1) → X) :
    ppcDiscrete Λ β (coupledLloydStep Λ β knots) ≤ ppcDiscrete Λ β knots := by
  rw [coupledLloydStep_def]
  set ordered := knots ∘ tspOrder knots
  have h1 : ppcDiscrete Λ β (updateKnots Λ β (voronoiIndex ordered)) ≤
      voronoiAssignedObj Λ β (voronoiIndex ordered) (updateKnots Λ β (voronoiIndex ordered)) :=
    ppcDiscrete_le_voronoiAssignedObj Λ β (measurable_voronoiIndex ordered) _
  have h2 : voronoiAssignedObj Λ β (voronoiIndex ordered)
        (updateKnots Λ β (voronoiIndex ordered)) ≤
      voronoiAssignedObj Λ β (voronoiIndex ordered) ordered :=
    updateKnots_isMin Λ β (voronoiIndex ordered) (mem_univ ordered)
  have h3 : voronoiAssignedObj Λ β (voronoiIndex ordered) ordered = ppcDiscrete Λ β ordered :=
    (ppcDiscrete_eq_voronoiAssignedObj Λ β ordered).symm
  have h4 : ppcDiscrete Λ β ordered ≤ ppcDiscrete Λ β knots :=
    ppcDiscrete_tspOrder_le Λ hβ knots
  exact h1.trans (h2.trans (h3.trans_le h4))

theorem coupledLloydIter_antitone {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) {β : ℝ}
    (hβ : 0 ≤ β) {K : ℕ} (knots₀ : Fin (K + 1) → X) :
    Antitone (fun n ↦ ppcDiscrete Λ β (coupledLloydIter Λ β knots₀ n)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  simp only [coupledLloydIter_apply, Function.iterate_succ_apply']
  exact coupledLloydStep_descent Λ hβ _

/-- `ε`-termination of Coupled Lloyd's Algorithm (`alg:coupled-lloyd` Line 6). -/
theorem coupledLloyd_eps_converges {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (Λ : ProbabilityMeasure X) {β : ℝ}
    (hβ : 0 ≤ β) {K : ℕ} (knots₀ : Fin (K + 1) → X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ppcDiscrete Λ β (coupledLloydIter Λ β knots₀ N) -
      ppcDiscrete Λ β (coupledLloydIter Λ β knots₀ (N + 1)) < ε := by
  let f : ℕ → ℝ := fun n ↦ ppcDiscrete Λ β (coupledLloydIter Λ β knots₀ n)
  have hant : Antitone f := coupledLloydIter_antitone Λ hβ knots₀
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨n, rfl⟩; exact ppcDiscrete_nonneg Λ hβ _⟩
  have hlim : Tendsto f atTop (𝓝 (⨅ n, f n)) := tendsto_atTop_ciInf hant hbdd
  have hdiff : Tendsto (fun n ↦ f n - f (n + 1)) atTop (𝓝 0) := by
    have h := hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_apply, sub_self] using h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiff.eventually (Iio_mem_nhds hε))
  exact ⟨N, hN N le_rfl⟩

end VoronoiAlgorithm

section DiscreteToContinuum

/-- Constant-speed piecewise geodesic interpolation has continuum `PPC` at most `ppcDiscrete`. -/
theorem ppc_piecewiseGeodesicConstSpeed_le {X : Type*} [MetricSpace X] [CompactSpace X]
    [IsGeodesicSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (Λ : ProbabilityMeasure X) (β : ℝ) {K : ℕ} (knots : Fin (K + 1) → X) :
    ppc Λ β (piecewiseGeodesicConstSpeed knots) ≤ ppcDiscrete Λ β knots := by
  rw [ppc_def, ppcFit_eq_ppcFitFun, ppcFitFun_def, ppcDiscrete_apply,
    piecewiseGeodesicConstSpeed_curveLen, ← discreteLen_apply]
  refine add_le_add (ppcFitSet_mono Λ (Set.range_nonempty knots) ?_) le_rfl
  rintro _ ⟨k, rfl⟩
  exact knot_mem_range_piecewiseGeodesicConstSpeed knots k

/-- Step 1 of `thm:discrete-to-continuum`: lower semicontinuity from discrete to continuum
(`main.tex:2761-2800`). -/
theorem discrete_to_continuum_step1 {X : Type*} [MetricSpace X] [CompactSpace X]
    [IsGeodesicSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {Λ : ℕ → ProbabilityMeasure X} {Λ₀ : ProbabilityMeasure X}
    (hΛ : Tendsto Λ atTop (𝓝 Λ₀)) {β : ℝ} (hβ : 0 < β) {M : ℕ → ℕ}
    (knots : ∀ n, Fin (M n + 1) → X) {φ : ℕ → ℕ} (hφ : StrictMono φ) {γ₀ : C(I, X)}
    (hlim : Tendsto (fun k ↦ piecewiseGeodesicConstSpeed (knots (φ k))) atTop (𝓝 γ₀))
    (hac₀ : IsACCurve γ₀)
    (hcobdd : IsCoboundedUnder (· ≥ ·) atTop
      (fun k ↦ ppcDiscrete (Λ (φ k)) β (knots (φ k)))) :
    ppc Λ₀ β γ₀ ≤
        liminf (fun k ↦ ppc (Λ (φ k)) β (piecewiseGeodesicConstSpeed (knots (φ k)))) atTop ∧
      liminf (fun k ↦ ppc (Λ (φ k)) β (piecewiseGeodesicConstSpeed (knots (φ k)))) atTop ≤
        liminf (fun k ↦ ppcDiscrete (Λ (φ k)) β (knots (φ k))) atTop := by
  have hle : ∀ k, ppc (Λ (φ k)) β (piecewiseGeodesicConstSpeed (knots (φ k))) ≤
      ppcDiscrete (Λ (φ k)) β (knots (φ k)) :=
    fun k ↦ ppc_piecewiseGeodesicConstSpeed_le (Λ (φ k)) β (knots (φ k))
  have hcobdd_ppc : IsCoboundedUnder (· ≥ ·) atTop
      (fun k ↦ ppc (Λ (φ k)) β (piecewiseGeodesicConstSpeed (knots (φ k)))) := by
    obtain ⟨C, hC⟩ := hcobdd
    refine ⟨C, fun a ha ↦ hC a ?_⟩
    rw [eventually_map] at ha ⊢
    exact ha.mono fun k hk ↦ hk.trans (hle k)
  have hbdd_ppc : IsBoundedUnder (· ≥ ·) atTop
      (fun k ↦ ppc (Λ (φ k)) β (piecewiseGeodesicConstSpeed (knots (φ k)))) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦ ppc_nonneg (Λ (φ k)) hβ.le _)⟩
  have h1 : ppc Λ₀ β γ₀ ≤
      liminf (fun k ↦ ppc (Λ (φ k)) β (piecewiseGeodesicConstSpeed (knots (φ k)))) atTop :=
    ppc_liminf_le (hΛ.comp hφ.tendsto_atTop) hβ
      (fun k ↦ (piecewiseGeodesicConstSpeed_hasConstSpeed (knots (φ k))).isACCurve) hac₀ hlim
      hcobdd_ppc
  have h2 : liminf (fun k ↦ ppc (Λ (φ k)) β (piecewiseGeodesicConstSpeed (knots (φ k)))) atTop ≤
      liminf (fun k ↦ ppcDiscrete (Λ (φ k)) β (knots (φ k))) atTop :=
    liminf_le_liminf (Eventually.of_forall hle) hbdd_ppc hcobdd
  exact ⟨h1, h2⟩

private lemma real_geodesicSegment_apply {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsGeodesicSegment f a b) (hab : a ≤ b) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    f u = (1 - u) * a + u * b := by
  have hs := hf.dist_source_apply hu
  have ht := hf.dist_apply_target hu
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)] at hs ht
  have hge : a ≤ f u := by
    by_contra! hlt
    rw [abs_of_pos (sub_pos.mpr hlt)] at hs
    rw [abs_of_neg (by linarith)] at ht
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr hge)] at hs
  linarith

/-- Explicit value `(k : ℝ) / K` of `knotTime k` when `0 < K`. -/
theorem knotTime_coe {K : ℕ} (hK : 0 < K) (k : Fin (K + 1)) :
    (knotTime k : ℝ) = (k : ℝ) / K := by
  let knots : Fin (K + 1) → ℝ := fun j ↦ (j : ℝ) / K
  let γ := piecewiseGeodesic knots
  have hγ : ∀ t : I, γ t = (t : ℝ) := by
    intro t
    have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hex : ∃ (j : Fin K) (u : ℝ), u ∈ Icc (0 : ℝ) 1 ∧ ((j : ℝ) + u) / K = (t : ℝ) := by
      rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
      · refine ⟨⟨K - 1, Nat.sub_lt hK one_pos⟩, 1, right_mem_Icc.mpr zero_le_one, ?_⟩
        dsimp only
        have hsub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
          rw [Nat.cast_sub hK, Nat.cast_one]
        rw [hsub, sub_add_cancel, div_self hK0.ne', ht1]
      · have hfl : ⌊(K : ℝ) * t⌋₊ < K :=
          (Nat.floor_lt (mul_nonneg hK0.le t.2.1)).mpr ((mul_lt_iff_lt_one_right hK0).mpr ht1)
        refine ⟨⟨⌊(K : ℝ) * t⌋₊, hfl⟩, (K : ℝ) * t - ⌊(K : ℝ) * t⌋₊, ?_, ?_⟩
        · exact ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg hK0.le t.2.1)),
            sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le⟩
        · dsimp only
          field_simp [hK0.ne']
          ring
    obtain ⟨j, u, hu, hju⟩ := hex
    have hseg := piecewiseGeodesic_isGeodesicSegment hK knots j
    have hle : knots j.castSucc ≤ knots j.succ :=
      div_le_div_of_nonneg_right (by simp) hK0.le
    have hval := real_geodesicSegment_apply hseg hle hu
    rw [hju, IccExtend_of_mem zero_le_one _ t.2] at hval
    rw [hval]
    dsimp only [knots, Fin.val_castSucc, Fin.val_succ]
    push_cast
    have hcalc : (1 - u) * ((j : ℝ) / K) + u * (((j : ℝ) + 1) / K) = ((j : ℝ) + u) / K := by
      field_simp [hK0.ne']
      ring
    exact hcalc.trans hju
  rw [← hγ (knotTime k), piecewiseGeodesic_knot]

/-- Uniformly spaced sample knots along a curve `γ : C(I, X)`. -/
noncomputable def sampleKnots {X : Type*} [TopologicalSpace X] (γ : C(I, X)) (K : ℕ) :
    Fin (K + 1) → X :=
  fun k ↦ γ (knotTime k)

theorem sampleKnots_def {X : Type*} [TopologicalSpace X] (γ : C(I, X)) (K : ℕ) :
    sampleKnots γ K = fun k ↦ γ (knotTime k) := by
  rfl

@[simp] theorem sampleKnots_apply {X : Type*} [TopologicalSpace X] (γ : C(I, X)) (K : ℕ)
    (k : Fin (K + 1)) : sampleKnots γ K k = γ (knotTime k) := by
  rfl

theorem discreteLen_sampleKnots_le {X : Type*} [PseudoMetricSpace X] {γ₀ : C(I, X)}
    (hγ₀ : HasConstSpeed γ₀) (K : ℕ) : discreteLen (sampleKnots γ₀ K) ≤ curveLen γ₀ := by
  rcases eq_or_ne K 0 with rfl | hK
  · simpa using curveLen_nonneg γ₀
  · have hKp : 0 < K := Nat.pos_of_ne_zero hK
    have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hKp
    rw [discreteLen_apply]
    have hterm : ∀ k : Fin K, dist (sampleKnots γ₀ K k.castSucc) (sampleKnots γ₀ K k.succ) ≤
        curveLen γ₀ * (1 / (K : ℝ)) := by
      intro k
      have hlip := hγ₀.lipschitzWith.dist_le_mul (knotTime k.castSucc) (knotTime k.succ)
      rw [Real.coe_toNNReal _ (curveLen_nonneg γ₀)] at hlip
      have hd : dist (knotTime k.castSucc) (knotTime k.succ) = 1 / (K : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq, knotTime_coe hKp, knotTime_coe hKp]
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        rw [show (k : ℝ) / K - ((k : ℝ) + 1) / K = -(1 / (K : ℝ)) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
      exact hd ▸ hlip
    refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hK0.ne']

private noncomputable def sampleCurve {X : Type*} [TopologicalSpace X] (γ₀ : C(I, X))
    (K : ℕ) (t : I) : X :=
  sampleKnots γ₀ K ⟨min ⌊(K : ℝ) * t⌋₊ K, Nat.lt_succ_of_le (min_le_right _ _)⟩

private lemma range_sampleCurve_eq {X : Type*} [TopologicalSpace X] (γ₀ : C(I, X)) {K : ℕ}
    (hK : 0 < K) : Set.range (sampleCurve γ₀ K) = Set.range (sampleKnots γ₀ K) := by
  refine Subset.antisymm (fun _ ⟨t, ht⟩ ↦ ht ▸ Set.mem_range_self _) ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨knotTime k, ?_⟩
  dsimp only [sampleCurve]
  refine congrArg (sampleKnots γ₀ K) (Fin.ext ?_)
  dsimp only
  have hK0 : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  rw [knotTime_coe hK, mul_div_cancel₀ _ hK0, Nat.floor_natCast]
  exact min_eq_left (Nat.le_of_lt_succ k.2)

private lemma dist_sampleCurve_le {X : Type*} [PseudoMetricSpace X] {γ₀ : C(I, X)}
    (hγ₀ : HasConstSpeed γ₀) {K : ℕ} (hK : 0 < K) (t : I) :
    dist (sampleCurve γ₀ K t) (γ₀ t) ≤ curveLen γ₀ / K := by
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let m := min ⌊(K : ℝ) * t⌋₊ K
  have hm_lt : m < K + 1 := Nat.lt_succ_of_le (min_le_right _ _)
  have hlip := hγ₀.lipschitzWith.dist_le_mul (knotTime ⟨m, hm_lt⟩) t
  rw [Real.coe_toNNReal _ (curveLen_nonneg γ₀)] at hlip
  refine hlip.trans ?_
  rw [div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (curveLen_nonneg γ₀)
  rw [Subtype.dist_eq, Real.dist_eq, knotTime_coe hK]
  dsimp only
  rcases lt_or_ge ⌊(K : ℝ) * t⌋₊ K with hlt | hge
  · have hm : m = ⌊(K : ℝ) * t⌋₊ := min_eq_left hlt.le
    rw [hm]
    have hlo : (⌊(K : ℝ) * t⌋₊ : ℝ) / K ≤ (t : ℝ) :=
      (div_le_iff₀' hK0).mpr (Nat.floor_le (mul_nonneg hK0.le t.2.1))
    have hhi : (t : ℝ) < ((⌊(K : ℝ) * t⌋₊ : ℝ) + 1) / K :=
      (lt_div_iff₀' hK0).mpr (Nat.lt_floor_add_one _)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith [add_div (⌊(K : ℝ) * t⌋₊ : ℝ) 1 K]
  · have hle : ⌊(K : ℝ) * t⌋₊ ≤ K :=
      Nat.floor_le_of_le (mul_le_of_le_one_right hK0.le t.2.2)
    have heq : ⌊(K : ℝ) * t⌋₊ = K := le_antisymm hle hge
    have hm : m = K := min_eq_right hge
    have hKt : (K : ℝ) ≤ (K : ℝ) * t :=
      (Nat.cast_le.mpr hge).trans (Nat.floor_le (mul_nonneg hK0.le t.2.1))
    have ht1 : (t : ℝ) = 1 :=
      le_antisymm t.2.2 (le_of_mul_le_mul_left (by simpa using hKt) hK0)
    rw [hm, div_self hK0.ne', ht1, sub_self, abs_zero]
    positivity

theorem tendsto_ppcFitSet_sampleKnots {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Λ : ℕ → ProbabilityMeasure X}
    {Λ₀ : ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 Λ₀))
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {γ₀ : C(I, X)} (hγ₀ : HasConstSpeed γ₀) :
    Tendsto (fun n ↦ ppcFitSet (Λ n) (Set.range (sampleKnots γ₀ (M n)))) atTop
      (𝓝 (ppcFit Λ₀ γ₀)) := by
  have hcurve : Tendsto (fun n ↦ ppcFitFun (Λ n) (sampleCurve γ₀ (M n))) atTop
      (𝓝 (ppcFitFun Λ₀ γ₀)) := by
    refine ppcFitFun_tendsto_of_tendsto hΛ fun ε hε ↦ ?_
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (curveLen γ₀ / ε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hM.eventually_ge_atTop (max K₀ 1))
    refine ⟨N, fun n hn t ↦ ?_⟩
    have hMn1 : 1 ≤ M n := (le_max_right K₀ 1).trans (hN n hn)
    have hMnK : K₀ ≤ M n := (le_max_left K₀ 1).trans (hN n hn)
    refine (dist_sampleCurve_le hγ₀ hMn1 t).trans_lt ?_
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hMn1 : (0 : ℝ) < M n)]
    have hlt := (div_lt_iff₀ hε).mp (hK₀.trans_le (Nat.cast_le.mpr hMnK))
    linarith
  rw [ppcFit_eq_ppcFitFun]
  refine hcurve.congr' ?_
  filter_upwards [hM.eventually_ge_atTop 1] with n hn
  rw [ppcFitFun_apply, ppcFitSet_apply, range_sampleCurve_eq γ₀ hn]

/-- Step 2 of `thm:discrete-to-continuum`: recovery sequence upper bound
(`main.tex:2802-2827`). -/
theorem discrete_to_continuum_step2 {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Λ : ℕ → ProbabilityMeasure X}
    {Λ₀ : ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 Λ₀)) {β : ℝ} (hβ : 0 ≤ β)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {γ₀ : C(I, X)} (hγ₀ : HasConstSpeed γ₀) :
    limsup (fun n ↦ ppcDiscrete (Λ n) β (sampleKnots γ₀ (M n))) atTop ≤ ppc Λ₀ β γ₀ := by
  have hfit := tendsto_ppcFitSet_sampleKnots hΛ hM hγ₀
  have hup : Tendsto (fun n ↦ ppcFitSet (Λ n) (Set.range (sampleKnots γ₀ (M n))) +
      β * curveLen γ₀) atTop (𝓝 (ppc Λ₀ β γ₀)) := by
    rw [ppc_def]
    exact hfit.add tendsto_const_nhds
  have hle : ∀ n, ppcDiscrete (Λ n) β (sampleKnots γ₀ (M n)) ≤
      ppcFitSet (Λ n) (Set.range (sampleKnots γ₀ (M n))) + β * curveLen γ₀ := fun n ↦ by
    rw [ppcDiscrete_apply]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (discreteLen_sampleKnots_le hγ₀ (M n)) hβ)
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun n ↦ ppcDiscrete (Λ n) β (sampleKnots γ₀ (M n))) :=
    ⟨0, fun a ha ↦ by
      rw [eventually_map] at ha
      obtain ⟨n, hn⟩ := ha.exists
      exact (ppcDiscrete_nonneg (Λ n) hβ _).trans hn⟩
  exact (limsup_le_limsup (Eventually.of_forall hle) hcobdd hup.isBoundedUnder_le).trans_eq
    hup.limsup_eq

/-- Discrete-to-continuum convergence of principal curve minimizers (`thm:discrete-to-continuum`,
`main.tex:946-964, 2829-2878`). -/
theorem discrete_to_continuum {X : Type*} [MetricSpace X] [CompactSpace X] [IsGeodesicSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {Λ : ℕ → ProbabilityMeasure X}
    {Λ₀ : ProbabilityMeasure X} (hΛ : Tendsto Λ atTop (𝓝 Λ₀)) {β : ℝ} (hβ : 0 < β)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {knots_star : ∀ n, Fin (M n + 1) → X}
    (hmin : ∀ n, IsMinOn (ppcDiscrete (Λ n) β) Set.univ (knots_star n)) :
    (∃ (φ : ℕ → ℕ) (γ₀ : C(I, X)),
      StrictMono φ ∧ HasConstSpeed γ₀ ∧
      Tendsto ((fun n ↦ piecewiseGeodesicConstSpeed (knots_star n)) ∘ φ) atTop (𝓝 γ₀) ∧
      IsPPCMinimizer Λ₀ β γ₀ ∧
      Tendsto (fun k ↦ curveLen (piecewiseGeodesicConstSpeed (knots_star (φ k)))) atTop
        (𝓝 (curveLen γ₀))) ∧
    (∀ (φ : ℕ → ℕ) (γ₀ : C(I, X)),
      StrictMono φ →
      Tendsto ((fun n ↦ piecewiseGeodesicConstSpeed (knots_star n)) ∘ φ) atTop (𝓝 γ₀) →
      IsACCurve γ₀ →
      IsPPCMinimizer Λ₀ β γ₀ ∧ HasConstSpeed γ₀ ∧
        Tendsto (fun k ↦ curveLen (piecewiseGeodesicConstSpeed (knots_star (φ k)))) atTop
          (𝓝 (curveLen γ₀))) := by
  let γ_star : ℕ → C(I, X) := fun n ↦ piecewiseGeodesicConstSpeed (knots_star n)
  obtain ⟨x₀⟩ := Λ₀.nonempty
  have hdisc_le_diam : ∀ n, ppcDiscrete (Λ n) β (knots_star n) ≤
      (Metric.diam (Set.univ : Set X)) ^ 2 := fun n ↦
    (hmin n (mem_univ _)).trans (ppcDiscrete_le_diam_sq (Λ n) β x₀)
  have hpart2 : ∀ (φ : ℕ → ℕ) (γ₀ : C(I, X)), StrictMono φ →
      Tendsto (γ_star ∘ φ) atTop (𝓝 γ₀) → IsACCurve γ₀ →
      IsPPCMinimizer Λ₀ β γ₀ ∧ HasConstSpeed γ₀ ∧
        Tendsto (fun k ↦ curveLen (γ_star (φ k))) atTop (𝓝 (curveLen γ₀)) := by
    intro φ γ₀ hφ hlim hac₀
    have hΛφ : Tendsto (Λ ∘ φ) atTop (𝓝 Λ₀) := hΛ.comp hφ.tendsto_atTop
    have hMφ : Tendsto (M ∘ φ) atTop atTop := hM.comp hφ.tendsto_atTop
    have hbdd_up : IsBoundedUnder (· ≤ ·) atTop
        (fun k ↦ ppcDiscrete (Λ (φ k)) β (knots_star (φ k))) :=
      ⟨(Metric.diam (Set.univ : Set X)) ^ 2, eventually_map.mpr
        (Eventually.of_forall fun k ↦ hdisc_le_diam (φ k))⟩
    have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop
        (fun k ↦ ppcDiscrete (Λ (φ k)) β (knots_star (φ k))) :=
      ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦ ppcDiscrete_nonneg (Λ (φ k)) hβ.le _)⟩
    have hstep1 := discrete_to_continuum_step1 hΛ hβ knots_star hφ hlim hac₀
      hbdd_up.isCoboundedUnder_ge
    have hbound_eta : ∀ (η : C(I, X)), HasConstSpeed η →
        limsup (fun k ↦ ppcDiscrete (Λ (φ k)) β (knots_star (φ k))) atTop ≤ ppc Λ₀ β η := by
      intro η hη
      have hle_k : ∀ k, ppcDiscrete (Λ (φ k)) β (knots_star (φ k)) ≤
          ppcDiscrete (Λ (φ k)) β (sampleKnots η (M (φ k))) :=
        fun k ↦ hmin (φ k) (mem_univ _)
      have hbdd_samp : IsBoundedUnder (· ≤ ·) atTop
          (fun k ↦ ppcDiscrete (Λ (φ k)) β (sampleKnots η (M (φ k)))) :=
        ⟨(Metric.diam (Set.univ : Set X)) ^ 2 + β * curveLen η,
          eventually_map.mpr (Eventually.of_forall fun k ↦ by
            rw [ppcDiscrete_apply]
            exact add_le_add (ppcFitSet_le_diam_sq _ _)
              (mul_le_mul_of_nonneg_left (discreteLen_sampleKnots_le hη _) hβ.le))⟩
      exact (limsup_le_limsup (Eventually.of_forall hle_k) hbdd_ge.isCoboundedUnder_le
        hbdd_samp).trans (discrete_to_continuum_step2 hΛφ hβ.le hMφ hη)
    have hmin₀ : IsPPCMinimizer Λ₀ β γ₀ := by
      rw [isPPCMinimizer_iff]
      refine ⟨hac₀, fun η hη ↦ ?_⟩
      let η_hat := constSpeedReparam η
      have h1 := hstep1.1.trans hstep1.2
      have h2 := liminf_le_limsup hbdd_up hbdd_ge
      have h3 := hbound_eta η_hat (constSpeedReparam_hasConstSpeed hη)
      exact h1.trans (h2.trans (h3.trans_eq (ppc_constSpeedReparam Λ₀ β hη)))
    have hlen_tend : Tendsto (fun k ↦ curveLen (γ_star (φ k))) atTop (𝓝 (curveLen γ₀)) := by
      let γ₀_hat := constSpeedReparam γ₀
      have hppc_eq : ppc Λ₀ β γ₀_hat = ppc Λ₀ β γ₀ := ppc_constSpeedReparam Λ₀ β hac₀
      have hsup_disc : limsup (fun k ↦ ppcDiscrete (Λ (φ k)) β (knots_star (φ k))) atTop ≤
          ppc Λ₀ β γ₀ :=
        (hbound_eta γ₀_hat (constSpeedReparam_hasConstSpeed hac₀)).trans_eq hppc_eq
      have hle_ppc : ∀ k, ppc (Λ (φ k)) β (γ_star (φ k)) ≤
          ppcDiscrete (Λ (φ k)) β (knots_star (φ k)) :=
        fun k ↦ ppc_piecewiseGeodesicConstSpeed_le (Λ (φ k)) β _
      have hbdd_ppc_ge : IsBoundedUnder (· ≥ ·) atTop
          (fun k ↦ ppc (Λ (φ k)) β (γ_star (φ k))) :=
        ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦ ppc_nonneg (Λ (φ k)) hβ.le _)⟩
      have hsup_ppc : limsup (fun k ↦ ppc (Λ (φ k)) β (γ_star (φ k))) atTop ≤ ppc Λ₀ β γ₀ :=
        (limsup_le_limsup (Eventually.of_forall hle_ppc) hbdd_ppc_ge.isCoboundedUnder_le
          hbdd_up).trans hsup_disc
      have hbdd_ppc_up : IsBoundedUnder (· ≤ ·) atTop
          (fun k ↦ ppc (Λ (φ k)) β (γ_star (φ k))) :=
        ⟨(Metric.diam (Set.univ : Set X)) ^ 2, eventually_map.mpr
          (Eventually.of_forall fun k ↦ (hle_ppc k).trans (hdisc_le_diam (φ k)))⟩
      have hppc_tend : Tendsto (fun k ↦ ppc (Λ (φ k)) β (γ_star (φ k))) atTop
          (𝓝 (ppc Λ₀ β γ₀)) :=
        tendsto_of_le_liminf_of_limsup_le hstep1.1 hsup_ppc hbdd_ppc_up
      have hfit_tend : Tendsto (fun k ↦ ppcFit (Λ (φ k)) (γ_star (φ k))) atTop
          (𝓝 (ppcFit Λ₀ γ₀)) :=
        ppcFit_tendsto hΛφ hlim
      have hmul : Tendsto (fun k ↦ β * curveLen (γ_star (φ k))) atTop
          (𝓝 (β * curveLen γ₀)) := by
        have hlim_eq : ppc Λ₀ β γ₀ - ppcFit Λ₀ γ₀ = β * curveLen γ₀ := by
          rw [ppc_def, add_sub_cancel_left]
        rw [← hlim_eq]
        refine (hppc_tend.sub hfit_tend).congr fun k ↦ ?_
        rw [ppc_def, add_sub_cancel_left]
      simpa [mul_comm, hβ.ne'] using hmul.div_const β
    have hcs₀ : HasConstSpeed γ₀ :=
      hasConstSpeed_of_tendsto_of_tendsto_curveLen (γ_star ∘ φ) γ₀
        (fun k ↦ piecewiseGeodesicConstSpeed_hasConstSpeed _)
        (fun t ↦ (continuous_eval_const t).tendsto γ₀ |>.comp hlim) hlen_tend
    exact ⟨hmin₀, hcs₀, hlen_tend⟩
  have hbdd_len : BddAbove (Set.range (curveLen ∘ γ_star)) := by
    refine ⟨(Metric.diam (Set.univ : Set X)) ^ 2 / β, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 : β * curveLen (γ_star n) ≤ ppcDiscrete (Λ n) β (knots_star n) := by
      dsimp only [γ_star]
      rw [ppcDiscrete_apply, piecewiseGeodesicConstSpeed_curveLen, ← discreteLen_apply]
      exact le_add_of_nonneg_left (ppcFitSet_nonneg _ _)
    exact (le_div_iff₀' hβ).mpr (h1.trans (hdisc_le_diam n))
  obtain ⟨φ, γ₀, hφ, hac₀, hlim, _⟩ :=
    curveLen_compact_of_constSpeed_bdd γ_star
      (fun n ↦ piecewiseGeodesicConstSpeed_hasConstSpeed _) hbdd_len
  obtain ⟨hmin₀, hcs₀, hlen₀⟩ := hpart2 φ γ₀ hφ hlim hac₀
  exact ⟨⟨φ, γ₀, hφ, hcs₀, hlim, hmin₀, hlen₀⟩, hpart2⟩

/-- Simultaneous `(N_j, K_j)` double-sequence specialization of `discrete_to_continuum`
(`thm:discrete-to-continuum`, `main.tex:946-964`). -/
theorem discrete_to_continuum_seq {X : Type*} [MetricSpace X] [CompactSpace X]
    [IsGeodesicSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {Λ : ℕ → ProbabilityMeasure X} {Λ₀ : ProbabilityMeasure X}
    (hΛ : Tendsto Λ atTop (𝓝 Λ₀)) {β : ℝ} (hβ : 0 < β)
    {N M : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hM : Tendsto M atTop atTop)
    {knots_star : ∀ j, Fin (M j + 1) → X}
    (hmin : ∀ j, IsMinOn (ppcDiscrete (Λ (N j)) β) Set.univ (knots_star j)) :
    (∃ (φ : ℕ → ℕ) (γ₀ : C(I, X)),
      StrictMono φ ∧ HasConstSpeed γ₀ ∧
      Tendsto ((fun j ↦ piecewiseGeodesicConstSpeed (knots_star j)) ∘ φ) atTop (𝓝 γ₀) ∧
      IsPPCMinimizer Λ₀ β γ₀ ∧
      Tendsto (fun k ↦ curveLen (piecewiseGeodesicConstSpeed (knots_star (φ k)))) atTop
        (𝓝 (curveLen γ₀))) ∧
    (∀ (φ : ℕ → ℕ) (γ₀ : C(I, X)),
      StrictMono φ →
      Tendsto ((fun j ↦ piecewiseGeodesicConstSpeed (knots_star j)) ∘ φ) atTop (𝓝 γ₀) →
      IsACCurve γ₀ →
      IsPPCMinimizer Λ₀ β γ₀ ∧ HasConstSpeed γ₀ ∧
        Tendsto (fun k ↦ curveLen (piecewiseGeodesicConstSpeed (knots_star (φ k)))) atTop
          (𝓝 (curveLen γ₀))) :=
  discrete_to_continuum (hΛ.comp hN) hβ hM hmin

end DiscreteToContinuum

end Papers.arxiv_2505_04168
