module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keonhee Lee, Seunghee Lee, C. A. Morales,
   "Topological stability from a measurable viewpoint", arXiv:2510.22246,
   https://arxiv.org/abs/2510.22246v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22246.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.MeasureTheory.Measure.Support
import PaperLib.Topology.BorsukUlam.ChartBallMetric
import Mathlib.Topology.LocallyFinite

/-!
# Shadowing for Finitely Supported Stable Measures on Closed Manifolds

This module formalizes the manifold shadowing and finitely supported measure results of Keonhee
Lee, Seunghee Lee, and C. A. Morales, *Topological stability from a measurable viewpoint*
(`arXiv:2510.22246`), inside `namespace Papers.arxiv_2510_22246`:

1. **Atoms and supports of finitely supported measures**: characterization of `measureAtoms μ`,
   `(μ : Measure M).support`, and closed-ball positivity `{x | ∀ δ > 0, 0 < μ (B[x, δ])}` for
   every finitely supported Borel probability measure `μ` on a metric space.
2. **Shin's criterion for finitely supported measures**: if `μ` is finitely supported and all
   atoms (equivalently, all points in `(μ : Measure M).support`) belong to `shadowablePts (⇑f)`,
   then `HasMuShadowing f μ`.
3. **Koo–Lee–Morales pointwise stability vs. shadowability**: on a compact metric topological
   manifold `M` of dimension `d ≥ 1`, every point in `topologicallyStablePts f` belongs to
   `shadowablePts (⇑f)`, proved via compactness reduction to finite pseudo-orbits, Lebesgue-number
   chart-ball coverings, perturbation to pairwise distinct orbit points, and convex interpolation in
   Euclidean chart coordinates (`ChartedSpace.adaptedBallHomeomorph`).
4. **Main manifold result**: on a compact metric topological manifold `M` of dimension `d ≥ 2`,
   every homeomorphism `f : M ≃ₜ M` that is `μ`-topologically stable for a finitely supported Borel
   probability measure `μ` has the `μ`-shadowing property, yielding
   $\mathcal{M}_{fs}(M) \cap \mathcal{M}_{top}(f) \subseteq \mathcal{M}_{sh}(f)$.

## Main declarations (in `Papers.arxiv_2510_22246`)

- `measureAtoms_eq_range_of_eq_finset_sum_dirac`
- `support_eq_measureAtoms_of_isFinitelySupportedProbMeasure`
- `closedBall_pos_eq_measureAtoms_of_isFinitelySupportedProbMeasure`
- `hasMuShadowing_of_isFinitelySupportedProbMeasure_of_subset_shadowablePts`
- `hasMuShadowing_of_isFinitelySupportedProbMeasure_of_support_subset_shadowablePts`
- `topologicallyStablePts_subset_shadowablePts`
- `topologicallyStablePts_subset_shadowablePts_of_homeomorph`
- `hasMuShadowing_of_isFinitelySupportedProbMeasure_of_isMuTopologicallyStable`
- `finitelySupportedMeasures_inter_topologicallyStableMeasures_subset_shadowingMeasures`

## Source correspondence

- `topological_stability_from_a_measurable_viewpoint_arxiv1.tex`:
  - §1.3, Main Theorem Item (3) (lines 374–377):
    `finitelySupportedMeasures_inter_topologicallyStableMeasures_subset_shadowingMeasures`.
  - §2, Lemma 5 (`\label{louis}`, lines 628–648):
    `support_eq_measureAtoms_of_isFinitelySupportedProbMeasure`,
    `closedBall_pos_eq_measureAtoms_of_isFinitelySupportedProbMeasure`,
    `hasMuShadowing_of_isFinitelySupportedProbMeasure_of_isMuTopologicallyStable`.
  - External cited results proved directly under standard Lean axioms:
    - Koo–Lee–Morales (2018, Lemma 3.11): `topologicallyStablePts_subset_shadowablePts`,
      `topologicallyStablePts_subset_shadowablePts_of_homeomorph`.
    - Shin (2019, Lemma 2.5):
      `hasMuShadowing_of_isFinitelySupportedProbMeasure_of_subset_shadowablePts`,
      `hasMuShadowing_of_isFinitelySupportedProbMeasure_of_support_subset_shadowablePts`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_22246

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Support and atoms of finitely supported probability measures -/

section FinitelySupportedSupport

/-- For a finite positive-weight combination $\sum_{i : \mathrm{Fin}\,k} t_i \delta_{p_i}$ of Dirac
measures, the atom set $A(\mu)$ equals the range of `p`. -/
theorem measureAtoms_eq_range_of_eq_finset_sum_dirac
    {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
    {μ : ProbabilityMeasure M} {k : ℕ} {t : Fin k → ℝ≥0} {p : Fin k → M}
    (ht_pos : ∀ i : Fin k, 0 < t i)
    (hμ : (μ : Measure M) = ∑ i : Fin k, (t i : ℝ≥0∞) • Measure.dirac (p i)) :
    measureAtoms μ = Set.range p := by
  ext x
  rw [mem_measureAtoms_iff, hμ, sum_apply, pos_iff_ne_zero, Ne, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, smul_apply, smul_eq_mul, mul_eq_zero,
    ENNReal.coe_eq_zero, Measure.dirac_apply]
  constructor
  · intro hx
    by_contra hnot
    apply hx
    intro i
    by_cases hpi : p i = x
    · exact False.elim (hnot ⟨i, hpi⟩)
    · right
      exact Set.indicator_of_notMem (by simp [hpi]) _
  · rintro ⟨i, rfl⟩ hall
    rcases hall i with hti | hdir
    · exact (ht_pos i).ne' hti
    · simp at hdir

private lemma support_eq_forall_closedBall_pos
    {M : Type*} [MetricSpace M] [MeasurableSpace M] (μ : Measure M) :
    μ.support = {x : M | ∀ δ > 0, 0 < μ (Metric.closedBall x δ)} := by
  ext x
  constructor
  · intro hx δ hδ
    exact (Measure.mem_support_iff_forall x).mp hx (Metric.closedBall x δ)
      (Metric.closedBall_mem_nhds x hδ)
  · intro hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hsub : Metric.closedBall x (δ / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball
    exact lt_of_lt_of_le (hx (δ / 2) (half_pos hδ)) (measure_mono hsub)

/-- For a finitely supported Borel probability measure `μ` on a metric space `M`, the measure
support `(μ : Measure M).support` coincides with the set of atoms `measureAtoms μ`. -/
theorem support_eq_measureAtoms_of_isFinitelySupportedProbMeasure
    {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ : ProbabilityMeasure M} (hμ : IsFinitelySupportedProbMeasure μ) :
    (μ : Measure M).support = measureAtoms μ := by
  obtain ⟨k, t, p, ht_pos, _, hμ_eq⟩ := hμ
  have hatoms : measureAtoms μ = Set.range p :=
    measureAtoms_eq_range_of_eq_finset_sum_dirac ht_pos hμ_eq
  refine Set.Subset.antisymm ?_ ?_
  · rw [hatoms]
    refine Measure.support_subset_of_isClosed (Set.finite_range p).isClosed ?_
    rw [mem_ae_iff, hμ_eq, sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply,
      Set.indicator_of_notMem (by simp : p i ∉ (Set.range p)ᶜ), mul_zero]
  · intro x hx
    rw [mem_measureAtoms_iff] at hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    exact lt_of_lt_of_le hx (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))

/-- For a finitely supported Borel probability measure `μ` on a metric space `M`, the closed-ball
support $\{x \in M \mid \forall \delta > 0,\, \mu(B[x, \delta]) > 0\}$ coincides with
`measureAtoms μ`. -/
theorem closedBall_pos_eq_measureAtoms_of_isFinitelySupportedProbMeasure
    {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ : ProbabilityMeasure M} (hμ : IsFinitelySupportedProbMeasure μ) :
    {x : M | ∀ δ > 0, 0 < (μ : Measure M) (Metric.closedBall x δ)} = measureAtoms μ := by
  rw [← support_eq_forall_closedBall_pos (μ : Measure M)]
  exact support_eq_measureAtoms_of_isFinitelySupportedProbMeasure hμ

end FinitelySupportedSupport

/-! ### $\mu$-shadowing for finitely supported measures on shadowable points -/

section FinitelySupportedShadowing

/-- If `μ` is a finitely supported Borel probability measure whose atoms are all shadowable points
for `f`, then `f` has the `μ`-shadowing property. -/
theorem hasMuShadowing_of_isFinitelySupportedProbMeasure_of_subset_shadowablePts
    {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {f : C(M, M)} {μ : ProbabilityMeasure M}
    (hμ : IsFinitelySupportedProbMeasure μ)
    (hsub : measureAtoms μ ⊆ shadowablePts (⇑f)) :
    HasMuShadowing f μ := by
  obtain ⟨k, t, p, ht_pos, ht_sum, hμ_eq⟩ := hμ
  have hk : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst hk_eq
    simp at ht_sum
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hatoms : measureAtoms μ = Set.range p :=
    measureAtoms_eq_range_of_eq_finset_sum_dirac ht_pos hμ_eq
  have hp_sh : ∀ i : Fin k, IsShadowablePt (⇑f) (p i) := by
    intro i
    exact hsub (hatoms ▸ Set.mem_range_self i)
  intro ε hε
  choose δ_fn hδ_pos hδ_trace using fun i : Fin k ↦ hp_sh i ε hε
  let δ : ℝ := (Finset.univ : Finset (Fin k)).inf' hne δ_fn
  have hδ : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    exact fun i _ ↦ hδ_pos i
  let B : Set M := Set.range p
  have hBm : MeasurableSet B := (Set.finite_range p).isClosed.measurableSet
  have hB1 : (μ : Measure M) B = 1 := by
    rw [hμ_eq, sum_apply]
    have hterm : ∀ i : Fin k,
        ((t i : ℝ≥0∞) • Measure.dirac (p i)) B = (t i : ℝ≥0∞) := fun i ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_range_self i), mul_one]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    exact_mod_cast ht_sum
  refine ⟨δ, hδ, B, hBm, hB1, fun x hx0 hx_po ↦ ?_⟩
  obtain ⟨i, hi⟩ := hx0
  exact hδ_trace i x hi.symm fun n ↦
    (hx_po n).trans (Finset.inf'_le _ (Finset.mem_univ i))

/-- If `μ` is a finitely supported Borel probability measure whose support is contained in the
shadowable points of `f`, then `f` has the `μ`-shadowing property. -/
theorem hasMuShadowing_of_isFinitelySupportedProbMeasure_of_support_subset_shadowablePts
    {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {f : C(M, M)} {μ : ProbabilityMeasure M}
    (hμ : IsFinitelySupportedProbMeasure μ)
    (hsub : (μ : Measure M).support ⊆ shadowablePts (⇑f)) :
    HasMuShadowing f μ :=
  hasMuShadowing_of_isFinitelySupportedProbMeasure_of_subset_shadowablePts hμ
    ((support_eq_measureAtoms_of_isFinitelySupportedProbMeasure hμ) ▸ hsub)

end FinitelySupportedShadowing

/-! ### Pointwise topological stability implies shadowability on closed manifolds -/

section ManifoldPointwiseShadowing

private lemma infinite_ball_of_chartedSpace
    {d : ℕ} (hd : 1 ≤ d) {M : Type*} [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (x : M) {η : ℝ} (hη : 0 < η) :
    (Metric.ball x η).Infinite := by
  let ν₀ : ℝ := ChartedSpace.adaptedChartRadius d x
  have hν₀ : 0 < ν₀ := ChartedSpace.adaptedChartRadius_pos d x
  obtain ⟨ρ₀, hρ₀, hball_sub⟩ :=
    ChartedSpace.exists_dist_lt_of_adaptedDist_lt_of_compactSpace d x hη
  let ρ : ℝ := min ρ₀ ν₀
  have hρ_pos : 0 < ρ := lt_min hρ₀ hν₀
  have hρ_le : ρ ≤ ν₀ := min_le_right ρ₀ ν₀
  let e := ChartedSpace.adaptedBallHomeomorph d x hρ_le
  let i₀ : Fin d := ⟨0, hd⟩
  let vec : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ (ρ / ((k : ℝ) + 2)) • EuclideanSpace.single i₀ (1 : ℝ)
  have hvec_mem : ∀ k : ℕ, vec k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ := fun k ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [vec]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
    exact div_lt_self hρ_pos (by linarith)
  let seq : ℕ → M := fun k ↦ (e.symm ⟨vec k, hvec_mem k⟩).1
  have hseq_inj : Function.Injective seq := by
    intro j k hjk
    have hcoe : (e.symm ⟨vec j, hvec_mem j⟩) = e.symm ⟨vec k, hvec_mem k⟩ :=
      Subtype.ext hjk
    have hvec_eq : vec j = vec k := congrArg Subtype.val (e.symm.injective hcoe)
    have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i₀) hvec_eq
    simp only [vec, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one] at hcoord
    have hden_j : (j : ℝ) + 2 ≠ 0 := by positivity
    have hden_k : (k : ℝ) + 2 ≠ 0 := by positivity
    have hcast : (j : ℝ) = (k : ℝ) := by
      rw [div_eq_div_iff hden_j hden_k] at hcoord
      nlinarith [hρ_pos]
    exact Nat.cast_injective hcast
  have hseq_mem : ∀ k : ℕ, seq k ∈ Metric.ball x η := fun k ↦ by
    rw [Metric.mem_ball]
    refine hball_sub (seq k) x ?_
    have had : seq k ∈ ChartedSpace.adaptedBall d x ρ := (e.symm ⟨vec k, hvec_mem k⟩).2
    rw [ChartedSpace.adaptedBall_def] at had
    exact had.trans_le (min_le_left ρ₀ ν₀)
  exact (Set.infinite_range_of_injective hseq_inj).mono (Set.range_subset_iff.mpr hseq_mem)

private lemma exists_injective_pseudoOrbit_perturbation
    {d : ℕ} (hd : 1 ≤ d) {M : Type*} [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    {x : ℕ → M} {p : M} (hx0 : x 0 = p) {η : ℝ} (hη : 0 < η) :
    ∀ m : ℕ, ∃ y : Fin (m + 1) → M,
      y 0 = p ∧ Function.Injective y ∧ ∀ k : Fin (m + 1), dist (y k) (x k.1) < η
  | 0 => by
    refine ⟨fun _ ↦ p, rfl, fun i j _ ↦ Fin.ext (by omega), fun k ↦ ?_⟩
    rw [Fin.eq_zero k, Fin.val_zero, hx0, dist_self]
    exact hη
  | m + 1 => by
    classical
    obtain ⟨y, hy0, hy_inj, hy_dist⟩ :=
      exists_injective_pseudoOrbit_perturbation hd hx0 hη m
    let F : Finset M := Finset.univ.image y
    obtain ⟨z, hz_ball, hz_notMem⟩ :=
      (infinite_ball_of_chartedSpace hd (x (m + 1)) hη).exists_notMem_finset F
    have hz_ne : ∀ k : Fin (m + 1), y k ≠ z := fun k hEq ↦
      hz_notMem (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hEq⟩)
    refine ⟨Fin.snoc y z, ?_, ?_, ?_⟩
    · have h0 : (0 : Fin (m + 2)) = Fin.castSucc (0 : Fin (m + 1)) := rfl
      rw [h0, Fin.snoc_castSucc, hy0]
    · intro i j
      refine Fin.lastCases (fun hij ↦ ?_) (fun i' hij ↦ ?_) i
      · refine Fin.lastCases (fun _ ↦ rfl) (fun j' h ↦ ?_) j hij
        rw [Fin.snoc_last, Fin.snoc_castSucc] at h
        exact False.elim (hz_ne j' h.symm)
      · refine Fin.lastCases (fun h ↦ ?_) (fun j' h ↦ ?_) j hij
        · rw [Fin.snoc_castSucc, Fin.snoc_last] at h
          exact False.elim (hz_ne i' h)
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
          exact congrArg Fin.castSucc (hy_inj h)
    · intro k
      refine Fin.lastCases ?_ (fun k' ↦ ?_) k
      · simpa using Metric.mem_ball.mp hz_ball
      · simpa using hy_dist k'

private lemma congr_subtype_fn
    {M : Type*} {ι : Type*} {s : ι → Set M} {F : ∀ i, ↥(s i) → M}
    {i j : ι} (hij : i = j) {q : M} (hi : q ∈ s i) (hj : q ∈ s j) :
    F i ⟨q, hi⟩ = F j ⟨q, hj⟩ := by
  subst hij
  rfl

private lemma exists_continuousMap_near_exact_orbit
    {d : ℕ} {M : Type*} [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (f : C(M, M)) {δ₀ lam : ℝ} (hδ₀ : 0 < δ₀) (hlam : 0 < lam)
    {r : M → ℝ} (hr_le : ∀ c : M, r c ≤ ChartedSpace.adaptedChartRadius d c)
    (hW_ball : ∀ c : M, ChartedSpace.adaptedBall d c (r c) ⊆ Metric.ball c (δ₀ / 2))
    {N : ℕ} (hN : 0 < N) {y : Fin (N + 1) → M} (hy_inj : Function.Injective y)
    (hy_step : ∀ i : Fin N, dist (f (y i.castSucc)) (y i.succ) < lam) {c : Fin N → M}
    (hc : ∀ i : Fin N,
      Metric.ball (f (y i.castSucc)) lam ⊆ ChartedSpace.adaptedBall d (c i) (r (c i))) :
    ∃ g : C(M, M), c0Dist f g ≤ δ₀ ∧ ∀ i : Fin N, g (y i.castSucc) = y i.succ := by
  classical
  have hcont_at : ∀ i : Fin N, ∃ ρ > 0,
      ∀ q : M, dist q (y i.castSucc) < ρ → dist (f q) (f (y i.castSucc)) < lam :=
    fun i ↦ Metric.continuousAt_iff.mp f.continuous.continuousAt lam hlam
  choose ρ hρ_pos hρ_cont using hcont_at
  let pairGap : Fin N × Fin N → ℝ :=
    fun p ↦ if p.1 = p.2 then 1 else dist (y p.1.castSucc) (y p.2.castSucc) / 3
  have hgap_pos : ∀ p : Fin N × Fin N, 0 < pairGap p := fun p ↦ by
    dsimp [pairGap]
    split_ifs with hEq
    · exact zero_lt_one
    · have hne : y p.1.castSucc ≠ y p.2.castSucc :=
        hy_inj.ne (Fin.castSucc_injective N |>.ne hEq)
      exact div_pos (dist_pos.mpr hne) (by norm_num)
  have hneN : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hneP : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
  let r_cont : ℝ := (Finset.univ : Finset (Fin N)).inf' hneN (fun i ↦ ρ i / 2)
  let r_sep : ℝ := (Finset.univ : Finset (Fin N × Fin N)).inf' hneP pairGap
  let r₀ : ℝ := min r_cont r_sep
  have hr₀_pos : 0 < r₀ := by
    refine lt_min ?_ ?_
    · rw [Finset.lt_inf'_iff]
      exact fun i _ ↦ half_pos (hρ_pos i)
    · rw [Finset.lt_inf'_iff]
      exact fun p _ ↦ hgap_pos p
  let D : Fin N → Set M := fun i ↦ Metric.closedBall (y i.castSucc) r₀
  have hD_closed : ∀ i : Fin N, IsClosed (D i) := fun _ ↦ Metric.isClosed_closedBall
  have hD_disj : ∀ {i j : Fin N}, i ≠ j → Disjoint (D i) (D j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro q hqi hqj
    have hr_le_gap : r₀ ≤ pairGap (i, j) :=
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ (i, j)))
    have hgap_eq : pairGap (i, j) = dist (y i.castSucc) (y j.castSucc) / 3 := by
      dsimp [pairGap]
      exact ite_eq_right (fun h ↦ False.elim (hij h))
    have hle1 : dist q (y i.castSucc) ≤ r₀ := Metric.mem_closedBall.mp hqi
    have hle2 : dist q (y j.castSucc) ≤ r₀ := Metric.mem_closedBall.mp hqj
    have htri : dist (y i.castSucc) (y j.castSucc) ≤ 2 * r₀ := by
      calc dist (y i.castSucc) (y j.castSucc)
          ≤ dist (y i.castSucc) q + dist q (y j.castSucc) := dist_triangle _ _ _
        _ = dist q (y i.castSucc) + dist q (y j.castSucc) := by rw [dist_comm (y i.castSucc) q]
        _ ≤ r₀ + r₀ := add_le_add hle1 hle2
        _ = 2 * r₀ := by ring
    have hlt_d : 0 < dist (y i.castSucc) (y j.castSucc) :=
      dist_pos.mpr (hy_inj.ne (Fin.castSucc_injective N |>.ne hij))
    linarith
  have hfq_mem : ∀ (i : Fin N) {q : M},
      q ∈ D i → f q ∈ ChartedSpace.adaptedBall d (c i) (r (c i)) := by
    intro i q hq
    apply hc i
    rw [Metric.mem_ball]
    refine hρ_cont i q ?_
    have hr_le_ρ : r₀ ≤ ρ i / 2 :=
      (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
    exact (Metric.mem_closedBall.mp hq).trans_lt (hr_le_ρ.trans_lt (half_lt_self (hρ_pos i)))
  have hsucc_mem : ∀ i : Fin N,
      y i.succ ∈ ChartedSpace.adaptedBall d (c i) (r (c i)) := fun i ↦ by
    apply hc i
    rw [Metric.mem_ball, dist_comm]
    exact hy_step i
  let ψ : ∀ i : Fin N,
      ↥(ChartedSpace.adaptedBall d (c i) (r (c i))) ≃ₜ
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r (c i)) :=
    fun i ↦ ChartedSpace.adaptedBallHomeomorph d (c i) (hr_le (c i))
  let θ : Fin N → M → ℝ := fun i q ↦ max 0 (1 - dist q (y i.castSucc) / r₀)
  have hθ_nonneg : ∀ i q, 0 ≤ θ i q := fun _ _ ↦ le_max_left _ _
  have hθ_le_one : ∀ i q, θ i q ≤ 1 := fun i q ↦ by
    refine max_le zero_le_one ?_
    have hdiv : 0 ≤ dist q (y i.castSucc) / r₀ := div_nonneg dist_nonneg hr₀_pos.le
    linarith
  let pt : ∀ i : Fin N, ↥(D i) → EuclideanSpace ℝ (Fin d) := fun i q ↦
    (1 - θ i q.1) • (ψ i ⟨f q.1, hfq_mem i q.2⟩ : EuclideanSpace ℝ (Fin d)) +
      θ i q.1 • (ψ i ⟨y i.succ, hsucc_mem i⟩ : EuclideanSpace ℝ (Fin d))
  have hpt_mem : ∀ (i : Fin N) (q : ↥(D i)),
      pt i q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r (c i)) := by
    intro i q
    exact (convex_ball (0 : EuclideanSpace ℝ (Fin d)) (r (c i)))
      (ψ i ⟨f q.1, hfq_mem i q.2⟩).2
      (ψ i ⟨y i.succ, hsucc_mem i⟩).2
      (sub_nonneg.mpr (hθ_le_one i q.1))
      (hθ_nonneg i q.1)
      (sub_add_cancel _ _)
  let g_loc : ∀ i : Fin N, ↥(D i) → M :=
    fun i q ↦ ((ψ i).symm ⟨pt i q, hpt_mem i q⟩).1
  have hg_loc_cont : ∀ i : Fin N, Continuous (g_loc i) := by
    intro i
    have hθ_cont : Continuous (fun q : ↥(D i) ↦ θ i q.1) :=
      continuous_const.max (continuous_const.sub
        ((continuous_subtype_val.dist continuous_const).div_const r₀))
    have hu_cont : Continuous
        (fun q : ↥(D i) ↦ (ψ i ⟨f q.1, hfq_mem i q.2⟩ : EuclideanSpace ℝ (Fin d))) :=
      continuous_subtype_val.comp ((ψ i).continuous.comp
        ((f.continuous.comp continuous_subtype_val).subtype_mk _))
    have hpt_cont : Continuous (pt i) :=
      ((continuous_const.sub hθ_cont).smul hu_cont).add (hθ_cont.smul continuous_const)
    exact continuous_subtype_val.comp ((ψ i).symm.continuous.comp (hpt_cont.subtype_mk _))
  let g : M → M := fun q ↦
    if h : ∃ i : Fin N, q ∈ D i then g_loc h.choose ⟨q, h.choose_spec⟩ else f q
  have hg_on_D : ∀ (i : Fin N) {q : M} (hq : q ∈ D i), g q = g_loc i ⟨q, hq⟩ := by
    intro i q hq
    have hex : ∃ j : Fin N, q ∈ D j := ⟨i, hq⟩
    change (if h : ∃ j : Fin N, q ∈ D j then g_loc h.choose ⟨q, h.choose_spec⟩ else f q) = _
    rw [dite_eq_left hex]
    have hij : hex.choose = i := by
      by_contra hne
      exact (Set.disjoint_left.mp (hD_disj hne) hex.choose_spec) hq
    exact congr_subtype_fn hij hex.choose_spec hq
  let D₀ : Set M := (⋃ i : Fin N, Metric.ball (y i.castSucc) r₀)ᶜ
  have hD₀_closed : IsClosed D₀ :=
    isClosed_compl_iff.mpr (isOpen_iUnion fun _ ↦ Metric.isOpen_ball)
  have hg_on_D₀ : ∀ {q : M}, q ∈ D₀ → g q = f q := by
    intro q hq₀
    by_cases hex : ∃ i : Fin N, q ∈ D i
    · obtain ⟨i, hqi⟩ := hex
      rw [hg_on_D i hqi]
      have hnot_ball : q ∉ Metric.ball (y i.castSucc) r₀ := fun hb ↦
        hq₀ (Set.mem_iUnion.mpr ⟨i, hb⟩)
      have hge : r₀ ≤ dist q (y i.castSucc) :=
        not_lt.mp (by simpa [Metric.mem_ball] using hnot_ball)
      have hle : dist q (y i.castSucc) ≤ r₀ := Metric.mem_closedBall.mp hqi
      have heq : dist q (y i.castSucc) = r₀ := le_antisymm hle hge
      have hθ0 : θ i q = 0 := by
        dsimp [θ]
        rw [heq, div_self hr₀_pos.ne', sub_self, max_self]
      have hpt_eq : (⟨pt i ⟨q, hqi⟩, hpt_mem i ⟨q, hqi⟩⟩ :
          Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r (c i))) =
          ψ i ⟨f q, hfq_mem i hqi⟩ := by
        ext1
        dsimp [pt]
        rw [hθ0, sub_zero, one_smul, zero_smul, add_zero]
      dsimp [g_loc]
      rw [hpt_eq, (ψ i).symm_apply_apply]
    · change (if h : ∃ j : Fin N, q ∈ D j then g_loc h.choose ⟨q, h.choose_spec⟩ else f q) = _
      rw [dite_eq_right hex]
  let S : Option (Fin N) → Set M
    | none => D₀
    | some i => D i
  have hS_cov : ⋃ k : Option (Fin N), S k = Set.univ := by
    refine Set.eq_univ_of_forall fun q ↦ ?_
    by_cases hq₀ : q ∈ D₀
    · exact Set.mem_iUnion.mpr ⟨none, hq₀⟩
    · simp only [D₀, Set.mem_compl_iff, Set.mem_iUnion, not_exists, not_forall, not_not] at hq₀
      obtain ⟨i, hi⟩ := hq₀
      exact Set.mem_iUnion.mpr ⟨some i, Metric.ball_subset_closedBall hi⟩
  have hS_closed : ∀ k : Option (Fin N), IsClosed (S k)
    | none => hD₀_closed
    | some i => hD_closed i
  have hS_cont : ∀ k : Option (Fin N), ContinuousOn g (S k)
    | none => f.continuous.continuousOn.congr fun q hq ↦ hg_on_D₀ hq
    | some i => continuousOn_iff_continuous_domRestrict.mpr <| by
        have hres : (S (some i)).domRestrict g = g_loc i := funext fun ⟨q, hq⟩ ↦ hg_on_D i hq
        rw [hres]
        exact hg_loc_cont i
  have hg_cont : Continuous g :=
    (locallyFinite_of_finite S).continuous hS_cov hS_closed hS_cont
  refine ⟨⟨g, hg_cont⟩, ?_, ?_⟩
  · rw [c0Dist_le_iff hδ₀.le]
    intro q
    by_cases hex : ∃ i : Fin N, q ∈ D i
    · obtain ⟨i, hqi⟩ := hex
      have hfq_W : f q ∈ Metric.ball (c i) (δ₀ / 2) := hW_ball (c i) (hfq_mem i hqi)
      have hgq_W : g q ∈ Metric.ball (c i) (δ₀ / 2) := by
        rw [hg_on_D i hqi]
        exact hW_ball (c i) ((ψ i).symm ⟨pt i ⟨q, hqi⟩, hpt_mem i ⟨q, hqi⟩⟩).2
      have htri : dist (f q) (g q) < δ₀ / 2 + δ₀ / 2 := by
        calc dist (f q) (g q)
            ≤ dist (f q) (c i) + dist (c i) (g q) := dist_triangle _ _ _
          _ = dist (f q) (c i) + dist (g q) (c i) := by rw [dist_comm (c i) (g q)]
          _ < δ₀ / 2 + δ₀ / 2 := add_lt_add (Metric.mem_ball.mp hfq_W) (Metric.mem_ball.mp hgq_W)
      change dist (f q) (g q) ≤ δ₀
      linarith
    · change dist (f q)
        (if h : ∃ j : Fin N, q ∈ D j then g_loc h.choose ⟨q, h.choose_spec⟩ else f q) ≤ δ₀
      rw [dite_eq_right hex, dist_self]
      exact hδ₀.le
  · intro i
    have hyi : y i.castSucc ∈ D i := Metric.mem_closedBall_self hr₀_pos.le
    change g (y i.castSucc) = y i.succ
    rw [hg_on_D i hyi]
    have hθ1 : θ i (y i.castSucc) = 1 := by
      dsimp [θ]
      rw [dist_self, zero_div, sub_zero, max_eq_right zero_le_one]
    have hpt_eq : (⟨pt i ⟨y i.castSucc, hyi⟩, hpt_mem i ⟨y i.castSucc, hyi⟩⟩ :
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r (c i))) =
        ψ i ⟨y i.succ, hsucc_mem i⟩ := by
      ext1
      dsimp [pt]
      rw [hθ1, sub_self, zero_smul, zero_add, one_smul]
    dsimp [g_loc]
    rw [hpt_eq, (ψ i).symm_apply_apply]

/-- Koo–Lee–Morales theorem: on a compact metric topological manifold `M` of dimension `d ≥ 1`,
every topologically stable point of a continuous self-map `f : C(M, M)` is a shadowable point of
`f`. -/
theorem topologicallyStablePts_subset_shadowablePts
    {d : ℕ} (hd : 1 ≤ d) {M : Type*} [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (f : C(M, M)) :
    topologicallyStablePts f ⊆ shadowablePts (⇑f) := by
  intro p hp ε hε
  obtain ⟨δ₀, hδ₀, hstab⟩ := isTopologicallyStablePt_iff_forall_dist.mp hp (ε / 2) (half_pos hε)
  have hchart : ∀ c : M, ∃ r : ℝ,
      0 < r ∧ r ≤ ChartedSpace.adaptedChartRadius d c ∧
      ChartedSpace.adaptedBall d c r ⊆ Metric.ball c (δ₀ / 2) := by
    intro c
    obtain ⟨ρ, hρ, hsub⟩ :=
      ChartedSpace.exists_dist_lt_of_adaptedDist_lt_of_compactSpace d c (half_pos hδ₀)
    refine ⟨min ρ (ChartedSpace.adaptedChartRadius d c),
      lt_min hρ (ChartedSpace.adaptedChartRadius_pos d c), min_le_right _ _, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball]
    refine hsub y c ?_
    rw [ChartedSpace.adaptedBall_def] at hy
    exact hy.trans_le (min_le_left _ _)
  choose r hr_pos hr_le hW_ball using hchart
  let W : M → Set M := fun c ↦ ChartedSpace.adaptedBall d c (r c)
  have hW_open : ∀ c : M, IsOpen (W c) := fun c ↦ ChartedSpace.isOpen_adaptedBall d c (r c)
  have hW_cov : Set.univ ⊆ ⋃ c : M, W c := fun c _ ↦
    Set.mem_iUnion.mpr ⟨c, ChartedSpace.mem_adaptedBall_self d c (hr_pos c)⟩
  obtain ⟨lam, hlam, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hW_open hW_cov
  refine ⟨lam / 3, by positivity, fun x hx0 hx_po ↦ ?_⟩
  have hf_uc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨η₀, hη₀, huc⟩ := Metric.uniformContinuous_iff.mp hf_uc (lam / 3) (by positivity)
  let η : ℝ := min η₀ (min (ε / 2) (lam / 3))
  have hη : 0 < η := lt_min hη₀ (lt_min (half_pos hε) (by positivity))
  let K : ℕ → Set M := fun N ↦ {z : M | ∀ n ≤ N, dist ((⇑f)^[n] z) (x n) ≤ ε}
  have hK_anti : ∀ N : ℕ, K (N + 1) ⊆ K N := fun N z hz n hn ↦ hz n (Nat.le_succ_of_le hn)
  have hK_closed : ∀ N : ℕ, IsClosed (K N) := by
    intro N
    have hEq : K N =
        ⋂ (n : ℕ) (_ : n ≤ N), ((fun z : M ↦ (⇑f)^[n] z) ⁻¹' Metric.closedBall (x n) ε) := by
      ext z
      simp [K, Metric.mem_closedBall]
    rw [hEq]
    exact isClosed_iInter fun n ↦
      isClosed_iInter fun _ ↦ Metric.isClosed_closedBall.preimage (f.continuous.iterate n)
  have hK_nonempty : ∀ N : ℕ, (K N).Nonempty := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · obtain ⟨h, hh_dist, _⟩ := hstab f (by simp [hδ₀.le])
      refine ⟨h ⟨p, Dynamics.mem_forwardOrbitClosure_self (⇑f) p⟩, fun n hn ↦ ?_⟩
      obtain rfl : n = 0 := Nat.le_zero.mp hn
      rw [Function.iterate_zero_apply, hx0]
      exact (hh_dist ⟨p, Dynamics.mem_forwardOrbitClosure_self (⇑f) p⟩).trans
        (half_lt_self hε).le
    · obtain ⟨y, hy0, hy_inj, hy_dist⟩ :=
        exists_injective_pseudoOrbit_perturbation hd hx0 hη N
      have hy_step : ∀ i : Fin N, dist (f (y i.castSucc)) (y i.succ) < lam := by
        intro i
        have hd1 : dist (f (y i.castSucc)) (f (x i.1)) < lam / 3 :=
          huc ((hy_dist i.castSucc).trans_le (min_le_left _ _))
        have hd2 : dist (f (x i.1)) (x (i.1 + 1)) ≤ lam / 3 := hx_po i.1
        have hd3 : dist (x (i.1 + 1)) (y i.succ) < lam / 3 := by
          rw [dist_comm]
          exact (hy_dist i.succ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
        calc dist (f (y i.castSucc)) (y i.succ)
            ≤ dist (f (y i.castSucc)) (f (x i.1)) + dist (f (x i.1)) (x (i.1 + 1)) +
              dist (x (i.1 + 1)) (y i.succ) := dist_triangle4 _ _ _ _
          _ < lam / 3 + lam / 3 + lam / 3 := by linarith
          _ = lam := by ring
      have hc_ex : ∀ i : Fin N, ∃ c : M, Metric.ball (f (y i.castSucc)) lam ⊆ W c :=
        fun i ↦ hleb (f (y i.castSucc)) (Set.mem_univ _)
      choose c hc using hc_ex
      obtain ⟨g, hg_c0, hg_step⟩ := exists_continuousMap_near_exact_orbit f hδ₀ hlam hr_le
        hW_ball hN hy_inj hy_step hc
      obtain ⟨h, hh_dist, hh_conj⟩ := hstab g hg_c0
      have hg_iter : ∀ n : ℕ, (hn : n < N + 1) → (⇑g)^[n] p = y ⟨n, hn⟩ := by
        intro n
        induction n with
        | zero =>
          intro hn
          rw [Function.iterate_zero_apply]
          exact hy0.symm
        | succ n ih =>
          intro hn
          rw [Function.iterate_succ_apply', ih (Nat.lt_of_succ_lt hn)]
          have hiN : n < N := Nat.lt_of_succ_lt_succ hn
          have hcast : (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin (N + 1)) = (⟨n, hiN⟩ : Fin N).castSucc :=
            rfl
          have hsucc : (⟨n + 1, hn⟩ : Fin (N + 1)) = (⟨n, hiN⟩ : Fin N).succ := rfl
          rw [hcast, hsucc]
          exact hg_step ⟨n, hiN⟩
      let z : M := h ⟨p, Dynamics.mem_forwardOrbitClosure_self (⇑g) p⟩
      have hf_iter : ∀ n : ℕ,
          (⇑f)^[n] z = h ⟨(⇑g)^[n] p, Dynamics.iterate_mem_forwardOrbitClosure (⇑g) p n⟩ := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih,
            hh_conj ⟨(⇑g)^[n] p, Dynamics.iterate_mem_forwardOrbitClosure (⇑g) p n⟩]
          congr 1
          exact Subtype.ext (Function.iterate_succ_apply' (⇑g) n p).symm
      refine ⟨z, fun n hn ↦ ?_⟩
      have hn_lt : n < N + 1 := Nat.lt_succ_of_le hn
      rw [hf_iter n]
      have hdist1 : dist (h ⟨(⇑g)^[n] p, Dynamics.iterate_mem_forwardOrbitClosure (⇑g) p n⟩)
          ((⇑g)^[n] p) ≤ ε / 2 :=
        hh_dist ⟨(⇑g)^[n] p, Dynamics.iterate_mem_forwardOrbitClosure (⇑g) p n⟩
      have hdist2 : dist ((⇑g)^[n] p) (x n) < ε / 2 := by
        rw [hg_iter n hn_lt]
        exact (hy_dist ⟨n, hn_lt⟩).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      exact (dist_triangle _ ((⇑g)^[n] p) _).trans (by linarith)
  have hK_compact0 : IsCompact (K 0) := (hK_closed 0).isCompact
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    hK_anti hK_nonempty hK_compact0 hK_closed
  exact ⟨z, fun n ↦ Set.mem_iInter.mp hz n n (le_refl n)⟩

/-- On a compact metric topological manifold `M` of dimension `d ≥ 2`, every topologically stable
point of a homeomorphism `f : M ≃ₜ M` is shadowable. -/
theorem topologicallyStablePts_subset_shadowablePts_of_homeomorph
    {d : ℕ} (hd : 2 ≤ d) {M : Type*} [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (f : M ≃ₜ M) :
    topologicallyStablePts (⟨⇑f, f.continuous⟩ : C(M, M)) ⊆ shadowablePts (⇑f) :=
  topologicallyStablePts_subset_shadowablePts (Nat.le_trans (by decide : 1 ≤ 2) hd)
    ⟨⇑f, f.continuous⟩

end ManifoldPointwiseShadowing

/-! ### $\mu$-shadowing for finitely supported $\mu$-topologically stable manifold maps -/

section MainManifoldShadowing

private lemma measureAtoms_subset_topologicallyStablePts_of_isMuTopologicallyStable
    {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
    {f : C(M, M)} {μ : ProbabilityMeasure M}
    (hstab : IsMuTopologicallyStable f μ) :
    measureAtoms μ ⊆ topologicallyStablePts f := by
  intro p hp
  rw [mem_topologicallyStablePts_iff, isTopologicallyStablePt_iff_forall_dist]
  intro ε hε
  have hp_pos : 0 < (μ : Measure M) {p} := (mem_measureAtoms_iff).mp hp
  have ha_pos : 0 < (μ : Measure M).real {p} :=
    ENNReal.toReal_pos hp_pos.ne' (measure_ne_top _ _)
  let ε' : ℝ := min ε ((μ : Measure M).real {p} / 2)
  have hε' : 0 < ε' := lt_min hε (half_pos ha_pos)
  obtain ⟨δ, hδ, hμ_stab⟩ := isMuTopologicallyStable_iff_forall_dist.mp hstab ε' hε'
  refine ⟨δ, hδ, fun g hg ↦ ?_⟩
  obtain ⟨Y, hY, hgY, hY_meas, h, hh_dist, hh_conj⟩ := hμ_stab g hg
  have hpY : p ∈ Y := by
    by_contra hp_not
    have hsub_compl : ({p} : Set M) ⊆ Yᶜ := Set.singleton_subset_iff.mpr hp_not
    have hle : (μ : Measure M).real {p} ≤ (μ : Measure M).real Yᶜ :=
      measureReal_mono hsub_compl
    have hlt : (μ : Measure M).real Yᶜ < (μ : Measure M).real {p} :=
      hY_meas.trans_lt ((min_le_right _ _).trans_lt (half_lt_self ha_pos))
    linarith
  have hinv : Dynamics.IsClosedInvariant (⇑g) Y := ⟨hY.isClosed, hgY⟩
  have hsub : Dynamics.forwardOrbitClosure (⇑g) p ⊆ Y := hinv.forwardOrbitClosure_subset hpY
  let ι : C(↥(Dynamics.forwardOrbitClosure (⇑g) p), ↥Y) :=
    ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
  refine ⟨h.comp ι, fun y ↦ ?_, fun y ↦ ?_⟩
  · exact (hh_dist (ι y)).trans (min_le_left _ _)
  · exact hh_conj (ι y)

/-- On a compact metric topological manifold `M` of dimension `d ≥ 2`, if a homeomorphism
`f : M ≃ₜ M` is `μ`-topologically stable with respect to a finitely supported Borel probability
measure `μ`, then `f` has the `μ`-shadowing property. -/
theorem hasMuShadowing_of_isFinitelySupportedProbMeasure_of_isMuTopologicallyStable
    {d : ℕ} (hd : 2 ≤ d) {M : Type*} [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [MeasurableSpace M] [BorelSpace M]
    (f : M ≃ₜ M) {μ : ProbabilityMeasure M}
    (hμ : μ ∈ finitelySupportedMeasures M)
    (hstab : IsMuTopologicallyStable ⟨⇑f, f.continuous⟩ μ) :
    HasMuShadowing ⟨⇑f, f.continuous⟩ μ := by
  have hatoms : measureAtoms μ ⊆ shadowablePts (⇑f) :=
    (measureAtoms_subset_topologicallyStablePts_of_isMuTopologicallyStable hstab).trans
      (topologicallyStablePts_subset_shadowablePts_of_homeomorph hd f)
  exact hasMuShadowing_of_isFinitelySupportedProbMeasure_of_subset_shadowablePts hμ hatoms

/-- On a compact metric topological manifold `M` of dimension `d ≥ 2`, every finitely supported
Borel probability measure for which a homeomorphism `f : M ≃ₜ M` is `μ`-topologically stable
lies in `shadowingMeasures`: $\mathcal{M}_{fs}(M) \cap \mathcal{M}_{top}(f) \subseteq
\mathcal{M}_{sh}(f)$. -/
theorem finitelySupportedMeasures_inter_topologicallyStableMeasures_subset_shadowingMeasures
    {d : ℕ} (hd : 2 ≤ d) {M : Type*} [MetricSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [MeasurableSpace M] [BorelSpace M]
    (f : M ≃ₜ M) :
    finitelySupportedMeasures M ∩ topologicallyStableMeasures ⟨⇑f, f.continuous⟩ ⊆
      shadowingMeasures ⟨⇑f, f.continuous⟩ :=
  fun _ ⟨hfs, hts⟩ ↦
    hasMuShadowing_of_isFinitelySupportedProbMeasure_of_isMuTopologicallyStable hd f hfs hts

end MainManifoldShadowing

end Papers.arxiv_2510_22246
