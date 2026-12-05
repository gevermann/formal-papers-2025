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

public import Papers.arxiv_2510_22246.ManifoldShadowing
public import Papers.arxiv_2510_22246.WeakShadowingAndCircle
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Examples

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Main Theorem Synthesis and Closed-Manifold Non-Vacuity Witness

This module synthesizes the seven-part main theorem of Keonhee Lee, Seunghee Lee, and C. A.
Morales, *Topological stability from a measurable viewpoint* (`arXiv:2510.22246`), inside
`namespace Papers.arxiv_2510_22246`, together with joint intended-domain non-vacuity witnesses
on the $2$-torus `Dynamics.EuclideanTorus 2` (`ChartedSpace (EuclideanSpace ℝ (Fin 2))`)
simultaneously inhabiting all closed-manifold, positive-expansivity, homeomorphism, finitely
supported, and nonatomic hypotheses.

## Main declarations

- `Papers.arxiv_2510_22246.main_theorem_general`: general compact metric Borel space synthesis
  bundling the Dirac-measure characterization of $T(f)$, absolute-continuity downward closure of
  $\mathcal{M}_{top}(f)$, homeomorphism conjugacy equivariance, measure convexity under positive
  expansivity, nonatomic inclusion into $\mathcal{M}_{top*}(f)$, and weak $\mu$-shadowing inclusion
  into $\mathcal{M}_{top}(f)$ under positive expansivity.
- `Papers.arxiv_2510_22246.main_theorem_closed_manifold`: closed topological manifold synthesis
  ($d \ge 2$) combining
  `finitelySupportedMeasures_inter_topologicallyStableMeasures_subset_shadowingMeasures` with all
  general properties for a manifold homeomorphism `f : M ≃ₜ M`.
- `Papers.arxiv_2510_22246.unitAddTorusTwoEquivProd`,
  `Papers.arxiv_2510_22246.euclideanTwoTorusHomeomorphProd`,
  `Papers.arxiv_2510_22246.doublingProdCircleMap`,
  `Papers.arxiv_2510_22246.doublingTwoTorusMap`,
  `Papers.arxiv_2510_22246.euclideanTwoTorusHaarProba`,
  `Papers.arxiv_2510_22246.isNonatomicProbMeasure_euclideanTwoTorusHaarProba`,
  `Papers.arxiv_2510_22246.isPositivelyExpansive_doublingEuclideanTwoTorus`,
  `Papers.arxiv_2510_22246.isTopologicallyStable_doublingEuclideanTwoTorus`,
  `Papers.arxiv_2510_22246.exists_closed_manifold_joint_witness`: concrete $2$-dimensional
  closed-manifold witnesses on `Dynamics.EuclideanTorus 2` (`d = 2`).

## Source correspondence

- `topological_stability_from_a_measurable_viewpoint_arxiv1.tex`:
  - §1.3, Main `Theorem` Items (1)–(7) (lines 360–403, proved in §2 lines 944–948):
    `main_theorem_general`, `main_theorem_closed_manifold`, `exists_closed_manifold_joint_witness`.

## Formalization Notes

None in the main theorem statement; see `README.md#formalization-notes` for the set-valued
stability statement notes accompanying Item (6).
-/

@[expose] public section

namespace Papers.arxiv_2510_22246

open MeasureTheory Set
open scoped ENNReal Topology

/-! ### Main Theorem synthesis -/

section MainTheorem

/-- General compact metric Borel space part of the main theorem of Lee–Lee–Morales:
1. $T(f) = \{p \in X \mid m_p \in \mathcal{M}_{top}(f)\}$;
2. $\mathcal{M}_{top}(f)$ is downward closed under measure-theoretic absolute continuity `≪`;
3. for every homeomorphism `H : X ≃ₜ Z` onto a compact metric Borel space `Z`,
   $\mathcal{M}_{top}(H \circ f \circ H^{-1}) = H_*(\mathcal{M}_{top}(f))$;
4. if `f` is positively expansive, then $\mathcal{M}_{top}(f)$ is convex;
5. $\mathcal{M}_{na}(X) \cap \mathcal{M}_{top}(f) \subseteq \mathcal{M}_{top*}(f)$;
6. if `f` is positively expansive, then $\mathcal{M}_{wsh}(f) \subseteq \mathcal{M}_{top}(f)$. -/
theorem main_theorem_general
    {X Z : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (f : C(X, X)) (H : X ≃ₜ Z) :
    (topologicallyStablePts f = {p : X | diracProba p ∈ topologicallyStableMeasures f}) ∧
    IsACInvariant (topologicallyStableMeasures f) ∧
    (topologicallyStableMeasures (conjContinuousMap H f) =
      mapHomeomorphProb H '' topologicallyStableMeasures f) ∧
    (Dynamics.IsPositivelyExpansive (⇑f) → IsMeasureConvex (topologicallyStableMeasures f)) ∧
    (nonatomicMeasures X ∩ topologicallyStableMeasures f ⊆ setValuedStableMeasures f) ∧
    (Dynamics.IsPositivelyExpansive (⇑f) →
      weakShadowingMeasures f ⊆ topologicallyStableMeasures f) :=
  ⟨topologicallyStablePts_eq_diracProba f,
    isACInvariant_topologicallyStableMeasures f,
    topologicallyStableMeasures_conjContinuousMap H f,
    fun hf ↦ isMeasureConvex_topologicallyStableMeasures hf,
    nonatomicMeasures_inter_topologicallyStableMeasures_subset f,
    fun hf ↦ weakShadowingMeasures_subset_topologicallyStableMeasures hf⟩

/-- Complete seven-item main theorem of Lee–Lee–Morales specialized to a homeomorphism `f : M ≃ₜ M`
of a closed topological manifold `M` of dimension `d ≥ 2`: in addition to all general properties of
`⟨⇑f, f.continuous⟩`, finitely supported $\mu$-topologically stable measures have the
$\mu$-shadowing property ($\mathcal{M}_{fs}(M) \cap \mathcal{M}_{top}(f) \subseteq
\mathcal{M}_{sh}(f)$). -/
theorem main_theorem_closed_manifold
    {d : ℕ} (hd : 2 ≤ d)
    {M Z : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [MeasurableSpace M] [BorelSpace M]
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (f : M ≃ₜ M) (H : M ≃ₜ Z) :
    let fc : C(M, M) := ⟨⇑f, f.continuous⟩
    (topologicallyStablePts fc = {p : M | diracProba p ∈ topologicallyStableMeasures fc}) ∧
    IsACInvariant (topologicallyStableMeasures fc) ∧
    (finitelySupportedMeasures M ∩ topologicallyStableMeasures fc ⊆ shadowingMeasures fc) ∧
    (topologicallyStableMeasures (conjContinuousMap H fc) =
      mapHomeomorphProb H '' topologicallyStableMeasures fc) ∧
    (Dynamics.IsPositivelyExpansive (⇑fc) → IsMeasureConvex (topologicallyStableMeasures fc)) ∧
    (nonatomicMeasures M ∩ topologicallyStableMeasures fc ⊆ setValuedStableMeasures fc) ∧
    (Dynamics.IsPositivelyExpansive (⇑fc) →
      weakShadowingMeasures fc ⊆ topologicallyStableMeasures fc) := by
  intro fc
  exact ⟨topologicallyStablePts_eq_diracProba fc,
    isACInvariant_topologicallyStableMeasures fc,
    finitelySupportedMeasures_inter_topologicallyStableMeasures_subset_shadowingMeasures hd f,
    topologicallyStableMeasures_conjContinuousMap H fc,
    fun hf ↦ isMeasureConvex_topologicallyStableMeasures hf,
    nonatomicMeasures_inter_topologicallyStableMeasures_subset fc,
    fun hf ↦ weakShadowingMeasures_subset_topologicallyStableMeasures hf⟩

end MainTheorem

/-! ### Closed $2$-manifold joint non-vacuity witnesses on `Dynamics.EuclideanTorus 2` -/

section ClosedManifoldWitness

/-- Homeomorphism identifying `UnitAddTorus (Fin 2)` with `UnitAddCircle × UnitAddCircle`. -/
noncomputable def unitAddTorusTwoEquivProd :
    UnitAddTorus (Fin 2) ≃ₜ (UnitAddCircle × UnitAddCircle) where
  toFun z := (z 0, z 1)
  invFun p := ![p.1, p.2]
  left_inv z := by ext i; fin_cases i <;> rfl
  right_inv p := by simp
  continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
  continuous_invFun := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd

/-- Homeomorphism identifying `Dynamics.EuclideanTorus 2` with `UnitAddCircle × UnitAddCircle`. -/
noncomputable def euclideanTwoTorusHomeomorphProd :
    Dynamics.EuclideanTorus 2 ≃ₜ (UnitAddCircle × UnitAddCircle) :=
  (Dynamics.euclideanTorusHomeomorphUnitAddTorus 2).trans unitAddTorusTwoEquivProd

lemma euclideanTwoTorusHomeomorphProd_def :
    euclideanTwoTorusHomeomorphProd =
      (Dynamics.euclideanTorusHomeomorphUnitAddTorus 2).trans unitAddTorusTwoEquivProd := rfl

/-- Borel $\sigma$-algebra on `Dynamics.EuclideanTorus 2` generated by its metric topology. -/
local instance instMeasurableSpaceEuclideanTwoTorus :
    MeasurableSpace (Dynamics.EuclideanTorus 2) :=
  borel (Dynamics.EuclideanTorus 2)

private instance instBorelSpaceEuclideanTwoTorus :
    BorelSpace (Dynamics.EuclideanTorus 2) :=
  ⟨rfl⟩

/-- Product expanding doubling map $(z, w) \mapsto (2z, 2w)$ on `UnitAddCircle × UnitAddCircle`. -/
noncomputable def doublingProdCircleMap :
    C(UnitAddCircle × UnitAddCircle, UnitAddCircle × UnitAddCircle) :=
  ⟨fun p ↦ (Dynamics.circleMulMap 2 p.1, Dynamics.circleMulMap 2 p.2),
    ((Dynamics.continuous_circleMulMap 2).comp continuous_fst).prodMk
      ((Dynamics.continuous_circleMulMap 2).comp continuous_snd)⟩

lemma doublingProdCircleMap_def :
    doublingProdCircleMap =
      ⟨fun p ↦ (Dynamics.circleMulMap 2 p.1, Dynamics.circleMulMap 2 p.2),
        ((Dynamics.continuous_circleMulMap 2).comp continuous_fst).prodMk
          ((Dynamics.continuous_circleMulMap 2).comp continuous_snd)⟩ := rfl

@[simp, grind =]
lemma doublingProdCircleMap_apply (p : UnitAddCircle × UnitAddCircle) :
    doublingProdCircleMap p = (Dynamics.circleMulMap 2 p.1, Dynamics.circleMulMap 2 p.2) := rfl

private lemma doublingProdCircleMap_iterate (n : ℕ) (p : UnitAddCircle × UnitAddCircle) :
    (⇑doublingProdCircleMap)^[n] p =
      ((Dynamics.circleMulMap 2)^[n] p.1, (Dynamics.circleMulMap 2)^[n] p.2) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [doublingProdCircleMap_apply, Function.iterate_succ_apply]

private lemma isPositivelyExpansive_doublingProdCircleMap :
    Dynamics.IsPositivelyExpansive (⇑doublingProdCircleMap) := by
  obtain ⟨e, he_pos, hexp⟩ := Dynamics.isPositivelyExpansive_circleMulMap (m := 2) (by decide)
  refine ⟨e, he_pos, fun x y hxy ↦ ?_⟩
  have h1 : x.1 = y.1 := hexp fun n ↦ by
    have hn := hxy n
    rw [doublingProdCircleMap_iterate, doublingProdCircleMap_iterate, Prod.dist_eq] at hn
    exact (le_max_left _ _).trans hn
  have h2 : x.2 = y.2 := hexp fun n ↦ by
    have hn := hxy n
    rw [doublingProdCircleMap_iterate, doublingProdCircleMap_iterate, Prod.dist_eq] at hn
    exact (le_max_right _ _).trans hn
  exact Prod.ext h1 h2

private lemma hasClosedShadowing_doublingProdCircleMap :
    HasClosedShadowing (⇑doublingProdCircleMap) := by
  rw [hasClosedShadowing_iff_hasShadowing]
  intro ε hε
  have hsh := (hasClosedShadowing_iff_hasShadowing (f := Dynamics.circleMulMap 2)).mp
    (by
      intro η hη
      obtain ⟨δ, hδ, htr⟩ := (Dynamics.hasShadowingProperty_circleMulMap (m := 2) (by decide))
        η hη
      refine ⟨δ / 2, half_pos hδ, fun x hx ↦ ?_⟩
      obtain ⟨z, hz⟩ := htr x fun n ↦ (hx n).trans_lt (half_lt_self hδ)
      exact ⟨z, fun n ↦ (hz n).le⟩)
  obtain ⟨δ, hδ, htr⟩ := hsh ε hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨z₁, hz₁⟩ := htr (fun n ↦ (x n).1) fun n ↦
    (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq] using hx n)
  obtain ⟨z₂, hz₂⟩ := htr (fun n ↦ (x n).2) fun n ↦
    (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq] using hx n)
  refine ⟨(z₁, z₂), fun n ↦ ?_⟩
  rw [doublingProdCircleMap_iterate, Prod.dist_eq]
  exact max_lt (hz₁ n) (hz₂ n)

/-- Expanding doubling endomorphism transported to the closed $2$-manifold
`Dynamics.EuclideanTorus 2`. -/
noncomputable def doublingTwoTorusMap :
    C(Dynamics.EuclideanTorus 2, Dynamics.EuclideanTorus 2) :=
  conjContinuousMap euclideanTwoTorusHomeomorphProd.symm doublingProdCircleMap

lemma doublingTwoTorusMap_def :
    doublingTwoTorusMap =
      conjContinuousMap euclideanTwoTorusHomeomorphProd.symm doublingProdCircleMap := rfl

/-- Positive expansivity of `doublingTwoTorusMap` on `Dynamics.EuclideanTorus 2`. -/
theorem isPositivelyExpansive_doublingEuclideanTwoTorus :
    Dynamics.IsPositivelyExpansive (⇑doublingTwoTorusMap) := by
  have hconj : Function.Semiconj euclideanTwoTorusHomeomorphProd.symm
      (⇑doublingProdCircleMap) (⇑doublingTwoTorusMap) := fun p ↦ by
    simp [doublingTwoTorusMap_def]
  exact (Dynamics.isPositivelyExpansive_iff_of_homeomorph_compactSpace hconj).mp
    isPositivelyExpansive_doublingProdCircleMap

/-- Topological stability of `doublingTwoTorusMap` on `Dynamics.EuclideanTorus 2`. -/
theorem isTopologicallyStable_doublingEuclideanTwoTorus :
    IsTopologicallyStable doublingTwoTorusMap := by
  have hstab_prod : IsTopologicallyStable doublingProdCircleMap :=
    IsTopologicallyStable.of_isPositivelyExpansive_of_hasClosedShadowing
      isPositivelyExpansive_doublingProdCircleMap hasClosedShadowing_doublingProdCircleMap
  rw [isTopologicallyStable_iff]
  intro ε hε
  have huc₁ : UniformContinuous euclideanTwoTorusHomeomorphProd.symm :=
    CompactSpace.uniformContinuous_of_continuous euclideanTwoTorusHomeomorphProd.symm.continuous
  obtain ⟨ε', hε'_pos, hε'_uc⟩ := Metric.uniformContinuous_iff.mp huc₁ ε hε
  obtain ⟨δ', hδ'_pos, hstab'⟩ := hstab_prod (ε' / 2) (half_pos hε'_pos)
  have huc₂ : UniformContinuous euclideanTwoTorusHomeomorphProd :=
    CompactSpace.uniformContinuous_of_continuous euclideanTwoTorusHomeomorphProd.continuous
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc₂ δ' hδ'_pos
  refine ⟨δ / 2, half_pos hδ_pos, fun g hg ↦ ?_⟩
  let g' : C(UnitAddCircle × UnitAddCircle, UnitAddCircle × UnitAddCircle) :=
    conjContinuousMap euclideanTwoTorusHomeomorphProd g
  have hg'_dist : c0Dist doublingProdCircleMap g' ≤ δ' := by
    rw [c0Dist_le_iff hδ'_pos.le]
    intro p
    have hd : dist (doublingTwoTorusMap (euclideanTwoTorusHomeomorphProd.symm p))
        (g (euclideanTwoTorusHomeomorphProd.symm p)) < δ :=
      (dist_apply_le_c0Dist _ _ _).trans_lt (hg.trans_lt (half_lt_self hδ_pos))
    have himg := (hδ_uc hd).le
    simpa [doublingTwoTorusMap_def, g'] using himg
  obtain ⟨h', hh'_dist, hh'_conj⟩ := hstab' g' hg'_dist
  let h : C(Dynamics.EuclideanTorus 2, Dynamics.EuclideanTorus 2) :=
    conjContinuousMap euclideanTwoTorusHomeomorphProd.symm h'
  refine ⟨h, ?_, fun x ↦ ?_⟩
  · rw [c0Dist_le_iff hε.le]
    intro x
    have hd' : dist (h' (euclideanTwoTorusHomeomorphProd x))
        (euclideanTwoTorusHomeomorphProd x) < ε' :=
      (dist_apply_le_c0Dist h' (ContinuousMap.id _) _).trans_lt
        (hh'_dist.trans_lt (half_lt_self hε'_pos))
    have himg := (hε'_uc hd').le
    simpa [h] using himg
  · have hc := hh'_conj (euclideanTwoTorusHomeomorphProd x)
    simpa [doublingTwoTorusMap_def, h, g'] using
      congrArg euclideanTwoTorusHomeomorphProd.symm hc

/-- Product Haar probability measure on `UnitAddCircle × UnitAddCircle`. -/
noncomputable def prodCircleHaarProba : ProbabilityMeasure (UnitAddCircle × UnitAddCircle) :=
  ⟨(unitAddCircleHaarProba : Measure UnitAddCircle).prod
    (unitAddCircleHaarProba : Measure UnitAddCircle), inferInstance⟩

/-- Product Haar probability measure transported to `Dynamics.EuclideanTorus 2`. -/
noncomputable def euclideanTwoTorusHaarProba :
    ProbabilityMeasure (Dynamics.EuclideanTorus 2) :=
  mapHomeomorphProb euclideanTwoTorusHomeomorphProd.symm prodCircleHaarProba

lemma euclideanTwoTorusHaarProba_def :
    euclideanTwoTorusHaarProba =
      mapHomeomorphProb euclideanTwoTorusHomeomorphProd.symm prodCircleHaarProba := rfl

/-- Nonatomicity of `euclideanTwoTorusHaarProba` on `Dynamics.EuclideanTorus 2`. -/
theorem isNonatomicProbMeasure_euclideanTwoTorusHaarProba :
    IsNonatomicProbMeasure euclideanTwoTorusHaarProba := by
  rw [isNonatomicProbMeasure_iff]
  intro x
  let e := euclideanTwoTorusHomeomorphProd
  let μ₁ : Measure UnitAddCircle := (unitAddCircleHaarProba : Measure UnitAddCircle)
  rw [euclideanTwoTorusHaarProba_def, toMeasure_mapHomeomorphProb,
    Measure.map_apply e.symm.continuous.measurable (measurableSet_singleton x)]
  have hpre : e.symm ⁻¹' ({x} : Set (Dynamics.EuclideanTorus 2)) = {e x} := by
    ext p
    simp [e.symm_apply_eq]
  rw [hpre]
  have hprod : ({e x} : Set (UnitAddCircle × UnitAddCircle)) = {(e x).1} ×ˢ {(e x).2} := by
    ext p
    simp [Prod.ext_iff]
  rw [hprod]
  change (μ₁.prod μ₁) ({(e x).1} ×ˢ {(e x).2}) = 0
  rw [Measure.prod_prod,
    isNonatomicProbMeasure_iff.mp isNonatomicProbMeasure_unitAddCircleHaarProba (e x).1, zero_mul]

/-- Joint non-vacuity witness on a genuine $2$-dimensional closed topological manifold
(`M = Dynamics.EuclideanTorus 2`, `d = 2`):
1. `M` is a nontrivial compact metric Borel $2$-manifold admitting both finitely supported (`μ_fs`)
   and nonatomic (`μ_na`) Borel probability measures;
2. `doublingTwoTorusMap` is positively expansive and topologically stable on `M`, so both `μ_fs`
   and `μ_na` lie in $\mathcal{M}_{top}$, with `μ_na ∈ \mathcal{M}_{top*}`;
3. Arnold's cat map `Dynamics.toralAuto Dynamics.abs_det_catMap : M ≃ₜ M` is a genuine topological
   Anosov manifold homeomorphism with $\mathcal{M}_{fs}(M) \cap \mathcal{M}_{top} \subseteq
   \mathcal{M}_{sh}$. -/
theorem exists_closed_manifold_joint_witness :
    ∃ (M : Type) (_ : MetricSpace M) (_ : CompactSpace M) (_ : Nontrivial M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M)
      (ms : MeasurableSpace M) (_ : @BorelSpace M _ ms)
      (f_exp : C(M, M)) (f_homeo : M ≃ₜ M)
      (μ_fs μ_na : @ProbabilityMeasure M ms),
      Dynamics.IsPositivelyExpansive (⇑f_exp) ∧
      IsTopologicallyStable f_exp ∧
      Dynamics.IsTopologicalAnosov f_homeo ∧
      @IsFinitelySupportedProbMeasure M ms μ_fs ∧
      @IsNonatomicProbMeasure M ms μ_na ∧
      μ_fs ∈ @topologicallyStableMeasures M _ _ ms f_exp ∧
      μ_na ∈ @setValuedStableMeasures M _ _ ms f_exp ∧
      (@finitelySupportedMeasures M ms ∩
        @topologicallyStableMeasures M _ _ ms ⟨⇑f_homeo, f_homeo.continuous⟩ ⊆
          @shadowingMeasures M _ ms ⟨⇑f_homeo, f_homeo.continuous⟩) := by
  let M := Dynamics.EuclideanTorus 2
  let μ_fs : ProbabilityMeasure M := diracProba (0 : M)
  let μ_na : ProbabilityMeasure M := euclideanTwoTorusHaarProba
  let f_homeo : M ≃ₜ M := Dynamics.toralAuto Dynamics.abs_det_catMap
  have hfs : IsFinitelySupportedProbMeasure μ_fs := isFinitelySupportedProbMeasure_diracProba 0
  have hna : IsNonatomicProbMeasure μ_na := isNonatomicProbMeasure_euclideanTwoTorusHaarProba
  have hstab := isTopologicallyStable_doublingEuclideanTwoTorus
  have hfs_top : μ_fs ∈ topologicallyStableMeasures doublingTwoTorusMap :=
    hstab.isMuTopologicallyStable μ_fs
  have hna_sv : μ_na ∈ setValuedStableMeasures doublingTwoTorusMap :=
    nonatomicMeasures_inter_topologicallyStableMeasures_subset doublingTwoTorusMap
      ⟨hna, hstab.isMuTopologicallyStable μ_na⟩
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
    instMeasurableSpaceEuclideanTwoTorus, instBorelSpaceEuclideanTwoTorus,
    doublingTwoTorusMap, f_homeo, μ_fs, μ_na,
    isPositivelyExpansive_doublingEuclideanTwoTorus, hstab,
    Dynamics.isTopologicalAnosov_toralAuto_catMap, hfs, hna, hfs_top, hna_sv,
    finitelySupportedMeasures_inter_topologicallyStableMeasures_subset_shadowingMeasures
      (by decide : 2 ≤ 2) f_homeo⟩

end ClosedManifoldWitness

end Papers.arxiv_2510_22246
