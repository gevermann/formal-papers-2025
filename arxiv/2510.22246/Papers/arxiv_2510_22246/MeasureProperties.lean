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
public import PaperLib.Dynamics.Circle.ExpandingErgodic

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Structural Properties of $\mu$-Topological Stability

This module formalizes the structural properties of $\mu$-topologically stable continuous maps on
compact metric spaces from Keonhee Lee, Seunghee Lee, and C. A. Morales, *Topological stability
from a measurable viewpoint* (`arXiv:2510.22246`), inside `namespace Papers.arxiv_2510_22246`:

- **Dirac measures and pointwise stability**: characterization of $\mu$-topological stability at
  Dirac measures `diracProba p` via pointwise topological stability $T(f)$.
- **Absolute-continuity downward closure and atoms**: invariance of $\mathcal{M}_{top}(f)$ under
  `≪` (via an elementary Borel--Cantelli tail argument avoiding Radon--Nikodym densities), the
  atom criterion $A(\mu) = \{p \in X \mid m_p \ll \mu\}$, and the inclusion
  $A(\mu) \subseteq T(f)$ for $\mu \in \mathcal{M}_{top}(f)$.
- **Conjugacy invariance**: invariance of $\mu$-topological stability under topological conjugacy
  by a homeomorphism `H : X ≃ₜ Z` and pushforward `mapHomeomorphProb H`.
- **Convexity under positive expansivity**: convexity of $\mathcal{M}_{top}(f)$ when `f` is
  positively expansive.
- **Comparison with $\mu$-topological set-valued stability**: inclusion
  $\mathcal{M}_{na}(X) \cap \mathcal{M}_{top}(f) \subseteq \mathcal{M}_{top*}(f)$ for nonatomic
  measures, and separation $\mathcal{M}_{top}(f) \not\subseteq \mathcal{M}_{top*}(f)$ at any
  isolated fixed point.
- **Errata counterexamples**: demonstration that the literal base-point neighborhood prose for
  upper semicontinuity rules out Haar-set-valued stability for every continuous circle map
  (including `Dynamics.circleMulMap 2`), and that the global equivariance display
  $f(H(x)) = H(g(x))$ fails outside $\mathrm{Dom}(H)$ for forward-invariant extensions.

## Main declarations

- `Papers.arxiv_2510_22246.IsTopologicallyStablePt.isMuTopologicallyStable_diracProba`,
  `Papers.arxiv_2510_22246.IsMuTopologicallyStable.isTopologicallyStablePt`,
  `Papers.arxiv_2510_22246.isTopologicallyStablePt_iff_diracProba`,
  `Papers.arxiv_2510_22246.topologicallyStablePts_eq_diracProba`
- `Papers.arxiv_2510_22246.IsMuTopologicallyStable.of_absolutelyContinuous`,
  `Papers.arxiv_2510_22246.isACInvariant_topologicallyStableMeasures`
- `Papers.arxiv_2510_22246.measureAtoms_eq_diracProba_absolutelyContinuous`,
  `Papers.arxiv_2510_22246.measureAtoms_subset_topologicallyStablePts`
- `Papers.arxiv_2510_22246.conjContinuousMap`,
  `Papers.arxiv_2510_22246.mapHomeomorphProb`,
  `Papers.arxiv_2510_22246.IsMuTopologicallyStable.map_homeomorph`,
  `Papers.arxiv_2510_22246.topologicallyStableMeasures_conjContinuousMap`
- `Papers.arxiv_2510_22246.IsMuTopologicallyStable.probConvexComb`,
  `Papers.arxiv_2510_22246.isMeasureConvex_topologicallyStableMeasures`
- `Papers.arxiv_2510_22246.IsMuTopologicallyStable.isMuSetValuedStable_of_isNonatomicProbMeasure`,
  `Papers.arxiv_2510_22246.nonatomicMeasures_inter_topologicallyStableMeasures_subset`,
  `diracProba_mem_topologicallyStableMeasures_diff_setValuedStableMeasures_of_isolated_fixedPt`,
  `Papers.arxiv_2510_22246.exists_topologicallyStableMeasures_not_subset_setValuedStableMeasures`
- `Papers.arxiv_2510_22246.IsLiteralPointUSC`,
  `Papers.arxiv_2510_22246.IsLiteralPointUSC.eq_singleton`,
  `Papers.arxiv_2510_22246.IsMuLiteralSetValuedStable`,
  `Papers.arxiv_2510_22246.unitAddCircleHaarProba`,
  `Papers.arxiv_2510_22246.isNonatomicProbMeasure_unitAddCircleHaarProba`,
  `Papers.arxiv_2510_22246.not_isMuLiteralSetValuedStable_unitAddCircle_haar`,
  `Papers.arxiv_2510_22246.not_literal_prose_usc_circleMulMap_two`,
  `Papers.arxiv_2510_22246.setValuedOfClosed`,
  `Papers.arxiv_2510_22246.not_forall_image_setValuedOfClosed_eq_of_not_preimage_subset`,
  `Papers.arxiv_2510_22246.not_forall_image_setValuedOfClosed_circleMulMap_two`

## Source correspondence

- `topological_stability_from_a_measurable_viewpoint_arxiv1.tex`:
  - §2, Lemma 1 & Main Theorem Item (1) (lines 364–365, 528–558):
    `IsTopologicallyStablePt.isMuTopologicallyStable_diracProba`,
    `IsMuTopologicallyStable.isTopologicallyStablePt`, `isTopologicallyStablePt_iff_diracProba`,
    `topologicallyStablePts_eq_diracProba`.
  - §2, Lemma 2 & Main Theorem Item (2) (lines 369–370, 562–583):
    `IsMuTopologicallyStable.of_absolutelyContinuous`, `isACInvariant_topologicallyStableMeasures`.
  - §2, Lemma 3 & Lemma 4 (lines 592–619):
    `measureAtoms_eq_diracProba_absolutelyContinuous`,
    `measureAtoms_subset_topologicallyStablePts`.
  - §2, Lemma 6 & Main Theorem Item (4) (lines 380–382, 652–720):
    `conjContinuousMap`, `mapHomeomorphProb`, `IsMuTopologicallyStable.map_homeomorph`,
    `topologicallyStableMeasures_conjContinuousMap`.
  - §2, Lemma 7 & Main Theorem Item (5) (lines 386–387, 724–780):
    `IsMuTopologicallyStable.probConvexComb`, `isMeasureConvex_topologicallyStableMeasures`.
  - §2, Lemma 8 & Main Theorem Item (6) (lines 391–392, 786–813):
    `IsMuTopologicallyStable.isMuSetValuedStable_of_isNonatomicProbMeasure`,
    `nonatomicMeasures_inter_topologicallyStableMeasures_subset`.
  - §1.3, Example 2 (lines 408–427):
    `diracProba_mem_topologicallyStableMeasures_diff_setValuedStableMeasures_of_isolated_fixedPt`,
    `exists_topologicallyStableMeasures_not_subset_setValuedStableMeasures`.

## Formalization Notes

- §1.1 (lines 176–177) prose definition of upper semicontinuity quantifies over neighborhoods $O$
  of $x$ rather than $H(x)$: `IsLiteralPointUSC.eq_singleton`,
  `not_isMuLiteralSetValuedStable_unitAddCircle_haar`, and
  `not_literal_prose_usc_circleMulMap_two` prove that this literal prose fails for every
  continuous circle map (including `Dynamics.circleMulMap 2` with Haar probability measure).
- §1.1 Definition 2 (line 184) writes $f \circ H = H \circ g$ globally, and Lemma 8 (lines
  800–801) transposes $\emptyset$ and $\{h(x)\}$ relative to line 805 ($\mathrm{Dom}(H) = Y$):
  `not_forall_image_setValuedOfClosed_eq_of_not_preimage_subset` and
  `not_forall_image_setValuedOfClosed_circleMulMap_two` show that even after fixing the branch
  order, $f(H(x)) = H(g(x))$ fails off $\mathrm{Dom}(H)$ whenever $Y$ is not backward
  $g$-invariant.
-/

@[expose] public section

namespace Papers.arxiv_2510_22246

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Dirac measures and pointwise topological stability (Lemma 1) -/

section DiracStability

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- If `p : X` is a topologically stable point for `f : C(X, X)`, then `f` is
$\delta_p$-topologically stable. -/
theorem IsTopologicallyStablePt.isMuTopologicallyStable_diracProba {f : C(X, X)} {p : X}
    (hp : IsTopologicallyStablePt f p) :
    IsMuTopologicallyStable f (diracProba p) := by
  rw [isMuTopologicallyStable_iff_forall_dist]
  rw [isTopologicallyStablePt_iff_forall_dist] at hp
  intro ε hε
  obtain ⟨δ, hδ, hstab⟩ := hp ε hε
  refine ⟨δ, hδ, fun g hg ↦ ?_⟩
  obtain ⟨h, hh_dist, hh_conj⟩ := hstab g hg
  refine ⟨Dynamics.forwardOrbitClosure (⇑g) p,
    (Dynamics.isClosed_forwardOrbitClosure (⇑g) p).isCompact,
    Dynamics.mapsTo_forwardOrbitClosure g.continuous p, ?_, h, hh_dist, hh_conj⟩
  have hp_not_compl : p ∉ (Dynamics.forwardOrbitClosure (⇑g) p)ᶜ :=
    fun hmem ↦ hmem (Dynamics.mem_forwardOrbitClosure_self (⇑g) p)
  have hzero : (diracProba p : Measure X) (Dynamics.forwardOrbitClosure (⇑g) p)ᶜ = 0 := by
    rw [diracProba_toMeasure_apply, Set.indicator_of_notMem hp_not_compl]
  rw [Measure.real, hzero, ENNReal.toReal_zero]
  exact hε.le

omit [BorelSpace X] in
/-- If `f : C(X, X)` is $\delta_p$-topologically stable, then `p` is a topologically stable point
for `f`. -/
theorem IsMuTopologicallyStable.isTopologicallyStablePt {f : C(X, X)} {p : X}
    (hμ : IsMuTopologicallyStable f (diracProba p)) :
    IsTopologicallyStablePt f p := by
  rw [isTopologicallyStablePt_iff_forall_dist]
  rw [isMuTopologicallyStable_iff_forall_dist] at hμ
  intro ε hε
  set ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨δ, hδ, hstab⟩ := hμ ε' hε'_pos
  refine ⟨δ, hδ, fun g hg ↦ ?_⟩
  obtain ⟨Y, hYc, hgY, hmeas, h, hh_dist, hh_conj⟩ := hstab g hg
  have hpY : p ∈ Y := by
    by_contra hp_not
    have hdirac : (diracProba p : Measure X) Yᶜ = 1 :=
      diracProba_toMeasure_apply_of_mem hp_not
    have hreal : (diracProba p : Measure X).real Yᶜ = 1 := by
      rw [Measure.real, hdirac, ENNReal.toReal_one]
    linarith
  have hsub : Dynamics.forwardOrbitClosure (⇑g) p ⊆ Y :=
    Dynamics.IsClosedInvariant.forwardOrbitClosure_subset ⟨hYc.isClosed, hgY⟩ hpY
  let h' : C(↥(Dynamics.forwardOrbitClosure (⇑g) p), X) :=
    ⟨fun y ↦ h ⟨y.1, hsub y.2⟩, h.continuous.comp (continuous_inclusion hsub)⟩
  refine ⟨h', fun y ↦ (hh_dist ⟨y.1, hsub y.2⟩).trans hε'_le, fun y ↦ ?_⟩
  exact hh_conj ⟨y.1, hsub y.2⟩

/-- Pointwise topological stability of `p` is equivalent to `diracProba p` belonging to
$\mathcal{M}_{top}(f)$. -/
theorem isTopologicallyStablePt_iff_diracProba {f : C(X, X)} {p : X} :
    IsTopologicallyStablePt f p ↔ diracProba p ∈ topologicallyStableMeasures f :=
  ⟨fun hp ↦ hp.isMuTopologicallyStable_diracProba, fun hμ ↦ hμ.isTopologicallyStablePt⟩

/-- The set $T(f)$ of topologically stable points coincides with
$\{p \in X \mid \delta_p \in \mathcal{M}_{top}(f)\}$. -/
theorem topologicallyStablePts_eq_diracProba (f : C(X, X)) :
    topologicallyStablePts f = {p : X | diracProba p ∈ topologicallyStableMeasures f} :=
  Set.ext fun _ ↦ isTopologicallyStablePt_iff_diracProba

end DiracStability

/-! ### Absolute-continuity downward closure and atoms (Lemmas 2, 3, and 4) -/

section ACInvarianceAndAtoms

private lemma exists_measureReal_le_of_absolutelyContinuous {X : Type*} [MeasurableSpace X]
    {μ ν : ProbabilityMeasure X} (h_ac : (μ : Measure X) ≪ (ν : Measure X))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' > 0, ε' < ε ∧ ∀ B : Set X, MeasurableSet B →
      (ν : Measure X).real B ≤ ε' → (μ : Measure X).real B ≤ ε := by
  by_contra! hnot
  have hchoose : ∀ k : ℕ, ∃ B : Set X, MeasurableSet B ∧
      (ν : Measure X).real B ≤ min (ε / 2) ((1 / 2 : ℝ) ^ k) ∧ ε < (μ : Measure X).real B :=
    fun k ↦ hnot (min (ε / 2) ((1 / 2 : ℝ) ^ k)) (lt_min (half_pos hε) (by positivity))
      ((min_le_left _ _).trans_lt (half_lt_self hε))
  choose B hBm hνB hμB using hchoose
  have hν_le : ∀ k : ℕ, (ν : Measure X) (B k) ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    have h1 : (ν : Measure X).real (B k) ≤ (1 / 2 : ℝ) ^ k :=
      (hνB k).trans (min_le_right _ _)
    have h2 : (ν : Measure X) (B k) = ENNReal.ofReal ((ν : Measure X).real (B k)) := by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [h2]
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    rw [ENNReal.ofReal_pow (by positivity), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  have hsum_ne_top : (∑' k : ℕ, (ν : Measure X) (B k)) ≠ ⊤ := by
    have hle : ∑' k : ℕ, (ν : Measure X) (B k) ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k :=
      tsum_le_tsum hν_le
    have hgeom : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k = (1 - (2⁻¹ : ℝ≥0∞))⁻¹ :=
      ENNReal.tsum_geometric (2⁻¹ : ℝ≥0∞)
    have hlt_top : (1 - (2⁻¹ : ℝ≥0∞))⁻¹ < ⊤ := by
      refine ENNReal.inv_lt_top.mpr ?_
      have hne : (1 : ℝ≥0∞) - 2⁻¹ ≠ 0 := by
        intro hzero
        have h1le : (1 : ℝ≥0∞) ≤ 2⁻¹ := tsub_eq_zero_iff_le.mp hzero
        norm_num at h1le
      exact pos_iff_ne_zero.mpr hne
    exact ne_top_of_le_ne_top hlt_top.ne (hle.trans_eq hgeom)
  let E : ℕ → Set X := fun n ↦ ⋃ k ≥ n, B k
  let L : Set X := ⋂ n : ℕ, E n
  have hL_eq : L = Filter.limsup B Filter.atTop := by
    ext x
    simp only [L, E, mem_iInter, mem_iUnion, exists_prop, Filter.limsup_eq_iInf_iSup_of_nat,
      iInf_eq_iInter, iSup_eq_iUnion]
  have hνL : (ν : Measure X) L = 0 := by
    rw [hL_eq]
    exact MeasureTheory.measure_limsup_atTop_eq_zero hsum_ne_top
  have hμL : (μ : Measure X) L = 0 := h_ac hνL
  have hEm : ∀ n : ℕ, MeasurableSet (E n) :=
    fun n ↦ MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hBm k
  have hEanti : Antitone E := by
    intro m n hmn x hx
    simp only [E, mem_iUnion, exists_prop] at hx ⊢
    rcases hx with ⟨k, hk, hxk⟩
    exact ⟨k, hmn.trans hk, hxk⟩
  have hL_inf : (μ : Measure X) L = ⨅ n : ℕ, (μ : Measure X) (E n) :=
    hEanti.measure_iInter (fun n ↦ (hEm n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩
  have hε_le : ∀ n : ℕ, ENNReal.ofReal ε ≤ (μ : Measure X) (E n) := by
    intro n
    have hBn : ENNReal.ofReal ε ≤ (μ : Measure X) (B n) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (μ : Measure X) (B n))]
      exact ENNReal.ofReal_le_ofReal (hμB n).le
    refine hBn.trans (measure_mono fun x hx ↦ ?_)
    simp only [E, mem_iUnion, exists_prop]
    exact ⟨n, le_refl n, hx⟩
  have hpos : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hle0 : ENNReal.ofReal ε ≤ 0 := by
    rw [← hμL, hL_inf]
    exact le_iInf hε_le
  exact not_lt_of_ge hle0 hpos

/-- $\mu$-topological stability is downward closed under absolute continuity `μ ≪ ν`. -/
theorem IsMuTopologicallyStable.of_absolutelyContinuous {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {f : C(X, X)}
    {μ ν : ProbabilityMeasure X} (hν : IsMuTopologicallyStable f ν)
    (h_ac : (μ : Measure X) ≪ (ν : Measure X)) :
    IsMuTopologicallyStable f μ := by
  rw [isMuTopologicallyStable_iff_forall_dist] at hν ⊢
  intro ε hε
  obtain ⟨ε', hε'0, hε'lt, hε'B⟩ := exists_measureReal_le_of_absolutelyContinuous h_ac hε
  obtain ⟨δ, hδ, hstab⟩ := hν ε' hε'0
  refine ⟨δ, hδ, fun g hg ↦ ?_⟩
  obtain ⟨Y, hYc, hgY, hνY, h, hh_dist, hh_conj⟩ := hstab g hg
  have hYm : MeasurableSet Yᶜ := hYc.isClosed.isOpen_compl.measurableSet
  refine ⟨Y, hYc, hgY, hε'B Yᶜ hYm hνY, h, fun y ↦ (hh_dist y).trans hε'lt.le, hh_conj⟩

/-- The set $\mathcal{M}_{top}(f)$ is $\prec$-invariant (downward closed under absolute
continuity). -/
theorem isACInvariant_topologicallyStableMeasures {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (f : C(X, X)) :
    IsACInvariant (topologicallyStableMeasures f) :=
  fun _ _ hν h_ac ↦ hν.of_absolutelyContinuous h_ac

/-- The atom set $A(\mu)$ equals $\{p \in X \mid \delta_p \ll \mu\}$. -/
theorem measureAtoms_eq_diracProba_absolutelyContinuous {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : ProbabilityMeasure X) :
    measureAtoms μ = {p : X | (diracProba p : Measure X) ≪ (μ : Measure X)} := by
  ext p
  simp only [mem_measureAtoms_iff, mem_ofPred_eq, Measure.AbsolutelyContinuous]
  constructor
  · intro hp s hs
    by_contra hne
    have hps : p ∈ s := by
      by_contra hp_not
      have hzero : (diracProba p : Measure X) s = 0 := by
        rw [diracProba_toMeasure_apply, Set.indicator_of_notMem hp_not]
      exact hne hzero
    have hle : (μ : Measure X) {p} ≤ (μ : Measure X) s :=
      measure_mono (Set.singleton_subset_iff.mpr hps)
    rw [hs] at hle
    exact hp.not_ge hle
  · intro h_ac
    refine pos_iff_ne_zero.mpr fun hzero ↦ ?_
    have hdir : (diracProba p : Measure X) {p} = 0 := h_ac hzero
    rw [diracProba_toMeasure_apply_of_mem (Set.mem_singleton p)] at hdir
    exact one_ne_zero hdir

/-- Every atom of a measure $\mu \in \mathcal{M}_{top}(f)$ is a topologically stable point of
`f`. -/
theorem measureAtoms_subset_topologicallyStablePts {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : C(X, X)} {μ : ProbabilityMeasure X}
    (hμ : μ ∈ topologicallyStableMeasures f) :
    measureAtoms μ ⊆ topologicallyStablePts f := by
  intro p hp
  rw [measureAtoms_eq_diracProba_absolutelyContinuous] at hp
  exact isTopologicallyStablePt_iff_diracProba.mpr
    (isACInvariant_topologicallyStableMeasures f hμ hp)

end ACInvarianceAndAtoms

/-! ### Conjugacy invariance under homeomorphisms (Lemma 6) -/

section ConjugacyInvariance

/-- Topological conjugate $H \circ f \circ H^{-1} : Z \to Z$ of `f : C(X, X)` by a
homeomorphism `H : X ≃ₜ Z`. -/
def conjContinuousMap {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (H : X ≃ₜ Z) (f : C(X, X)) : C(Z, Z) :=
  ⟨fun z ↦ H (f (H.symm z)), H.continuous.comp (f.continuous.comp H.symm.continuous)⟩

lemma conjContinuousMap_def {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (H : X ≃ₜ Z) (f : C(X, X)) :
    conjContinuousMap H f =
      ⟨fun z ↦ H (f (H.symm z)), H.continuous.comp (f.continuous.comp H.symm.continuous)⟩ := rfl

@[simp, grind =]
lemma conjContinuousMap_apply {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (H : X ≃ₜ Z) (f : C(X, X)) (z : Z) :
    conjContinuousMap H f z = H (f (H.symm z)) := rfl

@[simp]
lemma conjContinuousMap_refl {X : Type*} [TopologicalSpace X] (f : C(X, X)) :
    conjContinuousMap (Homeomorph.refl X) f = f := by
  ext x
  simp

@[simp]
lemma conjContinuousMap_symm {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (H : X ≃ₜ Z) (f : C(X, X)) :
    conjContinuousMap H.symm (conjContinuousMap H f) = f := by
  ext x
  simp

/-- Pushforward $H_*(\mu)$ of a probability measure `μ : ProbabilityMeasure X` along a
homeomorphism `H : X ≃ₜ Z`. -/
noncomputable def mapHomeomorphProb {X Z : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Z] [MeasurableSpace Z] (H : X ≃ₜ Z) (μ : ProbabilityMeasure X) :
    ProbabilityMeasure Z :=
  μ.map H

lemma mapHomeomorphProb_def {X Z : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Z] [MeasurableSpace Z] (H : X ≃ₜ Z) (μ : ProbabilityMeasure X) :
    mapHomeomorphProb H μ = μ.map H := rfl

@[simp, grind =]
lemma toMeasure_mapHomeomorphProb {X Z : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Z] [MeasurableSpace Z] (H : X ≃ₜ Z) (μ : ProbabilityMeasure X) :
    (mapHomeomorphProb H μ : Measure Z) = (μ : Measure X).map H := rfl

@[simp]
lemma mapHomeomorphProb_symm {X Z : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (H : X ≃ₜ Z) (μ : ProbabilityMeasure X) :
    mapHomeomorphProb H.symm (mapHomeomorphProb H μ) = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_mapHomeomorphProb, toMeasure_mapHomeomorphProb,
    Measure.map_map H.symm.continuous.measurable H.continuous.measurable]
  simp

@[simp]
lemma mapHomeomorphProb_apply_symm {X Z : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (H : X ≃ₜ Z) (ν : ProbabilityMeasure Z) :
    mapHomeomorphProb H (mapHomeomorphProb H.symm ν) = ν := by
  simpa using mapHomeomorphProb_symm H.symm ν

/-- $\mu$-topological stability is preserved under topological conjugacy by a homeomorphism
`H : X ≃ₜ Z`. -/
theorem IsMuTopologicallyStable.map_homeomorph {X Z : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (H : X ≃ₜ Z) {f : C(X, X)} {μ : ProbabilityMeasure X}
    (hμ : IsMuTopologicallyStable f μ) :
    IsMuTopologicallyStable (conjContinuousMap H f) (mapHomeomorphProb H μ) := by
  rw [isMuTopologicallyStable_iff_forall_dist] at hμ ⊢
  intro ε hε
  obtain ⟨ε_u, hε_u_pos, hH_unif⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous H.continuous)
      ε hε
  set ε' : ℝ := min ε (ε_u / 2)
  have hε'_pos : 0 < ε' := lt_min hε (half_pos hε_u_pos)
  obtain ⟨δ', hδ', hstab⟩ := hμ ε' hε'_pos
  obtain ⟨δ_u, hδ_u_pos, hHsymm_unif⟩ :=
    Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous H.symm.continuous) δ' hδ'
  set δ : ℝ := δ_u / 2
  have hδ_pos : 0 < δ := half_pos hδ_u_pos
  refine ⟨δ, hδ_pos, fun g' hg' ↦ ?_⟩
  let g : C(X, X) := conjContinuousMap H.symm g'
  have hg_dist : c0Dist f g ≤ δ' := by
    rw [c0Dist_le_iff hδ'.le]
    intro x
    have hfg' : dist (conjContinuousMap H f (H x)) (g' (H x)) ≤ δ :=
      (dist_apply_le_c0Dist (conjContinuousMap H f) g' (H x)).trans hg'
    have hlt : dist (conjContinuousMap H f (H x)) (g' (H x)) < δ_u :=
      hfg'.trans_lt (half_lt_self hδ_u_pos)
    have hmap := (hHsymm_unif hlt).le
    simpa [g] using hmap
  obtain ⟨Y', hY'c, hgY', hμY', h', hh'_dist, hh'_conj⟩ := hstab g hg_dist
  let Y : Set Z := H '' Y'
  have hYc : IsCompact Y := hY'c.image H.continuous
  have hgY : MapsTo (⇑g') Y Y := by
    rintro z ⟨x, hx, rfl⟩
    refine ⟨g x, hgY' hx, ?_⟩
    simp [g]
  have hpre_compl : H ⁻¹' Yᶜ = Y'ᶜ := by
    ext x
    simp [Y]
  have hmeas_compl : (mapHomeomorphProb H μ : Measure Z).real Yᶜ ≤ ε := by
    have hYc_m : MeasurableSet Yᶜ := hYc.isClosed.isOpen_compl.measurableSet
    rw [Measure.real, toMeasure_mapHomeomorphProb,
      Measure.map_apply H.continuous.measurable hYc_m, hpre_compl]
    exact hμY'.trans (min_le_left _ _)
  have hmem_inv : ∀ z : ↥Y, H.symm z.1 ∈ Y' := by
    rintro ⟨z, x, hx, rfl⟩
    simpa using hx
  let h : C(↥Y, Z) :=
    ⟨fun z ↦ H (h' ⟨H.symm z.1, hmem_inv z⟩),
      H.continuous.comp (h'.continuous.comp
        ((H.symm.continuous.comp continuous_subtype_val).subtype_mk hmem_inv))⟩
  refine ⟨Y, hYc, hgY, hmeas_compl, h, fun z ↦ ?_, fun z ↦ ?_⟩
  · have hd' : dist (h' ⟨H.symm z.1, hmem_inv z⟩) (H.symm z.1) ≤ ε' :=
      hh'_dist ⟨H.symm z.1, hmem_inv z⟩
    have hd_lt : dist (h' ⟨H.symm z.1, hmem_inv z⟩) (H.symm z.1) < ε_u :=
      hd'.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε_u_pos))
    simpa [h] using (hH_unif hd_lt).le
  · have hconj' := hh'_conj ⟨H.symm z.1, hmem_inv z⟩
    change H (f (H.symm (H (h' ⟨H.symm z.1, hmem_inv z⟩)))) =
      H (h' ⟨H.symm (g' z.1), hmem_inv ⟨g' z.1, hgY z.2⟩⟩)
    rw [H.symm_apply_apply, hconj']
    congr 2
    ext1
    change g (H.symm z.1) = H.symm (g' z.1)
    simp [g]

/-- Compatibility of $\mathcal{M}_{top}(f)$ with topological conjugacy:
$\mathcal{M}_{top}(H \circ f \circ H^{-1}) = H_*(\mathcal{M}_{top}(f))$. -/
theorem topologicallyStableMeasures_conjContinuousMap {X Z : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (H : X ≃ₜ Z) (f : C(X, X)) :
    topologicallyStableMeasures (conjContinuousMap H f) =
      mapHomeomorphProb H '' topologicallyStableMeasures f := by
  ext ν
  constructor
  · intro hν
    refine ⟨mapHomeomorphProb H.symm ν, ?_, mapHomeomorphProb_apply_symm H ν⟩
    have hconj := hν.map_homeomorph H.symm
    rwa [conjContinuousMap_symm] at hconj
  · rintro ⟨μ, hμ, rfl⟩
    exact hμ.map_homeomorph H

end ConjugacyInvariance

/-! ### Convexity under positive expansivity (Lemma 7) -/

section Convexity

/-- If `f : C(X, X)` is positively expansive and $\mu$- and $\nu$-topologically stable, then `f`
is $(t \mu + (1 - t) \nu)$-topologically stable for all $0 \le t \le 1$. -/
theorem IsMuTopologicallyStable.probConvexComb {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    {f : C(X, X)} (hf : Dynamics.IsPositivelyExpansive (⇑f))
    {μ ν : ProbabilityMeasure X} (hμ : IsMuTopologicallyStable f μ)
    (hν : IsMuTopologicallyStable f ν) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    IsMuTopologicallyStable f (probConvexComb μ ν ht₀ ht₁) := by
  obtain ⟨e, he_pos, he⟩ := hf
  rw [isMuTopologicallyStable_iff_forall_dist] at hμ hν ⊢
  intro ε hε
  set ε' : ℝ := min (e / 2) ε
  have hε'_pos : 0 < ε' := lt_min (half_pos he_pos) hε
  obtain ⟨δμ, hδμ_pos, hstabμ⟩ := hμ ε' hε'_pos
  obtain ⟨δν, hδν_pos, hstabν⟩ := hν ε' hε'_pos
  refine ⟨min δμ δν, lt_min hδμ_pos hδν_pos, fun g hg ↦ ?_⟩
  obtain ⟨Yμ, hYμc, hgYμ, hμ_meas, hμ', hhμ_dist, hhμ_conj⟩ :=
    hstabμ g (hg.trans (min_le_left _ _))
  obtain ⟨Yν, hYνc, hgYν, hν_meas, hν', hhν_dist, hhν_conj⟩ :=
    hstabν g (hg.trans (min_le_right _ _))
  let Y : Set X := Yμ ∪ Yν
  have hYc : IsCompact Y := hYμc.union hYνc
  have hgY : MapsTo (⇑g) Y Y := by
    rintro x (hx | hx)
    · exact Or.inl (hgYμ hx)
    · exact Or.inr (hgYν hx)
  have hmeas :
      (Papers.arxiv_2510_22246.probConvexComb μ ν ht₀ ht₁ : Measure X).real Yᶜ ≤ ε := by
    have hc1 : Yᶜ ⊆ Yμᶜ := compl_subset_compl.mpr Set.subset_union_left
    have hc2 : Yᶜ ⊆ Yνᶜ := compl_subset_compl.mpr Set.subset_union_right
    have h1 : (μ : Measure X).real Yᶜ ≤ ε' := (measureReal_mono hc1).trans hμ_meas
    have h2 : (ν : Measure X).real Yᶜ ≤ ε' := (measureReal_mono hc2).trans hν_meas
    rw [measureReal_probConvexComb_apply]
    have hcomb : t * (μ : Measure X).real Yᶜ + (1 - t) * (ν : Measure X).real Yᶜ ≤
        t * ε' + (1 - t) * ε' :=
      add_le_add (mul_le_mul_of_nonneg_left h1 ht₀)
        (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht₁))
    have hlin : t * ε' + (1 - t) * ε' = ε' := by ring
    exact (hcomb.trans_eq hlin).trans (min_le_right _ _)
  have hagree : ∀ ⦃x : X⦄ (hxμ : x ∈ Yμ) (hxν : x ∈ Yν), hμ' ⟨x, hxμ⟩ = hν' ⟨x, hxν⟩ := by
    intro x hxμ hxν
    refine he fun n ↦ ?_
    have hiter_μ : ∀ k : ℕ, (⇑f)^[k] (hμ' ⟨x, hxμ⟩) = hμ' ⟨(⇑g)^[k] x, hgYμ.iterate k hxμ⟩ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        exact (hhμ_conj ⟨(⇑g)^[k] x, hgYμ.iterate k hxμ⟩).trans
          (congrArg hμ' (Subtype.ext (Function.iterate_succ_apply' (⇑g) k x).symm))
    have hiter_ν : ∀ k : ℕ, (⇑f)^[k] (hν' ⟨x, hxν⟩) = hν' ⟨(⇑g)^[k] x, hgYν.iterate k hxν⟩ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        exact (hhν_conj ⟨(⇑g)^[k] x, hgYν.iterate k hxν⟩).trans
          (congrArg hν' (Subtype.ext (Function.iterate_succ_apply' (⇑g) k x).symm))
    rw [hiter_μ n, hiter_ν n]
    have d1 : dist (hμ' ⟨(⇑g)^[n] x, hgYμ.iterate n hxμ⟩) ((⇑g)^[n] x) ≤ e / 2 :=
      (hhμ_dist ⟨(⇑g)^[n] x, hgYμ.iterate n hxμ⟩).trans (min_le_left _ _)
    have d2 : dist ((⇑g)^[n] x) (hν' ⟨(⇑g)^[n] x, hgYν.iterate n hxν⟩) ≤ e / 2 := by
      rw [dist_comm]
      exact (hhν_dist ⟨(⇑g)^[n] x, hgYν.iterate n hxν⟩).trans (min_le_left _ _)
    calc dist (hμ' ⟨(⇑g)^[n] x, hgYμ.iterate n hxμ⟩) (hν' ⟨(⇑g)^[n] x, hgYν.iterate n hxν⟩)
        ≤ dist (hμ' ⟨(⇑g)^[n] x, hgYμ.iterate n hxμ⟩) ((⇑g)^[n] x) +
            dist ((⇑g)^[n] x) (hν' ⟨(⇑g)^[n] x, hgYν.iterate n hxν⟩) := dist_triangle _ _ _
      _ ≤ e / 2 + e / 2 := add_le_add d1 d2
      _ = e := add_halves e
  classical
  let H0 : X → X := fun x ↦
    if hxμ : x ∈ Yμ then hμ' ⟨x, hxμ⟩ else if hxν : x ∈ Yν then hν' ⟨x, hxν⟩ else x
  have hH0_μ : ∀ ⦃x : X⦄ (hx : x ∈ Yμ), H0 x = hμ' ⟨x, hx⟩ := by
    intro x hx
    dsimp only [H0]
    exact dite_eq_left hx
  have hH0_ν : ∀ ⦃x : X⦄ (hx : x ∈ Yν), H0 x = hν' ⟨x, hx⟩ := by
    intro x hxν
    dsimp only [H0]
    by_cases hxμ : x ∈ Yμ
    · rw [dite_eq_left hxμ]
      exact hagree hxμ hxν
    · rw [dite_eq_right hxμ, dite_eq_left hxν]
  have hcont_μ : ContinuousOn H0 Yμ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Yμ.domRestrict H0 = hμ' := by
      ext y
      exact hH0_μ y.2
    rw [heq]
    exact hμ'.continuous
  have hcont_ν : ContinuousOn H0 Yν := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Yν.domRestrict H0 = hν' := by
      ext y
      exact hH0_ν y.2
    rw [heq]
    exact hν'.continuous
  have hcont_Y : ContinuousOn H0 Y :=
    hcont_μ.union_of_isClosed hcont_ν hYμc.isClosed hYνc.isClosed
  let h : C(↥Y, X) := ⟨fun y ↦ H0 y.1, continuousOn_iff_continuous_domRestrict.mp hcont_Y⟩
  refine ⟨Y, hYc, hgY, hmeas, h, fun y ↦ ?_, fun y ↦ ?_⟩
  · rcases y.2 with hy | hy
    · change dist (H0 y.1) y.1 ≤ ε
      rw [hH0_μ hy]
      exact (hhμ_dist ⟨y.1, hy⟩).trans (min_le_right _ _)
    · change dist (H0 y.1) y.1 ≤ ε
      rw [hH0_ν hy]
      exact (hhν_dist ⟨y.1, hy⟩).trans (min_le_right _ _)
  · rcases y.2 with hy | hy
    · change f (H0 y.1) = H0 (g y.1)
      rw [hH0_μ hy, hH0_μ (hgYμ hy)]
      exact hhμ_conj ⟨y.1, hy⟩
    · change f (H0 y.1) = H0 (g y.1)
      rw [hH0_ν hy, hH0_ν (hgYν hy)]
      exact hhν_conj ⟨y.1, hy⟩

/-- If `f : C(X, X)` is positively expansive, then $\mathcal{M}_{top}(f)$ is convex. -/
theorem isMeasureConvex_topologicallyStableMeasures {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    {f : C(X, X)} (hf : Dynamics.IsPositivelyExpansive (⇑f)) :
    IsMeasureConvex (topologicallyStableMeasures f) :=
  fun _ _ hμ hν _ ht₀ ht₁ ↦ hμ.probConvexComb hf hν ht₀ ht₁

end Convexity

/-! ### Comparison with $\mu$-topological set-valued stability (Lemma 8 and Example 2) -/

section SetValuedComparison

/-- Extension of a continuous map `h : C(↥Y, X)` on a subset `Y` to a set-valued map
`X → Set X` taking `{h ⟨x, hx⟩}` on `Y` and `∅` off `Y`. -/
noncomputable def setValuedOfClosed {X : Type*} [TopologicalSpace X]
    (Y : Set X) (h : C(↥Y, X)) (x : X) : Set X := by
  classical
  exact if hx : x ∈ Y then {h ⟨x, hx⟩} else ∅

lemma setValuedOfClosed_def {X : Type*} [TopologicalSpace X]
    (Y : Set X) (h : C(↥Y, X)) (x : X) :
    setValuedOfClosed Y h x = @dite (Set X) (x ∈ Y) (Classical.propDecidable _)
      (fun hx ↦ {h ⟨x, hx⟩}) (fun _ ↦ ∅) := rfl

@[simp]
lemma setValuedOfClosed_of_mem {X : Type*} [TopologicalSpace X]
    {Y : Set X} {h : C(↥Y, X)} {x : X} (hx : x ∈ Y) :
    setValuedOfClosed Y h x = {h ⟨x, hx⟩} := by
  classical
  exact dite_eq_left hx

@[simp]
lemma setValuedOfClosed_of_notMem {X : Type*} [TopologicalSpace X]
    {Y : Set X} {h : C(↥Y, X)} {x : X} (hx : x ∉ Y) :
    setValuedOfClosed Y h x = ∅ := by
  classical
  exact dite_eq_right hx

@[simp]
lemma setValuedDom_setValuedOfClosed {X : Type*} [TopologicalSpace X]
    (Y : Set X) (h : C(↥Y, X)) :
    setValuedDom (setValuedOfClosed Y h) = Y := by
  ext x
  by_cases hx : x ∈ Y
  · simp [hx]
  · simp [hx]

private lemma isCompact_setValuedOfClosed {X : Type*} [TopologicalSpace X]
    (Y : Set X) (h : C(↥Y, X)) (x : X) :
    IsCompact (setValuedOfClosed Y h x) := by
  by_cases hx : x ∈ Y
  · simp [hx]
  · simp [hx]

private lemma upperHemicontinuous_setValuedOfClosed {X : Type*} [TopologicalSpace X]
    {Y : Set X} (hY : IsClosed Y) (h : C(↥Y, X)) :
    UpperHemicontinuous (setValuedOfClosed Y h) := by
  rw [upperHemicontinuous_iff_forall_isOpen]
  intro x u hu hHxu
  by_cases hx : x ∈ Y
  · have hmem : h ⟨x, hx⟩ ∈ u := by
      rw [setValuedOfClosed_of_mem hx] at hHxu
      exact hHxu (Set.mem_singleton _)
    obtain ⟨U, hUo, hUpre⟩ := isOpen_induced_iff.mp (hu.preimage h.continuous)
    have hxU : x ∈ U := by
      change (⟨x, hx⟩ : ↥Y) ∈ Subtype.val ⁻¹' U
      rw [hUpre]
      exact hmem
    refine Filter.eventually_of_mem (hUo.mem_nhds hxU) fun x' hx'U ↦ ?_
    by_cases hx' : x' ∈ Y
    · rw [setValuedOfClosed_of_mem hx', Set.singleton_subset_iff]
      change (⟨x', hx'⟩ : ↥Y) ∈ h ⁻¹' u
      rw [← hUpre]
      exact hx'U
    · rw [setValuedOfClosed_of_notMem hx']
      exact Set.empty_subset _
  · refine Filter.eventually_of_mem (hY.isOpen_compl.mem_nhds hx) fun x' hx' ↦ ?_
    rw [setValuedOfClosed_of_notMem hx']
    exact Set.empty_subset _

/-- Every $\mu$-topologically stable map with respect to a nonatomic probability measure `μ` is
$\mu$-topologically set-valued stable. -/
theorem IsMuTopologicallyStable.isMuSetValuedStable_of_isNonatomicProbMeasure
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : C(X, X)} {μ : ProbabilityMeasure X}
    (hμ : IsMuTopologicallyStable f μ) (hna : IsNonatomicProbMeasure μ) :
    IsMuSetValuedStable f μ := by
  rw [isMuTopologicallyStable_iff_forall_dist] at hμ
  rw [isMuSetValuedStable_iff]
  intro ε hε
  obtain ⟨δ, hδ, hstab⟩ := hμ ε hε
  refine ⟨δ, hδ, fun g hg ↦ ?_⟩
  obtain ⟨Y, hYc, hgY, hmeas, h, hh_dist, hh_conj⟩ := hstab g hg
  refine ⟨setValuedOfClosed Y h, upperHemicontinuous_setValuedOfClosed hYc.isClosed h,
    isCompact_setValuedOfClosed Y h, ?_, ?_, ?_, ?_⟩
  · rw [setValuedDom_setValuedOfClosed]
    have hcompl : (μ : Measure X).real Yᶜ = 1 - (μ : Measure X).real Y := by
      rw [measureReal_compl hYc.isClosed.measurableSet, Measure.real, measure_univ,
        ENNReal.toReal_one]
    linarith
  · intro x
    by_cases hx : x ∈ Y
    · rw [setValuedOfClosed_of_mem hx]
      exact (isNonatomicProbMeasure_iff.mp hna) (h ⟨x, hx⟩)
    · rw [setValuedOfClosed_of_notMem hx, measure_empty]
  · intro x z hz
    by_cases hx : x ∈ Y
    · rw [setValuedOfClosed_of_mem hx, Set.mem_singleton_iff] at hz
      rw [hz, Metric.mem_closedBall]
      exact hh_dist ⟨x, hx⟩
    · rw [setValuedOfClosed_of_notMem hx] at hz
      exact False.elim hz
  · intro x hx_dom
    rw [setValuedDom_setValuedOfClosed] at hx_dom
    rw [setValuedOfClosed_of_mem hx_dom, setValuedOfClosed_of_mem (hgY hx_dom), Set.image_singleton,
      hh_conj ⟨x, hx_dom⟩]

/-- For every continuous map `f : C(X, X)`,
$\mathcal{M}_{na}(X) \cap \mathcal{M}_{top}(f) \subseteq \mathcal{M}_{top*}(f)$. -/
theorem nonatomicMeasures_inter_topologicallyStableMeasures_subset
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : C(X, X)) :
    nonatomicMeasures X ∩ topologicallyStableMeasures f ⊆ setValuedStableMeasures f :=
  fun _ ⟨hna, hμ⟩ ↦ hμ.isMuSetValuedStable_of_isNonatomicProbMeasure hna

/-- At any isolated fixed point `p` of `f : C(X, X)`, the Dirac measure `diracProba p` lies in
$\mathcal{M}_{top}(f) \setminus \mathcal{M}_{top*}(f)$. -/
theorem diracProba_mem_topologicallyStableMeasures_diff_setValuedStableMeasures_of_isolated_fixedPt
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : C(X, X)} {p : X} (hp_open : IsOpen ({p} : Set X)) (hfp : f p = p) :
    diracProba p ∈ topologicallyStableMeasures f ∧
      diracProba p ∉ setValuedStableMeasures f := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hp_open p (Set.mem_singleton p)
  constructor
  · rw [← isTopologicallyStablePt_iff_diracProba, isTopologicallyStablePt_iff_forall_dist]
    intro ε hε
    refine ⟨r / 2, half_pos hr_pos, fun g hg ↦ ?_⟩
    have hgp : g p = p := by
      have hd : dist (g p) p < r := by
        calc dist (g p) p
            = dist (g p) (f p) := by rw [hfp]
          _ = dist (f p) (g p) := dist_comm _ _
          _ ≤ c0Dist f g := dist_apply_le_c0Dist f g p
          _ < r := hg.trans_lt (half_lt_self hr_pos)
      exact Set.mem_singleton_iff.mp (hr_sub hd)
    have hforb : Dynamics.forwardOrbitClosure (⇑g) p = {p} := by
      apply Set.Subset.antisymm
      · refine Dynamics.IsClosedInvariant.forwardOrbitClosure_subset
          ⟨isClosed_singleton, fun _ hx ↦ ?_⟩ (Set.mem_singleton p)
        rw [Set.mem_singleton_iff.mp hx, hgp]
        exact Set.mem_singleton p
      · exact Set.singleton_subset_iff.mpr (Dynamics.mem_forwardOrbitClosure_self (⇑g) p)
    refine ⟨inclusionMap, fun y ↦ ?_, fun y ↦ ?_⟩
    · simp [hε.le]
    · have hy : y.1 = p := Set.mem_singleton_iff.mp (hforb ▸ y.2)
      simp [hy, hfp, hgp]
  · intro hsv
    rw [mem_setValuedStableMeasures_iff, isMuSetValuedStable_iff] at hsv
    set ε : ℝ := min (r / 2) (1 / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hr_pos) (by norm_num)
    obtain ⟨δ, hδ, hstab⟩ := hsv ε hε_pos
    obtain ⟨H, _, _, hdom, hnull, hball, _⟩ := hstab f (by simp [hδ.le])
    have hp_dom : p ∈ setValuedDom H := by
      by_contra hp_not
      have hzero : (diracProba p : Measure X) (setValuedDom H) = 0 := by
        rw [diracProba_toMeasure_apply, Set.indicator_of_notMem hp_not]
      have hreal : (diracProba p : Measure X).real (setValuedDom H) = 0 := by
        rw [Measure.real, hzero, ENNReal.toReal_zero]
      have hε_half : ε ≤ 1 / 2 := min_le_right _ _
      linarith
    obtain ⟨z, hz⟩ := hp_dom
    have hz_ball : z ∈ Metric.ball p r :=
      (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr_pos)))
        (hball p hz)
    have hzp : z = p := Set.mem_singleton_iff.mp (hr_sub hz_ball)
    have hpH : p ∈ H p := hzp ▸ hz
    have h1_le : (1 : ℝ≥0∞) ≤ (diracProba p : Measure X) (H p) := by
      calc (1 : ℝ≥0∞)
          = (diracProba p : Measure X) {p} :=
              (diracProba_toMeasure_apply_of_mem (Set.mem_singleton p)).symm
        _ ≤ (diracProba p : Measure X) (H p) :=
              measure_mono (Set.singleton_subset_iff.mpr hpH)
    rw [hnull p] at h1_le
    exact one_ne_zero (le_antisymm h1_le bot_le)

/-- There exist a nontrivial compact metric Borel space `X` and `f : C(X, X)` such that
$\mathcal{M}_{top}(f) \not\subseteq \mathcal{M}_{top*}(f)$. -/
theorem exists_topologicallyStableMeasures_not_subset_setValuedStableMeasures :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nontrivial X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (f : C(X, X)),
      ¬ (topologicallyStableMeasures f ⊆ setValuedStableMeasures f) := by
  let S : Set ℝ := {0, 1}
  have hSc : CompactSpace ↥S := isCompact_iff_compactSpace.mp (Set.toFinite S).isCompact
  have hSnt : Nontrivial ↥S :=
    ⟨⟨⟨0, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
  let p : ↥S := ⟨0, Or.inl rfl⟩
  have hp_open : IsOpen ({p} : Set ↥S) := by
    have : Finite ↥S := (Set.toFinite S).to_subtype
    exact isOpen_discrete {p}
  obtain ⟨hm_top, hm_not⟩ :=
    diracProba_mem_topologicallyStableMeasures_diff_setValuedStableMeasures_of_isolated_fixedPt
      (f := ContinuousMap.id ↥S) hp_open rfl
  exact ⟨↥S, inferInstance, hSc, hSnt, inferInstance, inferInstance, ContinuousMap.id ↥S,
    fun hsub ↦ hm_not (hsub hm_top)⟩

end SetValuedComparison

/-! ### Source-errata counterexamples -/

section ErrataCounterexamples

/-- Literal base-point neighborhood condition from the source paper's prose reminder of upper
semicontinuity, quantifying over `O ∈ 𝓝 x` instead of `O ∈ 𝓝ˢ (H x)`. -/
def IsLiteralPointUSC {X : Type*} [PseudoMetricSpace X] (H : X → Set X) : Prop :=
  ∀ x ∈ setValuedDom H, ∀ O ∈ 𝓝 x, ∃ η > 0, ∀ y : X, dist x y ≤ η → H y ⊆ O

lemma isLiteralPointUSC_def {X : Type*} [PseudoMetricSpace X] (H : X → Set X) :
    IsLiteralPointUSC H =
      (∀ x ∈ setValuedDom H, ∀ O ∈ 𝓝 x, ∃ η > 0, ∀ y : X, dist x y ≤ η → H y ⊆ O) := rfl

@[simp, grind =]
lemma isLiteralPointUSC_iff {X : Type*} [PseudoMetricSpace X] {H : X → Set X} :
    IsLiteralPointUSC H ↔
      ∀ x ∈ setValuedDom H, ∀ O ∈ 𝓝 x, ∃ η > 0, ∀ y : X, dist x y ≤ η → H y ⊆ O := Iff.rfl

/-- In any metric space, the literal base-point neighborhood condition forces `H x = {x}` at every
point `x ∈ setValuedDom H`. -/
theorem IsLiteralPointUSC.eq_singleton {X : Type*} [MetricSpace X] {H : X → Set X}
    (hUSC : IsLiteralPointUSC H) {x : X} (hx : x ∈ setValuedDom H) :
    H x = {x} := by
  obtain ⟨z₀, hz₀⟩ := hx
  have hforall : ∀ z ∈ H x, z = x := by
    intro z hz
    by_contra hzx
    have hO_open : IsOpen ({z}ᶜ : Set X) := isClosed_singleton.isOpen_compl
    have hxO : x ∈ ({z}ᶜ : Set X) := by
      simpa [Set.mem_compl_iff, Set.mem_singleton_iff, eq_comm] using hzx
    obtain ⟨η, hη, hsub⟩ := hUSC x ⟨z₀, hz₀⟩ ({z}ᶜ) (hO_open.mem_nhds hxO)
    have hxx : dist x x ≤ η := by
      rw [dist_self]
      exact hη.le
    exact hsub x hxx hz (Set.mem_singleton z)
  have hxH : x ∈ H x := hforall z₀ hz₀ ▸ hz₀
  exact Set.Subset.antisymm (fun z hz ↦ Set.mem_singleton_iff.mpr (hforall z hz))
    (Set.singleton_subset_iff.mpr hxH)

/-- Variant of `IsMuSetValuedStable` replacing standard `UpperHemicontinuous H` by the literal
base-point neighborhood condition `IsLiteralPointUSC H`. -/
def IsMuLiteralSetValuedStable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    (f : C(X, X)) (μ : ProbabilityMeasure X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X), c0Dist f g ≤ δ →
    ∃ H : X → Set X, IsLiteralPointUSC H ∧ (∀ x : X, IsCompact (H x)) ∧
      1 - ε ≤ (μ : Measure X).real (setValuedDom H) ∧
      (∀ x : X, (μ : Measure X) (H x) = 0) ∧
      (∀ x : X, H x ⊆ Metric.closedBall x ε) ∧
      (∀ x ∈ setValuedDom H, (⇑f) '' H x = H (g x))

lemma isMuLiteralSetValuedStable_def {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] (f : C(X, X)) (μ : ProbabilityMeasure X) :
    IsMuLiteralSetValuedStable f μ =
      (∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X), c0Dist f g ≤ δ →
        ∃ H : X → Set X, IsLiteralPointUSC H ∧ (∀ x : X, IsCompact (H x)) ∧
          1 - ε ≤ (μ : Measure X).real (setValuedDom H) ∧
          (∀ x : X, (μ : Measure X) (H x) = 0) ∧
          (∀ x : X, H x ⊆ Metric.closedBall x ε) ∧
          (∀ x ∈ setValuedDom H, (⇑f) '' H x = H (g x))) := rfl

@[simp, grind =]
lemma isMuLiteralSetValuedStable_iff {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] {f : C(X, X)} {μ : ProbabilityMeasure X} :
    IsMuLiteralSetValuedStable f μ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ g : C(X, X), c0Dist f g ≤ δ →
        ∃ H : X → Set X, IsLiteralPointUSC H ∧ (∀ x : X, IsCompact (H x)) ∧
          1 - ε ≤ (μ : Measure X).real (setValuedDom H) ∧
          (∀ x : X, (μ : Measure X) (H x) = 0) ∧
          (∀ x : X, H x ⊆ Metric.closedBall x ε) ∧
          (∀ x ∈ setValuedDom H, (⇑f) '' H x = H (g x)) := Iff.rfl

/-- Canonical Haar probability measure on `UnitAddCircle`. -/
noncomputable def unitAddCircleHaarProba : ProbabilityMeasure UnitAddCircle :=
  ⟨volume, ⟨by rw [AddCircle.measure_univ, ENNReal.ofReal_one]⟩⟩

lemma unitAddCircleHaarProba_def :
    (unitAddCircleHaarProba : Measure UnitAddCircle) = volume := rfl

@[simp, grind =]
lemma toMeasure_unitAddCircleHaarProba :
    (unitAddCircleHaarProba : Measure UnitAddCircle) = volume := rfl

/-- Haar probability measure on `UnitAddCircle` is nonatomic. -/
theorem isNonatomicProbMeasure_unitAddCircleHaarProba :
    IsNonatomicProbMeasure unitAddCircleHaarProba := by
  rw [isNonatomicProbMeasure_iff]
  intro x
  change volume ({x} : Set UnitAddCircle) = 0
  rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
  simp

/-- No continuous self-map `f : C(UnitAddCircle, UnitAddCircle)` satisfies the literal
base-point neighborhood set-valued stability property with respect to Haar measure. -/
theorem not_isMuLiteralSetValuedStable_unitAddCircle_haar
    (f : C(UnitAddCircle, UnitAddCircle)) :
    ¬ IsMuLiteralSetValuedStable f unitAddCircleHaarProba := by
  intro hf
  obtain ⟨δ, hδ, hstab⟩ := hf (1 / 2) (by norm_num)
  set η : ℝ := min δ (1 / 2)
  have hη_pos : 0 < η := lt_min hδ (by norm_num)
  have hη_le_δ : η ≤ δ := min_le_left _ _
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  have hdist_η : dist (η : UnitAddCircle) (0 : UnitAddCircle) = η := by
    have hcoe0 : ((0 : ℝ) : UnitAddCircle) = 0 := by simp
    rw [← hcoe0, UnitAddCircle.dist_coe_eq_abs_of_le_half (by
      rw [sub_zero, abs_of_pos hη_pos]
      exact hη_le_half), sub_zero, abs_of_pos hη_pos]
  have hη_ne_zero : (η : UnitAddCircle) ≠ 0 := by
    intro h0
    rw [h0, dist_self] at hdist_η
    linarith
  let g : C(UnitAddCircle, UnitAddCircle) :=
    ⟨fun z ↦ f z + (η : UnitAddCircle), f.continuous.add continuous_const⟩
  have hg_dist : c0Dist f g ≤ δ := by
    rw [c0Dist_le_iff hδ.le]
    intro z
    have hdz : dist (f z) (g z) = dist (η : UnitAddCircle) (0 : UnitAddCircle) := by
      change dist (f z) (f z + (η : UnitAddCircle)) = dist (η : UnitAddCircle) 0
      rw [dist_eq_norm, dist_eq_norm, sub_zero, sub_add_cancel_left, norm_neg]
    rw [hdz, hdist_η]
    exact hη_le_δ
  obtain ⟨H, hUSC, _, hdom, _, _, hconj⟩ := hstab g hg_dist
  have hdom_empty : setValuedDom H = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hHx : H x = {x} := hUSC.eq_singleton hx
    have hHgx_eq : H (g x) = {f x} := by
      rw [← hconj x hx, hHx, Set.image_singleton]
    have hgx_dom : g x ∈ setValuedDom H := by
      rw [mem_setValuedDom_iff, hHgx_eq]
      exact Set.singleton_nonempty _
    have hHgx_self : H (g x) = {g x} := hUSC.eq_singleton hgx_dom
    have hfx_eq : f x = g x := by
      have : (f x) ∈ ({g x} : Set UnitAddCircle) := by
        rw [← hHgx_self, hHgx_eq]
        exact Set.mem_singleton _
      exact Set.mem_singleton_iff.mp this
    have h0 : (η : UnitAddCircle) = 0 := by
      have h1 : f x = f x + (η : UnitAddCircle) := hfx_eq
      exact (add_eq_left.mp h1.symm)
    exact hη_ne_zero h0
  rw [hdom_empty, measureReal_empty] at hdom
  norm_num at hdom

/-- Concrete separation witness on `UnitAddCircle`: the expanding doubling map
`Dynamics.circleMulMap 2` fails `IsMuLiteralSetValuedStable` with respect to Haar measure. -/
theorem not_literal_prose_usc_circleMulMap_two :
    ¬ IsMuLiteralSetValuedStable
      ⟨Dynamics.circleMulMap 2, Dynamics.continuous_circleMulMap 2⟩
      unitAddCircleHaarProba :=
  not_isMuLiteralSetValuedStable_unitAddCircle_haar _

/-- Whenever a closed forward `g`-invariant subset `Y` is not backward `g`-invariant
(`∃ x ∉ Y, g x ∈ Y`), the set-valued extension `setValuedOfClosed Y h` fails the unrestricted
equation `f '' H x = H (g x)` on `X`. -/
theorem not_forall_image_setValuedOfClosed_eq_of_not_preimage_subset
    {X : Type*} [TopologicalSpace X] (f g : X → X) {Y : Set X} (h : C(↥Y, X))
    {x : X} (hx_not : x ∉ Y) (hgx : g x ∈ Y) :
    ¬ (∀ z : X, f '' setValuedOfClosed Y h z = setValuedOfClosed Y h (g z)) := by
  intro hall
  have h1 := hall x
  rw [setValuedOfClosed_of_notMem hx_not, Set.image_empty, setValuedOfClosed_of_mem hgx] at h1
  exact Set.singleton_ne_empty _ h1.symm

/-- Concrete failure of the unrestricted display `f '' H x = H (g x)` for `setValuedOfClosed` on
`UnitAddCircle` with `f = g = Dynamics.circleMulMap 2`, `Y = {0}`, and `x = (1 / 2 : ℝ)`. -/
theorem not_forall_image_setValuedOfClosed_circleMulMap_two :
    ¬ (∀ z : UnitAddCircle,
      Dynamics.circleMulMap 2 ''
          setValuedOfClosed ({0} : Set UnitAddCircle) (inclusionMap (S := {0})) z =
        setValuedOfClosed ({0} : Set UnitAddCircle) (inclusionMap (S := {0}))
          (Dynamics.circleMulMap 2 z)) := by
  have hx_not : (((1 / 2 : ℝ) : UnitAddCircle)) ∉ ({0} : Set UnitAddCircle) := by
    rw [Set.mem_singleton_iff]
    intro h0
    have hd : dist (((1 / 2 : ℝ) : UnitAddCircle)) ((0 : ℝ) : UnitAddCircle) = 1 / 2 := by
      rw [UnitAddCircle.dist_coe_eq_abs_of_le_half (by norm_num)]
      norm_num
    have hcoe0 : ((0 : ℝ) : UnitAddCircle) = 0 := by simp
    rw [h0, hcoe0, dist_self] at hd
    norm_num at hd
  have hgx : Dynamics.circleMulMap 2 (((1 / 2 : ℝ) : UnitAddCircle)) ∈
      ({0} : Set UnitAddCircle) := by
    rw [Set.mem_singleton_iff, Dynamics.circleMulMap_coe, Nat.cast_ofNat]
    have h1 : ((2 : ℝ) * (1 / 2) : ℝ) = ((0 : ℝ) + (1 : ℤ) : ℝ) := by norm_num
    rw [h1, UnitAddCircle.coe_add_int]
    simp
  exact not_forall_image_setValuedOfClosed_eq_of_not_preimage_subset
    (Dynamics.circleMulMap 2) (Dynamics.circleMulMap 2) (inclusionMap (S := {0})) hx_not hgx

end ErrataCounterexamples

end Papers.arxiv_2510_22246
