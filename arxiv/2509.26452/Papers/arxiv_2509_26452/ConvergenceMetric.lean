module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evren M. Turan, Stefano Moret, André Bardow, "ORACLE: A rigorous metric and method to explore all
near-optimal designs for energy systems", arXiv:2509.26452 (2025-11-19),
https://arxiv.org/abs/2509.26452. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_26452.FormulationDefs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Convergence Metric, Hausdorff Sandwich Guarantees, and Missed-Design Bounds

Rigorous analytical properties of the ORACLE max-min convergence metric `maxMinDist I O`,
exact attainment of the trial point on compact outer approximations, Hausdorff-distance sandwich
identities and error bounds for inner and outer approximations of a target near-optimal space `Z`,
coordinatewise $\ell_\infty$ error guarantees, the furthest-missed-design optimization problem, and
concrete two-dimensional benchmark witnesses.

## Main declarations

- **Max-min metric properties and attainment**:
  `Papers.«arxiv-2509.26452».bddAbove_image_infDist`,
  `Papers.«arxiv-2509.26452».maxMinDist_nonneg`,
  `Papers.«arxiv-2509.26452».infDist_le_maxMinDist_of_mem`,
  `Papers.«arxiv-2509.26452».maxMinDist_le_iff`,
  `Papers.«arxiv-2509.26452».maxMinDist_le_iff_of_nonempty`,
  `Papers.«arxiv-2509.26452».maxMinDist_mono_outer`,
  `Papers.«arxiv-2509.26452».maxMinDist_anti_inner`,
  `Papers.«arxiv-2509.26452».exists_mem_infDist_eq_maxMinDist`,
  `Papers.«arxiv-2509.26452».exists_mem_pair_dist_eq_maxMinDist`.
- **Sandwich Hausdorff and approximation error guarantees**:
  `Papers.«arxiv-2509.26452».hausdorffDist_eq_maxMinDist_of_subset`,
  `Papers.«arxiv-2509.26452».hausdorffDist_inner_target_le_maxMinDist`,
  `Papers.«arxiv-2509.26452».hausdorffDist_target_outer_le_maxMinDist`,
  `Papers.«arxiv-2509.26452».infDist_target_le_maxMinDist_of_mem_outer`,
  `Papers.«arxiv-2509.26452».exists_mem_target_dist_le_maxMinDist`,
  `Papers.«arxiv-2509.26452».infDist_inner_le_maxMinDist_of_mem_target`,
  `Papers.«arxiv-2509.26452».exists_mem_inner_dist_le_maxMinDist`,
  `Papers.«arxiv-2509.26452».eq_of_subset_of_maxMinDist_eq_zero`,
  `Papers.«arxiv-2509.26452».exists_abs_sub_le_maxMinDist_pi`.
- **Furthest missed design optimization and certification**:
  `Papers.«arxiv-2509.26452».mostDistantFeasible_iff_le_mostDistantValue`,
  `Papers.«arxiv-2509.26452».continuous_mostDistantValue`,
  `Papers.«arxiv-2509.26452».exists_max_mostDistantFeasible`,
  `Papers.«arxiv-2509.26452».mostDistantValue_manhattan_eq_infDist`,
  `Papers.«arxiv-2509.26452».maxMinDist_piLp_one_eq_sSup_mostDistantValue`,
  `Papers.«arxiv-2509.26452».exists_max_mostDistantFeasible_manhattan_eq_maxMinDist`,
  `Papers.«arxiv-2509.26452».exists_mem_target_missed_design_bound`.
- **Concrete two-dimensional benchmark witnesses**:
  `Papers.«arxiv-2509.26452».benchmark_maxMinDist_box_pi`,
  `Papers.«arxiv-2509.26452».benchmark_maxMinDist_box_piLp_one`,
  `Papers.«arxiv-2509.26452».benchmark_maxMinDist_sandwich_box`,
  `Papers.«arxiv-2509.26452».benchmark_manhattan_vs_linfty_unit_box`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.26452`, 2025-11-19):
- Section 3.1 & Section 3.2.2 Step 2 (`\label{eq: maxmin_dist_prob}`): max-min distance bounds,
  monotonicity, attainment of the trial point $z_{\mathcal{O}}^*$, sandwich Hausdorff identity and
  true-region bounds, exact zero-gap collapse, and coordinatewise $\ell_\infty$ error bound.
- Section 3.2.5 Step 5: pointwise sampling error and coverage guarantees for $\mathcal{O}$ and
  $\mathcal{I}$ once $d_{\mathcal{I}\mathcal{O}} \le \mathrm{tol}$.
- Section 4.3 (`\label{eq: most-distant-design}`): furthest missed design feasibility equivalence,
  attainment for continuous distances, equivalence with `maxMinDist` in `PiLp 1` under the
  Manhattan norm, and rigorous target-region certification of missed designs.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2509_26452

/-! ### 1. Basic Properties and Attainment of `maxMinDist` -/

section MaxMinDistProperties

/-- If `I` is nonempty and `O` is bounded in a pseudometric space, then the image of `O` under
`Metric.infDist · I` is bounded above. -/
theorem bddAbove_image_infDist {E : Type*} [PseudoMetricSpace E] {I O : Set E}
    (hI : I.Nonempty) (hO : Bornology.IsBounded O) :
    BddAbove ((fun zO ↦ Metric.infDist zO I) '' O) := by
  obtain ⟨zI, hzI⟩ := hI
  obtain ⟨r, hr⟩ := hO.subset_closedBall zI
  refine ⟨r, ?_⟩
  rintro _ ⟨zO, hzO, rfl⟩
  exact (Metric.infDist_le_dist_of_mem hzI).trans (hr hzO)

/-- The max-min convergence metric `maxMinDist I O` is always nonnegative, including when `O` is
empty or unbounded. -/
theorem maxMinDist_nonneg {E : Type*} [PseudoMetricSpace E] (I O : Set E) :
    0 ≤ maxMinDist I O := by
  rw [maxMinDist_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ Metric.infDist_nonneg

/-- Pointwise bound: when `I` is nonempty and `O` is bounded, every point `zO ∈ O` satisfies
`Metric.infDist zO I ≤ maxMinDist I O`. -/
theorem infDist_le_maxMinDist_of_mem {E : Type*} [PseudoMetricSpace E] {I O : Set E}
    (hI : I.Nonempty) (hO : Bornology.IsBounded O) {zO : E} (hzO : zO ∈ O) :
    Metric.infDist zO I ≤ maxMinDist I O := by
  rw [maxMinDist_def]
  exact le_csSup (bddAbove_image_infDist hI hO) ⟨zO, hzO, rfl⟩

/-- Upper-bound characterization of `maxMinDist`: for nonempty `I`, bounded `O`, and `0 ≤ r`,
`maxMinDist I O ≤ r` holds if and only if every `zO ∈ O` lies within `infDist` at most `r` of
`I`. -/
theorem maxMinDist_le_iff {E : Type*} [PseudoMetricSpace E] {I O : Set E} {r : ℝ}
    (hI : I.Nonempty) (hO : Bornology.IsBounded O) (hr : 0 ≤ r) :
    maxMinDist I O ≤ r ↔ ∀ zO ∈ O, Metric.infDist zO I ≤ r := by
  constructor
  · intro h zO hzO
    exact (infDist_le_maxMinDist_of_mem hI hO hzO).trans h
  · intro h
    rw [maxMinDist_def]
    refine Real.sSup_le ?_ hr
    rintro _ ⟨zO, hzO, rfl⟩
    exact h zO hzO

/-- Upper-bound characterization of `maxMinDist` for nonempty bounded `O` and nonempty `I`,
without requiring `0 ≤ r` separately. -/
theorem maxMinDist_le_iff_of_nonempty {E : Type*} [PseudoMetricSpace E] {I O : Set E} {r : ℝ}
    (hI : I.Nonempty) (hOne : O.Nonempty) (hO : Bornology.IsBounded O) :
    maxMinDist I O ≤ r ↔ ∀ zO ∈ O, Metric.infDist zO I ≤ r := by
  rw [maxMinDist_def, csSup_le_iff (bddAbove_image_infDist hI hO) (hOne.image _)]
  simp

/-- Shrinking the outer approximation decreases `maxMinDist`: if `O₁ ⊆ O₂` with `O₁` and `I`
nonempty and `O₂` bounded, then `maxMinDist I O₁ ≤ maxMinDist I O₂`. -/
theorem maxMinDist_mono_outer {E : Type*} [PseudoMetricSpace E] {I O₁ O₂ : Set E}
    (hsub : O₁ ⊆ O₂) (hO₁ : O₁.Nonempty) (hI : I.Nonempty) (hO₂ : Bornology.IsBounded O₂) :
    maxMinDist I O₁ ≤ maxMinDist I O₂ := by
  rw [maxMinDist_def, maxMinDist_def]
  exact csSup_le_csSup (bddAbove_image_infDist hI hO₂) (hO₁.image _) (Set.image_mono hsub)

/-- Expanding the inner approximation decreases `maxMinDist`: if `I₁ ⊆ I₂` with `I₁` and `O`
nonempty and `O` bounded, then `maxMinDist I₂ O ≤ maxMinDist I₁ O`. -/
theorem maxMinDist_anti_inner {E : Type*} [PseudoMetricSpace E] {I₁ I₂ O : Set E}
    (hsub : I₁ ⊆ I₂) (hI₁ : I₁.Nonempty) (hOne : O.Nonempty) (hO : Bornology.IsBounded O) :
    maxMinDist I₂ O ≤ maxMinDist I₁ O := by
  refine (maxMinDist_le_iff_of_nonempty (hI₁.mono hsub) hOne hO).mpr fun zO hzO ↦ ?_
  exact (Metric.infDist_le_infDist_of_subset hsub hI₁).trans
    (infDist_le_maxMinDist_of_mem hI₁ hO hzO)

/-- Exact attainment of the trial point: if `O` is compact and nonempty and `I` is nonempty, there
exists `zO_star ∈ O` such that `Metric.infDist zO_star I = maxMinDist I O`. -/
theorem exists_mem_infDist_eq_maxMinDist {E : Type*} [PseudoMetricSpace E] {I O : Set E}
    (hOc : IsCompact O) (hOne : O.Nonempty) (hI : I.Nonempty) :
    ∃ zO_star ∈ O, Metric.infDist zO_star I = maxMinDist I O := by
  obtain ⟨zO_star, hzO_star, hmax⟩ :=
    hOc.exists_isMaxOn hOne (Metric.continuous_infDist_pt I).continuousOn
  refine ⟨zO_star, hzO_star,
    le_antisymm (infDist_le_maxMinDist_of_mem hI hOc.isBounded hzO_star) ?_⟩
  exact (maxMinDist_le_iff_of_nonempty hI hOne hOc.isBounded).mpr fun zO hzO ↦ hmax hzO

/-- Joint attainment of an optimal outer-inner pair: when both `I` and `O` are nonempty and
compact, there exist `zO_star ∈ O` and `zI_star ∈ I` achieving
`dist zO_star zI_star = Metric.infDist zO_star I` and
`Metric.infDist zO_star I = maxMinDist I O`. -/
theorem exists_mem_pair_dist_eq_maxMinDist {E : Type*} [PseudoMetricSpace E] {I O : Set E}
    (hIc : IsCompact I) (hIne : I.Nonempty) (hOc : IsCompact O) (hOne : O.Nonempty) :
    ∃ zO_star ∈ O, ∃ zI_star ∈ I,
      dist zO_star zI_star = Metric.infDist zO_star I ∧
        Metric.infDist zO_star I = maxMinDist I O := by
  obtain ⟨zO_star, hzO_star, hmax⟩ := exists_mem_infDist_eq_maxMinDist hOc hOne hIne
  obtain ⟨zI_star, hzI_star, hdist⟩ := hIc.exists_infDist_eq_dist hIne zO_star
  exact ⟨zO_star, hzO_star, zI_star, hzI_star, hdist.symm, hmax⟩

end MaxMinDistProperties

/-! ### 2. Sandwich Hausdorff and Approximation Error Guarantees -/

section SandwichBounds

/-- Sandwich Hausdorff identity: whenever `I ⊆ O`, `I` is nonempty, and `O` is bounded, the
symmetric Hausdorff distance `Metric.hausdorffDist I O` coincides with `maxMinDist I O`. -/
theorem hausdorffDist_eq_maxMinDist_of_subset {E : Type*} [PseudoMetricSpace E] {I O : Set E}
    (hIO : I ⊆ O) (hI : I.Nonempty) (hO : Bornology.IsBounded O) :
    Metric.hausdorffDist I O = maxMinDist I O := by
  have hOne : O.Nonempty := hI.mono hIO
  have hIbd : Bornology.IsBounded I := hO.subset hIO
  have hfin : Metric.hausdorffEDist O I ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hOne hI hO hIbd
  apply le_antisymm
  · refine Metric.hausdorffDist_le_of_infDist (maxMinDist_nonneg I O) ?_ ?_
    · intro zI hzI
      rw [Metric.infDist_zero_of_mem (hIO hzI)]
      exact maxMinDist_nonneg I O
    · intro zO hzO
      exact infDist_le_maxMinDist_of_mem hI hO hzO
  · refine (maxMinDist_le_iff hI hO Metric.hausdorffDist_nonneg).mpr fun zO hzO ↦ ?_
    rw [Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hzO hfin

/-- Inner approximation error bound: if `I ⊆ Z ⊆ O` with `I` nonempty and `O` bounded, then the
Hausdorff distance between `I` and the true target set `Z` is at most `maxMinDist I O`. -/
theorem hausdorffDist_inner_target_le_maxMinDist {E : Type*} [PseudoMetricSpace E]
    {I Z O : Set E} (hIZ : I ⊆ Z) (hZO : Z ⊆ O) (hI : I.Nonempty)
    (hO : Bornology.IsBounded O) :
    Metric.hausdorffDist I Z ≤ maxMinDist I O := by
  refine Metric.hausdorffDist_le_of_infDist (maxMinDist_nonneg I O) ?_ ?_
  · intro zI hzI
    rw [Metric.infDist_zero_of_mem (hIZ hzI)]
    exact maxMinDist_nonneg I O
  · intro z hz
    exact infDist_le_maxMinDist_of_mem hI hO (hZO hz)

/-- Outer approximation error bound: if `I ⊆ Z ⊆ O` with `I` nonempty and `O` bounded, then the
Hausdorff distance between the true target set `Z` and `O` is at most `maxMinDist I O`. -/
theorem hausdorffDist_target_outer_le_maxMinDist {E : Type*} [PseudoMetricSpace E]
    {I Z O : Set E} (hIZ : I ⊆ Z) (hZO : Z ⊆ O) (hI : I.Nonempty)
    (hO : Bornology.IsBounded O) :
    Metric.hausdorffDist Z O ≤ maxMinDist I O := by
  refine Metric.hausdorffDist_le_of_infDist (maxMinDist_nonneg I O) ?_ ?_
  · intro z hz
    rw [Metric.infDist_zero_of_mem (hZO hz)]
    exact maxMinDist_nonneg I O
  · intro zO hzO
    exact (Metric.infDist_le_infDist_of_subset hIZ hI).trans
      (infDist_le_maxMinDist_of_mem hI hO hzO)

/-- Pointwise near-optimality error bound for sampling from the outer approximation: under
`I ⊆ Z ⊆ O` with `I` nonempty and `O` bounded, every `zO ∈ O` satisfies
`Metric.infDist zO Z ≤ maxMinDist I O`. -/
theorem infDist_target_le_maxMinDist_of_mem_outer {E : Type*} [PseudoMetricSpace E]
    {I Z O : Set E} (hIZ : I ⊆ Z) (hZO : Z ⊆ O) (hI : I.Nonempty)
    (hO : Bornology.IsBounded O) {zO : E} (hzO : zO ∈ O) :
    Metric.infDist zO Z ≤ maxMinDist I O := by
  have hZne : Z.Nonempty := hI.mono hIZ
  have hZbd : Bornology.IsBounded Z := hO.subset hZO
  have hfin : Metric.hausdorffEDist O Z ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hZne.mono hZO) hZne hO hZbd
  have hle := Metric.infDist_le_hausdorffDist_of_mem hzO hfin
  rw [Metric.hausdorffDist_comm] at hle
  exact hle.trans (hausdorffDist_target_outer_le_maxMinDist hIZ hZO hI hO)

/-- Witness version of the outer sampling error bound: if additionally `Z` is compact, then every
`zO ∈ O` admits a true point `z ∈ Z` within distance `maxMinDist I O`. -/
theorem exists_mem_target_dist_le_maxMinDist {E : Type*} [PseudoMetricSpace E]
    {I Z O : Set E} (hIZ : I ⊆ Z) (hZO : Z ⊆ O) (hZc : IsCompact Z) (hI : I.Nonempty)
    (hO : Bornology.IsBounded O) {zO : E} (hzO : zO ∈ O) :
    ∃ z ∈ Z, dist zO z ≤ maxMinDist I O := by
  obtain ⟨z, hz, hdist⟩ := hZc.exists_infDist_eq_dist (hI.mono hIZ) zO
  exact ⟨z, hz, hdist ▸ infDist_target_le_maxMinDist_of_mem_outer hIZ hZO hI hO hzO⟩

/-- Pointwise coverage bound for sampling from the inner approximation: under `I ⊆ Z ⊆ O` with `I`
nonempty and `O` bounded, every target point `z ∈ Z` satisfies
`Metric.infDist z I ≤ maxMinDist I O`. -/
theorem infDist_inner_le_maxMinDist_of_mem_target {E : Type*} [PseudoMetricSpace E]
    {I Z O : Set E} (hIZ : I ⊆ Z) (hZO : Z ⊆ O) (hI : I.Nonempty)
    (hO : Bornology.IsBounded O) {z : E} (hz : z ∈ Z) :
    Metric.infDist z I ≤ maxMinDist I O := by
  have hZne : Z.Nonempty := hI.mono hIZ
  have hZbd : Bornology.IsBounded Z := hO.subset hZO
  have hIbd : Bornology.IsBounded I := hZbd.subset hIZ
  have hfin : Metric.hausdorffEDist Z I ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hZne hI hZbd hIbd
  have hle := Metric.infDist_le_hausdorffDist_of_mem hz hfin
  rw [Metric.hausdorffDist_comm] at hle
  exact hle.trans (hausdorffDist_inner_target_le_maxMinDist hIZ hZO hI hO)

/-- Witness version of the inner coverage bound: if additionally `I` is compact, then every target
point `z ∈ Z` admits an inner point `zI ∈ I` within distance `maxMinDist I O`. -/
theorem exists_mem_inner_dist_le_maxMinDist {E : Type*} [PseudoMetricSpace E]
    {I Z O : Set E} (hIZ : I ⊆ Z) (hZO : Z ⊆ O) (hIc : IsCompact I) (hI : I.Nonempty)
    (hO : Bornology.IsBounded O) {z : E} (hz : z ∈ Z) :
    ∃ zI ∈ I, dist z zI ≤ maxMinDist I O := by
  obtain ⟨zI, hzI, hdist⟩ := hIc.exists_infDist_eq_dist hI z
  exact ⟨zI, hzI, hdist ▸ infDist_inner_le_maxMinDist_of_mem_target hIZ hZO hI hO hz⟩

/-- Exact zero-gap sandwich collapse: if `I` and `O` are closed, `I` is nonempty, `O` is bounded,
`I ⊆ Z ⊆ O`, and `maxMinDist I O = 0`, then `I = Z` and `Z = O`. -/
theorem eq_of_subset_of_maxMinDist_eq_zero {E : Type*} [PseudoMetricSpace E]
    {I Z O : Set E} (hIc : IsClosed I) (hOc : IsClosed O) (hI : I.Nonempty)
    (hO : Bornology.IsBounded O) (hIZ : I ⊆ Z) (hZO : Z ⊆ O) (hgap : maxMinDist I O = 0) :
    I = Z ∧ Z = O := by
  have hIO : I ⊆ O := hIZ.trans hZO
  have hfin : Metric.hausdorffEDist I O ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hI (hI.mono hIO) (hO.subset hIO) hO
  have hH0 : Metric.hausdorffDist I O = 0 := by
    rw [hausdorffDist_eq_maxMinDist_of_subset hIO hI hO, hgap]
  have hEqIO : I = O := (hIc.hausdorffDist_zero_iff_eq hOc hfin).mp hH0
  refine ⟨Set.Subset.antisymm hIZ ?_, Set.Subset.antisymm hZO ?_⟩
  · exact hZO.trans hEqIO.symm.subset
  · exact hEqIO.symm.subset.trans hIZ

/-- Coordinatewise $\ell_\infty$ error interpretation: in `Fin n_z → ℝ` (endowed with the
supremum metric), if `I ⊆ Z ⊆ O` with `Z` compact, `I` nonempty, and `O` bounded, then every
`zO ∈ O` admits `z ∈ Z` satisfying `|zO j - z j| ≤ maxMinDist I O` for every coordinate `j`. -/
theorem exists_abs_sub_le_maxMinDist_pi {n_z : ℕ} {I Z O : Set (Fin n_z → ℝ)}
    (hZc : IsCompact Z) (hI : I.Nonempty) (hO : Bornology.IsBounded O)
    (hIZ : I ⊆ Z) (hZO : Z ⊆ O) {zO : Fin n_z → ℝ} (hzO : zO ∈ O) :
    ∃ z ∈ Z, ∀ j : Fin n_z, |zO j - z j| ≤ maxMinDist I O := by
  obtain ⟨z, hz, hdist⟩ := exists_mem_target_dist_le_maxMinDist hIZ hZO hZc hI hO hzO
  refine ⟨z, hz, fun j ↦ ?_⟩
  calc
    |zO j - z j| = dist (zO j) (z j) := (Real.dist_eq (zO j) (z j)).symm
    _ ≤ dist zO z := dist_le_pi_dist zO z j
    _ ≤ maxMinDist I O := hdist

end SandwichBounds

/-! ### 3. Furthest Missed Design Problem and Certification -/

section FurthestMissedDesign

/-- Equivalence characterizing `MostDistantFeasible d zMGA O zO δ` in terms of `zO ∈ O` and
`δ ≤ mostDistantValue d zMGA zO` whenever the point cloud index `Fin m` is nonempty. -/
theorem mostDistantFeasible_iff_le_mostDistantValue {n_z m : ℕ} [NeZero m]
    {d : (Fin n_z → ℝ) → ℝ} {zMGA : Fin m → (Fin n_z → ℝ)}
    {O : Set (Fin n_z → ℝ)} {zO : Fin n_z → ℝ} {δ : ℝ} :
    MostDistantFeasible d zMGA O zO δ ↔ zO ∈ O ∧ δ ≤ mostDistantValue d zMGA zO := by
  rw [mostDistantFeasible_iff, mostDistantValue_def,
    le_csInf_iff (Set.finite_range _).bddBelow (Set.range_nonempty _)]
  simp

/-- For any continuous discrepancy function `d` and nonempty index size `m`,
`mostDistantValue d zMGA` is continuous in `zO`. -/
theorem continuous_mostDistantValue {n_z m : ℕ} [NeZero m]
    (d : (Fin n_z → ℝ) → ℝ) (zMGA : Fin m → (Fin n_z → ℝ)) (hd : Continuous d) :
    Continuous (mostDistantValue d zMGA) := by
  have heq : mostDistantValue d zMGA =
      fun zO ↦ (Finset.univ : Finset (Fin m)).inf' Finset.univ_nonempty
        (fun i ↦ d (zO - zMGA i)) := by
    ext zO
    rw [mostDistantValue_def, Finset.inf'_eq_csInf_image]
    simp
  rw [heq]
  refine Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦ ?_
  exact hd.comp (continuous_id.sub continuous_const)

/-- Attainment of a furthest missed design: for any continuous `d`, nonempty point cloud `zMGA`,
and nonempty compact `O`, there exists `zO_star ∈ O` realizing the maximum `mostDistantValue`
over all feasible `(zO, δ)`. -/
theorem exists_max_mostDistantFeasible {n_z m : ℕ} [NeZero m]
    {d : (Fin n_z → ℝ) → ℝ} (hd : Continuous d) (zMGA : Fin m → (Fin n_z → ℝ))
    {O : Set (Fin n_z → ℝ)} (hOne : O.Nonempty) (hOc : IsCompact O) :
    ∃ zO_star ∈ O,
      MostDistantFeasible d zMGA O zO_star (mostDistantValue d zMGA zO_star) ∧
        ∀ zO δ, MostDistantFeasible d zMGA O zO δ → δ ≤ mostDistantValue d zMGA zO_star := by
  obtain ⟨zO_star, hzO_star, hmax⟩ :=
    hOc.exists_isMaxOn hOne (continuous_mostDistantValue d zMGA hd).continuousOn
  refine ⟨zO_star, hzO_star,
    mostDistantFeasible_iff_le_mostDistantValue.mpr ⟨hzO_star, le_rfl⟩, ?_⟩
  intro zO δ hfeas
  obtain ⟨hzO, hδ⟩ := mostDistantFeasible_iff_le_mostDistantValue.mp hfeas
  exact hδ.trans (hmax hzO)

private lemma continuous_manhattanNorm (n_z : ℕ) :
    Continuous (fun v : Fin n_z → ℝ ↦ ∑ j, |v j|) := by
  fun_prop

/-- Under the Manhattan $\ell_1$ distance, `mostDistantValue` at `zO` equals `Metric.infDist` from
`WithLp.toLp 1 zO` to the embedded point cloud in `PiLp 1`. -/
theorem mostDistantValue_manhattan_eq_infDist {n_z m : ℕ}
    (zMGA : Fin m → (Fin n_z → ℝ)) (zO : Fin n_z → ℝ) :
    mostDistantValue (fun v ↦ ∑ j, |v j|) zMGA zO =
      Metric.infDist (WithLp.toLp 1 zO) (Set.range fun i ↦ WithLp.toLp 1 (zMGA i)) := by
  rw [mostDistantValue_def]
  cases m with
  | zero =>
    have hrange : (Set.range fun i : Fin 0 ↦ ∑ j, |(zO - zMGA i) j|) = ∅ := by
      ext x
      simp
    have hrangeLp : (Set.range fun i : Fin 0 ↦ WithLp.toLp 1 (zMGA i)) = ∅ := by
      ext x
      simp
    rw [hrange, hrangeLp, Real.sInf_empty, Metric.infDist_empty]
  | succ k =>
    have hglb := Metric.isGLB_infDist (x := WithLp.toLp 1 zO)
      (Set.range_nonempty fun i : Fin (k + 1) ↦ WithLp.toLp 1 (zMGA i))
    have himg : (dist (WithLp.toLp 1 zO) ·) '' (Set.range fun i ↦ WithLp.toLp 1 (zMGA i)) =
        Set.range fun i ↦ ∑ j, |(zO - zMGA i) j| := by
      ext r
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        rw [PiLp.dist_eq_of_L1]
        simp [Real.dist_eq]
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        rw [PiLp.dist_eq_of_L1]
        simp [Real.dist_eq]
    rw [himg] at hglb
    exact hglb.csInf_eq (Set.range_nonempty _)

/-- Bridge between the Manhattan furthest-missed-design objective and `maxMinDist` in `PiLp 1`:
`maxMinDist` from the embedded MGA point cloud to the embedded outer set equals the supremum of
`mostDistantValue` with the Manhattan $\ell_1$ norm over `O`. -/
theorem maxMinDist_piLp_one_eq_sSup_mostDistantValue {n_z m : ℕ}
    (zMGA : Fin m → (Fin n_z → ℝ)) (O : Set (Fin n_z → ℝ)) :
    maxMinDist (Set.range fun i ↦ WithLp.toLp 1 (zMGA i)) (WithLp.toLp 1 '' O) =
      sSup (mostDistantValue (fun v ↦ ∑ j, |v j|) zMGA '' O) := by
  rw [maxMinDist_def, Set.image_image]
  congr 1
  ext r
  simp [mostDistantValue_manhattan_eq_infDist]

/-- Optimal missed-design attainment under the Manhattan $\ell_1$ distance and exact identity with
`maxMinDist` in `PiLp 1` from the MGA point cloud to the outer approximation. -/
theorem exists_max_mostDistantFeasible_manhattan_eq_maxMinDist {n_z m : ℕ} [NeZero m]
    (zMGA : Fin m → (Fin n_z → ℝ)) {O : Set (Fin n_z → ℝ)} (hOne : O.Nonempty)
    (hOc : IsCompact O) :
    ∃ zO_star ∈ O,
      MostDistantFeasible (fun v ↦ ∑ j, |v j|) zMGA O zO_star
          (mostDistantValue (fun v ↦ ∑ j, |v j|) zMGA zO_star) ∧
        (∀ zO δ, MostDistantFeasible (fun v ↦ ∑ j, |v j|) zMGA O zO δ →
          δ ≤ mostDistantValue (fun v ↦ ∑ j, |v j|) zMGA zO_star) ∧
        mostDistantValue (fun v ↦ ∑ j, |v j|) zMGA zO_star =
          maxMinDist (Set.range fun i ↦ WithLp.toLp 1 (zMGA i)) (WithLp.toLp 1 '' O) := by
  obtain ⟨zO_star, hzO_star, hfeas, hmax⟩ :=
    exists_max_mostDistantFeasible (continuous_manhattanNorm n_z) zMGA hOne hOc
  have hOcLp : IsCompact (WithLp.toLp 1 '' O) := hOc.image (PiLp.continuous_toLp 1 _)
  have hI_ne : (Set.range fun i ↦ WithLp.toLp 1 (zMGA i)).Nonempty := Set.range_nonempty _
  refine ⟨zO_star, hzO_star, hfeas, hmax, le_antisymm ?_ ?_⟩
  · rw [mostDistantValue_manhattan_eq_infDist]
    exact infDist_le_maxMinDist_of_mem hI_ne hOcLp.isBounded (Set.mem_image_of_mem _ hzO_star)
  · refine (maxMinDist_le_iff_of_nonempty hI_ne (hOne.image _) hOcLp.isBounded).mpr ?_
    rintro _ ⟨zO, hzO, rfl⟩
    rw [← mostDistantValue_manhattan_eq_infDist]
    exact hmax zO (mostDistantValue (fun v ↦ ∑ j, |v j|) zMGA zO)
      (mostDistantFeasible_iff_le_mostDistantValue.mpr ⟨hzO, le_rfl⟩)

/-- Missed-design certification bound: in `PiLp p`, if `I ⊆ Z ⊆ O` with `Z` compact, `I` nonempty,
`O` bounded, and `maxMinDist I O ≤ tol`, then any outer point `zO_star ∈ O` at distance at least
`δ_star` from every MGA sample `zMGA i` certifies a true near-optimal design `z_true ∈ Z` at
distance at least `δ_star - tol` from every `zMGA i`. -/
theorem exists_mem_target_missed_design_bound {n_z m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {I Z O : Set (PiLp p (fun _ : Fin n_z ↦ ℝ))}
    (hIZ : I ⊆ Z) (hZO : Z ⊆ O) (hZc : IsCompact Z) (hI : I.Nonempty)
    (hO : Bornology.IsBounded O) {tol δ_star : ℝ} (htol : maxMinDist I O ≤ tol)
    {zO_star : PiLp p (fun _ : Fin n_z ↦ ℝ)} (hzO_star : zO_star ∈ O)
    (zMGA : Fin m → PiLp p (fun _ : Fin n_z ↦ ℝ))
    (hδ : ∀ i : Fin m, δ_star ≤ dist zO_star (zMGA i)) :
    ∃ z_true ∈ Z, ∀ i : Fin m, δ_star - tol ≤ dist z_true (zMGA i) := by
  obtain ⟨z_true, hz_true, hdist⟩ :=
    exists_mem_target_dist_le_maxMinDist hIZ hZO hZc hI hO hzO_star
  refine ⟨z_true, hz_true, fun i ↦ ?_⟩
  have htri : dist zO_star (zMGA i) ≤ dist zO_star z_true + dist z_true (zMGA i) :=
    dist_triangle zO_star z_true (zMGA i)
  have hi : δ_star ≤ dist zO_star (zMGA i) := hδ i
  linarith

end FurthestMissedDesign

/-! ### 4. Concrete Two-Dimensional Benchmark Witnesses -/

section BenchmarkWitness

private lemma vec2_zero (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 0 = a := rfl

private lemma vec2_one (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 1 = b := rfl

private lemma isCompact_Icc_pi2 (a b : Fin 2 → ℝ) : IsCompact (Set.Icc a b) := by
  rw [← Set.pi_univ_Icc]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Explicit computation of `maxMinDist` in `Fin 2 → ℝ` ($\ell_\infty$ metric) for `I = {0}` and
the non-symmetric box `O = Set.Icc 0 ![2, 1]`. -/
theorem benchmark_maxMinDist_box_pi :
    maxMinDist ({0} : Set (Fin 2 → ℝ)) (Set.Icc 0 ![2, 1]) = 2 := by
  have hI : ({0} : Set (Fin 2 → ℝ)).Nonempty := Set.singleton_nonempty 0
  have hObox : IsCompact (Set.Icc (0 : Fin 2 → ℝ) ![2, 1]) := isCompact_Icc_pi2 _ _
  have hOmem : (![2, 1] : Fin 2 → ℝ) ∈ Set.Icc (0 : Fin 2 → ℝ) ![2, 1] := by
    constructor <;> intro j <;> fin_cases j <;> norm_num
  apply le_antisymm
  · refine (maxMinDist_le_iff hI hObox.isBounded (by norm_num)).mpr fun zO hzO ↦ ?_
    rw [Metric.infDist_singleton]
    refine (dist_pi_le_iff (by norm_num)).mpr fun j ↦ ?_
    rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_of_nonneg (hzO.1 j)]
    fin_cases j
    · exact hzO.2 0
    · exact (hzO.2 1).trans (by norm_num)
  · have hle : (2 : ℝ) ≤ Metric.infDist (![2, 1] : Fin 2 → ℝ) {0} := by
      rw [Metric.infDist_singleton]
      calc
        (2 : ℝ) = dist ((![2, 1] : Fin 2 → ℝ) 0) ((0 : Fin 2 → ℝ) 0) := by
          rw [Real.dist_eq, vec2_zero, Pi.zero_apply, sub_zero, abs_of_nonneg (by norm_num)]
        _ ≤ dist (![2, 1] : Fin 2 → ℝ) 0 := dist_le_pi_dist _ _ 0
    exact hle.trans (infDist_le_maxMinDist_of_mem hI hObox.isBounded hOmem)

/-- Explicit computation of `maxMinDist` in `PiLp 1` (Manhattan $\ell_1$ metric) for `I = {0}` and
`O = WithLp.toLp 1 '' Set.Icc 0 ![2, 1]`, matching `mostDistantValue` at `![2, 1]`. -/
theorem benchmark_maxMinDist_box_piLp_one :
    maxMinDist ({0} : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)))
        (WithLp.toLp 1 '' Set.Icc (0 : Fin 2 → ℝ) ![2, 1]) = 3 ∧
      mostDistantValue (fun v : Fin 2 → ℝ ↦ ∑ j, |v j|) ![0] ![2, 1] = 3 := by
  have hI : ({0} : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ))).Nonempty := Set.singleton_nonempty 0
  have hObox : IsCompact (Set.Icc (0 : Fin 2 → ℝ) ![2, 1]) := isCompact_Icc_pi2 _ _
  have hOLp : IsCompact (WithLp.toLp 1 '' Set.Icc (0 : Fin 2 → ℝ) ![2, 1]) :=
    hObox.image (PiLp.continuous_toLp 1 _)
  have hOmem : (![2, 1] : Fin 2 → ℝ) ∈ Set.Icc (0 : Fin 2 → ℝ) ![2, 1] := by
    constructor <;> intro j <;> fin_cases j <;> norm_num
  have hval : mostDistantValue (fun v : Fin 2 → ℝ ↦ ∑ j, |v j|) ![0] ![2, 1] = 3 := by
    rw [mostDistantValue_def]
    have hconst :
        (fun i : Fin 1 ↦ ∑ j : Fin 2, |((![2, 1] : Fin 2 → ℝ) - ![0] i) j|) = fun _ ↦ 3 := by
      ext i
      simp only [Fin.isValue, Matrix.cons_val_fin_one, Pi.sub_apply, Pi.zero_apply, sub_zero,
        Fin.sum_univ_two, vec2_zero, vec2_one]
      norm_num
    rw [hconst, Set.range_const, csInf_singleton]
  refine ⟨le_antisymm ?_ ?_, hval⟩
  · refine (maxMinDist_le_iff hI hOLp.isBounded (by norm_num)).mpr ?_
    rintro _ ⟨zO, hzO, rfl⟩
    rw [Metric.infDist_singleton, PiLp.dist_eq_of_L1]
    simp only [Fin.sum_univ_two, PiLp.zero_apply, Real.dist_eq, sub_zero]
    rw [abs_of_nonneg (hzO.1 0), abs_of_nonneg (hzO.1 1)]
    have h0 : zO 0 ≤ 2 := hzO.2 0
    have h1 : zO 1 ≤ 1 := hzO.2 1
    linarith
  · have h3 : (3 : ℝ) ≤ Metric.infDist (WithLp.toLp 1 (![2, 1] : Fin 2 → ℝ)) {0} := by
      rw [Metric.infDist_singleton, PiLp.dist_eq_of_L1]
      simp [Fin.sum_univ_two]
      norm_num
    exact h3.trans (infDist_le_maxMinDist_of_mem hI hOLp.isBounded (Set.mem_image_of_mem _ hOmem))

/-- Non-degenerate full-dimensional 2D sandwich computation: for `I = Set.Icc 0 ![1, 1]` and
`O = Set.Icc 0 ![2, 1]` in `Fin 2 → ℝ`, both `maxMinDist I O` and `Metric.hausdorffDist I O` equal
`1`. -/
theorem benchmark_maxMinDist_sandwich_box :
    let I : Set (Fin 2 → ℝ) := Set.Icc 0 ![1, 1]
    let O : Set (Fin 2 → ℝ) := Set.Icc 0 ![2, 1]
    I ⊆ O ∧ maxMinDist I O = 1 ∧ Metric.hausdorffDist I O = 1 := by
  intro I O
  have hIO : I ⊆ O := by
    intro z hz
    refine ⟨hz.1, fun j ↦ ?_⟩
    fin_cases j
    · exact (hz.2 0).trans (by norm_num)
    · exact hz.2 1
  have hI : I.Nonempty := ⟨0, ⟨le_rfl, fun j ↦ by fin_cases j <;> norm_num⟩⟩
  have hObox : IsCompact O := isCompact_Icc_pi2 _ _
  have hOmem : (![2, 1] : Fin 2 → ℝ) ∈ O := by
    constructor <;> intro j <;> fin_cases j <;> norm_num
  have hmax : maxMinDist I O = 1 := by
    apply le_antisymm
    · refine (maxMinDist_le_iff hI hObox.isBounded (by norm_num)).mpr fun zO hzO ↦ ?_
      let zI : Fin 2 → ℝ := ![min (zO 0) 1, zO 1]
      have hzI : zI ∈ I := by
        constructor <;> intro j <;> fin_cases j
        · exact le_min (hzO.1 0) (by norm_num)
        · exact hzO.1 1
        · exact min_le_right _ _
        · exact hzO.2 1
      refine (Metric.infDist_le_dist_of_mem hzI).trans ?_
      refine (dist_pi_le_iff (by norm_num)).mpr fun j ↦ ?_
      fin_cases j
      · rw [Real.dist_eq]
        change |zO 0 - min (zO 0) 1| ≤ 1
        have hz0 : zO 0 ≤ 2 := hzO.2 0
        rcases le_total (zO 0) 1 with hle | hge
        · rw [min_eq_left hle, sub_self, abs_zero]
          norm_num
        · rw [min_eq_right hge, abs_of_nonneg (by linarith)]
          linarith
      · rw [Real.dist_eq]
        change |zO 1 - zO 1| ≤ 1
        simp
    · have h1 : (1 : ℝ) ≤ Metric.infDist (![2, 1] : Fin 2 → ℝ) I := by
        rw [Metric.le_infDist hI]
        intro zI hzI
        have hz0 : zI 0 ≤ 1 := hzI.2 0
        calc
          (1 : ℝ) ≤ |2 - zI 0| := by
            rw [abs_of_nonneg (by linarith)]
            linarith
          _ = dist ((![2, 1] : Fin 2 → ℝ) 0) (zI 0) := (Real.dist_eq _ _).symm
          _ ≤ dist (![2, 1] : Fin 2 → ℝ) zI := dist_le_pi_dist _ _ 0
      exact h1.trans (infDist_le_maxMinDist_of_mem hI hObox.isBounded hOmem)
  exact ⟨hIO, hmax, (hausdorffDist_eq_maxMinDist_of_subset hIO hI hObox.isBounded).trans hmax⟩

/-- Comparison of Manhattan $\ell_1$ vs $\ell_\infty$ missed-design objectives on the unit square
`O = Set.Icc 0 ![1, 1]` relative to `{0}`: the Manhattan norm `fun v ↦ ∑ j, |v j|` attains a
strictly larger value at the multi-axis corner `![1, 1]` (`2`) than at the single-axis corners
`![1, 0]` and `![0, 1]` (`1`), making `![1, 1]` the unique maximizer, whereas the $\ell_\infty$
norm `fun v ↦ ‖v‖` ties all three corners at `1`. -/
theorem benchmark_manhattan_vs_linfty_unit_box :
    let d1 : (Fin 2 → ℝ) → ℝ := fun v ↦ ∑ j, |v j|
    let dInf : (Fin 2 → ℝ) → ℝ := fun v ↦ ‖v‖
    let zMGA : Fin 1 → (Fin 2 → ℝ) := ![0]
    let O : Set (Fin 2 → ℝ) := Set.Icc 0 ![1, 1]
    (![1, 1] ∈ O ∧ ![1, 0] ∈ O ∧ ![0, 1] ∈ O) ∧
      mostDistantValue d1 zMGA ![1, 1] = 2 ∧
      mostDistantValue d1 zMGA ![1, 0] = 1 ∧
      mostDistantValue d1 zMGA ![0, 1] = 1 ∧
      mostDistantValue d1 zMGA ![1, 0] < mostDistantValue d1 zMGA ![1, 1] ∧
      mostDistantValue d1 zMGA ![0, 1] < mostDistantValue d1 zMGA ![1, 1] ∧
      (∀ z ∈ O, mostDistantValue d1 zMGA z ≤ 2 ∧
        (z ≠ ![1, 1] → mostDistantValue d1 zMGA z < 2)) ∧
      (mostDistantValue dInf zMGA ![1, 1] = 1 ∧
        mostDistantValue dInf zMGA ![1, 0] = 1 ∧
        mostDistantValue dInf zMGA ![0, 1] = 1) ∧
      (∀ z ∈ O, mostDistantValue dInf zMGA z ≤ 1) := by
  intro d1 dInf zMGA O
  have hmem11 : (![1, 1] : Fin 2 → ℝ) ∈ O := by
    constructor <;> intro j <;> fin_cases j <;> norm_num
  have hmem10 : (![1, 0] : Fin 2 → ℝ) ∈ O := by
    constructor <;> intro j <;> fin_cases j <;> norm_num
  have hmem01 : (![0, 1] : Fin 2 → ℝ) ∈ O := by
    constructor <;> intro j <;> fin_cases j <;> norm_num
  have hd1_eval : ∀ z : Fin 2 → ℝ, mostDistantValue d1 zMGA z = |z 0| + |z 1| := by
    intro z
    rw [mostDistantValue_def]
    have hrange : (Set.range fun i : Fin 1 ↦ d1 (z - zMGA i)) = {|z 0| + |z 1|} := by
      ext r
      simp [d1, zMGA, Fin.sum_univ_two]
    rw [hrange, csInf_singleton]
  have hdInf_eval : ∀ z : Fin 2 → ℝ, mostDistantValue dInf zMGA z = ‖z‖ := by
    intro z
    rw [mostDistantValue_def]
    have hrange : (Set.range fun i : Fin 1 ↦ dInf (z - zMGA i)) = {‖z‖} := by
      ext r
      simp [dInf, zMGA]
    rw [hrange, csInf_singleton]
  have h11 : mostDistantValue d1 zMGA ![1, 1] = 2 := by
    rw [hd1_eval]
    norm_num
  have h10 : mostDistantValue d1 zMGA ![1, 0] = 1 := by
    rw [hd1_eval]
    norm_num
  have h01 : mostDistantValue d1 zMGA ![0, 1] = 1 := by
    rw [hd1_eval]
    norm_num
  have hd1_max : ∀ z ∈ O, mostDistantValue d1 zMGA z ≤ 2 ∧
      (z ≠ ![1, 1] → mostDistantValue d1 zMGA z < 2) := by
    intro z hz
    rw [hd1_eval, abs_of_nonneg (hz.1 0), abs_of_nonneg (hz.1 1)]
    have hz0 : z 0 ≤ 1 := hz.2 0
    have hz1 : z 1 ≤ 1 := hz.2 1
    refine ⟨by linarith, fun hne ↦ ?_⟩
    by_contra hnot
    have hz0_eq : z 0 = 1 := by linarith
    have hz1_eq : z 1 = 1 := by linarith
    apply hne
    ext j
    fin_cases j
    · exact hz0_eq
    · exact hz1_eq
  have hInf_le : ∀ z ∈ O, ‖z‖ ≤ 1 := by
    intro z hz
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hz.1 j)]
    fin_cases j
    · exact hz.2 0
    · exact hz.2 1
  have hInf11 : mostDistantValue dInf zMGA ![1, 1] = 1 := by
    rw [hdInf_eval]
    refine le_antisymm (hInf_le _ hmem11) ?_
    simpa [vec2_zero] using norm_le_pi_norm (![1, 1] : Fin 2 → ℝ) 0
  have hInf10 : mostDistantValue dInf zMGA ![1, 0] = 1 := by
    rw [hdInf_eval]
    refine le_antisymm (hInf_le _ hmem10) ?_
    simpa [vec2_zero] using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0
  have hInf01 : mostDistantValue dInf zMGA ![0, 1] = 1 := by
    rw [hdInf_eval]
    refine le_antisymm (hInf_le _ hmem01) ?_
    simpa [vec2_one] using norm_le_pi_norm (![0, 1] : Fin 2 → ℝ) 1
  have hdInf_max : ∀ z ∈ O, mostDistantValue dInf zMGA z ≤ 1 := by
    intro z hz
    rw [hdInf_eval]
    exact hInf_le z hz
  exact ⟨⟨hmem11, hmem10, hmem01⟩, h11, h10, h01, by linarith, by linarith,
    hd1_max, ⟨hInf11, hInf10, hInf01⟩, hdInf_max⟩

end BenchmarkWitness

end Papers.arxiv_2509_26452
