module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Katić, Darko Milinković,
   "Shadowing property on hyperspace of continua induced by Morse gradient system",
   arXiv:2503.09745v3, https://arxiv.org/abs/2503.09745v3, DOI:
   https://doi.org/10.1016/j.topol.2025.109693. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters
public import PaperLib.Topology.Connected.Suslinian
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Hyperspace of Subcontinua, Metric Thickenings, and Hausdorff Distance

This module formalizes Section 2.1–2.2 of Jelena Katić and Darko Milinković,
*"Shadowing property on hyperspace of continua induced by Morse gradient system"*
(`arXiv:2503.09745`, 2026):

- **Reversible shadowing & hyperspace induced map**: interfaces with
  `Dynamics.IsTwoSidedPseudoOrbit`, `Dynamics.TwoSidedShadows`, and
  `Dynamics.HasTwoSidedShadowing` on `TopologicalSpace.Subcontinuum X`, together with iterates of
  `TopologicalSpace.Subcontinuum.mapHomeomorph`.
- **Binary unions of intersecting subcontinua**: `subcontinuumUnion` and Hausdorff distance bounds.
- **Metric thickenings**: uses Mathlib's `Metric.thickening`
  ($U_\varepsilon(A) = \{x \mid d(x, A) < \varepsilon\}$, Eq. (2)) to characterize
  strict Hausdorff distance bounds for subcontinua (`dist_subcontinuum_lt_iff`).

## Main declarations

- `Papers.arxiv_2503_09745.coe_subcontinuum_mapHomeomorph_zpow`: `ℤ`-iterates of $C(f)$.
- `Papers.arxiv_2503_09745.subcontinuumUnion`: union of two intersecting subcontinua.
- `Papers.arxiv_2503_09745.hausdorffDist_lt_iff_subset_thickening`: Hausdorff distance
  characterization via `Metric.thickening`.
- `Papers.arxiv_2503_09745.dist_subcontinuum_lt_iff`: subcontinuum distance characterization.
- `Papers.arxiv_2503_09745.dist_subcontinuumUnion_le_max`: union Hausdorff distance bound.

## Source correspondence

Corresponds to `katic-milinkovic-2nd-revision.tex`:
- Section 2.1 (Definitions 2–4, Eq. (1)): `Dynamics.IsTwoSidedPseudoOrbit`,
  `Dynamics.TwoSidedShadows`, `Dynamics.HasTwoSidedShadowing`.
- Section 2.2 (Eq. (2)): `TopologicalSpace.Subcontinuum.mapHomeomorph`,
  `Metric.thickening`, `dist_subcontinuum_lt_iff`.
-/

public section

namespace Papers.arxiv_2503_09745

open Filter Metric Set Topology
open scoped Topology

section Hyperspace

variable {X : Type*} [TopologicalSpace X]

/-- Iterates of `TopologicalSpace.Subcontinuum.mapHomeomorph f` act by image under `f ^ n`. -/
@[scoped simp]
theorem coe_subcontinuum_mapHomeomorph_zpow (f : X ≃ₜ X) (n : ℤ)
    (A : TopologicalSpace.Subcontinuum X) :
    (((TopologicalSpace.Subcontinuum.mapHomeomorph f ^ n) A :
      TopologicalSpace.Subcontinuum X) : Set X) = (f ^ n) '' (A : Set X) := by
  induction n using Int.induction_on with
  | zero =>
    ext x
    simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply,
      TopologicalSpace.Subcontinuum.mapHomeomorph_apply,
      TopologicalSpace.Subcontinuum.coe_map, ih]
    ext x
    simp only [mem_image, exists_exists_and_eq_and, zpow_add, zpow_one, Homeomorph.mul_apply]
    rfl
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one]
    change (((TopologicalSpace.Subcontinuum.mapHomeomorph f).symm
      ((TopologicalSpace.Subcontinuum.mapHomeomorph f ^ (-(k : ℤ))) A) :
      TopologicalSpace.Subcontinuum X) : Set X) =
      ⇑(f ^ (-1 + -(k : ℤ))) '' (A : Set X)
    rw [TopologicalSpace.Subcontinuum.mapHomeomorph_symm_apply,
      TopologicalSpace.Subcontinuum.coe_map, ih, zpow_add, zpow_neg_one]
    ext x
    simp only [mem_image, exists_exists_and_eq_and, Homeomorph.mul_apply]
    rfl

/-- Binary union of two subcontinua with nonempty intersection. -/
def subcontinuumUnion (A B : TopologicalSpace.Subcontinuum X)
    (hAB : ((A : Set X) ∩ (B : Set X)).Nonempty) : TopologicalSpace.Subcontinuum X :=
  TopologicalSpace.Subcontinuum.ofIsContinuum
    ⟨A.nonempty.mono subset_union_left, A.isCompact.union B.isCompact,
      A.isConnected.union hAB B.isConnected⟩

/-- Definitional unfolding of `subcontinuumUnion`. -/
lemma subcontinuumUnion_def (A B : TopologicalSpace.Subcontinuum X)
    (hAB : ((A : Set X) ∩ (B : Set X)).Nonempty) :
    subcontinuumUnion A B hAB = TopologicalSpace.Subcontinuum.ofIsContinuum
      ⟨A.nonempty.mono subset_union_left, A.isCompact.union B.isCompact,
        A.isConnected.union hAB B.isConnected⟩ := by
  rw [subcontinuumUnion]

/-- The underlying set of `subcontinuumUnion A B hAB` is the union of `A` and `B`. -/
@[simp]
theorem coe_subcontinuumUnion (A B : TopologicalSpace.Subcontinuum X)
    (hAB : ((A : Set X) ∩ (B : Set X)).Nonempty) :
    ((subcontinuumUnion A B hAB : TopologicalSpace.Subcontinuum X) : Set X) =
      (A : Set X) ∪ (B : Set X) := by
  unfold subcontinuumUnion
  exact TopologicalSpace.Subcontinuum.coe_ofIsContinuum _

end Hyperspace

section Thickening

variable {X : Type*} [MetricSpace X]

/-- For nonempty compact sets $A, B \subseteq X$ in a metric space $X$,
$d_H(A, B) < \varepsilon \iff A \subseteq U_\varepsilon(B) \wedge B \subseteq U_\varepsilon(A)$,
where $U_\varepsilon(\cdot) = \mathrm{Metric.thickening}\;\varepsilon\;(\cdot)$. -/
theorem hausdorffDist_lt_iff_subset_thickening {A B : Set X} (hA : A.Nonempty)
    (hAc : IsCompact A) (hB : B.Nonempty) (hBc : IsCompact B) {ε : ℝ} :
    Metric.hausdorffDist A B < ε ↔
      A ⊆ Metric.thickening ε B ∧ B ⊆ Metric.thickening ε A := by
  have hne : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hAc.isBounded hBc.isBounded
  constructor
  · intro hlt
    exact ⟨fun a ha ↦ (Metric.mem_thickening_iff_infDist_lt hB).mpr
        ((Metric.infDist_le_hausdorffDist_of_mem ha hne).trans_lt hlt),
      fun b hb ↦ (Metric.mem_thickening_iff_infDist_lt hA).mpr
        ((Metric.infDist_le_hausdorffDist_of_mem hb (by rwa [Metric.hausdorffEDist_comm])).trans_lt
          (by rwa [Metric.hausdorffDist_comm]))⟩
  · rintro ⟨hAB, hBA⟩
    obtain ⟨a₀, ha₀, hmaxA⟩ := hAc.exists_isMaxOn hA (Metric.continuous_infDist_pt B).continuousOn
    obtain ⟨b₀, hb₀, hmaxB⟩ := hBc.exists_isMaxOn hB (Metric.continuous_infDist_pt A).continuousOn
    set r := max (Metric.infDist a₀ B) (Metric.infDist b₀ A)
    have hr_nonneg : 0 ≤ r := le_max_of_le_left Metric.infDist_nonneg
    have hr_lt : r < ε := max_lt
      ((Metric.mem_thickening_iff_infDist_lt hB).mp (hAB ha₀))
      ((Metric.mem_thickening_iff_infDist_lt hA).mp (hBA hb₀))
    exact (Metric.hausdorffDist_le_of_infDist hr_nonneg
      (fun a ha ↦ (isMaxOn_iff.mp hmaxA a ha).trans (le_max_left _ _))
      (fun b hb ↦ (isMaxOn_iff.mp hmaxB b hb).trans (le_max_right _ _))).trans_lt hr_lt

/-- Distance bound in `Subcontinuum X` expressed via `Metric.thickening`. -/
theorem dist_subcontinuum_lt_iff {A B : TopologicalSpace.Subcontinuum X} {ε : ℝ} :
    dist A B < ε ↔
      (A : Set X) ⊆ Metric.thickening ε (B : Set X) ∧
        (B : Set X) ⊆ Metric.thickening ε (A : Set X) := by
  rw [TopologicalSpace.Subcontinuum.dist_eq]
  exact hausdorffDist_lt_iff_subset_thickening A.nonempty A.isCompact B.nonempty B.isCompact

/-- Hausdorff distance between binary unions of subcontinua is at most the maximum of the
pairwise Hausdorff distances. -/
theorem dist_subcontinuumUnion_le_max (A₁ A₂ B₁ B₂ : TopologicalSpace.Subcontinuum X)
    (hA : ((A₁ : Set X) ∩ (A₂ : Set X)).Nonempty)
    (hB : ((B₁ : Set X) ∩ (B₂ : Set X)).Nonempty) :
    dist (subcontinuumUnion A₁ A₂ hA) (subcontinuumUnion B₁ B₂ hB) ≤
      max (dist A₁ B₁) (dist A₂ B₂) := by
  rw [TopologicalSpace.Subcontinuum.dist_eq, coe_subcontinuumUnion, coe_subcontinuumUnion]
  have hne₁ : Metric.hausdorffEDist (A₁ : Set X) B₁ ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A₁.nonempty B₁.nonempty
      A₁.isCompact.isBounded B₁.isCompact.isBounded
  have hne₂ : Metric.hausdorffEDist (A₂ : Set X) B₂ ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A₂.nonempty B₂.nonempty
      A₂.isCompact.isBounded B₂.isCompact.isBounded
  refine Metric.hausdorffDist_le_of_infDist (le_max_of_le_left dist_nonneg) ?_ ?_
  · rintro x (hx₁ | hx₂)
    · exact (Metric.infDist_le_infDist_of_subset subset_union_left B₁.nonempty).trans
        ((Metric.infDist_le_hausdorffDist_of_mem hx₁ hne₁).trans (le_max_left _ _))
    · exact (Metric.infDist_le_infDist_of_subset subset_union_right B₂.nonempty).trans
        ((Metric.infDist_le_hausdorffDist_of_mem hx₂ hne₂).trans (le_max_right _ _))
  · rintro x (hx₁ | hx₂)
    · exact (Metric.infDist_le_infDist_of_subset subset_union_left A₁.nonempty).trans
        ((Metric.infDist_le_hausdorffDist_of_mem hx₁ (by rwa [Metric.hausdorffEDist_comm])).trans
          (by rw [Metric.hausdorffDist_comm]; exact le_max_left _ _))
    · exact (Metric.infDist_le_infDist_of_subset subset_union_right A₂.nonempty).trans
        ((Metric.infDist_le_hausdorffDist_of_mem hx₂ (by rwa [Metric.hausdorffEDist_comm])).trans
          (by rw [Metric.hausdorffDist_comm]; exact le_max_right _ _))

end Thickening

end Papers.arxiv_2503_09745
