module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghan Kim, "Metric Topologies on Multiset
   Spaces as Topological Monoids and Their Group Completion", arXiv:2510.10080 (v1),
   https://arxiv.org/abs/2510.10080v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.Topology.Instances.Int

/-!
# Quotient Metric Spaces by Collapsing a Subset

This module formalizes the quotient metric obtained by collapsing a nonempty subset $H \subseteq M$
of a metric space $(M, d)$ to a single point, proved under standard Lean axioms.

For nonempty $H \subseteq M$, let $d(x, H) = \inf_{h \in H} d(x, h)$ (`Metric.infDist x H`). On $M$,
$d'(x, y) := \min\{d(x, y),\, d(x, H) + d(y, H)\}$ is a pseudometric (`collapsePseudoDist`)
vanishing on $H \times H$. On the quotient $M / H$ (`CollapsedQuotient M H`) identifying $H$ to one
point, $d'$ descends to a metric $\overline{d}$ (`collapsedDist`, `collapsedMetricSpace`,
`CollapsedMetricSpace`) when $H$ is nonempty and closed, with $1$-Lipschitz projection $q$.

Comparing the quotient topology $\mathcal{T}_{\mathrm{quo}}$ on $M / H$ and the metric topology
$\mathcal{T}_{\mathrm{met}}$ of $\overline{d}$: $\mathcal{T}_{\mathrm{met}} \subseteq
\mathcal{T}_{\mathrm{quo}}$ holds unconditionally, equality holds iff every open $W \supseteq H$
contains a uniform $\rho$-thickening of $H$, and in particular when $H$ is nonempty and compact.

## Main declarations

* `infDist_eq_iInf`, `isGLB_infDist_image`, `infDist_le_dist_add_infDist'`: greatest-lower-bound
  characterization and Lipschitz triangle inequality for distance to a nonempty subset $H$.
* `collapsePseudoDist`, `collapsePseudoMetricSpace`, `collapsePseudoDist_eq_zero_iff`: shortcut
  pseudometric $d'(x, y) = \min\{d(x, y), d(x, H) + d(y, H)\}$ on $M$ and its zero locus.
* `collapseSetoid`, `CollapsedQuotient`, `collapsedQuotientMk`, `collapsedDist`,
  `collapsedMetricSpace`, `CollapsedMetricSpace`, `lipschitzWith_one_collapsedQuotientMk`,
  `lipschitzWith_one_mkQuot`: quotient $M / H$, induced metric $\overline{d}$, dedicated metric
  carrier, and $1$-Lipschitz quotient map.
* `isOpen_quotient_of_isOpen_collapsedMetric`, `quotientTopology_le_collapsedMetricTopology`,
  `continuous_collapsedMetricSpace_mk`: unconditional bound
  $\mathcal{T}_{\mathrm{met}} \subseteq \mathcal{T}_{\mathrm{quo}}$.
* `intCastRange_nonempty`, `isClosed_intCastRange`, `intCastCollapseOpenSet`,
  `isOpen_quotient_intCastCollapseQuotientSet`,
  `not_isOpen_collapsedMetric_intCastCollapseQuotientSet`,
  `collapsedMetricTopology_ne_quotientTopology_intCastRange`,
  `not_firstCountableTopology_collapsedQuotient_intCastRange`,
  `not_metrizableSpace_collapsedQuotient_intCastRange`: non-compact closed $H = \mathbb{Z}
  \subseteq \mathbb{R}$ with $\mathcal{T}_{\mathrm{met}} \neq \mathcal{T}_{\mathrm{quo}}$ and
  non-metrizable $\mathbb{R} / \mathbb{Z}$.
* `collapsedMetricTopology_eq_quotientTopology_iff`,
  `collapsedMetricTopology_eq_quotientTopology_of_isCompact`,
  `collapsedQuotientHomeomorphOfCompact`: uniform-thickening criterion and compact equivalence.
* `unitIcc_collapsedQuotient_benchmark`, `unitIcc_collapsedMetricSpace_benchmark`: benchmark on
  $M = \mathbb{R}$, $H = [0, 1]$ witnessing $\overline{d}([-1], [2]) = 2 < 3 = d(-1, 2)$.

## Source correspondence

* Section 6, Proposition 6.1: `collapseSetoid`,
  `CollapsedQuotient`, `collapsedQuotientMk`, `collapsedDist`, `collapsedMetricSpace`,
  `CollapsedMetricSpace`, `lipschitzWith_one_collapsedQuotientMk`, `lipschitzWith_one_mkQuot`.
* Section 6, Lemma 6.2: `infDist_eq_iInf`, `isGLB_infDist_image`,
  `infDist_le_dist_add_infDist'`.
* Section 6, Remark 6.3: `collapsePseudoDist`, `collapsePseudoMetricSpace`,
  `collapsePseudoDist_eq_zero_of_mem`, `collapsePseudoDist_eq_zero_iff`.
* Section 6, Proposition 6.4:
  `quotientTopology_le_collapsedMetricTopology`,
  `collapsedMetricTopology_ne_quotientTopology_intCastRange`,
  `not_metrizableSpace_collapsedQuotient_intCastRange`,
  `collapsedMetricTopology_eq_quotientTopology_iff`,
  `collapsedMetricTopology_eq_quotientTopology_of_isCompact`,
  `collapsedQuotientHomeomorphOfCompact`.

## Formalization Notes

In `arXiv:2510.10080v1`, Proposition 6.4 states that for any
metric space $(M, d)$ and nonempty closed subset $H \subseteq M$, $\mathcal{T}_{\mathrm{met}}$
coincides with $\mathcal{T}_{\mathrm{quo}}$ on $M / H$. In the case $x \in H$ of the proof, it is
asserted that for open $W \supseteq H$, $\rho := d(H, M \setminus W) > 0$. When $H$ is closed but
non-compact, $W$ need not contain a uniform $\rho$-thickening of $H$: for $M = \mathbb{R}$ and
$H = \mathbb{Z}$, $W = \bigcup_{n \in \mathbb{Z}} B(n, \frac{1}{2(|n| + 2)})$ projects to a
quotient-open set containing no $\overline{d}$-ball around $[H]$, and $\mathbb{R} / \mathbb{Z}$ is
not first-countable (`collapsedMetricTopology_ne_quotientTopology_intCastRange`,
`not_metrizableSpace_collapsedQuotient_intCastRange`). Unconditionally $\mathcal{T}_{\mathrm{met}}
\subseteq \mathcal{T}_{\mathrm{quo}}$ (`quotientTopology_le_collapsedMetricTopology`), equality
holds iff every open $W \supseteq H$ contains a positive thickening of $H$
(`collapsedMetricTopology_eq_quotientTopology_iff`), and holds whenever $H$ is nonempty and compact
(`collapsedMetricTopology_eq_quotientTopology_of_isCompact`).
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2510_10080

/-! ### Distance to a nonempty subset -/

/-- On a nonempty subset `H` of a pseudometric space, `Metric.infDist x H` is the greatest lower
bound of `{d(x, h) : h ∈ H}` in `ℝ`. -/
theorem isGLB_infDist_image {M : Type*} [PseudoMetricSpace M] {H : Set M}
    (hH : H.Nonempty) (x : M) : IsGLB ((dist x ·) '' H) (Metric.infDist x H) :=
  Metric.isGLB_infDist hH

/-- On a nonempty subset `H` of a pseudometric space, `Metric.infDist x H` agrees with the indexed
infimum `⨅ h : H, dist x h.1`, avoiding empty-set conditional-infimum defaults on `ℝ`. -/
theorem infDist_eq_iInf {M : Type*} [PseudoMetricSpace M] {H : Set M}
    (hH : H.Nonempty) (x : M) : Metric.infDist x H = ⨅ h : H, dist x h.1 := by
  rw [← sInf_image']
  exact ((Metric.isGLB_infDist hH).csInf_eq (hH.image _)).symm

/-- Triangle-type Lipschitz inequality $d(x, H) \le d(x, y) + d(y, H)$ for the distance to a
nonempty subset $H$. -/
theorem infDist_le_dist_add_infDist' {M : Type*} [PseudoMetricSpace M]
    (H : Set M) (hH : H.Nonempty) (x y : M) :
    Metric.infDist x H ≤ dist x y + Metric.infDist y H := by
  rw [← sub_le_iff_le_add', Metric.le_infDist hH]
  intro z hz
  linarith [Metric.infDist_le_dist_of_mem (x := x) hz, dist_triangle x y z]

/-! ### Shortcut pseudometric on `M` -/

/-- The shortcut pseudometric $d'(x, y) := \min\{d(x, y),\, d(x, H) + d(y, H)\}$ on $M$ obtained
by allowing paths to shortcut through a subset $H \subseteq M$ at zero internal cost. -/
noncomputable def collapsePseudoDist {M : Type*} [PseudoMetricSpace M]
    (H : Set M) (x y : M) : ℝ :=
  min (dist x y) (Metric.infDist x H + Metric.infDist y H)

/-- Definitional unfolding of `collapsePseudoDist`. -/
theorem collapsePseudoDist_def {M : Type*} [PseudoMetricSpace M] (H : Set M) (x y : M) :
    collapsePseudoDist H x y = min (dist x y) (Metric.infDist x H + Metric.infDist y H) :=
  rfl

/-- `collapsePseudoDist` vanishes on the diagonal. -/
@[simp, grind =]
theorem collapsePseudoDist_self {M : Type*} [PseudoMetricSpace M] (H : Set M) (x : M) :
    collapsePseudoDist H x x = 0 := by
  rw [collapsePseudoDist, dist_self, min_eq_left]
  exact add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg

/-- `collapsePseudoDist` is symmetric. -/
theorem collapsePseudoDist_comm {M : Type*} [PseudoMetricSpace M] (H : Set M) (x y : M) :
    collapsePseudoDist H x y = collapsePseudoDist H y x := by
  simp only [collapsePseudoDist, dist_comm, add_comm]

/-- `collapsePseudoDist` is nonnegative. -/
theorem collapsePseudoDist_nonneg {M : Type*} [PseudoMetricSpace M] (H : Set M) (x y : M) :
    0 ≤ collapsePseudoDist H x y :=
  le_min dist_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)

/-- `collapsePseudoDist` is bounded above by the ambient distance `dist`. -/
theorem collapsePseudoDist_le_dist {M : Type*} [PseudoMetricSpace M] (H : Set M) (x y : M) :
    collapsePseudoDist H x y ≤ dist x y :=
  min_le_left _ _

private lemma collapsePseudoDist_le_infDist_add {M : Type*} [PseudoMetricSpace M]
    (H : Set M) (x y : M) : collapsePseudoDist H x y ≤ Metric.infDist x H + Metric.infDist y H :=
  min_le_right _ _

/-- `collapsePseudoDist H` satisfies the triangle inequality when `H` is nonempty. -/
theorem collapsePseudoDist_triangle {M : Type*} [PseudoMetricSpace M] {H : Set M}
    (hH : H.Nonempty) (x y z : M) :
    collapsePseudoDist H x z ≤ collapsePseudoDist H x y + collapsePseudoDist H y z := by
  have hxy := infDist_le_dist_add_infDist' H hH x y
  have hzy : Metric.infDist z H ≤ dist y z + Metric.infDist y H := by
    simpa only [dist_comm z y] using infDist_le_dist_add_infDist' H hH z y
  have hy0 : 0 ≤ Metric.infDist y H := Metric.infDist_nonneg
  have hle1 : collapsePseudoDist H x z ≤ dist x y + dist y z :=
    (collapsePseudoDist_le_dist H x z).trans (dist_triangle x y z)
  have hle2 := collapsePseudoDist_le_infDist_add H x z
  rw [collapsePseudoDist_def H x y, collapsePseudoDist_def H y z]
  rcases min_cases (dist x y) (Metric.infDist x H + Metric.infDist y H) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    rcases min_cases (dist y z) (Metric.infDist y H + Metric.infDist z H) with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
    linarith

/-- Pseudometric space structure on `M` with distance `collapsePseudoDist H` for nonempty `H`.
Defined as a reducible declaration rather than a global instance so the ambient metric on `M`
remains canonical. -/
@[instance_reducible]
noncomputable def collapsePseudoMetricSpace {M : Type*} [PseudoMetricSpace M] {H : Set M}
    (hH : H.Nonempty) : PseudoMetricSpace M where
  dist := collapsePseudoDist H
  dist_self := by intro x; exact collapsePseudoDist_self H x
  dist_comm := by intro x y; exact collapsePseudoDist_comm H x y
  dist_triangle := by intro x y z; exact collapsePseudoDist_triangle hH x y z

/-- Any two points belonging to `H` have zero `collapsePseudoDist`. -/
theorem collapsePseudoDist_eq_zero_of_mem {M : Type*} [PseudoMetricSpace M] {H : Set M}
    {x y : M} (hx : x ∈ H) (hy : y ∈ H) : collapsePseudoDist H x y = 0 := by
  refine le_antisymm ?_ (collapsePseudoDist_nonneg H x y)
  simpa [Metric.infDist_zero_of_mem hx, Metric.infDist_zero_of_mem hy] using
    collapsePseudoDist_le_infDist_add H x y

/-- When `M` is a metric space and `H` is nonempty and closed, `collapsePseudoDist H x y = 0`
holds if and only if either `x = y` or both `x` and `y` lie in `H`. -/
theorem collapsePseudoDist_eq_zero_iff {M : Type*} [MetricSpace M] {H : Set M}
    (hH : H.Nonempty) (hHc : IsClosed H) {x y : M} :
    collapsePseudoDist H x y = 0 ↔ x = y ∨ (x ∈ H ∧ y ∈ H) := by
  constructor
  · intro h0
    have hmin : min (dist x y) (Metric.infDist x H + Metric.infDist y H) ≤ 0 := by
      rw [← collapsePseudoDist_def, h0]
    rcases min_le_iff.mp hmin with hd | hinf
    · exact Or.inl (dist_le_zero.mp hd)
    · have hx0 : Metric.infDist x H = 0 :=
        le_antisymm (by linarith [(Metric.infDist_nonneg (x := y) (s := H))]) Metric.infDist_nonneg
      have hy0 : Metric.infDist y H = 0 :=
        le_antisymm (by linarith [(Metric.infDist_nonneg (x := x) (s := H))]) Metric.infDist_nonneg
      exact Or.inr ⟨(hHc.mem_iff_infDist_zero hH).mpr hx0, (hHc.mem_iff_infDist_zero hH).mpr hy0⟩
  · rintro (rfl | ⟨hx, hy⟩)
    · exact collapsePseudoDist_self H x
    · exact collapsePseudoDist_eq_zero_of_mem hx hy

/-! ### Quotient space `M / H` and quotient metric $\overline{d}$ -/

/-- Equivalence relation on `M` identifying all points of `H` to a single equivalence class while
leaving points outside `H` distinct. -/
def collapseSetoid (M : Type*) (H : Set M) : Setoid M where
  r x y := x = y ∨ (x ∈ H ∧ y ∈ H)
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by rintro _ _ (rfl | ⟨hx, hy⟩); exacts [Or.inl rfl, Or.inr ⟨hy, hx⟩]
    trans := by
      intro a b c hab hbc
      rcases hab with rfl | ⟨ha, hb⟩
      · exact hbc
      · rcases hbc with rfl | ⟨_, hc⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hc⟩
  }

/-- Characterization of the relation in `collapseSetoid M H`. -/
@[simp]
theorem collapseSetoid_rel_iff {M : Type*} (H : Set M) (x y : M) :
    (collapseSetoid M H).r x y ↔ x = y ∨ (x ∈ H ∧ y ∈ H) :=
  Iff.rfl

/-- The collapsed quotient `M / H`, carrying the quotient topology `instTopologicalSpaceQuotient`
whenever `M` is a topological space. -/
abbrev CollapsedQuotient (M : Type*) (H : Set M) : Type _ :=
  Quotient (collapseSetoid M H)

/-- Canonical quotient map $q : M \to M / H$ sending $x \mapsto [x]$. -/
def collapsedQuotientMk {M : Type*} (H : Set M) : M → CollapsedQuotient M H :=
  Quotient.mk (collapseSetoid M H)

/-- Definitional unfolding of `collapsedQuotientMk`. -/
theorem collapsedQuotientMk_def {M : Type*} (H : Set M) (x : M) :
    collapsedQuotientMk H x = Quotient.mk (collapseSetoid M H) x :=
  rfl

/-- The canonical projection `collapsedQuotientMk H` is surjective. -/
theorem collapsedQuotientMk_surjective {M : Type*} (H : Set M) :
    Function.Surjective (collapsedQuotientMk H) :=
  Quotient.mk_surjective

/-- Two points of `M` have the same image in `CollapsedQuotient M H` if and only if they are equal
or both belong to `H`. -/
theorem collapsedQuotientMk_eq_iff {M : Type*} {H : Set M} {x y : M} :
    collapsedQuotientMk H x = collapsedQuotientMk H y ↔ x = y ∨ (x ∈ H ∧ y ∈ H) :=
  Quotient.eq

/-- When `M` is a topological space, `collapsedQuotientMk H` is a topological quotient map onto
`CollapsedQuotient M H` equipped with `instTopologicalSpaceQuotient`. -/
theorem isQuotientMap_collapsedQuotientMk {M : Type*} [TopologicalSpace M] (H : Set M) :
    IsQuotientMap (collapsedQuotientMk H) :=
  ⟨⟨rfl⟩, Quotient.mk_surjective⟩

private lemma preimage_image_collapsedQuotientMk_of_subset {M : Type*} {H W : Set M}
    (hHW : H ⊆ W) : collapsedQuotientMk H ⁻¹' (collapsedQuotientMk H '' W) = W := by
  ext x
  simp only [mem_preimage, mem_image]
  refine ⟨?_, fun hxW => ⟨x, hxW, rfl⟩⟩
  rintro ⟨w, hwW, hwx⟩
  rcases collapsedQuotientMk_eq_iff.mp hwx with rfl | ⟨_, hxH⟩
  · exact hwW
  · exact hHW hxH

private lemma collapsePseudoDist_eq_zero_of_rel {M : Type*} [PseudoMetricSpace M] {H : Set M}
    {x y : M} (hxy : (collapseSetoid M H).r x y) : collapsePseudoDist H x y = 0 := by
  rcases hxy with rfl | ⟨hx, hy⟩
  · exact collapsePseudoDist_self H x
  · exact collapsePseudoDist_eq_zero_of_mem hx hy

private lemma collapsePseudoDist_congr {M : Type*} [PseudoMetricSpace M] {H : Set M}
    (hH : H.Nonempty) {x₁ y₁ x₂ y₂ : M}
    (hx : (collapseSetoid M H).r x₁ x₂) (hy : (collapseSetoid M H).r y₁ y₂) :
    collapsePseudoDist H x₁ y₁ = collapsePseudoDist H x₂ y₂ := by
  have hx0 := collapsePseudoDist_eq_zero_of_rel hx
  have hy0 := collapsePseudoDist_eq_zero_of_rel hy
  have hx0' : collapsePseudoDist H x₂ x₁ = 0 := by rw [collapsePseudoDist_comm, hx0]
  have hy0' : collapsePseudoDist H y₂ y₁ = 0 := by rw [collapsePseudoDist_comm, hy0]
  linarith [collapsePseudoDist_triangle hH x₁ x₂ y₁, collapsePseudoDist_triangle hH x₂ y₂ y₁,
    collapsePseudoDist_triangle hH x₂ x₁ y₂, collapsePseudoDist_triangle hH x₁ y₁ y₂]

/-- Quotient distance $\overline{d}([x], [y]) = \min\{d(x, y),\, d(x, H) + d(y, H)\}$ on
`CollapsedQuotient M H` for a nonempty subset $H \subseteq M$. -/
noncomputable def collapsedDist {M : Type*} [PseudoMetricSpace M] (H : Set M) (hH : H.Nonempty) :
    CollapsedQuotient M H → CollapsedQuotient M H → ℝ :=
  Quotient.lift₂ (collapsePseudoDist H) (by
    intro x₁ y₁ x₂ y₂ hx hy; exact collapsePseudoDist_congr hH hx hy)

/-- Evaluation of `collapsedDist` on equivalence classes `[x]` and `[y]`. -/
@[simp, grind =]
theorem collapsedDist_mk {M : Type*} [PseudoMetricSpace M] {H : Set M}
    (hH : H.Nonempty) (x y : M) :
    collapsedDist H hH (collapsedQuotientMk H x) (collapsedQuotientMk H y) =
      min (dist x y) (Metric.infDist x H + Metric.infDist y H) :=
  rfl

private lemma collapsedDist_self {M : Type*} [PseudoMetricSpace M] {H : Set M}
    (hH : H.Nonempty) (a : CollapsedQuotient M H) : collapsedDist H hH a a = 0 :=
  Quotient.inductionOn a fun x => collapsePseudoDist_self H x

private lemma collapsedDist_comm {M : Type*} [PseudoMetricSpace M] {H : Set M}
    (hH : H.Nonempty) (a b : CollapsedQuotient M H) :
    collapsedDist H hH a b = collapsedDist H hH b a :=
  Quotient.inductionOn₂ a b fun x y => collapsePseudoDist_comm H x y

private lemma collapsedDist_triangle {M : Type*} [PseudoMetricSpace M] {H : Set M}
    (hH : H.Nonempty) (a b c : CollapsedQuotient M H) :
    collapsedDist H hH a c ≤ collapsedDist H hH a b + collapsedDist H hH b c :=
  Quotient.inductionOn₃ a b c fun x y z => collapsePseudoDist_triangle hH x y z

private lemma eq_of_collapsedDist_eq_zero {M : Type*} [MetricSpace M] {H : Set M}
    (hH : H.Nonempty) (hHc : IsClosed H) {a b : CollapsedQuotient M H}
    (h0 : collapsedDist H hH a b = 0) : a = b := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact Quotient.sound ((collapsePseudoDist_eq_zero_iff hH hHc).mp h0)

private lemma collapsedDist_mk_of_mem_right {M : Type*} [PseudoMetricSpace M] {H : Set M}
    (hH : H.Nonempty) (x : M) {h : M} (hh : h ∈ H) :
    collapsedDist H hH (collapsedQuotientMk H x) (collapsedQuotientMk H h) =
      Metric.infDist x H := by
  rw [collapsedDist_mk, Metric.infDist_zero_of_mem hh, add_zero, min_eq_right]
  exact Metric.infDist_le_dist_of_mem hh

/-- Metric space structure on `CollapsedQuotient M H` induced by `collapsedDist H hH` when `H` is
nonempty and closed. Kept as a reducible definition rather than a global `instance` so that
`CollapsedQuotient M H` retains `instTopologicalSpaceQuotient` without a topology diamond. -/
@[instance_reducible]
noncomputable def collapsedMetricSpace {M : Type*} [MetricSpace M] {H : Set M}
    (hH : H.Nonempty) (hHc : IsClosed H) : MetricSpace (CollapsedQuotient M H) where
  dist := collapsedDist H hH
  dist_self := by intro a; exact collapsedDist_self hH a
  dist_comm := by intro a b; exact collapsedDist_comm hH a b
  dist_triangle := by intro a b c; exact collapsedDist_triangle hH a b c
  eq_of_dist_eq_zero := by intro a b h0; exact eq_of_collapsedDist_eq_zero hH hHc h0

/-- Dedicated wrapper type around `CollapsedQuotient M H` carrying the quotient metric
$\overline{d}$ as its canonical `MetricSpace` instance without creating a topology diamond against
`instTopologicalSpaceQuotient` on `CollapsedQuotient M H`. -/
@[ext]
structure CollapsedMetricSpace (M : Type*) (H : Set M) where
  /-- Underlying equivalence class in `CollapsedQuotient M H`. -/
  val : CollapsedQuotient M H

/-- Canonical projection $M \to \mathrm{CollapsedMetricSpace}\;M\;H$ sending $x \mapsto [x]$. -/
def CollapsedMetricSpace.mkQuot {M : Type*} {H : Set M} (x : M) : CollapsedMetricSpace M H :=
  ⟨collapsedQuotientMk H x⟩

/-- Definitional unfolding of `CollapsedMetricSpace.mkQuot`. -/
theorem CollapsedMetricSpace.mkQuot_def {M : Type*} {H : Set M} (x : M) :
    CollapsedMetricSpace.mkQuot (H := H) x = ⟨collapsedQuotientMk H x⟩ :=
  rfl

/-- Underlying quotient element of `CollapsedMetricSpace.mkQuot x`. -/
@[simp, grind =]
theorem CollapsedMetricSpace.val_mkQuot {M : Type*} {H : Set M} (x : M) :
    (CollapsedMetricSpace.mkQuot (H := H) x).val = collapsedQuotientMk H x :=
  rfl

/-- Metric space instance on `CollapsedMetricSpace M H` when `H` is nonempty and closed. -/
noncomputable instance instMetricSpaceCollapsedMetricSpace {M : Type*} [MetricSpace M]
    {H : Set M} [hH : Fact H.Nonempty] [hHc : Fact (IsClosed H)] :
    MetricSpace (CollapsedMetricSpace M H) where
  dist a b := collapsedDist H hH.out a.val b.val
  dist_self := by intro a; exact collapsedDist_self hH.out a.val
  dist_comm := by intro a b; exact collapsedDist_comm hH.out a.val b.val
  dist_triangle := by intro a b c; exact collapsedDist_triangle hH.out a.val b.val c.val
  eq_of_dist_eq_zero := by intro a b h0; ext; exact eq_of_collapsedDist_eq_zero hH.out hHc.out h0

/-- Evaluation of `dist` on `CollapsedMetricSpace.mkQuot` images. -/
@[simp, grind =]
theorem CollapsedMetricSpace.dist_mkQuot {M : Type*} [MetricSpace M] {H : Set M}
    [Fact H.Nonempty] [Fact (IsClosed H)] (x y : M) :
    dist (CollapsedMetricSpace.mkQuot (H := H) x) (CollapsedMetricSpace.mkQuot (H := H) y) =
      min (dist x y) (Metric.infDist x H + Metric.infDist y H) :=
  rfl

/-- The quotient projection `collapsedQuotientMk H` is $1$-Lipschitz with respect to
`collapsedMetricSpace hH hHc`. -/
theorem lipschitzWith_one_collapsedQuotientMk {M : Type*} [MetricSpace M] {H : Set M}
    (hH : H.Nonempty) (hHc : IsClosed H) :
    @LipschitzWith M (CollapsedQuotient M H) _
      (collapsedMetricSpace hH hHc).toPseudoEMetricSpace 1 (collapsedQuotientMk H) := by
  let mSpace : MetricSpace (CollapsedQuotient M H) := collapsedMetricSpace hH hHc
  exact @LipschitzWith.mk_one M (CollapsedQuotient M H) _ mSpace.toPseudoMetricSpace
    (collapsedQuotientMk H) fun x y => collapsePseudoDist_le_dist H x y

/-- The quotient projection `CollapsedMetricSpace.mkQuot` is $1$-Lipschitz. -/
theorem lipschitzWith_one_mkQuot {M : Type*} [MetricSpace M] {H : Set M}
    [Fact H.Nonempty] [Fact (IsClosed H)] :
    LipschitzWith 1 (CollapsedMetricSpace.mkQuot (M := M) (H := H)) :=
  LipschitzWith.mk_one fun x y => collapsePseudoDist_le_dist H x y

/-! ### Comparison of quotient and metric topologies -/

/-- Every set open in the $\overline{d}$-metric topology on `CollapsedQuotient M H` is open in the
quotient topology `instTopologicalSpaceQuotient`. -/
theorem isOpen_quotient_of_isOpen_collapsedMetric {M : Type*} [MetricSpace M] {H : Set M}
    (hH : H.Nonempty) (hHc : IsClosed H) {U : Set (CollapsedQuotient M H)}
    (hU : @IsOpen (CollapsedQuotient M H)
      (collapsedMetricSpace hH hHc).toUniformSpace.toTopologicalSpace U) : IsOpen U := by
  have hcont : @Continuous M (CollapsedQuotient M H) _
      (collapsedMetricSpace hH hHc).toUniformSpace.toTopologicalSpace (collapsedQuotientMk H) :=
    @LipschitzWith.continuous M (CollapsedQuotient M H) _
      (collapsedMetricSpace hH hHc).toPseudoEMetricSpace 1 (collapsedQuotientMk H)
      (lipschitzWith_one_collapsedQuotientMk hH hHc)
  change IsOpen (collapsedQuotientMk H ⁻¹' U)
  exact @IsOpen.preimage M (CollapsedQuotient M H) _
    (collapsedMetricSpace hH hHc).toUniformSpace.toTopologicalSpace
    (collapsedQuotientMk H) hcont U hU

/-- Unconditionally for any nonempty closed subset $H \subseteq M$, the quotient topology on
`CollapsedQuotient M H` is finer (`≤` in Mathlib's lattice of topologies) than the metric topology
induced by $\overline{d}$. -/
theorem quotientTopology_le_collapsedMetricTopology {M : Type*} [MetricSpace M] {H : Set M}
    (hH : H.Nonempty) (hHc : IsClosed H) :
    (instTopologicalSpaceQuotient : TopologicalSpace (CollapsedQuotient M H)) ≤
      (collapsedMetricSpace hH hHc).toUniformSpace.toTopologicalSpace :=
  fun _ hU => isOpen_quotient_of_isOpen_collapsedMetric hH hHc hU

/-- The identity comparison map from `CollapsedQuotient M H` (quotient topology) to
`CollapsedMetricSpace M H` ($\overline{d}$-metric topology) is unconditionally continuous. -/
theorem continuous_collapsedMetricSpace_mk {M : Type*} [MetricSpace M] {H : Set M}
    [Fact H.Nonempty] [Fact (IsClosed H)] :
    Continuous (CollapsedMetricSpace.mk : CollapsedQuotient M H → CollapsedMetricSpace M H) := by
  rw [(isQuotientMap_collapsedQuotientMk H).continuous_iff]
  exact (lipschitzWith_one_mkQuot (M := M) (H := H)).continuous

/-! ### Non-compact closed subset counterexample: $M = \mathbb{R}$, $H = \mathbb{Z}$ -/

/-- The integer lattice $\mathrm{range}(\mathrm{Int.cast} : \mathbb{Z} \to \mathbb{R})$ is
nonempty. -/
theorem intCastRange_nonempty : (Set.range (Int.cast : ℤ → ℝ)).Nonempty :=
  ⟨0, 0, Int.cast_zero⟩

/-- The integer lattice $\mathrm{range}(\mathrm{Int.cast} : \mathbb{Z} \to \mathbb{R})$ is closed
in $\mathbb{R}$. -/
theorem isClosed_intCastRange : IsClosed (Set.range (Int.cast : ℤ → ℝ)) :=
  Int.isClosedEmbedding_coe_real.isClosed_range

private lemma intCastShrinkRadius_pos (n : ℤ) : 0 < 1 / (2 * (|(n : ℝ)| + 2)) := by
  have h : 0 < |(n : ℝ)| + 2 := by linarith [abs_nonneg (n : ℝ)]
  positivity

private lemma intCastShrinkRadius_le_quarter (n : ℤ) : 1 / (2 * (|(n : ℝ)| + 2)) ≤ 1 / 4 := by
  have hden : 0 < 2 * (|(n : ℝ)| + 2) := by linarith [abs_nonneg (n : ℝ)]
  rw [div_le_iff₀ hden]
  linarith [abs_nonneg (n : ℝ)]

/-- Shrinking-radius open neighborhood
$W = \bigcup_{n \in \mathbb{Z}} B\bigl(n, \frac{1}{2(|n| + 2)}\bigr)$ of $\mathbb{Z}$ in
$\mathbb{R}$. -/
noncomputable def intCastCollapseOpenSet : Set ℝ :=
  ⋃ n : ℤ, Metric.ball (n : ℝ) (1 / (2 * (|(n : ℝ)| + 2)))

/-- Definitional unfolding of `intCastCollapseOpenSet`. -/
theorem intCastCollapseOpenSet_def :
    intCastCollapseOpenSet = ⋃ n : ℤ, Metric.ball (n : ℝ) (1 / (2 * (|(n : ℝ)| + 2))) :=
  rfl

/-- `intCastCollapseOpenSet` is open in $\mathbb{R}$ and contains
$\mathrm{range}(\mathrm{Int.cast} : \mathbb{Z} \to \mathbb{R})$. -/
theorem isOpen_intCastCollapseOpenSet_and_subset :
    IsOpen intCastCollapseOpenSet ∧ Set.range (Int.cast : ℤ → ℝ) ⊆ intCastCollapseOpenSet := by
  refine ⟨isOpen_iUnion fun _ => Metric.isOpen_ball, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact mem_iUnion.mpr ⟨n, Metric.mem_ball_self (intCastShrinkRadius_pos n)⟩

/-- Image of `intCastCollapseOpenSet` in $\mathbb{R} / \mathbb{Z}$. -/
noncomputable def intCastCollapseQuotientSet :
    Set (CollapsedQuotient ℝ (Set.range (Int.cast : ℤ → ℝ))) :=
  collapsedQuotientMk (Set.range (Int.cast : ℤ → ℝ)) '' intCastCollapseOpenSet

/-- Definitional unfolding of `intCastCollapseQuotientSet`. -/
theorem intCastCollapseQuotientSet_def :
    intCastCollapseQuotientSet =
      collapsedQuotientMk (Set.range (Int.cast : ℤ → ℝ)) '' intCastCollapseOpenSet :=
  rfl

/-- `intCastCollapseQuotientSet` is open in the quotient topology on $\mathbb{R} / \mathbb{Z}$. -/
theorem isOpen_quotient_intCastCollapseQuotientSet : IsOpen intCastCollapseQuotientSet := by
  change IsOpen (collapsedQuotientMk (Set.range (Int.cast : ℤ → ℝ)) ⁻¹' intCastCollapseQuotientSet)
  rw [intCastCollapseQuotientSet,
    preimage_image_collapsedQuotientMk_of_subset isOpen_intCastCollapseOpenSet_and_subset.2]
  exact isOpen_intCastCollapseOpenSet_and_subset.1

/-- `intCastCollapseQuotientSet` is not open in the $\overline{d}$-metric topology on
$\mathbb{R} / \mathbb{Z}$, because the points $y_k = k + \frac{1}{2(k + 2)}$ avoid $W$ while
satisfying $\overline{d}([0], [y_k]) \le \frac{1}{2(k + 2)} \to 0$. -/
theorem not_isOpen_collapsedMetric_intCastCollapseQuotientSet :
    ¬ @IsOpen (CollapsedQuotient ℝ (Set.range (Int.cast : ℤ → ℝ)))
      (collapsedMetricSpace
        intCastRange_nonempty isClosed_intCastRange).toUniformSpace.toTopologicalSpace
      intCastCollapseQuotientSet := by
  let H : Set ℝ := Set.range (Int.cast : ℤ → ℝ)
  let mSpace : MetricSpace (CollapsedQuotient ℝ H) :=
    collapsedMetricSpace intCastRange_nonempty isClosed_intCastRange
  intro hOpen
  have h0mem : collapsedQuotientMk H 0 ∈ intCastCollapseQuotientSet :=
    ⟨0, isOpen_intCastCollapseOpenSet_and_subset.2 ⟨0, Int.cast_zero⟩, rfl⟩
  rw [@Metric.isOpen_iff _ mSpace.toPseudoMetricSpace] at hOpen
  obtain ⟨ε, hεpos, hball⟩ := hOpen (collapsedQuotientMk H 0) h0mem
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  let r : ℝ := 1 / (2 * (|((k : ℤ) : ℝ)| + 2))
  have hrpos : 0 < r := intCastShrinkRadius_pos (k : ℤ)
  have hrle : r ≤ 1 / 4 := intCastShrinkRadius_le_quarter (k : ℤ)
  have hrlt : r < ε := by
    change 1 / (2 * (|((k : ℤ) : ℝ)| + 2)) < ε
    have habs : (k : ℝ) ≤ |((k : ℤ) : ℝ)| := by
      simpa only [Int.cast_natCast] using le_abs_self (k : ℝ)
    have hden_pos : 0 < 2 * (|((k : ℤ) : ℝ)| + 2) := by linarith [abs_nonneg ((k : ℤ) : ℝ)]
    rw [div_lt_iff₀ hden_pos]
    nlinarith [mul_one_div_cancel hεpos.ne']
  let y : ℝ := (k : ℝ) + r
  have hdist_yk : dist y ((k : ℤ) : ℝ) = r := by
    simp only [y, Real.dist_eq, Int.cast_natCast, add_sub_cancel_left, abs_of_pos hrpos]
  have hqd : collapsedDist H intCastRange_nonempty
      (collapsedQuotientMk H y) (collapsedQuotientMk H 0) < ε := by
    have h0H : (0 : ℝ) ∈ H := ⟨0, Int.cast_zero⟩
    have hkH : ((k : ℤ) : ℝ) ∈ H := ⟨k, rfl⟩
    rw [collapsedDist_mk_of_mem_right intCastRange_nonempty y h0H]
    exact (Metric.infDist_le_dist_of_mem hkH).trans_lt (hdist_yk.trans_lt hrlt)
  have hyU : collapsedQuotientMk H y ∈ intCastCollapseQuotientSet :=
    hball ((@Metric.mem_ball _ mSpace.toPseudoMetricSpace _ _ _).mpr hqd)
  have hyW : y ∈ intCastCollapseOpenSet := by
    have hpre := preimage_image_collapsedQuotientMk_of_subset
      isOpen_intCastCollapseOpenSet_and_subset.2
    have hypre : y ∈ collapsedQuotientMk H ⁻¹' intCastCollapseQuotientSet := hyU
    rwa [intCastCollapseQuotientSet, hpre] at hypre
  obtain ⟨n, hn⟩ := mem_iUnion.mp hyW
  rw [Metric.mem_ball] at hn
  by_cases hnk : n = (k : ℤ)
  · subst hnk; linarith [hdist_yk, hn]
  · have h1 : 1 ≤ dist ((k : ℤ) : ℝ) (n : ℝ) := Int.pairwise_one_le_dist (Ne.symm hnk)
    have hky : dist ((k : ℤ) : ℝ) y = r := by rw [dist_comm, hdist_yk]
    linarith [dist_triangle ((k : ℤ) : ℝ) y (n : ℝ), intCastShrinkRadius_le_quarter n]

/-- For the nonempty closed subset $H = \mathbb{Z} \subseteq \mathbb{R}$, the metric topology
induced by $\overline{d}$ on $\mathbb{R} / \mathbb{Z}$ is strictly coarser than the quotient
topology. -/
theorem collapsedMetricTopology_ne_quotientTopology_intCastRange :
    (collapsedMetricSpace
      intCastRange_nonempty isClosed_intCastRange).toUniformSpace.toTopologicalSpace ≠
    (instTopologicalSpaceQuotient :
      TopologicalSpace (CollapsedQuotient ℝ (Set.range (Int.cast : ℤ → ℝ)))) :=
  fun heq => not_isOpen_collapsedMetric_intCastCollapseQuotientSet
    (heq ▸ isOpen_quotient_intCastCollapseQuotientSet)

/-- The collapsed quotient $\mathbb{R} / \mathbb{Z}$ (with the quotient topology) is not
first-countable: Cantor diagonalization against any putative countable neighborhood basis at $[0]$
produces a quotient-open neighborhood missing one point from every basis member. -/
theorem not_firstCountableTopology_collapsedQuotient_intCastRange :
    ¬ FirstCountableTopology (CollapsedQuotient ℝ (Set.range (Int.cast : ℤ → ℝ))) := by
  let H : Set ℝ := Set.range (Int.cast : ℤ → ℝ)
  let q : ℝ → CollapsedQuotient ℝ H := collapsedQuotientMk H
  have hqcont : Continuous q := (isQuotientMap_collapsedQuotientMk H).continuous
  intro hfc
  obtain ⟨B, hB⟩ := (𝓝 (q 0)).exists_antitone_basis
  have hq_nat : ∀ n : ℕ, q (n : ℝ) = q 0 := fun n =>
    collapsedQuotientMk_eq_iff.mpr (Or.inr ⟨⟨(n : ℤ), by simp⟩, ⟨0, Int.cast_zero⟩⟩)
  have hex_rad : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      Metric.ball (n : ℝ) (2 * δ) ⊆ q ⁻¹' B n := fun n => by
    have hBn : B n ∈ 𝓝 (q (n : ℝ)) := hq_nat n ▸ hB.toHasBasis.mem_of_mem trivial
    obtain ⟨r, hrpos, hrsub⟩ := Metric.mem_nhds_iff.mp (hqcont.continuousAt hBn)
    exact ⟨min (1 / 4) (r / 4), by positivity, min_le_left _ _,
      (Metric.ball_subset_ball (by linarith [min_le_right (1 / 4) (r / 4)])).trans hrsub⟩
  choose δ hδpos hδle hδsub using hex_rad
  let rad : ℤ → ℝ := fun m => if 0 ≤ m then δ m.toNat else 1 / 4
  have hrad_pos : ∀ m : ℤ, 0 < rad m := fun m => by
    dsimp [rad]; split_ifs with hm
    · exact hδpos m.toNat
    · positivity
  have hrad_le : ∀ m : ℤ, rad m ≤ 1 / 4 := fun m => by
    dsimp [rad]; split_ifs with hm
    · exact hδle m.toNat
    · exact le_rfl
  let W : Set ℝ := ⋃ m : ℤ, Metric.ball (m : ℝ) (rad m)
  have hWopen : IsOpen W := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hHW : H ⊆ W := fun _ ⟨m, hm⟩ =>
    hm ▸ mem_iUnion.mpr ⟨m, Metric.mem_ball_self (hrad_pos m)⟩
  let U : Set (CollapsedQuotient ℝ H) := q '' W
  have hqU : q ⁻¹' U = W := preimage_image_collapsedQuotientMk_of_subset hHW
  have hUopen : IsOpen U := by change IsOpen (q ⁻¹' U); rwa [hqU]
  obtain ⟨n, -, hnU⟩ := hB.toHasBasis.mem_iff.mp (hUopen.mem_nhds ⟨0, hHW ⟨0, Int.cast_zero⟩, rfl⟩)
  let y : ℝ := (n : ℝ) + δ n
  have hy_ball : y ∈ Metric.ball (n : ℝ) (2 * δ n) := by
    rw [Metric.mem_ball, Real.dist_eq]
    have habs : |y - (n : ℝ)| = δ n := by
      simp only [y, add_sub_cancel_left, abs_of_pos (hδpos n)]
    linarith [hδpos n]
  have hyW : y ∈ W := by rw [← hqU]; exact hnU (hδsub n hy_ball)
  obtain ⟨m, hm⟩ := mem_iUnion.mp hyW
  rw [Metric.mem_ball] at hm
  by_cases hmn : m = (n : ℤ)
  · subst hmn
    have hrad_n : rad (n : ℤ) = δ n := by simp [rad]
    have hdist_yn : dist y ((n : ℤ) : ℝ) = δ n := by
      simp only [y, Real.dist_eq, Int.cast_natCast, add_sub_cancel_left, abs_of_pos (hδpos n)]
    linarith
  · have h1 : 1 ≤ dist ((n : ℤ) : ℝ) (m : ℝ) := Int.pairwise_one_le_dist (Ne.symm hmn)
    have hny : dist ((n : ℤ) : ℝ) y = δ n := by
      rw [dist_comm]
      simp only [y, Real.dist_eq, Int.cast_natCast, add_sub_cancel_left, abs_of_pos (hδpos n)]
    linarith [dist_triangle ((n : ℤ) : ℝ) y (m : ℝ), hδle n, hrad_le m]

/-- The collapsed quotient $\mathbb{R} / \mathbb{Z}$ (with the quotient topology) is not
metrizable; no metric on $\mathbb{R} / \mathbb{Z}$ can induce the quotient topology. -/
theorem not_metrizableSpace_collapsedQuotient_intCastRange :
    ¬ TopologicalSpace.MetrizableSpace (CollapsedQuotient ℝ (Set.range (Int.cast : ℤ → ℝ))) :=
  fun hmet => by
    have hpseudo := hmet.toPseudoMetrizableSpace
    exact not_firstCountableTopology_collapsedQuotient_intCastRange inferInstance

/-! ### Sharp uniform-thickening criterion and compact topology equivalence -/

/-- Sharp characterization of when the $\overline{d}$-metric topology coincides with the quotient
topology on $M / H$ for nonempty closed $H \subseteq M$: equality holds iff every open neighborhood
$W \supseteq H$ contains a uniform metric $\rho$-thickening of $H$. -/
theorem collapsedMetricTopology_eq_quotientTopology_iff {M : Type*} [MetricSpace M] {H : Set M}
    (hH : H.Nonempty) (hHc : IsClosed H) :
    (collapsedMetricSpace hH hHc).toUniformSpace.toTopologicalSpace =
      instTopologicalSpaceQuotient ↔
    ∀ W : Set M, IsOpen W → H ⊆ W → ∃ ρ > 0, Metric.thickening ρ H ⊆ W := by
  let mSpace : MetricSpace (CollapsedQuotient M H) := collapsedMetricSpace hH hHc
  let q : M → CollapsedQuotient M H := collapsedQuotientMk H
  constructor
  · intro heq W hWo hHW
    let U : Set (CollapsedQuotient M H) := q '' W
    have hqU : q ⁻¹' U = W := preimage_image_collapsedQuotientMk_of_subset hHW
    have hUo_quo : IsOpen U := by change IsOpen (q ⁻¹' U); rwa [hqU]
    have hUo_met : @IsOpen (CollapsedQuotient M H)
        mSpace.toUniformSpace.toTopologicalSpace U := heq ▸ hUo_quo
    have ⟨h₀, hh₀⟩ := hH
    rw [@Metric.isOpen_iff _ mSpace.toPseudoMetricSpace] at hUo_met
    obtain ⟨ρ, hρpos, hball⟩ := hUo_met (q h₀) ⟨h₀, hHW hh₀, rfl⟩
    refine ⟨ρ, hρpos, fun y hy => ?_⟩
    rw [Metric.mem_thickening_iff_infDist_lt hH] at hy
    have hqd : collapsedDist H hH (q y) (q h₀) < ρ := by
      rwa [collapsedDist_mk_of_mem_right hH y hh₀]
    have hqyU : q y ∈ U := hball ((@Metric.mem_ball _ mSpace.toPseudoMetricSpace _ _ _).mpr hqd)
    rwa [← hqU]
  · intro hthick
    refine le_antisymm ?_ (quotientTopology_le_collapsedMetricTopology hH hHc)
    intro U hUo_quo
    have hWo : IsOpen (q ⁻¹' U) := hUo_quo
    rw [@Metric.isOpen_iff _ mSpace.toPseudoMetricSpace]
    intro a haU
    induction a using Quotient.inductionOn with
    | h x =>
      by_cases hxH : x ∈ H
      · have hHW : H ⊆ q ⁻¹' U := fun h hh => by
          have hqh : q h = q x := collapsedQuotientMk_eq_iff.mpr (Or.inr ⟨hh, hxH⟩)
          change q h ∈ U; rwa [hqh]
        obtain ⟨ρ, hρpos, hρsub⟩ := hthick (q ⁻¹' U) hWo hHW
        refine ⟨ρ, hρpos, fun b hb => ?_⟩
        induction b using Quotient.inductionOn with
        | h y =>
          rw [@Metric.mem_ball _ mSpace.toPseudoMetricSpace] at hb
          change collapsedDist H hH (q y) (q x) < ρ at hb
          rw [collapsedDist_mk_of_mem_right hH y hxH] at hb
          exact hρsub ((Metric.mem_thickening_iff_infDist_lt hH).mpr hb)
      · obtain ⟨r₁, hr₁pos, hr₁sub⟩ := Metric.isOpen_iff.mp hWo x haU
        have hdHpos : 0 < Metric.infDist x H := (hHc.notMem_iff_infDist_pos hH).mp hxH
        refine ⟨min r₁ (Metric.infDist x H / 2), by positivity, fun b hb => ?_⟩
        induction b using Quotient.inductionOn with
        | h y =>
          rw [@Metric.mem_ball _ mSpace.toPseudoMetricSpace] at hb
          change collapsedDist H hH (q y) (q x) < min r₁ (Metric.infDist x H / 2) at hb
          rw [collapsedDist_mk] at hb
          rcases min_lt_iff.mp hb with hdyx | hsum
          · exact hr₁sub (hdyx.trans_le (min_le_left _ _))
          · linarith [hsum.trans_le (min_le_right _ _), (Metric.infDist_nonneg (x := y) (s := H))]

/-- Repaired topology equivalence: when $H \subseteq M$ is nonempty and compact, the metric
topology induced by $\overline{d}$ on $M / H$ coincides with the quotient topology. -/
theorem collapsedMetricTopology_eq_quotientTopology_of_isCompact {M : Type*} [MetricSpace M]
    {H : Set M} (hH : H.Nonempty) (hHcpt : IsCompact H) :
    (collapsedMetricSpace hH hHcpt.isClosed).toUniformSpace.toTopologicalSpace =
      instTopologicalSpaceQuotient :=
  (collapsedMetricTopology_eq_quotientTopology_iff hH hHcpt.isClosed).mpr
    fun _ hWo hHW => hHcpt.exists_thickening_subset_open hWo hHW

/-- Canonical homeomorphism between `CollapsedQuotient M H` (quotient topology) and
`CollapsedMetricSpace M H` ($\overline{d}$-metric topology) when $H$ is nonempty and compact. -/
noncomputable def collapsedQuotientHomeomorphOfCompact {M : Type*} [MetricSpace M] {H : Set M}
    [hH : Fact H.Nonempty] [hHc : Fact (IsClosed H)] (hHcpt : IsCompact H) :
    CollapsedQuotient M H ≃ₜ CollapsedMetricSpace M H where
  toFun := CollapsedMetricSpace.mk
  invFun := CollapsedMetricSpace.val
  left_inv _ := rfl
  right_inv := fun ⟨_⟩ => rfl
  continuous_toFun := continuous_collapsedMetricSpace_mk
  continuous_invFun := by
    rw [continuous_def]
    intro U hUo
    let mSpace : MetricSpace (CollapsedQuotient M H) := collapsedMetricSpace hH.out hHc.out
    have heq : mSpace.toUniformSpace.toTopologicalSpace = instTopologicalSpaceQuotient :=
      collapsedMetricTopology_eq_quotientTopology_of_isCompact hH.out hHcpt
    have hUo' : @IsOpen (CollapsedQuotient M H) mSpace.toUniformSpace.toTopologicalSpace U :=
      heq ▸ hUo
    rw [@Metric.isOpen_iff _ mSpace.toPseudoMetricSpace] at hUo'
    rw [Metric.isOpen_iff]
    rintro ⟨a⟩ ha
    obtain ⟨ε, hεpos, hball⟩ := hUo' a ha
    exact ⟨ε, hεpos, fun ⟨b⟩ hb => hball hb⟩

/-- Forward application of `collapsedQuotientHomeomorphOfCompact`. -/
@[simp, grind =]
theorem collapsedQuotientHomeomorphOfCompact_apply {M : Type*} [MetricSpace M] {H : Set M}
    [Fact H.Nonempty] [Fact (IsClosed H)] (hHcpt : IsCompact H) (q : CollapsedQuotient M H) :
    collapsedQuotientHomeomorphOfCompact hHcpt q = ⟨q⟩ := rfl

/-- Inverse application of `collapsedQuotientHomeomorphOfCompact`. -/
@[simp, grind =]
theorem collapsedQuotientHomeomorphOfCompact_symm_apply {M : Type*} [MetricSpace M] {H : Set M}
    [Fact H.Nonempty] [Fact (IsClosed H)] (hHcpt : IsCompact H) (q : CollapsedMetricSpace M H) :
    (collapsedQuotientHomeomorphOfCompact hHcpt).symm q = q.val := rfl

/-! ### Concrete benchmark: collapsing $[0, 1] \subseteq \mathbb{R}$ -/

private lemma unitIcc_nonempty : (Set.Icc (0 : ℝ) 1).Nonempty :=
  Set.nonempty_Icc.mpr zero_le_one

private lemma infDist_neg_one_unitIcc : Metric.infDist (-1 : ℝ) (Set.Icc (0 : ℝ) 1) = 1 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine le_antisymm ((Metric.infDist_le_dist_of_mem h0).trans (by norm_num [Real.dist_eq])) ?_
  rw [Metric.le_infDist unitIcc_nonempty]
  rintro z ⟨hz0, -⟩; rw [Real.dist_eq]
  linarith [le_abs_self (z - -1), abs_sub_comm (-1 : ℝ) z]

private lemma infDist_two_unitIcc : Metric.infDist (2 : ℝ) (Set.Icc (0 : ℝ) 1) = 1 := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine le_antisymm ((Metric.infDist_le_dist_of_mem h1).trans (by norm_num [Real.dist_eq])) ?_
  rw [Metric.le_infDist unitIcc_nonempty]
  rintro z ⟨-, hz1⟩; rw [Real.dist_eq]; linarith [le_abs_self (2 - z)]

/-- Concrete benchmark on $M = \mathbb{R}$ and $H = [0, 1]$: $H$ is nonempty and compact, distinct
points $0 \ne 1$ are identified in $\mathbb{R} / [0, 1]$, the quotient and $\overline{d}$-metric
topologies coincide, and $\overline{d}([-1], [2]) = 2$ strictly improves on $d(-1, 2) = 3$. -/
theorem unitIcc_collapsedQuotient_benchmark :
    (Set.Icc (0 : ℝ) 1).Nonempty ∧ IsCompact (Set.Icc (0 : ℝ) 1) ∧
    (collapsedQuotientMk (Set.Icc (0 : ℝ) 1) 0 =
      collapsedQuotientMk (Set.Icc (0 : ℝ) 1) 1 ∧ (0 : ℝ) ≠ 1) ∧
    ((collapsedMetricSpace (Set.nonempty_Icc.mpr (zero_le_one (α := ℝ)))
        isCompact_Icc.isClosed).toUniformSpace.toTopologicalSpace =
      instTopologicalSpaceQuotient) ∧
    (collapsedDist (Set.Icc (0 : ℝ) 1) (Set.nonempty_Icc.mpr (zero_le_one (α := ℝ)))
        (collapsedQuotientMk (Set.Icc (0 : ℝ) 1) (-1))
        (collapsedQuotientMk (Set.Icc (0 : ℝ) 1) 2) = 2 ∧ dist (-1 : ℝ) 2 = 3) := by
  refine ⟨unitIcc_nonempty, isCompact_Icc,
    ⟨collapsedQuotientMk_eq_iff.mpr (Or.inr ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩),
      zero_ne_one⟩,
    collapsedMetricTopology_eq_quotientTopology_of_isCompact
      (Set.nonempty_Icc.mpr zero_le_one) isCompact_Icc, ?_⟩
  have hd : dist (-1 : ℝ) 2 = 3 := by norm_num [Real.dist_eq]
  refine ⟨?_, hd⟩
  rw [collapsedDist_mk, hd, infDist_neg_one_unitIcc, infDist_two_unitIcc]; norm_num

/-- Concrete instantiation of `CollapsedMetricSpace ℝ [0, 1]` verifying the homeomorphism
`CollapsedQuotient ℝ [0, 1] ≃ₜ CollapsedMetricSpace ℝ [0, 1]` and the shortcut distance
`dist (mkQuot (-1)) (mkQuot 2) = 2`. -/
theorem unitIcc_collapsedMetricSpace_benchmark :
    ∃ (_ : Fact ((Set.Icc (0 : ℝ) 1).Nonempty)) (_ : Fact (IsClosed (Set.Icc (0 : ℝ) 1))),
      Nonempty (CollapsedQuotient ℝ (Set.Icc (0 : ℝ) 1) ≃ₜ
        CollapsedMetricSpace ℝ (Set.Icc (0 : ℝ) 1)) ∧
      dist (CollapsedMetricSpace.mkQuot (H := Set.Icc (0 : ℝ) 1) (-1 : ℝ))
        (CollapsedMetricSpace.mkQuot (H := Set.Icc (0 : ℝ) 1) (2 : ℝ)) = 2 := by
  have : Fact ((Set.Icc (0 : ℝ) 1).Nonempty) := ⟨unitIcc_nonempty⟩
  have : Fact (IsClosed (Set.Icc (0 : ℝ) 1)) := ⟨isClosed_Icc⟩
  refine ⟨inferInstance, inferInstance, ⟨collapsedQuotientHomeomorphOfCompact isCompact_Icc⟩, ?_⟩
  have hd : dist (-1 : ℝ) 2 = 3 := by norm_num [Real.dist_eq]
  rw [CollapsedMetricSpace.dist_mkQuot, hd, infDist_neg_one_unitIcc, infDist_two_unitIcc]; norm_num

end Papers.arxiv_2510_10080
