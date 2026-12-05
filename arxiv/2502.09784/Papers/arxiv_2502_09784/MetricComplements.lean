module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
"On the Constructive Theory of Jordan Curves", arXiv:2502.09784 (v1),
https://arxiv.org/abs/2502.09784. Original paper copyright (c) 14 February 2025
Douglas S. Bridges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Planar Line Segments, Located Sets, Well-Containedness, and Metric Complements

This module formalizes the metric-space, planar-segment, and compact-interval preliminaries from
Section 2 of Douglas S. Bridges, *On the Constructive Theory of Jordan Curves*
(`arXiv:2502.09784v1`), proved in Lean with standard Lean axioms on canonical `Mathlib` metric,
real, and complex carriers.

## Main declarations

- **Planar line segments**: `iocSegment`, `icoSegment`, `segment_eq_image_Icc`,
  `openSegment_eq_image_Ioo`, endpoint membership/non-membership, inclusion, symmetry, difference,
  and convexity lemmas.
- **Located sets, well-containedness, and metric complements**: `IsLocated`, `WellContained`,
  `cthickening_eq_setOf_infDist_le`, `wellContained_iff_exists_infDist_le_subset`,
  `wellContained_of_isCompact_isOpen`, `isCompact_cthickening_of_isBounded`,
  `isCompact_cthickening_of_totallyBounded`, `isCompact_cthickening_of_isCompact`, `metricCompl`,
  and Bishop's Lemma (`exists_mem_imp_infDist_pos`).
- **Compact subsets of real intervals**: `exists_pos_subset_Icc_sub_of_isCompact_subset_Ico`,
  `exists_pos_subset_Icc_add_of_isCompact_subset_Ioc`, `wellContained_Ioo_of_isCompact`, and
  `wellContained_Ioo_Icc`.

## Source correspondence

- Section 2 (`main.tex`, lines 152–200, 393–404): planar segments,
  located sets, closed thickenings and well-containedness, metric complements, and Bishop's Lemma.
- Section 2, `\label{nov12l-1}` (lines 234–258): compact subsets of real intervals
  (`exists_pos_subset_Icc_sub_of_isCompact_subset_Ico`,
  `exists_pos_subset_Icc_add_of_isCompact_subset_Ioc`, `wellContained_Ioo_of_isCompact`,
  `wellContained_Ioo_Icc`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09784

/-! ### 1. Planar line segments in `ℂ` -/

/-- The half-open line segment $(z, z'] = \{(1 - t) z + t z' : 0 < t \le 1\}$ in $\mathbb{C}$. -/
def iocSegment (z z' : ℂ) : Set ℂ :=
  (fun t : ℝ ↦ (1 - t) • z + t • z') '' Set.Ioc 0 1

/-- The half-open line segment $[z, z') = \{(1 - t) z + t z' : 0 \le t < 1\}$ in $\mathbb{C}$. -/
def icoSegment (z z' : ℂ) : Set ℂ :=
  (fun t : ℝ ↦ (1 - t) • z + t • z') '' Set.Ico 0 1

theorem iocSegment_def (z z' : ℂ) :
    iocSegment z z' = (fun t : ℝ ↦ (1 - t) • z + t • z') '' Set.Ioc 0 1 := by rfl

theorem icoSegment_def (z z' : ℂ) :
    icoSegment z z' = (fun t : ℝ ↦ (1 - t) • z + t • z') '' Set.Ico 0 1 := by rfl

@[simp, grind =]
theorem mem_iocSegment_iff {z z' w : ℂ} :
    w ∈ iocSegment z z' ↔ ∃ t ∈ Set.Ioc (0 : ℝ) 1, (1 - t) • z + t • z' = w := by rfl

@[simp, grind =]
theorem mem_icoSegment_iff {z z' w : ℂ} :
    w ∈ icoSegment z z' ↔ ∃ t ∈ Set.Ico (0 : ℝ) 1, (1 - t) • z + t • z' = w := by rfl

/-- Parametric interval characterization of the closed planar segment $[z, z']$ in
$\mathbb{C}$. -/
theorem segment_eq_image_Icc (z z' : ℂ) :
    segment ℝ z z' = (fun t : ℝ ↦ (1 - t) • z + t • z') '' Set.Icc 0 1 :=
  segment_eq_image ℝ z z'

/-- Parametric interval characterization of the open planar segment $(z, z')$ in $\mathbb{C}$. -/
theorem openSegment_eq_image_Ioo (z z' : ℂ) :
    openSegment ℝ z z' = (fun t : ℝ ↦ (1 - t) • z + t • z') '' Set.Ioo 0 1 :=
  openSegment_eq_image ℝ z z'

/-- The right endpoint $z'$ belongs to $(z, z']$. -/
theorem right_mem_iocSegment (z z' : ℂ) : z' ∈ iocSegment z z' :=
  ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp⟩

/-- The left endpoint $z$ belongs to $[z, z')$. -/
theorem left_mem_icoSegment (z z' : ℂ) : z ∈ icoSegment z z' :=
  ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp⟩

/-- When $z \ne z'$, the left endpoint $z$ does not belong to $(z, z']$. -/
theorem left_notMem_iocSegment {z z' : ℂ} (h : z ≠ z') : z ∉ iocSegment z z' := by
  rintro ⟨t, ⟨ht₀, -⟩, htz⟩
  have hsub : t • (z' - z) = 0 := by
    calc
      t • (z' - z) = ((1 - t) • z + t • z') - z := by
        simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      _ = 0 := sub_eq_zero.mpr htz
  rcases smul_eq_zero.mp hsub with rfl | hz
  · exact lt_irrefl 0 ht₀
  · exact h (sub_eq_zero.mp hz).symm

/-- When $z \ne z'$, the right endpoint $z'$ does not belong to $[z, z')$. -/
theorem right_notMem_icoSegment {z z' : ℂ} (h : z ≠ z') : z' ∉ icoSegment z z' := by
  rintro ⟨t, ⟨-, ht₁⟩, htz⟩
  have hsub : (1 - t) • (z - z') = 0 := by
    calc
      (1 - t) • (z - z') = ((1 - t) • z + t • z') - z' := by
        simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      _ = 0 := sub_eq_zero.mpr htz
  rcases smul_eq_zero.mp hsub with ht | hz
  · linarith
  · exact h (sub_eq_zero.mp hz)

/-- The half-open segment $(z, z']$ is contained in the closed segment $[z, z']$. -/
theorem iocSegment_subset_segment (z z' : ℂ) : iocSegment z z' ⊆ segment ℝ z z' := by
  rw [iocSegment_def, segment_eq_image_Icc]
  exact Set.image_mono Set.Ioc_subset_Icc_self

/-- The half-open segment $[z, z')$ is contained in the closed segment $[z, z']$. -/
theorem icoSegment_subset_segment (z z' : ℂ) : icoSegment z z' ⊆ segment ℝ z z' := by
  rw [icoSegment_def, segment_eq_image_Icc]
  exact Set.image_mono Set.Ico_subset_Icc_self

/-- The open segment $(z, z')$ is contained in $(z, z']$. -/
theorem openSegment_subset_iocSegment (z z' : ℂ) : openSegment ℝ z z' ⊆ iocSegment z z' := by
  rw [openSegment_eq_image_Ioo, iocSegment_def]
  exact Set.image_mono Set.Ioo_subset_Ioc_self

/-- The open segment $(z, z')$ is contained in $[z, z')$. -/
theorem openSegment_subset_icoSegment (z z' : ℂ) : openSegment ℝ z z' ⊆ icoSegment z z' := by
  rw [openSegment_eq_image_Ioo, icoSegment_def]
  exact Set.image_mono Set.Ioo_subset_Ico_self

/-- Reversing the endpoints swaps $(z, z']$ and $[z', z)$. -/
theorem iocSegment_symm_eq_icoSegment (z z' : ℂ) : iocSegment z z' = icoSegment z' z := by
  ext w
  simp only [mem_iocSegment_iff, mem_icoSegment_iff, Set.mem_Ioc, Set.mem_Ico]
  constructor <;> rintro ⟨t, ⟨ht₀, ht₁⟩, rfl⟩ <;>
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, by rw [sub_sub_cancel, add_comm]⟩

/-- For distinct endpoints $z \ne z'$, $(z, z'] = [z, z'] \setminus \{z\}$. -/
theorem iocSegment_eq_segment_diff_left {z z' : ℂ} (h : z ≠ z') :
    iocSegment z z' = segment ℝ z z' \ {z} := by
  ext w
  refine ⟨fun hw ↦ ⟨iocSegment_subset_segment z z' hw,
    fun hwz ↦ left_notMem_iocSegment h (hwz ▸ hw)⟩, ?_⟩
  rintro ⟨hw, hwz⟩
  rw [segment_eq_image_Icc] at hw
  rcases hw with ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
  rcases ht₀.eq_or_lt with rfl | ht₀_pos
  · simp at hwz
  · exact ⟨t, ⟨ht₀_pos, ht₁⟩, rfl⟩

/-- For distinct endpoints $z \ne z'$, $[z, z') = [z, z'] \setminus \{z'\}$. -/
theorem icoSegment_eq_segment_diff_right {z z' : ℂ} (h : z ≠ z') :
    icoSegment z z' = segment ℝ z z' \ {z'} := by
  rw [← iocSegment_symm_eq_icoSegment, iocSegment_eq_segment_diff_left h.symm, segment_symm]

/-- The half-open segment $(z, z']$ is convex over $\mathbb{R}$. -/
theorem convex_iocSegment (z z' : ℂ) : Convex ℝ (iocSegment z z') := by
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
  refine ⟨a * t₁ + b * t₂, convex_Ioc 0 1 ht₁ ht₂ ha hb hab, ?_⟩
  have habC : (a : ℂ) + b = 1 := by exact_mod_cast hab
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_one]
  linear_combination -z * habC

/-- The half-open segment $[z, z')$ is convex over $\mathbb{R}$. -/
theorem convex_icoSegment (z z' : ℂ) : Convex ℝ (icoSegment z z') := by
  rw [← iocSegment_symm_eq_icoSegment]
  exact convex_iocSegment z' z

/-! ### 2. Located subsets, well-containedness, metric complements, and Bishop's Lemma -/

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset $A$ of a pseudometric space $X$ is **located** if $A$ is nonempty and, for every
$x \in X$, $\{d(x, a) : a \in A\}$ admits a greatest lower bound in $\mathbb{R}$. -/
def IsLocated (A : Set X) : Prop :=
  A.Nonempty ∧ ∀ x : X, ∃ d : ℝ, IsGLB ((dist x) '' A) d

theorem isLocated_def (A : Set X) :
    IsLocated A ↔ A.Nonempty ∧ ∀ x : X, ∃ d : ℝ, IsGLB ((dist x) '' A) d := by rfl

@[simp, grind =]
theorem isLocated_iff {A : Set X} :
    IsLocated A ↔ A.Nonempty ∧ ∀ x : X, ∃ d : ℝ, IsGLB ((dist x) '' A) d := by rfl

/-- Every located subset is nonempty. -/
theorem IsLocated.nonempty {A : Set X} (h : IsLocated A) : A.Nonempty := h.1

/-- For a located subset $A$, `Metric.infDist x A` is the greatest lower bound of
$\{d(x, a) : a \in A\}$. -/
theorem IsLocated.isGLB_infDist {A : Set X} (h : IsLocated A) (x : X) :
    IsGLB ((dist x) '' A) (Metric.infDist x A) :=
  Metric.isGLB_infDist h.nonempty

/-- Every nonempty subset of a pseudometric space is located under standard Lean axioms. -/
theorem IsLocated.of_nonempty {A : Set X} (h : A.Nonempty) : IsLocated A :=
  ⟨h, fun x ↦ ⟨Metric.infDist x A, Metric.isGLB_infDist h⟩⟩

/-- Every nonempty compact subset of a pseudometric space is located. -/
theorem isLocated_of_isCompact {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) :
    IsLocated K := by
  refine ⟨hne, fun x ↦ ?_⟩
  obtain ⟨y, hyK, hy⟩ := hK.exists_isMinOn hne (continuous_const.dist continuous_id).continuousOn
  refine ⟨dist x y, ⟨?_, fun b hb ↦ hb ⟨y, hyK, rfl⟩⟩⟩
  rintro _ ⟨z, hzK, rfl⟩
  exact isMinOn_iff.mp hy z hzK

/-- A subset $K$ is **well-contained** in $U$ ($K \subset\subset U$) if
$\mathrm{cthickening}\ r\ K \subseteq U$ for some $r > 0$. -/
def WellContained (K U : Set X) : Prop :=
  ∃ r > 0, Metric.cthickening r K ⊆ U

theorem wellContained_def (K U : Set X) :
    WellContained K U ↔ ∃ r > 0, Metric.cthickening r K ⊆ U := by rfl

@[grind =]
theorem wellContained_iff {K U : Set X} :
    WellContained K U ↔ ∃ r > 0, Metric.cthickening r K ⊆ U := by rfl

/-- For nonempty $K$ and $r \ge 0$, `Metric.cthickening r K` equals
$\{z \in X : \mathrm{infDist}\ z\ K \le r\}$. -/
theorem cthickening_eq_setOf_infDist_le {K : Set X} (hK : K.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    Metric.cthickening r K = {z : X | Metric.infDist z K ≤ r} := by
  ext z
  rw [Metric.mem_cthickening_iff, Set.mem_ofPred_eq, Metric.infDist]
  exact ⟨ENNReal.toReal_le_of_le_ofReal hr,
    (ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top hK) hr).mpr⟩

/-- For nonempty $K$, $K \subset\subset U$ holds iff
$\{z : \mathrm{infDist}\ z\ K \le r\} \subseteq U$ for some $r > 0$. -/
theorem wellContained_iff_exists_infDist_le_subset {K U : Set X} (hK : K.Nonempty) :
    WellContained K U ↔ ∃ r > 0, {z : X | Metric.infDist z K ≤ r} ⊆ U := by
  rw [wellContained_iff]
  refine exists_congr fun r ↦ and_congr_right fun hr ↦ ?_
  rw [cthickening_eq_setOf_infDist_le hK hr.le]

/-- If $K \subset\subset U$, then $K \subseteq U$. -/
theorem WellContained.subset {K U : Set X} (h : WellContained K U) : K ⊆ U := by
  obtain ⟨r, -, hr⟩ := h
  exact (Metric.self_subset_cthickening K).trans hr

/-- Antitonicity of `WellContained` in its first argument. -/
theorem WellContained.mono_left {K₁ K₂ U : Set X} (h : WellContained K₂ U) (hK : K₁ ⊆ K₂) :
    WellContained K₁ U := by
  obtain ⟨r, hr, hsub⟩ := h
  exact ⟨r, hr, (Metric.cthickening_subset_of_subset r hK).trans hsub⟩

/-- Monotonicity of `WellContained` in its second argument. -/
theorem WellContained.mono_right {K U₁ U₂ : Set X} (h : WellContained K U₁) (hU : U₁ ⊆ U₂) :
    WellContained K U₂ := by
  obtain ⟨r, hr, hsub⟩ := h
  exact ⟨r, hr, hsub.trans hU⟩

/-- Every compact subset of an open set in a pseudometric space is well-contained in it. -/
theorem wellContained_of_isCompact_isOpen {K U : Set X} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) : WellContained K U :=
  hK.exists_cthickening_subset_open hU hKU

/-- In a proper pseudometric space, every closed thickening of a bounded set is compact. -/
theorem isCompact_cthickening_of_isBounded [ProperSpace X] {K : Set X}
    (hK : Bornology.IsBounded K) (r : ℝ) : IsCompact (Metric.cthickening r K) :=
  Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening hK.cthickening

/-- In a proper pseudometric space, every closed thickening of a totally bounded set is
compact. -/
theorem isCompact_cthickening_of_totallyBounded [ProperSpace X] {K : Set X}
    (hK : TotallyBounded K) (r : ℝ) : IsCompact (Metric.cthickening r K) :=
  isCompact_cthickening_of_isBounded hK.isBounded r

/-- In a proper pseudometric space, every closed thickening of a compact set is compact. -/
theorem isCompact_cthickening_of_isCompact [ProperSpace X] {K : Set X}
    (hK : IsCompact K) (r : ℝ) : IsCompact (Metric.cthickening r K) :=
  isCompact_cthickening_of_isBounded hK.isBounded r

/-- The **metric complement** $-S = \{z \in X : 0 < \mathrm{infEDist}\ z\ S\}$ of
$S \subseteq X$. -/
def metricCompl (S : Set X) : Set X :=
  {z : X | 0 < Metric.infEDist z S}

theorem metricCompl_def (S : Set X) :
    metricCompl S = {z : X | 0 < Metric.infEDist z S} := by rfl

@[simp, grind =]
theorem mem_metricCompl_iff {S : Set X} {z : X} :
    z ∈ metricCompl S ↔ 0 < Metric.infEDist z S := by rfl

/-- The metric complement of $S$ equals `(closure S)ᶜ`. -/
theorem metricCompl_eq_compl_closure (S : Set X) :
    metricCompl S = (closure S)ᶜ := by
  ext z
  exact Metric.infEDist_pos_iff_notMem_closure

/-- Membership in `metricCompl S` is equivalent to non-membership in `closure S`. -/
theorem mem_metricCompl_iff_notMem_closure {S : Set X} {z : X} :
    z ∈ metricCompl S ↔ z ∉ closure S :=
  Metric.infEDist_pos_iff_notMem_closure

/-- For nonempty $S$, $z \in \mathrm{metricCompl}\ S$ iff $0 < \mathrm{infDist}\ z\ S$. -/
theorem mem_metricCompl_iff_infDist_pos {S : Set X} (hS : S.Nonempty) {z : X} :
    z ∈ metricCompl S ↔ 0 < Metric.infDist z S := by
  rw [mem_metricCompl_iff_notMem_closure, Metric.infDist_pos_iff_notMem_closure hS]

/-- The metric complement of any subset is open. -/
theorem isOpen_metricCompl (S : Set X) : IsOpen (metricCompl S) := by
  rw [metricCompl_eq_compl_closure]
  exact isClosed_closure.isOpen_compl

/-- Every subset is disjoint from its metric complement. -/
theorem disjoint_self_metricCompl (S : Set X) : Disjoint S (metricCompl S) := by
  rw [metricCompl_eq_compl_closure]
  exact disjoint_compl_right.mono_left subset_closure

@[simp]
theorem metricCompl_closure (S : Set X) : metricCompl (closure S) = metricCompl S := by
  ext z
  simp [Metric.infEDist_closure]

@[simp]
theorem metricCompl_empty : metricCompl (∅ : Set X) = Set.univ := by
  ext z
  simp

/-- Antitonicity of `metricCompl` under set inclusion. -/
theorem metricCompl_anti {S T : Set X} (h : S ⊆ T) : metricCompl T ⊆ metricCompl S :=
  fun _ hz ↦ lt_of_lt_of_le hz (Metric.infEDist_anti h)

/-- The metric complement of a union is the intersection of the metric complements. -/
theorem metricCompl_union (S T : Set X) :
    metricCompl (S ∪ T) = metricCompl S ∩ metricCompl T := by
  ext z
  simp [Metric.infEDist_union]

end PseudoMetricSpace

section MetricSpace

/-- **Bishop's Lemma**: if $A$ is a complete, located subset of a metric space $X$, then for every
$x \in X$ there exists $a \in A$ such that $x \ne a$ implies $0 < \mathrm{infDist}\ x\ A$. -/
theorem exists_mem_imp_infDist_pos {X : Type*} [MetricSpace X] {A : Set X}
    (hcomp : IsComplete A) (hloc : IsLocated A) (x : X) :
    ∃ a ∈ A, x ≠ a → 0 < Metric.infDist x A := by
  classical
  by_cases hx : x ∈ A
  · exact ⟨x, hx, fun hne ↦ absurd rfl hne⟩
  · obtain ⟨a₀, ha₀⟩ := hloc.nonempty
    exact ⟨a₀, ha₀, fun _ ↦ (hcomp.isClosed.notMem_iff_infDist_pos ⟨a₀, ha₀⟩).mp hx⟩

end MetricSpace

/-! ### 3. Compact subsets of real intervals -/

/-- Every compact subset $K \subseteq [a, b)$ in $\mathbb{R}$ is contained in $[a, b - r]$ for
some $r > 0$. -/
theorem exists_pos_subset_Icc_sub_of_isCompact_subset_Ico {a b : ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hsub : K ⊆ Set.Ico a b) :
    ∃ r > 0, K ⊆ Set.Icc a (b - r) := by
  classical
  by_cases hne : K.Nonempty
  · have hb : b ∉ K := fun hbK ↦ lt_irrefl b (hsub hbK).2
    have hr : 0 < Metric.infDist b K := (hK.isClosed.notMem_iff_infDist_pos hne).mp hb
    refine ⟨Metric.infDist b K, hr, fun x hx ↦ ⟨(hsub hx).1, ?_⟩⟩
    have hdist : Metric.infDist b K ≤ |b - x| := by
      simpa only [Real.dist_eq] using Metric.infDist_le_dist_of_mem (x := b) hx
    rw [abs_of_nonneg (sub_nonneg.mpr (hsub hx).2.le)] at hdist
    linarith
  · exact ⟨1, zero_lt_one, by simp [Set.not_nonempty_iff_eq_empty.mp hne]⟩

/-- Every compact subset $K \subseteq (a, b]$ in $\mathbb{R}$ is contained in $[a + r, b]$ for
some $r > 0$. -/
theorem exists_pos_subset_Icc_add_of_isCompact_subset_Ioc {a b : ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hsub : K ⊆ Set.Ioc a b) :
    ∃ r > 0, K ⊆ Set.Icc (a + r) b := by
  classical
  by_cases hne : K.Nonempty
  · have ha : a ∉ K := fun haK ↦ lt_irrefl a (hsub haK).1
    have hr : 0 < Metric.infDist a K := (hK.isClosed.notMem_iff_infDist_pos hne).mp ha
    refine ⟨Metric.infDist a K, hr, fun x hx ↦ ⟨?_, (hsub hx).2⟩⟩
    have hdist : Metric.infDist a K ≤ |a - x| := by
      simpa only [Real.dist_eq] using Metric.infDist_le_dist_of_mem (x := a) hx
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsub hx).1.le)] at hdist
    linarith
  · exact ⟨1, zero_lt_one, by simp [Set.not_nonempty_iff_eq_empty.mp hne]⟩

/-- Every compact subset $K \subseteq (a, b)$ in $\mathbb{R}$ is well-contained in $(a, b)$. -/
theorem wellContained_Ioo_of_isCompact {a b : ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hsub : K ⊆ Set.Ioo a b) :
    WellContained K (Set.Ioo a b) := by
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    exists_pos_subset_Icc_add_of_isCompact_subset_Ioc hK (hsub.trans Set.Ioo_subset_Ioc_self)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
    exists_pos_subset_Icc_sub_of_isCompact_subset_Ico hK (hsub.trans Set.Ioo_subset_Ico_self)
  have hr_pos : 0 < min r₁ r₂ / 2 := half_pos (lt_min hr₁_pos hr₂_pos)
  refine ⟨min r₁ r₂ / 2, hr_pos, ?_⟩
  rw [hK.cthickening_eq_biUnion_closedBall hr_pos.le]
  rintro x hx
  rcases Set.mem_iUnion₂.mp hx with ⟨y, hyK, hxy⟩
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hxy
  have hy₁ : a + r₁ ≤ y := (hr₁ hyK).1
  have hy₂ : y ≤ b - r₂ := (hr₂ hyK).2
  exact ⟨by linarith [min_le_left r₁ r₂], by linarith [min_le_right r₁ r₂]⟩

/-- Every nonempty compact subinterval $[c, d] \subseteq (a, b)$ in $\mathbb{R}$
($a < c \le d < b$) is well-contained in $(a, b)$. -/
theorem wellContained_Ioo_Icc {a b c d : ℝ} (hac : a < c) (hcd : c ≤ d) (hdb : d < b) :
    WellContained (Set.Icc c d) (Set.Ioo a b) := by
  have hne : (Set.Icc c d).Nonempty := Set.nonempty_Icc.mpr hcd
  rw [wellContained_iff_exists_infDist_le_subset hne]
  have hr : 0 < min (c - a) (b - d) / 2 := half_pos (lt_min (sub_pos.mpr hac) (sub_pos.mpr hdb))
  refine ⟨min (c - a) (b - d) / 2, hr, fun x hx ↦ ?_⟩
  obtain ⟨y, ⟨hcy, hyd⟩, hy⟩ := isCompact_Icc.exists_infDist_eq_dist hne x
  have hxy : |x - y| ≤ min (c - a) (b - d) / 2 := by
    simpa only [Set.mem_ofPred_eq, hy, Real.dist_eq] using hx
  rw [abs_le] at hxy
  exact ⟨by linarith [min_le_left (c - a) (b - d)], by linarith [min_le_right (c - a) (b - d)]⟩

end Papers.arxiv_2502_09784

end

end
