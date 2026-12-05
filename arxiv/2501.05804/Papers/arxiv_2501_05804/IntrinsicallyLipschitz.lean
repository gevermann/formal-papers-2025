module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato,
"Hamilton-Jacobi equations involving a Caputo time-fractional derivative",
arXiv:2501.05804 (v1), https://arxiv.org/abs/2501.05804.
Original paper copyright (c) 2025 Daniela Di Donato, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2501.05804/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Intrinsically Lipschitz Sections and Universal Fiber Bounds

This module formalizes the foundational theory of sections and intrinsically Lipschitz sections of
open quotient maps from `arXiv:2501.05804v1`, together with the universal fiber-distance bound on
compact base spaces, Euclidean coordinate-maximum profiles, closest fiber points, and sublinear
sections used in the intrinsic Hopf–Lax representation and Hamilton–Jacobi subsolution theory.

## Main declarations

* **Sections and intrinsically Lipschitz sections**: `IsSectionOf` (`isSectionOf_def`,
  `isSectionOf_iff`, `.comp_eq_id`, `.apply`, `.mem_preimage_self`, `.preimage_singleton_nonempty`,
  `.surjective`, `.injective`, `.infDist_le_dist`, `.infDist_self_eq_zero`,
  `.antilipschitzWith_of_submetry`) and `IsIntrinsicallyLipschitzSection`
  (`isIntrinsicallyLipschitzSection_def`, `isIntrinsicallyLipschitzSection_iff`, `.one_le`,
  `.nonneg`, `.pos`, `.isSectionOf`, `.dist_le_mul_infDist`, `.mono`, `.dist_le_of_mem_preimage`,
  `.antilipschitzWith_of_submetry`, `.lipschitzWith_of_submetry`,
  `.of_lipschitzWith_of_submetry`, `isIntrinsicallyLipschitzSection_iff_bilipschitz_of_submetry`).
* **Universal fiber-distance bound on compact spaces**: `intrinsicSectionBound`
  (`intrinsicSectionBound_def`, `bddAbove_range_infDist_of_isSectionOf`,
  `infDist_le_intrinsicSectionBound`, `intrinsicSectionBound_nonneg`,
  `intrinsicSectionBound_le_iff`, `infDist_preimage_le_dist_add_infDist`,
  `sq_infDist_sub_sq_infDist_le`, `half_sq_infDist_sub_half_sq_infDist_le`).
* **Euclidean coordinate maxima, closest fiber points, and sublinear sections**: `maxCoord`
  (`maxCoord_def`, `ofLp_le_maxCoord`, `maxCoord_le_iff`, `exists_ofLp_eq_maxCoord`,
  `abs_maxCoord_sub_maxCoord_le_norm`, `lipschitzWith_maxCoord`, `continuous_maxCoord`,
  `maxCoord_fin_one`, `maxCoord_const`), `sectionMaxCoord` (`sectionMaxCoord_def`,
  `sectionMaxCoord_apply`, `Continuous.sectionMaxCoord`, `abs_sectionMaxCoord_sub_le_norm`,
  `IsIntrinsicallyLipschitzSection.abs_sectionMaxCoord_sub_le_mul_infDist`,
  `IsIntrinsicallyLipschitzSection.neg_mul_infDist_le_sectionMaxCoord_sub`),
  `exists_mem_preimage_dist_eq_infDist`, `IsSectionOf.exists_mem_preimage_dist_eq_infDist`,
  `closestFiberPoint` (`closestFiberPoint_mem`, `dist_closestFiberPoint`,
  `norm_sub_closestFiberPoint`), and `IsSublinearSection`
  (`isSublinearSection_def`, `isSublinearSection_iff`, `.norm_sub_le`, `.norm_inv_smul_sub_le`,
  `isSublinearSection_subtypeVal`, `isSublinearSection_linearMap_comp`,
  `isSublinearSection_continuousLinearMap_comp`).

## Source correspondence

* `main.tex` (`arXiv:2501.05804v1`, Section 2.1
  `\label{Intrinsically   Lipschitz  sections.21}` and preliminaries for Sections 2.3 and 3):
  * Definition 2.1 (`\label{def_ILS}`, lines 208–219): Mathlib's `IsOpenQuotientMap`,
    `IsSectionOf`, `IsIntrinsicallyLipschitzSection`.
  * Universal fiber-distance bound Eq. (4) (`\label{costuniversale}`, lines 221–223) and quadratic
    difference estimate (lines 292–296): `intrinsicSectionBound`,
    `bddAbove_range_infDist_of_isSectionOf`, `infDist_le_intrinsicSectionBound`,
    `sq_infDist_sub_sq_infDist_le`, `half_sq_infDist_sub_half_sq_infDist_le`.
  * Submetry remark (line 225):
    `isIntrinsicallyLipschitzSection_iff_bilipschitz_of_submetry`.
  * Euclidean coordinate-maximum, closest fiber points, and sublinear sections
    (lines 194–195, 274–277, 342–349, 402, 453): `maxCoord`, `sectionMaxCoord`,
    `IsIntrinsicallyLipschitzSection.abs_sectionMaxCoord_sub_le_mul_infDist`,
    `exists_mem_preimage_dist_eq_infDist`, `closestFiberPoint`, `IsSublinearSection`.
-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_05804

/-! ### Part 1: Sections and intrinsically Lipschitz sections -/

section SectionOf

variable {X Y : Type*}

/-- A map `φ : Y → X` is a section (right inverse) of `π : X → Y` if `π (φ y) = y` for every
`y : Y`. -/
def IsSectionOf (π : X → Y) (φ : Y → X) : Prop :=
  ∀ y, π (φ y) = y

/-- Unfolding identity for `IsSectionOf`. -/
theorem isSectionOf_def (π : X → Y) (φ : Y → X) :
    IsSectionOf π φ = ∀ y, π (φ y) = y := rfl

/-- Pointwise characterization of `IsSectionOf`. -/
@[simp, grind =]
theorem isSectionOf_iff {π : X → Y} {φ : Y → X} :
    IsSectionOf π φ ↔ ∀ y, π (φ y) = y := Iff.rfl

/-- A map `φ` is a section of `π` if and only if `π ∘ φ = id`. -/
theorem IsSectionOf.comp_eq_id {π : X → Y} {φ : Y → X} :
    IsSectionOf π φ ↔ π ∘ φ = id := funext_iff.symm

/-- Pointwise evaluation `π (φ y) = y` for a section `φ` of `π`. -/
theorem IsSectionOf.apply {π : X → Y} {φ : Y → X} (h : IsSectionOf π φ) (y : Y) :
    π (φ y) = y := h y

/-- For a section `φ` of `π`, `φ y` lies in the fiber `π ⁻¹' {y}`. -/
theorem IsSectionOf.mem_preimage_self {π : X → Y} {φ : Y → X} (h : IsSectionOf π φ) (y : Y) :
    φ y ∈ π ⁻¹' {y} := h y

/-- Every fiber `π ⁻¹' {y}` is nonempty whenever `π` admits a section `φ`. -/
theorem IsSectionOf.preimage_singleton_nonempty {π : X → Y} {φ : Y → X}
    (h : IsSectionOf π φ) (y : Y) : (π ⁻¹' {y}).Nonempty :=
  ⟨φ y, h.mem_preimage_self y⟩

/-- A map admitting a section is surjective. -/
theorem IsSectionOf.surjective {π : X → Y} {φ : Y → X} (h : IsSectionOf π φ) :
    Function.Surjective π := fun y ↦ ⟨φ y, h y⟩

/-- Every section `φ` of `π` is injective. -/
theorem IsSectionOf.injective {π : X → Y} {φ : Y → X} (h : IsSectionOf π φ) :
    Function.Injective φ := Function.LeftInverse.injective h

/-- The distance from any `x : X` to the fiber `π ⁻¹' {y}` is bounded above by `dist x (φ y)` for
any section `φ` of `π`. -/
theorem IsSectionOf.infDist_le_dist [PseudoMetricSpace X] {π : X → Y} {φ : Y → X}
    (h : IsSectionOf π φ) (x : X) (y : Y) :
    Metric.infDist x (π ⁻¹' {y}) ≤ dist x (φ y) :=
  Metric.infDist_le_dist_of_mem (h.mem_preimage_self y)

/-- For a section `φ` of `π`, the distance from `φ y` to its own fiber `π ⁻¹' {y}` vanishes. -/
theorem IsSectionOf.infDist_self_eq_zero [PseudoMetricSpace X] {π : X → Y} {φ : Y → X}
    (h : IsSectionOf π φ) (y : Y) :
    Metric.infDist (φ y) (π ⁻¹' {y}) = 0 :=
  Metric.infDist_zero_of_mem (h.mem_preimage_self y)

/-- When `π : X → Y` satisfies the submetry identity
`dist (π x) y₂ = Metric.infDist x (π ⁻¹' {y₂})`, every section `φ` of `π` is `1`-antilipschitz. -/
theorem IsSectionOf.antilipschitzWith_of_submetry [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {π : X → Y} {φ : Y → X} (h : IsSectionOf π φ)
    (hsub : ∀ (x : X) (y₂ : Y), dist (π x) y₂ = Metric.infDist x (π ⁻¹' {y₂})) :
    AntilipschitzWith 1 φ := by
  refine AntilipschitzWith.of_le_mul_dist fun y₁ y₂ ↦ ?_
  calc
    dist y₁ y₂ = dist (π (φ y₁)) y₂ := by rw [h y₁]
    _ = Metric.infDist (φ y₁) (π ⁻¹' {y₂}) := hsub (φ y₁) y₂
    _ ≤ dist (φ y₁) (φ y₂) := h.infDist_le_dist (φ y₁) y₂
    _ = (1 : ℝ≥0) * dist (φ y₁) (φ y₂) := by simp

end SectionOf

section IntrinsicallyLipschitz

variable {X Y : Type*} [PseudoMetricSpace X]

/-- A map `φ : Y → X` into a pseudometric space `X` is an intrinsically Lipschitz section of
`π : X → Y` with constant `ℓ` if `1 ≤ ℓ`, `φ` is a section of `π`, and
`dist (φ y₁) (φ y₂) ≤ ℓ * Metric.infDist (φ y₁) (π ⁻¹' {y₂})` for all `y₁, y₂ : Y`. -/
def IsIntrinsicallyLipschitzSection (π : X → Y) (ℓ : ℝ) (φ : Y → X) : Prop :=
  1 ≤ ℓ ∧ IsSectionOf π φ ∧
    ∀ y₁ y₂ : Y, dist (φ y₁) (φ y₂) ≤ ℓ * Metric.infDist (φ y₁) (π ⁻¹' {y₂})

/-- Unfolding identity for `IsIntrinsicallyLipschitzSection`. -/
theorem isIntrinsicallyLipschitzSection_def (π : X → Y) (ℓ : ℝ) (φ : Y → X) :
    IsIntrinsicallyLipschitzSection π ℓ φ =
      (1 ≤ ℓ ∧ IsSectionOf π φ ∧
        ∀ y₁ y₂ : Y, dist (φ y₁) (φ y₂) ≤ ℓ * Metric.infDist (φ y₁) (π ⁻¹' {y₂})) := rfl

/-- Logical characterization of `IsIntrinsicallyLipschitzSection`. -/
@[simp, grind =]
theorem isIntrinsicallyLipschitzSection_iff {π : X → Y} {ℓ : ℝ} {φ : Y → X} :
    IsIntrinsicallyLipschitzSection π ℓ φ ↔
      1 ≤ ℓ ∧ IsSectionOf π φ ∧
        ∀ y₁ y₂ : Y, dist (φ y₁) (φ y₂) ≤ ℓ * Metric.infDist (φ y₁) (π ⁻¹' {y₂}) := Iff.rfl

/-- The intrinsic Lipschitz constant `ℓ` satisfies `1 ≤ ℓ`. -/
theorem IsIntrinsicallyLipschitzSection.one_le {π : X → Y} {ℓ : ℝ} {φ : Y → X}
    (h : IsIntrinsicallyLipschitzSection π ℓ φ) : 1 ≤ ℓ := h.1

/-- The intrinsic Lipschitz constant `ℓ` is nonnegative. -/
theorem IsIntrinsicallyLipschitzSection.nonneg {π : X → Y} {ℓ : ℝ} {φ : Y → X}
    (h : IsIntrinsicallyLipschitzSection π ℓ φ) : 0 ≤ ℓ := zero_le_one.trans h.1

/-- The intrinsic Lipschitz constant `ℓ` is strictly positive. -/
theorem IsIntrinsicallyLipschitzSection.pos {π : X → Y} {ℓ : ℝ} {φ : Y → X}
    (h : IsIntrinsicallyLipschitzSection π ℓ φ) : 0 < ℓ := zero_lt_one.trans_le h.1

/-- An intrinsically Lipschitz section of `π` is a section of `π`. -/
theorem IsIntrinsicallyLipschitzSection.isSectionOf {π : X → Y} {ℓ : ℝ} {φ : Y → X}
    (h : IsIntrinsicallyLipschitzSection π ℓ φ) : IsSectionOf π φ := h.2.1

/-- Pairwise fiber-distance bound for an intrinsically `ℓ`-Lipschitz section. -/
theorem IsIntrinsicallyLipschitzSection.dist_le_mul_infDist {π : X → Y} {ℓ : ℝ} {φ : Y → X}
    (h : IsIntrinsicallyLipschitzSection π ℓ φ) (y₁ y₂ : Y) :
    dist (φ y₁) (φ y₂) ≤ ℓ * Metric.infDist (φ y₁) (π ⁻¹' {y₂}) := h.2.2 y₁ y₂

/-- Monotonicity of `IsIntrinsicallyLipschitzSection` in the constant `ℓ`. -/
theorem IsIntrinsicallyLipschitzSection.mono {π : X → Y} {ℓ₁ ℓ₂ : ℝ} {φ : Y → X}
    (h : IsIntrinsicallyLipschitzSection π ℓ₁ φ) (hℓ : ℓ₁ ≤ ℓ₂) :
    IsIntrinsicallyLipschitzSection π ℓ₂ φ :=
  ⟨h.1.trans hℓ, h.2.1, fun y₁ y₂ ↦
    (h.2.2 y₁ y₂).trans (mul_le_mul_of_nonneg_right hℓ Metric.infDist_nonneg)⟩

/-- Pointwise fiber bound: if `φ` is an intrinsically `ℓ`-Lipschitz section of `π`, then
`dist (φ y₁) (φ y₂) ≤ ℓ * dist (φ y₁) a` for every `a ∈ π ⁻¹' {y₂}`. -/
theorem IsIntrinsicallyLipschitzSection.dist_le_of_mem_preimage {π : X → Y} {ℓ : ℝ} {φ : Y → X}
    (h : IsIntrinsicallyLipschitzSection π ℓ φ) {y₁ y₂ : Y} {a : X} (ha : a ∈ π ⁻¹' {y₂}) :
    dist (φ y₁) (φ y₂) ≤ ℓ * dist (φ y₁) a :=
  (h.dist_le_mul_infDist y₁ y₂).trans
    (mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem ha) h.nonneg)

/-- Under the submetry identity `dist (π x) y₂ = Metric.infDist x (π ⁻¹' {y₂})`, every
intrinsically `ℓ`-Lipschitz section is `1`-antilipschitz. -/
theorem IsIntrinsicallyLipschitzSection.antilipschitzWith_of_submetry [PseudoMetricSpace Y]
    {π : X → Y} {ℓ : ℝ} {φ : Y → X} (h : IsIntrinsicallyLipschitzSection π ℓ φ)
    (hsub : ∀ (x : X) (y₂ : Y), dist (π x) y₂ = Metric.infDist x (π ⁻¹' {y₂})) :
    AntilipschitzWith 1 φ :=
  h.isSectionOf.antilipschitzWith_of_submetry hsub

/-- Under the submetry identity `dist (π x) y₂ = Metric.infDist x (π ⁻¹' {y₂})`, every
intrinsically `ℓ`-Lipschitz section is `ℓ.toNNReal`-Lipschitz. -/
theorem IsIntrinsicallyLipschitzSection.lipschitzWith_of_submetry [PseudoMetricSpace Y]
    {π : X → Y} {ℓ : ℝ} {φ : Y → X} (h : IsIntrinsicallyLipschitzSection π ℓ φ)
    (hsub : ∀ (x : X) (y₂ : Y), dist (π x) y₂ = Metric.infDist x (π ⁻¹' {y₂})) :
    LipschitzWith ℓ.toNNReal φ := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [Real.coe_toNNReal ℓ h.nonneg]
  calc
    dist (φ y₁) (φ y₂) ≤ ℓ * Metric.infDist (φ y₁) (π ⁻¹' {y₂}) := h.dist_le_mul_infDist y₁ y₂
    _ = ℓ * dist (π (φ y₁)) y₂ := by rw [← hsub (φ y₁) y₂]
    _ = ℓ * dist y₁ y₂ := by rw [h.isSectionOf y₁]

/-- Converse submetry criterion: if `π` satisfies
`dist (π x) y₂ = Metric.infDist x (π ⁻¹' {y₂})`, `1 ≤ ℓ`, and `φ` is an `ℓ.toNNReal`-Lipschitz
section of `π`, then `φ` is an intrinsically `ℓ`-Lipschitz section of `π`. -/
theorem IsIntrinsicallyLipschitzSection.of_lipschitzWith_of_submetry [PseudoMetricSpace Y]
    {π : X → Y} {ℓ : ℝ} {φ : Y → X} (hℓ : 1 ≤ ℓ) (hsec : IsSectionOf π φ)
    (hlip : LipschitzWith ℓ.toNNReal φ)
    (hsub : ∀ (x : X) (y₂ : Y), dist (π x) y₂ = Metric.infDist x (π ⁻¹' {y₂})) :
    IsIntrinsicallyLipschitzSection π ℓ φ := by
  refine ⟨hℓ, hsec, fun y₁ y₂ ↦ ?_⟩
  calc
    dist (φ y₁) (φ y₂) ≤ (ℓ.toNNReal : ℝ) * dist y₁ y₂ := hlip.dist_le_mul y₁ y₂
    _ = ℓ * dist (π (φ y₁)) y₂ := by rw [Real.coe_toNNReal ℓ (zero_le_one.trans hℓ), hsec y₁]
    _ = ℓ * Metric.infDist (φ y₁) (π ⁻¹' {y₂}) := by rw [hsub (φ y₁) y₂]

/-- Equivalence between intrinsically `ℓ`-Lipschitz sections and bi-Lipschitz sections when `π`
satisfies the submetry identity `dist (π x) y₂ = Metric.infDist x (π ⁻¹' {y₂})`. -/
theorem isIntrinsicallyLipschitzSection_iff_bilipschitz_of_submetry [PseudoMetricSpace Y]
    {π : X → Y} {ℓ : ℝ} {φ : Y → X}
    (hsub : ∀ (x : X) (y₂ : Y), dist (π x) y₂ = Metric.infDist x (π ⁻¹' {y₂})) :
    IsIntrinsicallyLipschitzSection π ℓ φ ↔
      1 ≤ ℓ ∧ IsSectionOf π φ ∧ AntilipschitzWith 1 φ ∧ LipschitzWith ℓ.toNNReal φ :=
  ⟨fun h ↦ ⟨h.one_le, h.isSectionOf, h.antilipschitzWith_of_submetry hsub,
    h.lipschitzWith_of_submetry hsub⟩,
   fun ⟨hℓ, hsec, _, hlip⟩ ↦
    IsIntrinsicallyLipschitzSection.of_lipschitzWith_of_submetry hℓ hsec hlip hsub⟩

end IntrinsicallyLipschitz

/-! ### Part 2: Universal fiber-distance bound on compact spaces -/

section IntrinsicSectionBound

variable {X Y : Type*} [PseudoMetricSpace X]

/-- The universal fiber-distance bound
`K = sup_{y₁, y₂ ∈ Y} Metric.infDist (φ y₁) (π ⁻¹' {y₂})` associated with `π : X → Y` and
`φ : Y → X`. -/
noncomputable def intrinsicSectionBound (π : X → Y) (φ : Y → X) : ℝ :=
  sSup (Set.range fun p : Y × Y ↦ Metric.infDist (φ p.1) (π ⁻¹' {p.2}))

/-- Unfolding identity for `intrinsicSectionBound`. -/
theorem intrinsicSectionBound_def (π : X → Y) (φ : Y → X) :
    intrinsicSectionBound π φ =
      sSup (Set.range fun p : Y × Y ↦ Metric.infDist (φ p.1) (π ⁻¹' {p.2})) := rfl

/-- Nonnegativity of `intrinsicSectionBound`. -/
theorem intrinsicSectionBound_nonneg {π : X → Y} {φ : Y → X} :
    0 ≤ intrinsicSectionBound π φ := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, rfl⟩
  exact Metric.infDist_nonneg

/-- Triangle inequality along section images:
`Metric.infDist (φ x) (π ⁻¹' {z}) ≤ dist (φ x) (φ y) + Metric.infDist (φ y) (π ⁻¹' {z})`. -/
theorem infDist_preimage_le_dist_add_infDist (π : X → Y) (φ : Y → X) (x y z : Y) :
    Metric.infDist (φ x) (π ⁻¹' {z}) ≤ dist (φ x) (φ y) + Metric.infDist (φ y) (π ⁻¹' {z}) := by
  simpa [add_comm] using
    (Metric.infDist_le_infDist_add_dist :
      Metric.infDist (φ x) (π ⁻¹' {z}) ≤ Metric.infDist (φ y) (π ⁻¹' {z}) + dist (φ x) (φ y))

section CompactTarget

variable [TopologicalSpace Y] [CompactSpace Y]

/-- On a compact space `Y`, the family of fiber distances `Metric.infDist (φ y₁) (π ⁻¹' {y₂})` of a
continuous section `φ` of `π` is bounded above. -/
theorem bddAbove_range_infDist_of_isSectionOf {π : X → Y} {φ : Y → X}
    (hsec : IsSectionOf π φ) (hcont : Continuous φ) :
    BddAbove (Set.range fun p : Y × Y ↦ Metric.infDist (φ p.1) (π ⁻¹' {p.2})) := by
  have hdist_cont : Continuous (fun p : Y × Y ↦ dist (φ p.1) (φ p.2)) :=
    (hcont.comp continuous_fst).dist (hcont.comp continuous_snd)
  obtain ⟨M, hM⟩ := (isCompact_range hdist_cont).bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact (hsec.infDist_le_dist (φ p.1) p.2).trans (hM ⟨p, rfl⟩)

/-- Every pairwise fiber distance `Metric.infDist (φ y₁) (π ⁻¹' {y₂})` of a continuous section on a
compact space `Y` is bounded above by `intrinsicSectionBound π φ`. -/
theorem infDist_le_intrinsicSectionBound {π : X → Y} {φ : Y → X}
    (hsec : IsSectionOf π φ) (hcont : Continuous φ) (y₁ y₂ : Y) :
    Metric.infDist (φ y₁) (π ⁻¹' {y₂}) ≤ intrinsicSectionBound π φ :=
  le_csSup (bddAbove_range_infDist_of_isSectionOf hsec hcont) ⟨(y₁, y₂), rfl⟩

/-- Least-upper-bound characterization of `intrinsicSectionBound` on a nonempty compact
space `Y`. -/
theorem intrinsicSectionBound_le_iff [Nonempty Y] {π : X → Y} {φ : Y → X}
    (hsec : IsSectionOf π φ) (hcont : Continuous φ) {C : ℝ} :
    intrinsicSectionBound π φ ≤ C ↔
      ∀ y₁ y₂ : Y, Metric.infDist (φ y₁) (π ⁻¹' {y₂}) ≤ C := by
  refine ⟨fun hC y₁ y₂ ↦ (infDist_le_intrinsicSectionBound hsec hcont y₁ y₂).trans hC, ?_⟩
  intro hC
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  exact hC p.1 p.2

/-- Quadratic fiber-distance difference estimate on a compact space `Y`: for any continuous section
`φ` of `π` and `x, y, z : Y`,
`(Metric.infDist (φ x) (π ⁻¹' {z})) ^ 2 - (Metric.infDist (φ y) (π ⁻¹' {z})) ^ 2 ≤
  2 * intrinsicSectionBound π φ * dist (φ x) (φ y)`. -/
theorem sq_infDist_sub_sq_infDist_le {π : X → Y} {φ : Y → X}
    (hsec : IsSectionOf π φ) (hcont : Continuous φ) (x y z : Y) :
    (Metric.infDist (φ x) (π ⁻¹' {z})) ^ 2 - (Metric.infDist (φ y) (π ⁻¹' {z})) ^ 2 ≤
      2 * intrinsicSectionBound π φ * dist (φ x) (φ y) := by
  set a := Metric.infDist (φ x) (π ⁻¹' {z})
  set b := Metric.infDist (φ y) (π ⁻¹' {z})
  have ha0 : 0 ≤ a := Metric.infDist_nonneg
  have hK0 : 0 ≤ intrinsicSectionBound π φ := intrinsicSectionBound_nonneg
  rcases le_total a b with hab | hba
  · have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha0 hab 2
    have hrhs : 0 ≤ 2 * intrinsicSectionBound π φ * dist (φ x) (φ y) := by positivity
    linarith
  · have hdiff : a - b ≤ dist (φ x) (φ y) := by
      linarith [infDist_preimage_le_dist_add_infDist π φ x y z]
    have haK : a ≤ intrinsicSectionBound π φ := infDist_le_intrinsicSectionBound hsec hcont x z
    have hbK : b ≤ intrinsicSectionBound π φ := infDist_le_intrinsicSectionBound hsec hcont y z
    have hsum : a + b ≤ 2 * intrinsicSectionBound π φ := by linarith
    calc
      a ^ 2 - b ^ 2 = (a + b) * (a - b) := by ring
      _ ≤ (2 * intrinsicSectionBound π φ) * dist (φ x) (φ y) :=
        mul_le_mul hsum hdiff (sub_nonneg.mpr hba) (by positivity)

/-- Half-quadratic Lagrangian specialization of `sq_infDist_sub_sq_infDist_le`. -/
theorem half_sq_infDist_sub_half_sq_infDist_le {π : X → Y} {φ : Y → X}
    (hsec : IsSectionOf π φ) (hcont : Continuous φ) (x y z : Y) :
    (1 / 2 : ℝ) * (Metric.infDist (φ x) (π ⁻¹' {z})) ^ 2 -
        (1 / 2 : ℝ) * (Metric.infDist (φ y) (π ⁻¹' {z})) ^ 2 ≤
      intrinsicSectionBound π φ * dist (φ x) (φ y) := by
  linarith [sq_infDist_sub_sq_infDist_le hsec hcont x y z]

end CompactTarget

end IntrinsicSectionBound

/-! ### Part 3: Euclidean coordinate maxima, closest fiber points, and sublinear sections -/

section EuclideanSectionHelpers

/-- The maximum coordinate `max_{j ∈ Fin κ} v_j` of a vector `v ∈ EuclideanSpace ℝ (Fin κ)` for
`κ ≠ 0`. -/
def maxCoord {κ : ℕ} [NeZero κ] (v : EuclideanSpace ℝ (Fin κ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin κ ↦ v.ofLp j)

/-- Unfolding identity for `maxCoord`. -/
theorem maxCoord_def {κ : ℕ} [NeZero κ] (v : EuclideanSpace ℝ (Fin κ)) :
    maxCoord v = Finset.univ.sup' Finset.univ_nonempty (fun j : Fin κ ↦ v.ofLp j) := rfl

/-- Every coordinate `v.ofLp j` is bounded above by `maxCoord v`. -/
theorem ofLp_le_maxCoord {κ : ℕ} [NeZero κ] (v : EuclideanSpace ℝ (Fin κ)) (j : Fin κ) :
    v.ofLp j ≤ maxCoord v :=
  Finset.le_sup' (fun i : Fin κ ↦ v.ofLp i) (Finset.mem_univ j)

/-- Upper-bound characterization of `maxCoord`. -/
@[simp, grind =]
theorem maxCoord_le_iff {κ : ℕ} [NeZero κ] {v : EuclideanSpace ℝ (Fin κ)} {c : ℝ} :
    maxCoord v ≤ c ↔ ∀ j : Fin κ, v.ofLp j ≤ c := by
  simp [maxCoord]

/-- Attainment of `maxCoord v` at some coordinate index `j : Fin κ`. -/
theorem exists_ofLp_eq_maxCoord {κ : ℕ} [NeZero κ] (v : EuclideanSpace ℝ (Fin κ)) :
    ∃ j : Fin κ, v.ofLp j = maxCoord v := by
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin κ ↦ v.ofLp i)
  exact ⟨j, hj.symm⟩

/-- `maxCoord` is `1`-Lipschitz with respect to the Euclidean `L²` norm:
`|maxCoord u - maxCoord v| ≤ ‖u - v‖`. -/
theorem abs_maxCoord_sub_maxCoord_le_norm {κ : ℕ} [NeZero κ]
    (u v : EuclideanSpace ℝ (Fin κ)) :
    |maxCoord u - maxCoord v| ≤ ‖u - v‖ := by
  have aux : ∀ a b : EuclideanSpace ℝ (Fin κ), maxCoord a - maxCoord b ≤ ‖a - b‖ := by
    intro a b
    rw [sub_le_iff_le_add, maxCoord_le_iff]
    intro j
    have hj_le : (a - b).ofLp j ≤ ‖a - b‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a - b) j)
    have hbj : b.ofLp j ≤ maxCoord b := ofLp_le_maxCoord b j
    have hsub : (a - b).ofLp j = a.ofLp j - b.ofLp j := rfl
    linarith
  rw [abs_sub_le_iff]
  exact ⟨aux u v, (aux v u).trans_eq (norm_sub_rev v u)⟩

/-- `maxCoord` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin κ)`. -/
theorem lipschitzWith_maxCoord {κ : ℕ} [NeZero κ] :
    LipschitzWith 1 (maxCoord (κ := κ)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  simpa [Real.dist_eq, dist_eq_norm] using abs_maxCoord_sub_maxCoord_le_norm u v

/-- Continuity of `maxCoord` on `EuclideanSpace ℝ (Fin κ)`. -/
@[continuity, fun_prop]
theorem continuous_maxCoord {κ : ℕ} [NeZero κ] :
    Continuous (maxCoord (κ := κ)) :=
  lipschitzWith_maxCoord.continuous

/-- Evaluation of `maxCoord` in dimension `κ = 1`. -/
@[simp, grind =]
theorem maxCoord_fin_one (v : EuclideanSpace ℝ (Fin 1)) :
    maxCoord v = v.ofLp 0 := by
  refine le_antisymm ?_ (ofLp_le_maxCoord v 0)
  rw [maxCoord_le_iff]
  intro j
  rw [Fin.eq_zero j]

/-- Evaluation of `maxCoord` on a constant vector. -/
@[simp]
theorem maxCoord_const {κ : ℕ} [NeZero κ] (c : ℝ) :
    maxCoord (WithLp.toLp 2 fun _ : Fin κ ↦ c) = c :=
  le_antisymm (maxCoord_le_iff.mpr fun _ ↦ le_rfl)
    (ofLp_le_maxCoord (WithLp.toLp 2 fun _ : Fin κ ↦ c) 0)

/-- The coordinate-maximum profile `g(y) = max_{j ∈ Fin κ} (f y)_j` associated with a map
`f : Y → EuclideanSpace ℝ (Fin κ)`. -/
def sectionMaxCoord {κ : ℕ} [NeZero κ] {Y : Type*}
    (f : Y → EuclideanSpace ℝ (Fin κ)) (y : Y) : ℝ :=
  maxCoord (f y)

/-- Unfolding identity for `sectionMaxCoord`. -/
theorem sectionMaxCoord_def {κ : ℕ} [NeZero κ] {Y : Type*}
    (f : Y → EuclideanSpace ℝ (Fin κ)) :
    sectionMaxCoord f = fun y ↦ maxCoord (f y) := rfl

/-- Pointwise evaluation of `sectionMaxCoord`. -/
@[simp, grind =]
theorem sectionMaxCoord_apply {κ : ℕ} [NeZero κ] {Y : Type*}
    (f : Y → EuclideanSpace ℝ (Fin κ)) (y : Y) :
    sectionMaxCoord f y = maxCoord (f y) := rfl

/-- Continuity of `sectionMaxCoord f` when `f` is continuous. -/
@[fun_prop]
theorem Continuous.sectionMaxCoord {κ : ℕ} [NeZero κ] {Y : Type*} [TopologicalSpace Y]
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hf : Continuous f) :
    Continuous (sectionMaxCoord f) :=
  continuous_maxCoord.comp hf

/-- Norm bound `|sectionMaxCoord f x - sectionMaxCoord f z| ≤ ‖f x - f z‖`. -/
theorem abs_sectionMaxCoord_sub_le_norm {κ : ℕ} [NeZero κ] {Y : Type*}
    (f : Y → EuclideanSpace ℝ (Fin κ)) (x z : Y) :
    |sectionMaxCoord f x - sectionMaxCoord f z| ≤ ‖f x - f z‖ :=
  abs_maxCoord_sub_maxCoord_le_norm (f x) (f z)

/-- Intrinsic Lipschitz bound inherited by `sectionMaxCoord`: if `f` is an intrinsically
`ℓ`-Lipschitz section of `π`, then
`|sectionMaxCoord f x - sectionMaxCoord f z| ≤ ℓ * Metric.infDist (f x) (π ⁻¹' {z})`. -/
theorem IsIntrinsicallyLipschitzSection.abs_sectionMaxCoord_sub_le_mul_infDist
    {κ : ℕ} [NeZero κ] {Y : Type*} {π : EuclideanSpace ℝ (Fin κ) → Y} {ℓ : ℝ}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hf : IsIntrinsicallyLipschitzSection π ℓ f) (x z : Y) :
    |sectionMaxCoord f x - sectionMaxCoord f z| ≤ ℓ * Metric.infDist (f x) (π ⁻¹' {z}) :=
  (abs_sectionMaxCoord_sub_le_norm f x z).trans <| by
    rw [← dist_eq_norm]
    exact hf.dist_le_mul_infDist x z

/-- Lower bound
`-(ℓ * Metric.infDist (f x) (π ⁻¹' {z})) ≤ sectionMaxCoord f z - sectionMaxCoord f x`
for an intrinsically `ℓ`-Lipschitz Euclidean section `f`. -/
theorem IsIntrinsicallyLipschitzSection.neg_mul_infDist_le_sectionMaxCoord_sub
    {κ : ℕ} [NeZero κ] {Y : Type*} {π : EuclideanSpace ℝ (Fin κ) → Y} {ℓ : ℝ}
    {f : Y → EuclideanSpace ℝ (Fin κ)} (hf : IsIntrinsicallyLipschitzSection π ℓ f) (x z : Y) :
    -(ℓ * Metric.infDist (f x) (π ⁻¹' {z})) ≤ sectionMaxCoord f z - sectionMaxCoord f x := by
  have habs := hf.abs_sectionMaxCoord_sub_le_mul_infDist x z
  linarith [(abs_le.mp habs).2]

/-- Existence of a closest point in a nonempty fiber `π ⁻¹' {z}` in `EuclideanSpace ℝ (Fin κ)` when
`π` is continuous into a `T₁` space `Y`. -/
theorem exists_mem_preimage_dist_eq_infDist {κ : ℕ} {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {π : EuclideanSpace ℝ (Fin κ) → Y} (hπ : Continuous π) {z : Y} (hne : (π ⁻¹' {z}).Nonempty)
    (x : EuclideanSpace ℝ (Fin κ)) :
    ∃ a ∈ π ⁻¹' {z},
      dist x a = Metric.infDist x (π ⁻¹' {z}) ∧ ‖x - a‖ = Metric.infDist x (π ⁻¹' {z}) := by
  have hcl : IsClosed (π ⁻¹' {z}) := isClosed_singleton.preimage hπ
  obtain ⟨a, ha, hdist⟩ := hcl.exists_infDist_eq_dist hne x
  exact ⟨a, ha, hdist.symm, by rw [← dist_eq_norm, hdist]⟩

/-- Existence of a closest fiber point in `π ⁻¹' {z}` when `π` is continuous into a `T₁` space `Y`
and admits a section `f`. -/
theorem IsSectionOf.exists_mem_preimage_dist_eq_infDist {κ : ℕ} {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {φ : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π φ) (hπ : Continuous π)
    (x : EuclideanSpace ℝ (Fin κ)) (z : Y) :
    ∃ a ∈ π ⁻¹' {z},
      dist x a = Metric.infDist x (π ⁻¹' {z}) ∧ ‖x - a‖ = Metric.infDist x (π ⁻¹' {z}) :=
  Papers.arxiv_2501_05804.exists_mem_preimage_dist_eq_infDist hπ
    (hsec.preimage_singleton_nonempty z) x

/-- Canonical closest point in the fiber `π ⁻¹' {z}` to `x : EuclideanSpace ℝ (Fin κ)` when `π` is
continuous into a `T₁` space `Y` and admits a section `φ`. -/
noncomputable def closestFiberPoint {κ : ℕ} {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {φ : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π φ) (hπ : Continuous π)
    (x : EuclideanSpace ℝ (Fin κ)) (z : Y) : EuclideanSpace ℝ (Fin κ) :=
  Classical.choose (hsec.exists_mem_preimage_dist_eq_infDist hπ x z)

/-- The canonical closest fiber point lies in `π ⁻¹' {z}`. -/
theorem closestFiberPoint_mem {κ : ℕ} {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {φ : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π φ) (hπ : Continuous π)
    (x : EuclideanSpace ℝ (Fin κ)) (z : Y) :
    closestFiberPoint hsec hπ x z ∈ π ⁻¹' {z} :=
  (Classical.choose_spec (hsec.exists_mem_preimage_dist_eq_infDist hπ x z)).1

/-- Distance from `x` to `closestFiberPoint hsec hπ x z` equals `Metric.infDist x (π ⁻¹' {z})`. -/
theorem dist_closestFiberPoint {κ : ℕ} {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {φ : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π φ) (hπ : Continuous π)
    (x : EuclideanSpace ℝ (Fin κ)) (z : Y) :
    dist x (closestFiberPoint hsec hπ x z) = Metric.infDist x (π ⁻¹' {z}) :=
  (Classical.choose_spec (hsec.exists_mem_preimage_dist_eq_infDist hπ x z)).2.1

/-- Euclidean norm of `x - closestFiberPoint hsec hπ x z` equals
`Metric.infDist x (π ⁻¹' {z})`. -/
theorem norm_sub_closestFiberPoint {κ : ℕ} {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] {π : EuclideanSpace ℝ (Fin κ) → Y}
    {φ : Y → EuclideanSpace ℝ (Fin κ)} (hsec : IsSectionOf π φ) (hπ : Continuous π)
    (x : EuclideanSpace ℝ (Fin κ)) (z : Y) :
    ‖x - closestFiberPoint hsec hπ x z‖ = Metric.infDist x (π ⁻¹' {z}) :=
  (Classical.choose_spec (hsec.exists_mem_preimage_dist_eq_infDist hπ x z)).2.2

end EuclideanSectionHelpers

section SublinearSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Set E}

/-- A map `f : Y → E` defined on a subset `Y ⊆ E` is sublinear along rays in `Y` if whenever
`x, y, q ∈ Y` and `0 ≤ δ` satisfy `(x : E) - (y : E) = δ • (q : E)`, one has
`‖f x - f y‖ ≤ δ * ‖f q‖`. -/
def IsSublinearSection (f : Y → E) : Prop :=
  ∀ (x y q : Y) (δ : ℝ), 0 ≤ δ → (x : E) - (y : E) = δ • (q : E) → ‖f x - f y‖ ≤ δ * ‖f q‖

/-- Unfolding identity for `IsSublinearSection`. -/
theorem isSublinearSection_def (f : Y → E) :
    IsSublinearSection f =
      ∀ (x y q : Y) (δ : ℝ), 0 ≤ δ → (x : E) - (y : E) = δ • (q : E) → ‖f x - f y‖ ≤ δ * ‖f q‖ :=
  rfl

/-- Logical characterization of `IsSublinearSection`. -/
@[simp, grind =]
theorem isSublinearSection_iff {f : Y → E} :
    IsSublinearSection f ↔
      ∀ (x y q : Y) (δ : ℝ), 0 ≤ δ → (x : E) - (y : E) = δ • (q : E) → ‖f x - f y‖ ≤ δ * ‖f q‖ :=
  Iff.rfl

/-- Direct application of `IsSublinearSection`. -/
theorem IsSublinearSection.norm_sub_le {f : Y → E} (hf : IsSublinearSection f)
    {x y q : Y} {δ : ℝ} (hδ : 0 ≤ δ) (hxy : (x : E) - (y : E) = δ • (q : E)) :
    ‖f x - f y‖ ≤ δ * ‖f q‖ :=
  hf x y q δ hδ hxy

/-- Rescaled difference-quotient bound `‖δ⁻¹ • (f x - f y)‖ ≤ ‖f q‖` for `0 < δ` under
`IsSublinearSection`. -/
theorem IsSublinearSection.norm_inv_smul_sub_le {f : Y → E} (hf : IsSublinearSection f)
    {x y q : Y} {δ : ℝ} (hδ : 0 < δ) (hxy : (x : E) - (y : E) = δ • (q : E)) :
    ‖δ⁻¹ • (f x - f y)‖ ≤ ‖f q‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), inv_mul_le_iff₀ hδ]
  exact hf.norm_sub_le hδ.le hxy

/-- The canonical ambient inclusion `Subtype.val : Y → E` satisfies `IsSublinearSection`. -/
theorem isSublinearSection_subtypeVal :
    IsSublinearSection (Subtype.val : Y → E) := by
  intro x y q δ hδ hxy
  rw [hxy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]

/-- Every `ℝ`-linear endomorphism `A : E →ₗ[ℝ] E` restricted to `Y` satisfies
`IsSublinearSection`. -/
theorem isSublinearSection_linearMap_comp (A : E →ₗ[ℝ] E) :
    IsSublinearSection (fun y : Y ↦ A (y : E)) := by
  intro x y q δ hδ hxy
  calc
    ‖A (x : E) - A (y : E)‖ = ‖A ((x : E) - (y : E))‖ := by rw [← map_sub]
    _ = ‖A (δ • (q : E))‖ := by rw [hxy]
    _ = ‖δ • A (q : E)‖ := by rw [map_smul]
    _ = δ * ‖A (q : E)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
    _ ≤ δ * ‖A (q : E)‖ := le_rfl

/-- Every continuous `ℝ`-linear endomorphism `A : E →L[ℝ] E` restricted to `Y` satisfies
`IsSublinearSection`. -/
theorem isSublinearSection_continuousLinearMap_comp (A : E →L[ℝ] E) :
    IsSublinearSection (fun y : Y ↦ A (y : E)) :=
  isSublinearSection_linearMap_comp A.toLinearMap

end SublinearSection

end Papers.arxiv_2501_05804
