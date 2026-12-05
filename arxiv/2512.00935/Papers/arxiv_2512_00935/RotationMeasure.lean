module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunseok Kang, Doowon Koh, and Dung The Tran,
   "Raimi's theorem for the n-dimensional torus", arXiv:2512.00935 (main_revised.tex),
   https://arxiv.org/abs/2512.00935 (DOI: https://doi.org/10.1007/s40687-026-00658-3).
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import PaperLib.MeasureTheory.Group.RaimiPartition

import PaperLib.MeasureTheory.Group.TranslationOverlap
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Circle Rotations, Rotation–Intersection Measures, and Geometric Arc Partitions

This module develops the one-dimensional analytic and geometric preliminaries on the unit circle
`UnitAddCircle = ℝ ⧸ ℤ` equipped with its normalized Haar probability measure `volume`:

1. **Circle rotations** (`Papers.«arxiv-2512.00935».rotation`): the translation `R_θ(x) = x + θ` on
   `UnitAddCircle`, its additive action laws on points and sets, continuity, measurability, and
   Haar measure preservation.
2. **Rotation–intersection measures** (`Papers.«arxiv-2512.00935».rotationInterMeasure`): for
   subsets `E, F ⊆ UnitAddCircle`, the overlap function `θ ↦ volume.real (rotation θ '' F ∩ E)`, its
   indicator-integral representation, continuity on `UnitAddCircle`, Fubini averaging identity
   `∫ θ, rotationInterMeasure E F θ = volume.real E * volume.real F`, mean-value attainment by
   compactness and connectedness, and strict intermediate-overlap existence when
   `0 < volume.real E < 1` and `0 < volume.real F`.
3. **Half-open circle arcs and geometric partitions** (`Papers.«arxiv-2512.00935».arcIco`,
   `Papers.«arxiv-2512.00935».geomSum`, `Papers.«arxiv-2512.00935».geomLength`,
   `Papers.«arxiv-2512.00935».geomEndpoint`, `Papers.«arxiv-2512.00935».geomPart`,
   `Papers.«arxiv-2512.00935».isMeasurableFinPartition_geomPart`): projections of half-open
   intervals `[a, b) ⊆ ℝ` to `UnitAddCircle`, measurability, disjointness, exact Haar measure on
   `[0, 1]`, equivariance under real shifts, the mass-retention inequality under small forward
   rotations, and the geometrically decreasing `r`-element measurable finite partition of
   `UnitAddCircle` with ratio `1 / k`.

## Main declarations

* `Papers.«arxiv-2512.00935».rotation`,
  `Papers.«arxiv-2512.00935».measurePreserving_rotation`,
  `Papers.«arxiv-2512.00935».volume_rotation_image`,
  `Papers.«arxiv-2512.00935».volume_real_rotation_image`
* `Papers.«arxiv-2512.00935».rotationInterMeasure`,
  `Papers.«arxiv-2512.00935».rotationInterMeasure_eq_integral_indicator`,
  `Papers.«arxiv-2512.00935».continuous_rotationInterMeasure`,
  `Papers.«arxiv-2512.00935».integral_rotationInterMeasure`,
  `Papers.«arxiv-2512.00935».exists_rotationInterMeasure_eq_mul`,
  `Papers.«arxiv-2512.00935».exists_rotationInterMeasure_pos_and_lt`,
  `Papers.«arxiv-2512.00935».single_set_rotation_inter`,
  `Papers.«arxiv-2512.00935».single_set_rotation_inter_witness`
* `Papers.«arxiv-2512.00935».arcIco`, `Papers.«arxiv-2512.00935».measurableSet_arcIco`,
  `Papers.«arxiv-2512.00935».disjoint_arcIco_of_le`, `Papers.«arxiv-2512.00935».volume_arcIco`,
  `Papers.«arxiv-2512.00935».volume_real_arcIco`, `Papers.«arxiv-2512.00935».rotation_arcIco`,
  `Papers.«arxiv-2512.00935».volume_real_inter_arcIco_sub_le_rotation`
* `Papers.«arxiv-2512.00935».geomSum`, `Papers.«arxiv-2512.00935».geomLength`,
  `Papers.«arxiv-2512.00935».geomEndpoint`, `Papers.«arxiv-2512.00935».geomPart`,
  `Papers.«arxiv-2512.00935».pairwise_disjoint_geomPart`,
  `Papers.«arxiv-2512.00935».iUnion_geomPart_eq_univ`,
  `Papers.«arxiv-2512.00935».isMeasurableFinPartition_geomPart`,
  `Papers.«arxiv-2512.00935».volume_real_geomPart`,
  `Papers.«arxiv-2512.00935».volume_real_inter_geomPart_sub_le_rotation`

## Source correspondence

* Section 1 (`main_revised.tex`, lines 134–137): `Papers.«arxiv-2512.00935».rotation`,
  `Papers.«arxiv-2512.00935».measurePreserving_rotation`,
  `Papers.«arxiv-2512.00935».volume_real_rotation_image`.
* Lemma 2.1 (`\label{lem:single-set}`, `main_revised.tex`, lines 217–292) and Remark 2.2
  (`main_revised.tex`, lines 295–305): `Papers.«arxiv-2512.00935».rotationInterMeasure`,
  `Papers.«arxiv-2512.00935».rotationInterMeasure_eq_integral_indicator`,
  `Papers.«arxiv-2512.00935».continuous_rotationInterMeasure`,
  `Papers.«arxiv-2512.00935».integral_rotationInterMeasure`,
  `Papers.«arxiv-2512.00935».exists_rotationInterMeasure_eq_mul`,
  `Papers.«arxiv-2512.00935».exists_rotationInterMeasure_pos_and_lt`,
  `Papers.«arxiv-2512.00935».single_set_rotation_inter`.
* Section 2 geometric partition and shift-retention estimate (`\eqref{HKeq}`, `main_revised.tex`,
  lines 315–342 and 554–565): `Papers.«arxiv-2512.00935».arcIco`,
  `Papers.«arxiv-2512.00935».geomSum`, `Papers.«arxiv-2512.00935».geomLength`,
  `Papers.«arxiv-2512.00935».geomEndpoint`, `Papers.«arxiv-2512.00935».geomPart`,
  `Papers.«arxiv-2512.00935».pairwise_disjoint_geomPart`,
  `Papers.«arxiv-2512.00935».iUnion_geomPart_eq_univ`,
  `Papers.«arxiv-2512.00935».isMeasurableFinPartition_geomPart`,
  `Papers.«arxiv-2512.00935».volume_real_geomPart`,
  `Papers.«arxiv-2512.00935».volume_real_inter_arcIco_sub_le_rotation`,
  `Papers.«arxiv-2512.00935».sum_Ico_geomLength_le`.
-/

public section

namespace Papers.arxiv_2512_00935

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Circle rotations -/

/-- Rotation on the unit additive circle `ℝ ⧸ ℤ` by angle `θ`, sending `x` to `x + θ`. -/
def rotation (θ x : UnitAddCircle) : UnitAddCircle :=
  x + θ

/-- Definitional expansion of `rotation`. -/
theorem rotation_def (θ : UnitAddCircle) : rotation θ = fun x ↦ x + θ := by
  rfl

@[simp, grind =]
theorem rotation_apply (θ x : UnitAddCircle) : rotation θ x = x + θ := by
  rfl

@[simp]
theorem rotation_zero : rotation 0 = id := by
  ext x
  simp

/-- Rotating by `θ₁ + θ₂` applies `rotation θ₁` followed by `rotation θ₂`. -/
theorem rotation_add (θ₁ θ₂ x : UnitAddCircle) :
    rotation (θ₁ + θ₂) x = rotation θ₂ (rotation θ₁ x) := by
  simp [add_assoc]

/-- Set-image form of `rotation_add`: rotating a set by `θ₁ + θ₂` equals rotating
first by `θ₁` and then by `θ₂`. -/
theorem rotation_add_image (θ₁ θ₂ : UnitAddCircle) (s : Set UnitAddCircle) :
    rotation (θ₁ + θ₂) '' s = rotation θ₂ '' (rotation θ₁ '' s) := by
  rw [← Set.image_comp]
  congr 1
  ext x
  exact rotation_add θ₁ θ₂ x

/-- `rotation θ` is injective for every `θ`. -/
theorem rotation_injective (θ : UnitAddCircle) : Function.Injective (rotation θ) :=
  add_left_injective θ

/-- Membership in the rotated set `rotation θ '' s` is equivalent to `x - θ ∈ s`. -/
theorem mem_rotation_image {θ x : UnitAddCircle} {s : Set UnitAddCircle} :
    x ∈ rotation θ '' s ↔ x - θ ∈ s := by
  simp [sub_eq_add_neg]

/-- The image of `s` under `rotation θ` equals the preimage of `s` under `x ↦ x - θ`. -/
theorem rotation_image_eq_preimage_sub (θ : UnitAddCircle) (s : Set UnitAddCircle) :
    rotation θ '' s = (fun x ↦ x - θ) ⁻¹' s := by
  ext x
  exact mem_rotation_image

/-- `rotation θ` is continuous. -/
@[fun_prop]
theorem continuous_rotation (θ : UnitAddCircle) : Continuous (rotation θ) := by
  rw [rotation_def]
  fun_prop

/-- `rotation θ` is measurable. -/
@[fun_prop]
theorem measurable_rotation (θ : UnitAddCircle) : Measurable (rotation θ) := by
  fun_prop

/-- `rotation θ` is a measurable embedding. -/
theorem measurableEmbedding_rotation (θ : UnitAddCircle) : MeasurableEmbedding (rotation θ) :=
  (MeasurableEquiv.addRight θ).measurableEmbedding

/-- Images of measurable sets under `rotation θ` are measurable. -/
theorem measurableSet_rotation_image {θ : UnitAddCircle} {s : Set UnitAddCircle}
    (hs : MeasurableSet s) : MeasurableSet (rotation θ '' s) := by
  rw [rotation_image_eq_preimage_sub]
  exact (measurable_id.sub measurable_const) hs

/-- `rotation θ` preserves the Haar probability measure `volume` on
`UnitAddCircle`. -/
theorem measurePreserving_rotation (θ : UnitAddCircle) :
    MeasurePreserving (rotation θ) volume volume :=
  measurePreserving_add_right volume θ

/-- Haar measure on `UnitAddCircle` is invariant under `rotation θ` on arbitrary subsets. -/
theorem volume_rotation_image (θ : UnitAddCircle) (s : Set UnitAddCircle) :
    volume (rotation θ '' s) = volume s := by
  rw [rotation_image_eq_preimage_sub]
  simpa only [sub_eq_add_neg] using measure_preimage_add_right volume (-θ) s

/-- Real-valued Haar measure on `UnitAddCircle` is invariant under `rotation θ` on arbitrary
subsets. -/
theorem volume_real_rotation_image (θ : UnitAddCircle) (s : Set UnitAddCircle) :
    volume.real (rotation θ '' s) = volume.real s := by
  rw [Measure.real, Measure.real, volume_rotation_image]

/-! ### 2. Rotation–intersection measure -/

/-- The rotation–intersection measure `θ ↦ volume.real (rotation θ '' F ∩ E)` measuring the overlap
of a rotated subset `F` with a fixed subset `E` of `UnitAddCircle`. -/
noncomputable def rotationInterMeasure (E F : Set UnitAddCircle) (θ : UnitAddCircle) : ℝ :=
  volume.real (rotation θ '' F ∩ E)

/-- Definitional expansion of `rotationInterMeasure`. -/
theorem rotationInterMeasure_def (E F : Set UnitAddCircle) :
    rotationInterMeasure E F = fun θ ↦ volume.real (rotation θ '' F ∩ E) := by
  rfl

@[simp, grind =]
theorem rotationInterMeasure_apply (E F : Set UnitAddCircle) (θ : UnitAddCircle) :
    rotationInterMeasure E F θ = volume.real (rotation θ '' F ∩ E) := by
  rfl

/-- `rotationInterMeasure E F θ` is always nonnegative. -/
theorem rotationInterMeasure_nonneg (E F : Set UnitAddCircle) (θ : UnitAddCircle) :
    0 ≤ rotationInterMeasure E F θ :=
  measureReal_nonneg

/-- `rotationInterMeasure E F θ` is bounded above by `volume.real E`. -/
theorem rotationInterMeasure_le_left (E F : Set UnitAddCircle) (θ : UnitAddCircle) :
    rotationInterMeasure E F θ ≤ volume.real E :=
  measureReal_mono Set.inter_subset_right

/-- `rotationInterMeasure E F θ` is bounded above by `volume.real F`. -/
theorem rotationInterMeasure_le_right (E F : Set UnitAddCircle) (θ : UnitAddCircle) :
    rotationInterMeasure E F θ ≤ volume.real F :=
  (measureReal_mono Set.inter_subset_left).trans_eq (volume_real_rotation_image θ F)

/-- Indicator-integral representation of `rotationInterMeasure E F θ` for measurable sets
`E, F ⊆ UnitAddCircle`. -/
theorem rotationInterMeasure_eq_integral_indicator {E F : Set UnitAddCircle}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (θ : UnitAddCircle) :
    rotationInterMeasure E F θ =
      ∫ x : UnitAddCircle,
        E.indicator (1 : UnitAddCircle → ℝ) x * F.indicator (1 : UnitAddCircle → ℝ) (x - θ) := by
  rw [rotationInterMeasure_apply,
    ← integral_indicator_one ((measurableSet_rotation_image hF).inter hE),
    rotation_image_eq_preimage_sub]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hxE : x ∈ E <;> by_cases hxF : x - θ ∈ F <;> simp [hxE, hxF]

/-- For measurable sets `E, F ⊆ UnitAddCircle`, the rotation–intersection map
`rotationInterMeasure E F` is continuous on `UnitAddCircle`. -/
theorem continuous_rotationInterMeasure {E F : Set UnitAddCircle}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    Continuous (rotationInterMeasure E F) := by
  have heq : rotationInterMeasure E F = fun θ : UnitAddCircle ↦
      ∫ x in E, F.indicator (1 : UnitAddCircle → ℝ) (-θ + x) := by
    ext θ
    rw [rotationInterMeasure_eq_integral_indicator hE hF, ← integral_indicator hE]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ E <;> simp [hx, sub_eq_neg_add]
  rw [heq]
  exact (continuous_integral_add_of_absolutelyContinuous
    Measure.restrict_le_self.absolutelyContinuous (measurable_one.indicator hF)
    (C := 1) (fun z ↦ by by_cases hz : z ∈ F <;> simp [hz])).comp continuous_neg

/-- Fubini averaging identity for `rotationInterMeasure`: integrating `rotationInterMeasure E F θ`
over `UnitAddCircle` yields `volume.real E * volume.real F`. -/
theorem integral_rotationInterMeasure {E F : Set UnitAddCircle}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    ∫ θ, rotationInterMeasure E F θ = volume.real E * volume.real F := by
  have h_eq : (∫ θ, rotationInterMeasure E F θ) =
      ∫ θ : UnitAddCircle, ∫ x : UnitAddCircle,
        E.indicator (1 : UnitAddCircle → ℝ) x * F.indicator (1 : UnitAddCircle → ℝ) (x - θ) :=
    integral_congr_ae (Eventually.of_forall (rotationInterMeasure_eq_integral_indicator hE hF))
  rw [h_eq]
  let g : UnitAddCircle × UnitAddCircle → ℝ := fun p ↦
    E.indicator (1 : UnitAddCircle → ℝ) p.2 * F.indicator (1 : UnitAddCircle → ℝ) (p.2 - p.1)
  have hg_meas : Measurable g :=
    ((measurable_one.indicator hE).comp measurable_snd).mul
      ((measurable_one.indicator hF).comp (measurable_snd.sub measurable_fst))
  have hg_int : Integrable g (volume.prod volume) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
      by_cases hp1 : p.2 ∈ E <;> by_cases hp2 : p.2 - p.1 ∈ F <;> simp [g, hp1, hp2])
  rw [integral_integral_swap hg_int]
  have h_inner (x : UnitAddCircle) :
      (∫ θ : UnitAddCircle,
        E.indicator (1 : UnitAddCircle → ℝ) x * F.indicator (1 : UnitAddCircle → ℝ) (x - θ)) =
      E.indicator (1 : UnitAddCircle → ℝ) x * volume.real F := by
    rw [integral_const_mul,
      integral_sub_left_eq_self (fun u ↦ F.indicator (1 : UnitAddCircle → ℝ) u) volume x,
      integral_indicator_one hF]
  simp_rw [h_inner]
  rw [integral_mul_const, integral_indicator_one hE]

/-- Mean-value attainment for `rotationInterMeasure`: for measurable sets `E, F ⊆ UnitAddCircle`,
there exists a rotation angle `θ₀` at which `rotationInterMeasure E F θ₀` equals the average
`volume.real E * volume.real F`. -/
theorem exists_rotationInterMeasure_eq_mul {E F : Set UnitAddCircle}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    ∃ θ₀ : UnitAddCircle, rotationInterMeasure E F θ₀ = volume.real E * volume.real F := by
  let f := rotationInterMeasure E F
  have hf_cont : Continuous f := continuous_rotationInterMeasure hE hF
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)
  obtain ⟨θ₁, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  obtain ⟨θ₂, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf_cont.continuousOn
  have hle₁ : f θ₁ ≤ ∫ θ, f θ := by
    calc f θ₁ = ∫ _ : UnitAddCircle, f θ₁ := by simp
      _ ≤ ∫ θ, f θ := integral_mono (integrable_const _) hf_int fun θ ↦ hmin (Set.mem_univ θ)
  have hle₂ : ∫ θ, f θ ≤ f θ₂ := by
    calc ∫ θ, f θ ≤ ∫ _ : UnitAddCircle, f θ₂ :=
          integral_mono hf_int (integrable_const _) fun θ ↦ hmax (Set.mem_univ θ)
      _ = f θ₂ := by simp
  rw [integral_rotationInterMeasure hE hF] at hle₁ hle₂
  exact intermediate_value_univ₂ hf_cont continuous_const hle₁ hle₂

/-- For measurable sets `E, F ⊆ UnitAddCircle` with `0 < volume.real E < 1` and
`0 < volume.real F`, there exists a rotation angle `θ` such that
`0 < rotationInterMeasure E F θ < volume.real F`. -/
theorem exists_rotationInterMeasure_pos_and_lt {E F : Set UnitAddCircle}
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hE_pos : 0 < volume.real E) (hE_lt : volume.real E < 1)
    (hF_pos : 0 < volume.real F) :
    ∃ θ : UnitAddCircle,
      0 < rotationInterMeasure E F θ ∧ rotationInterMeasure E F θ < volume.real F := by
  obtain ⟨θ₀, hθ₀⟩ := exists_rotationInterMeasure_eq_mul hE hF
  exact ⟨θ₀, hθ₀.symm ▸ mul_pos hE_pos hF_pos,
    hθ₀.symm ▸ (mul_lt_mul_of_pos_right hE_lt hF_pos).trans_eq (one_mul _)⟩

/-- Combined properties of the rotation–intersection measure for measurable `E, F ⊆ UnitAddCircle`
with `0 < volume.real E < 1` and `0 < volume.real F`: continuity, exact integral identity,
existence of an exact product-measure overlap, and existence of a strictly intermediate overlap. -/
theorem single_set_rotation_inter {E F : Set UnitAddCircle}
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hE_pos : 0 < volume.real E) (hE_lt : volume.real E < 1)
    (hF_pos : 0 < volume.real F) :
    Continuous (rotationInterMeasure E F) ∧
      (∫ θ, rotationInterMeasure E F θ = volume.real E * volume.real F) ∧
      (∃ θ₀ : UnitAddCircle, rotationInterMeasure E F θ₀ = volume.real E * volume.real F) ∧
      (∃ θ : UnitAddCircle,
        0 < rotationInterMeasure E F θ ∧ rotationInterMeasure E F θ < volume.real F) :=
  ⟨continuous_rotationInterMeasure hE hF,
   integral_rotationInterMeasure hE hF,
   exists_rotationInterMeasure_eq_mul hE hF,
   exists_rotationInterMeasure_pos_and_lt hE hF hE_pos hE_lt hF_pos⟩

/-! ### 3. Half-open circle arcs and geometric partitions -/

/-- The half-open arc on `UnitAddCircle` obtained as the image of `[a, b) ⊆ ℝ` under the quotient
map `ℝ → UnitAddCircle`. -/
def arcIco (a b : ℝ) : Set UnitAddCircle :=
  QuotientAddGroup.mk '' Set.Ico a b

/-- Definitional expansion of `arcIco`. -/
theorem arcIco_def (a b : ℝ) : arcIco a b = QuotientAddGroup.mk '' Set.Ico a b := by
  rfl

@[simp]
theorem arcIco_self (a : ℝ) : arcIco a a = ∅ := by
  simp [arcIco_def]

/-- When `b ≤ a`, the half-open arc `arcIco a b` is empty. -/
theorem arcIco_eq_empty_of_le {a b : ℝ} (h : b ≤ a) : arcIco a b = ∅ := by
  rw [arcIco_def, Set.Ico_eq_empty_of_le h, Set.image_empty]

/-- Inclusion monotonicity of `arcIco` with respect to interval endpoints. -/
theorem arcIco_subset_arcIco {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    arcIco a₁ b₁ ⊆ arcIco a₂ b₂ :=
  Set.image_mono (Set.Ico_subset_Ico ha hb)

/-- Adjacent half-open arcs concatenate: `arcIco a b ∪ arcIco b c = arcIco a c` for
`a ≤ b ≤ c`. -/
theorem arcIco_union_arcIco {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    arcIco a b ∪ arcIco b c = arcIco a c := by
  rw [arcIco_def, arcIco_def, ← Set.image_union, Set.Ico_union_Ico_eq_Ico hab hbc, ← arcIco_def]

/-- Finite union of consecutive half-open arcs along a monotone sequence `u : ℕ → ℝ`. -/
theorem iUnion_arcIco_eq (n : ℕ) {u : ℕ → ℝ} (hu : Monotone u) :
    (⋃ i : Fin n, arcIco (u i) (u (i + 1))) = arcIco (u 0) (u n) := by
  induction n with
  | zero =>
    simp [arcIco_self]
  | succ m ih =>
    have hsplit : (⋃ i : Fin (m + 1), arcIco (u i) (u (i + 1))) =
        (⋃ i : Fin m, arcIco (u i) (u (i + 1))) ∪ arcIco (u m) (u (m + 1)) := by
      rw [iUnion_fin_add_one_eq_iUnion_castSucc]
      rfl
    rw [hsplit, ih, arcIco_union_arcIco (hu (Nat.zero_le m)) (hu (Nat.le_succ m))]

/-- The fundamental half-open interval `[0, 1)` projects onto the entire circle
`UnitAddCircle`. -/
@[simp]
theorem arcIco_zero_one : arcIco 0 1 = Set.univ := by
  rw [arcIco_def]
  simpa only [zero_add] using AddCircle.coe_image_Ico_eq (1 : ℝ) 0

/-- Every half-open arc `arcIco a b` is a measurable subset of `UnitAddCircle`. -/
@[measurability]
theorem measurableSet_arcIco {a b : ℝ} : MeasurableSet (arcIco a b) := by
  rcases le_or_gt b a with hba | hab
  · rw [arcIco_eq_empty_of_le hba]
    exact MeasurableSet.empty
  rcases le_or_gt (a + 1) b with hab1 | hab1
  · have huniv : arcIco a b = Set.univ :=
      Set.eq_univ_of_univ_subset
        (AddCircle.coe_image_Ico_eq (1 : ℝ) a ▸ Set.image_mono (Set.Ico_subset_Ico_right hab1))
    rw [huniv]
    exact MeasurableSet.univ
  · have heq : arcIco a b = (((↑) : ℝ → UnitAddCircle) '' Set.Icc a b) \ {(b : UnitAddCircle)} := by
      ext z
      simp only [arcIco_def, Set.mem_image, Set.mem_Ico, Set.mem_sdiff, Set.mem_Icc,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
        refine ⟨⟨x, ⟨hax, hxb.le⟩, rfl⟩, fun h_eq ↦ hxb.ne ?_⟩
        exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := a)
          ⟨hax, hxb.trans hab1⟩ ⟨hab.le, hab1⟩).mp h_eq
      · rintro ⟨⟨x, ⟨hax, hxb⟩, rfl⟩, hne⟩
        exact ⟨x, ⟨hax, hxb.lt_of_ne fun h ↦ hne (congrArg _ h)⟩, rfl⟩
    rw [heq]
    exact (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed.measurableSet.diff
      (measurableSet_singleton _)

/-- Non-overlapping half-open intervals in `[0, 1]` project to disjoint arcs on
`UnitAddCircle`. -/
theorem disjoint_arcIco_of_le {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁a₂ : b₁ ≤ a₂) (hb₂ : b₂ ≤ 1) :
    Disjoint (arcIco a₁ b₁) (arcIco a₂ b₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hx₂_eq⟩
  have hx₁_mem : x₁ ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨ha₁.trans hx₁.1,
      (hx₁.2.trans_le (hb₁a₂.trans (hx₂.1.trans (hx₂.2.le.trans hb₂)))).trans_eq (zero_add 1).symm⟩
  have hx₂_mem : x₂ ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨ha₁.trans (hx₁.1.trans (hx₁.2.le.trans (hb₁a₂.trans hx₂.1))),
      (hx₂.2.trans_le hb₂).trans_eq (zero_add 1).symm⟩
  have hx_eq : x₂ = x₁ :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) hx₂_mem hx₁_mem).mp hx₂_eq
  exact (hx₁.2.trans_le (hb₁a₂.trans hx₂.1)).ne hx_eq.symm

/-- Haar measure of `arcIco a b` for endpoints `0 ≤ a` and `b ≤ 1`. -/
theorem volume_arcIco {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    volume (arcIco a b) = ENNReal.ofReal (b - a) := by
  rw [AddCircle.add_projection_respects_measure (1 : ℝ) 0 measurableSet_arcIco]
  have h_io : (Set.Ioc (0 : ℝ) (0 + 1) : Set ℝ) =ᵐ[volume] Set.Ico (0 : ℝ) (0 + 1) := by
    refine ae_eq_set.mpr ⟨measure_mono_null ?_ (measure_singleton (0 + 1 : ℝ)),
      measure_mono_null ?_ (measure_singleton (0 : ℝ))⟩
    · rintro x ⟨⟨hx0, hx1⟩, hnot⟩
      exact Set.mem_singleton_iff.mpr (hx1.eq_or_lt.resolve_right fun hlt ↦ hnot ⟨hx0.le, hlt⟩)
    · rintro x ⟨⟨hx0, hx1⟩, hnot⟩
      exact Set.mem_singleton_iff.mpr (hx0.lt_or_eq.resolve_left fun hgt ↦ hnot ⟨hgt, hx1.le⟩).symm
  have h_ae : (QuotientAddGroup.mk ⁻¹' arcIco a b ∩ Set.Ioc (0 : ℝ) (0 + 1) : Set ℝ) =ᵐ[volume]
      (QuotientAddGroup.mk ⁻¹' arcIco a b ∩ Set.Ico (0 : ℝ) (0 + 1)) := by
    filter_upwards [h_io] with x hx
    exact and_congr_right fun _ ↦ hx
  have h_inter :
      (QuotientAddGroup.mk ⁻¹' arcIco a b ∩ Set.Ico (0 : ℝ) (0 + 1) : Set ℝ) = Set.Ico a b := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, arcIco_def, Set.mem_image, Set.mem_Ico]
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hx01⟩
      have hy01 : y ∈ Set.Ico (0 : ℝ) (0 + 1) :=
        ⟨ha.trans hy.1, (hy.2.trans_le hb).trans_eq (zero_add 1).symm⟩
      have hyx_eq : y = x :=
        (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) hy01 hx01).mp hyx
      exact hyx_eq ▸ hy
    · intro hx
      exact ⟨⟨x, hx, rfl⟩, ha.trans hx.1, (hx.2.trans_le hb).trans_eq (zero_add 1).symm⟩
  rw [measure_congr h_ae, h_inter, Real.volume_Ico]

/-- Real-valued Haar measure of `arcIco a b` for `0 ≤ a ≤ b ≤ 1`. -/
theorem volume_real_arcIco {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    volume.real (arcIco a b) = b - a := by
  rw [Measure.real, volume_arcIco ha hb, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Non-vacuity witness instantiating `single_set_rotation_inter` on the half-open circle arcs
`E = arcIco 0 (1 / 2)` and `F = arcIco 0 (1 / 3)`. -/
theorem single_set_rotation_inter_witness :
    let E := arcIco 0 (1 / 2)
    let F := arcIco 0 (1 / 3)
    Continuous (rotationInterMeasure E F) ∧
      (∫ θ, rotationInterMeasure E F θ = volume.real E * volume.real F) ∧
      (∃ θ₀ : UnitAddCircle, rotationInterMeasure E F θ₀ = volume.real E * volume.real F) ∧
      (∃ θ : UnitAddCircle,
        0 < rotationInterMeasure E F θ ∧ rotationInterMeasure E F θ < volume.real F) := by
  have hE_vol : volume.real (arcIco 0 (1 / 2)) = 1 / 2 := by
    rw [volume_real_arcIco (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hF_vol : volume.real (arcIco 0 (1 / 3)) = 1 / 3 := by
    rw [volume_real_arcIco (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  exact single_set_rotation_inter measurableSet_arcIco measurableSet_arcIco
    (by linarith) (by linarith) (by linarith)

/-- Rotating `arcIco a b` by `(δ : UnitAddCircle)` shifts both endpoints by `δ`. -/
theorem rotation_arcIco (a b δ : ℝ) :
    rotation (δ : UnitAddCircle) '' arcIco a b = arcIco (a + δ) (b + δ) := by
  ext z
  simp only [arcIco_def, Set.mem_image, Set.mem_Ico, rotation_apply]
  constructor
  · rintro ⟨_, ⟨x, ⟨hax, hxb⟩, rfl⟩, rfl⟩
    exact ⟨x + δ, ⟨by linarith, by linarith⟩, (AddCircle.coe_add 1 x δ).symm⟩
  · rintro ⟨y, ⟨hay, hyb⟩, rfl⟩
    refine ⟨((y - δ : ℝ) : UnitAddCircle), ⟨y - δ, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · linarith
    · linarith
    · rw [← AddCircle.coe_add, sub_add_cancel]

/-- **Shift-retention inequality on a circle arc**: rotating any subset `S ⊆ UnitAddCircle` forward
by `0 ≤ δ` reduces the real Haar measure of its intersection with `arcIco a b` (`0 ≤ a`, `b ≤ 1`)
by at most `δ`. -/
theorem volume_real_inter_arcIco_sub_le_rotation {a b δ : ℝ} (S : Set UnitAddCircle)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hδ : 0 ≤ δ) :
    volume.real (S ∩ arcIco a b) - δ ≤
      volume.real (rotation (δ : UnitAddCircle) '' S ∩ arcIco a b) := by
  rcases le_or_gt δ (b - a) with hδba | hbaδ
  · have hab_sub : a ≤ b - δ := le_sub_iff_add_le.mpr (le_sub_iff_add_le'.mp hδba)
    have hb_sub : b - δ ≤ b := sub_le_self b hδ
    have hsub : S ∩ arcIco a b ⊆ (S ∩ arcIco a (b - δ)) ∪ arcIco (b - δ) b := by
      rw [← arcIco_union_arcIco hab_sub hb_sub, Set.inter_union_distrib_left]
      exact Set.union_subset_union_right _ Set.inter_subset_right
    have hle₁ : volume.real (S ∩ arcIco a b) ≤
        volume.real (S ∩ arcIco a (b - δ)) + volume.real (arcIco (b - δ) b) :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    have htail : volume.real (arcIco (b - δ) b) = δ := by
      rw [volume_real_arcIco (ha.trans hab_sub) hb_sub hb, sub_sub_cancel]
    have hrot_sub :
        rotation (δ : UnitAddCircle) '' (S ∩ arcIco a (b - δ)) ⊆
          rotation (δ : UnitAddCircle) '' S ∩ arcIco a b := by
      rw [Set.image_inter (rotation_injective _), rotation_arcIco, sub_add_cancel]
      exact Set.inter_subset_inter_right _ (arcIco_subset_arcIco (le_add_of_nonneg_right hδ) le_rfl)
    have hkeep : volume.real (S ∩ arcIco a (b - δ)) ≤
        volume.real (rotation (δ : UnitAddCircle) '' S ∩ arcIco a b) := by
      rw [← volume_real_rotation_image (δ : UnitAddCircle) (S ∩ arcIco a (b - δ))]
      exact measureReal_mono hrot_sub
    linarith
  · rcases le_or_gt a b with hab | hba
    · have hle : volume.real (S ∩ arcIco a b) ≤ b - a :=
        (measureReal_mono Set.inter_subset_right).trans_eq (volume_real_arcIco ha hab hb)
      have hnonneg : 0 ≤ volume.real (rotation (δ : UnitAddCircle) '' S ∩ arcIco a b) :=
        measureReal_nonneg
      linarith
    · rw [arcIco_eq_empty_of_le hba.le, Set.inter_empty, Set.inter_empty, measureReal_empty]
      linarith

/-! ### 4. Geometric partition of `UnitAddCircle` -/

/-- Partial geometric sum `S_k = ∑_{j = 0}^{r - 1} (1 / k)^j` normalizing the `r`-part geometric
partition of `UnitAddCircle`. -/
noncomputable def geomSum (r k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range r, (1 / (k : ℝ)) ^ j

/-- Definitional expansion of `geomSum`. -/
theorem geomSum_def (r k : ℕ) : geomSum r k = ∑ j ∈ Finset.range r, (1 / (k : ℝ)) ^ j := by
  rfl

@[simp, grind =]
theorem geomSum_zero_left (k : ℕ) : geomSum 0 k = 0 := by
  simp [geomSum_def]

@[simp, grind =]
theorem geomSum_one_left (k : ℕ) : geomSum 1 k = 1 := by
  simp [geomSum_def]

/-- Step identity `geomSum (r + 1) k = geomSum r k + (1 / k) ^ r`. -/
theorem geomSum_succ (r k : ℕ) : geomSum (r + 1) k = geomSum r k + (1 / (k : ℝ)) ^ r := by
  rw [geomSum_def, geomSum_def, Finset.sum_range_succ]

/-- `geomSum r k` is always nonnegative. -/
theorem geomSum_nonneg (r k : ℕ) : 0 ≤ geomSum r k :=
  Finset.sum_nonneg fun j _ ↦ pow_nonneg (by positivity) j

/-- For `1 ≤ r`, `1 ≤ geomSum r k`. -/
theorem one_le_geomSum {r : ℕ} (hr : 1 ≤ r) (k : ℕ) : 1 ≤ geomSum r k := by
  have h0 : 0 ∈ Finset.range r := Finset.mem_range.mpr hr
  calc (1 : ℝ) = (1 / (k : ℝ)) ^ 0 := by simp
    _ ≤ geomSum r k :=
      Finset.single_le_sum (fun j _ ↦ pow_nonneg (by positivity) j) h0

/-- For `1 ≤ r`, `geomSum r k` is strictly positive. -/
theorem geomSum_pos {r : ℕ} (hr : 1 ≤ r) (k : ℕ) : 0 < geomSum r k :=
  zero_lt_one.trans_le (one_le_geomSum hr k)

/-- For `2 ≤ r` and `1 ≤ k`, `1 < geomSum r k`. -/
theorem one_lt_geomSum {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) : 1 < geomSum r k := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range r := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  calc (1 : ℝ) < 1 + 1 / (k : ℝ) := lt_add_of_pos_right 1 (one_div_pos.mpr hk_pos)
    _ = ∑ j ∈ ({0, 1} : Finset ℕ), (1 / (k : ℝ)) ^ j := by simp
    _ ≤ geomSum r k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ pow_nonneg (by positivity) j

/-- For `2 ≤ k`, the partial geometric sum `geomSum r k` is at most `k / (k - 1)`. -/
theorem geomSum_le_div_sub_one (r : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    geomSum r k ≤ (k : ℝ) / ((k : ℝ) - 1) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hk1_pos : 0 < (k : ℝ) - 1 := by linarith
  have hgeom : (1 - 1 / (k : ℝ)) * geomSum r k = 1 - (1 / (k : ℝ)) ^ r := by
    induction r with
    | zero => simp
    | succ n ih =>
      rw [geomSum_succ, mul_add, ih, pow_succ]
      ring
  have hpow_nonneg : 0 ≤ (1 / (k : ℝ)) ^ r := pow_nonneg (by positivity) r
  have hmul : ((k : ℝ) - 1) * geomSum r k ≤ (k : ℝ) := by
    have h1 : ((k : ℝ) - 1) * geomSum r k = (k : ℝ) * ((1 - 1 / (k : ℝ)) * geomSum r k) := by
      field_simp [hk_pos.ne']
    rw [h1, hgeom]
    nlinarith
  rwa [le_div_iff₀ hk1_pos, mul_comm]

/-- Length `Δ_{i+1} = (1 / S_k) / k^i` of the `i`-th interval (0-indexed) in the geometric
partition of `UnitAddCircle`. -/
noncomputable def geomLength (r k i : ℕ) : ℝ :=
  (1 / geomSum r k) / (k : ℝ) ^ i

/-- Definitional expansion of `geomLength`. -/
theorem geomLength_def (r k i : ℕ) :
    geomLength r k i = (1 / geomSum r k) / (k : ℝ) ^ i := by
  rfl

@[simp, grind =]
theorem geomLength_zero (r k : ℕ) : geomLength r k 0 = 1 / geomSum r k := by
  simp [geomLength_def]

/-- Multiplicative step recurrence `geomLength r k (i + 1) = geomLength r k i / k`. -/
theorem geomLength_succ (r k i : ℕ) :
    geomLength r k (i + 1) = geomLength r k i / (k : ℝ) := by
  rw [geomLength_def, geomLength_def, pow_succ]
  ring

/-- Product expansion `geomLength r k (i + j) = geomLength r k i * (1 / k) ^ j`. -/
theorem geomLength_add (r k i j : ℕ) :
    geomLength r k (i + j) = geomLength r k i * (1 / (k : ℝ)) ^ j := by
  rw [geomLength_def, geomLength_def, pow_add, one_div_pow]
  ring

/-- `geomLength r k i` is always nonnegative. -/
theorem geomLength_nonneg (r k i : ℕ) : 0 ≤ geomLength r k i :=
  div_nonneg (one_div_nonneg.mpr (geomSum_nonneg r k)) (pow_nonneg (Nat.cast_nonneg k) i)

/-- For `1 ≤ r` and `1 ≤ k`, every geometric interval length `geomLength r k i` is strictly
positive. -/
theorem geomLength_pos {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (i : ℕ) :
    0 < geomLength r k i :=
  div_pos (one_div_pos.mpr (geomSum_pos hr k)) (pow_pos (Nat.cast_pos.mpr hk) i)

/-- Normalization identity `∑_{i = 0}^{r - 1} geomLength r k i = 1` for `1 ≤ r`. -/
theorem sum_geomLength_eq_one {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ∑ i ∈ Finset.range r, geomLength r k i = 1 := by
  have h_eq : ∀ i, geomLength r k i = (1 / geomSum r k) * (1 / (k : ℝ)) ^ i := fun i ↦ by
    simpa using geomLength_add r k 0 i
  simp_rw [h_eq, ← Finset.mul_sum, ← geomSum_def]
  exact one_div_mul_cancel (geomSum_pos hr k).ne'

/-- Tail geometric length estimate: for `2 ≤ k`, the sum of `geomLength r k j` over
`s + 1 ≤ j < r` is at most `geomLength r k s / (k - 1)`. -/
theorem sum_Ico_geomLength_le {k : ℕ} (hk : 2 ≤ k) (r s : ℕ) :
    ∑ j ∈ Finset.Ico (s + 1) r, geomLength r k j ≤ geomLength r k s / ((k : ℝ) - 1) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hk1_pos : 0 < (k : ℝ) - 1 := by linarith
  rcases le_or_gt r (s + 1) with hrs | hrs
  · rw [Finset.Ico_eq_empty_of_le hrs, Finset.sum_empty]
    exact div_nonneg (geomLength_nonneg r k s) hk1_pos.le
  · have h_reindex :
        ∑ j ∈ Finset.Ico (s + 1) r, geomLength r k j =
          geomLength r k (s + 1) * geomSum (r - (s + 1)) k := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp_rw [geomLength_add r k (s + 1), ← Finset.mul_sum, ← geomSum_def]
    rw [h_reindex, geomLength_succ]
    calc geomLength r k s / (k : ℝ) * geomSum (r - (s + 1)) k
        ≤ geomLength r k s / (k : ℝ) * ((k : ℝ) / ((k : ℝ) - 1)) := by
          gcongr
          · exact div_nonneg (geomLength_nonneg r k s) hk_pos.le
          · exact geomSum_le_div_sub_one (r - (s + 1)) hk
      _ = geomLength r k s / ((k : ℝ) - 1) := by
          field_simp [hk_pos.ne', hk1_pos.ne']

/-- Cumulative endpoint `u_{i+1} = ∑_{j = 0}^{i - 1} Δ_{j+1}` (0-indexed) of the geometric
partition of `UnitAddCircle`. -/
noncomputable def geomEndpoint (r k i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, geomLength r k j

/-- Definitional expansion of `geomEndpoint`. -/
theorem geomEndpoint_def (r k i : ℕ) :
    geomEndpoint r k i = ∑ j ∈ Finset.range i, geomLength r k j := by
  rfl

@[simp, grind =]
theorem geomEndpoint_zero (r k : ℕ) : geomEndpoint r k 0 = 0 := by
  simp [geomEndpoint_def]

/-- Additive step identity `geomEndpoint r k (i + 1) = geomEndpoint r k i + geomLength r k i`. -/
theorem geomEndpoint_succ (r k i : ℕ) :
    geomEndpoint r k (i + 1) = geomEndpoint r k i + geomLength r k i := by
  rw [geomEndpoint_def, geomEndpoint_def, Finset.sum_range_succ]

@[simp, grind =]
theorem geomEndpoint_succ_sub (r k i : ℕ) :
    geomEndpoint r k (i + 1) - geomEndpoint r k i = geomLength r k i := by
  rw [geomEndpoint_succ]
  ring

/-- For `1 ≤ r`, the terminal endpoint `geomEndpoint r k r` equals `1`. -/
theorem geomEndpoint_eq_one {r : ℕ} (hr : 1 ≤ r) (k : ℕ) : geomEndpoint r k r = 1 :=
  sum_geomLength_eq_one hr k

/-- Every cumulative endpoint `geomEndpoint r k i` is nonnegative. -/
theorem geomEndpoint_nonneg (r k i : ℕ) : 0 ≤ geomEndpoint r k i :=
  Finset.sum_nonneg fun j _ ↦ geomLength_nonneg r k j

/-- `i ↦ geomEndpoint r k i` is monotone. -/
theorem geomEndpoint_mono (r k : ℕ) : Monotone (geomEndpoint r k) :=
  monotone_nat_of_le_succ fun i ↦ by
    rw [geomEndpoint_succ]
    linarith [geomLength_nonneg r k i]

/-- For `1 ≤ r` and `1 ≤ k`, `i ↦ geomEndpoint r k i` is strictly increasing. -/
theorem geomEndpoint_strictMono {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    StrictMono (geomEndpoint r k) :=
  strictMono_nat_of_lt_succ fun i ↦ by
    rw [geomEndpoint_succ]
    linarith [geomLength_pos hr hk i]

/-- For `i ≤ r`, the cumulative endpoint `geomEndpoint r k i` is at most `1`. -/
theorem geomEndpoint_le_one (r k : ℕ) {i : ℕ} (hi : i ≤ r) : geomEndpoint r k i ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Nat.eq_zero_of_le_zero hi, geomEndpoint_zero]
    exact zero_le_one
  · exact (geomEndpoint_mono r k hi).trans_eq (geomEndpoint_eq_one hr k)

/-- The `i`-th piece `E_{i+1} = [u_{i+1}, u_{i+2})` (0-indexed by `i : Fin r`) of the geometric
partition of `UnitAddCircle`. -/
noncomputable def geomPart (r k : ℕ) (i : Fin r) : Set UnitAddCircle :=
  arcIco (geomEndpoint r k i) (geomEndpoint r k (i + 1))

/-- Definitional expansion of `geomPart`. -/
theorem geomPart_def (r k : ℕ) (i : Fin r) :
    geomPart r k i = arcIco (geomEndpoint r k i) (geomEndpoint r k (i + 1)) := by
  rfl

/-- Every piece `geomPart r k i` of the geometric partition is measurable. -/
@[measurability]
theorem measurableSet_geomPart (r k : ℕ) (i : Fin r) : MeasurableSet (geomPart r k i) :=
  measurableSet_arcIco

/-- Distinct pieces of `geomPart r k` are disjoint. -/
theorem disjoint_geomPart {r k : ℕ} {i j : Fin r} (hij : i ≠ j) :
    Disjoint (geomPart r k i) (geomPart r k j) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact disjoint_arcIco_of_le (geomEndpoint_nonneg r k i)
      (geomEndpoint_mono r k (Nat.succ_le_of_lt hlt))
      (geomEndpoint_le_one r k (Nat.succ_le_of_lt j.isLt))
  · exact (hij rfl).elim
  · exact (disjoint_arcIco_of_le (geomEndpoint_nonneg r k j)
      (geomEndpoint_mono r k (Nat.succ_le_of_lt hgt))
      (geomEndpoint_le_one r k (Nat.succ_le_of_lt i.isLt))).symm

/-- The family `geomPart r k` is pairwise disjoint. -/
theorem pairwise_disjoint_geomPart (r k : ℕ) :
    Pairwise (Function.onFun Disjoint (geomPart r k)) :=
  fun _ _ hij ↦ disjoint_geomPart hij

/-- For `1 ≤ r`, the pieces `geomPart r k i` (`i : Fin r`) cover `UnitAddCircle`. -/
theorem iUnion_geomPart_eq_univ {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (⋃ i : Fin r, geomPart r k i) = Set.univ := by
  rw [show (⋃ i : Fin r, geomPart r k i) = arcIco (geomEndpoint r k 0) (geomEndpoint r k r) from
      iUnion_arcIco_eq r (geomEndpoint_mono r k),
    geomEndpoint_zero, geomEndpoint_eq_one hr k, arcIco_zero_one]

/-- For `1 ≤ r`, `geomPart r k` is a measurable finite partition of `UnitAddCircle`. -/
theorem isMeasurableFinPartition_geomPart {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    MeasureTheory.IsMeasurableFinPartition (geomPart r k) :=
  isMeasurableFinPartition_iff.mpr
    ⟨measurableSet_geomPart r k, pairwise_disjoint_geomPart r k, iUnion_geomPart_eq_univ hr k⟩

/-- Haar measure of the `i`-th geometric partition piece `geomPart r k i`. -/
@[simp]
theorem volume_geomPart (r k : ℕ) (i : Fin r) :
    volume (geomPart r k i) = ENNReal.ofReal (geomLength r k i) := by
  rw [geomPart_def,
    volume_arcIco (geomEndpoint_nonneg r k i) (geomEndpoint_le_one r k (Nat.succ_le_of_lt i.isLt)),
    geomEndpoint_succ_sub]

/-- Real-valued Haar measure of the `i`-th geometric partition piece `geomPart r k i`. -/
@[simp]
theorem volume_real_geomPart (r k : ℕ) (i : Fin r) :
    volume.real (geomPart r k i) = geomLength r k i := by
  rw [Measure.real, volume_geomPart, ENNReal.toReal_ofReal (geomLength_nonneg r k i)]

/-- For `1 ≤ k`, every geometric partition piece `geomPart r k i` has strictly positive real Haar
measure. -/
theorem volume_real_geomPart_pos {r k : ℕ} (hk : 1 ≤ k) (i : Fin r) :
    0 < volume.real (geomPart r k i) := by
  rw [volume_real_geomPart]
  exact geomLength_pos (Nat.succ_le_of_lt (Fin.pos i)) hk i

/-- For `2 ≤ r` and `1 ≤ k`, every geometric partition piece `geomPart r k i` has real Haar
measure strictly less than `1`. -/
theorem volume_real_geomPart_lt_one {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (i : Fin r) :
    volume.real (geomPart r k i) < 1 := by
  rw [volume_real_geomPart, geomLength_def]
  have hS : 1 < geomSum r k := one_lt_geomSum hr hk
  have hk_pow : 1 ≤ (k : ℝ) ^ (i : ℕ) := one_le_pow₀ (Nat.one_le_cast.mpr hk)
  calc (1 / geomSum r k) / (k : ℝ) ^ (i : ℕ)
      ≤ (1 / geomSum r k) / 1 := by gcongr
    _ = 1 / geomSum r k := div_one _
    _ < 1 := div_lt_one (zero_lt_one.trans hS) |>.mpr hS

/-- Shift-retention inequality specialized to a geometric partition piece `geomPart r k i`. -/
theorem volume_real_inter_geomPart_sub_le_rotation {r k : ℕ} (i : Fin r)
    (S : Set UnitAddCircle) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real (S ∩ geomPart r k i) - δ ≤
      volume.real (rotation (δ : UnitAddCircle) '' S ∩ geomPart r k i) :=
  volume_real_inter_arcIco_sub_le_rotation S (geomEndpoint_nonneg r k i)
    (geomEndpoint_le_one r k (Nat.succ_le_of_lt i.isLt)) hδ

end Papers.arxiv_2512_00935
