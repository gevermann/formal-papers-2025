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

public import Papers.arxiv_2512_00935.CircleRaimi

/-!
# Raimi's Theorem on the $n$-Dimensional Torus

Formalization under standard Lean axioms of Raimi's partition theorem on the $n$-dimensional
torus `UnitAddTorus (Fin n)` (`n ≥ 1`) and its product-space slicing proof from Hunseok Kang,
Doowon Koh, and Dung The Tran, *Raimi's theorem for the $n$-dimensional torus*
(`arXiv:2512.00935`, `main_revised.tex`, Section 1 and Section 3):

1. **Translations on the unit torus** (`Papers.«arxiv-2512.00935».translation`): the group
   translation `R_θ(x) = x + θ` on `UnitAddTorus d`, its additive action laws on points and sets,
   continuity, measurability, and preservation of the normalized Haar probability measure `volume`.
2. **Cylinder geometric partitions and Fubini slicing**
   (`Papers.«arxiv-2512.00935».cylinderGeomPart`,
   `Papers.«arxiv-2512.00935».isMeasurableFinPartition_cylinderGeomPart`,
   `Papers.«arxiv-2512.00935».exists_circle_slicing_partition`,
   `Papers.«arxiv-2512.00935».exists_translation_cylinderGeomPart_lower`): lifting the
   geometric circle partition `Papers.«arxiv-2512.00935».geomPart r k` along the first coordinate
   of `UnitAddTorus (Fin n)`, slicing an arbitrary finite measurable cover
   `F : Fin t → Set (UnitAddTorus (Fin n))` along
   `UnitAddTorus (Fin (d + 1)) ≃ᵐ UnitAddCircle × UnitAddTorus (Fin d)` via
   `MeasurableEquiv.piFinSuccAbove`, constructing the minimal-index measurable circle partition
   where fiber measure is at least `1 / t`, and deducing the Tonelli overlap lower bound under
   first-coordinate translations `Pi.single ⟨0, hn⟩ θ₁`.
3. **Raimi's theorem on the $n$-dimensional torus**
   (`Papers.«arxiv-2512.00935».exists_partition_torus_raimi`,
   `Papers.«arxiv-2512.00935».exists_isMeasurableFinPartition_torus_raimi`,
   `Papers.«arxiv-2512.00935».exists_partition_torus_raimi_real`) and a genuine two-dimensional
   non-vacuity specialization (`Papers.«arxiv-2512.00935».exists_translation_two_torus_cover`) on
   `UnitAddTorus (Fin 2)` with a second-coordinate dyadic cover transverse to the
   first-coordinate cylinder partition.

## Main declarations

* `Papers.«arxiv-2512.00935».translation`, `Papers.«arxiv-2512.00935».translation_def`,
  `Papers.«arxiv-2512.00935».translation_apply`, `Papers.«arxiv-2512.00935».translation_zero`,
  `Papers.«arxiv-2512.00935».translation_add`,
  `Papers.«arxiv-2512.00935».continuous_translation`,
  `Papers.«arxiv-2512.00935».measurable_translation`,
  `Papers.«arxiv-2512.00935».measurePreserving_translation`,
  `Papers.«arxiv-2512.00935».volume_translation_image`,
  `Papers.«arxiv-2512.00935».volume_real_translation_image`
* `Papers.«arxiv-2512.00935».cylinderGeomPart`,
  `Papers.«arxiv-2512.00935».cylinderGeomPart_def`,
  `Papers.«arxiv-2512.00935».mem_cylinderGeomPart_iff`,
  `Papers.«arxiv-2512.00935».measurableSet_cylinderGeomPart`,
  `Papers.«arxiv-2512.00935».pairwise_disjoint_cylinderGeomPart`,
  `Papers.«arxiv-2512.00935».iUnion_cylinderGeomPart_eq_univ`,
  `Papers.«arxiv-2512.00935».isMeasurableFinPartition_cylinderGeomPart`,
  `Papers.«arxiv-2512.00935».volume_cylinderGeomPart`,
  `Papers.«arxiv-2512.00935».volume_real_cylinderGeomPart`
* `Papers.«arxiv-2512.00935».exists_circle_slicing_partition`,
  `Papers.«arxiv-2512.00935».exists_translation_cylinderGeomPart_lower`
* `Papers.«arxiv-2512.00935».exists_partition_torus_raimi_real`,
  `Papers.«arxiv-2512.00935».exists_partition_torus_raimi`,
  `Papers.«arxiv-2512.00935».exists_isMeasurableFinPartition_torus_raimi`,
  `Papers.«arxiv-2512.00935».exists_translation_two_torus_cover`

## Source correspondence

* Section 1 (`main_revised.tex`, lines 163–174): `Papers.«arxiv-2512.00935».translation`,
  `Papers.«arxiv-2512.00935».measurePreserving_translation`,
  `Papers.«arxiv-2512.00935».volume_translation_image`.
* Section 3 product cylinder partition and Fubini slicing proof (`main_revised.tex`,
  lines 604–674, `\eqref{step1}`): `Papers.«arxiv-2512.00935».cylinderGeomPart`,
  `Papers.«arxiv-2512.00935».isMeasurableFinPartition_cylinderGeomPart`,
  `Papers.«arxiv-2512.00935».exists_circle_slicing_partition`,
  `Papers.«arxiv-2512.00935».exists_translation_cylinderGeomPart_lower`.
* Theorem 1.4 (`\label{thm:general-case}`, `main_revised.tex`, lines 182–194) and Theorem 3.1
  (`\label{theorem-restate-general}`, `main_revised.tex`, lines 596–601):
  `Papers.«arxiv-2512.00935».exists_partition_torus_raimi_real`,
  `Papers.«arxiv-2512.00935».exists_partition_torus_raimi`,
  `Papers.«arxiv-2512.00935».exists_isMeasurableFinPartition_torus_raimi`,
  `Papers.«arxiv-2512.00935».exists_translation_two_torus_cover`.
-/

public section

namespace Papers.arxiv_2512_00935

open Function MeasureTheory Set
open scoped ENNReal

/-! ### 1. Translations on the unit torus -/

/-- Translation on the unit additive torus `UnitAddTorus d = d → UnitAddCircle` by vector `θ`,
sending `x` to `x + θ`. -/
def translation {d : Type*} (θ x : UnitAddTorus d) : UnitAddTorus d :=
  x + θ

/-- Definitional expansion of `translation`. -/
theorem translation_def {d : Type*} (θ : UnitAddTorus d) :
    translation θ = fun x ↦ x + θ := by
  rfl

@[simp, grind =]
theorem translation_apply {d : Type*} (θ x : UnitAddTorus d) :
    translation θ x = x + θ := by
  rfl

@[simp]
theorem translation_zero {d : Type*} : translation (0 : UnitAddTorus d) = id := by
  funext x
  simp

/-- Translating by `θ₁ + θ₂` applies `translation θ₁` followed by `translation θ₂`. -/
theorem translation_add {d : Type*} (θ₁ θ₂ x : UnitAddTorus d) :
    translation (θ₁ + θ₂) x = translation θ₂ (translation θ₁ x) := by
  simp [add_assoc]

/-- Set-image form of `translation_add`: translating a subset by `θ₁ + θ₂` equals translating
first by `θ₁` and then by `θ₂`. -/
theorem translation_add_image {d : Type*} (θ₁ θ₂ : UnitAddTorus d) (s : Set (UnitAddTorus d)) :
    translation (θ₁ + θ₂) '' s = translation θ₂ '' (translation θ₁ '' s) := by
  rw [← Set.image_comp]
  congr 1
  funext x
  exact translation_add θ₁ θ₂ x

/-- `translation θ` is injective for every `θ`. -/
theorem translation_injective {d : Type*} (θ : UnitAddTorus d) :
    Function.Injective (translation θ) :=
  add_left_injective θ

/-- Membership in the translated set `translation θ '' s` is equivalent to `x - θ ∈ s`. -/
theorem mem_translation_image {d : Type*} {θ x : UnitAddTorus d} {s : Set (UnitAddTorus d)} :
    x ∈ translation θ '' s ↔ x - θ ∈ s := by
  simp [sub_eq_add_neg]

/-- The image of `s` under `translation θ` equals the preimage of `s` under `x ↦ x - θ`. -/
theorem translation_image_eq_preimage_sub {d : Type*} (θ : UnitAddTorus d)
    (s : Set (UnitAddTorus d)) :
    translation θ '' s = (fun x ↦ x - θ) ⁻¹' s := by
  ext x
  exact mem_translation_image

/-- `translation θ` is continuous on `UnitAddTorus d`. -/
@[fun_prop]
theorem continuous_translation {d : Type*} (θ : UnitAddTorus d) :
    Continuous (translation θ) := by
  rw [translation_def]
  fun_prop

/-- `translation θ` is measurable with respect to the product measurable space on
`UnitAddTorus d`. -/
@[fun_prop]
theorem measurable_translation {d : Type*} (θ : UnitAddTorus d) :
    Measurable (translation θ) := by
  rw [translation_def]
  refine Measurable.of_eval fun i ↦ ?_
  simpa only [Function.comp_def, Pi.add_apply, ← rotation_apply] using
    (measurable_rotation (θ i)).comp (measurable_pi_apply i)

private def translationMeasurableEquiv {d : Type*} (θ : UnitAddTorus d) :
    UnitAddTorus d ≃ᵐ UnitAddTorus d where
  toEquiv := Equiv.addRight θ
  measurable_toFun := measurable_translation θ
  measurable_invFun := measurable_translation (-θ)

/-- `translation θ` is a measurable embedding. -/
theorem measurableEmbedding_translation {d : Type*} (θ : UnitAddTorus d) :
    MeasurableEmbedding (translation θ) :=
  (translationMeasurableEquiv θ).measurableEmbedding

/-- Images of measurable subsets of `UnitAddTorus d` under `translation θ` are measurable. -/
theorem measurableSet_translation_image {d : Type*} {θ : UnitAddTorus d}
    {s : Set (UnitAddTorus d)} (hs : MeasurableSet s) :
    MeasurableSet (translation θ '' s) :=
  (measurableEmbedding_translation θ).measurableSet_image.mpr hs

/-- On a finite-dimensional torus `UnitAddTorus d` (`[Fintype d]`), `translation θ` preserves the
Haar probability measure `volume`. -/
theorem measurePreserving_translation {d : Type*} [Fintype d] (θ : UnitAddTorus d) :
    MeasurePreserving (translation θ) volume volume := by
  have heq : translation θ = fun (a : d → UnitAddCircle) (i : d) ↦
      rotation (θ i) (a i) := by
    funext a i
    simp [rotation_apply]
  rw [heq]
  exact volume_preserving_pi (fun i : d ↦ measurePreserving_rotation (θ i))

/-- Haar measure `volume` on `UnitAddTorus d` (`[Fintype d]`) is invariant under `translation θ`
on arbitrary subsets. -/
theorem volume_translation_image {d : Type*} [Fintype d] (θ : UnitAddTorus d)
    (s : Set (UnitAddTorus d)) :
    volume (translation θ '' s) = volume s := by
  have heq : translation θ '' s = translation (-θ) ⁻¹' s := by
    rw [translation_image_eq_preimage_sub]
    ext x
    simp [sub_eq_add_neg]
  rw [heq]
  exact (measurePreserving_translation (-θ)).measure_preimage_emb
    (measurableEmbedding_translation (-θ)) s

/-- Real-valued Haar measure `volume.real` on `UnitAddTorus d` (`[Fintype d]`) is invariant under
`translation θ` on arbitrary subsets. -/
theorem volume_real_translation_image {d : Type*} [Fintype d] (θ : UnitAddTorus d)
    (s : Set (UnitAddTorus d)) :
    volume.real (translation θ '' s) = volume.real s := by
  rw [Measure.real, Measure.real, volume_translation_image]

/-! ### 2. Cylinder geometric partition and product-space Fubini slicing -/

/-- Cylinder lift of the `i`-th circle geometric partition piece `geomPart r k i` along the first
coordinate `⟨0, hn⟩ : Fin n` of `UnitAddTorus (Fin n)`. -/
noncomputable def cylinderGeomPart {n : ℕ} (hn : 1 ≤ n) (r k : ℕ) (i : Fin r) :
    Set (UnitAddTorus (Fin n)) :=
  {z : UnitAddTorus (Fin n) | z ⟨0, hn⟩ ∈ geomPart r k i}

/-- Definitional expansion of `cylinderGeomPart`. -/
theorem cylinderGeomPart_def {n : ℕ} (hn : 1 ≤ n) (r k : ℕ) (i : Fin r) :
    cylinderGeomPart hn r k i =
      {z : UnitAddTorus (Fin n) | z ⟨0, hn⟩ ∈ geomPart r k i} := by
  rfl

@[simp, grind =]
theorem mem_cylinderGeomPart_iff {n : ℕ} (hn : 1 ≤ n) (r k : ℕ) (i : Fin r)
    (z : UnitAddTorus (Fin n)) :
    z ∈ cylinderGeomPart hn r k i ↔ z ⟨0, hn⟩ ∈ geomPart r k i :=
  Iff.rfl

/-- Every cylinder piece `cylinderGeomPart hn r k i` is a measurable subset of
`UnitAddTorus (Fin n)`. -/
@[measurability]
theorem measurableSet_cylinderGeomPart {n : ℕ} (hn : 1 ≤ n) (r k : ℕ) (i : Fin r) :
    MeasurableSet (cylinderGeomPart hn r k i) :=
  (measurableSet_geomPart r k i).preimage (measurable_pi_apply (⟨0, hn⟩ : Fin n))

/-- Distinct cylinder pieces `cylinderGeomPart hn r k i` and `cylinderGeomPart hn r k j` are
disjoint. -/
theorem disjoint_cylinderGeomPart {n : ℕ} (hn : 1 ≤ n) {r k : ℕ} {i j : Fin r} (hij : i ≠ j) :
    Disjoint (cylinderGeomPart hn r k i) (cylinderGeomPart hn r k j) :=
  (disjoint_geomPart hij).preimage (fun z : UnitAddTorus (Fin n) ↦ z ⟨0, hn⟩)

/-- The cylinder family `cylinderGeomPart hn r k` is pairwise disjoint. -/
theorem pairwise_disjoint_cylinderGeomPart {n : ℕ} (hn : 1 ≤ n) (r k : ℕ) :
    Pairwise (Disjoint on cylinderGeomPart hn r k) :=
  fun _ _ hij ↦ disjoint_cylinderGeomPart hn hij

/-- For `1 ≤ r`, the cylinder pieces `cylinderGeomPart hn r k i` (`i : Fin r`) cover
`UnitAddTorus (Fin n)`. -/
theorem iUnion_cylinderGeomPart_eq_univ {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (k : ℕ) :
    (⋃ i : Fin r, cylinderGeomPart hn r k i) = Set.univ := by
  ext z
  simp only [Set.mem_iUnion, mem_cylinderGeomPart_iff, Set.mem_univ, iff_true]
  have hz : z ⟨0, hn⟩ ∈ ⋃ i : Fin r, geomPart r k i := by
    rw [iUnion_geomPart_eq_univ hr k]
    exact Set.mem_univ _
  exact Set.mem_iUnion.mp hz

/-- For `1 ≤ n` and `1 ≤ r`, `cylinderGeomPart hn r k` is a measurable finite partition of
`UnitAddTorus (Fin n)`. -/
theorem isMeasurableFinPartition_cylinderGeomPart {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (k : ℕ) :
    MeasureTheory.IsMeasurableFinPartition (cylinderGeomPart hn r k) :=
  isMeasurableFinPartition_iff.mpr
    ⟨measurableSet_cylinderGeomPart hn r k, pairwise_disjoint_cylinderGeomPart hn r k,
      iUnion_cylinderGeomPart_eq_univ hn hr k⟩

/-- Haar measure of each cylinder piece `cylinderGeomPart hn r k i` equals the circle Haar measure
of `geomPart r k i`. -/
@[simp]
theorem volume_cylinderGeomPart {n : ℕ} (hn : 1 ≤ n) (r k : ℕ) (i : Fin r) :
    volume (cylinderGeomPart hn r k i) = volume (geomPart r k i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0
  have he_mp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0
  have hpre :
      cylinderGeomPart hn r k i =
        e ⁻¹' (geomPart r k i ×ˢ (Set.univ : Set (UnitAddTorus (Fin d)))) := by
    ext z
    exact ⟨fun hz ↦ ⟨hz, trivial⟩, fun hz ↦ hz.1⟩
  rw [hpre, he_mp.measure_preimage
      ((measurableSet_geomPart r k i).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, measure_univ, mul_one]

/-- Real-valued Haar measure of each cylinder piece `cylinderGeomPart hn r k i` equals
`geomLength r k i`. -/
@[simp]
theorem volume_real_cylinderGeomPart {n : ℕ} (hn : 1 ≤ n) (r k : ℕ) (i : Fin r) :
    volume.real (cylinderGeomPart hn r k i) = geomLength r k i := by
  rw [Measure.real, volume_cylinderGeomPart, ← Measure.real, volume_real_geomPart]

/-- **Product-torus Fubini slicing lemma**: given `1 ≤ n`, `1 ≤ t`, measurable circle sets
`E₁ : Fin r → Set UnitAddCircle`, and any finite measurable `t`-cover `F` of
`UnitAddTorus (Fin n)`, slicing `F` along `UnitAddTorus (Fin n) ≃ᵐ UnitAddCircle ×
UnitAddTorus (Fin (n - 1))` produces a measurable `t`-partition `C` of `UnitAddCircle` such that
for every `m : Fin t`, circle angle `θ₁ : UnitAddCircle`, and `i : Fin r`, translating `F m` by
the first-coordinate lift `Pi.single ⟨0, hn⟩ θ₁` intersects `{z | z ⟨0, hn⟩ ∈ E₁ i}` in Haar
measure at least `(1 / t) * volume (rotation θ₁ '' C m ∩ E₁ i)`. -/
theorem exists_circle_slicing_partition {n r t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    {E₁ : Fin r → Set UnitAddCircle} (hE₁ : ∀ i, MeasurableSet (E₁ i))
    (F : Fin t → Set (UnitAddTorus (Fin n)))
    (hF_meas : ∀ j, MeasurableSet (F j))
    (hF_cov : Set.univ ⊆ ⋃ j, F j) :
    ∃ C : Fin t → Set UnitAddCircle,
      (∀ m, MeasurableSet (C m)) ∧
      Pairwise (Disjoint on C) ∧
      (⋃ m, C m) = Set.univ ∧
      ∀ (m : Fin t) (θ₁ : UnitAddCircle) (i : Fin r),
        ((1 : ℝ≥0∞) / t) * volume (rotation θ₁ '' C m ∩ E₁ i) ≤
          volume
            (translation (Pi.single ⟨0, hn⟩ θ₁) '' F m ∩
              {z : UnitAddTorus (Fin n) | z ⟨0, hn⟩ ∈ E₁ i}) := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0
  have he_symm_mp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ UnitAddCircle) 0).symm
  -- Step 1: Slice each `F m` into measurable fibers `A m x ⊆ UnitAddTorus (Fin d)`.
  let A (m : Fin t) (x : UnitAddCircle) : Set (UnitAddTorus (Fin d)) :=
    Prod.mk x ⁻¹' (e.symm ⁻¹' F m)
  have hA_meas (m : Fin t) : Measurable (fun x : UnitAddCircle ↦ volume (A m x)) :=
    measurable_measure_prodMk_left ((hF_meas m).preimage e.symm.measurable)
  -- Step 2: By pigeonhole on `Fin t`, for every `x` at least one fiber has measure `≥ 1 / t`.
  have ht_ne : (t : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ht)
  have ht_top : (t : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top t
  have hexists_dense (x : UnitAddCircle) :
      ∃ m₀ : Fin t, (1 : ℝ≥0∞) / t ≤ volume (A m₀ x) := by
    have hcov_x : (Set.univ : Set (UnitAddTorus (Fin d))) ⊆ ⋃ m : Fin t, A m x := by
      intro y _
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hF_cov (Set.mem_univ (e.symm (x, y))))
      exact Set.mem_iUnion.mpr ⟨m, hm⟩
    have hsum_lb :
        ∑ _m ∈ (Finset.univ : Finset (Fin t)), ((1 : ℝ≥0∞) / t) ≤
          ∑ m ∈ (Finset.univ : Finset (Fin t)), volume (A m x) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
        ENNReal.mul_inv_cancel ht_ne ht_top]
      calc (1 : ℝ≥0∞) = volume (Set.univ : Set (UnitAddTorus (Fin d))) := measure_univ.symm
        _ ≤ volume (⋃ m : Fin t, A m x) := measure_mono hcov_x
        _ ≤ ∑ m : Fin t, volume (A m x) := measure_iUnion_fintype_le volume (fun m ↦ A m x)
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin t, (1 : ℝ≥0∞) / t ≤ volume (A m₀ x) := by
      by_contra hnot
      push Not at hnot
      have hsum_lt :
          ∀ (s : Finset (Fin t)), s.Nonempty →
            ∑ m ∈ s, volume (A m x) < ∑ _m ∈ s, ((1 : ℝ≥0∞) / t) := by
        intro s hs
        induction hs using Finset.Nonempty.cons_induction with
        | singleton m =>
          simpa using hnot m
        | cons m s hms _ ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          exact ENNReal.add_lt_add (hnot m) ih
      exact (hsum_lt Finset.univ ⟨⟨0, ht⟩, Finset.mem_univ _⟩).not_ge hsum_lb
    exact ⟨m₀, hm₀⟩
  -- Step 3: Form the minimal-index measurable circle partition `C`.
  let C (m : Fin t) : Set UnitAddCircle :=
    {x : UnitAddCircle | (1 : ℝ≥0∞) / t ≤ volume (A m x)} ∩
      ⋂ m' ∈ Finset.univ.filter (· < m), {x : UnitAddCircle | volume (A m' x) < (1 : ℝ≥0∞) / t}
  have hC_meas (m : Fin t) : MeasurableSet (C m) :=
    (measurableSet_Ici.preimage (hA_meas m)).inter
      (Finset.measurableSet_biInter _ fun m' _ ↦ measurableSet_Iio.preimage (hA_meas m'))
  have hC_disj : Pairwise (Disjoint on C) := by
    intro m₁ m₂ hm
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · have hlt_vol : volume (A m₁ x) < (1 : ℝ≥0∞) / t :=
        Set.mem_iInter₂.mp hx₂.2 m₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      exact hlt_vol.not_ge hx₁.1
    · exact hm rfl
    · have hlt_vol : volume (A m₂ x) < (1 : ℝ≥0∞) / t :=
        Set.mem_iInter₂.mp hx₁.2 m₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      exact hlt_vol.not_ge hx₂.1
  have hC_univ : (⋃ m : Fin t, C m) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let denseIdx : Finset (Fin t) :=
      Finset.univ.filter (fun m : Fin t ↦ (1 : ℝ≥0∞) / t ≤ volume (A m x))
    obtain ⟨m₀, hm₀⟩ := hexists_dense x
    have hne : denseIdx.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₀⟩⟩
    let m_min : Fin t := denseIdx.min' hne
    refine ⟨m_min, (Finset.mem_filter.mp (Finset.min'_mem denseIdx hne)).2, ?_⟩
    refine Set.mem_biInter fun m' hm' ↦ ?_
    have hm'_lt : m' < m_min := (Finset.mem_filter.mp hm').2
    by_contra hnot
    have hm'_mem : m' ∈ denseIdx :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hnot⟩
    exact hm'_lt.not_ge (Finset.min'_le denseIdx m' hm'_mem)
  -- Step 4: Decompose the translated cylinder intersection by Tonelli's theorem.
  refine ⟨C, hC_meas, hC_disj, hC_univ, fun m θ₁ i ↦ ?_⟩
  let θ : UnitAddTorus (Fin (d + 1)) := Pi.single (0 : Fin (d + 1)) θ₁
  have hθ_eq : Pi.single (⟨0, hn⟩ : Fin (d + 1)) θ₁ = θ := rfl
  rw [hθ_eq]
  have hsub_symm (x : UnitAddCircle) (y : UnitAddTorus (Fin d)) :
      e.symm (x, y) - θ = e.symm (x - θ₁, y) := by
    funext j
    dsimp only [θ]
    rw [Pi.sub_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.insertNthEquiv_apply]
    refine Fin.cases ?_ (fun l ↦ ?_) j
    · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same, Pi.single_eq_same]
    · have hsucc : l.succ = (0 : Fin (d + 1)).succAbove l :=
        (congrFun Fin.succAbove_zero l).symm
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero l), sub_zero, hsucc,
        Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  let S : Set (UnitAddTorus (Fin (d + 1))) :=
    translation θ '' F m ∩ {z : UnitAddTorus (Fin (d + 1)) | z ⟨0, hn⟩ ∈ E₁ i}
  have hS_meas : MeasurableSet S :=
    (measurableSet_translation_image (hF_meas m)).inter
      ((hE₁ i).preimage (measurable_pi_apply (⟨0, hn⟩ : Fin (d + 1))))
  have hfiber (x : UnitAddCircle) :
      volume (Prod.mk x ⁻¹' (e.symm ⁻¹' S)) =
        (E₁ i).indicator (fun u : UnitAddCircle ↦ volume (A m (u - θ₁))) x := by
    have hx0 (y : UnitAddTorus (Fin d)) : e.symm (x, y) ⟨0, hn⟩ = x := by
      change e.symm (x, y) 0 = x
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_same]
    by_cases hx : x ∈ E₁ i
    · have hset : Prod.mk x ⁻¹' (e.symm ⁻¹' S) = A m (x - θ₁) := by
        ext y
        simp only [S, A, Set.mem_preimage, Set.mem_inter_iff, mem_translation_image,
          Set.mem_ofPred_eq, hsub_symm, hx0, hx, and_true]
      rw [hset, Set.indicator_of_mem hx]
    · have hset : Prod.mk x ⁻¹' (e.symm ⁻¹' S) = ∅ := by
        ext y
        simp only [S, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, hx0, hx, and_false,
          Set.mem_empty_iff_false]
      rw [hset, measure_empty, Set.indicator_of_notMem hx]
  have hS_lintegral : volume S = ∫⁻ x in E₁ i, volume (A m (x - θ₁)) ∂volume := by
    rw [← he_symm_mp.measure_preimage hS_meas.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply (hS_meas.preimage e.symm.measurable)]
    simp_rw [hfiber]
    exact lintegral_indicator (hE₁ i) _
  let T : Set UnitAddCircle := rotation θ₁ '' C m ∩ E₁ i
  have hT_meas : MeasurableSet T :=
    (measurableSet_rotation_image (hC_meas m)).inter (hE₁ i)
  calc ((1 : ℝ≥0∞) / t) * volume T
      = ∫⁻ _x in T, ((1 : ℝ≥0∞) / t) ∂volume := (setLIntegral_const T ((1 : ℝ≥0∞) / t)).symm
    _ ≤ ∫⁻ x in T, volume (A m (x - θ₁)) ∂volume := by
        refine setLIntegral_mono' hT_meas fun x hx ↦ ?_
        exact (mem_rotation_image.mp hx.1).1
    _ ≤ ∫⁻ x in E₁ i, volume (A m (x - θ₁)) ∂volume :=
        lintegral_mono_set Set.inter_subset_right
    _ = volume S := hS_lintegral.symm

/-- **Quantitative torus Raimi cylinder cover bound**: for `1 ≤ n`, `2 ≤ r`, `1 ≤ t`,
`1 + 2 ^ (r + 4) * t ≤ k`, and any finite measurable `t`-cover `F` of `UnitAddTorus (Fin n)`,
there exist a cover index `m : Fin t` and a first-coordinate circle angle `θ₁ : UnitAddCircle`
such that translating `F m` by `Pi.single ⟨0, hn⟩ θ₁` intersects every cylinder partition piece
`cylinderGeomPart hn r k i` in real Haar measure at least
`((1 / t) ^ 2 / 2 ^ (i + 6)) * geomLength r k i`. -/
theorem exists_translation_cylinderGeomPart_lower {n r t k : ℕ}
    (hn : 1 ≤ n) (hr : 2 ≤ r) (ht : 1 ≤ t) (hk : 1 + 2 ^ (r + 4) * t ≤ k)
    (F : Fin t → Set (UnitAddTorus (Fin n)))
    (hF_meas : ∀ j, MeasurableSet (F j))
    (hF_cov : Set.univ ⊆ ⋃ j, F j) :
    ∃ (m : Fin t) (θ₁ : UnitAddCircle),
      ∀ i : Fin r,
        ((1 : ℝ) / t) ^ 2 / 2 ^ ((i : ℕ) + 6) * geomLength r k i ≤
          volume.real
            (translation (Pi.single ⟨0, hn⟩ θ₁) '' F m ∩ cylinderGeomPart hn r k i) := by
  obtain ⟨C, hC_meas, -, hC_univ, hC_slice⟩ :=
    exists_circle_slicing_partition hn ht (measurableSet_geomPart r k) F hF_meas hF_cov
  obtain ⟨m, θ₁, hmθ₁⟩ :=
    exists_rotation_geomPart_lower_bound hr ht hk C hC_meas hC_univ.symm.subset
  refine ⟨m, θ₁, fun i ↦ ?_⟩
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  let c : ℝ := ((1 : ℝ) / t) / 2 ^ ((i : ℕ) + 6) * geomLength r k i
  have hofReal_div : ENNReal.ofReal ((1 : ℝ) / t) = (1 : ℝ≥0∞) / t := by
    rw [ENNReal.ofReal_div_of_pos ht_pos, ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  have hofReal_c :
      ENNReal.ofReal c ≤ volume (rotation θ₁ '' C m ∩ geomPart r k i) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hmθ₁ i)
  have hprod_ennreal :
      ENNReal.ofReal (((1 : ℝ) / t) * c) ≤
        ENNReal.ofReal
          (volume.real
            (translation (Pi.single ⟨0, hn⟩ θ₁) '' F m ∩ cylinderGeomPart hn r k i)) := by
    rw [ENNReal.ofReal_mul (by positivity), hofReal_div, ofReal_measureReal, cylinderGeomPart_def]
    exact (mul_le_mul_right hofReal_c ((1 : ℝ≥0∞) / t)).trans (hC_slice m θ₁ i)
  have hreal_le :
      ((1 : ℝ) / t) * c ≤
        volume.real (translation (Pi.single ⟨0, hn⟩ θ₁) '' F m ∩ cylinderGeomPart hn r k i) :=
    (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp hprod_ennreal
  have halg :
      ((1 : ℝ) / t) ^ 2 / 2 ^ ((i : ℕ) + 6) * geomLength r k i = ((1 : ℝ) / t) * c := by
    dsimp only [c]
    ring
  rwa [halg]

/-! ### 3. Raimi's theorem on the $n$-dimensional torus -/

/-- Real-measure form of Raimi's theorem on the `n`-dimensional torus (`n ≥ 1`): for integers
`r, t ≥ 2`, there exists a measurable `r`-element partition `E` of `UnitAddTorus (Fin n)` such
that for every finite measurable `t`-cover `F` of `UnitAddTorus (Fin n)`, some translated cover
piece `translation θ '' F m` intersects every `E i` in strictly positive real Haar measure. -/
theorem exists_partition_torus_raimi_real {n r t : ℕ}
    (hn : 1 ≤ n) (hr : 2 ≤ r) (ht : 2 ≤ t) :
    ∃ E : Fin r → Set (UnitAddTorus (Fin n)),
      (∀ i, MeasurableSet (E i)) ∧
      Pairwise (Disjoint on E) ∧
      (⋃ i, E i) = Set.univ ∧
      ∀ F : Fin t → Set (UnitAddTorus (Fin n)),
        (∀ j, MeasurableSet (F j)) →
        Set.univ ⊆ ⋃ j, F j →
        ∃ (m : Fin t) (θ : UnitAddTorus (Fin n)),
          ∀ i : Fin r, 0 < volume.real (translation θ '' F m ∩ E i) := by
  let k : ℕ := 1 + 2 ^ (r + 4) * t
  have hr1 : 1 ≤ r := Nat.le_of_lt hr
  have ht1 : 1 ≤ t := Nat.le_of_lt ht
  have hk1 : 1 ≤ k := Nat.le_add_right 1 _
  refine ⟨cylinderGeomPart hn r k, measurableSet_cylinderGeomPart hn r k,
    pairwise_disjoint_cylinderGeomPart hn r k, iUnion_cylinderGeomPart_eq_univ hn hr1 k,
    fun F hF_meas hF_cov ↦ ?_⟩
  obtain ⟨m, θ₁, hmθ₁⟩ :=
    exists_translation_cylinderGeomPart_lower hn hr ht1 le_rfl F hF_meas hF_cov
  refine ⟨m, Pi.single ⟨0, hn⟩ θ₁, fun i ↦ ?_⟩
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hΔ_pos : 0 < geomLength r k i := geomLength_pos hr1 hk1 i
  have hlb_pos :
      0 < ((1 : ℝ) / t) ^ 2 / 2 ^ ((i : ℕ) + 6) * geomLength r k i := by
    positivity
  exact hlb_pos.trans_le (hmθ₁ i)

/-- **Raimi's theorem on the `n`-dimensional torus**: for `1 ≤ n` and integers `r, t ≥ 2`, there
exists a measurable `r`-element partition `E` of `UnitAddTorus (Fin n)` such that for every finite
measurable `t`-cover `F` of `UnitAddTorus (Fin n)`, there exist an index `m : Fin t` and a torus
translation `θ : UnitAddTorus (Fin n)` whose image `translation θ '' F m` intersects every
partition piece `E i` in strictly positive Haar measure. -/
theorem exists_partition_torus_raimi {n r t : ℕ}
    (hn : 1 ≤ n) (hr : 2 ≤ r) (ht : 2 ≤ t) :
    ∃ E : Fin r → Set (UnitAddTorus (Fin n)),
      (∀ i, MeasurableSet (E i)) ∧
      Pairwise (Disjoint on E) ∧
      (⋃ i, E i) = Set.univ ∧
      ∀ F : Fin t → Set (UnitAddTorus (Fin n)),
        (∀ j, MeasurableSet (F j)) →
        Set.univ ⊆ ⋃ j, F j →
        ∃ (m : Fin t) (θ : UnitAddTorus (Fin n)),
          ∀ i : Fin r, 0 < volume (translation θ '' F m ∩ E i) := by
  obtain ⟨E₁, hE₁_meas, hE₁_disj, hE₁_univ, hE₁_raimi⟩ :=
    exists_partition_circle_raimi hr ht
  let E : Fin r → Set (UnitAddTorus (Fin n)) :=
    fun i ↦ {z : UnitAddTorus (Fin n) | z ⟨0, hn⟩ ∈ E₁ i}
  refine ⟨E, fun i ↦ (hE₁_meas i).preimage (measurable_pi_apply (⟨0, hn⟩ : Fin n)),
    fun _ _ hij ↦ (hE₁_disj hij).preimage (fun z : UnitAddTorus (Fin n) ↦ z ⟨0, hn⟩), ?_,
    fun F hF_meas hF_cov ↦ ?_⟩
  · ext z
    simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hz : z ⟨0, hn⟩ ∈ ⋃ i : Fin r, E₁ i := hE₁_univ.symm ▸ Set.mem_univ _
    exact Set.mem_iUnion.mp hz
  · have ht1 : 1 ≤ t := Nat.le_of_lt ht
    obtain ⟨C, hC_meas, -, hC_univ, hC_slice⟩ :=
      exists_circle_slicing_partition hn ht1 hE₁_meas F hF_meas hF_cov
    obtain ⟨m, θ₁, hmθ₁⟩ := hE₁_raimi C hC_meas hC_univ.symm.subset
    refine ⟨m, Pi.single ⟨0, hn⟩ θ₁, fun i ↦ ?_⟩
    have hfactor_pos : (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / t :=
      ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top t)
    exact (ENNReal.mul_pos hfactor_pos.ne' (hmθ₁ i).ne').trans_le (hC_slice m θ₁ i)

/-- **Raimi's theorem on the `n`-dimensional torus** (bundled measurable finite partition form):
for `1 ≤ n` and integers `r, t ≥ 2`, there exists a measurable finite partition
`E : Fin r → Set (UnitAddTorus (Fin n))` (`MeasureTheory.IsMeasurableFinPartition E`) such that
for every finite measurable `t`-cover `F` of `UnitAddTorus (Fin n)`, there exist `m : Fin t`
and a torus translation `θ : UnitAddTorus (Fin n)` whose image `translation θ '' F m` intersects
every partition piece `E i` in strictly positive Haar measure. -/
theorem exists_isMeasurableFinPartition_torus_raimi {n r t : ℕ}
    (hn : 1 ≤ n) (hr : 2 ≤ r) (ht : 2 ≤ t) :
    ∃ E : Fin r → Set (UnitAddTorus (Fin n)),
      MeasureTheory.IsMeasurableFinPartition E ∧
      ∀ F : Fin t → Set (UnitAddTorus (Fin n)),
        (∀ j, MeasurableSet (F j)) →
        Set.univ ⊆ ⋃ j, F j →
        ∃ (m : Fin t) (θ : UnitAddTorus (Fin n)),
          ∀ i : Fin r, 0 < volume (translation θ '' F m ∩ E i) := by
  obtain ⟨E, hE_meas, hE_disj, hE_univ, hE_raimi⟩ := exists_partition_torus_raimi hn hr ht
  exact ⟨E, isMeasurableFinPartition_iff.mpr ⟨hE_meas, hE_disj, hE_univ⟩, hE_raimi⟩

/-- Concrete higher-dimensional non-vacuity specialization of `exists_partition_torus_raimi` on
the two-dimensional torus `UnitAddTorus (Fin 2)` (`n = 2`) at `r = 3` and `t = 2`, evaluated on
the second-coordinate dyadic cylinder cover
`![{z | z 1 ∈ arcIco 0 (1 / 2)}, {z | z 1 ∈ arcIco (1 / 2) 1}]`
transverse to the first-coordinate geometric cylinder partition. -/
theorem exists_translation_two_torus_cover :
    ∃ E : Fin 3 → Set (UnitAddTorus (Fin 2)),
      (∀ i, MeasurableSet (E i)) ∧
      Pairwise (Disjoint on E) ∧
      (⋃ i, E i) = Set.univ ∧
      ∃ (m : Fin 2) (θ : UnitAddTorus (Fin 2)),
        ∀ i : Fin 3,
          0 < volume
            (translation θ ''
              (![{z : UnitAddTorus (Fin 2) | z 1 ∈ arcIco 0 (1 / 2)},
                 {z : UnitAddTorus (Fin 2) | z 1 ∈ arcIco (1 / 2) 1}] m) ∩
              E i) := by
  obtain ⟨E, hE_meas, hE_disj, hE_univ, hE_raimi⟩ :=
    exists_partition_torus_raimi (n := 2) (r := 3) (t := 2) (by decide) (by decide) le_rfl
  let F : Fin 2 → Set (UnitAddTorus (Fin 2)) :=
    ![{z : UnitAddTorus (Fin 2) | z 1 ∈ arcIco 0 (1 / 2)},
      {z : UnitAddTorus (Fin 2) | z 1 ∈ arcIco (1 / 2) 1}]
  have hF_meas : ∀ j : Fin 2, MeasurableSet (F j) := by
    intro j
    fin_cases j <;> exact measurableSet_arcIco.preimage (measurable_pi_apply 1)
  have hF_cov : Set.univ ⊆ ⋃ j : Fin 2, F j := by
    intro z _
    have hz : z 1 ∈ arcIco 0 (1 / 2) ∪ arcIco (1 / 2) 1 := by
      rw [arcIco_union_arcIco (by norm_num) (by norm_num), arcIco_zero_one]
      exact Set.mem_univ (z 1)
    rcases hz with hz0 | hz1
    · exact Set.mem_iUnion.mpr ⟨0, hz0⟩
    · exact Set.mem_iUnion.mpr ⟨1, hz1⟩
  obtain ⟨m, θ, hmθ⟩ := hE_raimi F hF_meas hF_cov
  exact ⟨E, hE_meas, hE_disj, hE_univ, m, θ, hmθ⟩

end Papers.arxiv_2512_00935
