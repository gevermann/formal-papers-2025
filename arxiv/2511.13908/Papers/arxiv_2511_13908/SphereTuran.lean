module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mita D. Ramabulana, "Delsarte-type extremal
   problems and convolution roots on homogeneous spaces", arXiv:2511.13908 (v1),
   https://arxiv.org/abs/2511.13908, DOI: https://doi.org/10.1007/s00041-026-10251-5. Original
   paper copyright (c) 2025 Mita D. Ramabulana, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13908.ExtremalExistence

import PaperLib.RepresentationTheory.PositiveDefinite.Basic
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Spherical Turán Problem, `SO(d + 1) / SO(d) ≅ 𝕊^d`, and Corollary 19

This module formalizes the spherical Turán problem on `𝕊^d` (`main.tex:72-86`), its homogeneous
space realization via `SO(d + 1) / SO(d) ≅ 𝕊^d` (`main.tex:448-452`), the `c = π` endpoint
discrepancy (`Errata #4`), and **Corollary 19** (`main.tex:715-716`):

* `sphereStabilizer`, `quotEquivSphere`, `map_quotEquivSphere_quotMeasure`: closed stabilizer
  subgroup `K ≅ SO(d)` of `northPole (d + 1)`, `SO(d + 1)`-equivariant homeomorphism
  `SO(d + 1) ⧸ K ≃ₜ 𝕊^d`, and pushforward identity for normalized Haar/quotient measure.
* `exists_actSphere_pair_or_swap`, `isIsotropicKernel_of_symm_actSphere_invariant`,
  `exists_sphereStabilizer_mul_eq_inv`: 2-point orbit geometry of `SO(d + 1)` on `𝕊^d`, equivalence
  of symmetric `SO(d + 1)`-invariance with `IsIsotropicKernel`, and Gelfand's double-coset
  involution identity `g⁻¹ ∈ K g K` for `d ≥ 2`.
* `TuranSphere_basepoint_indep`: basepoint independence of `TuranSphere d c x` (`main.tex:84-86`).
* `sphereCapSet`, `T_quot_sphereCapSet_eq_TuranSphere`: for `1 ≤ d` and `0 < c < π`, exact equality
  `T_quot (haarProb (SO(d + 1))) (sphereStabilizer d) (sphereCapSet d c) = TuranSphere d c x`.
* `T_quot_sphereCapSet_pi`, `TuranSphere_pi_eq_half`, `sphereCap_endpoint_pi_discrepancy`,
  `nonvacuous_sphereCap_endpoint_pi`: at the antipodal endpoint `c = π`, `sphereCapSet d π = univ`
  yields `T_quot = 1`, whereas `PsiSphereCap d π` enforces `ψ(π) = 0` and yields
  `TuranSphere d π x = 1 / 2` (`1 ≠ 1 / 2`).
* `exists_extremal_TuranSphere` (**Corollary 19**, `main.tex:715-716`): existence of an extremal
  profile `ψ ∈ PsiSphereCap d c` attaining `TuranSphere d c x` for all `1 ≤ d` and `0 < c ≤ π`.
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix.SpecialOrthogonalGroup MeasureTheory MeasureTheory.Measure
open Metric Set TauCeti Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2511_13908

/-! ### 1. Great-Circle Geometry and Antipodal Symmetry on `𝕊^d` -/

theorem inner_unitSphere_mem_Icc {d : ℕ} (x y : UnitSphere d) :
    ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ ∈
      Set.Icc (-1 : ℝ) 1 := by
  have habs : |⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
      (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ| ≤ 1 := by
    calc |⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ|
        ≤ ‖(x : EuclideanSpace ℝ (Fin (d + 1)))‖ * ‖(y : EuclideanSpace ℝ (Fin (d + 1)))‖ :=
          abs_real_inner_le_norm _ _
      _ = 1 := by rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one]
  exact abs_le.mp habs

@[simp]
theorem greatCircleDist_self {d : ℕ} (x : UnitSphere d) : greatCircleDist x x = 0 := by
  rw [greatCircleDist_def, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow,
    Real.arccos_one]

theorem greatCircleDist_symm {d : ℕ} (x y : UnitSphere d) :
    greatCircleDist x y = greatCircleDist y x := by
  rw [greatCircleDist_def, greatCircleDist_def, real_inner_comm]

theorem greatCircleDist_mem_Icc {d : ℕ} (x y : UnitSphere d) :
    greatCircleDist x y ∈ Set.Icc 0 Real.pi := by
  rw [greatCircleDist_def]
  exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem cos_greatCircleDist {d : ℕ} (x y : UnitSphere d) :
    Real.cos (greatCircleDist x y) =
      ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ := by
  obtain ⟨h1, h2⟩ := inner_unitSphere_mem_Icc x y
  rw [greatCircleDist_def, Real.cos_arccos h1 h2]

theorem greatCircleDist_eq_iff_inner_eq {d : ℕ} (x₁ y₁ x₂ y₂ : UnitSphere d) :
    greatCircleDist x₁ y₁ = greatCircleDist x₂ y₂ ↔
      ⟪(x₁ : EuclideanSpace ℝ (Fin (d + 1))), (y₁ : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ =
        ⟪(x₂ : EuclideanSpace ℝ (Fin (d + 1))), (y₂ : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [greatCircleDist_def, greatCircleDist_def, h]⟩
  rw [← cos_greatCircleDist x₁ y₁, ← cos_greatCircleDist x₂ y₂, h]

theorem greatCircleDist_actSphere {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
    (x y : UnitSphere d) :
    greatCircleDist (actSphere g x) (actSphere g y) = greatCircleDist x y := by
  rw [greatCircleDist_def, greatCircleDist_def, inner_actSphere]

theorem continuous_greatCircleDist {d : ℕ} :
    Continuous fun p : UnitSphere d × UnitSphere d ↦ greatCircleDist p.1 p.2 :=
  (Real.continuous_arccos.comp <|
    continuous_inner.comp <|
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).congr
    fun _ ↦ (greatCircleDist_def _ _).symm

private def actSphereHomeomorph {d : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ) : UnitSphere d ≃ₜ UnitSphere d where
  toFun := actSphere g
  invFun := actSphere g⁻¹
  left_inv x := actSphere_inv_actSphere g x
  right_inv x := actSphere_actSphere_inv g x
  continuous_toFun := continuous_actSphere_right g
  continuous_invFun := continuous_actSphere_right g⁻¹

/-- Antipodal map `x ↦ -x` on `𝕊^d`. -/
def antipodeSphere {d : ℕ} (x : UnitSphere d) : UnitSphere d :=
  ⟨-(x : EuclideanSpace ℝ (Fin (d + 1))), by
    rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_of_mem_sphere]⟩

theorem coe_antipodeSphere {d : ℕ} (x : UnitSphere d) :
    (antipodeSphere x : EuclideanSpace ℝ (Fin (d + 1))) =
      -(x : EuclideanSpace ℝ (Fin (d + 1))) := by
  rfl

@[simp]
theorem antipodeSphere_antipodeSphere {d : ℕ} (x : UnitSphere d) :
    antipodeSphere (antipodeSphere x) = x := by
  ext; simp [coe_antipodeSphere]

private def antipodeHomeomorph (d : ℕ) : UnitSphere d ≃ₜ UnitSphere d where
  toFun := antipodeSphere
  invFun := antipodeSphere
  left_inv := antipodeSphere_antipodeSphere
  right_inv := antipodeSphere_antipodeSphere
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val.neg _
  continuous_invFun := Continuous.subtype_mk continuous_subtype_val.neg _

instance instIsProbabilityMeasureSphereMeasure (d : ℕ) :
    IsProbabilityMeasure (sphereMeasure d) := by
  rw [sphereMeasure_def]; infer_instance

theorem greatCircleDist_antipode_right {d : ℕ} (x : UnitSphere d) :
    greatCircleDist x (antipodeSphere x) = Real.pi := by
  rw [greatCircleDist_def, coe_antipodeSphere, inner_neg_right, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere x, one_pow, Real.arccos_neg_one]

theorem greatCircleDist_antipode_antipode {d : ℕ} (x y : UnitSphere d) :
    greatCircleDist (antipodeSphere x) (antipodeSphere y) = greatCircleDist x y := by
  rw [greatCircleDist_def, greatCircleDist_def, coe_antipodeSphere, coe_antipodeSphere,
    inner_neg_left, inner_neg_right, neg_neg]

theorem greatCircleDist_antipode_left {d : ℕ} (x y : UnitSphere d) :
    greatCircleDist (antipodeSphere x) y = greatCircleDist x (antipodeSphere y) := by
  rw [greatCircleDist_def, greatCircleDist_def, coe_antipodeSphere, coe_antipodeSphere,
    inner_neg_left, inner_neg_right]

theorem cos_greatCircleDist_antipode_right {d : ℕ} (x y : UnitSphere d) :
    Real.cos (greatCircleDist x (antipodeSphere y)) = -Real.cos (greatCircleDist x y) := by
  rw [cos_greatCircleDist, cos_greatCircleDist, coe_antipodeSphere, inner_neg_right]

theorem measurePreserving_antipodeSphere (d : ℕ) :
    MeasurePreserving (antipodeSphere (d := d)) (sphereMeasure d) (sphereMeasure d) where
  measurable := (Continuous.subtype_mk continuous_subtype_val.neg _).measurable
  map_eq := by
    rw [sphereMeasure_def]
    let e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
      LinearIsometryEquiv.neg ℝ
    have heq : (antipodeSphere (d := d)) = Subtype.map e (fun x hx ↦ by simpa using hx) :=
      funext fun _ ↦ Subtype.ext rfl
    rw [heq]
    exact e.map_uniformSphereMeasure

/-! ### 2. Stabilizer Subgroup `K ≅ SO(d)` and Quotient Homeomorphism `SO(d + 1) ⧸ K ≃ₜ 𝕊^d` -/

/-- Stabilizer subgroup `K ≤ SO(d + 1)` fixing `northPole (d + 1)`, canonically isomorphic to
`SO(d)` (`main.tex:448`). -/
def sphereStabilizer (d : ℕ) : Subgroup (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ) :=
  (stabilizerEmb (Nat.sub_le (d + 1) 1)).range

theorem mem_sphereStabilizer_iff {d : ℕ}
    {g : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ} :
    g ∈ sphereStabilizer d ↔ actSphere g (northPole (d + 1)) = northPole (d + 1) :=
  mem_range_stabilizerEmb_pred_iff

theorem isClosed_sphereStabilizer (d : ℕ) :
    IsClosed (sphereStabilizer d : Set (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)) := by
  have heq : (sphereStabilizer d : Set (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)) =
      {g | actSphere g (northPole (d + 1)) = northPole (d + 1)} := by
    ext g; exact mem_sphereStabilizer_iff
  rw [heq]
  exact isClosed_eq (continuous_actSphere_left (northPole (d + 1))) continuous_const

instance instCompactSpaceSphereStabilizer (d : ℕ) : CompactSpace (sphereStabilizer d) :=
  isCompact_iff_compactSpace.mp (isClosed_sphereStabilizer d).isCompact

instance instT2SpaceQuotSphereStabilizer (d : ℕ) :
    T2Space (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ ⧸ sphereStabilizer d) :=
  QuotientGroup.t2Space_of_isClosed (sphereStabilizer d) (isClosed_sphereStabilizer d)

/-- Canonical Borel measurable space on `SO(d + 1) ⧸ sphereStabilizer d`. -/
local instance instMeasurableSpaceQuotSphereStabilizer (d : ℕ) :
    MeasurableSpace (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ ⧸ sphereStabilizer d) :=
  borel (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ ⧸ sphereStabilizer d)

/-- `BorelSpace` instance on `SO(d + 1) ⧸ sphereStabilizer d`. -/
local instance instBorelSpaceQuotSphereStabilizer (d : ℕ) :
    BorelSpace (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ ⧸ sphereStabilizer d) := ⟨rfl⟩

instance instIsProbabilityMeasureQuotSphereStabilizer (d : ℕ) :
    IsProbabilityMeasure
      (quotMeasure (haarProb (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ))
        (sphereStabilizer d)) := by
  rw [quotMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    QuotientGroup.continuous_mk.measurable.aemeasurable).2 inferInstance

/-- Canonical group isomorphism `SO(d) ≃* sphereStabilizer d` (`main.tex:448`). -/
def sphereStabilizerMulEquiv (d : ℕ) :
    Matrix.specialOrthogonalGroup (Fin d) ℝ ≃* sphereStabilizer d :=
  MonoidHom.ofInjective (stabilizerEmb_injective (Nat.sub_le (d + 1) 1))

/-- Canonical `SO(d + 1)`-equivariant homeomorphism `SO(d + 1) ⧸ sphereStabilizer d ≃ₜ 𝕊^d`
sending `g K ↦ g • northPole (d + 1)` for `1 ≤ d` (`main.tex:448`). -/
def quotEquivSphere (d : ℕ) (hd : 1 ≤ d) :
    (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ ⧸ sphereStabilizer d) ≃ₜ UnitSphere d := by
  let f : (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ ⧸ sphereStabilizer d) → UnitSphere d :=
    Quotient.lift (fun g ↦ actSphere g (northPole (d + 1))) fun a b hab ↦ by
      have hmem : a⁻¹ * b ∈ sphereStabilizer d := QuotientGroup.leftRel_apply.mp hab
      have hfix := mem_sphereStabilizer_iff.mp hmem
      rw [actSphere_mul, actSphere_eq_iff, inv_inv] at hfix
      exact hfix.symm
  have hf_cont : Continuous f :=
    Continuous.quotient_lift (continuous_actSphere_left (northPole (d + 1))) _
  have hf_inj : Function.Injective f := by
    intro p q hpq
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    apply QuotientGroup.eq.mpr
    apply mem_sphereStabilizer_iff.mpr
    change actSphere (a⁻¹ * b) (northPole (d + 1)) = northPole (d + 1)
    rw [actSphere_mul, actSphere_eq_iff, inv_inv]
    exact hpq.symm
  have hf_surj : Function.Surjective f := fun η ↦
    ⟨QuotientGroup.mk (sphereSection (d + 1) (by omega) η),
      actSphere_sphereSection_northPole (d + 1) (by omega) η⟩
  let e := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := e) hf_cont

theorem quotEquivSphere_mk (d : ℕ) (hd : 1 ≤ d)
    (g : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ) :
    quotEquivSphere d hd (QuotientGroup.mk g) = actSphere g (northPole (d + 1)) := by
  rfl

theorem quotEquivSphere_smul (d : ℕ) (hd : 1 ≤ d)
    (g : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
    (q : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ ⧸ sphereStabilizer d) :
    quotEquivSphere d hd (g • q) = actSphere g (quotEquivSphere d hd q) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  change quotEquivSphere d hd (QuotientGroup.mk (g * x)) = _
  rw [quotEquivSphere_mk, quotEquivSphere_mk, actSphere_mul]

theorem haarProb_specialOrthogonal_eq (n : ℕ) :
    haarProb (Matrix.specialOrthogonalGroup (Fin n) ℝ) = haarProbMeasure n :=
  eq_haarProbMeasure_of_isMulLeftInvariant n _

/-- Pushforward of the normalized invariant quotient measure on `SO(d + 1) ⧸ sphereStabilizer d`
under `quotEquivSphere d hd` is `sphereMeasure d`. -/
theorem map_quotEquivSphere_quotMeasure (d : ℕ) (hd : 1 ≤ d) :
    (quotMeasure (haarProb (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ))
        (sphereStabilizer d)).map (quotEquivSphere d hd) = sphereMeasure d := by
  have hd2 : 2 ≤ d + 1 := by omega
  rw [quotMeasure_def, haarProb_specialOrthogonal_eq,
    Measure.map_map (quotEquivSphere d hd).continuous.measurable
      QuotientGroup.continuous_mk.measurable]
  have hcomp : (quotEquivSphere d hd ∘ QuotientGroup.mk) =
      fun g : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ ↦ actSphere g (northPole (d + 1)) :=
    funext fun g ↦ quotEquivSphere_mk d hd g
  rw [hcomp, ← map_sphereSection_mul_stabilizerEmb (d + 1) hd2]
  let Φ : UnitSphere d × Matrix.specialOrthogonalGroup (Fin d) ℝ →
      Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ :=
    fun p ↦ sphereSection (d + 1) hd2 p.1 * stabilizerEmb (Nat.sub_le (d + 1) 1) p.2
  have hΦ : Measurable Φ :=
    ((measurable_sphereSection (d + 1) hd2).comp measurable_fst).mul
      ((measurable_stabilizerEmb (Nat.sub_le (d + 1) 1)).comp measurable_snd)
  change Measure.map (fun g ↦ actSphere g (northPole (d + 1))) (Measure.map Φ _) = _
  rw [Measure.map_map (continuous_actSphere_left (northPole (d + 1))).measurable hΦ]
  have hproj : ((fun g ↦ actSphere g (northPole (d + 1))) ∘ Φ) = Prod.fst := by
    ext ⟨η, h⟩
    dsimp only [Function.comp_apply, Φ]
    rw [actSphere_mul, stabilizerEmb_actSphere_northPole (Nat.lt_succ_self d) h,
      actSphere_sphereSection_northPole (d + 1) hd2 η]
  rw [hproj, sphereMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

/-! ### 3. Two-Point Orbit Geometry, Isotropy, and Gelfand Involution -/

private lemma inner_northPole_eq_last {d : ℕ} (η : UnitSphere d) :
    ⟪(northPole (d + 1) : EuclideanSpace ℝ (Fin (d + 1))),
      (η : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ =
      (η : EuclideanSpace ℝ (Fin (d + 1))).ofLp ⟨d, Nat.lt_succ_self d⟩ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
  · simp [coe_northPole_apply]
  · intro i _ hne
    have hval : i.val ≠ d := fun h ↦ hne (Fin.ext h)
    simp [coe_northPole_apply, hval]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma stabilizer_trans_same_height {d : ℕ} (hd : 2 ≤ d) {η₁ η₂ : UnitSphere d}
    (hlast : (η₁ : EuclideanSpace ℝ (Fin (d + 1))).ofLp ⟨d, Nat.lt_succ_self d⟩ =
      (η₂ : EuclideanSpace ℝ (Fin (d + 1))).ofLp ⟨d, Nat.lt_succ_self d⟩) :
    ∃ k ∈ sphereStabilizer d, actSphere k η₁ = η₂ := by
  let u₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦
    (η₁ : EuclideanSpace ℝ (Fin (d + 1))).ofLp i.castSucc
  let u₂ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦
    (η₂ : EuclideanSpace ℝ (Fin (d + 1))).ofLp i.castSucc
  have hnorm_split (η : UnitSphere d) :
      (∑ i : Fin d, ((η : EuclideanSpace ℝ (Fin (d + 1))).ofLp i.castSucc) ^ 2) +
        ((η : EuclideanSpace ℝ (Fin (d + 1))).ofLp ⟨d, Nat.lt_succ_self d⟩) ^ 2 = 1 := by
    have h1 : ‖(η : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 1 := by
      rw [norm_eq_of_mem_sphere η, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_castSucc, Fin.last] using h1
  have hu₁_sq : ‖u₁‖ ^ 2 = ∑ i : Fin d, (u₁.ofLp i) ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq u₁
  have hu₂_sq : ‖u₂‖ ^ 2 = ∑ i : Fin d, (u₂.ofLp i) ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq u₂
  have hnorm_eq : ‖u₁‖ = ‖u₂‖ := by
    have hsq : ‖u₁‖ ^ 2 = ‖u₂‖ ^ 2 := by
      have s1 := hnorm_split η₁
      have s2 := hnorm_split η₂
      rw [hlast] at s1
      linarith [hu₁_sq, hu₂_sq]
    nlinarith [norm_nonneg u₁, norm_nonneg u₂]
  by_cases hr0 : ‖u₁‖ = 0
  · refine ⟨1, (sphereStabilizer d).one_mem, ?_⟩
    rw [actSphere_one]
    have hu1_0 : u₁ = 0 := norm_eq_zero.mp hr0
    have hu2_0 : u₂ = 0 := norm_eq_zero.mp (hnorm_eq.symm.trans hr0)
    apply Subtype.ext; apply WithLp.ofLp_injective 2; ext i
    by_cases hi : i.val < d
    · have h1 := congr_fun (congrArg (WithLp.ofLp (p := 2)) hu1_0) ⟨i.val, hi⟩
      have h2 := congr_fun (congrArg (WithLp.ofLp (p := 2)) hu2_0) ⟨i.val, hi⟩
      simpa [u₁, u₂, Fin.castSucc] using h1.trans h2.symm
    · have := i.2
      have hil : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by simp; omega)
      subst hil; exact hlast
  · set r := ‖u₁‖
    have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg u₁) (Ne.symm hr0)
    let ξ₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨r⁻¹ • u₁, by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr0]⟩
    let ξ₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨r⁻¹ • u₂, by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr hr_pos.le), ← hnorm_eq, inv_mul_cancel₀ hr0]⟩
    have : NeZero d := ⟨by omega⟩
    let h₁ := sphereSection d hd ξ₁
    let h₂ := sphereSection d hd ξ₂
    let h := h₂ * h₁⁻¹
    have hh_u : toLinearIsometryEquiv h u₁ = u₂ := by
      have hξ : actSphere h ξ₁ = ξ₂ := by
        have h1 : actSphere h₁⁻¹ ξ₁ = northPole d := by
          have hs := actSphere_sphereSection_northPole d hd ξ₁
          change actSphere h₁ (northPole d) = ξ₁ at hs
          rw [← hs, actSphere_inv_actSphere]
        dsimp only [h]
        rw [actSphere_mul, h1]
        exact actSphere_sphereSection_northPole d hd ξ₂
      have hcoe := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        r • (x : EuclideanSpace ℝ (Fin d))) hξ
      dsimp only [ξ₁, ξ₂] at hcoe
      rw [coe_actSphere, map_smul, smul_smul, mul_inv_cancel₀ hr0, one_smul,
        smul_inv_smul₀ hr0] at hcoe
      exact hcoe
    let k := stabilizerEmb (Nat.sub_le (d + 1) 1) h
    refine ⟨k, ⟨h, rfl⟩, ?_⟩
    apply Subtype.ext; apply WithLp.ofLp_injective 2; ext i
    rw [coe_actSphere, toLinearIsometryEquiv_apply_ofLp]
    by_cases hi : i.val < d
    · have hi' : i = Fin.castLE (Nat.sub_le (d + 1) 1) ⟨i.val, hi⟩ := Fin.ext rfl
      rw [hi', Fin.sum_univ_castSucc]
      have htail : (k : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
          (Fin.castLE (Nat.sub_le (d + 1) 1) ⟨i.val, hi⟩) (Fin.last d) = 0 := by
        rw [stabilizerEmb_apply_of_le_right (Nat.sub_le (d + 1) 1) h _ (by simp [Fin.last])]
        simp [Fin.ext_iff, hi.ne]
      rw [htail, zero_mul, add_zero]
      have hhead : (∑ j : Fin d, (k : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
            (Fin.castLE (Nat.sub_le (d + 1) 1) ⟨i.val, hi⟩) (Fin.castSucc j) *
            (η₁ : EuclideanSpace ℝ (Fin (d + 1))).ofLp (Fin.castSucc j)) =
          (toLinearIsometryEquiv h u₁).ofLp ⟨i.val, hi⟩ := by
        rw [toLinearIsometryEquiv_apply_ofLp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (stabilizerEmb (Nat.sub_le (d + 1) 1) h : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
            (Fin.castLE (Nat.sub_le (d + 1) 1) ⟨i.val, hi⟩)
            (Fin.castLE (Nat.sub_le (d + 1) 1) j) * _ = _
        rw [stabilizerEmb_castLE]
      rw [hhead, hh_u]
      rfl
    · have := i.2
      have hil : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by simp; omega)
      subst hil
      rw [Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
      · rw [stabilizerEmb_apply_of_le_left (Nat.sub_le (d + 1) 1) h (le_rfl)]
        simp [hlast]
      · intro j _ hj
        rw [stabilizerEmb_apply_of_le_left (Nat.sub_le (d + 1) 1) h (le_rfl)]
        simp [Ne.symm hj]
      · intro hc; exact (hc (Finset.mem_univ _)).elim

/-- **Gelfand's double-coset involution property for `(SO(d + 1), SO(d))` (`d ≥ 2`)**: every
`g ∈ SO(d + 1)` satisfies `k₁ * g * k₂ = g⁻¹` for some `k₁, k₂ ∈ sphereStabilizer d`. -/
theorem exists_sphereStabilizer_mul_eq_inv {d : ℕ} (hd : 2 ≤ d)
    (g : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ) :
    ∃ k₁ ∈ sphereStabilizer d, ∃ k₂ ∈ sphereStabilizer d, k₁ * g * k₂ = g⁻¹ := by
  let η₁ := actSphere g (northPole (d + 1))
  let η₂ := actSphere g⁻¹ (northPole (d + 1))
  have hlast : (η₁ : EuclideanSpace ℝ (Fin (d + 1))).ofLp ⟨d, Nat.lt_succ_self d⟩ =
      (η₂ : EuclideanSpace ℝ (Fin (d + 1))).ofLp ⟨d, Nat.lt_succ_self d⟩ := by
    rw [← inner_northPole_eq_last, ← inner_northPole_eq_last]
    calc ⟪(northPole (d + 1) : EuclideanSpace ℝ (Fin (d + 1))),
          (η₁ : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ
        = ⟪(actSphere g⁻¹ (northPole (d + 1)) : EuclideanSpace ℝ (Fin (d + 1))),
            (actSphere g⁻¹ η₁ : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ :=
          (inner_actSphere g⁻¹ _ _).symm
      _ = ⟪(η₂ : EuclideanSpace ℝ (Fin (d + 1))),
            (northPole (d + 1) : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ := by
          dsimp only [η₁, η₂]; rw [actSphere_inv_actSphere]
      _ = ⟪(northPole (d + 1) : EuclideanSpace ℝ (Fin (d + 1))),
            (η₂ : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ := real_inner_comm _ _
  obtain ⟨k₁, hk₁, hact⟩ := stabilizer_trans_same_height hd hlast
  let k₂ := (g * k₁ * g)⁻¹
  have hk₂ : k₂ ∈ sphereStabilizer d := by
    apply (sphereStabilizer d).inv_mem
    rw [mem_sphereStabilizer_iff, actSphere_mul, actSphere_mul]
    change actSphere g (actSphere k₁ η₁) = northPole (d + 1)
    rw [hact]
    exact actSphere_actSphere_inv g (northPole (d + 1))
  refine ⟨k₁, hk₁, k₂, hk₂, ?_⟩
  dsimp only [k₂]; group

/-- **Two-point orbit theorem on `𝕊^d` (`1 ≤ d`)**: if
`greatCircleDist x₁ y₁ = greatCircleDist x₂ y₂`, then some `g ∈ SO(d + 1)` sends `(x₁, y₁)` either
to `(x₂, y₂)` or to `(y₂, x₂)`. -/
theorem exists_actSphere_pair_or_swap {d : ℕ} (hd : 1 ≤ d) {x₁ y₁ x₂ y₂ : UnitSphere d}
    (hdist : greatCircleDist x₁ y₁ = greatCircleDist x₂ y₂) :
    ∃ g : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ,
      (actSphere g x₁ = x₂ ∧ actSphere g y₁ = y₂) ∨
        (actSphere g x₁ = y₂ ∧ actSphere g y₁ = x₂) := by
  have hinner := (greatCircleDist_eq_iff_inner_eq x₁ y₁ x₂ y₂).mp hdist
  have hd2 : 2 ≤ d + 1 := by omega
  let g₁ := sphereSection (d + 1) hd2 x₁
  let g₂ := sphereSection (d + 1) hd2 x₂
  have hg₁ : actSphere g₁ (northPole (d + 1)) = x₁ :=
    actSphere_sphereSection_northPole (d + 1) hd2 x₁
  have hg₁_inv : actSphere g₁⁻¹ x₁ = northPole (d + 1) := by
    rw [← hg₁, actSphere_inv_actSphere]
  have hg₂ : actSphere g₂ (northPole (d + 1)) = x₂ :=
    actSphere_sphereSection_northPole (d + 1) hd2 x₂
  let η₁ := actSphere g₁⁻¹ y₁
  let η₂ := actSphere g₂⁻¹ y₂
  have hlast : (η₁ : EuclideanSpace ℝ (Fin (d + 1))).ofLp ⟨d, Nat.lt_succ_self d⟩ =
      (η₂ : EuclideanSpace ℝ (Fin (d + 1))).ofLp ⟨d, Nat.lt_succ_self d⟩ := by
    rw [← inner_northPole_eq_last, ← inner_northPole_eq_last]
    calc ⟪(northPole (d + 1) : EuclideanSpace ℝ (Fin (d + 1))),
          (η₁ : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ
        = ⟪(actSphere g₁ (northPole (d + 1)) : EuclideanSpace ℝ (Fin (d + 1))),
            (actSphere g₁ η₁ : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ :=
          (inner_actSphere g₁ _ _).symm
      _ = ⟪(x₁ : EuclideanSpace ℝ (Fin (d + 1))),
            (y₁ : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ := by
          dsimp only [η₁]; rw [hg₁, actSphere_actSphere_inv]
      _ = ⟪(x₂ : EuclideanSpace ℝ (Fin (d + 1))),
            (y₂ : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ := hinner
      _ = ⟪(actSphere g₂ (northPole (d + 1)) : EuclideanSpace ℝ (Fin (d + 1))),
            (actSphere g₂ η₂ : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ := by
          dsimp only [η₂]; rw [hg₂, actSphere_actSphere_inv]
      _ = ⟪(northPole (d + 1) : EuclideanSpace ℝ (Fin (d + 1))),
            (η₂ : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ := inner_actSphere g₂ _ _
  rcases eq_or_lt_of_le hd with rfl | hd_gt
  · have hn1 : ((η₁ : EuclideanSpace ℝ (Fin 2)).ofLp 0) ^ 2 +
        ((η₁ : EuclideanSpace ℝ (Fin 2)).ofLp 1) ^ 2 = 1 := by
      have h1 : ‖(η₁ : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [norm_eq_of_mem_sphere η₁, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two] using h1
    have hn2 : ((η₂ : EuclideanSpace ℝ (Fin 2)).ofLp 0) ^ 2 +
        ((η₂ : EuclideanSpace ℝ (Fin 2)).ofLp 1) ^ 2 = 1 := by
      have h1 : ‖(η₂ : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [norm_eq_of_mem_sphere η₂, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two] using h1
    have h1_eq : (η₁ : EuclideanSpace ℝ (Fin 2)).ofLp 1 =
        (η₂ : EuclideanSpace ℝ (Fin 2)).ofLp 1 := hlast
    have h0_sq : ((η₁ : EuclideanSpace ℝ (Fin 2)).ofLp 0) ^ 2 =
        ((η₂ : EuclideanSpace ℝ (Fin 2)).ofLp 0) ^ 2 := by
      rw [h1_eq] at hn1
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0_sq with h0_eq | h0_neg
    · have hη_eq : η₁ = η₂ := by
        apply Subtype.ext; apply WithLp.ofLp_injective 2; ext i
        fin_cases i
        · exact h0_eq
        · exact h1_eq
      refine ⟨g₂ * g₁⁻¹, Or.inl ⟨?_, ?_⟩⟩
      · rw [actSphere_mul, hg₁_inv, hg₂]
      · rw [actSphere_mul]; change actSphere g₂ η₁ = y₂
        rw [hη_eq]; exact actSphere_actSphere_inv g₂ y₂
    · set s := (η₁ : EuclideanSpace ℝ (Fin 2)).ofLp 0
      set c := (η₁ : EuclideanSpace ℝ (Fin 2)).ofLp 1
      let k : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
        ⟨Matrix.of fun i j : Fin 2 ↦
            if i = 0 then (if j = 0 then c else -s) else (if j = 0 then s else c), by
          rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
          exact ⟨rfl, by simp, by simp [sq] at hn1; simp [s, c]; linarith⟩⟩
      have hk_np : actSphere k (northPole 2) = η₂ := by
        apply Subtype.ext; apply WithLp.ofLp_injective 2; ext i
        rw [coe_actSphere, toLinearIsometryEquiv_apply_ofLp, Fin.sum_univ_two,
          coe_northPole_apply, coe_northPole_apply]
        fin_cases i
        · simp [k, s]; linarith
        · simp [k, c, h1_eq]
      have hk_η₁ : actSphere k η₁ = northPole 2 := by
        apply Subtype.ext; apply WithLp.ofLp_injective 2; ext i
        rw [coe_actSphere, toLinearIsometryEquiv_apply_ofLp, Fin.sum_univ_two, coe_northPole_apply]
        fin_cases i
        · simp [k, s, c]; ring
        · simp [k, s, c]; linarith
      refine ⟨g₂ * k * g₁⁻¹, Or.inr ⟨?_, ?_⟩⟩
      · rw [actSphere_mul, hg₁_inv, actSphere_mul, hk_np]
        exact actSphere_actSphere_inv g₂ y₂
      · rw [actSphere_mul]; change actSphere (g₂ * k) η₁ = x₂
        rw [actSphere_mul, hk_η₁, hg₂]
  · obtain ⟨k, hk, hact⟩ := stabilizer_trans_same_height hd_gt hlast
    refine ⟨g₂ * k * g₁⁻¹, Or.inl ⟨?_, ?_⟩⟩
    · rw [actSphere_mul, hg₁_inv, actSphere_mul, mem_sphereStabilizer_iff.mp hk, hg₂]
    · rw [actSphere_mul]; change actSphere (g₂ * k) η₁ = y₂
      rw [actSphere_mul, hact]; exact actSphere_actSphere_inv g₂ y₂

private def firstBasisSphere (d : ℕ) : UnitSphere d :=
  ⟨WithLp.toLp 2 (Pi.single (0 : Fin (d + 1)) (1 : ℝ)), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 (Pi.single (0 : Fin (d + 1)) (1 : ℝ)) :
        EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single 0]
      · simp
      · intro i _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single (0 : Fin (d + 1)) (1 : ℝ)) :
      EuclideanSpace ℝ (Fin (d + 1)))]⟩

/-- Meridional geodesic `t ↦ cos t • e_{d} + sin t • e_0` on `𝕊^d` for `1 ≤ d`, satisfying
`greatCircleDist (northPole (d + 1)) (geodesicPoint d hd t) = t` on `[0, π]`. -/
def geodesicPoint (d : ℕ) (hd : 1 ≤ d) (t : ℝ) : UnitSphere d :=
  ⟨Real.cos t • (northPole (d + 1) : EuclideanSpace ℝ (Fin (d + 1))) +
      Real.sin t • (firstBasisSphere d : EuclideanSpace ℝ (Fin (d + 1))), by
    have hd0 : d ≠ 0 := by omega
    have horth : ⟪(northPole (d + 1) : EuclideanSpace ℝ (Fin (d + 1))),
        (firstBasisSphere d : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0 := by
      rw [inner_northPole_eq_last]
      simp [firstBasisSphere, hd0]
    have hnp_norm : ‖(northPole (d + 1) : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (northPole (d + 1)).2
    have hfb_norm : ‖(firstBasisSphere d : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (firstBasisSphere d).2
    have hsq : ‖Real.cos t • (northPole (d + 1) : EuclideanSpace ℝ (Fin (d + 1))) +
        Real.sin t • (firstBasisSphere d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        horth, real_inner_comm (northPole (d + 1) : EuclideanSpace ℝ (Fin (d + 1)))
          (firstBasisSphere d : EuclideanSpace ℝ (Fin (d + 1))), horth,
        real_inner_self_eq_norm_sq, hnp_norm,
        real_inner_self_eq_norm_sq, hfb_norm]
      simp only [RCLike.conj_to_real]
      linarith [Real.cos_sq_add_sin_sq t]
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (Real.cos t • (northPole (d + 1) : EuclideanSpace ℝ (Fin (d + 1))) +
      Real.sin t • (firstBasisSphere d : EuclideanSpace ℝ (Fin (d + 1))))]⟩

theorem continuous_geodesicPoint (d : ℕ) (hd : 1 ≤ d) : Continuous (geodesicPoint d hd) :=
  Continuous.subtype_mk
    ((Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const)) _

@[simp]
theorem geodesicPoint_zero (d : ℕ) (hd : 1 ≤ d) :
    geodesicPoint d hd 0 = northPole (d + 1) := by
  ext i; simp [geodesicPoint]

theorem greatCircleDist_northPole_geodesicPoint {d : ℕ} (hd : 1 ≤ d) {t : ℝ}
    (ht : t ∈ Set.Icc 0 Real.pi) :
    greatCircleDist (northPole (d + 1)) (geodesicPoint d hd t) = t := by
  have hd0 : d ≠ 0 := by omega
  rw [greatCircleDist_def, inner_northPole_eq_last]
  have hlast : (geodesicPoint d hd t : EuclideanSpace ℝ (Fin (d + 1))).ofLp
      ⟨d, Nat.lt_succ_self d⟩ = Real.cos t := by
    simp [geodesicPoint, firstBasisSphere, coe_northPole_apply, hd0]
  rw [hlast, Real.arccos_cos ht.1 ht.2]

/-- Every symmetric `SO(d + 1)`-invariant kernel on `𝕊^d` (`1 ≤ d`) is isotropic, with radial
profile `t ↦ K (northPole (d + 1)) (geodesicPoint d hd t)`. -/
theorem eq_geodesicProfile_of_symm_actSphere_invariant {d : ℕ} (hd : 1 ≤ d) {E : Type*}
    {K : UnitSphere d → UnitSphere d → E}
    (hK_symm : ∀ x y, K x y = K y x)
    (hK_inv : ∀ (g : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ) (x y : UnitSphere d),
      K (actSphere g x) (actSphere g y) = K x y)
    (x y : UnitSphere d) :
    K x y = K (northPole (d + 1)) (geodesicPoint d hd (greatCircleDist x y)) := by
  have hdist : greatCircleDist (northPole (d + 1)) (geodesicPoint d hd (greatCircleDist x y)) =
      greatCircleDist x y :=
    greatCircleDist_northPole_geodesicPoint hd (greatCircleDist_mem_Icc x y)
  obtain ⟨g, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := exists_actSphere_pair_or_swap hd hdist
  · rw [← hK_inv g (northPole (d + 1)) (geodesicPoint d hd (greatCircleDist x y)), hx, hy]
  · rw [← hK_inv g (northPole (d + 1)) (geodesicPoint d hd (greatCircleDist x y)), hx, hy, hK_symm]

theorem isIsotropicKernel_of_symm_actSphere_invariant {d : ℕ} (hd : 1 ≤ d) {E : Type*}
    {K : UnitSphere d → UnitSphere d → E}
    (hK_symm : ∀ x y, K x y = K y x)
    (hK_inv : ∀ (g : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ) (x y : UnitSphere d),
      K (actSphere g x) (actSphere g y) = K x y) :
    IsIsotropicKernel K := by
  rw [isIsotropicKernel_iff]
  exact ⟨fun t ↦ K (northPole (d + 1)) (geodesicPoint d hd t),
    eq_geodesicProfile_of_symm_actSphere_invariant hd hK_symm hK_inv⟩

/-! ### 4. Basepoint Independence and Homogeneous Specialization (`0 < c < π`) -/

/-- Basepoint independence of the spherical Turán constant `𝒯_{𝕊^d}(c)` (`main.tex:84-86`). -/
theorem TuranSphere_basepoint_indep {d : ℕ} (hd : 1 ≤ d) (c : ℝ) (x₁ x₂ : UnitSphere d) :
    TuranSphere d c x₁ = TuranSphere d c x₂ := by
  obtain ⟨g, rfl⟩ := exists_actSphere_northPole_eq (by omega : 2 ≤ d + 1) x₁
  obtain ⟨h, rfl⟩ := exists_actSphere_northPole_eq (by omega : 2 ≤ d + 1) x₂
  let u := h * g⁻¹
  have hu : actSphere u (actSphere g (northPole (d + 1))) = actSphere h (northPole (d + 1)) := by
    dsimp only [u]; rw [actSphere_mul, actSphere_inv_actSphere]
  rw [TuranSphere_def, TuranSphere_def, ← hu]
  congr 1; ext r; simp only [mem_image]
  refine ⟨fun ⟨ψ, hψ, hr⟩ ↦ ⟨ψ, hψ, ?_⟩, fun ⟨ψ, hψ, hr⟩ ↦ ⟨ψ, hψ, ?_⟩⟩
  · rw [← hr, sphereMeasure_def]
    have hmp := (measurePreserving_actSphere u).integral_comp
      (actSphereHomeomorph u).measurableEmbedding
      (fun y : UnitSphere d ↦ ψ (greatCircleDist (actSphere u (actSphere g (northPole (d + 1)))) y))
    rw [← hmp]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [greatCircleDist_actSphere])
  · rw [← hr, sphereMeasure_def]
    have hmp := (measurePreserving_actSphere u).integral_comp
      (actSphereHomeomorph u).measurableEmbedding
      (fun y : UnitSphere d ↦ ψ (greatCircleDist (actSphere u (actSphere g (northPole (d + 1)))) y))
    rw [← hmp]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [greatCircleDist_actSphere])

/-- Cap neighborhood `U_c = {T ∈ SO(d + 1) | θ(e, T e) ≤ c}` in `SO(d + 1)` (`main.tex:448-452`). -/
def sphereCapSet (d : ℕ) (c : ℝ) : Set (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ) :=
  {g | greatCircleDist (northPole (d + 1)) (actSphere g (northPole (d + 1))) ≤ c}

theorem isClosed_sphereCapSet (d : ℕ) (c : ℝ) : IsClosed (sphereCapSet d c) :=
  isClosed_le
    (continuous_greatCircleDist.comp
      (continuous_const.prodMk (continuous_actSphere_left (northPole (d + 1)))))
    continuous_const

/-- `sphereCapSet d c` is `sphereStabilizer d`-bi-invariant (`main.tex:449-452`). -/
theorem isBiInvariantSet_sphereCapSet (d : ℕ) (c : ℝ) :
    IsBiInvariantSet (sphereStabilizer d) (sphereCapSet d c) := by
  rw [isBiInvariantSet_def]
  intro g hg ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
  change greatCircleDist (northPole (d + 1)) (actSphere (k₁ * g * k₂) (northPole (d + 1))) ≤ c
  rw [mul_assoc, actSphere_mul, actSphere_mul, mem_sphereStabilizer_iff.mp hk₂,
    ← mem_sphereStabilizer_iff.mp hk₁, greatCircleDist_actSphere,
    mem_sphereStabilizer_iff.mp hk₁]
  exact hg

theorem inv_sphereCapSet (d : ℕ) (c : ℝ) : (sphereCapSet d c)⁻¹ = sphereCapSet d c := by
  ext g
  simp only [Set.mem_inv, sphereCapSet, mem_ofPred_eq]
  have heq : greatCircleDist (northPole (d + 1)) (actSphere g⁻¹ (northPole (d + 1))) =
      greatCircleDist (northPole (d + 1)) (actSphere g (northPole (d + 1))) := by
    rw [← greatCircleDist_actSphere g, actSphere_actSphere_inv, greatCircleDist_symm]
  rw [heq]

theorem sphereCapSet_mem_nhds_one {d : ℕ} {c : ℝ} (hc : 0 < c) :
    sphereCapSet d c ∈ 𝓝 (1 : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ) := by
  have hcont : Continuous fun g : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ ↦
      greatCircleDist (northPole (d + 1)) (actSphere g (northPole (d + 1))) :=
    continuous_greatCircleDist.comp
      (continuous_const.prodMk (continuous_actSphere_left (northPole (d + 1))))
  have hopen : IsOpen {g : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ |
      greatCircleDist (northPole (d + 1)) (actSphere g (northPole (d + 1))) < c} :=
    isOpen_lt hcont continuous_const
  exact Filter.mem_of_superset
    (hopen.mem_nhds (by simp [actSphere_one, greatCircleDist_self, hc]))
    fun _ (hlt : _ < c) ↦ show _ ≤ c from hlt.le

/-- Image of `sphereCapSet d c` on `𝕊^d` is the closed spherical cap of radius `c` centered at
`northPole (d + 1)` (`main.tex:452`). -/
theorem image_sphereCapSet_eq_cap {d : ℕ} (hd : 1 ≤ d) (c : ℝ) :
    (fun g ↦ actSphere g (northPole (d + 1))) '' sphereCapSet d c =
      {y : UnitSphere d | greatCircleDist (northPole (d + 1)) y ≤ c} := by
  ext y; simp only [mem_image, sphereCapSet, mem_ofPred_eq]
  refine ⟨by rintro ⟨g, hg, hgy⟩; rwa [← hgy], fun hy ↦ ?_⟩
  refine ⟨sphereSection (d + 1) (by omega) y, ?_,
    actSphere_sphereSection_northPole (d + 1) (by omega) y⟩
  rwa [actSphere_sphereSection_northPole (d + 1) (by omega) y]

private def quotKernelOfProfile (d : ℕ) (hd : 1 ≤ d) (ψ : ℝ → ℝ)
    (p q : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ ⧸ sphereStabilizer d) : ℝ :=
  ψ (greatCircleDist (quotEquivSphere d hd p) (quotEquivSphere d hd q))

private lemma quotKernelOfProfile_mem_F_quot {d : ℕ} (hd : 1 ≤ d) {c : ℝ} {ψ : ℝ → ℝ}
    (hψ : ψ ∈ PsiSphereCap d c) :
    quotKernelOfProfile d hd ψ ∈
      F_quot (sphereStabilizer d) (sphereCapSet d c) (sphereCapSet d c) := by
  obtain ⟨hψS, hψ_cap⟩ := mem_PsiSphereCap_iff.mp hψ
  obtain ⟨hψ_cont, hψ0, hψ_pd⟩ := mem_PsiSphere_iff.mp hψS
  let Φ := quotKernelOfProfile d hd ψ
  have hΦ_cont : Continuous (Function.uncurry Φ) := by
    have hdist_cont : Continuous fun pq :
        (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ ⧸ sphereStabilizer d) ×
          (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ ⧸ sphereStabilizer d) ↦
        greatCircleDist (quotEquivSphere d hd pq.1) (quotEquivSphere d hd pq.2) :=
      continuous_greatCircleDist.comp
        (((quotEquivSphere d hd).continuous.comp continuous_fst).prodMk
          ((quotEquivSphere d hd).continuous.comp continuous_snd))
    exact hψ_cont.comp_continuous hdist_cont fun pq ↦ greatCircleDist_mem_Icc _ _
  have hΦ_pd : IsPDKernel (fun p q ↦ (Φ p q : ℂ)) := by
    rw [isPDKernel_iff] at hψ_pd ⊢
    intro n q a
    exact hψ_pd n (fun i ↦ quotEquivSphere d hd (q i)) a
  have hΦ_inv : IsGInvariantKernel (sphereStabilizer d) Φ := by
    rw [isGInvariantKernel_iff]
    intro g p q
    dsimp only [Φ, quotKernelOfProfile]
    rw [quotEquivSphere_smul, quotEquivSphere_smul, greatCircleDist_actSphere]
  have hΦ_diag : ∀ q, Φ q q = 1 := fun q ↦ by
    dsimp only [Φ, quotKernelOfProfile]; rw [greatCircleDist_self, hψ0]
  have hsupp_sub
      (part : ((Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ ⧸ sphereStabilizer d) → ℝ) →
        (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ ⧸ sphereStabilizer d) → ℝ)
      (hpart0 : ∀ f x, f x = 0 → part f x = 0) :
      kernelSupport (sphereStabilizer d) (fun p q ↦ part (Φ p) q) ⊆ sphereCapSet d c := by
    rw [kernelSupport_def, kernelSupportAt_def]
    refine closure_minimal (fun g hg ↦ ?_) (isClosed_sphereCapSet d c)
    by_contra hnot
    apply hg
    apply hpart0
    dsimp only [Φ, quotKernelOfProfile]
    rw [quotEquivSphere_mk, quotEquivSphere_mk, actSphere_one]
    have hgt : c < greatCircleDist (northPole (d + 1)) (actSphere g (northPole (d + 1))) :=
      lt_of_not_ge hnot
    exact hψ_cap _ ⟨hgt.le, (greatCircleDist_mem_Icc _ _).2⟩
  rw [mem_F_quot_iff, mem_P1G_quot_iff, mem_PG_quot_iff]
  exact ⟨⟨⟨hΦ_cont, hΦ_pd, hΦ_inv⟩, hΦ_diag⟩,
    hsupp_sub posPartFun fun f x hx ↦ by simp [posPartFun_apply, hx],
    hsupp_sub negPartFun fun f x hx ↦ by simp [negPartFun_apply, hx]⟩

private lemma quotKernelOfProfile_integral {d : ℕ} (hd : 1 ≤ d) (ψ : ℝ → ℝ)
    (hψ_cont : ContinuousOn ψ (Set.Icc 0 Real.pi)) (x : UnitSphere d) :
    ∫ q, quotKernelOfProfile d hd ψ (QuotientGroup.mk 1) q
      ∂(quotMeasure (haarProb (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ))
        (sphereStabilizer d)) =
      ∫ y : UnitSphere d, ψ (greatCircleDist x y) ∂(sphereMeasure d) := by
  let fS : UnitSphere d → ℝ := fun y ↦ ψ (greatCircleDist (northPole (d + 1)) y)
  have hfS_cont : Continuous fS :=
    hψ_cont.comp_continuous
      (continuous_greatCircleDist.comp (continuous_const.prodMk continuous_id))
      fun y ↦ greatCircleDist_mem_Icc _ _
  have hmap : ∫ y, fS y ∂(sphereMeasure d) =
      ∫ q, fS (quotEquivSphere d hd q)
        ∂(quotMeasure (haarProb (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ))
          (sphereStabilizer d)) := by
    rw [← map_quotEquivSphere_quotMeasure d hd,
      integral_map (quotEquivSphere d hd).continuous.measurable.aemeasurable
        hfS_cont.aestronglyMeasurable]
  have hlhs : (∫ q, quotKernelOfProfile d hd ψ (QuotientGroup.mk 1) q
        ∂(quotMeasure (haarProb (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ))
          (sphereStabilizer d))) =
      ∫ q, fS (quotEquivSphere d hd q)
        ∂(quotMeasure (haarProb (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ))
          (sphereStabilizer d)) :=
    integral_congr_ae (.of_forall fun q ↦ by
      dsimp only [quotKernelOfProfile, fS]; rw [quotEquivSphere_mk, actSphere_one])
  rw [hlhs, ← hmap]
  obtain ⟨g, rfl⟩ := exists_actSphere_northPole_eq (by omega : 2 ≤ d + 1) x
  rw [sphereMeasure_def]
  have hmp := (measurePreserving_actSphere g).integral_comp
    (actSphereHomeomorph g).measurableEmbedding
    (fun y : UnitSphere d ↦ ψ (greatCircleDist (actSphere g (northPole (d + 1))) y))
  rw [← hmp]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [fS]; rw [greatCircleDist_actSphere])

private lemma profileOfQuotKernel_mem_PsiSphereCap {d : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (hc_pos : 0 < c) (hc_lt : c < Real.pi)
    {Φ : (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ ⧸ sphereStabilizer d) →
      (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ ⧸ sphereStabilizer d) → ℝ}
    (hΦ : Φ ∈ F_quot (sphereStabilizer d) (sphereCapSet d c) (sphereCapSet d c)) :
    ∃ ψ ∈ PsiSphereCap d c, Φ = quotKernelOfProfile d hd ψ := by
  obtain ⟨hP1G, hU_pos, hU_neg⟩ := mem_F_quot_iff.mp hΦ
  obtain ⟨hPG, hdiag⟩ := mem_P1G_quot_iff.mp hP1G
  obtain ⟨hΦ_cont, hΦ_pd, hΦ_inv⟩ := mem_PG_quot_iff.mp hPG
  let φ_sub := (correspondence_real (sphereStabilizer d)).symm ⟨Φ, hPG⟩
  have hφ_pd : IsRealPositiveDefinite φ_sub.1 := (mem_P_GK_iff.mp φ_sub.2).2.1
  have hΦ_symm : ∀ p q, Φ p q = Φ q p := by
    intro p q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    have hker : (correspondence_real (sphereStabilizer d) φ_sub).1 = Φ :=
      congrArg Subtype.val
        ((correspondence_real (sphereStabilizer d)).apply_symm_apply ⟨Φ, hPG⟩)
    rw [← hker, correspondence_real_apply_mk, correspondence_real_apply_mk,
      ← inv_inv (b⁻¹ * a), mul_inv_rev, inv_inv, hφ_pd.map_inv]
  let K_S : UnitSphere d → UnitSphere d → ℝ :=
    fun x y ↦ Φ ((quotEquivSphere d hd).symm x) ((quotEquivSphere d hd).symm y)
  have hKS_symm : ∀ x y, K_S x y = K_S y x := fun x y ↦ hΦ_symm _ _
  have hKS_inv : ∀ (g : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ) (x y : UnitSphere d),
      K_S (actSphere g x) (actSphere g y) = K_S x y := fun g x y ↦ by
    have hsymm_smul (z : UnitSphere d) :
        (quotEquivSphere d hd).symm (actSphere g z) = g • (quotEquivSphere d hd).symm z := by
      apply (quotEquivSphere d hd).injective
      rw [(quotEquivSphere d hd).apply_symm_apply, quotEquivSphere_smul,
        (quotEquivSphere d hd).apply_symm_apply]
    dsimp only [K_S]
    rw [hsymm_smul x, hsymm_smul y, isGInvariantKernel_iff.mp hΦ_inv]
  let ψ : ℝ → ℝ := fun t ↦ K_S (northPole (d + 1)) (geodesicPoint d hd t)
  have hKS_eq : ∀ x y : UnitSphere d, K_S x y = ψ (greatCircleDist x y) :=
    eq_geodesicProfile_of_symm_actSphere_invariant hd hKS_symm hKS_inv
  have hΦ_eq : Φ = quotKernelOfProfile d hd ψ := by
    ext p q
    dsimp only [quotKernelOfProfile]
    rw [← hKS_eq]
    dsimp only [K_S]
    rw [(quotEquivSphere d hd).symm_apply_apply, (quotEquivSphere d hd).symm_apply_apply]
  have hψ_cont : Continuous ψ :=
    hΦ_cont.comp
      (continuous_const.prodMk
        ((quotEquivSphere d hd).symm.continuous.comp (continuous_geodesicPoint d hd)))
  have hψ0 : ψ 0 = 1 := by
    dsimp only [ψ, K_S]
    rw [geodesicPoint_zero]
    exact hdiag _
  have hψ_pd : IsPDKernel (fun x y : UnitSphere d ↦ (ψ (greatCircleDist x y) : ℂ)) := by
    rw [isPDKernel_iff] at hΦ_pd ⊢
    intro n x a
    have heq : (∑ i : Fin n, ∑ j : Fin n,
          (ψ (greatCircleDist (x i) (x j)) : ℂ) * a i * star (a j)) =
        ∑ i : Fin n, ∑ j : Fin n,
          (Φ ((quotEquivSphere d hd).symm (x i)) ((quotEquivSphere d hd).symm (x j)) : ℂ) *
            a i * star (a j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hKS_eq (x i) (x j)]
    rw [heq]
    exact hΦ_pd n (fun i ↦ (quotEquivSphere d hd).symm (x i)) a
  have hsymm_np : (quotEquivSphere d hd).symm (northPole (d + 1)) = QuotientGroup.mk 1 := by
    apply (quotEquivSphere d hd).injective
    rw [(quotEquivSphere d hd).apply_symm_apply, quotEquivSphere_mk, actSphere_one]
  have hψ_Ioc : ∀ t ∈ Set.Ioc c Real.pi, ψ t = 0 := fun t ⟨ht_gt, ht_le⟩ ↦ by
    have ht_Icc : t ∈ Set.Icc 0 Real.pi := ⟨by linarith [hc_pos], ht_le⟩
    let g := sphereSection (d + 1) (by omega) (geodesicPoint d hd t)
    have hsymm_gt : (quotEquivSphere d hd).symm (geodesicPoint d hd t) = QuotientGroup.mk g := by
      apply (quotEquivSphere d hd).injective
      rw [(quotEquivSphere d hd).apply_symm_apply, quotEquivSphere_mk]
      exact (actSphere_sphereSection_northPole (d + 1) (by omega) (geodesicPoint d hd t)).symm
    have hg_not : g ∉ sphereCapSet d c := by
      simp only [sphereCapSet, mem_ofPred_eq, not_le]
      rw [actSphere_sphereSection_northPole (d + 1) (by omega),
        greatCircleDist_northPole_geodesicPoint hd ht_Icc]
      exact ht_gt
    have hp0 : posPartFun (Φ (QuotientGroup.mk 1)) (QuotientGroup.mk g) = 0 := by
      by_contra hne
      apply hg_not
      apply hU_pos
      rw [kernelSupport_def, kernelSupportAt_def]
      exact subset_closure hne
    have hn0 : negPartFun (Φ (QuotientGroup.mk 1)) (QuotientGroup.mk g) = 0 := by
      by_contra hne
      apply hg_not
      apply hU_neg
      rw [kernelSupport_def, kernelSupportAt_def]
      exact subset_closure hne
    have hval0 : Φ (QuotientGroup.mk 1) (QuotientGroup.mk g) = 0 := by
      linarith [posPartFun_sub_negPartFun (Φ (QuotientGroup.mk 1)) (QuotientGroup.mk g)]
    dsimp only [ψ, K_S]
    rwa [hsymm_np, hsymm_gt]
  have hψ_cap : ∀ t ∈ Set.Icc c Real.pi, ψ t = 0 := fun t ⟨ht_ge, ht_le⟩ ↦ by
    rcases eq_or_lt_of_le ht_ge with htc | ht_gt
    · subst htc
      let seq : ℕ → ℝ := fun n ↦ c + (Real.pi - c) * ((n : ℝ) + 2)⁻¹
      have hmem : ∀ n : ℕ, seq n ∈ Set.Ioc c Real.pi := fun n ↦ by
        have hdiff : 0 < Real.pi - c := sub_pos.mpr hc_lt
        have hinv_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
        have hinv_le : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        exact ⟨by dsimp only [seq]; nlinarith, by dsimp only [seq]; nlinarith⟩
      have hlim : Tendsto seq atTop (𝓝 c) := by
        have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [seq] using tendsto_const_nhds.add (ht0.const_mul (Real.pi - c))
      exact tendsto_nhds_unique ((hψ_cont.tendsto c).comp hlim)
        ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ (hψ_Ioc (seq n) (hmem n)).symm)
    · exact hψ_Ioc t ⟨ht_gt, ht_le⟩
  refine ⟨ψ, ?_, hΦ_eq⟩
  rw [mem_PsiSphereCap_iff, mem_PsiSphere_iff]
  exact ⟨⟨hψ_cont.continuousOn, hψ0, hψ_pd⟩, hψ_cap⟩

/-- **Exact Homogeneous Specialization of the Spherical Turán Constant (`0 < c < π`,
`main.tex:448-452`)**: for `1 ≤ d`, `0 < c < π`, and any `x ∈ 𝕊^d`, the quotient Turán constant on
`SO(d + 1) / SO(d)` equals `TuranSphere d c x`. -/
theorem T_quot_sphereCapSet_eq_TuranSphere {d : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (hc_pos : 0 < c) (hc_lt : c < Real.pi) (x : UnitSphere d) :
    T_quot (haarProb (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ))
        (sphereStabilizer d) (sphereCapSet d c) =
      TuranSphere d c x := by
  rw [T_quot_eq_C_quot, C_quot_def, TuranSphere_def]
  congr 1; ext r; simp only [mem_image]
  constructor
  · rintro ⟨Φ, hΦ, rfl⟩
    obtain ⟨ψ, hψ_mem, hΦ_eq⟩ := profileOfQuotKernel_mem_PsiSphereCap hd hc_pos hc_lt hΦ
    refine ⟨ψ, hψ_mem, ?_⟩
    rw [hΦ_eq]
    exact (quotKernelOfProfile_integral hd ψ
      (mem_PsiSphere_iff.mp (mem_PsiSphereCap_iff.mp hψ_mem).1).1 x).symm
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨quotKernelOfProfile d hd ψ, quotKernelOfProfile_mem_F_quot hd hψ, ?_⟩
    exact quotKernelOfProfile_integral hd ψ
      (mem_PsiSphere_iff.mp (mem_PsiSphereCap_iff.mp hψ).1).1 x

/-! ### 5. Endpoint `c = π` Discrepancy (`Errata #4`, `main.tex:448-452`) and Corollary 19 -/

theorem sphereCapSet_pi (d : ℕ) : sphereCapSet d Real.pi = Set.univ := by
  ext g
  simp [sphereCapSet, (greatCircleDist_mem_Icc _ _).2]

/-- At `c = π`, `sphereCapSet d π = univ` so the quotient Turán constant equals `1`. -/
theorem T_quot_sphereCapSet_pi (d : ℕ) :
    T_quot (haarProb (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ))
        (sphereStabilizer d) (sphereCapSet d Real.pi) = 1 := by
  let G := Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ
  let K := sphereStabilizer d
  let μ := haarProb G
  let Φ₁ : (G ⧸ K) → (G ⧸ K) → ℝ := fun _ _ ↦ 1
  have hΦ₁_mem : Φ₁ ∈ F_quot K (sphereCapSet d Real.pi) (sphereCapSet d Real.pi) := by
    rw [sphereCapSet_pi, mem_F_quot_iff, mem_P1G_quot_iff, mem_PG_quot_iff]
    refine ⟨⟨⟨continuous_const, ?_, ?_⟩, fun _ ↦ rfl⟩, subset_univ _, subset_univ _⟩
    · rw [isPDKernel_iff]
      intro n _ a
      have hfact : (∑ i : Fin n, ∑ j : Fin n, ((1 : ℝ) : ℂ) * a i * star (a j)) =
          (∑ i : Fin n, a i) * star (∑ j : Fin n, a j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [star_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
      rw [hfact, Complex.star_def, Complex.mul_conj]
      exact RCLike.ofReal_nonneg.mpr (Complex.normSq_nonneg _)
    · rw [isGInvariantKernel_iff]; intro _ _ _; rfl
  have hΦ₁_int : ∫ q : G ⧸ K, Φ₁ (QuotientGroup.mk 1) q ∂(quotMeasure μ K) = 1 := by
    dsimp only [Φ₁]; rw [integral_const, probReal_univ, one_smul]
  have hupper : ∀ Φ ∈ F_quot K (sphereCapSet d Real.pi) (sphereCapSet d Real.pi),
      ∫ q : G ⧸ K, Φ (QuotientGroup.mk 1) q ∂(quotMeasure μ K) ≤ 1 := fun Φ hΦ ↦ by
    obtain ⟨hPG, hdiag⟩ := mem_P1G_quot_iff.mp (mem_F_quot_iff.mp hΦ).1
    obtain ⟨hΦ_cont, _, hΦ_inv⟩ := mem_PG_quot_iff.mp hPG
    let φ_sub := (correspondence_real K).symm ⟨Φ, hPG⟩
    have hbi_eq : biInvariantOfKernel K Φ = φ_sub.1 := by
      ext g
      rw [biInvariantOfKernel_apply, correspondence_real_symm_apply]
    have hφ1 : φ_sub.1 1 = 1 := by
      rw [← hbi_eq]
      exact (support_diag_one_iff hΦ_inv).mp fun g ↦ hdiag (QuotientGroup.mk g)
    have hφ_le : ∀ g : G, biInvariantOfKernel K Φ g ≤ 1 := fun g ↦ by
      rw [hbi_eq]
      exact (le_abs_self (φ_sub.1 g)).trans ((mem_P_GK_iff.mp φ_sub.2).2.1.abs_le_one hφ1 g)
    rw [← support_integral_eq_real μ K hΦ_cont]
    have hcont_bi : Continuous (biInvariantOfKernel K Φ) := by
      rw [hbi_eq]; exact (mem_P_GK_iff.mp φ_sub.2).1
    have hle := integral_mono (μ := μ)
      (hcont_bi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const (1 : ℝ)) hφ_le
    simpa [probReal_univ] using hle
  rw [T_quot_eq_C_quot, C_quot_def]
  refine le_antisymm
    (csSup_le ⟨1, Φ₁, hΦ₁_mem, hΦ₁_int⟩ (by rintro _ ⟨Φ, hΦ, rfl⟩; exact hupper Φ hΦ)) ?_
  rw [← hΦ₁_int]
  exact le_csSup ⟨1, by rintro _ ⟨Φ, hΦ, rfl⟩; exact hupper Φ hΦ⟩ ⟨Φ₁, hΦ₁_mem, rfl⟩

/-- Extremal spherical profile `ψ(t) = (1 + cos t) / 2` for `PsiSphereCap d π`. -/
def sphereHalfProfile (t : ℝ) : ℝ := (1 + Real.cos t) / 2

theorem sphereHalfProfile_mem_PsiSphereCap (d : ℕ) :
    sphereHalfProfile ∈ PsiSphereCap d Real.pi := by
  rw [mem_PsiSphereCap_iff, mem_PsiSphere_iff]
  refine ⟨⟨((continuous_const.add Real.continuous_cos).div_const 2).continuousOn,
    by simp [sphereHalfProfile], ?_⟩, fun t ht ↦ ?_⟩
  · rw [isPDKernel_iff]
    intro n x a
    have hrewrite :
        (∑ i : Fin n, ∑ j : Fin n,
          (sphereHalfProfile (greatCircleDist (x i) (x j)) : ℂ) * a i * star (a j)) =
        ((1 / 2 : ℝ) : ℂ) * ((∑ i : Fin n, a i) * star (∑ j : Fin n, a j) +
          ∑ k : Fin (d + 1),
            (∑ i : Fin n, ((x i : EuclideanSpace ℝ (Fin (d + 1))).ofLp k : ℂ) * a i) *
              star (∑ j : Fin n, ((x j : EuclideanSpace ℝ (Fin (d + 1))).ofLp k : ℂ) * a j)) := by
      have hterm (i j : Fin n) :
          (sphereHalfProfile (greatCircleDist (x i) (x j)) : ℂ) * a i * star (a j) =
            ((1 / 2 : ℝ) : ℂ) * (a i * star (a j) +
              ∑ k : Fin (d + 1),
                (((x i : EuclideanSpace ℝ (Fin (d + 1))).ofLp k : ℂ) * a i) *
                  star (((x j : EuclideanSpace ℝ (Fin (d + 1))).ofLp k : ℂ) * a j)) := by
        dsimp only [sphereHalfProfile]
        rw [cos_greatCircleDist]
        simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
        push_cast
        rw [show (1 + ∑ k : Fin (d + 1),
              ((x j : EuclideanSpace ℝ (Fin (d + 1))).ofLp k : ℂ) *
                ((x i : EuclideanSpace ℝ (Fin (d + 1))).ofLp k : ℂ)) / 2 * a i * star (a j) =
            ((1 / 2 : ℝ) : ℂ) * (a i * star (a j) +
              (∑ k : Fin (d + 1),
                ((x j : EuclideanSpace ℝ (Fin (d + 1))).ofLp k : ℂ) *
                  ((x i : EuclideanSpace ℝ (Fin (d + 1))).ofLp k : ℂ)) *
                (a i * star (a j))) by push_cast; ring]
        rw [Finset.sum_mul]
        have hsum_eq :
            (∑ k : Fin (d + 1),
              ((x j : EuclideanSpace ℝ (Fin (d + 1))).ofLp k : ℂ) *
                ((x i : EuclideanSpace ℝ (Fin (d + 1))).ofLp k : ℂ) *
                  (a i * star (a j))) =
            ∑ k : Fin (d + 1),
              (((x i : EuclideanSpace ℝ (Fin (d + 1))).ofLp k : ℂ) * a i) *
                star (((x j : EuclideanSpace ℝ (Fin (d + 1))).ofLp k : ℂ) * a j) :=
          Finset.sum_congr rfl fun k _ ↦ by
            simp only [star_mul', RCLike.star_def, Complex.conj_ofReal]
            ring
        rw [hsum_eq]
        push_cast; rfl
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [star_sum, Finset.mul_sum]
      · conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [star_sum, Finset.mul_sum]
    rw [hrewrite]
    have hnonneg_term (z : ℂ) : (0 : ℂ) ≤ z * star z := by
      rw [Complex.star_def, Complex.mul_conj]
      exact RCLike.ofReal_nonneg.mpr (Complex.normSq_nonneg _)
    have hsum_nn : (0 : ℂ) ≤ (∑ i : Fin n, a i) * star (∑ j : Fin n, a j) +
        ∑ k : Fin (d + 1),
          (∑ i : Fin n, ((x i : EuclideanSpace ℝ (Fin (d + 1))).ofLp k : ℂ) * a i) *
            star (∑ j : Fin n, ((x j : EuclideanSpace ℝ (Fin (d + 1))).ofLp k : ℂ) * a j) :=
      add_nonneg (hnonneg_term _) (Finset.sum_nonneg fun _ _ ↦ hnonneg_term _)
    exact mul_nonneg (RCLike.ofReal_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) hsum_nn
  · have hpi : t = Real.pi := le_antisymm ht.2 ht.1
    subst hpi; simp [sphereHalfProfile]

theorem integral_sphereHalfProfile {d : ℕ} (x : UnitSphere d) :
    ∫ y : UnitSphere d, sphereHalfProfile (greatCircleDist x y) ∂(sphereMeasure d) = 1 / 2 := by
  let f : UnitSphere d → ℝ := fun y ↦ sphereHalfProfile (greatCircleDist x y)
  have hf_cont : Continuous f :=
    ((continuous_const.add Real.continuous_cos).div_const 2).comp
      (continuous_greatCircleDist.comp (continuous_const.prodMk continuous_id))
  have hf_int : Integrable f (sphereMeasure d) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hant_int : Integrable (fun y ↦ f (antipodeSphere y)) (sphereMeasure d) :=
    (hf_cont.comp (antipodeHomeomorph d).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmp : ∫ y, f (antipodeSphere y) ∂(sphereMeasure d) = ∫ y, f y ∂(sphereMeasure d) :=
    (measurePreserving_antipodeSphere d).integral_comp
      (antipodeHomeomorph d).measurableEmbedding f
  have hsum1 : ∀ y : UnitSphere d, f y + f (antipodeSphere y) = 1 := fun y ↦ by
    dsimp only [f, sphereHalfProfile]
    rw [cos_greatCircleDist_antipode_right]
    ring
  have hint_sum : ∫ y, (f y + f (antipodeSphere y)) ∂(sphereMeasure d) = 1 := by
    simp_rw [hsum1]; rw [integral_const, probReal_univ, one_smul]
  rw [integral_add hf_int hant_int, hmp] at hint_sum
  change ∫ y, f y ∂(sphereMeasure d) = 1 / 2
  linarith

/-- At the antipodal endpoint `c = π`, `PsiSphereCap d π` enforces `ψ(π) = 0` and yields
`TuranSphere d π x = 1 / 2`. -/
theorem TuranSphere_pi_eq_half {d : ℕ} (x : UnitSphere d) :
    TuranSphere d Real.pi x = 1 / 2 := by
  have hupper : ∀ ψ ∈ PsiSphereCap d Real.pi,
      ∫ y : UnitSphere d, ψ (greatCircleDist x y) ∂(sphereMeasure d) ≤ 1 / 2 := by
    intro ψ hψ
    obtain ⟨hψS, hψ_cap⟩ := mem_PsiSphereCap_iff.mp hψ
    obtain ⟨hψ_cont, hψ0, hψ_pd⟩ := mem_PsiSphere_iff.mp hψS
    have hψ_pi : ψ Real.pi = 0 := hψ_cap Real.pi ⟨le_rfl, le_rfl⟩
    have hpair_le : ∀ y : UnitSphere d,
        ψ (greatCircleDist x y) + ψ (greatCircleDist x (antipodeSphere y)) ≤ 1 := fun y ↦ by
      let pts : Fin 4 → UnitSphere d := ![x, antipodeSphere x, y, antipodeSphere y]
      let coeff : Fin 4 → ℂ := ![1, 1, -1, -1]
      have hpd4 := ((isPDKernel_iff.mp hψ_pd) 4 pts coeff).1
      rw [Complex.zero_re] at hpd4
      have hexp :
          (∑ i : Fin 4, ∑ j : Fin 4,
            (ψ (greatCircleDist (pts i) (pts j)) : ℂ) * coeff i * star (coeff j)).re =
          4 - 4 * (ψ (greatCircleDist x y) + ψ (greatCircleDist x (antipodeSphere y))) := by
        simp only [Fin.sum_univ_four, Fin.isValue, pts, coeff, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        rw [greatCircleDist_self, greatCircleDist_self, greatCircleDist_self, greatCircleDist_self,
          greatCircleDist_antipode_right, greatCircleDist_antipode_right,
          greatCircleDist_symm (antipodeSphere x) x, greatCircleDist_antipode_right,
          greatCircleDist_symm (antipodeSphere y) y, greatCircleDist_antipode_right,
          greatCircleDist_antipode_antipode, greatCircleDist_antipode_left,
          greatCircleDist_symm y x, greatCircleDist_symm (antipodeSphere y) x,
          greatCircleDist_symm y (antipodeSphere x), greatCircleDist_antipode_left,
          greatCircleDist_symm (antipodeSphere y) (antipodeSphere x),
          greatCircleDist_antipode_antipode, hψ0, hψ_pi]
        norm_num; ring
      linarith
    let f : UnitSphere d → ℝ := fun y ↦ ψ (greatCircleDist x y)
    have hf_cont : Continuous f :=
      hψ_cont.comp_continuous
        (continuous_greatCircleDist.comp (continuous_const.prodMk continuous_id))
        fun y ↦ greatCircleDist_mem_Icc _ _
    have hf_int : Integrable f (sphereMeasure d) :=
      hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hant_int : Integrable (fun y ↦ f (antipodeSphere y)) (sphereMeasure d) :=
      (hf_cont.comp (antipodeHomeomorph d).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmp : ∫ y, f (antipodeSphere y) ∂(sphereMeasure d) = ∫ y, f y ∂(sphereMeasure d) :=
      (measurePreserving_antipodeSphere d).integral_comp
        (antipodeHomeomorph d).measurableEmbedding f
    have hint_le := integral_mono (hf_int.add hant_int) (integrable_const (1 : ℝ)) hpair_le
    change (∫ y, (f y + f (antipodeSphere y)) ∂(sphereMeasure d)) ≤
      ∫ _ : UnitSphere d, (1 : ℝ) ∂(sphereMeasure d) at hint_le
    rw [integral_add hf_int hant_int, hmp, integral_const, probReal_univ, one_smul] at hint_le
    change ∫ y, f y ∂(sphereMeasure d) ≤ 1 / 2
    linarith
  rw [TuranSphere_def]
  refine le_antisymm
    (csSup_le ⟨1 / 2, sphereHalfProfile, sphereHalfProfile_mem_PsiSphereCap d,
      integral_sphereHalfProfile x⟩ (by rintro _ ⟨ψ, hψ, rfl⟩; exact hupper ψ hψ)) ?_
  rw [← integral_sphereHalfProfile x]
  exact le_csSup ⟨1 / 2, by rintro _ ⟨ψ, hψ, rfl⟩; exact hupper ψ hψ⟩
    ⟨sphereHalfProfile, sphereHalfProfile_mem_PsiSphereCap d, rfl⟩

/-- Non-vacuity of the `c = π` spherical cap setup (`main.tex:448-452`) in dimension `d = 2`. -/
theorem nonvacuous_sphereCap_endpoint_pi :
    (2 : ℕ) ≥ 1 ∧ (0 : ℝ) < Real.pi ∧ Real.pi ≤ Real.pi ∧
      (F_quot (sphereStabilizer 2) (sphereCapSet 2 Real.pi) (sphereCapSet 2 Real.pi)).Nonempty ∧
      (PsiSphereCap 2 Real.pi).Nonempty :=
  ⟨by decide, Real.pi_pos, le_rfl,
    ⟨quotKernelOfProfile 2 (by decide) sphereHalfProfile,
      quotKernelOfProfile_mem_F_quot (by decide) (sphereHalfProfile_mem_PsiSphereCap 2)⟩,
    ⟨sphereHalfProfile, sphereHalfProfile_mem_PsiSphereCap 2⟩⟩

/-- **Discrepancy at `c = π` (`main.tex:448-452`, `Errata #4`)**: at the antipodal endpoint
`c = π`, `T_quot` on `SO(d + 1) / SO(d)` equals `1` whereas `TuranSphere d π x = 1 / 2`. -/
theorem sphereCap_endpoint_pi_discrepancy (d : ℕ) (x : UnitSphere d) :
    T_quot (haarProb (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ))
        (sphereStabilizer d) (sphereCapSet d Real.pi) = 1 ∧
      TuranSphere d Real.pi x = 1 / 2 ∧
      T_quot (haarProb (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ))
          (sphereStabilizer d) (sphereCapSet d Real.pi) ≠
        TuranSphere d Real.pi x := by
  rw [T_quot_sphereCapSet_pi d, TuranSphere_pi_eq_half x]
  exact ⟨rfl, rfl, by norm_num⟩

/-- **Corollary 19 (`exists_extremal_TuranSphere`, `main.tex:715-716`)**: for every `d ≥ 1`,
every cap radius `0 < c ≤ π`, and every basepoint `x ∈ 𝕊^d`, there exists an extremal function
`ψ ∈ PsiSphereCap d c` attaining `TuranSphere d c x`. -/
theorem exists_extremal_TuranSphere {d : ℕ} (hd : 1 ≤ d) {c : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ Real.pi) (x : UnitSphere d) :
    ∃ ψ ∈ PsiSphereCap d c,
      ∫ y : UnitSphere d, ψ (greatCircleDist x y) ∂(sphereMeasure d) = TuranSphere d c x := by
  rcases eq_or_lt_of_le hc_le with rfl | hc_lt
  · exact ⟨sphereHalfProfile, sphereHalfProfile_mem_PsiSphereCap d,
      (integral_sphereHalfProfile x).trans (TuranSphere_pi_eq_half x).symm⟩
  · let μ := haarProb (Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
    obtain ⟨Φ, hΦ_mem, hΦ_int⟩ :=
      generalKtheorem_quot μ (sphereStabilizer d)
        (isClosed_sphereCapSet d c) (isBiInvariantSet_sphereCapSet d c)
        (sphereCapSet_mem_nhds_one hc_pos) (measure_ne_top _ _) (isClosed_sphereCapSet d c)
    obtain ⟨ψ, hψ_mem, hΦ_eq⟩ := profileOfQuotKernel_mem_PsiSphereCap hd hc_pos hc_lt hΦ_mem
    refine ⟨ψ, hψ_mem, ?_⟩
    rw [← quotKernelOfProfile_integral hd ψ
        (mem_PsiSphere_iff.mp (mem_PsiSphereCap_iff.mp hψ_mem).1).1 x,
      ← hΦ_eq, hΦ_int, ← T_quot_eq_C_quot]
    exact T_quot_sphereCapSet_eq_TuranSphere hd hc_pos hc_lt x

end Papers.arxiv_2511_13908

