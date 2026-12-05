/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria P. Fernando, S. M. Mallikarjunaiah,
   "An \textsf{AT1} phase-field framework for quasi-static anti-plane shear fracture: Unifying
   $\xi$-based adaptivity and nonlinear strain energy density function", arXiv:2506.23249 (v1),
   https://arxiv.org/abs/2506.23249. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.BoundedVariation.LebesgueDecomposition
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.BoundedVariation.WeakDerivative
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Constitutive Laws and Function Spaces for Strain-Limiting Fracture

Formalization of Section 2.1 (`\label{intro_model}`,
`\eqref{SL1-rephrased}`–`\eqref{eqn:main-rephrased}`) and linear Hooke's law of Fernando and
Mallikarjunaiah on planar Sobolev/BV/SBV spaces, Frobenius tensor pairings, Saint-Venant strain
compatibility, and algebraically nonlinear strain-limiting constitutive relations
(`arXiv:2506.23249v1`, `P2-MPF-SMM.tex`).

## Main declarations

- **Planar domain and function spaces**: `PlanarE2`, `unitSquareOpen`, `isBounded_unitSquareOpen`,
  `nonempty_unitSquareOpen`, `volume_unitSquareOpen_eq_one`, `H1Space`, `H10Submodule`, `BVSpace`,
  `IsSBV`, `isSBV_empty_of_h1`, `stepJumpFun`, `stepJumpSet`, `isSBV_stepJumpFun`,
  `not_exists_h1_ae_eq_stepJumpFun`.
- **Frobenius pairing, symmetric gradient, Saint-Venant compatibility, and constitutive laws**:
  `frobInner`, `frobNorm`, `symGrad`, `hookeStress`, `IsStrainLimiting`, `quadImplicitStrain`,
  `specializedStrain`, `IsEquilibriumStress`, `isEquilibriumStress_const`, `planarWeakSymGrad`,
  `IsSaintVenantCompatible2D`, `isSaintVenantCompatible2D_planarWeakSymGrad`.

## Source correspondence

Read against `P2-MPF-SMM.tex`:
- `\label{intro_model}`: `PlanarE2`, `unitSquareOpen`, `H1Space`, `H10Submodule`, `BVSpace`,
  `IsSBV`, `isSBV_empty_of_h1`, `isSBV_stepJumpFun`.
- `\label{SL1-rephrased}`–`\label{eqn:main-rephrased}` and Hooke's law (line 300): `hookeStress`,
  `IsStrainLimiting`, `quadImplicitStrain`, `specializedStrain`, `symGrad`, `IsEquilibriumStress`,
  `planarWeakSymGrad`, `IsSaintVenantCompatible2D`, `isSaintVenantCompatible2D_planarWeakSymGrad`.
-/

namespace Papers.arxiv_2506_23249

@[expose] public section

open MeasureTheory Set TopologicalSpace Filter
open scoped Distributions ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### Section 1: Planar Domain and Function Spaces -/

section PlanarDomains

/-- The two-dimensional Euclidean plane `ℝ²` modeled as `EuclideanSpace ℝ (Fin 2)`. -/
abbrev PlanarE2 := EuclideanSpace ℝ (Fin 2)

/-- The open unit square `(0, 1)²` as an open subset of `PlanarE2`. -/
def unitSquareOpen : Opens PlanarE2 :=
  ⟨{x : PlanarE2 | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}, by
    have hc0 : Continuous fun x : PlanarE2 ↦ x 0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    have hc1 : Continuous fun x : PlanarE2 ↦ x 1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
    exact (isOpen_lt continuous_const hc0).inter ((isOpen_lt hc0 continuous_const).inter
      ((isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const)))⟩

/-- Defining characterization of `unitSquareOpen`. -/
theorem unitSquareOpen_def : (unitSquareOpen : Set PlanarE2) =
    {x : PlanarE2 | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1} := rfl

@[simp, grind =]
theorem mem_unitSquareOpen_iff (x : PlanarE2) :
    x ∈ unitSquareOpen ↔ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 := Iff.rfl

/-- The open unit square `unitSquareOpen` is bounded in `PlanarE2`. -/
theorem isBounded_unitSquareOpen : Bornology.IsBounded (unitSquareOpen : Set PlanarE2) := by
  refine Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨2, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff]; change x ∈ unitSquareOpen at hx
  have hx' := (mem_unitSquareOpen_iff x).1 hx
  have h0 : ‖x 0‖ ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs, sq_abs, sq_le_one_iff_abs_le_one, abs_of_pos hx'.1]; exact hx'.2.1.le
  have h1 : ‖x 1‖ ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs, sq_abs, sq_le_one_iff_abs_le_one, abs_of_pos hx'.2.2.1]
    exact hx'.2.2.2.le
  have hsq : ‖x‖ ^ 2 < 2 ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; linarith
  exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).1 hsq.le

/-- The open unit square `unitSquareOpen` is nonempty. -/
theorem nonempty_unitSquareOpen : (unitSquareOpen : Set PlanarE2).Nonempty :=
  ⟨WithLp.toLp 2 ![1 / 2, 1 / 2],
    by change _ ∈ unitSquareOpen; rw [mem_unitSquareOpen_iff]; norm_num⟩

/-- The two-dimensional Lebesgue measure of `unitSquareOpen` is `1`. -/
theorem volume_unitSquareOpen_eq_one :
    (volume : Measure PlanarE2) (unitSquareOpen : Set PlanarE2) = 1 := by
  let s : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1
  have hpre :
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' s = (unitSquareOpen : Set PlanarE2) := by
    ext x
    simp only [Set.mem_preimage, s, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo,
      Fin.forall_fin_two, SetLike.mem_coe, mem_unitSquareOpen_iff]
    change (0 < x.ofLp 0 ∧ x.ofLp 0 < 1) ∧ 0 < x.ofLp 1 ∧ x.ofLp 1 < 1 ↔
      0 < x.ofLp 0 ∧ x.ofLp 0 < 1 ∧ 0 < x.ofLp 1 ∧ x.ofLp 1 < 1
    tauto
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]
  simp

/-- The first-order `L²` Sobolev space `H¹(Ω) = W^{1,2}(Ω)` on a planar open domain `Ω`. -/
noncomputable abbrev H1Space (Ω : Opens PlanarE2) := TauCeti.W1p (volume : Measure PlanarE2) Ω 2

/-- The closed subspace `H₀¹(Ω) = W₀^{1,2}(Ω)` inside `H1Space Ω`. -/
noncomputable abbrev H10Submodule (Ω : Opens PlanarE2) :=
  TauCeti.w1p0Submodule (volume : Measure PlanarE2) Ω 2

/-- The space `BV(Ω)` of integrable functions of bounded variation on `Ω`. -/
noncomputable abbrev BVSpace (Ω : Opens PlanarE2) := TauCeti.BV (volume : Measure PlanarE2) Ω

/-- A function `u : PlanarE2 → ℝ` belongs to `SBV(Ω)` with jump set `J : Set Ω` when `u ∈ BV(Ω)`,
`J` is countably `1`-rectifiable in `PlanarE2`, and the singular part of `|Du|` relative to
Lebesgue measure on `Ω` vanishes outside `J`. -/
def IsSBV (Ω : Opens PlanarE2) (u : PlanarE2 → ℝ) (J : Set Ω) : Prop :=
  TauCeti.MemBV volume Ω u ∧ TauCeti.CountablyRectifiable 1 (Subtype.val '' J) ∧
    (TauCeti.variationMeasure volume Ω u).singularPart (volume.comap Subtype.val) Jᶜ = 0

/-- Defining formula for `IsSBV`. -/
theorem isSBV_def (Ω : Opens PlanarE2) (u : PlanarE2 → ℝ) (J : Set Ω) :
    IsSBV Ω u J = (TauCeti.MemBV volume Ω u ∧ TauCeti.CountablyRectifiable 1 (Subtype.val '' J) ∧
      (TauCeti.variationMeasure volume Ω u).singularPart (volume.comap Subtype.val) Jᶜ = 0) := rfl

@[simp, grind =]
theorem isSBV_iff {Ω : Opens PlanarE2} {u : PlanarE2 → ℝ} {J : Set Ω} :
    IsSBV Ω u J ↔ TauCeti.MemBV volume Ω u ∧ TauCeti.CountablyRectifiable 1 (Subtype.val '' J) ∧
      (TauCeti.variationMeasure volume Ω u).singularPart (volume.comap Subtype.val) Jᶜ = 0 :=
  Iff.rfl

/-- An `SBV` function belongs to `BV(Ω)`. -/
theorem IsSBV.memBV {Ω : Opens PlanarE2} {u : PlanarE2 → ℝ} {J : Set Ω} (h : IsSBV Ω u J) :
    TauCeti.MemBV volume Ω u := h.1

/-- The jump set of an `SBV` function is countably `1`-rectifiable. -/
theorem IsSBV.countablyRectifiable {Ω : Opens PlanarE2} {u : PlanarE2 → ℝ} {J : Set Ω}
    (h : IsSBV Ω u J) : TauCeti.CountablyRectifiable 1 (Subtype.val '' J) := h.2.1

/-- The singular part of the variation measure of an `SBV` function vanishes off its jump set. -/
theorem IsSBV.singularPart_compl_eq_zero {Ω : Opens PlanarE2} {u : PlanarE2 → ℝ} {J : Set Ω}
    (h : IsSBV Ω u J) :
    (TauCeti.variationMeasure volume Ω u).singularPart (volume.comap Subtype.val) Jᶜ = 0 := h.2.2

/-- `IsSBV` is invariant under almost-everywhere modification on `Ω`. -/
theorem isSBV_congr_ae {Ω : Opens PlanarE2} {u v : PlanarE2 → ℝ} {J : Set Ω}
    (h : u =ᵐ[volume.restrict (Ω : Set PlanarE2)] v) : IsSBV Ω u J ↔ IsSBV Ω v J := by
  rw [isSBV_iff, isSBV_iff, TauCeti.memBV_congr_ae h, TauCeti.variationMeasure_congr_ae h]

/-- Every `IsSBV` function defines a class in `BVSpace Ω` agreeing with it almost everywhere. -/
theorem bvSpace_of_isSBV {Ω : Opens PlanarE2} {u : PlanarE2 → ℝ} {J : Set Ω} (h : IsSBV Ω u J) :
    ∃ v : BVSpace Ω, (v : PlanarE2 → ℝ) =ᵐ[volume.restrict Ω] u :=
  ⟨TauCeti.BV.ofFunction u h.memBV, TauCeti.BV.coeFn_ofFunction u h.memBV⟩

/-- Every `u ∈ H¹(Ω)` on a finite-volume open planar domain `Ω` satisfies `IsSBV Ω u ∅`. -/
theorem isSBV_empty_of_h1 {Ω : Opens PlanarE2} (hΩ : volume (Ω : Set PlanarE2) ≠ ⊤)
    (u : H1Space Ω) : IsSBV Ω (TauCeti.W1p.value u) ∅ := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set PlanarE2)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hΩ⟩
  have hw := TauCeti.W1p.hasWeakFDerivOn u
  have hmem1 : IntegrableOn (TauCeti.W1p.value u) Ω volume :=
    ((Lp.memLp (TauCeti.W1p.value u)).mono_exponent one_le_two).integrable le_rfl
  have hgrad1 : IntegrableOn (fun x ↦ innerSL ℝ (TauCeti.W1p.gradient u x)) Ω volume :=
    ((Lp.memLp (TauCeti.W1p.gradient u)).of_le
      ((innerSL ℝ (E := PlanarE2)).continuous.comp_aestronglyMeasurable
        (Lp.memLp (TauCeti.W1p.gradient u)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simp [innerSL_apply_norm])).mono_exponent
      one_le_two |>.integrable le_rfl
  have htv : TauCeti.totalVariationOn volume Ω (TauCeti.W1p.value u) < ∞ := by
    rw [hw.totalVariationOn_eq_setLIntegral_enorm, ← hasFiniteIntegral_iff_eNorm]
    exact hgrad1.hasFiniteIntegral
  have hac : TauCeti.variationMeasure volume Ω (TauCeti.W1p.value u) ≪ volume.comap Subtype.val :=
    (TauCeti.HasWeakFDerivOn.variationMeasure_eq_withDensity hw) ▸
      withDensity_absolutelyContinuous _ _
  exact ⟨TauCeti.memBV_iff.mpr ⟨hmem1, htv⟩, by simp,
    by simp [Measure.singularPart_eq_zero_of_ac hac]⟩

/-- Every `u ∈ H¹(Ω)` on a bounded open planar domain `Ω` satisfies `IsSBV Ω u ∅`. -/
theorem isSBV_empty_of_h1_of_isBounded {Ω : Opens PlanarE2}
    (hΩ : Bornology.IsBounded (Ω : Set PlanarE2)) (u : H1Space Ω) :
    IsSBV Ω (TauCeti.W1p.value u) ∅ := isSBV_empty_of_h1 hΩ.measure_lt_top.ne u

/-- Planar step function jumping across the vertical midline `x₀ = 1/2`. -/
noncomputable def stepJumpFun : PlanarE2 → ℝ := fun x ↦ if x 0 < 1 / 2 then 0 else 1

/-- Defining formula for `stepJumpFun`. -/
theorem stepJumpFun_def : stepJumpFun = fun x : PlanarE2 ↦ if x 0 < 1 / 2 then 0 else 1 := rfl

@[simp, grind =]
theorem stepJumpFun_apply (x : PlanarE2) :
    stepJumpFun x = if x 0 < 1 / 2 then 0 else 1 := rfl

/-- The jump segment `{x ∈ unitSquareOpen | x₀ = 1/2}` inside `unitSquareOpen`. -/
def stepJumpSet : Set unitSquareOpen := {x : unitSquareOpen | x.1 0 = 1 / 2}

/-- Defining formula for `stepJumpSet`. -/
theorem stepJumpSet_def : stepJumpSet = {x : unitSquareOpen | x.1 0 = 1 / 2} := rfl

@[simp, grind =]
theorem mem_stepJumpSet_iff (x : unitSquareOpen) : x ∈ stepJumpSet ↔ x.1 0 = 1 / 2 := Iff.rfl

private noncomputable def midlineIso : ℝ → PlanarE2 := fun t ↦ WithLp.toLp 2 ![1 / 2, t]

private lemma isometry_midlineIso : Isometry midlineIso := Isometry.of_dist_eq fun s t ↦ by
  rw [Real.dist_eq, dist_eq_norm, ← Real.sqrt_sq (abs_nonneg (s - t)),
    EuclideanSpace.norm_eq, Fin.sum_univ_two]; congr 1; simp [midlineIso, sq_abs]

private lemma image_Ioo_midlineIso : midlineIso '' Set.Ioo (0 : ℝ) 1 =
    (unitSquareOpen : Set PlanarE2) ∩ {x : PlanarE2 | x 0 = 1 / 2} := by
  ext x; refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, by simp [midlineIso]⟩
    change midlineIso t ∈ unitSquareOpen; rw [mem_unitSquareOpen_iff]
    exact ⟨by norm_num [midlineIso], by norm_num [midlineIso],
      by simpa [midlineIso] using ht.1, by simpa [midlineIso] using ht.2⟩
  · rintro ⟨hx, hx0⟩; change x ∈ unitSquareOpen at hx; rw [mem_unitSquareOpen_iff] at hx
    refine ⟨x 1, ⟨hx.2.2.1, hx.2.2.2⟩, ?_⟩
    ext i; fin_cases i <;> [simpa [midlineIso] using hx0.symm; simp [midlineIso]]

private lemma subtype_val_image_stepJumpSet :
    (Subtype.val : unitSquareOpen → PlanarE2) '' stepJumpSet =
      (unitSquareOpen : Set PlanarE2) ∩ {x : PlanarE2 | x 0 = 1 / 2} := by
  ext x; simp only [Set.mem_image, mem_stepJumpSet_iff, Set.mem_inter_iff, SetLike.mem_coe,
    Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right, exists_prop]

/-- The total variation of `stepJumpFun` on `unitSquareOpen` equals `1`. -/
theorem totalVariationOn_stepJumpFun :
    TauCeti.totalVariationOn volume unitSquareOpen stepJumpFun = 1 := by
  let e₀ : PlanarE2 := WithLp.toLp 2 ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [e₀]
  have hinner (x : PlanarE2) : ⟪x, e₀⟫_ℝ = x 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀]
  have hstep : stepJumpFun =
      fun x ↦ 1 - ({y : PlanarE2 | ⟪y, e₀⟫_ℝ < 1 / 2}.indicator (1 : PlanarE2 → ℝ)) x := by
    ext x; simp only [stepJumpFun, hinner, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> norm_num
  rw [hstep, TauCeti.totalVariationOn_const_sub, ← TauCeti.perimeter_def,
    TauCeti.perimeter_setOf_inner_lt he₀ (1 / 2) unitSquareOpen, finrank_euclideanSpace_fin]
  norm_num only
  rw [show {x : PlanarE2 | ⟪x, e₀⟫_ℝ = 1 / 2} = {x : PlanarE2 | x 0 = 1 / 2} by
    ext x; simp [hinner], ← image_Ioo_midlineIso,
    isometry_midlineIso.euclideanHausdorffMeasure_image]
  have hvol1 : (μHE[1] : Measure ℝ) = volume := by
    rw [← Module.finrank_self ℝ]; exact InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  rw [hvol1, Real.volume_Ioo]; norm_num

private lemma integrableOn_stepJumpFun : IntegrableOn stepJumpFun unitSquareOpen volume := by
  have hm : Measurable stepJumpFun := measurable_const.ite
    (measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable measurable_const)
    measurable_const
  refine Measure.integrableOn_of_bounded (by rw [volume_unitSquareOpen_eq_one]; norm_num)
    hm.aestronglyMeasurable (M := 1) (ae_of_all _ fun x ↦ ?_)
  simp only [stepJumpFun, Real.norm_eq_abs]; split_ifs <;> norm_num

private lemma variationMeasure_stepJumpFun_compl_eq_zero :
    TauCeti.variationMeasure volume unitSquareOpen stepJumpFun stepJumpSetᶜ = 0 := by
  let U₁ : Opens PlanarE2 := unitSquareOpen ⊓ ⟨{x : PlanarE2 | x 0 < 1 / 2},
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const⟩
  let U₂ : Opens PlanarE2 := unitSquareOpen ⊓ ⟨{x : PlanarE2 | 1 / 2 < x 0},
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous⟩
  have hfin : ∀ K, IsCompact K → K ⊆ unitSquareOpen → ∃ U : Opens PlanarE2,
      K ⊆ (U : Set PlanarE2) ∧ TauCeti.totalVariationOn volume U stepJumpFun ≠ ∞ :=
    fun _ _ hKΩ ↦
      ⟨unitSquareOpen, hKΩ, by rw [totalVariationOn_stepJumpFun]; exact ENNReal.one_ne_top⟩
  have hconst (U : Opens PlanarE2) (hU : U ≤ unitSquareOpen) (c : ℝ)
      (hc : stepJumpFun =ᵐ[volume.restrict (U : Set PlanarE2)] fun _ ↦ c) :
      TauCeti.variationMeasure volume unitSquareOpen stepJumpFun
        (Subtype.val ⁻¹' (U : Set PlanarE2)) = 0 := by
    rw [TauCeti.variationMeasure_preimage_coe integrableOn_stepJumpFun.locallyIntegrableOn hfin hU,
      TauCeti.totalVariationOn_congr_ae hc, TauCeti.totalVariationOn_const]
  have hU₁ := hconst U₁ inf_le_left 0 (by
    filter_upwards [ae_restrict_mem U₁.isOpen.measurableSet] with x hx
    rw [stepJumpFun_apply, ite_eq_left_iff.mpr fun h ↦ absurd (show x 0 < 1 / 2 from hx.2) h])
  have hU₂ := hconst U₂ inf_le_left 1 (by
    filter_upwards [ae_restrict_mem U₂.isOpen.measurableSet] with x hx
    rw [stepJumpFun_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hx.2))])
  have hsub : stepJumpSetᶜ ⊆
      (Subtype.val ⁻¹' (U₁ : Set PlanarE2)) ∪ (Subtype.val ⁻¹' (U₂ : Set PlanarE2)) := by
    intro x hx; rcases lt_trichotomy (x.1 0) (1 / 2) with hlt | heq | hgt
    · exact Or.inl ⟨x.2, hlt⟩
    · exact (hx heq).elim
    · exact Or.inr ⟨x.2, hgt⟩
  exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq
    (by rw [hU₁, hU₂, add_zero]))) zero_le

/-- `stepJumpFun` is a non-constant discontinuous function in `SBV(unitSquareOpen)` with jump
set `stepJumpSet`. -/
theorem isSBV_stepJumpFun : IsSBV unitSquareOpen stepJumpFun stepJumpSet := by
  have htv_lt : TauCeti.totalVariationOn volume unitSquareOpen stepJumpFun < ∞ := by
    rw [totalVariationOn_stepJumpFun]; exact ENNReal.one_lt_top
  have hrect : TauCeti.CountablyRectifiable 1 (Subtype.val '' stepJumpSet) := by
    let f : EuclideanSpace ℝ (Fin 1) → PlanarE2 := fun t ↦ midlineIso (t 0)
    have hflip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun s t ↦ by
      rw [NNReal.coe_one, one_mul, isometry_midlineIso.dist_eq, Real.dist_eq, dist_eq_norm,
        EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.sqrt_sq_eq_abs, PiLp.sub_apply]
    refine (TauCeti.CountablyRectifiable.of_lipschitzOnWith (A := Set.univ)
      hflip.lipschitzOnWith).mono ?_
    rw [subtype_val_image_stepJumpSet, Set.image_univ]; rintro x ⟨_, hx0⟩
    refine ⟨WithLp.toLp 2 ![x 1], ?_⟩
    ext i; fin_cases i <;> [simpa [f, midlineIso] using hx0.symm; simp [f, midlineIso]]
  exact ⟨TauCeti.memBV_iff.mpr ⟨integrableOn_stepJumpFun, htv_lt⟩, hrect,
    le_antisymm ((Measure.singularPart_le _ _ stepJumpSetᶜ).trans_eq
      variationMeasure_stepJumpFun_compl_eq_zero) zero_le⟩

/-- `stepJumpFun` does not belong to `H¹(unitSquareOpen)`. -/
theorem not_exists_h1_ae_eq_stepJumpFun :
    ¬ ∃ u : H1Space unitSquareOpen,
      (TauCeti.W1p.value u : PlanarE2 → ℝ) =ᵐ[volume.restrict unitSquareOpen] stepJumpFun := by
  rintro ⟨u, hu⟩
  have hvol_J : (volume.comap (Subtype.val : unitSquareOpen → PlanarE2)) stepJumpSet = 0 := by
    have hemb := MeasurableEmbedding.subtype_coe unitSquareOpen.isOpen.measurableSet
    have hJm : MeasurableSet stepJumpSet := measurableSet_eq_fun
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_subtype_val).measurable
      measurable_const
    have hcomap : (volume.comap (Subtype.val : unitSquareOpen → PlanarE2)) stepJumpSet =
        volume ((Subtype.val : unitSquareOpen → PlanarE2) '' stepJumpSet) :=
      Measure.comap_apply _ Subtype.val_injective (fun _ ht ↦ hemb.measurableSet_image' ht)
        volume hJm
    rw [hcomap, subtype_val_image_stepJumpSet,
      ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
    have h1_lt : μHE[1] ((unitSquareOpen : Set PlanarE2) ∩ {x : PlanarE2 | x 0 = 1 / 2}) ≠ ⊤ := by
      rw [← image_Ioo_midlineIso, isometry_midlineIso.euclideanHausdorffMeasure_image,
        show (μHE[1] : Measure ℝ) = volume by
          rw [← Module.finrank_self ℝ]; exact InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
        Real.volume_Ioo]
      norm_num
    exact (Measure.euclideanHausdorffMeasure_zero_or_top
      (by norm_num : 1 < 2) _).resolve_right h1_lt
  have hac : TauCeti.variationMeasure volume unitSquareOpen (TauCeti.W1p.value u) ≪
      volume.comap Subtype.val :=
    (TauCeti.HasWeakFDerivOn.variationMeasure_eq_withDensity (TauCeti.W1p.hasWeakFDerivOn u)) ▸
      withDensity_absolutelyContinuous _ _
  have hmeas_J : TauCeti.variationMeasure volume unitSquareOpen stepJumpFun stepJumpSet = 0 :=
    (TauCeti.variationMeasure_congr_ae hu) ▸ hac hvol_J
  have htv_eq : TauCeti.variationMeasure volume unitSquareOpen stepJumpFun Set.univ = 1 := by
    have hfin : ∀ K, IsCompact K → K ⊆ unitSquareOpen → ∃ U : Opens PlanarE2,
        K ⊆ (U : Set PlanarE2) ∧ TauCeti.totalVariationOn volume U stepJumpFun ≠ ∞ :=
      fun _ _ hKΩ ↦ ⟨unitSquareOpen, hKΩ, isSBV_stepJumpFun.memBV.totalVariationOn_lt_top.ne⟩
    rw [TauCeti.variationMeasure_univ integrableOn_stepJumpFun.locallyIntegrableOn hfin,
      totalVariationOn_stepJumpFun]
  have h1le0 : (1 : ℝ≥0∞) ≤ 0 := calc
    (1 : ℝ≥0∞) = TauCeti.variationMeasure volume unitSquareOpen stepJumpFun Set.univ := htv_eq.symm
    _ ≤ TauCeti.variationMeasure volume unitSquareOpen stepJumpFun stepJumpSet +
        TauCeti.variationMeasure volume unitSquareOpen stepJumpFun stepJumpSetᶜ := by
        rw [← Set.union_compl_self stepJumpSet]; exact measure_union_le _ _
    _ = 0 := by rw [hmeas_J, variationMeasure_stepJumpFun_compl_eq_zero, add_zero]
  exact one_ne_zero (le_antisymm h1le0 zero_le)

end PlanarDomains

/-! ### Section 2: Frobenius Pairing, Symmetric Gradient, and Implicit Constitutive Laws -/

section TensorsAndConstitutiveLaws

/-- Frobenius inner product `tr(Aᵀ B)` on real `d × d` matrices. -/
def frobInner {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ := Matrix.trace (Aᵀ * B)

/-- Defining formula for `frobInner`. -/
theorem frobInner_def {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A B = Matrix.trace (Aᵀ * B) := rfl

/-- Identification of `frobInner` with the Frobenius inner product of `Matrix.Norms.Frobenius`. -/
theorem frobInner_eq_frobenius_inner {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A B = ⟪A, B⟫_ℝ := by
  rw [frobInner_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Entrywise expansion of the Frobenius inner product. -/
theorem frobInner_eq_sum_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A B = ∑ i : Fin d, ∑ j : Fin d, A i j * B i j := by
  rw [frobInner_eq_frobenius_inner, Matrix.frobenius_real_inner_eq_sum_mul]

/-- Symmetry of the Frobenius inner product. -/
theorem frobInner_comm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A B = frobInner B A := by simp only [frobInner_eq_frobenius_inner, real_inner_comm]

/-- Left additivity of the Frobenius inner product. -/
theorem frobInner_add_left {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp only [frobInner_eq_frobenius_inner, inner_add_left]

/-- Left scalar linearity of the Frobenius inner product. -/
theorem frobInner_smul_left {d : ℕ} (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp [frobInner_eq_sum_mul, Finset.mul_sum, mul_assoc]

/-- Right scalar linearity of the Frobenius inner product. -/
theorem frobInner_smul_right {d : ℕ} (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

/-- Nonnegativity of `frobInner A A`. -/
theorem frobInner_self_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobInner A A := by
  rw [frobInner_eq_frobenius_inner]; exact real_inner_self_nonneg

/-- Frobenius norm `√(frobInner A A)` on real `d × d` matrices. -/
noncomputable def frobNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ := Real.sqrt (frobInner A A)

/-- Defining formula for `frobNorm`. -/
theorem frobNorm_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm A = Real.sqrt (frobInner A A) := rfl

/-- Identification of `frobNorm` with the norm of `Matrix.Norms.Frobenius`. -/
theorem frobNorm_eq_frobenius_norm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : frobNorm A = ‖A‖ := by
  rw [frobNorm_def, frobInner_eq_frobenius_inner, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg A)]

/-- Nonnegativity of the Frobenius norm. -/
theorem frobNorm_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frobNorm A := Real.sqrt_nonneg _

/-- Identity `frobInner A A = frobNorm A ^ 2`. -/
theorem frobInner_self_eq_frobNorm_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A A = frobNorm A ^ 2 := by
  rw [frobInner_eq_frobenius_inner, frobNorm_eq_frobenius_norm, real_inner_self_eq_norm_sq]

@[simp, grind =]
theorem frobNorm_eq_zero_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} : frobNorm A = 0 ↔ A = 0 := by
  rw [frobNorm_eq_frobenius_norm, norm_eq_zero]

@[simp, grind =]
theorem frobNorm_zero {d : ℕ} : frobNorm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [frobNorm_eq_zero_iff]

/-- Homogeneity of the Frobenius norm under scalar multiplication. -/
theorem frobNorm_smul {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  rw [frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm, norm_smul, Real.norm_eq_abs]

@[simp, grind =]
theorem frobNorm_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : frobNorm Aᵀ = frobNorm A := by
  rw [frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm, Matrix.frobenius_norm_transpose]

/-- Cauchy–Schwarz inequality for the Frobenius inner product. -/
theorem abs_frobInner_le_mul_frobNorm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  rw [frobInner_eq_frobenius_inner, frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm]
  exact abs_real_inner_le_norm A B

/-- Triangle inequality for the Frobenius norm. -/
theorem frobNorm_add_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  rw [frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm]
  exact norm_add_le A B

/-- Symmetric part `(1 / 2) • (Du + Duᵀ)` of a matrix `Du`, representing the linearized
infinitesimal strain tensor `ε = (1/2) (∇u + (∇u)ᵀ)`. -/
noncomputable def symGrad {d : ℕ} (Du : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (Du + Duᵀ)

/-- Defining formula for `symGrad`. -/
theorem symGrad_def {d : ℕ} (Du : Matrix (Fin d) (Fin d) ℝ) :
    symGrad Du = (1 / 2 : ℝ) • (Du + Duᵀ) := rfl

@[simp, grind =]
theorem symGrad_apply {d : ℕ} (Du : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    symGrad Du i j = (1 / 2 : ℝ) * (Du i j + Du j i) := by simp [symGrad_def]

/-- The symmetric gradient is always symmetric. -/
theorem isSymm_symGrad {d : ℕ} (Du : Matrix (Fin d) (Fin d) ℝ) : (symGrad Du).IsSymm := by
  ext i j; simp [symGrad_apply]; ring

/-- A constitutive map `F` on `d × d` real matrices is **strain-limiting** with bound `M` if
`frobNorm (F T) ≤ M` for every symmetric Cauchy stress `T`. -/
def IsStrainLimiting {d : ℕ}
    (F : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) (M : ℝ) : Prop :=
  ∀ T : Matrix (Fin d) (Fin d) ℝ, T.IsSymm → frobNorm (F T) ≤ M

/-- Defining formula for `IsStrainLimiting`. -/
theorem isStrainLimiting_def {d : ℕ}
    (F : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) (M : ℝ) :
    IsStrainLimiting F M = ∀ T : Matrix (Fin d) (Fin d) ℝ, T.IsSymm → frobNorm (F T) ≤ M := rfl

@[simp, grind =]
theorem isStrainLimiting_iff {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ} {M : ℝ} :
    IsStrainLimiting F M ↔ ∀ T : Matrix (Fin d) (Fin d) ℝ, T.IsSymm → frobNorm (F T) ≤ M := Iff.rfl

/-- Any strain-limiting bound `M` is nonnegative (tested at `T = 0`). -/
theorem IsStrainLimiting.nonneg {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ} {M : ℝ}
    (hF : IsStrainLimiting F M) : 0 ≤ M := (frobNorm_nonneg (F 0)).trans (hF 0 Matrix.isSymm_zero)

/-- Monotonicity of `IsStrainLimiting` in the bound `M`. -/
theorem IsStrainLimiting.mono {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ} {M₁ M₂ : ℝ}
    (hF : IsStrainLimiting F M₁) (hM : M₁ ≤ M₂) : IsStrainLimiting F M₂ :=
  fun T hT ↦ (hF T hT).trans hM

/-- Quadratic implicit strain response `β₁ I + β₂ T + β₃ T²` of Rajagopal's implicit
elasticity model. -/
def quadImplicitStrain {d : ℕ} (β₁ β₂ β₃ : ℝ) (T : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  β₁ • (1 : Matrix (Fin d) (Fin d) ℝ) + β₂ • T + β₃ • (T * T)

/-- Defining formula for `quadImplicitStrain`. -/
theorem quadImplicitStrain_def {d : ℕ} (β₁ β₂ β₃ : ℝ) (T : Matrix (Fin d) (Fin d) ℝ) :
    quadImplicitStrain β₁ β₂ β₃ T =
      β₁ • (1 : Matrix (Fin d) (Fin d) ℝ) + β₂ • T + β₃ • (T * T) := rfl

@[simp, grind =]
theorem quadImplicitStrain_apply {d : ℕ} (β₁ β₂ β₃ : ℝ) (T : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) : quadImplicitStrain β₁ β₂ β₃ T i j =
      β₁ * (1 : Matrix (Fin d) (Fin d) ℝ) i j + β₂ * T i j + β₃ * (T * T) i j := by
  simp [quadImplicitStrain_def]

/-- `quadImplicitStrain` maps symmetric stresses to symmetric strains. -/
theorem isSymm_quadImplicitStrain {d : ℕ} (β₁ β₂ β₃ : ℝ) {T : Matrix (Fin d) (Fin d) ℝ}
    (hT : T.IsSymm) : (quadImplicitStrain β₁ β₂ β₃ T).IsSymm := by
  rw [Matrix.IsSymm, quadImplicitStrain_def, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.transpose_mul, hT.eq]

/-- Specialized constitutive strain law `Ψ₀(tr T, ‖T‖) I + Ψ₁(‖T‖) T`. -/
noncomputable def specializedStrain {d : ℕ} (Ψ₀ : ℝ → ℝ → ℝ) (Ψ₁ : ℝ → ℝ)
    (T : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Ψ₀ T.trace (frobNorm T) • (1 : Matrix (Fin d) (Fin d) ℝ) + Ψ₁ (frobNorm T) • T

/-- Defining formula for `specializedStrain`. -/
theorem specializedStrain_def {d : ℕ} (Ψ₀ : ℝ → ℝ → ℝ) (Ψ₁ : ℝ → ℝ)
    (T : Matrix (Fin d) (Fin d) ℝ) : specializedStrain Ψ₀ Ψ₁ T =
      Ψ₀ T.trace (frobNorm T) • (1 : Matrix (Fin d) (Fin d) ℝ) + Ψ₁ (frobNorm T) • T := rfl

@[simp, grind =]
theorem specializedStrain_apply {d : ℕ} (Ψ₀ : ℝ → ℝ → ℝ) (Ψ₁ : ℝ → ℝ)
    (T : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) : specializedStrain Ψ₀ Ψ₁ T i j =
      Ψ₀ T.trace (frobNorm T) * (1 : Matrix (Fin d) (Fin d) ℝ) i j +
        Ψ₁ (frobNorm T) * T i j := by simp [specializedStrain_def]

/-- `specializedStrain` preserves symmetry of the stress tensor. -/
theorem isSymm_specializedStrain {d : ℕ} (Ψ₀ : ℝ → ℝ → ℝ) (Ψ₁ : ℝ → ℝ)
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : T.IsSymm) : (specializedStrain Ψ₀ Ψ₁ T).IsSymm := by
  rw [Matrix.IsSymm, specializedStrain_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_one, hT.eq]

/-- When `Ψ₀(0, r) = 0` and `T` is traceless, `specializedStrain` simplifies to `Ψ₁(‖T‖) • T`. -/
theorem specializedStrain_eq_smul_of_trace_zero {d : ℕ} {Ψ₀ : ℝ → ℝ → ℝ} (Ψ₁ : ℝ → ℝ)
    (hΨ₀ : ∀ r, Ψ₀ 0 r = 0) {T : Matrix (Fin d) (Fin d) ℝ} (hT : T.trace = 0) :
    specializedStrain Ψ₀ Ψ₁ T = Ψ₁ (frobNorm T) • T := by
  rw [specializedStrain_def, hT, hΨ₀, zero_smul, zero_add]

/-- Constant-coefficient `specializedStrain` is the linear case `β₃ = 0` of `quadImplicitStrain`. -/
theorem specializedStrain_const_eq_quadImplicitStrain {d : ℕ} (β₁ β₂ : ℝ)
    (T : Matrix (Fin d) (Fin d) ℝ) :
    specializedStrain (fun _ _ ↦ β₁) (fun _ ↦ β₂) T = quadImplicitStrain β₁ β₂ 0 T := by
  simp [specializedStrain_def, quadImplicitStrain_def]

/-- Weak equilibrium condition `-∇ · T = 0` on an open set `Ω ⊆ ℝ^d`: for every smooth
compactly supported vector field `ψ ∈ 𝓓(Ω, ℝ^d)`, `frobInner (T x) (Dψ x)` is integrable on `Ω`
and has integral `0`. -/
def IsEquilibriumStress {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ ψ : 𝓓(Ω, EuclideanSpace ℝ (Fin d)),
    IntegrableOn (fun x ↦ frobInner (T x)
      ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (fderiv ℝ ψ x)))
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), frobInner (T x)
      ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (fderiv ℝ ψ x)) = 0

/-- Defining formula for `IsEquilibriumStress`. -/
theorem isEquilibriumStress_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    IsEquilibriumStress Ω T = ∀ ψ : 𝓓(Ω, EuclideanSpace ℝ (Fin d)),
      IntegrableOn (fun x ↦ frobInner (T x)
        ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (fderiv ℝ ψ x)))
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), frobInner (T x)
        ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (fderiv ℝ ψ x)) = 0 := rfl

@[simp, grind =]
theorem isEquilibriumStress_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} :
    IsEquilibriumStress Ω T ↔ ∀ ψ : 𝓓(Ω, EuclideanSpace ℝ (Fin d)),
      IntegrableOn (fun x ↦ frobInner (T x)
        ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (fderiv ℝ ψ x)))
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), frobInner (T x)
        ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (fderiv ℝ ψ x)) = 0 := Iff.rfl

private lemma toEuclideanCLM_symm_apply {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm L i j =
      (L (PiLp.single 2 j (1 : ℝ))).ofLp i := by
  have hL := congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
    (f (PiLp.single 2 j (1 : ℝ))).ofLp i)
    ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).apply_symm_apply L)
  rw [Matrix.ofLp_toEuclideanCLM] at hL
  simpa [Matrix.mulVec, dotProduct, PiLp.ofLp_single] using hL

/-- Any spatially constant stress matrix satisfies the weak equilibrium condition. -/
theorem isEquilibriumStress_const {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (T₀ : Matrix (Fin d) (Fin d) ℝ) : IsEquilibriumStress Ω (fun _ ↦ T₀) := by
  intro ψ
  have hentry (i j : Fin d) : Integrable (fun x ↦ (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) x (PiLp.single 2 j (1 : ℝ))).ofLp i) volume :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp ((ψ.contDiff.continuous_fderiv
      (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((ψ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (PiLp.single 2 j (1 : ℝ))).comp_left
        (g := fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) rfl)
  have heq (x : EuclideanSpace ℝ (Fin d)) :
      frobInner T₀ ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm
        (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)) =
        ∑ i : Fin d, ∑ j : Fin d, T₀ i j * (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)) x (PiLp.single 2 j (1 : ℝ))).ofLp i := by
    rw [frobInner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      by rw [toEuclideanCLM_symm_apply]
  have hint : Integrable (fun x ↦ frobInner T₀ ((Matrix.toEuclideanCLM (n := Fin d)
      (𝕜 := ℝ)).symm (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)))
      volume := by
    simp_rw [heq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hentry i j).const_mul (T₀ i j)
  refine ⟨hint.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    simp [fderiv_of_notMem_tsupport ℝ fun hm ↦ hx (ψ.tsupport_subset hm), frobInner_def]]
  simp_rw [heq]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (hentry i j).const_mul (T₀ i j)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hentry i j).const_mul (T₀ i j)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul]
  have hcomp (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun y ↦ (ψ y).ofLp i) x (PiLp.single 2 j (1 : ℝ)) = (fderiv ℝ (ψ :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x (PiLp.single 2 j (1 : ℝ))).ofLp i :=
    congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (PiLp.single 2 j (1 : ℝ)))
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        (ψ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
  have hc0 : ∫ x, fderiv ℝ (fun y ↦ (ψ y).ofLp i) x (PiLp.single 2 j (1 : ℝ)) = 0 :=
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport ((EuclideanSpace.proj (𝕜 := ℝ)
      i).contDiff.comp (ψ.contDiff.of_le (by simp))) (ψ.hasCompactSupport.comp_left rfl) _
  simp_rw [← hcomp, hc0, mul_zero]

/-- Linear isotropic Hooke's law `T = (2 * μ) • ε` for pure shear stress with shear modulus `μ`. -/
def hookeStress {d : ℕ} (μ : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (2 * μ) • ε

/-- Defining formula for `hookeStress`. -/
theorem hookeStress_def {d : ℕ} (μ : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) :
    hookeStress μ ε = (2 * μ) • ε := rfl

@[simp, grind =]
theorem hookeStress_apply {d : ℕ} (μ : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    hookeStress μ ε i j = 2 * μ * ε i j := by simp [hookeStress_def, mul_assoc]

/-- `hookeStress` preserves symmetry of the strain tensor. -/
theorem isSymm_hookeStress {d : ℕ} (μ : ℝ) {ε : Matrix (Fin d) (Fin d) ℝ} (hε : ε.IsSymm) :
    (hookeStress μ ε).IsSymm := by
  rw [Matrix.IsSymm, hookeStress_def, Matrix.transpose_smul, hε.eq]

/-- Frobenius norm of `hookeStress μ ε` equals `|2 * μ| * frobNorm ε`. -/
theorem frobNorm_hookeStress {d : ℕ} (μ : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (hookeStress μ ε) = |2 * μ| * frobNorm ε := frobNorm_smul (2 * μ) ε

/-- Weak planar linearized strain tensor `(1/2) (∇u + (∇u)ᵀ)` of a displacement pair
`(u₀, u₁) ∈ H¹(Ω) × H¹(Ω)`. -/
noncomputable def planarWeakSymGrad {Ω : Opens PlanarE2} (u₀ u₁ : H1Space Ω) (x : PlanarE2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  symGrad (Matrix.of fun i j ↦
    if i = 0 then TauCeti.W1p.gradient u₀ x j else TauCeti.W1p.gradient u₁ x j)

/-- Defining formula for `planarWeakSymGrad`. -/
theorem planarWeakSymGrad_def {Ω : Opens PlanarE2} (u₀ u₁ : H1Space Ω) (x : PlanarE2) :
    planarWeakSymGrad u₀ u₁ x = symGrad (Matrix.of fun i j ↦
      if i = 0 then TauCeti.W1p.gradient u₀ x j else TauCeti.W1p.gradient u₁ x j) := rfl

/-- `planarWeakSymGrad u₀ u₁ x` is symmetric at every point `x`. -/
theorem isSymm_planarWeakSymGrad {Ω : Opens PlanarE2} (u₀ u₁ : H1Space Ω) (x : PlanarE2) :
    (planarWeakSymGrad u₀ u₁ x).IsSymm := isSymm_symGrad _

/-- Weak two-dimensional Saint-Venant strain compatibility `curl curl ε = 0` on `Ω`: for every
scalar test function `φ ∈ 𝓓(Ω, ℝ)`, the distributional pairing
`ε₁₁ ∂₀²φ + ε₀₀ ∂₁²φ - (ε₀₁ + ε₁₀) ∂₀∂₁φ` is integrable on `Ω` and integrates to `0`. -/
def IsSaintVenantCompatible2D (Ω : Opens PlanarE2)
    (ε : PlanarE2 → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ φ : 𝓓(Ω, ℝ),
    let e₀ : PlanarE2 := PiLp.single 2 0 (1 : ℝ)
    let e₁ : PlanarE2 := PiLp.single 2 1 (1 : ℝ)
    let d₀₀ : 𝓓(Ω, ℝ) :=
      TestFunction.lineDerivCLM ℝ e₀ (TestFunction.lineDerivCLM ℝ e₀ φ : 𝓓(Ω, ℝ))
    let d₁₁ : 𝓓(Ω, ℝ) :=
      TestFunction.lineDerivCLM ℝ e₁ (TestFunction.lineDerivCLM ℝ e₁ φ : 𝓓(Ω, ℝ))
    let d₀₁ : 𝓓(Ω, ℝ) :=
      TestFunction.lineDerivCLM ℝ e₀ (TestFunction.lineDerivCLM ℝ e₁ φ : 𝓓(Ω, ℝ))
    IntegrableOn (fun x ↦ ε x 1 1 * d₀₀ x + ε x 0 0 * d₁₁ x - (ε x 0 1 + ε x 1 0) * d₀₁ x)
      (Ω : Set PlanarE2) volume ∧
    ∫ x in (Ω : Set PlanarE2),
      (ε x 1 1 * d₀₀ x + ε x 0 0 * d₁₁ x - (ε x 0 1 + ε x 1 0) * d₀₁ x) = 0

/-- Defining formula for `IsSaintVenantCompatible2D`. -/
theorem isSaintVenantCompatible2D_def (Ω : Opens PlanarE2)
    (ε : PlanarE2 → Matrix (Fin 2) (Fin 2) ℝ) :
    IsSaintVenantCompatible2D Ω ε = ∀ φ : 𝓓(Ω, ℝ),
      let e₀ : PlanarE2 := PiLp.single 2 0 (1 : ℝ)
      let e₁ : PlanarE2 := PiLp.single 2 1 (1 : ℝ)
      let d₀₀ : 𝓓(Ω, ℝ) :=
        TestFunction.lineDerivCLM ℝ e₀ (TestFunction.lineDerivCLM ℝ e₀ φ : 𝓓(Ω, ℝ))
      let d₁₁ : 𝓓(Ω, ℝ) :=
        TestFunction.lineDerivCLM ℝ e₁ (TestFunction.lineDerivCLM ℝ e₁ φ : 𝓓(Ω, ℝ))
      let d₀₁ : 𝓓(Ω, ℝ) :=
        TestFunction.lineDerivCLM ℝ e₀ (TestFunction.lineDerivCLM ℝ e₁ φ : 𝓓(Ω, ℝ))
      IntegrableOn (fun x ↦ ε x 1 1 * d₀₀ x + ε x 0 0 * d₁₁ x - (ε x 0 1 + ε x 1 0) * d₀₁ x)
        (Ω : Set PlanarE2) volume ∧
      ∫ x in (Ω : Set PlanarE2),
        (ε x 1 1 * d₀₀ x + ε x 0 0 * d₁₁ x - (ε x 0 1 + ε x 1 0) * d₀₁ x) = 0 := rfl

private lemma integrable_gradCoord_mul_test {Ω : Opens PlanarE2} (u : H1Space Ω) (j : Fin 2)
    (ψ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ TauCeti.W1p.gradient u x j * (ψ : PlanarE2 → ℝ) x)
      (volume.restrict (Ω : Set PlanarE2)) := by
  have hj : MemLp (fun x ↦ TauCeti.W1p.gradient u x j) 2 (volume.restrict (Ω : Set PlanarE2)) := by
    have heq : (fun x ↦ TauCeti.W1p.gradient u x j) =
        fun x ↦ ⟪PiLp.single 2 j (1 : ℝ), TauCeti.W1p.gradient u x⟫_ℝ := by
      ext x; rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases j <;> simp
    rw [heq]; exact (Lp.memLp _).const_inner _
  exact hj.integrable_mul (TauCeti.memLp_testFunction (mu := volume) (2 : ENNReal) ψ)

private lemma integral_grad_curl_test_eq_zero {Ω : Opens PlanarE2} (u : H1Space Ω)
    (ψ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set PlanarE2),
      (TauCeti.W1p.gradient u x 1 *
          ((TestFunction.lineDerivCLM ℝ (PiLp.single 2 0 (1 : ℝ)) ψ : 𝓓(Ω, ℝ)) : PlanarE2 → ℝ) x -
        TauCeti.W1p.gradient u x 0 *
          ((TestFunction.lineDerivCLM ℝ (PiLp.single 2 1 (1 : ℝ)) ψ : 𝓓(Ω, ℝ)) :
            PlanarE2 → ℝ) x) = 0 := by
  let e₀ : PlanarE2 := PiLp.single 2 0 (1 : ℝ)
  let e₁ : PlanarE2 := PiLp.single 2 1 (1 : ℝ)
  have hw := (TauCeti.mem_w1pSubmodule_iff (u : TauCeti.Sobolev1JetLp volume Ω 2)).1 u.2
  have h1 := hw (TestFunction.lineDerivCLM ℝ e₀ ψ : 𝓓(Ω, ℝ)) e₁
  have h2 := hw (TestFunction.lineDerivCLM ℝ e₁ ψ : 𝓓(Ω, ℝ)) e₀
  have hcand (x v : PlanarE2) :
      TauCeti.Sobolev1JetLp.candidateWeakFDeriv (u : TauCeti.Sobolev1JetLp volume Ω 2) x v =
        ⟪v, TauCeti.W1p.gradient u x⟫_ℝ := by
    rw [TauCeti.Sobolev1JetLp.candidateWeakFDeriv_apply, TauCeti.W1p.gradient_coe]
  have hge0 (x : PlanarE2) : ⟪e₀, TauCeti.W1p.gradient u x⟫_ℝ = TauCeti.W1p.gradient u x 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀]
  have hge1 (x : PlanarE2) : ⟪e₁, TauCeti.W1p.gradient u x⟫_ℝ = TauCeti.W1p.gradient u x 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₁]
  have hcomm (x : PlanarE2) :
      lineDeriv ℝ ((TestFunction.lineDerivCLM ℝ e₀ ψ : 𝓓(Ω, ℝ)) : PlanarE2 → ℝ) x e₁ =
        lineDeriv ℝ ((TestFunction.lineDerivCLM ℝ e₁ ψ : 𝓓(Ω, ℝ)) : PlanarE2 → ℝ) x e₀ := by
    have hraw := TestFunction.lineDeriv_lineDerivOp_comm ψ e₀ e₁ x
    rwa [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
      TestFunction.lineDerivOp_eq_lineDerivCLM ℝ] at hraw
  have ha (η : 𝓓(Ω, ℝ)) (v : PlanarE2) :
      Integrable (fun x ↦ lineDeriv ℝ (η : PlanarE2 → ℝ) x v *
        TauCeti.Sobolev1JetLp.value (u : TauCeti.Sobolev1JetLp volume Ω 2) x +
        (η : PlanarE2 → ℝ) x *
          TauCeti.Sobolev1JetLp.candidateWeakFDeriv (u : TauCeti.Sobolev1JetLp volume Ω 2) x v)
        (volume.restrict (Ω : Set PlanarE2)) := by
    have hd : MemLp (fun x ↦ lineDeriv ℝ (η : PlanarE2 → ℝ) x v) 2
        (volume.restrict (Ω : Set PlanarE2)) := by
      have hm := TauCeti.memLp_testFunction (mu := volume) (2 : ENNReal)
        (TestFunction.lineDerivCLM ℝ v η : 𝓓(Ω, ℝ))
      rwa [show ((TestFunction.lineDerivCLM ℝ v η : 𝓓(Ω, ℝ)) : PlanarE2 → ℝ) =
        fun x ↦ lineDeriv ℝ (η : PlanarE2 → ℝ) x v from
        funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top] at hm
    have hcd : MemLp (fun x ↦ TauCeti.Sobolev1JetLp.candidateWeakFDeriv
        (u : TauCeti.Sobolev1JetLp volume Ω 2) x v) 2
        (volume.restrict (Ω : Set PlanarE2)) := by
      simp_rw [TauCeti.Sobolev1JetLp.candidateWeakFDeriv_apply]; exact (Lp.memLp _).const_inner v
    exact (hd.integrable_mul (Lp.memLp _)).add
      ((TauCeti.memLp_testFunction (mu := volume) (2 : ENNReal) η).integrable_mul hcd)
  have hzero : ∫ x in (Ω : Set PlanarE2),
      ((lineDeriv ℝ ((TestFunction.lineDerivCLM ℝ e₀ ψ : 𝓓(Ω, ℝ)) : PlanarE2 → ℝ) x e₁ *
          TauCeti.Sobolev1JetLp.value (u : TauCeti.Sobolev1JetLp volume Ω 2) x +
        ((TestFunction.lineDerivCLM ℝ e₀ ψ : 𝓓(Ω, ℝ)) : PlanarE2 → ℝ) x *
          TauCeti.Sobolev1JetLp.candidateWeakFDeriv (u : TauCeti.Sobolev1JetLp volume Ω 2) x e₁) -
      (lineDeriv ℝ ((TestFunction.lineDerivCLM ℝ e₁ ψ : 𝓓(Ω, ℝ)) : PlanarE2 → ℝ) x e₀ *
          TauCeti.Sobolev1JetLp.value (u : TauCeti.Sobolev1JetLp volume Ω 2) x +
        ((TestFunction.lineDerivCLM ℝ e₁ ψ : 𝓓(Ω, ℝ)) : PlanarE2 → ℝ) x *
          TauCeti.Sobolev1JetLp.candidateWeakFDeriv
            (u : TauCeti.Sobolev1JetLp volume Ω 2) x e₀)) = 0 := by
    rw [integral_sub (ha _ _) (ha _ _), h1, h2, sub_zero]
  refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).symm.trans hzero
  rw [hcomm x, hcand x e₁, hcand x e₀, hge1 x, hge0 x]; ring

/-- Every planar displacement pair `(u₀, u₁) ∈ H¹(Ω) × H¹(Ω)` has a weakly Saint-Venant
compatible symmetric strain tensor `planarWeakSymGrad u₀ u₁`. -/
theorem isSaintVenantCompatible2D_planarWeakSymGrad {Ω : Opens PlanarE2} (u₀ u₁ : H1Space Ω) :
    IsSaintVenantCompatible2D Ω (planarWeakSymGrad u₀ u₁) := by
  rw [isSaintVenantCompatible2D_def]
  intro φ
  let e₀ : PlanarE2 := PiLp.single 2 0 (1 : ℝ)
  let e₁ : PlanarE2 := PiLp.single 2 1 (1 : ℝ)
  let d₀₀ : 𝓓(Ω, ℝ) :=
    TestFunction.lineDerivCLM ℝ e₀ (TestFunction.lineDerivCLM ℝ e₀ φ : 𝓓(Ω, ℝ))
  let d₁₁ : 𝓓(Ω, ℝ) :=
    TestFunction.lineDerivCLM ℝ e₁ (TestFunction.lineDerivCLM ℝ e₁ φ : 𝓓(Ω, ℝ))
  let d₀₁ : 𝓓(Ω, ℝ) :=
    TestFunction.lineDerivCLM ℝ e₀ (TestFunction.lineDerivCLM ℝ e₁ φ : 𝓓(Ω, ℝ))
  let d₁₀ : 𝓓(Ω, ℝ) :=
    TestFunction.lineDerivCLM ℝ e₁ (TestFunction.lineDerivCLM ℝ e₀ φ : 𝓓(Ω, ℝ))
  have hcomm_d (x : PlanarE2) : (d₁₀ : PlanarE2 → ℝ) x = (d₀₁ : PlanarE2 → ℝ) x := by
    dsimp only [d₁₀, d₀₁]
    rw [TestFunction.lineDerivCLM_apply_of_le le_top, TestFunction.lineDerivCLM_apply_of_le le_top]
    have hraw := TestFunction.lineDeriv_lineDerivOp_comm φ e₀ e₁ x
    rwa [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
      TestFunction.lineDerivOp_eq_lineDerivCLM ℝ] at hraw
  have hexp (x : PlanarE2) :
      planarWeakSymGrad u₀ u₁ x 1 1 * d₀₀ x + planarWeakSymGrad u₀ u₁ x 0 0 * d₁₁ x -
        (planarWeakSymGrad u₀ u₁ x 0 1 + planarWeakSymGrad u₀ u₁ x 1 0) * d₀₁ x =
      (TauCeti.W1p.gradient u₁ x 1 * d₀₀ x - TauCeti.W1p.gradient u₁ x 0 * d₁₀ x) -
        (TauCeti.W1p.gradient u₀ x 1 * d₀₁ x - TauCeti.W1p.gradient u₀ x 0 * d₁₁ x) := by
    simp only [planarWeakSymGrad_def, symGrad_apply, Matrix.of_apply, one_ne_zero, ↓reduceIte,
      hcomm_d x]
    ring
  have hi1 : Integrable (fun x ↦ TauCeti.W1p.gradient u₁ x 1 * d₀₀ x -
      TauCeti.W1p.gradient u₁ x 0 * d₁₀ x) (volume.restrict (Ω : Set PlanarE2)) :=
    (integrable_gradCoord_mul_test u₁ 1 d₀₀).sub (integrable_gradCoord_mul_test u₁ 0 d₁₀)
  have hi0 : Integrable (fun x ↦ TauCeti.W1p.gradient u₀ x 1 * d₀₁ x -
      TauCeti.W1p.gradient u₀ x 0 * d₁₁ x) (volume.restrict (Ω : Set PlanarE2)) :=
    (integrable_gradCoord_mul_test u₀ 1 d₀₁).sub (integrable_gradCoord_mul_test u₀ 0 d₁₁)
  refine ⟨(hi1.sub hi0).congr (ae_of_all _ fun x ↦ (hexp x).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ hexp), integral_sub hi1 hi0,
    integral_grad_curl_test_eq_zero u₁ (TestFunction.lineDerivCLM ℝ e₀ φ),
    integral_grad_curl_test_eq_zero u₀ (TestFunction.lineDerivCLM ℝ e₁ φ), sub_zero]

end TensorsAndConstitutiveLaws


end

end Papers.arxiv_2506_23249
