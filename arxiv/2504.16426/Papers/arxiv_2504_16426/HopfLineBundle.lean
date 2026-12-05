module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Hazazi Ahmad Sumadi, Nurisya Mohd
   Shah, Umair Abdul Halim, Hishamuddin Zainuddin, "Qubit Geometry through Holomorphic
   Quantization", arXiv:2504.16426 (v1), https://arxiv.org/abs/2504.16426v1, DOI:
   https://doi.org/10.2478/qic-2025-0022. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Sphere.ProjectiveLine
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2504_16426.RiemannSphere
public import Papers.arxiv_2504_16426.RiemannSphereSymmetry
public import TauCeti.Geometry.Manifold.Instances.OnePoint.LineBundle
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Basic

import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.InnerProductSpace.Sphere.Stereographic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization

/-!
# Hopf Fibration, Associated Line Bundle S³ ×_{U(1)} ℂ, and Equivariant Lift

This module formalizes the Hopf fibration from `S³ = S(ℂ²)` to `ℂP¹ ≃ S²`,
its associated complex line bundle `ℒ := S³ ×_{U(1)} ℂ`, the bundle
homeomorphism `ℒ ≃ₜ 𝒪(-1)`, the equivariant lift `ℓ_g^↑ : ℒ → ℒ` commuting
with `su2MobiusAction g`, and the linear-form pullback formula (`\label{GenF}` at `d = 1`) from
Section 3.1 of `arXiv:2504.16426v1`.
-/

public section

open Complex Matrix Metric Set Filter Function Bundle ComplexConjugate TauCeti
open scoped Manifold Topology ContDiff EuclideanSpace MatrixGroups Real TauCeti.ComplexManifold

noncomputable section

namespace Papers.arxiv_2504_16426

/-! ### 1. Hopf projection, coordinate swap, and S² comparison -/

private lemma norm_swap_c2 (v : EuclideanSpace ℂ (Fin 2)) :
    ‖(!₂[v 1, v 0] : EuclideanSpace ℂ (Fin 2))‖ = ‖v‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_comm]

/-- Coordinate swap `(w₀, w₁) ↦ (w₁, w₀)` on the unit sphere `S(ℂ²)`. -/
@[expose] def swapSphereC2 :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  have hmem : ∀ w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      (!₂[w.1 1, w.1 0] : EuclideanSpace ℂ (Fin 2)) ∈
        sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := fun w ↦ by
    rw [mem_sphere_zero_iff_norm]
    simpa only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_comm] using mem_sphere_zero_iff_norm.mp w.2
  have hcont : Continuous (fun w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
      (!₂[w.1 1, w.1 0] : EuclideanSpace ℂ (Fin 2))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 1).comp continuous_subtype_val
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 0).comp continuous_subtype_val)
  { toFun := fun w ↦ ⟨!₂[w.1 1, w.1 0], hmem w⟩
    invFun := fun w ↦ ⟨!₂[w.1 1, w.1 0], hmem w⟩
    left_inv := fun w ↦ Subtype.ext (by ext i; fin_cases i <;> rfl)
    right_inv := fun w ↦ Subtype.ext (by ext i; fin_cases i <;> rfl)
    continuous_toFun := hcont.subtype_mk hmem
    continuous_invFun := hcont.subtype_mk hmem }

/-- Definitional formula for `swapSphereC2`. -/
theorem swapSphereC2_def (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (swapSphereC2 w : EuclideanSpace ℂ (Fin 2)) = !₂[w.1 1, w.1 0] :=
  rfl

@[simp] theorem coe_swapSphereC2_apply (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (swapSphereC2 w : EuclideanSpace ℂ (Fin 2)) = !₂[w.1 1, w.1 0] :=
  rfl

@[simp] theorem swapSphereC2_smul (c : sphere (0 : ℂ) 1)
    (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    swapSphereC2 (c • w) = c • swapSphereC2 w := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [Sphere.coe_sphere_smul]

/-- Hopf projection `S(ℂ²) → OnePoint ℂ` sending `(w₀, w₁)` to `w₀ / w₁` (`∞` if `w₁ = 0`),
defined via `TauCeti.ComplexProjectiveSpace.homeomorphOnePoint ∘ mk 1 ∘ swapSphereC2`. -/
@[expose] def hopfToOnePoint (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : OnePoint ℂ :=
  TauCeti.ComplexProjectiveSpace.homeomorphOnePoint
    (TauCeti.ComplexProjectiveSpace.mk 1 (swapSphereC2 w))

/-- Definitional formula for `hopfToOnePoint`. -/
theorem hopfToOnePoint_def (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    hopfToOnePoint w = TauCeti.ComplexProjectiveSpace.homeomorphOnePoint
      (TauCeti.ComplexProjectiveSpace.mk 1 (swapSphereC2 w)) :=
  rfl

@[simp] theorem hopfToOnePoint_of_ne_zero {w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hw : w.1 1 ≠ 0) : hopfToOnePoint w = ((w.1 0 / w.1 1 : ℂ) : OnePoint ℂ) := by
  rw [hopfToOnePoint_def, TauCeti.ComplexProjectiveSpace.homeomorphOnePoint_mk_of_ne_zero
    (by simpa using hw)]
  simp

@[simp] theorem hopfToOnePoint_of_eq_zero {w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hw : w.1 1 = 0) : hopfToOnePoint w = OnePoint.infty := by
  rw [hopfToOnePoint_def, TauCeti.ComplexProjectiveSpace.homeomorphOnePoint_mk_of_eq_zero
    (by simpa using hw)]

@[simp] theorem hopfToOnePoint_smul (c : sphere (0 : ℂ) 1)
    (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    hopfToOnePoint (c • w) = hopfToOnePoint w := by
  rw [hopfToOnePoint_def, swapSphereC2_smul, TauCeti.ComplexProjectiveSpace.mk_smul,
    ← hopfToOnePoint_def]

/-- `hopfToOnePoint` is continuous on `S(ℂ²)`. -/
theorem continuous_hopfToOnePoint : Continuous hopfToOnePoint :=
  TauCeti.ComplexProjectiveSpace.homeomorphOnePoint.continuous.comp
    ((TauCeti.ComplexProjectiveSpace.continuous_mk (n := 1)).comp swapSphereC2.continuous)

/-- Two points of `S(ℂ²)` have the same `hopfToOnePoint` image iff they lie in the same
`U(1)`-orbit. -/
theorem hopfToOnePoint_eq_iff (w₁ w₂ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    hopfToOnePoint w₁ = hopfToOnePoint w₂ ↔ ∃ c : sphere (0 : ℂ) 1, c • w₂ = w₁ := by
  rw [hopfToOnePoint_def, hopfToOnePoint_def,
    TauCeti.ComplexProjectiveSpace.homeomorphOnePoint.injective.eq_iff,
    TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · apply swapSphereC2.injective; rwa [swapSphereC2_smul]
  · rw [← swapSphereC2_smul, hc]

/-- Compatibility between `stereoDiffeomorph ∘ hopfToOnePoint` and `TauCeti.classicalHopfMap`:
exact stereographic formula and axis permutation. -/
theorem stereoDiffeomorph_hopfToOnePoint (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (stereoDiffeomorph (hopfToOnePoint w) : EuclideanSpace ℝ (Fin 3)) =
      !₂[2 * (conj (w.1 1) * w.1 0).re, 2 * (conj (w.1 1) * w.1 0).im,
         ‖w.1 0‖ ^ 2 - ‖w.1 1‖ ^ 2] := by
  have hnorm : ‖w.1 0‖ ^ 2 + ‖w.1 1‖ ^ 2 = 1 := by
    have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℂ) w.1).symm
    rwa [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp w.2, one_pow] at h
  by_cases hw1 : w.1 1 = 0
  · have hw0 : ‖w.1 0‖ = 1 := by
      have h0 : ‖w.1 0‖ ^ 2 = 1 := by
        rw [hw1, norm_zero, zero_pow two_ne_zero, add_zero] at hnorm
        exact hnorm
      nlinarith [norm_nonneg (w.1 0)]
    rw [hopfToOnePoint_of_eq_zero hw1, stereoDiffeomorph_infty, northPoleS2_coe, hw1, hw0]
    ext i; fin_cases i <;> simp
  · rw [hopfToOnePoint_of_ne_zero hw1, coe_stereoDiffeomorph_coe]
    have hn1 : ‖w.1 1‖ ≠ 0 := norm_ne_zero_iff.mpr hw1
    have hnsq : (w.1 0 / w.1 1).re ^ 2 + (w.1 0 / w.1 1).im ^ 2 = ‖w.1 0‖ ^ 2 / ‖w.1 1‖ ^ 2 := by
      have h := Complex.normSq_apply (w.1 0 / w.1 1)
      rw [Complex.normSq_eq_norm_sq, norm_div, div_pow, ← pow_two, ← pow_two] at h; exact h.symm
    have hden : 1 + (w.1 0 / w.1 1).re ^ 2 + (w.1 0 / w.1 1).im ^ 2 = (‖w.1 1‖ ^ 2)⁻¹ := by
      rw [add_assoc, hnsq]; field_simp; rw [add_comm]; exact hnorm
    have hz_eq : w.1 0 / w.1 1 = (((‖w.1 1‖ ^ 2)⁻¹ : ℝ) : ℂ) * (conj (w.1 1) * w.1 0) := by
      have hm : w.1 1 * conj (w.1 1) = ((‖w.1 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [div_eq_iff hw1]
      have hunit : (((‖w.1 1‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((‖w.1 1‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero 2 hn1), Complex.ofReal_one]
      have hcalc : (((‖w.1 1‖ ^ 2)⁻¹ : ℝ) : ℂ) * (conj (w.1 1) * w.1 0) * w.1 1 = w.1 0 := by
        calc (((‖w.1 1‖ ^ 2)⁻¹ : ℝ) : ℂ) * (conj (w.1 1) * w.1 0) * w.1 1
            = (((‖w.1 1‖ ^ 2)⁻¹ : ℝ) : ℂ) * (w.1 1 * conj (w.1 1)) * w.1 0 := by ring
          _ = (((‖w.1 1‖ ^ 2)⁻¹ : ℝ) : ℂ) * ((‖w.1 1‖ ^ 2 : ℝ) : ℂ) * w.1 0 := by rw [hm]
          _ = w.1 0 := by rw [hunit, one_mul]
      exact hcalc.symm
    have hre : (w.1 0 / w.1 1).re = (‖w.1 1‖ ^ 2)⁻¹ * (conj (w.1 1) * w.1 0).re := by
      rw [hz_eq, Complex.re_ofReal_mul]
    have him : (w.1 0 / w.1 1).im = (‖w.1 1‖ ^ 2)⁻¹ * (conj (w.1 1) * w.1 0).im := by
      rw [hz_eq, Complex.im_ofReal_mul]
    rw [show 1 + (w.1 0 / w.1 1).re ^ 2 + (w.1 0 / w.1 1).im ^ 2 = (‖w.1 1‖ ^ 2)⁻¹ from hden,
      show (w.1 0 / w.1 1).re ^ 2 + (w.1 0 / w.1 1).im ^ 2 - 1 =
        ‖w.1 0‖ ^ 2 / ‖w.1 1‖ ^ 2 - 1 by rw [hnsq], hre, him]
    ext i; fin_cases i <;> simp <;> field_simp

/-- Compatibility between `stereoDiffeomorph ∘ hopfToOnePoint` and `TauCeti.classicalHopfMap`. -/
theorem classicalHopfMap_swapSphereC2 (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (TauCeti.classicalHopfMap (swapSphereC2 w) : EuclideanSpace ℝ (Fin 3)) =
      !₂[-(stereoDiffeomorph (hopfToOnePoint w) : EuclideanSpace ℝ (Fin 3)) 2,
         (stereoDiffeomorph (hopfToOnePoint w) : EuclideanSpace ℝ (Fin 3)) 0,
         (stereoDiffeomorph (hopfToOnePoint w) : EuclideanSpace ℝ (Fin 3)) 1] := by
  rw [TauCeti.classicalHopfMap_def, stereoDiffeomorph_hopfToOnePoint]
  ext i; fin_cases i <;> simp

/-- Comparison between `TauCeti.ComplexProjectiveSpace.hopfHomeomorphSphere2` and
`stereoDiffeomorph` via `ComplexProjectiveSpace.homeomorphOnePoint`. -/
theorem hopfHomeomorphSphere2_comp_homeomorphOnePoint_symm (x : OnePoint ℂ) :
    (TauCeti.ComplexProjectiveSpace.hopfHomeomorphSphere2
        (TauCeti.ComplexProjectiveSpace.homeomorphOnePoint.symm x) :
        EuclideanSpace ℝ (Fin 3)) =
      !₂[-(stereoDiffeomorph x : EuclideanSpace ℝ (Fin 3)) 2,
         (stereoDiffeomorph x : EuclideanSpace ℝ (Fin 3)) 0,
         (stereoDiffeomorph x : EuclideanSpace ℝ (Fin 3)) 1] := by
  induction x using OnePoint.rec with
  | infty =>
    rw [TauCeti.ComplexProjectiveSpace.homeomorphOnePoint_symm_infty,
      TauCeti.ComplexProjectiveSpace.hopfHomeomorphSphere2_affineParam_one_zero_coe,
      stereoDiffeomorph_infty, northPoleS2_coe]
    ext i; fin_cases i <;> simp
  | coe z =>
    rw [TauCeti.ComplexProjectiveSpace.homeomorphOnePoint_symm_coe,
      TauCeti.ComplexProjectiveSpace.hopfHomeomorphSphere2_affineParam_zero_coe,
      coe_stereoDiffeomorph_coe]
    have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    ext i; fin_cases i <;> simp [hz] <;> ring

/-- Compatibility between `OnePoint.equivProjectivization ℂ ∘ hopfToOnePoint` and
`Projectivization.mk`. -/
theorem equivProjectivization_hopfToOnePoint (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    OnePoint.equivProjectivization ℂ (hopfToOnePoint w) =
      Projectivization.mk ℂ (w.1 : Fin 2 → ℂ)
        (fun h ↦ ne_zero_of_mem_unit_sphere w (PiLp.ext (congrFun h))) := by
  by_cases hw1 : w.1 1 = 0
  · rw [hopfToOnePoint_of_eq_zero hw1, OnePoint.equivProjectivization_apply_infinity,
      Projectivization.mk_eq_mk_iff']
    have hw0 : w.1 0 ≠ 0 :=
      fun h ↦ ne_zero_of_mem_unit_sphere w (PiLp.ext fun i ↦ by fin_cases i <;> assumption)
    refine ⟨(Units.mk0 (w.1 0) hw0)⁻¹, ?_⟩
    ext i; fin_cases i <;> simp [hw1, inv_mul_cancel₀ hw0]
  · rw [hopfToOnePoint_of_ne_zero hw1, OnePoint.equivProjectivization_apply_coe,
      Projectivization.mk_eq_mk_iff']
    refine ⟨(Units.mk0 (w.1 1) hw1)⁻¹, ?_⟩
    ext i; fin_cases i <;> simp [inv_mul_eq_div, hw1]

/-! ### 2. Associated line bundle `S³ ×_{U(1)} ℂ` and bundle equivalence with `𝒪(-1)` -/

/-- Orbit equivalence relation `(c • w, c⁻¹ • v) ~ (w, v)` defining `S³ ×_{U(1)} ℂ`. -/
@[expose] def hopfOrbitSetoid : Setoid (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × ℂ) where
  r p q := ∃ c : sphere (0 : ℂ) 1, p.1 = c • q.1 ∧ p.2 = ((c⁻¹ : sphere (0 : ℂ) 1) : ℂ) * q.2
  iseqv :=
    { refl p := ⟨1, (one_smul _ _).symm, by simp⟩
      symm := by
        rintro ⟨w₁, v₁⟩ ⟨w₂, v₂⟩ ⟨c, hw, hv⟩
        refine ⟨c⁻¹, ?_, ?_⟩
        · rw [hw, inv_smul_smul]
        · rw [hv, inv_inv, Metric.unitSphere.coe_inv, ← mul_assoc,
            mul_inv_cancel₀ (ne_zero_of_mem_unit_sphere c), one_mul]
      trans := by
        rintro ⟨w₁, v₁⟩ ⟨w₂, v₂⟩ ⟨w₃, v₃⟩ ⟨c₁, hw₁, hv₁⟩ ⟨c₂, hw₂, hv₂⟩
        refine ⟨c₁ * c₂, ?_, ?_⟩
        · rw [hw₁, hw₂, mul_smul]
        · rw [hv₁, hv₂, mul_inv, Metric.unitSphere.coe_mul, mul_assoc] }

/-- Definitional characterization of `hopfOrbitSetoid`. -/
theorem hopfOrbitSetoid_def (p q : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × ℂ) :
    hopfOrbitSetoid p q =
      (∃ c : sphere (0 : ℂ) 1, p.1 = c • q.1 ∧ p.2 = ((c⁻¹ : sphere (0 : ℂ) 1) : ℂ) * q.2) := by
  rfl

@[simp] theorem hopfOrbitSetoid_iff (p q : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × ℂ) :
    hopfOrbitSetoid p q ↔
      ∃ c : sphere (0 : ℂ) 1, p.1 = c • q.1 ∧ p.2 = ((c⁻¹ : sphere (0 : ℂ) 1) : ℂ) * q.2 :=
  Iff.rfl

/-- Total space `ℒ := S³ ×_{U(1)} ℂ` of the associated complex line bundle.
-/
@[expose] def HopfLineBundleTotal : Type := Quotient hopfOrbitSetoid

instance : TopologicalSpace HopfLineBundleTotal :=
  inferInstanceAs (TopologicalSpace (Quotient hopfOrbitSetoid))

/-- Quotient constructor `[w, v]` for `HopfLineBundleTotal`. -/
def hopfLineMk (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) (v : ℂ) : HopfLineBundleTotal :=
  Quotient.mk hopfOrbitSetoid (w, v)

theorem hopfLineMk_def (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) (v : ℂ) :
    hopfLineMk w v = Quotient.mk hopfOrbitSetoid (w, v) := by rfl

@[simp] theorem hopfLineMk_smul (c : sphere (0 : ℂ) 1)
    (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) (v : ℂ) :
    hopfLineMk (c • w) ((c : ℂ)⁻¹ * v) = hopfLineMk w v :=
  Quotient.sound ⟨c, rfl, by rw [Metric.unitSphere.coe_inv]⟩

lemma hopfLineProj_wd (p q : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × ℂ)
    (h : hopfOrbitSetoid p q) : hopfToOnePoint p.1 = hopfToOnePoint q.1 := by
  obtain ⟨c, hw, _⟩ := (hopfOrbitSetoid_iff p q).mp h
  rw [hw, hopfToOnePoint_smul]

/-- Bundle projection `π_ℂ : ℒ → OnePoint ℂ` sending `[w, v]` to `hopfToOnePoint w`. -/
@[expose] def hopfLineProj : HopfLineBundleTotal → OnePoint ℂ :=
  Quotient.lift (fun p ↦ hopfToOnePoint p.1) hopfLineProj_wd

theorem hopfLineProj_def :
    hopfLineProj = Quotient.lift (fun p ↦ hopfToOnePoint p.1) hopfLineProj_wd := by rfl

@[simp] theorem hopfLineProj_mk (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) (v : ℂ) :
    hopfLineProj (hopfLineMk w v) = hopfToOnePoint w := by rfl

/-- `hopfLineProj` is continuous. -/
theorem continuous_hopfLineProj : Continuous hopfLineProj :=
  Continuous.quotient_lift (continuous_hopfToOnePoint.comp continuous_fst) hopfLineProj_wd

private lemma unit_c2_pair_ne_zero (a b : ℂ) (ha : a ≠ 0) :
    (!₂[a, b] : EuclideanSpace ℂ (Fin 2)) ≠ 0 := fun h ↦
  ha (congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) h)

private lemma unit_c2_pair_ne_zero' (a b : ℂ) (hb : b ≠ 0) :
    (!₂[a, b] : EuclideanSpace ℂ (Fin 2)) ≠ 0 := fun h ↦
  hb (congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 1) h)

/-- Unit-norm local section `z ↦ normalize !₂[z, 1]` of `hopfToOnePoint` over `{∞}ᶜ`. -/
def hopfSection0 (z : ℂ) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨NormedSpace.normalize !₂[z, 1], mem_sphere_zero_iff_norm.mpr
    (NormedSpace.norm_normalize (unit_c2_pair_ne_zero' z 1 one_ne_zero))⟩

/-- Unit-norm local section `w ↦ normalize !₂[1, w]` of `hopfToOnePoint` over `{0}ᶜ`. -/
def hopfSectionInfty (w : ℂ) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨NormedSpace.normalize !₂[1, w], mem_sphere_zero_iff_norm.mpr
    (NormedSpace.norm_normalize (unit_c2_pair_ne_zero 1 w one_ne_zero))⟩

theorem hopfSection0_def (z : ℂ) :
    (hopfSection0 z : EuclideanSpace ℂ (Fin 2)) = NormedSpace.normalize !₂[z, 1] := by rfl

theorem hopfSectionInfty_def (w : ℂ) :
    (hopfSectionInfty w : EuclideanSpace ℂ (Fin 2)) = NormedSpace.normalize !₂[1, w] := by rfl

private lemma continuous_hopfSection0 : Continuous hopfSection0 := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun z ↦ ?_) _
  have h : Continuous (fun u : ℂ ↦ (!₂[u, 1] : EuclideanSpace ℂ (Fin 2))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const])
  exact h.continuousAt.tendsto.normalize (unit_c2_pair_ne_zero' z 1 one_ne_zero)

private lemma continuous_hopfSectionInfty : Continuous hopfSectionInfty := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun w ↦ ?_) _
  have h : Continuous (fun u : ℂ ↦ (!₂[1, u] : EuclideanSpace ℂ (Fin 2))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id])
  exact h.continuousAt.tendsto.normalize (unit_c2_pair_ne_zero 1 w one_ne_zero)

/-- Canonical coercion from `ℂ` to the fiber of `OnePoint.twistCore (-1)` over `x`. -/
@[expose] def toTwistFiber (x : OnePoint ℂ) (v : ℂ) :
    (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber x := v

/-- Canonical coercion from the fiber of `OnePoint.twistCore (-1)` over `x` back to `ℂ`. -/
@[expose] def fromTwistFiber {x : OnePoint ℂ} (s : (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber x) :
    ℂ := s

private lemma twistCore_localTriv_mk (y p : OnePoint ℂ) (v : ℂ) :
    ((OnePoint.twistCore (𝕜 := ℂ) (-1)).localTriv y (TotalSpace.mk' ℂ p (toTwistFiber p v))).2 =
      OnePoint.twistTransition (-1) p y p * v :=
  OnePoint.twistCore_localTriv_apply (-1) y (fun _ ↦ v) p

private lemma twistCore_localTriv_snd {y p : OnePoint ℂ}
    (s : (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber p) :
    (((OnePoint.twistCore (𝕜 := ℂ) (-1)).localTriv y ⟨p, s⟩).2 : ℂ) =
      OnePoint.twistTransition (-1) p y p * fromTwistFiber s := by
  exact OnePoint.twistCore_localTriv_apply (-1) y (fun _ ↦ fromTwistFiber s) p

lemma hopfLineBundle_fwd_well_defined
    (p q : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × ℂ) (h : hopfOrbitSetoid p q) :
    TotalSpace.mk' ℂ (E := (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber) (hopfToOnePoint p.1)
        (toTwistFiber (hopfToOnePoint p.1)
          (if p.1.1 1 = 0 then p.2 * p.1.1 0 else p.2 * p.1.1 1)) =
      TotalSpace.mk' ℂ (E := (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber) (hopfToOnePoint q.1)
        (toTwistFiber (hopfToOnePoint q.1)
          (if q.1.1 1 = 0 then q.2 * q.1.1 0 else q.2 * q.1.1 1)) := by
  obtain ⟨c, hw, hv⟩ := h
  have hc0 : (c : ℂ) ≠ 0 := ne_zero_of_mem_unit_sphere c
  have hcinv : ((c⁻¹ : sphere (0 : ℂ) 1) : ℂ) * (c : ℂ) = 1 := by
    rw [Metric.unitSphere.coe_inv, inv_mul_cancel₀ hc0]
  have h1 : p.1.1 1 = 0 ↔ q.1.1 1 = 0 := by
    rw [hw, Sphere.coe_sphere_smul, PiLp.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc0]
  have hproj : hopfToOnePoint p.1 = hopfToOnePoint q.1 := by rw [hw, hopfToOnePoint_smul]
  have hval : (if p.1.1 1 = 0 then p.2 * p.1.1 0 else p.2 * p.1.1 1) =
      if q.1.1 1 = 0 then q.2 * q.1.1 0 else q.2 * q.1.1 1 := by
    by_cases hp : p.1.1 1 = 0
    · have hq : q.1.1 1 = 0 := h1.mp hp
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hp h'), ite_eq_left_iff.mpr (fun h' ↦ absurd hq h'),
        hv, hw, Sphere.coe_sphere_smul, PiLp.smul_apply, smul_eq_mul]
      linear_combination (q.2 * q.1.1 0) * hcinv
    · have hq : q.1.1 1 ≠ 0 := fun h' ↦ hp (h1.mpr h')
      rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hp),
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' hq),
        hv, hw, Sphere.coe_sphere_smul, PiLp.smul_apply, smul_eq_mul]
      linear_combination (q.2 * q.1.1 1) * hcinv
  congr 1

private def hopfLineToTwist :
    HopfLineBundleTotal → Bundle.TotalSpace ℂ (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber :=
  Quotient.lift
    (fun p ↦ TotalSpace.mk' ℂ (E := (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber) (hopfToOnePoint p.1)
      (toTwistFiber (hopfToOnePoint p.1)
        (if p.1.1 1 = 0 then p.2 * p.1.1 0 else p.2 * p.1.1 1)))
    hopfLineBundle_fwd_well_defined

private lemma hopfLineToTwist_mk (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) (v : ℂ) :
    hopfLineToTwist (hopfLineMk w v) =
      TotalSpace.mk' ℂ (E := (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber) (hopfToOnePoint w)
        (toTwistFiber (hopfToOnePoint w) (if w.1 1 = 0 then v * w.1 0 else v * w.1 1)) :=
  rfl

private def hopfLineFromTwist :
    Bundle.TotalSpace ℂ (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber → HopfLineBundleTotal :=
  fun q ↦ match q.1, q.2 with
  | OnePoint.infty, s => hopfLineMk (hopfSectionInfty 0) (fromTwistFiber s)
  | (z : ℂ), s =>
    hopfLineMk (hopfSection0 z)
      (fromTwistFiber s * ‖(!₂[z, 1] : EuclideanSpace ℂ (Fin 2))‖)

private lemma hopfLineFromTwist_infty
    (s : (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber OnePoint.infty) :
    hopfLineFromTwist (TotalSpace.mk' ℂ (E := (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber)
      OnePoint.infty s) = hopfLineMk (hopfSectionInfty 0) (fromTwistFiber s) :=
  rfl

private lemma hopfLineFromTwist_coe (z : ℂ)
    (s : (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber (z : OnePoint ℂ)) :
    hopfLineFromTwist (TotalSpace.mk' ℂ (E := (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber)
      (z : OnePoint ℂ) s) =
      hopfLineMk (hopfSection0 z)
        (fromTwistFiber s * ‖(!₂[z, 1] : EuclideanSpace ℂ (Fin 2))‖) :=
  rfl

private lemma hopfLineFromTwist_eq_chart1
    (q : Bundle.TotalSpace ℂ (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber)
    (hq : q.1 ≠ ((0 : ℂ) : OnePoint ℂ)) :
    hopfLineFromTwist q =
      hopfLineMk (hopfSectionInfty (OnePoint.invChart q.1))
        ((((OnePoint.twistCore (𝕜 := ℂ) (-1)).localTriv OnePoint.infty q).2 : ℂ) *
          ‖(!₂[1, OnePoint.invChart q.1] : EuclideanSpace ℂ (Fin 2))‖) := by
  obtain ⟨x, s⟩ := q
  induction x using OnePoint.rec with
  | infty =>
    have hnorm : ‖(!₂[(1 : ℂ), 0] : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
    have htriv :
        (((OnePoint.twistCore (𝕜 := ℂ) (-1)).localTriv OnePoint.infty
          ⟨OnePoint.infty, s⟩).2 : ℂ) = fromTwistFiber s := by
      rw [twistCore_localTriv_snd, OnePoint.twistTransition_self, one_mul]
    rw [hopfLineFromTwist_infty, OnePoint.invChart_infty, htriv, hnorm, Complex.ofReal_one, mul_one]
  | coe z =>
    have hz : z ≠ 0 := fun h ↦ hq (by rw [h])
    have hpair : (!₂[z, 1] : EuclideanSpace ℂ (Fin 2)) = z • !₂[1, z⁻¹] := by
      ext i; fin_cases i <;> simp [mul_inv_cancel₀ hz]
    have hinv_norm : ‖(!₂[z, 1] : EuclideanSpace ℂ (Fin 2))‖ =
        ‖z‖ * ‖(!₂[1, z⁻¹] : EuclideanSpace ℂ (Fin 2))‖ := by rw [hpair, norm_smul]
    let c : sphere (0 : ℂ) 1 := TauCeti.sphereDirection 1 z
    have hc_val : (c : ℂ) = z / ‖z‖ := by
      rw [TauCeti.coe_sphereDirection_of_ne_zero 1 hz, NormedSpace.normalize,
        Complex.real_smul, Complex.ofReal_inv, mul_comm, ← div_eq_mul_inv]
    have hw_eq : hopfSection0 z = c • hopfSectionInfty z⁻¹ := by
      apply Subtype.ext; rw [Sphere.coe_sphere_smul, hopfSection0_def, hopfSectionInfty_def]
      rw [NormedSpace.normalize, NormedSpace.normalize, hinv_norm, hpair, hc_val]
      have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      ext i; fin_cases i <;> simp [Complex.real_smul] <;> field_simp
    have htriv :
        (((OnePoint.twistCore (𝕜 := ℂ) (-1)).localTriv OnePoint.infty ⟨(z : OnePoint ℂ), s⟩).2 :
          ℂ) = z * fromTwistFiber s := by
      rw [twistCore_localTriv_snd, OnePoint.twistTransition_coe_infty]; simp
    have hv_eq : fromTwistFiber s * ‖(!₂[z, 1] : EuclideanSpace ℂ (Fin 2))‖ =
        (c : ℂ)⁻¹ *
          ((((OnePoint.twistCore (𝕜 := ℂ) (-1)).localTriv OnePoint.infty
              ⟨(z : OnePoint ℂ), s⟩).2 : ℂ) *
            ‖(!₂[1, z⁻¹] : EuclideanSpace ℂ (Fin 2))‖) := by
      rw [hc_val, inv_div, htriv, hinv_norm]
      push_cast; field_simp
    rw [hopfLineFromTwist_coe, OnePoint.invChart_coe, hw_eq, hv_eq, hopfLineMk_smul]

private lemma localTriv_infty_hopfLineToTwist {p : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × ℂ}
    (hp : p.1.1 0 ≠ 0) :
    ((((OnePoint.twistCore (𝕜 := ℂ) (-1)).localTriv OnePoint.infty
      (hopfLineToTwist (hopfLineMk p.1 p.2))).2 : ℂ)) = p.2 * p.1.1 0 := by
  rw [hopfLineToTwist_mk, twistCore_localTriv_mk]
  by_cases hw1 : p.1.1 1 = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw1 h), hopfToOnePoint_of_eq_zero hw1,
      OnePoint.twistTransition_self, one_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hw1), hopfToOnePoint_of_ne_zero hw1,
      OnePoint.twistTransition_coe_infty, OnePoint.affineChart_coe, neg_neg, zpow_one]
    field_simp

private lemma continuous_hopfLineMk_prod :
    Continuous (fun p : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × ℂ ↦ hopfLineMk p.1 p.2) :=
  continuous_quotient_mk'

/-- Explicit bundle homeomorphism
`HopfLineBundleTotal ≃ₜ Bundle.TotalSpace ℂ (OnePoint.twistCore (-1)).Fiber`
identifying `S³ ×_{U(1)} ℂ` with the tautological line bundle `𝒪(-1)` on `OnePoint ℂ`. -/
def hopfLineBundleHomeomorphTwistCore :
    HopfLineBundleTotal ≃ₜ Bundle.TotalSpace ℂ (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber where
  toFun := hopfLineToTwist
  invFun := hopfLineFromTwist
  left_inv p := by
    induction p using Quotient.inductionOn with
    | _ pv =>
      obtain ⟨w, v⟩ := pv
      change hopfLineFromTwist (hopfLineToTwist (hopfLineMk w v)) = hopfLineMk w v
      by_cases hw1 : w.1 1 = 0
      · have hw0 : ‖w.1 0‖ = 1 := by
          have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℂ) w.1).symm
          rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp w.2, one_pow, hw1, norm_zero,
            zero_pow two_ne_zero, add_zero] at h
          nlinarith [norm_nonneg (w.1 0)]
        have hc : w.1 0 ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hw0
        let c : sphere (0 : ℂ) 1 := ⟨w.1 0, hc⟩
        have h1 : c • hopfSectionInfty 0 = w := by
          apply Subtype.ext; ext i; fin_cases i
          · have hnorm1 : ‖(!₂[(1 : ℂ), 0] : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
            simp [hopfSectionInfty_def, NormedSpace.normalize, hnorm1, c, Sphere.coe_sphere_smul]
          · simp [hopfSectionInfty_def, NormedSpace.normalize, c, Sphere.coe_sphere_smul, hw1]
        have h2 : (c : ℂ)⁻¹ * (v * w.1 0) = v := by
          have hw0' : w.1 0 ≠ 0 := norm_ne_zero_iff.mp (hw0.trans_ne one_ne_zero)
          change (w.1 0)⁻¹ * (v * w.1 0) = v; field_simp
        rw [hopfLineToTwist_mk, hopfToOnePoint_of_eq_zero hw1,
          ite_eq_left_iff.mpr (fun h ↦ absurd hw1 h), hopfLineFromTwist_infty]
        change hopfLineMk (hopfSectionInfty 0) (v * w.1 0) = hopfLineMk w v
        rw [← hopfLineMk_smul c (hopfSectionInfty 0) (v * w.1 0), h1, h2]
      · set z := w.1 0 / w.1 1
        have hpair : (!₂[z, 1] : EuclideanSpace ℂ (Fin 2)) = (w.1 1)⁻¹ • w.1 := by
          ext i; fin_cases i <;> simp [z, div_eq_mul_inv, mul_comm, inv_mul_cancel₀ hw1]
        have hnormz : ‖(!₂[z, 1] : EuclideanSpace ℂ (Fin 2))‖ = ‖w.1 1‖⁻¹ := by
          rw [hpair, norm_smul, norm_inv, mem_sphere_zero_iff_norm.mp w.2, mul_one]
        let c : sphere (0 : ℂ) 1 := TauCeti.sphereDirection 1 (w.1 1)
        have hc_val : (c : ℂ) = w.1 1 / ‖w.1 1‖ := by
          rw [TauCeti.coe_sphereDirection_of_ne_zero 1 hw1, NormedSpace.normalize,
            Complex.real_smul, Complex.ofReal_inv, mul_comm, ← div_eq_mul_inv]
        have h1 : c • hopfSection0 z = w := by
          apply Subtype.ext; rw [Sphere.coe_sphere_smul, hopfSection0_def]
          rw [NormedSpace.normalize, hnormz, hpair, hc_val]
          have hn1 : ‖w.1 1‖ ≠ 0 := norm_ne_zero_iff.mpr hw1
          have hnC : ((‖w.1 1‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn1
          ext i; fin_cases i
          · simp only [PiLp.smul_apply, smul_eq_mul, Complex.real_smul, inv_inv]
            calc (w.1 1 / (‖w.1 1‖ : ℂ)) * (((‖w.1 1‖ : ℝ) : ℂ) * ((w.1 1)⁻¹ * w.1 0))
                = (w.1 1 * (w.1 1)⁻¹) * (((‖w.1 1‖ : ℝ) : ℂ) / ((‖w.1 1‖ : ℝ) : ℂ)) * w.1 0 := by
                  ring
              _ = 1 * 1 * w.1 0 := by rw [mul_inv_cancel₀ hw1, div_self hnC]
              _ = w.1 0 := by ring
          · simp only [PiLp.smul_apply, smul_eq_mul, Complex.real_smul, inv_inv]
            calc (w.1 1 / (‖w.1 1‖ : ℂ)) * (((‖w.1 1‖ : ℝ) : ℂ) * ((w.1 1)⁻¹ * w.1 1))
                = (w.1 1 * (w.1 1)⁻¹) * (((‖w.1 1‖ : ℝ) : ℂ) / ((‖w.1 1‖ : ℝ) : ℂ)) * w.1 1 := by
                  ring
              _ = 1 * 1 * w.1 1 := by rw [mul_inv_cancel₀ hw1, div_self hnC]
              _ = w.1 1 := by ring
        have h2 : (c : ℂ)⁻¹ *
            (v * w.1 1 * ‖(!₂[z, 1] : EuclideanSpace ℂ (Fin 2))‖) = v := by
          rw [hc_val, inv_div, hnormz]
          have hn1 : ‖w.1 1‖ ≠ 0 := norm_ne_zero_iff.mpr hw1
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hn1]
        rw [hopfLineToTwist_mk, hopfToOnePoint_of_ne_zero hw1,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hw1), hopfLineFromTwist_coe]
        change hopfLineMk (hopfSection0 z)
            (v * w.1 1 * ‖(!₂[z, 1] : EuclideanSpace ℂ (Fin 2))‖) = hopfLineMk w v
        rw [← hopfLineMk_smul c (hopfSection0 z)
          (v * w.1 1 * ‖(!₂[z, 1] : EuclideanSpace ℂ (Fin 2))‖), h1, h2]
  right_inv q := by
    obtain ⟨x, s⟩ := q
    induction x using OnePoint.rec with
    | infty =>
      have h10 : (hopfSectionInfty 0).1 0 = 1 := by
        have hnorm : ‖(!₂[(1 : ℂ), 0] : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
        simp [hopfSectionInfty_def, NormedSpace.normalize, hnorm]
      have h11 : (hopfSectionInfty 0).1 1 = 0 := by
        simp [hopfSectionInfty_def, NormedSpace.normalize]
      change hopfLineToTwist (hopfLineFromTwist (TotalSpace.mk' ℂ OnePoint.infty s)) =
        TotalSpace.mk' ℂ OnePoint.infty s
      rw [hopfLineFromTwist_infty, hopfLineToTwist_mk, hopfToOnePoint_of_eq_zero h11,
        ite_eq_left_iff.mpr (fun h ↦ absurd h11 h), h10, mul_one]
      rfl
    | coe z =>
      have hn : ‖(!₂[z, 1] : EuclideanSpace ℂ (Fin 2))‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (unit_c2_pair_ne_zero' z 1 one_ne_zero)
      have h11 : (hopfSection0 z).1 1 =
          ((‖(!₂[z, 1] : EuclideanSpace ℂ (Fin 2))‖⁻¹ : ℝ) : ℂ) := by
        simp [hopfSection0_def, NormedSpace.normalize, Complex.real_smul]
      have h11_ne : (hopfSection0 z).1 1 ≠ 0 := by
        rw [h11]; exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hn)
      have h10 : (hopfSection0 z).1 0 / (hopfSection0 z).1 1 = z := by
        simp only [hopfSection0_def, NormedSpace.normalize, PiLp.smul_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Complex.real_smul, mul_one]
        have hn' : ((‖(!₂[z, 1] : EuclideanSpace ℂ (Fin 2))‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (inv_ne_zero hn)
        field_simp
      change hopfLineToTwist (hopfLineFromTwist (TotalSpace.mk' ℂ (z : OnePoint ℂ) s)) =
        TotalSpace.mk' ℂ (z : OnePoint ℂ) s
      rw [hopfLineFromTwist_coe, hopfLineToTwist_mk, hopfToOnePoint_of_ne_zero h11_ne, h10,
        ite_eq_right_iff.mpr (fun h ↦ absurd h h11_ne), h11]
      congr 1
      have heq : fromTwistFiber s * (‖(!₂[z, 1] : EuclideanSpace ℂ (Fin 2))‖ : ℂ) *
          ((‖(!₂[z, 1] : EuclideanSpace ℂ (Fin 2))‖⁻¹ : ℝ) : ℂ) = fromTwistFiber s := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hn]
      exact heq
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ hopfLineBundle_fwd_well_defined
    refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
    have hproj : ContinuousAt (fun p : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × ℂ ↦
        (OnePoint.twistCore (𝕜 := ℂ) (-1)).proj
          (hopfLineToTwist (hopfLineMk p.1 p.2))) p₀ :=
      (continuous_hopfToOnePoint.comp continuous_fst).continuousAt
    by_cases hw1 : p₀.1.1 1 = 0
    · have hw0 : p₀.1.1 0 ≠ 0 := fun h ↦
        ne_zero_of_mem_unit_sphere p₀.1 (PiLp.ext fun i ↦ by fin_cases i <;> assumption)
      let e := (OnePoint.twistCore (𝕜 := ℂ) (-1)).localTriv OnePoint.infty
      have he : (OnePoint.twistCore (𝕜 := ℂ) (-1)).proj
          (hopfLineToTwist (hopfLineMk p₀.1 p₀.2)) ∈ e.baseSet := by
        change hopfToOnePoint p₀.1 ∈ (OnePoint.twistCore (𝕜 := ℂ) (-1)).baseSet OnePoint.infty
        rw [OnePoint.twistCore_baseSet, hopfToOnePoint_of_eq_zero hw1, OnePoint.chartAt_infty,
          OnePoint.invChart_source]
        simp
      refine e.continuousAt_of_comp_left hproj he ?_
      have hc0 : Continuous (fun p : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × ℂ ↦ p.1.1 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 0).comp
          (continuous_subtype_val.comp continuous_fst)
      have hev1 : (fun p ↦ (e (hopfLineToTwist (hopfLineMk p.1 p.2))).1) =ᶠ[𝓝 p₀]
          fun p ↦ hopfToOnePoint p.1 := by
        filter_upwards [(continuous_hopfToOnePoint.comp
            continuous_fst).continuousAt.preimage_mem_nhds
          (e.open_baseSet.mem_nhds he)] with p hp
        exact e.coe_fst (e.mem_source.mpr hp)
      have hev2 : (fun p ↦ (e (hopfLineToTwist (hopfLineMk p.1 p.2))).2) =ᶠ[𝓝 p₀]
          fun p ↦ p.2 * p.1.1 0 := by
        filter_upwards [hc0.continuousAt.eventually_ne hw0] with p hp
        exact localTriv_infty_hopfLineToTwist hp
      exact ContinuousAt.prodMk
        ((continuous_hopfToOnePoint.comp continuous_fst).continuousAt.congr hev1.symm)
        ((continuous_snd.mul hc0).continuousAt.congr hev2.symm)
    · let e := (OnePoint.twistCore (𝕜 := ℂ) (-1)).localTriv ((0 : ℂ) : OnePoint ℂ)
      have he : (OnePoint.twistCore (𝕜 := ℂ) (-1)).proj
          (hopfLineToTwist (hopfLineMk p₀.1 p₀.2)) ∈ e.baseSet := by
        change hopfToOnePoint p₀.1 ∈
          (OnePoint.twistCore (𝕜 := ℂ) (-1)).baseSet ((0 : ℂ) : OnePoint ℂ)
        rw [OnePoint.twistCore_baseSet, hopfToOnePoint_of_ne_zero hw1]
        simp
      refine e.continuousAt_of_comp_left hproj he ?_
      have hc1 : Continuous (fun p : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × ℂ ↦ p.1.1 1) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 1).comp
          (continuous_subtype_val.comp continuous_fst)
      have hev1 : (fun p ↦ (e (hopfLineToTwist (hopfLineMk p.1 p.2))).1) =ᶠ[𝓝 p₀]
          fun p ↦ hopfToOnePoint p.1 := by
        filter_upwards [(continuous_hopfToOnePoint.comp
            continuous_fst).continuousAt.preimage_mem_nhds
          (e.open_baseSet.mem_nhds he)] with p hp
        exact e.coe_fst (e.mem_source.mpr hp)
      have hev2 : (fun p ↦ (e (hopfLineToTwist (hopfLineMk p.1 p.2))).2) =ᶠ[𝓝 p₀]
          fun p ↦ p.2 * p.1.1 1 := by
        filter_upwards [hc1.continuousAt.eventually_ne hw1] with p hp
        rw [hopfLineToTwist_mk, ite_eq_right_iff.mpr (fun h ↦ absurd h hp),
          twistCore_localTriv_mk, hopfToOnePoint_of_ne_zero hp,
          OnePoint.twistTransition_coe_coe, one_mul]
      exact ContinuousAt.prodMk
        ((continuous_hopfToOnePoint.comp continuous_fst).continuousAt.congr hev1.symm)
        ((continuous_snd.mul hc1).continuousAt.congr hev2.symm)
  continuous_invFun := by
    refine continuous_iff_continuousAt.mpr fun q₀ ↦ ?_
    obtain ⟨x₀, s₀⟩ := q₀
    induction x₀ using OnePoint.rec with
    | infty =>
      let e := (OnePoint.twistCore (𝕜 := ℂ) (-1)).localTriv OnePoint.infty
      have he : (TotalSpace.mk' ℂ (E := (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber)
          OnePoint.infty s₀).proj ∈ e.baseSet := by simp [e]
      refine e.continuousAt_of_comp_right he ?_
      have hsrc : TotalSpace.mk' ℂ (E := (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber)
          OnePoint.infty s₀ ∈ e.source := e.mem_source.mpr he
      have hmem : e ⟨OnePoint.infty, s₀⟩ ∈ e.target := e.map_source hsrc
      have hfst : (e ⟨OnePoint.infty, s₀⟩).1 = OnePoint.infty := e.coe_fst hsrc
      have hinv : ContinuousAt OnePoint.invChart (e ⟨OnePoint.infty, s₀⟩).1 :=
        OnePoint.invChart.continuousAt (by rw [hfst, OnePoint.invChart_source]; simp)
      have hpair_cont : Continuous (fun w : ℂ ↦ (!₂[1, w] : EuclideanSpace ℂ (Fin 2))) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp
          (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id])
      have hcont_chart : ContinuousAt
          (fun ps : OnePoint ℂ × ℂ ↦ hopfLineMk (hopfSectionInfty (OnePoint.invChart ps.1))
            (ps.2 * (‖(!₂[1, OnePoint.invChart ps.1] : EuclideanSpace ℂ (Fin 2))‖ : ℂ)))
          (e ⟨OnePoint.infty, s₀⟩) := by
        have hcomp : ContinuousAt (fun ps : OnePoint ℂ × ℂ ↦
            (hopfSectionInfty (OnePoint.invChart ps.1),
              ps.2 * (‖(!₂[1, OnePoint.invChart ps.1] : EuclideanSpace ℂ (Fin 2))‖ : ℂ)))
            (e ⟨OnePoint.infty, s₀⟩) :=
          (continuous_hopfSectionInfty.continuousAt.comp (hinv.comp continuousAt_fst)).prodMk
            (continuousAt_snd.mul (Complex.continuous_ofReal.continuousAt.comp
              (continuous_norm.continuousAt.comp
                (hpair_cont.continuousAt.comp (hinv.comp continuousAt_fst)))))
        exact continuous_hopfLineMk_prod.continuousAt.comp hcomp
      refine hcont_chart.congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds hmem] with ps hps
      have hps_base : ps.1 ∈ e.baseSet := by rw [e.mem_target] at hps; exact hps
      have hq_proj : (e.toPartialEquiv.symm ps).proj = ps.1 := e.proj_symm_apply hps
      have hq_eq : e (e.toPartialEquiv.symm ps) = ps := e.right_inv hps
      have hne0 : (e.toPartialEquiv.symm ps).proj ≠ ((0 : ℂ) : OnePoint ℂ) := by
        rw [hq_proj]; simpa [e] using hps_base
      change hopfLineFromTwist (e.toPartialEquiv.symm ps) = _
      rw [hopfLineFromTwist_eq_chart1 _ hne0, hq_proj, hq_eq]
    | coe z₀ =>
      let e := (OnePoint.twistCore (𝕜 := ℂ) (-1)).localTriv ((0 : ℂ) : OnePoint ℂ)
      have he : (TotalSpace.mk' ℂ (E := (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber)
          (z₀ : OnePoint ℂ) s₀).proj ∈ e.baseSet := by simp [e]
      refine e.continuousAt_of_comp_right he ?_
      have hsrc : TotalSpace.mk' ℂ (E := (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber)
          (z₀ : OnePoint ℂ) s₀ ∈ e.source := e.mem_source.mpr he
      have hmem : e ⟨(z₀ : OnePoint ℂ), s₀⟩ ∈ e.target := e.map_source hsrc
      have hfst : (e ⟨(z₀ : OnePoint ℂ), s₀⟩).1 = (z₀ : OnePoint ℂ) := e.coe_fst hsrc
      have haff : ContinuousAt OnePoint.affineChart (e ⟨(z₀ : OnePoint ℂ), s₀⟩).1 :=
        OnePoint.affineChart.continuousAt (by rw [hfst, OnePoint.affineChart_source]; simp)
      have hpair_cont : Continuous (fun w : ℂ ↦ (!₂[w, 1] : EuclideanSpace ℂ (Fin 2))) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp
          (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const])
      have hcont_chart : ContinuousAt
          (fun ps : OnePoint ℂ × ℂ ↦ hopfLineMk (hopfSection0 (OnePoint.affineChart ps.1))
            (ps.2 * (‖(!₂[OnePoint.affineChart ps.1, 1] : EuclideanSpace ℂ (Fin 2))‖ : ℂ)))
          (e ⟨(z₀ : OnePoint ℂ), s₀⟩) := by
        have hcomp : ContinuousAt (fun ps : OnePoint ℂ × ℂ ↦
            (hopfSection0 (OnePoint.affineChart ps.1),
              ps.2 * (‖(!₂[OnePoint.affineChart ps.1, 1] : EuclideanSpace ℂ (Fin 2))‖ : ℂ)))
            (e ⟨(z₀ : OnePoint ℂ), s₀⟩) :=
          (continuous_hopfSection0.continuousAt.comp (haff.comp continuousAt_fst)).prodMk
            (continuousAt_snd.mul (Complex.continuous_ofReal.continuousAt.comp
              (continuous_norm.continuousAt.comp
                (hpair_cont.continuousAt.comp (haff.comp continuousAt_fst)))))
        exact continuous_hopfLineMk_prod.continuousAt.comp hcomp
      refine hcont_chart.congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds hmem] with ps hps
      have hps_base : ps.1 ∈ e.baseSet := by rw [e.mem_target] at hps; exact hps
      have hq_proj : (e.toPartialEquiv.symm ps).proj = ps.1 := e.proj_symm_apply hps
      have hq_eq : e (e.toPartialEquiv.symm ps) = ps := e.right_inv hps
      rcases eq_or_ne ps.1 OnePoint.infty with hinf | hne
      · exfalso; exact absurd hinf (by simpa [e] using hps_base)
      · obtain ⟨z, hz⟩ : ∃ z : ℂ, (e.toPartialEquiv.symm ps).1 = (z : OnePoint ℂ) := by
          induction hq : (e.toPartialEquiv.symm ps).1 using OnePoint.rec with
          | infty => exact absurd (hq_proj ▸ hq) hne
          | coe z => exact ⟨z, rfl⟩
        have he_fun : ∀ q : Bundle.TotalSpace ℂ (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber,
            q.1 = (z : OnePoint ℂ) →
              e q = ps →
                hopfLineFromTwist q =
                  hopfLineMk (hopfSection0 (OnePoint.affineChart ps.1))
                    (ps.2 * (‖(!₂[OnePoint.affineChart ps.1, 1] :
                      EuclideanSpace ℂ (Fin 2))‖ : ℂ)) := by
          rintro ⟨x, sq⟩ hx hqx
          dsimp only at hx
          subst hx
          have hps1 : ps.1 = (z : OnePoint ℂ) := by
            have h1 := congrArg Prod.fst hqx
            have he1 : (e ⟨(z : OnePoint ℂ), sq⟩).1 = (z : OnePoint ℂ) :=
              e.coe_fst (e.mem_source.mpr (by simp [e]))
            exact h1.symm.trans he1
          have heval : (e ⟨(z : OnePoint ℂ), sq⟩).2 = fromTwistFiber sq := by
            rw [twistCore_localTriv_snd, OnePoint.twistTransition_coe_coe, one_mul]
          have hps2 : ps.2 = fromTwistFiber sq :=
            (congrArg Prod.snd hqx).symm.trans heval
          change hopfLineFromTwist (TotalSpace.mk' ℂ (z : OnePoint ℂ) sq) = _
          rw [hopfLineFromTwist_coe, hps1, hps2, OnePoint.affineChart_coe]
        exact he_fun (e.toPartialEquiv.symm ps) hz hq_eq

/-! ### 3. Equivariant `SU(2)` lift `ℓ_g^↑` and linear-form pullback -/

/-- `SU(2)` matrix multiplication on the unit sphere `S(ℂ²)`. -/
def su2MulVecSphere (g : TauCeti.SU2) (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w.1.ofLp), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hU : (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
    have hnorm : ‖w.1.ofLp 0‖ ^ 2 + ‖w.1.ofLp 1‖ ^ 2 = 1 := by
      have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℂ) w.1).symm
      rwa [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp w.2, one_pow] at h
    have hsq : ∑ i : Fin 2, ‖((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w.1.ofLp) i‖ ^ 2 = 1 := by
      have hdot : (star ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w.1.ofLp) ⬝ᵥ
          ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w.1.ofLp)).re =
          (star w.1.ofLp ⬝ᵥ w.1.ofLp).re := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
          Matrix.one_mulVec]
      have hL : (star ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w.1.ofLp) ⬝ᵥ
          ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w.1.ofLp)).re =
          ∑ i : Fin 2, ‖((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w.1.ofLp) i‖ ^ 2 := by
        simp [dotProduct, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.mul_re]
        ring
      have hR : (star w.1.ofLp ⬝ᵥ w.1.ofLp).re = ‖w.1.ofLp 0‖ ^ 2 + ‖w.1.ofLp 1‖ ^ 2 := by
        simp [dotProduct, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.mul_re]
      rw [← hL, hdot, hR, hnorm]
    rw [hsq, Real.sqrt_one]⟩

theorem su2MulVecSphere_def (g : TauCeti.SU2) (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (su2MulVecSphere g w : EuclideanSpace ℂ (Fin 2)) =
      WithLp.toLp 2 ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w.1.ofLp) := by rfl

@[simp] theorem coe_su2MulVecSphere (g : TauCeti.SU2)
    (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (su2MulVecSphere g w : EuclideanSpace ℂ (Fin 2)) =
      WithLp.toLp 2 ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w.1.ofLp) := by rfl

@[simp] theorem su2MulVecSphere_smul (g : TauCeti.SU2) (c : sphere (0 : ℂ) 1)
    (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    su2MulVecSphere g (c • w) = c • su2MulVecSphere g w := by
  apply Subtype.ext; ext i
  simp only [coe_su2MulVecSphere, Sphere.coe_sphere_smul, PiLp.smul_apply, smul_eq_mul,
    PiLp.toLp_apply, Matrix.mulVec_fin_two]
  fin_cases i <;> simp <;> ring

private lemma hopfLineLift_wd (g : TauCeti.SU2)
    (p q : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × ℂ) (h : hopfOrbitSetoid p q) :
    hopfLineMk (su2MulVecSphere g p.1) p.2 = hopfLineMk (su2MulVecSphere g q.1) q.2 := by
  obtain ⟨c, hw, hv⟩ := (hopfOrbitSetoid_iff p q).mp h
  rw [hw, su2MulVecSphere_smul, hv, Metric.unitSphere.coe_inv, hopfLineMk_smul]

/-- Equivariant lift `ℓ_g^↑ : ℒ → ℒ` of `su2MobiusAction g`. -/
def hopfLineLift (g : TauCeti.SU2) : HopfLineBundleTotal → HopfLineBundleTotal :=
  Quotient.lift (fun p ↦ hopfLineMk (su2MulVecSphere g p.1) p.2) (hopfLineLift_wd g)

theorem hopfLineLift_def (g : TauCeti.SU2) (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) (v : ℂ) :
    hopfLineLift g (hopfLineMk w v) = hopfLineMk (su2MulVecSphere g w) v := by rfl

@[simp] theorem hopfLineLift_mk (g : TauCeti.SU2)
    (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) (v : ℂ) :
    hopfLineLift g (hopfLineMk w v) = hopfLineMk (su2MulVecSphere g w) v := by rfl

/-- Commuting diagram `π_ℂ ∘ ℓ_g^↑ = ℓ_g ∘ π_ℂ`. -/
theorem hopfLineProj_hopfLineLift (g : TauCeti.SU2) (p : HopfLineBundleTotal) :
    hopfLineProj (hopfLineLift g p) = su2MobiusAction g (hopfLineProj p) := by
  induction p using Quotient.inductionOn with
  | _ pv =>
    obtain ⟨w, v⟩ := pv
    change hopfToOnePoint (su2MulVecSphere g w) = su2MobiusAction g (hopfToOnePoint w)
    have hmat := su2_eq_su2Matrix g
    have h10_entry : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -conj (g.1 0 1) := by
      rw [hmat, Complex.su2Matrix_def]; rfl
    have h11_entry : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = conj (g.1 0 0) := by
      rw [hmat, Complex.su2Matrix_def]; rfl
    have h0 : (su2MulVecSphere g w).1 0 = g.1 0 0 * w.1 0 + g.1 0 1 * w.1 1 := by
      simp [coe_su2MulVecSphere, Matrix.mulVec_fin_two]
    have h1 : (su2MulVecSphere g w).1 1 = -conj (g.1 0 1) * w.1 0 + conj (g.1 0 0) * w.1 1 := by
      simp [coe_su2MulVecSphere, Matrix.mulVec_fin_two, h10_entry, h11_entry]
    by_cases hw1 : w.1 1 = 0
    · have hw0 : w.1 0 ≠ 0 :=
        fun h ↦ ne_zero_of_mem_unit_sphere w (PiLp.ext fun i ↦ by fin_cases i <;> assumption)
      rw [hopfToOnePoint_of_eq_zero hw1, su2MobiusAction_infty]
      by_cases hb : -conj (g.1 0 1) = 0
      · have h1' : (su2MulVecSphere g w).1 1 = 0 := by
          rw [h1, hw1, mul_zero, add_zero, hb, zero_mul]
        rw [hopfToOnePoint_of_eq_zero h1', ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]
      · have h1' : (su2MulVecSphere g w).1 1 ≠ 0 := by
          rw [h1, hw1, mul_zero, add_zero]; exact mul_ne_zero hb hw0
        rw [hopfToOnePoint_of_ne_zero h1', ite_eq_right_iff.mpr (fun h ↦ absurd h hb), h0, h1, hw1]
        congr 1; simp only [mul_zero, add_zero]; field_simp [hw0]
    · rw [hopfToOnePoint_of_ne_zero hw1, su2MobiusAction_coe]
      set z := w.1 0 / w.1 1
      have hden : -conj (g.1 0 1) * z + conj (g.1 0 0) =
          (su2MulVecSphere g w).1 1 / w.1 1 := by
        rw [h1]; dsimp only [z]; field_simp
      by_cases hz : -conj (g.1 0 1) * z + conj (g.1 0 0) = 0
      · have h1' : (su2MulVecSphere g w).1 1 = 0 := by
          rw [hz] at hden; exact (div_eq_zero_iff.mp hden.symm).resolve_right hw1
        rw [hopfToOnePoint_of_eq_zero h1', ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]
      · have h1' : (su2MulVecSphere g w).1 1 ≠ 0 := by
          intro h0'; rw [h0', zero_div] at hden; exact hz hden
        rw [hopfToOnePoint_of_ne_zero h1', ite_eq_right_iff.mpr (fun h ↦ absurd h hz), h0, h1]
        congr 1; dsimp only [z]; field_simp

/-- Unitary gauge phase and holomorphic coordinate transformation of `hopfLineLift`: under `g =
[[α, β], [-conj β, conj α]]`, the affine coordinate transforms
by `(-conj β z + conj α)` and the unitary trivialization picks up the unit phase
`(-conj β z + conj α) / ‖-conj β z + conj α‖`.
-/
theorem hopfLineLift_trivialization_phase (g : TauCeti.SU2) (z v : ℂ)
    (hz : -conj (g.1 0 1) * z + conj (g.1 0 0) ≠ 0) :
    let w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := hopfSection0 z
    let z' : ℂ := (g.1 0 0 * z + g.1 0 1) / (-conj (g.1 0 1) * z + conj (g.1 0 0))
    let c : sphere (0 : ℂ) 1 := TauCeti.sphereDirection 1 (-conj (g.1 0 1) * z + conj (g.1 0 0))
    hopfLineLift g (hopfLineMk w v) =
        hopfLineMk (hopfSection0 z') ((c : ℂ) * v) ∧
      (hopfLineBundleHomeomorphTwistCore (hopfLineLift g (hopfLineMk w v)) :
          Bundle.TotalSpace ℂ (OnePoint.twistCore (𝕜 := ℂ) (-1)).Fiber) =
        TotalSpace.mk' ℂ (z' : OnePoint ℂ)
          (toTwistFiber (z' : OnePoint ℂ)
            ((-conj (g.1 0 1) * z + conj (g.1 0 0)) * (v * w.1 1))) := by
  intro w z' c
  set d : ℂ := -conj (g.1 0 1) * z + conj (g.1 0 0)
  have hmat := su2_eq_su2Matrix g
  have h10_entry : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -conj (g.1 0 1) := by
    rw [hmat, Complex.su2Matrix_def]; rfl
  have h11_entry : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = conj (g.1 0 0) := by
    rw [hmat, Complex.su2Matrix_def]; rfl
  have hn_pos : 0 < ‖(!₂[z, 1] : EuclideanSpace ℂ (Fin 2))‖ :=
    norm_pos_iff.mpr (unit_c2_pair_ne_zero' z 1 one_ne_zero)
  have hw1_eq : w.1 1 = ((‖(!₂[z, 1] : EuclideanSpace ℂ (Fin 2))‖⁻¹ : ℝ) : ℂ) := by
    simp [w, hopfSection0_def, NormedSpace.normalize, Complex.real_smul]
  have hw0_eq : w.1 0 = z * w.1 1 := by
    simp [w, hopfSection0_def, NormedSpace.normalize, Complex.real_smul, mul_comm]
  have hw1_ne : w.1 1 ≠ 0 := by
    rw [hw1_eq]; exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hn_pos.ne')
  let w' := su2MulVecSphere g w
  have hw'0 : w'.1 0 = (g.1 0 0 * z + g.1 0 1) * w.1 1 := by
    simp only [w', coe_su2MulVecSphere, PiLp.toLp_apply, Matrix.mulVec_fin_two,
      Matrix.cons_val_zero]
    rw [hw0_eq]; ring
  have hw'1 : w'.1 1 = d * w.1 1 := by
    simp only [w', coe_su2MulVecSphere, PiLp.toLp_apply, Matrix.mulVec_fin_two,
      Matrix.cons_val_one, Matrix.cons_val_zero, h10_entry, h11_entry]
    rw [hw0_eq]; dsimp only [d]; ring
  have hw'1_ne : w'.1 1 ≠ 0 := by rw [hw'1]; exact mul_ne_zero hz hw1_ne
  have hdiv : w'.1 0 / w'.1 1 = z' := by
    rw [hw'0, hw'1]; dsimp only [z', d]; field_simp [hw1_ne]
  have hpair' : (!₂[z', 1] : EuclideanSpace ℂ (Fin 2)) = (w'.1 1)⁻¹ • w'.1 := by
    ext i; fin_cases i
    · simpa [div_eq_mul_inv, mul_comm] using hdiv.symm
    · simp [inv_mul_cancel₀ hw'1_ne]
  have hnormz' : ‖(!₂[z', 1] : EuclideanSpace ℂ (Fin 2))‖ = ‖w'.1 1‖⁻¹ := by
    rw [hpair', norm_smul, norm_inv, mem_sphere_zero_iff_norm.mp w'.2, mul_one]
  have hc_val : (c : ℂ) = d / ‖d‖ := by
    rw [show c = TauCeti.sphereDirection 1 d from rfl, TauCeti.coe_sphereDirection_of_ne_zero 1 hz,
      NormedSpace.normalize, Complex.real_smul, Complex.ofReal_inv, mul_comm, ← div_eq_mul_inv]
  have hnorm_w1 : ‖w.1 1‖ = ‖(!₂[z, 1] : EuclideanSpace ℂ (Fin 2))‖⁻¹ := by
    rw [hw1_eq, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have hw'_smul : c • hopfSection0 z' = w' := by
    apply Subtype.ext; rw [Sphere.coe_sphere_smul, hopfSection0_def, NormedSpace.normalize, hnormz',
      hpair', hc_val]
    have hnorm_d : ‖w'.1 1‖ = ‖d‖ * ‖(!₂[z, 1] : EuclideanSpace ℂ (Fin 2))‖⁻¹ := by
      rw [hw'1, norm_mul, hnorm_w1]
    have hwd : (w'.1 1)⁻¹ = d⁻¹ * ((‖(!₂[z, 1] : EuclideanSpace ℂ (Fin 2))‖ : ℝ) : ℂ) := by
      rw [hw'1, hw1_eq, mul_inv, Complex.ofReal_inv, inv_inv, mul_comm]
    ext i; fin_cases i <;>
      simp [Complex.real_smul, hnorm_d, hwd] <;> field_simp [hn_pos.ne', norm_ne_zero_iff.mpr hz]
  refine ⟨?_, ?_⟩
  · change hopfLineMk w' v = hopfLineMk (hopfSection0 z') ((c : ℂ) * v)
    rw [← hw'_smul, ← hopfLineMk_smul c (hopfSection0 z') ((c : ℂ) * v),
      ← mul_assoc, inv_mul_cancel₀ (ne_zero_of_mem_unit_sphere c), one_mul]
  · change hopfLineToTwist (hopfLineMk w' v) =
      TotalSpace.mk' ℂ (z' : OnePoint ℂ) (toTwistFiber (z' : OnePoint ℂ) (d * (v * w.1 1)))
    rw [hopfLineToTwist_mk, hopfToOnePoint_of_ne_zero hw'1_ne, hdiv,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hw'1_ne), hw'1]
    congr 1; exact congrArg (toTwistFiber (z' : OnePoint ℂ)) (by ring)

/-- Linear-form pullback identity matching `\label{GenF}`: for a degree-1 polynomial
`ψ(z) = c₀ + c₁ z` associated to `Ψ(w₀, w₁) = c₀ w₁ + c₁ w₀`, pulling back along `gᵀ` yields
`(β z + conj α) * ψ((α z - conj β) / (β z + conj α))`. -/
def su2HolomorphicSectionAction (g : TauCeti.SU2) (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (g.1 0 1 * z + conj (g.1 0 0)) *
    ψ ((g.1 0 0 * z - conj (g.1 0 1)) / (g.1 0 1 * z + conj (g.1 0 0)))

theorem su2HolomorphicSectionAction_def (g : TauCeti.SU2) (ψ : ℂ → ℂ) (z : ℂ) :
    su2HolomorphicSectionAction g ψ z =
      (g.1 0 1 * z + conj (g.1 0 0)) *
        ψ ((g.1 0 0 * z - conj (g.1 0 1)) / (g.1 0 1 * z + conj (g.1 0 0))) := by rfl

theorem su2HolomorphicSectionAction_eq_pullback_linear (g : TauCeti.SU2) (c₀ c₁ z : ℂ)
    (hz : g.1 0 1 * z + conj (g.1 0 0) ≠ 0) :
    let Ψ : (Fin 2 → ℂ) → ℂ := fun w ↦ c₀ * w 1 + c₁ * w 0
    su2HolomorphicSectionAction g (fun u ↦ c₀ + c₁ * u) z =
      Ψ ((g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ *ᵥ ![z, 1]) := by
  have hmat := su2_eq_su2Matrix g
  have h10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -conj (g.1 0 1) := by
    rw [hmat, Complex.su2Matrix_def]; rfl
  have h11 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = conj (g.1 0 0) := by
    rw [hmat, Complex.su2Matrix_def]; rfl
  rw [su2HolomorphicSectionAction_def]
  simp only [Matrix.mulVec_fin_two, Matrix.transpose_apply, h10, h11, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one]
  field_simp; ring

end Papers.arxiv_2504_16426
