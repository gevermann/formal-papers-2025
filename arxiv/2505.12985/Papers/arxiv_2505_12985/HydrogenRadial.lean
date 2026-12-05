module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Bhandari, S. D. Pathak, "Stark
   Energy Shifts due to Quantum Gravity in RGUP Algebra", arXiv:2505.12985 (v1),
   https://arxiv.org/abs/2505.12985. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Shared 3D $L^2$ Hydrogen Eigenfunction Engine

This module develops the 3-dimensional radial integration, coordinate reflection and permutation
symmetries, singular and smooth radial/dipole Laplacians, and normalized $n = 1, 2$ hydrogen
bound-state wavefunctions in `Lp ℂ 2 (volume : Measure E3)` needed for Section 3 of
G. Bhandari and S. D. Pathak, *Stark Energy Shifts due to Quantum Gravity in RGUP Algebra*
(`arXiv:2505.12985v1`).

All definitions and results are proved under standard Lean axioms.

## Main declarations

* `E3`: canonical 3-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)`.
* `three_mul_volume_real_ball_e3`, `integrable_radial_e3_iff`, `integral_radial_e3`,
  `integrable_norm_pow_mul_exp_neg_mul`, `integral_norm_pow_mul_exp_neg_mul`,
  `integrable_inv_norm_mul_exp_neg_mul`, `integral_inv_norm_mul_exp_neg_mul`,
  `integrable_inv_norm_sq_mul_exp_neg_mul`, `integral_inv_norm_sq_mul_exp_neg_mul`:
  3D radial exponential integrals (regular and singular).
* `coordFlip`, `coordSwap`: coordinate reflection and permutation linear isometries on `E3`,
  with radial-moment vanishing and coordinate-square averaging identities on `E3`.
* `laplacian_exp_neg_mul_norm`, `laplacian_norm_mul_exp_neg_mul_norm`,
  `laplacian_coord_mul_exp_neg_mul_norm`: exact pointwise Laplacians away from the origin.
* `ae_ne_zero_e3`, `inner_toLp_eq_integral`, `norm_toLp_sq_eq_integral`: $L^2$ integration
  identities on `E3`.
* `psi100`, `psi200`, `psi210`, `psi21m1`, `psi211`, their `MemLp` lemmas (`memLp_psi100`,
  `memLp_psi200`, `memLp_psi210`, `memLp_psi21m1`, `memLp_psi211`), and their `L²` embeddings
  `psi100Lp`, `psi200Lp`, `psi210Lp`, `psi21m1Lp`, `psi211Lp`, together with `norm_psi100Lp`
  and `orthonormal_n2Basis`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_12985

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal RealInnerProductSpace

/-- Canonical 3-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### 1. 3D Radial Exponential Integrals -/

/-- Three times the Lebesgue volume of the unit ball in `E3` equals $4\pi$. -/
theorem three_mul_volume_real_ball_e3 :
    (3 : ℝ) * (volume : Measure E3).real (Metric.ball 0 1) = 4 * Real.pi := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
  have hpi : 0 ≤ Real.pi * 4 / 3 := by positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal hpi]
  ring

/-- A radial function `x ↦ f ‖x‖` on `E3` is integrable iff `r ↦ r ^ 2 • f r` is integrable on
`(0, ∞)`. -/
theorem integrable_radial_e3_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) :
    Integrable (fun x : E3 ↦ f ‖x‖) ↔ IntegrableOn (fun r : ℝ ↦ r ^ 2 • f r) (Set.Ioi 0) := by
  simpa [finrank_euclideanSpace_fin] using
    MeasureTheory.integrable_fun_norm_addHaar (volume : Measure E3) (f := f)

/-- Polar-coordinate integral of a radial function on `E3`. -/
theorem integral_radial_e3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) :
    ∫ x : E3, f ‖x‖ = (4 * Real.pi) • ∫ r in Set.Ioi (0 : ℝ), r ^ 2 • f r := by
  have h := MeasureTheory.integral_fun_norm_addHaar (volume : Measure E3) f
  rw [finrank_euclideanSpace_fin] at h
  rw [h, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_ofNat, three_mul_volume_real_ball_e3]

/-- For `k : ℕ` and `0 < a`, `‖x‖ ^ k * exp (-a * ‖x‖)` is integrable on `E3`. -/
theorem integrable_norm_pow_mul_exp_neg_mul (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E3 ↦ ‖x‖ ^ k * Real.exp (-a * ‖x‖)) := by
  refine (integrable_radial_e3_iff (fun r : ℝ ↦ r ^ k * Real.exp (-a * r))).mpr ?_
  refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (k + 2) ha).congr_fun ?_
    measurableSet_Ioi
  intro r _
  simp only [smul_eq_mul, neg_mul]
  ring

/-- Exact 3D integral `∫ x : E3, ‖x‖ ^ k * exp (-a * ‖x‖) = 4π (k + 2)! / a ^ (k + 3)`. -/
theorem integral_norm_pow_mul_exp_neg_mul (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ x : E3, ‖x‖ ^ k * Real.exp (-a * ‖x‖) =
      4 * Real.pi * ((k + 2).factorial : ℝ) / a ^ (k + 3) := by
  rw [integral_radial_e3 (fun r : ℝ ↦ r ^ k * Real.exp (-a * r)), smul_eq_mul]
  have heq : (∫ r in Ioi (0 : ℝ), r ^ 2 • (r ^ k * Real.exp (-a * r))) =
      ∫ r in Ioi (0 : ℝ), r ^ (k + 2) * Real.exp (-(a * r)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    simp only [smul_eq_mul, neg_mul]
    ring
  rw [heq, TauCeti.integral_pow_mul_exp_neg_mul_Ioi (k + 2) ha]
  ring

/-- For `0 < a`, `‖x‖⁻¹ * exp (-a * ‖x‖)` is integrable on `E3`. -/
theorem integrable_inv_norm_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E3 ↦ ‖x‖⁻¹ * Real.exp (-a * ‖x‖)) := by
  refine (integrable_radial_e3_iff (fun r : ℝ ↦ r⁻¹ * Real.exp (-a * r))).mpr ?_
  refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 ha).congr_fun ?_ measurableSet_Ioi
  intro r hr
  have hr0 : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
  simp only [smul_eq_mul, pow_one, neg_mul]
  field_simp [hr0]

/-- Exact 3D integral `∫ x : E3, ‖x‖⁻¹ * exp (-a * ‖x‖) = 4π / a ^ 2`. -/
theorem integral_inv_norm_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ x : E3, ‖x‖⁻¹ * Real.exp (-a * ‖x‖) = 4 * Real.pi / a ^ 2 := by
  rw [integral_radial_e3 (fun r : ℝ ↦ r⁻¹ * Real.exp (-a * r)), smul_eq_mul]
  have heq : (∫ r in Ioi (0 : ℝ), r ^ 2 • (r⁻¹ * Real.exp (-a * r))) =
      ∫ r in Ioi (0 : ℝ), r ^ 1 * Real.exp (-(a * r)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
    simp only [smul_eq_mul, pow_one, neg_mul]
    field_simp [hr0]
  rw [heq, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 ha]
  simp only [Nat.factorial_one, Nat.cast_one]
  ring

/-- For `0 < a`, `(‖x‖ ^ 2)⁻¹ * exp (-a * ‖x‖)` is integrable on `E3`. -/
theorem integrable_inv_norm_sq_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E3 ↦ (‖x‖ ^ 2)⁻¹ * Real.exp (-a * ‖x‖)) := by
  refine (integrable_radial_e3_iff (fun r : ℝ ↦ (r ^ 2)⁻¹ * Real.exp (-a * r))).mpr ?_
  refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 ha).congr_fun ?_ measurableSet_Ioi
  intro r hr
  have hr0 : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
  simp only [smul_eq_mul, pow_zero, one_mul, neg_mul]
  field_simp [hr0]

/-- Exact 3D integral `∫ x : E3, (‖x‖ ^ 2)⁻¹ * exp (-a * ‖x‖) = 4π / a`. -/
theorem integral_inv_norm_sq_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ x : E3, (‖x‖ ^ 2)⁻¹ * Real.exp (-a * ‖x‖) = 4 * Real.pi / a := by
  rw [integral_radial_e3 (fun r : ℝ ↦ (r ^ 2)⁻¹ * Real.exp (-a * r)), smul_eq_mul]
  have heq : (∫ r in Ioi (0 : ℝ), r ^ 2 • ((r ^ 2)⁻¹ * Real.exp (-a * r))) =
      ∫ r in Ioi (0 : ℝ), r ^ 0 * Real.exp (-(a * r)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
    simp only [smul_eq_mul, pow_zero, one_mul, neg_mul]
    field_simp [hr0]
  rw [heq, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 ha]
  simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
  ring

/-! ### 2. Coordinate Reflection and Permutation Symmetries on `E3` -/

/-- Reflection of coordinate `j : Fin 3` as a linear isometry equivalence on `E3`. -/
def coordFlip (j : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun x := WithLp.toLp 2 fun i ↦ if i = j then -x i else x i
  invFun x := WithLp.toLp 2 fun i ↦ if i = j then -x i else x i
  map_add' x y := by ext i; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring
  left_inv x := by ext i; dsimp; split_ifs <;> simp
  right_inv x := by ext i; dsimp; split_ifs <;> simp
  norm_map' x := by
    let y : E3 := WithLp.toLp 2 fun i ↦ if i = j then -x i else x i
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [y]
      split_ifs <;> simp
    change ‖y‖ = ‖x‖
    nlinarith [norm_nonneg x, norm_nonneg y]

@[simp]
theorem coordFlip_apply (j : Fin 3) (x : E3) (i : Fin 3) :
    coordFlip j x i = if i = j then -x i else x i := by
  rw [coordFlip]
  rfl

/-- `coordFlip j` preserves the Euclidean norm on `E3`. -/
theorem norm_coordFlip (j : Fin 3) (x : E3) : ‖coordFlip j x‖ = ‖x‖ :=
  (coordFlip j).norm_map x

/-- Swap of coordinates `i` and `j` as a linear isometry equivalence on `E3`. -/
def coordSwap (i j : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun x := WithLp.toLp 2 fun k ↦ x (Equiv.swap i j k)
  invFun x := WithLp.toLp 2 fun k ↦ x (Equiv.swap i j k)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv x := by ext k; simp
  right_inv x := by ext k; simp
  norm_map' x := by
    let y : E3 := WithLp.toLp 2 fun k ↦ x (Equiv.swap i j k)
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp (Equiv.swap i j) fun k ↦ ‖x k‖ ^ 2
    change ‖y‖ = ‖x‖
    nlinarith [norm_nonneg x, norm_nonneg y]

@[simp]
theorem coordSwap_apply (i j : Fin 3) (x : E3) (k : Fin 3) :
    coordSwap i j x k = x (Equiv.swap i j k) := by
  rw [coordSwap]
  rfl

/-- `coordSwap i j` preserves the Euclidean norm on `E3`. -/
theorem norm_coordSwap (i j : Fin 3) (x : E3) : ‖coordSwap i j x‖ = ‖x‖ :=
  (coordSwap i j).norm_map x

private lemma eq_zero_of_neg_comp_coordFlip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : Fin 3) {f : E3 → F} (hf : ∀ x : E3, f (coordFlip m x) = -f x) :
    ∫ x : E3, f x = 0 := by
  have hcomp : (∫ x : E3, f (coordFlip m x)) = ∫ x : E3, f x :=
    (coordFlip m).measurePreserving.integral_comp' (f := (coordFlip m).toMeasurableEquiv) f
  have hneg : (∫ x : E3, f (coordFlip m x)) = -∫ x : E3, f x := by
    simp_rw [hf, integral_neg]
  have hsum : (2 : ℝ) • ∫ x : E3, f x = 0 := by
    rw [two_smul]
    calc (∫ x : E3, f x) + ∫ x : E3, f x
        = (∫ x : E3, f x) + -(∫ x : E3, f x) := by nth_rw 2 [← hcomp]; rw [hneg]
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp hsum).resolve_left two_ne_zero

/-- Any odd single-coordinate radial integral `∫ x, x j • g ‖x‖` vanishes on `E3`. -/
theorem integral_coord_smul_radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 3) (g : ℝ → F) :
    ∫ x : E3, x j • g ‖x‖ = 0 :=
  eq_zero_of_neg_comp_coordFlip j fun x ↦ by
    simp [neg_smul]

/-- Any odd single-coordinate real radial integral `∫ x, x j * g ‖x‖` vanishes on `E3`. -/
theorem integral_coord_mul_radial (j : Fin 3) (g : ℝ → ℝ) :
    ∫ x : E3, x j * g ‖x‖ = 0 :=
  integral_coord_smul_radial j g

/-- Any odd single-coordinate complex radial integral `∫ x, (x j : ℂ) * g ‖x‖` vanishes
on `E3`. -/
theorem integral_coord_mul_radial_complex (j : Fin 3) (g : ℝ → ℂ) :
    ∫ x : E3, (x j : ℂ) * g ‖x‖ = 0 := by
  simpa [Complex.real_smul] using integral_coord_smul_radial j g

/-- Any mixed two-coordinate radial integral `∫ x, (x i * x j) • g ‖x‖` vanishes for `i ≠ j`. -/
theorem integral_coord_mul_coord_of_ne_smul_radial {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {i j : Fin 3} (hij : i ≠ j) (g : ℝ → F) :
    ∫ x : E3, (x i * x j) • g ‖x‖ = 0 :=
  eq_zero_of_neg_comp_coordFlip i fun x ↦ by
    simp [hij.symm, neg_mul, neg_smul]

/-- Mixed two-coordinate real radial integral vanishes when `i ≠ j`. -/
theorem integral_coord_mul_coord_of_ne_mul_radial {i j : Fin 3} (hij : i ≠ j) (g : ℝ → ℝ) :
    ∫ x : E3, x i * x j * g ‖x‖ = 0 :=
  integral_coord_mul_coord_of_ne_smul_radial hij g

/-- Mixed two-coordinate complex radial integral vanishes when `i ≠ j`. -/
theorem integral_coord_mul_coord_of_ne_mul_radial_complex {i j : Fin 3} (hij : i ≠ j)
    (g : ℝ → ℂ) :
    ∫ x : E3, (x i : ℂ) * (x j : ℂ) * g ‖x‖ = 0 := by
  simpa [mul_assoc, Complex.real_smul, ← Complex.ofReal_mul] using
    integral_coord_mul_coord_of_ne_smul_radial hij g

/-- Any three-coordinate radial integral `∫ x, (x i * x j * x k) • g ‖x‖` vanishes on `E3`. -/
theorem integral_three_coords_smul_radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i j k : Fin 3) (g : ℝ → F) :
    ∫ x : E3, (x i * x j * x k) • g ‖x‖ = 0 := by
  by_cases hij : i = j
  · by_cases hik : i = k
    · subst hij hik
      exact eq_zero_of_neg_comp_coordFlip i fun x ↦ by
        simp [neg_mul, mul_neg, neg_smul]
    · subst hij
      exact eq_zero_of_neg_comp_coordFlip k fun x ↦ by
        simp [hik, mul_neg, neg_smul]
  · by_cases hik : i = k
    · subst hik
      exact eq_zero_of_neg_comp_coordFlip j fun x ↦ by
        simp [hij, mul_neg, neg_mul, neg_smul]
    · exact eq_zero_of_neg_comp_coordFlip i fun x ↦ by
        simp [Ne.symm hij, Ne.symm hik, neg_mul, neg_smul]

/-- Three-coordinate real radial integral vanishes on `E3`. -/
theorem integral_three_coords_mul_radial (i j k : Fin 3) (g : ℝ → ℝ) :
    ∫ x : E3, x i * x j * x k * g ‖x‖ = 0 :=
  integral_three_coords_smul_radial i j k g

/-- Cubic single-coordinate real radial integral vanishes on `E3`. -/
theorem integral_coord_cubed_vanish (j : Fin 3) (g : ℝ → ℝ) :
    ∫ x : E3, x j ^ 3 * g ‖x‖ = 0 := by
  simpa [pow_three, mul_assoc] using integral_three_coords_mul_radial j j j g

/-- Three-coordinate complex radial integral vanishes on `E3`. -/
theorem integral_three_coords_mul_radial_complex (i j k : Fin 3) (g : ℝ → ℂ) :
    ∫ x : E3, (x i : ℂ) * (x j : ℂ) * (x k : ℂ) * g ‖x‖ = 0 := by
  simpa [mul_assoc, Complex.real_smul, ← Complex.ofReal_mul] using
    integral_three_coords_smul_radial i j k g

private lemma integrable_coord_sq_smul_of_norm_sq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (j : Fin 3) {g : ℝ → F}
    (hg : Integrable (fun x : E3 ↦ ‖x‖ ^ 2 • g ‖x‖)) :
    Integrable (fun x : E3 ↦ x j ^ 2 • g ‖x‖) := by
  let w : E3 → ℝ := fun x ↦ if x = 0 then 0 else x j ^ 2 / ‖x‖ ^ 2
  have hw_meas : Measurable w := by
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.pow_const 2).div
      (continuous_norm.measurable.pow_const 2)
  have hw_bd : ∀ x : E3, ‖w x‖ ≤ 1 := fun x ↦ by
    dsimp [w]
    split_ifs with hx
    · simp
    · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      have hle : x j ^ 2 ≤ ‖x‖ ^ 2 := by
        have h : |x j| ≤ ‖x‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
        nlinarith [sq_abs (x j), abs_nonneg (x j)]
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hpos.le)]
      exact (div_le_one hpos).mpr hle
  have heq : (fun x : E3 ↦ x j ^ 2 • g ‖x‖) = fun x : E3 ↦ w x • (‖x‖ ^ 2 • g ‖x‖) := by
    ext x
    dsimp [w]
    split_ifs with hx
    · subst hx; simp
    · have hpos : ‖x‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne'
      rw [smul_smul, div_mul_cancel₀ _ hpos]
  rw [heq]
  refine hg.norm.mono' (hw_meas.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul]
  calc ‖w x‖ * ‖‖x‖ ^ 2 • g ‖x‖‖ ≤ 1 * ‖‖x‖ ^ 2 • g ‖x‖‖ :=
        mul_le_mul_of_nonneg_right (hw_bd x) (norm_nonneg _)
    _ = ‖‖x‖ ^ 2 • g ‖x‖‖ := one_mul _

/-- Coordinate-square averaging on `E3`:
`∫ x, x j ^ 2 • g ‖x‖ = (1 / 3 : ℝ) • ∫ x, ‖x‖ ^ 2 • g ‖x‖`. -/
theorem integral_coord_sq_smul_radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 3) {g : ℝ → F} (hg : Integrable (fun x : E3 ↦ ‖x‖ ^ 2 • g ‖x‖)) :
    ∫ x : E3, x j ^ 2 • g ‖x‖ = (1 / 3 : ℝ) • ∫ x : E3, ‖x‖ ^ 2 • g ‖x‖ := by
  have heq : ∀ i : Fin 3, (∫ x : E3, x i ^ 2 • g ‖x‖) = ∫ x : E3, x j ^ 2 • g ‖x‖ := fun i ↦ by
    have h := (coordSwap i j).measurePreserving.integral_comp'
      (f := (coordSwap i j).toMeasurableEquiv) (fun x : E3 ↦ x j ^ 2 • g ‖x‖)
    simpa using h
  have hi : ∀ i : Fin 3, Integrable (fun x : E3 ↦ x i ^ 2 • g ‖x‖) :=
    fun i ↦ integrable_coord_sq_smul_of_norm_sq i hg
  have h01 : Integrable (fun x : E3 ↦ x 0 ^ 2 • g ‖x‖ + x 1 ^ 2 • g ‖x‖) := (hi 0).add (hi 1)
  have hsum : (∫ x : E3, ‖x‖ ^ 2 • g ‖x‖) =
      (∫ x : E3, x 0 ^ 2 • g ‖x‖) + (∫ x : E3, x 1 ^ 2 • g ‖x‖) +
        (∫ x : E3, x 2 ^ 2 • g ‖x‖) := by
    rw [← integral_add (hi 0) (hi 1), ← integral_add h01 (hi 2)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, add_smul]
  rw [heq 0, heq 1, heq 2] at hsum
  have h3 : (∫ x : E3, x j ^ 2 • g ‖x‖) + (∫ x : E3, x j ^ 2 • g ‖x‖) +
      (∫ x : E3, x j ^ 2 • g ‖x‖) = (3 : ℝ) • ∫ x : E3, x j ^ 2 • g ‖x‖ := by
    set v := ∫ x : E3, x j ^ 2 • g ‖x‖
    calc v + v + v = (1 : ℝ) • v + (1 : ℝ) • v + (1 : ℝ) • v := by simp only [one_smul]
      _ = ((1 : ℝ) + 1 + 1) • v := by rw [← add_smul, ← add_smul]
      _ = (3 : ℝ) • v := by norm_num
  rw [h3] at hsum
  rw [hsum, smul_smul]
  norm_num

/-- Real coordinate-square averaging on `E3`:
`∫ x, x j ^ 2 * g ‖x‖ = (1 / 3 : ℝ) * ∫ x, ‖x‖ ^ 2 * g ‖x‖`. -/
theorem integral_coord_sq_mul_radial (j : Fin 3) {g : ℝ → ℝ}
    (hg : Integrable (fun x : E3 ↦ ‖x‖ ^ 2 * g ‖x‖)) :
    ∫ x : E3, x j ^ 2 * g ‖x‖ = (1 / 3 : ℝ) * ∫ x : E3, ‖x‖ ^ 2 * g ‖x‖ :=
  integral_coord_sq_smul_radial j hg

/-- Complex coordinate-square averaging on `E3`:
`∫ x, (x j : ℂ) ^ 2 * g ‖x‖ = (1 / 3 : ℂ) * ∫ x, (‖x‖ ^ 2 : ℂ) * g ‖x‖`. -/
theorem integral_coord_sq_mul_radial_complex (j : Fin 3) {g : ℝ → ℂ}
    (hg : Integrable (fun x : E3 ↦ (‖x‖ ^ 2 : ℂ) * g ‖x‖)) :
    ∫ x : E3, (x j : ℂ) ^ 2 * g ‖x‖ = (1 / 3 : ℂ) * ∫ x : E3, (‖x‖ ^ 2 : ℂ) * g ‖x‖ := by
  have hg' : Integrable (fun x : E3 ↦ ‖x‖ ^ 2 • g ‖x‖) := by
    simpa [Complex.real_smul] using hg
  simpa [Complex.real_smul, ← Complex.ofReal_pow] using integral_coord_sq_smul_radial j hg'

/-! ### 3. Radial and Dipole Laplacians Away From Zero -/

/-- Radial exponential Laplacian away from the origin:
`Δ (fun y : E3 ↦ exp (-c * ‖y‖)) x = (c ^ 2 - 2 * c / ‖x‖) * exp (-c * ‖x‖)` for `x ≠ 0`. -/
theorem laplacian_exp_neg_mul_norm {c : ℝ} {x : E3} (hx : x ≠ 0) :
    Δ (fun y : E3 ↦ Real.exp (-c * ‖y‖)) x =
      (c ^ 2 - 2 * c / ‖x‖) * Real.exp (-c * ‖x‖) := by
  let F : ℝ → ℝ := fun r ↦ Real.exp (-c * r)
  have hF : ContDiff ℝ 2 F := by fun_prop
  have hd1 : ∀ r : ℝ, HasDerivAt F (-c * Real.exp (-c * r)) r := fun r ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) r :=
      ((hasDerivAt_id' r).const_mul (-c)).congr_deriv (by ring)
    exact hlin.exp.congr_deriv (by ring)
  have hd2 : ∀ r : ℝ, HasDerivAt (deriv F) (c ^ 2 * Real.exp (-c * r)) r := fun r ↦ by
    have heq : deriv F = fun t : ℝ ↦ -c * Real.exp (-c * t) := funext fun t ↦ (hd1 t).deriv
    rw [heq]
    exact ((hd1 r).const_mul (-c)).congr_deriv (by ring)
  change Δ (fun y : E3 ↦ F ‖y‖) x = _
  rw [hF.contDiffAt.laplacian_comp_norm hx, finrank_euclideanSpace_fin, (hd1 ‖x‖).deriv,
    (hd2 ‖x‖).deriv]
  norm_num
  ring

/-- Linear-times-exponential radial Laplacian away from the origin:
`Δ (fun y : E3 ↦ ‖y‖ * exp (-c * ‖y‖)) x = (c ^ 2 * ‖x‖ - 4 * c + 2 / ‖x‖) * exp (-c * ‖x‖)`. -/
theorem laplacian_norm_mul_exp_neg_mul_norm {c : ℝ} {x : E3} (hx : x ≠ 0) :
    Δ (fun y : E3 ↦ ‖y‖ * Real.exp (-c * ‖y‖)) x =
      (c ^ 2 * ‖x‖ - 4 * c + 2 / ‖x‖) * Real.exp (-c * ‖x‖) := by
  let F : ℝ → ℝ := fun r ↦ r * Real.exp (-c * r)
  have hF : ContDiff ℝ 2 F := by fun_prop
  have hexp : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t)) (-c * Real.exp (-c * r)) r :=
    fun r ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) r :=
        ((hasDerivAt_id' r).const_mul (-c)).congr_deriv (by ring)
      exact hlin.exp.congr_deriv (by ring)
  have hd1 : ∀ r : ℝ, HasDerivAt F ((1 - c * r) * Real.exp (-c * r)) r := fun r ↦
    ((hasDerivAt_id' r).mul (hexp r)).congr_deriv (by ring)
  have hd2 : ∀ r : ℝ, HasDerivAt (deriv F) ((c ^ 2 * r - 2 * c) * Real.exp (-c * r)) r :=
    fun r ↦ by
      have heq : deriv F = fun t : ℝ ↦ (1 - c * t) * Real.exp (-c * t) :=
        funext fun t ↦ (hd1 t).deriv
      rw [heq]
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - c * t) (-c) r :=
        (((hasDerivAt_id' r).const_mul c).const_sub 1).congr_deriv (by ring)
      exact (hlin.mul (hexp r)).congr_deriv (by ring)
  change Δ (fun y : E3 ↦ F ‖y‖) x = _
  rw [hF.contDiffAt.laplacian_comp_norm hx, finrank_euclideanSpace_fin, (hd1 ‖x‖).deriv,
    (hd2 ‖x‖).deriv]
  norm_num
  field_simp [norm_ne_zero_iff.mpr hx]
  ring

/-- Dipole coordinate-times-exponential Laplacian away from the origin:
`Δ (fun y : E3 ↦ y j * exp (-c * ‖y‖)) x = x j * (c ^ 2 - 4 * c / ‖x‖) * exp (-c * ‖x‖)`. -/
theorem laplacian_coord_mul_exp_neg_mul_norm {c : ℝ} (j : Fin 3) {x : E3} (hx : x ≠ 0) :
    Δ (fun y : E3 ↦ y j * Real.exp (-c * ‖y‖)) x =
      x j * (c ^ 2 - 4 * c / ‖x‖) * Real.exp (-c * ‖x‖) := by
  let f : E3 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
  let g : E3 → ℝ := fun y ↦ Real.exp (-c * ‖y‖)
  have hfc : ContDiff ℝ 2 f := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hgc : ContDiffAt ℝ 2 g x :=
    (by fun_prop : ContDiff ℝ 2 fun r : ℝ ↦ Real.exp (-c * r)).contDiffAt.comp x
      (contDiffAt_norm ℝ hx)
  have hΔf : Δ f x = 0 := by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f (stdOrthonormalBasis ℝ E3)) x]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply,
      show fderiv ℝ f = fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j : E3 →L[ℝ] ℝ) from
        funext fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.fderiv]
    simp
  have hgradf : HasGradientAt f (EuclideanSpace.single j (1 : ℝ)) x := by
    refine hasGradientAt_iff_hasFDerivAt.mpr ?_
    have heq : toDual ℝ E3 (EuclideanSpace.single j (1 : ℝ)) =
        EuclideanSpace.proj (𝕜 := ℝ) j := by
      ext y
      simp [EuclideanSpace.inner_single_left]
    rw [heq]
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have hdg : HasFDerivAt g ((-c * Real.exp (-c * ‖x‖)) •
      (‖x‖⁻¹ • innerSL ℝ x)) x := by
    have hrad : HasDerivAt (fun r : ℝ ↦ Real.exp (-c * r)) (-c * Real.exp (-c * ‖x‖)) ‖x‖ := by
      simpa [mul_comm] using ((hasDerivAt_id' ‖x‖).const_mul (-c)).exp
    exact hrad.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)
  have hinner : ⟪gradient f x, gradient g x⟫_ℝ = -c * x j / ‖x‖ * Real.exp (-c * ‖x‖) := by
    rw [real_inner_comm, inner_gradient_left, hgradf.gradient, hdg.fderiv]
    simp only [smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
      starRingEnd_apply, star_trivial, smul_eq_mul]
    ring
  change Δ (fun y : E3 ↦ f y * g y) x = _
  rw [hfc.contDiffAt.laplacian_fun_mul hgc, hΔf, hinner, laplacian_exp_neg_mul_norm hx,
    show f x = x j from rfl]
  ring

/-! ### 4. Hydrogen $n = 1$ and $n = 2$ Eigenfunctions in $L^2(\mathbb{R}^3)$ -/

/-- Almost every point of `E3` is nonzero. -/
theorem ae_ne_zero_e3 : ∀ᵐ x : E3 ∂volume, x ≠ 0 := by
  rw [ae_iff]
  simp

/-- Inner product of two `MemLp` embeddings in `Lp ℂ 2 volume`. -/
theorem inner_toLp_eq_integral {u v : E3 → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ⟪hu.toLp u, hv.toLp v⟫_ℂ = ∫ x : E3, starRingEnd ℂ (u x) * v x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hxu hxv
  rw [hxu, hxv, RCLike.inner_apply, mul_comm]

/-- Squared $L^2$ norm of a `MemLp` embedding equals the integral of `‖u x‖ ^ 2`. -/
theorem norm_toLp_sq_eq_integral {u : E3 → ℂ} (hu : MemLp u 2 volume) :
    ‖hu.toLp u‖ ^ 2 = ∫ x : E3, ‖u x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_toLp_eq_integral hu hu]
  have heq : (fun x : E3 ↦ starRingEnd ℂ (u x) * u x) =
      fun x : E3 ↦ RCLike.ofReal (‖u x‖ ^ 2) := by
    ext x
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
    rfl
  rw [heq, integral_ofReal, RCLike.ofReal_re]

/-- Normalized hydrogen $1s$ wavefunction $\psi_{100}(x) = (\pi a_0^3)^{-1/2} e^{-\|x\|/a_0}$. -/
def psi100 (a₀ : ℝ) (x : E3) : ℂ :=
  ((Real.sqrt (Real.pi * a₀ ^ 3))⁻¹ : ℂ) * Complex.exp (-(‖x‖ / a₀ : ℂ))

theorem psi100_def (a₀ : ℝ) : psi100 a₀ = fun x : E3 ↦
    ((Real.sqrt (Real.pi * a₀ ^ 3))⁻¹ : ℂ) * Complex.exp (-(‖x‖ / a₀ : ℂ)) := by
  ext x; rw [psi100]

@[simp]
theorem psi100_apply (a₀ : ℝ) (x : E3) : psi100 a₀ x =
    ((Real.sqrt (Real.pi * a₀ ^ 3))⁻¹ : ℂ) * Complex.exp (-(‖x‖ / a₀ : ℂ)) := by
  rw [psi100]

/-- Normalized hydrogen $2s$ wavefunction
$\psi_{200}(x) = (32\pi a_0^3)^{-1/2}(2 - \|x\|/a_0) e^{-\|x\|/(2a_0)}$. -/
def psi200 (a₀ : ℝ) (x : E3) : ℂ :=
  ((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * ((2 - ‖x‖ / a₀ : ℝ) : ℂ) *
    Complex.exp (-(‖x‖ / (2 * a₀) : ℂ))

theorem psi200_def (a₀ : ℝ) : psi200 a₀ = fun x : E3 ↦
    ((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * ((2 - ‖x‖ / a₀ : ℝ) : ℂ) *
      Complex.exp (-(‖x‖ / (2 * a₀) : ℂ)) := by
  ext x; rw [psi200]

@[simp]
theorem psi200_apply (a₀ : ℝ) (x : E3) : psi200 a₀ x =
    ((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * ((2 - ‖x‖ / a₀ : ℝ) : ℂ) *
      Complex.exp (-(‖x‖ / (2 * a₀) : ℂ)) := by
  rw [psi200]

/-- Normalized hydrogen $2p_0$ wavefunction
$\psi_{210}(x) = (32\pi a_0^3)^{-1/2}(z/a_0) e^{-\|x\|/(2a_0)}$. -/
def psi210 (a₀ : ℝ) (x : E3) : ℂ :=
  ((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * ((x 2 / a₀ : ℝ) : ℂ) *
    Complex.exp (-(‖x‖ / (2 * a₀) : ℂ))

theorem psi210_def (a₀ : ℝ) : psi210 a₀ = fun x : E3 ↦
    ((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * ((x 2 / a₀ : ℝ) : ℂ) *
      Complex.exp (-(‖x‖ / (2 * a₀) : ℂ)) := by
  ext x; rw [psi210]

@[simp]
theorem psi210_apply (a₀ : ℝ) (x : E3) : psi210 a₀ x =
    ((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * ((x 2 / a₀ : ℝ) : ℂ) *
      Complex.exp (-(‖x‖ / (2 * a₀) : ℂ)) := by
  rw [psi210]

/-- Normalized hydrogen $2p_{-1}$ wavefunction
$\psi_{2,1,-1}(x) = (64\pi a_0^3)^{-1/2}((x_0 - i x_1)/a_0) e^{-\|x\|/(2a_0)}$. -/
def psi21m1 (a₀ : ℝ) (x : E3) : ℂ :=
  ((Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * (((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) / a₀) *
    Complex.exp (-(‖x‖ / (2 * a₀) : ℂ))

theorem psi21m1_def (a₀ : ℝ) : psi21m1 a₀ = fun x : E3 ↦
    ((Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * (((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) / a₀) *
      Complex.exp (-(‖x‖ / (2 * a₀) : ℂ)) := by
  ext x; rw [psi21m1]

@[simp]
theorem psi21m1_apply (a₀ : ℝ) (x : E3) : psi21m1 a₀ x =
    ((Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * (((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) / a₀) *
      Complex.exp (-(‖x‖ / (2 * a₀) : ℂ)) := by
  rw [psi21m1]

/-- Normalized hydrogen $2p_{+1}$ wavefunction
$\psi_{2,1,1}(x) = -(64\pi a_0^3)^{-1/2}((x_0 + i x_1)/a_0) e^{-\|x\|/(2a_0)}$. -/
def psi211 (a₀ : ℝ) (x : E3) : ℂ :=
  -((Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / a₀) *
    Complex.exp (-(‖x‖ / (2 * a₀) : ℂ))

theorem psi211_def (a₀ : ℝ) : psi211 a₀ = fun x : E3 ↦
    -((Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / a₀) *
      Complex.exp (-(‖x‖ / (2 * a₀) : ℂ)) := by
  ext x; rw [psi211]

@[simp]
theorem psi211_apply (a₀ : ℝ) (x : E3) : psi211 a₀ x =
    -((Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / a₀) *
      Complex.exp (-(‖x‖ / (2 * a₀) : ℂ)) := by
  rw [psi211]

private lemma complex_exp_neg_div_eq (r c : ℝ) :
    Complex.exp (-(r / c : ℂ)) = (Real.exp (-(r / c)) : ℂ) := by
  rw [← Complex.ofReal_div, ← Complex.ofReal_neg, Complex.ofReal_exp]

private lemma complex_exp_neg_div_two_eq (r c : ℝ) :
    Complex.exp (-((r : ℂ) / (2 * (c : ℂ)))) = (Real.exp (-(r / (2 * c))) : ℂ) := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_neg, Complex.ofReal_exp]

private lemma exp_half_mul_self (a₀ r : ℝ) :
    (Real.exp (-(r / (2 * a₀))) : ℂ) * (Real.exp (-(r / (2 * a₀))) : ℂ) =
      (Real.exp (-(r / a₀)) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

private lemma memLp_two_of_norm_sq_bound {f : E3 → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    {C : ℝ} {a : ℝ} (ha : 0 < a)
    (hbd : ∀ᵐ x : E3 ∂volume, ‖f x‖ ^ 2 ≤ C * (‖x‖ ^ 2 + 1) * Real.exp (-a * ‖x‖)) :
    MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hf_meas]
  have hint : Integrable (fun x : E3 ↦ C * (‖x‖ ^ 2 + 1) * Real.exp (-a * ‖x‖)) := by
    have h2 := (integrable_norm_pow_mul_exp_neg_mul 2 ha).const_mul C
    have h0 := (integrable_norm_pow_mul_exp_neg_mul 0 ha).const_mul C
    exact (h2.add h0).congr (ae_of_all _ fun x ↦ by
      dsimp only [Pi.add_apply]; simp only [pow_zero, one_mul]; ring)
  exact hint.mono' (hf_meas.norm.pow 2) (by
    filter_upwards [hbd] with x hx
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hx)

/-- The $1s$ wavefunction `psi100 a₀` lies in `L²(E3)` when `0 < a₀`. -/
theorem memLp_psi100 {a₀ : ℝ} (ha₀ : 0 < a₀) : MemLp (psi100 a₀) 2 volume := by
  have hmeas : AEStronglyMeasurable (psi100 a₀) volume := by
    rw [psi100_def]; fun_prop
  refine memLp_two_of_norm_sq_bound hmeas (C := (Real.sqrt (Real.pi * a₀ ^ 3))⁻¹ ^ 2)
    (a := 2 / a₀) (by positivity) (ae_of_all _ fun x ↦ ?_)
  rw [psi100_apply, complex_exp_neg_div_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
  have heq : Real.exp (2 * -(‖x‖ / a₀)) = Real.exp (-(2 / a₀) * ‖x‖) := by congr 1; ring
  rw [heq]
  have hnonneg : 0 ≤ (Real.sqrt (Real.pi * a₀ ^ 3))⁻¹ ^ 2 := sq_nonneg _
  have hexp : 0 ≤ Real.exp (-(2 / a₀) * ‖x‖) := (Real.exp_pos _).le
  calc (Real.sqrt (Real.pi * a₀ ^ 3))⁻¹ ^ 2 * Real.exp (-(2 / a₀) * ‖x‖)
      = (Real.sqrt (Real.pi * a₀ ^ 3))⁻¹ ^ 2 * 1 * Real.exp (-(2 / a₀) * ‖x‖) := by ring
    _ ≤ (Real.sqrt (Real.pi * a₀ ^ 3))⁻¹ ^ 2 * (‖x‖ ^ 2 + 1) *
          Real.exp (-(2 / a₀) * ‖x‖) := by
        gcongr; linarith [sq_nonneg ‖x‖]

/-- The $2s$ wavefunction `psi200 a₀` lies in `L²(E3)` when `0 < a₀`. -/
theorem memLp_psi200 {a₀ : ℝ} (ha₀ : 0 < a₀) : MemLp (psi200 a₀) 2 volume := by
  have hmeas : AEStronglyMeasurable (psi200 a₀) volume := by
    rw [psi200_def]; fun_prop
  let C : ℝ := (Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ ^ 2 * max 4 (1 / a₀ ^ 2) * 2
  refine memLp_two_of_norm_sq_bound hmeas (C := C) (a := 1 / a₀) (by positivity)
    (ae_of_all _ fun x ↦ ?_)
  rw [psi200_apply, complex_exp_neg_div_two_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
    ← Real.exp_nat_mul, Nat.cast_ofNat]
  have heq : Real.exp (2 * -(‖x‖ / (2 * a₀))) = Real.exp (-(1 / a₀) * ‖x‖) := by congr 1; ring
  rw [heq]
  have hsq : (2 - ‖x‖ / a₀) ^ 2 ≤ 2 * (4 + (1 / a₀ ^ 2) * ‖x‖ ^ 2) := by
    have h1 : (2 - ‖x‖ / a₀) ^ 2 + (2 + ‖x‖ / a₀) ^ 2 =
        2 * (4 + (1 / a₀ ^ 2) * ‖x‖ ^ 2) := by
      field_simp; ring
    linarith [sq_nonneg (2 + ‖x‖ / a₀)]
  have hmax : 4 + (1 / a₀ ^ 2) * ‖x‖ ^ 2 ≤ max 4 (1 / a₀ ^ 2) * (‖x‖ ^ 2 + 1) := by
    nlinarith [le_max_left (4 : ℝ) (1 / a₀ ^ 2), le_max_right (4 : ℝ) (1 / a₀ ^ 2),
      sq_nonneg ‖x‖]
  have hN : 0 ≤ (Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ ^ 2 := sq_nonneg _
  have hexp : 0 ≤ Real.exp (-(1 / a₀) * ‖x‖) := (Real.exp_pos _).le
  calc (Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ ^ 2 * (2 - ‖x‖ / a₀) ^ 2 *
        Real.exp (-(1 / a₀) * ‖x‖)
      ≤ (Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ ^ 2 *
          (2 * (max 4 (1 / a₀ ^ 2) * (‖x‖ ^ 2 + 1))) * Real.exp (-(1 / a₀) * ‖x‖) := by
        gcongr; exact hsq.trans (by linarith)
    _ = C * (‖x‖ ^ 2 + 1) * Real.exp (-(1 / a₀) * ‖x‖) := by dsimp [C]; ring

/-- The $2p_0$ wavefunction `psi210 a₀` lies in `L²(E3)` when `0 < a₀`. -/
theorem memLp_psi210 {a₀ : ℝ} (ha₀ : 0 < a₀) : MemLp (psi210 a₀) 2 volume := by
  have hmeas : AEStronglyMeasurable (psi210 a₀) volume := by
    rw [psi210_def]; fun_prop
  let C : ℝ := (Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ ^ 2 / a₀ ^ 2
  refine memLp_two_of_norm_sq_bound hmeas (C := C) (a := 1 / a₀) (by positivity)
    (ae_of_all _ fun x ↦ ?_)
  rw [psi210_apply, complex_exp_neg_div_two_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
    ← Real.exp_nat_mul, Nat.cast_ofNat]
  have heq : Real.exp (2 * -(‖x‖ / (2 * a₀))) = Real.exp (-(1 / a₀) * ‖x‖) := by congr 1; ring
  rw [heq]
  have hx2 : x 2 ^ 2 ≤ ‖x‖ ^ 2 := by
    have h : |x 2| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 2
    nlinarith [sq_abs (x 2), abs_nonneg (x 2)]
  have hN : 0 ≤ (Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ ^ 2 := sq_nonneg _
  have hexp : 0 ≤ Real.exp (-(1 / a₀) * ‖x‖) := (Real.exp_pos _).le
  calc (Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ ^ 2 * (x 2 / a₀) ^ 2 * Real.exp (-(1 / a₀) * ‖x‖)
      ≤ (Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ ^ 2 * (‖x‖ ^ 2 / a₀ ^ 2) *
          Real.exp (-(1 / a₀) * ‖x‖) := by
        gcongr; rw [div_pow]; exact div_le_div_of_nonneg_right hx2 (sq_nonneg _)
    _ = C * ‖x‖ ^ 2 * Real.exp (-(1 / a₀) * ‖x‖) := by dsimp [C]; ring
    _ ≤ C * (‖x‖ ^ 2 + 1) * Real.exp (-(1 / a₀) * ‖x‖) := by
        have hC : 0 ≤ C := by dsimp [C]; positivity
        gcongr; linarith

private lemma norm_xy_sq_le (x : E3) : ‖(x 0 : ℂ) - Complex.I * (x 1 : ℂ)‖ ^ 2 ≤ ‖x‖ ^ 2 ∧
    ‖(x 0 : ℂ) + Complex.I * (x 1 : ℂ)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hsum : x 0 ^ 2 + x 1 ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (x 2)]
  have h1 : ‖(x 0 : ℂ) - Complex.I * (x 1 : ℂ)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have h2 : ‖(x 0 : ℂ) + Complex.I * (x 1 : ℂ)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  exact ⟨h1 ▸ hsum, h2 ▸ hsum⟩

/-- The $2p_{-1}$ wavefunction `psi21m1 a₀` lies in `L²(E3)` when `0 < a₀`. -/
theorem memLp_psi21m1 {a₀ : ℝ} (ha₀ : 0 < a₀) : MemLp (psi21m1 a₀) 2 volume := by
  have hmeas : AEStronglyMeasurable (psi21m1 a₀) volume := by
    rw [psi21m1_def]; fun_prop
  let C : ℝ := (Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ ^ 2 / a₀ ^ 2
  refine memLp_two_of_norm_sq_bound hmeas (C := C) (a := 1 / a₀) (by positivity)
    (ae_of_all _ fun x ↦ ?_)
  rw [psi21m1_apply, complex_exp_neg_div_two_eq, ← Complex.ofReal_inv, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, div_pow,
    sq_abs, sq_abs, sq_abs, ← Real.exp_nat_mul, Nat.cast_ofNat]
  have heq : Real.exp (2 * -(‖x‖ / (2 * a₀))) = Real.exp (-(1 / a₀) * ‖x‖) := by congr 1; ring
  rw [heq]
  have hN : 0 ≤ (Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ ^ 2 := sq_nonneg _
  have hexp : 0 ≤ Real.exp (-(1 / a₀) * ‖x‖) := (Real.exp_pos _).le
  have hdiv : ‖(x 0 : ℂ) - Complex.I * (x 1 : ℂ)‖ ^ 2 / a₀ ^ 2 ≤ ‖x‖ ^ 2 / a₀ ^ 2 :=
    div_le_div_of_nonneg_right (norm_xy_sq_le x).1 (sq_nonneg _)
  calc (Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ ^ 2 *
          (‖(x 0 : ℂ) - Complex.I * (x 1 : ℂ)‖ ^ 2 / a₀ ^ 2) * Real.exp (-(1 / a₀) * ‖x‖)
      ≤ (Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ ^ 2 * (‖x‖ ^ 2 / a₀ ^ 2) *
          Real.exp (-(1 / a₀) * ‖x‖) := by
        gcongr
    _ = C * ‖x‖ ^ 2 * Real.exp (-(1 / a₀) * ‖x‖) := by dsimp [C]; ring
    _ ≤ C * (‖x‖ ^ 2 + 1) * Real.exp (-(1 / a₀) * ‖x‖) := by
        have hC : 0 ≤ C := by dsimp [C]; positivity
        gcongr; linarith

/-- The $2p_{+1}$ wavefunction `psi211 a₀` lies in `L²(E3)` when `0 < a₀`. -/
theorem memLp_psi211 {a₀ : ℝ} (ha₀ : 0 < a₀) : MemLp (psi211 a₀) 2 volume := by
  have hmeas : AEStronglyMeasurable (psi211 a₀) volume := by
    rw [psi211_def]; fun_prop
  let C : ℝ := (Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ ^ 2 / a₀ ^ 2
  refine memLp_two_of_norm_sq_bound hmeas (C := C) (a := 1 / a₀) (by positivity)
    (ae_of_all _ fun x ↦ ?_)
  rw [psi211_apply, complex_exp_neg_div_two_eq, ← Complex.ofReal_inv, norm_mul, norm_mul,
    norm_neg, Complex.norm_real, Complex.norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, div_pow,
    sq_abs, sq_abs, sq_abs, ← Real.exp_nat_mul, Nat.cast_ofNat]
  have heq : Real.exp (2 * -(‖x‖ / (2 * a₀))) = Real.exp (-(1 / a₀) * ‖x‖) := by congr 1; ring
  rw [heq]
  have hN : 0 ≤ (Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ ^ 2 := sq_nonneg _
  have hexp : 0 ≤ Real.exp (-(1 / a₀) * ‖x‖) := (Real.exp_pos _).le
  have hdiv : ‖(x 0 : ℂ) + Complex.I * (x 1 : ℂ)‖ ^ 2 / a₀ ^ 2 ≤ ‖x‖ ^ 2 / a₀ ^ 2 :=
    div_le_div_of_nonneg_right (norm_xy_sq_le x).2 (sq_nonneg _)
  calc (Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ ^ 2 *
          (‖(x 0 : ℂ) + Complex.I * (x 1 : ℂ)‖ ^ 2 / a₀ ^ 2) * Real.exp (-(1 / a₀) * ‖x‖)
      ≤ (Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ ^ 2 * (‖x‖ ^ 2 / a₀ ^ 2) *
          Real.exp (-(1 / a₀) * ‖x‖) := by
        gcongr
    _ = C * ‖x‖ ^ 2 * Real.exp (-(1 / a₀) * ‖x‖) := by dsimp [C]; ring
    _ ≤ C * (‖x‖ ^ 2 + 1) * Real.exp (-(1 / a₀) * ‖x‖) := by
        have hC : 0 ≤ C := by dsimp [C]; positivity
        gcongr; linarith

/-- $L^2(\mathbb{R}^3)$ element representing `psi100 a₀`. -/
def psi100Lp (a₀ : ℝ) (ha₀ : 0 < a₀) : Lp ℂ 2 (volume : Measure E3) :=
  (memLp_psi100 ha₀).toLp (psi100 a₀)

theorem psi100Lp_def (a₀ : ℝ) (ha₀ : 0 < a₀) :
    psi100Lp a₀ ha₀ = (memLp_psi100 ha₀).toLp (psi100 a₀) := by rw [psi100Lp]

/-- Almost-everywhere representative of `psi100Lp a₀ ha₀`. -/
theorem psi100Lp_coeFn (a₀ : ℝ) (ha₀ : 0 < a₀) :
    (psi100Lp a₀ ha₀ : E3 → ℂ) =ᵐ[volume] psi100 a₀ := by
  rw [psi100Lp_def]; exact (memLp_psi100 ha₀).coeFn_toLp

/-- $L^2(\mathbb{R}^3)$ element representing `psi200 a₀`. -/
def psi200Lp (a₀ : ℝ) (ha₀ : 0 < a₀) : Lp ℂ 2 (volume : Measure E3) :=
  (memLp_psi200 ha₀).toLp (psi200 a₀)

theorem psi200Lp_def (a₀ : ℝ) (ha₀ : 0 < a₀) :
    psi200Lp a₀ ha₀ = (memLp_psi200 ha₀).toLp (psi200 a₀) := by rw [psi200Lp]

/-- Almost-everywhere representative of `psi200Lp a₀ ha₀`. -/
theorem psi200Lp_coeFn (a₀ : ℝ) (ha₀ : 0 < a₀) :
    (psi200Lp a₀ ha₀ : E3 → ℂ) =ᵐ[volume] psi200 a₀ := by
  rw [psi200Lp_def]; exact (memLp_psi200 ha₀).coeFn_toLp

/-- $L^2(\mathbb{R}^3)$ element representing `psi210 a₀`. -/
def psi210Lp (a₀ : ℝ) (ha₀ : 0 < a₀) : Lp ℂ 2 (volume : Measure E3) :=
  (memLp_psi210 ha₀).toLp (psi210 a₀)

theorem psi210Lp_def (a₀ : ℝ) (ha₀ : 0 < a₀) :
    psi210Lp a₀ ha₀ = (memLp_psi210 ha₀).toLp (psi210 a₀) := by rw [psi210Lp]

/-- Almost-everywhere representative of `psi210Lp a₀ ha₀`. -/
theorem psi210Lp_coeFn (a₀ : ℝ) (ha₀ : 0 < a₀) :
    (psi210Lp a₀ ha₀ : E3 → ℂ) =ᵐ[volume] psi210 a₀ := by
  rw [psi210Lp_def]; exact (memLp_psi210 ha₀).coeFn_toLp

/-- $L^2(\mathbb{R}^3)$ element representing `psi21m1 a₀`. -/
def psi21m1Lp (a₀ : ℝ) (ha₀ : 0 < a₀) : Lp ℂ 2 (volume : Measure E3) :=
  (memLp_psi21m1 ha₀).toLp (psi21m1 a₀)

theorem psi21m1Lp_def (a₀ : ℝ) (ha₀ : 0 < a₀) :
    psi21m1Lp a₀ ha₀ = (memLp_psi21m1 ha₀).toLp (psi21m1 a₀) := by rw [psi21m1Lp]

/-- Almost-everywhere representative of `psi21m1Lp a₀ ha₀`. -/
theorem psi21m1Lp_coeFn (a₀ : ℝ) (ha₀ : 0 < a₀) :
    (psi21m1Lp a₀ ha₀ : E3 → ℂ) =ᵐ[volume] psi21m1 a₀ := by
  rw [psi21m1Lp_def]; exact (memLp_psi21m1 ha₀).coeFn_toLp

/-- $L^2(\mathbb{R}^3)$ element representing `psi211 a₀`. -/
def psi211Lp (a₀ : ℝ) (ha₀ : 0 < a₀) : Lp ℂ 2 (volume : Measure E3) :=
  (memLp_psi211 ha₀).toLp (psi211 a₀)

theorem psi211Lp_def (a₀ : ℝ) (ha₀ : 0 < a₀) :
    psi211Lp a₀ ha₀ = (memLp_psi211 ha₀).toLp (psi211 a₀) := by rw [psi211Lp]

/-- Almost-everywhere representative of `psi211Lp a₀ ha₀`. -/
theorem psi211Lp_coeFn (a₀ : ℝ) (ha₀ : 0 < a₀) :
    (psi211Lp a₀ ha₀ : E3 → ℂ) =ᵐ[volume] psi211 a₀ := by
  rw [psi211Lp_def]; exact (memLp_psi211 ha₀).coeFn_toLp

/-- The $1s$ state `psi100Lp a₀ ha₀` has unit $L^2$ norm. -/
theorem norm_psi100Lp {a₀ : ℝ} (ha₀ : 0 < a₀) : ‖psi100Lp a₀ ha₀‖ = 1 := by
  have hsq : ‖psi100Lp a₀ ha₀‖ ^ 2 = 1 := by
    rw [psi100Lp_def, norm_toLp_sq_eq_integral]
    have heq : (fun x : E3 ↦ ‖psi100 a₀ x‖ ^ 2) =
        fun x : E3 ↦ (Real.pi * a₀ ^ 3)⁻¹ * (‖x‖ ^ 0 * Real.exp (-(2 / a₀) * ‖x‖)) := by
      ext x
      rw [psi100_apply, complex_exp_neg_div_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
        Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, Nat.cast_ofNat, pow_zero, one_mul]
      congr 2; ring
    rw [heq, integral_const_mul, integral_norm_pow_mul_exp_neg_mul 0 (by positivity)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [div_pow]
    field_simp [hpi, ha₀.ne']
    ring
  nlinarith [norm_nonneg (psi100Lp a₀ ha₀)]

private lemma norm_psi200Lp {a₀ : ℝ} (ha₀ : 0 < a₀) : ‖psi200Lp a₀ ha₀‖ = 1 := by
  have hsq : ‖psi200Lp a₀ ha₀‖ ^ 2 = 1 := by
    rw [psi200Lp_def, norm_toLp_sq_eq_integral]
    have h0 := (integrable_norm_pow_mul_exp_neg_mul 0 (a := 1 / a₀) (by positivity)).const_mul
      (4 : ℝ)
    have h1 := (integrable_norm_pow_mul_exp_neg_mul 1 (a := 1 / a₀) (by positivity)).const_mul
      (-(4 / a₀))
    have h2 := (integrable_norm_pow_mul_exp_neg_mul 2 (a := 1 / a₀) (by positivity)).const_mul
      (1 / a₀ ^ 2)
    have h12 : Integrable (fun x : E3 ↦
        -(4 / a₀) * (‖x‖ ^ 1 * Real.exp (-(1 / a₀) * ‖x‖)) +
          (1 / a₀ ^ 2) * (‖x‖ ^ 2 * Real.exp (-(1 / a₀) * ‖x‖))) := h1.add h2
    have heq : (fun x : E3 ↦ ‖psi200 a₀ x‖ ^ 2) =
        fun x : E3 ↦ (32 * Real.pi * a₀ ^ 3)⁻¹ *
          (4 * (‖x‖ ^ 0 * Real.exp (-(1 / a₀) * ‖x‖)) +
           (-(4 / a₀) * (‖x‖ ^ 1 * Real.exp (-(1 / a₀) * ‖x‖)) +
            (1 / a₀ ^ 2) * (‖x‖ ^ 2 * Real.exp (-(1 / a₀) * ‖x‖)))) := by
      ext x
      rw [psi200_apply, complex_exp_neg_div_two_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
        inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, Nat.cast_ofNat]
      have hexp : Real.exp (2 * -(‖x‖ / (2 * a₀))) = Real.exp (-(1 / a₀) * ‖x‖) := by
        congr 1; ring
      rw [hexp]
      ring
    rw [heq, integral_const_mul, integral_add h0 h12, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_norm_pow_mul_exp_neg_mul 0 (by positivity),
      integral_norm_pow_mul_exp_neg_mul 1 (by positivity),
      integral_norm_pow_mul_exp_neg_mul 2 (by positivity)]
    norm_num [Nat.factorial]
    field_simp [Real.pi_ne_zero, ha₀.ne']
    ring
  nlinarith [norm_nonneg (psi200Lp a₀ ha₀)]

private lemma norm_psi210Lp {a₀ : ℝ} (ha₀ : 0 < a₀) : ‖psi210Lp a₀ ha₀‖ = 1 := by
  have hsq : ‖psi210Lp a₀ ha₀‖ ^ 2 = 1 := by
    rw [psi210Lp_def, norm_toLp_sq_eq_integral]
    have h2 := integrable_norm_pow_mul_exp_neg_mul 2 (a := 1 / a₀) (by positivity)
    have heq : (fun x : E3 ↦ ‖psi210 a₀ x‖ ^ 2) =
        fun x : E3 ↦ (32 * Real.pi * a₀ ^ 5)⁻¹ *
          (x 2 ^ 2 * Real.exp (-(1 / a₀) * ‖x‖)) := by
      ext x
      rw [psi210_apply, complex_exp_neg_div_two_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
        inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, Nat.cast_ofNat]
      have hexp : Real.exp (2 * -(‖x‖ / (2 * a₀))) = Real.exp (-(1 / a₀) * ‖x‖) := by
        congr 1; ring
      rw [hexp, div_pow]
      ring
    rw [heq, integral_const_mul,
      integral_coord_sq_mul_radial 2 (g := fun r ↦ Real.exp (-(1 / a₀) * r)) h2,
      integral_norm_pow_mul_exp_neg_mul 2 (by positivity)]
    norm_num [Nat.factorial]
    field_simp [Real.pi_ne_zero, ha₀.ne']
    ring
  nlinarith [norm_nonneg (psi210Lp a₀ ha₀)]

private lemma norm_psi21m1Lp {a₀ : ℝ} (ha₀ : 0 < a₀) : ‖psi21m1Lp a₀ ha₀‖ = 1 := by
  have hsq : ‖psi21m1Lp a₀ ha₀‖ ^ 2 = 1 := by
    rw [psi21m1Lp_def, norm_toLp_sq_eq_integral]
    have h2 := integrable_norm_pow_mul_exp_neg_mul 2 (a := 1 / a₀) (by positivity)
    have hsum : Integrable (fun x : E3 ↦ x 0 ^ 2 * Real.exp (-(1 / a₀) * ‖x‖)) :=
      integrable_coord_sq_smul_of_norm_sq 0 (g := fun r ↦ Real.exp (-(1 / a₀) * r)) h2
    have hsum1 : Integrable (fun x : E3 ↦ x 1 ^ 2 * Real.exp (-(1 / a₀) * ‖x‖)) :=
      integrable_coord_sq_smul_of_norm_sq 1 (g := fun r ↦ Real.exp (-(1 / a₀) * r)) h2
    have heq : (fun x : E3 ↦ ‖psi21m1 a₀ x‖ ^ 2) =
        fun x : E3 ↦ (64 * Real.pi * a₀ ^ 5)⁻¹ *
          (x 0 ^ 2 * Real.exp (-(1 / a₀) * ‖x‖) + x 1 ^ 2 * Real.exp (-(1 / a₀) * ‖x‖)) := by
      ext x
      rw [psi21m1_apply, complex_exp_neg_div_two_eq, ← Complex.ofReal_inv, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, div_pow,
        abs_inv, inv_pow, sq_abs, Real.sq_sqrt (by positivity), sq_abs, sq_abs,
        ← Real.exp_nat_mul, Nat.cast_ofNat]
      have hexp : Real.exp (2 * -(‖x‖ / (2 * a₀))) = Real.exp (-(1 / a₀) * ‖x‖) := by
        congr 1; ring
      have hxy : ‖(x 0 : ℂ) - Complex.I * (x 1 : ℂ)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      rw [hexp, hxy]
      ring
    rw [heq, integral_const_mul, integral_add hsum hsum1,
      integral_coord_sq_mul_radial 0 (g := fun r ↦ Real.exp (-(1 / a₀) * r)) h2,
      integral_coord_sq_mul_radial 1 (g := fun r ↦ Real.exp (-(1 / a₀) * r)) h2,
      integral_norm_pow_mul_exp_neg_mul 2 (by positivity)]
    norm_num [Nat.factorial]
    field_simp [Real.pi_ne_zero, ha₀.ne']
    ring
  nlinarith [norm_nonneg (psi21m1Lp a₀ ha₀)]

private lemma norm_psi211Lp {a₀ : ℝ} (ha₀ : 0 < a₀) : ‖psi211Lp a₀ ha₀‖ = 1 := by
  have hsq : ‖psi211Lp a₀ ha₀‖ ^ 2 = 1 := by
    rw [psi211Lp_def, norm_toLp_sq_eq_integral]
    have h2 := integrable_norm_pow_mul_exp_neg_mul 2 (a := 1 / a₀) (by positivity)
    have hsum : Integrable (fun x : E3 ↦ x 0 ^ 2 * Real.exp (-(1 / a₀) * ‖x‖)) :=
      integrable_coord_sq_smul_of_norm_sq 0 (g := fun r ↦ Real.exp (-(1 / a₀) * r)) h2
    have hsum1 : Integrable (fun x : E3 ↦ x 1 ^ 2 * Real.exp (-(1 / a₀) * ‖x‖)) :=
      integrable_coord_sq_smul_of_norm_sq 1 (g := fun r ↦ Real.exp (-(1 / a₀) * r)) h2
    have heq : (fun x : E3 ↦ ‖psi211 a₀ x‖ ^ 2) =
        fun x : E3 ↦ (64 * Real.pi * a₀ ^ 5)⁻¹ *
          (x 0 ^ 2 * Real.exp (-(1 / a₀) * ‖x‖) + x 1 ^ 2 * Real.exp (-(1 / a₀) * ‖x‖)) := by
      ext x
      rw [psi211_apply, complex_exp_neg_div_two_eq, ← Complex.ofReal_inv, norm_mul, norm_mul,
        norm_neg, Complex.norm_real, Complex.norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, div_pow,
        abs_inv, inv_pow, sq_abs, Real.sq_sqrt (by positivity), sq_abs, sq_abs,
        ← Real.exp_nat_mul, Nat.cast_ofNat]
      have hexp : Real.exp (2 * -(‖x‖ / (2 * a₀))) = Real.exp (-(1 / a₀) * ‖x‖) := by
        congr 1; ring
      have hxy : ‖(x 0 : ℂ) + Complex.I * (x 1 : ℂ)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      rw [hexp, hxy]
      ring
    rw [heq, integral_const_mul, integral_add hsum hsum1,
      integral_coord_sq_mul_radial 0 (g := fun r ↦ Real.exp (-(1 / a₀) * r)) h2,
      integral_coord_sq_mul_radial 1 (g := fun r ↦ Real.exp (-(1 / a₀) * r)) h2,
      integral_norm_pow_mul_exp_neg_mul 2 (by positivity)]
    norm_num [Nat.factorial]
    field_simp [Real.pi_ne_zero, ha₀.ne']
    ring
  nlinarith [norm_nonneg (psi211Lp a₀ ha₀)]

private lemma integrable_coord_mul_norm_pow_exp {a : ℝ} (ha : 0 < a) (j : Fin 3) (k : ℕ) :
    Integrable (fun x : E3 ↦ (x j : ℂ) * ((‖x‖ ^ k * Real.exp (-a * ‖x‖) : ℝ) : ℂ)) := by
  have hmeas : AEStronglyMeasurable
      (fun x : E3 ↦ (x j : ℂ) * ((‖x‖ ^ k * Real.exp (-a * ‖x‖) : ℝ) : ℂ)) volume := by
    fun_prop
  refine (integrable_norm_pow_mul_exp_neg_mul (k + 1) ha).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hj : |x j| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) k) (Real.exp_pos _).le), pow_succ']
  nlinarith [mul_nonneg (pow_nonneg (norm_nonneg x) k) (Real.exp_pos (-a * ‖x‖)).le]

private lemma integrable_coord_mul_psi200_rad {a₀ : ℝ} (ha₀ : 0 < a₀) (j : Fin 3) (C : ℂ) :
    Integrable (fun x : E3 ↦
      (x j : ℂ) * (C * ((2 - ‖x‖ / a₀ : ℝ) : ℂ) * (Real.exp (-(‖x‖ / a₀)) : ℂ))) := by
  have h0 := (integrable_coord_mul_norm_pow_exp (a := 1 / a₀) (by positivity) j 0).const_mul
    (2 * C)
  have h1 := (integrable_coord_mul_norm_pow_exp (a := 1 / a₀) (by positivity) j 1).const_mul
    (C / (a₀ : ℂ))
  refine (h0.sub h1).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [show -(‖x‖ / a₀) = -(1 / a₀) * ‖x‖ by ring]
  push_cast
  ring

private lemma integrable_coord_mul_coord_mul_exp {a : ℝ} (ha : 0 < a) (i j : Fin 3) :
    Integrable (fun x : E3 ↦ (x i : ℂ) * (x j : ℂ) * (Real.exp (-a * ‖x‖) : ℂ)) := by
  have hmeas : AEStronglyMeasurable
      (fun x : E3 ↦ (x i : ℂ) * (x j : ℂ) * (Real.exp (-a * ‖x‖) : ℂ)) volume := by
    fun_prop
  refine (integrable_norm_pow_mul_exp_neg_mul 2 ha).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hij : |x i| * |x j| ≤ ‖x‖ ^ 2 := by
    nlinarith [abs_nonneg (x i), abs_nonneg (x j), norm_nonneg x]
  exact mul_le_mul_of_nonneg_right hij (Real.exp_pos _).le

private lemma integrable_const_mul_coord_mul_coord_mul_exp_div {a₀ : ℝ} (ha₀ : 0 < a₀)
    (C : ℂ) (i j : Fin 3) :
    Integrable (fun x : E3 ↦
      C * ((x i : ℂ) * (x j : ℂ) * (Real.exp (-(‖x‖ / a₀)) : ℂ))) := by
  refine ((integrable_coord_mul_coord_mul_exp (a := 1 / a₀) (by positivity) i j).const_mul
    C).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [show -(‖x‖ / a₀) = -(1 / a₀) * ‖x‖ by ring]

/-- The $n = 2$ hydrogen basis `(ψ₂₀₀, ψ₂,₁,-1, ψ₂,₁,0, ψ₂,₁,1)` is orthonormal in
`Lp ℂ 2 volume`. -/
theorem orthonormal_n2Basis {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Orthonormal ℂ ![psi200Lp a₀ ha₀, psi21m1Lp a₀ ha₀, psi210Lp a₀ ha₀, psi211Lp a₀ ha₀] := by
  simp only [orthonormal_vecCons_iff, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.forall_iff, Orthonormal.of_isEmpty, and_true]
  refine ⟨norm_psi200Lp ha₀, ⟨?_, ?_, ?_⟩, norm_psi21m1Lp ha₀, ⟨?_, ?_⟩,
    norm_psi210Lp ha₀, ?_, norm_psi211Lp ha₀⟩
  · -- ⟪psi200Lp, psi21m1Lp⟫ = 0
    rw [psi200Lp_def, psi21m1Lp_def, inner_toLp_eq_integral]
    let C : ℂ := ((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) *
      ((Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * (a₀ : ℂ)⁻¹
    let g : ℝ → ℂ := fun r ↦ C * ((2 - r / a₀ : ℝ) : ℂ) * (Real.exp (-(r / a₀)) : ℂ)
    have h0 : Integrable (fun x : E3 ↦ (x 0 : ℂ) * g ‖x‖) :=
      integrable_coord_mul_psi200_rad ha₀ 0 C
    have h1 : Integrable (fun x : E3 ↦ Complex.I * ((x 1 : ℂ) * g ‖x‖)) :=
      (integrable_coord_mul_psi200_rad ha₀ 1 C).const_mul Complex.I
    have heq : (fun x : E3 ↦ starRingEnd ℂ (psi200 a₀ x) * psi21m1 a₀ x) =
        fun x : E3 ↦ (x 0 : ℂ) * g ‖x‖ - Complex.I * ((x 1 : ℂ) * g ‖x‖) := by
      ext x
      rw [psi200_apply, psi21m1_apply, complex_exp_neg_div_two_eq]
      simp only [map_mul, map_inv₀, Complex.conj_ofReal]
      dsimp only [g, C]
      have hmul : (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) * (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) =
          (Real.exp (-(‖x‖ / a₀)) : ℂ) := exp_half_mul_self a₀ ‖x‖
      calc _ = ((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) *
            ((Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * (a₀ : ℂ)⁻¹ *
            ((2 - ‖x‖ / a₀ : ℝ) : ℂ) *
            ((Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) * (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ)) *
            ((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) := by ring
        _ = _ := by rw [hmul]; ring
    rw [heq, integral_sub h0 h1, integral_const_mul,
      integral_coord_mul_radial_complex 0 g, integral_coord_mul_radial_complex 1 g]
    ring
  · -- ⟪psi200Lp, psi210Lp⟫ = 0
    rw [psi200Lp_def, psi210Lp_def, inner_toLp_eq_integral]
    let C : ℂ := ((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) *
      ((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * (a₀ : ℂ)⁻¹
    let g : ℝ → ℂ := fun r ↦ C * ((2 - r / a₀ : ℝ) : ℂ) * (Real.exp (-(r / a₀)) : ℂ)
    have heq : (fun x : E3 ↦ starRingEnd ℂ (psi200 a₀ x) * psi210 a₀ x) =
        fun x : E3 ↦ (x 2 : ℂ) * g ‖x‖ := by
      ext x
      rw [psi200_apply, psi210_apply, complex_exp_neg_div_two_eq]
      simp only [map_mul, map_inv₀, Complex.conj_ofReal]
      dsimp only [g, C]
      have hmul : (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) * (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) =
          (Real.exp (-(‖x‖ / a₀)) : ℂ) := exp_half_mul_self a₀ ‖x‖
      calc _ = ((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) *
            ((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * (a₀ : ℂ)⁻¹ *
            ((2 - ‖x‖ / a₀ : ℝ) : ℂ) *
            ((Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) * (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ)) *
            (x 2 : ℂ) := by push_cast; ring
        _ = _ := by rw [hmul]; ring
    rw [heq, integral_coord_mul_radial_complex 2 g]
  · -- ⟪psi200Lp, psi211Lp⟫ = 0
    rw [psi200Lp_def, psi211Lp_def, inner_toLp_eq_integral]
    let C : ℂ := -(((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) *
      ((Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * (a₀ : ℂ)⁻¹)
    let g : ℝ → ℂ := fun r ↦ C * ((2 - r / a₀ : ℝ) : ℂ) * (Real.exp (-(r / a₀)) : ℂ)
    have h0 : Integrable (fun x : E3 ↦ (x 0 : ℂ) * g ‖x‖) :=
      integrable_coord_mul_psi200_rad ha₀ 0 C
    have h1 : Integrable (fun x : E3 ↦ Complex.I * ((x 1 : ℂ) * g ‖x‖)) :=
      (integrable_coord_mul_psi200_rad ha₀ 1 C).const_mul Complex.I
    have heq : (fun x : E3 ↦ starRingEnd ℂ (psi200 a₀ x) * psi211 a₀ x) =
        fun x : E3 ↦ (x 0 : ℂ) * g ‖x‖ + Complex.I * ((x 1 : ℂ) * g ‖x‖) := by
      ext x
      rw [psi200_apply, psi211_apply, complex_exp_neg_div_two_eq]
      simp only [map_mul, map_inv₀, Complex.conj_ofReal]
      dsimp only [g, C]
      have hmul : (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) * (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) =
          (Real.exp (-(‖x‖ / a₀)) : ℂ) := exp_half_mul_self a₀ ‖x‖
      calc _ = -(((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) *
            ((Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * (a₀ : ℂ)⁻¹) *
            ((2 - ‖x‖ / a₀ : ℝ) : ℂ) *
            ((Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) * (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ)) *
            ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) := by ring
        _ = _ := by rw [hmul]; ring
    rw [heq, integral_add h0 h1, integral_const_mul,
      integral_coord_mul_radial_complex 0 g, integral_coord_mul_radial_complex 1 g]
    ring
  · -- ⟪psi21m1Lp, psi210Lp⟫ = 0
    rw [psi21m1Lp_def, psi210Lp_def, inner_toLp_eq_integral]
    let C : ℂ := ((Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) *
      ((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * (a₀ : ℂ)⁻¹ ^ 2
    have h02 := integrable_const_mul_coord_mul_coord_mul_exp_div ha₀ C 0 2
    have h12 := integrable_const_mul_coord_mul_coord_mul_exp_div ha₀ (Complex.I * C) 1 2
    have heq : (fun x : E3 ↦ starRingEnd ℂ (psi21m1 a₀ x) * psi210 a₀ x) =
        fun x : E3 ↦ C * ((x 0 : ℂ) * (x 2 : ℂ) * (Real.exp (-(‖x‖ / a₀)) : ℂ)) +
          (Complex.I * C) * ((x 1 : ℂ) * (x 2 : ℂ) * (Real.exp (-(‖x‖ / a₀)) : ℂ)) := by
      ext x
      rw [psi21m1_apply, psi210_apply, complex_exp_neg_div_two_eq]
      simp only [map_mul, map_div₀, map_sub, map_inv₀, Complex.conj_ofReal, Complex.conj_I]
      dsimp only [C]
      have hmul : (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) * (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) =
          (Real.exp (-(‖x‖ / a₀)) : ℂ) := exp_half_mul_self a₀ ‖x‖
      calc _ = ((Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) *
            ((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * (a₀ : ℂ)⁻¹ ^ 2 *
            ((Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) * (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ)) *
            (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) * (x 2 : ℂ)) := by push_cast; ring
        _ = _ := by rw [hmul]; ring
    rw [heq, integral_add h02 h12, integral_const_mul, integral_const_mul,
      integral_coord_mul_coord_of_ne_mul_radial_complex (by decide : (0 : Fin 3) ≠ 2)
        (fun r ↦ (Real.exp (-(r / a₀)) : ℂ)),
      integral_coord_mul_coord_of_ne_mul_radial_complex (by decide : (1 : Fin 3) ≠ 2)
        (fun r ↦ (Real.exp (-(r / a₀)) : ℂ))]
    ring
  · -- ⟪psi21m1Lp, psi211Lp⟫ = 0
    rw [psi21m1Lp_def, psi211Lp_def, inner_toLp_eq_integral]
    let C : ℂ := -(((Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) ^ 2 * (a₀ : ℂ)⁻¹ ^ 2)
    let g : ℝ → ℂ := fun r ↦ C * (Real.exp (-(r / a₀)) : ℂ)
    have h00 : Integrable (fun x : E3 ↦ (x 0 : ℂ) ^ 2 * g ‖x‖) := by
      refine (integrable_const_mul_coord_mul_coord_mul_exp_div ha₀ C 0 0).congr
        (ae_of_all _ fun x ↦ ?_)
      dsimp only [g]; ring
    have h11 : Integrable (fun x : E3 ↦ (x 1 : ℂ) ^ 2 * g ‖x‖) := by
      refine (integrable_const_mul_coord_mul_coord_mul_exp_div ha₀ C 1 1).congr
        (ae_of_all _ fun x ↦ ?_)
      dsimp only [g]; ring
    have hdiff : Integrable (fun x : E3 ↦ (x 0 : ℂ) ^ 2 * g ‖x‖ - (x 1 : ℂ) ^ 2 * g ‖x‖) :=
      h00.sub h11
    have h01 := integrable_const_mul_coord_mul_coord_mul_exp_div ha₀ (2 * Complex.I * C) 0 1
    have hrad : Integrable (fun x : E3 ↦ (‖x‖ ^ 2 : ℂ) * g ‖x‖) := by
      have hr := (Complex.ofRealCLM.integrable_comp
        (integrable_norm_pow_mul_exp_neg_mul 2 (a := 1 / a₀) (by positivity))).const_mul C
      refine hr.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [Complex.ofRealCLM_apply, g]
      rw [show -(‖x‖ / a₀) = -(1 / a₀) * ‖x‖ by ring]
      push_cast
      ring
    have heq : (fun x : E3 ↦ starRingEnd ℂ (psi21m1 a₀ x) * psi211 a₀ x) =
        fun x : E3 ↦ ((x 0 : ℂ) ^ 2 * g ‖x‖ - (x 1 : ℂ) ^ 2 * g ‖x‖) +
          (2 * Complex.I * C) * ((x 0 : ℂ) * (x 1 : ℂ) * (Real.exp (-(‖x‖ / a₀)) : ℂ)) := by
      ext x
      rw [psi21m1_apply, psi211_apply, complex_exp_neg_div_two_eq]
      simp only [map_mul, map_div₀, map_sub, map_inv₀, Complex.conj_ofReal, Complex.conj_I]
      dsimp only [g, C]
      have hmul : (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) * (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) =
          (Real.exp (-(‖x‖ / a₀)) : ℂ) := exp_half_mul_self a₀ ‖x‖
      calc _ = -(((Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) ^ 2 * (a₀ : ℂ)⁻¹ ^ 2) *
            ((Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) * (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ)) *
            ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ 2 := by ring
        _ = _ := by rw [hmul, add_sq, mul_pow, Complex.I_sq]; ring
    rw [heq, integral_add hdiff h01, integral_sub h00 h11,
      integral_coord_sq_mul_radial_complex 0 hrad,
      integral_coord_sq_mul_radial_complex 1 hrad, sub_self, zero_add, integral_const_mul,
      integral_coord_mul_coord_of_ne_mul_radial_complex (by decide : (0 : Fin 3) ≠ 1)
        (fun r ↦ (Real.exp (-(r / a₀)) : ℂ)),
      mul_zero]
  · -- ⟪psi210Lp, psi211Lp⟫ = 0
    rw [psi210Lp_def, psi211Lp_def, inner_toLp_eq_integral]
    let C : ℂ := -(((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) *
      ((Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * (a₀ : ℂ)⁻¹ ^ 2)
    have h20 := integrable_const_mul_coord_mul_coord_mul_exp_div ha₀ C 2 0
    have h21 := integrable_const_mul_coord_mul_coord_mul_exp_div ha₀ (Complex.I * C) 2 1
    have heq : (fun x : E3 ↦ starRingEnd ℂ (psi210 a₀ x) * psi211 a₀ x) =
        fun x : E3 ↦ C * ((x 2 : ℂ) * (x 0 : ℂ) * (Real.exp (-(‖x‖ / a₀)) : ℂ)) +
          (Complex.I * C) * ((x 2 : ℂ) * (x 1 : ℂ) * (Real.exp (-(‖x‖ / a₀)) : ℂ)) := by
      ext x
      rw [psi210_apply, psi211_apply, complex_exp_neg_div_two_eq]
      simp only [map_mul, map_inv₀, Complex.conj_ofReal]
      dsimp only [C]
      have hmul : (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) * (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) =
          (Real.exp (-(‖x‖ / a₀)) : ℂ) := exp_half_mul_self a₀ ‖x‖
      calc _ = -(((Real.sqrt (32 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) *
            ((Real.sqrt (64 * Real.pi * a₀ ^ 3))⁻¹ : ℂ) * (a₀ : ℂ)⁻¹ ^ 2) *
            ((Real.exp (-(‖x‖ / (2 * a₀))) : ℂ) * (Real.exp (-(‖x‖ / (2 * a₀))) : ℂ)) *
            ((x 2 : ℂ) * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ))) := by push_cast; ring
        _ = _ := by rw [hmul]; ring
    rw [heq, integral_add h20 h21, integral_const_mul, integral_const_mul,
      integral_coord_mul_coord_of_ne_mul_radial_complex (by decide : (2 : Fin 3) ≠ 0)
        (fun r ↦ (Real.exp (-(r / a₀)) : ℂ)),
      integral_coord_mul_coord_of_ne_mul_radial_complex (by decide : (2 : Fin 3) ≠ 1)
        (fun r ↦ (Real.exp (-(r / a₀)) : ℂ))]
    ring

end Papers.arxiv_2505_12985
