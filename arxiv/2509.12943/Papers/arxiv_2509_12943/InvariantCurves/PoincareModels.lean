module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayanho Biswas, Soumitro Banerjee, Viktor
   Avrutin, Iryna Sushko, "Doubling bifurcations of invariant closed curves in 3D maps",
   arXiv:2509.12943 (v1), https://arxiv.org/abs/2509.12943v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DiscreteStability.Basic
public import PaperLib.Topology.Covering.DoubleCover
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Geometry.Euclidean.Circle

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Invariant Closed Curves, Loop Doubling, and Second Poincaré Section Models

Formalization of the definitions of invariant closed curves (`IsInvariantClosedCurve`), loop-doubled
pairs (`IsLoopDoubledPair`), and the explicit $C^\infty$ 3D model pair (`poincareLoopModel`,
`poincareMobiusModel`) proving indistinguishability on the transverse second Poincaré section
while distinguishing cylindrical loop doubling from connected Möbius length doubling.

## Main declarations

* `Sphere1`, `Sphere0`, `IsInvariantClosedCurve`, `IsLoopDoubledPair`,
  `IsLoopDoubledPair.mapsTo_union`, `unitAddCircleEquivSphere2`, `radialCutoff`.
* `poincareLoopModel`, `poincareMobiusModel`, `contDiff_poincareLoopModel`,
  `contDiff_poincareMobiusModel`, `poincareSectionReturn`,
  `poincareLoopModel_iterate_three_eq_poincareMobiusModel`, `poincareSectionReturn_eventuallyEq`,
  `jacobianMatrix_poincareSectionReturn_eq`, `poincareLoopModel_isLoopDoubledPair`,
  `mobiusCurveMap`, `poincareMobiusModel_isInvariantClosedCurve`, `radialSphereProj`,
  `poincareMobiusModel_isDoubleCover`, `secondPoincareSection_indistinguishability`.

## Source correspondence

- Specification file: `main.tex`.
- Section 1 & Section 2.1: `IsInvariantClosedCurve`,
  `IsLoopDoubledPair`, `poincareLoopModel`, `poincareMobiusModel`,
  `secondPoincareSection_indistinguishability`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_12943

open Dynamics Function Matrix Metric Set Topology
open scoped ComplexConjugate InnerProductSpace

/-- The unit circle $S^1 \subset \mathbb{R}^2$. -/
abbrev Sphere1 : Type := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The $0$-sphere $S^0 \subset \mathbb{R}^1$. -/
abbrev Sphere0 : Type := sphere (0 : EuclideanSpace ℝ (Fin 1)) 1

/-! ### Section 1: Invariant closed curves, loop doubling, and 2nd Poincaré section -/

section InvariantClosedCurves

/-- An **invariant closed curve (ICC)** for a 3D map `f : (Fin 3 → ℝ) → (Fin 3 → ℝ)` is a
subset `Γ ⊆ ℝ³` homeomorphic to `UnitAddCircle` (`AddCircle (1 : ℝ)`) with `f '' Γ = Γ`. -/
def IsInvariantClosedCurve (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (Γ : Set (Fin 3 → ℝ)) : Prop :=
  Nonempty (UnitAddCircle ≃ₜ Γ) ∧ f '' Γ = Γ

/-- Definitional unfolding of `IsInvariantClosedCurve`. -/
lemma isInvariantClosedCurve_def (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (Γ : Set (Fin 3 → ℝ)) :
    IsInvariantClosedCurve f Γ = (Nonempty (UnitAddCircle ≃ₜ Γ) ∧ f '' Γ = Γ) := rfl

/-- Characterization of `IsInvariantClosedCurve`. -/
@[simp, grind =] lemma isInvariantClosedCurve_iff (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (Γ : Set (Fin 3 → ℝ)) :
    IsInvariantClosedCurve f Γ ↔ Nonempty (UnitAddCircle ≃ₜ Γ) ∧ f '' Γ = Γ := Iff.rfl

/-- A **loop-doubled pair** for `f` consists of two disjoint invariant closed curves `Γ₀`, `Γ₁`
for `f^[2]` that are swapped by `f` (`f '' Γ₀ = Γ₁` and `f '' Γ₁ = Γ₀`). -/
def IsLoopDoubledPair (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (Γ₀ Γ₁ : Set (Fin 3 → ℝ)) : Prop :=
  Disjoint Γ₀ Γ₁ ∧ IsInvariantClosedCurve (f^[2]) Γ₀ ∧ IsInvariantClosedCurve (f^[2]) Γ₁ ∧
    f '' Γ₀ = Γ₁ ∧ f '' Γ₁ = Γ₀

/-- Definitional unfolding of `IsLoopDoubledPair`. -/
lemma isLoopDoubledPair_def (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (Γ₀ Γ₁ : Set (Fin 3 → ℝ)) :
    IsLoopDoubledPair f Γ₀ Γ₁ = (Disjoint Γ₀ Γ₁ ∧ IsInvariantClosedCurve (f^[2]) Γ₀ ∧
      IsInvariantClosedCurve (f^[2]) Γ₁ ∧ f '' Γ₀ = Γ₁ ∧ f '' Γ₁ = Γ₀) := rfl

/-- Characterization of `IsLoopDoubledPair`. -/
@[simp, grind =] lemma isLoopDoubledPair_iff (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (Γ₀ Γ₁ : Set (Fin 3 → ℝ)) :
    IsLoopDoubledPair f Γ₀ Γ₁ ↔ Disjoint Γ₀ Γ₁ ∧ IsInvariantClosedCurve (f^[2]) Γ₀ ∧
      IsInvariantClosedCurve (f^[2]) Γ₁ ∧ f '' Γ₀ = Γ₁ ∧ f '' Γ₁ = Γ₀ := Iff.rfl

/-- The union `Γ₀ ∪ Γ₁` of a loop-doubled pair is setwise invariant under `f`. -/
theorem IsLoopDoubledPair.mapsTo_union {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {Γ₀ Γ₁ : Set (Fin 3 → ℝ)} (h : IsLoopDoubledPair f Γ₀ Γ₁) :
    f '' (Γ₀ ∪ Γ₁) = Γ₀ ∪ Γ₁ := by
  rw [image_union, h.2.2.2.1, h.2.2.2.2, union_comm]

/-- Canonical homeomorphism between `UnitAddCircle` and `Sphere1`. -/
noncomputable def unitAddCircleEquivSphere2 : UnitAddCircle ≃ₜ Sphere1 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm

/-- Definitional unfolding of `unitAddCircleEquivSphere2`. -/
lemma unitAddCircleEquivSphere2_def : unitAddCircleEquivSphere2 =
    (AddCircle.homeomorphCircle one_ne_zero).trans
      TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm := rfl

/-- Evaluation of `unitAddCircleEquivSphere2` on real representatives gives
`(cos(2πt), sin(2πt))`. -/
@[simp] lemma unitAddCircleEquivSphere2_coe (t : ℝ) :
    (unitAddCircleEquivSphere2 (t : UnitAddCircle) : EuclideanSpace ℝ (Fin 2)) =
      !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] := by
  rw [unitAddCircleEquivSphere2_def, Homeomorph.trans_apply, AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk, TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_symm_exp,
    div_one]

/-- Smooth radial cutoff vanishing for `x² + y² ≤ 1/4` and equal to `1` for `1/2 ≤ x² + y²`. -/
noncomputable def radialCutoff (x y : ℝ) : ℝ := Real.smoothTransition (4 * (x ^ 2 + y ^ 2) - 1)

/-- Definitional unfolding of `radialCutoff`. -/
lemma radialCutoff_def (x y : ℝ) :
    radialCutoff x y = Real.smoothTransition (4 * (x ^ 2 + y ^ 2) - 1) := rfl

private lemma radialCutoff_eq_zero {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1 / 4) : radialCutoff x y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma radialCutoff_eq_one {x y : ℝ} (h : 1 / 2 ≤ x ^ 2 + y ^ 2) : radialCutoff x y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private noncomputable def unitComplex (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩

private lemma unitComplex_add (α β : ℝ) :
    unitComplex (α + β) = unitComplex α * unitComplex β := by
  apply Complex.ext
  · simp [unitComplex, Real.cos_add]
  · simp [unitComplex, Real.sin_add]; ring

private lemma unitComplex_mul_star (θ : ℝ) : unitComplex θ * star (unitComplex θ) = 1 := by
  apply Complex.ext
  · simp [unitComplex, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  · simp [unitComplex, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

private lemma polar_sq_sum (r θ : ℝ) : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
  calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
        r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Smooth $2\pi/3$ planar rotation factor $e^{i 2\pi / 3} \in \mathbb{C}$. -/
noncomputable def rotThird : ℂ := (-1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I

/-- Smooth $\pi/3$ planar rotation factor $e^{i \pi / 3} \in \mathbb{C}$. -/
noncomputable def rotSixth : ℂ := (1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I

private lemma rotSixth_eq_unit : rotSixth = unitComplex (Real.pi / 3) := by
  apply Complex.ext <;> simp [rotSixth, unitComplex, Real.cos_pi_div_three, Real.sin_pi_div_three]

private lemma rotSixth_sq : rotSixth ^ 2 = rotThird := by
  apply Complex.ext
  · simp [rotSixth, rotThird, sq]; ring_nf; norm_num
  · simp [rotSixth, rotThird, sq]; ring

private lemma rotSixth_cube : rotSixth ^ 3 = -1 := by
  have h : rotSixth ^ 3 = rotSixth * rotSixth ^ 2 := by ring
  rw [h, rotSixth_sq]; apply Complex.ext
  · simp [rotSixth, rotThird]; ring_nf; norm_num
  · simp [rotSixth, rotThird]; ring

private lemma rotThird_cube : rotThird ^ 3 = 1 := by
  rw [← rotSixth_sq, show (rotSixth ^ 2) ^ 3 = (rotSixth ^ 3) ^ 2 by ring, rotSixth_cube]; norm_num

private lemma rotSixth_mul_star : rotSixth * star rotSixth = 1 := by
  rw [rotSixth_eq_unit]; exact unitComplex_mul_star _

private lemma rotThird_mul_star : rotThird * star rotThird = 1 := by
  rw [← rotSixth_sq, star_pow, ← mul_pow, rotSixth_mul_star, one_pow]

/-- Normalized complex azimuth `(x + i y) / √(x² + y²)` away from the origin, and `0` at `(0, 0)`.
-/
noncomputable def complexUnitAzimuth (x y : ℝ) : ℂ :=
  if x ^ 2 + y ^ 2 = 0 then 0
  else ((x : ℂ) + (y : ℂ) * Complex.I) / (Real.sqrt (x ^ 2 + y ^ 2) : ℂ)

/-- Cylindrical 3D model map `poincareLoopModel μ` exhibiting loop doubling for `μ > 0` while
sharing the identical transverse 2nd Poincaré section return map with `poincareMobiusModel μ`. -/
noncomputable def poincareLoopModel (μ : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let x := p 0; let y := p 1; let z := p 2; let χ := radialCutoff x y
  let xy' : ℂ := ((χ * (1 - (Real.sqrt (x ^ 2 + y ^ 2) - 1) / 2) : ℝ) : ℂ) *
    rotThird * complexUnitAzimuth x y
  ![xy'.re, xy'.im, χ * (-(1 + μ) * z + z ^ 3)]

/-- Definitional unfolding of `poincareLoopModel`. -/
lemma poincareLoopModel_def (μ : ℝ) (p : Fin 3 → ℝ) : poincareLoopModel μ p =
    (let x := p 0; let y := p 1; let z := p 2; let χ := radialCutoff x y
     let xy' : ℂ := ((χ * (1 - (Real.sqrt (x ^ 2 + y ^ 2) - 1) / 2) : ℝ) : ℂ) *
       rotThird * complexUnitAzimuth x y
     ![xy'.re, xy'.im, χ * (-(1 + μ) * z + z ^ 3)]) := rfl

/-- Complex normal-twist coupling operator for `poincareMobiusModel`. -/
noncomputable def mobiusTwistPhi (μ : ℝ) (q w : ℂ) : ℂ :=
  rotSixth * ((((3 / 2 + μ) / 2 : ℝ) : ℂ) * w + (((1 / 2 + μ) / 2 : ℝ) : ℂ) * q * star w -
    (1 / 8 : ℂ) * (star q * w ^ 3 + 3 * (w * star w) * w +
      3 * q * (w * star w) * star w + q ^ 2 * star w ^ 3))

/-- Definitional unfolding of `mobiusTwistPhi`. -/
lemma mobiusTwistPhi_def (μ : ℝ) (q w : ℂ) : mobiusTwistPhi μ q w =
    rotSixth * ((((3 / 2 + μ) / 2 : ℝ) : ℂ) * w + (((1 / 2 + μ) / 2 : ℝ) : ℂ) * q * star w -
      (1 / 8 : ℂ) * (star q * w ^ 3 + 3 * (w * star w) * w +
        3 * q * (w * star w) * star w + q ^ 2 * star w ^ 3)) := rfl

/-- Möbius 3D model map `poincareMobiusModel μ` exhibiting connected double-covering length
doubling for `μ > 0` while sharing the identical 2nd Poincaré section return map with
`poincareLoopModel μ`. -/
noncomputable def poincareMobiusModel (μ : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let x := p 0; let y := p 1; let z := p 2; let χ := radialCutoff x y
  let q := complexUnitAzimuth x y
  let wp := mobiusTwistPhi μ q ((z : ℂ) + ((Real.sqrt (x ^ 2 + y ^ 2) - 1 : ℝ) : ℂ) * Complex.I)
  let xy' : ℂ := ((χ * (1 + wp.im) : ℝ) : ℂ) * rotThird * q
  ![xy'.re, xy'.im, χ * wp.re]

/-- Definitional unfolding of `poincareMobiusModel`. -/
lemma poincareMobiusModel_def (μ : ℝ) (p : Fin 3 → ℝ) : poincareMobiusModel μ p =
    (let x := p 0; let y := p 1; let z := p 2; let χ := radialCutoff x y
     let q := complexUnitAzimuth x y
     let wp := mobiusTwistPhi μ q ((z : ℂ) + ((Real.sqrt (x ^ 2 + y ^ 2) - 1 : ℝ) : ℂ) * Complex.I)
     let xy' : ℂ := ((χ * (1 + wp.im) : ℝ) : ℂ) * rotThird * q
     ![xy'.re, xy'.im, χ * wp.re]) := rfl

private lemma mobiusTwistPhi_alg (μ : ℝ) (ζ : ℂ) (hζ : ζ * star ζ = 1) (u v : ℝ) :
    mobiusTwistPhi μ (ζ ^ 2) (ζ * ((v : ℂ) + (u : ℂ) * Complex.I)) =
      (rotSixth * ζ) * ((((1 + μ) * v - v ^ 3 : ℝ) : ℂ) + ((u / 2 : ℝ) : ℂ) * Complex.I) := by
  have h1 : star ζ * ζ = 1 := mul_comm ζ (star ζ) ▸ hζ
  have hnz : ζ ≠ 0 := left_ne_zero_of_mul_eq_one hζ
  have hinv : star ζ = ζ⁻¹ := eq_inv_of_mul_eq_one_left h1
  let z : ℂ := (v : ℂ) + (u : ℂ) * Complex.I
  change mobiusTwistPhi μ (ζ ^ 2) (ζ * z) = (rotSixth * ζ) * _
  rw [mobiusTwistPhi_def, star_mul', star_pow, hinv]
  have hsz : star z = (v : ℂ) - (u : ℂ) * Complex.I := by
    rw [Complex.star_def]; simp only [z, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hsz]; dsimp only [z]; field_simp [hnz]; push_cast; ring

private lemma contDiff_of_vanish_near_axis (f : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hzero : ∀ p : Fin 3 → ℝ, p 0 ^ 2 + p 1 ^ 2 < 1 / 4 → f p = 0)
    (hpos : ∀ p : Fin 3 → ℝ, 0 < p 0 ^ 2 + p 1 ^ 2 → ContDiffAt ℝ (⊤ : ℕ∞) f p) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  rw [contDiff_iff_contDiffAt]; intro p
  by_cases hp : p 0 ^ 2 + p 1 ^ 2 < 1 / 4
  · have ho : IsOpen {q : Fin 3 → ℝ | q 0 ^ 2 + q 1 ^ 2 < 1 / 4} :=
      isOpen_lt (f := fun q : Fin 3 → ℝ ↦ q 0 ^ 2 + q 1 ^ 2) (by fun_prop) continuous_const
    exact contDiffAt_const.congr_of_eventuallyEq
      (Filter.eventually_of_mem (ho.mem_nhds hp) fun q hq ↦ hzero q hq)
  · exact hpos p (by linarith)

private lemma contDiffAt_polar {p : Fin 3 → ℝ} (hp : 0 < p 0 ^ 2 + p 1 ^ 2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Fin 3 → ℝ ↦ radialCutoff (q 0) (q 1)) p ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Fin 3 → ℝ ↦ Real.sqrt (q 0 ^ 2 + q 1 ^ 2)) p ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Fin 3 → ℝ ↦ complexUnitAzimuth (q 0) (q 1)) p := by
  have hc0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Fin 3 → ℝ ↦ q 0) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff.contDiffAt
  have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Fin 3 → ℝ ↦ q 1) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff.contDiffAt
  have hsq : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Fin 3 → ℝ ↦ q 0 ^ 2 + q 1 ^ 2) p :=
    (hc0.pow 2).add (hc1.pow 2)
  have hsqrt := hsq.sqrt hp.ne'
  have hr0 := hc0.div hsqrt (Real.sqrt_pos.mpr hp).ne'
  have hr1 := hc1.div hsqrt (Real.sqrt_pos.mpr hp).ne'
  have hci : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : Fin 3 → ℝ ↦ Complex.I) p := contDiffAt_const
  have hdiv : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Fin 3 → ℝ ↦
      ((q 0 / Real.sqrt (q 0 ^ 2 + q 1 ^ 2) : ℝ) : ℂ) +
        ((q 1 / Real.sqrt (q 0 ^ 2 + q 1 ^ 2) : ℝ) : ℂ) * Complex.I) p :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp p hr0).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hr1).mul hci)
  have ho : IsOpen {q : Fin 3 → ℝ | 0 < q 0 ^ 2 + q 1 ^ 2} :=
    isOpen_lt (f := fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) (g := fun q : Fin 3 → ℝ ↦ q 0 ^ 2 + q 1 ^ 2)
      continuous_const (by fun_prop)
  have hcut_arg : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Fin 3 → ℝ ↦ 4 * (q 0 ^ 2 + q 1 ^ 2) - 1) p :=
    (contDiffAt_const.mul hsq).sub contDiffAt_const
  refine ⟨Real.smoothTransition.contDiffAt.comp p hcut_arg, hsqrt,
    hdiv.congr_of_eventuallyEq (Filter.eventually_of_mem (ho.mem_nhds hp) fun q hq ↦ by
      have hq' : 0 < q 0 ^ 2 + q 1 ^ 2 := hq
      simp only [complexUnitAzimuth, hq'.ne', ↓reduceIte, add_div, Complex.ofReal_div]
      rw [mul_div_right_comm])⟩

/-- `poincareLoopModel μ` is globally $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_poincareLoopModel (μ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (poincareLoopModel μ) := by
  refine contDiff_of_vanish_near_axis _ (fun p hp ↦ by
    rw [poincareLoopModel_def]; simp [radialCutoff_eq_zero hp.le]) fun p hp ↦ ?_
  obtain ⟨hcut, hsqrt, hq⟩ := contDiffAt_polar hp
  have hc2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Fin 3 → ℝ ↦ q 2) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff.contDiffAt
  have hxy : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Fin 3 → ℝ ↦
      ((radialCutoff (q 0) (q 1) * (1 - (Real.sqrt (q 0 ^ 2 + q 1 ^ 2) - 1) / 2) : ℝ) : ℂ) *
        rotThird * complexUnitAzimuth (q 0) (q 1)) p :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp p (hcut.mul (contDiffAt_const.sub
      ((hsqrt.sub contDiffAt_const).div_const 2)))).mul contDiffAt_const).mul hq
  refine contDiffAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp p hxy
  · exact Complex.imCLM.contDiff.contDiffAt.comp p hxy
  · exact hcut.mul ((contDiffAt_const.mul hc2).add (hc2.pow 3))

/-- `poincareMobiusModel μ` is globally $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_poincareMobiusModel (μ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (poincareMobiusModel μ) := by
  refine contDiff_of_vanish_near_axis _ (fun p hp ↦ by
    rw [poincareMobiusModel_def]; simp [radialCutoff_eq_zero hp.le]) fun p hp ↦ ?_
  obtain ⟨hcut, hsqrt, hq⟩ := contDiffAt_polar hp
  have hc2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Fin 3 → ℝ ↦ q 2) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff.contDiffAt
  have hci : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : Fin 3 → ℝ ↦ Complex.I) p := contDiffAt_const
  have hw : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Fin 3 → ℝ ↦
      (q 2 : ℂ) + ((Real.sqrt (q 0 ^ 2 + q 1 ^ 2) - 1 : ℝ) : ℂ) * Complex.I) p :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp p hc2).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp p (hsqrt.sub contDiffAt_const)).mul hci)
  have hqs := Complex.conjCLE.contDiff.contDiffAt.comp p hq
  have hws := Complex.conjCLE.contDiff.contDiffAt.comp p hw
  have hwp : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Fin 3 → ℝ ↦
      mobiusTwistPhi μ (complexUnitAzimuth (q 0) (q 1))
        ((q 2 : ℂ) + ((Real.sqrt (q 0 ^ 2 + q 1 ^ 2) - 1 : ℝ) : ℂ) * Complex.I)) p := by
    simp only [mobiusTwistPhi_def]
    exact contDiffAt_const.mul (((contDiffAt_const.mul hw).add
      ((contDiffAt_const.mul hq).mul hws)).sub (contDiffAt_const.mul ((((hqs.mul (hw.pow 3)).add
      ((contDiffAt_const.mul (hw.mul hws)).mul hw)).add (((contDiffAt_const.mul hq).mul
      (hw.mul hws)).mul hws)).add ((hq.pow 2).mul (hws.pow 3)))))
  have hxy : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Fin 3 → ℝ ↦
      ((radialCutoff (q 0) (q 1) * (1 + (mobiusTwistPhi μ (complexUnitAzimuth (q 0) (q 1))
        ((q 2 : ℂ) + ((Real.sqrt (q 0 ^ 2 + q 1 ^ 2) - 1 : ℝ) : ℂ) *
          Complex.I)).im) : ℝ) : ℂ) * rotThird * complexUnitAzimuth (q 0) (q 1)) p :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp p (hcut.mul
      (contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp p hwp)))).mul
      contDiffAt_const).mul hq
  refine contDiffAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp p hxy
  · exact Complex.imCLM.contDiff.contDiffAt.comp p hxy
  · exact hcut.mul (Complex.reCLM.contDiff.contDiffAt.comp p hwp)

/-- Two-dimensional return map on the transverse second Poincaré section `{y = 0, x > 0}`
induced by a 3D map `F : (Fin 3 → ℝ) → Fin 3 → ℝ`. -/
def poincareSectionReturn (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (xz : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![F ![xz 0, 0, xz 1] 0, F ![xz 0, 0, xz 1] 2]

/-- Definitional unfolding of `poincareSectionReturn`. -/
lemma poincareSectionReturn_def (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (xz : Fin 2 → ℝ) :
    poincareSectionReturn F xz = ![F ![xz 0, 0, xz 1] 0, F ![xz 0, 0, xz 1] 2] := rfl

private lemma norm_sq_polar {r : ℝ} (hr : 0 < r) {q : ℂ} (hq : q * star q = 1) :
    (r * q.re) ^ 2 + (r * q.im) ^ 2 = r ^ 2 ∧ Real.sqrt ((r * q.re) ^ 2 + (r * q.im) ^ 2) = r ∧
      complexUnitAzimuth (r * q.re) (r * q.im) = q := by
  have hnq : q.re ^ 2 + q.im ^ 2 = 1 := by
    simpa [Complex.mul_re, Complex.conj_re, Complex.conj_im, sq] using congrArg Complex.re hq
  have hsum : (r * q.re) ^ 2 + (r * q.im) ^ 2 = r ^ 2 := by
    calc _ = r ^ 2 * (q.re ^ 2 + q.im ^ 2) := by ring
      _ = r ^ 2 := by rw [hnq, mul_one]
  have hsqrt : Real.sqrt ((r * q.re) ^ 2 + (r * q.im) ^ 2) = r := by
    rw [hsum, Real.sqrt_sq hr.le]
  refine ⟨hsum, hsqrt, ?_⟩
  rw [complexUnitAzimuth, ite_eq_right_iff.mpr (fun h ↦ absurd h (by rw [hsum]; positivity)), hsqrt]
  apply Complex.ext
  · simp [Complex.div_re, Complex.normSq_apply]; field_simp
  · simp [Complex.div_im, Complex.normSq_apply]; field_simp

private lemma mobiusStep_helper {μ : ℝ} {k : ℕ} {x z : ℝ} (hr : 3 / 4 < 1 + (rotSixth ^ k *
    ((((fun t : ℝ ↦ (1 + μ) * t - t ^ 3)^[k] z : ℝ) : ℂ) +
      (((x - 1) / (2 : ℝ) ^ k : ℝ) : ℂ) * Complex.I)).im) :
    let hμ : ℝ → ℝ := fun t ↦ (1 + μ) * t - t ^ 3
    let w : ℕ → ℂ := fun j ↦ rotSixth ^ j *
      (((hμ^[j] z : ℝ) : ℂ) + (((x - 1) / (2 : ℝ) ^ j : ℝ) : ℂ) * Complex.I)
    let pt : ℕ → Fin 3 → ℝ := fun j ↦ ![(1 + (w j).im) * (rotThird ^ j).re,
      (1 + (w j).im) * (rotThird ^ j).im, (w j).re]
    poincareMobiusModel μ (pt k) = pt (k + 1) := by
  intro hμ w pt; set r := 1 + (w k).im
  have hr_pos : 0 < r := by linarith
  have hζ : rotSixth ^ k * star (rotSixth ^ k) = 1 := by
    rw [star_pow, ← mul_pow, rotSixth_mul_star, one_pow]
  have hq : rotThird ^ k * star (rotThird ^ k) = 1 := by
    rw [star_pow, ← mul_pow, rotThird_mul_star, one_pow]
  obtain ⟨hsum, hsqrt, haz⟩ := norm_sq_polar (r := r) hr_pos hq
  have hχ := radialCutoff_eq_one (by rw [hsum]; nlinarith [hr])
  have hw_eq : ((w k).re : ℂ) + ((1 + (w k).im - 1 : ℝ) : ℂ) * Complex.I = w k := by
    simp [Complex.re_add_im]
  have hpow : rotThird ^ k = (rotSixth ^ k) ^ 2 := by
    rw [← rotSixth_sq, ← pow_mul, ← pow_mul, mul_comm 2 k]
  have hphi : mobiusTwistPhi μ (rotThird ^ k) (w k) = w (k + 1) := by
    rw [hpow, mobiusTwistPhi_alg μ (rotSixth ^ k) hζ ((x - 1) / (2 : ℝ) ^ k) (hμ^[k] z)]
    dsimp only [w]
    rw [← pow_succ']
    congr 1
    simp only [hμ, Function.iterate_succ_apply', div_div, ← pow_succ]
  rw [poincareMobiusModel_def]; dsimp only [pt]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hsqrt, haz, hχ, hw_eq, hphi]
  ext i; fin_cases i <;>
    simp [one_mul, pow_succ', mul_assoc, Complex.mul_re, Complex.mul_im]

private lemma loopStep_helper {μ : ℝ} {k : ℕ} {x z : ℝ} (hx : |x - 1| < 1 / 16) :
    let hμ : ℝ → ℝ := fun t ↦ (1 + μ) * t - t ^ 3
    let r : ℕ → ℝ := fun j ↦ 1 + (-1 / 2 : ℝ) ^ j * (x - 1)
    let pt : ℕ → Fin 3 → ℝ := fun j ↦
      ![r j * (rotThird ^ j).re, r j * (rotThird ^ j).im, (-hμ)^[j] z]
    poincareLoopModel μ (pt k) = pt (k + 1) := by
  intro hμ r pt
  have hpow_le : |(-1 / 2 : ℝ) ^ k| ≤ 1 := by
    rw [abs_pow]; norm_num; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hr_ge : 3 / 4 < r k := by
    have hmul : |(-1 / 2 : ℝ) ^ k * (x - 1)| ≤ 1 / 16 := by
      rw [abs_mul]; nlinarith [abs_nonneg ((-1 / 2 : ℝ) ^ k), abs_nonneg (x - 1), hx]
    dsimp only [r]
    linarith [(abs_le.mp hmul).1]
  have hq : rotThird ^ k * star (rotThird ^ k) = 1 := by
    rw [star_pow, ← mul_pow, rotThird_mul_star, one_pow]
  obtain ⟨hsum, hsqrt, haz⟩ := norm_sq_polar (r := r k) (by linarith) hq
  have hχ := radialCutoff_eq_one (by rw [hsum]; nlinarith [hr_ge])
  rw [poincareLoopModel_def]; dsimp only [pt]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hsqrt, haz, hχ]
  have hr_succ : 1 - (r k - 1) / 2 = r (k + 1) := by simp only [r, pow_succ']; ring
  have hz_succ : -(1 + μ) * (-hμ)^[k] z + ((-hμ)^[k] z) ^ 3 = (-hμ)^[k + 1] z := by
    rw [Function.iterate_succ_apply']; simp [hμ]; ring
  rw [hr_succ, hz_succ]
  ext i; fin_cases i <;>
    simp [one_mul, pow_succ', mul_assoc, Complex.mul_re, Complex.mul_im]

private lemma odd_iterate_neg_eq {h : ℝ → ℝ} (hodd : ∀ t, h (-t) = -h t) (n : ℕ) (t : ℝ) :
    (-h)^[n] t = (-1 : ℝ) ^ n * h^[n] t := by
  induction n generalizing t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Pi.neg_apply,
      show (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) by ring]
    rcases neg_one_pow_eq_or ℝ k with hk | hk <;> simp [hk, hodd]

/-- On a neighborhood of `(1, 0, 0)` in the transverse Poincaré section `{y = 0, x > 3/4}`, the
third iterates of `poincareLoopModel μ` and `poincareMobiusModel μ` coincide identically. -/
theorem poincareLoopModel_iterate_three_eq_poincareMobiusModel {μ : ℝ} (hμ_b : |μ| < 1 / 4)
    {p : Fin 3 → ℝ} (hx : |p 0 - 1| < 1 / 16) (hy : p 1 = 0) (hz : |p 2| < 1 / 16) :
    (poincareLoopModel μ)^[3] p = (poincareMobiusModel μ)^[3] p := by
  let h : ℝ → ℝ := fun t ↦ (1 + μ) * t - t ^ 3
  have hh_le : ∀ t : ℝ, |h t| ≤ (5 / 4) * |t| + |t| ^ 3 := fun t ↦ by
    have h1 : |1 + μ| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [(abs_lt.mp hμ_b).1],
      by linarith [(abs_lt.mp hμ_b).2]⟩
    calc |h t| ≤ |(1 + μ) * t| + |t ^ 3| := abs_sub _ _
      _ = |1 + μ| * |t| + |t| ^ 3 := by rw [abs_mul, abs_pow]
      _ ≤ (5 / 4) * |t| + |t| ^ 3 := by nlinarith [abs_nonneg t]
  have hz0 : |h^[0] (p 2)| < 1 / 16 := by simpa using hz
  have hz1 : |h^[1] (p 2)| < 1 / 12 := by
    rw [Function.iterate_one]; have := hh_le (p 2)
    nlinarith [abs_nonneg (p 2), pow_nonneg (abs_nonneg (p 2)) 2]
  have hz2 : |h^[2] (p 2)| < 3 / 16 := by
    rw [Function.iterate_succ_apply']; have := hh_le (h^[1] (p 2))
    nlinarith [abs_nonneg (h^[1] (p 2)), pow_nonneg (abs_nonneg (h^[1] (p 2))) 2]
  have hp_eq : p = ![p 0, 0, p 2] := by ext i; fin_cases i <;> simp [hy]
  let w : ℕ → ℂ := fun j ↦ rotSixth ^ j *
    (((h^[j] (p 2) : ℝ) : ℂ) + (((p 0 - 1) / (2 : ℝ) ^ j : ℝ) : ℂ) * Complex.I)
  have hw_im_bound : ∀ (j : ℕ), |h^[j] (p 2)| < 3 / 16 → 3 / 4 < 1 + (w j).im := fun j hhj ↦ by
    have hsq : ‖((h^[j] (p 2) : ℝ) : ℂ) + (((p 0 - 1) / (2 : ℝ) ^ j : ℝ) : ℂ) * Complex.I‖ ^ 2 =
        (h^[j] (p 2)) ^ 2 + ((p 0 - 1) / (2 : ℝ) ^ j) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.one_le_pow j 2 (by norm_num)
    have hpx : |(p 0 - 1) / (2 : ℝ) ^ j| < 1 / 16 := by
      rw [abs_div, abs_of_pos (a := (2 : ℝ) ^ j) (by positivity)]
      exact (div_le_self (abs_nonneg _) h2j).trans_lt hx
    have hlt : (h^[j] (p 2)) ^ 2 + ((p 0 - 1) / (2 : ℝ) ^ j) ^ 2 < (1 / 4) ^ 2 := by
      have h1 : (h^[j] (p 2)) ^ 2 < (3 / 16) ^ 2 := by
        rw [← sq_abs (h^[j] (p 2))]; nlinarith [abs_nonneg (h^[j] (p 2))]
      have h2 : ((p 0 - 1) / (2 : ℝ) ^ j) ^ 2 < (1 / 16) ^ 2 := by
        rw [← sq_abs ((p 0 - 1) / (2 : ℝ) ^ j)]; nlinarith [abs_nonneg ((p 0 - 1) / (2 : ℝ) ^ j)]
      linarith
    have hnorm : ‖w j‖ < 1 / 4 := by
      rw [norm_mul, norm_pow, rotSixth_eq_unit]
      have hns : ‖unitComplex (Real.pi / 3)‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq]
        have := congrArg Complex.re (unitComplex_mul_star (Real.pi / 3))
        simpa [unitComplex, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          sq] using this
      rw [hns, one_pow, one_mul]; rw [← hsq] at hlt
      nlinarith [norm_nonneg (((h^[j] (p 2) : ℝ) : ℂ) +
        (((p 0 - 1) / (2 : ℝ) ^ j : ℝ) : ℂ) * Complex.I)]
    have him : -(1 / 4 : ℝ) < (w j).im := by
      have := (abs_lt.mp ((Complex.abs_im_le_norm (w j)).trans_lt hnorm)).1
      linarith
    linarith
  have h0 := hw_im_bound 0 (hz0.trans (by norm_num))
  have h1 := hw_im_bound 1 (hz1.trans (by norm_num))
  have h2 := hw_im_bound 2 hz2
  let mpt : ℕ → Fin 3 → ℝ := fun j ↦ ![(1 + (w j).im) * (rotThird ^ j).re,
    (1 + (w j).im) * (rotThird ^ j).im, (w j).re]
  let lpt : ℕ → Fin 3 → ℝ := fun j ↦ ![(1 + (-1 / 2 : ℝ) ^ j * (p 0 - 1)) * (rotThird ^ j).re,
    (1 + (-1 / 2 : ℝ) ^ j * (p 0 - 1)) * (rotThird ^ j).im, (-h)^[j] (p 2)]
  have hm0 : mpt 0 = p := by rw [hp_eq]; ext i; fin_cases i <;> simp [mpt, w]
  have hl0 : lpt 0 = p := by rw [hp_eq]; ext i; fin_cases i <;> simp [lpt]
  have hm3 : (poincareMobiusModel μ)^[3] p = mpt 3 := by
    rw [← hm0, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
      mobiusStep_helper h0, mobiusStep_helper h1, mobiusStep_helper h2]
  have hl3 : (poincareLoopModel μ)^[3] p = lpt 3 := by
    rw [← hl0, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
      loopStep_helper hx, loopStep_helper hx, loopStep_helper hx]
  rw [hl3, hm3]
  have hiter_neg : (-h)^[3] (p 2) = -h^[3] (p 2) := by
    rw [odd_iterate_neg_eq (fun t ↦ by simp only [h]; ring) 3 (p 2)]; norm_num
  have hw3_re : (w 3).re = -h^[3] (p 2) := by
    dsimp only [w]; rw [rotSixth_cube]
    simp only [neg_one_mul, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero]; ring
  have hw3_im : (w 3).im = -((p 0 - 1) / (2 : ℝ) ^ 3) := by
    dsimp only [w]; rw [rotSixth_cube]
    simp only [neg_one_mul, Complex.neg_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_one, mul_zero]; ring
  dsimp only [lpt, mpt]
  rw [rotThird_cube, hw3_re, hw3_im, hiter_neg]
  simp only [Complex.one_re, Complex.one_im, mul_one, mul_zero]
  rw [show 1 + (-1 / 2 : ℝ) ^ 3 * (p 0 - 1) = 1 + -((p 0 - 1) / (2 : ℝ) ^ 3) by ring]

/-- The 2D transverse Poincaré section return maps of `(poincareLoopModel μ)^[3]` and
`(poincareMobiusModel μ)^[3]` agree on a neighborhood of `![1, 0]`. -/
theorem poincareSectionReturn_eventuallyEq {μ : ℝ} (hμ_b : |μ| < 1 / 4) :
    poincareSectionReturn ((poincareLoopModel μ)^[3]) =ᶠ[𝓝 ![1, 0]]
      poincareSectionReturn ((poincareMobiusModel μ)^[3]) := by
  have ho : IsOpen {xz : Fin 2 → ℝ | |xz 0 - 1| < 1 / 16 ∧ |xz 1| < 1 / 16} :=
    (isOpen_lt (f := fun xz : Fin 2 → ℝ ↦ |xz 0 - 1|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun xz : Fin 2 → ℝ ↦ |xz 1|) (by fun_prop) continuous_const)
  refine Filter.eventually_of_mem (ho.mem_nhds (by simp)) fun xz hxz ↦ ?_
  rw [poincareSectionReturn_def, poincareSectionReturn_def,
    poincareLoopModel_iterate_three_eq_poincareMobiusModel hμ_b (p := ![xz 0, 0, xz 1])
      hxz.1 rfl hxz.2]

/-- `poincareLoopModel` and `poincareMobiusModel` have identical coordinate Jacobian matrices at
`(1, 0)` on the 2nd Poincaré section, with exact eigenvalues `-1 / 8` and `-(1 + μ) ^ 3`. -/
theorem jacobianMatrix_poincareSectionReturn_eq {μ : ℝ} (hμ_b : |μ| < 1 / 4) :
    jacobianMatrix (poincareSectionReturn ((poincareLoopModel μ)^[3])) ![1, 0] =
      jacobianMatrix (poincareSectionReturn ((poincareMobiusModel μ)^[3])) ![1, 0] ∧
      jacobianMatrix (poincareSectionReturn ((poincareLoopModel μ)^[3])) ![1, 0] =
        !![-1 / 8, 0; 0, -(1 + μ) ^ 3] := by
  refine ⟨by rw [jacobianMatrix_def, jacobianMatrix_def,
    (poincareSectionReturn_eventuallyEq hμ_b).fderiv_eq], ?_⟩
  let fc : ℝ → ℝ := (-fun t : ℝ ↦ (1 + μ) * t - t ^ 3)^[3]
  let g : (Fin 2 → ℝ) → Fin 2 → ℝ := fun xz ↦ ![1 - (xz 0 - 1) / 8, fc (xz 1)]
  have hg_ev : poincareSectionReturn ((poincareLoopModel μ)^[3]) =ᶠ[𝓝 ![1, 0]] g := by
    have ho : IsOpen {xz : Fin 2 → ℝ | |xz 0 - 1| < 1 / 16} :=
      isOpen_lt (f := fun xz : Fin 2 → ℝ ↦ |xz 0 - 1|) (by fun_prop) continuous_const
    refine Filter.eventually_of_mem (ho.mem_nhds (by simp)) fun xz hxz ↦ ?_
    let hμ : ℝ → ℝ := fun t ↦ (1 + μ) * t - t ^ 3
    let r : ℕ → ℝ := fun j ↦ 1 + (-1 / 2 : ℝ) ^ j * (xz 0 - 1)
    let pt : ℕ → Fin 3 → ℝ :=
      fun j ↦ ![r j * (rotThird ^ j).re, r j * (rotThird ^ j).im, (-hμ)^[j] (xz 1)]
    have hpt0 : pt 0 = ![xz 0, 0, xz 1] := by ext i; fin_cases i <;> simp [pt, r]
    have hpt3 : (poincareLoopModel μ)^[3] ![xz 0, 0, xz 1] = pt 3 := by
      rw [← hpt0, Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_one, loopStep_helper hxz, loopStep_helper hxz, loopStep_helper hxz]
    rw [poincareSectionReturn_def, hpt3]; ext i; fin_cases i
    · simp [g, pt, r, rotThird_cube]; ring
    · simp [g, fc, hμ, pt]
  have hderiv_cub : HasDerivAt fc (-(1 + μ) ^ 3) 0 := by
    let fz : ℝ → ℝ := fun t ↦ -(1 + μ) * t + t ^ 3
    have h1 : HasDerivAt (fun t : ℝ ↦ -(1 + μ) * t) (-(1 + μ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-(1 + μ))
    have hfd : HasDerivAt fz (-(1 + μ)) 0 := by
      have ha : HasDerivAt (fun t : ℝ ↦ -(1 + μ) * t + t ^ 3)
          (-(1 + μ) + (3 : ℕ) * (0 : ℝ) ^ (3 - 1)) 0 :=
        h1.add (hasDerivAt_pow 3 0)
      simpa [fz] using ha
    have h2 : HasDerivAt (fz ∘ fz) (-(1 + μ) * -(1 + μ)) 0 :=
      HasDerivAt.comp 0 (by simpa [fz] using hfd) hfd
    have h3 : HasDerivAt (fz ∘ (fz ∘ fz)) (-(1 + μ) * (-(1 + μ) * -(1 + μ))) 0 :=
      HasDerivAt.comp 0 (by simpa [fz] using hfd) h2
    have heq_fz : fc = fz ∘ (fz ∘ fz) := by
      ext t; simp [fc, fz]; ring
    rw [heq_fz]; convert h3 using 1; ring
  have hg_fderiv : HasFDerivAt g
      (Matrix.toLin' !![(-1 / 8 : ℝ), 0; 0, -(1 + μ) ^ 3]).toContinuousLinearMap ![1, 0] := by
    have h0 : HasFDerivAt (fun xz : Fin 2 → ℝ ↦ 1 - (xz 0 - 1) / 8)
        ((-1 / 8 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
        ![1, 0] := by
      have hp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
        (x := ![1, 0])).sub_const 1
      convert (hp.const_mul (-1 / 8 : ℝ)).const_add 1 using 1
      ext x; simp; ring
    have hfc0 : HasFDerivAt fc (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(1 + μ) ^ 3))
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) ![1, 0]) :=
      hderiv_cub.hasFDerivAt
    have h1 : HasFDerivAt (fun xz : Fin 2 → ℝ ↦ fc (xz 1))
        ((-(1 + μ) ^ 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
        ![1, 0] :=
      (hfc0.comp ![1, 0]
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).congr_fderiv
        (by ext v; simp [mul_comm])
    let f' : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ![(-1 / 8 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0,
        (-(1 + μ) ^ 3) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1]
    have hpi : HasFDerivAt g (ContinuousLinearMap.pi f') ![1, 0] := by
      refine hasFDerivAt_pi.mpr fun i : Fin 2 ↦ ?_
      fin_cases i
      · exact h0
      · exact h1
    refine hpi.congr_fderiv ?_
    ext v i; fin_cases i <;> simp [f', Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [jacobianMatrix_def, hg_ev.fderiv_eq, hg_fderiv.fderiv]
  ext i j; simp [LinearMap.toMatrix_eq_toMatrix']

private noncomputable def horizontalCircleEquiv (c : ℝ) :
    UnitAddCircle ≃ₜ ({p : Fin 3 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = c} : Set (Fin 3 → ℝ)) :=
  let φ : UnitAddCircle → {p : Fin 3 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = c} := fun t ↦
    ⟨![(unitAddCircleEquivSphere2 t : EuclideanSpace ℝ (Fin 2)) 0,
       (unitAddCircleEquivSphere2 t : EuclideanSpace ℝ (Fin 2)) 1, c], by
      have h := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mpr
        (mem_sphere_zero_iff_norm.mp (unitAddCircleEquivSphere2 t).2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      exact ⟨by simpa [Real.norm_eq_abs, sq_abs] using h, rfl⟩⟩
  have hcont : Continuous φ := Continuous.subtype_mk (continuous_pi fun i ↦ by
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ 0).comp
        (continuous_subtype_val.comp unitAddCircleEquivSphere2.continuous)
    · exact (PiLp.continuous_apply 2 _ 1).comp
        (continuous_subtype_val.comp unitAddCircleEquivSphere2.continuous)
    · exact continuous_const) _
  have hbij : Bijective φ := ⟨fun a b hab ↦ unitAddCircleEquivSphere2.injective (Subtype.ext (by
    ext k; fin_cases k
    · exact congrArg (fun x ↦ x.1 0) hab
    · exact congrArg (fun x ↦ x.1 1) hab)),
    fun ⟨p, hp1, hp2⟩ ↦ by
      have hm : (!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) ∈
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow]
        simpa [Real.norm_eq_abs, sq_abs] using hp1
      refine ⟨unitAddCircleEquivSphere2.symm ⟨!₂[p 0, p 1], hm⟩, Subtype.ext ?_⟩
      ext i; fin_cases i
      · exact congrArg (fun u : Sphere1 ↦ (u : EuclideanSpace ℝ (Fin 2)) 0)
          (unitAddCircleEquivSphere2.apply_symm_apply ⟨!₂[p 0, p 1], hm⟩)
      · exact congrArg (fun u : Sphere1 ↦ (u : EuclideanSpace ℝ (Fin 2)) 1)
          (unitAddCircleEquivSphere2.apply_symm_apply ⟨!₂[p 0, p 1], hm⟩)
      · exact hp2.symm⟩
  hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hbij)

/-- For `μ > 0`, `poincareLoopModel μ` exhibits a loop-doubled pair of disjoint invariant closed
curves swapped by the map. -/
theorem poincareLoopModel_isLoopDoubledPair {μ : ℝ} (hμ : 0 < μ) :
    IsLoopDoubledPair (poincareLoopModel μ)
      {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = Real.sqrt μ}
      {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = -Real.sqrt μ} := by
  let Γ₀ : Set (Fin 3 → ℝ) := {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = Real.sqrt μ}
  let Γ₁ : Set (Fin 3 → ℝ) := {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = -Real.sqrt μ}
  have hdisj : Disjoint Γ₀ Γ₁ := Set.disjoint_left.mpr fun p h0 h1 ↦
    (Real.sqrt_pos.mpr hμ).ne' (by linarith [h0.2, h1.2])
  have hrot_norm : ∀ (u : ℂ) (x y : ℝ), u * star u = 1 →
      (u * ((x : ℂ) + (y : ℂ) * Complex.I)).re ^ 2 +
        (u * ((x : ℂ) + (y : ℂ) * Complex.I)).im ^ 2 = x ^ 2 + y ^ 2 := fun u x y hu ↦ by
    have hu1 : Complex.normSq u = 1 := by
      have hre := congrArg Complex.re hu
      simpa [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im] using hre
    have hns : Complex.normSq (u * ((x : ℂ) + (y : ℂ) * Complex.I)) = x ^ 2 + y ^ 2 := by
      rw [Complex.normSq_mul, hu1, one_mul, Complex.normSq_add_mul_I]
    simpa [Complex.normSq_apply, sq] using hns
  have himg : ∀ s : ℝ, s ^ 2 = μ →
      poincareLoopModel μ '' {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = s} =
        {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = -s} := fun s hs ↦ by
    have hstep : ∀ p : Fin 3 → ℝ, p 0 ^ 2 + p 1 ^ 2 = 1 → p 2 = s →
        let xy' : ℂ := rotThird * ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)
        poincareLoopModel μ p = ![xy'.re, xy'.im, -s] := fun p hp1 hp2 ↦ by
      have hz : -(1 + μ) * s + s ^ 3 = -s := by
        calc -(1 + μ) * s + s ^ 3 = -(1 + μ) * s + s * s ^ 2 := by ring
          _ = -s := by rw [hs]; ring
      have hhalf : (1 / 2 : ℝ) ≤ p 0 ^ 2 + p 1 ^ 2 := by linarith
      rw [poincareLoopModel_def]
      simp only [hp1, Real.sqrt_one, radialCutoff_eq_one hhalf, complexUnitAzimuth,
        one_ne_zero, ↓reduceIte, hp2, sub_self, zero_div, sub_zero, mul_one,
        Complex.ofReal_one, div_one, one_mul, hz]
    ext q; constructor
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩; rw [hstep p hp1 hp2]
      exact ⟨by simpa [hp1] using hrot_norm rotThird (p 0) (p 1) rotThird_mul_star, rfl⟩
    · rintro ⟨hq1, hq2⟩
      let xy : ℂ := star rotThird * ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)
      have hxy1 : xy.re ^ 2 + xy.im ^ 2 = 1 :=
        (hrot_norm (star rotThird) (q 0) (q 1)
          (by rw [star_star, mul_comm]; exact rotThird_mul_star)).trans hq1
      refine ⟨![xy.re, xy.im, s], ⟨hxy1, rfl⟩, ?_⟩
      rw [hstep ![xy.re, xy.im, s] hxy1 rfl]
      have hmul : rotThird * ((xy.re : ℂ) + (xy.im : ℂ) * Complex.I) =
          (q 0 : ℂ) + (q 1 : ℂ) * Complex.I := by
        rw [Complex.re_add_im xy]
        calc rotThird * (star rotThird * ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)) =
              (rotThird * star rotThird) * ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I) := by ring
          _ = (q 0 : ℂ) + (q 1 : ℂ) * Complex.I := by rw [rotThird_mul_star, one_mul]
      ext i; fin_cases i
      · simpa using congrArg Complex.re hmul
      · simpa using congrArg Complex.im hmul
      · exact hq2.symm
  have h01 := himg (Real.sqrt μ) (Real.sq_sqrt hμ.le)
  have h10 : poincareLoopModel μ '' Γ₁ = Γ₀ := by
    simpa [Γ₀, Γ₁] using himg (-Real.sqrt μ) (by rw [neg_sq]; exact Real.sq_sqrt hμ.le)
  have hcomp : ∀ (s : Set (Fin 3 → ℝ)),
      (poincareLoopModel μ)^[2] '' s = poincareLoopModel μ '' (poincareLoopModel μ '' s) :=
    fun s ↦ by
      change (poincareLoopModel μ ∘ poincareLoopModel μ) '' s = _
      exact Set.image_comp _ _ _
  refine ⟨hdisj, ⟨⟨horizontalCircleEquiv _⟩, ?_⟩, ⟨⟨horizontalCircleEquiv _⟩, ?_⟩, h01, h10⟩
  · rw [hcomp, h01, h10]
  · rw [hcomp, h10, h01]

/-- Real-parameterized Möbius double-length circle embedding into `ℝ³`. -/
noncomputable def mobiusCurveRaw (s t : ℝ) : Fin 3 → ℝ :=
  let r := 1 + s * Real.sin (2 * Real.pi * t)
  ![r * Real.cos (4 * Real.pi * t), r * Real.sin (4 * Real.pi * t), s * Real.cos (2 * Real.pi * t)]

/-- `mobiusCurveRaw s` is `1`-periodic in its angle parameter. -/
lemma mobiusCurveRaw_periodic (s : ℝ) : Function.Periodic (mobiusCurveRaw s) 1 := fun t ↦ by
  simp only [mobiusCurveRaw, show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
    show 4 * Real.pi * (t + 1) = (4 * Real.pi * t + 2 * Real.pi) + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Parametrization `UnitAddCircle → Fin 3 → ℝ` of the double-length Möbius invariant closed curve
of `poincareMobiusModel μ` (with radius `s = √μ`). -/
noncomputable def mobiusCurveMap (s : ℝ) : UnitAddCircle → Fin 3 → ℝ :=
  (mobiusCurveRaw_periodic s).lift

/-- Definitional unfolding of `mobiusCurveMap`. -/
lemma mobiusCurveMap_def (s : ℝ) : mobiusCurveMap s = (mobiusCurveRaw_periodic s).lift := rfl

private lemma continuous_mobiusCurveMap (s : ℝ) : Continuous (mobiusCurveMap s) := by
  refine continuous_coinduced_dom.mpr (continuous_pi fun i ↦ ?_)
  change Continuous (fun x : ℝ ↦ mobiusCurveRaw s x i)
  fin_cases i <;> dsimp [mobiusCurveRaw] <;> fun_prop

private lemma injective_mobiusCurveMap {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 4) :
    Injective (mobiusCurveMap s) := by
  intro a b hab
  induction a using QuotientAddGroup.induction_on with | H t₁ =>
  induction b using QuotientAddGroup.induction_on with | H t₂ =>
  have hab' : mobiusCurveRaw s t₁ = mobiusCurveRaw s t₂ := hab
  set r₁ := 1 + s * Real.sin (2 * Real.pi * t₁)
  set r₂ := 1 + s * Real.sin (2 * Real.pi * t₂)
  have hr₁_pos : 0 < r₁ := by nlinarith [Real.neg_one_le_sin (2 * Real.pi * t₁)]
  have hr₂_pos : 0 < r₂ := by nlinarith [Real.neg_one_le_sin (2 * Real.pi * t₂)]
  have hsq : r₁ ^ 2 = r₂ ^ 2 := by
    have hxy : (mobiusCurveRaw s t₁ 0) ^ 2 + (mobiusCurveRaw s t₁ 1) ^ 2 =
        (mobiusCurveRaw s t₂ 0) ^ 2 + (mobiusCurveRaw s t₂ 1) ^ 2 := by rw [hab']
    dsimp [mobiusCurveRaw] at hxy; rw [polar_sq_sum, polar_sq_sum] at hxy; exact hxy
  have hr_eq : r₁ = r₂ := by nlinarith
  have hsin_eq : Real.sin (2 * Real.pi * t₁) = Real.sin (2 * Real.pi * t₂) :=
    mul_left_cancel₀ hs0.ne' (by
      linarith : s * Real.sin (2 * Real.pi * t₁) = s * Real.sin (2 * Real.pi * t₂))
  have hcos_eq : Real.cos (2 * Real.pi * t₁) = Real.cos (2 * Real.pi * t₂) :=
    mul_left_cancel₀ hs0.ne' (congrFun hab' 2)
  have hexp : Complex.exp ((2 * Real.pi * t₁ : ℝ) * Complex.I) =
      Complex.exp ((2 * Real.pi * t₂ : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_eq, hsin_eq]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_im := congrArg Complex.im hk
  have hpi_im : ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
    simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring
  have hL_im : (((2 * Real.pi * t₁ : ℝ) : ℂ) * Complex.I).im = 2 * Real.pi * t₁ := by simp
  have hR_im : (((2 * Real.pi * t₂ : ℝ) : ℂ) * Complex.I).im = 2 * Real.pi * t₂ := by simp
  rw [Complex.add_im, hL_im, hR_im, hpi_im] at hk_im
  have ht : t₁ - t₂ = k := mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (by linarith)
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨k, by simp [zsmul_eq_mul, ht]⟩

private lemma poincareMobiusModel_mobiusCurveMap {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 16)
    (z : UnitAddCircle) :
    poincareMobiusModel μ (mobiusCurveMap (Real.sqrt μ) z) =
      mobiusCurveMap (Real.sqrt μ) (z + ↑(1 / 6 : ℝ)) := by
  induction z using QuotientAddGroup.induction_on with | H t =>
  set s := Real.sqrt μ
  have hs1 : s < 1 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num; exact hμ1
  set r := 1 + s * Real.sin (2 * Real.pi * t)
  have hr_ge : 3 / 4 < r := by nlinarith [Real.sqrt_nonneg μ, Real.neg_one_le_sin (2 * Real.pi * t)]
  set ζ := unitComplex (2 * Real.pi * t)
  have hζ := unitComplex_mul_star (2 * Real.pi * t)
  have hζ_sq : ζ ^ 2 = unitComplex (4 * Real.pi * t) := by
    rw [sq, ← unitComplex_add, show 2 * Real.pi * t + 2 * Real.pi * t = 4 * Real.pi * t by ring]
  have hq : ζ ^ 2 * star (ζ ^ 2) = 1 := by rw [star_pow, ← mul_pow, hζ, one_pow]
  obtain ⟨hsum, hsqrt, haz⟩ := norm_sq_polar (r := r) (by linarith) hq
  have hre_sq : (ζ ^ 2).re = Real.cos (4 * Real.pi * t) := by rw [hζ_sq]; rfl
  have him_sq : (ζ ^ 2).im = Real.sin (4 * Real.pi * t) := by rw [hζ_sq]; rfl
  rw [hre_sq, him_sq] at hsum hsqrt haz
  have hχ := radialCutoff_eq_one (by rw [hsum]; nlinarith [hr_ge])
  have hw : ((s * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) + ((r - 1 : ℝ) : ℂ) * Complex.I =
      ζ * (s : ℂ) := by
    apply Complex.ext
    · simp only [ζ, unitComplex, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
    · simp only [ζ, unitComplex, r, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re]; ring
  have hphi : mobiusTwistPhi μ (ζ ^ 2) (ζ * (s : ℂ)) = (rotSixth * ζ) * (s : ℂ) := by
    have hs_eq : (1 + μ) * s - s ^ 3 = s := by
      calc (1 + μ) * s - s ^ 3 = (1 + μ) * s - s * s ^ 2 := by ring
        _ = s := by rw [Real.sq_sqrt hμ0.le]; ring
    simpa [hs_eq] using mobiusTwistPhi_alg μ ζ hζ 0 s
  have hrotζ : rotSixth * ζ = unitComplex (2 * Real.pi * (t + 1 / 6)) := by
    rw [rotSixth_eq_unit, ← unitComplex_add,
      show Real.pi / 3 + 2 * Real.pi * t = 2 * Real.pi * (t + 1 / 6) by ring]
  have hrotq : rotThird * ζ ^ 2 = unitComplex (4 * Real.pi * (t + 1 / 6)) := by
    rw [← rotSixth_sq, show rotSixth ^ 2 * ζ ^ 2 = (rotSixth * ζ) ^ 2 by ring, hrotζ, sq,
      ← unitComplex_add, show 2 * Real.pi * (t + 1 / 6) + 2 * Real.pi * (t + 1 / 6) =
      4 * Real.pi * (t + 1 / 6) by ring]
  rw [← QuotientAddGroup.mk_add]
  have hL : mobiusCurveMap s (t : UnitAddCircle) = mobiusCurveRaw s t := rfl
  have hR : mobiusCurveMap s ((t + 1 / 6 : ℝ) : UnitAddCircle) = mobiusCurveRaw s (t + 1 / 6) := rfl
  rw [hL, hR, poincareMobiusModel_def]
  dsimp only [mobiusCurveRaw]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hsqrt, haz, hχ, hw, hphi, mul_assoc, hrotq, hrotζ]
  have hc0 : (↑(1 * (1 + (unitComplex (2 * Real.pi * (t + 1 / 6)) * ↑s).im)) *
      unitComplex (4 * Real.pi * (t + 1 / 6))).re =
      (1 + s * Real.sin (2 * Real.pi * (t + 1 / 6))) * Real.cos (4 * Real.pi * (t + 1 / 6)) := by
    simp only [unitComplex, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hc1 : (↑(1 * (1 + (unitComplex (2 * Real.pi * (t + 1 / 6)) * ↑s).im)) *
      unitComplex (4 * Real.pi * (t + 1 / 6))).im =
      (1 + s * Real.sin (2 * Real.pi * (t + 1 / 6))) * Real.sin (4 * Real.pi * (t + 1 / 6)) := by
    simp only [unitComplex, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hc2 : 1 * (unitComplex (2 * Real.pi * (t + 1 / 6)) * ↑s).re =
      s * Real.cos (2 * Real.pi * (t + 1 / 6)) := by
    simp only [unitComplex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [hc0, hc1, hc2]

private noncomputable def mobiusCurveHomeo {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 16) :
    UnitAddCircle ≃ₜ Set.range (mobiusCurveMap (Real.sqrt μ)) :=
  let f : UnitAddCircle → Set.range (mobiusCurveMap (Real.sqrt μ)) :=
    fun z ↦ ⟨mobiusCurveMap (Real.sqrt μ) z, z, rfl⟩
  ((continuous_mobiusCurveMap (Real.sqrt μ)).subtype_mk _).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨fun a b hab ↦ injective_mobiusCurveMap (Real.sqrt_pos.mpr hμ0)
      (by rw [Real.sqrt_lt' (by norm_num)]; norm_num; exact hμ1) (congrArg Subtype.val hab),
      fun ⟨_, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩⟩)

/-- For `0 < μ < 1 / 16`, `poincareMobiusModel μ` possesses an invariant closed curve
`Set.range (mobiusCurveMap (Real.sqrt μ))`. -/
theorem poincareMobiusModel_isInvariantClosedCurve {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 16) :
    IsInvariantClosedCurve (poincareMobiusModel μ) (Set.range (mobiusCurveMap (Real.sqrt μ))) := by
  refine ⟨⟨mobiusCurveHomeo hμ0 hμ1⟩, ?_⟩
  ext p; constructor
  · rintro ⟨q, ⟨z, rfl⟩, rfl⟩
    exact ⟨z + ↑(1 / 6 : ℝ), (poincareMobiusModel_mobiusCurveMap hμ0 hμ1 z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨mobiusCurveMap (Real.sqrt μ) (z - ↑(1 / 6 : ℝ)), ⟨z - ↑(1 / 6 : ℝ), rfl⟩, by
      rw [poincareMobiusModel_mobiusCurveMap hμ0 hμ1, sub_add_cancel]⟩

private lemma mobiusCurve_xy_pos {μ : ℝ} (hμ1 : μ < 1 / 16)
    (p : Set.range (mobiusCurveMap (Real.sqrt μ))) :
    0 < (p.1 0) ^ 2 + (p.1 1) ^ 2 := by
  obtain ⟨z, hz⟩ := p.2
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hs1 : Real.sqrt μ < 1 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num; exact hμ1
  have hr0 : 3 / 4 < 1 + Real.sqrt μ * Real.sin (2 * Real.pi * t) := by
    nlinarith [Real.sqrt_nonneg μ, Real.neg_one_le_sin (2 * Real.pi * t)]
  have hpx : p.1 0 = (1 + Real.sqrt μ * Real.sin (2 * Real.pi * t)) * Real.cos (4 * Real.pi * t) :=
    (congrFun hz 0).symm
  have hpy : p.1 1 = (1 + Real.sqrt μ * Real.sin (2 * Real.pi * t)) * Real.sin (4 * Real.pi * t) :=
    (congrFun hz 1).symm
  rw [hpx, hpy, polar_sq_sum]; positivity

/-- Radial projection of a point `(x, y, z) ∈ mobiusCurve μ` onto `Sphere1`. -/
noncomputable def radialSphereProj {μ : ℝ} (hμ1 : μ < 1 / 16)
    (p : Set.range (mobiusCurveMap (Real.sqrt μ))) : Sphere1 :=
  let x := p.1 0; let y := p.1 1; let r := Real.sqrt (x ^ 2 + y ^ 2)
  ⟨WithLp.toLp 2 ![x / r, y / r], by
    have hr := mobiusCurve_xy_pos hμ1 p
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, r]
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hr.le, div_self hr.ne']⟩

/-- The radial projection of `mobiusCurve μ` onto `Sphere1` is a connected `IsDoubleCover`. -/
theorem poincareMobiusModel_isDoubleCover {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 16) :
    IsDoubleCover (radialSphereProj hμ1) ∧
      ConnectedSpace (Set.range (mobiusCurveMap (Real.sqrt μ))) := by
  let hcurve := mobiusCurveHomeo hμ0 hμ1
  have hconn := hcurve.surjective.connectedSpace hcurve.continuous
  have hcomp : radialSphereProj hμ1 =
      unitAddCircleEquivSphere2 ∘ (fun z : UnitAddCircle ↦ (2 : ℕ) • z) ∘ hcurve.symm := by
    ext p i
    have hp : p = hcurve (hcurve.symm p) := (hcurve.apply_symm_apply p).symm
    have hpx := congrArg (fun q ↦ q.1 0) hp; have hpy := congrArg (fun q ↦ q.1 1) hp
    rw [Function.comp_apply, Function.comp_apply]
    generalize hcurve.symm p = w at *
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective w
    have hs1 : Real.sqrt μ < 1 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num; exact hμ1
    have hrad : 0 < 1 + Real.sqrt μ * Real.sin (2 * Real.pi * t) := by
      nlinarith [Real.sqrt_nonneg μ, Real.neg_one_le_sin (2 * Real.pi * t)]
    have hpx' : (hcurve (t : UnitAddCircle)).1 0 =
        (1 + Real.sqrt μ * Real.sin (2 * Real.pi * t)) * Real.cos (4 * Real.pi * t) := rfl
    have hpy' : (hcurve (t : UnitAddCircle)).1 1 =
        (1 + Real.sqrt μ * Real.sin (2 * Real.pi * t)) * Real.sin (4 * Real.pi * t) := rfl
    have hsum : (p.1 0) ^ 2 + (p.1 1) ^ 2 = (1 + Real.sqrt μ * Real.sin (2 * Real.pi * t)) ^ 2 := by
      rw [hpx, hpy, hpx', hpy']; exact polar_sq_sum _ _
    have hsqrt : Real.sqrt ((p.1 0) ^ 2 + (p.1 1) ^ 2) =
        1 + Real.sqrt μ * Real.sin (2 * Real.pi * t) := by rw [hsum, Real.sqrt_sq hrad.le]
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, Nat.cast_ofNat, unitAddCircleEquivSphere2_coe]
    dsimp only [radialSphereProj]
    fin_cases i
    · change p.1 0 / Real.sqrt (p.1 0 ^ 2 + p.1 1 ^ 2) = Real.cos (2 * Real.pi * (2 * t))
      rw [hsqrt, hpx, hpx', mul_div_cancel_left₀ _ hrad.ne']; ring_nf
    · change p.1 1 / Real.sqrt (p.1 0 ^ 2 + p.1 1 ^ 2) = Real.sin (2 * Real.pi * (2 * t))
      rw [hsqrt, hpy, hpy', mul_div_cancel_left₀ _ hrad.ne']; ring_nf
  rw [hcomp]
  exact ⟨(AddCircle.isDoubleCover_two_nsmul.homeomorph_comp
    unitAddCircleEquivSphere2).comp_homeomorph hcurve.symm, hconn⟩

/-- **Second Poincaré section indistinguishability**: for `0 < μ < 1 / 256`, `poincareLoopModel μ`
and `poincareMobiusModel μ` are both globally smooth (`ContDiff ℝ (⊤ : ℕ∞)`), have identical 3rd
iterates and identical 2D transverse Poincaré return maps on a neighborhood of `(1, 0, 0)` (hence
identical Jacobians and period-doubling multipliers `-1/8`, `-(1+μ)^3`), while
`poincareLoopModel μ` undergoes loop doubling (`IsLoopDoubledPair`) and `poincareMobiusModel μ`
undergoes connected length doubling (`IsInvariantClosedCurve` double-covering `Sphere1`). -/
theorem secondPoincareSection_indistinguishability {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 256) :
    ContDiff ℝ (⊤ : ℕ∞) (poincareLoopModel μ) ∧
      ContDiff ℝ (⊤ : ℕ∞) (poincareMobiusModel μ) ∧
      poincareSectionReturn ((poincareLoopModel μ)^[3]) =ᶠ[𝓝 ![1, 0]]
        poincareSectionReturn ((poincareMobiusModel μ)^[3]) ∧
      jacobianMatrix (poincareSectionReturn ((poincareLoopModel μ)^[3])) ![1, 0] =
        jacobianMatrix (poincareSectionReturn ((poincareMobiusModel μ)^[3])) ![1, 0] ∧
      (∃ Γ₀ Γ₁, IsLoopDoubledPair (poincareLoopModel μ) Γ₀ Γ₁) ∧
      (∃ Γ, IsInvariantClosedCurve (poincareMobiusModel μ) Γ ∧ ConnectedSpace Γ) := by
  have hμb : |μ| < 1 / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hμ16 : μ < 1 / 16 := by linarith
  exact ⟨contDiff_poincareLoopModel μ, contDiff_poincareMobiusModel μ,
    poincareSectionReturn_eventuallyEq hμb, (jacobianMatrix_poincareSectionReturn_eq hμb).1,
    ⟨_, _, poincareLoopModel_isLoopDoubledPair hμ0⟩,
    ⟨_, poincareMobiusModel_isInvariantClosedCurve hμ0 hμ16,
      (poincareMobiusModel_isDoubleCover hμ0 hμ16).2⟩⟩

end InvariantClosedCurves

end Papers.arxiv_2509_12943
