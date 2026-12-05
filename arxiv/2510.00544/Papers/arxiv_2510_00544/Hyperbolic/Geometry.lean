module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Antonio Bueno, Rafael
   López, "Extension of a problem of Euler in $\mathbb{H}^2$ and in $\mathbb{S}^2$",
   arXiv:2510.00544, https://arxiv.org/abs/2510.00544. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Hyperbolic.KleinBall
public import PaperLib.LowDimTopology.Hyperbolic.HyperbolicHexagon
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hyperbolic Plane Curve Geometry in the Lorentzian Model

This module develops the differential geometry of curves in the hyperbolic plane
`HypPlane = TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))` embedded in the 3-dimensional
Lorentz–Minkowski space `LorentzSpace = ℝ × EuclideanSpace ℝ (Fin 2)`. It sets up the polar
parametrization `hypPsi` centered at the north pole `hypNorthPole`, establishes distance and
surjectivity properties, computes first and second derivatives along coordinate curves, and derives
the coordinate expressions for intrinsic speed `hypSpeed`, moment-of-inertia energy `hypEnergy`,
unit normal vectors `hypNormal` and `hypInwardNormal`, geodesic curvature `hypCurvature` and
`hypOutwardCurvature`, and the radial unit tangent vector `hypRayTangent`.

## Main declarations

- `HypPlane`, `LorentzSpace`, `lorentzCoordEquiv`, `hypNorthPole`: ambient Lorentzian carrier,
  coordinate equivalence with `(x, y, z) ∈ ℝ³`, and the reference north pole `(0, 0, 1)`.
- `hypPsiVec`, `hypPsiVec_mem_hyperboloid`, `hypPsi`, `dist_hypPsi_northPole`,
  `exists_hypPsi_eq_of_ne_northPole`, `exists_hypPsi_eq`: polar parametrization `Ψ(u, v)`, radial
  distance identity, and surjectivity onto `ℍ² \ {N}` and `ℍ²`.
- `contDiff_hypPsiVec`, `hypPsiVecDu`, `hypPsiVecDv`, `hypPsiVec_du`, `hypPsiVec_dv`,
  `lorentzForm_hypPsiVec_du_self`, `lorentzForm_hypPsiVec_dv_self`, `lorentzForm_hypPsiVec_du_dv`:
  smoothness and partial derivatives of `Ψ`.
- `hypSpeed`, `hypEnergy`, `hypSpeed_eq_coord`, `hypEnergy_eq_coord`: intrinsic speed, energy
  functional `E_α[γ]`, and their polar coordinate formulas.
- `hypNormal`, `hypInwardNormal`, `isSpacelikeUnit_hypNormal`, `isSpacelikeUnit_hypInwardNormal`,
  `lorentzCoordEquiv_hypNormal`: unit normal fields via `TauCeti.Hyperboloid.lorentzCross` and
  their coordinate expressions.
- `hypCurvature`, `hypOutwardCurvature`, `hypOutwardCurvature_eq_neg`, `hypCurvature_eq_coord`:
  geodesic curvature and its coordinate expression.
- `hypRayTangent`, `hypRayTangent_mem_tangent`, `isSpacelikeUnit_hypRayTangent`,
  `hypRayTangent_hypPsi`, `lorentzForm_hypInwardNormal_hypRayTangent`,
  `lorentzForm_hypNormal_hypRayTangent`, `hypCurvature_eq_stationary_iff_outward`: radial geodesic
  unit tangent field and the stationary-curve curvature characterization.

## Source correspondence

Read against `arXiv:2510.00544` ("Extension of a problem of Euler in $\mathbb{H}^2$ and in
$\mathbb{S}^2$"):
- Section 1, `\eqref{eq1}` and `\eqref{k0}`: `hypEnergy`, `hypCurvature_eq_stationary_iff_outward`.
- Section 2.1, `\eqref{par-h}`–`\eqref{en-h}`: `hypPsiVec`, `hypPsi`, `dist_hypPsi_northPole`,
  `exists_hypPsi_eq_of_ne_northPole`, `hypSpeed_eq_coord`, `hypEnergy_eq_coord`.
- Section 2.1, `\eqref{nn}`–`\eqref{k1}`: `hypNormal`, `hypInwardNormal`,
  `lorentzCoordEquiv_hypNormal`, `hypCurvature`, `hypOutwardCurvature`, `hypCurvature_eq_coord`.
- Section 2.1, `\eqref{el-h22}`–`\eqref{el-h2}`: `hypRayTangent`, `hypRayTangent_hypPsi`,
  `lorentzForm_hypInwardNormal_hypRayTangent`, `hypCurvature_eq_stationary_iff_coord`.
-/

@[expose] public section

namespace Papers.arxiv_2510_00544

open Filter Set
open scoped InnerProductSpace Topology

/-! ### Hyperboloid ambient space, coordinate equivalence, and north pole -/

/-- The hyperbolic plane `ℍ²` modeled as the upper unit hyperboloid in `ℝ × ℝ²`. -/
abbrev HypPlane : Type := TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))

/-- The 3-dimensional Lorentz–Minkowski space `ℝ × ℝ²` (time coordinate first). -/
abbrev LorentzSpace : Type := ℝ × EuclideanSpace ℝ (Fin 2)

private lemma lorentzSpace_ext {p q : LorentzSpace}
    (h1 : p.1 = q.1) (h20 : p.2 0 = q.2 0) (h21 : p.2 1 = q.2 1) : p = q :=
  Prod.ext h1 (by ext i; fin_cases i <;> assumption)

private lemma vec2_eq_smul_basis (a b : ℝ) : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) =
    a • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) + b • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
  ext i; fin_cases i <;> simp

/-- Continuous linear equivalence identifying `(z, (x, y)) : LorentzSpace` with
`!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)`. -/
def lorentzCoordEquiv : LorentzSpace ≃L[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p.2 0, p.2 1, p.1]
  invFun q := (q 2, !₂[q 0, q 1])
  left_inv p := Prod.ext rfl (by ext i; fin_cases i <;> rfl)
  right_inv q := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  continuous_toFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp <| continuous_pi fun i ↦ by
      fin_cases i
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd
      · exact continuous_fst
  continuous_invFun :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).prodMk <|
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <| continuous_pi fun i ↦ by
        fin_cases i
        · exact PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0
        · exact PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1

/-- Definitional unfolding of `lorentzCoordEquiv`. -/
lemma lorentzCoordEquiv_def (p : LorentzSpace) : lorentzCoordEquiv p = !₂[p.2 0, p.2 1, p.1] := rfl

@[simp, grind =] theorem lorentzCoordEquiv_apply (p : LorentzSpace) :
    lorentzCoordEquiv p = !₂[p.2 0, p.2 1, p.1] := rfl
@[simp, grind =] theorem lorentzCoordEquiv_symm_apply (q : EuclideanSpace ℝ (Fin 3)) :
    lorentzCoordEquiv.symm q = (q 2, !₂[q 0, q 1]) := rfl

/-- Evaluation of `TauCeti.lorentzForm` in `(x, y, z)` coordinates via `lorentzCoordEquiv`. -/
theorem lorentzForm_eq_coord (p q : LorentzSpace) :
    TauCeti.lorentzForm p q =
      lorentzCoordEquiv p 0 * lorentzCoordEquiv q 0 +
        lorentzCoordEquiv p 1 * lorentzCoordEquiv q 1 -
        lorentzCoordEquiv p 2 * lorentzCoordEquiv q 2 := by
  rw [TauCeti.lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private theorem lorentzForm_plane (p q : LorentzSpace) :
    TauCeti.lorentzForm p q = p.2 0 * q.2 0 + p.2 1 * q.2 1 - p.1 * q.1 := by
  rw [TauCeti.lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- The reference north pole `N = (0, 0, 1)` of `HypPlane`. -/
noncomputable def hypNorthPole : HypPlane := TauCeti.HyperboloidSpace.origin

/-- Definitional unfolding of `hypNorthPole`. -/
lemma hypNorthPole_def : hypNorthPole = TauCeti.HyperboloidSpace.origin := rfl

@[simp, grind =] theorem val_hypNorthPole :
    ((hypNorthPole : HypPlane).toHyperboloid : LorentzSpace) = (1, 0) :=
  TauCeti.HyperboloidSpace.val_origin

@[grind =] theorem lorentzCoordEquiv_hypNorthPole :
    lorentzCoordEquiv (hypNorthPole.toHyperboloid : LorentzSpace) = !₂[0, 0, 1] := by
  rw [val_hypNorthPole, lorentzCoordEquiv_apply]; simp

/-! ### Polar parametrization `Ψ(u, v)` and distance from the north pole -/

/-- Ambient Lorentzian vector `Ψ(u, v) = (cosh u, (sinh u cos v, sinh u sin v))` in
`LorentzSpace`. -/
noncomputable def hypPsiVec (u v : ℝ) : LorentzSpace :=
  (Real.cosh u, !₂[Real.sinh u * Real.cos v, Real.sinh u * Real.sin v])

/-- Definitional unfolding of `hypPsiVec`. -/
lemma hypPsiVec_def (u v : ℝ) :
    hypPsiVec u v = (Real.cosh u, !₂[Real.sinh u * Real.cos v, Real.sinh u * Real.sin v]) := rfl

@[simp, grind =] theorem hypPsiVec_fst (u v : ℝ) : (hypPsiVec u v).1 = Real.cosh u := rfl
@[simp, grind =] theorem hypPsiVec_snd_zero (u v : ℝ) :
    (hypPsiVec u v).2 0 = Real.sinh u * Real.cos v := rfl
@[simp, grind =] theorem hypPsiVec_snd_one (u v : ℝ) :
    (hypPsiVec u v).2 1 = Real.sinh u * Real.sin v := rfl

@[simp, grind =] theorem lorentzCoordEquiv_hypPsiVec (u v : ℝ) :
    lorentzCoordEquiv (hypPsiVec u v) =
      !₂[Real.sinh u * Real.cos v, Real.sinh u * Real.sin v, Real.cosh u] := rfl

/-- Every point `hypPsiVec u v` lies on the upper unit hyperboloid. -/
theorem hypPsiVec_mem_hyperboloid (u v : ℝ) :
    hypPsiVec u v ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)) := by
  rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  refine ⟨Real.cosh_pos u, ?_⟩
  simp only [hypPsiVec_fst, hypPsiVec_snd_zero, hypPsiVec_snd_one, Real.norm_eq_abs, sq_abs]
  exact calc
    _ = Real.cosh u ^ 2 - Real.sinh u ^ 2 * (Real.cos v ^ 2 + Real.sin v ^ 2) := by ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.cosh_sq_sub_sinh_sq]

/-- Polar parametrization `Ψ : ℝ × ℝ → HypPlane` centered at `hypNorthPole`. -/
noncomputable def hypPsi (u v : ℝ) : HypPlane :=
  TauCeti.HyperboloidSpace.ofHyperboloid ⟨hypPsiVec u v, hypPsiVec_mem_hyperboloid u v⟩

/-- Definitional unfolding of `hypPsi`. -/
lemma hypPsi_def (u v : ℝ) : hypPsi u v =
    TauCeti.HyperboloidSpace.ofHyperboloid ⟨hypPsiVec u v, hypPsiVec_mem_hyperboloid u v⟩ := rfl

@[simp, grind =] theorem val_hypPsi (u v : ℝ) :
    ((hypPsi u v).toHyperboloid : LorentzSpace) = hypPsiVec u v := rfl

@[simp, grind =] theorem hypPsi_zero (v : ℝ) : hypPsi 0 v = hypNorthPole :=
  TauCeti.HyperboloidSpace.ext <| by
    rw [val_hypPsi, val_hypNorthPole]; exact lorentzSpace_ext (by simp) (by simp) (by simp)

/-- Intrinsic hyperbolic distance from `hypPsi u v` to `hypNorthPole` for `0 ≤ u`. -/
theorem dist_hypPsi_northPole {u : ℝ} (hu : 0 ≤ u) (v : ℝ) :
    dist (hypPsi u v) hypNorthPole = u := by
  rw [dist_comm, hypNorthPole_def, TauCeti.HyperboloidSpace.dist_origin_left, val_hypPsi,
    hypPsiVec_fst, Real.arcosh_cosh hu]

/-- Intrinsic hyperbolic distance from `hypPsi u v` to `hypNorthPole` for arbitrary `u : ℝ`. -/
theorem dist_hypPsi_northPole_eq_abs (u v : ℝ) : dist (hypPsi u v) hypNorthPole = |u| := by
  rw [dist_comm, hypNorthPole_def, TauCeti.HyperboloidSpace.dist_origin_left, val_hypPsi,
    hypPsiVec_fst, ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg u)]

/-- `hypPsi u v` equals `hypNorthPole` if and only if `u = 0`. -/
theorem hypPsi_eq_northPole_iff {u v : ℝ} : hypPsi u v = hypNorthPole ↔ u = 0 := by
  rw [← dist_eq_zero, dist_hypPsi_northPole_eq_abs, abs_eq_zero]

/-- Surjectivity of `hypPsi` onto `HypPlane \ {hypNorthPole}` with `u > 0`. -/
theorem exists_hypPsi_eq_of_ne_northPole {p : HypPlane} (hp : p ≠ hypNorthPole) :
    ∃ u > 0, ∃ v : ℝ, hypPsi u v = p := by
  let u : ℝ := dist p hypNorthPole
  have hu : 0 < u := dist_pos.mpr hp
  have hcosh : Real.cosh u = (p.toHyperboloid : LorentzSpace).1 := by
    dsimp only [u]; rw [hypNorthPole_def, TauCeti.HyperboloidSpace.cosh_dist_origin_right]
  have htime : Real.cosh u ^ 2 = 1 + ((p.toHyperboloid : LorentzSpace).2 0 ^ 2 +
      (p.toHyperboloid : LorentzSpace).2 1 ^ 2) := by
    have h := p.time_sq; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← hcosh] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hsinh_sq : Real.sinh u ^ 2 = (p.toHyperboloid : LorentzSpace).2 0 ^ 2 +
      (p.toHyperboloid : LorentzSpace).2 1 ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq u]
  let z : ℂ := ⟨(p.toHyperboloid : LorentzSpace).2 0, (p.toHyperboloid : LorentzSpace).2 1⟩
  have hz_norm : ‖z‖ = Real.sinh u := by
    rw [Complex.norm_def, Complex.normSq_apply, show z.re * z.re + z.im * z.im = Real.sinh u ^ 2
      from by dsimp only [z]; linarith, Real.sqrt_sq (Real.sinh_pos_iff.mpr hu).le]
  exact ⟨u, hu, Complex.arg z, TauCeti.HyperboloidSpace.ext <| by
    rw [val_hypPsi]
    exact lorentzSpace_ext hcosh (by rw [hypPsiVec_snd_zero, ← hz_norm, Complex.norm_mul_cos_arg z])
      (by rw [hypPsiVec_snd_one, ← hz_norm, Complex.norm_mul_sin_arg z])⟩

/-- Global surjectivity of `hypPsi` onto `HypPlane` with `u ≥ 0`. -/
theorem exists_hypPsi_eq (p : HypPlane) : ∃ u ≥ 0, ∃ v : ℝ, hypPsi u v = p := by
  rcases eq_or_ne p hypNorthPole with rfl | hp
  · exact ⟨0, le_rfl, 0, hypPsi_zero 0⟩
  · obtain ⟨u, hu, v, hv⟩ := exists_hypPsi_eq_of_ne_northPole hp; exact ⟨u, hu.le, v, hv⟩

/-! ### Smoothness and partial derivatives of `hypPsiVec` -/

/-- Smoothness (`C^ω` / `ContDiff ℝ ⊤`) of the polar parametrization `hypPsiVec`. -/
theorem contDiff_hypPsiVec : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ hypPsiVec q.1 q.2) := by
  rw [show (fun q : ℝ × ℝ ↦ hypPsiVec q.1 q.2) = fun q : ℝ × ℝ ↦
      (Real.cosh q.1, (Real.sinh q.1 * Real.cos q.2) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (Real.sinh q.1 * Real.sin q.2) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) from
    funext fun q ↦ Prod.ext rfl (vec2_eq_smul_basis _ _)]
  exact (Real.contDiff_cosh.comp contDiff_fst).prodMk <|
    (((Real.contDiff_sinh.comp contDiff_fst).mul
      (Real.contDiff_cos.comp contDiff_snd)).smul contDiff_const).add
      (((Real.contDiff_sinh.comp contDiff_fst).mul
        (Real.contDiff_sin.comp contDiff_snd)).smul contDiff_const)

/-- Radial partial derivative `∂Ψ/∂u` of `hypPsiVec`. -/
noncomputable def hypPsiVecDu (u v : ℝ) : LorentzSpace :=
  (Real.sinh u, !₂[Real.cosh u * Real.cos v, Real.cosh u * Real.sin v])

/-- Definitional unfolding of `hypPsiVecDu`. -/
lemma hypPsiVecDu_def (u v : ℝ) :
    hypPsiVecDu u v = (Real.sinh u, !₂[Real.cosh u * Real.cos v, Real.cosh u * Real.sin v]) := rfl

@[simp, grind =] theorem hypPsiVecDu_fst (u v : ℝ) : (hypPsiVecDu u v).1 = Real.sinh u := rfl
@[simp, grind =] theorem hypPsiVecDu_snd_zero (u v : ℝ) :
    (hypPsiVecDu u v).2 0 = Real.cosh u * Real.cos v := rfl
@[simp, grind =] theorem hypPsiVecDu_snd_one (u v : ℝ) :
    (hypPsiVecDu u v).2 1 = Real.cosh u * Real.sin v := rfl

@[simp, grind =] theorem lorentzCoordEquiv_hypPsiVecDu (u v : ℝ) :
    lorentzCoordEquiv (hypPsiVecDu u v) =
      !₂[Real.cosh u * Real.cos v, Real.cosh u * Real.sin v, Real.sinh u] := rfl

/-- Angular partial derivative `∂Ψ/∂v` of `hypPsiVec`. -/
noncomputable def hypPsiVecDv (u v : ℝ) : LorentzSpace :=
  (0, !₂[-Real.sinh u * Real.sin v, Real.sinh u * Real.cos v])

/-- Definitional unfolding of `hypPsiVecDv`. -/
lemma hypPsiVecDv_def (u v : ℝ) :
    hypPsiVecDv u v = (0, !₂[-Real.sinh u * Real.sin v, Real.sinh u * Real.cos v]) := rfl

@[simp, grind =] theorem hypPsiVecDv_fst (u v : ℝ) : (hypPsiVecDv u v).1 = 0 := rfl
@[simp, grind =] theorem hypPsiVecDv_snd_zero (u v : ℝ) :
    (hypPsiVecDv u v).2 0 = -Real.sinh u * Real.sin v := rfl
@[simp, grind =] theorem hypPsiVecDv_snd_one (u v : ℝ) :
    (hypPsiVecDv u v).2 1 = Real.sinh u * Real.cos v := rfl

@[simp, grind =] theorem lorentzCoordEquiv_hypPsiVecDv (u v : ℝ) :
    lorentzCoordEquiv (hypPsiVecDv u v) =
      !₂[-Real.sinh u * Real.sin v, Real.sinh u * Real.cos v, 0] := rfl

/-- Chain rule for `s ↦ hypPsiVec (u s) (v s)` when `u` and `v` are differentiable at `t`. -/
theorem hasDerivAt_hypPsiVec_comp {u v : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    HasDerivAt (fun s ↦ hypPsiVec (u s) (v s))
      (deriv u t • hypPsiVecDu (u t) (v t) + deriv v t • hypPsiVecDv (u t) (v t)) t := by
  let eT : LorentzSpace := (1, 0); let eX : LorentzSpace := (0, !₂[1, 0])
  let eY : LorentzSpace := (0, !₂[0, 1])
  have hsum := (((Real.hasDerivAt_cosh (u t)).comp t hu.hasDerivAt).smul_const eT).add
    ((((Real.hasDerivAt_sinh (u t)).comp t hu.hasDerivAt).mul
      ((Real.hasDerivAt_cos (v t)).comp t hv.hasDerivAt)).smul_const eX) |>.add
    ((((Real.hasDerivAt_sinh (u t)).comp t hu.hasDerivAt).mul
      ((Real.hasDerivAt_sin (v t)).comp t hv.hasDerivAt)).smul_const eY)
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp; refine lorentzSpace_ext ?_ ?_ ?_ <;> simp [eT, eX, eY]
  · refine lorentzSpace_ext ?_ ?_ ?_ <;> simp [eT, eX, eY] <;> ring

/-- Partial derivative of `hypPsiVec` with respect to `u`. -/
theorem hasDerivAt_hypPsiVec_fst (u v : ℝ) :
    HasDerivAt (fun s ↦ hypPsiVec s v) (hypPsiVecDu u v) u := by
  simpa using hasDerivAt_hypPsiVec_comp differentiableAt_id (differentiableAt_const v)

/-- `deriv` of `s ↦ hypPsiVec s v` at `u` equals `hypPsiVecDu u v`. -/
theorem hypPsiVec_du (u v : ℝ) : deriv (fun s ↦ hypPsiVec s v) u = hypPsiVecDu u v :=
  (hasDerivAt_hypPsiVec_fst u v).deriv

/-- Partial derivative of `hypPsiVec` with respect to `v`. -/
theorem hasDerivAt_hypPsiVec_snd (u v : ℝ) :
    HasDerivAt (fun s ↦ hypPsiVec u s) (hypPsiVecDv u v) v := by
  simpa using hasDerivAt_hypPsiVec_comp (differentiableAt_const u) differentiableAt_id

/-- `deriv` of `s ↦ hypPsiVec u s` at `v` equals `hypPsiVecDv u v`. -/
theorem hypPsiVec_dv (u v : ℝ) : deriv (fun s ↦ hypPsiVec u s) v = hypPsiVecDv u v :=
  (hasDerivAt_hypPsiVec_snd u v).deriv

/-- `hypPsiVecDu u v` has unit spacelike Lorentz norm `1`. -/
@[grind =] theorem lorentzForm_hypPsiVecDu_self (u v : ℝ) :
    TauCeti.lorentzForm (hypPsiVecDu u v) (hypPsiVecDu u v) = 1 := by
  rw [lorentzForm_plane]; simp only [hypPsiVecDu_fst, hypPsiVecDu_snd_zero, hypPsiVecDu_snd_one]
  exact calc
    _ = Real.cosh u ^ 2 * (Real.cos v ^ 2 + Real.sin v ^ 2) - Real.sinh u ^ 2 := by ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.cosh_sq_sub_sinh_sq]

/-- `deriv (fun s ↦ hypPsiVec s v) u` has unit spacelike Lorentz norm `1`. -/
theorem lorentzForm_hypPsiVec_du_self (u v : ℝ) :
    TauCeti.lorentzForm (deriv (fun s ↦ hypPsiVec s v) u)
      (deriv (fun s ↦ hypPsiVec s v) u) = 1 := by rw [hypPsiVec_du, lorentzForm_hypPsiVecDu_self]

/-- `hypPsiVecDv u v` has Lorentz square norm `sinh(u)^2`. -/
@[grind =] theorem lorentzForm_hypPsiVecDv_self (u v : ℝ) :
    TauCeti.lorentzForm (hypPsiVecDv u v) (hypPsiVecDv u v) = Real.sinh u ^ 2 := by
  rw [lorentzForm_plane]; simp only [hypPsiVecDv_fst, hypPsiVecDv_snd_zero, hypPsiVecDv_snd_one]
  calc
    _ = Real.sinh u ^ 2 * (Real.cos v ^ 2 + Real.sin v ^ 2) := by ring
    _ = Real.sinh u ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- `deriv (fun s ↦ hypPsiVec u s) v` has Lorentz square norm `sinh(u)^2`. -/
theorem lorentzForm_hypPsiVec_dv_self (u v : ℝ) :
    TauCeti.lorentzForm (deriv (fun s ↦ hypPsiVec u s) v)
      (deriv (fun s ↦ hypPsiVec u s) v) = Real.sinh u ^ 2 := by
  rw [hypPsiVec_dv, lorentzForm_hypPsiVecDv_self]

/-- `hypPsiVecDu u v` and `hypPsiVecDv u v` are Lorentz-orthogonal. -/
@[grind =] theorem lorentzForm_hypPsiVecDu_hypPsiVecDv (u v : ℝ) :
    TauCeti.lorentzForm (hypPsiVecDu u v) (hypPsiVecDv u v) = 0 := by
  rw [lorentzForm_plane]
  simp only [hypPsiVecDu_fst, hypPsiVecDu_snd_zero, hypPsiVecDu_snd_one,
    hypPsiVecDv_fst, hypPsiVecDv_snd_zero, hypPsiVecDv_snd_one]
  ring

/-- `deriv (fun s ↦ hypPsiVec s v) u` and `deriv (fun s ↦ hypPsiVec u s) v` are
Lorentz-orthogonal. -/
theorem lorentzForm_hypPsiVec_du_dv (u v : ℝ) :
    TauCeti.lorentzForm (deriv (fun s ↦ hypPsiVec s v) u)
      (deriv (fun s ↦ hypPsiVec u s) v) = 0 := by
  rw [hypPsiVec_du, hypPsiVec_dv, lorentzForm_hypPsiVecDu_hypPsiVecDv]

/-- `hypPsiVec u v` and `hypPsiVecDu u v` are Lorentz-orthogonal. -/
@[grind =] theorem lorentzForm_hypPsiVec_du (u v : ℝ) :
    TauCeti.lorentzForm (hypPsiVec u v) (hypPsiVecDu u v) = 0 := by
  rw [lorentzForm_plane]
  simp only [hypPsiVec_fst, hypPsiVec_snd_zero, hypPsiVec_snd_one,
    hypPsiVecDu_fst, hypPsiVecDu_snd_zero, hypPsiVecDu_snd_one]
  exact calc
    _ = Real.sinh u * Real.cosh u * (Real.cos v ^ 2 + Real.sin v ^ 2 - 1) := by ring
    _ = 0 := by rw [Real.cos_sq_add_sin_sq, sub_self, mul_zero]

/-- `hypPsiVec u v` and `hypPsiVecDv u v` are Lorentz-orthogonal. -/
@[grind =] theorem lorentzForm_hypPsiVec_dv (u v : ℝ) :
    TauCeti.lorentzForm (hypPsiVec u v) (hypPsiVecDv u v) = 0 := by
  rw [lorentzForm_plane]
  simp only [hypPsiVec_fst, hypPsiVec_snd_zero, hypPsiVec_snd_one,
    hypPsiVecDv_fst, hypPsiVecDv_snd_zero, hypPsiVecDv_snd_one]
  ring

/-! ### Curve speed, energy functional, normal vectors, and geodesic curvature -/

/-- Intrinsic Lorentzian speed `|γ'(t)|_{-1} = √⟨γ'(t), γ'(t)⟩_{-1}` of a curve
`γ : ℝ → HypPlane` at parameter `t`. -/
noncomputable def hypSpeed (γ : ℝ → HypPlane) (t : ℝ) : ℝ :=
  Real.sqrt (TauCeti.lorentzForm (deriv (fun s ↦ (γ s).toHyperboloid.1) t)
    (deriv (fun s ↦ (γ s).toHyperboloid.1) t))

/-- Definitional unfolding of `hypSpeed`. -/
lemma hypSpeed_def (γ : ℝ → HypPlane) (t : ℝ) : hypSpeed γ t =
    Real.sqrt (TauCeti.lorentzForm (deriv (fun s ↦ (γ s).toHyperboloid.1) t)
      (deriv (fun s ↦ (γ s).toHyperboloid.1) t)) := rfl

/-- `hypSpeed γ t` is always nonnegative. -/
theorem hypSpeed_nonneg (γ : ℝ → HypPlane) (t : ℝ) : 0 ≤ hypSpeed γ t := Real.sqrt_nonneg _

/-- Intrinsic `α`-moment-of-inertia energy `E_α[γ] = ∫_a^b dist(γ(t), N)^α |γ'(t)|_{-1} dt`. -/
noncomputable def hypEnergy (α : ℝ) (γ : ℝ → HypPlane) (a b : ℝ) : ℝ :=
  ∫ t in a..b, dist (γ t) hypNorthPole ^ α * hypSpeed γ t

/-- Definitional unfolding of `hypEnergy`. -/
lemma hypEnergy_def (α : ℝ) (γ : ℝ → HypPlane) (a b : ℝ) :
    hypEnergy α γ a b = ∫ t in a..b, dist (γ t) hypNorthPole ^ α * hypSpeed γ t := rfl

/-- Velocity vector of a polar-parametrized curve `s ↦ hypPsi (u s) (v s)`. -/
theorem deriv_hypPsi_comp {u v : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    deriv (fun s ↦ (hypPsi (u s) (v s)).toHyperboloid.1) t =
      deriv u t • hypPsiVecDu (u t) (v t) + deriv v t • hypPsiVecDv (u t) (v t) :=
  (hasDerivAt_hypPsiVec_comp hu hv).deriv

/-- Coordinate speed formula `|γ'(t)|_{-1} = √(u'(t)^2 + sinh(u(t))^2 v'(t)^2)` at a point of
differentiability. -/
theorem hypSpeed_hypPsi {u v : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    hypSpeed (fun s ↦ hypPsi (u s) (v s)) t =
      Real.sqrt (deriv u t ^ 2 + Real.sinh (u t) ^ 2 * deriv v t ^ 2) := by
  rw [hypSpeed_def, deriv_hypPsi_comp hu hv]
  have h12 := lorentzForm_hypPsiVecDu_hypPsiVecDv (u t) (v t)
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    lorentzForm_hypPsiVecDu_self, lorentzForm_hypPsiVecDv_self, h12,
    show TauCeti.lorentzForm (hypPsiVecDv (u t) (v t)) (hypPsiVecDu (u t) (v t)) = 0 from by
      rw [TauCeti.lorentzForm_comm, h12]]
  ring_nf

/-- Coordinate speed formula for any curve `γ` agreeing with `s ↦ hypPsi (u s) (v s)` on `Icc a b`
at an interior point `t ∈ Ioo a b`. -/
theorem hypSpeed_eq_coord (γ : ℝ → HypPlane) {u v : ℝ → ℝ} {a b t : ℝ}
    (hγ : ∀ s ∈ Set.Icc a b, γ s = hypPsi (u s) (v s))
    (hu : DifferentiableOn ℝ u (Set.Icc a b)) (hv : DifferentiableOn ℝ v (Set.Icc a b))
    (ht : t ∈ Set.Ioo a b) :
    hypSpeed γ t = Real.sqrt (deriv u t ^ 2 + Real.sinh (u t) ^ 2 * deriv v t ^ 2) := by
  have hev : (fun s ↦ (γ s).toHyperboloid.1) =ᶠ[𝓝 t]
      fun s ↦ (hypPsi (u s) (v s)).toHyperboloid.1 :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
      congrArg (fun p : HypPlane ↦ p.toHyperboloid.1) (hγ s (Set.Ioo_subset_Icc_self hs))
  rw [hypSpeed_def, hev.deriv_eq, ← hypSpeed_def, hypSpeed_hypPsi
    ((hu.mono Set.Ioo_subset_Icc_self).differentiableAt (Ioo_mem_nhds ht.1 ht.2))
    ((hv.mono Set.Ioo_subset_Icc_self).differentiableAt (Ioo_mem_nhds ht.1 ht.2))]

/-- Coordinate energy formula on `[a, b]` (`a ≤ b`) when `u > 0` on `[a, b]` and `u, v` are
differentiable on `[a, b]`. -/
theorem hypEnergy_eq_coord {α a b : ℝ} (hab : a ≤ b) (γ : ℝ → HypPlane) {u v : ℝ → ℝ}
    (hγ : ∀ s ∈ Set.Icc a b, γ s = hypPsi (u s) (v s))
    (hu : DifferentiableOn ℝ u (Set.Icc a b)) (hv : DifferentiableOn ℝ v (Set.Icc a b))
    (hu_pos : ∀ t ∈ Set.Icc a b, 0 < u t) :
    hypEnergy α γ a b =
      ∫ t in a..b, u t ^ α * Real.sqrt (deriv u t ^ 2 + Real.sinh (u t) ^ 2 * deriv v t ^ 2) := by
  rw [hypEnergy_def]
  refine intervalIntegral.integral_congr_Ioo_of_le hab fun t ht ↦ ?_
  rw [hγ t (Set.Ioo_subset_Icc_self ht),
    dist_hypPsi_northPole (hu_pos t (Set.Ioo_subset_Icc_self ht)).le (v t),
    hypSpeed_eq_coord γ hγ hu hv ht]

/-- Coordinate energy formula for `s ↦ hypPsi (u s) (v s)` when `u, v` are globally differentiable
and `u ≥ 0`. -/
theorem hypEnergy_hypPsi {α a b : ℝ} {u v : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (hu_nonneg : ∀ t, 0 ≤ u t) :
    hypEnergy α (fun s ↦ hypPsi (u s) (v s)) a b =
      ∫ t in a..b, u t ^ α * Real.sqrt (deriv u t ^ 2 + Real.sinh (u t) ^ 2 * deriv v t ^ 2) := by
  rw [hypEnergy_def]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [dist_hypPsi_northPole (hu_nonneg t) (v t), hypSpeed_hypPsi (hu t) (hv t)]

/-- Outward unit normal vector `(γ'(t) ×_{-1} γ(t)) / |γ'(t)|_{-1}` of a curve `γ : ℝ → HypPlane`
in `LorentzSpace`. -/
noncomputable def hypNormal (γ : ℝ → HypPlane) (t : ℝ) : LorentzSpace :=
  (hypSpeed γ t)⁻¹ •
    TauCeti.Hyperboloid.lorentzCross (deriv (fun s ↦ (γ s).toHyperboloid.1) t)
      (γ t).toHyperboloid.1

/-- Definitional unfolding of `hypNormal`. -/
lemma hypNormal_def (γ : ℝ → HypPlane) (t : ℝ) : hypNormal γ t =
    (hypSpeed γ t)⁻¹ •
      TauCeti.Hyperboloid.lorentzCross (deriv (fun s ↦ (γ s).toHyperboloid.1) t)
        (γ t).toHyperboloid.1 := rfl

/-- Inward unit normal vector `-hypNormal γ t` (pointing toward `hypNorthPole`). -/
noncomputable def hypInwardNormal (γ : ℝ → HypPlane) (t : ℝ) : LorentzSpace := -hypNormal γ t

/-- Definitional unfolding of `hypInwardNormal`. -/
lemma hypInwardNormal_def (γ : ℝ → HypPlane) (t : ℝ) : hypInwardNormal γ t = -hypNormal γ t := rfl

/-- `hypNormal γ t` is Lorentz-orthogonal to the position vector `(γ t).toHyperboloid.1`. -/
@[grind =] theorem lorentzForm_hypNormal_pos (γ : ℝ → HypPlane) (t : ℝ) :
    TauCeti.lorentzForm (hypNormal γ t) (γ t).toHyperboloid.1 = 0 := by
  rw [hypNormal_def, map_smul, smul_apply, smul_eq_mul,
    TauCeti.Hyperboloid.lorentzForm_lorentzCross_right, mul_zero]

/-- `hypNormal γ t` is Lorentz-orthogonal to the velocity vector. -/
@[grind =] theorem lorentzForm_hypNormal_vel (γ : ℝ → HypPlane) (t : ℝ) :
    TauCeti.lorentzForm (hypNormal γ t) (deriv (fun s ↦ (γ s).toHyperboloid.1) t) = 0 := by
  rw [hypNormal_def, map_smul, smul_apply, smul_eq_mul,
    TauCeti.Hyperboloid.lorentzForm_lorentzCross_left, mul_zero]

/-- `hypInwardNormal γ t` is Lorentz-orthogonal to the position vector. -/
@[grind =] theorem lorentzForm_hypInwardNormal_pos (γ : ℝ → HypPlane) (t : ℝ) :
    TauCeti.lorentzForm (hypInwardNormal γ t) (γ t).toHyperboloid.1 = 0 := by
  rw [hypInwardNormal_def, map_neg, neg_apply, lorentzForm_hypNormal_pos, neg_zero]

/-- `hypInwardNormal γ t` is Lorentz-orthogonal to the velocity vector. -/
@[grind =] theorem lorentzForm_hypInwardNormal_vel (γ : ℝ → HypPlane) (t : ℝ) :
    TauCeti.lorentzForm (hypInwardNormal γ t) (deriv (fun s ↦ (γ s).toHyperboloid.1) t) = 0 := by
  rw [hypInwardNormal_def, map_neg, neg_apply, lorentzForm_hypNormal_vel, neg_zero]

private theorem lorentzForm_pos_deriv_eq_zero {γ : ℝ → HypPlane} {t : ℝ}
    (hγ : DifferentiableAt ℝ (fun s ↦ (γ s).toHyperboloid.1) t) :
    TauCeti.lorentzForm (γ t).toHyperboloid.1 (deriv (fun s ↦ (γ s).toHyperboloid.1) t) = 0 := by
  have hderiv := (TauCeti.hasFDerivAt_minkowskiNormSq
    (γ t).toHyperboloid.1).comp_hasDerivAt t hγ.hasDerivAt
  have hzero : deriv (TauCeti.minkowskiNormSq ∘ fun s ↦ (γ s).toHyperboloid.1) t = 0 := by
    rw [show (TauCeti.minkowskiNormSq ∘ fun s ↦ (γ s).toHyperboloid.1) = fun _ ↦ (1 : ℝ) from
      funext fun s ↦ (γ s).minkowskiNormSq_eq_one]
    simp
  rw [hderiv.deriv] at hzero
  have hzero' : (-2 : ℝ) * TauCeti.lorentzForm (γ t).toHyperboloid.1
      (deriv (fun s ↦ (γ s).toHyperboloid.1) t) = 0 := by simpa using hzero
  linarith

/-- Whenever `γ` is differentiable and regular (`hypSpeed γ t ≠ 0`), `hypNormal γ t` is a unit
spacelike normal. -/
theorem isSpacelikeUnit_hypNormal {γ : ℝ → HypPlane} {t : ℝ}
    (hγ : DifferentiableAt ℝ (fun s ↦ (γ s).toHyperboloid.1) t) (hs : hypSpeed γ t ≠ 0) :
    TauCeti.Hyperboloid.IsSpacelikeUnit (hypNormal γ t) := by
  rw [TauCeti.Hyperboloid.isSpacelikeUnit_iff, hypNormal_def]
  simp only [map_smul, smul_apply, smul_eq_mul,
    TauCeti.Hyperboloid.lorentzForm_lorentzCross_self]
  have horth : TauCeti.lorentzForm (deriv (fun s ↦ (γ s).toHyperboloid.1) t)
      (γ t).toHyperboloid.1 = 0 := by
    rw [TauCeti.lorentzForm_comm, lorentzForm_pos_deriv_eq_zero hγ]
  have hvel_nonneg : 0 ≤ TauCeti.lorentzForm (deriv (fun s ↦ (γ s).toHyperboloid.1) t)
      (deriv (fun s ↦ (γ s).toHyperboloid.1) t) := by
    by_contra hlt; push Not at hlt
    exact hs (by rw [hypSpeed_def]; exact Real.sqrt_eq_zero_of_nonpos hlt.le)
  have hvel : TauCeti.lorentzForm (deriv (fun s ↦ (γ s).toHyperboloid.1) t)
      (deriv (fun s ↦ (γ s).toHyperboloid.1) t) = hypSpeed γ t ^ 2 := by
    rw [hypSpeed_def, Real.sq_sqrt hvel_nonneg]
  rw [horth, (γ t).lorentzForm_self_eq_neg_one, hvel]; field_simp [hs]; ring

/-- Whenever `γ` is differentiable and regular (`hypSpeed γ t ≠ 0`), `hypInwardNormal γ t` is a
unit spacelike normal. -/
theorem isSpacelikeUnit_hypInwardNormal {γ : ℝ → HypPlane} {t : ℝ}
    (hγ : DifferentiableAt ℝ (fun s ↦ (γ s).toHyperboloid.1) t) (hs : hypSpeed γ t ≠ 0) :
    TauCeti.Hyperboloid.IsSpacelikeUnit (hypInwardNormal γ t) := by
  rw [hypInwardNormal_def, TauCeti.Hyperboloid.isSpacelikeUnit_neg_iff]
  exact isSpacelikeUnit_hypNormal hγ hs

private noncomputable def hypPsiCrossVec (u u' v v' : ℝ) : LorentzSpace :=
  (Real.sinh u ^ 2 * v',
    !₂[u' * Real.sin v + Real.sinh u * Real.cosh u * v' * Real.cos v,
      Real.sinh u * Real.cosh u * v' * Real.sin v - u' * Real.cos v])

private theorem lorentzCross_hypPsi_deriv {u v : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    TauCeti.Hyperboloid.lorentzCross (deriv (fun s ↦ (hypPsi (u s) (v s)).toHyperboloid.1) t)
        (hypPsi (u t) (v t)).toHyperboloid.1 =
      hypPsiCrossVec (u t) (deriv u t) (v t) (deriv v t) := by
  rw [deriv_hypPsi_comp hu hv, val_hypPsi]
  have hcs := Real.cosh_sq_sub_sinh_sq (u t)
  have hsc := Real.cos_sq_add_sin_sq (v t)
  refine lorentzSpace_ext ?_ ?_ ?_
  · rw [TauCeti.Hyperboloid.lorentzCross_fst]
    simp only [hypPsiCrossVec, Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hypPsiVec_snd_zero, hypPsiVec_snd_one, hypPsiVecDu_snd_zero,
      hypPsiVecDu_snd_one, hypPsiVecDv_snd_zero, hypPsiVecDv_snd_one]
    exact calc
      _ = Real.sinh (u t) ^ 2 * deriv v t * (Real.cos (v t) ^ 2 + Real.sin (v t) ^ 2) := by ring
      _ = _ := by rw [hsc, mul_one]
  · rw [TauCeti.Hyperboloid.lorentzCross_snd_zero]
    simp only [hypPsiCrossVec, Matrix.cons_val_zero, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
      Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hypPsiVec_fst,
      hypPsiVec_snd_one, hypPsiVecDu_fst, hypPsiVecDu_snd_one, hypPsiVecDv_fst, hypPsiVecDv_snd_one]
    exact calc
      _ = deriv u t * Real.sin (v t) * (Real.cosh (u t) ^ 2 - Real.sinh (u t) ^ 2) +
            Real.sinh (u t) * Real.cosh (u t) * deriv v t * Real.cos (v t) := by ring
      _ = _ := by rw [hcs, mul_one]
  · rw [TauCeti.Hyperboloid.lorentzCross_snd_one]
    simp only [hypPsiCrossVec, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.fst_add,
      Prod.smul_fst, Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hypPsiVec_fst, hypPsiVec_snd_zero, hypPsiVecDu_fst, hypPsiVecDu_snd_zero, hypPsiVecDv_fst,
      hypPsiVecDv_snd_zero]
    exact calc
      _ = Real.sinh (u t) * Real.cosh (u t) * deriv v t * Real.sin (v t) -
            deriv u t * Real.cos (v t) * (Real.cosh (u t) ^ 2 - Real.sinh (u t) ^ 2) := by ring
      _ = _ := by rw [hcs, mul_one]

/-- Exact coordinate formula for `lorentzCoordEquiv (hypNormal (fun s ↦ hypPsi (u s) (v s)) t)`.
-/
theorem lorentzCoordEquiv_hypNormal {u v : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    lorentzCoordEquiv (hypNormal (fun s ↦ hypPsi (u s) (v s)) t) =
      !₂[(deriv u t * Real.sin (v t) + Real.sinh (u t) * Real.cosh (u t) * deriv v t *
            Real.cos (v t)) / hypSpeed (fun s ↦ hypPsi (u s) (v s)) t,
        (Real.sinh (u t) * Real.cosh (u t) * deriv v t * Real.sin (v t) -
            deriv u t * Real.cos (v t)) / hypSpeed (fun s ↦ hypPsi (u s) (v s)) t,
        (Real.sinh (u t) ^ 2 * deriv v t) / hypSpeed (fun s ↦ hypPsi (u s) (v s)) t] := by
  rw [hypNormal_def, lorentzCross_hypPsi_deriv hu hv, hypPsiCrossVec, lorentzCoordEquiv_apply]
  ext i; fin_cases i <;> simp [inv_mul_eq_div]

/-- Exact coordinate formula for
`lorentzCoordEquiv (hypInwardNormal (fun s ↦ hypPsi (u s) (v s)) t)`. -/
theorem lorentzCoordEquiv_hypInwardNormal {u v : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    lorentzCoordEquiv (hypInwardNormal (fun s ↦ hypPsi (u s) (v s)) t) =
      !₂[-(deriv u t * Real.sin (v t) + Real.sinh (u t) * Real.cosh (u t) * deriv v t *
            Real.cos (v t)) / hypSpeed (fun s ↦ hypPsi (u s) (v s)) t,
        -(Real.sinh (u t) * Real.cosh (u t) * deriv v t * Real.sin (v t) -
            deriv u t * Real.cos (v t)) / hypSpeed (fun s ↦ hypPsi (u s) (v s)) t,
        -(Real.sinh (u t) ^ 2 * deriv v t) / hypSpeed (fun s ↦ hypPsi (u s) (v s)) t] := by
  rw [hypInwardNormal_def, map_neg, lorentzCoordEquiv_hypNormal hu hv]
  ext i; fin_cases i <;> simp [neg_div] <;> ring

/-- Geodesic curvature `κ(t) = ⟨γ''(t), n_inward(t)⟩_{-1} / |γ'(t)|_{-1}^2` of a curve
`γ : ℝ → HypPlane` with respect to the inward unit normal `hypInwardNormal`. -/
noncomputable def hypCurvature (γ : ℝ → HypPlane) (t : ℝ) : ℝ :=
  TauCeti.lorentzForm (deriv (deriv (fun s ↦ (γ s).toHyperboloid.1)) t) (hypInwardNormal γ t) /
    hypSpeed γ t ^ 2

/-- Definitional unfolding of `hypCurvature`. -/
lemma hypCurvature_def (γ : ℝ → HypPlane) (t : ℝ) : hypCurvature γ t =
    TauCeti.lorentzForm (deriv (deriv (fun s ↦ (γ s).toHyperboloid.1)) t) (hypInwardNormal γ t) /
      hypSpeed γ t ^ 2 := rfl

/-- Geodesic curvature `κ_out(t) = ⟨γ''(t), n(t)⟩_{-1} / |γ'(t)|_{-1}^2` with respect to the
outward unit normal `hypNormal`. -/
noncomputable def hypOutwardCurvature (γ : ℝ → HypPlane) (t : ℝ) : ℝ :=
  TauCeti.lorentzForm (deriv (deriv (fun s ↦ (γ s).toHyperboloid.1)) t) (hypNormal γ t) /
    hypSpeed γ t ^ 2

/-- Definitional unfolding of `hypOutwardCurvature`. -/
lemma hypOutwardCurvature_def (γ : ℝ → HypPlane) (t : ℝ) : hypOutwardCurvature γ t =
    TauCeti.lorentzForm (deriv (deriv (fun s ↦ (γ s).toHyperboloid.1)) t) (hypNormal γ t) /
      hypSpeed γ t ^ 2 := rfl

/-- `hypOutwardCurvature γ t` is the negation of `hypCurvature γ t`. -/
theorem hypOutwardCurvature_eq_neg (γ : ℝ → HypPlane) (t : ℝ) :
    hypOutwardCurvature γ t = -hypCurvature γ t := by
  rw [hypOutwardCurvature_def, hypCurvature_def, hypInwardNormal_def, map_neg, neg_div, neg_neg]

/-- `hypCurvature γ t` is the negation of `hypOutwardCurvature γ t`. -/
theorem hypCurvature_eq_neg_outward (γ : ℝ → HypPlane) (t : ℝ) :
    hypCurvature γ t = -hypOutwardCurvature γ t := by
  rw [hypOutwardCurvature_eq_neg, neg_neg]

private noncomputable def hypPsiSecondVec (u u' u'' v v' v'' : ℝ) : LorentzSpace :=
  (u'' * Real.sinh u + u' ^ 2 * Real.cosh u,
    !₂[u'' * Real.cosh u * Real.cos v + u' ^ 2 * Real.sinh u * Real.cos v -
        2 * u' * v' * Real.cosh u * Real.sin v - v'' * Real.sinh u * Real.sin v -
        v' ^ 2 * Real.sinh u * Real.cos v,
      u'' * Real.cosh u * Real.sin v + u' ^ 2 * Real.sinh u * Real.sin v +
        2 * u' * v' * Real.cosh u * Real.cos v + v'' * Real.sinh u * Real.cos v -
        v' ^ 2 * Real.sinh u * Real.sin v])

private theorem second_deriv_hypPsi_comp {u v : ℝ → ℝ} {t : ℝ}
    (hu₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ u s) (hu₂ : DifferentiableAt ℝ (deriv u) t)
    (hv₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ v s) (hv₂ : DifferentiableAt ℝ (deriv v) t) :
    deriv (deriv (fun s ↦ (hypPsi (u s) (v s)).toHyperboloid.1)) t =
      hypPsiSecondVec (u t) (deriv u t) (deriv (deriv u) t)
        (v t) (deriv v t) (deriv (deriv v) t) := by
  have hev : deriv (fun s ↦ (hypPsi (u s) (v s)).toHyperboloid.1) =ᶠ[𝓝 t]
      fun s ↦ deriv u s • hypPsiVecDu (u s) (v s) + deriv v s • hypPsiVecDv (u s) (v s) :=
    Filter.eventually_of_mem (hu₁.and hv₁) fun s ⟨hus, hvs⟩ ↦ deriv_hypPsi_comp hus hvs
  rw [hev.deriv_eq]
  have hsinh := (Real.hasDerivAt_sinh (u t)).comp t hu₁.self_of_nhds.hasDerivAt
  have hcosh := (Real.hasDerivAt_cosh (u t)).comp t hu₁.self_of_nhds.hasDerivAt
  have hcos := (Real.hasDerivAt_cos (v t)).comp t hv₁.self_of_nhds.hasDerivAt
  have hsin := (Real.hasDerivAt_sin (v t)).comp t hv₁.self_of_nhds.hasDerivAt
  let eT : LorentzSpace := (1, 0); let eX : LorentzSpace := (0, !₂[1, 0])
  let eY : LorentzSpace := (0, !₂[0, 1])
  have hsum := (((hu₂.hasDerivAt.mul hsinh).smul_const eT).add
    (((hu₂.hasDerivAt.mul (hcosh.mul hcos)).add
      (hv₂.hasDerivAt.mul (hsinh.neg.mul hsin))).smul_const eX)).add
    (((hu₂.hasDerivAt.mul (hcosh.mul hsin)).add
      (hv₂.hasDerivAt.mul (hsinh.mul hcos))).smul_const eY)
  suffices h : HasDerivAt
      (fun s ↦ deriv u s • hypPsiVecDu (u s) (v s) + deriv v s • hypPsiVecDv (u s) (v s))
      (hypPsiSecondVec (u t) (deriv u t) (deriv (deriv u) t)
        (v t) (deriv v t) (deriv (deriv v) t)) t from h.deriv
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp; refine lorentzSpace_ext ?_ ?_ ?_ <;> simp [eT, eX, eY]
  · refine lorentzSpace_ext ?_ ?_ ?_ <;> simp [hypPsiSecondVec, eT, eX, eY] <;> ring

private lemma hypCurvature_num_identity (u' u'' v' v'' ch sh c s : ℝ)
    (hcs : ch ^ 2 - sh ^ 2 = 1) (hsc : c ^ 2 + s ^ 2 = 1) :
    (u'' * ch * c + u' ^ 2 * sh * c - 2 * u' * v' * ch * s - v'' * sh * s - v' ^ 2 * sh * c) *
        -(u' * s + sh * ch * v' * c) +
      (u'' * ch * s + u' ^ 2 * sh * s + 2 * u' * v' * ch * c + v'' * sh * c - v' ^ 2 * sh * s) *
        -(sh * ch * v' * s - u' * c) -
      (u'' * sh + u' ^ 2 * ch) * -(sh ^ 2 * v') =
      v' * ch * (2 * u' ^ 2 + v' ^ 2 * sh ^ 2) + sh * (u' * v'' - u'' * v') := by
  exact calc
    _ = (c ^ 2 + s ^ 2) * (-u'' * v' * sh * ch ^ 2 - u' ^ 2 * v' * sh ^ 2 * ch +
          v' ^ 3 * sh ^ 2 * ch + 2 * u' ^ 2 * v' * ch + u' * v'' * sh) +
        (u'' * sh + u' ^ 2 * ch) * sh ^ 2 * v' := by ring
    _ = v' * ch * (2 * u' ^ 2 + v' ^ 2 * sh ^ 2) + sh * (u' * v'' - u'' * v') -
        u'' * v' * sh * (ch ^ 2 - sh ^ 2 - 1) := by rw [hsc, one_mul]; ring
    _ = _ := by rw [hcs, sub_self, mul_zero, sub_zero]

/-- Exact coordinate formula for geodesic curvature `hypCurvature (fun s ↦ hypPsi (u s) (v s)) t`.
-/
theorem hypCurvature_eq_coord {u v : ℝ → ℝ} {t : ℝ}
    (hu₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ u s) (hu₂ : DifferentiableAt ℝ (deriv u) t)
    (hv₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ v s) (hv₂ : DifferentiableAt ℝ (deriv v) t) :
    hypCurvature (fun s ↦ hypPsi (u s) (v s)) t =
      (deriv v t * Real.cosh (u t) * (2 * deriv u t ^ 2 + deriv v t ^ 2 * Real.sinh (u t) ^ 2) +
          Real.sinh (u t) * (deriv u t * deriv (deriv v) t - deriv (deriv u) t * deriv v t)) /
        hypSpeed (fun s ↦ hypPsi (u s) (v s)) t ^ 3 := by
  rw [hypCurvature_def, lorentzForm_plane, second_deriv_hypPsi_comp hu₁ hu₂ hv₁ hv₂,
    hypPsiSecondVec, hypInwardNormal_def, hypNormal_def,
    lorentzCross_hypPsi_deriv hu₁.self_of_nhds hv₁.self_of_nhds, hypPsiCrossVec]
  simp only [Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, PiLp.neg_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  set s := hypSpeed (fun s ↦ hypPsi (u s) (v s)) t
  by_cases hs : s = 0
  · simp [hs]
  · rw [← hypCurvature_num_identity (deriv u t) (deriv (deriv u) t) (deriv v t)
      (deriv (deriv v) t) (Real.cosh (u t)) (Real.sinh (u t)) (Real.cos (v t)) (Real.sin (v t))
      (Real.cosh_sq_sub_sinh_sq (u t)) (Real.cos_sq_add_sin_sq (v t))]
    field_simp [hs]

/-- Exact coordinate formula for outward geodesic curvature
`hypOutwardCurvature (fun s ↦ hypPsi (u s) (v s)) t`. -/
theorem hypOutwardCurvature_eq_coord {u v : ℝ → ℝ} {t : ℝ}
    (hu₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ u s) (hu₂ : DifferentiableAt ℝ (deriv u) t)
    (hv₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ v s) (hv₂ : DifferentiableAt ℝ (deriv v) t) :
    hypOutwardCurvature (fun s ↦ hypPsi (u s) (v s)) t =
      -((deriv v t * Real.cosh (u t) * (2 * deriv u t ^ 2 + deriv v t ^ 2 * Real.sinh (u t) ^ 2) +
            Real.sinh (u t) * (deriv u t * deriv (deriv v) t - deriv (deriv u) t * deriv v t)) /
          hypSpeed (fun s ↦ hypPsi (u s) (v s)) t ^ 3) := by
  rw [hypOutwardCurvature_eq_neg, hypCurvature_eq_coord hu₁ hu₂ hv₁ hv₂]

private lemma deriv_data_of_contDiffAt {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s) ∧ DifferentiableAt ℝ (deriv f) t := by
  obtain ⟨f', ⟨s, hs, hff'⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hf
  exact ⟨Filter.eventually_of_mem hs fun y hy ↦ (hff' y hy).differentiableAt,
    ((hf'.differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hs fun y hy ↦ (hff' y hy).hasDerivAt.deriv)⟩

/-- Coordinate formula for `hypCurvature` when `u` and `v` are `C^2` at `t`. -/
theorem hypCurvature_eq_coord_of_contDiffAt {u v : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 2 u t) (hv : ContDiffAt ℝ 2 v t) :
    hypCurvature (fun s ↦ hypPsi (u s) (v s)) t =
      (deriv v t * Real.cosh (u t) * (2 * deriv u t ^ 2 + deriv v t ^ 2 * Real.sinh (u t) ^ 2) +
          Real.sinh (u t) * (deriv u t * deriv (deriv v) t - deriv (deriv u) t * deriv v t)) /
        hypSpeed (fun s ↦ hypPsi (u s) (v s)) t ^ 3 :=
  hypCurvature_eq_coord (deriv_data_of_contDiffAt hu).1 (deriv_data_of_contDiffAt hu).2
    (deriv_data_of_contDiffAt hv).1 (deriv_data_of_contDiffAt hv).2

/-! ### Radial geodesic unit tangent `ξ` and stationary-curve equivalence -/

/-- Unit tangent vector `ξ(p)` at `p` of the unit-speed geodesic ray from `hypNorthPole`
through `p`, defined coordinate-freely in `LorentzSpace`. -/
noncomputable def hypRayTangent (p : HypPlane) : LorentzSpace :=
  -(Real.sinh (dist p hypNorthPole))⁻¹ • ((1, 0) +
    TauCeti.lorentzForm (p.toHyperboloid : LorentzSpace) (1, 0) • (p.toHyperboloid : LorentzSpace))

/-- Definitional unfolding of `hypRayTangent`. -/
lemma hypRayTangent_def (p : HypPlane) : hypRayTangent p =
    -(Real.sinh (dist p hypNorthPole))⁻¹ • ((1, 0) +
      TauCeti.lorentzForm (p.toHyperboloid : LorentzSpace) (1, 0) •
        (p.toHyperboloid : LorentzSpace)) := rfl

/-- `hypRayTangent p` belongs to the hyperboloid tangent space at `p`. -/
theorem hypRayTangent_mem_tangent (p : HypPlane) :
    hypRayTangent p ∈ TauCeti.Hyperboloid.tangent p.toHyperboloid := by
  rw [hypRayTangent_def, ← TauCeti.Hyperboloid.coe_tangentProjection p.toHyperboloid (1, 0)]
  exact Submodule.smul_mem _ _ (TauCeti.Hyperboloid.tangentProjection p.toHyperboloid (1, 0)).2

/-- For every `p ≠ hypNorthPole`, `hypRayTangent p` is a unit spacelike vector. -/
theorem isSpacelikeUnit_hypRayTangent {p : HypPlane} (hp : p ≠ hypNorthPole) :
    TauCeti.Hyperboloid.IsSpacelikeUnit (hypRayTangent p) := by
  rw [TauCeti.Hyperboloid.isSpacelikeUnit_iff, hypRayTangent_def,
    ← TauCeti.Hyperboloid.coe_tangentProjection p.toHyperboloid (1, 0)]
  simp only [map_smul, smul_apply, smul_eq_mul,
    TauCeti.Hyperboloid.lorentzForm_tangentProjection_self]
  have hp10 : -TauCeti.lorentzForm (p.toHyperboloid : LorentzSpace) (1, 0) =
      Real.cosh (dist p hypNorthPole) := by
    rw [hypNorthPole_def, TauCeti.HyperboloidSpace.cosh_dist, TauCeti.HyperboloidSpace.val_origin]
  have hsh : Real.sinh (dist p hypNorthPole) ≠ 0 := Real.sinh_ne_zero.mpr (dist_pos.mpr hp).ne'
  rw [show TauCeti.lorentzForm ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) (1, 0) = -1 from by
    rw [TauCeti.lorentzForm_apply]; simp, ← neg_sq, hp10]
  have hcs := Real.cosh_sq_sub_sinh_sq (dist p hypNorthPole)
  field_simp [hsh]; linarith

/-- Explicit polar-coordinate formula `ξ(Ψ(u, v)) = Ψ_u(u, v)` for `u > 0`. -/
theorem hypRayTangent_hypPsi {u : ℝ} (hu : 0 < u) (v : ℝ) :
    hypRayTangent (hypPsi u v) =
      (Real.sinh u, !₂[Real.cosh u * Real.cos v, Real.cosh u * Real.sin v]) := by
  rw [hypRayTangent_def, dist_hypPsi_northPole hu.le v, val_hypPsi,
    show TauCeti.lorentzForm (hypPsiVec u v) (1, 0) = -Real.cosh u from by
      rw [TauCeti.lorentzForm_apply]; simp]
  have hsh : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu.ne'
  refine lorentzSpace_ext ?_ ?_ ?_
  · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, hypPsiVec_fst]
    have hcs := Real.cosh_sq_sub_sinh_sq u; field_simp [hsh]; linarith
  · simp only [Prod.smul_snd, Prod.snd_add, PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply,
      smul_eq_mul, hypPsiVec_snd_zero, Matrix.cons_val_zero]; field_simp [hsh]; ring
  · simp only [Prod.smul_snd, Prod.snd_add, PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply,
      smul_eq_mul, hypPsiVec_snd_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hsh]; ring

/-- Coordinate expression of `lorentzCoordEquiv (hypRayTangent (hypPsi u v))` for `u > 0`. -/
@[grind =] theorem lorentzCoordEquiv_hypRayTangent_hypPsi {u : ℝ} (hu : 0 < u) (v : ℝ) :
    lorentzCoordEquiv (hypRayTangent (hypPsi u v)) =
      !₂[Real.cosh u * Real.cos v, Real.cosh u * Real.sin v, Real.sinh u] := by
  rw [hypRayTangent_hypPsi hu v, lorentzCoordEquiv_apply]; ext i; fin_cases i <;> rfl

/-- Geodesic ray realization: every `p ≠ hypNorthPole` lies at parameter `d = dist p hypNorthPole`
on a unit-speed geodesic line from `hypNorthPole` whose velocity at `d` equals `hypRayTangent p`. -/
theorem eq_geodesicLine_northPole_of_ne {p : HypPlane} (hp : p ≠ hypNorthPole) :
    ∃ (w : TauCeti.Hyperboloid.tangent hypNorthPole.toHyperboloid)
      (hw : TauCeti.lorentzForm (w : LorentzSpace) w = 1),
      TauCeti.HyperboloidSpace.geodesicLine hypNorthPole w hw (dist p hypNorthPole) = p ∧
        deriv (fun s ↦ (TauCeti.HyperboloidSpace.geodesicLine hypNorthPole w hw s).toHyperboloid.1)
          (dist p hypNorthPole) = hypRayTangent p := by
  obtain ⟨u, hu, v, rfl⟩ := exists_hypPsi_eq_of_ne_northPole hp
  let wVec : LorentzSpace := (0, !₂[Real.cos v, Real.sin v])
  have hw_mem : wVec ∈ TauCeti.Hyperboloid.tangent hypNorthPole.toHyperboloid := by
    rw [TauCeti.Hyperboloid.mem_tangent, val_hypNorthPole]; simp [wVec]
  have hw_unit : TauCeti.lorentzForm wVec wVec = 1 := by
    rw [lorentzForm_plane]; simp only [wVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact calc
      _ = Real.cos v ^ 2 + Real.sin v ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq v
  have hline : ∀ s, (TauCeti.HyperboloidSpace.geodesicLine
      hypNorthPole ⟨wVec, hw_mem⟩ hw_unit s).toHyperboloid.1 = hypPsiVec s v := fun s ↦ by
    rw [TauCeti.HyperboloidSpace.val_geodesicLine, val_hypNorthPole]
    exact lorentzSpace_ext (by simp [wVec]) (by simp [wVec, mul_comm]) (by simp [wVec, mul_comm])
  exact ⟨⟨wVec, hw_mem⟩, hw_unit,
    TauCeti.HyperboloidSpace.ext (by rw [hline, val_hypPsi, dist_hypPsi_northPole hu.le v]),
    by rw [dist_hypPsi_northPole hu.le v, hypRayTangent_hypPsi hu v, funext hline, hypPsiVec_du,
      hypPsiVecDu_def]⟩

/-- Inner product of the outward unit normal `hypNormal` with `hypRayTangent` along
`s ↦ hypPsi (u s) (v s)`. -/
theorem lorentzForm_hypNormal_hypRayTangent {u v : ℝ → ℝ} {t : ℝ}
    (hu_pos : 0 < u t) (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    TauCeti.lorentzForm (hypNormal (fun s ↦ hypPsi (u s) (v s)) t)
        (hypRayTangent (hypPsi (u t) (v t))) =
      (deriv v t * Real.sinh (u t)) / hypSpeed (fun s ↦ hypPsi (u s) (v s)) t := by
  rw [lorentzForm_plane, hypNormal_def, lorentzCross_hypPsi_deriv hu hv, hypPsiCrossVec,
    hypRayTangent_hypPsi hu_pos (v t)]
  simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  set s := hypSpeed (fun s ↦ hypPsi (u s) (v s)) t
  exact calc
    _ = (deriv v t * Real.sinh (u t) * (Real.cosh (u t) ^ 2 * (Real.cos (v t) ^ 2 +
          Real.sin (v t) ^ 2) - Real.sinh (u t) ^ 2)) / s := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.cosh_sq_sub_sinh_sq, mul_one]

/-- Inner product of the inward unit normal `hypInwardNormal` with `hypRayTangent` along
`s ↦ hypPsi (u s) (v s)`: `⟨n_inward, ξ⟩_{-1} = -(v'(t) sinh(u(t))) / |γ'(t)|_{-1}`. -/
theorem lorentzForm_hypInwardNormal_hypRayTangent {u v : ℝ → ℝ} {t : ℝ}
    (hu_pos : 0 < u t) (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    TauCeti.lorentzForm (hypInwardNormal (fun s ↦ hypPsi (u s) (v s)) t)
        (hypRayTangent (hypPsi (u t) (v t))) =
      -(deriv v t * Real.sinh (u t)) / hypSpeed (fun s ↦ hypPsi (u s) (v s)) t := by
  rw [hypInwardNormal_def, map_neg, neg_apply,
    lorentzForm_hypNormal_hypRayTangent hu_pos hu hv, neg_div]

/-- Equivalence between the stationary-curve curvature equation for `hypInwardNormal` and for
`hypNormal`. -/
theorem hypCurvature_eq_stationary_iff_outward (α : ℝ) (γ : ℝ → HypPlane) (t : ℝ) :
    hypCurvature γ t = α * TauCeti.lorentzForm (hypInwardNormal γ t) (hypRayTangent (γ t)) /
        dist (γ t) hypNorthPole ↔
    hypOutwardCurvature γ t = α * TauCeti.lorentzForm (hypNormal γ t) (hypRayTangent (γ t)) /
        dist (γ t) hypNorthPole := by
  rw [hypCurvature_eq_neg_outward, hypInwardNormal_def, map_neg, neg_apply, mul_neg, neg_div,
    neg_inj]

/-- Coordinate equivalence for the `α`-stationary curvature equation along
`s ↦ hypPsi (u s) (v s)`. -/
theorem hypCurvature_eq_stationary_iff_coord {α : ℝ} {u v : ℝ → ℝ} {t : ℝ}
    (hu_pos : 0 < u t) (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    hypCurvature (fun s ↦ hypPsi (u s) (v s)) t =
      α * TauCeti.lorentzForm (hypInwardNormal (fun s ↦ hypPsi (u s) (v s)) t)
          (hypRayTangent (hypPsi (u t) (v t))) / dist (hypPsi (u t) (v t)) hypNorthPole ↔
    hypCurvature (fun s ↦ hypPsi (u s) (v s)) t =
      -α * (deriv v t * Real.sinh (u t)) / (u t * hypSpeed (fun s ↦ hypPsi (u s) (v s)) t) := by
  rw [lorentzForm_hypInwardNormal_hypRayTangent hu_pos hu hv,
    dist_hypPsi_northPole hu_pos.le (v t),
    show α * (-(deriv v t * Real.sinh (u t)) /
      hypSpeed (fun s ↦ hypPsi (u s) (v s)) t) / u t =
      -α * (deriv v t * Real.sinh (u t)) / (u t * hypSpeed (fun s ↦ hypPsi (u s) (v s)) t)
      from by ring]

end Papers.arxiv_2510_00544
