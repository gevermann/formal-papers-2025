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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Papers.arxiv_2509_12943.CertifiedOrbits
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Cylindrical Kamiyama Map: Smoothness, Jacobian, and Invariant Plane

Formalization of the 3D cylindrical Kamiyama map (`kamiyamaCylinderMap`, Eq. (4) of Section
4.2), its smoothness (`ContDiff ℝ (⊤ : ℕ∞)`), explicit coordinate Jacobian
matrix, block upper-triangular iterate Jacobians, invariant plane `{p | p 2 = 0}` at `D = 0` with
exact transversal multiplier `C ^ p`, odd-period `z = 0` rigidity, `z > 0` / `z < 0` half-space
swapping and `f^[2]`-invariance for `C < 0`, and exact $2 \times 2$ Cramer doubling eigenvectors.

## Main declarations

* `kamiyamaCylinderMap`, `kamiyamaCylinderMap_def`, `kamiyamaCylinderMap_apply`,
  `contDiff_kamiyamaCylinderMap`, `differentiable_kamiyamaCylinderMap`,
  `differentiable_kamiyamaCylinderMap_iterate`, `jacobianMatrix_kamiyamaCylinderMap`,
  `jacobianMatrix_kamiyamaCylinderMap_iterate_row2`.
* Invariant plane & `z`-coordinate dynamics at `D = 0`:
  `mapsTo_planeZZero_kamiyamaCylinderMap`, `kamiyamaCylinderMap_iterate_apply_two_eq_zero`,
  `jacobianMatrix_kamiyamaCylinderMap_iterate_row2_of_eq_zero`, `charpoly_of_row2_zero`,
  `pow_mem_complexifiedSpectrum_kamiyamaCylinderMap_of_eq_zero`,
  `third_coord_eq_zero_of_isFixedPt_odd_iterate`, `kamiyamaCylinderMap_two_neg_of_pos`,
  `kamiyamaCylinderMap_two_pos_of_neg`, `kamiyamaCylinderMap_iterate_two_sign_of_pos`,
  `kamiyamaCylinderMap_iterate_two_sign_iff`,
  `mapsTo_upperHalfSpace_lowerHalfSpace_kamiyamaCylinderMap`,
  `mapsTo_lowerHalfSpace_upperHalfSpace_kamiyamaCylinderMap`,
  `mapsTo_upperHalfSpace_iterate_two_kamiyamaCylinderMap`,
  `mapsTo_lowerHalfSpace_iterate_two_kamiyamaCylinderMap`.
* Exact $2 \times 2$ Cramer eigenvector: `kamiyamaBlockEigVec`, `kamiyamaBlockEigVec_def`,
  `kamiyamaBlockEigVec_ne_zero`, `kamiyamaBlockEigVec_mulVec`.

## Source correspondence

* Specification file: `main.tex`.
* Section 4.2, Eq. (4): `kamiyamaCylinderMap` and its Jacobian /
  invariant-plane / half-space alternation structure.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_12943

open Dynamics Function Matrix Polynomial Set
open scoped InnerProductSpace

public section

/-- The 3D cylindrical Kamiyama map with `θDeg` in degrees:
for `θ = θDeg * π / 180` and `r² = p₀² + p₁²`,
`p ↦ (R cos θ · p₀ - R sin θ · p₁ - (R - 9/10) r² + E p₂,`
`     R sin θ · p₀ + R cos θ · p₁ - (R - 9/10) r²,`
`     C tanh(p₂) + D)`. -/
noncomputable def kamiyamaCylinderMap (R θDeg E C D : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let θ := θDeg * Real.pi / 180
  let r2 := p 0 ^ 2 + p 1 ^ 2
  ![R * Real.cos θ * p 0 - R * Real.sin θ * p 1 - (R - 9 / 10) * r2 + E * p 2,
    R * Real.sin θ * p 0 + R * Real.cos θ * p 1 - (R - 9 / 10) * r2,
    C * Real.tanh (p 2) + D]

/-- Definitional unfolding of `kamiyamaCylinderMap`. -/
lemma kamiyamaCylinderMap_def (R θDeg E C D : ℝ) (p : Fin 3 → ℝ) :
    kamiyamaCylinderMap R θDeg E C D p =
      let θ := θDeg * Real.pi / 180
      let r2 := p 0 ^ 2 + p 1 ^ 2
      ![R * Real.cos θ * p 0 - R * Real.sin θ * p 1 - (R - 9 / 10) * r2 + E * p 2,
        R * Real.sin θ * p 0 + R * Real.cos θ * p 1 - (R - 9 / 10) * r2,
        C * Real.tanh (p 2) + D] := by rfl

/-- Coordinate evaluation of `kamiyamaCylinderMap`. -/
@[simp, grind =] lemma kamiyamaCylinderMap_apply (R θDeg E C D : ℝ) (p : Fin 3 → ℝ) (i : Fin 3) :
    kamiyamaCylinderMap R θDeg E C D p i =
      (let θ := θDeg * Real.pi / 180
       let r2 := p 0 ^ 2 + p 1 ^ 2
       ![R * Real.cos θ * p 0 - R * Real.sin θ * p 1 - (R - 9 / 10) * r2 + E * p 2,
         R * Real.sin θ * p 0 + R * Real.cos θ * p 1 - (R - 9 / 10) * r2,
         C * Real.tanh (p 2) + D]) i := by rfl

/-- Smoothness (`C^∞`) of `kamiyamaCylinderMap`. -/
theorem contDiff_kamiyamaCylinderMap (R θDeg E C D : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (kamiyamaCylinderMap R θDeg E C D) := by
  let pr (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j
  have hr2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ ↦ p 0 ^ 2 + p 1 ^ 2) :=
    ((pr 0).contDiff.pow 2).add ((pr 1).contDiff.pow 2)
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · change ContDiff ℝ (⊤ : ℕ∞) fun p : Fin 3 → ℝ ↦
      R * Real.cos (θDeg * Real.pi / 180) * p 0 -
        R * Real.sin (θDeg * Real.pi / 180) * p 1 -
        (R - 9 / 10) * (p 0 ^ 2 + p 1 ^ 2) + E * p 2
    exact (((contDiff_const.mul (pr 0).contDiff).sub (contDiff_const.mul (pr 1).contDiff)).sub
      (contDiff_const.mul hr2)).add (contDiff_const.mul (pr 2).contDiff)
  · change ContDiff ℝ (⊤ : ℕ∞) fun p : Fin 3 → ℝ ↦
      R * Real.sin (θDeg * Real.pi / 180) * p 0 +
        R * Real.cos (θDeg * Real.pi / 180) * p 1 -
        (R - 9 / 10) * (p 0 ^ 2 + p 1 ^ 2)
    exact ((contDiff_const.mul (pr 0).contDiff).add (contDiff_const.mul (pr 1).contDiff)).sub
      (contDiff_const.mul hr2)
  · change ContDiff ℝ (⊤ : ℕ∞) fun p : Fin 3 → ℝ ↦ C * Real.tanh (p 2) + D
    exact (contDiff_const.mul (Real.contDiff_tanh.comp (pr 2).contDiff)).add contDiff_const

/-- Global differentiability of `kamiyamaCylinderMap`. -/
theorem differentiable_kamiyamaCylinderMap (R θDeg E C D : ℝ) :
    Differentiable ℝ (kamiyamaCylinderMap R θDeg E C D) :=
  (contDiff_kamiyamaCylinderMap R θDeg E C D).differentiable (by simp)

/-- Global differentiability of all iterates `(kamiyamaCylinderMap R θDeg E C D)^[n]`. -/
theorem differentiable_kamiyamaCylinderMap_iterate (R θDeg E C D : ℝ) (n : ℕ) :
    Differentiable ℝ ((kamiyamaCylinderMap R θDeg E C D)^[n]) :=
  (differentiable_kamiyamaCylinderMap R θDeg E C D).iterate n

private lemma hasFDerivAt_kamiyamaCylinderMap (R θDeg E C D : ℝ) (p₀ : Fin 3 → ℝ) :
    let θ := θDeg * Real.pi / 180
    let pr (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j
    HasFDerivAt (kamiyamaCylinderMap R θDeg E C D)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
        | 0 => (R * Real.cos θ - 2 * (R - 9 / 10) * p₀ 0) • pr 0 +
            (-(R * Real.sin θ) - 2 * (R - 9 / 10) * p₀ 1) • pr 1 + E • pr 2
        | 1 => (R * Real.sin θ - 2 * (R - 9 / 10) * p₀ 0) • pr 0 +
            (R * Real.cos θ - 2 * (R - 9 / 10) * p₀ 1) • pr 1
        | 2 => (C * (1 - Real.tanh (p₀ 2) ^ 2)) • pr 2) p₀ := by
  intro θ pr
  have hsq (j : Fin 3) : HasFDerivAt (fun p : Fin 3 → ℝ ↦ p j ^ 2) ((2 * p₀ j) • pr j) p₀ := by
    have hfn : (fun p : Fin 3 → ℝ ↦ p j ^ 2) = fun p ↦ p j * p j := funext fun p ↦ sq (p j)
    rw [hfn]
    refine ((pr j).hasFDerivAt.mul (pr j).hasFDerivAt).congr_fderiv ?_
    ext v; simp [pr]; ring
  have hr2 : HasFDerivAt (fun p : Fin 3 → ℝ ↦ (R - 9 / 10) * (p 0 ^ 2 + p 1 ^ 2))
      ((R - 9 / 10) • ((2 * p₀ 0) • pr 0 + (2 * p₀ 1) • pr 1)) p₀ :=
    ((hsq 0).add (hsq 1)).const_mul (R - 9 / 10)
  have hc0 : HasFDerivAt (fun p : Fin 3 → ℝ ↦ kamiyamaCylinderMap R θDeg E C D p 0)
      ((R * Real.cos θ - 2 * (R - 9 / 10) * p₀ 0) • pr 0 +
        (-(R * Real.sin θ) - 2 * (R - 9 / 10) * p₀ 1) • pr 1 + E • pr 2) p₀ := by
    change HasFDerivAt (fun p : Fin 3 → ℝ ↦ R * Real.cos θ * p 0 - R * Real.sin θ * p 1 -
      (R - 9 / 10) * (p 0 ^ 2 + p 1 ^ 2) + E * p 2) _ p₀
    refine (((((pr 0).hasFDerivAt.const_mul (R * Real.cos θ)).sub
      ((pr 1).hasFDerivAt.const_mul (R * Real.sin θ))).sub hr2).add
      ((pr 2).hasFDerivAt.const_mul E)).congr_fderiv ?_
    ext v; simp [pr]; ring
  have hc1 : HasFDerivAt (fun p : Fin 3 → ℝ ↦ kamiyamaCylinderMap R θDeg E C D p 1)
      ((R * Real.sin θ - 2 * (R - 9 / 10) * p₀ 0) • pr 0 +
        (R * Real.cos θ - 2 * (R - 9 / 10) * p₀ 1) • pr 1) p₀ := by
    change HasFDerivAt (fun p : Fin 3 → ℝ ↦ R * Real.sin θ * p 0 + R * Real.cos θ * p 1 -
      (R - 9 / 10) * (p 0 ^ 2 + p 1 ^ 2)) _ p₀
    refine ((((pr 0).hasFDerivAt.const_mul (R * Real.sin θ)).add
      ((pr 1).hasFDerivAt.const_mul (R * Real.cos θ))).sub hr2).congr_fderiv ?_
    ext v; simp [pr]; ring
  have hc2 : HasFDerivAt (fun p : Fin 3 → ℝ ↦ kamiyamaCylinderMap R θDeg E C D p 2)
      ((C * (1 - Real.tanh (p₀ 2) ^ 2)) • pr 2) p₀ := by
    change HasFDerivAt (fun p : Fin 3 → ℝ ↦ C * Real.tanh (p 2) + D) _ p₀
    have ht : HasDerivAt Real.tanh (1 - Real.tanh (p₀ 2) ^ 2) (pr 2 p₀) := by
      change HasDerivAt Real.tanh _ (p₀ 2)
      rw [Real.one_sub_tanh_sq]; exact Real.hasDerivAt_tanh (p₀ 2)
    have hcomp := ht.comp_hasFDerivAt p₀ (pr 2).hasFDerivAt
    change HasFDerivAt (fun p : Fin 3 → ℝ ↦ Real.tanh (p 2)) _ p₀ at hcomp
    refine ((hcomp.const_mul C).add_const D).congr_fderiv ?_
    ext v; simp [pr]; ring
  exact hasFDerivAt_pi.mpr fun i : Fin 3 ↦ match i with | 0 => hc0 | 1 => hc1 | 2 => hc2

/-- Explicit $3 \times 3$ coordinate Jacobian matrix of `kamiyamaCylinderMap R θDeg E C D` at `p`,
exhibiting block upper-triangular structure (`J 2 0 = 0`, `J 2 1 = 0`,
`J 2 2 = C * (1 - tanh(p 2)²)`). -/
theorem jacobianMatrix_kamiyamaCylinderMap (R θDeg E C D : ℝ) (p : Fin 3 → ℝ) :
    let θ := θDeg * Real.pi / 180
    Dynamics.jacobianMatrix (kamiyamaCylinderMap R θDeg E C D) p =
      !![R * Real.cos θ - 2 * (R - 9 / 10) * p 0,
         -(R * Real.sin θ) - 2 * (R - 9 / 10) * p 1, E;
         R * Real.sin θ - 2 * (R - 9 / 10) * p 0,
         R * Real.cos θ - 2 * (R - 9 / 10) * p 1, 0;
         0, 0, C * (1 - Real.tanh (p 2) ^ 2)] := by
  intro θ
  refine Dynamics.jacobianMatrix_eq_of_hasFDerivAt
    ((hasFDerivAt_kamiyamaCylinderMap R θDeg E C D p).congr_fderiv ?_)
  ext v i; dsimp only [θ]; match i with
  | 0 => simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  | 1 => simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  | 2 => simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma toLin'_jacobianMatrix_clm (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (y : Fin 3 → ℝ) :
    fderiv ℝ F y = (Matrix.toLin' (Dynamics.jacobianMatrix F y)).toContinuousLinearMap := by
  ext v i; exact (congrFun (LinearMap.congr_fun (Dynamics.toLin'_jacobianMatrix F y) v) i).symm

private lemma jacobianMatrix_id_eq (x : Fin 3 → ℝ) : Dynamics.jacobianMatrix id x = 1 := by
  refine Dynamics.jacobianMatrix_eq_of_hasFDerivAt ?_
  have hid : (Matrix.toLin' (1 : Matrix (Fin 3) (Fin 3) ℝ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (Fin 3 → ℝ) := by ext v i; simp
  rw [hid]; exact hasFDerivAt_id x

/-- Chain rule for the coordinate Jacobian matrix of iterates `F^[k + 1]`. -/
theorem jacobianMatrix_iterate_succ_eq {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hdiff : Differentiable ℝ F) (k : ℕ) (x : Fin 3 → ℝ) :
    Dynamics.jacobianMatrix (F^[k + 1]) x =
      Dynamics.jacobianMatrix F ((F^[k]) x) * Dynamics.jacobianMatrix (F^[k]) x := by
  refine Dynamics.jacobianMatrix_eq_of_hasFDerivAt ?_
  rw [Function.iterate_succ']
  refine ((hdiff ((F^[k]) x)).hasFDerivAt.comp x (hdiff.iterate k x).hasFDerivAt).congr_fderiv ?_
  ext v; simp [toLin'_jacobianMatrix_clm, Matrix.toLin'_apply, Matrix.mulVec_mulVec]

/-- For every `n : ℕ`, row 2 of `jacobianMatrix ((kamiyamaCylinderMap R θDeg E C D)^[n]) x` has
entries `[0, 0, ∏_{k < n} C * (1 - tanh(((f^[k]) x) 2)²)]`. -/
theorem jacobianMatrix_kamiyamaCylinderMap_iterate_row2 (R θDeg E C D : ℝ) (n : ℕ)
    (x : Fin 3 → ℝ) :
    let f := kamiyamaCylinderMap R θDeg E C D
    Dynamics.jacobianMatrix (f^[n]) x 2 0 = 0 ∧
      Dynamics.jacobianMatrix (f^[n]) x 2 1 = 0 ∧
      Dynamics.jacobianMatrix (f^[n]) x 2 2 =
        ∏ k ∈ Finset.range n, (C * (1 - Real.tanh (((f^[k]) x) 2) ^ 2)) := by
  intro f
  induction n with
  | zero =>
      rw [Function.iterate_zero, jacobianMatrix_id_eq, Finset.prod_range_zero]
      exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
      obtain ⟨ih0, ih1, ih2⟩ := ih
      have hmul := jacobianMatrix_iterate_succ_eq
        (differentiable_kamiyamaCylinderMap R θDeg E C D) k x
      have hrow : ∀ j : Fin 3, Dynamics.jacobianMatrix (f^[k + 1]) x 2 j =
          C * (1 - Real.tanh (((f^[k]) x) 2) ^ 2) * Dynamics.jacobianMatrix (f^[k]) x 2 j :=
        fun j ↦ by
          rw [hmul, Matrix.mul_apply, Fin.sum_univ_three, jacobianMatrix_kamiyamaCylinderMap]
          change 0 * _ + 0 * _ + C * (1 - Real.tanh (((f^[k]) x) 2) ^ 2) * _ = _; ring
      refine ⟨by rw [hrow 0, ih0, mul_zero], by rw [hrow 1, ih1, mul_zero], ?_⟩
      rw [hrow 2, ih2, Finset.prod_range_succ, mul_comm]

/-- When `D = 0`, the horizontal plane `{p | p 2 = 0}` is forward-invariant under
`kamiyamaCylinderMap R θDeg E C 0`. -/
theorem mapsTo_planeZZero_kamiyamaCylinderMap (R θDeg E C : ℝ) :
    Set.MapsTo (kamiyamaCylinderMap R θDeg E C 0) {p | p 2 = 0} {p | p 2 = 0} := by
  intro p hp
  change kamiyamaCylinderMap R θDeg E C 0 p 2 = 0
  have hp0 : p 2 = 0 := hp
  simp [hp0]

/-- When `D = 0` and `x 2 = 0`, every iterate `((kamiyamaCylinderMap R θDeg E C 0)^[n] x)` stays on
the plane `z = 0`. -/
theorem kamiyamaCylinderMap_iterate_apply_two_eq_zero {R θDeg E C : ℝ} {x : Fin 3 → ℝ}
    (hx : x 2 = 0) (n : ℕ) : ((kamiyamaCylinderMap R θDeg E C 0)^[n] x) 2 = 0 :=
  (mapsTo_planeZZero_kamiyamaCylinderMap R θDeg E C).iterate n hx

/-- On the invariant plane `x 2 = 0` at `D = 0`, row 2 of
`jacobianMatrix ((kamiyamaCylinderMap R θDeg E C 0)^[n]) x` equals `[0, 0, C ^ n]`. -/
theorem jacobianMatrix_kamiyamaCylinderMap_iterate_row2_of_eq_zero {R θDeg E C : ℝ}
    {x : Fin 3 → ℝ} (hx : x 2 = 0) (n : ℕ) :
    let f := kamiyamaCylinderMap R θDeg E C 0
    Dynamics.jacobianMatrix (f^[n]) x 2 0 = 0 ∧
      Dynamics.jacobianMatrix (f^[n]) x 2 1 = 0 ∧
      Dynamics.jacobianMatrix (f^[n]) x 2 2 = C ^ n := by
  obtain ⟨h0, h1, h2⟩ := jacobianMatrix_kamiyamaCylinderMap_iterate_row2 R θDeg E C 0 n x
  refine ⟨h0, h1, h2.trans ?_⟩
  have hterm : ∀ k ∈ Finset.range n,
      C * (1 - Real.tanh (((kamiyamaCylinderMap R θDeg E C 0)^[k] x) 2) ^ 2) = C := fun k _ ↦ by
    rw [kamiyamaCylinderMap_iterate_apply_two_eq_zero hx k, Real.tanh_zero]; ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]

/-- Characteristic polynomial factorization of any $3 \times 3$ matrix with row 2 equal to
`[0, 0, A 2 2]`. -/
theorem charpoly_of_row2_zero {A : Matrix (Fin 3) (Fin 3) ℝ} (h20 : A 2 0 = 0)
    (h21 : A 2 1 = 0) :
    A.charpoly = (Polynomial.X - Polynomial.C (A 2 2)) *
      (Polynomial.X ^ 2 - Polynomial.C (A 0 0 + A 1 1) * Polynomial.X +
        Polynomial.C (A 0 0 * A 1 1 - A 0 1 * A 1 0)) := by
  refine Polynomial.funext fun t ↦ ?_
  rw [charpoly_fin_three, Matrix.trace_fin_three, minor2Sum_def, Matrix.det_fin_three, h20, h21]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- On the invariant plane `x 2 = 0` at `D = 0`, `C ^ n` is an exact real eigenvalue of
`jacobianMatrix ((kamiyamaCylinderMap R θDeg E C 0)^[n]) x`. -/
theorem pow_mem_complexifiedSpectrum_kamiyamaCylinderMap_of_eq_zero {R θDeg E C : ℝ}
    {x : Fin 3 → ℝ} (hx : x 2 = 0) (n : ℕ) :
    ((C ^ n : ℝ) : ℂ) ∈ Dynamics.complexifiedSpectrum (Matrix.toLin'
      (Dynamics.jacobianMatrix ((kamiyamaCylinderMap R θDeg E C 0)^[n]) x)) := by
  obtain ⟨h20, h21, h22⟩ := jacobianMatrix_kamiyamaCylinderMap_iterate_row2_of_eq_zero hx n
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, charpoly_of_row2_zero h20 h21,
    h22]
  simp

private lemma kamiyama_two_sign_step {R θDeg E C : ℝ} (hC : C ≤ 0) (x : Fin 3 → ℝ) :
    (0 ≤ x 2 → kamiyamaCylinderMap R θDeg E C 0 x 2 ≤ 0) ∧
      (x 2 ≤ 0 → 0 ≤ kamiyamaCylinderMap R θDeg E C 0 x 2) := by
  constructor
  · intro hx
    change C * Real.tanh (x 2) + 0 ≤ 0; rw [add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hC (Real.tanh_nonneg hx)
  · intro hx
    change 0 ≤ C * Real.tanh (x 2) + 0; rw [add_zero]
    have ht : Real.tanh (x 2) ≤ 0 := by
      rcases lt_or_eq_of_le hx with hlt | heq
      · exact (Real.tanh_neg_iff.mpr hlt).le
      · simp [heq]
    exact mul_nonneg_of_nonpos_of_nonpos hC ht

/-- For `C ≤ 0` and `D = 0`, every fixed point of any odd iterate `2 * m + 1` of
`kamiyamaCylinderMap R θDeg E C 0` lies strictly on the invariant plane `x 2 = 0`. -/
theorem third_coord_eq_zero_of_isFixedPt_odd_iterate {R θDeg E C : ℝ} (hC : C ≤ 0) {m : ℕ}
    {x : Fin 3 → ℝ} (hfp : Function.IsFixedPt ((kamiyamaCylinderMap R θDeg E C 0)^[2 * m + 1]) x) :
    x 2 = 0 := by
  let f := kamiyamaCylinderMap R θDeg E C 0
  have hind : ∀ k : ℕ,
      (0 ≤ x 2 → 0 ≤ ((f^[2 * k]) x) 2 ∧ ((f^[2 * k + 1]) x) 2 ≤ 0) ∧
        (x 2 ≤ 0 → ((f^[2 * k]) x) 2 ≤ 0 ∧ 0 ≤ ((f^[2 * k + 1]) x) 2) := fun k ↦ by
    induction k with
    | zero =>
        simp only [Nat.mul_zero, Nat.zero_add, Function.iterate_zero, id_eq, Function.iterate_one]
        exact ⟨fun h ↦ ⟨h, (kamiyama_two_sign_step hC x).1 h⟩,
          fun h ↦ ⟨h, (kamiyama_two_sign_step hC x).2 h⟩⟩
    | succ j ih =>
        have hev : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
        constructor
        · intro hx
          have h1 := (ih.1 hx).2
          have h2 : 0 ≤ ((f^[2 * (j + 1)]) x) 2 := by
            rw [hev, Function.iterate_succ_apply']
            exact (kamiyama_two_sign_step hC _).2 h1
          exact ⟨h2, by rw [Function.iterate_succ_apply']; exact (kamiyama_two_sign_step hC _).1 h2⟩
        · intro hx
          have h1 := (ih.2 hx).2
          have h2 : ((f^[2 * (j + 1)]) x) 2 ≤ 0 := by
            rw [hev, Function.iterate_succ_apply']
            exact (kamiyama_two_sign_step hC _).1 h1
          exact ⟨h2, by rw [Function.iterate_succ_apply']; exact (kamiyama_two_sign_step hC _).2 h2⟩
  have hfx : ((f^[2 * m + 1]) x) 2 = x 2 := congrFun hfp.eq 2
  rcases le_total 0 (x 2) with h | h
  · linarith [(hind m).1 h |>.2]
  · linarith [(hind m).2 h |>.2]

/-- For `C < 0` and `D = 0`, any point in the upper half-space (`0 < p 2`) maps strictly into the
lower half-space (`f p 2 < 0`). -/
theorem kamiyamaCylinderMap_two_neg_of_pos {R θDeg E C : ℝ} (hC : C < 0)
    {p : Fin 3 → ℝ} (hp : 0 < p 2) : kamiyamaCylinderMap R θDeg E C 0 p 2 < 0 := by
  change C * Real.tanh (p 2) + 0 < 0; rw [add_zero]
  exact mul_neg_of_neg_of_pos hC (by simpa [Real.tanh_zero] using Real.tanh_strictMono hp)

/-- For `C < 0` and `D = 0`, any point in the lower half-space (`p 2 < 0`) maps strictly into the
upper half-space (`0 < f p 2`). -/
theorem kamiyamaCylinderMap_two_pos_of_neg {R θDeg E C : ℝ} (hC : C < 0)
    {p : Fin 3 → ℝ} (hp : p 2 < 0) : 0 < kamiyamaCylinderMap R θDeg E C 0 p 2 := by
  change 0 < C * Real.tanh (p 2) + 0; rw [add_zero]
  exact mul_pos_of_neg_of_neg hC (Real.tanh_neg_iff.mpr hp)

/-- For `C < 0` and `D = 0`, `kamiyamaCylinderMap` maps `{p | 0 < p 2}` into `{p | p 2 < 0}`. -/
theorem mapsTo_upperHalfSpace_lowerHalfSpace_kamiyamaCylinderMap (R θDeg E : ℝ) {C : ℝ}
    (hC : C < 0) :
    Set.MapsTo (kamiyamaCylinderMap R θDeg E C 0) {p | 0 < p 2} {p | p 2 < 0} :=
  fun _ hp ↦ kamiyamaCylinderMap_two_neg_of_pos hC hp

/-- For `C < 0` and `D = 0`, `kamiyamaCylinderMap` maps `{p | p 2 < 0}` into `{p | 0 < p 2}`. -/
theorem mapsTo_lowerHalfSpace_upperHalfSpace_kamiyamaCylinderMap (R θDeg E : ℝ) {C : ℝ}
    (hC : C < 0) :
    Set.MapsTo (kamiyamaCylinderMap R θDeg E C 0) {p | p 2 < 0} {p | 0 < p 2} :=
  fun _ hp ↦ kamiyamaCylinderMap_two_pos_of_neg hC hp

/-- For `C < 0` and `D = 0`, the second iterate `(kamiyamaCylinderMap R θDeg E C 0)^[2]` leaves
the upper half-space `{p | 0 < p 2}` forward-invariant. -/
theorem mapsTo_upperHalfSpace_iterate_two_kamiyamaCylinderMap (R θDeg E : ℝ) {C : ℝ}
    (hC : C < 0) :
    Set.MapsTo ((kamiyamaCylinderMap R θDeg E C 0)^[2]) {p | 0 < p 2} {p | 0 < p 2} :=
  fun p hp ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact kamiyamaCylinderMap_two_pos_of_neg hC (kamiyamaCylinderMap_two_neg_of_pos hC hp)

/-- For `C < 0` and `D = 0`, the second iterate `(kamiyamaCylinderMap R θDeg E C 0)^[2]` leaves
the lower half-space `{p | p 2 < 0}` forward-invariant. -/
theorem mapsTo_lowerHalfSpace_iterate_two_kamiyamaCylinderMap (R θDeg E : ℝ) {C : ℝ}
    (hC : C < 0) :
    Set.MapsTo ((kamiyamaCylinderMap R θDeg E C 0)^[2]) {p | p 2 < 0} {p | p 2 < 0} :=
  fun p hp ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact kamiyamaCylinderMap_two_neg_of_pos hC (kamiyamaCylinderMap_two_pos_of_neg hC hp)

/-- When `C < 0` and `D = 0`, any point `x` on the upper half-space `0 < x 2` alternates strictly
between the upper half-space (`0 < ((f^[2 * k]) x) 2`) and lower half-space
(`((f^[2 * k + 1]) x) 2 < 0`). -/
theorem kamiyamaCylinderMap_iterate_two_sign_of_pos {R θDeg E C : ℝ} (hC : C < 0)
    {x : Fin 3 → ℝ} (hx : 0 < x 2) (k : ℕ) :
    0 < ((kamiyamaCylinderMap R θDeg E C 0)^[2 * k] x) 2 ∧
      ((kamiyamaCylinderMap R θDeg E C 0)^[2 * k + 1] x) 2 < 0 := by
  let f := kamiyamaCylinderMap R θDeg E C 0
  induction k with
  | zero =>
      exact ⟨hx, kamiyamaCylinderMap_two_neg_of_pos (R := R) (θDeg := θDeg) (E := E) hC hx⟩
  | succ j ih =>
      have hev : 0 < ((f^[2 * (j + 1)]) x) 2 := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Function.iterate_succ_apply']
        exact kamiyamaCylinderMap_two_pos_of_neg (R := R) (θDeg := θDeg) (E := E) hC ih.2
      exact ⟨hev, by
        rw [Function.iterate_succ_apply']
        exact kamiyamaCylinderMap_two_neg_of_pos (R := R) (θDeg := θDeg) (E := E) hC hev⟩

/-- Strict parity characterization of the half-space alternation for `C < 0`, `D = 0`, `0 < x 2`:
`0 < ((f^[k]) x) 2 ↔ Even k` and `((f^[k]) x) 2 < 0 ↔ Odd k`. -/
theorem kamiyamaCylinderMap_iterate_two_sign_iff {R θDeg E C : ℝ} (hC : C < 0)
    {x : Fin 3 → ℝ} (hx : 0 < x 2) (k : ℕ) :
    (0 < ((kamiyamaCylinderMap R θDeg E C 0)^[k] x) 2 ↔ Even k) ∧
      (((kamiyamaCylinderMap R θDeg E C 0)^[k] x) 2 < 0 ↔ Odd k) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hpos :=
      (kamiyamaCylinderMap_iterate_two_sign_of_pos (R := R) (θDeg := θDeg) (E := E) hC hx m).1
    rw [two_mul] at hpos
    have hev : Even (m + m) := ⟨m, rfl⟩
    have hno : ¬ Odd (m + m) := Nat.not_odd_iff_even.mpr hev
    exact ⟨⟨fun _ ↦ hev, fun _ ↦ hpos⟩,
      ⟨fun hneg ↦ False.elim (lt_asymm hpos hneg), fun h ↦ absurd h hno⟩⟩
  · have hneg :=
      (kamiyamaCylinderMap_iterate_two_sign_of_pos (R := R) (θDeg := θDeg) (E := E) hC hx m).2
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hne : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr hodd
    exact ⟨⟨fun hpos ↦ False.elim (lt_asymm hpos hneg), fun h ↦ absurd h hne⟩,
      ⟨fun _ ↦ hodd, fun _ ↦ hneg⟩⟩

/-- Exact $2 \times 2$ Cramer eigenvector `![w₀, w₁, 1]` in `EuclideanSpace ℝ (Fin 3)` for a
block upper-triangular $3 \times 3$ matrix `J` with eigenvalue `lam = J 2 2`. -/
noncomputable def kamiyamaBlockEigVec (J : Matrix (Fin 3) (Fin 3) ℝ) (lam : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let a00 := J 0 0 - lam
  let a01 := J 0 1
  let a10 := J 1 0
  let a11 := J 1 1 - lam
  let det2 := a00 * a11 - a01 * a10
  WithLp.toLp 2
    ![-((a11 * J 0 2 - a01 * J 1 2) / det2),
      -((a00 * J 1 2 - a10 * J 0 2) / det2),
      1]

/-- Definitional unfolding of `kamiyamaBlockEigVec`. -/
lemma kamiyamaBlockEigVec_def (J : Matrix (Fin 3) (Fin 3) ℝ) (lam : ℝ) :
    kamiyamaBlockEigVec J lam =
      let a00 := J 0 0 - lam
      let a01 := J 0 1
      let a10 := J 1 0
      let a11 := J 1 1 - lam
      let det2 := a00 * a11 - a01 * a10
      WithLp.toLp 2
        ![-((a11 * J 0 2 - a01 * J 1 2) / det2),
          -((a00 * J 1 2 - a10 * J 0 2) / det2),
          1] := by rfl

/-- `kamiyamaBlockEigVec J lam` is always nonzero (its third coordinate is `1`). -/
theorem kamiyamaBlockEigVec_ne_zero (J : Matrix (Fin 3) (Fin 3) ℝ) (lam : ℝ) :
    kamiyamaBlockEigVec J lam ≠ 0 := fun h ↦ by
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) h
  simp [kamiyamaBlockEigVec_def] at h2

/-- When row 2 of `J` is `[0, 0, lam]` and `(J 0 0 - lam) * (J 1 1 - lam) - J 0 1 * J 1 0 ≠ 0`,
`kamiyamaBlockEigVec J lam` is an exact eigenvector of `J` with eigenvalue `lam`. -/
theorem kamiyamaBlockEigVec_mulVec {J : Matrix (Fin 3) (Fin 3) ℝ} {lam : ℝ}
    (h20 : J 2 0 = 0) (h21 : J 2 1 = 0) (h22 : J 2 2 = lam)
    (hdet : (J 0 0 - lam) * (J 1 1 - lam) - J 0 1 * J 1 0 ≠ 0) :
    J *ᵥ (kamiyamaBlockEigVec J lam).ofLp = lam • (kamiyamaBlockEigVec J lam).ofLp := by
  let d : ℝ := (J 0 0 - lam) * (J 1 1 - lam) - J 0 1 * J 1 0
  have hd : d ≠ 0 := hdet
  have hw0 : (kamiyamaBlockEigVec J lam).ofLp 0 =
      -(((J 1 1 - lam) * J 0 2 - J 0 1 * J 1 2) / d) := by
    simp [kamiyamaBlockEigVec_def, d]
  have hw1 : (kamiyamaBlockEigVec J lam).ofLp 1 =
      -(((J 0 0 - lam) * J 1 2 - J 1 0 * J 0 2) / d) := by
    simp [kamiyamaBlockEigVec_def, d]
  have hw2 : (kamiyamaBlockEigVec J lam).ofLp 2 = 1 := by
    simp [kamiyamaBlockEigVec_def]
  ext i; match i with
  | 0 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw0, hw1, hw2,
        Pi.smul_apply, smul_eq_mul]
      rw [show J 0 2 * 1 = (J 0 2 * d) / d from by rw [mul_one, mul_div_cancel_right₀ _ hd]]
      simp only [mul_neg, div_eq_mul_inv]
      dsimp only [d]; ring
  | 1 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw0, hw1, hw2,
        Pi.smul_apply, smul_eq_mul]
      rw [show J 1 2 * 1 = (J 1 2 * d) / d from by rw [mul_one, mul_div_cancel_right₀ _ hd]]
      simp only [mul_neg, div_eq_mul_inv]
      dsimp only [d]; ring
  | 2 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw2, h20, h21, h22,
        Pi.smul_apply, smul_eq_mul]
      ring

end

end Papers.arxiv_2509_12943
