module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Díaz-Elbal, Andrei
   Martínez-Finkelshtein, Darío Ramos-López, "Sampling patterns for Zernike-like bases in
   non-standard geometries", arXiv:2504.04442, https://arxiv.org/abs/2504.04442v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04442.ZernikeSingleIndex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Disk Sampling Patterns and Unisolvency for Zernike Circle Polynomials

Defines the Zernike collocation matrix on the unit disk, bivariate polynomial unisolvency,
Bos concentric-circle node configurations (Bos arrays), a constructive proof of the Bojanov–Xu
(2003) unisolvency theorem under standard Lean axioms, Optimal Concentric Sampling (OCS) nodes,
and Carnicer–Godés nodes.

## Main declarations

* **Collocation & unisolvency**: `zernikeCollocationMatrix`, `IsUnisolventOnDisk`,
  `isUnit_zernikeCollocationMatrix_iff_isUnisolventOnDisk`,
  `existsUnique_interpolant_of_isUnisolventOnDisk`.
* **Bos arrays & Bojanov–Xu theorem**: `bosNumCircles`, `bosCircleNodeCount`,
  `sum_bosCircleNodeCount`, `IsBosRadii`, `bosNodeIndexEquiv`, `bosCircleAngle`, `bosNodes`,
  `norm_bosNodes_le_one`, `norm_bosNodes_lt_one`, `bosNodes_injective`,
  `isUnisolventOnDisk_bosNodes`, `isUnit_zernikeCollocationMatrix_bosNodes`.
* **Optimal Concentric Sampling (OCS)**: `ocsChebyshevNode`, `ocsRadius`, `ocsNodes`,
  `ocsRadius_even_last`, `ocsRadius_odd_last_pos`, `isBosRadii_ocsRadius`, `ocsRadius_lt_one`,
  `norm_ocsNodes_lt_one`, `isUnisolventOnDisk_ocsNodes`,
  `isUnit_zernikeCollocationMatrix_ocsNodes`.
* **Carnicer–Godés points**: `carnicerRadius`, `carnicerNodes`, `carnicerRadius_zero`,
  `carnicerRadius_even_last`, `isBosRadii_carnicerRadius`, `norm_carnicerNodes_le_one`,
  `isUnisolventOnDisk_carnicerNodes`, `isUnit_zernikeCollocationMatrix_carnicerNodes`.

## Source correspondence

* `template.tex` (`arXiv:2504.04442v1`, Section 2):
  - Collocation matrix `Z_N` and bivariate polynomial interpolation:
    `zernikeCollocationMatrix`, `IsUnisolventOnDisk`,
    `isUnit_zernikeCollocationMatrix_iff_isUnisolventOnDisk`,
    `existsUnique_interpolant_of_isUnisolventOnDisk`.
  - Bos arrays (`k = ⌊n/2⌋ + 1`, `n_j = 2n - 4j + 5`, `∑ n_j = N`) and Bojanov–Xu (2003)
    unisolvency theorem: `bosNumCircles`, `bosCircleNodeCount`, `sum_bosCircleNodeCount`,
    `IsBosRadii`, `bosNodes`, `isUnisolventOnDisk_bosNodes`,
    `isUnit_zernikeCollocationMatrix_bosNodes`.
  - Optimal Concentric Sampling (eq. (1)) and Carnicer–Godés points (eq. (2)):
    `ocsChebyshevNode`, `ocsRadius`, `ocsNodes`, `isBosRadii_ocsRadius`,
    `isUnisolventOnDisk_ocsNodes`, `carnicerRadius`, `carnicerNodes`,
    `isBosRadii_carnicerRadius`, `isUnisolventOnDisk_carnicerNodes`.

## Formalization Notes

None.
-/

public section

open Finset Polynomial
open scoped Matrix Real

namespace Papers.arxiv_2504_04442

/-! ### 1. Collocation Matrix and Polynomial Interpolation on the Unit Disk -/

section CollocationAndInterpolation

/-- Collocation matrix `Z_N = (Z_{i-1}(s_j))_{i,j=1}^N` of single-indexed Zernike circle
polynomials evaluated at nodes `s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def zernikeCollocationMatrix (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin (zernikeCount n)) (Fin (zernikeCount n)) ℝ :=
  Matrix.of fun i j ↦ zernikeDiskSingle i.1 (s j)

/-- Definitional formula for `zernikeCollocationMatrix`. -/
theorem zernikeCollocationMatrix_def (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    zernikeCollocationMatrix n s = Matrix.of fun i j ↦ zernikeDiskSingle i.1 (s j) := by
  rfl

/-- Entrywise evaluation of `zernikeCollocationMatrix`. -/
@[simp, grind =]
theorem zernikeCollocationMatrix_apply (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2))
    (i j : Fin (zernikeCount n)) :
    zernikeCollocationMatrix n s i j = zernikeDiskSingle i.1 (s j) := by
  rfl

/-- Unisolvency predicate for `zernikeCount n` nodes in `ℝ^2` with respect to bivariate
polynomials of total degree `≤ n`. -/
def IsUnisolventOnDisk (n : ℕ) (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ n,
    (∀ j, MvPolynomial.eval (fun k ↦ s j k) P = 0) → P = 0

/-- Characterization of `IsUnisolventOnDisk`. -/
@[simp, grind =]
theorem isUnisolventOnDisk_iff (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    IsUnisolventOnDisk n s ↔
      ∀ P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ n,
        (∀ j, MvPolynomial.eval (fun k ↦ s j k) P = 0) → P = 0 := by
  rfl

private lemma eval_linearComb_zernikeMvPoly (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2))
    (c : Fin (zernikeCount n) → ℝ) (j : Fin (zernikeCount n)) :
    MvPolynomial.eval (fun k ↦ s j k)
        ((∑ i, c i • zernikeMvPolyBasis n i :
            MvPolynomial.restrictTotalDegree (Fin 2) ℝ n) : MvPolynomial (Fin 2) ℝ) =
      ((zernikeCollocationMatrix n s)ᵀ.mulVec c) j := by
  have hcoe : ((∑ i, c i • zernikeMvPolyBasis n i :
        MvPolynomial.restrictTotalDegree (Fin 2) ℝ n) : MvPolynomial (Fin 2) ℝ) =
      ∑ i : Fin (zernikeCount n), c i • zernikeMvPoly i.1 := by
    simp only [Submodule.coe_sum, Submodule.coe_smul, coe_zernikeMvPolyBasis]
  rw [hcoe, map_sum]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, eval_zernikeMvPoly,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, zernikeCollocationMatrix_apply,
    mul_comm]

/-- The Zernike collocation matrix `zernikeCollocationMatrix n s` is invertible (`IsUnit`) if and
only if the node configuration `s` is unisolvent on `ℝ^2` for degree `≤ n`. -/
theorem isUnit_zernikeCollocationMatrix_iff_isUnisolventOnDisk (n : ℕ)
    (s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)) :
    IsUnit (zernikeCollocationMatrix n s) ↔ IsUnisolventOnDisk n s := by
  have hunit_tr : IsUnit (zernikeCollocationMatrix n s) ↔
      IsUnit (zernikeCollocationMatrix n s)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  rw [hunit_tr, ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro hinj P hP hvan
    set Q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ n := ⟨P, hP⟩
    set c : Fin (zernikeCount n) → ℝ := fun i ↦ (zernikeMvPolyBasis n).repr Q i
    have hQ : Q = ∑ i, c i • zernikeMvPolyBasis n i :=
      ((zernikeMvPolyBasis n).sum_repr Q).symm
    have hc : (zernikeCollocationMatrix n s)ᵀ.mulVec c =
        (zernikeCollocationMatrix n s)ᵀ.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      ext j
      rw [← eval_linearComb_zernikeMvPoly, ← hQ]
      exact hvan j
    have hc0 : c = 0 := hinj hc
    have hQ0 : Q = 0 := by
      rw [hQ, hc0]
      simp
    exact congrArg Subtype.val hQ0
  · intro huni c₁ c₂ hc
    have hc' : (zernikeCollocationMatrix n s)ᵀ.mulVec (c₁ - c₂) = 0 := by
      rw [Matrix.mulVec_sub, hc, sub_self]
    set Q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ n :=
      ∑ i, (c₁ - c₂) i • zernikeMvPolyBasis n i
    have hvan : ∀ j, MvPolynomial.eval (fun k ↦ s j k) (Q : MvPolynomial (Fin 2) ℝ) = 0 := by
      intro j
      rw [eval_linearComb_zernikeMvPoly, hc', Pi.zero_apply]
    have hQ0 : (Q : MvPolynomial (Fin 2) ℝ) = 0 := huni Q.1 Q.2 hvan
    ext i
    exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp
      (zernikeMvPolyBasis n).linearIndependent) (c₁ - c₂) (Subtype.ext hQ0) i)

/-- Existence and uniqueness of a bivariate polynomial interpolant of total degree `≤ n` for
arbitrary nodal data `w : Fin (zernikeCount n) → ℝ` at a unisolvent node set `s`. -/
theorem existsUnique_interpolant_of_isUnisolventOnDisk (n : ℕ)
    {s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)} (hs : IsUnisolventOnDisk n s)
    (w : Fin (zernikeCount n) → ℝ) :
    ∃! P : MvPolynomial (Fin 2) ℝ,
      P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ n ∧
        ∀ j, MvPolynomial.eval (fun k ↦ s j k) P = w j := by
  have hunit : IsUnit (zernikeCollocationMatrix n s)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact (isUnit_zernikeCollocationMatrix_iff_isUnisolventOnDisk n s).mpr hs
  obtain ⟨u, hu⟩ := hunit
  set c : Fin (zernikeCount n) → ℝ := (↑u⁻¹ : Matrix _ _ ℝ).mulVec w
  set Q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ n := ∑ i, c i • zernikeMvPolyBasis n i
  refine ⟨Q.1, ⟨Q.2, fun j ↦ ?_⟩, fun P ⟨hP, hPw⟩ ↦ ?_⟩
  · rw [eval_linearComb_zernikeMvPoly, ← hu, Matrix.mulVec_mulVec, Units.mul_inv,
      Matrix.one_mulVec]
  · have hsub : P - Q.1 = 0 := by
      refine hs (P - Q.1) (Submodule.sub_mem _ hP Q.2) fun j ↦ ?_
      rw [map_sub, hPw j, eval_linearComb_zernikeMvPoly, ← hu, Matrix.mulVec_mulVec,
        Units.mul_inv, Matrix.one_mulVec, sub_self]
    exact sub_eq_zero.mp hsub

end CollocationAndInterpolation

/-! ### 2. Bos Arrays and Bojanov–Xu (2003) Unisolvency Theorem -/

section BosArrays

/-- Number of concentric circles `k = ⌊n / 2⌋ + 1` in a degree-`n` Bos array. -/
def bosNumCircles (n : ℕ) : ℕ :=
  n / 2 + 1

/-- Definitional formula for `bosNumCircles`. -/
theorem bosNumCircles_def (n : ℕ) : bosNumCircles n = n / 2 + 1 := by
  rfl

/-- Positivity of `bosNumCircles n`. -/
theorem bosNumCircles_pos (n : ℕ) : 0 < bosNumCircles n := by
  rw [bosNumCircles_def]
  omega

/-- Number of equally spaced nodes `n_j = 2n + 1 - 4j` on circle `j` (0-indexed) of a
degree-`n` Bos array. -/
def bosCircleNodeCount (n j : ℕ) : ℕ :=
  2 * n + 1 - 4 * j

/-- Definitional formula for `bosCircleNodeCount`. -/
theorem bosCircleNodeCount_def (n j : ℕ) : bosCircleNodeCount n j = 2 * n + 1 - 4 * j := by
  rfl

/-- Positivity of `bosCircleNodeCount n j` for `j < bosNumCircles n`. -/
theorem bosCircleNodeCount_pos {n j : ℕ} (hj : j < bosNumCircles n) :
    0 < bosCircleNodeCount n j := by
  rw [bosNumCircles_def] at hj
  rw [bosCircleNodeCount_def]
  omega

/-- Total node count identity across all concentric circles of a Bos array:
`∑_{j=0}^{k-1} (2n + 1 - 4j) = (n + 1)(n + 2) / 2`. -/
theorem sum_bosCircleNodeCount (n : ℕ) :
    ∑ j ∈ Finset.range (bosNumCircles n), bosCircleNodeCount n j = zernikeCount n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [bosNumCircles_def, zernikeCount_def]
    simp [bosCircleNodeCount_def]
  | one =>
    rw [bosNumCircles_def, zernikeCount_def]
    simp [bosCircleNodeCount_def]
  | more n ih _ =>
    have hk : bosNumCircles (n + 2) = bosNumCircles n + 1 := by
      simp only [bosNumCircles_def]
      omega
    have hshift : ∀ j, bosCircleNodeCount (n + 2) (j + 1) = bosCircleNodeCount n j := fun j ↦ by
      simp only [bosCircleNodeCount_def]
      omega
    have h0 : bosCircleNodeCount (n + 2) 0 = 2 * n + 5 := by
      simp only [bosCircleNodeCount_def]
      omega
    rw [hk, Finset.sum_range_succ']
    simp_rw [hshift]
    rw [ih, h0]
    have hcnt1 : 2 * zernikeCount n = (n + 1) * (n + 2) := by
      rw [zernikeCount_def]
      exact Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd
    have hcnt2 : 2 * zernikeCount (n + 2) = (n + 3) * (n + 4) := by
      rw [zernikeCount_def]
      exact Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 3)).two_dvd
    nlinarith [hcnt1, hcnt2]

/-- `Fin`-indexed total node count identity for a degree-`n` Bos array. -/
theorem sum_fin_bosCircleNodeCount (n : ℕ) :
    ∑ j : Fin (bosNumCircles n), bosCircleNodeCount n j.1 = zernikeCount n := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ bosCircleNodeCount n j), sum_bosCircleNodeCount]

/-- Admissibility condition for Bos array radii `r : Fin (bosNumCircles n) → ℝ`:
strictly decreasing radii in `[0, 1]`, strictly positive on every circle carrying more than one
node. -/
def IsBosRadii (n : ℕ) (r : Fin (bosNumCircles n) → ℝ) : Prop :=
  StrictAnti r ∧ (∀ j, 0 ≤ r j ∧ r j ≤ 1) ∧
    (∀ j : Fin (bosNumCircles n), 1 < bosCircleNodeCount n j.1 → 0 < r j)

/-- Characterization of `IsBosRadii`. -/
@[simp, grind =]
theorem isBosRadii_iff (n : ℕ) (r : Fin (bosNumCircles n) → ℝ) :
    IsBosRadii n r ↔
      StrictAnti r ∧ (∀ j, 0 ≤ r j ∧ r j ≤ 1) ∧
        (∀ j : Fin (bosNumCircles n), 1 < bosCircleNodeCount n j.1 → 0 < r j) := by
  rfl

/-- Canonical equivalence indexing the `zernikeCount n` nodes of a Bos array by pairs `(j, ℓ)`
of a circle index `j` and an angular index `ℓ`. -/
def bosNodeIndexEquiv (n : ℕ) :
    (Σ j : Fin (bosNumCircles n), Fin (bosCircleNodeCount n j)) ≃ Fin (zernikeCount n) :=
  finSigmaFinEquiv.trans (finCongr (sum_fin_bosCircleNodeCount n))

/-- Definitional formula for `bosNodeIndexEquiv`. -/
theorem bosNodeIndexEquiv_def (n : ℕ) :
    bosNodeIndexEquiv n = finSigmaFinEquiv.trans (finCongr (sum_fin_bosCircleNodeCount n)) := by
  rfl

/-- Polar angle `θ₀ j + 2π ℓ / n_j` of the `ℓ`-th node on circle `j` of a Bos array. -/
noncomputable def bosCircleAngle (n : ℕ) (j : Fin (bosNumCircles n))
    (ℓ : Fin (bosCircleNodeCount n j)) (θ₀ : Fin (bosNumCircles n) → ℝ) : ℝ :=
  θ₀ j + 2 * Real.pi * (ℓ : ℝ) / (bosCircleNodeCount n j : ℝ)

/-- Definitional formula for `bosCircleAngle`. -/
theorem bosCircleAngle_def (n : ℕ) (j : Fin (bosNumCircles n))
    (ℓ : Fin (bosCircleNodeCount n j)) (θ₀ : Fin (bosNumCircles n) → ℝ) :
    bosCircleAngle n j ℓ θ₀ = θ₀ j + 2 * Real.pi * (ℓ : ℝ) / (bosCircleNodeCount n j : ℝ) := by
  rfl

/-- Bos array node configuration `s : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2)` placing
`(r j cos θ_{j,ℓ}, r j sin θ_{j,ℓ})` at `bosNodeIndexEquiv n ⟨j, ℓ⟩`. -/
noncomputable def bosNodes (n : ℕ) (r : Fin (bosNumCircles n) → ℝ)
    (θ₀ : Fin (bosNumCircles n) → ℝ) :
    Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2) :=
  fun x ↦
    let p := (bosNodeIndexEquiv n).symm x
    !₂[r p.1 * Real.cos (bosCircleAngle n p.1 p.2 θ₀),
       r p.1 * Real.sin (bosCircleAngle n p.1 p.2 θ₀)]

/-- Definitional formula for `bosNodes`. -/
theorem bosNodes_def (n : ℕ) (r θ₀ : Fin (bosNumCircles n) → ℝ) :
    bosNodes n r θ₀ = fun x ↦
      let p := (bosNodeIndexEquiv n).symm x
      !₂[r p.1 * Real.cos (bosCircleAngle n p.1 p.2 θ₀),
         r p.1 * Real.sin (bosCircleAngle n p.1 p.2 θ₀)] := by
  rfl

/-- Evaluation of `bosNodes` at `bosNodeIndexEquiv n ⟨j, ℓ⟩`. -/
@[simp, grind =]
theorem bosNodes_apply (n : ℕ) (r θ₀ : Fin (bosNumCircles n) → ℝ)
    (j : Fin (bosNumCircles n)) (ℓ : Fin (bosCircleNodeCount n j)) :
    bosNodes n r θ₀ (bosNodeIndexEquiv n ⟨j, ℓ⟩) =
      !₂[r j * Real.cos (bosCircleAngle n j ℓ θ₀),
         r j * Real.sin (bosCircleAngle n j ℓ θ₀)] := by
  rw [bosNodes_def]
  dsimp only
  rw [Equiv.symm_apply_apply]

private lemma norm_polar_vec {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(!₂[r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  refine (sq_eq_sq₀ (norm_nonneg _) hr).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

/-- Every Bos array node lies in the closed unit disk `‖x‖ ≤ 1`. -/
theorem norm_bosNodes_le_one {n : ℕ} {r : Fin (bosNumCircles n) → ℝ}
    (hr : IsBosRadii n r) (θ₀ : Fin (bosNumCircles n) → ℝ) (x : Fin (zernikeCount n)) :
    ‖bosNodes n r θ₀ x‖ ≤ 1 := by
  obtain ⟨⟨j, ℓ⟩, rfl⟩ := (bosNodeIndexEquiv n).surjective x
  rw [bosNodes_apply, norm_polar_vec (hr.2.1 j).1]
  exact (hr.2.1 j).2

/-- If all Bos array radii are strictly less than `1`, every Bos array node lies in the open
unit disk `‖x‖ < 1`. -/
theorem norm_bosNodes_lt_one {n : ℕ} {r : Fin (bosNumCircles n) → ℝ}
    (hr : IsBosRadii n r) (hr1 : ∀ j, r j < 1) (θ₀ : Fin (bosNumCircles n) → ℝ)
    (x : Fin (zernikeCount n)) :
    ‖bosNodes n r θ₀ x‖ < 1 := by
  obtain ⟨⟨j, ℓ⟩, rfl⟩ := (bosNodeIndexEquiv n).surjective x
  rw [bosNodes_apply, norm_polar_vec (hr.2.1 j).1]
  exact hr1 j

private lemma eq_zero_of_cos_eq_one {α : ℝ} (h0 : 0 ≤ α) (h2pi : α < 2 * Real.pi)
    (hcos : Real.cos α = 1) : α = 0 := by
  by_contra hne
  have hpos : 0 < α := lt_of_le_of_ne h0 (Ne.symm hne)
  rcases le_total α Real.pi with hpi | hpi
  · have hlt : Real.cos α < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0, hpi⟩ hpos
    rw [Real.cos_zero, hcos] at hlt
    exact lt_irrefl 1 hlt
  · have hlt : Real.cos (2 * Real.pi - α) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by linarith, by linarith⟩ (by linarith)
    rw [Real.cos_two_pi_sub, Real.cos_zero, hcos] at hlt
    exact lt_irrefl 1 hlt

private lemma circle_angle_inj {m : ℕ} (θ₀ : ℝ) {ℓ₁ ℓ₂ : Fin m}
    (hcos : Real.cos (θ₀ + 2 * Real.pi * (ℓ₁ : ℝ) / (m : ℝ)) =
      Real.cos (θ₀ + 2 * Real.pi * (ℓ₂ : ℝ) / (m : ℝ)))
    (hsin : Real.sin (θ₀ + 2 * Real.pi * (ℓ₁ : ℝ) / (m : ℝ)) =
      Real.sin (θ₀ + 2 * Real.pi * (ℓ₂ : ℝ) / (m : ℝ))) :
    ℓ₁ = ℓ₂ := by
  wlog hle : ℓ₁.1 ≤ ℓ₂.1
  · exact (this θ₀ hcos.symm hsin.symm (le_of_not_ge hle)).symm
  have hm_pos : 0 < m := Fin.pos ℓ₁
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  set α : ℝ :=
    (θ₀ + 2 * Real.pi * (ℓ₂ : ℝ) / (m : ℝ)) - (θ₀ + 2 * Real.pi * (ℓ₁ : ℝ) / (m : ℝ))
  have hα_eq : α = ((ℓ₂.1 - ℓ₁.1 : ℕ) : ℝ) / (m : ℝ) * (2 * Real.pi) := by
    rw [Nat.cast_sub hle]
    dsimp only [α]
    ring
  have hα_cos : Real.cos α = 1 := by
    rw [Real.cos_sub, hcos, hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  have hα0 : 0 ≤ α := by
    rw [hα_eq]
    positivity
  have hα2pi : α < 2 * Real.pi := by
    rw [hα_eq]
    have hlt1 : ((ℓ₂.1 - ℓ₁.1 : ℕ) : ℝ) / (m : ℝ) < 1 := by
      rw [div_lt_one hm_real]
      exact Nat.cast_lt.mpr (by omega)
    nlinarith [Real.pi_pos]
  have hzero := eq_zero_of_cos_eq_one hα0 hα2pi hα_cos
  rw [hα_eq, mul_eq_zero] at hzero
  rcases hzero with hdiv | h2pi
  · rw [div_eq_zero_iff] at hdiv
    rcases hdiv with hdiff | hm0
    · exact Fin.ext (by have := Nat.cast_eq_zero.mp hdiff; omega)
    · exact absurd hm0 hm_real.ne'
  · exact absurd h2pi (mul_ne_zero two_ne_zero Real.pi_ne_zero)

/-- Distinct indices in a Bos array map to distinct points in `ℝ^2`. -/
theorem bosNodes_injective {n : ℕ} {r : Fin (bosNumCircles n) → ℝ}
    (hr : IsBosRadii n r) (θ₀ : Fin (bosNumCircles n) → ℝ) :
    Function.Injective (bosNodes n r θ₀) := by
  intro x₁ x₂ hx
  obtain ⟨⟨j₁, ℓ₁⟩, rfl⟩ := (bosNodeIndexEquiv n).surjective x₁
  obtain ⟨⟨j₂, ℓ₂⟩, rfl⟩ := (bosNodeIndexEquiv n).surjective x₂
  have hr_eq : r j₁ = r j₂ := by
    have hnorm := congrArg norm hx
    rwa [bosNodes_apply, bosNodes_apply, norm_polar_vec (hr.2.1 j₁).1,
      norm_polar_vec (hr.2.1 j₂).1] at hnorm
  have hj : j₁ = j₂ := hr.1.injective hr_eq
  subst hj
  congr 1
  simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
  by_cases hcnt : bosCircleNodeCount n j₁ ≤ 1
  · exact Fin.ext (by omega)
  · have hr_pos : 0 < r j₁ := hr.2.2 j₁ (lt_of_not_ge hcnt)
    rw [bosNodes_apply, bosNodes_apply] at hx
    have h0 : r j₁ * Real.cos (bosCircleAngle n j₁ ℓ₁ θ₀) =
        r j₁ * Real.cos (bosCircleAngle n j₁ ℓ₂ θ₀) := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx
    have h1 : r j₁ * Real.sin (bosCircleAngle n j₁ ℓ₁ θ₀) =
        r j₁ * Real.sin (bosCircleAngle n j₁ ℓ₂ θ₀) := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx
    exact circle_angle_inj (θ₀ j₁)
      (mul_left_cancel₀ hr_pos.ne' h0) (mul_left_cancel₀ hr_pos.ne' h1)

/-! #### Rational Circle Parametrization and Circle Division Lemmas -/

private noncomputable def circleRatTerm (n : ℕ) (R : ℝ) (P : MvPolynomial (Fin 2) ℝ)
    (d : Fin 2 →₀ ℕ) : ℝ[X] :=
  Polynomial.C (P.coeff d * R ^ (d 0 + d 1)) *
    (1 - Polynomial.X ^ 2) ^ d 0 *
    (2 * Polynomial.X) ^ d 1 *
    (1 + Polynomial.X ^ 2) ^ (n - d 0 - d 1)

private noncomputable def circleRatPoly (n : ℕ) (R : ℝ) (P : MvPolynomial (Fin 2) ℝ) : ℝ[X] :=
  ∑ d ∈ P.support, circleRatTerm n R P d

private lemma natDegree_circleRatTerm_le {n : ℕ} {R : ℝ} {P : MvPolynomial (Fin 2) ℝ}
    {d : Fin 2 →₀ ℕ} (hd_le : d 0 + d 1 ≤ n) :
    (circleRatTerm n R P d).natDegree ≤ 2 * n - d 1 := by
  have h1 : (Polynomial.C (P.coeff d * R ^ (d 0 + d 1))).natDegree ≤ 0 :=
    (Polynomial.natDegree_C _).le
  have hsub : (1 - Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hmulX : (2 * Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_mul_le).trans (by simp)
  have hadd : (1 + Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  have h2 : ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ d 0).natDegree ≤ 2 * d 0 :=
    (Polynomial.natDegree_pow_le).trans (by nlinarith [hsub])
  have h3 : ((2 * Polynomial.X : ℝ[X]) ^ d 1).natDegree ≤ d 1 :=
    (Polynomial.natDegree_pow_le).trans (by nlinarith [hmulX])
  have h4 : ((1 + Polynomial.X ^ 2 : ℝ[X]) ^ (n - d 0 - d 1)).natDegree ≤
      2 * (n - d 0 - d 1) :=
    (Polynomial.natDegree_pow_le).trans (by nlinarith [hadd])
  rw [circleRatTerm]
  have htot : (Polynomial.C (P.coeff d * R ^ (d 0 + d 1)) *
      (1 - Polynomial.X ^ 2) ^ d 0 * (2 * Polynomial.X) ^ d 1 *
      (1 + Polynomial.X ^ 2) ^ (n - d 0 - d 1)).natDegree ≤
      0 + 2 * d 0 + d 1 + 2 * (n - d 0 - d 1) := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    refine (add_le_add (Polynomial.natDegree_mul_le) h4).trans ?_
    exact add_le_add (add_le_add ((Polynomial.natDegree_mul_le).trans (add_le_add h1 h2)) h3) le_rfl
  omega

private lemma eval_circleRatPoly {n : ℕ} {R : ℝ} {P : MvPolynomial (Fin 2) ℝ}
    (hdeg : P.totalDegree ≤ n) (t : ℝ) :
    (circleRatPoly n R P).eval t =
      (1 + t ^ 2) ^ n *
        MvPolynomial.eval ![R * (1 - t ^ 2) / (1 + t ^ 2), R * (2 * t) / (1 + t ^ 2)] P := by
  rw [circleRatPoly]
  change (Polynomial.evalRingHom t) (∑ d ∈ P.support, circleRatTerm n R P d) = _
  rw [map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_le : d 0 + d 1 ≤ n := by
    have h1 : d.sum (fun _ e ↦ e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
    exact h1.trans hdeg
  have hprod : (∏ i : Fin 2, (![R * (1 - t ^ 2) / (1 + t ^ 2),
      R * (2 * t) / (1 + t ^ 2)] i) ^ d i) =
      (R * (1 - t ^ 2) / (1 + t ^ 2)) ^ d 0 * (R * (2 * t) / (1 + t ^ 2)) ^ d 1 := by
    rw [Fin.prod_univ_two]
    rfl
  rw [hprod]
  change (circleRatTerm n R P d).eval t = _
  simp only [circleRatTerm, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hden0 : (1 + t ^ 2) ^ d 0 ≠ 0 := pow_ne_zero _ hden
  have hden1 : (1 + t ^ 2) ^ d 1 ≠ 0 := pow_ne_zero _ hden
  have hpow_n : (1 + t ^ 2) ^ n =
      (1 + t ^ 2) ^ d 0 * (1 + t ^ 2) ^ d 1 * (1 + t ^ 2) ^ (n - d 0 - d 1) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hpow_n, pow_add R (d 0) (d 1), div_pow, div_pow]
  have hcancel :
      ((1 + t ^ 2) ^ d 0 * (1 + t ^ 2) ^ d 1 * (1 + t ^ 2) ^ (n - d 0 - d 1)) *
        (P.coeff d * ((R * (1 - t ^ 2)) ^ d 0 / (1 + t ^ 2) ^ d 0 *
          ((R * (2 * t)) ^ d 1 / (1 + t ^ 2) ^ d 1))) =
      P.coeff d * (((1 + t ^ 2) ^ d 0 * ((R * (1 - t ^ 2)) ^ d 0 / (1 + t ^ 2) ^ d 0)) *
        ((1 + t ^ 2) ^ d 1 * ((R * (2 * t)) ^ d 1 / (1 + t ^ 2) ^ d 1))) *
        (1 + t ^ 2) ^ (n - d 0 - d 1) := by ring
  rw [hcancel, mul_div_cancel₀ _ hden0, mul_div_cancel₀ _ hden1]
  simp only [mul_pow]
  ring

private lemma natDegree_circleRatPoly_le {n : ℕ} {R : ℝ} {P : MvPolynomial (Fin 2) ℝ}
    (hdeg : P.totalDegree ≤ n) :
    (circleRatPoly n R P).natDegree ≤ 2 * n := by
  rw [circleRatPoly]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
  have hd_le : d 0 + d 1 ≤ n := by
    have h1 : d.sum (fun _ e ↦ e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
    exact h1.trans hdeg
  exact (natDegree_circleRatTerm_le hd_le).trans (Nat.sub_le (2 * n) (d 1))

private lemma coeff_two_mul_circleRatPoly {n : ℕ} {R : ℝ} {P : MvPolynomial (Fin 2) ℝ}
    (hdeg : P.totalDegree ≤ n) :
    (circleRatPoly n R P).coeff (2 * n) = MvPolynomial.eval ![-R, 0] P := by
  rw [circleRatPoly]
  change (Polynomial.lcoeff ℝ (2 * n)) (∑ d ∈ P.support, circleRatTerm n R P d) = _
  rw [map_sum, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_le : d 0 + d 1 ≤ n := by
    have h1 : d.sum (fun _ e ↦ e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
    exact h1.trans hdeg
  have hprod : (∏ i : Fin 2, (![-R, (0 : ℝ)] i) ^ d i) = (-R) ^ d 0 * (0 : ℝ) ^ d 1 := by
    rw [Fin.prod_univ_two]
    rfl
  rw [Polynomial.lcoeff_apply, hprod]
  by_cases hd1 : d 1 = 0
  · rw [circleRatTerm, hd1, pow_zero, pow_zero, mul_one, mul_one]
    have hsub : (1 - Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have hadd : (1 + Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    have h1 : ((Polynomial.C (P.coeff d * R ^ (d 0 + 0)) *
        (1 - Polynomial.X ^ 2) ^ d 0).natDegree) ≤ 2 * d 0 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact (Polynomial.natDegree_pow_le).trans (by nlinarith [hsub])
    have h2 : ((1 + Polynomial.X ^ 2 : ℝ[X]) ^ (n - d 0 - 0)).natDegree ≤
        2 * (n - d 0) := by
      rw [Nat.sub_zero]
      exact (Polynomial.natDegree_pow_le).trans (by nlinarith [hadd])
    have hsum_deg : 2 * d 0 + 2 * (n - d 0) = 2 * n := by omega
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (2 * d 0, 2 * (n - d 0))]
    · have hc1 : (Polynomial.C (P.coeff d * R ^ (d 0 + 0)) *
          (1 - Polynomial.X ^ 2) ^ d 0).coeff (2 * d 0) =
          P.coeff d * R ^ d 0 * (-1) ^ d 0 := by
        rw [add_zero, Polynomial.coeff_C_mul]
        have hmon : (1 - Polynomial.X ^ 2 : ℝ[X]) = -(Polynomial.X ^ 2 - 1) := by ring
        rw [hmon, neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg,
          ← Polynomial.C_pow, Polynomial.coeff_C_mul]
        have hmonic : (Polynomial.X ^ 2 - Polynomial.C 1 : ℝ[X]).Monic := by
          rw [sub_eq_add_neg, ← Polynomial.C_neg]
          exact Polynomial.monic_X_pow_add_C (-1 : ℝ) (by decide)
        have hdegX : (Polynomial.X ^ 2 - Polynomial.C 1 : ℝ[X]).natDegree = 2 := by
          rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_X_pow_add_C]
        have hdeg2 : ((Polynomial.X ^ 2 - Polynomial.C 1 : ℝ[X]) ^ d 0).natDegree = 2 * d 0 := by
          rw [Polynomial.natDegree_pow, hdegX, mul_comm]
        have hlead : ((Polynomial.X ^ 2 - Polynomial.C 1 : ℝ[X]) ^ d 0).coeff (2 * d 0) = 1 := by
          rw [← hdeg2]
          exact (hmonic.pow (d 0)).leadingCoeff
        rw [hlead]
        ring
      have hc2 : ((1 + Polynomial.X ^ 2 : ℝ[X]) ^ (n - d 0 - 0)).coeff (2 * (n - d 0)) = 1 := by
        rw [Nat.sub_zero]
        have hmonic : (1 + Polynomial.X ^ 2 : ℝ[X]).Monic := by
          rw [add_comm, ← Polynomial.C_1]
          exact Polynomial.monic_X_pow_add_C (1 : ℝ) (by decide)
        have hdegX : (1 + Polynomial.X ^ 2 : ℝ[X]).natDegree = 2 := by
          rw [add_comm, ← Polynomial.C_1, Polynomial.natDegree_X_pow_add_C]
        have hdeg2 : ((1 + Polynomial.X ^ 2 : ℝ[X]) ^ (n - d 0)).natDegree = 2 * (n - d 0) := by
          rw [Polynomial.natDegree_pow, hdegX, mul_comm]
        rw [← hdeg2]
        exact (hmonic.pow (n - d 0)).leadingCoeff
      rw [hc1, hc2]
      ring
    · intro x hx hne
      have hadd_x : x.1 + x.2 = 2 * n := Finset.mem_antidiagonal.mp hx
      rcases lt_trichotomy x.1 (2 * d 0) with hlt | heq | hgt
      · have hgt2 : 2 * (n - d 0) < x.2 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h2 hgt2), mul_zero]
      · have heq2 : x.2 = 2 * (n - d 0) := by omega
        exact absurd (Prod.ext heq heq2) hne
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 hgt), zero_mul]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr hsum_deg) hnot
  · have hd1_pos : 0 < d 1 := Nat.pos_of_ne_zero hd1
    rw [zero_pow hd1_pos.ne', mul_zero, mul_zero]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hlt := natDegree_circleRatTerm_le (R := R) (P := P) hd_le
    omega

private lemma rat_circle_param {R x y : ℝ} (hxy : x ^ 2 + y ^ 2 = R ^ 2) (hx : x ≠ -R) :
    let t := y / (R + x)
    R * (1 - t ^ 2) / (1 + t ^ 2) = x ∧ R * (2 * t) / (1 + t ^ 2) = y := by
  have hRx : R + x ≠ 0 := fun h ↦ hx (by linarith)
  have hy2 : y ^ 2 = R ^ 2 - x ^ 2 := by linarith
  have hden : 1 + (y / (R + x)) ^ 2 ≠ 0 := by positivity
  constructor
  · field_simp [hRx, hden]
    rw [hy2]
    ring
  · field_simp [hRx, hden]
    rw [hy2]
    ring

private lemma rat_circle_param_inj {R x₁ y₁ x₂ y₂ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = R ^ 2) (hx1 : x₁ ≠ -R)
    (h2 : x₂ ^ 2 + y₂ ^ 2 = R ^ 2) (hx2 : x₂ ≠ -R)
    (ht : y₁ / (R + x₁) = y₂ / (R + x₂)) : x₁ = x₂ ∧ y₁ = y₂ := by
  obtain ⟨h1x, h1y⟩ := rat_circle_param h1 hx1
  obtain ⟨h2x, h2y⟩ := rat_circle_param h2 hx2
  rw [ht] at h1x h1y
  exact ⟨h1x.symm.trans h2x, h1y.symm.trans h2y⟩

private lemma poly_eq_zero_of_circle_vanish {n : ℕ} {R : ℝ} (hR : 0 < R) (θ₀ : ℝ)
    {P : MvPolynomial (Fin 2) ℝ} (hdeg : P.totalDegree ≤ n)
    (hvan : ∀ ℓ : Fin (2 * n + 1),
      MvPolynomial.eval
        ![R * Real.cos (θ₀ + 2 * Real.pi * (ℓ : ℝ) / ((2 * n + 1 : ℕ) : ℝ)),
          R * Real.sin (θ₀ + 2 * Real.pi * (ℓ : ℝ) / ((2 * n + 1 : ℕ) : ℝ))] P = 0) :
    ∀ x y : ℝ, x ^ 2 + y ^ 2 = R ^ 2 → MvPolynomial.eval ![x, y] P = 0 := by
  set Q : ℝ[X] := circleRatPoly n R P
  let px : Fin (2 * n + 1) → ℝ := fun ℓ ↦
    R * Real.cos (θ₀ + 2 * Real.pi * (ℓ : ℝ) / ((2 * n + 1 : ℕ) : ℝ))
  let py : Fin (2 * n + 1) → ℝ := fun ℓ ↦
    R * Real.sin (θ₀ + 2 * Real.pi * (ℓ : ℝ) / ((2 * n + 1 : ℕ) : ℝ))
  have hcircle : ∀ ℓ, px ℓ ^ 2 + py ℓ ^ 2 = R ^ 2 := fun ℓ ↦ by
    dsimp only [px, py]
    linear_combination R ^ 2 * Real.cos_sq_add_sin_sq _
  have hp_inj : ∀ ℓ₁ ℓ₂ : Fin (2 * n + 1), px ℓ₁ = px ℓ₂ → py ℓ₁ = py ℓ₂ → ℓ₁ = ℓ₂ :=
    fun ℓ₁ ℓ₂ hx hy ↦ circle_angle_inj θ₀
      (mul_left_cancel₀ hR.ne' hx) (mul_left_cancel₀ hR.ne' hy)
  have hQ0 : Q = 0 := by
    by_cases hneg : ∃ ℓ₀ : Fin (2 * n + 1), px ℓ₀ = -R
    · obtain ⟨ℓ₀, hℓ₀⟩ := hneg
      have hy0 : py ℓ₀ = 0 := by
        have hc := hcircle ℓ₀
        rw [hℓ₀] at hc
        nlinarith
      have hlead0 : Q.coeff (2 * n) = 0 := by
        change (circleRatPoly n R P).coeff (2 * n) = 0
        rw [coeff_two_mul_circleRatPoly hdeg]
        have hv0 := hvan ℓ₀
        dsimp only [px, py] at hℓ₀ hy0
        rwa [hℓ₀, hy0] at hv0
      rcases eq_or_ne n 0 with rfl | hn_pos
      · have hdeg0 : Q.natDegree ≤ 0 := by simpa using natDegree_circleRatPoly_le hdeg
        rw [Polynomial.eq_C_of_natDegree_le_zero hdeg0]
        simpa using hlead0
      · have hn_gt0 : 0 < n := Nat.pos_of_ne_zero hn_pos
        by_contra hQ_ne
        have hdeg_lt : Q.natDegree < 2 * n := by
          have hdeg_le : Q.natDegree ≤ 2 * n := natDegree_circleRatPoly_le hdeg
          by_contra hge
          have hdeg_eq : Q.natDegree = 2 * n := by omega
          have hlc : Q.leadingCoeff = 0 := by
            rw [Polynomial.leadingCoeff, hdeg_eq]
            exact hlead0
          rw [Polynomial.leadingCoeff_eq_zero] at hlc
          exact hQ_ne hlc
        let S : Finset ℝ := (Finset.univ.erase ℓ₀).image (fun ℓ ↦ py ℓ / (R + px ℓ))
        have hS_sub : ∀ t ∈ S, t ∈ Q.roots := by
          intro t ht
          rw [Finset.mem_image] at ht
          obtain ⟨ℓ, hℓ_mem, rfl⟩ := ht
          have hℓ_ne : ℓ ≠ ℓ₀ := (Finset.mem_erase.mp hℓ_mem).1
          have hx_ne : px ℓ ≠ -R := by
            intro hpx
            have hpy : py ℓ = 0 := by
              have hc := hcircle ℓ
              rw [hpx] at hc
              nlinarith
            exact hℓ_ne (hp_inj ℓ ℓ₀ (hpx.trans hℓ₀.symm) (hpy.trans hy0.symm))
          obtain ⟨hx_eq, hy_eq⟩ := rat_circle_param (hcircle ℓ) hx_ne
          rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
          change (circleRatPoly n R P).eval (py ℓ / (R + px ℓ)) = 0
          rw [eval_circleRatPoly hdeg, hx_eq, hy_eq, hvan ℓ, mul_zero]
        have hS_card : S.card = 2 * n := by
          rw [Finset.card_image_of_injOn]
          · simp
          · intro ℓ₁ h1 ℓ₂ h2 ht
            have hx1 : px ℓ₁ ≠ -R := fun hpx ↦ (Finset.mem_erase.mp h1).1
              (hp_inj ℓ₁ ℓ₀ (hpx.trans hℓ₀.symm)
                (by have hc := hcircle ℓ₁; rw [hpx] at hc; nlinarith [hy0]))
            have hx2 : px ℓ₂ ≠ -R := fun hpx ↦ (Finset.mem_erase.mp h2).1
              (hp_inj ℓ₂ ℓ₀ (hpx.trans hℓ₀.symm)
                (by have hc := hcircle ℓ₂; rw [hpx] at hc; nlinarith [hy0]))
            obtain ⟨hx_eq, hy_eq⟩ := rat_circle_param_inj (hcircle ℓ₁) hx1 (hcircle ℓ₂) hx2 ht
            exact hp_inj ℓ₁ ℓ₂ hx_eq hy_eq
        have hle_roots : S.card ≤ Q.roots.card := by
          calc
            S.card ≤ Q.roots.toFinset.card :=
              Finset.card_le_card fun t ht ↦ Multiset.mem_toFinset.mpr (hS_sub t ht)
            _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
        have hroots_le : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
        omega
    · push Not at hneg
      have hdeg_le : Q.natDegree ≤ 2 * n := natDegree_circleRatPoly_le hdeg
      let S : Finset ℝ := Finset.univ.image (fun ℓ ↦ py ℓ / (R + px ℓ))
      have hS_card : S.card = 2 * n + 1 := by
        rw [Finset.card_image_of_injOn]
        · simp
        · intro ℓ₁ _ ℓ₂ _ ht
          obtain ⟨hx_eq, hy_eq⟩ :=
            rat_circle_param_inj (hcircle ℓ₁) (hneg ℓ₁) (hcircle ℓ₂) (hneg ℓ₂) ht
          exact hp_inj ℓ₁ ℓ₂ hx_eq hy_eq
      by_contra hQ_ne
      have hS_sub : ∀ t ∈ S, t ∈ Q.roots := by
        intro t ht
        rw [Finset.mem_image] at ht
        obtain ⟨ℓ, _, rfl⟩ := ht
        obtain ⟨hx_eq, hy_eq⟩ := rat_circle_param (hcircle ℓ) (hneg ℓ)
        rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
        change (circleRatPoly n R P).eval (py ℓ / (R + px ℓ)) = 0
        rw [eval_circleRatPoly hdeg, hx_eq, hy_eq, hvan ℓ, mul_zero]
      have hle_roots : S.card ≤ Q.roots.card := by
        calc
          S.card ≤ Q.roots.toFinset.card :=
            Finset.card_le_card fun t ht ↦ Multiset.mem_toFinset.mpr (hS_sub t ht)
          _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
      have hroots_le : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
      omega
  intro x y hxy
  by_cases hx : x = -R
  · have hy : y = 0 := by
      rw [hx] at hxy
      nlinarith
    rw [hx, hy, ← coeff_two_mul_circleRatPoly hdeg]
    change Q.coeff (2 * n) = 0
    rw [hQ0, Polynomial.coeff_zero]
  · obtain ⟨hx_eq, hy_eq⟩ := rat_circle_param hxy hx
    set t : ℝ := y / (R + x)
    have hden : (1 + t ^ 2) ^ n ≠ 0 := by positivity
    have hev : (1 + t ^ 2) ^ n * MvPolynomial.eval ![x, y] P = 0 := by
      rw [← hx_eq, ← hy_eq, ← eval_circleRatPoly hdeg t]
      change Q.eval t = 0
      rw [hQ0, Polynomial.eval_zero]
    exact (mul_eq_zero.mp hev).resolve_left hden

private lemma eval_finSuccEquiv_eq (F : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    MvPolynomial.eval ![x, y] F =
      Polynomial.eval x ((MvPolynomial.finSuccEquiv ℝ 1 F).map (MvPolynomial.eval ![y])) := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    have hC : (MvPolynomial.finSuccEquiv ℝ 1) (MvPolynomial.C r) =
        Polynomial.C (MvPolynomial.C r) :=
      AlgEquiv.commutes (MvPolynomial.finSuccEquiv ℝ 1) r
    rw [MvPolynomial.eval_C, hC, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_C]
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
    fin_cases i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · dsimp only
      have h1 : (⟨1, by decide⟩ : Fin 2) = Fin.succ 0 := rfl
      rw [h1, MvPolynomial.finSuccEquiv_X_succ]
      simp

private noncomputable def toPoly1 (F : MvPolynomial (Fin 1) ℝ) : ℝ[X] :=
  ∑ d ∈ F.support, Polynomial.C (F.coeff d) * Polynomial.X ^ (d 0)

private lemma eval_toPoly1 (F : MvPolynomial (Fin 1) ℝ) (y : ℝ) :
    (toPoly1 F).eval y = MvPolynomial.eval ![y] F := by
  rw [toPoly1]
  change (Polynomial.evalRingHom y)
    (∑ d ∈ F.support, Polynomial.C (F.coeff d) * Polynomial.X ^ (d 0)) = _
  rw [map_sum, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Fin.prod_univ_one]
  simp

private lemma fin1_finsupp_eq (d : Fin 1 →₀ ℕ) : d = Finsupp.single 0 (d 0) :=
  Finsupp.ext fun i ↦ by fin_cases i; simp

private lemma coeff_toPoly1 (F : MvPolynomial (Fin 1) ℝ) (k : ℕ) :
    (toPoly1 F).coeff k = F.coeff (Finsupp.single 0 k) := by
  rw [toPoly1]
  have hsum : (∑ d ∈ F.support, Polynomial.C (F.coeff d) * Polynomial.X ^ (d 0)).coeff k =
      ∑ d ∈ F.support, (Polynomial.C (F.coeff d) * Polynomial.X ^ (d 0)).coeff k :=
    map_sum (Polynomial.lcoeff ℝ k) _ F.support
  rw [hsum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hmem : Finsupp.single (0 : Fin 1) k ∈ F.support
  · rw [Finset.sum_eq_single (Finsupp.single 0 k)]
    · simp
    · intro d _ hd
      have hne : k ≠ d 0 := fun hk ↦ hd (hk ▸ fin1_finsupp_eq d)
      simp [hne]
    · intro hnot
      exact absurd hmem hnot
  · rw [MvPolynomial.notMem_support_iff.mp hmem, Finset.sum_eq_zero]
    intro d hd
    have hne : k ≠ d 0 := fun hk ↦ hmem (hk ▸ fin1_finsupp_eq d ▸ hd)
    simp [hne]

private lemma toPoly1_injective : Function.Injective toPoly1 := by
  intro F G hFG
  ext d
  rw [fin1_finsupp_eq d, ← coeff_toPoly1 F (d 0), ← coeff_toPoly1 G (d 0), hFG]

private lemma mvPoly_div_circle {R : ℝ} (hR : 0 < R) {P : MvPolynomial (Fin 2) ℝ}
    (hvan : ∀ x y : ℝ, x ^ 2 + y ^ 2 = R ^ 2 → MvPolynomial.eval ![x, y] P = 0) :
    ∃ P' : MvPolynomial (Fin 2) ℝ,
      P = (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C (R ^ 2)) * P' := by
  set D : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C (R ^ 2)
  set e := MvPolynomial.finSuccEquiv ℝ 1
  have heD : e D = Polynomial.X ^ 2 +
      Polynomial.C (MvPolynomial.X 0 ^ 2 - MvPolynomial.C (R ^ 2)) := by
    dsimp only [D, e]
    rw [map_sub, map_add, map_pow, map_pow, MvPolynomial.finSuccEquiv_X_zero]
    have hX1 : (MvPolynomial.finSuccEquiv ℝ 1) (MvPolynomial.X (Fin.succ 0)) =
        Polynomial.C (MvPolynomial.X 0) := MvPolynomial.finSuccEquiv_X_succ
    have hC : (MvPolynomial.finSuccEquiv ℝ 1) (MvPolynomial.C (R ^ 2)) =
        Polynomial.C (MvPolynomial.C (R ^ 2)) :=
      AlgEquiv.commutes (MvPolynomial.finSuccEquiv ℝ 1) (R ^ 2)
    change Polynomial.X ^ 2 + ((MvPolynomial.finSuccEquiv ℝ 1) (MvPolynomial.X (Fin.succ 0))) ^ 2 -
        (MvPolynomial.finSuccEquiv ℝ 1) (MvPolynomial.C (R ^ 2)) = _
    rw [hX1, hC, ← Polynomial.C_pow, add_sub_assoc]
    congr 1
    exact Polynomial.C_sub.symm
  have hmonic : (e D).Monic := by
    rw [heD]
    exact Polynomial.monic_X_pow_add_C _ (by decide)
  have hdegD : (e D).natDegree = 2 := by
    rw [heD]
    exact Polynomial.natDegree_X_pow_add_C
  have hne1 : e D ≠ 1 := fun h1 ↦ by
    have h := congrArg Polynomial.natDegree h1
    rw [hdegD, Polynomial.natDegree_one] at h
    omega
  set q := (e P) /ₘ (e D)
  set rem := (e P) %ₘ (e D)
  have hdiv : e P = rem + e D * q := (Polynomial.modByMonic_add_div (e P) (e D)).symm
  have hrem_deg : rem.natDegree < 2 :=
    hdegD ▸ Polynomial.natDegree_modByMonic_lt (e P) hmonic hne1
  have hrem_eq : rem = Polynomial.C (rem.coeff 0) + Polynomial.C (rem.coeff 1) * Polynomial.X := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · have hk : rem.natDegree < k + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
  set A : MvPolynomial (Fin 1) ℝ := rem.coeff 0
  set B : MvPolynomial (Fin 1) ℝ := rem.coeff 1
  have hAB : ∀ y ∈ Set.Ioo 0 R, MvPolynomial.eval ![y] A = 0 ∧ MvPolynomial.eval ![y] B = 0 := by
    intro y ⟨hy0, hyR⟩
    have hpos : 0 < R ^ 2 - y ^ 2 := by nlinarith
    set x : ℝ := Real.sqrt (R ^ 2 - y ^ 2)
    have hx_pos : 0 < x := Real.sqrt_pos.mpr hpos
    have hxy_pos : x ^ 2 + y ^ 2 = R ^ 2 := by
      rw [Real.sq_sqrt hpos.le]
      ring
    have hxy_neg : (-x) ^ 2 + y ^ 2 = R ^ 2 := by
      rw [neg_sq]
      exact hxy_pos
    have heval_rel : ∀ u : ℝ, u ^ 2 + y ^ 2 = R ^ 2 →
        MvPolynomial.eval ![y] A + MvPolynomial.eval ![y] B * u = 0 := by
      intro u huy
      have hP0 : MvPolynomial.eval ![u, y] P = 0 := hvan u y huy
      have hD0 : MvPolynomial.eval ![u, y] D = 0 := by
        simp [D, huy]
      rw [eval_finSuccEquiv_eq D u y] at hD0
      change Polynomial.eval u (Polynomial.map (MvPolynomial.eval ![y]) (e D)) = 0 at hD0
      rw [eval_finSuccEquiv_eq P u y] at hP0
      change Polynomial.eval u (Polynomial.map (MvPolynomial.eval ![y]) (e P)) = 0 at hP0
      rw [hdiv, hrem_eq] at hP0
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        hD0, zero_mul, add_zero] at hP0
      exact hP0
    have h1 := heval_rel x hxy_pos
    have h2 := heval_rel (-x) hxy_neg
    have hA0 : MvPolynomial.eval ![y] A = 0 := by linarith
    have hBx0 : MvPolynomial.eval ![y] B * x = 0 := by linarith
    exact ⟨hA0, (mul_eq_zero.mp hBx0).resolve_right hx_pos.ne'⟩
  have hvan_Ioo : ∀ F : MvPolynomial (Fin 1) ℝ,
      (∀ y ∈ Set.Ioo 0 R, MvPolynomial.eval ![y] F = 0) → F = 0 := by
    intro F hF
    have hf0 : toPoly1 F = 0 := by
      by_contra hf_ne
      have hsub : Set.Ioo 0 R ⊆ ((toPoly1 F).roots.toFinset : Set ℝ) := by
        intro y hy
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot,
          eval_toPoly1 F y]
        exact hF y hy
      exact (Set.Ioo_infinite hR) ((toPoly1 F).roots.toFinset.finite_toSet.subset hsub)
    exact toPoly1_injective (by rw [hf0]; simp [toPoly1])
  have hA0 : A = 0 := hvan_Ioo A fun y hy ↦ (hAB y hy).1
  have hB0 : B = 0 := hvan_Ioo B fun y hy ↦ (hAB y hy).2
  have hrem0 : rem = 0 := by
    rw [hrem_eq, hA0, hB0]
    simp
  rw [hrem0, zero_add] at hdiv
  refine ⟨e.symm q, ?_⟩
  have hP_eq : P = e.symm (e D * q) := (e.symm_apply_eq.mpr hdiv.symm).symm
  simpa [e] using hP_eq

private lemma totalDegree_circle_mul {R : ℝ} {P' : MvPolynomial (Fin 2) ℝ} (hP' : P' ≠ 0) :
    P'.totalDegree + 2 ≤
      ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
        MvPolynomial.C (R ^ 2)) * P').totalDegree := by
  set k : ℕ := P'.totalDegree
  have hsupp : P'.support.Nonempty := MvPolynomial.support_nonempty.mpr hP'
  obtain ⟨d0, hd0_mem, hd0_deg⟩ :=
    Finset.exists_mem_eq_sup P'.support hsupp (fun d ↦ d.sum fun _ e ↦ e)
  have hk_eq : d0 0 + d0 1 = k := by
    have hsup : P'.support.sup (fun d ↦ d.sum fun _ e ↦ e) = k := rfl
    rw [hsup, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hd0_deg
    exact hd0_deg.symm
  set S : Finset (Fin 2 →₀ ℕ) := P'.support.filter (fun d ↦ d 0 + d 1 = k)
  have hd0_S : d0 ∈ S := Finset.mem_filter.mpr ⟨hd0_mem, hk_eq⟩
  obtain ⟨d, hd_S, hd_max⟩ := Finset.exists_mem_eq_sup S ⟨d0, hd0_S⟩ (fun d ↦ d 0)
  have hd_mem : d ∈ P'.support := (Finset.mem_filter.mp hd_S).1
  have hd_deg : d 0 + d 1 = k := (Finset.mem_filter.mp hd_S).2
  set m : Fin 2 →₀ ℕ := d + Finsupp.single 0 2
  have hm0 : m 0 = d 0 + 2 := by simp [m]
  have hm1 : m 1 = d 1 := by simp [m]
  have hm_deg : m 0 + m 1 = k + 2 := by omega
  have hexp : (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C (R ^ 2)) * P' =
      MvPolynomial.X 0 ^ 2 * P' + MvPolynomial.X 1 ^ 2 * P' - MvPolynomial.C (R ^ 2) * P' := by
    ring
  have hc0 : (MvPolynomial.X 0 ^ 2 * P').coeff m = P'.coeff d := by
    rw [MvPolynomial.X_pow_eq_monomial]
    dsimp only [m]
    rw [add_comm d (Finsupp.single 0 2), MvPolynomial.coeff_monomial_mul, one_mul]
  have hc1 : (MvPolynomial.X 1 ^ 2 * P').coeff m = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial]
    by_cases hm1_lt : m 1 < 2
    · rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hadd : x.1 + x.2 = m := by simpa using hx
      have hne : x.1 ≠ Finsupp.single 1 2 := by
        intro heq
        have h1 : (x.1 + x.2) 1 = m 1 := congrArg (fun f ↦ f 1) hadd
        rw [heq] at h1
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h1
        omega
      simp [MvPolynomial.coeff_monomial, hne.symm]
    · set d' : Fin 2 →₀ ℕ := Finsupp.single 0 (d 0 + 2) + Finsupp.single 1 (m 1 - 2)
      have h01 : (Finsupp.single (1 : Fin 2) (m 1 - 2)) 0 = 0 :=
        Finsupp.single_eq_of_ne (by decide)
      have h10 : (Finsupp.single (0 : Fin 2) (d 0 + 2)) 1 = 0 :=
        Finsupp.single_eq_of_ne (by decide)
      have hm_eq : Finsupp.single 1 2 + d' = m := by
        ext i
        fin_cases i <;> simp [d', m]; omega
      rw [← hm_eq, MvPolynomial.coeff_monomial_mul, one_mul]
      by_contra hd'_ne
      have hd'_mem : d' ∈ P'.support := MvPolynomial.mem_support_iff.mpr hd'_ne
      have hd'_deg : d' 0 + d' 1 = k := by
        simp only [d', Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, h01, h10]
        omega
      have hd'_le : d' 0 ≤ d 0 := by
        have hle_sup : d' 0 ≤ S.sup (fun x ↦ x 0) :=
          Finset.le_sup (f := fun x : Fin 2 →₀ ℕ ↦ x 0) (Finset.mem_filter.mpr ⟨hd'_mem, hd'_deg⟩)
        have hd'0 : d' 0 = d 0 + 2 := by simp [d']
        omega
      have hd'0 : d' 0 = d 0 + 2 := by simp [d']
      omega
  have hc2 : (MvPolynomial.C (R ^ 2) * P').coeff m = 0 := by
    rw [MvPolynomial.coeff_C_mul]
    have hm_not : m ∉ P'.support := by
      intro hm_mem
      have hm_le : m.sum (fun _ e ↦ e) ≤ P'.totalDegree := MvPolynomial.le_totalDegree hm_mem
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hm_le
      omega
    rw [MvPolynomial.notMem_support_iff.mp hm_not, mul_zero]
  have hm_supp : m ∈ ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 -
      MvPolynomial.C (R ^ 2)) * P').support := by
    rw [MvPolynomial.mem_support_iff, hexp, sub_eq_add_neg]
    have hcoeff_eq :
        ((MvPolynomial.X 0 ^ 2 * P' + MvPolynomial.X 1 ^ 2 * P') +
          -(MvPolynomial.C (R ^ 2) * P')).coeff m =
        (MvPolynomial.X 0 ^ 2 * P').coeff m + (MvPolynomial.X 1 ^ 2 * P').coeff m -
          (MvPolynomial.C (R ^ 2) * P').coeff m := by
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, sub_eq_add_neg]
      rfl
    rw [hcoeff_eq, hc0, hc1, hc2, add_zero, sub_zero]
    exact MvPolynomial.mem_support_iff.mp hd_mem
  have hm_le : m.sum (fun _ e ↦ e) ≤
      ((MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C (R ^ 2)) * P').totalDegree :=
    MvPolynomial.le_totalDegree hm_supp
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hm_le
  omega

/-- **Bojanov–Xu (2003) Unisolvency Theorem**: every Bos array with admissible radii
`IsBosRadii n r` and arbitrary angular offsets `θ₀` is unisolvent on `ℝ^2` for bivariate
polynomials of total degree `≤ n`. -/
theorem isUnisolventOnDisk_bosNodes {n : ℕ} {r : Fin (bosNumCircles n) → ℝ}
    (hr : IsBosRadii n r) (θ₀ : Fin (bosNumCircles n) → ℝ) :
    IsUnisolventOnDisk n (bosNodes n r θ₀) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [isUnisolventOnDisk_iff]
    intro P hP hvan
    have hP_deg : P.totalDegree ≤ n := (MvPolynomial.mem_restrictTotalDegree (Fin 2) n P).mp hP
    rcases eq_or_ne n 0 with rfl | hn_pos
    · have hP0 : P.totalDegree = 0 := Nat.eq_zero_of_le_zero hP_deg
      have hP_C : P = MvPolynomial.C (P.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hP0
      have hv0 := hvan (bosNodeIndexEquiv 0 ⟨⟨0, bosNumCircles_pos 0⟩,
        ⟨0, bosCircleNodeCount_pos (bosNumCircles_pos 0)⟩⟩)
      rw [hP_C, MvPolynomial.eval_C] at hv0
      rw [hP_C, hv0, map_zero]
    · set j0 : Fin (bosNumCircles n) := ⟨0, bosNumCircles_pos n⟩
      have hcnt0 : 1 < bosCircleNodeCount n j0.1 := by
        simp only [j0, bosCircleNodeCount_def]
        omega
      have hr0_pos : 0 < r j0 := hr.2.2 j0 hcnt0
      have hcnt0_eq : bosCircleNodeCount n j0.1 = 2 * n + 1 := by
        simp [j0, bosCircleNodeCount_def]
      have hvan0 : ∀ ℓ : Fin (2 * n + 1),
          MvPolynomial.eval
            ![r j0 * Real.cos (θ₀ j0 + 2 * Real.pi * (ℓ : ℝ) / ((2 * n + 1 : ℕ) : ℝ)),
              r j0 * Real.sin (θ₀ j0 + 2 * Real.pi * (ℓ : ℝ) / ((2 * n + 1 : ℕ) : ℝ))] P = 0 := by
        intro ℓ
        let ℓ' : Fin (bosCircleNodeCount n j0.1) := ⟨ℓ.1, by omega⟩
        have hv := hvan (bosNodeIndexEquiv n ⟨j0, ℓ'⟩)
        have hvec : (fun k ↦ bosNodes n r θ₀ (bosNodeIndexEquiv n ⟨j0, ℓ'⟩) k) =
            ![r j0 * Real.cos (θ₀ j0 + 2 * Real.pi * (ℓ : ℝ) / ((2 * n + 1 : ℕ) : ℝ)),
              r j0 * Real.sin (θ₀ j0 + 2 * Real.pi * (ℓ : ℝ) / ((2 * n + 1 : ℕ) : ℝ))] := by
          ext k
          fin_cases k
          · simp [bosNodes_apply, bosCircleAngle_def, hcnt0_eq, ℓ']
          · simp [bosNodes_apply, bosCircleAngle_def, hcnt0_eq, ℓ']
        rwa [hvec] at hv
      have hcircle : ∀ x y : ℝ, x ^ 2 + y ^ 2 = r j0 ^ 2 → MvPolynomial.eval ![x, y] P = 0 :=
        poly_eq_zero_of_circle_vanish hr0_pos (θ₀ j0) hP_deg hvan0
      obtain ⟨P', hP_mul⟩ := mvPoly_div_circle hr0_pos hcircle
      by_cases hP'0 : P' = 0
      · rw [hP_mul, hP'0, mul_zero]
      · have hdeg_drop : P'.totalDegree + 2 ≤ P.totalDegree := by
          rw [hP_mul]
          exact totalDegree_circle_mul hP'0
        have hn2 : 2 ≤ n := by omega
        set m : ℕ := n - 2
        have hm_lt : m < n := by omega
        have hn_eq : n = m + 2 := by omega
        have hk_eq : bosNumCircles n = bosNumCircles m + 1 := by
          simp only [bosNumCircles_def]
          omega
        let r' : Fin (bosNumCircles m) → ℝ := fun j ↦ r ⟨j.1 + 1, by omega⟩
        let θ₀' : Fin (bosNumCircles m) → ℝ := fun j ↦ θ₀ ⟨j.1 + 1, by omega⟩
        have hcnt_shift : ∀ j : Fin (bosNumCircles m),
            bosCircleNodeCount m j.1 = bosCircleNodeCount n (j.1 + 1) := fun j ↦ by
          simp only [bosCircleNodeCount_def]
          omega
        have hr' : IsBosRadii m r' := by
          refine ⟨fun j₁ j₂ hj ↦ hr.1 (Fin.mk_lt_mk.mpr (by omega)),
            fun j ↦ hr.2.1 ⟨j.1 + 1, by omega⟩, fun j hj ↦ ?_⟩
          rw [hcnt_shift j] at hj
          exact hr.2.2 ⟨j.1 + 1, by omega⟩ hj
        have hP'_mem : P' ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m :=
          (MvPolynomial.mem_restrictTotalDegree (Fin 2) m P').mpr (by omega)
        have hP'_van : ∀ x : Fin (zernikeCount m),
            MvPolynomial.eval (fun k ↦ bosNodes m r' θ₀' x k) P' = 0 := by
          intro x
          obtain ⟨⟨j, ℓ⟩, rfl⟩ := (bosNodeIndexEquiv m).surjective x
          let j' : Fin (bosNumCircles n) := ⟨j.1 + 1, by omega⟩
          let ℓ' : Fin (bosCircleNodeCount n j'.1) := ⟨ℓ.1, by rw [← hcnt_shift j]; exact ℓ.2⟩
          have hv := hvan (bosNodeIndexEquiv n ⟨j', ℓ'⟩)
          have hang : bosCircleAngle n j' ℓ' θ₀ = bosCircleAngle m j ℓ θ₀' := by
            simp only [bosCircleAngle_def, j', ℓ', θ₀', hcnt_shift j]
          have hnode_eq : bosNodes n r θ₀ (bosNodeIndexEquiv n ⟨j', ℓ'⟩) =
              bosNodes m r' θ₀' (bosNodeIndexEquiv m ⟨j, ℓ⟩) := by
            rw [bosNodes_apply, bosNodes_apply, hang]
          rw [hnode_eq] at hv
          set pt : EuclideanSpace ℝ (Fin 2) := bosNodes m r' θ₀' (bosNodeIndexEquiv m ⟨j, ℓ⟩)
          have hpt_vec : (fun k ↦ pt k) = ![pt 0, pt 1] := by
            ext k
            fin_cases k <;> rfl
          rw [hpt_vec, hP_mul, map_mul, map_sub, map_add, map_pow, map_pow, MvPolynomial.eval_C,
            MvPolynomial.eval_X, MvPolynomial.eval_X] at hv
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv
          have hnorm_sq : pt 0 ^ 2 + pt 1 ^ 2 = r' j ^ 2 := by
            dsimp only [pt]
            rw [bosNodes_apply]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            linear_combination r' j ^ 2 * Real.cos_sq_add_sin_sq _
          have hr'_lt : r' j < r j0 := hr.1 (Fin.mk_lt_mk.mpr (by simp))
          have hr'_nn : 0 ≤ r' j := (hr'.2.1 j).1
          have hdiff_ne : pt 0 ^ 2 + pt 1 ^ 2 - r j0 ^ 2 ≠ 0 := by
            rw [hnorm_sq]
            nlinarith
          have hP'pt : MvPolynomial.eval ![pt 0, pt 1] P' = 0 :=
            (mul_eq_zero.mp hv).resolve_left hdiff_ne
          rwa [hpt_vec]
        have hP'_eq : P' = 0 := ih m hm_lt hr' θ₀' P' hP'_mem hP'_van
        exact absurd hP'_eq hP'0

/-- Invertibility (`IsUnit`) of the Zernike collocation matrix at any admissible Bos array. -/
theorem isUnit_zernikeCollocationMatrix_bosNodes {n : ℕ} {r : Fin (bosNumCircles n) → ℝ}
    (hr : IsBosRadii n r) (θ₀ : Fin (bosNumCircles n) → ℝ) :
    IsUnit (zernikeCollocationMatrix n (bosNodes n r θ₀)) :=
  (isUnit_zernikeCollocationMatrix_iff_isUnisolventOnDisk n (bosNodes n r θ₀)).mpr
    (isUnisolventOnDisk_bosNodes hr θ₀)

end BosArrays

/-! ### 3. Optimal Concentric Sampling (OCS) -/

section OptimalConcentricSampling

/-- Chebyshev zero `ξ_{j, n} = cos((2j + 1)π / (2(n + 1)))` (0-indexed) appearing in the
Optimal Concentric Sampling (OCS) radial formula. -/
noncomputable def ocsChebyshevNode (n j : ℕ) : ℝ :=
  Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * ((n : ℝ) + 1)))

/-- Definitional formula for `ocsChebyshevNode`. -/
theorem ocsChebyshevNode_def (n j : ℕ) :
    ocsChebyshevNode n j = Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * ((n : ℝ) + 1))) := by
  rfl

/-- Optimal Concentric Sampling (OCS) radius on circle `j`:
`r_j = 1.1565 ξ_{j,n} - 0.76535 ξ_{j,n}^2 + 0.60517 ξ_{j,n}^3`. -/
noncomputable def ocsRadius (n : ℕ) (j : Fin (bosNumCircles n)) : ℝ :=
  1.1565 * ocsChebyshevNode n j -
    0.76535 * (ocsChebyshevNode n j) ^ 2 +
    0.60517 * (ocsChebyshevNode n j) ^ 3

/-- Definitional formula for `ocsRadius`. -/
theorem ocsRadius_def (n : ℕ) (j : Fin (bosNumCircles n)) :
    ocsRadius n j =
      1.1565 * ocsChebyshevNode n j -
        0.76535 * (ocsChebyshevNode n j) ^ 2 +
        0.60517 * (ocsChebyshevNode n j) ^ 3 := by
  rfl

/-- Optimal Concentric Sampling (OCS) node configuration on the open unit disk. -/
noncomputable def ocsNodes (n : ℕ) : Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2) :=
  bosNodes n (ocsRadius n) (fun _ ↦ 0)

/-- Definitional formula for `ocsNodes`. -/
theorem ocsNodes_def (n : ℕ) :
    ocsNodes n = bosNodes n (ocsRadius n) (fun _ ↦ 0) := by
  rfl

/-- Pointwise evaluation of `ocsNodes`. -/
@[simp, grind =]
theorem ocsNodes_apply (n : ℕ) (x : Fin (zernikeCount n)) :
    ocsNodes n x = bosNodes n (ocsRadius n) (fun _ ↦ 0) x := by
  rfl

private lemma ocsPoly_strictMono {s t : ℝ} (hst : s < t) :
    1.1565 * s - 0.76535 * s ^ 2 + 0.60517 * s ^ 3 <
      1.1565 * t - 0.76535 * t ^ 2 + 0.60517 * t ^ 3 := by
  have hdiff :
      (1.1565 * t - 0.76535 * t ^ 2 + 0.60517 * t ^ 3) -
        (1.1565 * s - 0.76535 * s ^ 2 + 0.60517 * s ^ 3) =
      (t - s) * (1.1565 - 0.76535 * (t + s) + 0.60517 * (t ^ 2 + t * s + s ^ 2)) := by
    ring
  have hquad : 0 < 1.1565 - 0.76535 * (t + s) + 0.60517 * (t ^ 2 + t * s + s ^ 2) := by
    have hts : t ^ 2 + t * s + s ^ 2 = (3 / 4 : ℝ) * (t + s) ^ 2 + (1 / 4 : ℝ) * (t - s) ^ 2 := by
      ring
    rw [hts]
    nlinarith [sq_nonneg (t - s), sq_nonneg (3 * 0.60517 * (t + s) - 2 * 0.76535)]
  nlinarith

private lemma ocsAngle_bounds {n j : ℕ} (hj : j < bosNumCircles n) :
    0 < (2 * (j : ℝ) + 1) * Real.pi / (2 * ((n : ℝ) + 1)) ∧
      (2 * (j : ℝ) + 1) * Real.pi / (2 * ((n : ℝ) + 1)) ≤ Real.pi / 2 := by
  rw [bosNumCircles_def] at hj
  have hjn : 2 * j ≤ n := by omega
  have hjn' : (2 * (j : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * j + 1 ≤ n + 1)
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ hden two_pos]
  nlinarith [Real.pi_pos]

private lemma ocsChebyshevNode_nonneg {n j : ℕ} (hj : j < bosNumCircles n) :
    0 ≤ ocsChebyshevNode n j := by
  rw [ocsChebyshevNode_def]
  obtain ⟨h0, hpi⟩ := ocsAngle_bounds hj
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi⟩

private lemma ocsChebyshevNode_lt_one {n j : ℕ} (hj : j < bosNumCircles n) :
    ocsChebyshevNode n j < 1 := by
  obtain ⟨h0, hpi⟩ := ocsAngle_bounds hj
  rw [ocsChebyshevNode_def]
  conv_rhs => rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨h0.le, hpi.trans (half_le_self Real.pi_pos.le)⟩ h0

private lemma ocsChebyshevNode_pos_of_two_mul_lt {n j : ℕ} (hj : 2 * j < n) :
    0 < ocsChebyshevNode n j := by
  rw [ocsChebyshevNode_def, ← Real.cos_pi_div_two]
  have hjn' : (2 * (j : ℝ) + 1) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * j + 1 < n + 1)
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hlt : (2 * (j : ℝ) + 1) * Real.pi / (2 * ((n : ℝ) + 1)) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hden two_pos]
    nlinarith [Real.pi_pos]
  have h0 : 0 < (2 * (j : ℝ) + 1) * Real.pi / (2 * ((n : ℝ) + 1)) := by positivity
  exact Real.strictAntiOn_cos ⟨h0.le, hlt.le.trans (half_le_self Real.pi_pos.le)⟩
    ⟨(div_pos Real.pi_pos two_pos).le, half_le_self Real.pi_pos.le⟩ hlt

/-- For even order `n = 2 * m`, the innermost OCS radius vanishes, placing a node at `(0, 0)`. -/
theorem ocsRadius_even_last (m : ℕ) :
    ocsRadius (2 * m) ⟨m, by rw [bosNumCircles_def]; omega⟩ = 0 := by
  have hxi : ocsChebyshevNode (2 * m) m = 0 := by
    rw [ocsChebyshevNode_def]
    have hden : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have hang : (2 * (m : ℝ) + 1) * Real.pi / (2 * (((2 * m : ℕ) : ℝ) + 1)) = Real.pi / 2 := by
      push_cast
      field_simp [hden]
    rw [hang, Real.cos_pi_div_two]
  rw [ocsRadius_def, hxi]
  norm_num

/-- For odd order `n = 2 * m + 1`, the innermost OCS radius is strictly positive. -/
theorem ocsRadius_odd_last_pos (m : ℕ) :
    0 < ocsRadius (2 * m + 1) ⟨m, by rw [bosNumCircles_def]; omega⟩ := by
  have hxi : 0 < ocsChebyshevNode (2 * m + 1) m :=
    ocsChebyshevNode_pos_of_two_mul_lt (by omega)
  have h0 : (0 : ℝ) = 1.1565 * 0 - 0.76535 * 0 ^ 2 + 0.60517 * 0 ^ 3 := by norm_num
  rw [ocsRadius_def, h0]
  exact ocsPoly_strictMono hxi

/-- Strict upper bound `ocsRadius n j < 1` for all `n` and `j`. -/
theorem ocsRadius_lt_one (n : ℕ) (j : Fin (bosNumCircles n)) :
    ocsRadius n j < 1 := by
  have hxi : ocsChebyshevNode n j < 1 := ocsChebyshevNode_lt_one j.2
  have hp1 : 1.1565 * (1 : ℝ) - 0.76535 * 1 ^ 2 + 0.60517 * 1 ^ 3 < 1 := by norm_num
  rw [ocsRadius_def]
  exact (ocsPoly_strictMono hxi).trans hp1

/-- The OCS radii satisfy `IsBosRadii n (ocsRadius n)` for every `n : ℕ`. -/
theorem isBosRadii_ocsRadius (n : ℕ) : IsBosRadii n (ocsRadius n) := by
  refine ⟨fun j₁ j₂ hj ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
  · rw [ocsRadius_def, ocsRadius_def]
    refine ocsPoly_strictMono ?_
    rw [ocsChebyshevNode_def, ocsChebyshevNode_def]
    obtain ⟨h0₁, hpi₁⟩ := ocsAngle_bounds j₁.2
    obtain ⟨h0₂, hpi₂⟩ := ocsAngle_bounds j₂.2
    have hstep : 0 < Real.pi / (2 * ((n : ℝ) + 1)) := by positivity
    have hj' : (2 * (j₁.1 : ℝ) + 1) < (2 * (j₂.1 : ℝ) + 1) := by
      have : (j₁.1 : ℝ) < (j₂.1 : ℝ) := Nat.cast_lt.mpr hj
      linarith
    have hlt : (2 * (j₁.1 : ℝ) + 1) * Real.pi / (2 * ((n : ℝ) + 1)) <
        (2 * (j₂.1 : ℝ) + 1) * Real.pi / (2 * ((n : ℝ) + 1)) := by
      simpa only [mul_div_assoc] using mul_lt_mul_of_pos_right hj' hstep
    exact Real.strictAntiOn_cos ⟨h0₁.le, hpi₁.trans (half_le_self Real.pi_pos.le)⟩
      ⟨h0₂.le, hpi₂.trans (half_le_self Real.pi_pos.le)⟩ hlt
  · refine ⟨?_, (ocsRadius_lt_one n j).le⟩
    have hxi : 0 ≤ ocsChebyshevNode n j := ocsChebyshevNode_nonneg j.2
    have h0 : (0 : ℝ) = 1.1565 * 0 - 0.76535 * 0 ^ 2 + 0.60517 * 0 ^ 3 := by norm_num
    rw [ocsRadius_def, h0]
    rcases eq_or_lt_of_le hxi with h0' | hpos'
    · rw [← h0']
    · exact (ocsPoly_strictMono hpos').le
  · rw [bosCircleNodeCount_def] at hj
    have hxi : 0 < ocsChebyshevNode n j := ocsChebyshevNode_pos_of_two_mul_lt (by omega)
    have h0 : (0 : ℝ) = 1.1565 * 0 - 0.76535 * 0 ^ 2 + 0.60517 * 0 ^ 3 := by norm_num
    rw [ocsRadius_def, h0]
    exact ocsPoly_strictMono hxi

/-- Every Optimal Concentric Sampling (OCS) node lies strictly inside the open unit disk
`‖x‖ < 1`. -/
theorem norm_ocsNodes_lt_one (n : ℕ) (x : Fin (zernikeCount n)) :
    ‖ocsNodes n x‖ < 1 := by
  rw [ocsNodes_apply]
  exact norm_bosNodes_lt_one (isBosRadii_ocsRadius n) (ocsRadius_lt_one n) (fun _ ↦ 0) x

/-- Unisolvency of Optimal Concentric Sampling (OCS) nodes on `ℝ^2` for all `n : ℕ`. -/
theorem isUnisolventOnDisk_ocsNodes (n : ℕ) :
    IsUnisolventOnDisk n (ocsNodes n) := by
  rw [ocsNodes_def]
  exact isUnisolventOnDisk_bosNodes (isBosRadii_ocsRadius n) (fun _ ↦ 0)

/-- Invertibility (`IsUnit`) of the Zernike collocation matrix at Optimal Concentric Sampling
(OCS) nodes for all `n : ℕ`. -/
theorem isUnit_zernikeCollocationMatrix_ocsNodes (n : ℕ) :
    IsUnit (zernikeCollocationMatrix n (ocsNodes n)) :=
  (isUnit_zernikeCollocationMatrix_iff_isUnisolventOnDisk n (ocsNodes n)).mpr
    (isUnisolventOnDisk_ocsNodes n)

end OptimalConcentricSampling

/-! ### 4. Carnicer–Godés Points -/

section CarnicerGodesPoints

/-- Carnicer–Godés radius `r_j = 1 - (2j / n)^a` (0-indexed) with exponent `a > 0`. -/
noncomputable def carnicerRadius (n : ℕ) (a : ℝ) (j : Fin (bosNumCircles n)) : ℝ :=
  1 - ((2 * (j : ℝ)) / (n : ℝ)) ^ a

/-- Definitional formula for `carnicerRadius`. -/
theorem carnicerRadius_def (n : ℕ) (a : ℝ) (j : Fin (bosNumCircles n)) :
    carnicerRadius n a j = 1 - ((2 * (j : ℝ)) / (n : ℝ)) ^ a := by
  rfl

/-- Carnicer–Godés node configuration `carnicerNodes n a` on the closed unit disk. -/
noncomputable def carnicerNodes (n : ℕ) (a : ℝ) :
    Fin (zernikeCount n) → EuclideanSpace ℝ (Fin 2) :=
  bosNodes n (carnicerRadius n a) (fun _ ↦ 0)

/-- Definitional formula for `carnicerNodes`. -/
theorem carnicerNodes_def (n : ℕ) (a : ℝ) :
    carnicerNodes n a = bosNodes n (carnicerRadius n a) (fun _ ↦ 0) := by
  rfl

/-- Pointwise evaluation of `carnicerNodes`. -/
@[simp, grind =]
theorem carnicerNodes_apply (n : ℕ) (a : ℝ) (x : Fin (zernikeCount n)) :
    carnicerNodes n a x = bosNodes n (carnicerRadius n a) (fun _ ↦ 0) x := by
  rfl

/-- The outermost Carnicer–Godés radius (`j = 0`) lies on the unit circle `r_0 = 1`. -/
theorem carnicerRadius_zero (n : ℕ) {a : ℝ} (ha : 0 < a) :
    carnicerRadius n a ⟨0, bosNumCircles_pos n⟩ = 1 := by
  rw [carnicerRadius_def]
  simp [Real.zero_rpow ha.ne']

/-- For positive even order `n = 2 * (m + 1)` and any real exponent `a`, the innermost
Carnicer–Godés radius vanishes. -/
theorem carnicerRadius_even_last (m : ℕ) (a : ℝ) :
    carnicerRadius (2 * (m + 1)) a ⟨m + 1, by rw [bosNumCircles_def]; omega⟩ = 0 := by
  rw [carnicerRadius_def]
  have hden : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hdiv : (2 * ((m + 1 : ℕ) : ℝ)) / ((2 * (m + 1) : ℕ) : ℝ) = 1 := by
    push_cast
    field_simp [hden]
  rw [hdiv, Real.one_rpow, sub_self]

/-- For every `n : ℕ` and `a > 0`, the Carnicer–Godés radii satisfy `IsBosRadii n`. -/
theorem isBosRadii_carnicerRadius (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IsBosRadii n (carnicerRadius n a) := by
  refine ⟨fun j₁ j₂ hj ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
  · have hj2_le : j₂.1 < n / 2 + 1 := j₂.2
    have hn_pos : 0 < n := by omega
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hlt : 2 * (j₁.1 : ℝ) / (n : ℝ) < 2 * (j₂.1 : ℝ) / (n : ℝ) := by
      rw [div_lt_div_iff₀ hn_real hn_real]
      have hj' : (j₁.1 : ℝ) < (j₂.1 : ℝ) := Nat.cast_lt.mpr hj
      nlinarith
    have hnn : 0 ≤ 2 * (j₁.1 : ℝ) / (n : ℝ) := by positivity
    rw [carnicerRadius_def, carnicerRadius_def]
    linarith [Real.rpow_lt_rpow hnn hlt ha]
  · rw [carnicerRadius_def]
    rcases eq_or_ne n 0 with rfl | hn_ne
    · have hj0 : j.1 = 0 := by
        have hlt : j.1 < 0 / 2 + 1 := j.2
        omega
      simp [hj0, Real.zero_rpow ha.ne']
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_ne
      have hj_le : j.1 < n / 2 + 1 := j.2
      have h2j : 2 * j.1 ≤ n := by omega
      have hnn : 0 ≤ 2 * (j.1 : ℝ) / (n : ℝ) := by positivity
      have hle1 : 2 * (j.1 : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr hn_pos)]
        exact_mod_cast h2j
      have hrpow_nn : 0 ≤ (2 * (j.1 : ℝ) / (n : ℝ)) ^ a := Real.rpow_nonneg hnn a
      have hrpow_le1 : (2 * (j.1 : ℝ) / (n : ℝ)) ^ a ≤ 1 := Real.rpow_le_one hnn hle1 ha.le
      exact ⟨by linarith, by linarith⟩
  · rw [bosCircleNodeCount_def] at hj
    have hn_pos : 0 < n := by omega
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hnn : 0 ≤ 2 * (j.1 : ℝ) / (n : ℝ) := by positivity
    have hlt1 : 2 * (j.1 : ℝ) / (n : ℝ) < 1 := by
      rw [div_lt_one hn_real]
      exact_mod_cast (by omega : 2 * j.1 < n)
    rw [carnicerRadius_def]
    linarith [Real.rpow_lt_one hnn hlt1 ha]

/-- Every Carnicer–Godés node lies in the closed unit disk `‖x‖ ≤ 1`. -/
theorem norm_carnicerNodes_le_one (n : ℕ) {a : ℝ} (ha : 0 < a) (x : Fin (zernikeCount n)) :
    ‖carnicerNodes n a x‖ ≤ 1 := by
  rw [carnicerNodes_apply]
  exact norm_bosNodes_le_one (isBosRadii_carnicerRadius n ha) (fun _ ↦ 0) x

/-- Unisolvency of Carnicer–Godés nodes on `ℝ^2` for all `n : ℕ` and `a > 0`. -/
theorem isUnisolventOnDisk_carnicerNodes (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IsUnisolventOnDisk n (carnicerNodes n a) := by
  rw [carnicerNodes_def]
  exact isUnisolventOnDisk_bosNodes (isBosRadii_carnicerRadius n ha) (fun _ ↦ 0)

/-- Invertibility (`IsUnit`) of the Zernike collocation matrix at Carnicer–Godés nodes for all
`n : ℕ` and `a > 0`. -/
theorem isUnit_zernikeCollocationMatrix_carnicerNodes (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IsUnit (zernikeCollocationMatrix n (carnicerNodes n a)) :=
  (isUnit_zernikeCollocationMatrix_iff_isUnisolventOnDisk n (carnicerNodes n a)).mpr
    (isUnisolventOnDisk_carnicerNodes n ha)

end CarnicerGodesPoints

end Papers.arxiv_2504_04442
