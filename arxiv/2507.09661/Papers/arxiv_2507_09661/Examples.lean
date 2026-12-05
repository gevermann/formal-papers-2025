module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Airapetyan, "On the Method of Partial
   Fractions with Matrix Coefficients and Applications", arXiv:2507.09661,
   https://arxiv.org/abs/2507.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2507_09661.Defs

/-!
# Worked Examples for Matrix Partial Fraction Decompositions

Formalization of all five worked examples from Ruben Airapetyan, *On the Method of Partial
Fractions with Matrix Coefficients and Applications* (`arXiv:2507.09661`):

- **Example 2.3** (`MatrixPFD3.tex:205–264`): $3 \times 3$ complex matrix with triple eigenvalue
  $\lambda = 2$, polynomial and rational resolvent partial fraction decompositions, the recurrence
  $(A - 2I)B_3 = 0$, $(A - 2I)B_2 = B_3$, $(A - 2I)B_1 = B_2$, and the three column chains of
  generalized eigenvectors.
- **Example 3.1** (`MatrixPFD3.tex:299–325`): $2 \times 2$ real matrix with distinct real
  eigenvalues $2, 3$ and $e^{tA} = e^{2t} B_1 + e^{3t} B_2$.
- **Example 3.2** (`MatrixPFD3.tex:327–353`): $2 \times 2$ real matrix with complex conjugate
  eigenvalues $\pm 3i$ and $e^{tA} = \cos(3t) B_1 + \frac{1}{3}\sin(3t) B_2$.
- **Example 3.3** (`MatrixPFD3.tex:355–399`): $3 \times 3$ real matrix with characteristic
  polynomial $(s - 1)^2(s + 1)$, matrix exponential $e^{tA}$, and initial value problem solution.
- **Example 3.4** (`MatrixPFD3.tex:401–456`): $3 \times 3$ real matrix with characteristic
  polynomial $(s + 2)(s^2 + 4s + 13)$, matrix exponential $e^{tA}$, and general ODE solution.

## Source correspondence

- `MatrixPFD3.tex` lines 205–264 (Example 2.3).
- `MatrixPFD3.tex` lines 299–325 (Example 3.1).
- `MatrixPFD3.tex` lines 327–353 (Example 3.2).
- `MatrixPFD3.tex` lines 355–399 (Example 3.3).
- `MatrixPFD3.tex` lines 401–456 (Example 3.4).

## Formalization notes

- In `MatrixPFD3.tex` line 454 (Example 3.4), the third column of the $\cos(3t)$ term multiplying
  $C_3$ appears as $[0, 0, -1]^{\mathsf{T}}$ due to a sign slip, whereas the corresponding third
  column of $B_2$ in lines 437 and 441 is $[0, 0, 1]^{\mathsf{T}}$. Here `ex34Sol` uses
  $[0, 0, 1]^{\mathsf{T}}$, and `ex34_line454_sign_counterexample` records that the printed sign
  $[0, 0, -1]^{\mathsf{T}}$ does not satisfy the initial value $[0, 0, 1]^{\mathsf{T}}$ at $t = 0$.
-/

public section

namespace Papers.arxiv_2507_09661

open Matrix Polynomial
open scoped Topology Matrix.Norms.Operator

section Helpers

private lemma hasDerivAt_exp_mul (a t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (a * u)) (a * Real.exp (a * t)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ a * u) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  simpa [mul_comm] using h1.exp

private lemma hasDerivAt_exp_neg_mul_cos (α β t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-α * u) * Real.cos (β * u))
      (-α * (Real.exp (-α * t) * Real.cos (β * t)) -
        β * (Real.exp (-α * t) * Real.sin (β * t))) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -α * u) (-α) t := by
    simpa using (hasDerivAt_id t).const_mul (-α)
  have h2 : HasDerivAt (fun u : ℝ ↦ β * u) β t := by
    simpa using (hasDerivAt_id t).const_mul β
  refine (h1.exp.mul h2.cos).congr_deriv ?_
  ring

private lemma hasDerivAt_exp_neg_mul_sin (α β t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-α * u) * Real.sin (β * u))
      (-α * (Real.exp (-α * t) * Real.sin (β * t)) +
        β * (Real.exp (-α * t) * Real.cos (β * t))) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -α * u) (-α) t := by
    simpa using (hasDerivAt_id t).const_mul (-α)
  have h2 : HasDerivAt (fun u : ℝ ↦ β * u) β t := by
    simpa using (hasDerivAt_id t).const_mul β
  refine (h1.exp.mul h2.sin).congr_deriv ?_
  ring

private lemma exp_eq_of_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (Φ : ℝ → Matrix n n ℝ)
    (h0 : Φ 0 = 1) (hd : ∀ t : ℝ, HasDerivAt Φ (A * Φ t) t) (t : ℝ) :
    NormedSpace.exp (t • A) = Φ t := by
  let g : ℝ → Matrix n n ℝ := fun s ↦ NormedSpace.exp ((t - s) • A) * Φ s
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hlin : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • A))
        (-(NormedSpace.exp ((t - s) • A) * A)) s := by
      refine ((hasDerivAt_exp_smul_const A (t - s)).scomp s hlin).congr_deriv ?_
      rw [neg_one_smul]
      rfl
    refine (hexp.mul (hd s)).congr_deriv ?_
    simp [Matrix.mul_assoc]
  have hconst : g 0 = g t :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) 0 t
  simpa [g, h0] using hconst

private lemma resolvent_inv_of_poly_eq {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F) (R : Matrix n n (RatFunc F))
    (P : Matrix n n F[X]) (d : F[X]) (hd : d ≠ 0)
    (hPR : P.map (algebraMap F[X] (RatFunc F)) = (algebraMap F[X] (RatFunc F) d) • R)
    (hAP : ((X : F[X]) • (1 : Matrix n n F[X]) - A.map C) * P = d • 1) :
    (resolventMatrix A)⁻¹ = R := by
  apply Matrix.inv_eq_right_inv
  have hd_rat : (algebraMap F[X] (RatFunc F) d) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hd
  have hmap := congrArg (Matrix.map · (algebraMap F[X] (RatFunc F))) hAP
  have h1 : (((X : F[X]) • (1 : Matrix n n F[X]) - A.map C).map (algebraMap F[X] (RatFunc F))) =
      resolventMatrix A := by
    ext i j
    by_cases hij : i = j <;>
      simp [hij, resolventMatrix_def, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have h2 : ((d • (1 : Matrix n n F[X])).map (algebraMap F[X] (RatFunc F))) =
      (algebraMap F[X] (RatFunc F) d) • (1 : Matrix n n (RatFunc F)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [Matrix.map_mul, h1, hPR, h2, Matrix.mul_smul] at hmap
  exact smul_right_injective (Matrix n n (RatFunc F)) hd_rat hmap

private lemma charmatrix_eq {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    (A : Matrix n n K) :
    Matrix.charmatrix A = (X : K[X]) • (1 : Matrix n n K[X]) - A.map C := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma fin3_cases_eq {α : Type*} (x y : Fin 3 → α)
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma mat3_cases_eq {α : Type*} (A B : Matrix (Fin 3) (Fin 3) α)
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma mat2_cases_eq {α : Type*} (A B : Matrix (Fin 2) (Fin 2) α)
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma vec3_0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma mat2_00 {α : Type*} (a b c d : α) :
    (![![a, b], ![c, d]] : Matrix (Fin 2) (Fin 2) α) 0 0 = a := rfl
private lemma mat2_01 {α : Type*} (a b c d : α) :
    (![![a, b], ![c, d]] : Matrix (Fin 2) (Fin 2) α) 0 1 = b := rfl
private lemma mat2_10 {α : Type*} (a b c d : α) :
    (![![a, b], ![c, d]] : Matrix (Fin 2) (Fin 2) α) 1 0 = c := rfl
private lemma mat2_11 {α : Type*} (a b c d : α) :
    (![![a, b], ![c, d]] : Matrix (Fin 2) (Fin 2) α) 1 1 = d := rfl

private lemma mat3_00 {α : Type*} (a b c d e f g h i : α) :
    (![![a, b, c], ![d, e, f], ![g, h, i]] : Matrix (Fin 3) (Fin 3) α) 0 0 = a := rfl
private lemma mat3_01 {α : Type*} (a b c d e f g h i : α) :
    (![![a, b, c], ![d, e, f], ![g, h, i]] : Matrix (Fin 3) (Fin 3) α) 0 1 = b := rfl
private lemma mat3_02 {α : Type*} (a b c d e f g h i : α) :
    (![![a, b, c], ![d, e, f], ![g, h, i]] : Matrix (Fin 3) (Fin 3) α) 0 2 = c := rfl
private lemma mat3_10 {α : Type*} (a b c d e f g h i : α) :
    (![![a, b, c], ![d, e, f], ![g, h, i]] : Matrix (Fin 3) (Fin 3) α) 1 0 = d := rfl
private lemma mat3_11 {α : Type*} (a b c d e f g h i : α) :
    (![![a, b, c], ![d, e, f], ![g, h, i]] : Matrix (Fin 3) (Fin 3) α) 1 1 = e := rfl
private lemma mat3_12 {α : Type*} (a b c d e f g h i : α) :
    (![![a, b, c], ![d, e, f], ![g, h, i]] : Matrix (Fin 3) (Fin 3) α) 1 2 = f := rfl
private lemma mat3_20 {α : Type*} (a b c d e f g h i : α) :
    (![![a, b, c], ![d, e, f], ![g, h, i]] : Matrix (Fin 3) (Fin 3) α) 2 0 = g := rfl
private lemma mat3_21 {α : Type*} (a b c d e f g h i : α) :
    (![![a, b, c], ![d, e, f], ![g, h, i]] : Matrix (Fin 3) (Fin 3) α) 2 1 = h := rfl
private lemma mat3_22 {α : Type*} (a b c d e f g h i : α) :
    (![![a, b, c], ![d, e, f], ![g, h, i]] : Matrix (Fin 3) (Fin 3) α) 2 2 = i := rfl

private lemma charpoly_fin_two {R : Type*} [CommRing R] (a b c d : R) :
    Matrix.charpoly (![![a, b], ![c, d]] : Matrix (Fin 2) (Fin 2) R) =
      (X - C a) * (X - C d) - C b * C c := by
  let M : Matrix (Fin 2) (Fin 2) R := ![![a, b], ![c, d]]
  change (Matrix.charmatrix M).det = (X - C a) * (X - C d) - C b * C c
  rw [Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
  simp only [M, mat2_00, mat2_01, mat2_10, mat2_11]
  ring

private lemma charpoly_fin_three {R : Type*} [CommRing R] (a b c d e f g h i : R) :
    Matrix.charpoly (![![a, b, c], ![d, e, f], ![g, h, i]] : Matrix (Fin 3) (Fin 3) R) =
      (X - C a) * ((X - C e) * (X - C i) - C f * C h) -
        (-C b) * ((-C d) * (X - C i) - (-C f) * (-C g)) +
        (-C c) * ((-C d) * (-C h) - (X - C e) * (-C g)) := by
  let M : Matrix (Fin 3) (Fin 3) R := ![![a, b, c], ![d, e, f], ![g, h, i]]
  change (Matrix.charmatrix M).det =
    (X - C a) * ((X - C e) * (X - C i) - C f * C h) -
      (-C b) * ((-C d) * (X - C i) - (-C f) * (-C g)) +
      (-C c) * ((-C d) * (-C h) - (X - C e) * (-C g))
  rw [Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
    Fin.reduceEq]
  simp only [M, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22]
  ring

private lemma ratFunc_X_sub_C_ne_zero {F : Type*} [Field F] (a : F) :
    RatFunc.X - RatFunc.C a ≠ 0 := by
  rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_sub]
  exact (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr (X_sub_C_ne_zero a)

private lemma isGenEigenvectorChain_two {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
    (A : Matrix n n F) (lam : F) (v0 v1 : n → F)
    (hv0 : v0 ≠ 0) (hv1 : v1 ≠ 0)
    (hs0 : (A - lam • (1 : Matrix n n F)) *ᵥ v0 = v1)
    (hs1 : (A - lam • (1 : Matrix n n F)) *ᵥ v1 = 0) :
    IsGenEigenvectorChain A lam ![v0, v1] := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> assumption
  · intro j hj; rcases j with _ | j
    · exact hs0
    · omega
  · intro _; exact hs1

private lemma isGenEigenvectorChain_three {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
    (A : Matrix n n F) (lam : F) (v0 v1 v2 : n → F)
    (hv0 : v0 ≠ 0) (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0)
    (hs0 : (A - lam • (1 : Matrix n n F)) *ᵥ v0 = v1)
    (hs1 : (A - lam • (1 : Matrix n n F)) *ᵥ v1 = v2)
    (hs2 : (A - lam • (1 : Matrix n n F)) *ᵥ v2 = 0) :
    IsGenEigenvectorChain A lam ![v0, v1, v2] := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> assumption
  · intro j hj; rcases j with _ | _ | j
    · exact hs0
    · exact hs1
    · omega
  · intro _; exact hs2

private lemma fin3_sub_smul_col_eq {F : Type*} [Ring F]
    (A B1 B2 : Matrix (Fin 3) (Fin 3) F) (lam : F) (j : Fin 3)
    (h0 : (A 0 0 - lam) * B1 0 j + A 0 1 * B1 1 j + A 0 2 * B1 2 j = B2 0 j)
    (h1 : A 1 0 * B1 0 j + (A 1 1 - lam) * B1 1 j + A 1 2 * B1 2 j = B2 1 j)
    (h2 : A 2 0 * B1 0 j + A 2 1 * B1 1 j + (A 2 2 - lam) * B1 2 j = B2 2 j) :
    (A - lam • (1 : Matrix (Fin 3) (Fin 3) F)) *ᵥ matrixCol B1 j = matrixCol B2 j := by
  apply fin3_cases_eq <;>
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_three, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq, smul_eq_mul,
      matrixCol_apply, mul_one, mul_zero, sub_zero]
  · exact h0
  · exact h1
  · exact h2

private lemma fin3_sub_smul_col_eq_zero {F : Type*} [Ring F]
    (A B : Matrix (Fin 3) (Fin 3) F) (lam : F) (j : Fin 3)
    (h0 : (A 0 0 - lam) * B 0 j + A 0 1 * B 1 j + A 0 2 * B 2 j = 0)
    (h1 : A 1 0 * B 0 j + (A 1 1 - lam) * B 1 j + A 1 2 * B 2 j = 0)
    (h2 : A 2 0 * B 0 j + A 2 1 * B 1 j + (A 2 2 - lam) * B 2 j = 0) :
    (A - lam • (1 : Matrix (Fin 3) (Fin 3) F)) *ᵥ matrixCol B j = 0 := by
  apply fin3_cases_eq <;>
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Pi.zero_apply, Fin.sum_univ_three, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq,
      smul_eq_mul, matrixCol_apply, mul_one, mul_zero, sub_zero]
  · exact h0
  · exact h1
  · exact h2

end Helpers

/-! ## Example 2.3 (`MatrixPFD3.tex:205–264`) -/

section Example23

/-- Coefficient matrix $A$ in Example 2.3 (`MatrixPFD3.tex:206`). -/
def ex23Matrix : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![0, 1, 2], ![-2, 4, 0], ![-1, 1, 2]]

/-- Characteristic polynomial $\det(sI - A) = (s - 2)^3$ in Example 2.3 (`MatrixPFD3.tex:210`). -/
theorem ex23_charpoly : ex23Matrix.charpoly = (X - C 2) ^ 3 := by
  rw [ex23Matrix, charpoly_fin_three]
  simp only [map_neg, map_ofNat, map_zero, map_one]
  ring

/-- First resolvent partial fraction coefficient $B_1$ in Example 2.3 (`MatrixPFD3.tex:246`). -/
def ex23B1 : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- Second resolvent partial fraction coefficient $B_2$ in Example 2.3 (`MatrixPFD3.tex:246`). -/
def ex23B2 : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![-2, 1, 2], ![-2, 2, 0], ![-1, 1, 0]]

/-- Third resolvent partial fraction coefficient $B_3$ in Example 2.3 (`MatrixPFD3.tex:247`). -/
def ex23B3 : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![0, 2, -4], ![0, 2, -4], ![0, 1, -2]]

/-- Cleared-denominator polynomial resolvent identity $(s - 2)^2 B_1 + (s - 2) B_2 + B_3 =
$\mathrm{adj}(sI - A)$ in Example 2.3 (`MatrixPFD3.tex:226`). -/
theorem ex23_hasResolventPolyPFD :
    HasResolventPolyPFD ex23Matrix ![2] ![3]
      (fun i j ↦ ![ex23B1, ex23B2, ex23B3] ⟨j.1, by fin_cases i; exact j.2⟩) := by
  rw [hasResolventPolyPFD_iff, Fin.sum_univ_one]
  change (∑ j : Fin 3, pfdBasisPoly (![2] : Fin 1 → ℂ) (![3] : Fin 1 → ℕ) 0 (j.1 + 1) •
      ((![ex23B1, ex23B2, ex23B3] j).map C)) =
    ((X : ℂ[X]) • (1 : Matrix (Fin 3) (Fin 3) ℂ[X]) - ex23Matrix.map C).adjugate
  rw [Fin.sum_univ_three]
  have hb0 : (![ex23B1, ex23B2, ex23B3] : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) 0 = ex23B1 := rfl
  have hb1 : (![ex23B1, ex23B2, ex23B3] : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) 1 = ex23B2 := rfl
  have hb2 : (![ex23B1, ex23B2, ex23B3] : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) 2 = ex23B3 := rfl
  rw [hb0, hb1, hb2]
  apply mat3_cases_eq <;>
    simp only [pfdBasisPoly_def, Matrix.adjugate_apply, Matrix.det_fin_three,
      Matrix.updateRow_apply, Pi.single_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.map_apply, Matrix.cons_val_zero,
      Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton, Finset.prod_empty, mul_one,
      ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq,
      Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceSub, smul_eq_mul] <;>
    simp only [ex23Matrix, ex23B1, ex23B2, ex23B3,
      mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22,
      map_neg, map_ofNat, map_zero, map_one] <;>
    ring

/-- Rational-function resolvent partial fraction decomposition in Example 2.3
(`MatrixPFD3.tex:214`). -/
theorem ex23_hasResolventPFD :
    HasResolventPFD ex23Matrix ![2] ![3]
      (fun i j ↦ ![ex23B1, ex23B2, ex23B3] ⟨j.1, by fin_cases i; exact j.2⟩) := by
  rw [hasResolventPFD_iff]
  let P : Matrix (Fin 3) (Fin 3) ℂ[X] :=
    ((X - C (2 : ℂ)) ^ 2) • ex23B1.map C + (X - C (2 : ℂ)) • ex23B2.map C + ex23B3.map C
  let d : ℂ[X] := (X - C 2) ^ 3
  refine resolvent_inv_of_poly_eq ex23Matrix _ P d (pow_ne_zero 3 (X_sub_C_ne_zero 2)) ?_ ?_
  · have hX : RatFunc.X - RatFunc.C (2 : ℂ) ≠ 0 := ratFunc_X_sub_C_ne_zero 2
    rw [Fin.sum_univ_one]
    change P.map (algebraMap ℂ[X] (RatFunc ℂ)) =
      (algebraMap ℂ[X] (RatFunc ℂ) d) •
        ∑ j : Fin 3, (((RatFunc.X - RatFunc.C (2 : ℂ)) ^ (j.1 + 1))⁻¹) •
          (![ex23B1, ex23B2, ex23B3] j).map RatFunc.C
    rw [Fin.sum_univ_three]
    have hb0 : (![ex23B1, ex23B2, ex23B3] : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) 0 = ex23B1 := rfl
    have hb1 : (![ex23B1, ex23B2, ex23B3] : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) 1 = ex23B2 := rfl
    have hb2 : (![ex23B1, ex23B2, ex23B3] : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) 2 = ex23B3 := rfl
    rw [hb0, hb1, hb2]
    have hc1 : (RatFunc.X - RatFunc.C (2 : ℂ)) ^ 3 *
        ((RatFunc.X - RatFunc.C (2 : ℂ)) ^ (0 + 1))⁻¹ =
        (RatFunc.X - RatFunc.C (2 : ℂ)) ^ 2 := by
      rw [zero_add, pow_one, show (3 : ℕ) = 2 + 1 by rfl, pow_succ, mul_inv_cancel_right₀ hX]
    have hc2 : (RatFunc.X - RatFunc.C (2 : ℂ)) ^ 3 *
        ((RatFunc.X - RatFunc.C (2 : ℂ)) ^ (1 + 1))⁻¹ =
        RatFunc.X - RatFunc.C (2 : ℂ) := by
      rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, mul_inv_cancel_right₀ (pow_ne_zero 2 hX), pow_one]
    have hc3 : (RatFunc.X - RatFunc.C (2 : ℂ)) ^ 3 *
        ((RatFunc.X - RatFunc.C (2 : ℂ)) ^ (2 + 1))⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero 3 hX)
    ext i j
    simp only [P, d, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_pow, map_mul, map_add, map_sub,
      Fin.val_zero, Fin.val_one, Fin.val_two, smul_eq_mul]
    rw [mul_add, mul_add, ← mul_assoc, hc1, ← mul_assoc, hc2, ← mul_assoc, hc3, one_mul]
  · have hadj := congrArg (((X : ℂ[X]) • (1 : Matrix (Fin 3) (Fin 3) ℂ[X]) -
        ex23Matrix.map C) * ·) ex23_hasResolventPolyPFD
    rw [Matrix.mul_adjugate] at hadj
    have hdet : ((X : ℂ[X]) • (1 : Matrix (Fin 3) (Fin 3) ℂ[X]) - ex23Matrix.map C).det =
        (X - C 2) ^ 3 := by
      rw [← charmatrix_eq, ← Matrix.charpoly, ex23_charpoly]
    rw [hdet] at hadj
    have hP : P = ∑ i : Fin 1, ∑ j : Fin (![3] i),
        pfdBasisPoly (![2] : Fin 1 → ℂ) (![3] : Fin 1 → ℕ) i (j.1 + 1) •
          (![ex23B1, ex23B2, ex23B3] ⟨j.1, by fin_cases i; exact j.2⟩).map C := by
      rw [Fin.sum_univ_one]
      change P = ∑ j : Fin 3, pfdBasisPoly (![2] : Fin 1 → ℂ) (![3] : Fin 1 → ℕ) 0 (j.1 + 1) •
        (![ex23B1, ex23B2, ex23B3] j).map C
      rw [Fin.sum_univ_three]
      have hb0 : (![ex23B1, ex23B2, ex23B3] : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) 0 = ex23B1 := rfl
      have hb1 : (![ex23B1, ex23B2, ex23B3] : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) 1 = ex23B2 := rfl
      have hb2 : (![ex23B1, ex23B2, ex23B3] : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) 2 = ex23B3 := rfl
      rw [hb0, hb1, hb2]
      simp only [P, pfdBasisPoly_def, Matrix.cons_val_zero,
        Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton, Finset.prod_empty, mul_one,
        Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceSub, pow_one, pow_zero,
        one_smul]
    rw [hP]
    exact hadj

/-- Matrix recurrence $(A - 2I)B_3 = 0$, $(A - 2I)B_2 = B_3$, $(A - 2I)B_1 = B_2$ in Example 2.3
(`MatrixPFD3.tex:251`). -/
theorem ex23_recurrence :
    (ex23Matrix - (2 : ℂ) • 1) * ex23B3 = 0 ∧
      (ex23Matrix - (2 : ℂ) • 1) * ex23B2 = ex23B3 ∧
      (ex23Matrix - (2 : ℂ) • 1) * ex23B1 = ex23B2 := by
  refine ⟨?_, ?_, ?_⟩ <;> apply mat3_cases_eq <;>
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.zero_apply, Fin.sum_univ_three, ↓reduceIte, zero_ne_one, one_ne_zero,
      Fin.reduceEq, smul_eq_mul] <;>
    dsimp only [ex23Matrix, ex23B1, ex23B2, ex23B3] <;>
    norm_num

/-- First column chain of generalized eigenvectors of length $2$ in Example 2.3
(`MatrixPFD3.tex:255`). -/
theorem ex23_chain_col0 :
    IsGenEigenvectorChain ex23Matrix 2 ![matrixCol ex23B1 0, matrixCol ex23B2 0] := by
  refine isGenEigenvectorChain_two _ _ _ _ ?_ ?_ ?_ ?_
  · intro h; have h0 := congrFun h 0; rw [matrixCol_apply] at h0
    dsimp only [ex23B1] at h0; norm_num at h0
  · intro h; have h0 := congrFun h 0; rw [matrixCol_apply] at h0
    dsimp only [ex23B2] at h0; norm_num at h0
  · refine fin3_sub_smul_col_eq _ _ _ _ _ ?_ ?_ ?_ <;>
      dsimp only [ex23Matrix, ex23B1, ex23B2] <;> norm_num
  · refine fin3_sub_smul_col_eq_zero _ _ _ _ ?_ ?_ ?_ <;>
      dsimp only [ex23Matrix, ex23B2] <;> norm_num

/-- Explicit vector coordinates of the first column chain in Example 2.3 (`MatrixPFD3.tex:255`). -/
theorem ex23_chain_col0_vectors :
    ![matrixCol ex23B1 0, matrixCol ex23B2 0] = ![![1, 0, 0], ![-2, -2, -1]] := by
  have hc0 : matrixCol ex23B1 0 = ![1, 0, 0] := by
    ext i; rw [matrixCol_apply]; fin_cases i <;> dsimp only [ex23B1] <;> norm_num
  have hc1 : matrixCol ex23B2 0 = ![-2, -2, -1] := by
    ext i; rw [matrixCol_apply]; fin_cases i <;> dsimp only [ex23B2] <;> norm_num
  rw [hc0, hc1]

/-- Second column chain of generalized eigenvectors of length $3$ in Example 2.3
(`MatrixPFD3.tex:259`). -/
theorem ex23_chain_col1 :
    IsGenEigenvectorChain ex23Matrix 2
      ![matrixCol ex23B1 1, matrixCol ex23B2 1, matrixCol ex23B3 1] := by
  refine isGenEigenvectorChain_three _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro h; have h1 := congrFun h 1; rw [matrixCol_apply] at h1
    dsimp only [ex23B1] at h1; norm_num at h1
  · intro h; have h0 := congrFun h 0; rw [matrixCol_apply] at h0
    dsimp only [ex23B2] at h0; norm_num at h0
  · intro h; have h0 := congrFun h 0; rw [matrixCol_apply] at h0
    dsimp only [ex23B3] at h0; norm_num at h0
  · refine fin3_sub_smul_col_eq _ _ _ _ _ ?_ ?_ ?_ <;>
      dsimp only [ex23Matrix, ex23B1, ex23B2] <;> norm_num
  · refine fin3_sub_smul_col_eq _ _ _ _ _ ?_ ?_ ?_ <;>
      dsimp only [ex23Matrix, ex23B2, ex23B3] <;> norm_num
  · refine fin3_sub_smul_col_eq_zero _ _ _ _ ?_ ?_ ?_ <;>
      dsimp only [ex23Matrix, ex23B3] <;> norm_num

/-- Explicit vector coordinates of the second column chain in Example 2.3 (`MatrixPFD3.tex:259`). -/
theorem ex23_chain_col1_vectors :
    ![matrixCol ex23B1 1, matrixCol ex23B2 1, matrixCol ex23B3 1] =
      ![![0, 1, 0], ![1, 2, 1], ![2, 2, 1]] := by
  have hc0 : matrixCol ex23B1 1 = ![0, 1, 0] := by
    ext i; rw [matrixCol_apply]; fin_cases i <;> dsimp only [ex23B1] <;> norm_num
  have hc1 : matrixCol ex23B2 1 = ![1, 2, 1] := by
    ext i; rw [matrixCol_apply]; fin_cases i <;> dsimp only [ex23B2] <;> norm_num
  have hc2 : matrixCol ex23B3 1 = ![2, 2, 1] := by
    ext i; rw [matrixCol_apply]; fin_cases i <;> dsimp only [ex23B3] <;> norm_num
  rw [hc0, hc1, hc2]

/-- Third column chain of generalized eigenvectors of length $3$ in Example 2.3
(`MatrixPFD3.tex:263`). -/
theorem ex23_chain_col2 :
    IsGenEigenvectorChain ex23Matrix 2
      ![matrixCol ex23B1 2, matrixCol ex23B2 2, matrixCol ex23B3 2] := by
  refine isGenEigenvectorChain_three _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro h; have h2 := congrFun h 2; rw [matrixCol_apply] at h2
    dsimp only [ex23B1] at h2; norm_num at h2
  · intro h; have h0 := congrFun h 0; rw [matrixCol_apply] at h0
    dsimp only [ex23B2] at h0; norm_num at h0
  · intro h; have h0 := congrFun h 0; rw [matrixCol_apply] at h0
    dsimp only [ex23B3] at h0; norm_num at h0
  · refine fin3_sub_smul_col_eq _ _ _ _ _ ?_ ?_ ?_ <;>
      dsimp only [ex23Matrix, ex23B1, ex23B2] <;> norm_num
  · refine fin3_sub_smul_col_eq _ _ _ _ _ ?_ ?_ ?_ <;>
      dsimp only [ex23Matrix, ex23B2, ex23B3] <;> norm_num
  · refine fin3_sub_smul_col_eq_zero _ _ _ _ ?_ ?_ ?_ <;>
      dsimp only [ex23Matrix, ex23B3] <;> norm_num

/-- Explicit vector coordinates of the third column chain in Example 2.3 (`MatrixPFD3.tex:263`). -/
theorem ex23_chain_col2_vectors :
    ![matrixCol ex23B1 2, matrixCol ex23B2 2, matrixCol ex23B3 2] =
      ![![0, 0, 1], ![2, 0, 0], ![-4, -4, -2]] := by
  have hc0 : matrixCol ex23B1 2 = ![0, 0, 1] := by
    ext i; rw [matrixCol_apply]; fin_cases i <;> dsimp only [ex23B1] <;> norm_num
  have hc1 : matrixCol ex23B2 2 = ![2, 0, 0] := by
    ext i; rw [matrixCol_apply]; fin_cases i <;> dsimp only [ex23B2] <;> norm_num
  have hc2 : matrixCol ex23B3 2 = ![-4, -4, -2] := by
    ext i; rw [matrixCol_apply]; fin_cases i <;> dsimp only [ex23B3] <;> norm_num
  rw [hc0, hc1, hc2]

end Example23

/-! ## Example 3.1 (`MatrixPFD3.tex:299–325`) -/

section Example31

/-- Coefficient matrix $A$ in Example 3.1 (`MatrixPFD3.tex:300`). -/
def ex31Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![6, 4], ![-3, -1]]

/-- Characteristic polynomial $\det(sI - A) = (s - 2)(s - 3)$ in Example 3.1
(`MatrixPFD3.tex:303`). -/
theorem ex31_charpoly : ex31Matrix.charpoly = (X - C 2) * (X - C 3) := by
  rw [ex31Matrix, charpoly_fin_two]
  simp only [map_neg, map_ofNat, map_one]
  ring

/-- First partial fraction matrix coefficient $B_1$ in Example 3.1 (`MatrixPFD3.tex:314`). -/
def ex31B1 : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-3, -4], ![3, 4]]

/-- Second partial fraction matrix coefficient $B_2$ in Example 3.1 (`MatrixPFD3.tex:314`). -/
def ex31B2 : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![4, 4], ![-3, -3]]

/-- Real partial fraction decomposition of $(sI - A)^{-1}$ in Example 3.1 (`MatrixPFD3.tex:306`). -/
noncomputable def ex31Decomp : RealPFDDecomp ex31Matrix 2 0 where
  pole := ![2, 3]
  mult := ![1, 1]
  linCoeff := fun p _ ↦ ![ex31B1, ex31B2] p
  alpha := Fin.elim0
  beta := Fin.elim0
  quadCosCoeff := Fin.elim0
  quadSinCoeff := Fin.elim0
  beta_ne_zero := fun q ↦ Fin.elim0 q
  resolvent_eq := by
    let P : Matrix (Fin 2) (Fin 2) ℝ[X] :=
      (X - C (3 : ℝ)) • ex31B1.map C + (X - C (2 : ℝ)) • ex31B2.map C
    let d : ℝ[X] := (X - C 2) * (X - C 3)
    have hd : d ≠ 0 := mul_ne_zero (X_sub_C_ne_zero 2) (X_sub_C_ne_zero 3)
    refine resolvent_inv_of_poly_eq ex31Matrix _ P d hd ?_ ?_
    · have h2 : RatFunc.X - RatFunc.C (2 : ℝ) ≠ 0 := ratFunc_X_sub_C_ne_zero 2
      have h3 : RatFunc.X - RatFunc.C (3 : ℝ) ≠ 0 := ratFunc_X_sub_C_ne_zero 3
      rw [Fin.sum_univ_zero, add_zero, Fin.sum_univ_two]
      change P.map (algebraMap ℝ[X] (RatFunc ℝ)) =
        (algebraMap ℝ[X] (RatFunc ℝ) d) •
          ((∑ _m : Fin 1, ((RatFunc.X - RatFunc.C (2 : ℝ)) ^ (0 + 1))⁻¹ •
              ex31B1.map RatFunc.C) +
           (∑ _m : Fin 1, ((RatFunc.X - RatFunc.C (3 : ℝ)) ^ (0 + 1))⁻¹ •
              ex31B2.map RatFunc.C))
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      have hc1 : (RatFunc.X - RatFunc.C (2 : ℝ)) * (RatFunc.X - RatFunc.C 3) *
          ((RatFunc.X - RatFunc.C (2 : ℝ)) ^ (0 + 1))⁻¹ = RatFunc.X - RatFunc.C 3 := by
        rw [zero_add, pow_one, mul_comm (RatFunc.X - RatFunc.C 2), mul_inv_cancel_right₀ h2]
      have hc2 : (RatFunc.X - RatFunc.C (2 : ℝ)) * (RatFunc.X - RatFunc.C 3) *
          ((RatFunc.X - RatFunc.C (3 : ℝ)) ^ (0 + 1))⁻¹ = RatFunc.X - RatFunc.C 2 := by
        rw [zero_add, pow_one, mul_inv_cancel_right₀ h3]
      have hd_eq : algebraMap ℝ[X] (RatFunc ℝ) d =
          (RatFunc.X - RatFunc.C (2 : ℝ)) * (RatFunc.X - RatFunc.C 3) := by
        simp [d, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      rw [hd_eq, smul_add, smul_smul, smul_smul, hc1, hc2]
      ext i j
      simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_mul, map_add, map_sub, smul_eq_mul]
    · apply mat2_cases_eq <;>
        simp only [P, d, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
          Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul] <;>
        simp only [ex31Matrix, ex31B1, ex31B2, mat2_00, mat2_01, mat2_10, mat2_11,
          map_neg, map_ofNat, map_one] <;>
        ring

/-- Inverse-Laplace matrix function formula for Example 3.1 (`MatrixPFD3.tex:321`). -/
theorem ex31_evalExp (t : ℝ) :
    ex31Decomp.evalExp t = Real.exp (2 * t) • ex31B1 + Real.exp (3 * t) • ex31B2 := by
  rw [RealPFDDecomp.evalExp_def, Fin.sum_univ_zero, add_zero, Fin.sum_univ_two]
  change (∑ _m : Fin 1, ((t ^ 0 / (Nat.factorial 0 : ℝ)) * Real.exp (2 * t)) • ex31B1) +
      (∑ _m : Fin 1, ((t ^ 0 / (Nat.factorial 0 : ℝ)) * Real.exp (3 * t)) • ex31B2) =
    Real.exp (2 * t) • ex31B1 + Real.exp (3 * t) • ex31B2
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  simp

/-- Closed-form matrix exponential $e^{tA} = e^{2t} B_1 + e^{3t} B_2$ in Example 3.1
(`MatrixPFD3.tex:324`). -/
theorem ex31_exp (t : ℝ) :
    NormedSpace.exp (t • ex31Matrix) = Real.exp (2 * t) • ex31B1 + Real.exp (3 * t) • ex31B2 := by
  let Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun u ↦ Real.exp (2 * u) • ex31B1 + Real.exp (3 * u) • ex31B2
  refine exp_eq_of_hasDerivAt ex31Matrix Φ ?_ ?_ t
  · apply mat2_cases_eq <;>
      simp only [Φ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        mul_zero, Real.exp_zero, smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
      dsimp only [ex31B1, ex31B2] <;>
      norm_num
  · intro u
    have h1 := (hasDerivAt_exp_mul 2 u).smul_const ex31B1
    have h2 := (hasDerivAt_exp_mul 3 u).smul_const ex31B2
    refine (h1.add h2).congr_deriv ?_
    apply mat2_cases_eq <;>
      simp only [Φ, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        Fin.sum_univ_two, smul_eq_mul] <;>
      simp only [ex31Matrix, ex31B1, ex31B2, mat2_00, mat2_01, mat2_10, mat2_11] <;>
      ring

end Example31

/-! ## Example 3.2 (`MatrixPFD3.tex:327–353`) -/

section Example32

/-- Coefficient matrix $A$ in Example 3.2 (`MatrixPFD3.tex:328`). -/
def ex32Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![5, 17], ![-2, -5]]

/-- Characteristic polynomial $\det(sI - A) = s^2 + 9$ in Example 3.2 (`MatrixPFD3.tex:331`). -/
theorem ex32_charpoly : ex32Matrix.charpoly = X ^ 2 + C 9 := by
  rw [ex32Matrix, charpoly_fin_two]
  simp only [map_neg, map_ofNat]
  ring

/-- First partial fraction matrix coefficient $B_1 = I$ in Example 3.2 (`MatrixPFD3.tex:342`). -/
def ex32B1 : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, 0], ![0, 1]]

/-- Second partial fraction matrix coefficient $B_2 = A$ in Example 3.2 (`MatrixPFD3.tex:342`). -/
def ex32B2 : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![5, 17], ![-2, -5]]

/-- Real partial fraction decomposition of $(sI - A)^{-1}$ in Example 3.2 (`MatrixPFD3.tex:334`). -/
noncomputable def ex32Decomp : RealPFDDecomp ex32Matrix 0 1 where
  pole := Fin.elim0
  mult := Fin.elim0
  linCoeff := fun p ↦ Fin.elim0 p
  alpha := ![0]
  beta := ![3]
  quadCosCoeff := ![ex32B1]
  quadSinCoeff := ![(1 / 3 : ℝ) • ex32B2]
  beta_ne_zero := fun q ↦ by fin_cases q; norm_num
  resolvent_eq := by
    let P : Matrix (Fin 2) (Fin 2) ℝ[X] := (X : ℝ[X]) • ex32B1.map C + ex32B2.map C
    let d : ℝ[X] := X ^ 2 + C 9
    have hd : d ≠ 0 := by
      intro h0
      have hval := congrArg (eval (0 : ℝ)) h0
      simp [d] at hval
    refine resolvent_inv_of_poly_eq ex32Matrix _ P d hd ?_ ?_
    · have hd_rat : (RatFunc.X : RatFunc ℝ) ^ 2 + RatFunc.C (9 : ℝ) ≠ 0 := by
        have hmap : algebraMap ℝ[X] (RatFunc ℝ) d ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective ℝ[X] (RatFunc ℝ))).mpr hd
        simpa [d, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using hmap
      have ha0 : (![0] : Fin 1 → ℝ) 0 = 0 := rfl
      have hb0 : (![3] : Fin 1 → ℝ) 0 = 3 := rfl
      have hc0 : (![ex32B1] : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) 0 = ex32B1 := rfl
      have hs0 : (![(1 / 3 : ℝ) • ex32B2] : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) 0 =
          (1 / 3 : ℝ) • ex32B2 := rfl
      have hmap3 : ((1 / 3 : ℝ) • ex32B2).map RatFunc.C =
          RatFunc.C (1 / 3 : ℝ) • ex32B2.map RatFunc.C := by
        ext i j
        simp [smul_eq_mul]
      rw [Fin.sum_univ_zero, zero_add, Fin.sum_univ_one, ha0, hb0, hc0, hs0, hmap3, smul_smul]
      have hden : ((RatFunc.X + RatFunc.C (0 : ℝ)) ^ 2 + RatFunc.C ((3 : ℝ) ^ 2) : RatFunc ℝ) =
          RatFunc.X ^ 2 + RatFunc.C 9 := by
        rw [map_zero, add_zero]; norm_num
      have hc1 : (RatFunc.X ^ 2 + RatFunc.C (9 : ℝ)) *
          ((RatFunc.X + RatFunc.C 0) /
            ((RatFunc.X + RatFunc.C 0) ^ 2 + RatFunc.C (3 ^ 2))) = RatFunc.X := by
        rw [hden, map_zero, add_zero, mul_div_cancel₀ _ hd_rat]
      have hc2 : (RatFunc.X ^ 2 + RatFunc.C (9 : ℝ)) *
          ((RatFunc.C (3 : ℝ) /
            ((RatFunc.X + RatFunc.C 0) ^ 2 + RatFunc.C (3 ^ 2))) *
          RatFunc.C (1 / 3 : ℝ)) = 1 := by
        rw [hden, ← mul_assoc, mul_div_cancel₀ _ hd_rat, ← map_mul]
        norm_num
      have hd_eq : algebraMap ℝ[X] (RatFunc ℝ) d = RatFunc.X ^ 2 + RatFunc.C (9 : ℝ) := by
        simp [d, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      rw [hd_eq, smul_add, smul_smul, smul_smul, hc1, hc2, one_smul]
      ext i j
      simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_mul, map_add, smul_eq_mul]
    · apply mat2_cases_eq <;>
        simp only [P, d, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
          Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul] <;>
        simp only [ex32Matrix, ex32B1, ex32B2, mat2_00, mat2_01, mat2_10, mat2_11,
          map_neg, map_ofNat, map_zero, map_one] <;>
        ring

/-- Inverse-Laplace matrix function formula for Example 3.2 (`MatrixPFD3.tex:349`). -/
theorem ex32_evalExp (t : ℝ) :
    ex32Decomp.evalExp t =
      Real.cos (3 * t) • ex32B1 + ((1 / 3 : ℝ) * Real.sin (3 * t)) • ex32B2 := by
  rw [RealPFDDecomp.evalExp_def, Fin.sum_univ_zero, zero_add, Fin.sum_univ_one]
  simp [ex32Decomp, smul_smul, mul_comm]

/-- Closed-form matrix exponential $e^{tA} = \cos(3t) B_1 + \frac{1}{3}\sin(3t) B_2$ in
Example 3.2 (`MatrixPFD3.tex:349–352`). -/
theorem ex32_exp (t : ℝ) :
    NormedSpace.exp (t • ex32Matrix) =
      Real.cos (3 * t) • ex32B1 + ((1 / 3 : ℝ) * Real.sin (3 * t)) • ex32B2 := by
  let Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun u ↦ Real.cos (3 * u) • ex32B1 + ((1 / 3 : ℝ) * Real.sin (3 * u)) • ex32B2
  refine exp_eq_of_hasDerivAt ex32Matrix Φ ?_ ?_ t
  · apply mat2_cases_eq <;>
      simp only [Φ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        mul_zero, Real.cos_zero, Real.sin_zero, smul_eq_mul, ↓reduceIte,
        zero_ne_one, one_ne_zero] <;>
      dsimp only [ex32B1, ex32B2] <;>
      norm_num
  · intro u
    have h3 : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 u := by
      simpa using (hasDerivAt_id u).const_mul 3
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (3 * s)) (-3 * Real.sin (3 * u)) u := by
      refine h3.cos.congr_deriv ?_; ring
    have hsin : HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * Real.sin (3 * s)) (Real.cos (3 * u)) u := by
      refine (h3.sin.const_mul (1 / 3 : ℝ)).congr_deriv ?_; ring
    refine ((hcos.smul_const ex32B1).add (hsin.smul_const ex32B2)).congr_deriv ?_
    apply mat2_cases_eq <;>
      simp only [Φ, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        Fin.sum_univ_two, smul_eq_mul] <;>
      simp only [ex32Matrix, ex32B1, ex32B2, mat2_00, mat2_01, mat2_10, mat2_11] <;>
      ring

end Example32

/-! ## Example 3.3 (`MatrixPFD3.tex:355–399`) -/

section Example33

/-- System matrix $A$ in Example 3.3 (`MatrixPFD3.tex:357`). -/
def ex33Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-5, 6, 2], ![-6, 7, 2], ![6, -6, -1]]

/-- Initial value $\mathbf{y}(0)$ in Example 3.3 (`MatrixPFD3.tex:357`). -/
def ex33Init : Fin 3 → ℝ :=
  ![1, -1, 2]

/-- Characteristic polynomial $\det(sI - A) = (s - 1)^2 (s + 1)$ in Example 3.3
(`MatrixPFD3.tex:362`). -/
theorem ex33_charpoly : ex33Matrix.charpoly = (X - C 1) ^ 2 * (X + C 1) := by
  rw [ex33Matrix, charpoly_fin_three]
  simp only [map_neg, map_ofNat, map_one]
  ring

/-- Partial fraction coefficient $B_1$ at $s = 1$ in Example 3.3 (`MatrixPFD3.tex:384`). -/
def ex33B1 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-2, 3, 1], ![-3, 4, 1], ![3, -3, 0]]

/-- Second partial fraction coefficient $B_2 = 0$ at $(s - 1)^2$ in Example 3.3
(`MatrixPFD3.tex:377`). -/
def ex33B2 : Matrix (Fin 3) (Fin 3) ℝ :=
  0

/-- Partial fraction coefficient $B_3$ at $s = -1$ in Example 3.3 (`MatrixPFD3.tex:377`). -/
def ex33B3 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![3, -3, -1], ![3, -3, -1], ![-3, 3, 1]]

/-- Real partial fraction decomposition of $(sI - A)^{-1}$ in Example 3.3 (`MatrixPFD3.tex:369`). -/
noncomputable def ex33Decomp : RealPFDDecomp ex33Matrix 2 0 where
  pole := ![1, -1]
  mult := ![2, 1]
  linCoeff := fun p m ↦
    if hp : p = 0 then ![ex33B1, ex33B2] ⟨m.1, by subst hp; exact m.2⟩ else ex33B3
  alpha := Fin.elim0
  beta := Fin.elim0
  quadCosCoeff := Fin.elim0
  quadSinCoeff := Fin.elim0
  beta_ne_zero := fun q ↦ Fin.elim0 q
  resolvent_eq := by
    let P : Matrix (Fin 3) (Fin 3) ℝ[X] :=
      ((X - C (1 : ℝ)) * (X + C (1 : ℝ))) • ex33B1.map C +
        (X + C (1 : ℝ)) • ex33B2.map C +
        ((X - C (1 : ℝ)) ^ 2) • ex33B3.map C
    let d : ℝ[X] := (X - C 1) ^ 2 * (X + C 1)
    have hXplus1 : (X + C (1 : ℝ)) ≠ 0 := by
      simpa using X_sub_C_ne_zero (-1 : ℝ)
    have hd : d ≠ 0 := mul_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero 1)) hXplus1
    refine resolvent_inv_of_poly_eq ex33Matrix _ P d hd ?_ ?_
    · have h1 : RatFunc.X - RatFunc.C (1 : ℝ) ≠ 0 := ratFunc_X_sub_C_ne_zero 1
      have hm1 : RatFunc.X - RatFunc.C (-1 : ℝ) ≠ 0 := ratFunc_X_sub_C_ne_zero (-1)
      have hp1 : RatFunc.X + RatFunc.C (1 : ℝ) ≠ 0 := by
        simpa [sub_neg_eq_add] using hm1
      rw [Fin.sum_univ_zero, add_zero, Fin.sum_univ_two]
      change P.map (algebraMap ℝ[X] (RatFunc ℝ)) =
        (algebraMap ℝ[X] (RatFunc ℝ) d) •
          ((∑ m : Fin 2, ((RatFunc.X - RatFunc.C (1 : ℝ)) ^ (m.1 + 1))⁻¹ •
              (![ex33B1, ex33B2] m).map RatFunc.C) +
           (∑ _m : Fin 1, ((RatFunc.X - RatFunc.C (-1 : ℝ)) ^ (0 + 1))⁻¹ •
              ex33B3.map RatFunc.C))
      rw [Fin.sum_univ_two, Fin.sum_univ_one]
      have hb0 : (![ex33B1, ex33B2] : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) 0 = ex33B1 := rfl
      have hb1 : (![ex33B1, ex33B2] : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) 1 = ex33B2 := rfl
      rw [hb0, hb1]
      have hc1 : (RatFunc.X - RatFunc.C (1 : ℝ)) ^ 2 * (RatFunc.X + RatFunc.C 1) *
          ((RatFunc.X - RatFunc.C (1 : ℝ)) ^ (0 + 1))⁻¹ =
          (RatFunc.X - RatFunc.C 1) * (RatFunc.X + RatFunc.C 1) := by
        rw [zero_add, pow_one, sq, mul_right_comm _ _ (RatFunc.X + RatFunc.C 1),
          mul_inv_cancel_right₀ h1]
      have hc2 : (RatFunc.X - RatFunc.C (1 : ℝ)) ^ 2 * (RatFunc.X + RatFunc.C 1) *
          ((RatFunc.X - RatFunc.C (1 : ℝ)) ^ (1 + 1))⁻¹ = RatFunc.X + RatFunc.C 1 := by
        rw [mul_comm ((RatFunc.X - RatFunc.C 1) ^ 2), mul_inv_cancel_right₀ (pow_ne_zero 2 h1)]
      have hc3 : (RatFunc.X - RatFunc.C (1 : ℝ)) ^ 2 * (RatFunc.X + RatFunc.C 1) *
          ((RatFunc.X - RatFunc.C (-1 : ℝ)) ^ (0 + 1))⁻¹ =
          (RatFunc.X - RatFunc.C 1) ^ 2 := by
        rw [zero_add, pow_one, map_neg, sub_neg_eq_add, mul_inv_cancel_right₀ hp1]
      have hd_eq : algebraMap ℝ[X] (RatFunc ℝ) d =
          (RatFunc.X - RatFunc.C (1 : ℝ)) ^ 2 * (RatFunc.X + RatFunc.C 1) := by
        simp [d, RatFunc.algebraMap_X]
      rw [hd_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        Fin.val_zero, Fin.val_one, hc1, hc2, hc3]
      ext i j
      simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_pow, map_mul, map_add, map_sub,
        smul_eq_mul]
    · apply mat3_cases_eq <;>
        simp only [P, d, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
          Fin.sum_univ_three, ↓reduceIte, zero_ne_one, one_ne_zero,
          Fin.reduceEq, smul_eq_mul] <;>
        simp only [ex33Matrix, ex33B1, ex33B2, ex33B3, Matrix.zero_apply,
          mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22,
          map_neg, map_ofNat, map_zero, map_one] <;>
        ring

/-- Inverse-Laplace matrix function formula for Example 3.3 (`MatrixPFD3.tex:391`). -/
theorem ex33_evalExp (t : ℝ) :
    ex33Decomp.evalExp t = Real.exp t • ex33B1 + Real.exp (-t) • ex33B3 := by
  rw [RealPFDDecomp.evalExp_def, Fin.sum_univ_zero, add_zero, Fin.sum_univ_two]
  change (∑ m : Fin 2, ((t ^ m.1 / (Nat.factorial m.1 : ℝ)) * Real.exp (1 * t)) •
        ![ex33B1, ex33B2] m) +
      (∑ _m : Fin 1, ((t ^ 0 / (Nat.factorial 0 : ℝ)) * Real.exp (-1 * t)) • ex33B3) =
    Real.exp t • ex33B1 + Real.exp (-t) • ex33B3
  rw [Fin.sum_univ_two, Fin.sum_univ_one]
  simp [ex33B2]

/-- Closed-form matrix exponential $e^{tA} = e^t B_1 + e^{-t} B_3$ in Example 3.3
(`MatrixPFD3.tex:391`). -/
theorem ex33_exp (t : ℝ) :
    NormedSpace.exp (t • ex33Matrix) = Real.exp t • ex33B1 + Real.exp (-t) • ex33B3 := by
  let Φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun u ↦ Real.exp u • ex33B1 + Real.exp (-u) • ex33B3
  refine exp_eq_of_hasDerivAt ex33Matrix Φ ?_ ?_ t
  · apply mat3_cases_eq <;>
      simp only [Φ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        neg_zero, Real.exp_zero, smul_eq_mul, ↓reduceIte, zero_ne_one, one_ne_zero,
        Fin.reduceEq] <;>
      dsimp only [ex33B1, ex33B3] <;>
      norm_num
  · intro u
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp s) (Real.exp u) u := Real.hasDerivAt_exp u
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_exp_mul (-1) u)
    refine ((h1.smul_const ex33B1).add (h2.smul_const ex33B3)).congr_deriv ?_
    apply mat3_cases_eq <;>
      simp only [Φ, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        Fin.sum_univ_three, smul_eq_mul] <;>
      simp only [ex33Matrix, ex33B1, ex33B3,
        mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22] <;>
      ring

/-- Closed-form solution $\mathbf{y}(t) = e^t [-3, -5, 6]^{\mathsf{T}} +
e^{-t} [4, 4, -4]^{\mathsf{T}}$ of the initial value problem in Example 3.3
(`MatrixPFD3.tex:398`). -/
noncomputable def ex33Sol (t : ℝ) : Fin 3 → ℝ :=
  Real.exp t • (![-3, -5, 6] : Fin 3 → ℝ) + Real.exp (-t) • (![4, 4, -4] : Fin 3 → ℝ)

/-- Verification of the initial condition, differential equation $\mathbf{y}' = A\mathbf{y}$, and
identity $e^{tA}\mathbf{y}(0) = \mathbf{y}(t)$ in Example 3.3 (`MatrixPFD3.tex:395–398`). -/
theorem ex33_ivp :
    ex33Sol 0 = ex33Init ∧
      (∀ t : ℝ, HasDerivAt ex33Sol (ex33Matrix *ᵥ ex33Sol t) t) ∧
      (∀ t : ℝ, NormedSpace.exp (t • ex33Matrix) *ᵥ ex33Init = ex33Sol t) := by
  refine ⟨?_, ?_, ?_⟩
  · apply fin3_cases_eq <;>
      simp only [ex33Sol, ex33Init, Pi.add_apply, Pi.smul_apply, vec3_0, vec3_1, vec3_2,
        neg_zero, Real.exp_zero, smul_eq_mul] <;>
      norm_num
  · intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_exp_mul (-1) t)
    refine ((h1.smul_const (![-3, -5, 6] : Fin 3 → ℝ)).add
      (h2.smul_const (![4, 4, -4] : Fin 3 → ℝ))).congr_deriv ?_
    apply fin3_cases_eq <;>
      simp only [ex33Sol, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply,
        Fin.sum_univ_three, smul_eq_mul] <;>
      simp only [ex33Matrix, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12,
        mat3_20, mat3_21, mat3_22, vec3_0, vec3_1, vec3_2] <;>
      ring
  · intro t
    rw [ex33_exp t]
    apply fin3_cases_eq <;>
      simp only [ex33Sol, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
        Pi.add_apply, Pi.smul_apply, Fin.sum_univ_three, smul_eq_mul] <;>
      simp only [ex33Init, ex33B1, ex33B3,
        mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22,
        vec3_0, vec3_1, vec3_2] <;>
      ring

end Example33

/-! ## Example 3.4 (`MatrixPFD3.tex:401–456`) -/

section Example34

/-- System matrix $A$ in Example 3.4 (`MatrixPFD3.tex:403`). -/
def ex34Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 9, 6], ![-6, -20, -12], ![9, 24, 13]]

/-- Characteristic polynomial $\det(sI - A) = (s + 2)(s^2 + 4s + 13)$ in Example 3.4
(`MatrixPFD3.tex:412`). -/
theorem ex34_charpoly : ex34Matrix.charpoly = (X + C 2) * (X ^ 2 + C 4 * X + C 13) := by
  rw [ex34Matrix, charpoly_fin_three]
  simp only [map_neg, map_ofNat, map_one]
  ring

/-- Partial fraction coefficient $B_1$ at $s = -2$ in Example 3.4 (`MatrixPFD3.tex:437`). -/
def ex34B1 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![2, 1, 0], ![-2, -1, 0], ![2, 1, 0]]

/-- Cosine partial fraction coefficient $B_2$ in Example 3.4 (`MatrixPFD3.tex:437`). -/
def ex34B2 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-1, -1, 0], ![2, 2, 0], ![-2, -1, 1]]

/-- Sine partial fraction coefficient $B_3$ in Example 3.4 (`MatrixPFD3.tex:437`). -/
def ex34B3 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 3, 2], ![-2, -6, -4], ![3, 8, 5]]

/-- Real partial fraction decomposition of $(sI - A)^{-1}$ in Example 3.4 (`MatrixPFD3.tex:419`). -/
noncomputable def ex34Decomp : RealPFDDecomp ex34Matrix 1 1 where
  pole := ![-2]
  mult := ![1]
  linCoeff := fun _ _ ↦ ex34B1
  alpha := ![2]
  beta := ![3]
  quadCosCoeff := ![ex34B2]
  quadSinCoeff := ![ex34B3]
  beta_ne_zero := fun q ↦ by fin_cases q; norm_num
  resolvent_eq := by
    let P : Matrix (Fin 3) (Fin 3) ℝ[X] :=
      ((X + C (2 : ℝ)) ^ 2 + C 9) • ex34B1.map C +
        ((X + C (2 : ℝ)) ^ 2) • ex34B2.map C +
        (C (3 : ℝ) * (X + C (2 : ℝ))) • ex34B3.map C
    let d : ℝ[X] := (X + C 2) * ((X + C 2) ^ 2 + C 9)
    have hXplus2 : (X + C (2 : ℝ)) ≠ 0 := by
      simpa using X_sub_C_ne_zero (-2 : ℝ)
    have hquad : ((X + C (2 : ℝ)) ^ 2 + C 9) ≠ 0 := by
      intro h0
      have hval := congrArg (eval (0 : ℝ)) h0
      simp at hval
      norm_num at hval
    have hd : d ≠ 0 := mul_ne_zero hXplus2 hquad
    refine resolvent_inv_of_poly_eq ex34Matrix _ P d hd ?_ ?_
    · have h1 : RatFunc.X - RatFunc.C (-2 : ℝ) ≠ 0 := ratFunc_X_sub_C_ne_zero (-2)
      have hp2 : RatFunc.X + RatFunc.C (2 : ℝ) ≠ 0 := by
        simpa [sub_neg_eq_add] using h1
      have h2 : ((RatFunc.X + RatFunc.C (2 : ℝ)) ^ 2 + RatFunc.C (9 : ℝ)) ≠ 0 := by
        have hmap : algebraMap ℝ[X] (RatFunc ℝ) ((X + C (2 : ℝ)) ^ 2 + C 9) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective ℝ[X] (RatFunc ℝ))).mpr hquad
        simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using hmap
      have h9 : RatFunc.C ((3 : ℝ) ^ 2) = RatFunc.C 9 := by norm_num
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      have hp0 : (![-2] : Fin 1 → ℝ) 0 = -2 := rfl
      have ha0 : (![2] : Fin 1 → ℝ) 0 = 2 := rfl
      have hb0 : (![3] : Fin 1 → ℝ) 0 = 3 := rfl
      have hc0 : (![ex34B2] : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ) 0 = ex34B2 := rfl
      have hs0 : (![ex34B3] : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ) 0 = ex34B3 := rfl
      rw [hp0, ha0, hb0, hc0, hs0, h9]
      change P.map (algebraMap ℝ[X] (RatFunc ℝ)) =
        (algebraMap ℝ[X] (RatFunc ℝ) d) •
          ((∑ _m : Fin 1, ((RatFunc.X - RatFunc.C (-2 : ℝ)) ^ (0 + 1))⁻¹ •
              ex34B1.map RatFunc.C) +
           (((RatFunc.X + RatFunc.C (2 : ℝ)) /
               ((RatFunc.X + RatFunc.C 2) ^ 2 + RatFunc.C 9)) • ex34B2.map RatFunc.C +
            (RatFunc.C (3 : ℝ) /
               ((RatFunc.X + RatFunc.C 2) ^ 2 + RatFunc.C 9)) • ex34B3.map RatFunc.C))
      rw [Fin.sum_univ_one]
      have hc1 : (RatFunc.X + RatFunc.C (2 : ℝ)) *
          ((RatFunc.X + RatFunc.C 2) ^ 2 + RatFunc.C 9) *
          ((RatFunc.X - RatFunc.C (-2 : ℝ)) ^ (0 + 1))⁻¹ =
          (RatFunc.X + RatFunc.C 2) ^ 2 + RatFunc.C 9 := by
        rw [zero_add, pow_one, map_neg, sub_neg_eq_add,
          mul_comm (RatFunc.X + RatFunc.C 2), mul_inv_cancel_right₀ hp2]
      have hc2 : (RatFunc.X + RatFunc.C (2 : ℝ)) *
          ((RatFunc.X + RatFunc.C 2) ^ 2 + RatFunc.C 9) *
          ((RatFunc.X + RatFunc.C 2) /
            ((RatFunc.X + RatFunc.C 2) ^ 2 + RatFunc.C 9)) =
          (RatFunc.X + RatFunc.C 2) ^ 2 := by
        rw [mul_assoc, mul_div_cancel₀ _ h2, sq]
      have hc3 : (RatFunc.X + RatFunc.C (2 : ℝ)) *
          ((RatFunc.X + RatFunc.C 2) ^ 2 + RatFunc.C 9) *
          (RatFunc.C (3 : ℝ) /
            ((RatFunc.X + RatFunc.C 2) ^ 2 + RatFunc.C 9)) =
          RatFunc.C 3 * (RatFunc.X + RatFunc.C 2) := by
        rw [mul_assoc, mul_div_cancel₀ _ h2, mul_comm]
      have hd_eq : algebraMap ℝ[X] (RatFunc ℝ) d =
          (RatFunc.X + RatFunc.C (2 : ℝ)) * ((RatFunc.X + RatFunc.C 2) ^ 2 + RatFunc.C 9) := by
        simp [d, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      rw [hd_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul, hc1, hc2, hc3]
      ext i j
      simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_mul, map_add, map_pow, smul_eq_mul]
      rw [add_assoc]
    · apply mat3_cases_eq <;>
        simp only [P, d, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
          Fin.sum_univ_three, ↓reduceIte, zero_ne_one, one_ne_zero, Fin.reduceEq, smul_eq_mul] <;>
        simp only [ex34Matrix, ex34B1, ex34B2, ex34B3,
          mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22,
          map_neg, map_ofNat, map_zero, map_one] <;>
        ring

/-- Inverse-Laplace matrix function formula for Example 3.4 (`MatrixPFD3.tex:441–442`). -/
theorem ex34_evalExp (t : ℝ) :
    ex34Decomp.evalExp t =
      Real.exp (-2 * t) • ex34B1 +
        (Real.exp (-2 * t) * Real.cos (3 * t)) • ex34B2 +
        (Real.exp (-2 * t) * Real.sin (3 * t)) • ex34B3 := by
  rw [RealPFDDecomp.evalExp_def, Fin.sum_univ_one, Fin.sum_univ_one]
  have hp0 : (![-2] : Fin 1 → ℝ) 0 = -2 := rfl
  have ha0 : (![2] : Fin 1 → ℝ) 0 = 2 := rfl
  have hb0 : (![3] : Fin 1 → ℝ) 0 = 3 := rfl
  have hc0 : (![ex34B2] : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ) 0 = ex34B2 := rfl
  have hs0 : (![ex34B3] : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ) 0 = ex34B3 := rfl
  change (∑ _m : Fin 1, ((t ^ 0 / (Nat.factorial 0 : ℝ)) * Real.exp (ex34Decomp.pole 0 * t)) •
        ex34Decomp.linCoeff 0 _m) +
      ((Real.exp (-ex34Decomp.alpha 0 * t) * Real.cos (ex34Decomp.beta 0 * t)) •
          ex34Decomp.quadCosCoeff 0 +
       (Real.exp (-ex34Decomp.alpha 0 * t) * Real.sin (ex34Decomp.beta 0 * t)) •
          ex34Decomp.quadSinCoeff 0) =
    Real.exp (-2 * t) • ex34B1 +
      (Real.exp (-2 * t) * Real.cos (3 * t)) • ex34B2 +
      (Real.exp (-2 * t) * Real.sin (3 * t)) • ex34B3
  dsimp only [ex34Decomp]
  rw [hp0, ha0, hb0, hc0, hs0, Fin.sum_univ_one]
  simp [add_assoc]

/-- Closed-form matrix exponential $e^{tA} = e^{-2t} B_1 + e^{-2t}\cos(3t) B_2 +
e^{-2t}\sin(3t) B_3$ in Example 3.4 (`MatrixPFD3.tex:441–442`). -/
theorem ex34_exp (t : ℝ) :
    NormedSpace.exp (t • ex34Matrix) =
      Real.exp (-2 * t) • ex34B1 +
        (Real.exp (-2 * t) * Real.cos (3 * t)) • ex34B2 +
        (Real.exp (-2 * t) * Real.sin (3 * t)) • ex34B3 := by
  let Φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun u ↦ Real.exp (-2 * u) • ex34B1 +
      (Real.exp (-2 * u) * Real.cos (3 * u)) • ex34B2 +
      (Real.exp (-2 * u) * Real.sin (3 * u)) • ex34B3
  refine exp_eq_of_hasDerivAt ex34Matrix Φ ?_ ?_ t
  · apply mat3_cases_eq <;>
      simp only [Φ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, smul_eq_mul, ↓reduceIte,
        zero_ne_one, one_ne_zero, Fin.reduceEq] <;>
      dsimp only [ex34B1, ex34B2, ex34B3] <;>
      norm_num
  · intro u
    have h1 := (hasDerivAt_exp_mul (-2) u).smul_const ex34B1
    have h2 := (hasDerivAt_exp_neg_mul_cos 2 3 u).smul_const ex34B2
    have h3 := (hasDerivAt_exp_neg_mul_sin 2 3 u).smul_const ex34B3
    refine ((h1.add h2).add h3).congr_deriv ?_
    apply mat3_cases_eq <;>
      simp only [Φ, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        Fin.sum_univ_three, smul_eq_mul] <;>
      simp only [ex34Matrix, ex34B1, ex34B2, ex34B3,
        mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22] <;>
      ring

/-- General solution $\mathbf{y}(t) = e^{tA}[C_1, C_2, C_3]^{\mathsf{T}}$ of Example 3.4
(`MatrixPFD3.tex:446–455`, using the third column $[0, 0, 1]^{\mathsf{T}}$ of $B_2$ from lines
437 and 441 in place of the sign slip $[0, 0, -1]^{\mathsf{T}}$ on line 454). -/
noncomputable def ex34Sol (c1 c2 c3 t : ℝ) : Fin 3 → ℝ :=
  c1 • (Real.exp (-2 * t) • (![2, -2, 2] : Fin 3 → ℝ) +
      (Real.exp (-2 * t) * Real.cos (3 * t)) • (![-1, 2, -2] : Fin 3 → ℝ) +
      (Real.exp (-2 * t) * Real.sin (3 * t)) • (![1, -2, 3] : Fin 3 → ℝ)) +
    c2 • (Real.exp (-2 * t) • (![1, -1, 1] : Fin 3 → ℝ) +
      (Real.exp (-2 * t) * Real.cos (3 * t)) • (![-1, 2, -1] : Fin 3 → ℝ) +
      (Real.exp (-2 * t) * Real.sin (3 * t)) • (![3, -6, 8] : Fin 3 → ℝ)) +
    c3 • ((Real.exp (-2 * t) * Real.cos (3 * t)) • (![0, 0, 1] : Fin 3 → ℝ) +
      (Real.exp (-2 * t) * Real.sin (3 * t)) • (![2, -4, 5] : Fin 3 → ℝ))

/-- Verification that `ex34Sol c1 c2 c3` satisfies $\mathbf{y}(0) = [c_1, c_2, c_3]^{\mathsf{T}}$,
the differential equation $\mathbf{y}' = A\mathbf{y}$, and
$e^{tA}[c_1, c_2, c_3]^{\mathsf{T}} = \mathbf{y}(t)$ for all $c_1, c_2, c_3 \in \mathbb{R}$. -/
theorem ex34_general_sol (c1 c2 c3 : ℝ) :
    ex34Sol c1 c2 c3 0 = ![c1, c2, c3] ∧
      (∀ t : ℝ, HasDerivAt (ex34Sol c1 c2 c3) (ex34Matrix *ᵥ ex34Sol c1 c2 c3 t) t) ∧
      (∀ t : ℝ, NormedSpace.exp (t • ex34Matrix) *ᵥ ![c1, c2, c3] = ex34Sol c1 c2 c3 t) := by
  have hexp_eq :
      ∀ t : ℝ, NormedSpace.exp (t • ex34Matrix) *ᵥ ![c1, c2, c3] = ex34Sol c1 c2 c3 t := by
    intro t
    rw [ex34_exp t]
    apply fin3_cases_eq <;>
      simp only [ex34Sol, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
        Pi.add_apply, Pi.smul_apply, Fin.sum_univ_three, smul_eq_mul] <;>
      simp only [ex34B1, ex34B2, ex34B3,
        mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22,
        vec3_0, vec3_1, vec3_2] <;>
      ring
  refine ⟨?_, ?_, hexp_eq⟩
  · apply fin3_cases_eq <;>
      simp only [ex34Sol, Pi.add_apply, Pi.smul_apply, vec3_0, vec3_1, vec3_2,
        mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, smul_eq_mul] <;>
      ring
  · intro t
    have he := hasDerivAt_exp_mul (-2) t
    have hc := hasDerivAt_exp_neg_mul_cos 2 3 t
    have hs := hasDerivAt_exp_neg_mul_sin 2 3 t
    have hd1 := ((he.smul_const (![2, -2, 2] : Fin 3 → ℝ)).add
      (hc.smul_const (![-1, 2, -2] : Fin 3 → ℝ))).add
      (hs.smul_const (![1, -2, 3] : Fin 3 → ℝ))
    have hd2 := ((he.smul_const (![1, -1, 1] : Fin 3 → ℝ)).add
      (hc.smul_const (![-1, 2, -1] : Fin 3 → ℝ))).add
      (hs.smul_const (![3, -6, 8] : Fin 3 → ℝ))
    have hd3 := (hc.smul_const (![0, 0, 1] : Fin 3 → ℝ)).add
      (hs.smul_const (![2, -4, 5] : Fin 3 → ℝ))
    refine (((hd1.const_smul c1).add (hd2.const_smul c2)).add (hd3.const_smul c3)).congr_deriv ?_
    apply fin3_cases_eq <;>
      simp only [ex34Sol, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply,
        Fin.sum_univ_three, smul_eq_mul] <;>
      simp only [ex34Matrix, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12,
        mat3_20, mat3_21, mat3_22, vec3_0, vec3_1, vec3_2] <;>
      ring

/-- Witness for `MatrixPFD3.tex` line 454: using $[0, 0, -1]^{\mathsf{T}}$ instead of
$[0, 0, 1]^{\mathsf{T}}$ in the $C_3$ basis solution does not satisfy the initial value
$[0, 0, 1]^{\mathsf{T}}$ at $t = 0$. -/
theorem ex34_line454_sign_counterexample :
    let yPrinted : ℝ → Fin 3 → ℝ :=
      fun t ↦ (Real.exp (-2 * t) * Real.cos (3 * t)) • (![0, 0, -1] : Fin 3 → ℝ) +
        (Real.exp (-2 * t) * Real.sin (3 * t)) • (![2, -4, 5] : Fin 3 → ℝ)
    yPrinted 0 ≠ NormedSpace.exp ((0 : ℝ) • ex34Matrix) *ᵥ ![0, 0, 1] := by
  intro yPrinted h
  have h2 := congrFun h 2
  dsimp [yPrinted] at h2
  norm_num at h2

end Example34

end Papers.arxiv_2507_09661

end
