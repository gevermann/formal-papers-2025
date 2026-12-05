module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lehavi, Brian Osserman, "A polynomial
   formula for the perspective four points problem", arXiv:2501.13058v2,
   https://arxiv.org/abs/2501.13058, DOI: https://doi.org/10.1007/s11263-025-02660-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13058.Algorithm
public import Papers.arxiv_2501_13058.Coefficients
public import Papers.arxiv_2501_13058.Elimination
public import Papers.arxiv_2501_13058.Example
public import Papers.arxiv_2501_13058.Geometry

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational Invariants and Variety Constraints (`\S\ref{s:solving}`)

Formalization of the end-of-section definition, Proposition `\label{prp:var-eqs}`,
and joint Example `\label{ex:example}` verification of Proposition `\label{prp:var-eqs}` and
Corollary `\label{cor:algorithm-works}` from Section 5 of David Lehavi and Brian Osserman,
*A polynomial formula for the perspective four points problem* (`arXiv:2501.13058v2`), using only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2501_13058.evalGDiagNum`, `Papers.arxiv_2501_13058.evalGDiagDen`,
  `Papers.arxiv_2501_13058.evalGDiag`, `Papers.arxiv_2501_13058.evalGMatNum`,
  `Papers.arxiv_2501_13058.evalGMatDen`, `Papers.arxiv_2501_13058.evalGMat`,
  `Papers.arxiv_2501_13058.gMatNumPoly`, `Papers.arxiv_2501_13058.gMatDenPoly`,
  `Papers.arxiv_2501_13058.varMinor1Poly`, `Papers.arxiv_2501_13058.varMinor2Poly`,
  `Papers.arxiv_2501_13058.SatisfiesVarietyConstraints`
* `Papers.arxiv_2501_13058.satisfiesVarietyConstraints_of_satisfiesIncidence`,
  `Papers.arxiv_2501_13058.gMat_nonneg_of_constraints`,
  `Papers.arxiv_2501_13058.exists_depths_of_varietyConstraints`,
  `Papers.arxiv_2501_13058.prp_var_eqs_lines`,
  `Papers.arxiv_2501_13058.prp_var_eqs_canvas`
* `Papers.arxiv_2501_13058.example_satisfiesVarietyConstraints`,
  `Papers.arxiv_2501_13058.example_algorithm_recovers_depths`

## Source correspondence

* `four_point_correspondence.tex` (Section `\label{s:solving}`):
  - Definition (lines 732--739): `evalGDiag`, `evalGMat`, `gMatNumPoly`, `gMatDenPoly`.
  - Proposition `\label{prp:var-eqs}` (lines 741--815): `varMinor1Poly`, `varMinor2Poly`,
    `SatisfiesVarietyConstraints`, `prp_var_eqs_lines`, `prp_var_eqs_canvas`.
  - Example `\label{ex:example}` joint checks: `example_satisfiesVarietyConstraints`,
    `example_algorithm_recovers_depths`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_13058

open scoped RealInnerProductSpace LinearAlgebra.Projectivization
open MvPolynomial

/-! ### 1. Rational functions `g_{i,j}` and cleared-denominator polynomials -/

/-- Numerator of the diagonal rational invariant `g_{i,i} = -L_{i,0} / L_{i,1}` obtained by
solving the linear equation `ℓᵢ = 0` for `zᵢ²`. -/
def evalGDiagNum {R : Type*} [CommRing R] (a c b d : Fin 3 → R) (i : Fin 4) : R :=
  -evalLinearConst i a c b d

/-- Definitional unfolding of `evalGDiagNum`. -/
theorem evalGDiagNum_def {R : Type*} [CommRing R] (a c b d : Fin 3 → R) (i : Fin 4) :
    evalGDiagNum a c b d i = -evalLinearConst i a c b d := by rfl

/-- Denominator of `g_{i,i}`, equal to `evalLinearSlope i a c b d`. -/
def evalGDiagDen {R : Type*} [CommRing R] (a c b d : Fin 3 → R) (i : Fin 4) : R :=
  evalLinearSlope i a c b d

/-- Definitional unfolding of `evalGDiagDen`. -/
theorem evalGDiagDen_def {R : Type*} [CommRing R] (a c b d : Fin 3 → R) (i : Fin 4) :
    evalGDiagDen a c b d i = evalLinearSlope i a c b d := by rfl

/-- Rational function `g_{i,i} = -L_{i,0} / L_{i,1}` solving `ℓᵢ = 0` for `zᵢ²`. -/
def evalGDiag {K : Type*} [Field K] (a c b d : Fin 3 → K) (i : Fin 4) : K :=
  evalGDiagNum a c b d i / evalGDiagDen a c b d i

/-- Definitional unfolding of `evalGDiag`. -/
theorem evalGDiag_def {K : Type*} [Field K] (a c b d : Fin 3 → K) (i : Fin 4) :
    evalGDiag a c b d i = evalGDiagNum a c b d i / evalGDiagDen a c b d i := by rfl

/-- Cleared-denominator numerator of `g_{i,j}` (`i, j : Fin 4`) representing `zᵢ zⱼ` from
`ℓᵢ = 0` and the incidence equations `\eqref{e:incidence}`. -/
def evalGMatNum {R : Type*} [CommRing R] (a c b d : Fin 3 → R) (i j : Fin 4) : R :=
  match i.val, j.val with
  | 0, 0 => evalGDiagNum a c b d 0
  | 1, 1 => evalGDiagNum a c b d 1
  | 2, 2 => evalGDiagNum a c b d 2
  | 3, 3 => evalGDiagNum a c b d 3
  | 1, 2 | 2, 1 =>
      b 1 * evalGDiagNum a c b d 1 * evalGDiagDen a c b d 2 +
        b 2 * evalGDiagNum a c b d 2 * evalGDiagDen a c b d 1 -
        a 0 * evalGDiagDen a c b d 1 * evalGDiagDen a c b d 2
  | 2, 0 | 0, 2 =>
      b 2 * evalGDiagNum a c b d 2 * evalGDiagDen a c b d 0 +
        b 0 * evalGDiagNum a c b d 0 * evalGDiagDen a c b d 2 -
        a 1 * evalGDiagDen a c b d 2 * evalGDiagDen a c b d 0
  | 0, 1 | 1, 0 =>
      b 0 * evalGDiagNum a c b d 0 * evalGDiagDen a c b d 1 +
        b 1 * evalGDiagNum a c b d 1 * evalGDiagDen a c b d 0 -
        a 2 * evalGDiagDen a c b d 0 * evalGDiagDen a c b d 1
  | 0, 3 | 3, 0 =>
      evalGDiagNum a c b d 3 * evalGDiagDen a c b d 0 +
        b 0 * evalGDiagNum a c b d 0 * evalGDiagDen a c b d 3 -
        c 0 * evalGDiagDen a c b d 0 * evalGDiagDen a c b d 3
  | 1, 3 | 3, 1 =>
      evalGDiagNum a c b d 3 * evalGDiagDen a c b d 1 +
        b 1 * evalGDiagNum a c b d 1 * evalGDiagDen a c b d 3 -
        c 1 * evalGDiagDen a c b d 1 * evalGDiagDen a c b d 3
  | _, _ =>
      evalGDiagNum a c b d 3 * evalGDiagDen a c b d 2 +
        b 2 * evalGDiagNum a c b d 2 * evalGDiagDen a c b d 3 -
        c 2 * evalGDiagDen a c b d 2 * evalGDiagDen a c b d 3

/-- Definitional unfolding of `evalGMatNum`. -/
theorem evalGMatNum_def {R : Type*} [CommRing R] (a c b d : Fin 3 → R) (i j : Fin 4) :
    evalGMatNum a c b d i j =
      match i.val, j.val with
      | 0, 0 => evalGDiagNum a c b d 0
      | 1, 1 => evalGDiagNum a c b d 1
      | 2, 2 => evalGDiagNum a c b d 2
      | 3, 3 => evalGDiagNum a c b d 3
      | 1, 2 | 2, 1 =>
          b 1 * evalGDiagNum a c b d 1 * evalGDiagDen a c b d 2 +
            b 2 * evalGDiagNum a c b d 2 * evalGDiagDen a c b d 1 -
            a 0 * evalGDiagDen a c b d 1 * evalGDiagDen a c b d 2
      | 2, 0 | 0, 2 =>
          b 2 * evalGDiagNum a c b d 2 * evalGDiagDen a c b d 0 +
            b 0 * evalGDiagNum a c b d 0 * evalGDiagDen a c b d 2 -
            a 1 * evalGDiagDen a c b d 2 * evalGDiagDen a c b d 0
      | 0, 1 | 1, 0 =>
          b 0 * evalGDiagNum a c b d 0 * evalGDiagDen a c b d 1 +
            b 1 * evalGDiagNum a c b d 1 * evalGDiagDen a c b d 0 -
            a 2 * evalGDiagDen a c b d 0 * evalGDiagDen a c b d 1
      | 0, 3 | 3, 0 =>
          evalGDiagNum a c b d 3 * evalGDiagDen a c b d 0 +
            b 0 * evalGDiagNum a c b d 0 * evalGDiagDen a c b d 3 -
            c 0 * evalGDiagDen a c b d 0 * evalGDiagDen a c b d 3
      | 1, 3 | 3, 1 =>
          evalGDiagNum a c b d 3 * evalGDiagDen a c b d 1 +
            b 1 * evalGDiagNum a c b d 1 * evalGDiagDen a c b d 3 -
            c 1 * evalGDiagDen a c b d 1 * evalGDiagDen a c b d 3
      | _, _ =>
          evalGDiagNum a c b d 3 * evalGDiagDen a c b d 2 +
            b 2 * evalGDiagNum a c b d 2 * evalGDiagDen a c b d 3 -
            c 2 * evalGDiagDen a c b d 2 * evalGDiagDen a c b d 3 := by rfl

/-- Denominator of `g_{i,j}` (`i, j : Fin 4`). -/
def evalGMatDen {R : Type*} [CommRing R] (a c b d : Fin 3 → R) (i j : Fin 4) : R :=
  match i.val, j.val with
  | 0, 0 => evalGDiagDen a c b d 0
  | 1, 1 => evalGDiagDen a c b d 1
  | 2, 2 => evalGDiagDen a c b d 2
  | 3, 3 => evalGDiagDen a c b d 3
  | 1, 2 | 2, 1 => 2 * d 0 * evalGDiagDen a c b d 1 * evalGDiagDen a c b d 2
  | 2, 0 | 0, 2 => 2 * d 1 * evalGDiagDen a c b d 2 * evalGDiagDen a c b d 0
  | 0, 1 | 1, 0 => 2 * d 2 * evalGDiagDen a c b d 0 * evalGDiagDen a c b d 1
  | 0, 3 | 3, 0 => 2 * evalGDiagDen a c b d 0 * evalGDiagDen a c b d 3
  | 1, 3 | 3, 1 => 2 * evalGDiagDen a c b d 1 * evalGDiagDen a c b d 3
  | _, _ => 2 * evalGDiagDen a c b d 2 * evalGDiagDen a c b d 3

/-- Definitional unfolding of `evalGMatDen`. -/
theorem evalGMatDen_def {R : Type*} [CommRing R] (a c b d : Fin 3 → R) (i j : Fin 4) :
    evalGMatDen a c b d i j =
      match i.val, j.val with
      | 0, 0 => evalGDiagDen a c b d 0
      | 1, 1 => evalGDiagDen a c b d 1
      | 2, 2 => evalGDiagDen a c b d 2
      | 3, 3 => evalGDiagDen a c b d 3
      | 1, 2 | 2, 1 => 2 * d 0 * evalGDiagDen a c b d 1 * evalGDiagDen a c b d 2
      | 2, 0 | 0, 2 => 2 * d 1 * evalGDiagDen a c b d 2 * evalGDiagDen a c b d 0
      | 0, 1 | 1, 0 => 2 * d 2 * evalGDiagDen a c b d 0 * evalGDiagDen a c b d 1
      | 0, 3 | 3, 0 => 2 * evalGDiagDen a c b d 0 * evalGDiagDen a c b d 3
      | 1, 3 | 3, 1 => 2 * evalGDiagDen a c b d 1 * evalGDiagDen a c b d 3
      | _, _ => 2 * evalGDiagDen a c b d 2 * evalGDiagDen a c b d 3 := by rfl

/-- Rational function matrix `g_{i,j} = evalGMatNum a c b d i j / evalGMatDen a c b d i j`. -/
def evalGMat {K : Type*} [Field K] (a c b d : Fin 3 → K) (i j : Fin 4) : K :=
  evalGMatNum a c b d i j / evalGMatDen a c b d i j

/-- Definitional unfolding of `evalGMat`. -/
theorem evalGMat_def {K : Type*} [Field K] (a c b d : Fin 3 → K) (i j : Fin 4) :
    evalGMat a c b d i j = evalGMatNum a c b d i j / evalGMatDen a c b d i j := by rfl

theorem evalGMatNum_symm {R : Type*} [CommRing R] (a c b d : Fin 3 → R) (i j : Fin 4) :
    evalGMatNum a c b d i j = evalGMatNum a c b d j i := by
  fin_cases i <;> fin_cases j <;> simp only [evalGMatNum_def]

theorem evalGMatDen_symm {R : Type*} [CommRing R] (a c b d : Fin 3 → R) (i j : Fin 4) :
    evalGMatDen a c b d i j = evalGMatDen a c b d j i := by
  fin_cases i <;> fin_cases j <;> simp only [evalGMatDen_def]

theorem evalGMat_symm {K : Type*} [Field K] (a c b d : Fin 3 → K) (i j : Fin 4) :
    evalGMat a c b d i j = evalGMat a c b d j i := by
  rw [evalGMat_def, evalGMat_def, evalGMatNum_symm, evalGMatDen_symm]

theorem evalGMat_diag {K : Type*} [Field K] (a c b d : Fin 3 → K) (i : Fin 4) :
    evalGMat a c b d i i = evalGDiag a c b d i := by
  fin_cases i <;> rfl

theorem evalGMatDen_ne_zero {K : Type*} [Field K] [CharZero K] {a c b d : Fin 3 → K}
    (hd : ∀ m : Fin 3, d m ≠ 0) (hsl : ∀ i : Fin 4, evalLinearSlope i a c b d ≠ 0)
    (i j : Fin 4) : evalGMatDen a c b d i j ≠ 0 := by
  have hs' : ∀ k : Fin 4, evalGDiagDen a c b d k ≠ 0 := fun k ↦ by
    rw [evalGDiagDen_def]; exact hsl k
  fin_cases i <;> fin_cases j <;> simp only [evalGMatDen_def] <;>
    first
    | exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hd _)) (hs' _)) (hs' _)
    | exact mul_ne_zero (mul_ne_zero (by norm_num) (hs' _)) (hs' _)
    | exact hs' _

theorem evalGMat_off_cyclic {K : Type*} [Field K] [CharZero K] {a c b d : Fin 3 → K}
    (hd : ∀ m : Fin 3, d m ≠ 0) (hsl : ∀ i : Fin 4, evalLinearSlope i a c b d ≠ 0)
    (m : Fin 3) :
    evalGMat a c b d (cyclicNext m).castSucc (cyclicPrev m).castSucc =
      (b (cyclicNext m) * evalGMat a c b d (cyclicNext m).castSucc (cyclicNext m).castSucc +
        b (cyclicPrev m) * evalGMat a c b d (cyclicPrev m).castSucc (cyclicPrev m).castSucc -
        a m) / (2 * d m) := by
  have hs0 : evalGDiagDen a c b d 0 ≠ 0 := hsl 0
  have hs1 : evalGDiagDen a c b d 1 ≠ 0 := hsl 1
  have hs2 : evalGDiagDen a c b d 2 ≠ 0 := hsl 2
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
    simp only [cyclicNext_zero, cyclicNext_one, cyclicNext_two,
      cyclicPrev_zero, cyclicPrev_one, cyclicPrev_two, evalGMat_def,
      evalGMatNum_def, evalGMatDen_def, Fin.val_castSucc, Fin.val_zero, Fin.val_one,
      Fin.val_two] <;>
    field_simp [hd 0, hd 1, hd 2, hs0, hs1, hs2]

theorem evalGMat_off_three {K : Type*} [Field K] [CharZero K] {a c b d : Fin 3 → K}
    (hsl : ∀ i : Fin 4, evalLinearSlope i a c b d ≠ 0) (m : Fin 3) :
    evalGMat a c b d m.castSucc 3 =
      (evalGMat a c b d 3 3 + b m * evalGMat a c b d m.castSucc m.castSucc - c m) / 2 := by
  have hs0 : evalGDiagDen a c b d 0 ≠ 0 := hsl 0
  have hs1 : evalGDiagDen a c b d 1 ≠ 0 := hsl 1
  have hs2 : evalGDiagDen a c b d 2 ≠ 0 := hsl 2
  have hs3 : evalGDiagDen a c b d 3 ≠ 0 := hsl 3
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
    simp only [evalGMat_def, evalGMatNum_def, evalGMatDen_def,
      Fin.val_castSucc, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl] <;>
    field_simp [hs0, hs1, hs2, hs3]

section MapRing

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_evalLinearSlope (f : R →+* S) (i : Fin 4) (a c b d : Fin 3 → R) :
    f (evalLinearSlope i a c b d) = evalLinearSlope i (f ∘ a) (f ∘ c) (f ∘ b) (f ∘ d) := by
  rw [evalLinearSlope_def, evalLinearSlope_def, map_sub, map_mul, map_mul,
    map_evalCoeff, map_evalCoeff, map_evalCoeff, map_evalCoeff]
  rfl

theorem map_evalLinearConst (f : R →+* S) (i : Fin 4) (a c b d : Fin 3 → R) :
    f (evalLinearConst i a c b d) = evalLinearConst i (f ∘ a) (f ∘ c) (f ∘ b) (f ∘ d) := by
  rw [evalLinearConst_def, evalLinearConst_def, map_sub, map_mul, map_mul,
    map_evalCoeff, map_evalCoeff, map_evalCoeff, map_evalCoeff]
  rfl

theorem map_evalGDiagNum (f : R →+* S) (i : Fin 4) (a c b d : Fin 3 → R) :
    f (evalGDiagNum a c b d i) = evalGDiagNum (f ∘ a) (f ∘ c) (f ∘ b) (f ∘ d) i := by
  rw [evalGDiagNum_def, evalGDiagNum_def, map_neg, map_evalLinearConst]

theorem map_evalGDiagDen (f : R →+* S) (i : Fin 4) (a c b d : Fin 3 → R) :
    f (evalGDiagDen a c b d i) = evalGDiagDen (f ∘ a) (f ∘ c) (f ∘ b) (f ∘ d) i :=
  map_evalLinearSlope f i a c b d

theorem map_evalGMatNum (f : R →+* S) (a c b d : Fin 3 → R) (i j : Fin 4) :
    f (evalGMatNum a c b d i j) = evalGMatNum (f ∘ a) (f ∘ c) (f ∘ b) (f ∘ d) i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [evalGMatNum_def, map_sub, map_add, map_mul,
      map_evalGDiagNum, map_evalGDiagDen, Function.comp_apply]

theorem map_evalGMatDen (f : R →+* S) (a c b d : Fin 3 → R) (i j : Fin 4) :
    f (evalGMatDen a c b d i j) = evalGMatDen (f ∘ a) (f ∘ c) (f ∘ b) (f ∘ d) i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [evalGMatDen_def, map_mul, map_ofNat, map_evalGDiagDen, Function.comp_apply]

end MapRing

/-- Multivariate polynomial numerator `g_{i,j}` in `MvPolynomial CoordVar ℤ`. -/
noncomputable def gMatNumPoly (i j : Fin 4) : MvPolynomial CoordVar ℤ :=
  evalGMatNum (fun m ↦ X (.a m)) (fun m ↦ X (.c m)) (fun m ↦ X (.b m)) (fun m ↦ X (.d m)) i j

/-- Definitional unfolding of `gMatNumPoly`. -/
theorem gMatNumPoly_def (i j : Fin 4) :
    gMatNumPoly i j =
      evalGMatNum (fun m ↦ X (.a m)) (fun m ↦ X (.c m)) (fun m ↦ X (.b m))
        (fun m ↦ X (.d m)) i j := by rfl

/-- Multivariate polynomial denominator of `g_{i,j}` in `MvPolynomial CoordVar ℤ`. -/
noncomputable def gMatDenPoly (i j : Fin 4) : MvPolynomial CoordVar ℤ :=
  evalGMatDen (fun m ↦ X (.a m)) (fun m ↦ X (.c m)) (fun m ↦ X (.b m)) (fun m ↦ X (.d m)) i j

/-- Definitional unfolding of `gMatDenPoly`. -/
theorem gMatDenPoly_def (i j : Fin 4) :
    gMatDenPoly i j =
      evalGMatDen (fun m ↦ X (.a m)) (fun m ↦ X (.c m)) (fun m ↦ X (.b m))
        (fun m ↦ X (.d m)) i j := by rfl

theorem aeval_gMatNumPoly {R : Type*} [CommRing R] (a c b d : Fin 3 → R) (i j : Fin 4) :
    MvPolynomial.aeval (coordVal a c b d) (gMatNumPoly i j) = evalGMatNum a c b d i j := by
  let φ : MvPolynomial CoordVar ℤ →+* R :=
    (MvPolynomial.aeval (coordVal a c b d) : MvPolynomial CoordVar ℤ →ₐ[ℤ] R).toRingHom
  have hφ : ∀ p, MvPolynomial.aeval (coordVal a c b d) p = φ p := fun _ ↦ rfl
  rw [hφ, gMatNumPoly_def, map_evalGMatNum]
  have ha : (φ ∘ fun m ↦ (X (.a m) : MvPolynomial CoordVar ℤ)) = a := funext fun m ↦ by simp [φ]
  have hc : (φ ∘ fun m ↦ (X (.c m) : MvPolynomial CoordVar ℤ)) = c := funext fun m ↦ by simp [φ]
  have hb : (φ ∘ fun m ↦ (X (.b m) : MvPolynomial CoordVar ℤ)) = b := funext fun m ↦ by simp [φ]
  have hd : (φ ∘ fun m ↦ (X (.d m) : MvPolynomial CoordVar ℤ)) = d := funext fun m ↦ by simp [φ]
  rw [ha, hc, hb, hd]

theorem aeval_gMatDenPoly {R : Type*} [CommRing R] (a c b d : Fin 3 → R) (i j : Fin 4) :
    MvPolynomial.aeval (coordVal a c b d) (gMatDenPoly i j) = evalGMatDen a c b d i j := by
  let φ : MvPolynomial CoordVar ℤ →+* R :=
    (MvPolynomial.aeval (coordVal a c b d) : MvPolynomial CoordVar ℤ →ₐ[ℤ] R).toRingHom
  have hφ : ∀ p, MvPolynomial.aeval (coordVal a c b d) p = φ p := fun _ ↦ rfl
  rw [hφ, gMatDenPoly_def, map_evalGMatDen]
  have ha : (φ ∘ fun m ↦ (X (.a m) : MvPolynomial CoordVar ℤ)) = a := funext fun m ↦ by simp [φ]
  have hc : (φ ∘ fun m ↦ (X (.c m) : MvPolynomial CoordVar ℤ)) = c := funext fun m ↦ by simp [φ]
  have hb : (φ ∘ fun m ↦ (X (.b m) : MvPolynomial CoordVar ℤ)) = b := funext fun m ↦ by simp [φ]
  have hd : (φ ∘ fun m ↦ (X (.d m) : MvPolynomial CoordVar ℤ)) = d := funext fun m ↦ by simp [φ]
  rw [ha, hc, hb, hd]

/-- Cleared-denominator `2 × 2` principal minor constraint polynomial from
`g_{i,i} g_{j,j} = (g_{i,j})²`. -/
noncomputable def varMinor1Poly (i j : Fin 4) : MvPolynomial CoordVar ℤ :=
  gMatNumPoly i i * gMatNumPoly j j * gMatDenPoly i j ^ 2 -
    gMatNumPoly i j ^ 2 * (gMatDenPoly i i * gMatDenPoly j j)

/-- Definitional unfolding of `varMinor1Poly`. -/
theorem varMinor1Poly_def (i j : Fin 4) :
    varMinor1Poly i j =
      gMatNumPoly i i * gMatNumPoly j j * gMatDenPoly i j ^ 2 -
        gMatNumPoly i j ^ 2 * (gMatDenPoly i i * gMatDenPoly j j) := by rfl

/-- Cleared-denominator `2 × 2` off-diagonal minor constraint polynomial from
`g_{i,j} g_{j,k} = g_{i,k} g_{j,j}`. -/
noncomputable def varMinor2Poly (i j k : Fin 4) : MvPolynomial CoordVar ℤ :=
  gMatNumPoly i j * gMatNumPoly j k * (gMatDenPoly i k * gMatDenPoly j j) -
    gMatNumPoly i k * gMatNumPoly j j * (gMatDenPoly i j * gMatDenPoly j k)

/-- Definitional unfolding of `varMinor2Poly`. -/
theorem varMinor2Poly_def (i j k : Fin 4) :
    varMinor2Poly i j k =
      gMatNumPoly i j * gMatNumPoly j k * (gMatDenPoly i k * gMatDenPoly j j) -
        gMatNumPoly i k * gMatNumPoly j j * (gMatDenPoly i j * gMatDenPoly j k) := by rfl

/-- The cleared-denominator polynomial constraints of Proposition `\label{prp:var-eqs}` evaluated on
`(a, c, b, d) : (Fin 3 → R)⁴`. -/
def SatisfiesVarietyConstraints {R : Type*} [CommRing R] (a c b d : Fin 3 → R) : Prop :=
  (∀ i j : Fin 4, i < j →
    evalGMatNum a c b d i i * evalGMatNum a c b d j j * evalGMatDen a c b d i j ^ 2 =
      evalGMatNum a c b d i j ^ 2 * (evalGMatDen a c b d i i * evalGMatDen a c b d j j)) ∧
  (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
    evalGMatNum a c b d i j * evalGMatNum a c b d j k *
        (evalGMatDen a c b d i k * evalGMatDen a c b d j j) =
      evalGMatNum a c b d i k * evalGMatNum a c b d j j *
        (evalGMatDen a c b d i j * evalGMatDen a c b d j k))

/-- Definitional unfolding of `SatisfiesVarietyConstraints`. -/
theorem satisfiesVarietyConstraints_def {R : Type*} [CommRing R] (a c b d : Fin 3 → R) :
    SatisfiesVarietyConstraints a c b d ↔
      (∀ i j : Fin 4, i < j →
        evalGMatNum a c b d i i * evalGMatNum a c b d j j * evalGMatDen a c b d i j ^ 2 =
          evalGMatNum a c b d i j ^ 2 * (evalGMatDen a c b d i i * evalGMatDen a c b d j j)) ∧
      (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
        evalGMatNum a c b d i j * evalGMatNum a c b d j k *
            (evalGMatDen a c b d i k * evalGMatDen a c b d j j) =
          evalGMatNum a c b d i k * evalGMatNum a c b d j j *
            (evalGMatDen a c b d i j * evalGMatDen a c b d j k)) := Iff.rfl

/-- Equivalence between `SatisfiesVarietyConstraints` and vanishing of `varMinor1Poly` and
`varMinor2Poly` under `MvPolynomial.aeval (coordVal a c b d)`. -/
theorem satisfiesVarietyConstraints_iff_aeval {R : Type*} [CommRing R] (a c b d : Fin 3 → R) :
    SatisfiesVarietyConstraints a c b d ↔
      (∀ i j : Fin 4, i < j → MvPolynomial.aeval (coordVal a c b d) (varMinor1Poly i j) = 0) ∧
      (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
        MvPolynomial.aeval (coordVal a c b d) (varMinor2Poly i j k) = 0) := by
  simp only [satisfiesVarietyConstraints_def, varMinor1Poly_def, varMinor2Poly_def,
    map_sub, map_mul, map_pow, aeval_gMatNumPoly, aeval_gMatDenPoly, sub_eq_zero]

/-- Rational-function form of `SatisfiesVarietyConstraints` when `dₘ ≠ 0` and
`evalLinearSlope i ≠ 0`. -/
theorem satisfiesVarietyConstraints_iff_gMat {K : Type*} [Field K] [CharZero K]
    {a c b d : Fin 3 → K} (hd : ∀ m : Fin 3, d m ≠ 0)
    (hsl : ∀ i : Fin 4, evalLinearSlope i a c b d ≠ 0) :
    SatisfiesVarietyConstraints a c b d ↔
      (∀ i j : Fin 4, i < j →
        evalGMat a c b d i i * evalGMat a c b d j j = evalGMat a c b d i j ^ 2) ∧
      (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
        evalGMat a c b d i j * evalGMat a c b d j k =
          evalGMat a c b d i k * evalGMat a c b d j j) := by
  have hne : ∀ i j : Fin 4, evalGMatDen a c b d i j ≠ 0 := evalGMatDen_ne_zero hd hsl
  simp only [satisfiesVarietyConstraints_def, evalGMat_def]
  refine and_congr ?_ ?_
  · refine forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
    rw [div_mul_div_comm, div_pow, div_eq_div_iff (mul_ne_zero (hne i i) (hne j j))
      (pow_ne_zero 2 (hne i j))]
  · refine forall₃_congr fun i j k ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ ?_
    rw [div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (hne i j) (hne j k)) (mul_ne_zero (hne i k) (hne j j))]

/-! ### 2. Necessity and generic completeness -/

private lemma gMat_mul_den_eq_num_le {R : Type*} [CommRing R] (a c b d : Fin 3 → R)
    (z : Fin 4 → R)
    (h1 : ∀ i : Fin 3, b (i + 1) * z (i + 1).castSucc ^ 2 +
        b (i + 2) * z (i + 2).castSucc ^ 2 -
        2 * d i * z (i + 1).castSucc * z (i + 2).castSucc = a i)
    (h2 : ∀ i : Fin 3, z 3 ^ 2 + b i * z i.castSucc ^ 2 - 2 * z i.castSucc * z 3 = c i)
    {i j : Fin 4} (hij : i ≤ j) :
    evalGMatDen a c b d i j * (z i * z j) = evalGMatNum a c b d i j := by
  have hlin : ∀ k : Fin 4, evalGDiagDen a c b d k * z k ^ 2 = evalGDiagNum a c b d k := by
    intro k
    rw [evalGDiagDen_def, evalGDiagNum_def, eq_neg_iff_add_eq_zero]
    exact eval_linearElim_eq_zero a c b d z h1 h2 k
  have h1_0 : 2 * d 0 * (z 1 * z 2) = b 1 * z 1 ^ 2 + b 2 * z 2 ^ 2 - a 0 := by
    have t := h1 0
    change b 1 * z 1 ^ 2 + b 2 * z 2 ^ 2 - 2 * d 0 * z 1 * z 2 = a 0 at t
    linear_combination -t
  have h1_1 : 2 * d 1 * (z 2 * z 0) = b 2 * z 2 ^ 2 + b 0 * z 0 ^ 2 - a 1 := by
    have t := h1 1
    change b 2 * z 2 ^ 2 + b 0 * z 0 ^ 2 - 2 * d 1 * z 2 * z 0 = a 1 at t
    linear_combination -t
  have h1_2 : 2 * d 2 * (z 0 * z 1) = b 0 * z 0 ^ 2 + b 1 * z 1 ^ 2 - a 2 := by
    have t := h1 2
    change b 0 * z 0 ^ 2 + b 1 * z 1 ^ 2 - 2 * d 2 * z 0 * z 1 = a 2 at t
    linear_combination -t
  have h2_0 : 2 * (z 0 * z 3) = z 3 ^ 2 + b 0 * z 0 ^ 2 - c 0 := by
    have t := h2 0
    change z 3 ^ 2 + b 0 * z 0 ^ 2 - 2 * z 0 * z 3 = c 0 at t
    linear_combination -t
  have h2_1 : 2 * (z 1 * z 3) = z 3 ^ 2 + b 1 * z 1 ^ 2 - c 1 := by
    have t := h2 1
    change z 3 ^ 2 + b 1 * z 1 ^ 2 - 2 * z 1 * z 3 = c 1 at t
    linear_combination -t
  have h2_2 : 2 * (z 2 * z 3) = z 3 ^ 2 + b 2 * z 2 ^ 2 - c 2 := by
    have t := h2 2
    change z 3 ^ 2 + b 2 * z 2 ^ 2 - 2 * z 2 * z 3 = c 2 at t
    linear_combination -t
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    (try exact absurd hij (by decide)) <;>
    simp only [evalGMatDen_def, evalGMatNum_def, show (0 : Fin 4).val = 0 from rfl,
      show (1 : Fin 4).val = 1 from rfl, show (2 : Fin 4).val = 2 from rfl,
      show (3 : Fin 4).val = 3 from rfl]
  · simpa only [sq] using hlin 0
  · calc
      2 * d 2 * evalGDiagDen a c b d 0 * evalGDiagDen a c b d 1 * (z 0 * z 1)
          = (evalGDiagDen a c b d 0 * evalGDiagDen a c b d 1) * (2 * d 2 * (z 0 * z 1)) := by ring
      _ = (evalGDiagDen a c b d 0 * evalGDiagDen a c b d 1) *
            (b 0 * z 0 ^ 2 + b 1 * z 1 ^ 2 - a 2) := by rw [h1_2]
      _ = b 0 * (evalGDiagDen a c b d 0 * z 0 ^ 2) * evalGDiagDen a c b d 1 +
            b 1 * (evalGDiagDen a c b d 1 * z 1 ^ 2) * evalGDiagDen a c b d 0 -
            a 2 * evalGDiagDen a c b d 0 * evalGDiagDen a c b d 1 := by ring
      _ = _ := by rw [hlin 0, hlin 1]
  · calc
      2 * d 1 * evalGDiagDen a c b d 2 * evalGDiagDen a c b d 0 * (z 0 * z 2)
          = (evalGDiagDen a c b d 2 * evalGDiagDen a c b d 0) * (2 * d 1 * (z 2 * z 0)) := by ring
      _ = (evalGDiagDen a c b d 2 * evalGDiagDen a c b d 0) *
            (b 2 * z 2 ^ 2 + b 0 * z 0 ^ 2 - a 1) := by rw [h1_1]
      _ = b 2 * (evalGDiagDen a c b d 2 * z 2 ^ 2) * evalGDiagDen a c b d 0 +
            b 0 * (evalGDiagDen a c b d 0 * z 0 ^ 2) * evalGDiagDen a c b d 2 -
            a 1 * evalGDiagDen a c b d 2 * evalGDiagDen a c b d 0 := by ring
      _ = _ := by rw [hlin 2, hlin 0]
  · calc
      2 * evalGDiagDen a c b d 0 * evalGDiagDen a c b d 3 * (z 0 * z 3)
          = (evalGDiagDen a c b d 0 * evalGDiagDen a c b d 3) * (2 * (z 0 * z 3)) := by ring
      _ = (evalGDiagDen a c b d 0 * evalGDiagDen a c b d 3) *
            (z 3 ^ 2 + b 0 * z 0 ^ 2 - c 0) := by rw [h2_0]
      _ = (evalGDiagDen a c b d 3 * z 3 ^ 2) * evalGDiagDen a c b d 0 +
            b 0 * (evalGDiagDen a c b d 0 * z 0 ^ 2) * evalGDiagDen a c b d 3 -
            c 0 * evalGDiagDen a c b d 0 * evalGDiagDen a c b d 3 := by ring
      _ = _ := by rw [hlin 3, hlin 0]
  · simpa only [sq] using hlin 1
  · calc
      2 * d 0 * evalGDiagDen a c b d 1 * evalGDiagDen a c b d 2 * (z 1 * z 2)
          = (evalGDiagDen a c b d 1 * evalGDiagDen a c b d 2) * (2 * d 0 * (z 1 * z 2)) := by ring
      _ = (evalGDiagDen a c b d 1 * evalGDiagDen a c b d 2) *
            (b 1 * z 1 ^ 2 + b 2 * z 2 ^ 2 - a 0) := by rw [h1_0]
      _ = b 1 * (evalGDiagDen a c b d 1 * z 1 ^ 2) * evalGDiagDen a c b d 2 +
            b 2 * (evalGDiagDen a c b d 2 * z 2 ^ 2) * evalGDiagDen a c b d 1 -
            a 0 * evalGDiagDen a c b d 1 * evalGDiagDen a c b d 2 := by ring
      _ = _ := by rw [hlin 1, hlin 2]
  · calc
      2 * evalGDiagDen a c b d 1 * evalGDiagDen a c b d 3 * (z 1 * z 3)
          = (evalGDiagDen a c b d 1 * evalGDiagDen a c b d 3) * (2 * (z 1 * z 3)) := by ring
      _ = (evalGDiagDen a c b d 1 * evalGDiagDen a c b d 3) *
            (z 3 ^ 2 + b 1 * z 1 ^ 2 - c 1) := by rw [h2_1]
      _ = (evalGDiagDen a c b d 3 * z 3 ^ 2) * evalGDiagDen a c b d 1 +
            b 1 * (evalGDiagDen a c b d 1 * z 1 ^ 2) * evalGDiagDen a c b d 3 -
            c 1 * evalGDiagDen a c b d 1 * evalGDiagDen a c b d 3 := by ring
      _ = _ := by rw [hlin 3, hlin 1]
  · simpa only [sq] using hlin 2
  · calc
      2 * evalGDiagDen a c b d 2 * evalGDiagDen a c b d 3 * (z 2 * z 3)
          = (evalGDiagDen a c b d 2 * evalGDiagDen a c b d 3) * (2 * (z 2 * z 3)) := by ring
      _ = (evalGDiagDen a c b d 2 * evalGDiagDen a c b d 3) *
            (z 3 ^ 2 + b 2 * z 2 ^ 2 - c 2) := by rw [h2_2]
      _ = (evalGDiagDen a c b d 3 * z 3 ^ 2) * evalGDiagDen a c b d 2 +
            b 2 * (evalGDiagDen a c b d 2 * z 2 ^ 2) * evalGDiagDen a c b d 3 -
            c 2 * evalGDiagDen a c b d 2 * evalGDiagDen a c b d 3 := by ring
      _ = _ := by rw [hlin 3, hlin 2]
  · simpa only [sq] using hlin 3

private lemma gMat_mul_den_eq_num_of_eqs {R : Type*} [CommRing R] (a c b d : Fin 3 → R)
    (z : Fin 4 → R)
    (h1 : ∀ i : Fin 3, b (i + 1) * z (i + 1).castSucc ^ 2 +
        b (i + 2) * z (i + 2).castSucc ^ 2 -
        2 * d i * z (i + 1).castSucc * z (i + 2).castSucc = a i)
    (h2 : ∀ i : Fin 3, z 3 ^ 2 + b i * z i.castSucc ^ 2 - 2 * z i.castSucc * z 3 = c i)
    (i j : Fin 4) :
    evalGMatDen a c b d i j * (z i * z j) = evalGMatNum a c b d i j := by
  rcases le_total i j with hij | hji
  · exact gMat_mul_den_eq_num_le a c b d z h1 h2 hij
  · rw [evalGMatDen_symm, evalGMatNum_symm, mul_comm (z i) (z j)]
    exact gMat_mul_den_eq_num_le a c b d z h1 h2 hji

/-- Every solution of `SatisfiesIncidence a c b d z` automatically satisfies all cleared-denominator
variety constraints `SatisfiesVarietyConstraints a c b d` (even without nonvanishing
hypotheses). -/
theorem satisfiesVarietyConstraints_of_satisfiesIncidence {a c b d : Fin 3 → ℝ} {z : Fin 4 → ℝ}
    (hinc : SatisfiesIncidence a c b d z) :
    SatisfiesVarietyConstraints a c b d := by
  rw [satisfiesIncidence_def] at hinc
  have h1 : ∀ i : Fin 3, b (i + 1) * z (i + 1).castSucc ^ 2 +
      b (i + 2) * z (i + 2).castSucc ^ 2 -
      2 * d i * z (i + 1).castSucc * z (i + 2).castSucc = a i := fun i ↦ by
    simpa only [cyclicNext_def, cyclicPrev_def] using (hinc.1 i).symm
  have h2 : ∀ i : Fin 3, z 3 ^ 2 + b i * z i.castSucc ^ 2 - 2 * z i.castSucc * z 3 = c i :=
    fun i ↦ (hinc.2 i).symm
  have hg := gMat_mul_den_eq_num_of_eqs a c b d z h1 h2
  rw [satisfiesVarietyConstraints_def]
  refine ⟨fun i j _ ↦ ?_, fun i j k _ _ _ ↦ ?_⟩
  · rw [← hg i i, ← hg j j, ← hg i j]; ring
  · rw [← hg i j, ← hg j k, ← hg i k, ← hg j j]; ring

/-- Under nonvanishing of `dₘ` and `evalLinearSlope i`, any solution of
`SatisfiesIncidence a c b d z` satisfies `evalGMat a c b d i j = z i * z j` for all
`i, j : Fin 4`. -/
theorem evalGMat_eq_mul_of_satisfiesIncidence {a c b d : Fin 3 → ℝ} {z : Fin 4 → ℝ}
    (hd : ∀ m : Fin 3, d m ≠ 0) (hsl : ∀ i : Fin 4, evalLinearSlope i a c b d ≠ 0)
    (hinc : SatisfiesIncidence a c b d z) (i j : Fin 4) :
    evalGMat a c b d i j = z i * z j := by
  rw [satisfiesIncidence_def] at hinc
  have h1 : ∀ m : Fin 3, b (m + 1) * z (m + 1).castSucc ^ 2 +
      b (m + 2) * z (m + 2).castSucc ^ 2 -
      2 * d m * z (m + 1).castSucc * z (m + 2).castSucc = a m := fun m ↦ by
    simpa only [cyclicNext_def, cyclicPrev_def] using (hinc.1 m).symm
  have h2 : ∀ m : Fin 3, z 3 ^ 2 + b m * z m.castSucc ^ 2 - 2 * z m.castSucc * z 3 = c m :=
    fun m ↦ (hinc.2 m).symm
  rw [evalGMat_def, ← gMat_mul_den_eq_num_of_eqs a c b d z h1 h2 i j,
    mul_div_cancel_left₀ _ (evalGMatDen_ne_zero hd hsl i j)]

private lemma linesBD_bounds_of_isNonOrthogonal {L : Fin 4 → ℙ ℝ Euc3}
    (hno : IsNonOrthogonalLines L) :
    (∀ m : Fin 3, 1 ≤ linesB L m) ∧
      (∀ m : Fin 3, linesD L m ^ 2 ≤ linesB L (cyclicNext m) * linesB L (cyclicPrev m)) := by
  obtain ⟨R, hR3⟩ := exists_linearIsometryEquiv_mapLine_eq_opticalAxis (L 3)
  let p : Fin 4 → Euc3 := fun k ↦ rotatedCanvasPoint R (L k)
  have hp : ∀ k : Fin 4, IsOnCanvas (p k) := fun k ↦ (rotatedCanvasPoint_spec hR3 (hno k)).1
  have hp3 : p 3 = opticalAxis := rotatedCanvasPoint_opticalAxis hR3
  let Lp : Fin 4 → ℙ ℝ Euc3 := fun k ↦ Projectivization.mk ℝ (p k) (hp k).ne_zero
  have hLp : Lp = fun k ↦ mapLine R (L k) := funext fun k ↦ (rotatedCanvasPoint_spec hR3 (hno k)).2
  have hb : ∀ m : Fin 3, linesB L m = ⟪p m.castSucc, p m.castSucc⟫ := fun m ↦ by
    rw [← linesB_mapLine R L m, ← hLp, linesB_of_canvas_normalized p hp hp3 m]
  have hd : ∀ m : Fin 3, linesD L m = ⟪p (cyclicNext m).castSucc, p (cyclicPrev m).castSucc⟫ :=
    fun m ↦ by rw [← linesD_mapLine R L m, ← hLp, linesD_of_canvas_normalized p hp hp3 m]
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [hb m, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h2 : (p m.castSucc 2) = 1 := hp m.castSucc
    rw [h2]
    simp only [Real.norm_eq_abs, sq_abs, abs_one, one_pow]
    linarith [sq_nonneg (p m.castSucc 0), sq_nonneg (p m.castSucc 1)]
  · rw [hd m, hb (cyclicNext m), hb (cyclicPrev m), real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    calc
      ⟪p (cyclicNext m).castSucc, p (cyclicPrev m).castSucc⟫ ^ 2
          = |⟪p (cyclicNext m).castSucc, p (cyclicPrev m).castSucc⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖p (cyclicNext m).castSucc‖ * ‖p (cyclicPrev m).castSucc‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖p (cyclicNext m).castSucc‖ ^ 2 * ‖p (cyclicPrev m).castSucc‖ ^ 2 := mul_pow _ _ 2

/-- Under `IsNonOrthogonalLines L`, `∀ m, linesD L m ≠ 0`, `∀ i, evalLinearSlope i ≠ 0`, and
`SatisfiesVarietyConstraints (ptsA P) (ptsC P) (linesB L) (linesD L)`, all four diagonal rational
invariants `evalGMat ... i i` are nonnegative over `ℝ` (ruling out purely imaginary solutions
via `evalLinearSlope_zero_ac`). -/
theorem gMat_nonneg_of_constraints (P : Fin 4 → Euc3) (L : Fin 4 → ℙ ℝ Euc3)
    (hno : IsNonOrthogonalLines L) (hd : ∀ m : Fin 3, linesD L m ≠ 0)
    (hsl : ∀ i : Fin 4, evalLinearSlope i (ptsA P) (ptsC P) (linesB L) (linesD L) ≠ 0)
    (hcon : SatisfiesVarietyConstraints (ptsA P) (ptsC P) (linesB L) (linesD L)) :
    ∀ i : Fin 4, 0 ≤ evalGMat (ptsA P) (ptsC P) (linesB L) (linesD L) i i := by
  let a := ptsA P; let c := ptsC P; let b := linesB L; let d := linesD L
  let g := evalGMat a c b d
  obtain ⟨hm1, _⟩ := (satisfiesVarietyConstraints_iff_gMat hd hsl).mp hcon
  have hsq : ∀ i j : Fin 4, g i i * g j j = g i j ^ 2 := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hm1 i j hij
    · rw [sq]
    · rw [mul_comm, show g i j = g j i from evalGMat_symm a c b d i j]; exact hm1 j i hij
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨i₀, hi0⟩
  have hle : ∀ j : Fin 4, g j j ≤ 0 := by
    intro j
    have hmul : g i₀ i₀ * g j j = g i₀ j ^ 2 := hsq i₀ j
    nlinarith [sq_nonneg (g i₀ j)]
  obtain ⟨hb1, hcs⟩ := linesBD_bounds_of_isNonOrthogonal hno
  have hle_of_sq : ∀ u v : ℝ, u ≤ 0 → v ^ 2 ≤ u ^ 2 → u - v ≤ 0 := fun u v hu huv ↦ by nlinarith
  have ha_le : ∀ m : Fin 3, a m ≤ 0 := by
    intro m
    let j := cyclicNext m; let k := cyclicPrev m
    have hgjk : g j.castSucc k.castSucc =
        (b j * g j.castSucc j.castSucc + b k * g k.castSucc k.castSucc - a m) / (2 * d m) :=
      evalGMat_off_cyclic hd hsl m
    have ha_eq : a m = (b j * g j.castSucc j.castSucc + b k * g k.castSucc k.castSucc) -
        2 * d m * g j.castSucc k.castSucc := by
      have hm2 : 2 * d m ≠ 0 := mul_ne_zero (by norm_num) (hd m)
      rw [eq_div_iff hm2] at hgjk; linarith
    rw [ha_eq]
    refine hle_of_sq _ _ ?_ ?_
    · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith [hb1 j]) (hle _))
        (mul_nonpos_of_nonneg_of_nonpos (by linarith [hb1 k]) (hle _))
    · have h1 : (2 * d m * g j.castSucc k.castSucc) ^ 2 =
          4 * d m ^ 2 * (g j.castSucc j.castSucc * g k.castSucc k.castSucc) := by
        rw [mul_pow, mul_pow, ← hsq j.castSucc k.castSucc]; ring
      have h2 : 4 * d m ^ 2 * (g j.castSucc j.castSucc * g k.castSucc k.castSucc) ≤
          4 * (b j * b k) * (g j.castSucc j.castSucc * g k.castSucc k.castSucc) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcs m) (by norm_num))
          (mul_nonneg_of_nonpos_of_nonpos (hle j.castSucc) (hle k.castSucc))
      have h3 : 4 * (b j * b k) * (g j.castSucc j.castSucc * g k.castSucc k.castSucc) ≤
          (b j * g j.castSucc j.castSucc + b k * g k.castSucc k.castSucc) ^ 2 := by
        nlinarith [sq_nonneg (b j * g j.castSucc j.castSucc - b k * g k.castSucc k.castSucc)]
      linarith
  have hc_le : ∀ m : Fin 3, c m ≤ 0 := by
    intro m
    have hgm3 : g m.castSucc 3 = (g 3 3 + b m * g m.castSucc m.castSucc - c m) / 2 :=
      evalGMat_off_three hsl m
    have hc_eq : c m = (g 3 3 + b m * g m.castSucc m.castSucc) - 2 * g m.castSucc 3 := by
      linarith
    rw [hc_eq]
    refine hle_of_sq _ _ ?_ ?_
    · exact add_nonpos (hle 3) (mul_nonpos_of_nonneg_of_nonpos (by linarith [hb1 m]) (hle _))
    · have h1 : (2 * g m.castSucc 3) ^ 2 = 4 * (g m.castSucc m.castSucc * g 3 3) := by
        rw [mul_pow, ← hsq m.castSucc 3]; ring
      have h2 : 4 * (g m.castSucc m.castSucc * g 3 3) ≤
          4 * (b m * g m.castSucc m.castSucc * g 3 3) := by
        have hgprod : 0 ≤ g m.castSucc m.castSucc * g 3 3 :=
          mul_nonneg_of_nonpos_of_nonpos (hle m.castSucc) (hle 3)
        calc
          4 * (g m.castSucc m.castSucc * g 3 3)
              = 4 * 1 * (g m.castSucc m.castSucc * g 3 3) := by ring
          _ ≤ 4 * b m * (g m.castSucc m.castSucc * g 3 3) :=
            mul_le_mul_of_nonneg_right (by linarith [hb1 m]) hgprod
          _ = 4 * (b m * g m.castSucc m.castSucc * g 3 3) := by ring
      have h3 : 4 * (b m * g m.castSucc m.castSucc * g 3 3) ≤
          (g 3 3 + b m * g m.castSucc m.castSucc) ^ 2 := by
        nlinarith [sq_nonneg (g 3 3 - b m * g m.castSucc m.castSucc)]
      linarith
  have ha0 : a = 0 := funext fun m ↦ le_antisymm (ha_le m) (ptsA_nonneg P m)
  have hc0 : c = 0 := funext fun m ↦ le_antisymm (hc_le m) (ptsC_nonneg P m)
  have hsl0 := hsl 0
  change evalLinearSlope 0 a c b d ≠ 0 at hsl0
  rw [ha0, hc0, evalLinearSlope_zero_ac] at hsl0
  exact hsl0 rfl

/-- Given `IsNonOrthogonalLines L`, `∀ m, linesD L m ≠ 0`, `∀ i, evalLinearSlope i ≠ 0`, and
`SatisfiesVarietyConstraints`, there exists a depth tuple `z : Fin 4 → ℝ` satisfying
`SatisfiesIncidence`, `z i * z j = evalGMat ... i j`, and `z i ≠ 0 ↔ evalLinearConst i ≠ 0`. -/
theorem exists_depths_of_varietyConstraints (P : Fin 4 → Euc3) (L : Fin 4 → ℙ ℝ Euc3)
    (hno : IsNonOrthogonalLines L) (hd : ∀ m : Fin 3, linesD L m ≠ 0)
    (hsl : ∀ i : Fin 4, evalLinearSlope i (ptsA P) (ptsC P) (linesB L) (linesD L) ≠ 0)
    (hcon : SatisfiesVarietyConstraints (ptsA P) (ptsC P) (linesB L) (linesD L)) :
    ∃ z : Fin 4 → ℝ,
      SatisfiesIncidence (ptsA P) (ptsC P) (linesB L) (linesD L) z ∧
      (∀ i j : Fin 4, z i * z j = evalGMat (ptsA P) (ptsC P) (linesB L) (linesD L) i j) ∧
      (∀ i : Fin 4,
        z i ≠ 0 ↔ evalLinearConst i (ptsA P) (ptsC P) (linesB L) (linesD L) ≠ 0) := by
  let a := ptsA P; let c := ptsC P; let b := linesB L; let d := linesD L
  let g := evalGMat a c b d
  obtain ⟨hm1, hm2⟩ := (satisfiesVarietyConstraints_iff_gMat hd hsl).mp hcon
  have hg_symm : ∀ i j : Fin 4, g i j = g j i := evalGMat_symm a c b d
  have hg_nn : ∀ i : Fin 4, 0 ≤ g i i := gMat_nonneg_of_constraints P L hno hd hsl hcon
  have hsq : ∀ i j : Fin 4, g i i * g j j = g i j ^ 2 := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hm1 i j hij
    · rw [sq]
    · rw [mul_comm, hg_symm i j]; exact hm1 j i hij
  have hminor : ∀ i j k : Fin 4, g i j * g j k = g i k * g j j := by
    intro i j k
    by_cases hij : i = j
    · subst hij; ring
    · by_cases hjk : j = k
      · subst hjk; ring
      · by_cases hik : i = k
        · subst hik; rw [hg_symm j i, ← sq, hsq i j]
        · exact hm2 i j k hij hjk hik
  have hcyc : ∀ m : Fin 3, g (cyclicNext m).castSucc (cyclicPrev m).castSucc =
      (b (cyclicNext m) * g (cyclicNext m).castSucc (cyclicNext m).castSucc +
        b (cyclicPrev m) * g (cyclicPrev m).castSucc (cyclicPrev m).castSucc - a m) /
        (2 * d m) :=
    evalGMat_off_cyclic hd hsl
  have hthree : ∀ m : Fin 3,
      g m.castSucc 3 = (g 3 3 + b m * g m.castSucc m.castSucc - c m) / 2 :=
    evalGMat_off_three hsl
  have hex_pos : ∃ j₀ : Fin 4, 0 < g j₀ j₀ := by
    by_contra hall; push Not at hall
    have hg0 : ∀ i : Fin 4, g i i = 0 := fun i ↦ le_antisymm (hall i) (hg_nn i)
    have hgoff : ∀ i j : Fin 4, g i j = 0 := fun i j ↦ by
      have := hsq i j; rw [hg0 i, zero_mul] at this; exact sq_eq_zero_iff.mp this.symm
    have ha0 : a = 0 := funext fun m ↦ by
      have hm := hcyc m
      rw [hgoff, hg0, hg0, mul_zero, mul_zero, zero_add, zero_sub] at hm
      have hdiv : -a m / (2 * d m) = 0 := hm.symm
      rw [div_eq_zero_iff] at hdiv
      rcases hdiv with hneg | hm2'
      · exact neg_eq_zero.mp hneg
      · exact absurd hm2' (mul_ne_zero (by norm_num) (hd m))
    have hc0 : c = 0 := funext fun m ↦ by
      have hm := hthree m
      rw [hgoff, hg0, hg0, mul_zero, add_zero, zero_sub] at hm
      change c m = 0; linarith
    have hsl0 := hsl 0; change evalLinearSlope 0 a c b d ≠ 0 at hsl0
    rw [ha0, hc0, evalLinearSlope_zero_ac] at hsl0; exact hsl0 rfl
  obtain ⟨j₀, hj0_pos⟩ := hex_pos
  let r : ℝ := Real.sqrt (g j₀ j₀)
  have hr_sq : r ^ 2 = g j₀ j₀ := Real.sq_sqrt hj0_pos.le
  let z : Fin 4 → ℝ := fun i ↦ g i j₀ / r
  have hz_mul : ∀ i k : Fin 4, z i * z k = g i k := by
    intro i k
    dsimp only [z]
    rw [div_mul_div_comm, hg_symm k j₀, hminor i j₀ k, ← sq, hr_sq,
      mul_div_cancel_right₀ _ hj0_pos.ne']
  have hinc : SatisfiesIncidence a c b d z := by
    rw [satisfiesIncidence_def]
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · have hm := hcyc m
      rw [← hz_mul (cyclicNext m).castSucc (cyclicPrev m).castSucc,
        ← hz_mul (cyclicNext m).castSucc (cyclicNext m).castSucc,
        ← hz_mul (cyclicPrev m).castSucc (cyclicPrev m).castSucc] at hm
      have hm2' : 2 * d m ≠ 0 := mul_ne_zero (by norm_num) (hd m)
      rw [eq_div_iff hm2'] at hm; linarith
    · have hm := hthree m
      rw [← hz_mul m.castSucc 3, ← hz_mul 3 3, ← hz_mul m.castSucc m.castSucc] at hm
      linarith
  refine ⟨z, hinc, hz_mul, fun i ↦ ?_⟩
  have hzi : z i ^ 2 = g i i := by rw [sq, hz_mul i i]
  have hgi : g i i = -evalLinearConst i a c b d / evalLinearSlope i a c b d := by
    rw [show g i i = evalGMat a c b d i i from rfl, evalGMat_diag, evalGDiag_def,
      evalGDiagNum_def, evalGDiagDen_def]
  rw [← pow_ne_zero_iff two_ne_zero, hzi, hgi, div_ne_zero_iff, neg_ne_zero]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsl i⟩⟩

/-- Proposition `\label{prp:var-eqs}` (projective-line form):
1. **Necessity**: if `IsNonOrthogonalLines L` and there exists a rigid transformation `T` mapping
   each `P i` to a nonzero point on `(L i).submodule`, then `SatisfiesVarietyConstraints` holds.
2. **Generic completeness**: if `IsNonOrthogonalLines L`, `∀ m, linesD L m ≠ 0`,
   `∀ i, evalLinearSlope i ≠ 0`, and `SatisfiesVarietyConstraints` holds, then there exists a rigid
   transformation `T : Euc3 ≃ᵃⁱ[ℝ] Euc3` with `∀ i, T (P i) ∈ (L i).submodule` (and if in
   addition `∀ i, evalLinearConst i ≠ 0`, then `∀ i, T (P i) ≠ 0`). -/
theorem prp_var_eqs_lines (P : Fin 4 → Euc3) (L : Fin 4 → ℙ ℝ Euc3)
    (hno : IsNonOrthogonalLines L) :
    ((∃ T : Euc3 ≃ᵃⁱ[ℝ] Euc3, (∀ i : Fin 4, T (P i) ≠ 0) ∧
        (∀ i : Fin 4, T (P i) ∈ (L i).submodule)) →
      SatisfiesVarietyConstraints (ptsA P) (ptsC P) (linesB L) (linesD L)) ∧
    ((∀ m : Fin 3, linesD L m ≠ 0) →
      (∀ i : Fin 4, evalLinearSlope i (ptsA P) (ptsC P) (linesB L) (linesD L) ≠ 0) →
      SatisfiesVarietyConstraints (ptsA P) (ptsC P) (linesB L) (linesD L) →
      ∃ T : Euc3 ≃ᵃⁱ[ℝ] Euc3,
        (∀ i : Fin 4, T (P i) ∈ (L i).submodule) ∧
        ((∀ i : Fin 4, evalLinearConst i (ptsA P) (ptsC P) (linesB L) (linesD L) ≠ 0) →
          ∀ i : Fin 4, T (P i) ≠ 0)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨T, hTne, hTmem⟩
    obtain ⟨z, _, hinc⟩ := exists_depths_satisfiesIncidence P L hno T hTne hTmem
    exact satisfiesVarietyConstraints_of_satisfiesIncidence hinc
  · intro hd hsl hcon
    obtain ⟨z, hinc, _, hnz⟩ := exists_depths_of_varietyConstraints P L hno hd hsl hcon
    obtain ⟨R, hR3⟩ := exists_linearIsometryEquiv_mapLine_eq_opticalAxis (L 3)
    let p : Fin 4 → Euc3 := fun i ↦ rotatedCanvasPoint R (L i)
    have hdist : ∀ i j : Fin 4,
        dist (P i) (P j) ^ 2 = dist (z i • p i) (z j • p j) ^ 2 := by
      intro i j
      rw [dist_eq_norm, dist_eq_norm]
      exact (satisfiesIncidence_iff_rotated_dist_sq_eq P L hno R hR3 z).mp hinc i j
    obtain ⟨T₀, hT₀⟩ := tetrahedron_determined_up_to_rigid_of_dist_sq_eq P (fun i ↦ z i • p i) hdist
    let T : Euc3 ≃ᵃⁱ[ℝ] Euc3 := T₀.trans R.symm.toAffineIsometryEquiv
    have hT_eq : ∀ i : Fin 4, T (P i) = R.symm (z i • p i) := fun i ↦ by
      change R.symm (T₀ (P i)) = R.symm (z i • p i); rw [hT₀ i]
    refine ⟨T, fun i ↦ ?_, fun hconst i h0 ↦ ?_⟩
    · rw [hT_eq i, map_smul]
      have hp_mk := (rotatedCanvasPoint_spec hR3 (hno i)).2
      have hp_mem : p i ∈ (mapLine R (L i)).submodule := by
        rw [← hp_mk, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self (p i)
      have hsub : R.symm (p i) ∈ (L i).submodule := by
        rw [← (L i).mk_rep, mapLine_mk, Projectivization.submodule_mk,
          Submodule.mem_span_singleton] at hp_mem
        rcases hp_mem with ⟨c0, hc0⟩
        have hsym : R.symm (p i) = c0 • (L i).rep := by
          rw [← hc0, map_smul, LinearIsometryEquiv.symm_apply_apply]
        rw [hsym, (L i).submodule_eq, Submodule.mem_span_singleton]
        exact ⟨c0, rfl⟩
      exact Submodule.smul_mem (L i).submodule (z i) hsub
    · have hp_ne : p i ≠ 0 := (rotatedCanvasPoint_spec hR3 (hno i)).1.ne_zero
      rw [hT_eq i, EmbeddingLike.map_eq_zero_iff, smul_eq_zero] at h0
      exact h0.elim ((hnz i).mpr (hconst i)) hp_ne

/-- Proposition `\label{prp:var-eqs}` (`z = 1` canvas-point form):
1. **Necessity**: if `pOrig` lies on `z = 1` with `⟪pOrig i, pOrig 3⟫ ≠ 0` and
   `T (P i) = zOrig i • pOrig i` with `zOrig i ≠ 0`, then `SatisfiesVarietyConstraints` holds.
2. **Generic completeness**: if `∀ m, canvasD pOrig m ≠ 0`, `∀ i, evalLinearSlope i ≠ 0`, and
   `SatisfiesVarietyConstraints` holds, then there exist `T : Euc3 ≃ᵃⁱ[ℝ] Euc3` and
   `zOrig : Fin 4 → ℝ` such that `T (P i) = zOrig i • pOrig i` for all `i` (with `zOrig i ≠ 0`
   and `T (P i) ≠ 0` whenever `evalLinearConst i ≠ 0`). -/
theorem prp_var_eqs_canvas (P pOrig : Fin 4 → Euc3) (hpOrig : ∀ i : Fin 4, IsOnCanvas (pOrig i))
    (hno : ∀ i : Fin 4, ⟪pOrig i, pOrig 3⟫ ≠ 0) :
    ((∃ (T : Euc3 ≃ᵃⁱ[ℝ] Euc3) (zOrig : Fin 4 → ℝ),
        (∀ i : Fin 4, zOrig i ≠ 0) ∧ (∀ i : Fin 4, T (P i) = zOrig i • pOrig i)) →
      SatisfiesVarietyConstraints (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig)) ∧
    ((∀ m : Fin 3, canvasD pOrig m ≠ 0) →
      (∀ i : Fin 4, evalLinearSlope i (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) ≠ 0) →
      SatisfiesVarietyConstraints (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) →
      ∃ (T : Euc3 ≃ᵃⁱ[ℝ] Euc3) (zOrig : Fin 4 → ℝ),
        (∀ i : Fin 4, T (P i) = zOrig i • pOrig i) ∧
        ((∀ i : Fin 4,
            evalLinearConst i (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) ≠ 0) →
          ∀ i : Fin 4, zOrig i ≠ 0 ∧ T (P i) ≠ 0)) := by
  let L : Fin 4 → ℙ ℝ Euc3 := fun i ↦ Projectivization.mk ℝ (pOrig i) (hpOrig i).ne_zero
  have hnoL : IsNonOrthogonalLines L := fun i ↦
    (nonOrthogonalLine_mk_iff (hpOrig i).ne_zero (hpOrig 3).ne_zero).mpr (hno i)
  have hb : linesB L = canvasB pOrig :=
    funext fun m ↦ (canvasB_eq_linesB pOrig (fun k ↦ (hpOrig k).ne_zero) m).symm
  have hd_eq : linesD L = canvasD pOrig :=
    funext fun m ↦ (canvasD_eq_linesD pOrig (fun k ↦ (hpOrig k).ne_zero) m).symm
  have hvar := prp_var_eqs_lines P L hnoL
  rw [hb, hd_eq] at hvar
  refine ⟨?_, ?_⟩
  · rintro ⟨T, zOrig, hzOrig, hT⟩
    refine hvar.1 ⟨T, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hT i]; exact smul_ne_zero (hzOrig i) (hpOrig i).ne_zero
    · rw [hT i, Projectivization.submodule_mk, Submodule.mem_span_singleton]; exact ⟨zOrig i, rfl⟩
  · intro hd hsl hcon
    obtain ⟨T, hTmem, hTne⟩ := hvar.2 hd hsl hcon
    choose zOrig hzOrig using fun i ↦ by
      have hi := hTmem i
      dsimp only [L] at hi
      rwa [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hi
    refine ⟨T, zOrig, fun i ↦ (hzOrig i).symm, fun hconst i ↦ ?_⟩
    have hne := hTne hconst i
    refine ⟨fun hz0 ↦ hne ?_, hne⟩
    rw [← hzOrig i, hz0, zero_smul]

/-! ### 3. Joint instantiation on Example `\label{ex:example}` -/

/-- Joint verification of Proposition `\label{prp:var-eqs}` and all nonvanishing hypotheses on
`(exampleP3D, examplePCanvas)` from Example `\label{ex:example}`. -/
theorem example_satisfiesVarietyConstraints :
    (∀ m : Fin 3, canvasD examplePCanvas m ≠ 0) ∧
    (∀ i : Fin 4, evalLinearSlope i (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas) ≠ 0) ∧
    (∀ i : Fin 4, evalLinearConst i (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas) ≠ 0) ∧
    SatisfiesVarietyConstraints (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas) ∧
    (∀ i j : Fin 4, evalGMat (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas) i j = exampleZ i * exampleZ j) ∧
    (∃ (T : Euc3 ≃ᵃⁱ[ℝ] Euc3) (zOrig : Fin 4 → ℝ),
      (∀ i : Fin 4, T (exampleP3D i) = zOrig i • examplePCanvas i) ∧
      (∀ i : Fin 4, zOrig i ≠ 0 ∧ T (exampleP3D i) ≠ 0)) := by
  have hd : ∀ m : Fin 3, canvasD examplePCanvas m ≠ 0 := fun m ↦ by
    rw [canvasD_examplePCanvas, exD_def]; fin_cases m <;> norm_num
  have hsl : ∀ i : Fin 4, evalLinearSlope i (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas) ≠ 0 := fun i ↦ by
    rw [ptsA_exampleP3D, ptsC_exampleP3D, canvasB_examplePCanvas, canvasD_examplePCanvas]
    have heq : evalLinearSlope i (fun k ↦ (exA k : ℝ)) (fun k ↦ (exC k : ℝ))
          (fun k ↦ (exB k : ℝ)) (fun k ↦ (exD k : ℝ)) =
        ((evalLinearSlope i exA exC exB exD : ℚ) : ℝ) :=
      (map_evalLinearSlope (Rat.castHom ℝ) i exA exC exB exD).symm
    rw [heq]
    exact (Rat.cast_ne_zero (α := ℝ)).mpr (evalLinearSlope_ex_ne_zero i)
  have hconst : ∀ i : Fin 4, evalLinearConst i (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas) ≠ 0 := fun i ↦ by
    rw [ptsA_exampleP3D, ptsC_exampleP3D, canvasB_examplePCanvas, canvasD_examplePCanvas]
    have heq : evalLinearConst i (fun k ↦ (exA k : ℝ)) (fun k ↦ (exC k : ℝ))
          (fun k ↦ (exB k : ℝ)) (fun k ↦ (exD k : ℝ)) =
        ((evalLinearConst i exA exC exB exD : ℚ) : ℝ) :=
      (map_evalLinearConst (Rat.castHom ℝ) i exA exC exB exD).symm
    rw [heq]
    exact (Rat.cast_ne_zero (α := ℝ)).mpr (evalLinearConst_ex_ne_zero i)
  have hcon := satisfiesVarietyConstraints_of_satisfiesIncidence exampleZ_satisfiesIncidence
  have hg := evalGMat_eq_mul_of_satisfiesIncidence hd hsl exampleZ_satisfiesIncidence
  obtain ⟨T, zOrig, hT, hnz⟩ := (prp_var_eqs_canvas exampleP3D examplePCanvas
    examplePCanvas_isOnCanvas examplePCanvas_inner_three_ne_zero).2 hd hsl hcon
  exact ⟨hd, hsl, hconst, hcon, hg, T, zOrig, hT, hnz hconst⟩

/-- Joint verification of Corollary `\label{cor:algorithm-works}` (`algorithm_recovers_depths`) on
`(exampleP3D, examplePCanvas)`: all hypotheses hold simultaneously and the unique zero-error
minimizer in `candidateDepthTuplesFinset` equals `exampleZ`, recovering `exampleZOrig`. -/
theorem example_algorithm_recovers_depths :
    let a := ptsA exampleP3D
    let c := ptsC exampleP3D
    let b := canvasB examplePCanvas
    let d := canvasD examplePCanvas
    let cand := candidateDepthTuplesFinset exampleP3D examplePCanvas
    cand.card ≤ 16 ∧
      exampleZ ∈ cand ∧
      incidenceError a c b d exampleZ = 0 ∧
      (∀ w ∈ cand, w ≠ exampleZ → 0 < incidenceError a c b d w) ∧
      (∀ i : Fin 4, originalCanvasDepth examplePCanvas exampleZ i = exampleZOrig i) ∧
      (∀ i : Fin 4, 0 < exampleZOrig i) := by
  obtain ⟨T, hT, hfront⟩ := example_exists_rigid_transform
  have hTmem : ∀ i : Fin 4, ∃ lam : ℝ, T (exampleP3D i) = lam • examplePCanvas i :=
    fun i ↦ ⟨exampleZOrig i, hT i⟩
  obtain ⟨_, hsl, _, _, _, _⟩ := example_satisfiesVarietyConstraints
  obtain ⟨hcard, zbar, hzbar_mem, hz_err, hz_uniq, _, hzbar_T, _⟩ :=
    algorithm_recovers_depths exampleP3D examplePCanvas examplePCanvas_isOnCanvas
      examplePCanvas_inner_three_ne_zero T hTmem hfront hsl
  have hinc_zbar : SatisfiesIncidence (ptsA exampleP3D) (ptsC exampleP3D)
      (canvasB examplePCanvas) (canvasD examplePCanvas) zbar :=
    (incidenceError_eq_zero_iff _ _ _ _ zbar).mp hz_err
  have hzbar_sq : ∀ i : Fin 4, zbar i ^ 2 = exampleZ i ^ 2 :=
    sq_eq_of_satisfiesIncidence hsl hinc_zbar exampleZ_satisfiesIncidence
  have hzbar_eq : zbar = exampleZ := by
    funext i
    rw [mem_candidateDepthTuplesFinset_iff] at hzbar_mem
    rcases hzbar_mem with ⟨α, hα, hfun⟩
    have hz_def : zbar i = signedDepth examplePCanvas i (α i) := congrFun hfun i
    have hα_nn : 0 ≤ α i := (nonneg_and_eval_eq_zero_of_mem_candidateDepthSqFinset (hα i)).1
    have hα_eq : α i = exampleZ i ^ 2 := by
      have := hzbar_sq i; rw [hz_def, signedDepth_sq _ _ hα_nn] at this; exact this
    rw [hz_def, hα_eq]
    have hsign_pos : 0 < ⟪examplePCanvas i, examplePCanvas 3⟫ * exampleZ i := by
      have hdot : 0 < ⟪examplePCanvas i, examplePCanvas 3⟫ := by
        have hcomp : ⟪examplePCanvas i, examplePCanvas 3⟫ =
            examplePCanvas i 0 * examplePCanvas 3 0 +
            examplePCanvas i 1 * examplePCanvas 3 1 +
            examplePCanvas i 2 * examplePCanvas 3 2 := by
          rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
        rw [hcomp, examplePCanvas_def]; fin_cases i <;> norm_num
      exact mul_pos hdot (exampleZ_pos i)
    exact signedDepth_of_mul_pos hsign_pos
  subst hzbar_eq
  exact ⟨hcard, hzbar_mem, hz_err, hz_uniq, originalCanvasDepth_examplePCanvas, exampleZOrig_pos⟩

end Papers.arxiv_2501_13058
