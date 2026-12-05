module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tarek Emmrich and Stefan Kunis, "Real and
   finite field versions of Chebotarev's theorem", arXiv:2506.02947 (version dated 2025-09-30),
   https://arxiv.org/abs/2506.02947. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.PartialSchur
public import Mathlib.RingTheory.RootsOfUnity.Complex

import PaperLib.Analysis.Fourier.PrimeUncertainty
import PaperLib.Combinatorics.SymmetricFunction.HookContent
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import TauCeti.RepresentationTheory.ClassicalGroups.HookContent

/-!
# Fourier Matrices, Generalized Vandermonde Matrices, Schur Polynomials, and Chebotarëv's Theorem

This module formalizes the Section 1 setup and Section 2 prerequisites of Tarek Emmrich and
Stefan Kunis, *Real and finite field versions of Chebotarëv's theorem* (`arXiv:2506.02947`,
version dated 2025-09-30):

1. **Fourier matrices**: the `n × n` matrix `fourierMatrix n ω = (ω ^ (j * m))_{j, m < n}` over
   any commutative ring `R`, together with its defining equations, entrywise homomorphism map, and
   transpose symmetry.
2. **Generalized Vandermonde matrices & Schur polynomials**: the column-indexed generalized
   Vandermonde matrix `genVandermondeCols a x = (x j ^ a i)_{i, j}`, the Schur polynomial
   `schurOfOrderEmb R a` attached to `a : Fin k ↪o Fin n` via `YoungDiagram.ofOrderEmb a`, its
   symmetry and homogeneity, and the cleared-denominator bialternant identity
   `det (V_a(x)) = det (V(x)) * s_a(x)`.
3. **All-ones Schur evaluation**: nonnegativity of the rational coefficients of
   `schurOfOrderEmb ℚ a`, integrality over `ℤ`, the cleared-denominator product identities
   `(∏_{i < j} (j - i)) * s_a(1, …, 1) = ∏_{i < j} (a_j - a_i)` over `ℤ` and `ℕ`, the rational
   quotient formula `s_a(1, …, 1) = (∏_{i < j} (a_j - a_i)) / ∏_{i < j} (j - i)`, strict
   positivity of `s_a(1, …, 1)`, and prime non-divisibility `¬ (p : ℤ) ∣ s_a(1, …, 1)` for
   `a : Fin k ↪o Fin p`.
4. **Univariate substitution and commuting diagram**: the `R`-algebra homomorphism
   `substPowAlgHom R b : R[x₀, …, x_{k-1}] →ₐ[R] R[X]` mapping `X l ↦ X ^ b l`, its evaluation
   and fixed-point property at `1`, the commuting evaluation diagram for `schurOfOrderEmb ℚ a`, and
   the factorization of any Fourier minor `(fourierMatrix n ω).submatrix a b` into a Vandermonde
   determinant times `(substPowAlgHom R (fun j ↦ (b j : ℕ)) (schurOfOrderEmb R a)).eval ω`.
5. **Chebotarëv's theorem on roots of unity**: the Evans–Isaacs proof via `substPowAlgHom`,
   `Polynomial.cyclotomic p ℤ`, evaluation at `1`, and sorting permutations `Tuple.sort` for all
   injective index tuples `a, b : Fin k → Fin p`, specialization to the complex Fourier matrix,
   bridges to `IsPrimitiveRoot.det_pow_mul_ne_zero`, and concrete sharpness witnesses for `p = 3`
   and composite `n = 4`.

## Main declarations

* `Papers.arxiv_2506_02947.fourierMatrix`,
  `Papers.arxiv_2506_02947.fourierMatrix_def`,
  `Papers.arxiv_2506_02947.fourierMatrix_apply`,
  `Papers.arxiv_2506_02947.fourierMatrix_map`,
  `Papers.arxiv_2506_02947.fourierMatrix_transpose`,
  `Papers.arxiv_2506_02947.submatrix_fourierMatrix_eq_of_pow_mul`.
* `Papers.arxiv_2506_02947.genVandermondeCols`,
  `Papers.arxiv_2506_02947.genVandermondeCols_def`,
  `Papers.arxiv_2506_02947.genVandermondeCols_apply`,
  `Papers.arxiv_2506_02947.genVandermondeCols_transpose`,
  `Papers.arxiv_2506_02947.genVandermondeCols_map`,
  `Papers.arxiv_2506_02947.submatrix_genVandermondeCols_id`,
  `Papers.arxiv_2506_02947.submatrix_fourierMatrix_eq_genVandermondeCols`,
  `Papers.arxiv_2506_02947.det_genVandermondeCols_eq_vandermonde_mul_schur`.
* `Papers.arxiv_2506_02947.schurOfOrderEmb`,
  `Papers.arxiv_2506_02947.schurOfOrderEmb_def`,
  `Papers.arxiv_2506_02947.map_schurOfOrderEmb`,
  `Papers.arxiv_2506_02947.schurOfOrderEmb_isSymmetric`,
  `Papers.arxiv_2506_02947.isHomogeneous_schurOfOrderEmb`,
  `Papers.arxiv_2506_02947.eval_smul_schurOfOrderEmb`,
  `Papers.arxiv_2506_02947.coeff_schurOfOrderEmb`,
  `Papers.arxiv_2506_02947.schurOfOrderEmb_coeff_nonneg`,
  `Papers.arxiv_2506_02947.schurOfOrderEmb_coeff_int_eq_nat`,
  `Papers.arxiv_2506_02947.prod_sub_mul_eval_one_schurOfOrderEmb_int`,
  `Papers.arxiv_2506_02947.prod_sub_mul_eval_one_schurOfOrderEmb_nat`,
  `Papers.arxiv_2506_02947.eval_one_schurOfOrderEmb_int_eq_ediv`,
  `Papers.arxiv_2506_02947.eval_one_schurOfOrderEmb_rat`,
  `Papers.arxiv_2506_02947.eval_one_schurOfOrderEmb_pos`,
  `Papers.arxiv_2506_02947.not_prime_dvd_eval_one_schurOfOrderEmb_int`.
* `Papers.arxiv_2506_02947.substPowAlgHom`,
  `Papers.arxiv_2506_02947.substPowAlgHom_def`,
  `Papers.arxiv_2506_02947.substPowAlgHom_X`,
  `Papers.arxiv_2506_02947.substPowAlgHom_monomial`,
  `Papers.arxiv_2506_02947.map_substPowAlgHom`,
  `Papers.arxiv_2506_02947.eval_substPowAlgHom`,
  `Papers.arxiv_2506_02947.eval_one_substPowAlgHom`,
  `Papers.arxiv_2506_02947.eval_one_substPowAlgHom_schurOfOrderEmb_rat`,
  `Papers.arxiv_2506_02947.det_submatrix_fourierMatrix_eq_vandermonde_mul_eval`.
* `Papers.arxiv_2506_02947.det_submatrix_fourierMatrix_ne_zero_of_evansIsaacs`,
  `Papers.arxiv_2506_02947.chebotarev_complex_fourierMatrix`,
  `Papers.arxiv_2506_02947.chebotarev_complex_fourierMatrix_orderEmb`,
  `Papers.arxiv_2506_02947.det_pow_mul_ne_zero_of_evansIsaacs`,
  `Papers.arxiv_2506_02947.det_submatrix_fourierMatrix_nat_ne_zero_of_primeUncertainty`.
* `Papers.arxiv_2506_02947.witness_chebotarev_three_minor`,
  `Papers.arxiv_2506_02947.witness_fourierMatrix_four_vanishing_minor`,
  `Papers.arxiv_2506_02947.witness_fourierMatrix_three_nonprimitive_vanishing`.

## Source correspondence

Source file: `main.tex` (`arXiv:2506.02947`, version 2025-09-30):

* Section 1 (`lines 204–216`, Fourier matrix `F_p`):
  `Papers.arxiv_2506_02947.fourierMatrix`,
  `Papers.arxiv_2506_02947.fourierMatrix_def`,
  `Papers.arxiv_2506_02947.fourierMatrix_apply`,
  `Papers.arxiv_2506_02947.fourierMatrix_map`,
  `Papers.arxiv_2506_02947.fourierMatrix_transpose`.
* Section 1 (`\label{Chebotarev}`, `lines 219–223`) and Section 2 proof (`lines 310–338`):
  `Papers.arxiv_2506_02947.det_submatrix_fourierMatrix_ne_zero_of_evansIsaacs`,
  `Papers.arxiv_2506_02947.chebotarev_complex_fourierMatrix`,
  `Papers.arxiv_2506_02947.chebotarev_complex_fourierMatrix_orderEmb`.
* Section 2 (`\eqref{eq:V}`, `lines 282–293`):
  `Papers.arxiv_2506_02947.genVandermondeCols`,
  `Papers.arxiv_2506_02947.genVandermondeCols_def`,
  `Papers.arxiv_2506_02947.genVandermondeCols_apply`,
  `Papers.arxiv_2506_02947.genVandermondeCols_transpose`,
  `Papers.arxiv_2506_02947.genVandermondeCols_map`,
  `Papers.arxiv_2506_02947.submatrix_genVandermondeCols_id`,
  `Papers.arxiv_2506_02947.det_genVandermondeCols_eq_vandermonde_mul_schur`.
* Section 2 (`s_A` and `\label{Schurevaluation}`, `lines 296–306`):
  `Papers.arxiv_2506_02947.schurOfOrderEmb`,
  `Papers.arxiv_2506_02947.schurOfOrderEmb_coeff_nonneg`,
  `Papers.arxiv_2506_02947.prod_sub_mul_eval_one_schurOfOrderEmb_int`,
  `Papers.arxiv_2506_02947.prod_sub_mul_eval_one_schurOfOrderEmb_nat`,
  `Papers.arxiv_2506_02947.eval_one_schurOfOrderEmb_int_eq_ediv`,
  `Papers.arxiv_2506_02947.eval_one_schurOfOrderEmb_rat`,
  `Papers.arxiv_2506_02947.eval_one_schurOfOrderEmb_pos`,
  `Papers.arxiv_2506_02947.not_prime_dvd_eval_one_schurOfOrderEmb_int`.
* Section 2 (`α_B` and Figure `\label{CommutingSchurDiagramm}`, `lines 322–353`):
  `Papers.arxiv_2506_02947.substPowAlgHom`,
  `Papers.arxiv_2506_02947.eval_substPowAlgHom`,
  `Papers.arxiv_2506_02947.eval_one_substPowAlgHom`,
  `Papers.arxiv_2506_02947.eval_one_substPowAlgHom_schurOfOrderEmb_rat`,
  `Papers.arxiv_2506_02947.det_submatrix_fourierMatrix_eq_vandermonde_mul_eval`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_02947

open scoped Matrix

/-! ### 1. Fourier matrices -/

/-- The `n × n` discrete Fourier matrix `(ω ^ (j * m))_{j, m < n}` over a commutative ring `R`,
with rows and columns indexed by `Fin n`. -/
def fourierMatrix (n : ℕ) {R : Type*} [CommRing R] (ω : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j m ↦ ω ^ (j.1 * m.1)

/-- Definitional expansion of `Papers.arxiv_2506_02947.fourierMatrix`. -/
theorem fourierMatrix_def (n : ℕ) {R : Type*} [CommRing R] (ω : R) :
    fourierMatrix n ω = Matrix.of fun j m ↦ ω ^ (j.1 * m.1) :=
  (rfl)

@[simp, grind =]
theorem fourierMatrix_apply (n : ℕ) {R : Type*} [CommRing R] (ω : R) (j m : Fin n) :
    fourierMatrix n ω j m = ω ^ (j.1 * m.1) :=
  (rfl)

/-- Mapping the entries of `fourierMatrix n ω` along a ring homomorphism `f : R →+* S` yields
`fourierMatrix n (f ω)`. -/
theorem fourierMatrix_map (n : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (ω : R) :
    (fourierMatrix n ω).map f = fourierMatrix n (f ω) := by
  ext j m
  simp

/-- The Fourier matrix `fourierMatrix n ω` is symmetric. -/
theorem fourierMatrix_transpose (n : ℕ) {R : Type*} [CommRing R] (ω : R) :
    (fourierMatrix n ω)ᵀ = fourierMatrix n ω := by
  ext j m
  simp [Nat.mul_comm]

/-- Any square submatrix `(fourierMatrix n ω).submatrix a b` has `(i, j)` entry
`ω ^ ((a i : ℕ) * (b j : ℕ))`. -/
theorem submatrix_fourierMatrix_eq_of_pow_mul (n : ℕ) {R : Type*} [CommRing R] (ω : R) {k : ℕ}
    (a b : Fin k → Fin n) :
    (fourierMatrix n ω).submatrix a b = Matrix.of fun i j ↦ ω ^ ((a i : ℕ) * (b j : ℕ)) := by
  ext i j
  simp

/-! ### 2. Generalized Vandermonde matrices and Schur polynomials -/

/-- The generalized Vandermonde matrix `V_a(x)` with `(i, j)` entry `x j ^ (a i : ℕ)`, whose rows
are indexed by exponents `a : Fin k → Fin n` and columns by nodes `x : Fin k → R`. -/
def genVandermondeCols {k n : ℕ} {R : Type*} [CommRing R] (a : Fin k → Fin n) (x : Fin k → R) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j ↦ x j ^ (a i : ℕ)

/-- Definitional expansion of `Papers.arxiv_2506_02947.genVandermondeCols`. -/
theorem genVandermondeCols_def {k n : ℕ} {R : Type*} [CommRing R] (a : Fin k → Fin n)
    (x : Fin k → R) :
    genVandermondeCols a x = Matrix.of fun i j ↦ x j ^ (a i : ℕ) :=
  (rfl)

@[simp, grind =]
theorem genVandermondeCols_apply {k n : ℕ} {R : Type*} [CommRing R] (a : Fin k → Fin n)
    (x : Fin k → R) (i j : Fin k) :
    genVandermondeCols a x i j = x j ^ (a i : ℕ) :=
  (rfl)

/-- Transposing `genVandermondeCols a x` swaps rows and columns, yielding
`Matrix.of fun i j ↦ x i ^ (a j : ℕ)`. -/
theorem genVandermondeCols_transpose {k n : ℕ} {R : Type*} [CommRing R] (a : Fin k → Fin n)
    (x : Fin k → R) :
    (genVandermondeCols a x)ᵀ = Matrix.of fun i j ↦ x i ^ (a j : ℕ) := by
  ext i j
  simp

/-- Mapping `genVandermondeCols a x` along a ring homomorphism `f : R →+* S` gives
`genVandermondeCols a (fun j ↦ f (x j))`. -/
theorem genVandermondeCols_map {k n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : Fin k → Fin n) (x : Fin k → R) :
    (genVandermondeCols a x).map f = genVandermondeCols a (fun j ↦ f (x j)) := by
  ext i j
  simp

/-- Restricting the full `n × n` Vandermonde matrix `(x j ^ i)_{i, j < n}` to rows `a` and the
first `k` columns yields `genVandermondeCols a (fun j ↦ x (Fin.castLE hkn j))`. -/
theorem submatrix_genVandermondeCols_id {k n : ℕ} {R : Type*} [CommRing R] (hkn : k ≤ n)
    (a : Fin k → Fin n) (x : Fin n → R) :
    (genVandermondeCols (id : Fin n → Fin n) x).submatrix a (Fin.castLE hkn) =
      genVandermondeCols a (fun j ↦ x (Fin.castLE hkn j)) := by
  ext i j
  simp

/-- Every square submatrix `(fourierMatrix n ω).submatrix a b` equals
`genVandermondeCols a (fun j ↦ ω ^ (b j : ℕ))`. -/
theorem submatrix_fourierMatrix_eq_genVandermondeCols (n : ℕ) {R : Type*} [CommRing R] (ω : R)
    {k : ℕ} (a b : Fin k → Fin n) :
    (fourierMatrix n ω).submatrix a b = genVandermondeCols a (fun j ↦ ω ^ (b j : ℕ)) := by
  ext i j
  simp only [Matrix.submatrix_apply, fourierMatrix_apply, genVandermondeCols_apply]
  rw [Nat.mul_comm, pow_mul]

/-- The Schur polynomial `s_a` in `k` variables associated to a strictly increasing exponent
sequence `a : Fin k ↪o Fin n`, defined as
`TauCeti.diagramSchurPoly k R (YoungDiagram.ofOrderEmb a)`. -/
noncomputable def schurOfOrderEmb (R : Type*) [CommSemiring R] {k n : ℕ} (a : Fin k ↪o Fin n) :
    MvPolynomial (Fin k) R :=
  TauCeti.diagramSchurPoly k R (YoungDiagram.ofOrderEmb a)

/-- Definitional expansion of `Papers.arxiv_2506_02947.schurOfOrderEmb`. -/
theorem schurOfOrderEmb_def (R : Type*) [CommSemiring R] {k n : ℕ} (a : Fin k ↪o Fin n) :
    schurOfOrderEmb R a = TauCeti.diagramSchurPoly k R (YoungDiagram.ofOrderEmb a) :=
  (rfl)

/-- Coefficient ring homomorphisms preserve `schurOfOrderEmb`. -/
theorem map_schurOfOrderEmb {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {k n : ℕ} (a : Fin k ↪o Fin n) :
    MvPolynomial.map f (schurOfOrderEmb R a) = schurOfOrderEmb S a := by
  rw [schurOfOrderEmb_def, schurOfOrderEmb_def, TauCeti.map_diagramSchurPoly]

/-- Every Schur polynomial `schurOfOrderEmb R a` is symmetric in its `k` variables. -/
theorem schurOfOrderEmb_isSymmetric (R : Type*) [CommSemiring R] {k n : ℕ} (a : Fin k ↪o Fin n) :
    (schurOfOrderEmb R a).IsSymmetric := by
  rw [schurOfOrderEmb_def]
  exact TauCeti.isSymmetric_diagramSchurPoly k R (YoungDiagram.ofOrderEmb a)

/-- The Schur polynomial `schurOfOrderEmb R a` is homogeneous of degree
`(YoungDiagram.ofOrderEmb a).card`. -/
theorem isHomogeneous_schurOfOrderEmb (R : Type*) [CommSemiring R] {k n : ℕ}
    (a : Fin k ↪o Fin n) :
    (schurOfOrderEmb R a).IsHomogeneous (YoungDiagram.ofOrderEmb a).card := by
  rw [schurOfOrderEmb_def]
  exact TauCeti.isHomogeneous_diagramSchurPoly

/-- Scaling every variable by `c` pulls out `c ^ (YoungDiagram.ofOrderEmb a).card` from
`schurOfOrderEmb R a`. -/
theorem eval_smul_schurOfOrderEmb {R : Type*} [CommSemiring R] {k n : ℕ} (a : Fin k ↪o Fin n)
    (c : R) (x : Fin k → R) :
    MvPolynomial.eval (fun i ↦ c * x i) (schurOfOrderEmb R a) =
      c ^ (YoungDiagram.ofOrderEmb a).card * MvPolynomial.eval x (schurOfOrderEmb R a) := by
  rw [schurOfOrderEmb_def, TauCeti.eval_diagramSchurPoly, TauCeti.eval_diagramSchurPoly,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    TauCeti.BoundedSSYT.sum_weight]

/-- **Cleared-denominator bialternant identity**: for a strictly increasing exponent map
`a : Fin k ↪o Fin n` and any nodes `x : Fin k → R`,
`(genVandermondeCols a x).det` equals `(Matrix.vandermonde x).det * MvPolynomial.eval x (s_a)`. -/
theorem det_genVandermondeCols_eq_vandermonde_mul_schur {k n : ℕ} {R : Type*} [CommRing R]
    (a : Fin k ↪o Fin n) (x : Fin k → R) :
    (genVandermondeCols a x).det =
      (Matrix.vandermonde x).det * MvPolynomial.eval x (schurOfOrderEmb R a) := by
  rw [← Matrix.det_transpose, genVandermondeCols_transpose, schurOfOrderEmb_def]
  exact TauCeti.det_pow_orderEmb_eq_det_vandermonde_mul_eval_diagramSchurPoly x a

/-! ### 3. Coefficients and all-ones specialization of `schurOfOrderEmb` -/

/-- Every coefficient of `schurOfOrderEmb R a` is the image in `R` of a Kostka number. -/
theorem coeff_schurOfOrderEmb {R : Type*} [CommSemiring R] {k n : ℕ} (a : Fin k ↪o Fin n)
    (d : Fin k →₀ ℕ) :
    (schurOfOrderEmb R a).coeff d =
      (TauCeti.diagramKostkaNumber (YoungDiagram.ofOrderEmb a)
        (Finsupp.mapDomain Fin.val d) : R) := by
  rw [schurOfOrderEmb_def, TauCeti.coeff_diagramSchurPoly]

/-- Every coefficient of `schurOfOrderEmb ℚ a` is nonnegative. -/
theorem schurOfOrderEmb_coeff_nonneg {k n : ℕ} (a : Fin k ↪o Fin n) (d : Fin k →₀ ℕ) :
    0 ≤ (schurOfOrderEmb ℚ a).coeff d := by
  rw [coeff_schurOfOrderEmb]
  exact Nat.cast_nonneg _

/-- Every coefficient of `schurOfOrderEmb ℤ a` is the cast of a natural number. -/
theorem schurOfOrderEmb_coeff_int_eq_nat {k n : ℕ} (a : Fin k ↪o Fin n) (d : Fin k →₀ ℕ) :
    ∃ m : ℕ, (schurOfOrderEmb ℤ a).coeff d = m :=
  ⟨TauCeti.diagramKostkaNumber (YoungDiagram.ofOrderEmb a) (Finsupp.mapDomain Fin.val d),
    coeff_schurOfOrderEmb a d⟩

/-- Evaluating `schurOfOrderEmb R a` at `1` equals the Weyl dimension of the associated polynomial
weight `TauCeti.weightOfShape k (YoungDiagram.ofOrderEmb a)`. -/
private theorem eval_one_schurOfOrderEmb_eq_weylDimension {R : Type*} [CommSemiring R] {k n : ℕ}
    (a : Fin k ↪o Fin n) :
    MvPolynomial.eval 1 (schurOfOrderEmb R a) =
      (TauCeti.weylDimension (TauCeti.weightOfShape k (YoungDiagram.ofOrderEmb a)) : R) := by
  let μ := YoungDiagram.ofOrderEmb a
  have hμ : μ.colLen 0 ≤ k := YoungDiagram.colLen_ofOrderEmb_le a
  have h1 := TauCeti.card_boundedSSYT_mul_prod_hookLength hμ
  have h2 := TauCeti.weylDimension_weightOfShape_mul_prod_hookLength hμ
  have hhook : 0 < ∏ c ∈ μ.cells, μ.hookLength c :=
    Finset.prod_pos fun c _ ↦ μ.hookLength_pos c
  have hcard : Nat.card (TauCeti.BoundedSSYT k μ) =
      TauCeti.weylDimension (TauCeti.weightOfShape k μ) :=
    Nat.eq_of_mul_eq_mul_right hhook (h1.trans h2.symm)
  have h1' : (1 : Fin k → R) = fun _ ↦ (1 : R) := rfl
  rw [schurOfOrderEmb_def, h1', TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT, hcard]

/-- Reindexing `TauCeti.weylDimensionNumerator` for `YoungDiagram.ofOrderEmb a` gives the
Vandermonde difference product `∏_{i < j} (a_j - a_i)`. -/
private theorem weylDimensionNumerator_weightOfShape_ofOrderEmb {k n : ℕ} (a : Fin k ↪o Fin n) :
    TauCeti.weylDimensionNumerator (TauCeti.weightOfShape k (YoungDiagram.ofOrderEmb a)) =
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((a j : ℤ) - a i) := by
  let μ := YoungDiagram.ofOrderEmb a
  rw [TauCeti.weylDimensionNumerator_eq_prod_prod]
  have hbeta :
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
          ((TauCeti.weightOfShape k μ).1 i - (TauCeti.weightOfShape k μ).1 j +
            ((j : ℤ) - i)) =
        ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((a i.rev : ℤ) - a j.rev) := by
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [TauCeti.weightOfShape_apply, TauCeti.weightOfShape_apply]
    have hi := YoungDiagram.betaNumber_ofOrderEmb a i
    have hj := YoungDiagram.betaNumber_ofOrderEmb a j
    rw [YoungDiagram.betaNumber_def] at hi hj
    have hi_lt : (i : ℕ) < k := i.isLt
    have hj_lt : (j : ℕ) < k := j.isLt
    dsimp only [μ]
    omega
  rw [hbeta, Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_nbij' (fun x ↦ ⟨x.2.rev, x.1.rev⟩) (fun x ↦ ⟨x.2.rev, x.1.rev⟩)
    ?_ ?_ ?_ ?_ ?_ <;>
    simp +contextual [Finset.mem_sigma, Finset.mem_Ioi, Fin.rev_lt_rev, Fin.rev_rev]

/-- **Cleared-denominator all-ones evaluation over `ℤ`**:
`(∏_{i < j} (j - i)) * MvPolynomial.eval 1 (schurOfOrderEmb ℤ a) = ∏_{i < j} (a j - a i)`. -/
theorem prod_sub_mul_eval_one_schurOfOrderEmb_int {k n : ℕ} (a : Fin k ↪o Fin n) :
    (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((j : ℤ) - i)) *
        MvPolynomial.eval 1 (schurOfOrderEmb ℤ a) =
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((a j : ℤ) - a i) := by
  rw [TauCeti.prod_Ioi_sub_eq_superFactorial ℤ k, eval_one_schurOfOrderEmb_eq_weylDimension,
    mul_comm, TauCeti.weylDimension_mul_superFactorial,
    weylDimensionNumerator_weightOfShape_ofOrderEmb]

/-- **Cleared-denominator all-ones evaluation over `ℕ`**:
`(∏_{i < j} (j - i)) * MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) = ∏_{i < j} (a j - a i)`. -/
theorem prod_sub_mul_eval_one_schurOfOrderEmb_nat {k n : ℕ} (a : Fin k ↪o Fin n) :
    (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((j : ℕ) - i)) *
        MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) =
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((a j : ℕ) - a i) := by
  apply Nat.cast_injective (R := ℤ)
  have h := prod_sub_mul_eval_one_schurOfOrderEmb_int a
  have hcast_lhs :
      (((∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((j : ℕ) - i)) *
          MvPolynomial.eval 1 (schurOfOrderEmb ℕ a) : ℕ) : ℤ) =
        (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((j : ℤ) - i)) *
          MvPolynomial.eval 1 (schurOfOrderEmb ℤ a) := by
    rw [Nat.cast_mul, Nat.cast_prod]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      exact Nat.cast_sub (Fin.le_def.mp (Finset.mem_Ioi.mp hj).le)
    · rw [eval_one_schurOfOrderEmb_eq_weylDimension, eval_one_schurOfOrderEmb_eq_weylDimension]
      simp only [Nat.cast_id]
  have hcast_rhs :
      ((∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((a j : ℕ) - a i) : ℕ) : ℤ) =
        ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((a j : ℤ) - a i) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    exact Nat.cast_sub (Fin.le_def.mp (a.monotone (Finset.mem_Ioi.mp hj).le))
  exact hcast_lhs.trans (h.trans hcast_rhs.symm)

/-- **All-ones evaluation of `schurOfOrderEmb` over `ℚ`**:
`MvPolynomial.eval 1 (schurOfOrderEmb ℚ a) = (∏_{i < j} (a j - a i)) / ∏_{i < j} (j - i)`. -/
theorem eval_one_schurOfOrderEmb_rat {k n : ℕ} (a : Fin k ↪o Fin n) :
    MvPolynomial.eval 1 (schurOfOrderEmb ℚ a) =
      (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((a j : ℚ) - a i)) /
        ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((j : ℚ) - i) := by
  have hden : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((j : ℚ) - i)) ≠ 0 := by
    rw [TauCeti.prod_Ioi_sub_eq_superFactorial ℚ k]
    exact Nat.cast_ne_zero.mpr (Nat.superFactorial_pos (k - 1)).ne'
  refine (eq_div_iff hden).mpr ?_
  have hint := congrArg (Int.castRingHom ℚ) (prod_sub_mul_eval_one_schurOfOrderEmb_int a)
  simp only [map_mul, map_prod, map_sub, eq_intCast, Int.cast_natCast] at hint
  have hE :
      ((MvPolynomial.eval 1 (schurOfOrderEmb ℤ a) : ℤ) : ℚ) =
        MvPolynomial.eval 1 (schurOfOrderEmb ℚ a) := by
    rw [eval_one_schurOfOrderEmb_eq_weylDimension, eval_one_schurOfOrderEmb_eq_weylDimension]
    simp
  rw [hE, mul_comm] at hint
  exact hint

/-- Evaluating `schurOfOrderEmb R a` at `1` is strictly positive over every strictly ordered
commutative semiring `R`. -/
theorem eval_one_schurOfOrderEmb_pos {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {k n : ℕ} (a : Fin k ↪o Fin n) :
    0 < MvPolynomial.eval 1 (schurOfOrderEmb R a) := by
  rw [schurOfOrderEmb_def]
  exact TauCeti.eval_diagramSchurPoly_pos (YoungDiagram.colLen_ofOrderEmb_le a) fun _ ↦ zero_lt_one

/-- For every prime `p` and strictly increasing sequence `a : Fin k ↪o Fin p`, the prime `p` does
not divide `MvPolynomial.eval 1 (schurOfOrderEmb ℤ a)` in `ℤ`. -/
theorem not_prime_dvd_eval_one_schurOfOrderEmb_int {p k : ℕ} (hp : Nat.Prime p)
    (a : Fin k ↪o Fin p) :
    ¬ ((p : ℤ) ∣ MvPolynomial.eval 1 (schurOfOrderEmb ℤ a)) := by
  intro hdvd
  have hprod : (p : ℤ) ∣ ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((a j : ℤ) - a i) := by
    rw [← prod_sub_mul_eval_one_schurOfOrderEmb_int a]
    exact dvd_mul_of_dvd_right hdvd _
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [Prime.dvd_finsetProd_iff hp_prime] at hprod
  obtain ⟨i, _, hi⟩ := hprod
  rw [Prime.dvd_finsetProd_iff hp_prime] at hi
  obtain ⟨j, hj, hdvd_ij⟩ := hi
  have hij : (a i : ℕ) < (a j : ℕ) := a.strictMono (Finset.mem_Ioi.mp hj)
  have hj_lt : (a j : ℕ) < p := (a j).isLt
  have hpos : 0 < (a j : ℤ) - a i := by omega
  have hlt : (a j : ℤ) - a i < p := by omega
  have hle : (p : ℤ) ≤ (a j : ℤ) - a i := Int.le_of_dvd hpos hdvd_ij
  omega

/-- **All-ones evaluation of `schurOfOrderEmb` over `ℤ` as an exact quotient**:
`MvPolynomial.eval 1 (schurOfOrderEmb ℤ a) = (∏_{i < j} (a j - a i)) / ∏_{i < j} (j - i)`. -/
theorem eval_one_schurOfOrderEmb_int_eq_ediv {k n : ℕ} (a : Fin k ↪o Fin n) :
    MvPolynomial.eval 1 (schurOfOrderEmb ℤ a) =
      (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((a j : ℤ) - a i)) /
        ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((j : ℤ) - i) := by
  have hden : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((j : ℤ) - i)) ≠ 0 := by
    rw [TauCeti.prod_Ioi_sub_eq_superFactorial ℤ k]
    exact Nat.cast_ne_zero.mpr (Nat.superFactorial_pos (k - 1)).ne'
  rw [← prod_sub_mul_eval_one_schurOfOrderEmb_int a, Int.mul_ediv_cancel_left _ hden]

/-! ### 4. Monomial substitution `α_B` and the commuting diagram -/

/-- The univariate substitution `α_b : MvPolynomial (Fin k) R →ₐ[R] Polynomial R` sending each
variable `X l` to `Polynomial.X ^ b l`. -/
noncomputable def substPowAlgHom (R : Type*) [CommSemiring R] {k : ℕ} (b : Fin k → ℕ) :
    MvPolynomial (Fin k) R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval fun l ↦ (Polynomial.X : Polynomial R) ^ b l

/-- Definitional expansion of `Papers.arxiv_2506_02947.substPowAlgHom`. -/
theorem substPowAlgHom_def (R : Type*) [CommSemiring R] {k : ℕ} (b : Fin k → ℕ) :
    substPowAlgHom R b = MvPolynomial.aeval fun l ↦ (Polynomial.X : Polynomial R) ^ b l :=
  (rfl)

@[simp, grind =]
theorem substPowAlgHom_X (R : Type*) [CommSemiring R] {k : ℕ} (b : Fin k → ℕ) (l : Fin k) :
    substPowAlgHom R b (MvPolynomial.X l) = Polynomial.X ^ b l :=
  MvPolynomial.aeval_X _ l

/-- Applying `substPowAlgHom R b` to a monomial `c * x^d` produces
`Polynomial.monomial (∑ l, d l * b l) c`. -/
theorem substPowAlgHom_monomial (R : Type*) [CommSemiring R] {k : ℕ} (b : Fin k → ℕ)
    (d : Fin k →₀ ℕ) (c : R) :
    substPowAlgHom R b (MvPolynomial.monomial d c) =
      Polynomial.monomial (∑ l : Fin k, d l * b l) c := by
  rw [substPowAlgHom_def, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp_rw [← pow_mul, Nat.mul_comm (b _), Finset.prod_pow_eq_pow_sum,
    Polynomial.C_mul_X_pow_eq_monomial]

/-- Coefficient ring homomorphisms commute with `substPowAlgHom`. -/
theorem map_substPowAlgHom {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {k : ℕ} (b : Fin k → ℕ) (g : MvPolynomial (Fin k) R) :
    Polynomial.map f (substPowAlgHom R b g) = substPowAlgHom S b (MvPolynomial.map f g) := by
  induction g using MvPolynomial.induction_on with
  | C r =>
    simp [substPowAlgHom_def]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p l hp =>
    simp [map_mul, hp]

/-- Evaluating the univariate polynomial `substPowAlgHom R b f` at `ω : R` equals evaluating `f`
at `fun j ↦ ω ^ b j`. -/
theorem eval_substPowAlgHom {R : Type*} [CommSemiring R] {k : ℕ} (b : Fin k → ℕ)
    (f : MvPolynomial (Fin k) R) (ω : R) :
    (substPowAlgHom R b f).eval ω = MvPolynomial.eval (fun j ↦ ω ^ b j) f := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp [substPowAlgHom_def]
  | add p q hp hq =>
    simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p l hp =>
    simp [map_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hp]

/-- Evaluating `substPowAlgHom R b f` at `1` equals `MvPolynomial.eval 1 f`, because `1` is fixed
by every substitution `x_l ↦ X ^ b l`. -/
theorem eval_one_substPowAlgHom {R : Type*} [CommSemiring R] {k : ℕ} (b : Fin k → ℕ)
    (f : MvPolynomial (Fin k) R) :
    (substPowAlgHom R b f).eval 1 = MvPolynomial.eval 1 f := by
  rw [eval_substPowAlgHom]
  have h1 : (fun j : Fin k ↦ (1 : R) ^ b j) = 1 := funext fun _ ↦ one_pow _
  rw [h1]

/-- Commutativity of the Schur substitution diagram over `ℚ`: applying `substPowAlgHom ℚ b` to
`schurOfOrderEmb ℚ a` and evaluating at `X = 1` equals
`(∏_{i < j} (a j - a i)) / ∏_{i < j} (j - i)`. -/
theorem eval_one_substPowAlgHom_schurOfOrderEmb_rat {k n : ℕ} (a : Fin k ↪o Fin n)
    (b : Fin k → ℕ) :
    (substPowAlgHom ℚ b (schurOfOrderEmb ℚ a)).eval 1 =
      (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((a j : ℚ) - a i)) /
        ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((j : ℚ) - i) := by
  rw [eval_one_substPowAlgHom, eval_one_schurOfOrderEmb_rat]

/-- Factorization of a submatrix determinant of `fourierMatrix n ω` into a Vandermonde determinant
and the univariate specialization `substPowAlgHom R (fun j ↦ (b j : ℕ)) (schurOfOrderEmb R a)`
evaluated at `ω`. -/
theorem det_submatrix_fourierMatrix_eq_vandermonde_mul_eval {R : Type*} [CommRing R]
    {k n : ℕ} (ω : R) (a : Fin k ↪o Fin n) (b : Fin k → Fin n) :
    ((fourierMatrix n ω).submatrix a b).det =
      (Matrix.vandermonde (fun j ↦ ω ^ (b j : ℕ))).det *
        (substPowAlgHom R (fun j ↦ (b j : ℕ)) (schurOfOrderEmb R a)).eval ω := by
  rw [submatrix_fourierMatrix_eq_genVandermondeCols,
    det_genVandermondeCols_eq_vandermonde_mul_schur, eval_substPowAlgHom]

/-! ### 5. Chebotarëv's theorem on roots of unity -/

/-- **Chebotarëv's theorem on roots of unity** (Evans–Isaacs Schur-polynomial proof): for any
prime `p`, any primitive `p`-th root of unity `ω` in a characteristic-zero field `K`, and any
injective row and column indexings `a, b : Fin k → Fin p`, the submatrix
`(fourierMatrix p ω).submatrix a b` has nonzero determinant. -/
theorem det_submatrix_fourierMatrix_ne_zero_of_evansIsaacs {K : Type*} [Field K] [CharZero K]
    {p k : ℕ} (hp : Nat.Prime p) {ω : K} (hω : IsPrimitiveRoot ω p)
    {a b : Fin k → Fin p} (ha : Function.Injective a) (hb : Function.Injective b) :
    ((fourierMatrix p ω).submatrix a b).det ≠ 0 := by
  let σ : Equiv.Perm (Fin k) := Tuple.sort a
  have hstrict : StrictMono (a ∘ σ) :=
    (Tuple.monotone_sort a).strictMono_of_injective (ha.comp σ.injective)
  let a' : Fin k ↪o Fin p := OrderEmbedding.ofStrictMono (a ∘ σ) hstrict
  have hsub :
      (fourierMatrix p ω).submatrix a b =
        ((fourierMatrix p ω).submatrix a' b).submatrix σ.symm id := by
    ext i j
    simp [a']
  rw [hsub, Matrix.det_permute]
  have hsign : ((Equiv.Perm.sign σ.symm : ℤ) : K) ≠ 0 :=
    Int.cast_ne_zero.mpr (Units.ne_zero _)
  refine mul_ne_zero hsign ?_
  rw [det_submatrix_fourierMatrix_eq_vandermonde_mul_eval]
  have hvand : (Matrix.vandermonde (fun j ↦ ω ^ (b j : ℕ))).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    refine sub_ne_zero.mpr fun heq ↦ ?_
    have hij_ne : i ≠ j := (Finset.mem_Ioi.mp hj).ne
    have hpow_eq : (b j : ℕ) = (b i : ℕ) :=
      hω.pow_inj (b j).isLt (b i).isLt heq
    exact hij_ne (hb (Fin.ext hpow_eq)).symm
  refine mul_ne_zero hvand ?_
  intro heval_zero
  let P : Polynomial ℤ := substPowAlgHom ℤ (fun j ↦ (b j : ℕ)) (schurOfOrderEmb ℤ a')
  have hP_zero : Polynomial.aeval ω P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      show (algebraMap ℤ K) = Int.castRingHom K from rfl,
      map_substPowAlgHom, map_schurOfOrderEmb]
    exact heval_zero
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hcyc_dvd : Polynomial.cyclotomic p ℤ ∣ P := by
    rw [Polynomial.cyclotomic_eq_minpoly hω hp.pos]
    exact minpoly.isIntegrallyClosed_dvd (hω.isIntegral hp.pos) hP_zero
  have hp_dvd_P : (p : ℤ) ∣ P.eval 1 := by
    have hdvd := map_dvd (Polynomial.evalRingHom (1 : ℤ)) hcyc_dvd
    simpa [Polynomial.eval_one_cyclotomic_prime] using hdvd
  have hp_dvd_schur : (p : ℤ) ∣ MvPolynomial.eval 1 (schurOfOrderEmb ℤ a') := by
    rwa [← eval_one_substPowAlgHom (R := ℤ) (fun j ↦ (b j : ℕ)) (schurOfOrderEmb ℤ a')]
  exact not_prime_dvd_eval_one_schurOfOrderEmb_int hp a' hp_dvd_schur

/-- **Chebotarëv's theorem over `ℂ`**: for every prime `p`, every square submatrix of the complex
Fourier matrix `fourierMatrix p (Complex.exp (2 * Real.pi * Complex.I / p))` indexed by injective
tuples `a, b : Fin k → Fin p` has nonzero determinant. -/
theorem chebotarev_complex_fourierMatrix {p k : ℕ} (hp : Nat.Prime p) {a b : Fin k → Fin p}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ((fourierMatrix p (Complex.exp (2 * Real.pi * Complex.I / p))).submatrix a b).det ≠ 0 :=
  det_submatrix_fourierMatrix_ne_zero_of_evansIsaacs hp
    (Complex.isPrimitiveRoot_exp p hp.ne_zero) ha hb

/-- Strictly increasing index specialization of `chebotarev_complex_fourierMatrix` for
`a, b : Fin k ↪o Fin p`. -/
theorem chebotarev_complex_fourierMatrix_orderEmb {p k : ℕ} (hp : Nat.Prime p)
    (a b : Fin k ↪o Fin p) :
    ((fourierMatrix p (Complex.exp (2 * Real.pi * Complex.I / p))).submatrix a b).det ≠ 0 :=
  chebotarev_complex_fourierMatrix hp a.injective b.injective

/-- Bridge from the Evans–Isaacs proof (`det_submatrix_fourierMatrix_ne_zero_of_evansIsaacs`) to
the `ℕ`-indexed matrix statement of `IsPrimitiveRoot.det_pow_mul_ne_zero`. -/
theorem det_pow_mul_ne_zero_of_evansIsaacs {K : Type*} [Field K] [CharZero K] {p k : ℕ}
    (hp : Nat.Prime p) {ω : K} (hω : IsPrimitiveRoot ω p) {a b : Fin k → ℕ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (ha_lt : ∀ i, a i < p) (hb_lt : ∀ j, b j < p) :
    (Matrix.of fun i j ↦ ω ^ (a i * b j)).det ≠ 0 := by
  let a' : Fin k → Fin p := fun i ↦ ⟨a i, ha_lt i⟩
  let b' : Fin k → Fin p := fun j ↦ ⟨b j, hb_lt j⟩
  have ha' : Function.Injective a' := fun i j h ↦ ha (congrArg Fin.val h)
  have hb' : Function.Injective b' := fun i j h ↦ hb (congrArg Fin.val h)
  rw [show (Matrix.of fun i j ↦ ω ^ (a i * b j)) = (fourierMatrix p ω).submatrix a' b' from
    (submatrix_fourierMatrix_eq_of_pow_mul p ω a' b').symm]
  exact det_submatrix_fourierMatrix_ne_zero_of_evansIsaacs hp hω ha' hb'

/-- Bridge from `IsPrimitiveRoot.det_pow_mul_ne_zero` to `fourierMatrix` submatrices indexed by
bounded `ℕ`-tuples. -/
theorem det_submatrix_fourierMatrix_nat_ne_zero_of_primeUncertainty {K : Type*} [Field K]
    [CharZero K] {p k : ℕ} (hp : Nat.Prime p) {ω : K} (hω : IsPrimitiveRoot ω p)
    {a b : Fin k → ℕ} (ha : Function.Injective a) (hb : Function.Injective b)
    (ha_lt : ∀ i, a i < p) (hb_lt : ∀ j, b j < p) :
    ((fourierMatrix p ω).submatrix (fun i ↦ ⟨a i, ha_lt i⟩)
      (fun j ↦ ⟨b j, hb_lt j⟩)).det ≠ 0 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  rw [submatrix_fourierMatrix_eq_of_pow_mul]
  exact hω.det_pow_mul_ne_zero ha hb ha_lt hb_lt

/-! ### 6. Concrete positive and sharpness witnesses -/

section Witnesses

/-- Positive witness at `p = 3`: for `a = (0, 2)` and `b = (1, 2)` in `Fin 3`, the Schur
evaluation `s_a(1, 1) = 2` is not divisible by `3`, and the corresponding `2 × 2` complex Fourier
minor is nonzero. -/
theorem witness_chebotarev_three_minor :
    let a : Fin 2 ↪o Fin 3 :=
      OrderEmbedding.ofStrictMono ![0, 2] (by decide)
    let b : Fin 2 ↪o Fin 3 :=
      OrderEmbedding.ofStrictMono ![1, 2] (by decide)
    MvPolynomial.eval 1 (schurOfOrderEmb ℚ a) = 2 ∧
      ¬ ((3 : ℤ) ∣ MvPolynomial.eval 1 (schurOfOrderEmb ℤ a)) ∧
      ((fourierMatrix 3 (Complex.exp (2 * Real.pi * Complex.I / 3))).submatrix a b).det ≠ 0 := by
  intro a b
  have hrat : MvPolynomial.eval 1 (schurOfOrderEmb ℚ a) = 2 := by
    rw [eval_one_schurOfOrderEmb_rat]
    have h01 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
    have h11 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
    rw [Fin.prod_univ_two, Fin.prod_univ_two, h01, h11]
    norm_num [a]
  exact ⟨hrat,
    not_prime_dvd_eval_one_schurOfOrderEmb_int (by decide) a,
    chebotarev_complex_fourierMatrix_orderEmb (by decide) a b⟩

/-- Composite-order sharpness witness at `n = 4`: `4` is not prime, and the `2 × 2` minor of
`fourierMatrix 4 (Complex.exp (2 * Real.pi * Complex.I / 4))` on rows `{0, 2}` and columns
`{1, 3}` vanishes identically. -/
theorem witness_fourierMatrix_four_vanishing_minor :
    ¬ Nat.Prime 4 ∧
      let a : Fin 2 ↪o Fin 4 := OrderEmbedding.ofStrictMono ![0, 2] (by decide)
      let b : Fin 2 ↪o Fin 4 := OrderEmbedding.ofStrictMono ![1, 3] (by decide)
      ((fourierMatrix 4 (Complex.exp (2 * Real.pi * Complex.I / 4))).submatrix a b).det = 0 := by
  refine ⟨by decide, ?_⟩
  intro a b
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 4)
  have hω4 : ω ^ 4 = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : ((4 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 4) = 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hω2 : ω ^ 2 = -1 := by
    rw [← Complex.exp_nat_mul]
    have harg : ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 4) = Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [Matrix.det_fin_two]
  have ha0 : (a 0 : ℕ) = 0 := rfl
  have ha1 : (a 1 : ℕ) = 2 := rfl
  have hb0 : (b 0 : ℕ) = 1 := rfl
  have hb1 : (b 1 : ℕ) = 3 := rfl
  simp only [Matrix.submatrix_apply, fourierMatrix_apply, ha0, ha1, hb0, hb1]
  have h6 : ω ^ (2 * 3) = -1 := by
    calc
      ω ^ (2 * 3) = ω ^ 4 * ω ^ 2 := by ring
      _ = 1 * (-1) := by rw [hω4, hω2]
      _ = -1 := one_mul (-1)
  norm_num [hω2, h6]

/-- Non-primitive sharpness witness at `p = 3`: `1 : ℂ` is not a primitive `3`rd root of unity,
and the `2 × 2` minor of `fourierMatrix 3 (1 : ℂ)` on `{0, 1} × {0, 1}` vanishes. -/
theorem witness_fourierMatrix_three_nonprimitive_vanishing :
    Nat.Prime 3 ∧ ¬ IsPrimitiveRoot (1 : ℂ) 3 ∧
      let a : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![0, 1] (by decide)
      ((fourierMatrix 3 (1 : ℂ)).submatrix a a).det = 0 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro h
    exact h.ne_one (by decide : 1 < 3) rfl
  · intro a
    rw [Matrix.det_fin_two]
    simp

end Witnesses

end Papers.arxiv_2506_02947
