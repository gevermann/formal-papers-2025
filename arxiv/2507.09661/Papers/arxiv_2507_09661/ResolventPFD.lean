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

public import Mathlib.Algebra.Polynomial.PartialFractions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Papers.arxiv_2507_09661.Defs

/-!
# Resolvent Partial Fraction Decomposition and Generalized Eigenvector Chains

Formalization of Section 2 of Ruben Airapetyan, *On the Method of Partial Fractions with Matrix
Coefficients and Applications* (`arXiv:2507.09661`).

## Main declarations

- `Papers.arxiv_2507_09661.pfdBasisPoly_linearIndependent` and
  `Papers.arxiv_2507_09661.pfdBasisPolyBasis`: linear independence and basis property of the
  cleared-denominator partial fraction polynomials in `Polynomial.degreeLT F (∑ i, r i)`.
- `Papers.arxiv_2507_09661.hasResolventPFD_iff_hasResolventPolyPFD`,
  `Papers.arxiv_2507_09661.hasResolventPolyPFD_iff_hasResolventEvalPFD`, and
  `Papers.arxiv_2507_09661.hasResolventPFD_iff_hasResolventEvalPFD`: equivalence between the
  rational-function, cleared-denominator polynomial, and pointwise evaluation formulations.
- `Papers.arxiv_2507_09661.existsUnique_hasResolventPFD`: existence and uniqueness of the
  matrix-valued partial fraction decomposition of $(sI - A)^{-1}$.
- `Papers.arxiv_2507_09661.resolventPFD_top_coeff_annihilate`,
  `Papers.arxiv_2507_09661.resolventPFD_coeff_recurrence`, and
  `Papers.arxiv_2507_09661.resolventPFD_coeff_pow`: recurrence identities relating the
  matrix coefficients $B_{ij}$ to powers of $A - \lambda_i I$.
- `Papers.arxiv_2507_09661.resolventPFD_proj_idempotent`,
  `Papers.arxiv_2507_09661.resolventPFD_proj_mul_of_ne`, and
  `Papers.arxiv_2507_09661.resolventPFD_colSpace_proj_eq_ker`: spectral projection properties
  of the leading residue matrices $B_{i1}$.
- `Papers.arxiv_2507_09661.theorem_2_1_i`, `Papers.arxiv_2507_09661.theorem_2_1_ii`,
  `Papers.arxiv_2507_09661.theorem_2_1_iii`, `Papers.arxiv_2507_09661.theorem_2_1_iv`,
  `Papers.arxiv_2507_09661.theorem_2_1_v`, `Papers.arxiv_2507_09661.theorem_2_1`,
  `Papers.arxiv_2507_09661.remark_2_2`, and
  `Papers.arxiv_2507_09661.theorem_2_1_nonvacuous`: complete formalization of Theorem 2.1,
  Remark 2.2, and a non-diagonalizable Jordan-block non-vacuity witness.

## Source correspondence

- `MatrixPFD3.tex` lines 95–204 (Section 2, equations
  `\label{PFDWMC}`–`\label{fkato}`, Theorem 2.1, and Remark 2.2).
-/

public section

namespace Papers.arxiv_2507_09661

open Matrix Polynomial

section PolynomialBasis

/-- The factored characteristic polynomial `charpolyFactorProd lam r` is monic over any
commutative ring. -/
theorem charpolyFactorProd_monic {K : Type*} [CommRing K] {k : ℕ} (lam : Fin k → K)
    (r : Fin k → ℕ) : (charpolyFactorProd lam r).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ (monic_X_sub_C (lam i)).pow (r i)

private theorem degree_prod_X_sub_C_pow {K : Type*} [CommRing K] [Nontrivial K] {k : ℕ}
    (s : Finset (Fin k)) (lam : Fin k → K) (r : Fin k → ℕ) :
    (∏ i ∈ s, (X - C (lam i)) ^ r i).degree = ((∑ i ∈ s, r i : ℕ) : WithBot ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.cast_add,
      (monic_prod_of_monic _ _ fun i _ ↦ (monic_X_sub_C (lam i)).pow (r i)).degree_mul,
      degree_eq_natDegree ((monic_X_sub_C (lam a)).pow (r a)).ne_zero,
      Polynomial.Monic.natDegree_pow (monic_X_sub_C (lam a)) (r a),
      natDegree_X_sub_C, mul_one, ih]

/-- The natural degree of `charpolyFactorProd lam r` over a nontrivial commutative ring equals the
sum of the multiplicities `∑ i, r i`. -/
theorem charpolyFactorProd_natDegree {K : Type*} [CommRing K] [Nontrivial K] {k : ℕ}
    (lam : Fin k → K) (r : Fin k → ℕ) :
    (charpolyFactorProd lam r).natDegree = ∑ i : Fin k, r i :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_prod_X_sub_C_pow Finset.univ lam r)

/-- When `A.charpoly = charpolyFactorProd lam r` over a nontrivial commutative ring, the sum of
algebraic multiplicities equals the matrix dimension. -/
theorem sum_mult_eq_card {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [CommRing K]
    [Nontrivial K] {A : Matrix n n K} {k : ℕ} {lam : Fin k → K} {r : Fin k → ℕ}
    (hchar : A.charpoly = charpolyFactorProd lam r) :
    ∑ i : Fin k, r i = Fintype.card n := by
  rw [← charpolyFactorProd_natDegree lam r, ← hchar, Matrix.charpoly_natDegree_eq_dim]

/-- Factoring out `(X - C (lam i)) ^ (j.1 + 1)` from `charpolyFactorProd lam r` leaves
`pfdBasisPoly lam r i (j.1 + 1)`. -/
theorem charpolyFactorProd_eq_mul_pfdBasisPoly {K : Type*} [CommRing K] {k : ℕ}
    (lam : Fin k → K) (r : Fin k → ℕ) (i : Fin k) (j : Fin (r i)) :
    charpolyFactorProd lam r =
      (X - C (lam i)) ^ (j.1 + 1) * pfdBasisPoly lam r i (j.1 + 1) := by
  rw [charpolyFactorProd_def, pfdBasisPoly_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.succ_le_of_lt j.2)]

/-- Each partial-fraction basis polynomial `pfdBasisPoly lam r i j` is monic. -/
theorem pfdBasisPoly_monic {K : Type*} [CommRing K] {k : ℕ} (lam : Fin k → K)
    (r : Fin k → ℕ) (i : Fin k) (j : ℕ) : (pfdBasisPoly lam r i j).Monic :=
  ((monic_X_sub_C (lam i)).pow (r i - j)).mul
    (monic_prod_of_monic _ _ fun p _ ↦ (monic_X_sub_C (lam p)).pow (r p))

/-- For `j : Fin (r i)`, the polynomial `pfdBasisPoly lam r i (j.1 + 1)` has degree strictly less
than `∑ p, r p`. -/
theorem pfdBasisPoly_mem_degreeLT {K : Type*} [CommRing K] [Nontrivial K] {k : ℕ}
    (lam : Fin k → K) (r : Fin k → ℕ) (i : Fin k) (j : Fin (r i)) :
    pfdBasisPoly lam r i (j.1 + 1) ∈ Polynomial.degreeLT K (∑ p : Fin k, r p) := by
  rw [Polynomial.mem_degreeLT, pfdBasisPoly_def,
    (monic_prod_of_monic _ _ fun p _ ↦ (monic_X_sub_C (lam p)).pow (r p)).degree_mul,
    degree_eq_natDegree ((monic_X_sub_C (lam i)).pow (r i - (j.1 + 1))).ne_zero,
    Polynomial.Monic.natDegree_pow (monic_X_sub_C (lam i)) (r i - (j.1 + 1)),
    natDegree_X_sub_C, mul_one, degree_prod_X_sub_C_pow, ← Nat.cast_add, Nat.cast_lt]
  have herase := Finset.add_sum_erase Finset.univ r (Finset.mem_univ i)
  have hj := j.2
  omega

private theorem isCoprime_X_sub_C_of_ne {F : Type*} [Field F] {a b : F} (hab : a ≠ b) :
    IsCoprime (X - C a : F[X]) (X - C b) := by
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc
    C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
        = C ((b - a)⁻¹ * (b - a)) := by simp only [map_sub, map_mul, mul_sub, neg_mul]; ring
    _ = 1 := by rw [inv_mul_cancel₀ hba, map_one]

/-- For any field `F`, injective pole locations `lam : Fin k → F`, and multiplicities
`r : Fin k → ℕ`, the family `{ pfdBasisPoly lam r i (j.1 + 1) }` is `F`-linearly independent. -/
theorem pfdBasisPoly_linearIndependent {F : Type*} [Field F] {k : ℕ}
    (lam : Fin k → F) (hlam : Function.Injective lam) (r : Fin k → ℕ) :
    LinearIndependent F
      (fun p : (i : Fin k) × Fin (r i) ↦ pfdBasisPoly lam r p.1 (p.2.1 + 1)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_sigma] at hc
  have hsum : (0 : F[X]) * ∏ i : Fin k, (X - C (lam i)) ^ (r i) +
      ∑ i : Fin k, ∑ j : Fin (r i), C (c ⟨i, j.rev⟩) * (X - C (lam i)) ^ j.1 *
        ∏ p ∈ Finset.univ.erase i, (X - C (lam p)) ^ (r p) =
      0 * ∏ i : Fin k, (X - C (lam i)) ^ (r i) +
      ∑ i : Fin k, ∑ j : Fin (r i), (0 : F[X]) * (X - C (lam i)) ^ j.1 *
        ∏ p ∈ Finset.univ.erase i, (X - C (lam p)) ^ (r p) := by
    simp only [zero_mul, zero_add, Finset.sum_const_zero]
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Fintype.sum_congr _ _ fun j ↦ ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, Polynomial.smul_eq_C_mul,
      pfdBasisPoly_def, mul_assoc]
  obtain ⟨-, hr_eq⟩ := Polynomial.quo_mul_prod_pow_add_sum_rem_mul_prod_pow_unique
    (fun i _ ↦ monic_X_sub_C (lam i))
    (fun i _ p _ hip ↦ isCoprime_X_sub_C_of_ne (hlam.ne hip))
    (fun _ _ _ ↦ by
      rw [degree_X_sub_C]
      exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr Nat.zero_lt_one))
    (fun _ _ _ ↦ by rw [degree_zero, degree_X_sub_C]; exact WithBot.bot_lt_coe 1)
    hsum
  intro ⟨i, j⟩
  have hrev := congrFun (hr_eq i (Finset.mem_univ i)) j.rev
  simp only [Fin.rev_rev, C_eq_zero] at hrev
  exact hrev

/-- The partial-fraction polynomials `pfdBasisPoly lam r i (j.1 + 1)` form an `F`-basis of
`Polynomial.degreeLT F (∑ i, r i)` whenever `lam` is injective. -/
noncomputable def pfdBasisPolyBasis {F : Type*} [Field F] {k : ℕ}
    (lam : Fin k → F) (hlam : Function.Injective lam) (r : Fin k → ℕ) :
    Module.Basis ((i : Fin k) × Fin (r i)) F (Polynomial.degreeLT F (∑ i : Fin k, r i)) :=
  have : FiniteDimensional F (Polynomial.degreeLT F (∑ i : Fin k, r i)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F (∑ i : Fin k, r i)).symm
  basisOfLinearIndependentOfCardEqFinrank'
    (fun p : (i : Fin k) × Fin (r i) ↦
      ⟨pfdBasisPoly lam r p.1 (p.2.1 + 1), pfdBasisPoly_mem_degreeLT lam r p.1 p.2⟩)
    ((pfdBasisPoly_linearIndependent lam hlam r).of_comp
      (Polynomial.degreeLT F (∑ i : Fin k, r i)).subtype)
    (by
      simp_rw [Fintype.card_sigma, Fintype.card_fin]
      rw [(Polynomial.degreeLTEquiv F (∑ i : Fin k, r i)).finrank_eq,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin])

@[simp]
theorem pfdBasisPolyBasis_apply {F : Type*} [Field F] {k : ℕ}
    (lam : Fin k → F) (hlam : Function.Injective lam) (r : Fin k → ℕ)
    (p : (i : Fin k) × Fin (r i)) :
    (pfdBasisPolyBasis lam hlam r p : F[X]) = pfdBasisPoly lam r p.1 (p.2.1 + 1) := by
  simp [pfdBasisPolyBasis]

end PolynomialBasis

section Equivalence

private theorem map_charmatrix_eq_resolvent {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F) :
    (algebraMap F[X] (RatFunc F)).mapMatrix (Matrix.charmatrix A) = resolventMatrix A := by
  refine Matrix.ext fun a b ↦ ?_
  by_cases hab : a = b <;>
    simp [Matrix.charmatrix, resolventMatrix_def, Matrix.scalar_apply, hab, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]

private theorem charmatrix_eq_X_smul_sub {n : Type*} [Fintype n] [DecidableEq n]
    {K : Type*} [CommRing K] (A : Matrix n n K) :
    Matrix.charmatrix A = (X : K[X]) • (1 : Matrix n n K[X]) - A.map C := by
  refine Matrix.ext fun a b ↦ ?_
  by_cases hab : a = b <;> simp [Matrix.charmatrix, Matrix.scalar_apply, hab]

private theorem evalRingHom_mapMatrix_charmatrix {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F) (s : F) :
    (Polynomial.evalRingHom s).mapMatrix ((X : F[X]) • (1 : Matrix n n F[X]) - A.map C) =
      s • (1 : Matrix n n F) - A := by
  refine Matrix.ext fun a b ↦ ?_
  by_cases hab : a = b <;> simp [Matrix.smul_apply, hab]

private theorem det_smul_one_sub_eq_eval {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] {A : Matrix n n F} {k : ℕ} {lam : Fin k → F} {r : Fin k → ℕ}
    (hchar : A.charpoly = charpolyFactorProd lam r) (s : F) :
    (s • (1 : Matrix n n F) - A).det = (charpolyFactorProd lam r).eval s := by
  have hsc : s • (1 : Matrix n n F) - A = Matrix.scalar n s - A := by
    refine Matrix.ext fun a b ↦ ?_
    by_cases hab : a = b <;> simp [Matrix.scalar_apply, hab]
  rw [hsc, ← Matrix.eval_charpoly, hchar]

private theorem eval_charpolyFactorProd_ne_zero {F : Type*} [Field F] {k : ℕ}
    {lam : Fin k → F} (r : Fin k → ℕ) {s : F} (hs : ∀ i : Fin k, s ≠ lam i) :
    (charpolyFactorProd lam r).eval s ≠ 0 := by
  rw [charpolyFactorProd_def, eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hs i))

private theorem eval_charpolyFactorProd_eq_mul {F : Type*} [Field F] {k : ℕ}
    (lam : Fin k → F) (r : Fin k → ℕ) (i : Fin k) (j : Fin (r i)) (s : F) :
    (charpolyFactorProd lam r).eval s =
      (s - lam i) ^ (j.1 + 1) * (pfdBasisPoly lam r i (j.1 + 1)).eval s := by
  have h := congrArg (Polynomial.eval s) (charpolyFactorProd_eq_mul_pfdBasisPoly lam r i j)
  simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] using h

private theorem evalRingHom_mapMatrix_smul_map_C {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (s : F) (p : F[X]) (M : Matrix n n F) :
    (Polynomial.evalRingHom s).mapMatrix (p • M.map C) = p.eval s • M := by
  refine Matrix.ext fun a b ↦ ?_
  simp [Matrix.smul_apply, smul_eq_mul]

/-- Under `A.charpoly = charpolyFactorProd lam r`, the rational-function partial fraction
decomposition `HasResolventPFD` is equivalent to the cleared-denominator polynomial identity
`HasResolventPolyPFD`. -/
theorem hasResolventPFD_iff_hasResolventPolyPFD {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F) {k : ℕ} (lam : Fin k → F) (r : Fin k → ℕ)
    (hchar : A.charpoly = charpolyFactorProd lam r)
    (B : ∀ i : Fin k, Fin (r i) → Matrix n n F) :
    HasResolventPFD A lam r B ↔ HasResolventPolyPFD A lam r B := by
  set φ : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F)
  have hφ_inj : Function.Injective φ := IsFractionRing.injective F[X] (RatFunc F)
  have hprod_ne : φ (charpolyFactorProd lam r) ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ hφ_inj
      (mem_nonZeroDivisors_of_ne_zero (charpolyFactorProd_monic lam r).ne_zero)
  have hdet : (resolventMatrix A).det = φ (charpolyFactorProd lam r) := by
    rw [← map_charmatrix_eq_resolvent, ← RingHom.map_det, ← Matrix.charpoly, hchar]
  have hinv : φ (charpolyFactorProd lam r) • (resolventMatrix A)⁻¹ =
      φ.mapMatrix ((X : F[X]) • (1 : Matrix n n F[X]) - A.map C).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, hdet, mul_inv_cancel₀ hprod_ne, one_smul,
      ← map_charmatrix_eq_resolvent, ← RingHom.map_adjugate, charmatrix_eq_X_smul_sub]
  rw [hasResolventPFD_iff, hasResolventPolyPFD_iff, ← smul_right_inj hprod_ne, hinv,
    Finset.smul_sum]
  have hrhs : (∑ i : Fin k, φ (charpolyFactorProd lam r) • ∑ j : Fin (r i),
      (((RatFunc.X - RatFunc.C (lam i)) ^ (j.1 + 1))⁻¹ : RatFunc F) • (B i j).map RatFunc.C) =
      φ.mapMatrix (∑ i : Fin k, ∑ j : Fin (r i),
        pfdBasisPoly lam r i (j.1 + 1) • (B i j).map C) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfac : φ (charpolyFactorProd lam r) =
        (RatFunc.X - RatFunc.C (lam i)) ^ (j.1 + 1) * φ (pfdBasisPoly lam r i (j.1 + 1)) := by
      rw [charpolyFactorProd_eq_mul_pfdBasisPoly lam r i j, map_mul, map_pow, map_sub,
        RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    have hlin_ne : (RatFunc.X - RatFunc.C (lam i) : RatFunc F) ≠ 0 := by
      rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
      exact map_ne_zero_of_mem_nonZeroDivisors _ hφ_inj
        (mem_nonZeroDivisors_of_ne_zero (monic_X_sub_C (lam i)).ne_zero)
    rw [smul_smul, hfac, mul_comm _ (φ _), mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hlin_ne), mul_one]
    refine Matrix.ext fun a b ↦ ?_
    simp only [Matrix.smul_apply, Matrix.map_apply, RingHom.mapMatrix_apply,
      map_mul, smul_eq_mul, φ, RatFunc.algebraMap_C]
  rw [hrhs]
  exact ⟨fun h ↦ Matrix.ext fun a b ↦ hφ_inj (congrFun (congrFun h.symm a) b),
    fun h ↦ congrArg φ.mapMatrix h.symm⟩

/-- A polynomial resolvent partial fraction decomposition implies the pointwise evaluation
identity at every `s` distinct from all eigenvalues `lam i`. -/
theorem HasResolventPolyPFD.to_hasResolventEvalPFD {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] {A : Matrix n n F} {k : ℕ} {lam : Fin k → F} {r : Fin k → ℕ}
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPolyPFD A lam r B) :
    HasResolventEvalPFD A lam r B := by
  intro s hs
  set ev : F[X] →+* F := Polynomial.evalRingHom s
  have happ := congrArg ev.mapMatrix hB
  rw [RingHom.map_adjugate, evalRingHom_mapMatrix_charmatrix] at happ
  rw [Matrix.inv_def, Ring.inverse_eq_inv, det_smul_one_sub_eq_eval hchar s, ← happ, map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlin_ne : (s - lam i) ^ (j.1 + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (hs i))
  have hp_ne : (pfdBasisPoly lam r i (j.1 + 1)).eval s ≠ 0 := by
    have hmul_ne := eval_charpolyFactorProd_ne_zero r hs
    rw [eval_charpolyFactorProd_eq_mul lam r i j s] at hmul_ne
    exact right_ne_zero_of_mul hmul_ne
  rw [evalRingHom_mapMatrix_smul_map_C, smul_smul, eval_charpolyFactorProd_eq_mul lam r i j s,
    _root_.mul_inv_rev, mul_right_comm, inv_mul_cancel₀ hp_ne, one_mul]

/-- Over an infinite field `F`, `HasResolventPolyPFD` and `HasResolventEvalPFD` are equivalent
whenever `A.charpoly = charpolyFactorProd lam r`. -/
theorem hasResolventPolyPFD_iff_hasResolventEvalPFD {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] [Infinite F] (A : Matrix n n F) {k : ℕ} (lam : Fin k → F)
    (r : Fin k → ℕ) (hchar : A.charpoly = charpolyFactorProd lam r)
    (B : ∀ i : Fin k, Fin (r i) → Matrix n n F) :
    HasResolventPolyPFD A lam r B ↔ HasResolventEvalPFD A lam r B := by
  refine ⟨fun h ↦ h.to_hasResolventEvalPFD hchar, fun hev ↦ ?_⟩
  refine Matrix.ext fun a b ↦ Polynomial.eq_of_infinite_eval_eq _ _ ?_
  have hsub : {s : F | ∀ i : Fin k, s ≠ lam i} ⊆
      {s : F | ((∑ i : Fin k, ∑ j : Fin (r i),
        pfdBasisPoly lam r i (j.1 + 1) • (B i j).map C) a b).eval s =
      (((X : F[X]) • (1 : Matrix n n F[X]) - A.map C).adjugate a b).eval s} := by
    intro s hs
    set ev : F[X] →+* F := Polynomial.evalRingHom s
    have hdet := det_smul_one_sub_eq_eval hchar s
    have hdet_ne : (s • (1 : Matrix n n F) - A).det ≠ 0 := by
      rw [hdet]; exact eval_charpolyFactorProd_ne_zero r hs
    have hadj : (s • (1 : Matrix n n F) - A).adjugate =
        (charpolyFactorProd lam r).eval s • (s • (1 : Matrix n n F) - A)⁻¹ := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, ← hdet, mul_inv_cancel₀ hdet_ne, one_smul]
    have hmat : ev.mapMatrix (∑ i : Fin k, ∑ j : Fin (r i),
        pfdBasisPoly lam r i (j.1 + 1) • (B i j).map C) =
        ev.mapMatrix ((X : F[X]) • (1 : Matrix n n F[X]) - A.map C).adjugate := by
      rw [RingHom.map_adjugate, evalRingHom_mapMatrix_charmatrix, hadj, hev s hs, map_sum,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlin_ne : (s - lam i) ^ (j.1 + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (hs i))
      rw [evalRingHom_mapMatrix_smul_map_C, smul_smul, eval_charpolyFactorProd_eq_mul lam r i j s,
        mul_comm, ← mul_assoc, inv_mul_cancel₀ hlin_ne, one_mul]
    exact congrFun (congrFun hmat a) b
  refine Set.Infinite.mono hsub ?_
  have hcompl : {s : F | ∀ i : Fin k, s ≠ lam i} = (Set.range lam)ᶜ := by ext s; simp [eq_comm]
  rw [hcompl]
  exact (Set.finite_range lam).infinite_compl

/-- Over an infinite field `F`, `HasResolventPFD` and `HasResolventEvalPFD` are equivalent
whenever `A.charpoly = charpolyFactorProd lam r`. -/
theorem hasResolventPFD_iff_hasResolventEvalPFD {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] [Infinite F] (A : Matrix n n F) {k : ℕ} (lam : Fin k → F)
    (r : Fin k → ℕ) (hchar : A.charpoly = charpolyFactorProd lam r)
    (B : ∀ i : Fin k, Fin (r i) → Matrix n n F) :
    HasResolventPFD A lam r B ↔ HasResolventEvalPFD A lam r B :=
  (hasResolventPFD_iff_hasResolventPolyPFD A lam r hchar B).trans
    (hasResolventPolyPFD_iff_hasResolventEvalPFD A lam r hchar B)

end Equivalence

section ExistenceUniqueness

private theorem charmatrix_adjugate_mem_degreeLT {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F) {k : ℕ} {lam : Fin k → F} {r : Fin k → ℕ}
    (hchar : A.charpoly = charpolyFactorProd lam r) (a b : n) :
    ((X : F[X]) • (1 : Matrix n n F[X]) - A.map C).adjugate a b ∈
      Polynomial.degreeLT F (∑ i : Fin k, r i) := by
  rw [sum_mult_eq_card hchar, Polynomial.mem_degreeLT, ← charmatrix_eq_X_smul_sub,
    Matrix.adjugate_apply, Matrix.det_apply]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun σ _ ↦ ?_)
  refine (degree_smul_le _ _).trans_lt ?_
  have hprod : (∏ i : n, Matrix.updateRow (Matrix.charmatrix A) b (Pi.single a 1) (σ i) i).degree ≤
      ((Fintype.card n - 1 : ℕ) : WithBot ℕ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm b))]
    have hself : Matrix.updateRow (Matrix.charmatrix A) b (Pi.single a 1) (σ (σ.symm b)) =
        Pi.single a (1 : F[X]) := by rw [Equiv.apply_symm_apply, Matrix.updateRow_self]
    rw [hself]
    refine (degree_mul_le _ _).trans ?_
    have hb0 : (Pi.single (M := fun _ ↦ F[X]) a 1 (σ.symm b)).degree ≤ (0 : WithBot ℕ) := by
      by_cases hσb : σ.symm b = a <;> simp [hσb]
    have herase : (∏ i ∈ Finset.univ.erase (σ.symm b),
        Matrix.updateRow (Matrix.charmatrix A) b (Pi.single a 1) (σ i) i).degree ≤
        ((Finset.univ.erase (σ.symm b)).card : WithBot ℕ) := by
      refine (degree_prod_le _ _).trans ?_
      calc
        (∑ i ∈ Finset.univ.erase (σ.symm b),
            (Matrix.updateRow (Matrix.charmatrix A) b (Pi.single a 1) (σ i) i).degree)
            ≤ ∑ _i ∈ Finset.univ.erase (σ.symm b), (1 : WithBot ℕ) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hne : σ i ≠ b := fun h ↦
                Finset.ne_of_mem_erase hi (σ.injective (h.trans (σ.apply_symm_apply b).symm))
              rw [Matrix.updateRow_ne hne]
              by_cases hσi : σ i = i
              · simp [Matrix.charmatrix, Matrix.scalar_apply, hσi]
              · rw [Matrix.charmatrix_apply_ne _ _ _ hσi, degree_neg]
                exact degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le 1))
        _ = ((Finset.univ.erase (σ.symm b)).card : WithBot ℕ) := by simp
    rw [Finset.card_erase_of_mem (Finset.mem_univ (σ.symm b)), Finset.card_univ] at herase
    simpa only [zero_add] using add_le_add hb0 herase
  exact hprod.trans_lt (WithBot.coe_lt_coe.mpr
    (Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨a⟩) Nat.one_pos))

/-- Existence and uniqueness of the cleared-denominator polynomial resolvent partial fraction
decomposition over any field `F`. -/
theorem existsUnique_hasResolventPolyPFD {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F) {k : ℕ} (lam : Fin k → F)
    (hlam : Function.Injective lam) (r : Fin k → ℕ)
    (hchar : A.charpoly = charpolyFactorProd lam r) :
    ∃! B : ∀ i : Fin k, Fin (r i) → Matrix n n F, HasResolventPolyPFD A lam r B := by
  let bas := pfdBasisPolyBasis lam hlam r
  let adjElem (a b : n) : Polynomial.degreeLT F (∑ i : Fin k, r i) :=
    ⟨((X : F[X]) • (1 : Matrix n n F[X]) - A.map C).adjugate a b,
      charmatrix_adjugate_mem_degreeLT A hchar a b⟩
  refine ⟨fun i j ↦ Matrix.of fun a b ↦ bas.repr (adjElem a b) ⟨i, j⟩, ?_, ?_⟩
  · refine Matrix.ext fun a b ↦ ?_
    have hval := congrArg Subtype.val (bas.sum_repr (adjElem a b))
    rw [Submodule.coe_sum, Fintype.sum_sigma] at hval
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
    change _ = (adjElem a b : F[X])
    rw [← hval]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [bas, Polynomial.smul_eq_C_mul, mul_comm]
  · intro B hB
    funext i j
    ext a b
    have hcoeff := Fintype.linearIndependent_iff.mp (pfdBasisPoly_linearIndependent lam hlam r)
      (fun p : (i : Fin k) × Fin (r i) ↦ B p.1 p.2 a b - bas.repr (adjElem a b) p) ?_ ⟨i, j⟩
    · exact sub_eq_zero.mp hcoeff
    · simp_rw [sub_smul, Finset.sum_sub_distrib, Fintype.sum_sigma]
      have h1 : (∑ x : Fin k, ∑ y : Fin (r x),
          B x y a b • pfdBasisPoly lam r x (y.1 + 1)) = (adjElem a b : F[X]) := by
        have h := congrFun (congrFun hB a) b
        simpa [adjElem, Finset.sum_apply, Matrix.sum_apply, Polynomial.smul_eq_C_mul,
          mul_comm] using h
      have h2 : (∑ x : Fin k, ∑ y : Fin (r x),
          bas.repr (adjElem a b) ⟨x, y⟩ • pfdBasisPoly lam r x (y.1 + 1)) =
          (adjElem a b : F[X]) := by
        have hval := congrArg Subtype.val (bas.sum_repr (adjElem a b))
        rw [Submodule.coe_sum, Fintype.sum_sigma] at hval
        simpa [bas] using hval
      rw [h1, h2, sub_self]

/-- Existence and uniqueness of the resolvent partial fraction decomposition in `RatFunc F`
over any field `F`. -/
theorem existsUnique_hasResolventPFD {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F) {k : ℕ} (lam : Fin k → F)
    (hlam : Function.Injective lam) (r : Fin k → ℕ)
    (hchar : A.charpoly = charpolyFactorProd lam r) :
    ∃! B : ∀ i : Fin k, Fin (r i) → Matrix n n F, HasResolventPFD A lam r B := by
  simpa only [hasResolventPFD_iff_hasResolventPolyPFD A lam r hchar] using
    existsUnique_hasResolventPolyPFD A lam hlam r hchar

end ExistenceUniqueness

section CoefficientRecurrences

private theorem isCoprime_pow_erase_prod {F : Type*} [Field F] {k : ℕ}
    (lam : Fin k → F) (hlam : Function.Injective lam) (r : Fin k → ℕ) (i : Fin k) :
    IsCoprime ((X - C (lam i)) ^ (r i))
      (∏ q ∈ Finset.univ.erase i, (X - C (lam q)) ^ (r q)) :=
  IsCoprime.pow_left (IsCoprime.prod_right fun _ hq ↦
    (isCoprime_X_sub_C_of_ne (hlam.ne (Finset.ne_of_mem_erase hq).symm)).pow_right)

private theorem sum_smul_map_C_apply_coeff {n : Type*} {F : Type*} [Field F] {ι : Type*}
    (s : Finset ι) (p : ι → F[X]) (M : ι → Matrix n n F) (d : ℕ) (a b : n) :
    ((∑ i ∈ s, p i • (M i).map C) a b).coeff d = ∑ i ∈ s, (p i).coeff d * M i a b := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [← Polynomial.lcoeff_apply, map_sum (Polynomial.lcoeff F d)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.lcoeff_apply, mul_comm (p i), coeff_C_mul, mul_comm]

private theorem resolventPFD_coeff_relation_aux {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] {A : Matrix n n F} {k : ℕ} {lam : Fin k → F}
    (hlam : Function.Injective lam) {r : Fin k → ℕ} (hr : ∀ i, 0 < r i)
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPFD A lam r B)
    (i : Fin k) :
    ∀ m : Fin (r i),
      (if h : m.1 + 1 < r i then B i ⟨m.1 + 1, h⟩ - (A - lam i • 1) * B i m
        else -((A - lam i • 1) * B i m)) = 0 := by
  have hPoly := (hasResolventPFD_iff_hasResolventPolyPFD A lam r hchar B).mp hB
  set M : Matrix n n F[X] := (X : F[X]) • (1 : Matrix n n F[X]) - A.map C
  have hM_eq : M = Matrix.charmatrix A := (charmatrix_eq_X_smul_sub A).symm
  set N : Matrix n n F := A - lam i • (1 : Matrix n n F)
  set Q : F[X] := ∏ q ∈ Finset.univ.erase i, (X - C (lam q)) ^ (r q)
  have hM_mul : M * M.adjugate = charpolyFactorProd lam r • (1 : Matrix n n F[X]) := by
    rw [Matrix.mul_adjugate, hM_eq, ← Matrix.charpoly, hchar]
  have hM_decomp : ∀ C₀ : Matrix n n F,
      M * C₀.map C = (X - C (lam i)) • C₀.map C - (N * C₀).map C := by
    intro C₀
    refine Matrix.ext fun a b ↦ ?_
    simp only [M, N, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.map_apply, smul_eq_mul, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, sub_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, map_sum, map_mul,
      map_sub]
    ring
  have h_eq : ∑ p : Fin k, ∑ m : Fin (r p),
      pfdBasisPoly lam r p (m.1 + 1) • (M * (B p m).map C) =
      charpolyFactorProd lam r • (1 : Matrix n n F[X]) := by
    rw [← hM_mul, ← hPoly, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.mul_smul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h_eq
  set s : ℕ := r i - 1
  have hs : s + 1 = r i := Nat.sub_add_cancel (hr i)
  let D : Fin (r i) → Matrix n n F := fun m ↦
    if h : m.1 + 1 < r i then B i ⟨m.1 + 1, h⟩ - N * B i m else -(N * B i m)
  have h_split : ∑ m : Fin (r i), pfdBasisPoly lam r i (m.1 + 1) • (M * (B i m).map C) =
      charpolyFactorProd lam r • (B i ⟨0, hr i⟩).map C +
      ∑ m : Fin (s + 1), pfdBasisPoly lam r i (m.1 + 1) • (D (m.cast hs)).map C := by
    conv_lhs => rw [← Equiv.sum_comp (finCongr hs)]
    simp_rw [finCongr_apply, Fin.val_cast, hM_decomp, smul_sub, Finset.sum_sub_distrib, smul_smul]
    have h1 : (∑ m : Fin (s + 1),
        (pfdBasisPoly lam r i (m.1 + 1) * (X - C (lam i))) • (B i (m.cast hs)).map C) =
        charpolyFactorProd lam r • (B i ⟨0, hr i⟩).map C +
        ∑ j : Fin s, pfdBasisPoly lam r i (j.1 + 1) • (B i ⟨j.1 + 1, by omega⟩).map C := by
      rw [Fin.sum_univ_succ]
      congr 1
      · have h0 := charpolyFactorProd_eq_mul_pfdBasisPoly lam r i ⟨0, hr i⟩
        simp only [Fin.val_zero, zero_add, pow_one] at h0 ⊢
        rw [mul_comm, ← h0]; rfl
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        simp only [Fin.val_succ, pfdBasisPoly_def]
        have hsub : r i - (j.1 + 1 + 1) + 1 = r i - (j.1 + 1) := by omega
        rw [mul_right_comm, ← pow_succ, hsub]
    have h2 : (∑ m : Fin (s + 1),
        pfdBasisPoly lam r i (m.1 + 1) • (N * B i (m.cast hs)).map C) =
        (∑ j : Fin s, pfdBasisPoly lam r i (j.1 + 1) • (N * B i ⟨j.1, by omega⟩).map C) +
        pfdBasisPoly lam r i (s + 1) • (N * B i ⟨s, by omega⟩).map C := by
      rw [Fin.sum_univ_castSucc]; rfl
    rw [h1, h2, Fin.sum_univ_castSucc, add_sub_assoc]
    congr 1
    rw [sub_add_eq_sub_sub, ← Finset.sum_sub_distrib, sub_eq_add_neg]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j.1 + 1 < r i := by omega
      simp only [D, Fin.val_cast, Fin.val_castSucc, hj, ↓reduceDIte]
      ext a b; simp [Fin.cast, Matrix.mul_apply, map_sum, map_mul, mul_sub]
    · have hnot : ¬ (s + 1 < r i) := by omega
      simp only [D, Fin.val_cast, Fin.val_last, hnot, ↓reduceDIte]
      ext a b; simp [Fin.cast, Matrix.mul_apply, map_sum, map_mul]
  have hdvd_rem : ∀ a b : n, (X - C (lam i)) ^ (r i) ∣
      ∑ m : Fin (s + 1), (X - C (lam i)) ^ (s - m.1) * C (D (m.cast hs) a b) := by
    intro a b
    refine (isCoprime_pow_erase_prod lam hlam r i).dvd_of_dvd_mul_left ?_
    have hprod_eq : Q * (∑ m : Fin (s + 1),
        (X - C (lam i)) ^ (s - m.1) * C (D (m.cast hs) a b)) =
        (∑ m : Fin (s + 1), pfdBasisPoly lam r i (m.1 + 1) • (D (m.cast hs)).map C) a b := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        Finset.mul_sum, pfdBasisPoly_def, Q]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hsm : r i - (m.1 + 1) = s - m.1 := by omega
      rw [hsm]; ring
    rw [hprod_eq]
    have hev := congrFun (congrFun h_eq a) b
    rw [h_split] at hev
    simp only [Matrix.add_apply] at hev
    have hsolve : (∑ m : Fin (s + 1),
        pfdBasisPoly lam r i (m.1 + 1) • (D (m.cast hs)).map C) a b =
        (charpolyFactorProd lam r • (1 : Matrix n n F[X])) a b -
        (charpolyFactorProd lam r • (B i ⟨0, hr i⟩).map C) a b -
        (∑ p ∈ Finset.univ.erase i, ∑ m : Fin (r p),
          pfdBasisPoly lam r p (m.1 + 1) • (M * (B p m).map C)) a b := by linear_combination hev
    rw [hsolve]
    refine dvd_sub (dvd_sub ?_ ?_) ?_
    · simp only [Matrix.smul_apply, smul_eq_mul, charpolyFactorProd_def,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · simp only [Matrix.smul_apply, smul_eq_mul, charpolyFactorProd_def,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.dvd_sum fun p hp ↦ Finset.dvd_sum fun m _ ↦ ?_
      refine dvd_mul_of_dvd_left ?_ _
      rw [pfdBasisPoly_def]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
        (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hp).symm, Finset.mem_univ i⟩)) _
  have hD_zero : ∀ (m : Fin (s + 1)) (a b : n), D (m.cast hs) a b = 0 := by
    intro m a b
    have hpoly0 : (∑ u : Fin (s + 1),
        (X - C (lam i)) ^ (s - u.1) * C (D (u.cast hs) a b)) = 0 := by
      refine Polynomial.eq_zero_of_dvd_of_degree_lt (hdvd_rem a b) ?_
      rw [degree_pow, degree_X_sub_C, nsmul_eq_mul, mul_one]
      refine (degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun u _ ↦ ?_)
      refine (degree_mul_le _ _).trans_lt ?_
      rw [degree_pow, degree_X_sub_C, nsmul_eq_mul, mul_one]
      refine (add_le_add_right degree_C_le _).trans_lt ?_
      rw [add_zero]
      have hlt : s - u.1 < r i := by dsimp only [s]; have := u.2; omega
      exact WithBot.coe_lt_coe.mpr hlt
    rw [← Equiv.sum_comp Fin.revPerm] at hpoly0
    have hcomp := congrArg (fun p : F[X] ↦ (p.comp (X + C (lam i))).coeff m.rev.1) hpoly0
    simp only [Fin.revPerm_apply, sum_comp, mul_comp, pow_comp, sub_comp, X_comp,
      C_comp, add_sub_cancel_right, zero_comp, coeff_zero] at hcomp
    rw [← Polynomial.lcoeff_apply, map_sum (Polynomial.lcoeff F m.rev.1)] at hcomp
    have hsingle : (∑ u : Fin (s + 1),
        Polynomial.lcoeff F m.rev.1 (X ^ (s - u.rev.1) * C (D (u.rev.cast hs) a b))) =
        D (m.rev.rev.cast hs) a b := by
      rw [Finset.sum_eq_single m.rev]
      · have hrev_idx : s - m.rev.rev.1 = m.rev.1 := by
          rw [Fin.rev_rev]; simp only [Fin.val_rev]; omega
        rw [hrev_idx, mul_comm, Polynomial.lcoeff_apply, coeff_C_mul_X_pow]; simp
      · intro u _ hum
        have hrev_idx : s - u.rev.1 = u.1 := by simp only [Fin.val_rev]; omega
        have hne : m.rev.1 ≠ u.1 := Fin.val_ne_of_ne hum.symm
        rw [hrev_idx, mul_comm, Polynomial.lcoeff_apply, coeff_C_mul_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      · intro hm_abs; exact absurd (Finset.mem_univ m.rev) hm_abs
    rw [Fin.rev_rev] at hsingle
    rw [hsingle] at hcomp
    exact hcomp
  intro m
  ext a b
  simpa using hD_zero (m.cast hs.symm) a b

/-- Top coefficient annihilation (`myeig0`): `(A - λ_i I) B_{i, r_i} = 0`. -/
theorem resolventPFD_top_coeff_annihilate {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] {A : Matrix n n F} {k : ℕ} {lam : Fin k → F}
    (hlam : Function.Injective lam) {r : Fin k → ℕ} (hr : ∀ i, 0 < r i)
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPFD A lam r B)
    (i : Fin k) :
    (A - lam i • (1 : Matrix n n F)) * B i ⟨r i - 1, Nat.sub_lt (hr i) Nat.one_pos⟩ = 0 := by
  have hrel := resolventPFD_coeff_relation_aux hlam hr hchar hB i
    ⟨r i - 1, Nat.sub_lt (hr i) Nat.one_pos⟩
  dsimp only at hrel
  split_ifs at hrel
  · omega
  · exact neg_eq_zero.mp hrel

/-- Recurrence relation (`myeig3`): `(A - λ_i I) B_{i, j} = B_{i, j + 1}` for `j + 1 < r_i`. -/
theorem resolventPFD_coeff_recurrence {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] {A : Matrix n n F} {k : ℕ} {lam : Fin k → F}
    (hlam : Function.Injective lam) {r : Fin k → ℕ} (hr : ∀ i, 0 < r i)
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPFD A lam r B)
    (i : Fin k) (j : ℕ) (hj : j + 1 < r i) :
    (A - lam i • (1 : Matrix n n F)) * B i ⟨j, Nat.lt_of_succ_lt hj⟩ = B i ⟨j + 1, hj⟩ := by
  have hrel := resolventPFD_coeff_relation_aux hlam hr hchar hB i ⟨j, Nat.lt_of_succ_lt hj⟩
  simp only [hj, ↓reduceDIte] at hrel
  exact (sub_eq_zero.mp hrel).symm

/-- Power representation (`myeig31`): `B_{i, j + 1} = (A - λ_i I)^j B_{i, 1}`. -/
theorem resolventPFD_coeff_pow {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] {A : Matrix n n F} {k : ℕ} {lam : Fin k → F}
    (hlam : Function.Injective lam) {r : Fin k → ℕ} (hr : ∀ i, 0 < r i)
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPFD A lam r B)
    (i : Fin k) (j : Fin (r i)) :
    B i j = ((A - lam i • (1 : Matrix n n F)) ^ j.1) * B i ⟨0, hr i⟩ := by
  rcases j with ⟨m, hm⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← resolventPFD_coeff_recurrence hlam hr hchar hB i m hm,
      ih (Nat.lt_of_succ_lt hm), ← Matrix.mul_assoc, ← pow_succ']

/-- Annihilation of the leading residue `B_{i, 1}` by `(A - λ_i I)^{r_i}`. -/
theorem resolventPFD_pow_top_mul_proj_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] {A : Matrix n n F} {k : ℕ} {lam : Fin k → F}
    (hlam : Function.Injective lam) {r : Fin k → ℕ} (hr : ∀ i, 0 < r i)
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPFD A lam r B)
    (i : Fin k) :
    ((A - lam i • (1 : Matrix n n F)) ^ (r i)) * B i ⟨0, hr i⟩ = 0 := by
  have hs : r i - 1 + 1 = r i := Nat.sub_add_cancel (hr i)
  have hpow : ((A - lam i • (1 : Matrix n n F)) ^ (r i)) =
      (A - lam i • (1 : Matrix n n F)) * ((A - lam i • (1 : Matrix n n F)) ^ (r i - 1)) := by
    conv_lhs => rw [← hs]
    exact pow_succ' _ _
  rw [hpow, Matrix.mul_assoc,
    ← resolventPFD_coeff_pow hlam hr hchar hB i ⟨r i - 1, Nat.sub_lt (hr i) Nat.one_pos⟩]
  exact resolventPFD_top_coeff_annihilate hlam hr hchar hB i

/-- The leading residue matrices `B_{i, 1}` form a partition of unity: `∑ i, B_{i, 1} = 1`. -/
theorem resolventPFD_sum_proj_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] {A : Matrix n n F} {k : ℕ} {lam : Fin k → F}
    {r : Fin k → ℕ} (hr : ∀ i, 0 < r i)
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPFD A lam r B) :
    ∑ i : Fin k, B i ⟨0, hr i⟩ = 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  have hPoly := (hasResolventPFD_iff_hasResolventPolyPFD A lam r hchar B).mp hB
  set N : ℕ := Fintype.card n
  set d : ℕ := N - 1
  have hd_succ : d + 1 = N := Nat.sub_add_cancel Fintype.card_pos
  have hsum_r : ∑ i : Fin k, r i = N := sum_mult_eq_card hchar
  have hadj_deg : ∀ x y : n,
      (((X : F[X]) • (1 : Matrix n n F[X]) - A.map C).adjugate x y).degree ≤ (d : WithBot ℕ) := by
    intro x y
    have hmem := charmatrix_adjugate_mem_degreeLT A hchar x y
    rw [Polynomial.mem_degreeLT, hsum_r, ← hd_succ] at hmem
    cases hdeg_eq : (((X : F[X]) • (1 : Matrix n n F[X]) - A.map C).adjugate x y).degree with
    | bot => exact bot_le
    | coe m =>
      rw [hdeg_eq] at hmem
      exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hmem))
  have hadj_coeff : ∀ a b : n,
      (((X : F[X]) • (1 : Matrix n n F[X]) - A.map C).adjugate a b).coeff d =
        (1 : Matrix n n F) a b := by
    intro a b
    set M : Matrix n n F[X] := (X : F[X]) • (1 : Matrix n n F[X]) - A.map C
    have hM_mul : M * M.adjugate = A.charpoly • (1 : Matrix n n F[X]) := by
      dsimp only [M]
      rw [Matrix.mul_adjugate, ← charmatrix_eq_X_smul_sub, ← Matrix.charpoly]
    have hcoeff_eq := congrArg (fun p : F[X] ↦ p.coeff (d + 1)) (congrFun (congrFun hM_mul a) b)
    have hrhs : (((A.charpoly • (1 : Matrix n n F[X])) a b).coeff (d + 1)) =
        (1 : Matrix n n F) a b := by
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hd_succ]
        dsimp only [N]
        rw [← Matrix.charpoly_natDegree_eq_dim A]
        exact A.charpoly_monic.coeff_natDegree
      · simp [hab]
    have hlhs : ((M * M.adjugate) a b).coeff (d + 1) = (M.adjugate a b).coeff d := by
      rw [Matrix.mul_apply, ← Polynomial.lcoeff_apply, map_sum (Polynomial.lcoeff F (d + 1)),
        Finset.sum_eq_single a]
      · simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one, Matrix.map_apply, sub_mul, Polynomial.lcoeff_apply, coeff_sub, coeff_X_mul,
          coeff_C_mul]
        have hzero : (M.adjugate a b).coeff (d + 1) = 0 := coeff_eq_zero_of_degree_lt
          ((hadj_deg a b).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d)))
        rw [hzero, mul_zero, sub_zero]
      · intro x _ hxa
        simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hxa),
          smul_eq_mul, mul_zero, zero_sub, Matrix.map_apply, neg_mul, Polynomial.lcoeff_apply,
          coeff_neg, coeff_C_mul]
        have hzero : (M.adjugate x b).coeff (d + 1) = 0 := coeff_eq_zero_of_degree_lt
          ((hadj_deg x b).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d)))
        rw [hzero, mul_zero, neg_zero]
      · intro ha_abs; exact absurd (Finset.mem_univ a) ha_abs
    rw [hlhs, hrhs] at hcoeff_eq
    exact hcoeff_eq
  ext a b
  have hnested : ((∑ i : Fin k, ∑ j : Fin (r i),
      pfdBasisPoly lam r i (j.1 + 1) • (B i j).map C) a b).coeff d =
      ∑ i : Fin k, ∑ j : Fin (r i), (pfdBasisPoly lam r i (j.1 + 1)).coeff d * B i j a b := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [← Polynomial.lcoeff_apply, map_sum (Polynomial.lcoeff F d)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum (Polynomial.lcoeff F d)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.lcoeff_apply, mul_comm (pfdBasisPoly _ _ _ _), coeff_C_mul, mul_comm]
  have hsum_eq : (∑ i : Fin k, ∑ j : Fin (r i),
      (pfdBasisPoly lam r i (j.1 + 1)).coeff d * B i j a b) = (1 : Matrix n n F) a b := by
    have h := congrArg (fun p : F[X] ↦ p.coeff d) (congrFun (congrFun hPoly a) b)
    rwa [hnested, hadj_coeff a b] at h
  rw [Matrix.sum_apply, ← hsum_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single ⟨0, hr i⟩]
  · have hdeg0 : (pfdBasisPoly lam r i 1).natDegree = d := by
      have hmul := congrArg Polynomial.natDegree
        (charpolyFactorProd_eq_mul_pfdBasisPoly lam r i ⟨0, hr i⟩)
      rw [charpolyFactorProd_natDegree, hsum_r,
        Polynomial.Monic.natDegree_mul ((monic_X_sub_C (lam i)).pow 1)
          (pfdBasisPoly_monic lam r i 1),
        natDegree_pow, natDegree_X_sub_C, mul_one] at hmul
      omega
    rw [← hdeg0, (pfdBasisPoly_monic lam r i 1).coeff_natDegree, one_mul]
  · intro j _ hj0
    have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
    have hdegj : (pfdBasisPoly lam r i (j.1 + 1)).natDegree < d := by
      have hmul := congrArg Polynomial.natDegree (charpolyFactorProd_eq_mul_pfdBasisPoly lam r i j)
      rw [charpolyFactorProd_natDegree, hsum_r,
        Polynomial.Monic.natDegree_mul ((monic_X_sub_C (lam i)).pow (j.1 + 1))
          (pfdBasisPoly_monic lam r i (j.1 + 1)),
        natDegree_pow, natDegree_X_sub_C, mul_one] at hmul
      omega
    rw [coeff_eq_zero_of_natDegree_lt hdegj, zero_mul]
  · intro h0_abs; exact absurd (Finset.mem_univ _) h0_abs

/-- Every resolvent partial fraction coefficient `B_{i, j}` commutes with `A`. -/
theorem resolventPFD_commute_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] {A : Matrix n n F} {k : ℕ} {lam : Fin k → F}
    (hlam : Function.Injective lam) {r : Fin k → ℕ}
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPFD A lam r B)
    (i : Fin k) (j : Fin (r i)) :
    A * B i j = B i j * A := by
  have hPoly := (hasResolventPFD_iff_hasResolventPolyPFD A lam r hchar B).mp hB
  set M : Matrix n n F[X] := (X : F[X]) • (1 : Matrix n n F[X]) - A.map C
  have hM_eq : M = Matrix.charmatrix A := (charmatrix_eq_X_smul_sub A).symm
  have hAM : A.map C * M = M * A.map C := by
    refine Matrix.ext fun a b ↦ ?_
    simp only [M, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.map_apply, smul_eq_mul, mul_sub, sub_mul, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hadj_comm : A.map C * M.adjugate = M.adjugate * A.map C := by
    have h1 : A.charpoly • (A.map C * M.adjugate) = A.charpoly • (M.adjugate * A.map C) := by
      calc
        A.charpoly • (A.map C * M.adjugate)
            = (M.adjugate * M) * (A.map C * M.adjugate) := by
              rw [Matrix.adjugate_mul, hM_eq, ← Matrix.charpoly, smul_mul_assoc, one_mul]
        _ = M.adjugate * (M * A.map C) * M.adjugate := by simp only [Matrix.mul_assoc]
        _ = M.adjugate * (A.map C * M) * M.adjugate := by rw [← hAM]
        _ = (M.adjugate * A.map C) * (M * M.adjugate) := by simp only [Matrix.mul_assoc]
        _ = A.charpoly • (M.adjugate * A.map C) := by
              rw [Matrix.mul_adjugate, hM_eq, ← Matrix.charpoly, mul_smul_comm, mul_one]
    exact smul_right_injective _ A.charpoly_monic.ne_zero h1
  have hB_comm_poly :
      (∑ p : Fin k, ∑ m : Fin (r p), pfdBasisPoly lam r p (m.1 + 1) • (A * B p m).map C) =
      (∑ p : Fin k, ∑ m : Fin (r p), pfdBasisPoly lam r p (m.1 + 1) • (B p m * A).map C) := by
    have hlhs : (∑ p : Fin k, ∑ m : Fin (r p),
        pfdBasisPoly lam r p (m.1 + 1) • (A * B p m).map C) = A.map C * M.adjugate := by
      rw [← hPoly, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.map_mul]
    have hrhs : (∑ p : Fin k, ∑ m : Fin (r p),
        pfdBasisPoly lam r p (m.1 + 1) • (B p m * A).map C) = M.adjugate * A.map C := by
      rw [← hPoly, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.map_mul]
    rw [hlhs, hrhs, hadj_comm]
  ext a b
  have hcoeff := Fintype.linearIndependent_iff.mp (pfdBasisPoly_linearIndependent lam hlam r)
    (fun p : (i : Fin k) × Fin (r i) ↦ (A * B p.1 p.2 - B p.1 p.2 * A) a b) ?_ ⟨i, j⟩
  · exact sub_eq_zero.mp hcoeff
  · simp_rw [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Fintype.sum_sigma,
      Polynomial.smul_eq_C_mul, mul_comm (C _)]
    have hev := congrFun (congrFun hB_comm_poly a) b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply] at hev
    exact sub_eq_zero.mpr hev

/-- Every resolvent partial fraction coefficient `B_{i, j}` commutes with `A - μ I`. -/
theorem resolventPFD_commute_sub_scalar {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] {A : Matrix n n F} {k : ℕ} {lam : Fin k → F}
    (hlam : Function.Injective lam) {r : Fin k → ℕ}
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPFD A lam r B)
    (i : Fin k) (j : Fin (r i)) (μ : F) :
    (A - μ • (1 : Matrix n n F)) * B i j = B i j * (A - μ • (1 : Matrix n n F)) := by
  rw [sub_mul, mul_sub, resolventPFD_commute_matrix hlam hchar hB i j, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one]

end CoefficientRecurrences

section SpectralProjections

private theorem proj_commute_aeval {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] {A : Matrix n n F} {k : ℕ} {lam : Fin k → F}
    (hlam : Function.Injective lam) {r : Fin k → ℕ} (hr : ∀ i, 0 < r i)
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPFD A lam r B)
    (p : Fin k) (u : F[X]) :
    B p ⟨0, hr p⟩ * Polynomial.aeval A u = Polynomial.aeval A u * B p ⟨0, hr p⟩ := by
  refine Polynomial.induction_on' u (fun f g hf hg ↦ ?_) (fun m c ↦ ?_)
  · simp only [map_add, mul_add, add_mul, hf, hg]
  · simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm,
      one_mul]
    congr 1
    exact (Commute.pow_right (resolventPFD_commute_matrix hlam hchar hB p ⟨0, hr p⟩).symm m).eq

private theorem proj_mulVec_eq_zero_of_pow_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] {A : Matrix n n F} {k : ℕ} {lam : Fin k → F}
    (hlam : Function.Injective lam) {r : Fin k → ℕ} (hr : ∀ i, 0 < r i)
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPFD A lam r B)
    {p i : Fin k} (hpi : p ≠ i) {d : ℕ} {v : n → F}
    (hd : ((A - lam i • (1 : Matrix n n F)) ^ d) *ᵥ v = 0) :
    B p ⟨0, hr p⟩ *ᵥ v = 0 := by
  obtain ⟨u, w, huw⟩ := (isCoprime_X_sub_C_of_ne (hlam.ne hpi)).pow (m := r p) (n := d)
  have haev := congrArg (Polynomial.aeval A) huw
  simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, map_one] at haev
  have hc : Commute (B p ⟨0, hr p⟩) (A - lam p • (1 : Matrix n n F)) :=
    (resolventPFD_commute_sub_scalar hlam hchar hB p ⟨0, hr p⟩ (lam p)).symm
  calc
    B p ⟨0, hr p⟩ *ᵥ v
        = (B p ⟨0, hr p⟩ * 1) *ᵥ v := by rw [mul_one]
    _ = (B p ⟨0, hr p⟩ * (aeval A u * (A - lam p • 1) ^ (r p) +
          aeval A w * (A - lam i • 1) ^ d)) *ᵥ v := by rw [haev]
    _ = (aeval A u * (B p ⟨0, hr p⟩ * (A - lam p • 1) ^ (r p))) *ᵥ v +
          (B p ⟨0, hr p⟩ * aeval A w) *ᵥ (((A - lam i • 1) ^ d) *ᵥ v) := by
          rw [mul_add, add_mulVec]
          congr 1
          · rw [← Matrix.mul_assoc, proj_commute_aeval hlam hr hchar hB p u, Matrix.mul_assoc]
          · rw [← Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = 0 := by
          rw [hc.pow_right (r p), resolventPFD_pow_top_mul_proj_eq_zero hlam hr hchar hB p,
            hd, mul_zero, Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero]

private theorem proj_mulVec_self_of_pow_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] {A : Matrix n n F} {k : ℕ} {lam : Fin k → F}
    (hlam : Function.Injective lam) {r : Fin k → ℕ} (hr : ∀ i, 0 < r i)
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPFD A lam r B)
    (i : Fin k) {d : ℕ} {v : n → F}
    (hd : ((A - lam i • (1 : Matrix n n F)) ^ d) *ᵥ v = 0) :
    B i ⟨0, hr i⟩ *ᵥ v = v := by
  calc
    B i ⟨0, hr i⟩ *ᵥ v
        = ∑ p : Fin k, B p ⟨0, hr p⟩ *ᵥ v := by
          symm
          exact Finset.sum_eq_single i
            (fun p _ hpi ↦ proj_mulVec_eq_zero_of_pow_eq_zero hlam hr hchar hB hpi hd)
            (fun hi_abs ↦ absurd (Finset.mem_univ i) hi_abs)
    _ = (∑ p : Fin k, B p ⟨0, hr p⟩) *ᵥ v := by rw [Matrix.sum_mulVec]
    _ = v := by rw [resolventPFD_sum_proj_eq_one hr hchar hB, Matrix.one_mulVec]

/-- Distinct spectral projectors are mutually orthogonal: `B_{i, 1} B_{p, 1} = 0` for `i ≠ p`. -/
theorem resolventPFD_proj_mul_of_ne {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] {A : Matrix n n F} {k : ℕ} {lam : Fin k → F}
    (hlam : Function.Injective lam) {r : Fin k → ℕ} (hr : ∀ i, 0 < r i)
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPFD A lam r B)
    {i p : Fin k} (hip : i ≠ p) :
    B i ⟨0, hr i⟩ * B p ⟨0, hr p⟩ = 0 := by
  ext a b
  have hcol : (B i ⟨0, hr i⟩ * B p ⟨0, hr p⟩) *ᵥ Pi.single b 1 = 0 := by
    rw [← Matrix.mulVec_mulVec]
    refine proj_mulVec_eq_zero_of_pow_eq_zero hlam hr hchar hB hip (d := r p) ?_
    rw [Matrix.mulVec_mulVec, resolventPFD_pow_top_mul_proj_eq_zero hlam hr hchar hB p,
      Matrix.zero_mulVec]
  simpa [Matrix.mulVec_single, mul_one] using congrFun hcol a

/-- Each leading residue matrix `B_{i, 1}` is idempotent: `B_{i, 1}^2 = B_{i, 1}`. -/
theorem resolventPFD_proj_idempotent {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] {A : Matrix n n F} {k : ℕ} {lam : Fin k → F}
    (hlam : Function.Injective lam) {r : Fin k → ℕ} (hr : ∀ i, 0 < r i)
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPFD A lam r B)
    (i : Fin k) :
    B i ⟨0, hr i⟩ * B i ⟨0, hr i⟩ = B i ⟨0, hr i⟩ := by
  calc
    B i ⟨0, hr i⟩ * B i ⟨0, hr i⟩
        = ∑ p : Fin k, B i ⟨0, hr i⟩ * B p ⟨0, hr p⟩ := by
          symm
          exact Finset.sum_eq_single i
            (fun p _ hpi ↦ resolventPFD_proj_mul_of_ne hlam hr hchar hB hpi.symm)
            (fun hi_abs ↦ absurd (Finset.mem_univ i) hi_abs)
    _ = B i ⟨0, hr i⟩ * ∑ p : Fin k, B p ⟨0, hr p⟩ := by rw [← Matrix.mul_sum]
    _ = B i ⟨0, hr i⟩ := by rw [resolventPFD_sum_proj_eq_one hr hchar hB, mul_one]

/-- The column space of `B_{i, 1}` equals the generalized eigenspace
`ker ((A - λ_i I)^{r_i})`. -/
theorem resolventPFD_colSpace_proj_eq_ker {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] {A : Matrix n n F} {k : ℕ} {lam : Fin k → F}
    (hlam : Function.Injective lam) {r : Fin k → ℕ} (hr : ∀ i, 0 < r i)
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPFD A lam r B)
    (i : Fin k) :
    colSpace (B i ⟨0, hr i⟩) =
      LinearMap.ker (((A - lam i • (1 : Matrix n n F)) ^ (r i)).mulVecLin) := by
  apply le_antisymm
  · rintro v ⟨u, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      resolventPFD_pow_top_mul_proj_eq_zero hlam hr hchar hB i, Matrix.zero_mulVec]
  · intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    exact ⟨v, proj_mulVec_self_of_pow_eq_zero hlam hr hchar hB i hv⟩

end SpectralProjections

section MainTheorems

private theorem mulVec_matrixCol_eq_of_mul_eq {n : Type*} [Fintype n]
    {K : Type*} [CommRing K] {M B C : Matrix n n K} (h : M * B = C) (m : n) :
    M *ᵥ matrixCol B m = matrixCol C m := by
  ext x
  have hx := congrFun (congrFun h x) m
  simpa [matrixCol_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hx

private theorem mulVec_matrixCol_eq_zero_of_mul_eq_zero {n : Type*} [Fintype n]
    {K : Type*} [CommRing K] {M B : Matrix n n K} (h : M * B = 0) (m : n) :
    M *ᵥ matrixCol B m = 0 := by
  ext x
  simpa [matrixCol_apply] using congrFun (mulVec_matrixCol_eq_of_mul_eq h m) x

/-- Existence and uniqueness of the partial fraction decomposition of $(sI - A)^{-1}$. -/
theorem theorem_2_1_i {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F) {k : ℕ} (lam : Fin k → F)
    (hlam : Function.Injective lam) (r : Fin k → ℕ)
    (hchar : A.charpoly = charpolyFactorProd lam r) :
    ∃! B : ∀ i : Fin k, Fin (r i) → Matrix n n F, HasResolventPFD A lam r B :=
  existsUnique_hasResolventPFD A lam hlam r hchar

/-- Every nonzero column of the highest-order pole coefficient `B_{i, r_i}` is an eigenvector of
`A` corresponding to `λ_i`. -/
theorem theorem_2_1_ii {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F) {k : ℕ} (lam : Fin k → F)
    (hlam : Function.Injective lam) (r : Fin k → ℕ) (hr : ∀ i, 0 < r i)
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPFD A lam r B)
    (i : Fin k) (m : n)
    (hb : matrixCol (B i ⟨r i - 1, Nat.sub_lt (hr i) Nat.one_pos⟩) m ≠ 0) :
    Module.End.HasEigenvector A.mulVecLin (lam i)
      (matrixCol (B i ⟨r i - 1, Nat.sub_lt (hr i) Nat.one_pos⟩) m) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  refine ⟨?_, hb⟩
  have hcol := mulVec_matrixCol_eq_zero_of_mul_eq_zero
    (resolventPFD_top_coeff_annihilate hlam hr hchar hB i) m
  rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hcol

/-- Every nonzero column of `B_{i, j + 1}` is a generalized eigenvector of `A` for `λ_i` of rank
at most `r_i - j`. -/
theorem theorem_2_1_iii {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F) {k : ℕ} (lam : Fin k → F)
    (hlam : Function.Injective lam) (r : Fin k → ℕ) (hr : ∀ i, 0 < r i)
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPFD A lam r B)
    (i : Fin k) (j : Fin (r i)) (m : n) (hb : matrixCol (B i j) m ≠ 0) :
    ∃ d : ℕ, d ≤ r i - j.1 ∧ IsGenEigenvectorOfRank A (lam i) d (matrixCol (B i j) m) := by
  classical
  have hann_mat : ((A - lam i • (1 : Matrix n n F)) ^ (r i - j.1)) * B i j = 0 := by
    rw [resolventPFD_coeff_pow hlam hr hchar hB i j, ← Matrix.mul_assoc, ← pow_add,
      Nat.sub_add_cancel (le_of_lt j.2)]
    exact resolventPFD_pow_top_mul_proj_eq_zero hlam hr hchar hB i
  have hann_vec := mulVec_matrixCol_eq_zero_of_mul_eq_zero hann_mat m
  have hex : ∃ d : ℕ, 1 ≤ d ∧ ((A - lam i • (1 : Matrix n n F)) ^ d) *ᵥ matrixCol (B i j) m = 0 :=
    ⟨r i - j.1, Nat.sub_pos_of_lt j.2, hann_vec⟩
  refine ⟨Nat.find hex, Nat.find_min' hex ⟨Nat.sub_pos_of_lt j.2, hann_vec⟩, ?_⟩
  obtain ⟨hd1, hd0⟩ := Nat.find_spec hex
  refine ⟨hd1, hb, hd0, ?_⟩
  rcases Nat.eq_or_lt_of_le hd1 with hd_eq | hd_gt
  · rw [← hd_eq]; simpa using hb
  · intro hprev
    exact Nat.find_min hex (Nat.sub_lt (Nat.zero_lt_of_lt hd_gt) Nat.one_pos)
      ⟨Nat.le_sub_of_add_le hd_gt, hprev⟩

/-- For each eigenvalue index `i` and column index `m` whose initial column `B_{i, 1} e_m` is
nonzero, the nonzero `m`-th columns of `B_{i, 1}, ..., B_{i, r_i}` form a chain of generalized
eigenvectors corresponding to `λ_i` ending with an eigenvector. -/
theorem theorem_2_1_iv {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F) {k : ℕ} (lam : Fin k → F)
    (hlam : Function.Injective lam) (r : Fin k → ℕ) (hr : ∀ i, 0 < r i)
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPFD A lam r B)
    (i : Fin k) (m : n) (hb0 : matrixCol (B i ⟨0, hr i⟩) m ≠ 0) :
    ∃ (l : ℕ) (hlr : l ≤ r i), 1 ≤ l ∧
      (∀ (j : ℕ) (hj : j < r i), matrixCol (B i ⟨j, hj⟩) m ≠ 0 ↔ j < l) ∧
      IsGenEigenvectorChain A (lam i)
        (fun j : Fin l ↦ matrixCol (B i ⟨j.1, lt_of_lt_of_le j.2 hlr⟩) m) := by
  classical
  have hstep : ∀ (j : ℕ) (hj : j + 1 < r i),
      (A - lam i • (1 : Matrix n n F)) *ᵥ matrixCol (B i ⟨j, Nat.lt_of_succ_lt hj⟩) m =
        matrixCol (B i ⟨j + 1, hj⟩) m := fun j hj ↦
    mulVec_matrixCol_eq_of_mul_eq (resolventPFD_coeff_recurrence hlam hr hchar hB i j hj) m
  have hmono : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < r i),
      matrixCol (B i ⟨a, lt_of_le_of_lt hab hb⟩) m = 0 → matrixCol (B i ⟨b, hb⟩) m = 0 := by
    intro a b hab
    induction hab with
    | refl => intro _ h; exact h
    | @step d had ih =>
      intro hd1 h0
      rw [← hstep d hd1, ih (Nat.lt_of_succ_lt hd1) h0, Matrix.mulVec_zero]
  set S : Finset (Fin (r i)) :=
    Finset.univ.filter (fun j : Fin (r i) ↦ matrixCol (B i j) m ≠ 0)
  have hS : S.Nonempty := ⟨⟨0, hr i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0⟩⟩
  set jmax : Fin (r i) := S.max' hS
  have hjmax_mem : matrixCol (B i jmax) m ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hjmax_lt : jmax.1 < r i := jmax.2
  refine ⟨jmax.1 + 1, Nat.succ_le_of_lt hjmax_lt, Nat.succ_le_succ (Nat.zero_le _), ?_, ?_⟩
  · intro j hj
    refine ⟨fun hne ↦ Nat.lt_succ_of_le (Finset.le_max' S ⟨j, hj⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)),
      fun hlt h0 ↦ hjmax_mem (hmono j jmax.1 (Nat.le_of_lt_succ hlt) hjmax_lt h0)⟩
  · refine ⟨Nat.succ_le_succ (Nat.zero_le _),
      fun j h0 ↦ hjmax_mem (hmono j.1 jmax.1 (Nat.le_of_lt_succ j.2) hjmax_lt h0),
      fun j hj ↦ hstep j (lt_of_lt_of_le hj (Nat.succ_le_of_lt hjmax_lt)), fun _ ↦ ?_⟩
    by_cases htop : jmax.1 + 1 = r i
    · have heq_idx : (⟨jmax.1 + 1 - 1,
          lt_of_lt_of_le (Nat.sub_lt (Nat.succ_pos _) Nat.one_pos) (Nat.succ_le_of_lt hjmax_lt)⟩ :
          Fin (r i)) = ⟨r i - 1, Nat.sub_lt (hr i) Nat.one_pos⟩ := by
        apply Fin.ext; dsimp only; omega
      dsimp only
      rw [heq_idx]
      exact mulVec_matrixCol_eq_zero_of_mul_eq_zero
        (resolventPFD_top_coeff_annihilate hlam hr hchar hB i) m
    · have hlt_r : jmax.1 + 1 < r i := lt_of_le_of_ne (Nat.succ_le_of_lt hjmax_lt) htop
      have heq_idx : (⟨jmax.1 + 1 - 1,
          lt_of_lt_of_le (Nat.sub_lt (Nat.succ_pos _) Nat.one_pos) (Nat.succ_le_of_lt hjmax_lt)⟩ :
          Fin (r i)) = ⟨jmax.1, Nat.lt_of_succ_lt hlt_r⟩ := by
        apply Fin.ext; dsimp only; omega
      dsimp only
      rw [heq_idx, hstep jmax.1 hlt_r]
      by_contra hne
      have hle : (⟨jmax.1 + 1, hlt_r⟩ : Fin (r i)) ≤ jmax :=
        Finset.le_max' S ⟨jmax.1 + 1, hlt_r⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact Nat.not_succ_le_self jmax.1 hle

/-- If `v` is a generalized eigenvector of `A` corresponding to `λ_i`, then
`S = {m < r_i | v ∈ range((A - λ_i I)^m)}` is nonempty, contains all `m : ℕ` with
`v ∈ range((A - λ_i I)^m)`, and with `j₀ = 1 + S.max' hS`, `1 ≤ j₀ ≤ r_i` and `v` belongs to
the column space of `B_{i, j + 1}` for every `j < j₀`. -/
theorem theorem_2_1_v {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F)
    {k : ℕ} (lam : Fin k → F) (hlam : Function.Injective lam)
    (r : Fin k → ℕ) (hr : ∀ i, 0 < r i)
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPFD A lam r B)
    (i : Fin k) {v : n → F} (hv : IsGenEigenvector A (lam i) v) :
    let S := @Finset.filter ℕ
      (fun m ↦ v ∈ LinearMap.range (((A - lam i • (1 : Matrix n n F)) ^ m).mulVecLin))
      (Classical.decPred _) (Finset.range (r i))
    ∃ (hS : S.Nonempty) (hj₀ : 1 + S.max' hS ≤ r i),
      (∀ m : ℕ, r i ≤ m →
        v ∉ LinearMap.range (((A - lam i • (1 : Matrix n n F)) ^ m).mulVecLin)) ∧
      ∀ (j : ℕ) (hj : j < 1 + S.max' hS),
        v ∈ colSpace (B i ⟨j, lt_of_lt_of_le hj hj₀⟩) := by
  intro S
  have hmem_S : ∀ m : ℕ, m ∈ S ↔
      m < r i ∧ v ∈ LinearMap.range (((A - lam i • (1 : Matrix n n F)) ^ m).mulVecLin) := fun m ↦
    (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans (and_congr_left' Finset.mem_range)
  obtain ⟨hv_ne, d, -, hd⟩ := hv
  have hv_fix : B i ⟨0, hr i⟩ *ᵥ v = v :=
    proj_mulVec_self_of_pow_eq_zero hlam hr hchar hB i hd
  have hS : S.Nonempty := ⟨0, (hmem_S 0).mpr ⟨hr i, ⟨v, by simp⟩⟩⟩
  have hm_lt : S.max' hS < r i := ((hmem_S (S.max' hS)).mp (S.max'_mem hS)).1
  have hj₀ : 1 + S.max' hS ≤ r i := by omega
  refine ⟨hS, hj₀, ?_, ?_⟩
  · intro m hm ⟨w, hw⟩
    rw [Matrix.mulVecLin_apply] at hw
    have hcomm : B i ⟨0, hr i⟩ * ((A - lam i • (1 : Matrix n n F)) ^ m) =
        ((A - lam i • (1 : Matrix n n F)) ^ m) * B i ⟨0, hr i⟩ :=
      (Commute.pow_right
        (resolventPFD_commute_sub_scalar hlam hchar hB i ⟨0, hr i⟩ (lam i)).symm m).eq
    have hv0 : v = 0 := by
      calc
        v = B i ⟨0, hr i⟩ *ᵥ v := hv_fix.symm
        _ = (B i ⟨0, hr i⟩ * ((A - lam i • 1) ^ m)) *ᵥ w := by rw [← hw, Matrix.mulVec_mulVec]
        _ = (((A - lam i • 1) ^ (m - r i)) *
              (((A - lam i • 1) ^ (r i)) * B i ⟨0, hr i⟩)) *ᵥ w := by
              rw [hcomm, ← Matrix.mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
        _ = 0 := by
              rw [resolventPFD_pow_top_mul_proj_eq_zero hlam hr hchar hB i,
                mul_zero, Matrix.zero_mulVec]
    exact hv_ne hv0
  · intro j hj
    obtain ⟨w, hw⟩ := ((hmem_S (S.max' hS)).mp (S.max'_mem hS)).2
    rw [Matrix.mulVecLin_apply] at hw
    have hj_le : j ≤ S.max' hS := by omega
    refine ⟨((A - lam i • (1 : Matrix n n F)) ^ (S.max' hS - j)) *ᵥ w, ?_⟩
    calc
      B i ⟨j, lt_of_lt_of_le hj hj₀⟩ *ᵥ (((A - lam i • 1) ^ (S.max' hS - j)) *ᵥ w)
          = (((A - lam i • 1) ^ j) * B i ⟨0, hr i⟩ *
              ((A - lam i • 1) ^ (S.max' hS - j))) *ᵥ w := by
              rw [resolventPFD_coeff_pow hlam hr hchar hB i ⟨j, lt_of_lt_of_le hj hj₀⟩,
                Matrix.mulVec_mulVec]
      _ = (B i ⟨0, hr i⟩ * ((A - lam i • 1) ^ (S.max' hS))) *ᵥ w := by
              have hcomm : ((A - lam i • (1 : Matrix n n F)) ^ j) * B i ⟨0, hr i⟩ =
                  B i ⟨0, hr i⟩ * ((A - lam i • (1 : Matrix n n F)) ^ j) :=
                (Commute.pow_left
                  (resolventPFD_commute_sub_scalar hlam hchar hB i ⟨0, hr i⟩ (lam i)) j).eq
              rw [hcomm, Matrix.mul_assoc, ← pow_add, Nat.add_sub_of_le hj_le]
      _ = B i ⟨0, hr i⟩ *ᵥ v := by rw [← Matrix.mulVec_mulVec, hw]
      _ = v := hv_fix

/-- Combined statement of Theorem 2.1 `(i)`–`(v)` for the resolvent partial fraction
decomposition of `A`. -/
theorem theorem_2_1 {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F)
    {k : ℕ} (lam : Fin k → F) (hlam : Function.Injective lam)
    (r : Fin k → ℕ) (hr : ∀ i, 0 < r i)
    (hchar : A.charpoly = charpolyFactorProd lam r) :
    ∃! B : ∀ i : Fin k, Fin (r i) → Matrix n n F,
      HasResolventPFD A lam r B ∧
      (∀ (i : Fin k) (m : n),
        matrixCol (B i ⟨r i - 1, Nat.sub_lt (hr i) Nat.one_pos⟩) m ≠ 0 →
        Module.End.HasEigenvector A.mulVecLin (lam i)
          (matrixCol (B i ⟨r i - 1, Nat.sub_lt (hr i) Nat.one_pos⟩) m)) ∧
      (∀ (i : Fin k) (j : Fin (r i)) (m : n),
        matrixCol (B i j) m ≠ 0 →
        ∃ d : ℕ, d ≤ r i - j.1 ∧ IsGenEigenvectorOfRank A (lam i) d (matrixCol (B i j) m)) ∧
      (∀ (i : Fin k) (m : n),
        matrixCol (B i ⟨0, hr i⟩) m ≠ 0 →
        ∃ (l : ℕ) (hlr : l ≤ r i), 1 ≤ l ∧
          (∀ (j : ℕ) (hj : j < r i), matrixCol (B i ⟨j, hj⟩) m ≠ 0 ↔ j < l) ∧
          IsGenEigenvectorChain A (lam i)
            (fun j : Fin l ↦ matrixCol (B i ⟨j.1, lt_of_lt_of_le j.2 hlr⟩) m)) ∧
      (∀ (i : Fin k) {v : n → F}, IsGenEigenvector A (lam i) v →
        let S := @Finset.filter ℕ
          (fun m ↦ v ∈ LinearMap.range (((A - lam i • (1 : Matrix n n F)) ^ m).mulVecLin))
          (Classical.decPred _) (Finset.range (r i))
        ∃ (hS : S.Nonempty) (hj₀ : 1 + S.max' hS ≤ r i),
          (∀ m : ℕ, r i ≤ m →
            v ∉ LinearMap.range (((A - lam i • (1 : Matrix n n F)) ^ m).mulVecLin)) ∧
          ∀ (j : ℕ) (hj : j < 1 + S.max' hS),
            v ∈ colSpace (B i ⟨j, lt_of_lt_of_le hj hj₀⟩)) := by
  obtain ⟨B₀, hB₀, huniq⟩ := theorem_2_1_i A lam hlam r hchar
  exact ⟨B₀, ⟨hB₀,
    fun i m hb ↦ theorem_2_1_ii A lam hlam r hr hchar hB₀ i m hb,
    fun i j m hb ↦ theorem_2_1_iii A lam hlam r hr hchar hB₀ i j m hb,
    fun i m hb ↦ theorem_2_1_iv A lam hlam r hr hchar hB₀ i m hb,
    fun i {v} hv ↦ theorem_2_1_v A lam hlam r hr hchar hB₀ i hv⟩,
    fun B hB ↦ huniq B hB.1⟩

/-- Remark 2.2: `B_{i, 1}` commutes with `A - λ_i I` and is idempotent (`B_{i, 1}^2 = B_{i, 1}`),
and consequently for every `1 ≤ m < r_i` (corresponding to `j = m + 1 ∈ {2, ..., r_i}`),
`B_{i, m + 1} = (A - λ_i I)^m B_{i, 1} = (A - λ_i I)^m B_{i, 1}^m = ((A - λ_i I) B_{i, 1})^m =
B_{i, 2}^m`. -/
theorem remark_2_2 {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (A : Matrix n n F) {k : ℕ} (lam : Fin k → F)
    (hlam : Function.Injective lam) (r : Fin k → ℕ) (hr : ∀ i, 0 < r i)
    (hchar : A.charpoly = charpolyFactorProd lam r)
    {B : ∀ i : Fin k, Fin (r i) → Matrix n n F} (hB : HasResolventPFD A lam r B)
    (i : Fin k) :
    ((A - lam i • (1 : Matrix n n F)) * B i ⟨0, hr i⟩ =
      B i ⟨0, hr i⟩ * (A - lam i • (1 : Matrix n n F))) ∧
    (B i ⟨0, hr i⟩ * B i ⟨0, hr i⟩ = B i ⟨0, hr i⟩) ∧
    ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm : m < r i),
      B i ⟨m, hm⟩ = ((A - lam i • (1 : Matrix n n F)) ^ m) * B i ⟨0, hr i⟩ ∧
      B i ⟨m, hm⟩ = ((A - lam i • (1 : Matrix n n F)) ^ m) * (B i ⟨0, hr i⟩ ^ m) ∧
      B i ⟨m, hm⟩ = (((A - lam i • (1 : Matrix n n F)) * B i ⟨0, hr i⟩) ^ m) ∧
      B i ⟨m, hm⟩ = (B i ⟨1, lt_of_le_of_lt hm1 hm⟩) ^ m := by
  have hcomm := resolventPFD_commute_sub_scalar hlam hchar hB i ⟨0, hr i⟩ (lam i)
  have hidem := resolventPFD_proj_idempotent hlam hr hchar hB i
  refine ⟨hcomm, hidem, ?_⟩
  intro m hm1 hm
  have hpow_idem : B i ⟨0, hr i⟩ ^ m = B i ⟨0, hr i⟩ := by
    revert hm
    induction hm1 with
    | refl => intro _; exact pow_one _
    | @step d _ ih => intro hm; rw [pow_succ, ih (Nat.lt_of_succ_lt hm), hidem]
  have h1 := resolventPFD_coeff_pow hlam hr hchar hB i ⟨m, hm⟩
  have h2 : B i ⟨m, hm⟩ = ((A - lam i • (1 : Matrix n n F)) ^ m) * (B i ⟨0, hr i⟩ ^ m) := by
    rw [hpow_idem, h1]
  have h3 : B i ⟨m, hm⟩ = (((A - lam i • (1 : Matrix n n F)) * B i ⟨0, hr i⟩) ^ m) := by
    rw [h2, (Commute.mul_pow hcomm m)]
  have h4 : B i ⟨m, hm⟩ = (B i ⟨1, lt_of_le_of_lt hm1 hm⟩) ^ m := by
    rw [h3, resolventPFD_coeff_recurrence hlam hr hchar hB i 0 (lt_of_le_of_lt hm1 hm)]
  exact ⟨h1, h2, h3, h4⟩

/-- Non-vacuity witness for Theorem 2.1 and Remark 2.2: the non-diagonalizable $2 \times 2$
complex Jordan block $A = \begin{pmatrix} 2 & 1 \\ 0 & 2 \end{pmatrix}$ satisfies all
hypotheses of `theorem_2_1` and `remark_2_2`, admits a resolvent partial fraction decomposition,
is not diagonalizable over $\mathbb{C}$, has rank-$2$ generalized eigenvector $[0, 1]^{\mathsf{T}}$,
and has rank-$1$ eigenvector $[1, 0]^{\mathsf{T}}$ for $\lambda = 2$. -/
theorem theorem_2_1_nonvacuous :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 1 → ℂ) (r : Fin 1 → ℕ)
      (B : ∀ i : Fin 1, Fin (r i) → Matrix (Fin 2) (Fin 2) ℂ),
      lam 0 = 2 ∧
      Function.Injective lam ∧
      (∀ i, 0 < r i) ∧
      A.charpoly = charpolyFactorProd lam r ∧
      HasResolventPFD A lam r B ∧
      (¬ ∃ (P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (d : Fin 2 → ℂ),
        (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * A * (P : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal d) ∧
      IsGenEigenvector A 2 ![0, 1] ∧
      IsGenEigenvectorOfRank A 2 2 ![0, 1] ∧
      IsGenEigenvectorOfRank A 2 1 ![1, 0] ∧
      Module.End.HasEigenvector A.mulVecLin 2 ![1, 0] := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 1], ![0, 2]]
  let lam : Fin 1 → ℂ := fun _ ↦ 2
  let r : Fin 1 → ℕ := fun _ ↦ 2
  let B : ∀ i : Fin 1, Fin (r i) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun _ j ↦ if j.1 = 0 then 1 else Matrix.of ![![0, 1], ![0, 0]]
  have hlam : Function.Injective lam := Function.injective_of_subsingleton lam
  have hr : ∀ i : Fin 1, 0 < r i := fun _ ↦ Nat.zero_lt_two
  have hchar : A.charpoly = charpolyFactorProd lam r := by
    rw [Matrix.charpoly_fin_two A, charpolyFactorProd_def, Fin.prod_univ_one]
    have htr : A.trace = 4 := by
      rw [Matrix.trace, Fin.sum_univ_two]
      dsimp [A, Matrix.diag]
      norm_num
    have hdet : A.det = 4 := by
      rw [Matrix.det_fin_two]
      dsimp [A]
      norm_num
    rw [htr, hdet]
    have hmul : (C (4 : ℂ) : ℂ[X]) = 2 * C 2 := by
      rw [← map_ofNat C 2, ← map_mul]
      norm_num
    have hsq : (C (4 : ℂ) : ℂ[X]) = C 2 ^ 2 := by
      rw [← map_pow]
      norm_num
    conv_lhs =>
      lhs
      rhs
      rw [hmul]
    rw [hsq]
    simp only [lam, r]
    ring
  have hPoly : HasResolventPolyPFD A lam r B := by
    rw [hasResolventPolyPFD_iff, Fin.sum_univ_one]
    change ∑ j : Fin 2, pfdBasisPoly lam r 0 (j.1 + 1) • (B 0 j).map C =
      ((X : ℂ[X]) • (1 : Matrix (Fin 2) (Fin 2) ℂ[X]) - A.map C).adjugate
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two]
    have hp1 : pfdBasisPoly lam r 0 1 = X - C 2 := by
      rw [pfdBasisPoly_def]
      have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
      rw [herase, Finset.prod_empty, mul_one]
      simp [lam, r]
    have hp2 : pfdBasisPoly lam r 0 2 = 1 := by
      rw [pfdBasisPoly_def]
      have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
      rw [herase, Finset.prod_empty, mul_one]
      simp [r]
    rw [hp1, hp2]
    refine Matrix.ext fun a b ↦ ?_
    dsimp only [A, B]
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
  have hB : HasResolventPFD A lam r B :=
    (hasResolventPFD_iff_hasResolventPolyPFD A lam r hchar B).mpr hPoly
  let N : Matrix (Fin 2) (Fin 2) ℂ := A - (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hN_eq : N = Matrix.of ![![0, 1], ![0, 0]] := by
    refine Matrix.ext fun a b ↦ ?_
    dsimp only [N, A]
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.of_apply]
    fin_cases a <;> fin_cases b <;> norm_num
  have hN2 : N * N = 0 := by
    refine Matrix.ext fun a b ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two, hN_eq]
    simp only [Matrix.of_apply, Matrix.zero_apply]
    fin_cases a <;> fin_cases b <;> simp
  have hnondiag : ¬ ∃ (P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (d : Fin 2 → ℂ),
      (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * A * (P : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal d := by
    rintro ⟨P, d, hdiag⟩
    let Pmat : Matrix (Fin 2) (Fin 2) ℂ := P
    let Qmat : Matrix (Fin 2) (Fin 2) ℂ := ↑(P⁻¹)
    have hPQ : Pmat * Qmat = 1 := Units.mul_inv P
    have hQP : Qmat * Pmat = 1 := Units.inv_mul P
    have hQNP : Qmat * N * Pmat = Matrix.diagonal (fun i ↦ d i - 2) := by
      calc
        Qmat * N * Pmat
            = Qmat * A * Pmat - (2 : ℂ) • (Qmat * Pmat) := by
              simp only [N, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = Matrix.diagonal d - (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
              rw [hdiag, hQP]
        _ = Matrix.diagonal (fun i ↦ d i - 2) := by
              ext a b
              by_cases hab : a = b <;> simp [hab]
    have hsq0 : (Qmat * N * Pmat) * (Qmat * N * Pmat) = 0 := by
      calc
        (Qmat * N * Pmat) * (Qmat * N * Pmat)
            = Qmat * N * (Pmat * Qmat) * N * Pmat := by simp only [Matrix.mul_assoc]
        _ = Qmat * (N * N) * Pmat := by rw [hPQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hN2, Matrix.mul_zero, Matrix.zero_mul]
    rw [hQNP, Matrix.diagonal_mul_diagonal] at hsq0
    have hd2 : (fun i : Fin 2 ↦ d i - 2) = 0 := by
      ext i
      have hii := congrFun (congrFun hsq0 i) i
      simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply] at hii
      exact mul_self_eq_zero.mp hii
    have hQNP0 : Qmat * N * Pmat = 0 := by
      rw [hQNP, hd2]
      simp
    have hN0 : N = 0 := by
      calc
        N = (Pmat * Qmat) * N * (Pmat * Qmat) := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
        _ = Pmat * (Qmat * N * Pmat) * Qmat := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hQNP0, Matrix.mul_zero, Matrix.zero_mul]
    have h01 := congrFun (congrFun hN0 0) 1
    rw [hN_eq, Matrix.of_apply, Matrix.zero_apply] at h01
    norm_num at h01
  have hv0_ne : (![0, 1] : Fin 2 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have hN_v0 : N *ᵥ ![0, 1] = ![1, 0] := by
    rw [hN_eq]
    ext a
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.of_apply]
    fin_cases a <;> simp
  have hN2_v0 : (N ^ 2) *ᵥ ![0, 1] = 0 := by
    rw [pow_two, hN2, Matrix.zero_mulVec]
  have hrank2 : IsGenEigenvectorOfRank A 2 2 ![0, 1] := by
    refine ⟨by omega, hv0_ne, hN2_v0, ?_⟩
    simp [N, hN_v0]
  have hgen2 : IsGenEigenvector A 2 ![0, 1] :=
    ⟨hv0_ne, 2, hrank2.1, hrank2.2.2.1⟩
  have hv1_ne : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hN_v1 : N *ᵥ ![1, 0] = 0 := by
    rw [hN_eq]
    ext a
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.of_apply]
    fin_cases a <;> simp
  have hrank1 : IsGenEigenvectorOfRank A 2 1 ![1, 0] :=
    ⟨le_rfl, hv1_ne, by simpa [N] using hN_v1, by simp⟩
  have heig1 : Module.End.HasEigenvector A.mulVecLin 2 ![1, 0] := by
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    refine ⟨sub_eq_zero.mp ?_, hv1_ne⟩
    simpa [N, Matrix.sub_mulVec, Matrix.smul_mulVec] using hN_v1
  exact ⟨A, lam, r, B, rfl, hlam, hr, hchar, hB, hnondiag, hgen2, hrank2, hrank1, heig1⟩

end MainTheorems

end Papers.arxiv_2507_09661

end
