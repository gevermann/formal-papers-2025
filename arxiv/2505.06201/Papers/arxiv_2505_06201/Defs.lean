module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vidya Sagar, Shikha Patel, and Shayan Srinivasa
Garani, "Decoding Algorithms for Two-dimensional Constacyclic Codes over $\mathbb{F}_q$",
arXiv:2505.06201 (v1), https://arxiv.org/abs/2505.06201. Original paper copyright (c) 2025 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2505_06201/README.md.
-/

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Matrix.Basic
public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Preliminaries: Two-Dimensional Arrays, Shifts, and Bivariate Polynomials

This module formalizes the core 1-D and 2-D code carriers, bivariate polynomial representation
$\mathcal{P}[\Omega]$, evaluation maps, column/row constacyclic shifts, and row/column projection
codes (Definitions 1–4, Definition 6, and Theorems 10–11) of `arXiv:2505.06201v1` on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2505_06201.isCyclicCode1D_iff` and
  `Papers.arxiv_2505_06201.isConstacyclicCode1D_iff`: canonical bridges to `TauCeti.IsCyclicCode`
  and `TauCeti.IsConstacyclicCode` (Definitions 1 and 2).
* `Papers.arxiv_2505_06201.IsTwoDimCode` and `Papers.arxiv_2505_06201.TwoDimLinearCode`:
  2-D codes and 2-D linear codes of area $M \times N$ over $R$ (Definitions 3 and 4), together with
  `Papers.arxiv_2505_06201.matrixFlattenLinearEquiv`, `Papers.arxiv_2505_06201.minDist2D`, and
  `Papers.arxiv_2505_06201.arrayInnerProd`.
* `Papers.arxiv_2505_06201.arrayToMvPoly`, `Papers.arxiv_2505_06201.bivarPolySpace`,
  `Papers.arxiv_2505_06201.evalArray`, `Papers.arxiv_2505_06201.rowPoly`, and
  `Papers.arxiv_2505_06201.colPoly`: bivariate polynomial space $\mathcal{P}[\Omega]$, evaluation
  $c(a, b)$, and row/column univariate polynomials.
* `Papers.arxiv_2505_06201.colConstacyclicShift`,
  `Papers.arxiv_2505_06201.rowConstacyclicShift`,
  `Papers.arxiv_2505_06201.IsColConstacyclicCode`,
  `Papers.arxiv_2505_06201.IsRowConstacyclicCode`, and
  `Papers.arxiv_2505_06201.IsConstacyclicCode2D`: column/row shifts and 2-D
  $(\lambda_1, \lambda_2)$-constacyclic codes (Definition 6).
* `Papers.arxiv_2505_06201.rowCode`, `Papers.arxiv_2505_06201.colCode`,
  `Papers.arxiv_2505_06201.isConstacyclicCode_rowCode`, and
  `Papers.arxiv_2505_06201.isConstacyclicCode_colCode`: row and column projection codes (Theorems
  10 and 11).

## Source correspondence

* Section 2 (`\label{section2}`, lines 125–188):
  * Definition 1 (lines 125–128): `TauCeti.IsCyclicCode`, `isCyclicCode1D_iff`.
  * Definition 2 (lines 131–134): `TauCeti.IsConstacyclicCode`, `isConstacyclicCode1D_iff`,
    `TauCeti.isConstacyclicCode_one_iff_isCyclicCode`.
  * Definition 3 (lines 151–153): `IsTwoDimCode`.
  * Definition 4 (lines 154–156): `TwoDimLinearCode`, `twoDimCodeToLinearCode`.
  * Definition 6 (lines 186–188): `IsColConstacyclicCode`, `IsRowConstacyclicCode`,
    `IsConstacyclicCode2D`, `isConstacyclicCode2D_one_one_iff`.
* Section 5, Theorem 10 (`\label{2Dto1D}`, lines 877–883) and Theorem 11 (`\label{2Dto1Dcol}`,
  lines 884–889): `isConstacyclicCode_rowCode`, `isConstacyclicCode_colCode`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06201

open Matrix

/-! ### 1-D Cyclic and $\lambda$-Constacyclic Canonical Carrier Bridges (Definitions 1 & 2) -/

section OneDimBridges

variable {R : Type*} [CommRing R]

/-- Definition 1 (lines 125–128): a linear code `C : TauCeti.LinearCode R (Fin (m + 1))` is cyclic
(`TauCeti.IsCyclicCode C`) if and only if for every codeword `c ∈ C`, its right cyclic shift
`(c_m, c_0, …, c_{m-1})` lies in `C`. -/
theorem isCyclicCode1D_iff {m : ℕ} (C : TauCeti.LinearCode R (Fin (m + 1))) :
    TauCeti.IsCyclicCode C ↔
      ∀ c ∈ C, (Fin.cons (c (Fin.last m)) (fun i : Fin m ↦ c i.castSucc)) ∈ C := by
  rw [TauCeti.isCyclicCode_iff]
  refine forall₂_congr fun c _ ↦ ?_
  have hEq : TauCeti.cyclicShift R (m + 1) c =
      Fin.cons (c (Fin.last m)) (fun i : Fin m ↦ c i.castSucc) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp
  rw [hEq]

/-- Definition 2 (lines 131–133): for `μ : Rˣ`, a linear code
`C : TauCeti.LinearCode R (Fin (m + 1))` is `μ`-constacyclic (`TauCeti.IsConstacyclicCode μ C`) if
and only if for every codeword `c ∈ C`, `(μ * c_m, c_0, …, c_{m-1})` lies in `C`. -/
theorem isConstacyclicCode1D_iff {m : ℕ} (μ : Rˣ) (C : TauCeti.LinearCode R (Fin (m + 1))) :
    TauCeti.IsConstacyclicCode μ C ↔
      ∀ c ∈ C, (Fin.cons ((μ : R) * c (Fin.last m)) (fun i : Fin m ↦ c i.castSucc)) ∈ C := by
  rw [TauCeti.isConstacyclicCode_iff]
  refine forall₂_congr fun c _ ↦ ?_
  have hEq : TauCeti.constacyclicShift R (m + 1) μ c =
      Fin.cons ((μ : R) * c (Fin.last m)) (fun i : Fin m ↦ c i.castSucc) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [mul_comm]
    · intro j; simp
  rw [hEq]

end OneDimBridges

/-! ### 2-D Arrays, Flattening to `TauCeti.LinearCode`, and Inner Product (Definitions 3 & 4) -/

section TwoDimCodes

/-- Definition 3 (lines 151–153): a two-dimensional code over `R` of area `M × N` is a non-empty
subset of `Matrix (Fin M) (Fin N) R`. -/
def IsTwoDimCode {R : Type*} {M N : ℕ} (C : Set (Matrix (Fin M) (Fin N) R)) : Prop :=
  C.Nonempty

@[simp, grind =]
theorem isTwoDimCode_iff {R : Type*} {M N : ℕ} {C : Set (Matrix (Fin M) (Fin N) R)} :
    IsTwoDimCode C ↔ C.Nonempty := by
  rfl

/-- Definition 4 (lines 154–156): a two-dimensional (2-D) linear code of area `M × N` over `R` is
an `R`-linear subspace of `Matrix (Fin M) (Fin N) R`. -/
abbrev TwoDimLinearCode (R : Type*) [Semiring R] (M N : ℕ) :=
  Submodule R (Matrix (Fin M) (Fin N) R)

/-- Linear equivalence flattening an `M × N` array `Matrix (Fin M) (Fin N) R` into a coordinate
vector indexed by `Ω = Fin M × Fin N`. -/
def matrixFlattenLinearEquiv (R : Type*) [Semiring R] (M N : ℕ) :
    Matrix (Fin M) (Fin N) R ≃ₗ[R] (Fin M × Fin N → R) where
  toFun c p := c p.1 p.2
  invFun v := Matrix.of fun i j ↦ v (i, j)
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl
  left_inv _ := by ext i j; rfl
  right_inv _ := by ext ⟨i, j⟩; rfl

theorem matrixFlattenLinearEquiv_def (R : Type*) [Semiring R] (M N : ℕ) :
    matrixFlattenLinearEquiv R M N =
      { toFun := fun c p ↦ c p.1 p.2
        invFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := by
  rfl

@[simp, grind =]
theorem matrixFlattenLinearEquiv_apply {R : Type*} [Semiring R] {M N : ℕ}
    (c : Matrix (Fin M) (Fin N) R) (p : Fin M × Fin N) :
    matrixFlattenLinearEquiv R M N c p = c p.1 p.2 := by
  rfl

@[simp, grind =]
theorem matrixFlattenLinearEquiv_symm_apply {R : Type*} [Semiring R] {M N : ℕ}
    (v : Fin M × Fin N → R) (i : Fin M) (j : Fin N) :
    (matrixFlattenLinearEquiv R M N).symm v i j = v (i, j) := by
  rfl

/-- Order-preserving equivalence between `TwoDimLinearCode R M N` and `TauCeti.LinearCode R`. -/
def twoDimCodeToLinearCode (R : Type*) [Semiring R] (M N : ℕ) :
    TwoDimLinearCode R M N ≃o TauCeti.LinearCode R (Fin M × Fin N) :=
  Submodule.orderIsoMapComap (matrixFlattenLinearEquiv R M N)

@[simp, grind =]
theorem mem_twoDimCodeToLinearCode_iff {R : Type*} [Semiring R] {M N : ℕ}
    (C : TwoDimLinearCode R M N) (c : Matrix (Fin M) (Fin N) R) :
    matrixFlattenLinearEquiv R M N c ∈ twoDimCodeToLinearCode R M N C ↔ c ∈ C := by
  change matrixFlattenLinearEquiv R M N c ∈ C.map (matrixFlattenLinearEquiv R M N).toLinearMap ↔ _
  simp

/-- Hamming weight of an `M × N` array over `R`, defined via `hammingNorm` on `Fin M × Fin N`. -/
def arrayHammingWeight {R : Type*} [Zero R] [DecidableEq R] {M N : ℕ}
    (c : Matrix (Fin M) (Fin N) R) : ℕ :=
  hammingNorm (fun p : Fin M × Fin N ↦ c p.1 p.2)

@[simp, grind =]
theorem arrayHammingWeight_eq_hammingNorm_flatten {R : Type*} [Semiring R] [DecidableEq R]
    {M N : ℕ} (c : Matrix (Fin M) (Fin N) R) :
    arrayHammingWeight c = hammingNorm (matrixFlattenLinearEquiv R M N c) := by
  rfl

/-- Minimum Hamming distance $d_{\min}(\mathcal{C})$ of a 2-D linear code `C`. -/
noncomputable def minDist2D {R : Type*} [Semiring R] [DecidableEq R] {M N : ℕ}
    (C : TwoDimLinearCode R M N) : ℕ :=
  Set.hammingMinDist (twoDimCodeToLinearCode R M N C : Set (Fin M × Fin N → R))

theorem minDist2D_def {R : Type*} [Semiring R] [DecidableEq R] {M N : ℕ}
    (C : TwoDimLinearCode R M N) :
    minDist2D C =
      Set.hammingMinDist (twoDimCodeToLinearCode R M N C : Set (Fin M × Fin N → R)) := by
  rfl

/-- Component-wise inner product $A \odot B = \sum_{i,j} A_{i,j} B_{i,j}$ (line 1093). -/
def arrayInnerProd {R : Type*} [Semiring R] {M N : ℕ}
    (A B : Matrix (Fin M) (Fin N) R) : R :=
  ∑ i : Fin M, ∑ j : Fin N, A i j * B i j

@[simp, grind =]
theorem arrayInnerProd_apply {R : Type*} [Semiring R] {M N : ℕ}
    (A B : Matrix (Fin M) (Fin N) R) :
    arrayInnerProd A B = ∑ i : Fin M, ∑ j : Fin N, A i j * B i j := by
  rfl

theorem arrayInnerProd_eq_dotProduct_flatten {R : Type*} [Semiring R] {M N : ℕ}
    (A B : Matrix (Fin M) (Fin N) R) :
    arrayInnerProd A B =
      matrixFlattenLinearEquiv R M N A ⬝ᵥ matrixFlattenLinearEquiv R M N B := by
  simp [arrayInnerProd, dotProduct, Fintype.sum_prod_type]

/-- Hamming distance $d_H(c, c') = w_H(c - c')$ between two `M × N` arrays (Section 2, line 135).
-/
def arrayHammingDist {R : Type*} [AddGroup R] [DecidableEq R] {M N : ℕ}
    (c₁ c₂ : Matrix (Fin M) (Fin N) R) : ℕ :=
  arrayHammingWeight (c₁ - c₂)

@[simp, grind =]
theorem arrayHammingDist_eq_hammingWeight_sub {R : Type*} [AddGroup R] [DecidableEq R] {M N : ℕ}
    (c₁ c₂ : Matrix (Fin M) (Fin N) R) :
    arrayHammingDist c₁ c₂ = arrayHammingWeight (c₁ - c₂) := by
  rfl

/-- Euclidean dual $\mathcal{C}^\perp$ of a 2-D linear code `C` (Section 2, line 137), defined via
`Submodule.euclideanDual` on flattened codewords. -/
noncomputable def twoDimDual (R : Type*) [CommSemiring R] (M N : ℕ)
    (C : TwoDimLinearCode R M N) : TwoDimLinearCode R M N :=
  (twoDimCodeToLinearCode R M N).symm (twoDimCodeToLinearCode R M N C).euclideanDual

@[simp, grind =]
theorem mem_twoDimDual_iff {R : Type*} [CommRing R] {M N : ℕ}
    (C : TwoDimLinearCode R M N) (c : Matrix (Fin M) (Fin N) R) :
    c ∈ twoDimDual R M N C ↔ ∀ c' ∈ C, arrayInnerProd c c' = 0 := by
  change matrixFlattenLinearEquiv R M N c ∈
      (twoDimCodeToLinearCode R M N C).euclideanDual ↔ _
  rw [Submodule.mem_euclideanDual']
  refine ⟨fun h c' hc' ↦ ?_, fun h y hy ↦ ?_⟩
  · rw [arrayInnerProd_eq_dotProduct_flatten]
    exact h _ ((mem_twoDimCodeToLinearCode_iff C c').mpr hc')
  · obtain ⟨c', hc', rfl⟩ :=
      (Submodule.mem_map).mp (show y ∈ C.map (matrixFlattenLinearEquiv R M N).toLinearMap from hy)
    rw [LinearEquiv.coe_toLinearMap, ← arrayInnerProd_eq_dotProduct_flatten]
    exact h c' hc'

/-- Self-orthogonality $\mathcal{C} \subseteq \mathcal{C}^\perp$ of a 2-D linear code (line 137),
bridging to `Submodule.IsSelfOrthogonal`. -/
def IsSelfOrthogonal2D {R : Type*} [CommSemiring R] {M N : ℕ}
    (C : TwoDimLinearCode R M N) : Prop :=
  (twoDimCodeToLinearCode R M N C).IsSelfOrthogonal

@[simp, grind =]
theorem isSelfOrthogonal2D_iff {R : Type*} [CommRing R] {M N : ℕ}
    (C : TwoDimLinearCode R M N) :
    IsSelfOrthogonal2D C ↔ ∀ c ∈ C, ∀ c' ∈ C, arrayInnerProd c c' = 0 := by
  change (twoDimCodeToLinearCode R M N C).IsSelfOrthogonal ↔ _
  rw [Submodule.isSelfOrthogonal_iff]
  refine ⟨fun h c hc c' hc' ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · rw [arrayInnerProd_eq_dotProduct_flatten]
    exact h _ ((mem_twoDimCodeToLinearCode_iff C c).mpr hc)
      _ ((mem_twoDimCodeToLinearCode_iff C c').mpr hc')
  · obtain ⟨c, hc, rfl⟩ :=
      (Submodule.mem_map).mp (show x ∈ C.map (matrixFlattenLinearEquiv R M N).toLinearMap from hx)
    obtain ⟨c', hc', rfl⟩ :=
      (Submodule.mem_map).mp (show y ∈ C.map (matrixFlattenLinearEquiv R M N).toLinearMap from hy)
    rw [LinearEquiv.coe_toLinearMap, ← arrayInnerProd_eq_dotProduct_flatten]
    exact h c hc c' hc'

/-- Self-duality $\mathcal{C} = \mathcal{C}^\perp$ of a 2-D linear code (line 137), bridging to
`Submodule.IsSelfDual`. -/
def IsSelfDual2D {R : Type*} [CommSemiring R] {M N : ℕ}
    (C : TwoDimLinearCode R M N) : Prop :=
  (twoDimCodeToLinearCode R M N C).IsSelfDual

@[simp, grind =]
theorem isSelfDual2D_iff {R : Type*} [CommSemiring R] {M N : ℕ}
    (C : TwoDimLinearCode R M N) :
    IsSelfDual2D C ↔ C = twoDimDual R M N C := by
  change (twoDimCodeToLinearCode R M N C).IsSelfDual ↔
      C = (twoDimCodeToLinearCode R M N).symm (twoDimCodeToLinearCode R M N C).euclideanDual
  rw [Submodule.isSelfDual_iff, OrderIso.eq_symm_apply, eq_comm]

end TwoDimCodes

/-! ### Bivariate Polynomial Representation $\mathcal{P}[\Omega]$ and Evaluation -/

section BivarPoly

/-- Linear map sending `c : Matrix (Fin M) (Fin N) R` to its bivariate polynomial
$c(x, y) = \sum_{i=0}^{M-1} \sum_{j=0}^{N-1} c_{i,j} x^i y^j$ (Eq. (3), line 148). -/
noncomputable def arrayToMvPoly {R : Type*} [CommSemiring R] {M N : ℕ} :
    Matrix (Fin M) (Fin N) R →ₗ[R] MvPolynomial (Fin 2) R where
  toFun c :=
    ∑ i : Fin M, ∑ j : Fin N,
      MvPolynomial.C (c i j) * MvPolynomial.X 0 ^ (i : ℕ) * MvPolynomial.X 1 ^ (j : ℕ)
  map_add' _ _ := by
    simp only [Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, mul_assoc,
      MvPolynomial.smul_eq_C_mul, Finset.mul_sum]

@[simp, grind =]
theorem arrayToMvPoly_apply {R : Type*} [CommSemiring R] {M N : ℕ}
    (c : Matrix (Fin M) (Fin N) R) :
    arrayToMvPoly c =
      ∑ i : Fin M, ∑ j : Fin N,
        MvPolynomial.C (c i j) * MvPolynomial.X 0 ^ (i : ℕ) * MvPolynomial.X 1 ^ (j : ℕ) := by
  rfl

/-- The bounded-bidegree polynomial subspace $\mathcal{P}[\Omega] \subseteq R[x, y]$ (Eq. (2)). -/
noncomputable def bivarPolySpace (R : Type*) [CommSemiring R] (M N : ℕ) :
    Submodule R (MvPolynomial (Fin 2) R) :=
  LinearMap.range (arrayToMvPoly (R := R) (M := M) (N := N))

@[simp, grind =]
theorem mem_bivarPolySpace_iff {R : Type*} [CommSemiring R] {M N : ℕ}
    {f : MvPolynomial (Fin 2) R} :
    f ∈ bivarPolySpace R M N ↔ ∃ c : Matrix (Fin M) (Fin N) R, arrayToMvPoly c = f := by
  rfl

/-- Extracting the $(i, j)$ monomial coefficient from `arrayToMvPoly c` recovers `c i j`. -/
theorem lcoeff_arrayToMvPoly {R : Type*} [CommSemiring R] {M N : ℕ}
    (c : Matrix (Fin M) (Fin N) R) (i : Fin M) (j : Fin N) :
    MvPolynomial.lcoeff R (Finsupp.single (0 : Fin 2) (i : ℕ) + Finsupp.single (1 : Fin 2) (j : ℕ))
      (arrayToMvPoly c) = c i j := by
  rw [arrayToMvPoly_apply]
  simp only [map_sum, MvPolynomial.lcoeff_apply, mul_assoc, MvPolynomial.coeff_C_mul,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      split_ifs with h
      · exfalso
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
        exact hj' (Fin.ext (by simpa using h1))
      · exact mul_zero _
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    split_ifs with h
    · exfalso
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      exact hi' (Fin.ext (by simpa using h0))
    · exact mul_zero _
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- The bivariate polynomial map `arrayToMvPoly` is injective. -/
theorem arrayToMvPoly_injective {R : Type*} [CommSemiring R] {M N : ℕ} :
    Function.Injective (arrayToMvPoly (R := R) (M := M) (N := N)) := by
  intro a b hab
  ext i j
  have h := congrArg (MvPolynomial.lcoeff R
    (Finsupp.single (0 : Fin 2) (i : ℕ) + Finsupp.single (1 : Fin 2) (j : ℕ))) hab
  exact (lcoeff_arrayToMvPoly a i j).symm.trans (h.trans (lcoeff_arrayToMvPoly b i j))

/-- Evaluating $c(x, y)$ at `(a, b) : E × E`:
$c(a, b) = \sum_{i=0}^{M-1} \sum_{j=0}^{N-1} c_{i,j} a^i b^j$. -/
def evalArray {R E : Type*} [CommSemiring R] [CommSemiring E] [Algebra R E] {M N : ℕ}
    (c : Matrix (Fin M) (Fin N) R) (a b : E) : E :=
  ∑ i : Fin M, ∑ j : Fin N, algebraMap R E (c i j) * a ^ (i : ℕ) * b ^ (j : ℕ)

theorem evalArray_def {R E : Type*} [CommSemiring R] [CommSemiring E] [Algebra R E] {M N : ℕ}
    (c : Matrix (Fin M) (Fin N) R) (a b : E) :
    evalArray c a b =
      ∑ i : Fin M, ∑ j : Fin N, algebraMap R E (c i j) * a ^ (i : ℕ) * b ^ (j : ℕ) := by
  rfl

theorem evalArray_eq_aeval {R E : Type*} [CommSemiring R] [CommSemiring E] [Algebra R E] {M N : ℕ}
    (c : Matrix (Fin M) (Fin N) R) (a b : E) :
    evalArray c a b = MvPolynomial.aeval ![a, b] (arrayToMvPoly c) := by
  simp [evalArray, arrayToMvPoly_apply, map_sum]

@[simp, grind =]
theorem evalArray_zero {R E : Type*} [CommSemiring R] [CommSemiring E] [Algebra R E] {M N : ℕ}
    (a b : E) :
    evalArray (0 : Matrix (Fin M) (Fin N) R) a b = 0 := by
  simp [evalArray]

@[simp, grind =]
theorem evalArray_add {R E : Type*} [CommSemiring R] [CommSemiring E] [Algebra R E] {M N : ℕ}
    (c₁ c₂ : Matrix (Fin M) (Fin N) R) (a b : E) :
    evalArray (c₁ + c₂) a b = evalArray c₁ a b + evalArray c₂ a b := by
  simp [evalArray, map_add, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem evalArray_sub {R E : Type*} [CommRing R] [CommRing E] [Algebra R E] {M N : ℕ}
    (c₁ c₂ : Matrix (Fin M) (Fin N) R) (a b : E) :
    evalArray (c₁ - c₂) a b = evalArray c₁ a b - evalArray c₂ a b := by
  simp [evalArray, map_sub, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =]
theorem evalArray_smul {R E : Type*} [CommSemiring R] [CommSemiring E] [Algebra R E] {M N : ℕ}
    (r : R) (c : Matrix (Fin M) (Fin N) R) (a b : E) :
    evalArray (r • c) a b = algebraMap R E r * evalArray c a b := by
  simp [evalArray, mul_assoc, Finset.mul_sum]

/-- Univariate polynomial $r_i(y) = \sum_{j=0}^{N-1} r_{i,j} y^j$ of the `i`-th row of `r`
(Theorem 12(1), line 898). -/
noncomputable def rowPoly {R : Type*} [Semiring R] {M N : ℕ}
    (r : Matrix (Fin M) (Fin N) R) (i : Fin M) : Polynomial R :=
  TauCeti.codewordToPoly (r i)

@[simp, grind =]
theorem rowPoly_apply {R : Type*} [Semiring R] {M N : ℕ}
    (r : Matrix (Fin M) (Fin N) R) (i : Fin M) :
    rowPoly r i = TauCeti.codewordToPoly (r i) := by
  rfl

/-- Univariate polynomial $r_j(x) = \sum_{i=0}^{M-1} r_{i,j} x^i$ of the `j`-th column of `r`
(Theorem 12(2), line 905). -/
noncomputable def colPoly {R : Type*} [Semiring R] {M N : ℕ}
    (r : Matrix (Fin M) (Fin N) R) (j : Fin N) : Polynomial R :=
  TauCeti.codewordToPoly (fun i ↦ r i j)

@[simp, grind =]
theorem colPoly_apply {R : Type*} [Semiring R] {M N : ℕ}
    (r : Matrix (Fin M) (Fin N) R) (j : Fin N) :
    colPoly r j = TauCeti.codewordToPoly (fun i ↦ r i j) := by
  rfl

end BivarPoly

/-! ### Column/Row Shifts, 2-D Constacyclic Codes, and Row/Column Projections (Def 6, Thms 10–11) -/

section Constacyclic2D

/-- Column `μ₁`-constacyclic shift $c_{\lambda_1}$ on `Matrix (Fin M) (Fin N) R` (lines 168–176). -/
def colConstacyclicShift (R : Type*) [Semiring R] (M N : ℕ) (μ₁ : Rˣ) :
    Matrix (Fin M) (Fin N) R →ₗ[R] Matrix (Fin M) (Fin N) R where
  toFun c := Matrix.of fun i j ↦ TauCeti.constacyclicShift R M μ₁ (fun k ↦ c k j) i
  map_add' a b := by
    ext i j
    exact congrFun ((TauCeti.constacyclicShift R M μ₁).map_add (fun k ↦ a k j) (fun k ↦ b k j)) i
  map_smul' r a := by
    ext i j
    exact congrFun ((TauCeti.constacyclicShift R M μ₁).map_smul r (fun k ↦ a k j)) i

@[simp, grind =]
theorem colConstacyclicShift_apply {R : Type*} [Semiring R] {M N : ℕ} (μ₁ : Rˣ)
    (c : Matrix (Fin M) (Fin N) R) (i : Fin M) (j : Fin N) :
    colConstacyclicShift R M N μ₁ c i j =
      TauCeti.constacyclicShift R M μ₁ (fun k ↦ c k j) i := by
  rfl

/-- Row `μ₂`-constacyclic shift $c_{\lambda_2}$ on `Matrix (Fin M) (Fin N) R` (lines 177–184). -/
def rowConstacyclicShift (R : Type*) [Semiring R] (M N : ℕ) (μ₂ : Rˣ) :
    Matrix (Fin M) (Fin N) R →ₗ[R] Matrix (Fin M) (Fin N) R where
  toFun c := Matrix.of fun i j ↦ TauCeti.constacyclicShift R N μ₂ (c i) j
  map_add' a b := by
    ext i j
    exact congrFun ((TauCeti.constacyclicShift R N μ₂).map_add (a i) (b i)) j
  map_smul' r a := by
    ext i j
    exact congrFun ((TauCeti.constacyclicShift R N μ₂).map_smul r (a i)) j

@[simp, grind =]
theorem rowConstacyclicShift_apply {R : Type*} [Semiring R] {M N : ℕ} (μ₂ : Rˣ)
    (c : Matrix (Fin M) (Fin N) R) (i : Fin M) (j : Fin N) :
    rowConstacyclicShift R M N μ₂ c i j = TauCeti.constacyclicShift R N μ₂ (c i) j := by
  rfl

/-- Column and row constacyclic shifts commute on `Matrix (Fin M) (Fin N) R`. -/
theorem colConstacyclicShift_comm_rowConstacyclicShift {R : Type*} [CommSemiring R] {M N : ℕ}
    (μ₁ μ₂ : Rˣ) (c : Matrix (Fin M) (Fin N) R) :
    colConstacyclicShift R M N μ₁ (rowConstacyclicShift R M N μ₂ c) =
      rowConstacyclicShift R M N μ₂ (colConstacyclicShift R M N μ₁ c) := by
  ext i j
  simp only [colConstacyclicShift_apply, rowConstacyclicShift_apply,
    TauCeti.constacyclicShift_apply]
  split_ifs <;> ring

/-- A 2-D linear code `C` is column `μ₁`-constacyclic (lines 168–176) if it is closed under
`colConstacyclicShift R M N μ₁`. -/
def IsColConstacyclicCode {R : Type*} [Semiring R] {M N : ℕ} (μ₁ : Rˣ)
    (C : TwoDimLinearCode R M N) : Prop :=
  ∀ c ∈ C, colConstacyclicShift R M N μ₁ c ∈ C

@[simp, grind =]
theorem isColConstacyclicCode_iff {R : Type*} [Semiring R] {M N : ℕ} {μ₁ : Rˣ}
    {C : TwoDimLinearCode R M N} :
    IsColConstacyclicCode μ₁ C ↔ ∀ c ∈ C, colConstacyclicShift R M N μ₁ c ∈ C := by
  rfl

/-- A 2-D linear code `C` is row `μ₂`-constacyclic (lines 177–184) if it is closed under
`rowConstacyclicShift R M N μ₂`. -/
def IsRowConstacyclicCode {R : Type*} [Semiring R] {M N : ℕ} (μ₂ : Rˣ)
    (C : TwoDimLinearCode R M N) : Prop :=
  ∀ c ∈ C, rowConstacyclicShift R M N μ₂ c ∈ C

@[simp, grind =]
theorem isRowConstacyclicCode_iff {R : Type*} [Semiring R] {M N : ℕ} {μ₂ : Rˣ}
    {C : TwoDimLinearCode R M N} :
    IsRowConstacyclicCode μ₂ C ↔ ∀ c ∈ C, rowConstacyclicShift R M N μ₂ c ∈ C := by
  rfl

/-- Definition 6 (lines 186–188): a 2-D linear code `C` of area `M × N` is a 2-D
`(μ₁, μ₂)`-constacyclic code if it is both column `μ₁`-constacyclic and row `μ₂`-constacyclic. -/
def IsConstacyclicCode2D {R : Type*} [Semiring R] {M N : ℕ} (μ₁ μ₂ : Rˣ)
    (C : TwoDimLinearCode R M N) : Prop :=
  IsColConstacyclicCode μ₁ C ∧ IsRowConstacyclicCode μ₂ C

@[simp, grind =]
theorem isConstacyclicCode2D_iff {R : Type*} [Semiring R] {M N : ℕ} {μ₁ μ₂ : Rˣ}
    {C : TwoDimLinearCode R M N} :
    IsConstacyclicCode2D μ₁ μ₂ C ↔ IsColConstacyclicCode μ₁ C ∧ IsRowConstacyclicCode μ₂ C := by
  rfl

/-- A two-dimensional cyclic (TDC) code (`IsCyclicCode2D C`) is closed under column and row cyclic
shifts (Definition 6, line 188). -/
def IsCyclicCode2D {R : Type*} [Semiring R] {M N : ℕ} (C : TwoDimLinearCode R M N) : Prop :=
  (∀ c ∈ C, (Matrix.of fun i j ↦ TauCeti.cyclicShift R M (fun k ↦ c k j) i) ∈ C) ∧
    (∀ c ∈ C, (Matrix.of fun i j ↦ TauCeti.cyclicShift R N (c i) j) ∈ C)

/-- When `μ₁ = 1` and `μ₂ = 1`, `IsConstacyclicCode2D 1 1 C` coincides with `IsCyclicCode2D C`. -/
theorem isConstacyclicCode2D_one_one_iff {R : Type*} [Semiring R] {M N : ℕ}
    (C : TwoDimLinearCode R M N) :
    IsConstacyclicCode2D (1 : Rˣ) (1 : Rˣ) C ↔ IsCyclicCode2D C := by
  simp [IsConstacyclicCode2D, IsColConstacyclicCode, IsRowConstacyclicCode, IsCyclicCode2D,
    colConstacyclicShift, rowConstacyclicShift]

/-- Linear projection extracting the `i`-th row of an `M × N` array. -/
def rowProjLinearMap (R : Type*) [Semiring R] (M N : ℕ) (i : Fin M) :
    Matrix (Fin M) (Fin N) R →ₗ[R] (Fin N → R) where
  toFun c := c i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem rowProjLinearMap_apply {R : Type*} [Semiring R] {M N : ℕ} (i : Fin M)
    (c : Matrix (Fin M) (Fin N) R) :
    rowProjLinearMap R M N i c = c i := by
  rfl

/-- Linear projection extracting the `j`-th column of an `M × N` array. -/
def colProjLinearMap (R : Type*) [Semiring R] (M N : ℕ) (j : Fin N) :
    Matrix (Fin M) (Fin N) R →ₗ[R] (Fin M → R) where
  toFun c i := c i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem colProjLinearMap_apply {R : Type*} [Semiring R] {M N : ℕ} (j : Fin N)
    (c : Matrix (Fin M) (Fin N) R) (i : Fin M) :
    colProjLinearMap R M N j c i = c i j := by
  rfl

/-- The 1-D linear code $W_i \subseteq R^N$ formed by the `i`-th rows of codewords of `C`. -/
def rowCode {R : Type*} [Semiring R] {M N : ℕ} (C : TwoDimLinearCode R M N) (i : Fin M) :
    TauCeti.LinearCode R (Fin N) :=
  C.map (rowProjLinearMap R M N i)

@[simp, grind =]
theorem mem_rowCode_iff {R : Type*} [Semiring R] {M N : ℕ} (C : TwoDimLinearCode R M N)
    (i : Fin M) (w : Fin N → R) :
    w ∈ rowCode C i ↔ ∃ c ∈ C, c i = w := by
  rfl

/-- The 1-D linear code $Z_j \subseteq R^M$ formed by the `j`-th columns of codewords of `C`. -/
def colCode {R : Type*} [Semiring R] {M N : ℕ} (C : TwoDimLinearCode R M N) (j : Fin N) :
    TauCeti.LinearCode R (Fin M) :=
  C.map (colProjLinearMap R M N j)

@[simp, grind =]
theorem mem_colCode_iff {R : Type*} [Semiring R] {M N : ℕ} (C : TwoDimLinearCode R M N)
    (j : Fin N) (z : Fin M → R) :
    z ∈ colCode C j ↔ ∃ c ∈ C, (fun i ↦ c i j) = z := by
  rfl

/-- Theorem 10 (`\label{2Dto1D}`, lines 877–883): for a 2-D `(μ₁, μ₂)`-constacyclic code `C`, each
row projection $W_i$ (`rowCode C i`) is a 1-D `μ₂`-constacyclic code of length `N`. -/
theorem isConstacyclicCode_rowCode {R : Type*} [Semiring R] {M N : ℕ} {μ₁ μ₂ : Rˣ}
    {C : TwoDimLinearCode R M N} (hC : IsConstacyclicCode2D μ₁ μ₂ C) (i : Fin M) :
    TauCeti.IsConstacyclicCode μ₂ (rowCode C i) := by
  rw [TauCeti.isConstacyclicCode_iff]
  rintro w ⟨c, hc, rfl⟩
  exact ⟨rowConstacyclicShift R M N μ₂ c, hC.2 c hc, rfl⟩

/-- Theorem 11 (`\label{2Dto1Dcol}`, lines 884–889): for a 2-D `(μ₁, μ₂)`-constacyclic code `C`,
each column projection $Z_j$ (`colCode C j`) is a 1-D `μ₁`-constacyclic code of length `M`. -/
theorem isConstacyclicCode_colCode {R : Type*} [Semiring R] {M N : ℕ} {μ₁ μ₂ : Rˣ}
    {C : TwoDimLinearCode R M N} (hC : IsConstacyclicCode2D μ₁ μ₂ C) (j : Fin N) :
    TauCeti.IsConstacyclicCode μ₁ (colCode C j) := by
  rw [TauCeti.isConstacyclicCode_iff]
  rintro z ⟨c, hc, rfl⟩
  exact ⟨colConstacyclicShift R M N μ₁ c, hC.1 c hc, rfl⟩

end Constacyclic2D

end Papers.arxiv_2505_06201
end
