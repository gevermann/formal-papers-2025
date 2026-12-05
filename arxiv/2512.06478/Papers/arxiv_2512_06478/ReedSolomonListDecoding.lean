module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madhu Sudan, "Algebra in Algorithmic Coding
   Theory", arXiv:2512.06478 (v1), https://arxiv.org/abs/2512.06478. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic

/-!
# Bivariate Interpolation, Weighted Degrees, and Reed–Solomon List Decoding

This module formalizes the algebraic list-decoding framework for Reed–Solomon codes over fields
prior to root multiplicities (which are developed in `Papers.«arxiv-2512.06478».GuruswamiSudan`):
1. Bivariate polynomials represented over `Polynomial (Polynomial F)` (`F[X][Y]`), including
   monomial coefficients, bivariate evaluation, univariate substitution `Q(X, p(X))`, bidegree
   bounds, and root lists in `Polynomial.degreeLT F k`.
2. Linear-algebraic bivariate interpolation and the plane Bézout divisibility criterion for
   `Y - p(X) ∣ Q(X, Y)`, yielding the basic Reed–Solomon list-decoding theorem for agreement
   `t > k √n`.
3. The combinatorial inclusion–exclusion list-size bound, unbalanced bidegree list decoding,
   `(1, k - 1)`-weighted degree interpolation and Bézout divisibility yielding list decoding for
   `t > √(2 k n)` with explicit list-size bound `⌊√(2 k n)⌋`, and the degree-1 Berlekamp–Welch
   unique decoding specialization for `t ≥ (n + k) / 2` together with a concrete `ZMod 5` witness.

## Main declarations

* `Papers.«arxiv-2512.06478».bivCoeff`, `Papers.«arxiv-2512.06478».bivEval`,
  `Papers.«arxiv-2512.06478».bivSubst`: bivariate coefficient extraction, evaluation `Q(a, b)`,
  and univariate substitution `Q(X, p(X))`.
* `Papers.«arxiv-2512.06478».HasBidegreeLE`, `Papers.«arxiv-2512.06478».bivDegX`,
  `Papers.«arxiv-2512.06478».bivDegY`: individual degree bounds in `X` and `Y`.
* `Papers.«arxiv-2512.06478».rsAgreementSet`, `Papers.«arxiv-2512.06478».rsAgreementCount`,
  `Papers.«arxiv-2512.06478».rsDecodedList`: Reed–Solomon agreement set, agreement count, and
  decoded candidate list from factors `Y - p(X)` of `Q(X, Y)`.
* `Papers.«arxiv-2512.06478».exists_biv_interp`, `Papers.«arxiv-2512.06478».biv_bezout`,
  `Papers.«arxiv-2512.06478».basic_rs_list_decoding`: basic bivariate interpolation, plane
  Bézout divisibility lemma, and basic Reed–Solomon list decoding theorem.
* `Papers.«arxiv-2512.06478».rs_inclusion_exclusion_quad_bound`,
  `Papers.«arxiv-2512.06478».rs_inclusion_exclusion_list_size_le`: combinatorial
  inclusion–exclusion quadratic inequality and list-size bound `L ≤ 2 n / k` for `t ≥ √(2 k n)`.
* `Papers.«arxiv-2512.06478».HasWeightedDegLE`, `Papers.«arxiv-2512.06478».bivWeightedDeg`,
  `Papers.«arxiv-2512.06478».exists_weighted_biv_interp`,
  `Papers.«arxiv-2512.06478».weighted_biv_bezout`,
  `Papers.«arxiv-2512.06478».weighted_rs_list_decoding`,
  `Papers.«arxiv-2512.06478».berlekamp_welch_unique_decoding`,
  `Papers.«arxiv-2512.06478».berlekamp_welch_zmod_five_one_error`: weighted degree infrastructure,
  weighted interpolation and Bézout lemmas, weighted list decoding, Berlekamp–Welch unique
  decoding, and a concrete `ZMod 5` single-error witness.

## Source correspondence

* `arxiv-v2.tex`, Section 4 (`\label{lem:biv-interp}`,
  `\label{lem:biv-bezout}`, Basic RS List-Decoding Theorem).
* `arxiv-v2.tex`, Section 5, Footnote 4 (combinatorial
  inclusion–exclusion bound) and unbalanced bidegree discussion.
* `arxiv-v2.tex`, Section 5.1 (`\label{lem:wt-biv-interp}`,
  `\label{lem:wt-biv-bezout}`, Weighted Degree RS List-Decoding Theorem, Berlekamp–Welch unique
  decoding).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_06478

open Polynomial

/-! ### Section 1: Bivariate Polynomial Infrastructure over `F[X][Y]` -/

/-- The coefficient $q_{i,j}$ of $X^i Y^j$ in a bivariate polynomial
$Q(X, Y) \in F[X][Y]$ represented as `Polynomial (Polynomial F)`. -/
def bivCoeff {F : Type*} [Semiring F] (Q : Polynomial (Polynomial F)) (i j : ℕ) : F :=
  (Q.coeff j).coeff i

theorem bivCoeff_def {F : Type*} [Semiring F] (Q : Polynomial (Polynomial F)) (i j : ℕ) :
    bivCoeff Q i j = (Q.coeff j).coeff i := by rfl

@[simp]
theorem bivCoeff_zero {F : Type*} [Semiring F] (i j : ℕ) :
    bivCoeff (0 : Polynomial (Polynomial F)) i j = 0 := by simp [bivCoeff]

@[simp]
theorem bivCoeff_add {F : Type*} [Semiring F] (Q₁ Q₂ : Polynomial (Polynomial F)) (i j : ℕ) :
    bivCoeff (Q₁ + Q₂) i j = bivCoeff Q₁ i j + bivCoeff Q₂ i j := by simp [bivCoeff]

@[simp]
theorem bivCoeff_smul {F : Type*} [Semiring F] (c : F) (Q : Polynomial (Polynomial F)) (i j : ℕ) :
    bivCoeff (c • Q) i j = c * bivCoeff Q i j := by simp [bivCoeff]

@[simp]
theorem bivCoeff_sum {F ι : Type*} [Semiring F] (s : Finset ι)
    (f : ι → Polynomial (Polynomial F)) (i j : ℕ) :
    bivCoeff (∑ x ∈ s, f x) i j = ∑ x ∈ s, bivCoeff (f x) i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Two bivariate polynomials are equal if and only if all of their bivariate coefficients agree. -/
theorem bivPoly_ext {F : Type*} [Semiring F] {Q₁ Q₂ : Polynomial (Polynomial F)}
    (h : ∀ i j : ℕ, bivCoeff Q₁ i j = bivCoeff Q₂ i j) : Q₁ = Q₂ := by
  ext j i; exact h i j

theorem smul_eq_C_C_mul {F : Type*} [Semiring F] (c : F) (Q : Polynomial (Polynomial F)) :
    c • Q = Polynomial.C (Polynomial.C c) * Q :=
  bivPoly_ext fun _ _ ↦ by simp [bivCoeff]

/-- The bivariate monomial $c X^i Y^j \in F[X][Y]$. -/
def bivMonomial {F : Type*} [Semiring F] (i j : ℕ) (c : F) : Polynomial (Polynomial F) :=
  Polynomial.monomial j (Polynomial.monomial i c)

@[simp]
theorem bivCoeff_bivMonomial {F : Type*} [Semiring F] (i j i' j' : ℕ) (c : F) :
    bivCoeff (bivMonomial i j c) i' j' = if i = i' ∧ j = j' then c else 0 := by
  simp only [bivCoeff, bivMonomial, Polynomial.coeff_monomial]
  by_cases hj : j = j'
  · by_cases hi : i = i' <;> simp [hj, hi, Polynomial.coeff_monomial]
  · simp [hj]

/-- Evaluation of a bivariate polynomial $Q(X, Y) \in F[X][Y]$ at $(a, b) \in F \times F$. -/
def bivEval {F : Type*} [CommSemiring F] (Q : Polynomial (Polynomial F)) (a b : F) : F :=
  (Q.map (Polynomial.evalRingHom a)).eval b

theorem bivEval_def {F : Type*} [CommSemiring F] (Q : Polynomial (Polynomial F)) (a b : F) :
    bivEval Q a b = (Q.map (Polynomial.evalRingHom a)).eval b := by rfl

@[simp]
theorem bivEval_zero {F : Type*} [CommSemiring F] (a b : F) :
    bivEval (0 : Polynomial (Polynomial F)) a b = 0 := by simp [bivEval]

@[simp]
theorem bivEval_add {F : Type*} [CommSemiring F] (Q₁ Q₂ : Polynomial (Polynomial F)) (a b : F) :
    bivEval (Q₁ + Q₂) a b = bivEval Q₁ a b + bivEval Q₂ a b := by
  simp [bivEval, Polynomial.eval_add]

@[simp]
theorem bivEval_mul {F : Type*} [CommSemiring F] (Q₁ Q₂ : Polynomial (Polynomial F)) (a b : F) :
    bivEval (Q₁ * Q₂) a b = bivEval Q₁ a b * bivEval Q₂ a b := by
  simp [bivEval, Polynomial.eval_mul]

@[simp]
theorem bivEval_smul {F : Type*} [CommSemiring F] (c : F) (Q : Polynomial (Polynomial F))
    (a b : F) : bivEval (c • Q) a b = c * bivEval Q a b := by
  rw [smul_eq_C_C_mul, bivEval_mul]; simp [bivEval]

@[simp]
theorem bivEval_bivMonomial {F : Type*} [CommSemiring F] (i j : ℕ) (c a b : F) :
    bivEval (bivMonomial i j c) a b = c * a ^ i * b ^ j := by
  simp [bivEval, bivMonomial, mul_assoc]

/-- Evaluation at $(a, b)$ as an $F$-linear map on $F[X][Y]$. -/
def bivEvalLinearMap (F : Type*) [CommSemiring F] (a b : F) :
    Polynomial (Polynomial F) →ₗ[F] F where
  toFun Q := bivEval Q a b
  map_add' Q₁ Q₂ := bivEval_add Q₁ Q₂ a b
  map_smul' _ _ := by simp

@[simp]
theorem bivEvalLinearMap_apply {F : Type*} [CommSemiring F] (a b : F)
    (Q : Polynomial (Polynomial F)) : bivEvalLinearMap F a b Q = bivEval Q a b := by rfl

/-- Univariate substitution $g(X) = Q(X, p(X)) \in F[X]$ obtained by evaluating the outer
indeterminate $Y$ at a univariate polynomial $p(X) \in F[X]$. -/
def bivSubst {F : Type*} [CommSemiring F] (Q : Polynomial (Polynomial F))
    (p : Polynomial F) : Polynomial F :=
  Q.eval p

theorem bivSubst_def {F : Type*} [CommSemiring F] (Q : Polynomial (Polynomial F))
    (p : Polynomial F) : bivSubst Q p = Q.eval p := by rfl

@[simp]
theorem eval_bivSubst {F : Type*} [CommSemiring F] (Q : Polynomial (Polynomial F))
    (p : Polynomial F) (a : F) : (bivSubst Q p).eval a = bivEval Q a (p.eval a) := by
  change (Polynomial.evalRingHom a) (Q.eval₂ (RingHom.id (Polynomial F)) p) =
    (Q.map (Polynomial.evalRingHom a)).eval (p.eval a)
  rw [Polynomial.hom_eval₂, RingHom.comp_id, Polynomial.eval_map]; rfl

/-- Over a commutative ring $F$, the linear factor $Y - p(X)$ divides $Q(X, Y)$ in $F[X][Y]$
if and only if the univariate substitution $Q(X, p(X))$ is the zero polynomial. -/
theorem linearFactor_dvd_iff_bivSubst_eq_zero {F : Type*} [CommRing F]
    (Q : Polynomial (Polynomial F)) (p : Polynomial F) :
    (Polynomial.X - Polynomial.C p) ∣ Q ↔ bivSubst Q p = 0 := by
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, bivSubst]

/-- Predicate asserting that every nonzero monomial $X^i Y^j$ of $Q(X, Y)$ satisfies
$i \le D_x$ and $j \le D_y$. -/
def HasBidegreeLE {F : Type*} [Semiring F] (Q : Polynomial (Polynomial F)) (Dx Dy : ℕ) : Prop :=
  ∀ i j : ℕ, bivCoeff Q i j ≠ 0 → i ≤ Dx ∧ j ≤ Dy

theorem hasBidegreeLE_def {F : Type*} [Semiring F] (Q : Polynomial (Polynomial F)) (Dx Dy : ℕ) :
    HasBidegreeLE Q Dx Dy ↔ ∀ i j : ℕ, bivCoeff Q i j ≠ 0 → i ≤ Dx ∧ j ≤ Dy := by rfl

/-- The maximum degree in $X$ among the coefficients of $Q(X, Y) \in F[X][Y]$. -/
def bivDegX {F : Type*} [Semiring F] (Q : Polynomial (Polynomial F)) : ℕ :=
  Q.support.sup fun j ↦ (Q.coeff j).natDegree

/-- The degree in $Y$ of $Q(X, Y) \in F[X][Y]$. -/
def bivDegY {F : Type*} [Semiring F] (Q : Polynomial (Polynomial F)) : ℕ :=
  Q.natDegree

theorem bivDegY_def {F : Type*} [Semiring F] (Q : Polynomial (Polynomial F)) :
    bivDegY Q = Q.natDegree := by rfl

/-- A bivariate polynomial $Q(X, Y)$ has bidegree at most $(D_x, D_y)$ if and only if
$\mathrm{deg}_X(Q) \le D_x$ and $\mathrm{deg}_Y(Q) \le D_y$. -/
theorem hasBidegreeLE_iff {F : Type*} [Semiring F] (Q : Polynomial (Polynomial F)) (Dx Dy : ℕ) :
    HasBidegreeLE Q Dx Dy ↔ bivDegX Q ≤ Dx ∧ bivDegY Q ≤ Dy := by
  constructor
  · intro h
    refine ⟨Finset.sup_le fun j _ ↦ Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_,
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_⟩
    · by_contra hne; exact Nat.not_le.mpr hi (h i j hne).1
    · ext i; rw [Polynomial.coeff_zero]
      by_contra hne; exact Nat.not_le.mpr hj (h i j hne).2
  · rintro ⟨hDx, hDy⟩ i j hne
    have hj_mem : j ∈ Q.support :=
      Polynomial.mem_support_iff.mpr fun hj0 ↦ hne (by simp [bivCoeff, hj0])
    exact ⟨(Polynomial.le_natDegree_of_ne_zero hne).trans ((Finset.le_sup hj_mem).trans hDx),
      (Polynomial.le_natDegree_of_mem_supp j hj_mem).trans hDy⟩

/-- The set of evaluation points $a \in S$ on which a polynomial $p \in F[X]$ agrees with a
received word $r : S \to F$. -/
def rsAgreementSet {F : Type*} [Semiring F] [DecidableEq F] (S : Finset F) (r : S → F)
    (p : Polynomial F) : Finset {a // a ∈ S} :=
  S.attach.filter fun a ↦ p.eval a.1 = r a

/-- Defining formula for `rsAgreementSet`. -/
theorem rsAgreementSet_def {F : Type*} [Semiring F] [DecidableEq F] (S : Finset F) (r : S → F)
    (p : Polynomial F) :
    rsAgreementSet S r p = S.attach.filter fun a ↦ p.eval a.1 = r a := by rfl

/-- Membership characterization for `rsAgreementSet`. -/
@[simp, grind =]
theorem mem_rsAgreementSet {F : Type*} [Semiring F] [DecidableEq F] (S : Finset F) (r : S → F)
    (p : Polynomial F) (a : {x // x ∈ S}) :
    a ∈ rsAgreementSet S r p ↔ p.eval a.1 = r a := by
  simp [rsAgreementSet]

/-- The number of points $a \in S$ on which $p(a) = r(a)$. -/
def rsAgreementCount {F : Type*} [Semiring F] [DecidableEq F] (S : Finset F) (r : S → F)
    (p : Polynomial F) : ℕ :=
  (rsAgreementSet S r p).card

/-- Defining formula for `rsAgreementCount`. -/
theorem rsAgreementCount_def {F : Type*} [Semiring F] [DecidableEq F] (S : Finset F) (r : S → F)
    (p : Polynomial F) :
    rsAgreementCount S r p = (rsAgreementSet S r p).card := by rfl

theorem rsAgreementCount_le_card {F : Type*} [Semiring F] [DecidableEq F] (S : Finset F)
    (r : S → F) (p : Polynomial F) : rsAgreementCount S r p ≤ S.card :=
  (Finset.card_filter_le _ _).trans (le_of_eq Finset.card_attach)

/-- The decoded candidate list of polynomials $p \in F[X]$ of degree strictly less than $k$
such that $Y - p(X)$ divides $Q(X, Y)$ (equivalently, $p$ is a root of $Q \in F[X][Y]$). -/
def rsDecodedList {F : Type*} [Field F] [DecidableEq F]
    (Q : Polynomial (Polynomial F)) (k : ℕ) : Finset (Polynomial F) := by
  classical
  exact Q.roots.toFinset.filter fun p ↦ p ∈ Polynomial.degreeLT F k

/-- For a nonzero bivariate polynomial $Q(X, Y)$, a polynomial $p \in F[X]$ belongs to
`rsDecodedList Q k` if and only if $Y - p(X)$ divides $Q(X, Y)$ and $\mathrm{deg}(p) < k$. -/
theorem mem_rsDecodedList_iff {F : Type*} [Field F] [DecidableEq F]
    {Q : Polynomial (Polynomial F)} (hQ : Q ≠ 0) (k : ℕ) (p : Polynomial F) :
    p ∈ rsDecodedList Q k ↔
      (Polynomial.X - Polynomial.C p) ∣ Q ∧ p ∈ Polynomial.degreeLT F k := by
  classical
  simp only [rsDecodedList, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hQ,
    Polynomial.dvd_iff_isRoot]

/-- The decoded candidate list from a bivariate polynomial $Q(X, Y)$ contains at most
$\mathrm{deg}_Y(Q)$ polynomials. -/
theorem card_rsDecodedList_le_natDegree {F : Type*} [Field F] [DecidableEq F]
    (Q : Polynomial (Polynomial F)) (k : ℕ) : (rsDecodedList Q k).card ≤ Q.natDegree := by
  classical
  exact (Finset.card_filter_le _ _).trans
    ((Multiset.toFinset_card_le Q.roots).trans (Polynomial.card_roots' Q))

/-! ### Section 2: Basic Reed–Solomon List Decoding -/

/-- The $F$-linear map assembling a coefficient vector $q : M \to F$ on a finite set of exponent
pairs $M \subseteq \mathbb{N} \times \mathbb{N}$ into a bivariate polynomial
$\sum_{(i, j) \in M} q_{i, j} X^i Y^j \in F[X][Y]$. -/
def bivPolyOfCoeffsLinearMap (F : Type*) [CommSemiring F] (M : Finset (ℕ × ℕ)) :
    (M → F) →ₗ[F] Polynomial (Polynomial F) where
  toFun q := ∑ ij : M, bivMonomial ij.1.1 ij.1.2 (q ij)
  map_add' _ _ := bivPoly_ext fun _ _ ↦ by
    simp only [bivCoeff_sum, bivCoeff_add, bivCoeff_bivMonomial, Pi.add_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp
  map_smul' _ _ := bivPoly_ext fun _ _ ↦ by
    simp only [bivCoeff_sum, bivCoeff_smul, bivCoeff_bivMonomial, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp

private theorem bivCoeff_bivPolyOfCoeffs_of_mem {F : Type*} [CommSemiring F]
    (M : Finset (ℕ × ℕ)) (q : M → F) (ij : M) :
    bivCoeff (bivPolyOfCoeffsLinearMap F M q) ij.1.1 ij.1.2 = q ij := by
  classical
  simp only [bivPolyOfCoeffsLinearMap, LinearMap.coe_mk, AddHom.coe_mk, bivCoeff_sum,
    bivCoeff_bivMonomial]
  rw [Finset.sum_eq_single ij]
  · simp
  · intro kl _ hne
    have hpair : ¬(kl.1.1 = ij.1.1 ∧ kl.1.2 = ij.1.2) := fun ⟨h₁, h₂⟩ ↦
      hne (Subtype.ext (Prod.ext h₁ h₂))
    simp [hpair]
  · exact fun hmem ↦ (hmem (Finset.mem_univ ij)).elim

private theorem mem_of_bivCoeff_bivPolyOfCoeffs_ne_zero {F : Type*} [CommSemiring F]
    (M : Finset (ℕ × ℕ)) (q : M → F) {i j : ℕ}
    (hne : bivCoeff (bivPolyOfCoeffsLinearMap F M q) i j ≠ 0) : (i, j) ∈ M := by
  by_contra hnot
  apply hne
  simp only [bivPolyOfCoeffsLinearMap, LinearMap.coe_mk, AddHom.coe_mk, bivCoeff_sum,
    bivCoeff_bivMonomial]
  refine Finset.sum_eq_zero fun kl _ ↦ ?_
  have hpair : ¬(kl.1.1 = i ∧ kl.1.2 = j) := fun ⟨h₁, h₂⟩ ↦ hnot (h₁ ▸ h₂ ▸ kl.2)
  simp [hpair]

/-- Homogeneous linear interpolation principle for bivariate polynomials: if $M$ is a finite set
of exponent pairs and $L : F[X][Y] \to (\iota \to F)$ is an $F$-linear map with $|\iota| < |M|$,
there exists a nonzero bivariate polynomial $Q \in F[X][Y]$ supported in $M$ such that
$L(Q) = 0$. -/
theorem exists_bivPoly_supported_in_of_lt_card {F ι : Type*} [Field F] [Fintype ι]
    (M : Finset (ℕ × ℕ)) (L : Polynomial (Polynomial F) →ₗ[F] (ι → F))
    (hcard : Fintype.card ι < M.card) :
    ∃ Q : Polynomial (Polynomial F),
      Q ≠ 0 ∧ (∀ i j : ℕ, bivCoeff Q i j ≠ 0 → (i, j) ∈ M) ∧ L Q = 0 := by
  let Φ : (M → F) →ₗ[F] (ι → F) := L.comp (bivPolyOfCoeffsLinearMap F M)
  have hfin_dom : Module.finrank F (M → F) = M.card := by rw [Module.finrank_pi, Fintype.card_coe]
  have hfin_cod : Module.finrank F (ι → F) = Fintype.card ι := Module.finrank_pi F
  have hrank := LinearMap.finrank_range_add_finrank_ker Φ
  have hrange_le := Submodule.finrank_le (LinearMap.range Φ)
  have hker_pos : 0 < Module.finrank F (LinearMap.ker Φ) := by omega
  have hker_ne_bot : LinearMap.ker Φ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; exact Nat.lt_irrefl 0 hker_pos
  have ⟨q, hq_ker, hq_ne⟩ : ∃ q ∈ LinearMap.ker Φ, q ≠ 0 := by
    by_contra! h
    apply hker_ne_bot
    ext x
    simp only [Submodule.mem_bot]
    exact ⟨fun hx ↦ h x hx, fun hx ↦ by rw [hx]; exact Submodule.zero_mem _⟩
  refine ⟨bivPolyOfCoeffsLinearMap F M q, fun hQ0 ↦ hq_ne (funext fun ij ↦ ?_),
    fun _ _ ↦ mem_of_bivCoeff_bivPolyOfCoeffs_ne_zero M q, hq_ker⟩
  have := bivCoeff_bivPolyOfCoeffs_of_mem M q ij
  rwa [hQ0, bivCoeff_zero, eq_comm] at this

/-- If $(D_x + 1)(D_y + 1) > |S|$, there exists a nonzero bivariate polynomial $Q \in F[X][Y]$
with $\mathrm{deg}_X(Q) \le D_x$ and $\mathrm{deg}_Y(Q) \le D_y$ such that $Q(a, r(a)) = 0$ for
all $a \in S$. -/
theorem exists_unbalanced_biv_interp {F : Type*} [Field F] (S : Finset F) (r : S → F)
    (Dx Dy : ℕ) (hcard : S.card < (Dx + 1) * (Dy + 1)) :
    ∃ Q : Polynomial (Polynomial F),
      Q ≠ 0 ∧ HasBidegreeLE Q Dx Dy ∧ ∀ a : S, bivEval Q a.1 (r a) = 0 := by
  let M : Finset (ℕ × ℕ) := Finset.Iic Dx ×ˢ Finset.Iic Dy
  let L : Polynomial (Polynomial F) →ₗ[F] (S → F) :=
    LinearMap.pi fun a : S ↦ bivEvalLinearMap F a.1 (r a)
  have hlt : Fintype.card S < M.card := by simpa [M, Finset.card_product] using hcard
  obtain ⟨Q, hQ_ne, hQ_supp, hLQ⟩ := exists_bivPoly_supported_in_of_lt_card M L hlt
  refine ⟨Q, hQ_ne, fun i j hne ↦ ?_, fun a ↦ congr_fun hLQ a⟩
  simpa [M] using hQ_supp i j hne

/-- For every evaluation set $S \subseteq F$ and received word $r : S \to F$, there exists a
nonzero bivariate polynomial $Q(X, Y) \in F[X][Y]$ with
$\mathrm{deg}_X(Q) \le \lfloor\sqrt{|S|}\rfloor$ and
$\mathrm{deg}_Y(Q) \le \lfloor\sqrt{|S|}\rfloor$ such that $Q(a, r(a)) = 0$ for all $a \in S$. -/
theorem exists_biv_interp {F : Type*} [Field F] (S : Finset F) (r : S → F) :
    ∃ Q : Polynomial (Polynomial F),
      Q ≠ 0 ∧ HasBidegreeLE Q (Nat.sqrt S.card) (Nat.sqrt S.card) ∧
        ∀ a : S, bivEval Q a.1 (r a) = 0 :=
  exists_unbalanced_biv_interp S r (Nat.sqrt S.card) (Nat.sqrt S.card) (Nat.lt_succ_sqrt S.card)

/-- If $Q(X, Y)$ has bidegree at most $(D_x, D_y)$ and $\mathrm{deg}(p) \le d$, then the
univariate substitution $g(X) = Q(X, p(X))$ has degree at most $D_x + d \cdot D_y$. -/
theorem natDegree_bivSubst_le_of_hasBidegreeLE {F : Type*} [CommSemiring F]
    {Q : Polynomial (Polynomial F)} {Dx Dy d : ℕ} (hQ : HasBidegreeLE Q Dx Dy)
    {p : Polynomial F} (hp : p.natDegree ≤ d) :
    (bivSubst Q p).natDegree ≤ Dx + d * Dy := by
  have ⟨hDx, hDy⟩ := (hasBidegreeLE_iff Q Dx Dy).mp hQ
  rw [bivSubst, Polynomial.eval_eq_sum]
  refine (Polynomial.natDegree_sum_le Q.support (fun j ↦ Q.coeff j * p ^ j)).trans ?_
  refine Finset.sup_le fun j hj ↦ Polynomial.natDegree_mul_le.trans ?_
  have hj_le : j ≤ Dy := (Polynomial.le_natDegree_of_mem_supp j hj).trans hDy
  have hpow_le : (p ^ j).natDegree ≤ d * Dy :=
    Polynomial.natDegree_pow_le.trans
      ((Nat.mul_le_mul hj_le hp).trans (le_of_eq (Nat.mul_comm _ _)))
  exact Nat.add_le_add ((Finset.le_sup hj).trans hDx) hpow_le

private theorem biv_bezout_of_natDegree_bivSubst_le {F : Type*} [Field F]
    {Q : Polynomial (Polynomial F)} {p : Polynomial F} {D : ℕ}
    (hdeg : (bivSubst Q p).natDegree ≤ D) (Z : Finset (F × F))
    (hZ : ∀ z ∈ Z, bivEval Q z.1 z.2 = 0 ∧ z.2 - p.eval z.1 = 0) (hcard : D < Z.card) :
    (Polynomial.X - Polynomial.C p) ∣ Q := by
  classical
  rw [linearFactor_dvd_iff_bivSubst_eq_zero]
  by_contra hne
  have hinj : Set.InjOn Prod.fst (Z : Set (F × F)) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (rfl : a₁ = a₂)
    have hb₁ : b₁ = p.eval a₁ := sub_eq_zero.mp (hZ (a₁, b₁) h₁).2
    have hb₂ : b₂ = p.eval a₁ := sub_eq_zero.mp (hZ (a₁, b₂) h₂).2
    rw [hb₁, hb₂]
  have hsub : Z.image Prod.fst ⊆ (bivSubst Q p).roots.toFinset := by
    intro a ha
    obtain ⟨⟨a, b⟩, hz, rfl⟩ := Finset.mem_image.mp ha
    have hb : b = p.eval a := sub_eq_zero.mp (hZ (a, b) hz).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, eval_bivSubst, ← hb]
    exact (hZ (a, b) hz).1
  have hle : Z.card ≤ D := by
    calc Z.card = (Z.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (bivSubst Q p).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card (bivSubst Q p).roots := Multiset.toFinset_card_le _
      _ ≤ (bivSubst Q p).natDegree := Polynomial.card_roots' _
      _ ≤ D := hdeg
  exact Nat.not_le.mpr hcard hle

/-- Plane Bézout divisibility criterion for bidegree-bounded polynomials: if $Q(X, Y) \in F[X][Y]$
has $\mathrm{deg}_X(Q) \le D_x$ and $\mathrm{deg}_Y(Q) \le D_y$, $p(X) \in F[X]$ has
$\mathrm{deg}(p) \le d$, and the set $Z \subseteq F \times F$ of common zeros of $Q(X, Y)$ and
$Y - p(X)$ has cardinality $|Z| > D_x + d \cdot D_y$, then $Y - p(X)$ divides $Q(X, Y)$. -/
theorem biv_bezout {F : Type*} [Field F]
    {Q : Polynomial (Polynomial F)} {Dx Dy d : ℕ} (hQ : HasBidegreeLE Q Dx Dy)
    {p : Polynomial F} (hp : p.natDegree ≤ d)
    (Z : Finset (F × F)) (hZ : ∀ z ∈ Z, bivEval Q z.1 z.2 = 0 ∧ z.2 - p.eval z.1 = 0)
    (hcard : Dx + d * Dy < Z.card) :
    (Polynomial.X - Polynomial.C p) ∣ Q :=
  biv_bezout_of_natDegree_bivSubst_le (natDegree_bivSubst_le_of_hasBidegreeLE hQ hp) Z hZ hcard

/-- Every polynomial in `Polynomial.degreeLT F k` has `natDegree ≤ k - 1`. -/
theorem natDegree_le_pred_of_mem_degreeLT {F : Type*} [Semiring F]
    {p : Polynomial F} {k : ℕ} (hp : p ∈ Polynomial.degreeLT F k) :
    p.natDegree ≤ k - 1 := by
  rw [Polynomial.mem_degreeLT] at hp
  by_cases hp0 : p = 0
  · simp [hp0]
  · rw [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt] at hp; omega

private theorem card_graph_rsAgreementSet {F : Type*} [Semiring F] [DecidableEq F]
    (S : Finset F) (r : S → F) (p : Polynomial F) :
    ((rsAgreementSet S r p).image fun a ↦ (a.1, r a)).card = rsAgreementCount S r p :=
  Finset.card_image_of_injOn fun _ _ _ _ h ↦ Subtype.ext (congr_arg Prod.fst h)

private theorem dvd_of_natDegree_bivSubst_lt_rsAgreementCount {F : Type*} [Field F] [DecidableEq F]
    {S : Finset F} {r : S → F} {Q : Polynomial (Polynomial F)} {p : Polynomial F} {D : ℕ}
    (hQ_zero : ∀ a : S, bivEval Q a.1 (r a) = 0) (hdeg : (bivSubst Q p).natDegree ≤ D)
    (ht : D < rsAgreementCount S r p) :
    (Polynomial.X - Polynomial.C p) ∣ Q := by
  let Z : Finset (F × F) := (rsAgreementSet S r p).image fun a ↦ (a.1, r a)
  have hZ : ∀ z ∈ Z, bivEval Q z.1 z.2 = 0 ∧ z.2 - p.eval z.1 = 0 := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨hQ_zero a, sub_eq_zero.mpr (Finset.mem_filter.mp ha).2.symm⟩
  rw [← card_graph_rsAgreementSet] at ht
  exact biv_bezout_of_natDegree_bivSubst_le hdeg Z hZ ht

/-- Unbalanced bidegree Reed–Solomon list decoding: whenever $|S| < (D_x + 1)(D_y + 1)$, there
exists a nonzero interpolating polynomial $Q(X, Y)$ with bidegree at most $(D_x, D_y)$ vanishing
at $(a, r(a))$ for all $a \in S$, whose decoded list has size at most $D_y$ and contains every
polynomial $p \in F[X]$ of degree $< k$ agreeing with $r$ on more than $D_x + (k - 1) D_y$
points of $S$. -/
theorem unbalanced_rs_list_decoding {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (r : S → F) (k Dx Dy : ℕ) (hcard : S.card < (Dx + 1) * (Dy + 1)) :
    ∃ Q : Polynomial (Polynomial F),
      Q ≠ 0 ∧ HasBidegreeLE Q Dx Dy ∧ (∀ a : S, bivEval Q a.1 (r a) = 0) ∧
        (rsDecodedList Q k).card ≤ Dy ∧
        ∀ p ∈ Polynomial.degreeLT F k,
          Dx + (k - 1) * Dy < rsAgreementCount S r p →
            (Polynomial.X - Polynomial.C p) ∣ Q ∧ p ∈ rsDecodedList Q k := by
  obtain ⟨Q, hQ_ne, hQ_deg, hQ_zero⟩ := exists_unbalanced_biv_interp S r Dx Dy hcard
  have hDy : Q.natDegree ≤ Dy := ((hasBidegreeLE_iff Q Dx Dy).mp hQ_deg).2
  refine ⟨Q, hQ_ne, hQ_deg, hQ_zero, (card_rsDecodedList_le_natDegree Q k).trans hDy,
    fun p hp ht ↦ ?_⟩
  have hdvd := dvd_of_natDegree_bivSubst_lt_rsAgreementCount hQ_zero
    (natDegree_bivSubst_le_of_hasBidegreeLE hQ_deg (natDegree_le_pred_of_mem_degreeLT hp)) ht
  exact ⟨hdvd, (mem_rsDecodedList_iff hQ_ne k p).mpr ⟨hdvd, hp⟩⟩

/-- Basic Reed–Solomon list-decoding theorem: for every evaluation set $S \subseteq F$, received
word $r : S \to F$, and degree bound $k \ge 1$, there exists a nonzero bivariate polynomial
$Q(X, Y) \in F[X][Y]$ with $\mathrm{deg}_X(Q), \mathrm{deg}_Y(Q) \le \lfloor\sqrt{|S|}\rfloor$
vanishing at $(a, r(a))$ for all $a \in S$ such that the decoded candidate list has size at most
$\lfloor\sqrt{|S|}\rfloor$ and includes every polynomial $p \in F[X]$ of degree $< k$ with
agreement count $> k \sqrt{|S|}$. -/
theorem basic_rs_list_decoding {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (r : S → F) {k : ℕ} (hk : 1 ≤ k) :
    ∃ Q : Polynomial (Polynomial F),
      Q ≠ 0 ∧ HasBidegreeLE Q (Nat.sqrt S.card) (Nat.sqrt S.card) ∧
        (∀ a : S, bivEval Q a.1 (r a) = 0) ∧
        (rsDecodedList Q k).card ≤ Nat.sqrt S.card ∧
        ∀ p ∈ Polynomial.degreeLT F k,
          (k : ℝ) * Real.sqrt (S.card : ℝ) < (rsAgreementCount S r p : ℝ) →
            (Polynomial.X - Polynomial.C p) ∣ Q ∧ p ∈ rsDecodedList Q k := by
  let D := Nat.sqrt S.card
  obtain ⟨Q, hQ_ne, hQ_deg, hQ_zero, hQ_list, hQ_dec⟩ :=
    unbalanced_rs_list_decoding S r k D D (Nat.lt_succ_sqrt S.card)
  refine ⟨Q, hQ_ne, hQ_deg, hQ_zero, hQ_list, fun p hp ht ↦ hQ_dec p hp ?_⟩
  have hD_le : (D : ℝ) ≤ Real.sqrt (S.card : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg D) (Nat.cast_nonneg S.card)]
    have hsqR : (D : ℝ) * (D : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Nat.sqrt_le S.card
    linarith [sq (D : ℝ)]
  have h1 : D + (k - 1) * D = k * D := by
    calc D + (k - 1) * D = (1 + (k - 1)) * D := by ring
      _ = k * D := by rw [Nat.add_sub_of_le hk]
  have hbound : ((D + (k - 1) * D : ℕ) : ℝ) ≤ (k : ℝ) * Real.sqrt (S.card : ℝ) := by
    rw [h1, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hD_le (Nat.cast_nonneg k)
  exact_mod_cast hbound.trans_lt ht

/-! ### Section 3: Inclusion–Exclusion List-Size Bound, Weighted Degrees, and Berlekamp–Welch -/

private theorem card_inter_rsAgreementSet_le {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (r : S → F) {k : ℕ} {p₁ p₂ : Polynomial F}
    (hp₁ : p₁ ∈ Polynomial.degreeLT F k) (hp₂ : p₂ ∈ Polynomial.degreeLT F k) (hne : p₁ ≠ p₂) :
    (rsAgreementSet S r p₁ ∩ rsAgreementSet S r p₂).card ≤ k - 1 := by
  have hsub_deg : (p₁ - p₂).natDegree ≤ k - 1 :=
    natDegree_le_pred_of_mem_degreeLT (Submodule.sub_mem _ hp₁ hp₂)
  have hsub_ne : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hne
  have hinj : Set.InjOn Subtype.val
      ((rsAgreementSet S r p₁ ∩ rsAgreementSet S r p₂ : Finset {a // a ∈ S}) :
        Set {a // a ∈ S}) := fun _ _ _ _ h ↦ Subtype.ext h
  have hsub : (rsAgreementSet S r p₁ ∩ rsAgreementSet S r p₂).image Subtype.val ⊆
      (p₁ - p₂).roots.toFinset := by
    intro a ha
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp ha'
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot,
      Polynomial.eval_sub, (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2, sub_self]
  calc (rsAgreementSet S r p₁ ∩ rsAgreementSet S r p₂).card
      = ((rsAgreementSet S r p₁ ∩ rsAgreementSet S r p₂).image Subtype.val).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (p₁ - p₂).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card (p₁ - p₂).roots := Multiset.toFinset_card_le _
    _ ≤ (p₁ - p₂).natDegree := Polynomial.card_roots' _
    _ ≤ k - 1 := hsub_deg

/-- Combinatorial inclusion–exclusion quadratic bound on Reed–Solomon candidate lists: if $P$ is a
finite set of polynomials of degree $< k$ each agreeing with $r : S \to F$ on at least $t$ points
of $S$, then $|P| \cdot t \le |S| + \binom{|P|}{2} (k - 1)$. -/
theorem rs_inclusion_exclusion_quad_bound {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (r : S → F) {k t : ℕ} (P : Finset (Polynomial F))
    (hP_deg : ∀ p ∈ P, p ∈ Polynomial.degreeLT F k)
    (hP_ag : ∀ p ∈ P, t ≤ rsAgreementCount S r p) :
    P.card * t ≤ S.card + P.card.choose 2 * (k - 1) := by
  suffices h : P.card * t ≤
      (P.biUnion (rsAgreementSet S r)).card + P.card.choose 2 * (k - 1) by
    have hU : (P.biUnion (rsAgreementSet S r)).card ≤ S.card :=
      (Finset.card_le_card fun a _ ↦ Finset.mem_attach S a).trans (le_of_eq Finset.card_attach)
    omega
  induction P using Finset.induction_on with
  | empty => simp
  | insert p₀ P hp₀ ih =>
    have hdeg_P : ∀ p ∈ P, p ∈ Polynomial.degreeLT F k :=
      fun p hp ↦ hP_deg p (Finset.mem_insert_of_mem hp)
    have hag_P : ∀ p ∈ P, t ≤ rsAgreementCount S r p :=
      fun p hp ↦ hP_ag p (Finset.mem_insert_of_mem hp)
    have ih' := ih hdeg_P hag_P
    have hp₀_deg : p₀ ∈ Polynomial.degreeLT F k := hP_deg p₀ (Finset.mem_insert_self p₀ P)
    have hp₀_ag : t ≤ (rsAgreementSet S r p₀).card := hP_ag p₀ (Finset.mem_insert_self p₀ P)
    let U := P.biUnion (rsAgreementSet S r)
    have hunion : (insert p₀ P).biUnion (rsAgreementSet S r) = rsAgreementSet S r p₀ ∪ U :=
      Finset.biUnion_insert
    have hcard_u := Finset.card_union_add_card_inter (rsAgreementSet S r p₀) U
    have hinter_le : (rsAgreementSet S r p₀ ∩ U).card ≤ P.card * (k - 1) := by
      rw [Finset.inter_biUnion]
      calc (P.biUnion fun p ↦ rsAgreementSet S r p₀ ∩ rsAgreementSet S r p).card
          ≤ ∑ p ∈ P, (rsAgreementSet S r p₀ ∩ rsAgreementSet S r p).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ P, (k - 1) := Finset.sum_le_sum fun p hp ↦
            card_inter_rsAgreementSet_le S r hp₀_deg (hdeg_P p hp) fun h ↦ hp₀ (h ▸ hp)
        _ = P.card * (k - 1) := by simp
    have hchoose : (P.card + 1).choose 2 = P.card.choose 2 + P.card := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [Finset.card_insert_of_notMem hp₀, hunion, hchoose]
    nlinarith

/-- Combinatorial inclusion–exclusion list-size bound: if $1 \le k$, $|S| > 0$, and
$t \ge \sqrt{2 k |S|}$, then any finite set $P$ of polynomials of degree $< k$ each agreeing with
$r : S \to F$ on at least $t$ points of $S$ has cardinality $|P| \le 2 |S| / k$. -/
theorem rs_inclusion_exclusion_list_size_le {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (r : S → F) {k t : ℕ} (hk : 1 ≤ k) (hn : 0 < S.card)
    (ht : Real.sqrt (2 * (k : ℝ) * (S.card : ℝ)) ≤ (t : ℝ))
    (P : Finset (Polynomial F)) (hP_deg : ∀ p ∈ P, p ∈ Polynomial.degreeLT F k)
    (hP_ag : ∀ p ∈ P, t ≤ rsAgreementCount S r p) :
    (P.card : ℝ) ≤ 2 * (S.card : ℝ) / (k : ℝ) := by
  by_cases hP : P.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hP
    have ht_le_n : t ≤ S.card := (hP_ag p₀ hp₀).trans (rsAgreementCount_le_card S r p₀)
    have hsqR : 2 * (k : ℝ) * (S.card : ℝ) ≤ (t : ℝ) * (t : ℝ) := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg _) ht
      rwa [Real.mul_self_sqrt (by positivity)] at this
    have hsq : 2 * k * S.card ≤ t * t := by exact_mod_cast hsqR
    have ht_pos : 0 < t := by
      by_contra ht0; have : t = 0 := by omega
      rw [this] at hsq; nlinarith
    have hk_le_t : k ≤ t := by nlinarith
    let L₀ : ℕ := 2 * S.card / t + 1
    have hcard_lt : P.card < L₀ := by
      by_contra hge
      obtain ⟨P₀, hP₀_sub, hP₀_card⟩ := Finset.exists_subset_card_eq (Nat.not_lt.mp hge)
      have hquad := rs_inclusion_exclusion_quad_bound S r P₀
        (fun p hp ↦ hP_deg p (hP₀_sub hp)) (fun p hp ↦ hP_ag p (hP₀_sub hp))
      rw [hP₀_card] at hquad
      have hchoose2 : 2 * L₀.choose 2 = L₀ * (L₀ - 1) :=
        Nat.choose_two_right L₀ ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self L₀).two_dvd
      have hdiv_le : (2 * S.card / t) * t ≤ 2 * S.card := Nat.div_mul_le_self (2 * S.card) t
      have hdiv_k : (2 * S.card / t) * k ≤ t := by nlinarith
      have hprod_le : (L₀ - 1) * (k - 1) ≤ t :=
        (Nat.mul_le_mul_left (2 * S.card / t) (Nat.sub_le k 1)).trans hdiv_k
      have hterm_le : L₀ * (L₀ - 1) * (k - 1) ≤ L₀ * t := by nlinarith
      have hmod : 2 * S.card < L₀ * t := by
        have h1 := Nat.div_add_mod (2 * S.card) t
        have h2 := Nat.mod_lt (2 * S.card) ht_pos
        dsimp [L₀]; nlinarith
      nlinarith
    have hmul_t : P.card * t ≤ 2 * S.card :=
      (Nat.mul_le_mul_right t (Nat.lt_succ_iff.mp hcard_lt)).trans
        (Nat.div_mul_le_self (2 * S.card) t)
    have hmul_k : P.card * k ≤ 2 * S.card :=
      (Nat.mul_le_mul_left P.card hk_le_t).trans hmul_t
    have hmulR : (P.card : ℝ) * (k : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hmul_k
    exact (le_div_iff₀ (by exact_mod_cast hk)).mpr hmulR
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, Finset.card_empty, Nat.cast_zero]; positivity

/-- The $(d_x, d_y)$-weighted degree $i d_x + j d_y$ of a monomial $X^i Y^j$. -/
def monomialWeightedDeg (dx dy i j : ℕ) : ℕ :=
  i * dx + j * dy

theorem monomialWeightedDeg_def (dx dy i j : ℕ) :
    monomialWeightedDeg dx dy i j = i * dx + j * dy := by rfl

/-- Predicate asserting that every nonzero monomial $X^i Y^j$ of $Q(X, Y)$ has
$(d_x, d_y)$-weighted degree at most $D$. -/
def HasWeightedDegLE {F : Type*} [Semiring F] (Q : Polynomial (Polynomial F))
    (dx dy D : ℕ) : Prop :=
  ∀ i j : ℕ, bivCoeff Q i j ≠ 0 → monomialWeightedDeg dx dy i j ≤ D

theorem hasWeightedDegLE_def {F : Type*} [Semiring F] (Q : Polynomial (Polynomial F))
    (dx dy D : ℕ) :
    HasWeightedDegLE Q dx dy D ↔
      ∀ i j : ℕ, bivCoeff Q i j ≠ 0 → monomialWeightedDeg dx dy i j ≤ D := by rfl

/-- The $(d_x, d_y)$-weighted degree of $Q(X, Y) \in F[X][Y]$, defined as the supremum of
$i d_x + j d_y$ over all monomials $X^i Y^j$ in the support of $Q$. -/
def bivWeightedDeg {F : Type*} [Semiring F] (Q : Polynomial (Polynomial F)) (dx dy : ℕ) : ℕ :=
  Q.support.sup fun j ↦ (Q.coeff j).support.sup fun i ↦ monomialWeightedDeg dx dy i j

/-- A bivariate polynomial $Q(X, Y)$ satisfies `HasWeightedDegLE Q dx dy D` if and only if
`bivWeightedDeg Q dx dy ≤ D`. -/
theorem hasWeightedDegLE_iff_bivWeightedDeg_le {F : Type*} [Semiring F]
    (Q : Polynomial (Polynomial F)) (dx dy D : ℕ) :
    HasWeightedDegLE Q dx dy D ↔ bivWeightedDeg Q dx dy ≤ D := by
  simp only [HasWeightedDegLE, bivWeightedDeg, Finset.sup_le_iff, Polynomial.mem_support_iff,
    bivCoeff]
  exact ⟨fun h j _ i hi ↦ h i j hi, fun h i j hij ↦ h j (fun h0 ↦ hij (by simp [h0])) i hij⟩

/-- If every nonzero bivariate coefficient $q_{i, j}$ of $Q(X, Y)$ satisfies $j \le D$, then
`Q.natDegree ≤ D`. -/
theorem natDegree_le_of_forall_bivCoeff_snd_le {F : Type*} [Semiring F]
    {Q : Polynomial (Polynomial F)} {D : ℕ}
    (hQ : ∀ i j : ℕ, bivCoeff Q i j ≠ 0 → j ≤ D) : Q.natDegree ≤ D := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  ext i
  rw [Polynomial.coeff_zero]
  by_contra hne
  exact Nat.not_le.mpr hj (hQ i j (by rwa [bivCoeff_def]))

/-- If a bivariate polynomial $Q(X, Y)$ satisfies `HasWeightedDegLE Q dx dy D` with $1 \le d_y$,
then its $Y$-degree `Q.natDegree` is at most $D$. -/
theorem natDegree_le_of_hasWeightedDegLE {F : Type*} [Semiring F]
    {Q : Polynomial (Polynomial F)} {dx dy D : ℕ} (hdy : 1 ≤ dy)
    (hQ : HasWeightedDegLE Q dx dy D) : Q.natDegree ≤ D :=
  natDegree_le_of_forall_bivCoeff_snd_le fun i j hne ↦ by
    have hw := (hasWeightedDegLE_def Q dx dy D).mp hQ i j hne
    rw [monomialWeightedDeg_def] at hw
    nlinarith

/-- If a bivariate polynomial $Q(X, Y)$ satisfies `HasWeightedDegLE Q dx dy D` with $1 \le d_y$,
then $\mathrm{deg}_Y(Q) \le D$. -/
theorem bivDegY_le_of_hasWeightedDegLE {F : Type*} [Semiring F]
    {Q : Polynomial (Polynomial F)} {dx dy D : ℕ} (hdy : 1 ≤ dy)
    (hQ : HasWeightedDegLE Q dx dy D) : bivDegY Q ≤ D :=
  natDegree_le_of_hasWeightedDegLE hdy hQ

/-- Arithmetic progression identity $2 \sum_{j=0}^{q} (A - j d) = (q + 1)(2 A - q d)$ for
$q d \le A$. -/
theorem two_mul_sum_sub_mul (A d q : ℕ) (h : q * d ≤ A) :
    2 * ∑ j ∈ Finset.range (q + 1), (A - j * d) = (q + 1) * (2 * A - q * d) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hq : q * d ≤ A := (Nat.mul_le_mul_right d (Nat.le_succ q)).trans h
    have hq2 : q * d ≤ 2 * A := by omega
    have h2 : (q + 1) * d ≤ 2 * A := by omega
    rw [Finset.sum_range_succ, Nat.mul_add, ih hq]
    zify [h, hq, hq2, h2]; ring

/-- Monomial counting lemma for $(1, k - 1)$-weighted degree: if $1 \le k$ and
$2 k N < (D + 1)^2$, there exists a finite set $M \subseteq \mathbb{N} \times \mathbb{N}$ of
monomials of $(1, k - 1)$-weighted degree at most $D$ with $Y$-exponent at most $D$ and
$|M| > N$. -/
theorem exists_weighted_monomial_finset_of_lt_sq {k N D : ℕ} (hk : 1 ≤ k)
    (hD : 2 * k * N < (D + 1) ^ 2) :
    ∃ M : Finset (ℕ × ℕ),
      (∀ ij ∈ M, monomialWeightedDeg 1 (k - 1) ij.1 ij.2 ≤ D ∧ ij.2 ≤ D) ∧ N < M.card := by
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨Finset.Iic D ×ˢ Finset.Iic D, fun ij hij ↦ ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_Iic] at hij
      exact ⟨by simp [monomialWeightedDeg, hij.1], hij.2⟩
    · simp only [Finset.card_product, Nat.card_Iic]; nlinarith
  · have hd : 1 ≤ k - 1 := by omega
    let d := k - 1
    let q := D / d
    let M : Finset (ℕ × ℕ) :=
      ((Finset.Iic D ×ˢ Finset.Iic q).filter fun ij ↦ ij.1 + ij.2 * d ≤ D)
    refine ⟨M, fun ij hij ↦ ?_, ?_⟩
    · have hmem := (Finset.mem_filter.mp hij).2
      refine ⟨by simpa [monomialWeightedDeg, d] using hmem, ?_⟩
      nlinarith
    have hM_eq : M = (Finset.range (q + 1)).biUnion
        (fun j ↦ (Finset.Iic (D - j * d)).map
          ⟨fun i ↦ (i, j), fun _ _ h ↦ congr_arg Prod.fst h⟩) := by
      ext ⟨i, j⟩
      simp only [M, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_map]
      refine ⟨fun ⟨⟨_, hj⟩, hij⟩ ↦ ⟨j, Nat.lt_succ_of_le hj, i, by omega, rfl⟩, ?_⟩
      rintro ⟨j', hj', i', hi', hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hjd : j' * d ≤ D :=
        (Nat.mul_le_mul_right d (Nat.le_of_lt_succ hj')).trans (Nat.div_mul_le_self D d)
      exact ⟨⟨by omega, Nat.le_of_lt_succ hj'⟩, by omega⟩
    have hM_card : M.card = ∑ j ∈ Finset.range (q + 1), (D + 1 - j * d) := by
      rw [hM_eq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.card_map, Nat.card_Iic]
        have hjd : j * d ≤ D := (Nat.mul_le_mul_right d
          (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans (Nat.div_mul_le_self D d)
        omega
      · intro j₁ _ j₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp hx₁
        obtain ⟨i₂, _, hpair⟩ := Finset.mem_map.mp hx₂
        exact hne (congr_arg Prod.snd hpair).symm
    have hqd_le : q * d ≤ D := Nat.div_mul_le_self D d
    have hqd_lt : D < (q + 1) * d := by
      have h1 := Nat.div_add_mod D d
      have h2 := Nat.mod_lt D (by omega : 0 < d)
      dsimp [q]; nlinarith
    have hsum := two_mul_sum_sub_mul (D + 1) d q (by omega)
    rw [← hM_card] at hsum
    have hge1 : D + 2 ≤ 2 * (D + 1) - q * d := by omega
    have hge2 : (D + 1) * (D + 2) ≤ 2 * d * M.card := by
      calc (D + 1) * (D + 2)
          ≤ (q + 1) * d * (D + 2) := Nat.mul_le_mul_right (D + 2) (by omega)
        _ ≤ (q + 1) * d * (2 * (D + 1) - q * d) := Nat.mul_le_mul_left ((q + 1) * d) hge1
        _ = d * ((q + 1) * (2 * (D + 1) - q * d)) := by ring
        _ = 2 * d * M.card := by rw [← hsum]; ring
    have hlt2 : 2 * d * N < 2 * d * M.card := by
      calc 2 * d * N ≤ 2 * k * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_left 2 (Nat.sub_le k 1))
        _ < (D + 1) ^ 2 := hD
        _ < (D + 1) * (D + 2) := by nlinarith
        _ ≤ 2 * d * M.card := hge2
    nlinarith

/-- Weighted bivariate interpolation lemma: for every evaluation set $S \subseteq F$, received word
$r : S \to F$, and $k \ge 1$, there exists a nonzero bivariate polynomial $Q(X, Y) \in F[X][Y]$
with $\mathrm{deg}_Y(Q) \le \lfloor\sqrt{2 k |S|}\rfloor$ and $(1, k - 1)$-weighted degree at most
$\lfloor\sqrt{2 k |S|}\rfloor$ such that $Q(a, r(a)) = 0$ for all $a \in S$. -/
theorem exists_weighted_biv_interp {F : Type*} [Field F] (S : Finset F) (r : S → F)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ Q : Polynomial (Polynomial F),
      Q ≠ 0 ∧ Q.natDegree ≤ Nat.sqrt (2 * k * S.card) ∧
        HasWeightedDegLE Q 1 (k - 1) (Nat.sqrt (2 * k * S.card)) ∧
        ∀ a : S, bivEval Q a.1 (r a) = 0 := by
  let D := Nat.sqrt (2 * k * S.card)
  have hD : 2 * k * S.card < (D + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (2 * k * S.card)
  obtain ⟨M, hM_deg, hM_card⟩ := exists_weighted_monomial_finset_of_lt_sq hk hD
  let L : Polynomial (Polynomial F) →ₗ[F] (S → F) :=
    LinearMap.pi fun a : S ↦ bivEvalLinearMap F a.1 (r a)
  have hlt : Fintype.card S < M.card := by rwa [Fintype.card_coe]
  obtain ⟨Q, hQ_ne, hQ_supp, hLQ⟩ := exists_bivPoly_supported_in_of_lt_card M L hlt
  refine ⟨Q, hQ_ne,
    natDegree_le_of_forall_bivCoeff_snd_le fun i j hne ↦ (hM_deg (i, j) (hQ_supp i j hne)).2,
    fun i j hne ↦ (hM_deg (i, j) (hQ_supp i j hne)).1,
    fun a ↦ congr_fun hLQ a⟩

/-- If $Q(X, Y)$ has $(1, d)$-weighted degree at most $D$ and $\mathrm{deg}(p) \le d$, then the
univariate substitution $g(X) = Q(X, p(X))$ has degree at most $D$. -/
theorem natDegree_bivSubst_le_of_hasWeightedDegLE {F : Type*} [CommSemiring F]
    {Q : Polynomial (Polynomial F)} {d D : ℕ} (hQ : HasWeightedDegLE Q 1 d D)
    {p : Polynomial F} (hp : p.natDegree ≤ d) :
    (bivSubst Q p).natDegree ≤ D := by
  rw [bivSubst, Polynomial.eval_eq_sum]
  refine (Polynomial.natDegree_sum_le Q.support (fun j ↦ Q.coeff j * p ^ j)).trans ?_
  refine Finset.sup_le fun j _ ↦ ?_
  by_cases hcj : Q.coeff j = 0
  · simp [hcj]
  · refine Polynomial.natDegree_mul_le.trans ?_
    let i := (Q.coeff j).natDegree
    have hi_ne : bivCoeff Q i j ≠ 0 := by
      simpa [bivCoeff, i] using Polynomial.leadingCoeff_ne_zero.mpr hcj
    have hw : i + j * d ≤ D := by simpa [monomialWeightedDeg] using hQ i j hi_ne
    have hpow : (p ^ j).natDegree ≤ j * d :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left j hp)
    exact (Nat.add_le_add_left hpow i).trans hw

/-- Weighted plane Bézout divisibility criterion: if $Q(X, Y) \in F[X][Y]$ has $(1, k - 1)$-weighted
degree at most $D$, $p(X) \in F[X]$ has $\mathrm{deg}(p) \le k - 1$, and the set
$Z \subseteq F \times F$ of common zeros of $Q(X, Y)$ and $Y - p(X)$ has cardinality $|Z| > D$,
then $Y - p(X)$ divides $Q(X, Y)$. -/
theorem weighted_biv_bezout {F : Type*} [Field F]
    {Q : Polynomial (Polynomial F)} {k D : ℕ} (hQ : HasWeightedDegLE Q 1 (k - 1) D)
    {p : Polynomial F} (hp : p.natDegree ≤ k - 1)
    (Z : Finset (F × F)) (hZ : ∀ z ∈ Z, bivEval Q z.1 z.2 = 0 ∧ z.2 - p.eval z.1 = 0)
    (hcard : D < Z.card) :
    (Polynomial.X - Polynomial.C p) ∣ Q :=
  biv_bezout_of_natDegree_bivSubst_le (natDegree_bivSubst_le_of_hasWeightedDegLE hQ hp) Z hZ hcard

/-- Weighted-degree Reed–Solomon list-decoding theorem: for every evaluation set $S \subseteq F$,
received word $r : S \to F$, and $k \ge 1$, there exists a nonzero bivariate polynomial
$Q(X, Y) \in F[X][Y]$ of $(1, k - 1)$-weighted degree at most $\lfloor\sqrt{2 k |S|}\rfloor$
vanishing at $(a, r(a))$ for all $a \in S$ whose decoded candidate list has size at most
$\lfloor\sqrt{2 k |S|}\rfloor$ and includes every polynomial $p \in F[X]$ of degree $< k$ with
agreement count $> \sqrt{2 k |S|}$. -/
theorem weighted_rs_list_decoding {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (r : S → F) {k : ℕ} (hk : 1 ≤ k) :
    ∃ Q : Polynomial (Polynomial F),
      Q ≠ 0 ∧ HasWeightedDegLE Q 1 (k - 1) (Nat.sqrt (2 * k * S.card)) ∧
        (∀ a : S, bivEval Q a.1 (r a) = 0) ∧
        (rsDecodedList Q k).card ≤ Nat.sqrt (2 * k * S.card) ∧
        ∀ p ∈ Polynomial.degreeLT F k,
          Real.sqrt (2 * (k : ℝ) * (S.card : ℝ)) < (rsAgreementCount S r p : ℝ) →
            (Polynomial.X - Polynomial.C p) ∣ Q ∧ p ∈ rsDecodedList Q k := by
  let D := Nat.sqrt (2 * k * S.card)
  obtain ⟨Q, hQ_ne, hQ_ydeg, hQ_deg, hQ_zero⟩ := exists_weighted_biv_interp S r hk
  refine ⟨Q, hQ_ne, hQ_deg, hQ_zero, (card_rsDecodedList_le_natDegree Q k).trans hQ_ydeg,
    fun p hp ht ↦ ?_⟩
  have hD_le : (D : ℝ) ≤ Real.sqrt (2 * (k : ℝ) * (S.card : ℝ)) := by
    rw [Real.le_sqrt (Nat.cast_nonneg D) (by positivity)]
    have hsqR : (D : ℝ) * (D : ℝ) ≤ 2 * (k : ℝ) * (S.card : ℝ) := by
      exact_mod_cast Nat.sqrt_le (2 * k * S.card)
    linarith [sq (D : ℝ)]
  have hdvd := dvd_of_natDegree_bivSubst_lt_rsAgreementCount hQ_zero
    (natDegree_bivSubst_le_of_hasWeightedDegLE hQ_deg (natDegree_le_pred_of_mem_degreeLT hp))
    (by exact_mod_cast hD_le.trans_lt ht)
  exact ⟨hdvd, (mem_rsDecodedList_iff hQ_ne k p).mpr ⟨hdvd, hp⟩⟩

/-- Berlekamp–Welch unique decoding via degree-1 weighted bivariate interpolation: for
$1 \le k \le |S|$ and $D = \lfloor (|S| + k - 1) / 2 \rfloor$, there exists a nonzero bivariate
polynomial $Q(X, Y) = A(X) Y + B(X) \in F[X][Y]$ of degree at most $1$ in $Y$ and
$(1, k - 1)$-weighted degree at most $D$ vanishing at $(a, r(a))$ for all $a \in S$; its decoded
list has cardinality at most $1$ and contains every polynomial $p \in F[X]$ of degree $< k$
agreeing with $r$ on at least $(|S| + k) / 2$ points of $S$ (correcting up to
$\lfloor (|S| - k) / 2 \rfloor$ errors). -/
theorem berlekamp_welch_unique_decoding {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (r : S → F) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ S.card) :
    ∃ Q : Polynomial (Polynomial F),
      Q ≠ 0 ∧ Q.natDegree ≤ 1 ∧
        HasWeightedDegLE Q 1 (k - 1) ((S.card + k - 1) / 2) ∧
        (∀ a : S, bivEval Q a.1 (r a) = 0) ∧
        (rsDecodedList Q k).card ≤ 1 ∧
        ∀ p ∈ Polynomial.degreeLT F k,
          ((S.card : ℝ) + (k : ℝ)) / 2 ≤ (rsAgreementCount S r p : ℝ) →
            (Polynomial.X - Polynomial.C p) ∣ Q ∧ p ∈ rsDecodedList Q k := by
  let D := (S.card + k - 1) / 2
  let M₀ : Finset (ℕ × ℕ) := (Finset.Iic D).map ⟨fun i ↦ (i, 0), fun _ _ h ↦ congr_arg Prod.fst h⟩
  let M₁ : Finset (ℕ × ℕ) :=
    (Finset.Iic (D - (k - 1))).map ⟨fun i ↦ (i, 1), fun _ _ h ↦ congr_arg Prod.fst h⟩
  have hdisj : Disjoint M₀ M₁ := Finset.disjoint_left.mpr fun x hx₀ hx₁ ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx₀
    obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx₁
    exact Nat.zero_ne_one (congr_arg Prod.snd h).symm
  let M := M₀ ∪ M₁
  have hlt : Fintype.card S < M.card := by
    rw [Fintype.card_coe, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Nat.card_Iic, Nat.card_Iic]
    omega
  let L : Polynomial (Polynomial F) →ₗ[F] (S → F) :=
    LinearMap.pi fun a : S ↦ bivEvalLinearMap F a.1 (r a)
  obtain ⟨Q, hQ_ne, hQ_supp, hLQ⟩ := exists_bivPoly_supported_in_of_lt_card M L hlt
  have hQ_y : Q.natDegree ≤ 1 :=
    natDegree_le_of_forall_bivCoeff_snd_le fun i j hne ↦ by
      rcases Finset.mem_union.mp (hQ_supp i j hne) with h₀ | h₁
      · obtain ⟨_, _, h⟩ := Finset.mem_map.mp h₀
        have : j = 0 := (congr_arg Prod.snd h).symm; omega
      · obtain ⟨_, _, h⟩ := Finset.mem_map.mp h₁
        have : j = 1 := (congr_arg Prod.snd h).symm; omega
  have hQ_wt : HasWeightedDegLE Q 1 (k - 1) D := by
    intro i j hne
    rcases Finset.mem_union.mp (hQ_supp i j hne) with h₀ | h₁
    · obtain ⟨i₀, hi₀, h⟩ := Finset.mem_map.mp h₀; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simpa [monomialWeightedDeg] using Finset.mem_Iic.mp hi₀
    · obtain ⟨i₁, hi₁, h⟩ := Finset.mem_map.mp h₁; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have hi₁' := Finset.mem_Iic.mp hi₁; simp only [monomialWeightedDeg, mul_one, one_mul]; omega
  have hQ_zero : ∀ a : S, bivEval Q a.1 (r a) = 0 := fun a ↦ congr_fun hLQ a
  refine ⟨Q, hQ_ne, hQ_y, hQ_wt, hQ_zero, (card_rsDecodedList_le_natDegree Q k).trans hQ_y,
    fun p hp ht ↦ ?_⟩
  have h2tR : (S.card : ℝ) + (k : ℝ) ≤ 2 * (rsAgreementCount S r p : ℝ) := by linarith
  have h2t : S.card + k ≤ 2 * rsAgreementCount S r p := by exact_mod_cast h2tR
  have hD_lt : D < rsAgreementCount S r p := by omega
  have hdvd := dvd_of_natDegree_bivSubst_lt_rsAgreementCount hQ_zero
    (natDegree_bivSubst_le_of_hasWeightedDegLE hQ_wt (natDegree_le_pred_of_mem_degreeLT hp)) hD_lt
  exact ⟨hdvd, (mem_rsDecodedList_iff hQ_ne k p).mpr ⟨hdvd, hp⟩⟩

/-- Concrete intended-domain witness for Berlekamp–Welch unique decoding over $\mathbb{F}_5$:
with $S = \mathbb{F}_5$ ($|S| = 5$), $k = 3$, message polynomial $p(X) = X^2 + 1$, and received
word $r$ corrupted at the single point $0 \in \mathbb{F}_5$ (agreement count $t = 4 = (5 + 3)/2$,
corresponding to $1 = (5 - 3)/2$ error), `berlekamp_welch_unique_decoding` uniquely recovers $p$ as
the sole element of `rsDecodedList Q 3`. -/
theorem berlekamp_welch_zmod_five_one_error :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let S : Finset (ZMod 5) := Finset.univ
    let p : Polynomial (ZMod 5) := Polynomial.X ^ 2 + 1
    let r : S → ZMod 5 := fun a ↦ if a.1 = 0 then p.eval a.1 + 1 else p.eval a.1
    rsAgreementCount S r p = 4 ∧
      ∃ Q : Polynomial (Polynomial (ZMod 5)),
        Q ≠ 0 ∧ Q.natDegree ≤ 1 ∧ HasWeightedDegLE Q 1 2 3 ∧
          (∀ a : S, bivEval Q a.1 (r a) = 0) ∧
          rsDecodedList Q 3 = {p} := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let S : Finset (ZMod 5) := Finset.univ
  let p : Polynomial (ZMod 5) := Polynomial.X ^ 2 + 1
  let r : S → ZMod 5 := fun a ↦ if a.1 = 0 then p.eval a.1 + 1 else p.eval a.1
  have hS_card : S.card = 5 := by simp [S, ZMod.card]
  have hag_set : rsAgreementSet S r p = S.attach.filter fun a ↦ a.1 ≠ 0 := by
    ext a
    simp only [mem_rsAgreementSet, Finset.mem_filter, Finset.mem_attach, true_and, r]
    split_ifs with h0
    · constructor
      · intro heq
        have hzero : (0 : ZMod 5) = 1 := by simpa using congr_arg (· - p.eval a.1) heq
        exact absurd hzero zero_ne_one
      · exact fun hne ↦ absurd h0 hne
    · simp [h0]
  have hag : rsAgreementCount S r p = 4 := by
    rw [rsAgreementCount_def, hag_set]
    have hcomp : ({a ∈ S.attach | a.1 = 0}).card = 1 := by
      have heq : ({a ∈ S.attach | a.1 = 0} : Finset {x // x ∈ S}) = {⟨0, Finset.mem_univ 0⟩} := by
        ext a; simp [Subtype.ext_iff]
      rw [heq, Finset.card_singleton]
    have hsum := Finset.card_filter_add_card_filter_not (s := S.attach) (p := fun a ↦ a.1 = 0)
    rw [Finset.card_attach, hS_card, hcomp] at hsum
    simp only [← ne_eq] at hsum
    omega
  have hp_deg : p ∈ Polynomial.degreeLT (ZMod 5) 3 := by
    rw [Polynomial.mem_degreeLT]
    refine (Polynomial.degree_add_le _ _).trans_lt ?_
    simp
    norm_num
  obtain ⟨Q, hQ_ne, hQ_y, hQ_wt, hQ_zero, hQ_card, hQ_dec⟩ :=
    berlekamp_welch_unique_decoding S r (by omega : 1 ≤ 3) (by rw [hS_card]; omega : 3 ≤ S.card)
  have hQ_wt' : HasWeightedDegLE Q 1 2 3 := by simpa [hS_card] using hQ_wt
  have hthresh : ((S.card : ℝ) + (3 : ℝ)) / 2 ≤ (rsAgreementCount S r p : ℝ) := by
    rw [hS_card, hag]; norm_num
  have hp_mem : p ∈ rsDecodedList Q 3 := (hQ_dec p hp_deg hthresh).2
  have hlist : rsDecodedList Q 3 = {p} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hp_mem, fun q hq ↦ Finset.card_le_one.mp hQ_card q hq p hp_mem⟩
  exact ⟨hag, Q, hQ_ne, hQ_y, hQ_wt', hQ_zero, hlist⟩

end Papers.arxiv_2512_06478
