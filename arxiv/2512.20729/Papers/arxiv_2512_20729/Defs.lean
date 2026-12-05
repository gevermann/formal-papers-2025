module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren J. Edwards, "Shifted Partial
   Derivative Polynomial Rank and Codimension", arXiv:2512.20729,
   https://arxiv.org/abs/2512.20729. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
public import CslibFrontier.Foundations.Data.MvPolynomial.PartialDerivatives
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Core Definitions for Shifted Partial Derivative Polynomial (SPDP) Rank and Codimension

This module formalizes Sections 3–5 of Darren J. Edwards, *Shifted Partial Derivative Polynomial
Rank and Codimension* (`arXiv:2512.20729`):

* Boolean-to-polynomial representations and canonical multilinearization modulo the Boolean ideal
  `⟨x_i² - x_i⟩` (`def:spdp-boolean`, `rem:non-multilinear`, `subsec:ambient-basis`), reusing
  `Cslib.BitString.boolIdeal`, `Cslib.BitString.multilinearExtension`, and
  `Cslib.BitString.restrictDegreeOneQuotientEquiv`.
* Squarefree mixed partial derivatives `∂_S p` (`setPDeriv`) and their relation to
  `MvPolynomial.iteratedPDeriv`.
* The canonical multilinear ambient space `W_{κ,ℓ}(p)`, canonical monomial basis `B_{κ,ℓ}`, and
  ambient dimension `N_{κ,ℓ}(p)` (`subsec:ambient-basis`).
* The SPDP generating family `G_{κ,ℓ}(p)`, SPDP span `V_{κ,ℓ}(p)`, explicit SPDP coefficient
  matrix `M_{κ,ℓ}(p)`, SPDP rank `Γ_{κ,ℓ}(p)`, and SPDP codimension `codim_{κ,ℓ}(p)`
  (`def:spdp-generators`–`def:spdp-codim`), together with the cumulative (`|S| ≤ κ`), unquotiented
  polynomial-ring, and block-partitioned variants (`subsec:blocked-spdp-compat`,
  `subsec:compat-spdp-cew`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_20729

open MvPolynomial

/-! ### Section 3: Boolean-to-polynomial representations (`def:spdp-boolean`) -/

/-- A polynomial `p ∈ F[x₁, ..., xₙ]` represents a Boolean function `f : {0, 1}ⁿ → {0, 1}` if
evaluating `p` on `{0, 1}ⁿ` agrees pointwise with `f` (`def:spdp-boolean`). -/
def IsPolyRep {n : ℕ} {F : Type*} [CommRing F]
    (f : (Fin n → Bool) → Bool) (p : MvPolynomial (Fin n) F) : Prop :=
  ∀ x : Fin n → Bool, eval (Cslib.BitString.bitPoint x) p = Cslib.BitString.bitVal F (f x)

/-- A multivariate polynomial is multilinear if its degree in every variable is at most `1`. -/
def IsMultilinearPoly {σ F : Type*} [CommSemiring F] (p : MvPolynomial σ F) : Prop :=
  p ∈ restrictDegree σ F 1

/-- Characterization of `IsMultilinearPoly` via `MvPolynomial.restrictDegree`. -/
theorem isMultilinearPoly_iff {σ F : Type*} [CommSemiring F] {p : MvPolynomial σ F} :
    IsMultilinearPoly p ↔ p ∈ restrictDegree σ F 1 := Iff.rfl

/-- The canonical multilinear polynomial representation of a Boolean function `f` over `F`
(`def:spdp-boolean`), constructed via `Cslib.BitString.multilinearExtension`. -/
noncomputable def boolMultilinearRep {n : ℕ} (F : Type*) [CommRing F]
    (f : (Fin n → Bool) → Bool) : MvPolynomial (Fin n) F :=
  Cslib.BitString.multilinearExtension (fun x ↦ Cslib.BitString.bitVal F (f x))

/-- `boolMultilinearRep F f` agrees with `f` on the Boolean cube `{0, 1}ⁿ`. -/
theorem isPolyRep_boolMultilinearRep {n : ℕ} (F : Type*) [CommRing F]
    (f : (Fin n → Bool) → Bool) : IsPolyRep f (boolMultilinearRep F f) :=
  fun x ↦ Cslib.BitString.eval_multilinearExtension _ x

/-- `boolMultilinearRep F f` is multilinear. -/
theorem isMultilinearPoly_boolMultilinearRep {n : ℕ} (F : Type*) [CommRing F]
    (f : (Fin n → Bool) → Bool) : IsMultilinearPoly (boolMultilinearRep F f) :=
  Cslib.BitString.multilinearExtension_mem_restrictDegree _

/-- Every Boolean function admits a unique multilinear polynomial representation over any
commutative ring `F`. -/
theorem existsUnique_multilinear_isPolyRep {n : ℕ} (F : Type*) [CommRing F]
    (f : (Fin n → Bool) → Bool) :
    ∃! p : MvPolynomial (Fin n) F, IsMultilinearPoly p ∧ IsPolyRep f p := by
  refine ⟨boolMultilinearRep F f,
    ⟨isMultilinearPoly_boolMultilinearRep F f, isPolyRep_boolMultilinearRep F f⟩, ?_⟩
  rintro p ⟨hp, hrep⟩
  exact Cslib.BitString.eq_of_mem_restrictDegree_of_forall_eval_bitPoint hp
    (isMultilinearPoly_boolMultilinearRep F f)
    (fun x ↦ (hrep x).trans (isPolyRep_boolMultilinearRep F f x).symm)

/-- Any polynomial representation of `f` is congruent to `boolMultilinearRep F f` modulo the
Boolean ideal `⟨xᵢ² - xᵢ⟩` (`rem:non-multilinear`). -/
theorem sub_boolMultilinearRep_mem_boolIdeal {n : ℕ} {F : Type*} [CommRing F]
    {f : (Fin n → Bool) → Bool} {p : MvPolynomial (Fin n) F} (hp : IsPolyRep f p) :
    p - boolMultilinearRep F f ∈ Cslib.BitString.boolIdeal (Fin n) F := by
  rw [Cslib.BitString.mem_boolIdeal_iff_forall_eval_bitPoint]
  intro x
  rw [map_sub, hp x, isPolyRep_boolMultilinearRep F f x, sub_self]

/-! ### Multilinear monomials and Boolean-quotient reduction -/

/-- The indicator exponent vector `s : σ →₀ ℕ` taking value `1` on `S` and `0` elsewhere. -/
noncomputable def subsetExponents {σ : Type*} (S : Finset σ) : σ →₀ ℕ :=
  Finsupp.indicator S fun _ _ ↦ 1

/-- Value of `subsetExponents S` at a variable `i`. -/
@[simp] theorem subsetExponents_apply {σ : Type*} [DecidableEq σ] (S : Finset σ) (i : σ) :
    subsetExponents S i = if i ∈ S then 1 else 0 := by
  classical
  simp only [subsetExponents, Finsupp.indicator_apply]
  split_ifs <;> rfl

/-- The support of `subsetExponents S` is `S`. -/
@[simp] theorem support_subsetExponents {σ : Type*} (S : Finset σ) :
    (subsetExponents S).support = S := by
  classical
  ext i
  rw [Finsupp.mem_support_iff, subsetExponents_apply]
  by_cases hi : i ∈ S <;> simp [hi]

/-- The degree of `subsetExponents S` equals `S.card`. -/
@[simp] theorem degree_subsetExponents {σ : Type*} (S : Finset σ) :
    (subsetExponents S).degree = S.card := by
  classical
  rw [Finsupp.degree_apply, support_subsetExponents]
  calc ∑ i ∈ S, subsetExponents S i
      = ∑ _i ∈ S, 1 := Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    _ = S.card := by simp

/-- `subsetExponents` is injective on `Finset σ`. -/
theorem subsetExponents_injective {σ : Type*} :
    Function.Injective (subsetExponents (σ := σ)) := by
  intro S T h
  have := congrArg Finsupp.support h
  simpa only [support_subsetExponents] using this

/-- Every multilinear exponent vector (`∀ i, s i ≤ 1`) equals `subsetExponents s.support`. -/
theorem eq_subsetExponents_of_le_one {σ : Type*} {s : σ →₀ ℕ} (hs : ∀ i, s i ≤ 1) :
    s = subsetExponents s.support := by
  classical
  ext i
  rw [subsetExponents_apply]
  have hi := hs i
  split_ifs with h
  · rw [Finsupp.mem_support_iff] at h; omega
  · rw [Finsupp.notMem_support_iff] at h; exact h

/-- `subsetExponents` transforms naturally under variable bijections. -/
theorem mapDomain_subsetExponents {σ τ : Type*} (e : σ ≃ τ) (S : Finset σ) :
    Finsupp.mapDomain e (subsetExponents S) = subsetExponents (S.map e.toEmbedding) := by
  classical
  ext j
  rw [Finsupp.mapDomain_equiv_apply, subsetExponents_apply, subsetExponents_apply]
  simp only [Finset.mem_map_equiv]

/-- `subsetExponents` of `∅` is `0`. -/
@[simp] theorem subsetExponents_empty {σ : Type*} :
    subsetExponents (∅ : Finset σ) = 0 := by
  classical
  ext i
  simp

/-- `subsetExponents (insert i S)` adds `Finsupp.single i 1` when `i ∉ S`. -/
theorem subsetExponents_insert {σ : Type*} [DecidableEq σ] {i : σ} {S : Finset σ} (hi : i ∉ S) :
    subsetExponents (insert i S) = subsetExponents S + Finsupp.single i 1 := by
  ext j
  rw [subsetExponents_apply, Finsupp.add_apply, subsetExponents_apply, Finsupp.single_apply]
  by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [hj, Ne.symm hj]

/-- `subsetExponents S` equals the sum of `Finsupp.single i 1` over `i ∈ S`. -/
theorem subsetExponents_eq_sum_single {σ : Type*} (S : Finset σ) :
    subsetExponents S = ∑ i ∈ S, Finsupp.single i 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [subsetExponents_insert ha, Finset.sum_insert ha, ih, add_comm]

/-- The multilinear (squarefree) monomial `∏ i ∈ S, X i` in `MvPolynomial σ R`. -/
noncomputable def mlMonomial {σ R : Type*} [CommSemiring R] (S : Finset σ) : MvPolynomial σ R :=
  monomial (subsetExponents S) 1

/-- Coefficient of `mlMonomial S` at exponent vector `s`. -/
theorem coeff_mlMonomial {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (S : Finset σ) (s : σ →₀ ℕ) :
    (mlMonomial (R := R) S).coeff s = if subsetExponents S = s then 1 else 0 := by
  simp [mlMonomial, coeff_monomial]

/-- `mlMonomial S` equals the product `∏ i ∈ S, X i`. -/
theorem mlMonomial_eq_prod {σ R : Type*} [CommSemiring R] (S : Finset σ) :
    mlMonomial (R := R) S = ∏ i ∈ S, X i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mlMonomial]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih, mlMonomial, mlMonomial, subsetExponents_insert ha,
      add_comm, X, monomial_mul_monomial, one_mul]

/-- `mlMonomial ∅ = 1`. -/
@[simp] theorem mlMonomial_empty {σ R : Type*} [CommSemiring R] :
    mlMonomial (R := R) (∅ : Finset σ) = 1 := by
  simp [mlMonomial]

/-- `mlMonomial S` is multilinear. -/
theorem mlMonomial_mem_restrictDegree {σ R : Type*} [CommSemiring R] (S : Finset σ) :
    mlMonomial (R := R) S ∈ restrictDegree σ R 1 := by
  classical
  rw [mem_restrictDegree]
  intro s hs i
  have hEq : s = subsetExponents S := Finset.mem_singleton.1 (support_monomial_subset hs)
  rw [hEq, subsetExponents_apply]
  split_ifs <;> omega

/-- The total degree of `mlMonomial S` is at most `S.card`. -/
theorem totalDegree_mlMonomial_le {σ R : Type*} [CommSemiring R] (S : Finset σ) :
    (mlMonomial (R := R) S).totalDegree ≤ S.card := by
  rw [mlMonomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  change (subsetExponents S).degree ≤ S.card
  rw [degree_subsetExponents]

/-- Over a nontrivial ring, the total degree of `mlMonomial S` equals `S.card`. -/
theorem totalDegree_mlMonomial {σ R : Type*} [CommSemiring R] [Nontrivial R] (S : Finset σ) :
    (mlMonomial (R := R) S).totalDegree = S.card := by
  rw [mlMonomial, totalDegree_monomial _ (one_ne_zero (α := R))]
  exact degree_subsetExponents S

/-- Renaming variables sends `mlMonomial S` to `mlMonomial (S.map e.toEmbedding)`. -/
theorem rename_mlMonomial {σ τ R : Type*} [CommSemiring R] (e : σ ≃ τ) (S : Finset σ) :
    rename e (mlMonomial (R := R) S) = mlMonomial (S.map e.toEmbedding) := by
  rw [mlMonomial, mlMonomial, rename_monomial, mapDomain_subsetExponents]

/-- The `F`-linear multilinearization projection `MvPolynomial σ F →ₗ[F] MvPolynomial σ F`
sending each polynomial to its unique multilinear representative modulo `Cslib.BitString.boolIdeal`
(`subsec:ambient-basis`). -/
noncomputable def multilinearReduce {σ F : Type*} [CommRing F] [Finite σ] :
    MvPolynomial σ F →ₗ[F] MvPolynomial σ F :=
  (restrictDegree σ F 1).subtype.comp
    ((Cslib.BitString.restrictDegreeOneQuotientEquiv σ F).symm.toLinearMap.comp
      (Ideal.Quotient.mkₐ F (Cslib.BitString.boolIdeal σ F)).toLinearMap)

/-- Every image of `multilinearReduce` is multilinear. -/
theorem multilinearReduce_mem_restrictDegree {σ F : Type*} [CommRing F] [Finite σ]
    (p : MvPolynomial σ F) : multilinearReduce p ∈ restrictDegree σ F 1 :=
  ((Cslib.BitString.restrictDegreeOneQuotientEquiv σ F).symm
    (Ideal.Quotient.mk (Cslib.BitString.boolIdeal σ F) p)).2

/-- `multilinearReduce p` agrees with `p` at every point of `{0, 1}^σ`. -/
theorem eval_bitPoint_multilinearReduce {σ F : Type*} [CommRing F] [Finite σ]
    (p : MvPolynomial σ F) (x : σ → Bool) :
    eval (Cslib.BitString.bitPoint x) (multilinearReduce p) =
      eval (Cslib.BitString.bitPoint x) p := by
  change eval (Cslib.BitString.bitPoint x)
      (((Cslib.BitString.restrictDegreeOneQuotientEquiv σ F).symm
        (Ideal.Quotient.mk (Cslib.BitString.boolIdeal σ F) p) : restrictDegree σ F 1) :
        MvPolynomial σ F) = _
  rw [Cslib.BitString.eval_coe_restrictDegreeOneQuotientEquiv_symm,
    Cslib.BitString.boolQuotientAlgEquiv_mk]

/-- `p - multilinearReduce p` belongs to the Boolean ideal `⟨xᵢ² - xᵢ⟩`. -/
theorem sub_multilinearReduce_mem_boolIdeal {σ F : Type*} [CommRing F] [Finite σ]
    (p : MvPolynomial σ F) : p - multilinearReduce p ∈ Cslib.BitString.boolIdeal σ F := by
  rw [Cslib.BitString.mem_boolIdeal_iff_forall_eval_bitPoint]
  intro x
  rw [map_sub, eval_bitPoint_multilinearReduce, sub_self]

/-- `multilinearReduce` fixes every multilinear polynomial. -/
theorem multilinearReduce_eq_self {σ F : Type*} [CommRing F] [Finite σ]
    {p : MvPolynomial σ F} (hp : p ∈ restrictDegree σ F 1) :
    multilinearReduce p = p :=
  Cslib.BitString.eq_of_mem_restrictDegree_of_forall_eval_bitPoint
    (multilinearReduce_mem_restrictDegree p) hp (eval_bitPoint_multilinearReduce p)

/-- `multilinearReduce` is idempotent. -/
@[simp] theorem multilinearReduce_idem {σ F : Type*} [CommRing F] [Finite σ]
    (p : MvPolynomial σ F) : multilinearReduce (multilinearReduce p) = multilinearReduce p :=
  multilinearReduce_eq_self (multilinearReduce_mem_restrictDegree p)

/-- On any monomial `monomial s a`, `multilinearReduce` collapses positive exponents to `1`. -/
theorem multilinearReduce_monomial {σ F : Type*} [CommRing F] [Finite σ]
    (s : σ →₀ ℕ) (a : F) :
    multilinearReduce (monomial s a) = monomial (subsetExponents s.support) a := by
  classical
  have hml : monomial (subsetExponents s.support) a ∈ restrictDegree σ F 1 := by
    rw [mem_restrictDegree]
    intro t ht i
    have hEq : t = subsetExponents s.support := Finset.mem_singleton.1 (support_monomial_subset ht)
    rw [hEq, subsetExponents_apply]
    split_ifs <;> omega
  refine Cslib.BitString.eq_of_mem_restrictDegree_of_forall_eval_bitPoint
    (multilinearReduce_mem_restrictDegree _) hml fun x ↦ ?_
  rw [eval_bitPoint_multilinearReduce, eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod,
    support_subsetExponents]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hsi : s i ≠ 0 := Finsupp.mem_support_iff.1 hi
  rw [subsetExponents_apply, ite_eq_left hi, pow_one]
  exact Cslib.BitString.bitVal_pow (x i) hsi

/-- `multilinearReduce` never increases total degree. -/
theorem totalDegree_multilinearReduce_le {σ F : Type*} [CommRing F] [Finite σ]
    (p : MvPolynomial σ F) : (multilinearReduce p).totalDegree ≤ p.totalDegree := by
  classical
  rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [multilinearReduce_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  change (subsetExponents s.support).degree ≤ _
  rw [degree_subsetExponents]
  have hcard : s.support.card ≤ s.degree := by
    rw [Finsupp.degree_apply]
    calc s.support.card = ∑ _i ∈ s.support, 1 := by simp
      _ ≤ ∑ i ∈ s.support, s i := Finset.sum_le_sum fun i hi ↦
          Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))
  exact hcard.trans (by rw [← p.as_sum]; exact le_totalDegree hs)

/-- `multilinearReduce` commutes with variable permutations. -/
theorem multilinearReduce_rename {σ τ F : Type*} [CommRing F] [Finite σ] [Finite τ]
    (e : σ ≃ τ) (p : MvPolynomial σ F) :
    multilinearReduce (rename e p) = rename e (multilinearReduce p) := by
  classical
  have hml : rename e (multilinearReduce p) ∈ restrictDegree τ F 1 := by
    rw [mem_restrictDegree]
    intro t ht j
    rw [support_rename_of_injective e.injective, Finset.mem_image] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    rw [Finsupp.mapDomain_equiv_apply]
    exact (mem_restrictDegree _ _ _).1 (multilinearReduce_mem_restrictDegree p) s hs (e.symm j)
  refine Cslib.BitString.eq_of_mem_restrictDegree_of_forall_eval_bitPoint
    (multilinearReduce_mem_restrictDegree _) hml fun y ↦ ?_
  rw [eval_bitPoint_multilinearReduce, eval_rename, eval_rename]
  exact (eval_bitPoint_multilinearReduce p (y ∘ e)).symm

/-- Multiplying two multilinear monomials modulo `boolIdeal` takes the union of their supports. -/
theorem multilinearReduce_mlMonomial_mul {σ F : Type*} [CommRing F] [Finite σ] [DecidableEq σ]
    (S T : Finset σ) :
    multilinearReduce (mlMonomial (R := F) S * mlMonomial T) = mlMonomial (S ∪ T) := by
  rw [mlMonomial, mlMonomial, monomial_mul_monomial, one_mul, multilinearReduce_monomial,
    mlMonomial]
  congr 3
  ext i
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, subsetExponents_apply, subsetExponents_apply,
    Finset.mem_union]
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

/-! ### Squarefree mixed partial derivatives `∂_S p` (`main.tex:383-386`) -/

/-- The mixed partial derivative `∂_S := ∏_{i ∈ S} ∂_{x_i}` as an `R`-linear endomorphism of
`MvPolynomial σ R`, well-defined since partial derivatives pairwise commute. -/
noncomputable def setPDeriv {σ R : Type*} [CommSemiring R] (S : Finset σ) :
    Module.End R (MvPolynomial σ R) :=
  S.noncommProd (fun i ↦ (pderiv i).toLinearMap) fun i _ j _ _ ↦
    LinearMap.ext fun p ↦ pderiv_comm i j p

/-- `setPDeriv ∅` is the identity map. -/
@[simp] theorem setPDeriv_empty {σ R : Type*} [CommSemiring R] :
    setPDeriv (σ := σ) (R := R) ∅ = 1 :=
  Finset.noncommProd_empty _ _

/-- `setPDeriv {i} p = pderiv i p`. -/
@[simp] theorem setPDeriv_singleton {σ R : Type*} [CommSemiring R] (i : σ)
    (p : MvPolynomial σ R) : setPDeriv {i} p = pderiv i p := by
  simp [setPDeriv]

/-- Inserting a fresh variable `i ∉ S` composes with `pderiv i`. -/
theorem setPDeriv_insert {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    {i : σ} {S : Finset σ} (hi : i ∉ S) (p : MvPolynomial σ R) :
    setPDeriv (insert i S) p = pderiv i (setPDeriv S p) := by
  let f : σ → Module.End R (MvPolynomial σ R) := fun j ↦ (pderiv j).toLinearMap
  have hcomm : Set.Pairwise (↑(insert i S) : Set σ) (Function.onFun Commute f) :=
    fun a _ b _ _ ↦ LinearMap.ext fun q ↦ pderiv_comm a b q
  have h : (insert i S).noncommProd f hcomm =
    f i * S.noncommProd f (hcomm.mono (Finset.subset_insert i S)) :=
    Finset.noncommProd_insert_of_notMem S i f hcomm hi
  change ((insert i S).noncommProd f hcomm) p = _
  rw [h]
  rfl

/-- Explicit coefficient formula for `setPDeriv S p`. -/
theorem coeff_setPDeriv {σ R : Type*} [CommSemiring R] (S : Finset σ)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (setPDeriv S p).coeff m =
      p.coeff (m + subsetExponents S) * ∏ i ∈ S, ((m i + 1 : ℕ) : R) := by
  classical
  induction S using Finset.induction_on generalizing m with
  | empty => simp
  | insert a s ha ih =>
    rw [setPDeriv_insert ha, coeff_pderiv, ih, subsetExponents_insert ha,
      Finset.prod_insert ha]
    have hEq : (m + Finsupp.single a 1) + subsetExponents s =
        m + (subsetExponents s + Finsupp.single a 1) := by abel
    rw [hEq]
    have hprod : ∏ i ∈ s, ((((m + Finsupp.single a 1 : σ →₀ ℕ) i) + 1 : ℕ) : R) =
        ∏ i ∈ s, ((m i + 1 : ℕ) : R) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hia, add_zero]
    rw [hprod]
    push_cast
    ring

/-- Chain rule for variable relabeling along an injection (`prop:basis-and-perm-invariance`). -/
theorem setPDeriv_rename {σ τ R : Type*} [CommSemiring R] {f : σ → τ}
    (hf : Function.Injective f) (S : Finset σ) (p : MvPolynomial σ R) :
    setPDeriv (S.map ⟨f, hf⟩) (rename f p) = rename f (setPDeriv S p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hnot : f a ∉ s.map ⟨f, hf⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      rintro ⟨b, hb, hba⟩
      exact ha (hf hba ▸ hb)
    rw [Finset.map_insert, Function.Embedding.coeFn_mk, setPDeriv_insert hnot, ih,
      setPDeriv_insert ha, pderiv_rename hf]

/-- Mixed partial derivatives preserve multilinearity. -/
theorem setPDeriv_mem_restrictDegree {σ R : Type*} [CommSemiring R] (S : Finset σ)
    {p : MvPolynomial σ R} (hp : p ∈ restrictDegree σ R 1) :
    setPDeriv S p ∈ restrictDegree σ R 1 := by
  rw [mem_restrictDegree] at hp ⊢
  intro m hm i
  rw [mem_support_iff, coeff_setPDeriv] at hm
  have hcoeff : p.coeff (m + subsetExponents S) ≠ 0 := left_ne_zero_of_mul hm
  have hle := hp _ (mem_support_iff.2 hcoeff) i
  have hmi : m i ≤ (m + subsetExponents S) i := Nat.le_add_right _ _
  exact hmi.trans hle

/-- Mixed partial derivative of order `|S|` drops total degree by at least `|S|`. -/
theorem totalDegree_setPDeriv_le {σ R : Type*} [CommSemiring R] (S : Finset σ)
    (p : MvPolynomial σ R) : (setPDeriv S p).totalDegree ≤ p.totalDegree - S.card := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [mem_support_iff, coeff_setPDeriv] at hm
  have hcoeff : p.coeff (m + subsetExponents S) ≠ 0 := left_ne_zero_of_mul hm
  have hdeg : (m + subsetExponents S).degree ≤ p.totalDegree :=
    le_totalDegree (mem_support_iff.2 hcoeff)
  have hadd : (m + subsetExponents S).degree = m.degree + S.card := by
    rw [map_add, degree_subsetExponents]
  change m.degree ≤ p.totalDegree - S.card
  omega

/-- If `p.totalDegree < S.card`, then `setPDeriv S p = 0`. -/
theorem setPDeriv_eq_zero_of_totalDegree_lt {σ R : Type*} [CommSemiring R] {S : Finset σ}
    {p : MvPolynomial σ R} (h : p.totalDegree < S.card) : setPDeriv S p = 0 := by
  ext m
  rw [coeff_setPDeriv]
  have h0 : p.coeff (m + subsetExponents S) = 0 := by
    by_contra hne
    have hdeg : (m + subsetExponents S).degree ≤ p.totalDegree :=
      le_totalDegree (mem_support_iff.2 hne)
    rw [map_add, degree_subsetExponents] at hdeg
    omega
  simp [h0]

/-- Every `setPDeriv S` agrees with `MvPolynomial.iteratedPDeriv` along any enumeration of `S`. -/
theorem setPDeriv_eq_iteratedPDeriv {σ R : Type*} [CommSemiring R] {k : ℕ}
    (S : Finset σ) (e : Fin k ≃ S) (p : MvPolynomial σ R) :
    setPDeriv S p = iteratedPDeriv (fun i ↦ (e i : σ)) p := by
  classical
  induction k generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.1 (by simpa using Fintype.card_congr e.symm)
    subst hS
    simp
  | succ k ih =>
    let a : σ := (e 0).1
    have haS : a ∈ S := (e 0).2
    let S' : Finset σ := S.erase a
    have haNot : a ∉ S' := Finset.notMem_erase a S
    have hIns : insert a S' = S := Finset.insert_erase haS
    let e' : Fin k ≃ S' :=
      { toFun := fun i ↦
          ⟨(e i.succ).1, Finset.mem_erase.2
            ⟨fun hEq ↦ Fin.succ_ne_zero i (e.injective (Subtype.ext hEq)), (e i.succ).2⟩⟩
        invFun := fun x ↦
          have hne : e.symm ⟨x.1, Finset.mem_of_mem_erase x.2⟩ ≠ 0 := by
            intro h0
            have hx : (⟨x.1, Finset.mem_of_mem_erase x.2⟩ : S) = e 0 := by
              rw [← h0, Equiv.apply_symm_apply]
            exact (Finset.mem_erase.1 x.2).1 (congrArg Subtype.val hx)
          (e.symm ⟨x.1, Finset.mem_of_mem_erase x.2⟩).pred hne
        left_inv := fun i ↦ by
          apply Fin.succ_injective
          simp
        right_inv := fun x ↦ by
          ext
          simp only [Fin.succ_pred, Equiv.apply_symm_apply] }
    have hset : setPDeriv S p = pderiv a (setPDeriv S' p) := by
      rw [← hIns, setPDeriv_insert haNot]
    rw [hset, iteratedPDeriv_succ_apply]
    congr 1
    exact ih S' e'

/-! ### Section 5.1: Ambient space, canonical basis, and ambient dimension -/

/-- The ambient degree bound `D := max(0, deg(p) - κ + ℓ)` (`subsec:ambient-basis`). -/
def ambientDeg {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) (κ ℓ : ℕ) : ℕ :=
  p.totalDegree + ℓ - κ

/-- Explicit formula for `ambientDeg p κ ℓ`. -/
theorem ambientDeg_eq {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) (κ ℓ : ℕ) :
    ambientDeg p κ ℓ = p.totalDegree + ℓ - κ := by rfl

/-- `ambientDeg p κ ℓ` agrees with `max 0 ((p.totalDegree : ℤ) - κ + ℓ)`. -/
theorem ambientDeg_eq_max_int {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) (κ ℓ : ℕ) :
    (ambientDeg p κ ℓ : ℤ) = max 0 ((p.totalDegree : ℤ) - κ + ℓ) := by
  unfold ambientDeg
  omega

/-- The ambient space `W_D` of multilinear polynomials of total degree at most `D`
(`subsec:ambient-basis`). -/
noncomputable def mlAmbientSpace (σ F : Type*) [CommSemiring F] (D : ℕ) :
    Submodule F (MvPolynomial σ F) :=
  restrictDegree σ F 1 ⊓ restrictTotalDegree σ F D

/-- Membership criterion for `mlAmbientSpace`. -/
theorem mem_mlAmbientSpace_iff {σ F : Type*} [CommSemiring F] {D : ℕ} {p : MvPolynomial σ F} :
    p ∈ mlAmbientSpace σ F D ↔ p ∈ restrictDegree σ F 1 ∧ p.totalDegree ≤ D := by
  simp only [mlAmbientSpace, Submodule.mem_inf, mem_restrictTotalDegree]

/-- Index type for the canonical multilinear monomial basis `B_D` of degree at most `D`. -/
abbrev mlBasisIdx (σ : Type*) (D : ℕ) : Type _ :=
  { A : Finset σ // A.card ≤ D }

/-- Every basis monomial `mlMonomial A` with `A.card ≤ D` lies in `mlAmbientSpace σ F D`. -/
theorem mlMonomial_mem_mlAmbientSpace {σ F : Type*} [CommSemiring F] {D : ℕ}
    {A : Finset σ} (hA : A.card ≤ D) : mlMonomial (R := F) A ∈ mlAmbientSpace σ F D :=
  mem_mlAmbientSpace_iff.2 ⟨mlMonomial_mem_restrictDegree A,
    (totalDegree_mlMonomial_le A).trans hA⟩

/-- The canonical monomial basis `B_D` of `mlAmbientSpace σ F D` (`subsec:ambient-basis`). -/
noncomputable def mlAmbientBasis (σ F : Type*) [CommRing F] [Fintype σ] [DecidableEq σ] (D : ℕ) :
    Module.Basis (mlBasisIdx σ D) F (mlAmbientSpace σ F D) :=
  Module.Basis.mk
    (v := fun A : mlBasisIdx σ D ↦ ⟨mlMonomial A.1, mlMonomial_mem_mlAmbientSpace A.2⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc A
      have hval : (∑ B : mlBasisIdx σ D, c B • mlMonomial (R := F) B.1) = 0 := by
        simpa using congrArg Subtype.val hc
      have hcoeff := congrArg (fun q : MvPolynomial σ F ↦ q.coeff (subsetExponents A.1)) hval
      simp only [coeff_sum, coeff_smul, smul_eq_mul, mlMonomial, coeff_monomial] at hcoeff
      rw [show (0 : MvPolynomial σ F).coeff (subsetExponents A.1) = 0 from rfl] at hcoeff
      rw [Finset.sum_eq_single A] at hcoeff
      · simpa using hcoeff
      · intro B _ hBA
        have hne : subsetExponents B.1 ≠ subsetExponents A.1 :=
          fun h ↦ hBA (Subtype.ext (subsetExponents_injective h))
        simp [hne]
      · intro hA; exact (hA (Finset.mem_univ A)).elim)
    (by
      rintro ⟨p, hp⟩ _
      rw [mem_mlAmbientSpace_iff] at hp
      have hcard_of_mem : ∀ s ∈ p.support, s.support.card ≤ D := fun s hs ↦ by
        have hle : s.support.card ≤ s.degree := by
          rw [Finsupp.degree_apply]
          calc s.support.card = ∑ _i ∈ s.support, 1 := by simp
            _ ≤ ∑ i ∈ s.support, s i := Finset.sum_le_sum fun i hi ↦
                Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))
        exact hle.trans ((le_totalDegree hs).trans hp.2)
      have hpSum : (⟨p, mem_mlAmbientSpace_iff.2 hp⟩ : mlAmbientSpace σ F D) =
          ∑ s ∈ p.support.attach, p.coeff s.1 •
            (⟨mlMonomial s.1.support,
              mlMonomial_mem_mlAmbientSpace (hcard_of_mem s.1 s.2)⟩ :
              mlAmbientSpace σ F D) := by
        ext1
        simp only [Submodule.coe_sum, SetLike.val_smul, mlMonomial, smul_monomial, smul_eq_mul,
          mul_one]
        conv_lhs => rw [p.as_sum, ← Finset.sum_attach]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hsle : ∀ i, s.1 i ≤ 1 := (mem_restrictDegree _ _ _).1 hp.1 s.1 s.2
        rw [← eq_subsetExponents_of_le_one hsle]
      rw [hpSum]
      refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨s.1.support, hcard_of_mem s.1 s.2⟩, rfl⟩)

/-- Evaluating `mlAmbientBasis` gives the multilinear monomial `mlMonomial A.1`. -/
@[simp] theorem coe_mlAmbientBasis {σ F : Type*} [CommRing F] [Fintype σ] [DecidableEq σ]
    (D : ℕ) (A : mlBasisIdx σ D) :
    (mlAmbientBasis σ F D A : MvPolynomial σ F) = mlMonomial A.1 := by
  simp [mlAmbientBasis]

/-- The coordinate of `p ∈ mlAmbientSpace σ F D` in `mlAmbientBasis` is
`p.coeff (subsetExponents A)`. -/
@[simp] theorem mlAmbientBasis_repr_apply {σ F : Type*} [CommRing F] [Fintype σ] [DecidableEq σ]
    (D : ℕ) (p : mlAmbientSpace σ F D) (A : mlBasisIdx σ D) :
    (mlAmbientBasis σ F D).repr p A = (p : MvPolynomial σ F).coeff (subsetExponents A.1) := by
  have hsum := congrArg (fun q : mlAmbientSpace σ F D ↦
      (q : MvPolynomial σ F).coeff (subsetExponents A.1))
    ((mlAmbientBasis σ F D).sum_repr p)
  simp only [Submodule.coe_sum, SetLike.val_smul, coe_mlAmbientBasis, coeff_sum, coeff_smul,
    smul_eq_mul, mlMonomial, coeff_monomial] at hsum
  rw [Finset.sum_eq_single A] at hsum
  · simpa using hsum
  · intro B _ hBA
    have hne : subsetExponents B.1 ≠ subsetExponents A.1 :=
      fun h ↦ hBA (Subtype.ext (subsetExponents_injective h))
    simp [hne]
  · intro hA; exact (hA (Finset.mem_univ A)).elim

/-- Dimension of `mlAmbientSpace σ F D` equals `Fintype.card (mlBasisIdx σ D)`. -/
theorem finrank_mlAmbientSpace {σ F : Type*} [Field F] [Fintype σ] (D : ℕ) :
    Module.finrank F (mlAmbientSpace σ F D) = Fintype.card (mlBasisIdx σ D) := by
  classical
  exact Module.finrank_eq_card_basis (mlAmbientBasis σ F D)

/-- Cardinality of `mlBasisIdx σ D` equals `∑_{j=0}^{D} choose(|σ|, j)`. -/
theorem card_mlBasisIdx {σ : Type*} [Fintype σ] (D : ℕ) :
    Fintype.card (mlBasisIdx σ D) = ∑ j ∈ Finset.range (D + 1), (Fintype.card σ).choose j := by
  classical
  have hcard : Fintype.card (mlBasisIdx σ D) =
      (Finset.univ.filter (fun A : Finset σ ↦ A.card ≤ D)).card :=
    Fintype.card_subtype _
  rw [hcard]
  have hbi : Finset.univ.filter (fun A : Finset σ ↦ A.card ≤ D) =
      (Finset.range (D + 1)).biUnion (fun j ↦ Finset.powersetCard j Finset.univ) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h ↦ ⟨A.card, Nat.lt_succ_of_le h, rfl⟩, fun ⟨j, hj,
      hEq⟩ ↦ hEq ▸ Nat.le_of_lt_succ hj⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ]
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro A h1 h2
    exact hne ((Finset.mem_powersetCard.1 h1).2.symm.trans (Finset.mem_powersetCard.1 h2).2)

/-- Ambient dimension `N_{κ,ℓ}(p) := dim_F(W_{κ,ℓ}(p)) = |B_{κ,ℓ}|` (`subsec:ambient-basis`). -/
def spdpAmbientDim {σ F : Type*} [CommSemiring F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) : ℕ :=
  Fintype.card (mlBasisIdx σ (ambientDeg p κ ℓ))

/-- Explicit cardinality formula for `spdpAmbientDim`. -/
theorem spdpAmbientDim_eq {σ F : Type*} [CommSemiring F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    spdpAmbientDim p κ ℓ = Fintype.card (mlBasisIdx σ (ambientDeg p κ ℓ)) := by rfl

/-- `spdpAmbientDim p κ ℓ` equals `Module.finrank F (mlAmbientSpace σ F (ambientDeg p κ ℓ))`. -/
theorem spdpAmbientDim_eq_finrank {σ F : Type*} [Field F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    spdpAmbientDim p κ ℓ = Module.finrank F (mlAmbientSpace σ F (ambientDeg p κ ℓ)) :=
  (finrank_mlAmbientSpace (F := F) (ambientDeg p κ ℓ)).symm

/-- `spdpAmbientDim p κ ℓ = ∑_{j=0}^{D} choose(|σ|, j)`. -/
theorem spdpAmbientDim_eq_sum_choose {σ F : Type*} [CommSemiring F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    spdpAmbientDim p κ ℓ =
      ∑ j ∈ Finset.range (ambientDeg p κ ℓ + 1), (Fintype.card σ).choose j :=
  card_mlBasisIdx (ambientDeg p κ ℓ)

/-! ### Sections 5.2–5.4: SPDP generators, space, matrix, rank, and codimension -/

/-- Row index `(S, m)` of the SPDP matrix `M_{κ,ℓ}(p)`: a derivative subset `S` of size `κ` and
a multilinear shift monomial support `T` of size at most `ℓ` (`def:spdp-matrix`). -/
@[ext] structure SPDPRowIdx (σ : Type*) (κ ℓ : ℕ) where
  /-- Derivative variable set `S ⊆ σ`. -/
  derivSet : Finset σ
  /-- Derivative order `|S| = κ`. -/
  derivCard : derivSet.card = κ
  /-- Shift monomial variable set `T ⊆ σ`. -/
  shiftSet : Finset σ
  /-- Shift degree bound `|T| ≤ ℓ`. -/
  shiftCard : shiftSet.card ≤ ℓ

instance {σ : Type*} [DecidableEq σ] {κ ℓ : ℕ} : DecidableEq (SPDPRowIdx σ κ ℓ) :=
  fun a b ↦ decidable_of_iff (a.derivSet = b.derivSet ∧ a.shiftSet = b.shiftSet)
    ⟨fun ⟨h1, h2⟩ ↦ SPDPRowIdx.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Equivalence between `SPDPRowIdx σ κ ℓ` and pairs of bounded subsets. -/
def spdpRowIdxEquiv (σ : Type*) (κ ℓ : ℕ) :
    SPDPRowIdx σ κ ℓ ≃ { S : Finset σ // S.card = κ } × { T : Finset σ // T.card ≤ ℓ } where
  toFun r := (⟨r.derivSet, r.derivCard⟩, ⟨r.shiftSet, r.shiftCard⟩)
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {σ : Type*} [Fintype σ] {κ ℓ : ℕ} : Fintype (SPDPRowIdx σ κ ℓ) :=
  Fintype.ofEquiv _ (spdpRowIdxEquiv σ κ ℓ).symm

/-- The SPDP generator polynomial `m · ∂_S p` reduced modulo the Boolean ideal
(`def:spdp-generators`). -/
noncomputable def spdpGen {σ F : Type*} [CommRing F] [Finite σ] {κ ℓ : ℕ}
    (p : MvPolynomial σ F) (r : SPDPRowIdx σ κ ℓ) : MvPolynomial σ F :=
  multilinearReduce (mlMonomial r.shiftSet * setPDeriv r.derivSet p)

/-- Explicit formula for `spdpGen`. -/
theorem spdpGen_eq {σ F : Type*} [CommRing F] [Finite σ] {κ ℓ : ℕ}
    (p : MvPolynomial σ F) (r : SPDPRowIdx σ κ ℓ) :
    spdpGen p r = multilinearReduce (mlMonomial r.shiftSet * setPDeriv r.derivSet p) := by rfl

/-- Every SPDP generator lies in the canonical ambient space `W_{κ,ℓ}(p)`. -/
theorem spdpGen_mem_ambient {σ F : Type*} [CommRing F] [Finite σ] {κ ℓ : ℕ}
    (p : MvPolynomial σ F) (r : SPDPRowIdx σ κ ℓ) :
    spdpGen p r ∈ mlAmbientSpace σ F (ambientDeg p κ ℓ) := by
  rw [mem_mlAmbientSpace_iff]
  refine ⟨multilinearReduce_mem_restrictDegree _, ?_⟩
  by_cases hlt : p.totalDegree < κ
  · have h0 : setPDeriv r.derivSet p = 0 :=
      setPDeriv_eq_zero_of_totalDegree_lt (by rw [r.derivCard]; exact hlt)
    simp [spdpGen, h0]
  · refine (totalDegree_multilinearReduce_le _).trans ((totalDegree_mul _ _).trans ?_)
    have h1 : (mlMonomial (R := F) r.shiftSet).totalDegree ≤ ℓ :=
      (totalDegree_mlMonomial_le _).trans r.shiftCard
    have h2 : (setPDeriv r.derivSet p).totalDegree ≤ p.totalDegree - κ := by
      have h := totalDegree_setPDeriv_le r.derivSet p
      rw [r.derivCard] at h
      exact h
    unfold ambientDeg
    omega

/-- The SPDP generating family `G_{κ,ℓ}(p)` (`def:spdp-generators`). -/
noncomputable def spdpGenFamily {σ F : Type*} [CommRing F] [Finite σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) : Set (MvPolynomial σ F) :=
  Set.range (spdpGen (κ := κ) (ℓ := ℓ) p)

/-- The SPDP space `V_{κ,ℓ}(p) := span_F(G_{κ,ℓ}(p))` (`def:Vkl`). -/
noncomputable def spdpSpace {σ F : Type*} [CommRing F] [Finite σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) : Submodule F (MvPolynomial σ F) :=
  Submodule.span F (spdpGenFamily p κ ℓ)

/-- `spdpSpace p κ ℓ` is the span of all SPDP generators `spdpGen p r`. -/
theorem spdpSpace_eq_span {σ F : Type*} [CommRing F] [Finite σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    spdpSpace p κ ℓ = Submodule.span F (Set.range (spdpGen (κ := κ) (ℓ := ℓ) p)) := by rfl

/-- Every SPDP generator lies in `spdpSpace p κ ℓ`. -/
theorem spdpGen_mem_spdpSpace {σ F : Type*} [CommRing F] [Finite σ] {κ ℓ : ℕ}
    (p : MvPolynomial σ F) (r : SPDPRowIdx σ κ ℓ) : spdpGen p r ∈ spdpSpace p κ ℓ :=
  Submodule.subset_span ⟨r, rfl⟩

/-- `spdpSpace p κ ℓ` is finite-dimensional over any field `F` when `σ` is finite. -/
theorem finite_spdpSpace {σ F : Type*} [Field F] [Finite σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) : Module.Finite F (spdpSpace p κ ℓ) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  exact Module.Finite.span_of_finite F (Set.finite_range _)

/-- `V_{κ,ℓ}(p) ⊆ W_{κ,ℓ}(p)` (`def:Vkl`). -/
theorem spdpSpace_le_ambient {σ F : Type*} [CommRing F] [Finite σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    spdpSpace p κ ℓ ≤ mlAmbientSpace σ F (ambientDeg p κ ℓ) := by
  rw [spdpSpace, Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  exact spdpGen_mem_ambient p r

/-- The explicit SPDP coefficient matrix `M_{κ,ℓ}(p)` with respect to an arbitrary basis `B` of
`W_{κ,ℓ}(p)` (`def:spdp-matrix`, `prop:basis-and-perm-invariance`). -/
noncomputable def spdpMatrixInBasis {σ F ι : Type*} [CommRing F] [Finite σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ)
    (B : Module.Basis ι F (mlAmbientSpace σ F (ambientDeg p κ ℓ))) :
    Matrix (SPDPRowIdx σ κ ℓ) ι F :=
  Matrix.of fun r b ↦ B.repr ⟨spdpGen p r, spdpGen_mem_ambient p r⟩ b

/-- Entry formula for `spdpMatrixInBasis`. -/
theorem spdpMatrixInBasis_apply {σ F ι : Type*} [CommRing F] [Finite σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ)
    (B : Module.Basis ι F (mlAmbientSpace σ F (ambientDeg p κ ℓ)))
    (r : SPDPRowIdx σ κ ℓ) (b : ι) :
    spdpMatrixInBasis p κ ℓ B r b = B.repr ⟨spdpGen p r, spdpGen_mem_ambient p r⟩ b := by rfl

/-- The canonical SPDP coefficient matrix `M_{κ,ℓ}(p)` in the canonical monomial basis `B_{κ,ℓ}`
(`def:spdp-matrix`). -/
noncomputable def spdpMatrix {σ F : Type*} [CommRing F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    Matrix (SPDPRowIdx σ κ ℓ) (mlBasisIdx σ (ambientDeg p κ ℓ)) F :=
  Matrix.of fun r b ↦ (spdpGen p r).coeff (subsetExponents b.1)

/-- Entry formula for `spdpMatrix`. -/
theorem spdpMatrix_apply {σ F : Type*} [CommRing F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ)
    (r : SPDPRowIdx σ κ ℓ) (b : mlBasisIdx σ (ambientDeg p κ ℓ)) :
    spdpMatrix p κ ℓ r b = (spdpGen p r).coeff (subsetExponents b.1) := by rfl

/-- `spdpMatrix p κ ℓ` coincides with `spdpMatrixInBasis` for the canonical basis
`mlAmbientBasis`. -/
theorem spdpMatrix_eq_inBasis {σ F : Type*} [CommRing F] [Fintype σ] [DecidableEq σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    spdpMatrix p κ ℓ = spdpMatrixInBasis p κ ℓ (mlAmbientBasis σ F (ambientDeg p κ ℓ)) := by
  ext r b
  simp [spdpMatrix, spdpMatrixInBasis]

/-- The SPDP rank `Γ_{κ,ℓ}(p) := rank(M_{κ,ℓ}(p))` (`def:spdp-rank`). -/
noncomputable def spdpRank {σ F : Type*} [CommRing F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) : ℕ :=
  (spdpMatrix p κ ℓ).rank

/-- `spdpRank p κ ℓ` equals `(spdpMatrix p κ ℓ).rank`. -/
theorem spdpRank_eq_rank_matrix {σ F : Type*} [CommRing F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    spdpRank p κ ℓ = (spdpMatrix p κ ℓ).rank := by rfl

/-- The SPDP codimension `codim_{κ,ℓ}(p) := N_{κ,ℓ}(p) - Γ_{κ,ℓ}(p)` (`def:spdp-codim`). -/
noncomputable def spdpCodim {σ F : Type*} [CommRing F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) : ℕ :=
  spdpAmbientDim p κ ℓ - spdpRank p κ ℓ

/-- Explicit formula `spdpCodim p κ ℓ = spdpAmbientDim p κ ℓ - spdpRank p κ ℓ`. -/
theorem spdpCodim_eq {σ F : Type*} [CommRing F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    spdpCodim p κ ℓ = spdpAmbientDim p κ ℓ - spdpRank p κ ℓ := by rfl

/-- General linear-algebra bridge: for any basis `B` of `W_{κ,ℓ}(p)`, the rank of
`spdpMatrixInBasis p κ ℓ B` equals `Module.finrank F (spdpSpace p κ ℓ)`. -/
theorem rank_spdpMatrixInBasis_eq_finrank {σ F ι : Type*} [Field F] [Finite σ] [Fintype ι]
    (p : MvPolynomial σ F) (κ ℓ : ℕ)
    (B : Module.Basis ι F (mlAmbientSpace σ F (ambientDeg p κ ℓ))) :
    (spdpMatrixInBasis p κ ℓ B).rank = Module.finrank F (spdpSpace p κ ℓ) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  rw [Matrix.rank_eq_finrank_span_row]
  let e : mlAmbientSpace σ F (ambientDeg p κ ℓ) ≃ₗ[F] (ι → F) := B.equivFun
  let Wsub : Submodule F (mlAmbientSpace σ F (ambientDeg p κ ℓ)) :=
    (spdpSpace p κ ℓ).comap (mlAmbientSpace σ F (ambientDeg p κ ℓ)).subtype
  have hle : spdpSpace p κ ℓ ≤ LinearMap.range (mlAmbientSpace σ F (ambientDeg p κ ℓ)).subtype := by
    rw [Submodule.range_subtype]
    exact spdpSpace_le_ambient p κ ℓ
  have hmap : Wsub.map (mlAmbientSpace σ F (ambientDeg p κ ℓ)).subtype = spdpSpace p κ ℓ :=
    Submodule.map_comap_eq_of_le hle
  have hdim1 : Module.finrank F Wsub = Module.finrank F (spdpSpace p κ ℓ) := by
    rw [← hmap]
    exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) Wsub).finrank_eq
  have hrow : Submodule.span F (Set.range (spdpMatrixInBasis p κ ℓ B).row) =
      Wsub.map e.toLinearMap := by
    have hWsub : Wsub = Submodule.span F (Set.range fun r : SPDPRowIdx σ κ ℓ ↦
        (⟨spdpGen p r, spdpGen_mem_ambient p r⟩ : mlAmbientSpace σ F (ambientDeg p κ ℓ))) := by
      apply Submodule.map_injective_of_injective (Submodule.injective_subtype _)
      rw [hmap, Submodule.map_span, ← Set.range_comp]
      rfl
    rw [hWsub, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hrow, ← hdim1]
  exact ((Submodule.equivMapOfInjective e.toLinearMap e.injective Wsub).finrank_eq).symm

/-- Fundamental equality `Γ_{κ,ℓ}(p) = dim_F V_{κ,ℓ}(p)` (`eq:spdp-rank-equals-spddim`,
`def:spdp-rank`). -/
theorem spdpRank_eq_finrank_spdpSpace {σ F : Type*} [Field F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    spdpRank p κ ℓ = Module.finrank F (spdpSpace p κ ℓ) := by
  classical
  rw [spdpRank, spdpMatrix_eq_inBasis]
  exact rank_spdpMatrixInBasis_eq_finrank p κ ℓ (mlAmbientBasis σ F (ambientDeg p κ ℓ))

/-- SPDP rank never exceeds the ambient dimension `N_{κ,ℓ}(p)`. -/
theorem spdpRank_le_ambientDim {σ F : Type*} [Field F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    spdpRank p κ ℓ ≤ spdpAmbientDim p κ ℓ :=
  Matrix.rank_le_card_width (spdpMatrix p κ ℓ)

/-- Rank plus codimension equals the ambient dimension (`def:spdp-codim`). -/
theorem spdpRank_add_spdpCodim {σ F : Type*} [Field F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    spdpRank p κ ℓ + spdpCodim p κ ℓ = spdpAmbientDim p κ ℓ :=
  Nat.add_sub_of_le (spdpRank_le_ambientDim p κ ℓ)

/-! ### Cumulative (`|S| ≤ κ`) SPDP variant (`prop:monotonicity-params` (ii)) -/

/-- Row index `(S, m)` for the cumulative SPDP family with `|S| ≤ κ` and `|T| ≤ ℓ`. -/
@[ext] structure CumSPDPRowIdx (σ : Type*) (κ ℓ : ℕ) where
  /-- Derivative variable set `S ⊆ σ`. -/
  derivSet : Finset σ
  /-- Cumulative derivative order bound `|S| ≤ κ`. -/
  derivCard : derivSet.card ≤ κ
  /-- Shift monomial variable set `T ⊆ σ`. -/
  shiftSet : Finset σ
  /-- Shift degree bound `|T| ≤ ℓ`. -/
  shiftCard : shiftSet.card ≤ ℓ

instance {σ : Type*} [DecidableEq σ] {κ ℓ : ℕ} : DecidableEq (CumSPDPRowIdx σ κ ℓ) :=
  fun a b ↦ decidable_of_iff (a.derivSet = b.derivSet ∧ a.shiftSet = b.shiftSet)
    ⟨fun ⟨h1, h2⟩ ↦ CumSPDPRowIdx.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Equivalence between `CumSPDPRowIdx σ κ ℓ` and pairs of bounded subsets. -/
def cumSPDPRowIdxEquiv (σ : Type*) (κ ℓ : ℕ) :
    CumSPDPRowIdx σ κ ℓ ≃ { S : Finset σ // S.card ≤ κ } × { T : Finset σ // T.card ≤ ℓ } where
  toFun r := (⟨r.derivSet, r.derivCard⟩, ⟨r.shiftSet, r.shiftCard⟩)
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {σ : Type*} [Fintype σ] {κ ℓ : ℕ} : Fintype (CumSPDPRowIdx σ κ ℓ) :=
  Fintype.ofEquiv _ (cumSPDPRowIdxEquiv σ κ ℓ).symm

/-- Cumulative SPDP generator `m · ∂_S p` reduced modulo the Boolean ideal. -/
noncomputable def cumSPDPGen {σ F : Type*} [CommRing F] [Finite σ] {κ ℓ : ℕ}
    (p : MvPolynomial σ F) (r : CumSPDPRowIdx σ κ ℓ) : MvPolynomial σ F :=
  multilinearReduce (mlMonomial r.shiftSet * setPDeriv r.derivSet p)

/-- Explicit formula for `cumSPDPGen`. -/
theorem cumSPDPGen_eq {σ F : Type*} [CommRing F] [Finite σ] {κ ℓ : ℕ}
    (p : MvPolynomial σ F) (r : CumSPDPRowIdx σ κ ℓ) :
    cumSPDPGen p r = multilinearReduce (mlMonomial r.shiftSet * setPDeriv r.derivSet p) := by rfl

/-- Every cumulative SPDP generator lies in `mlAmbientSpace σ F (p.totalDegree + ℓ)`. -/
theorem cumSPDPGen_mem_ambient {σ F : Type*} [CommRing F] [Finite σ] {κ ℓ : ℕ}
    (p : MvPolynomial σ F) (r : CumSPDPRowIdx σ κ ℓ) :
    cumSPDPGen p r ∈ mlAmbientSpace σ F (p.totalDegree + ℓ) := by
  rw [mem_mlAmbientSpace_iff]
  refine ⟨multilinearReduce_mem_restrictDegree _, ?_⟩
  refine (totalDegree_multilinearReduce_le _).trans ((totalDegree_mul _ _).trans ?_)
  have h1 : (mlMonomial (R := F) r.shiftSet).totalDegree ≤ ℓ :=
    (totalDegree_mlMonomial_le _).trans r.shiftCard
  have h2 : (setPDeriv r.derivSet p).totalDegree ≤ p.totalDegree :=
    (totalDegree_setPDeriv_le r.derivSet p).trans (Nat.sub_le _ _)
  omega

/-- The cumulative SPDP space `V_{≤ κ, ℓ}(p)`. -/
noncomputable def cumSPDPSpace {σ F : Type*} [CommRing F] [Finite σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) : Submodule F (MvPolynomial σ F) :=
  Submodule.span F (Set.range (cumSPDPGen (κ := κ) (ℓ := ℓ) p))

/-- `cumSPDPSpace p κ ℓ` is the span of all cumulative SPDP generators. -/
theorem cumSPDPSpace_eq_span {σ F : Type*} [CommRing F] [Finite σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    cumSPDPSpace p κ ℓ = Submodule.span F (Set.range (cumSPDPGen (κ := κ) (ℓ := ℓ) p)) := by rfl

/-- `cumSPDPSpace p κ ℓ` is finite-dimensional over any field `F` when `σ` is finite. -/
theorem finite_cumSPDPSpace {σ F : Type*} [Field F] [Finite σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) : Module.Finite F (cumSPDPSpace p κ ℓ) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  exact Module.Finite.span_of_finite F (Set.finite_range _)

/-- `cumSPDPSpace p κ ℓ` lies in `mlAmbientSpace σ F (p.totalDegree + ℓ)`. -/
theorem cumSPDPSpace_le_ambient {σ F : Type*} [CommRing F] [Finite σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    cumSPDPSpace p κ ℓ ≤ mlAmbientSpace σ F (p.totalDegree + ℓ) := by
  rw [cumSPDPSpace, Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  exact cumSPDPGen_mem_ambient p r

/-- The cumulative SPDP coefficient matrix `M_{≤ κ, ℓ}(p)`. -/
noncomputable def cumSPDPMatrix {σ F : Type*} [CommRing F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    Matrix (CumSPDPRowIdx σ κ ℓ) (mlBasisIdx σ (p.totalDegree + ℓ)) F :=
  Matrix.of fun r b ↦ (cumSPDPGen p r).coeff (subsetExponents b.1)

/-- The cumulative SPDP rank `Γ_{≤ κ, ℓ}(p)` (`prop:monotonicity-params` (ii)). -/
noncomputable def cumSPDPRank {σ F : Type*} [CommRing F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) : ℕ :=
  (cumSPDPMatrix p κ ℓ).rank

/-- `cumSPDPRank p κ ℓ` equals `Module.finrank F (cumSPDPSpace p κ ℓ)`. -/
theorem cumSPDPRank_eq_finrank {σ F : Type*} [Field F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    cumSPDPRank p κ ℓ = Module.finrank F (cumSPDPSpace p κ ℓ) := by
  classical
  rw [cumSPDPRank, Matrix.rank_eq_finrank_span_row]
  let B := mlAmbientBasis σ F (p.totalDegree + ℓ)
  let e : mlAmbientSpace σ F (p.totalDegree + ℓ) ≃ₗ[F]
      (mlBasisIdx σ (p.totalDegree + ℓ) → F) := B.equivFun
  let Wsub : Submodule F (mlAmbientSpace σ F (p.totalDegree + ℓ)) :=
    (cumSPDPSpace p κ ℓ).comap (mlAmbientSpace σ F (p.totalDegree + ℓ)).subtype
  have hle : cumSPDPSpace p κ ℓ ≤
    LinearMap.range (mlAmbientSpace σ F (p.totalDegree + ℓ)).subtype := by
    rw [Submodule.range_subtype]
    exact cumSPDPSpace_le_ambient p κ ℓ
  have hmap : Wsub.map (mlAmbientSpace σ F (p.totalDegree + ℓ)).subtype = cumSPDPSpace p κ ℓ :=
    Submodule.map_comap_eq_of_le hle
  have hdim1 : Module.finrank F Wsub = Module.finrank F (cumSPDPSpace p κ ℓ) := by
    rw [← hmap]
    exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) Wsub).finrank_eq
  have hrow : Submodule.span F (Set.range (cumSPDPMatrix p κ ℓ).row) =
      Wsub.map e.toLinearMap := by
    have hWsub : Wsub = Submodule.span F (Set.range fun r : CumSPDPRowIdx σ κ ℓ ↦
        (⟨cumSPDPGen p r, cumSPDPGen_mem_ambient p r⟩ :
          mlAmbientSpace σ F (p.totalDegree + ℓ))) := by
      apply Submodule.map_injective_of_injective (Submodule.injective_subtype _)
      rw [hmap, Submodule.map_span, ← Set.range_comp]
      rfl
    rw [hWsub, Submodule.map_span, ← Set.range_comp]
    congr 1
    ext v
    simp only [Set.mem_range, Function.comp_apply, LinearEquiv.coe_toLinearMap]
    refine exists_congr fun r ↦ ?_
    constructor <;> intro h <;> ext b
    · have hb := congrFun h b
      simpa [e, B, cumSPDPMatrix] using hb
    · have hb := congrFun h b
      simpa [e, B, cumSPDPMatrix] using hb
  rw [hrow, ← hdim1]
  exact ((Submodule.equivMapOfInjective e.toLinearMap e.injective Wsub).finrank_eq).symm

/-! ### Standard polynomial-ring (unquotiented) SPDP space and rank -/

/-- Index type of all monomials in `σ →₀ ℕ` of total degree at most `D`. -/
abbrev stdMonomialIdx (σ : Type*) (D : ℕ) : Type _ :=
  { s : σ →₀ ℕ // s.degree ≤ D }

/-- Equivalence between `stdMonomialIdx σ D` and `Sym (Option σ) D` (stars-and-bars). -/
noncomputable def stdMonomialIdxEquivSym (σ : Type*) [Fintype σ] [DecidableEq σ] (D : ℕ) :
    stdMonomialIdx σ D ≃ Sym (Option σ) D where
  toFun s :=
    ⟨(Finset.univ.sum fun i : σ ↦ Multiset.replicate (s.1 i) (some i)) +
      Multiset.replicate (D - s.1.degree) none, by
      have hsum : (Finset.univ.sum fun i : σ ↦ s.1 i) = s.1.degree :=
        (Finsupp.degree_eq_sum s.1).symm
      have hcard : ((Finset.univ.sum fun i : σ ↦
          Multiset.replicate (s.1 i) (some i)) +
          Multiset.replicate (D - s.1.degree) none).card =
          (∑ i : σ, s.1 i) + (D - s.1.degree) := by
        simp [Multiset.card_sum]
      rw [hcard, hsum]
      exact Nat.add_sub_of_le s.2⟩
  invFun m :=
    ⟨Finsupp.equivFunOnFinite.symm (fun i : σ ↦ m.1.count (some i)), by
      have htot : m.1.count none + ∑ i : σ, m.1.count (some i) = D := by
        have hsum : ∑ x : Option σ, m.1.count x = m.1.card := by
          rw [← Multiset.toFinset_sum_count_eq m.1]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
          exact Multiset.count_eq_zero.2 (by simpa using hy)
        rw [Fintype.sum_option] at hsum
        exact hsum.trans m.2
      rw [Finsupp.degree_eq_sum]
      have hval : (∑ i : σ, (Finsupp.equivFunOnFinite.symm
          (fun j : σ ↦ m.1.count (some j))) i) = ∑ i : σ, m.1.count (some i) := rfl
      rw [hval]
      omega⟩
  left_inv s := by
    ext i
    change ((Finset.univ.sum fun j : σ ↦ Multiset.replicate (s.1 j) (some j)) +
        Multiset.replicate (D - s.1.degree) none).count (some i) = s.1 i
    rw [Multiset.count_add, Multiset.count_replicate,
      ite_eq_right (fun h ↦ (Option.some_ne_none i h.symm).elim), add_zero,
      Multiset.count_sum', Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Multiset.count_replicate]
      exact ite_eq_right fun h ↦ hji (Option.some_injective _ h)
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  right_inv m := by
    apply Subtype.ext
    rw [Multiset.ext]
    intro x
    cases x with
    | some i =>
      rw [Multiset.count_add, Multiset.count_replicate,
        ite_eq_right (fun h ↦ (Option.some_ne_none i h.symm).elim), add_zero,
        Multiset.count_sum', Finset.sum_eq_single i]
      · rw [Multiset.count_replicate_self]
        rfl
      · intro j _ hji
        rw [Multiset.count_replicate]
        exact ite_eq_right fun h ↦ hji (Option.some_injective _ h)
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    | none =>
      have htot : m.1.count none + ∑ i : σ, m.1.count (some i) = D := by
        have hsum : ∑ y : Option σ, m.1.count y = m.1.card := by
          rw [← Multiset.toFinset_sum_count_eq m.1]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
          exact Multiset.count_eq_zero.2 (by simpa using hy)
        rw [Fintype.sum_option] at hsum
        exact hsum.trans m.2
      have hdeg : (Finsupp.equivFunOnFinite.symm
          (fun i : σ ↦ m.1.count (some i))).degree = ∑ i : σ, m.1.count (some i) := by
        rw [Finsupp.degree_eq_sum]
        rfl
      have hsum0 : (∑ i : σ, Multiset.count none
          (Multiset.replicate ((Finsupp.equivFunOnFinite.symm
            (fun j : σ ↦ m.1.count (some j))) i) (some i))) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Multiset.count_replicate]
        exact ite_eq_right fun h ↦ (Option.some_ne_none i h).elim
      rw [Multiset.count_add, Multiset.count_sum', hsum0, zero_add,
        Multiset.count_replicate_self, hdeg]
      omega

noncomputable instance {σ : Type*} [Fintype σ] [DecidableEq σ] (D : ℕ) :
    Fintype (stdMonomialIdx σ D) :=
  Fintype.ofEquiv (Sym (Option σ) D) (stdMonomialIdxEquivSym σ D).symm

/-- Stars-and-bars cardinality of `stdMonomialIdx σ D`: `choose(|σ| + D, D)`. -/
theorem card_stdMonomialIdx {σ : Type*} [Fintype σ] [DecidableEq σ] (D : ℕ) :
    Fintype.card (stdMonomialIdx σ D) = (Fintype.card σ + D).choose D := by
  rw [Fintype.card_congr (stdMonomialIdxEquivSym σ D), Sym.card_sym_eq_choose,
    Fintype.card_option]
  have h : Fintype.card σ + 1 + D - 1 = Fintype.card σ + D := by omega
  rw [h]

/-- The unquotiented classical shifted partial derivative space `SPD_{κ,ℓ}(p)` over
`MvPolynomial σ F` using multi-index derivatives `iteratedPDeriv` of order `κ` and all shift
monomials of degree at most `ℓ` (`eq:spd-space`). -/
noncomputable def stdSPDPSpace {σ F : Type*} [CommSemiring F]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) : Submodule F (MvPolynomial σ F) :=
  Submodule.span F
    { q | ∃ (α : Fin κ → σ) (m : stdMonomialIdx σ ℓ),
      q = monomial m.1 1 * iteratedPDeriv α p }

/-- Span characterization of `stdSPDPSpace`. -/
theorem stdSPDPSpace_eq_span {σ F : Type*} [CommSemiring F]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    stdSPDPSpace p κ ℓ =
      Submodule.span F
        { q | ∃ (α : Fin κ → σ) (m : stdMonomialIdx σ ℓ),
          q = monomial m.1 1 * iteratedPDeriv α p } := by rfl

/-- The unquotiented squarefree-derivative SPDP space `span { m · ∂_S p : |S| = κ, deg(m) ≤ ℓ }`
in `MvPolynomial σ F`. -/
noncomputable def stdSetSPDPSpace {σ F : Type*} [CommSemiring F]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) : Submodule F (MvPolynomial σ F) :=
  Submodule.span F
    { q | ∃ (S : { S : Finset σ // S.card = κ }) (m : stdMonomialIdx σ ℓ),
      q = monomial m.1 1 * setPDeriv S.1 p }

/-- `stdSetSPDPSpace p κ ℓ ≤ stdSPDPSpace p κ ℓ`. -/
theorem stdSetSPDPSpace_le_stdSPDPSpace {σ F : Type*} [CommSemiring F]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    stdSetSPDPSpace p κ ℓ ≤ stdSPDPSpace p κ ℓ := by
  rw [stdSetSPDPSpace, Submodule.span_le]
  rintro q ⟨⟨S, hS⟩, m, rfl⟩
  have hcard : Fintype.card (Fin κ) = Fintype.card S := by simp [hS]
  obtain ⟨e⟩ := Fintype.card_eq.1 hcard
  refine Submodule.subset_span ⟨fun i ↦ (e i : σ), m, ?_⟩
  rw [setPDeriv_eq_iteratedPDeriv S e p]

/-- The unquotiented SPDP rank `dim_F(SPD_{κ,ℓ}(p))` (`eq:spdp-rank-equals-spddim`). -/
noncomputable def stdSPDPRank {σ F : Type*} [CommSemiring F]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) : ℕ :=
  Module.finrank F (stdSPDPSpace p κ ℓ)

/-- `stdSPDPRank p κ ℓ` equals `Module.finrank F (stdSPDPSpace p κ ℓ)`. -/
theorem stdSPDPRank_eq_finrank {σ F : Type*} [CommSemiring F]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    stdSPDPRank p κ ℓ = Module.finrank F (stdSPDPSpace p κ ℓ) := by rfl

/-- Every generator of `spdpSpace p κ ℓ` is the image under `multilinearReduce` of a generator in
`stdSetSPDPSpace p κ ℓ`. -/
theorem spdpSpace_le_map_multilinearReduce_stdSPDPSpace {σ F : Type*} [CommRing F] [Finite σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    spdpSpace p κ ℓ ≤ (stdSPDPSpace p κ ℓ).map multilinearReduce := by
  refine le_trans ?_ (Submodule.map_mono (stdSetSPDPSpace_le_stdSPDPSpace p κ ℓ))
  rw [spdpSpace, Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  refine ⟨mlMonomial r.shiftSet * setPDeriv r.derivSet p, ?_, rfl⟩
  refine Submodule.subset_span ⟨⟨r.derivSet, r.derivCard⟩,
    ⟨subsetExponents r.shiftSet, (degree_subsetExponents r.shiftSet).symm ▸ r.shiftCard⟩, rfl⟩

/-- `stdSPDPSpace p κ ℓ` is finite-dimensional whenever `σ` is finite. -/
theorem finite_stdSPDPSpace {σ F : Type*} [Field F] [Finite σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    Module.Finite F (stdSPDPSpace p κ ℓ) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  have hset : { q : MvPolynomial σ F | ∃ (α : Fin κ → σ) (m : stdMonomialIdx σ ℓ),
      q = monomial m.1 1 * iteratedPDeriv α p } =
      Set.range (fun pair : (Fin κ → σ) × stdMonomialIdx σ ℓ ↦
        monomial pair.2.1 1 * iteratedPDeriv pair.1 p) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.exists]
    exact ⟨fun ⟨α, m, h⟩ ↦ ⟨α, m, h.symm⟩, fun ⟨α, m, h⟩ ↦ ⟨α, m, h.symm⟩⟩
  rw [stdSPDPSpace, hset]
  exact Module.Finite.span_of_finite F (Set.finite_range _)

/-- Multilinear SPDP rank is at most the unquotiented classical SPD dimension. -/
theorem spdpRank_le_stdSPDPRank {σ F : Type*} [Field F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ) :
    spdpRank p κ ℓ ≤ stdSPDPRank p κ ℓ := by
  have : Module.Finite F (stdSPDPSpace p κ ℓ) := finite_stdSPDPSpace p κ ℓ
  rw [spdpRank_eq_finrank_spdpSpace, stdSPDPRank]
  calc Module.finrank F (spdpSpace p κ ℓ)
      ≤ Module.finrank F ((stdSPDPSpace p κ ℓ).map multilinearReduce) :=
        Submodule.finrank_mono (spdpSpace_le_map_multilinearReduce_stdSPDPSpace p κ ℓ)
    _ ≤ Module.finrank F (stdSPDPSpace p κ ℓ) :=
        Submodule.finrank_map_le multilinearReduce (stdSPDPSpace p κ ℓ)

/-- For a multilinear polynomial `p` at shift degree `ℓ = 0`, `spdpSpace p κ 0` equals the span of
all squarefree order-`κ` partial derivatives `setPDeriv S p`. -/
theorem spdpSpace_ell_zero_of_multilinear {σ F : Type*} [CommRing F] [Finite σ]
    {p : MvPolynomial σ F} (hp : IsMultilinearPoly p) (κ : ℕ) :
    spdpSpace p κ 0 =
      Submodule.span F (Set.range fun S : { S : Finset σ // S.card = κ } ↦ setPDeriv S.1 p) := by
  rw [spdpSpace]
  congr 1
  ext q
  simp only [spdpGenFamily, Set.mem_range]
  constructor
  · rintro ⟨r, rfl⟩
    have hT : r.shiftSet = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero r.shiftCard)
    refine ⟨⟨r.derivSet, r.derivCard⟩, ?_⟩
    simp only [spdpGen, hT, mlMonomial_empty, one_mul]
    exact (multilinearReduce_eq_self (setPDeriv_mem_restrictDegree r.derivSet hp)).symm
  · rintro ⟨⟨S, hS⟩, rfl⟩
    refine ⟨⟨S, hS, ∅, Nat.zero_le 0⟩, ?_⟩
    simp only [spdpGen, mlMonomial_empty, one_mul]
    exact multilinearReduce_eq_self (setPDeriv_mem_restrictDegree S hp)

/-! ### Section 5.6 & 11.1: Blocked / compiled SPDP variant (`subsec:blocked-spdp-compat`) -/

/-- The block support `supp_B(τ)` of an exponent vector `τ : σ →₀ ℕ` under a block assignment
`B : σ → β` (`subsec:compat-spdp-cew`, `main.tex:1966-1970`). -/
def blockSupport {σ β : Type*} [DecidableEq β] (B : σ → β) (τ : σ →₀ ℕ) : Finset β :=
  τ.support.image B

/-- The blocked / compiled SPDP submatrix `M^B_{κ,ℓ}(p)` obtained by restricting `spdpMatrix p κ ℓ`
to admissible rows and columns determined by a block partition (`subsec:blocked-spdp-compat`). -/
noncomputable def blockedSPDPMatrix {σ F : Type*} [CommRing F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ)
    (rowAdm : SPDPRowIdx σ κ ℓ → Prop)
    (colAdm : mlBasisIdx σ (ambientDeg p κ ℓ) → Prop) :
    Matrix { r : SPDPRowIdx σ κ ℓ // rowAdm r }
      { b : mlBasisIdx σ (ambientDeg p κ ℓ) // colAdm b } F :=
  (spdpMatrix p κ ℓ).submatrix Subtype.val Subtype.val

/-- `blockedSPDPMatrix` is the row/column submatrix of `spdpMatrix`. -/
theorem blockedSPDPMatrix_eq {σ F : Type*} [CommRing F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ)
    (rowAdm : SPDPRowIdx σ κ ℓ → Prop)
    (colAdm : mlBasisIdx σ (ambientDeg p κ ℓ) → Prop) :
    blockedSPDPMatrix p κ ℓ rowAdm colAdm =
      (spdpMatrix p κ ℓ).submatrix Subtype.val Subtype.val := by rfl

/-- The blocked / compiled SPDP rank `Γ^B_{κ,ℓ}(p) := rank(M^B_{κ,ℓ}(p))`
(`subsec:blocked-spdp-compat`). -/
noncomputable def blockedSPDPRank {σ F : Type*} [CommRing F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ)
    (rowAdm : SPDPRowIdx σ κ ℓ → Prop)
    (colAdm : mlBasisIdx σ (ambientDeg p κ ℓ) → Prop) [DecidablePred colAdm] : ℕ :=
  (blockedSPDPMatrix p κ ℓ rowAdm colAdm).rank

/-- `blockedSPDPRank` equals the rank of `blockedSPDPMatrix`. -/
theorem blockedSPDPRank_eq {σ F : Type*} [CommRing F] [Fintype σ]
    (p : MvPolynomial σ F) (κ ℓ : ℕ)
    (rowAdm : SPDPRowIdx σ κ ℓ → Prop)
    (colAdm : mlBasisIdx σ (ambientDeg p κ ℓ) → Prop) [DecidablePred colAdm] :
    blockedSPDPRank p κ ℓ rowAdm colAdm =
      (blockedSPDPMatrix p κ ℓ rowAdm colAdm).rank := by rfl

end Papers.arxiv_2512_20729
