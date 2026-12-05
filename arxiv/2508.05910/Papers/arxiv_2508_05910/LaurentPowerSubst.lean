module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wayne Aitken, Kimberly Ayers, and Hanson Smith,
"General Boyd--Lawton Theorems with Multivariable Limits", arXiv:2508.05910 (v1),
https://arxiv.org/abs/2508.05910v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Laurent
public import PaperLib.NumberTheory.MahlerMeasure.BoydLawton
public import Papers.arxiv_2508_05910.BoydHeights

/-!
# Laurent Polynomial Power Substitutions, Nonvanishing, and Torus Norm Reduction

This file formalizes the multivariate and univariate Laurent polynomial carriers, matrix and
cocharacter power substitutions $P^{(A)}$ and $P^{(\mathbf{r})}$, Lemma 4.1, and Lemma 4.6 from
Sections 1 and 4 of
Aitken, Ayers, and Smith (*General Boyd--Lawton Theorems with Multivariable Limits*,
`arXiv:2508.05910v1`).

## Main declarations

* `laurentEvalTorus`, `univariateLaurentEval`, `mvPolynomialToLaurent`: evaluation of multivariate
  Laurent polynomials `AddMonoidAlgebra ℂ (Fin n → ℤ)` on `Fin n → Circle` and univariate Laurent
  polynomials `LaurentPolynomial ℂ` on `Circle`, together with the canonical embedding of
  `MvPolynomial (Fin n) ℂ` and torus injectivity `laurentEvalTorus_injective`.
* `laurentMinShift`, `laurentToMvPolynomial`, `laurentToMvPolynomial_ne_zero`,
  `norm_eval_laurentToMvPolynomial`, `exists_mvPolynomial_norm_eq_on_torus`: reduction of Laurent
  polynomials to ordinary polynomials with identical modulus on $\mathbb{T}^n$.
* `laurentMatrixSubst`, `laurentCocharSubst`: matrix power substitution $P^{(A)}$ and cocharacter
  power substitution $P^{(\mathbf{r})}$, satisfying $P^{(A)} = P \circ q_A$ on $\mathbb{T}^m$,
  $P^{(\mathbf{r})} = P \circ q_{\mathbf{r}}$ on $\mathbb{T}$, and compatibility with
  `MvPolynomial.kroneckerSubst`.
* `laurentExpDiameter`, `injOn_support_vecMul_of_boydHeight`,
  `laurentMatrixSubst_ne_zero_of_boydHeight`, `exists_nat_bound_laurentMatrixSubst_ne_zero`,
  `exists_ereal_bound_laurentMatrixSubst_ne_zero`: nonvanishing of $P^{(A)}$ for large Boyd height.

## Source correspondence

* Section 1 (lines 319--350) & Section 4 introduction (lines 960--980): `laurentEvalTorus`,
  `univariateLaurentEval`, `mvPolynomialToLaurent`, `laurentMatrixSubst`, `laurentCocharSubst`,
  `laurentEvalTorus_laurentMatrixSubst`, `univariateLaurentEval_laurentCocharSubst`,
  `laurentCocharSubst_mvPolynomialToLaurent`.
* Lemma 4.1 (`\label{Pqr_nonvanishing}`, lines 983--1007): `laurentExpDiameter`,
  `injOn_support_vecMul_of_boydHeight`, `laurentMatrixSubst_ne_zero_of_boydHeight`,
  `exists_nat_bound_laurentMatrixSubst_ne_zero`, `exists_ereal_bound_laurentMatrixSubst_ne_zero`,
  `laurentCocharSubst_ne_zero_of_boydHeight`.
* Lemma 4.6 (`\label{lem: PolyLaurSwap1}`, lines 1205--1224): `laurentMinShift`,
  `laurentToMvPolynomial`, `laurentToMvPolynomial_ne_zero`, `eval_laurentToMvPolynomial_eq_mul`,
  `norm_eval_laurentToMvPolynomial`, `exists_mvPolynomial_norm_eq_on_torus`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2508_05910

open scoped BigOperators ENNReal NNReal

/-! ### Torus Evaluation of Multivariate and Univariate Laurent Polynomials -/

/-- Multiplicative homomorphism sending `α : Multiplicative (Fin n → ℤ)` to the continuous character
function `z ↦ (TauCeti.circleProductCharacter α.toAdd z : ℂ)` on `Fin n → Circle`. -/
noncomputable def torusMonomialHom (n : ℕ) :
    Multiplicative (Fin n → ℤ) →* C(Fin n → Circle, ℂ) where
  toFun α := ⟨fun z ↦ (TauCeti.circleProductCharacter α.toAdd z : ℂ),
    continuous_subtype_val.comp (TauCeti.circleProductCharacter α.toAdd).continuous⟩
  map_one' := by ext z; simp [TauCeti.circleProductCharacter_zero]
  map_mul' α β := by
    ext z
    change (TauCeti.circleProductCharacter (α.toAdd + β.toAdd) z : ℂ) = _
    rw [TauCeti.circleProductCharacter_add]
    rfl

private lemma coe_circle_prod_zpow {ι : Type*} (s : Finset ι) (z : ι → Circle) (α : ι → ℤ) :
    ((∏ i ∈ s, z i ^ α i : Circle) : ℂ) = ∏ i ∈ s, (z i : ℂ) ^ α i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Circle.coe_mul, ih, Circle.coe_zpow]

/-- Evaluation of a multivariate Laurent polynomial `P : AddMonoidAlgebra ℂ (Fin n → ℤ)` as a
continuous complex-valued function on the unit torus `Fin n → Circle`. -/
noncomputable def laurentEvalTorus {n : ℕ} :
    AddMonoidAlgebra ℂ (Fin n → ℤ) →ₐ[ℂ] C(Fin n → Circle, ℂ) :=
  AddMonoidAlgebra.lift ℂ C(Fin n → Circle, ℂ) (Fin n → ℤ) (torusMonomialHom n)

/-- Defining formula for `laurentEvalTorus`. -/
theorem laurentEvalTorus_def {n : ℕ} :
    laurentEvalTorus (n := n) =
      AddMonoidAlgebra.lift ℂ C(Fin n → Circle, ℂ) (Fin n → ℤ) (torusMonomialHom n) := rfl

@[simp, grind =]
theorem laurentEvalTorus_single {n : ℕ} (α : Fin n → ℤ) (c : ℂ) (z : Fin n → Circle) :
    laurentEvalTorus (AddMonoidAlgebra.single α c) z = c * ∏ i : Fin n, (z i : ℂ) ^ α i := by
  rw [laurentEvalTorus_def, AddMonoidAlgebra.lift_single]
  simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, torusMonomialHom,
    MonoidHom.coe_mk, OneHom.coe_mk, ContinuousMap.coe_mk, toAdd_ofAdd,
    TauCeti.circleProductCharacter_apply, coe_circle_prod_zpow]

/-- Sum-over-support formula for `laurentEvalTorus P z`. -/
theorem laurentEvalTorus_apply {n : ℕ} (P : AddMonoidAlgebra ℂ (Fin n → ℤ)) (z : Fin n → Circle) :
    laurentEvalTorus P z = ∑ α ∈ P.coeff.support, P.coeff α * ∏ i : Fin n, (z i : ℂ) ^ α i := by
  rw [laurentEvalTorus_def, AddMonoidAlgebra.lift_apply, Finsupp.sum, ContinuousMap.coe_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, torusMonomialHom,
    MonoidHom.coe_mk, OneHom.coe_mk, ContinuousMap.coe_mk, toAdd_ofAdd,
    TauCeti.circleProductCharacter_apply, coe_circle_prod_zpow]

/-- Multiplicative homomorphism sending `k : Multiplicative ℤ` to `z ↦ (z : ℂ) ^ k.toAdd` on
`Circle`. -/
noncomputable def circleMonomialHom : Multiplicative ℤ →* C(Circle, ℂ) where
  toFun k := ⟨fun z ↦ ((z ^ k.toAdd : Circle) : ℂ), continuous_subtype_val.comp (continuous_zpow _)⟩
  map_one' := by ext z; simp
  map_mul' a b := by ext z; change ((z ^ (a.toAdd + b.toAdd) : Circle) : ℂ) = _; simp [zpow_add]

/-- Evaluation of a univariate Laurent polynomial `Q : LaurentPolynomial ℂ` as a continuous
function on `Circle`. -/
noncomputable def univariateLaurentEval : LaurentPolynomial ℂ →ₐ[ℂ] C(Circle, ℂ) :=
  AddMonoidAlgebra.lift ℂ C(Circle, ℂ) ℤ circleMonomialHom

/-- Defining formula for `univariateLaurentEval`. -/
theorem univariateLaurentEval_def :
    univariateLaurentEval = AddMonoidAlgebra.lift ℂ C(Circle, ℂ) ℤ circleMonomialHom := rfl

/-- Evaluation of a single univariate monomial `AddMonoidAlgebra.single k c` on `Circle`. -/
@[grind =]
theorem univariateLaurentEval_single (k : ℤ) (c : ℂ) (z : Circle) :
    univariateLaurentEval (AddMonoidAlgebra.single k c) z = c * (z : ℂ) ^ k := by
  rw [univariateLaurentEval_def, AddMonoidAlgebra.lift_single]
  simp [circleMonomialHom]

@[simp, grind =]
theorem univariateLaurentEval_T (k : ℤ) (z : Circle) :
    univariateLaurentEval (LaurentPolynomial.T k) z = (z : ℂ) ^ k := by
  rw [LaurentPolynomial.T, univariateLaurentEval_single, one_mul]

@[simp, grind =]
theorem univariateLaurentEval_C (c : ℂ) (z : Circle) :
    univariateLaurentEval (LaurentPolynomial.C c) z = c := by
  rw [← LaurentPolynomial.single_eq_C, univariateLaurentEval_single, zpow_zero, mul_one]

/-- Sum-over-support formula for `univariateLaurentEval Q z`. -/
theorem univariateLaurentEval_apply (Q : LaurentPolynomial ℂ) (z : Circle) :
    univariateLaurentEval Q z = ∑ k ∈ Q.coeff.support, Q.coeff k * (z : ℂ) ^ k := by
  rw [univariateLaurentEval_def, AddMonoidAlgebra.lift_apply, Finsupp.sum, ContinuousMap.coe_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [circleMonomialHom]

/-- `univariateLaurentEval` on `p.toLaurent` agrees with `Polynomial.eval` on `Circle`. -/
@[simp, grind =]
theorem univariateLaurentEval_toLaurent (p : Polynomial ℂ) (z : Circle) :
    univariateLaurentEval p.toLaurent z = p.eval (z : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow]
    simp [map_mul]

/-- Canonical algebra embedding of `MvPolynomial (Fin n) ℂ` into
`AddMonoidAlgebra ℂ (Fin n → ℤ)`. -/
noncomputable def mvPolynomialToLaurent {n : ℕ} :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin n → ℤ) :=
  MvPolynomial.aeval fun i : Fin n ↦ AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℂ)

/-- Defining formula for `mvPolynomialToLaurent`. -/
theorem mvPolynomialToLaurent_def {n : ℕ} :
    mvPolynomialToLaurent (n := n) =
      MvPolynomial.aeval fun i : Fin n ↦ AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℂ) :=
  rfl

@[simp, grind =]
theorem laurentEvalTorus_mvPolynomialToLaurent {n : ℕ} (Q : MvPolynomial (Fin n) ℂ)
    (z : Fin n → Circle) :
    laurentEvalTorus (mvPolynomialToLaurent Q) z = MvPolynomial.eval (fun i ↦ (z i : ℂ)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [mvPolynomialToLaurent_def]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, ContinuousMap.mul_apply, MvPolynomial.eval_mul, MvPolynomial.eval_X,
      hp, mvPolynomialToLaurent_def, MvPolynomial.aeval_X, laurentEvalTorus_single, one_mul]
    congr 1
    rw [Finset.prod_eq_single i
      (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp

/-- `MvPolynomial.eval` on `UnitAddTorus (Fin n)` via `unitAddTorusEquivPiCircle` agrees with
`MvPolynomial.toUnitAddTorus`. -/
theorem eval_unitAddTorusToPiCircle {n : ℕ} (Q : MvPolynomial (Fin n) ℂ)
    (θ : UnitAddTorus (Fin n)) :
    MvPolynomial.eval (fun i ↦ ((TauCeti.unitAddTorusEquivPiCircle θ).toMul i : ℂ)) Q =
      MvPolynomial.toUnitAddTorus (Fin n) Q θ := by
  have hfun : (fun i : Fin n ↦ ((TauCeti.unitAddTorusEquivPiCircle θ).toMul i : ℂ)) =
      fun i ↦ fourier 1 (θ i) := by
    funext i
    rw [TauCeti.toMul_unitAddTorusEquivPiCircle_apply, fourier_one]
  rw [MvPolynomial.toUnitAddTorus_apply, hfun]

/-- `mvPolynomialToLaurent` is injective (in particular preserves nonvanishing). -/
theorem mvPolynomialToLaurent_injective (n : ℕ) :
    Function.Injective (mvPolynomialToLaurent (n := n)) := by
  intro P Q hPQ
  apply MvPolynomial.toUnitAddTorus_injective (Fin n)
  ext θ
  rw [← eval_unitAddTorusToPiCircle, ← eval_unitAddTorusToPiCircle,
    ← laurentEvalTorus_mvPolynomialToLaurent, ← laurentEvalTorus_mvPolynomialToLaurent, hPQ]

/-! ### Reduction of Laurent Polynomials to Polynomials on the Unit Torus (Lemma 4.6) -/

/-- Coordinatewise nonnegative shift `k_i = sup_{α ∈ P.coeff.support} (-α_i)₊` clearing negative
exponents of `P : AddMonoidAlgebra ℂ (Fin n → ℤ)`. -/
def laurentMinShift {n : ℕ} (P : AddMonoidAlgebra ℂ (Fin n → ℤ)) (i : Fin n) : ℕ :=
  P.coeff.support.sup fun α ↦ (-α i).toNat

/-- Shifted nonnegative multi-index `α + laurentMinShift P` in `Fin n →₀ ℕ`. -/
noncomputable def laurentShiftedExp {n : ℕ} (P : AddMonoidAlgebra ℂ (Fin n → ℤ))
    (α : Fin n → ℤ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (α i + (laurentMinShift P i : ℤ)).toNat

private lemma coe_laurentShiftedExp_of_mem_support {n : ℕ} {P : AddMonoidAlgebra ℂ (Fin n → ℤ)}
    {α : Fin n → ℤ} (hα : α ∈ P.coeff.support) (i : Fin n) :
    ((laurentShiftedExp P α i : ℕ) : ℤ) = α i + (laurentMinShift P i : ℤ) := by
  change (((α i + (laurentMinShift P i : ℤ)).toNat : ℕ) : ℤ) = _
  have hle : (-α i).toNat ≤ laurentMinShift P i :=
    Finset.le_sup (f := fun β : Fin n → ℤ ↦ (-β i).toNat) hα
  omega

private lemma injOn_support_laurentShiftedExp {n : ℕ} (P : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    Set.InjOn (laurentShiftedExp P) P.coeff.support := by
  intro α hα β hβ h
  funext i
  have h₁ := coe_laurentShiftedExp_of_mem_support hα i
  have h₂ := coe_laurentShiftedExp_of_mem_support hβ i
  have hi : laurentShiftedExp P α i = laurentShiftedExp P β i := congrArg (fun m ↦ m i) h
  omega

/-- Ordinary polynomial $Q(Z_1, \dots, Z_n) = Z_1^{k_1} \cdots Z_n^{k_n} P(Z_1, \dots, Z_n)$ in
`MvPolynomial (Fin n) ℂ` obtained by clearing negative exponents of `P`. -/
noncomputable def laurentToMvPolynomial {n : ℕ} (P : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    MvPolynomial (Fin n) ℂ :=
  ∑ α ∈ P.coeff.support, MvPolynomial.monomial (laurentShiftedExp P α) (P.coeff α)

/-- Defining formula for `laurentToMvPolynomial`. -/
theorem laurentToMvPolynomial_def {n : ℕ} (P : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentToMvPolynomial P =
      ∑ α ∈ P.coeff.support, MvPolynomial.monomial (laurentShiftedExp P α) (P.coeff α) := rfl

/-- Clearing negative exponents preserves nonvanishing (`P ≠ 0 → laurentToMvPolynomial P ≠ 0`). -/
theorem laurentToMvPolynomial_ne_zero {n : ℕ} {P : AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : P ≠ 0) :
    laurentToMvPolynomial P ≠ 0 := by
  have hP_coeff : P.coeff ≠ 0 := mt AddMonoidAlgebra.coeff_eq_zero.mp hP
  obtain ⟨α, hα⟩ := Finsupp.support_nonempty_iff.mpr hP_coeff
  intro hzero
  have hcoeff : (laurentToMvPolynomial P).coeff (laurentShiftedExp P α) = P.coeff α := by
    rw [laurentToMvPolynomial_def, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single α
      (fun β hβ hβα ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (injOn_support_laurentShiftedExp P hβ hα h) hβα)
      (fun habs ↦ absurd hα habs)]
    simp
  rw [hzero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
  exact Finsupp.mem_support_iff.mp hα hcoeff.symm

/-- Factorization $Q(z) = \bigl(\prod_i z_i^{k_i}\bigr) P(z)$ on `Fin n → Circle`. -/
theorem eval_laurentToMvPolynomial_eq_mul {n : ℕ} (P : AddMonoidAlgebra ℂ (Fin n → ℤ))
    (z : Fin n → Circle) :
    MvPolynomial.eval (fun i ↦ (z i : ℂ)) (laurentToMvPolynomial P) =
      (∏ i : Fin n, (z i : ℂ) ^ laurentMinShift P i) * laurentEvalTorus P z := by
  rw [laurentToMvPolynomial_def, map_sum, laurentEvalTorus_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ ↦ pow_zero _)]
  have hprod : (∏ i : Fin n, (z i : ℂ) ^ laurentShiftedExp P α i) =
      (∏ i : Fin n, (z i : ℂ) ^ laurentMinShift P i) * ∏ i : Fin n, (z i : ℂ) ^ α i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_natCast, coe_laurentShiftedExp_of_mem_support hα i,
      zpow_add₀ (Circle.coe_ne_zero (z i)), zpow_natCast, mul_comm]
  rw [hprod]
  ring

/-- `laurentToMvPolynomial P` has the same modulus as `P` at every point of `Fin n → Circle`. -/
theorem norm_eval_laurentToMvPolynomial {n : ℕ} (P : AddMonoidAlgebra ℂ (Fin n → ℤ))
    (z : Fin n → Circle) :
    ‖MvPolynomial.eval (fun i ↦ (z i : ℂ)) (laurentToMvPolynomial P)‖ =
      ‖laurentEvalTorus P z‖ := by
  rw [eval_laurentToMvPolynomial_eq_mul, norm_mul, norm_prod]
  simp [Circle.norm_coe]

/-- For every nonzero Laurent polynomial `P : AddMonoidAlgebra ℂ (Fin n → ℤ)`, there exists a
nonzero ordinary polynomial `Q : MvPolynomial (Fin n) ℂ` such that
`‖laurentEvalTorus P z‖ = ‖MvPolynomial.eval z Q‖` for all `z : Fin n → Circle`. -/
theorem exists_mvPolynomial_norm_eq_on_torus {n : ℕ} {P : AddMonoidAlgebra ℂ (Fin n → ℤ)}
    (hP : P ≠ 0) :
    ∃ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 ∧
      ∀ z : Fin n → Circle,
        ‖laurentEvalTorus P z‖ = ‖MvPolynomial.eval (fun i ↦ (z i : ℂ)) Q‖ :=
  ⟨laurentToMvPolynomial P, laurentToMvPolynomial_ne_zero hP,
    fun z ↦ (norm_eval_laurentToMvPolynomial P z).symm⟩

/-- Two multivariate Laurent polynomials induce the same function on `Fin n → Circle` if and only
if they are equal (`laurentEvalTorus` is injective). -/
theorem laurentEvalTorus_injective (n : ℕ) : Function.Injective (laurentEvalTorus (n := n)) := by
  refine (injective_iff_map_eq_zero (laurentEvalTorus (n := n))).mpr fun P hP ↦ ?_
  by_contra hP_ne
  apply laurentToMvPolynomial_ne_zero hP_ne
  apply MvPolynomial.toUnitAddTorus_injective (Fin n)
  ext θ
  rw [← eval_unitAddTorusToPiCircle, eval_laurentToMvPolynomial_eq_mul, hP]
  simp

/-! ### Matrix and Cocharacter Power Substitutions -/

/-- Additive monoid homomorphism `(Fin n → ℤ) →+ (Fin m → ℤ)` given by `α ↦ Matrix.vecMul α A`. -/
def vecMulAddMonoidHom {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) : (Fin n → ℤ) →+ (Fin m → ℤ) where
  toFun α := Matrix.vecMul α A
  map_zero' := Matrix.zero_vecMul A
  map_add' α β :=
    funext fun _ ↦ by simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem vecMulAddMonoidHom_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (α : Fin n → ℤ) :
    vecMulAddMonoidHom A α = Matrix.vecMul α A := rfl

/-- Matrix power substitution $P \mapsto P^{(A)}$ sending $P \in \mathbb{C}[Z_1^{\pm 1}, \dots,
Z_n^{\pm 1}]$ and $A \in M_{n, m}(\mathbb{Z})$ to $P^{(A)} \in \mathbb{C}[Z_1^{\pm 1}, \dots,
Z_m^{\pm 1}]$. -/
noncomputable def laurentMatrixSubst {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin m → ℤ) :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (vecMulAddMonoidHom A)

/-- Defining formula for `laurentMatrixSubst`. -/
theorem laurentMatrixSubst_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    laurentMatrixSubst A = AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (vecMulAddMonoidHom A) := rfl

@[simp, grind =]
theorem laurentMatrixSubst_single {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (α : Fin n → ℤ)
    (c : ℂ) :
    laurentMatrixSubst A (AddMonoidAlgebra.single α c) =
      AddMonoidAlgebra.single (Matrix.vecMul α A) c := by
  simp [laurentMatrixSubst_def]

@[simp, grind =]
theorem laurentMatrixSubst_one {n : ℕ} (P : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentMatrixSubst (1 : Matrix (Fin n) (Fin n) ℤ) P = P := by
  have hid : vecMulAddMonoidHom (1 : Matrix (Fin n) (Fin n) ℤ) = AddMonoidHom.id _ :=
    AddMonoidHom.ext fun α ↦ by simp
  rw [laurentMatrixSubst_def, hid, AddMonoidAlgebra.mapDomainAlgHom_id]
  rfl

/-- Iterated matrix power substitution satisfies $(P^{(A)})^{(B)} = P^{(A B)}$. -/
@[simp, grind =]
theorem laurentMatrixSubst_comp {n m l : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (B : Matrix (Fin m) (Fin l) ℤ) (P : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentMatrixSubst B (laurentMatrixSubst A P) = laurentMatrixSubst (A * B) P := by
  have hcomp : (vecMulAddMonoidHom B).comp (vecMulAddMonoidHom A) = vecMulAddMonoidHom (A * B) :=
    AddMonoidHom.ext fun α ↦ by simp [Matrix.vecMul_vecMul]
  change ((AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (vecMulAddMonoidHom B)).comp
    (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (vecMulAddMonoidHom A))) P = _
  rw [← AddMonoidAlgebra.mapDomainAlgHom_comp, hcomp, laurentMatrixSubst_def]

/-- Evaluating $P^{(A)}$ on $\mathbb{T}^m$ agrees with $P \circ q_A$. -/
@[simp, grind =]
theorem laurentEvalTorus_laurentMatrixSubst {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (P : AddMonoidAlgebra ℂ (Fin n → ℤ)) (z : Fin m → Circle) :
    laurentEvalTorus (laurentMatrixSubst A P) z = laurentEvalTorus P (torusHom A z) := by
  induction P using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add α c p _ _ ih =>
    simp only [map_add, ContinuousMap.add_apply, ih, laurentMatrixSubst_single,
      laurentEvalTorus_single]
    congr 2
    rw [← coe_circle_prod_zpow, ← coe_circle_prod_zpow, ← TauCeti.circleProductCharacter_apply,
      ← TauCeti.circleProductCharacter_apply]
    exact congrArg Subtype.val
      (DFunLike.congr_fun (circleProductCharacter_comp_torusHom α A).symm z)

/-- Additive monoid homomorphism `(Fin n → ℤ) →+ ℤ` given by `α ↦ dotProduct α r`. -/
def dotProductAddMonoidHom {n : ℕ} (r : Fin n → ℤ) : (Fin n → ℤ) →+ ℤ where
  toFun α := dotProduct α r
  map_zero' := zero_dotProduct r
  map_add' α β := add_dotProduct α β r

@[simp, grind =]
theorem dotProductAddMonoidHom_apply {n : ℕ} (r : Fin n → ℤ) (α : Fin n → ℤ) :
    dotProductAddMonoidHom r α = dotProduct α r := rfl

/-- Single-variable power substitution $P \mapsto P^{(\mathbf{r})} \in \mathbb{C}[Z^{\pm 1}]$
associated to a lattice vector $\mathbf{r} \in \mathbb{Z}^n$. -/
noncomputable def laurentCocharSubst {n : ℕ} (r : Fin n → ℤ) :
    AddMonoidAlgebra ℂ (Fin n → ℤ) →ₐ[ℂ] LaurentPolynomial ℂ :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (dotProductAddMonoidHom r)

/-- Defining formula for `laurentCocharSubst`. -/
theorem laurentCocharSubst_def {n : ℕ} (r : Fin n → ℤ) :
    laurentCocharSubst r = AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (dotProductAddMonoidHom r) := rfl

@[simp, grind =]
theorem laurentCocharSubst_single {n : ℕ} (r α : Fin n → ℤ) (c : ℂ) :
    laurentCocharSubst r (AddMonoidAlgebra.single α c) =
      AddMonoidAlgebra.single (dotProduct α r) c := by
  simp [laurentCocharSubst_def]

/-- Compatibility of cocharacter and matrix power substitutions:
$P^{(A \mathbf{r})} = (P^{(A)})^{(\mathbf{r})}$. -/
@[simp, grind =]
theorem laurentCocharSubst_mulVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (r : Fin m → ℤ)
    (P : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentCocharSubst (Matrix.mulVec A r) P = laurentCocharSubst r (laurentMatrixSubst A P) := by
  have hcomp : (dotProductAddMonoidHom r).comp (vecMulAddMonoidHom A) =
      dotProductAddMonoidHom (Matrix.mulVec A r) :=
    AddMonoidHom.ext fun α ↦ by simp [Matrix.dotProduct_mulVec]
  change _ = ((AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (dotProductAddMonoidHom r)).comp
    (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (vecMulAddMonoidHom A))) P
  rw [← AddMonoidAlgebra.mapDomainAlgHom_comp, hcomp, laurentCocharSubst_def]

/-- Evaluating $P^{(\mathbf{r})}$ on $\mathbb{T}$ agrees with $P \circ q_{\mathbf{r}}$. -/
@[simp, grind =]
theorem univariateLaurentEval_laurentCocharSubst {n : ℕ} (r : Fin n → ℤ)
    (P : AddMonoidAlgebra ℂ (Fin n → ℤ)) (z : Circle) :
    univariateLaurentEval (laurentCocharSubst r P) z = laurentEvalTorus P (torusCochar r z) := by
  induction P using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add α c p _ _ ih =>
    simp only [map_add, ContinuousMap.add_apply, ih, laurentCocharSubst_single,
      univariateLaurentEval_single, laurentEvalTorus_single]
    congr 2
    rw [← Circle.coe_zpow, ← coe_circle_prod_zpow]
    congr 1
    have hc := DFunLike.congr_fun (circleProductCharacter_comp_torusCochar α r) z
    change TauCeti.circleProductCharacter α (torusCochar r z) = z ^ (α ⬝ᵥ r) at hc
    rw [TauCeti.circleProductCharacter_apply] at hc
    exact hc.symm

/-- On nonnegative exponent vectors `r : Fin n → ℕ` and ordinary polynomials
`Q : MvPolynomial (Fin n) ℂ`, `laurentCocharSubst` agrees with `MvPolynomial.kroneckerSubst`. -/
theorem laurentCocharSubst_mvPolynomialToLaurent {n : ℕ} (r : Fin n → ℕ)
    (Q : MvPolynomial (Fin n) ℂ) :
    laurentCocharSubst (fun i ↦ (r i : ℤ)) (mvPolynomialToLaurent Q) =
      (MvPolynomial.kroneckerSubst r Q).toLaurent := by
  change ((laurentCocharSubst (fun i ↦ (r i : ℤ))).comp mvPolynomialToLaurent) Q =
    (Polynomial.toLaurentAlg.comp (MvPolynomial.kroneckerSubst r)) Q
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) Q
  rw [AlgHom.comp_apply, AlgHom.comp_apply, mvPolynomialToLaurent_def, MvPolynomial.aeval_X,
    laurentCocharSubst_single, MvPolynomial.kroneckerSubst_X, Polynomial.toLaurentAlg_apply,
    Polynomial.toLaurent_X_pow, LaurentPolynomial.T]
  congr 1
  simp

/-! ### Nonvanishing of Power Substitutions for Large Boyd Height (Lemma 4.1) -/

/-- Twice the maximal $\ell^\infty$ norm of exponents in `P.coeff.support`, bounding the
$\ell^\infty$ distance between any two exponents of `P`. -/
def laurentExpDiameter {n : ℕ} (P : AddMonoidAlgebra ℂ (Fin n → ℤ)) : ℕ :=
  2 * P.coeff.support.sup MvPolynomial.intVecSupNorm

/-- Defining formula for `laurentExpDiameter`. -/
theorem laurentExpDiameter_def {n : ℕ} (P : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentExpDiameter P = 2 * P.coeff.support.sup MvPolynomial.intVecSupNorm := rfl

/-- If `(laurentExpDiameter P + 1 : ℕ∞) ≤ matrixBoydHeight A`, then `α ↦ Matrix.vecMul α A` is
injective on `P.coeff.support`. -/
theorem injOn_support_vecMul_of_boydHeight {n m : ℕ} {P : AddMonoidAlgebra ℂ (Fin n → ℤ)}
    {A : Matrix (Fin n) (Fin m) ℤ}
    (hA : ((laurentExpDiameter P + 1 : ℕ) : ℕ∞) ≤ matrixBoydHeight A) :
    Set.InjOn (fun α : Fin n → ℤ ↦ Matrix.vecMul α A) P.coeff.support := by
  intro α hα β hβ hαβ
  change Matrix.vecMul α A = Matrix.vecMul β A at hαβ
  by_contra hne
  have hv_ne : α - β ≠ 0 := sub_ne_zero.mpr hne
  have hv_vec : Matrix.vecMul (α - β) A = 0 := by
    funext j
    have hj := congrFun hαβ j
    simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
      Pi.zero_apply] at hj ⊢
    omega
  have hnorm_le : MvPolynomial.intVecSupNorm (α - β) ≤ laurentExpDiameter P := by
    refine MvPolynomial.intVecSupNorm_le_iff.mpr fun i ↦ ?_
    rw [Pi.sub_apply]
    have hα_le : (α i).natAbs ≤ P.coeff.support.sup MvPolynomial.intVecSupNorm :=
      (MvPolynomial.natAbs_le_intVecSupNorm α i).trans (Finset.le_sup hα)
    have hβ_le : (β i).natAbs ≤ P.coeff.support.sup MvPolynomial.intVecSupNorm :=
      (MvPolynomial.natAbs_le_intVecSupNorm β i).trans (Finset.le_sup hβ)
    have htri : (α i - β i).natAbs ≤ (α i).natAbs + (β i).natAbs := Int.natAbs_sub_le _ _
    rw [laurentExpDiameter_def]
    omega
  have hboyd_le : laurentExpDiameter P + 1 ≤ MvPolynomial.intVecSupNorm (α - β) :=
    natCast_le_matrixBoydHeight_iff.mp hA (α - β) hv_ne hv_vec
  omega

private lemma coeff_mapDomain_of_injOn_support {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {P : AddMonoidAlgebra ℂ M} {f : M →+ N} (hf : Set.InjOn f P.coeff.support) {α : M}
    (hα : α ∈ P.coeff.support) :
    (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ f P).coeff (f α) = P.coeff α := by
  classical
  change (Finsupp.mapDomain f P.coeff) (f α) = P.coeff α
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  simp_rw [Finsupp.single_apply]
  rw [Finset.sum_eq_single α
    (fun β hβ hβα ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hf hβ hα h) hβα)
    (fun habs ↦ absurd hα habs)]
  simp

/-- Quantitative nonvanishing of $P^{(A)}$: if `P ≠ 0` and
`(laurentExpDiameter P + 1 : ℕ∞) ≤ matrixBoydHeight A`, then `laurentMatrixSubst A P ≠ 0`. -/
theorem laurentMatrixSubst_ne_zero_of_boydHeight {n m : ℕ} {P : AddMonoidAlgebra ℂ (Fin n → ℤ)}
    {A : Matrix (Fin n) (Fin m) ℤ}
    (hA : ((laurentExpDiameter P + 1 : ℕ) : ℕ∞) ≤ matrixBoydHeight A) (hP : P ≠ 0) :
    laurentMatrixSubst A P ≠ 0 := by
  have hP_coeff : P.coeff ≠ 0 := mt AddMonoidAlgebra.coeff_eq_zero.mp hP
  obtain ⟨α, hα⟩ := Finsupp.support_nonempty_iff.mpr hP_coeff
  intro hzero
  have hcoeff := coeff_mapDomain_of_injOn_support (f := vecMulAddMonoidHom A)
    (injOn_support_vecMul_of_boydHeight hA) hα
  rw [← laurentMatrixSubst_def, hzero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply] at hcoeff
  exact Finsupp.mem_support_iff.mp hα hcoeff.symm

/-- Nonvanishing of matrix power substitution (`ℕ` threshold): for every nonzero Laurent polynomial
`P : AddMonoidAlgebra ℂ (Fin n → ℤ)`, there exists `M : ℕ` such that `laurentMatrixSubst A P ≠ 0`
for all `m : ℕ` and `A : Matrix (Fin n) (Fin m) ℤ` satisfying `(M : ℕ∞) ≤ matrixBoydHeight A`. -/
theorem exists_nat_bound_laurentMatrixSubst_ne_zero {n : ℕ} {P : AddMonoidAlgebra ℂ (Fin n → ℤ)}
    (hP : P ≠ 0) :
    ∃ M : ℕ, ∀ ⦃m : ℕ⦄ (A : Matrix (Fin n) (Fin m) ℤ),
      (M : ℕ∞) ≤ matrixBoydHeight A → laurentMatrixSubst A P ≠ 0 :=
  ⟨laurentExpDiameter P + 1, fun _ _ hA ↦ laurentMatrixSubst_ne_zero_of_boydHeight hA hP⟩

/-- Nonvanishing of matrix power substitution (`EReal` real threshold): for every nonzero Laurent
polynomial `P : AddMonoidAlgebra ℂ (Fin n → ℤ)`, there exists `M : ℝ` such that
`laurentMatrixSubst A P ≠ 0` for all `m : ℕ` and `A : Matrix (Fin n) (Fin m) ℤ` with
`(M : EReal) ≤ ((matrixBoydHeight A : ℝ≥0∞) : EReal)`. -/
theorem exists_ereal_bound_laurentMatrixSubst_ne_zero {n : ℕ} {P : AddMonoidAlgebra ℂ (Fin n → ℤ)}
    (hP : P ≠ 0) :
    ∃ M : ℝ, ∀ ⦃m : ℕ⦄ (A : Matrix (Fin n) (Fin m) ℤ),
      (M : EReal) ≤ ((matrixBoydHeight A : ℝ≥0∞) : EReal) → laurentMatrixSubst A P ≠ 0 := by
  obtain ⟨M, hM⟩ := exists_nat_bound_laurentMatrixSubst_ne_zero hP
  refine ⟨(M : ℝ), fun m A hA ↦ hM A ?_⟩
  rwa [coe_real_le_coe_enat_iff, Nat.ceil_natCast] at hA

/-- Quantitative nonvanishing of $P^{(\mathbf{r})}$: if `P ≠ 0` and
`(laurentExpDiameter P + 1 : ℕ∞) ≤ MvPolynomial.boydHeight r`, then `laurentCocharSubst r P ≠ 0`. -/
theorem laurentCocharSubst_ne_zero_of_boydHeight {n : ℕ} {P : AddMonoidAlgebra ℂ (Fin n → ℤ)}
    {r : Fin n → ℤ} (hr : ((laurentExpDiameter P + 1 : ℕ) : ℕ∞) ≤ MvPolynomial.boydHeight r)
    (hP : P ≠ 0) : laurentCocharSubst r P ≠ 0 := by
  let R : Matrix (Fin n) (Fin 1) ℤ := Matrix.of fun i _ ↦ r i
  have hR_boyd : ((laurentExpDiameter P + 1 : ℕ) : ℕ∞) ≤ matrixBoydHeight R := by
    rwa [matrixBoydHeight_col]
  have hPR_ne : laurentMatrixSubst R P ≠ 0 := laurentMatrixSubst_ne_zero_of_boydHeight hR_boyd hP
  intro hzero
  apply hPR_ne
  apply laurentEvalTorus_injective 1
  ext w
  have hw : w = equivFinOne (w 0) := funext fun j ↦ by rw [Subsingleton.elim j 0]; rfl
  have hRw : torusHom R w = torusCochar r (w 0) := by
    rw [hw]
    exact DFunLike.congr_fun (torusHom_comp_equivFinOne r) (w 0)
  rw [laurentEvalTorus_laurentMatrixSubst, hRw, ← univariateLaurentEval_laurentCocharSubst, hzero]
  rfl

end Papers.arxiv_2508_05910
