module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chi Xu, Zhenhua Wang, Nacim Meslem,
Tarek Raïssi, and Yacine Chitour, "Interval Estimation for Bounded Jacobian Nonlinear Systems by
Zonotope Analysis", arXiv:2509.16000, https://arxiv.org/abs/2509.16000. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2509.16000/README.md.
-/

public import Papers.arxiv_2509_16000.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Matrix Inequalities, Bounded-Jacobian Calculus, and Observer LMI Reductions

Matrix-inequality, differential-calculus, and block-LMI foundations for interval state estimation
of discrete-time bounded-Jacobian nonlinear systems (`arXiv:2509.16000`), covering:
- Section 2.1 (`\label{sec2}`, `\label{lem1}`): `NegDef` quadratic criteria, strict Schur
  complements (`PaperLib.Optimization.Conic.SProcedure`), dilated LMI `deOliveiraBlock`, and
  the `Fin 2` counterexample `exists_negDef_quad_sub_and_not_negDef_deOliveiraBlock_fin2`.
- Section 2.2 & 3.2–3.3 (`\label{eq13}`, `\label{eq14}`, `\label{eq50}`): Euclidean Jacobian
  calculus and bounded-Jacobian mean value theorem on `NumericalAnalysis.IntervalMatrix`.
- Section 3.1 (`\label{eq20}`, `\label{eq21}`, `\label{eq28}`–`\label{eq40}`): polytopic vertex
  equivalence and Step 1 / Step 2 quadratic reductions for `observerLMI1` and `observerLMI2`.
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2509_16000

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) : x ⬝ᵥ (Mᵀ *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-! ### 1. Negative Definite Matrices, Convexity, and Strict Block Schur Complements -/

lemma negDef_def {n : Type*} (A : Matrix n n ℝ) : NegDef A = (-A).PosDef := rfl
@[simp, grind =] lemma negDef_iff {n : Type*} {A : Matrix n n ℝ} : NegDef A ↔ (-A).PosDef := Iff.rfl

/-- Negating a negative definite real matrix yields a positive definite matrix. -/
theorem NegDef.posDef_neg {n : Type*} {A : Matrix n n ℝ} (hA : NegDef A) : (-A).PosDef := hA

/-- Every negative definite real matrix is Hermitian. -/
theorem NegDef.isHermitian {n : Type*} {A : Matrix n n ℝ} (hA : NegDef A) : A.IsHermitian := by
  have h := hA.posDef_neg.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_neg, neg_inj] at h

/-- Every negative definite real matrix is symmetric. -/
theorem NegDef.isSymm {n : Type*} {A : Matrix n n ℝ} (hA : NegDef A) : A.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hA.isHermitian

/-- Positive definiteness is invariant under reindexing by an equivalence. -/
theorem posDef_submatrix_equiv {m n : Type*} {A : Matrix n n ℝ} (e : m ≃ n) :
    (A.submatrix e e).PosDef ↔ A.PosDef :=
  ⟨fun h ↦ by simpa using h.submatrix e.symm.injective, fun h ↦ h.submatrix e.injective⟩

/-- A finite real matrix is negative definite iff it is symmetric and its quadratic form is
strictly negative on all nonzero vectors. -/
theorem negDef_iff_dotProduct_mulVec {n : Type*} [Fintype n] {A : Matrix n n ℝ} :
    NegDef A ↔ A.IsSymm ∧ ∀ ⦃x : n → ℝ⦄, x ≠ 0 → x ⬝ᵥ (A *ᵥ x) < 0 := by
  rw [negDef_iff, Matrix.posDef_iff_dotProduct_mulVec, Matrix.IsHermitian,
    Matrix.conjTranspose_neg, neg_inj, ← Matrix.IsHermitian, Matrix.isHermitian_iff_isSymm]
  exact and_congr_right' (forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by
    simp [Matrix.neg_mulVec, dotProduct_neg])

/-- For `NegDef A`, `x ⬝ᵥ (A *ᵥ x) < 0` for every nonzero `x`. -/
theorem NegDef.dotProduct_mulVec_neg {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : NegDef A)
    {x : n → ℝ} (hx : x ≠ 0) : x ⬝ᵥ (A *ᵥ x) < 0 :=
  (negDef_iff_dotProduct_mulVec.mp hA).2 hx

/-- For `NegDef A`, `x ⬝ᵥ (A *ᵥ x) ≤ 0` for all `x`. -/
theorem NegDef.dotProduct_mulVec_nonpos {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : NegDef A)
    (x : n → ℝ) : x ⬝ᵥ (A *ᵥ x) ≤ 0 := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  exact (hA.dotProduct_mulVec_neg hx).le

/-- Criterion for `NegDef A` from symmetry and strict negativity on nonzero vectors. -/
theorem negDef_of_dotProduct_mulVec_neg {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hSymm : A.IsSymm) (hNeg : ∀ ⦃x : n → ℝ⦄, x ≠ 0 → x ⬝ᵥ (A *ᵥ x) < 0) : NegDef A :=
  negDef_iff_dotProduct_mulVec.mpr ⟨hSymm, hNeg⟩

/-- Any convex combination of negative definite real matrices is negative definite. -/
theorem negDef_finset_sum_smul {ι n : Type*} {s : Finset ι} {w : ι → ℝ} {A : ι → Matrix n n ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hA : ∀ i ∈ s, NegDef (A i)) :
    NegDef (∑ i ∈ s, w i • A i) :=
  Matrix.convex_setOf_neg_posDef.sum_mem hw hsum hA

/-- Any convex combination of positive definite real matrices is positive definite. -/
theorem posDef_finset_sum_smul {ι n : Type*} {s : Finset ι} {w : ι → ℝ} {A : ι → Matrix n n ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hA : ∀ i ∈ s, (A i).PosDef) :
    (∑ i ∈ s, w i • A i).PosDef := by
  have hneg : NegDef (∑ i ∈ s, w i • (-A i)) :=
    negDef_finset_sum_smul hw hsum fun i hi ↦ by simpa [negDef_iff] using hA i hi
  simpa [negDef_iff, smul_neg, Finset.sum_neg_distrib] using hneg

/-- Binary convex combination of positive definite real matrices. -/
theorem posDef_convex {n : Type*} {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : (a • A + b • B).PosDef := by
  have hneg := Matrix.convex_setOf_neg_posDef (show (-A) ∈ {M | (-M).PosDef} by simpa using hA)
    (show (-B) ∈ {M | (-M).PosDef} by simpa using hB) ha hb hab
  change (-(a • (-A) + b • (-B))).PosDef at hneg
  simp only [smul_neg, neg_add, neg_neg] at hneg; exact hneg

private lemma fromBlocks_eq_neg_fromBlocks_neg {m n : Type*} (A : Matrix m m ℝ)
    (B : Matrix m n ℝ) (D : Matrix n n ℝ) :
    Matrix.fromBlocks A B Bᵀ D = -Matrix.fromBlocks (-A) (-B) (-B)ᵀ (-D) := by
  rw [Matrix.fromBlocks_neg, neg_neg, Matrix.transpose_neg, neg_neg, neg_neg, neg_neg]

/-- Strict block Schur complement for `A ≻ 0`: `[A, B; Bᵀ, D] ≻ 0 ↔ D - Bᵀ A⁻¹ B ≻ 0`. -/
theorem posDef_fromBlocks₁₁_iff {m n : Type*} [Fintype m] [Finite n] [DecidableEq m]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosDef ↔ (D - Bᵀ * A⁻¹ * B).PosDef := by
  rw [fromBlocks_eq_neg_fromBlocks_neg,
    show D - Bᵀ * A⁻¹ * B = -(-D + (-B)ᵀ * A⁻¹ * (-B)) by
      simp [Matrix.transpose_neg, sub_eq_add_neg, add_comm]]
  exact Matrix.neg_fromBlocks_posDef_iff_of_posDef₁₁ hA (-B) (-D)

/-- Strict block Schur complement for `D ≻ 0`: `[A, B; Bᵀ, D] ≻ 0 ↔ A - B D⁻¹ Bᵀ ≻ 0`. -/
theorem posDef_fromBlocks₂₂_iff {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ} (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosDef ↔ (A - B * D⁻¹ * Bᵀ).PosDef := by
  rw [fromBlocks_eq_neg_fromBlocks_neg,
    show A - B * D⁻¹ * Bᵀ = -(-A + (-B) * D⁻¹ * (-B)ᵀ) by
      simp [Matrix.transpose_neg, sub_eq_add_neg, add_comm]]
  exact Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ (-A) (-B) hD

/-- Negative-definite Schur complement for `D ≻ 0`: `[A, B; Bᵀ, -D] ≺ 0 ↔ A + B D⁻¹ Bᵀ ≺ 0`. -/
theorem negDef_fromBlocks₂₂_iff {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ} (hD : D.PosDef) :
    NegDef (Matrix.fromBlocks A B Bᵀ (-D)) ↔ NegDef (A + B * D⁻¹ * Bᵀ) :=
  Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ A B hD

/-! ### 2. Dilated Matrix Inequality of de Oliveira, Bernussou, and Geromel -/

lemma deOliveiraBlock_def {m n : Type*} [Fintype m] (M : Matrix m m ℝ) (N : Matrix n n ℝ)
    (Q : Matrix m n ℝ) (U : Matrix m m ℝ) :
    deOliveiraBlock M N Q U = Matrix.fromBlocks (-N) (U * Q)ᵀ (U * Q) (M - U - Uᵀ) := rfl

/-- Full-rank congruence `[1, Qᵀ] * deOliveiraBlock M N Q U * [1; Q] = Qᵀ * M * Q - N`. -/
theorem fromCols_one_mul_deOliveiraBlock_mul_fromRows_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m m ℝ) (N : Matrix n n ℝ) (Q : Matrix m n ℝ) (U : Matrix m m ℝ) :
    Matrix.fromCols (1 : Matrix n n ℝ) Qᵀ * deOliveiraBlock M N Q U *
      Matrix.fromRows (1 : Matrix n n ℝ) Q = Qᵀ * M * Q - N := by
  rw [deOliveiraBlock_def, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc]; abel

/-- Evaluating `deOliveiraBlock M N Q U` on `x ⊕ᵥ (Q *ᵥ x)` gives `x ⬝ᵥ ((Qᵀ * M * Q - N) *ᵥ x)`. -/
theorem dotProduct_deOliveiraBlock_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m m ℝ) (N : Matrix n n ℝ) (Q : Matrix m n ℝ) (U : Matrix m m ℝ) (x : n → ℝ) :
    (x ⊕ᵥ (Q *ᵥ x)) ⬝ᵥ (deOliveiraBlock M N Q U *ᵥ (x ⊕ᵥ (Q *ᵥ x))) =
      x ⬝ᵥ ((Qᵀ * M * Q - N) *ᵥ x) := by
  have hyU : (Q *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ (Q *ᵥ x)) = (Q *ᵥ x) ⬝ᵥ (U *ᵥ (Q *ᵥ x)) :=
    dotProduct_transpose_mulVec U (Q *ᵥ x) (Q *ᵥ x)
  have hxUQ : x ⬝ᵥ ((U * Q)ᵀ *ᵥ (Q *ᵥ x)) = (Q *ᵥ x) ⬝ᵥ (U *ᵥ (Q *ᵥ x)) := by
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm,
      hyU]
  have hxMQ : (Q *ᵥ x) ⬝ᵥ (M *ᵥ (Q *ᵥ x)) = x ⬝ᵥ ((Qᵀ * M * Q) *ᵥ x) := by
    symm; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec,
      dotProduct_comm, Matrix.mulVec_mulVec]
  simp only [deOliveiraBlock_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim, Matrix.neg_mulVec, dotProduct_neg, dotProduct_add,
    Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, hxUQ, hyU, hxMQ]; ring

/-- Sufficiency of the dilated quadratic LMI: `deOliveiraBlock M N Q U ≺ 0` implies
`Qᵀ * M * Q - N ≺ 0`. -/
theorem negDef_quad_sub_of_negDef_deOliveiraBlock {m n : Type*} [Fintype m] [Finite n]
    {M : Matrix m m ℝ} {N : Matrix n n ℝ} {Q : Matrix m n ℝ} {U : Matrix m m ℝ}
    (h : NegDef (deOliveiraBlock M N Q U)) : NegDef (Qᵀ * M * Q - N) := by
  have := Fintype.ofFinite n
  have hSym : (deOliveiraBlock M N Q U)ᵀ = deOliveiraBlock M N Q U := h.isSymm
  have hN : N.IsSymm := by
    have h11 := congr_arg Matrix.toBlocks₁₁ hSym
    simp only [deOliveiraBlock_def, Matrix.fromBlocks_transpose, Matrix.toBlocks_fromBlocks₁₁,
      Matrix.transpose_neg, neg_inj] at h11
    exact h11
  have hM : M.IsSymm := by
    have h22 := congr_arg Matrix.toBlocks₂₂ hSym
    simp only [deOliveiraBlock_def, Matrix.fromBlocks_transpose, Matrix.toBlocks_fromBlocks₂₂,
      Matrix.transpose_sub, Matrix.transpose_transpose] at h22
    ext i j; have hij := congr_arg (fun K ↦ K i j) h22
    simp only [Matrix.sub_apply, Matrix.transpose_apply] at hij ⊢; linarith
  have hQMN_symm : (Qᵀ * M * Q - N).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hM.eq, hN.eq, Matrix.mul_assoc]
  refine negDef_of_dotProduct_mulVec_neg hQMN_symm fun x hx ↦ ?_
  rw [← dotProduct_deOliveiraBlock_mulVec M N Q U x]
  exact h.dotProduct_mulVec_neg fun h0 ↦ hx (funext fun i ↦ by simpa using congr_fun h0 (Sum.inl i))

/-- Choosing `U = M` for `M ≻ 0` makes `deOliveiraBlock M N Q M ≺ 0` when `Qᵀ * M * Q - N ≺ 0`. -/
theorem negDef_deOliveiraBlock_self_of_negDef_quad_sub {m n : Type*} [Fintype m] [Finite n]
    {M : Matrix m m ℝ} {N : Matrix n n ℝ} {Q : Matrix m n ℝ} (hM : M.PosDef)
    (h : NegDef (Qᵀ * M * Q - N)) : NegDef (deOliveiraBlock M N Q M) := by
  classical
  have hMsym : Mᵀ = M := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [show deOliveiraBlock M N Q M = Matrix.fromBlocks (-N) (M * Q)ᵀ ((M * Q)ᵀ)ᵀ (-M) by
      rw [deOliveiraBlock_def, Matrix.transpose_transpose, hMsym, sub_self, zero_sub],
    negDef_fromBlocks₂₂_iff hM,
    show (M * Q)ᵀ * M⁻¹ * ((M * Q)ᵀ)ᵀ = Qᵀ * M * Q by
      rw [Matrix.transpose_transpose, Matrix.transpose_mul, hMsym, Matrix.mul_assoc Qᵀ M M⁻¹,
        Matrix.mul_nonsing_inv M hdet, Matrix.mul_one, ← Matrix.mul_assoc]]
  simpa [sub_eq_add_neg, add_comm] using h

/-- Existential equivalence of de Oliveira, Bernussou, and Geromel (1999) (`\label{lem1}`): for
`M ≻ 0`, `Qᵀ * M * Q - N ≺ 0` iff `∃ U, deOliveiraBlock M N Q U ≺ 0`. -/
theorem negDef_quad_sub_iff_exists_negDef_deOliveiraBlock {m n : Type*} [Fintype m] [Finite n]
    {M : Matrix m m ℝ} {N : Matrix n n ℝ} {Q : Matrix m n ℝ} (hM : M.PosDef) :
    NegDef (Qᵀ * M * Q - N) ↔ ∃ U : Matrix m m ℝ, NegDef (deOliveiraBlock M N Q U) :=
  ⟨fun h ↦ ⟨M, negDef_deOliveiraBlock_self_of_negDef_quad_sub hM h⟩,
   fun ⟨_, hU⟩ ↦ negDef_quad_sub_of_negDef_deOliveiraBlock hU⟩

/-- Counterexample on `Fin 2` refuting universal-in-`U` equivalence for `deOliveiraBlock`
(`\label{lem1}`): `M = 1`, `N = 1`, `Q = 0`, `U = 0`. -/
theorem exists_negDef_quad_sub_and_not_negDef_deOliveiraBlock_fin2 :
    ∃ M N Q U : Matrix (Fin 2) (Fin 2) ℝ,
      M.PosDef ∧ N.PosDef ∧ NegDef (Qᵀ * M * Q - N) ∧ ¬ NegDef (deOliveiraBlock M N Q U) := by
  refine ⟨1, 1, 0, 0, Matrix.PosDef.one, Matrix.PosDef.one, ?_, ?_⟩
  · simpa using (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef)
  · intro h
    let z : Fin 2 ⊕ Fin 2 → ℝ := (0 : Fin 2 → ℝ) ⊕ᵥ Pi.single 0 1
    have hz : z ≠ 0 := fun h0 ↦ by simpa [z] using congr_fun h0 (Sum.inr 0)
    have hlt := h.dotProduct_mulVec_neg hz
    have hval : z ⬝ᵥ (deOliveiraBlock (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 *ᵥ z) = 1 := by
      simp [z, deOliveiraBlock_def]
    linarith

/-! ### 3. Euclidean Jacobian Matrix and Bounded-Jacobian Mean Value Theorem -/

lemma jacobianMatrix_def {n : Type*} [DecidableEq n]
    (f : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (x : EuclideanSpace ℝ n) :
    jacobianMatrix f x =
      Matrix.of fun i j ↦ (fderiv ℝ f x (EuclideanSpace.single j 1)).ofLp i := rfl

@[simp, grind =] lemma jacobianMatrix_apply {n : Type*} [DecidableEq n]
    (f : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (x : EuclideanSpace ℝ n) (i j : n) :
    jacobianMatrix f x i j = (fderiv ℝ f x (EuclideanSpace.single j 1)).ofLp i := rfl

/-- Differentiability on `EuclideanSpace ℝ n` is equivalent to coordinatewise differentiability. -/
theorem differentiableAt_euclideanSpace_iff {n : Type*} [Finite n]
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {x : EuclideanSpace ℝ n} :
    DifferentiableAt ℝ f x ↔ ∀ i : n, DifferentiableAt ℝ (fun y ↦ (f y).ofLp i) x := by
  have := Fintype.ofFinite n
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).comp_differentiableAt_iff.symm.trans
    differentiableAt_pi

/-- Entry `(i, j)` of `jacobianMatrix f x` equals the coordinate Fréchet derivative along
`EuclideanSpace.single j 1` when `f` is differentiable at `x`. -/
theorem jacobianMatrix_apply_eq_fderiv_coord {n : Type*} [Finite n] [DecidableEq n]
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {x : EuclideanSpace ℝ n}
    (hf : DifferentiableAt ℝ f x) (i j : n) :
    jacobianMatrix f x i j = fderiv ℝ (fun y ↦ (f y).ofLp i) x (EuclideanSpace.single j 1) := by
  have := Fintype.ofFinite n
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ (f y).ofLp i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ).comp (fderiv ℝ f x)) x :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ).hasFDerivAt.comp x hf.hasFDerivAt
  rw [hproj.fderiv]; rfl

/-- Componentwise recipe for differentiability and `jacobianMatrix` from coordinate Fréchet
derivatives `g' i` at `x`. -/
theorem differentiableAt_and_jacobianMatrix_of_hasFDerivAt_coord {n : Type*} [Finite n]
    [DecidableEq n] {f : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {x : EuclideanSpace ℝ n}
    {g' : n → (EuclideanSpace ℝ n →L[ℝ] ℝ)}
    (hg : ∀ i : n, HasFDerivAt (fun y ↦ (f y).ofLp i) (g' i) x) :
    DifferentiableAt ℝ f x ∧
      jacobianMatrix f x = Matrix.of fun i j ↦ g' i (EuclideanSpace.single j 1) := by
  have := Fintype.ofFinite n
  have hf : DifferentiableAt ℝ f x :=
    differentiableAt_euclideanSpace_iff.mpr fun i ↦ (hg i).differentiableAt
  refine ⟨hf, Matrix.ext fun i j ↦ ?_⟩
  rw [jacobianMatrix_apply_eq_fderiv_coord hf i j, (hg i).fderiv, Matrix.of_apply]

/-- Linear maps `x ↦ WithLp.toLp 2 (ΔA *ᵥ x.ofLp)` on `EuclideanSpace ℝ n` are differentiable. -/
theorem differentiable_linear_mulVec {n : Type*} [Fintype n] (ΔA : Matrix n n ℝ) :
    Differentiable ℝ (fun x : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (ΔA *ᵥ x.ofLp)) := by
  let e : EuclideanSpace ℝ n ≃L[ℝ] (n → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)
  exact (e.symm.toContinuousLinearMap.comp
    ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin ΔA)).comp
      e.toContinuousLinearMap)).differentiable

private lemma norm_sq_eq_dotProduct_ofLp {n : Type*} [Fintype n] (v : EuclideanSpace ℝ n) :
    ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

section JacobianFinite
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- In coordinates, `fderiv ℝ f x` acts as matrix-vector multiplication by `jacobianMatrix f x`. -/
theorem ofLp_fderiv_eq_jacobianMatrix_mulVec (f : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (x v : EuclideanSpace ℝ n) : (fderiv ℝ f x v).ofLp = jacobianMatrix f x *ᵥ v.ofLp := by
  ext i
  have hv : v = ∑ j : n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [PiLp.ofLp_single, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, Matrix.mulVec, dotProduct, mul_comm]

/-- The Jacobian matrix of `x ↦ WithLp.toLp 2 (ΔA *ᵥ x.ofLp)` at any point `x` equals `ΔA`. -/
@[simp] theorem jacobianMatrix_linear (ΔA : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    jacobianMatrix (fun y : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (ΔA *ᵥ y.ofLp)) x = ΔA := by
  let e : EuclideanSpace ℝ n ≃L[ℝ] (n → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)
  let L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    e.symm.toContinuousLinearMap.comp
      ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin ΔA)).comp e.toContinuousLinearMap)
  have hL : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (ΔA *ᵥ y.ofLp)) L x :=
    L.hasFDerivAt
  ext i j; simp [jacobianMatrix_apply, hL.fderiv, L, e, Matrix.mulVec, dotProduct]

/-- Row-wise Lagrange mean value theorem on a convex set `X` (`\label{eq50}`): for `a, b ∈ X` and
`i : n`, there exists `c ∈ segment ℝ b a` with `(f a - f b)_i = ∑ j, J(c)_{ij} (a - b)_j`. -/
theorem exists_mem_segment_coord_sub_eq_sum_jacobianMatrix
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {X : Set (EuclideanSpace ℝ n)}
    (hX : Convex ℝ X) (hf : ∀ x ∈ X, DifferentiableAt ℝ f x)
    {a b : EuclideanSpace ℝ n} (ha : a ∈ X) (hb : b ∈ X) (i : n) :
    ∃ c ∈ segment ℝ b a,
      (f a - f b).ofLp i = ∑ j : n, jacobianMatrix f c i j * (a - b).ofLp j := by
  let φ : ℝ → EuclideanSpace ℝ n := fun t ↦ b + t • (a - b)
  have hφ_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ∈ segment ℝ b a := fun t ⟨ht0, ht1⟩ ↦
    ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t,
      by simp only [φ, sub_smul, one_smul, smul_sub]; abel⟩
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (f (φ s)).ofLp i)
        (∑ j : n, jacobianMatrix f (φ t) i j * (a - b).ofLp j) t := by
    intro t ht
    have hline : HasDerivAt φ (a - b) t := by
      simpa [φ] using ((hasDerivAt_id t).smul_const (a - b)).const_add b
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ n ↦ (f y).ofLp i)
        ((EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ).comp (fderiv ℝ f (φ t))) (φ t) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ n →L[ℝ] ℝ).hasFDerivAt.comp (φ t)
        (hf (φ t) (hX.segment_subset hb ha (hφ_seg t ht))).hasFDerivAt
    have hcomp : HasDerivAt ((fun y : EuclideanSpace ℝ n ↦ (f y).ofLp i) ∘ φ)
        ((fderiv ℝ f (φ t) (a - b)).ofLp i) t := HasFDerivAt.comp_hasDerivAt t hproj hline
    rwa [ofLp_fderiv_eq_jacobianMatrix_mulVec] at hcomp
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ (f (φ s)).ofLp i)
    (fun s ↦ ∑ j : n, jacobianMatrix f (φ s) i j * (a - b).ofLp j) zero_lt_one
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ_deriv t (Set.Ioo_subset_Icc_self ht))
  refine ⟨φ t, hφ_seg t (Set.Ioo_subset_Icc_self ht), ?_⟩
  have h01 : φ 0 = b ∧ φ 1 = a := ⟨by simp [φ], by simp [φ]⟩
  rw [h01.2, h01.1, sub_zero, div_one] at hslope; simpa [WithLp.ofLp_sub] using hslope.symm

/-- Bounded-Jacobian increment theorem on a convex domain `X` (`\label{eq13}`, `\label{eq14}`,
`\label{eq50}`): if `jacobianMatrix f` lies in `J_int` on `X`, then for all `a, b ∈ X` there
exists `J` with `J_int.mem J` satisfying `(f a - f b) = J (a - b)` and the sector/quadratic
increment bounds. -/
theorem exists_matrix_mem_interval_ofLp_sub_eq_mulVec
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {X : Set (EuclideanSpace ℝ n)}
    {J_int : NumericalAnalysis.IntervalMatrix n n} (hX : Convex ℝ X)
    (hf : ∀ x ∈ X, DifferentiableAt ℝ f x) (hJ : ∀ x ∈ X, J_int.mem (jacobianMatrix f x))
    {a b : EuclideanSpace ℝ n} (ha : a ∈ X) (hb : b ∈ X) :
    ∃ J : Matrix n n ℝ, J_int.mem J ∧
      (f a - f b).ofLp = J *ᵥ (a - b).ofLp ∧
      (f a - f b).ofLp ⬝ᵥ (a - b).ofLp ≤ (a - b).ofLp ⬝ᵥ (J *ᵥ (a - b).ofLp) ∧
      (f a - f b).ofLp ⬝ᵥ (f a - f b).ofLp ≤ (a - b).ofLp ⬝ᵥ ((Jᵀ * J) *ᵥ (a - b).ofLp) ∧
      ‖f a - f b‖ ^ 2 ≤ (a - b).ofLp ⬝ᵥ ((Jᵀ * J) *ᵥ (a - b).ofLp) := by
  choose c hc_seg hc_eq using
    fun i : n ↦ exists_mem_segment_coord_sub_eq_sum_jacobianMatrix hX hf ha hb i
  let J : Matrix n n ℝ := Matrix.of fun i j ↦ jacobianMatrix f (c i) i j
  have hJ_mem : J_int.mem J := fun i j ↦ hJ (c i) (hX.segment_subset hb ha (hc_seg i)) i j
  have hinc : (f a - f b).ofLp = J *ᵥ (a - b).ofLp := by
    ext i; simpa [J, Matrix.mulVec, dotProduct] using hc_eq i
  have heq13 : (f a - f b).ofLp ⬝ᵥ (a - b).ofLp = (a - b).ofLp ⬝ᵥ (J *ᵥ (a - b).ofLp) := by
    rw [hinc, dotProduct_comm]
  have heq14 :
      (f a - f b).ofLp ⬝ᵥ (f a - f b).ofLp = (a - b).ofLp ⬝ᵥ ((Jᵀ * J) *ᵥ (a - b).ofLp) := by
    symm; rw [hinc, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec]
  exact ⟨J, hJ_mem, hinc, heq13.le, heq14.le, ((norm_sq_eq_dotProduct_ofLp _).trans heq14).le⟩

/-- Standard Lipschitz specialization when `Jᵀ * J = (γ_f ^ 2) • 1` with `0 ≤ γ_f`. -/
theorem norm_sub_le_of_transpose_mul_self_eq_sq_smul_one
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {a b : EuclideanSpace ℝ n}
    {J : Matrix n n ℝ} {γ_f : ℝ} (hγ : 0 ≤ γ_f)
    (hquad : (f a - f b).ofLp ⬝ᵥ (f a - f b).ofLp ≤ (a - b).ofLp ⬝ᵥ ((Jᵀ * J) *ᵥ (a - b).ofLp))
    (hJJ : Jᵀ * J = (γ_f ^ 2) • (1 : Matrix n n ℝ)) : ‖f a - f b‖ ≤ γ_f * ‖a - b‖ := by
  have hsq : ‖f a - f b‖ * ‖f a - f b‖ ≤ (γ_f * ‖a - b‖) * (γ_f * ‖a - b‖) := by
    rw [← sq, ← sq, norm_sq_eq_dotProduct_ofLp, mul_pow, norm_sq_eq_dotProduct_ofLp]
    simpa [hJJ, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hquad
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hγ (norm_nonneg _)) hsq

/-- One-sided Lipschitz specialization when `J = ρ_f • 1`. -/
theorem inner_sub_le_of_eq_smul_one
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {a b : EuclideanSpace ℝ n}
    {J : Matrix n n ℝ} {ρ_f : ℝ}
    (hsec : (f a - f b).ofLp ⬝ᵥ (a - b).ofLp ≤ (a - b).ofLp ⬝ᵥ (J *ᵥ (a - b).ofLp))
    (hJ : J = ρ_f • (1 : Matrix n n ℝ)) : ⟪f a - f b, a - b⟫_ℝ ≤ ρ_f * ‖a - b‖ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    norm_sq_eq_dotProduct_ofLp]
  simpa [hJ, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hsec

end JacobianFinite

/-! ### 4. Observer Block LMIs, Vertex Convexity, and Quadratic Reductions -/

private lemma sum_smul_const {ι p q : Type*} {s : Finset ι} {τ : ι → ℝ}
    (hsum : ∑ i ∈ s, τ i = 1) (K : Matrix p q ℝ) : ∑ i ∈ s, τ i • K = K := by
  rw [← Finset.sum_smul, hsum, one_smul]

private lemma sum_fromBlocks {ι p₁ p₂ q₁ q₂ : Type*} (s : Finset ι)
    (A : ι → Matrix p₁ q₁ ℝ) (B : ι → Matrix p₁ q₂ ℝ)
    (C : ι → Matrix p₂ q₁ ℝ) (D : ι → Matrix p₂ q₂ ℝ) :
    ∑ i ∈ s, Matrix.fromBlocks (A i) (B i) (C i) (D i) =
      Matrix.fromBlocks (∑ i ∈ s, A i) (∑ i ∈ s, B i) (∑ i ∈ s, C i) (∑ i ∈ s, D i) := by
  ext (_ | _) (_ | _) <;> simp [Matrix.sum_apply]

private lemma sum_fromCols {ι p q₁ q₂ : Type*} (s : Finset ι)
    (A : ι → Matrix p q₁ ℝ) (B : ι → Matrix p q₂ ℝ) :
    ∑ i ∈ s, Matrix.fromCols (A i) (B i) = Matrix.fromCols (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  ext _ (_ | _) <;> simp [Matrix.sum_apply]

private lemma sProc_terms_nonneg {n_x : Type*} [Fintype n_x] {a b : ℝ} {J : Matrix n_x n_x ℝ}
    {e df : n_x → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsec : df ⬝ᵥ e ≤ e ⬝ᵥ (J *ᵥ e))
    (hquad : df ⬝ᵥ df ≤ e ⬝ᵥ ((Jᵀ * J) *ᵥ e)) :
    0 ≤ a * (e ⬝ᵥ ((J + Jᵀ) *ᵥ e) - df ⬝ᵥ e - e ⬝ᵥ df) +
      b * (e ⬝ᵥ ((Jᵀ * J) *ᵥ e) - df ⬝ᵥ df) := by
  refine add_nonneg (mul_nonneg ha ?_) (mul_nonneg hb (sub_nonneg.mpr hquad))
  rw [Matrix.add_mulVec, dotProduct_add, dotProduct_transpose_mulVec,
    dotProduct_comm e df]; linarith

section ObserverLMI1
variable {n_x n_y n_w n_v : Type*} [Fintype n_x] [Fintype n_y]
  [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]

lemma observerLMI1_def (A : Matrix n_x n_x ℝ) (C : Matrix n_y n_x ℝ) (D₁ : Matrix n_x n_w ℝ)
    (D₂ : Matrix n_y n_v ℝ) (lam a b γ : ℝ) (P : Matrix n_x n_x ℝ) (W : Matrix n_x n_y ℝ)
    (U J : Matrix n_x n_x ℝ) : observerLMI1 A C D₁ D₂ lam a b γ P W U J =
      Matrix.fromBlocks
        (Matrix.fromBlocks (Matrix.fromBlocks (lam • P - P + a • (J + Jᵀ)) (-(a • 1)) (-(a • 1))
          (-(b • 1))) 0 0 (Matrix.fromBlocks (-(γ • 1)) 0 0 (-(γ • 1))))
        (Matrix.fromBlocks (Matrix.fromCols (P * A - W * C) P)
          (Matrix.fromCols (P * D₁) (-(W * D₂))) (Matrix.fromCols (U * J) 0) 0)ᵀ
        (Matrix.fromBlocks (Matrix.fromCols (P * A - W * C) P)
          (Matrix.fromCols (P * D₁) (-(W * D₂))) (Matrix.fromCols (U * J) 0) 0)
        (Matrix.fromBlocks (-P) 0 0 (b • 1 - U - Uᵀ)) := rfl

/-- Negative definiteness of `observerLMI1` implies `P.PosDef` via its `(5, 5)` block `-P`. -/
theorem posDef_of_negDef_observerLMI1 {A : Matrix n_x n_x ℝ} {C : Matrix n_y n_x ℝ}
    {D₁ : Matrix n_x n_w ℝ} {D₂ : Matrix n_y n_v ℝ} {lam a b γ : ℝ} {P : Matrix n_x n_x ℝ}
    {W : Matrix n_x n_y ℝ} {U J : Matrix n_x n_x ℝ}
    (h : NegDef (observerLMI1 A C D₁ D₂ lam a b γ P W U J)) : P.PosDef := by
  let emb : n_x → ((n_x ⊕ n_x) ⊕ (n_w ⊕ n_v)) ⊕ (n_x ⊕ n_x) := fun i ↦ Sum.inr (Sum.inl i)
  have hsub := h.posDef_neg.submatrix (fun _ _ h' ↦ Sum.inl.inj (Sum.inr.inj h') :
    Function.Injective emb)
  have heq : (-(observerLMI1 A C D₁ D₂ lam a b γ P W U J)).submatrix emb emb = P := by
    ext i j; simp [emb, observerLMI1_def]
  rwa [heq] at hsub

/-- `observerLMI1` is affine in `J`: it commutes with any weighted sum whose weights sum to `1`. -/
theorem observerLMI1_finset_sum_smul {ι : Type*} (A : Matrix n_x n_x ℝ) (C : Matrix n_y n_x ℝ)
    (D₁ : Matrix n_x n_w ℝ) (D₂ : Matrix n_y n_v ℝ) (lam a b γ : ℝ) (P : Matrix n_x n_x ℝ)
    (W : Matrix n_x n_y ℝ) (U : Matrix n_x n_x ℝ) {s : Finset ι} {τ : ι → ℝ}
    (hsum : ∑ i ∈ s, τ i = 1) (Jf : ι → Matrix n_x n_x ℝ) :
    observerLMI1 A C D₁ D₂ lam a b γ P W U (∑ i ∈ s, τ i • Jf i) =
      ∑ i ∈ s, τ i • observerLMI1 A C D₁ D₂ lam a b γ P W U (Jf i) := by
  have h11 : lam • P - P + a • ((∑ i ∈ s, τ i • Jf i) + (∑ i ∈ s, τ i • Jf i)ᵀ) =
      ∑ i ∈ s, τ i • (lam • P - P + a • (Jf i + (Jf i)ᵀ)) := by
    calc
      lam • P - P + a • ((∑ i ∈ s, τ i • Jf i) + (∑ i ∈ s, τ i • Jf i)ᵀ)
          = ∑ i ∈ s, τ i • (lam • P - P) + a • ∑ i ∈ s, τ i • (Jf i + (Jf i)ᵀ) := by
            rw [sum_smul_const hsum (lam • P - P), Matrix.transpose_sum, ← Finset.sum_add_distrib]
            simp only [Matrix.transpose_smul, smul_add]
      _ = ∑ i ∈ s, τ i • (lam • P - P + a • (Jf i + (Jf i)ᵀ)) := by
            rw [Finset.smul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_add, smul_comm a]
  have hcolJ : ∑ i ∈ s, τ i • Matrix.fromCols (U * Jf i) (0 : Matrix n_x n_x ℝ) =
      Matrix.fromCols (U * ∑ i ∈ s, τ i • Jf i) 0 := by
    have hsm : ∀ i, τ i • Matrix.fromCols (U * Jf i) (0 : Matrix n_x n_x ℝ) =
        Matrix.fromCols (τ i • (U * Jf i)) 0 := fun _ ↦ by ext _ (_ | _) <;> simp
    simp_rw [hsm, sum_fromCols, Finset.sum_const_zero, Matrix.mul_sum, Matrix.mul_smul]
  symm; simp only [observerLMI1_def, Matrix.fromBlocks_smul, ← Matrix.transpose_smul,
    ← Matrix.transpose_sum, sum_fromBlocks, smul_zero, Finset.sum_const_zero, sum_smul_const hsum,
    ← h11, hcolJ]

/-- If `observerLMI1` is negative definite on each `Jf i`, then it is negative definite on every
convex combination `∑ i ∈ s, τ i • Jf i`. -/
theorem negDef_observerLMI1_finset_sum_smul {ι : Type*} {A : Matrix n_x n_x ℝ}
    {C : Matrix n_y n_x ℝ} {D₁ : Matrix n_x n_w ℝ} {D₂ : Matrix n_y n_v ℝ} {lam a b γ : ℝ}
    {P : Matrix n_x n_x ℝ} {W : Matrix n_x n_y ℝ} {U : Matrix n_x n_x ℝ} {s : Finset ι}
    {τ : ι → ℝ} {Jf : ι → Matrix n_x n_x ℝ} (hτ : ∀ i ∈ s, 0 ≤ τ i) (hsum : ∑ i ∈ s, τ i = 1)
    (hLMI : ∀ i ∈ s, NegDef (observerLMI1 A C D₁ D₂ lam a b γ P W U (Jf i))) :
    NegDef (observerLMI1 A C D₁ D₂ lam a b γ P W U (∑ i ∈ s, τ i • Jf i)) := by
  rw [observerLMI1_finset_sum_smul A C D₁ D₂ lam a b γ P W U hsum Jf]
  exact negDef_finset_sum_smul hτ hsum hLMI

end ObserverLMI1

lemma intervalVertex_def {m n : Type*} (J_int : NumericalAnalysis.IntervalMatrix m n)
    (v : m → n → Bool) :
    intervalVertex J_int v = Matrix.of fun i j ↦ if v i j then J_int.hi i j else J_int.lo i j :=
  rfl

@[simp, grind =] lemma intervalVertex_apply {m n : Type*}
    (J_int : NumericalAnalysis.IntervalMatrix m n) (v : m → n → Bool) (i : m) (j : n) :
    intervalVertex J_int v i j = if v i j then J_int.hi i j else J_int.lo i j := rfl

/-- Every vertex matrix `intervalVertex J_int v` belongs to the interval matrix `J_int`. -/
theorem intervalVertex_mem_interval {m n : Type*}
    (J_int : NumericalAnalysis.IntervalMatrix m n) (v : m → n → Bool) :
    J_int.mem (intervalVertex J_int v) := by
  intro i j; rw [intervalVertex_apply]; cases v i j <;> simp [J_int.le i j]

/-- Every real matrix `J` in `J_int` is a convex combination of `intervalVertex J_int v`. -/
theorem exists_convex_intervalVertex_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {J_int : NumericalAnalysis.IntervalMatrix m n}
    {J : Matrix m n ℝ} (hJ : J_int.mem J) :
    ∃ τ : (m → n → Bool) → ℝ,
      (∀ v, 0 ≤ τ v) ∧ (∑ v, τ v = 1) ∧ J = ∑ v, τ v • intervalVertex J_int v := by
  let θ : m × n → ℝ := fun p ↦ if J_int.hi p.1 p.2 = J_int.lo p.1 p.2 then 0
    else (J p.1 p.2 - J_int.lo p.1 p.2) / (J_int.hi p.1 p.2 - J_int.lo p.1 p.2)
  have hθ : ∀ p,
      0 ≤ θ p ∧ θ p ≤ 1 ∧ (1 - θ p) * J_int.lo p.1 p.2 + θ p * J_int.hi p.1 p.2 = J p.1 p.2 := by
    intro p; dsimp [θ]; split_ifs with heq
    · exact ⟨le_rfl, zero_le_one, by have := (hJ p.1 p.2).1; have := (hJ p.1 p.2).2; linarith⟩
    · have hpos : 0 < J_int.hi p.1 p.2 - J_int.lo p.1 p.2 := sub_pos.mpr <|
        lt_of_le_of_ne ((hJ p.1 p.2).1.trans (hJ p.1 p.2).2) (Ne.symm heq)
      refine ⟨div_nonneg (sub_nonneg.mpr (hJ p.1 p.2).1) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_right (hJ p.1 p.2).2 _), ?_⟩
      have hne : J_int.hi p.1 p.2 - J_int.lo p.1 p.2 ≠ 0 := hpos.ne'; field_simp [hne]; ring
  let w : (m × n) → Bool → ℝ := fun p b ↦ if b then θ p else 1 - θ p
  have hw_sum : ∀ p, ∑ b : Bool, w p b = 1 := fun p ↦ by simp [w]
  let ev : (m → n → Bool) ≃ (m × n → Bool) := (Equiv.curry m n Bool).symm
  let τ : (m → n → Bool) → ℝ := fun v ↦ ∏ p : m × n, w p (ev v p)
  refine ⟨τ, fun v ↦ Finset.prod_nonneg fun p _ ↦ ?_,
    (Fintype.sum_equiv ev _ _ fun _ ↦ rfl).trans <|
      (Fintype.prod_sum w).symm.trans (Finset.prod_eq_one fun p _ ↦ hw_sum p), ?_⟩
  · cases ev v p <;> simp [w, (hθ p).1, sub_nonneg.mpr (hθ p).2.1]
  · ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, intervalVertex_apply, smul_eq_mul]
    let w' : m × n → Bool → ℝ := fun p b ↦
      if p = (i, j) then w p b * (if b then J_int.hi i j else J_int.lo i j) else w p b
    have hterm : ∀ g : m × n → Bool,
        (∏ p : m × n, w p (g p)) * (if g (i, j) then J_int.hi i j else J_int.lo i j) =
          ∏ p : m × n, w' p (g p) := fun g ↦ by
      rw [← Finset.prod_erase_mul Finset.univ (fun p ↦ w p (g p)) (Finset.mem_univ (i, j)),
        ← Finset.prod_erase_mul Finset.univ (fun p ↦ w' p (g p)) (Finset.mem_univ (i, j))]
      have her : ∏ p ∈ Finset.univ.erase (i, j), w' p (g p) =
          ∏ p ∈ Finset.univ.erase (i, j), w p (g p) :=
        Finset.prod_congr rfl fun p hp ↦ by simp [w', Finset.ne_of_mem_erase hp]
      rw [her, mul_assoc]; simp [w']
    have hev := Fintype.sum_equiv ev (fun v ↦ τ v * (if v i j then J_int.hi i j else J_int.lo i j))
      (fun g ↦ (∏ p : m × n, w p (g p)) * (if g (i, j) then J_int.hi i j else J_int.lo i j))
      fun _ ↦ rfl
    symm; refine (hev.trans (Finset.sum_congr rfl fun g _ ↦ hterm g)).trans <|
      (Fintype.prod_sum w').symm.trans ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (i, j))]
    have herase : ∏ p ∈ Finset.univ.erase (i, j), ∑ b : Bool, w' p b = 1 :=
      Finset.prod_eq_one fun p hp ↦ by
        have hp_eq : (fun b ↦ w' p b) = w p :=
          funext fun _ ↦ by simp [w', Finset.ne_of_mem_erase hp]
        rw [hp_eq, hw_sum]
    rw [herase, one_mul]; simpa [w', w, add_comm] using (hθ (i, j)).2.2

/-- Polytopic vertex equivalence: `observerLMI1 ... J ≺ 0` for all `J` in `J_int` iff it holds
at every vertex `intervalVertex J_int v`. -/
theorem forall_mem_interval_negDef_observerLMI1_iff_intervalVertex
    {n_x n_y n_w n_v : Type*} [Fintype n_x] [Fintype n_y]
    [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]
    {A : Matrix n_x n_x ℝ} {C : Matrix n_y n_x ℝ} {D₁ : Matrix n_x n_w ℝ} {D₂ : Matrix n_y n_v ℝ}
    {lam a b γ : ℝ} {P : Matrix n_x n_x ℝ} {W : Matrix n_x n_y ℝ} {U : Matrix n_x n_x ℝ}
    (J_int : NumericalAnalysis.IntervalMatrix n_x n_x) :
    (∀ J, J_int.mem J → NegDef (observerLMI1 A C D₁ D₂ lam a b γ P W U J)) ↔
      ∀ v, NegDef (observerLMI1 A C D₁ D₂ lam a b γ P W U (intervalVertex J_int v)) := by
  refine ⟨fun h v ↦ h _ (intervalVertex_mem_interval J_int v), fun hv J hJ ↦ ?_⟩
  obtain ⟨τ, hτ, hsum, rfl⟩ := exists_convex_intervalVertex_eq hJ
  exact negDef_observerLMI1_finset_sum_smul (fun v _ ↦ hτ v) hsum (fun v _ ↦ hv v)

/-! #### Step 1: Quadratic Identity and Lyapunov Dissipation from `observerLMI1` -/

section Step1
variable {n_x n_y n_w n_v : Type*} [Fintype n_x] [Fintype n_y]
  [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]

/-- Exact quadratic identity evaluating `observerLMI1` on `((e ⊕ᵥ df) ⊕ᵥ (w ⊕ᵥ v)) ⊕ᵥ
(e_next ⊕ᵥ (J *ᵥ e))` when `W = P * L` and
`e_next = (A - L * C) *ᵥ e + df + D₁ *ᵥ w - (L * D₂) *ᵥ v`. -/
theorem dotProduct_observerLMI1_lifted_eq [Fintype n_w] [Fintype n_v]
    (A : Matrix n_x n_x ℝ) (C : Matrix n_y n_x ℝ) (D₁ : Matrix n_x n_w ℝ) (D₂ : Matrix n_y n_v ℝ)
    (lam a b γ : ℝ) (P : Matrix n_x n_x ℝ) (L : Matrix n_x n_y ℝ) (U J : Matrix n_x n_x ℝ)
    (e df : n_x → ℝ) (w : n_w → ℝ) (v : n_v → ℝ) :
    let e_next := (A - L * C) *ᵥ e + df + D₁ *ᵥ w - (L * D₂) *ᵥ v
    let η := ((e ⊕ᵥ df) ⊕ᵥ (w ⊕ᵥ v)) ⊕ᵥ (e_next ⊕ᵥ (J *ᵥ e))
    η ⬝ᵥ (observerLMI1 A C D₁ D₂ lam a b γ P (P * L) U J *ᵥ η) =
      (e_next ⬝ᵥ (P *ᵥ e_next) - e ⬝ᵥ (P *ᵥ e)) + lam * (e ⬝ᵥ (P *ᵥ e)) -
        γ * (w ⬝ᵥ w) - γ * (v ⬝ᵥ v) +
        a * (e ⬝ᵥ ((J + Jᵀ) *ᵥ e) - df ⬝ᵥ e - e ⬝ᵥ df) +
        b * (e ⬝ᵥ ((Jᵀ * J) *ᵥ e) - df ⬝ᵥ df) := by
  intro e_next η
  let ζ : (n_x ⊕ n_x) ⊕ (n_w ⊕ n_v) → ℝ := (e ⊕ᵥ df) ⊕ᵥ (w ⊕ᵥ v)
  let ξ : n_x ⊕ n_x → ℝ := e_next ⊕ᵥ (J *ᵥ e)
  let Φ₅₆_₁₄ : Matrix (n_x ⊕ n_x) ((n_x ⊕ n_x) ⊕ (n_w ⊕ n_v)) ℝ :=
    Matrix.fromBlocks (Matrix.fromCols (P * A - P * L * C) P)
      (Matrix.fromCols (P * D₁) (-(P * L * D₂))) (Matrix.fromCols (U * J) 0) 0
  have hPA : (P * A - P * L * C) *ᵥ e = P *ᵥ ((A - L * C) *ᵥ e) := by
    rw [Matrix.mul_assoc P L C, ← Matrix.mul_sub, Matrix.mulVec_mulVec]
  have hPD1 : (P * D₁) *ᵥ w = P *ᵥ (D₁ *ᵥ w) := by rw [Matrix.mulVec_mulVec]
  have hPD2 : (-(P * L * D₂)) *ᵥ v = -(P *ᵥ ((L * D₂) *ᵥ v)) := by
    rw [Matrix.neg_mulVec, Matrix.mul_assoc P L D₂, Matrix.mulVec_mulVec]
  have hUJ : (U * J) *ᵥ e = U *ᵥ (J *ᵥ e) := by rw [Matrix.mulVec_mulVec]
  have hrow56 : Φ₅₆_₁₄ *ᵥ ζ = (P *ᵥ e_next) ⊕ᵥ (U *ᵥ (J *ᵥ e)) := by
    simp only [Φ₅₆_₁₄, ζ, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec, add_zero, hPA, hPD1, hPD2, hUJ]
    congr 1; simp only [e_next, Matrix.mulVec_sub, Matrix.mulVec_add]; abel
  have heJJ : (J *ᵥ e) ⬝ᵥ (J *ᵥ e) = e ⬝ᵥ ((Jᵀ * J) *ᵥ e) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec]
  change (ζ ⊕ᵥ ξ) ⬝ᵥ (Matrix.fromBlocks
    (Matrix.fromBlocks (Matrix.fromBlocks (lam • P - P + a • (J + Jᵀ)) (-(a • 1)) (-(a • 1))
      (-(b • 1))) 0 0 (Matrix.fromBlocks (-(γ • 1)) 0 0 (-(γ • 1))))
    Φ₅₆_₁₄ᵀ Φ₅₆_₁₄ (Matrix.fromBlocks (-P) 0 0 (b • 1 - U - Uᵀ)) *ᵥ (ζ ⊕ᵥ ξ)) = _
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add, dotProduct_transpose_mulVec,
    hrow56]
  simp only [ξ, ζ, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim, Matrix.zero_mulVec, add_zero, zero_add, Matrix.neg_mulVec,
    dotProduct_neg, Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_transpose_mulVec, heJJ, dotProduct_comm e df]; ring

variable {A : Matrix n_x n_x ℝ} {C : Matrix n_y n_x ℝ} {D₁ : Matrix n_x n_w ℝ}
  {D₂ : Matrix n_y n_v ℝ} {lam a b γ : ℝ} {P : Matrix n_x n_x ℝ} {W L : Matrix n_x n_y ℝ}
  {U J : Matrix n_x n_x ℝ}

/-- Strict Step 1 dissipation inequality whenever `(e, df, w, v)` is not identically zero. -/
theorem observerLMI1_dissipation_lt_zero_of_ne_zero [Fintype n_w] [Fintype n_v] (hW : W = P * L)
    (hLMI : NegDef (observerLMI1 A C D₁ D₂ lam a b γ P W U J))
    {e df : n_x → ℝ} {w : n_w → ℝ} {v : n_v → ℝ} (hne : e ≠ 0 ∨ df ≠ 0 ∨ w ≠ 0 ∨ v ≠ 0) :
    let e_next := (A - L * C) *ᵥ e + df + D₁ *ᵥ w - (L * D₂) *ᵥ v
    (e_next ⬝ᵥ (P *ᵥ e_next) - e ⬝ᵥ (P *ᵥ e)) + lam * (e ⬝ᵥ (P *ᵥ e)) - γ * (w ⬝ᵥ w) -
      γ * (v ⬝ᵥ v) + a * (e ⬝ᵥ ((J + Jᵀ) *ᵥ e) - df ⬝ᵥ e - e ⬝ᵥ df) +
      b * (e ⬝ᵥ ((Jᵀ * J) *ᵥ e) - df ⬝ᵥ df) < 0 := by
  subst hW; intro e_next
  let η := ((e ⊕ᵥ df) ⊕ᵥ (w ⊕ᵥ v)) ⊕ᵥ (e_next ⊕ᵥ (J *ᵥ e))
  have hη : η ≠ 0 := by
    intro h0; rcases hne with he | hdf | hw | hv
    · exact he (funext fun i ↦ by simpa [η] using congr_fun h0 (Sum.inl (Sum.inl (Sum.inl i))))
    · exact hdf (funext fun i ↦ by simpa [η] using congr_fun h0 (Sum.inl (Sum.inl (Sum.inr i))))
    · exact hw (funext fun i ↦ by simpa [η] using congr_fun h0 (Sum.inl (Sum.inr (Sum.inl i))))
    · exact hv (funext fun i ↦ by simpa [η] using congr_fun h0 (Sum.inl (Sum.inr (Sum.inr i))))
  rw [← dotProduct_observerLMI1_lifted_eq A C D₁ D₂ lam a b γ P L U J e df w v]
  exact hLMI.dotProduct_mulVec_neg hη

/-- Step 1 dissipation inequality: if `observerLMI1 ≺ 0` and `W = P * L`, then every `(e, df, w, v)`
satisfies the S-procedure dissipation inequality with `a` and `b`. -/
theorem observerLMI1_dissipation_le_zero [Fintype n_w] [Fintype n_v] (hW : W = P * L)
    (hLMI : NegDef (observerLMI1 A C D₁ D₂ lam a b γ P W U J))
    (e df : n_x → ℝ) (w : n_w → ℝ) (v : n_v → ℝ) :
    let e_next := (A - L * C) *ᵥ e + df + D₁ *ᵥ w - (L * D₂) *ᵥ v
    (e_next ⬝ᵥ (P *ᵥ e_next) - e ⬝ᵥ (P *ᵥ e)) + lam * (e ⬝ᵥ (P *ᵥ e)) - γ * (w ⬝ᵥ w) -
      γ * (v ⬝ᵥ v) + a * (e ⬝ᵥ ((J + Jᵀ) *ᵥ e) - df ⬝ᵥ e - e ⬝ᵥ df) +
      b * (e ⬝ᵥ ((Jᵀ * J) *ᵥ e) - df ⬝ᵥ df) ≤ 0 := by
  subst hW; intro e_next
  rw [← dotProduct_observerLMI1_lifted_eq A C D₁ D₂ lam a b γ P L U J e df w v]
  exact hLMI.dotProduct_mulVec_nonpos _

/-- Combining `observerLMI1 ≺ 0` (`W = P * L`) with `0 ≤ a`, `0 ≤ b` and the bounded-Jacobian
sector/quadratic bounds yields the one-step ISS Lyapunov decrease inequality. -/
theorem observerLMI1_lyapunov_step_le [Fintype n_w] [Fintype n_v] (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hW : W = P * L) (hLMI : NegDef (observerLMI1 A C D₁ D₂ lam a b γ P W U J))
    {e df : n_x → ℝ} (w : n_w → ℝ) (v : n_v → ℝ)
    (hsec : df ⬝ᵥ e ≤ e ⬝ᵥ (J *ᵥ e)) (hquad : df ⬝ᵥ df ≤ e ⬝ᵥ ((Jᵀ * J) *ᵥ e)) :
    let e_next := (A - L * C) *ᵥ e + df + D₁ *ᵥ w - (L * D₂) *ᵥ v
    e_next ⬝ᵥ (P *ᵥ e_next) ≤
      (1 - lam) * (e ⬝ᵥ (P *ᵥ e)) + γ * (w ⬝ᵥ w) + γ * (v ⬝ᵥ v) := by
  intro e_next
  have hdiss := observerLMI1_dissipation_le_zero hW hLMI e df w v
  have hs := sProc_terms_nonneg ha hb hsec hquad
  dsimp only at hdiss; linarith

/-- Strict disturbance-free Lyapunov decrease when `w = 0`, `v = 0`, and `e ≠ 0`. -/
theorem observerLMI1_lyapunov_step_lt_of_zero_noise [Finite n_w] [Finite n_v] (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hW : W = P * L) (hLMI : NegDef (observerLMI1 A C D₁ D₂ lam a b γ P W U J))
    {e df : n_x → ℝ} (he : e ≠ 0) (hsec : df ⬝ᵥ e ≤ e ⬝ᵥ (J *ᵥ e))
    (hquad : df ⬝ᵥ df ≤ e ⬝ᵥ ((Jᵀ * J) *ᵥ e)) :
    let e_next := (A - L * C) *ᵥ e + df
    e_next ⬝ᵥ (P *ᵥ e_next) - e ⬝ᵥ (P *ᵥ e) < -lam * (e ⬝ᵥ (P *ᵥ e)) := by
  have := Fintype.ofFinite n_w; have := Fintype.ofFinite n_v; intro e_next
  have hdiss := observerLMI1_dissipation_lt_zero_of_ne_zero (e := e) (df := df)
    (w := (0 : n_w → ℝ)) (v := (0 : n_v → ℝ)) hW hLMI (Or.inl he)
  have hs := sProc_terms_nonneg ha hb hsec hquad
  simp only [Matrix.mulVec_zero, add_zero, sub_zero, dotProduct_zero, mul_zero] at hdiss; linarith

end Step1

/-! #### Step 2: Peak-to-Peak Output LMI (`observerLMI2`) and Schur Reduction -/

section Step2
variable {n_x : Type*} (n_w n_v : Type*) [DecidableEq n_x] [DecidableEq n_w] [DecidableEq n_v]

lemma observerLMI2_def (lam γ μ_w μ_v : ℝ) (P : Matrix n_x n_x ℝ) :
    observerLMI2 n_w n_v lam γ μ_w μ_v P = Matrix.fromBlocks
      (Matrix.fromBlocks (lam • P) 0 0 (Matrix.fromBlocks ((μ_w - γ) • 1) 0 0 ((μ_v - γ) • 1)))
      (Matrix.fromCols (1 : Matrix n_x n_x ℝ) 0)ᵀ
      (Matrix.fromCols (1 : Matrix n_x n_x ℝ) 0) ((μ_w + μ_v) • 1) := rfl

variable {n_w n_v}

/-- Block Schur complement characterization of `observerLMI2 ≻ 0` when `0 < μ_w + μ_v`. -/
theorem posDef_observerLMI2_iff_schur [Finite n_x] [Finite n_w] [Finite n_v]
    {lam γ μ_w μ_v : ℝ} {P : Matrix n_x n_x ℝ} (hμ : 0 < μ_w + μ_v) :
    (observerLMI2 n_w n_v lam γ μ_w μ_v P).PosDef ↔
      (Matrix.fromBlocks (lam • P - (μ_w + μ_v)⁻¹ • (1 : Matrix n_x n_x ℝ)) 0 0
        (Matrix.fromBlocks ((μ_w - γ) • (1 : Matrix n_w n_w ℝ)) 0 0
          ((μ_v - γ) • (1 : Matrix n_v n_v ℝ)))).PosDef := by
  have := Fintype.ofFinite n_x; have := Fintype.ofFinite n_w; have := Fintype.ofFinite n_v
  let W2 := Matrix.fromBlocks ((μ_w - γ) • (1 : Matrix n_w n_w ℝ)) 0 0
    ((μ_v - γ) • (1 : Matrix n_v n_v ℝ))
  let B : Matrix (n_x ⊕ (n_w ⊕ n_v)) n_x ℝ := (Matrix.fromCols (1 : Matrix n_x n_x ℝ) 0)ᵀ
  have hD : ((μ_w + μ_v) • (1 : Matrix n_x n_x ℝ)).PosDef := Matrix.PosDef.one.smul hμ
  have hinv : ((μ_w + μ_v) • (1 : Matrix n_x n_x ℝ))⁻¹ =
      (μ_w + μ_v)⁻¹ • (1 : Matrix n_x n_x ℝ) := by
    let _ : Invertible ((μ_w + μ_v) • (1 : Matrix n_x n_x ℝ)) :=
      ⟨(μ_w + μ_v)⁻¹ • 1, by rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hμ.ne', one_smul],
        by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hμ.ne', one_smul]⟩
    exact (Matrix.invOf_eq_nonsing_inv _).symm
  rw [show observerLMI2 n_w n_v lam γ μ_w μ_v P =
      Matrix.fromBlocks (Matrix.fromBlocks (lam • P) 0 0 W2) B Bᵀ ((μ_w + μ_v) • 1) by
        simp [observerLMI2_def, W2, B],
    posDef_fromBlocks₂₂_iff hD, hinv,
    show Matrix.fromBlocks (lam • P) 0 0 W2 - B * ((μ_w + μ_v)⁻¹ • (1 : Matrix n_x n_x ℝ)) * Bᵀ =
      Matrix.fromBlocks (lam • P - (μ_w + μ_v)⁻¹ • (1 : Matrix n_x n_x ℝ)) 0 0 W2 by
        ext (i | i) (j | j) <;> simp [B, Matrix.one_apply, eq_comm]]

/-- Step 2 quadratic error bound from `observerLMI2 ≻ 0` and `0 < μ_w + μ_v`. -/
theorem observerLMI2_norm_sq_le [Fintype n_x] [Fintype n_w] [Fintype n_v]
    {lam γ μ_w μ_v : ℝ} {P : Matrix n_x n_x ℝ}
    (hμ : 0 < μ_w + μ_v) (hLMI : (observerLMI2 n_w n_v lam γ μ_w μ_v P).PosDef)
    (e : n_x → ℝ) (w_bar : n_w → ℝ) (v_bar : n_v → ℝ) :
    e ⬝ᵥ e ≤ (μ_w + μ_v) * (lam * (e ⬝ᵥ (P *ᵥ e)) +
      (μ_w - γ) * (w_bar ⬝ᵥ w_bar) + (μ_v - γ) * (v_bar ⬝ᵥ v_bar)) := by
  have hnonneg : 0 ≤ (e ⊕ᵥ (w_bar ⊕ᵥ v_bar)) ⬝ᵥ
      ((Matrix.fromBlocks (lam • P - (μ_w + μ_v)⁻¹ • (1 : Matrix n_x n_x ℝ)) 0 0
        (Matrix.fromBlocks ((μ_w - γ) • (1 : Matrix n_w n_w ℝ)) 0 0
          ((μ_v - γ) • (1 : Matrix n_v n_v ℝ)))) *ᵥ (e ⊕ᵥ (w_bar ⊕ᵥ v_bar))) := by
    have hschur := (posDef_observerLMI2_iff_schur hμ).mp hLMI
    simpa only [star_trivial] using hschur.posSemidef.dotProduct_mulVec_nonneg _
  simp only [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim, Matrix.zero_mulVec, add_zero, zero_add, Matrix.sub_mulVec,
    dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hnonneg
  have hmul := mul_le_mul_of_nonneg_left
    (show (μ_w + μ_v)⁻¹ * (e ⬝ᵥ e) ≤ lam * (e ⬝ᵥ (P *ᵥ e)) +
      (μ_w - γ) * (w_bar ⬝ᵥ w_bar) + (μ_v - γ) * (v_bar ⬝ᵥ v_bar) by linarith) hμ.le
  rwa [← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul] at hmul

end Step2

end Papers.arxiv_2509_16000
