module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Onisk, Malena Sabaté Landman,
   "Iterative Refinement and Flexible Iteratively Reweighed Solvers for Linear Inverse Problems
   with Sparse Solutions", arXiv:2502.02303v1, https://arxiv.org/abs/2502.02303. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.FlexibleGMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GolubKahan

/-!
# Standard-Form Tikhonov Transformation and Flexible Arnoldi / Golub–Kahan Methods

Formalization under standard Lean axioms of Section 2.3 of Onisk and Sabaté Landman
(`arXiv:2502.02303v1`), developing the standard-form priorconditioned transformation, constructive
Modified Gram–Schmidt step transitions for Flexible Arnoldi (`step_FA`) and Flexible Golub–Kahan
(`step_FGK`), and partial and full flexible Golub–Kahan decompositions:

1. **Standard-form transformation via invertible priorconditioner**
   (`standardFormObj`, `weightedRegObj`, `priorcondEquiv`, `isLeast_standardFormObj_iff`,
   `existsUnique_isLeast_weightedRegObj`): linear equivalence $z \mapsto M^{-1} z$ for
   nonsingular $M = W_k L$ and variational equivalence with unique minimizer correspondence.
2. **Column augmentation, Hessenberg/triangular block extensions, and MGS step**:
   `appendCol`, `initUnitCol`, `extendRectHessenberg`, `extendUpperTriangular`.
3. **Constructive Flexible Arnoldi step (`stepFA`) and breakdown dichotomy**:
   `stepFAZ`, `stepFARes`, `stepFAH`, `stepFAV`, `stepFA`, `isFlexibleArnoldi_stepFA`,
   `appendCol_varPrecondBasis`, and `stepFA_lucky_breakdown`.
4. **Flexible Golub–Kahan decompositions and constructive `stepFGK`**:
   `IsFlexibleGolubKahan`, `IsPartialFlexibleGolubKahan`, compression identities, prefix closure,
   fixed-preconditioner Golub–Kahan lower bidiagonalization bridge, `stepFGK` soundness
   `isPartialFlexibleGolubKahan_stepFGK`, and concrete `Fin 3` witnesses.

## Main declarations

- `Papers.«arxiv-2502.02303».weightedRegObj`, `Papers.«arxiv-2502.02303».standardFormObj`,
  `Papers.«arxiv-2502.02303».priorcondEquiv`,
  `Papers.«arxiv-2502.02303».isLeast_standardFormObj_iff`,
  `Papers.«arxiv-2502.02303».existsUnique_isLeast_weightedRegObj`.
- `Papers.«arxiv-2502.02303».appendCol`, `Papers.«arxiv-2502.02303».initUnitCol`,
  `Papers.«arxiv-2502.02303».extendRectHessenberg`,
  `Papers.«arxiv-2502.02303».extendUpperTriangular`.
- `Papers.«arxiv-2502.02303».stepFA`, `Papers.«arxiv-2502.02303».isFlexibleArnoldi_stepFA`,
  `Papers.«arxiv-2502.02303».stepFA_lucky_breakdown`.
- `Papers.«arxiv-2502.02303».IsFlexibleGolubKahan`,
  `Papers.«arxiv-2502.02303».IsPartialFlexibleGolubKahan`,
  `Papers.«arxiv-2502.02303».isPartialFlexibleGolubKahan_of_isGolubKahanBidiag`,
  `Papers.«arxiv-2502.02303».stepFGK`,
  `Papers.«arxiv-2502.02303».isPartialFlexibleGolubKahan_stepFGK`,
  `Papers.«arxiv-2502.02303».exists_isFlexibleGolubKahan_and_not_fin_three`.

## Source correspondence

- `main_final.tex`, Section `\label{Sec:Flexible}`
  (Section 2.3, eqs. (7)–(9), Algorithms 1–2): `weightedRegObj`,
  `standardFormObj`, `priorcondEquiv`, `stepFA`, `isFlexibleArnoldi_stepFA`,
  `IsFlexibleGolubKahan`, `IsPartialFlexibleGolubKahan`, `stepFGK`,
  `isPartialFlexibleGolubKahan_stepFGK`.

-/

@[expose] public section

namespace Papers.arxiv_2502_02303

open scoped Matrix InnerProductSpace

/-! ### 1. Standard-form transformation via invertible priorconditioner -/

section StandardForm
variable {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype s]

/-- The quadratically regularized least-squares functional
$\|A x - b\|_2^2 + \lambda \|G x\|_2^2$ with regularization operator $G$ and parameter
$\lambda \in \mathbb{R}$. -/
noncomputable def weightedRegObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (G : Matrix s n ℝ) (lam : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖G.toEuclideanLin x‖ ^ 2

/-- Definitional expansion of `weightedRegObj`. -/
theorem weightedRegObj_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (G : Matrix s n ℝ) (lam : ℝ) (x : EuclideanSpace ℝ n) :
    weightedRegObj A b G lam x = ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖G.toEuclideanLin x‖ ^ 2 := by
  rfl

@[simp, grind =] theorem weightedRegObj_zero_lam (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (G : Matrix s n ℝ) (x : EuclideanSpace ℝ n) :
    weightedRegObj A b G 0 x = ‖A.toEuclideanLin x - b‖ ^ 2 := by
  simp [weightedRegObj]

@[simp, grind =] theorem weightedRegObj_at_zero (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (G : Matrix s n ℝ) (lam : ℝ) :
    weightedRegObj A b G lam 0 = ‖b‖ ^ 2 := by
  simp [weightedRegObj]

/-- For $G = I_n$, `weightedRegObj` coincides with `Matrix.tikhonovObjective`. -/
theorem weightedRegObj_one (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ)
    (x : EuclideanSpace ℝ n) :
    weightedRegObj A b (1 : Matrix n n ℝ) lam x = A.tikhonovObjective b lam x := by
  rw [weightedRegObj_def, Matrix.tikhonovObjective_def]
  simp [Matrix.toEuclideanLin]

/-- The standard-form Tikhonov functional
$\|A M^{-1} z - b\|_2^2 + \lambda \|z\|_2^2$ associated with priorconditioner $M^{-1}$
(typically $M = W_k L$). -/
noncomputable def standardFormObj (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (M : Matrix n n ℝ) (lam : ℝ) (z : EuclideanSpace ℝ n) : ℝ :=
  ‖(A * M⁻¹).toEuclideanLin z - b‖ ^ 2 + lam * ‖z‖ ^ 2

/-- Definitional expansion of `standardFormObj`. -/
theorem standardFormObj_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (M : Matrix n n ℝ) (lam : ℝ) (z : EuclideanSpace ℝ n) :
    standardFormObj A b M lam z = ‖(A * M⁻¹).toEuclideanLin z - b‖ ^ 2 + lam * ‖z‖ ^ 2 := by rfl

@[simp, grind =] theorem standardFormObj_zero_lam (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (M : Matrix n n ℝ) (z : EuclideanSpace ℝ n) :
    standardFormObj A b M 0 z = ‖(A * M⁻¹).toEuclideanLin z - b‖ ^ 2 := by
  simp [standardFormObj]

@[simp, grind =] theorem standardFormObj_at_zero (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (M : Matrix n n ℝ) (lam : ℝ) :
    standardFormObj A b M lam 0 = ‖b‖ ^ 2 := by
  simp [standardFormObj]

/-- `standardFormObj A b M lam` equals `(A * M⁻¹).tikhonovObjective b lam`. -/
theorem standardFormObj_eq_tikhonovObjective (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (M : Matrix n n ℝ) (lam : ℝ) (z : EuclideanSpace ℝ n) :
    standardFormObj A b M lam z = (A * M⁻¹).tikhonovObjective b lam z := by
  rw [standardFormObj_def, Matrix.tikhonovObjective_def]

omit [Fintype m] in
/-- The linear equivalence $z \mapsto M^{-1} z$ on `EuclideanSpace ℝ n` induced by a nonsingular
square matrix $M \in M_n(\mathbb{R})$, with inverse $x \mapsto M x$. -/
noncomputable def priorcondEquiv (M : Matrix n n ℝ) (hM : IsUnit M) :
    EuclideanSpace ℝ n ≃ₗ[ℝ] EuclideanSpace ℝ n :=
  LinearEquiv.ofLinearMap M⁻¹.toEuclideanLin M.toEuclideanLin
    (by
      ext x
      have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
      have happ : (M⁻¹.toEuclideanLin.comp M.toEuclideanLin) x = x := by
        calc (M⁻¹.toEuclideanLin.comp M.toEuclideanLin) x
            = ((M⁻¹ * M).toEuclideanLin) x := by
              simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
          _ = x := by
              rw [Matrix.nonsing_inv_mul M hdet, Matrix.toEuclideanLin, Matrix.toLpLin_one,
                LinearMap.id_apply]
      exact congr_fun (congr_arg WithLp.ofLp happ) _)
    (by
      ext z
      have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
      have happ : (M.toEuclideanLin.comp M⁻¹.toEuclideanLin) z = z := by
        calc (M.toEuclideanLin.comp M⁻¹.toEuclideanLin) z
            = ((M * M⁻¹).toEuclideanLin) z := by
              simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
          _ = z := by
              rw [Matrix.mul_nonsing_inv M hdet, Matrix.toEuclideanLin, Matrix.toLpLin_one,
                LinearMap.id_apply]
      exact congr_fun (congr_arg WithLp.ofLp happ) _)

omit [Fintype m] in
@[simp, grind =] theorem priorcondEquiv_apply (M : Matrix n n ℝ) (hM : IsUnit M)
    (z : EuclideanSpace ℝ n) :
    priorcondEquiv M hM z = M⁻¹.toEuclideanLin z := by rfl

omit [Fintype m] in
@[simp, grind =] theorem priorcondEquiv_symm_apply (M : Matrix n n ℝ) (hM : IsUnit M)
    (x : EuclideanSpace ℝ n) :
    (priorcondEquiv M hM).symm x = M.toEuclideanLin x := by rfl

/-- Evaluating `standardFormObj` at $z = M x$ for nonsingular $M$ recovers
$\|A x - b\|_2^2 + \lambda \|M x\|_2^2$. -/
theorem standardFormObj_apply_mul {A : Matrix m n ℝ} (b : EuclideanSpace ℝ m)
    {M : Matrix n n ℝ} (hM : IsUnit M) (lam : ℝ) (x : EuclideanSpace ℝ n) :
    standardFormObj A b M lam (M.toEuclideanLin x) =
      ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖M.toEuclideanLin x‖ ^ 2 := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  have hAM : (A * M⁻¹).toEuclideanLin (M.toEuclideanLin x) = A.toEuclideanLin x := by
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul M hdet, Matrix.mul_one]
  rw [standardFormObj_def, hAM]

/-- Pulling back $\|A x - b\|_2^2 + \lambda \|M x\|_2^2$ along `priorcondEquiv M hM`
($z \mapsto M^{-1} z$) yields `standardFormObj A b M lam z`. -/
theorem standardFormObj_priorcondEquiv {A : Matrix m n ℝ} (b : EuclideanSpace ℝ m)
    {M : Matrix n n ℝ} (hM : IsUnit M) (lam : ℝ) (z : EuclideanSpace ℝ n) :
    let x := priorcondEquiv M hM z
    ‖A.toEuclideanLin x - b‖ ^ 2 + lam * ‖M.toEuclideanLin x‖ ^ 2 =
      standardFormObj A b M lam z := by
  dsimp only
  have hMx : M.toEuclideanLin (priorcondEquiv M hM z) = z :=
    (priorcondEquiv M hM).symm_apply_apply z
  have hAM : A.toEuclideanLin (priorcondEquiv M hM z) = (A * M⁻¹).toEuclideanLin z := by
    simp [priorcondEquiv_apply, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hAM, hMx, standardFormObj_def]

/-- **Standard-form variational change-of-variables equivalence**: for nonsingular $M = W_k L$,
$z_k$ minimizes `standardFormObj A b M lam` over `EuclideanSpace ℝ n` if and only if
$x_k = M^{-1} z_k$ minimizes $x \mapsto \|A x - b\|_2^2 + \lambda \|M x\|_2^2$ over
`EuclideanSpace ℝ n`. -/
theorem isLeast_standardFormObj_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {M : Matrix n n ℝ} (hM : IsUnit M) {lam : ℝ} (z_k : EuclideanSpace ℝ n) :
    (∀ z : EuclideanSpace ℝ n, standardFormObj A b M lam z_k ≤ standardFormObj A b M lam z) ↔
      ∀ x : EuclideanSpace ℝ n,
        weightedRegObj A b M lam (M⁻¹.toEuclideanLin z_k) ≤ weightedRegObj A b M lam x := by
  have hzk : weightedRegObj A b M lam (M⁻¹.toEuclideanLin z_k) = standardFormObj A b M lam z_k := by
    rw [weightedRegObj_def]
    exact standardFormObj_priorcondEquiv b hM lam z_k
  rw [hzk]
  constructor
  · intro hz x
    rw [weightedRegObj_def, ← standardFormObj_apply_mul b hM lam x]
    exact hz (M.toEuclideanLin x)
  · intro hx z
    rw [← standardFormObj_priorcondEquiv b hM lam z, ← weightedRegObj_def]
    exact hx (priorcondEquiv M hM z)

/-- Set-range `IsLeast` formulation of the standard-form transformation: for nonsingular $M$,
`standardFormObj A b M lam z_k` is the least value of `standardFormObj A b M lam` if and only if
`weightedRegObj A b M lam (M⁻¹.toEuclideanLin z_k)` is the least value of
`weightedRegObj A b M lam`. -/
theorem isLeast_range_standardFormObj_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {M : Matrix n n ℝ} (hM : IsUnit M) {lam : ℝ} (z_k : EuclideanSpace ℝ n) :
    IsLeast (Set.range (standardFormObj A b M lam)) (standardFormObj A b M lam z_k) ↔
      IsLeast (Set.range (weightedRegObj A b M lam))
        (weightedRegObj A b M lam (M⁻¹.toEuclideanLin z_k)) := by
  constructor
  · rintro ⟨-, hle⟩
    refine ⟨⟨M⁻¹.toEuclideanLin z_k, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (isLeast_standardFormObj_iff hM z_k).mp (fun z ↦ hle ⟨z, rfl⟩) x
  · rintro ⟨-, hle⟩
    refine ⟨⟨z_k, rfl⟩, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (isLeast_standardFormObj_iff hM z_k).mpr (fun x ↦ hle ⟨x, rfl⟩) z

/-- When $0 < \lambda$, `standardFormObj A b M lam` admits a unique global minimizer
$z_k = ((A M^{-1})^{\top} (A M^{-1}) + \lambda I)^{-1} (A M^{-1})^{\top} b$. -/
theorem existsUnique_isLeast_standardFormObj (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (M : Matrix n n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃! z_k : EuclideanSpace ℝ n,
      IsLeast (Set.range (standardFormObj A b M lam)) (standardFormObj A b M lam z_k) := by
  classical
  let z0 := ((A * M⁻¹).tikhonovMatrix lam).toEuclideanLin b
  refine ⟨z0, ?_, fun z hz ↦ ?_⟩
  · simp only [standardFormObj_eq_tikhonovObjective]
    exact Matrix.isLeast_tikhonovObjective (A * M⁻¹) b hlam
  · have hle1 : (A * M⁻¹).tikhonovObjective b lam z ≤ (A * M⁻¹).tikhonovObjective b lam z0 := by
      simpa only [← standardFormObj_eq_tikhonovObjective] using hz.2 ⟨z0, rfl⟩
    have hle2 : (A * M⁻¹).tikhonovObjective b lam z0 ≤ (A * M⁻¹).tikhonovObjective b lam z :=
      (Matrix.isLeast_tikhonovObjective (A * M⁻¹) b hlam).2 ⟨z, rfl⟩
    exact (Matrix.tikhonovObjective_eq_iff (A * M⁻¹) b hlam z).mp (le_antisymm hle1 hle2)

/-- When $0 < \lambda$ and $M$ is invertible, `weightedRegObj A b M lam` admits a unique global
minimizer $x_k = M^{-1} z_k$. -/
theorem existsUnique_isLeast_weightedRegObj (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) {M : Matrix n n ℝ} (hM : IsUnit M) {lam : ℝ} (hlam : 0 < lam) :
    ∃! x_k : EuclideanSpace ℝ n,
      IsLeast (Set.range (weightedRegObj A b M lam)) (weightedRegObj A b M lam x_k) := by
  obtain ⟨z0, hz0_min, hz0_uniq⟩ := existsUnique_isLeast_standardFormObj A b M hlam
  refine ⟨M⁻¹.toEuclideanLin z0, (isLeast_range_standardFormObj_iff hM z0).mp hz0_min, ?_⟩
  intro x hx
  have hMx : M⁻¹.toEuclideanLin (M.toEuclideanLin x) = x := (priorcondEquiv M hM).apply_symm_apply x
  have hx' : IsLeast (Set.range (weightedRegObj A b M lam))
      (weightedRegObj A b M lam (M⁻¹.toEuclideanLin (M.toEuclideanLin x))) := by
    rwa [hMx]
  rw [← hMx, hz0_uniq (M.toEuclideanLin x) ((isLeast_range_standardFormObj_iff hM _).mpr hx')]

end StandardForm

/-! ### 2. Column augmentation, Hessenberg/triangular block extensions, and MGS step -/

section MatrixExtensions

/-- Append a Euclidean vector $v \in \mathbb{R}^m$ as the trailing column of a matrix
$M \in \mathbb{R}^{m \times k}$, forming $[M, v] \in \mathbb{R}^{m \times (k + 1)}$. -/
def appendCol {m : Type*} {k : ℕ} (M : Matrix m (Fin k) ℝ) (v : EuclideanSpace ℝ m) :
    Matrix m (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (v.ofLp i) (fun r ↦ M i r) j

/-- Definitional expansion of `appendCol`. -/
theorem appendCol_def {m : Type*} {k : ℕ} (M : Matrix m (Fin k) ℝ) (v : EuclideanSpace ℝ m) :
    appendCol M v = Matrix.of fun i j ↦ Fin.lastCases (v.ofLp i) (fun r ↦ M i r) j := by rfl

@[simp, grind =] theorem appendCol_apply_castSucc {m : Type*} {k : ℕ} (M : Matrix m (Fin k) ℝ)
    (v : EuclideanSpace ℝ m) (i : m) (j : Fin k) :
    appendCol M v i j.castSucc = M i j := by
  simp [appendCol_def]

@[simp, grind =] theorem appendCol_apply_last {m : Type*} {k : ℕ} (M : Matrix m (Fin k) ℝ)
    (v : EuclideanSpace ℝ m) (i : m) :
    appendCol M v i (Fin.last k) = v.ofLp i := by
  simp [appendCol_def]

/-- The leading $k$ columns of `appendCol M v` recover `M`. -/
@[simp, grind =] theorem firstCols_appendCol {m : Type*} {k : ℕ} (M : Matrix m (Fin k) ℝ)
    (v : EuclideanSpace ℝ m) :
    (appendCol M v).firstCols = M := by
  ext i j
  simp [Matrix.firstCols_apply]

/-- Multiplication on the left commutes with `appendCol`. -/
theorem mul_appendCol {p m : Type*} [Fintype m] {k : ℕ} (A : Matrix p m ℝ)
    (M : Matrix m (Fin k) ℝ) (v : EuclideanSpace ℝ m) :
    A * appendCol M v = appendCol (A * M) (WithLp.toLp 2 (A *ᵥ v.ofLp)) := by
  ext i j
  cases j using Fin.lastCases with
  | last => simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  | cast j' => simp [Matrix.mul_apply]

/-- Appending a trailing column preserves the action on the first standard basis vector $e_0$. -/
theorem toEuclideanLin_appendCol_single_zero {m : Type*} [Finite m] {k : ℕ}
    (M : Matrix m (Fin (k + 1)) ℝ) (v : EuclideanSpace ℝ m) :
    (appendCol M v).toEuclideanLin (EuclideanSpace.single 0 1) =
      M.toEuclideanLin (EuclideanSpace.single 0 1) := by
  let _ : Fintype m := Fintype.ofFinite m
  apply WithLp.ofLp_injective 2
  ext i
  have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h0, appendCol_apply_castSucc]

/-- Column orthonormality criterion for `appendCol`: $[M, v]$ has orthonormal columns if and only
if $M$ has orthonormal columns, $M^{\top} v = 0$, and $\|v\|_2 = 1$. -/
theorem isUnitaryCols_appendCol_iff {m : Type*} [Fintype m] {k : ℕ} (M : Matrix m (Fin k) ℝ)
    (v : EuclideanSpace ℝ m) :
    (appendCol M v).IsUnitaryCols ↔
      M.IsUnitaryCols ∧ (∀ j : Fin k, ∑ i : m, M i j * v.ofLp i = 0) ∧ ‖v‖ = 1 := by
  rw [Matrix.isUnitaryCols_iff, Matrix.isUnitaryCols_iff]
  constructor
  · intro h
    refine ⟨?_, fun j ↦ ?_, ?_⟩
    · ext r s
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congr_fun (congr_fun h r.castSucc) s.castSucc
    · have hne : j.castSucc ≠ Fin.last k := Fin.ne_of_lt j.castSucc_lt_last
      simpa [Matrix.mul_apply, Matrix.one_apply, hne] using
        congr_fun (congr_fun h j.castSucc) (Fin.last k)
    · have hlast := congr_fun (congr_fun h (Fin.last k)) (Fin.last k)
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [Matrix.mul_apply, sq] using hlast
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  · rintro ⟨hM, horth, hnorm⟩
    ext r s
    cases r using Fin.lastCases with
    | last =>
      cases s using Fin.lastCases with
      | last =>
        have hsq : ‖v‖ ^ 2 = 1 := by rw [hnorm, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [Matrix.mul_apply, sq] using hsq
      | cast s' =>
        have hne : Fin.last k ≠ s'.castSucc := Fin.ne_of_gt s'.castSucc_lt_last
        rw [Matrix.mul_apply, Matrix.one_apply_ne hne]
        simpa [mul_comm] using horth s'
    | cast r' =>
      cases s using Fin.lastCases with
      | last =>
        have hne : r'.castSucc ≠ Fin.last k := Fin.ne_of_lt r'.castSucc_lt_last
        rw [Matrix.mul_apply, Matrix.one_apply_ne hne]
        simpa using horth r'
      | cast s' =>
        simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hM r') s'

/-- Single-column matrix `initUnitCol r₀` with column `‖r₀‖⁻¹ • r₀`. -/
noncomputable def initUnitCol {m : Type*} [Fintype m] (r₀ : EuclideanSpace ℝ m) :
    Matrix m (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ (‖r₀‖⁻¹ • r₀).ofLp i

/-- Definitional expansion of `initUnitCol`. -/
theorem initUnitCol_def {m : Type*} [Fintype m] (r₀ : EuclideanSpace ℝ m) :
    initUnitCol r₀ = Matrix.of fun i _ ↦ (‖r₀‖⁻¹ • r₀).ofLp i := by rfl

/-- When $r_0 \ne 0$, `initUnitCol r₀` has orthonormal columns. -/
theorem isUnitaryCols_initUnitCol {m : Type*} [Fintype m] {r₀ : EuclideanSpace ℝ m}
    (hr₀ : r₀ ≠ 0) :
    (initUnitCol r₀).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff]
  ext i j
  fin_cases i
  fin_cases j
  have hnorm : ‖‖r₀‖⁻¹ • r₀‖ = 1 := norm_smul_inv_norm hr₀
  have hsq : ‖‖r₀‖⁻¹ • r₀‖ ^ 2 = 1 := by rw [hnorm, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simp only [initUnitCol, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply_eq, star_trivial, PiLp.smul_apply, smul_eq_mul]
  rw [← hsq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  calc ‖r₀‖⁻¹ * r₀.ofLp a * (‖r₀‖⁻¹ * r₀.ofLp a)
      = ‖r₀‖⁻¹ ^ 2 * (r₀.ofLp a) ^ 2 := by ring
    _ = ‖r₀‖⁻¹ ^ 2 * |r₀.ofLp a| ^ 2 := by rw [sq_abs]
    _ = ‖‖r₀‖⁻¹ * r₀.ofLp a‖ ^ 2 := by
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_norm, mul_pow]

/-- When $r_0 \ne 0$, `‖r₀‖ • (initUnitCol r₀).toEuclideanLin (single 0 1) = r₀`. -/
theorem smul_toEuclideanLin_initUnitCol_single_zero {m : Type*} [Fintype m]
    {r₀ : EuclideanSpace ℝ m} (hr₀ : r₀ ≠ 0) :
    ‖r₀‖ • (initUnitCol r₀).toEuclideanLin (EuclideanSpace.single 0 1) = r₀ := by
  apply WithLp.ofLp_injective 2
  ext i
  have hnr : ‖r₀‖ ≠ 0 := norm_ne_zero_iff.mpr hr₀
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    initUnitCol, Matrix.of_apply]
  rw [← mul_assoc, mul_inv_cancel₀ hnr, one_mul]

/-- Extend an upper Hessenberg matrix $H \in \mathbb{R}^{(k + 1) \times k}$ by appending a zero
bottom row and column vector $h \in \mathbb{R}^{k + 2}$, yielding
$\begin{bmatrix} H & h \\ 0 & \end{bmatrix} \in \mathbb{R}^{(k + 2) \times (k + 1)}$. -/
def extendRectHessenberg {k : ℕ} (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (h : Fin (k + 2) → ℝ) :
    Matrix (Fin (k + 2)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (h i) (fun c ↦ Fin.lastCases 0 (fun r ↦ H r c) i) j

/-- Definitional expansion of `extendRectHessenberg`. -/
theorem extendRectHessenberg_def {k : ℕ} (H : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (h : Fin (k + 2) → ℝ) :
    extendRectHessenberg H h =
      Matrix.of fun i j ↦ Fin.lastCases (h i) (fun c ↦ Fin.lastCases 0 (fun r ↦ H r c) i) j := by
  rfl

@[simp, grind =] theorem extendRectHessenberg_apply_castSucc_castSucc {k : ℕ}
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (h : Fin (k + 2) → ℝ)
    (i : Fin (k + 1)) (j : Fin k) :
    extendRectHessenberg H h i.castSucc j.castSucc = H i j := by
  simp [extendRectHessenberg_def]

@[simp, grind =] theorem extendRectHessenberg_apply_last_castSucc {k : ℕ}
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (h : Fin (k + 2) → ℝ) (j : Fin k) :
    extendRectHessenberg H h (Fin.last (k + 1)) j.castSucc = 0 := by
  simp [extendRectHessenberg_def]

@[simp, grind =] theorem extendRectHessenberg_apply_last {k : ℕ}
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (h : Fin (k + 2) → ℝ) (i : Fin (k + 2)) :
    extendRectHessenberg H h i (Fin.last k) = h i := by
  simp [extendRectHessenberg_def]

/-- `extendRectHessenberg H h` preserves `Matrix.IsRectUpperHessenberg` unconditionally. -/
theorem isRectUpperHessenberg_extendRectHessenberg {k : ℕ}
    {H : Matrix (Fin (k + 1)) (Fin k) ℝ} (hH : H.IsRectUpperHessenberg)
    (h : Fin (k + 2) → ℝ) :
    (extendRectHessenberg H h).IsRectUpperHessenberg := by
  rw [Matrix.isRectUpperHessenberg_iff]
  intro i j hij
  cases j using Fin.lastCases with
  | last =>
    have hlt : k + 1 < (i : ℕ) := by simpa using hij
    omega
  | cast j' =>
    cases i using Fin.lastCases with
    | last => simp
    | cast i' =>
      simp only [extendRectHessenberg_apply_castSucc_castSucc]
      exact Matrix.isRectUpperHessenberg_iff.mp hH i' j' (by simpa using hij)

/-- Matrix multiplication law `[U, u] * extendRectHessenberg M m = [U * M, U m₁ + m_last • u]`.
-/
theorem appendCol_mul_extendRectHessenberg {p : Type*} {k : ℕ}
    (U : Matrix p (Fin (k + 1)) ℝ) (u : EuclideanSpace ℝ p)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (mCol : Fin (k + 2) → ℝ) :
    appendCol U u * extendRectHessenberg M mCol =
      appendCol (U * M)
        (U.toEuclideanLin (WithLp.toLp 2 fun i ↦ mCol i.castSucc) +
          mCol (Fin.last (k + 1)) • u) := by
  ext i j
  cases j using Fin.lastCases with
  | last =>
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, appendCol_apply_last]
    simp only [appendCol_apply_castSucc, extendRectHessenberg_apply_last, appendCol_apply_last,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    ring
  | cast j' =>
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, appendCol_apply_castSucc, Matrix.mul_apply]
    simp [extendRectHessenberg_apply_castSucc_castSucc, extendRectHessenberg_apply_last_castSucc]

/-- Extend an upper triangular matrix $S \in \mathbb{R}^{k \times k}$ by a zero bottom row and
trailing column $s \in \mathbb{R}^{k + 1}$, forming
$\begin{bmatrix} S & s_{[0..k-1]} \\ 0 & s_k \end{bmatrix} \in \mathbb{R}^{(k + 1) \times (k + 1)}$.
-/
def extendUpperTriangular {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (s : Fin (k + 1) → ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (s i) (fun c ↦ Fin.lastCases 0 (fun r ↦ S r c) i) j

/-- Definitional expansion of `extendUpperTriangular`. -/
theorem extendUpperTriangular_def {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (s : Fin (k + 1) → ℝ) :
    extendUpperTriangular S s =
      Matrix.of fun i j ↦ Fin.lastCases (s i) (fun c ↦ Fin.lastCases 0 (fun r ↦ S r c) i) j := by
  rfl

@[simp, grind =] theorem extendUpperTriangular_apply_castSucc_castSucc {k : ℕ}
    (S : Matrix (Fin k) (Fin k) ℝ) (s : Fin (k + 1) → ℝ) (i j : Fin k) :
    extendUpperTriangular S s i.castSucc j.castSucc = S i j := by
  simp [extendUpperTriangular_def]

@[simp, grind =] theorem extendUpperTriangular_apply_last_castSucc {k : ℕ}
    (S : Matrix (Fin k) (Fin k) ℝ) (s : Fin (k + 1) → ℝ) (j : Fin k) :
    extendUpperTriangular S s (Fin.last k) j.castSucc = 0 := by
  simp [extendUpperTriangular_def]

@[simp, grind =] theorem extendUpperTriangular_apply_last {k : ℕ}
    (S : Matrix (Fin k) (Fin k) ℝ) (s : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    extendUpperTriangular S s i (Fin.last k) = s i := by
  simp [extendUpperTriangular_def]

/-- `extendUpperTriangular S s` preserves `Matrix.IsUpperTriangular` unconditionally. -/
theorem isUpperTriangular_extendUpperTriangular {k : ℕ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.IsUpperTriangular) (s : Fin (k + 1) → ℝ) :
    (extendUpperTriangular S s).IsUpperTriangular := by
  intro i j hij
  cases j using Fin.lastCases with
  | last =>
    have hlt : k < (i : ℕ) := hij
    omega
  | cast j' =>
    cases i using Fin.lastCases with
    | last => simp
    | cast i' =>
      simp only [extendUpperTriangular_apply_castSucc_castSucc]
      exact hS (by simpa using hij)

/-- Matrix multiplication law
`[V, v] * extendUpperTriangular S s = [V * S, V s_{[0..k-1]} + s_k v]`. -/
theorem appendCol_mul_extendUpperTriangular {p : Type*} {k : ℕ}
    (V : Matrix p (Fin k) ℝ) (v : EuclideanSpace ℝ p)
    (S : Matrix (Fin k) (Fin k) ℝ) (s : Fin (k + 1) → ℝ) :
    appendCol V v * extendUpperTriangular S s =
      appendCol (V * S)
        (V.toEuclideanLin (WithLp.toLp 2 fun i ↦ s i.castSucc) + s (Fin.last k) • v) := by
  ext i j
  cases j using Fin.lastCases with
  | last =>
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, appendCol_apply_last]
    simp only [appendCol_apply_castSucc, extendUpperTriangular_apply_last, appendCol_apply_last,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    ring
  | cast j' =>
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, appendCol_apply_castSucc, Matrix.mul_apply]
    simp [extendUpperTriangular_apply_castSucc_castSucc, extendUpperTriangular_apply_last_castSucc]

private lemma orthonormal_cols_of_isUnitaryCols {m : Type*} [Fintype m] {k : ℕ}
    {Q : Matrix m (Fin k) ℝ} (hQ : Q.IsUnitaryCols) :
    Orthonormal ℝ (fun i : Fin k ↦ WithLp.toLp 2 (Q.col i)) := by
  have hQQ := Matrix.isUnitaryCols_iff.mp hQ
  rw [orthonormal_iff_ite]
  intro i j
  have hij := congr_fun (congr_fun hQQ i) j
  rw [PiLp.inner_apply]
  simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using hij

private lemma mgs_orthogonal_step {m : Type*} [Fintype m] {k : ℕ}
    {Q : Matrix m (Fin k) ℝ} (hQ : Q.IsUnitaryCols) (w : EuclideanSpace ℝ m) :
    let qCol : Fin k → EuclideanSpace ℝ m := fun i ↦ WithLp.toLp 2 (Q.col i)
    let c : Fin k → ℝ := InnerProductSpace.mgsCoeff ℝ qCol w
    let r : EuclideanSpace ℝ m := InnerProductSpace.mgsFinalRes ℝ qCol w
    let v : EuclideanSpace ℝ m := ‖r‖⁻¹ • r
    w = Q.toEuclideanLin (WithLp.toLp 2 c) + r ∧
      (∀ j : Fin k, ∑ i : m, Q i j * r.ofLp i = 0) ∧
      (‖r‖ ≠ 0 →
        (appendCol Q v).IsUnitaryCols ∧
          w = (appendCol Q v).toEuclideanLin (WithLp.toLp 2 (Fin.lastCases ‖r‖ c)) ∧
          (∀ j : Fin k, ∑ i : m, Q i j * v.ofLp i = 0) ∧
          ‖v‖ = 1) := by
  intro qCol c r v
  have hq_orth : Orthonormal ℝ qCol := orthonormal_cols_of_isUnitaryCols hQ
  have hsum : (∑ i : Fin k, c i • qCol i) = Q.toEuclideanLin (WithLp.toLp 2 c) := by
    apply WithLp.ofLp_injective 2
    ext a
    change (WithLp.linearEquiv 2 ℝ (m → ℝ) (∑ i : Fin k, c i • qCol i)) a =
      (Q *ᵥ c) a
    rw [map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [qCol, mul_comm]
  have hw : w = Q.toEuclideanLin (WithLp.toLp 2 c) + r := by
    rw [← hsum]
    exact InnerProductSpace.eq_sum_mgsCoeff_smul_add_mgsFinalRes ℝ qCol w
  have horth_r : ∀ j : Fin k, ∑ i : m, Q i j * r.ofLp i = 0 := fun j ↦ by
    have hij := InnerProductSpace.inner_mgsFinalRes_eq_zero hq_orth w j
    rw [PiLp.inner_apply] at hij
    dsimp [qCol, r] at hij
    simpa only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp, Matrix.col_apply,
      mul_comm] using hij
  refine ⟨hw, horth_r, fun hr ↦ ?_⟩
  have hnorm_v : ‖v‖ = 1 := norm_smul_inv_norm (norm_ne_zero_iff.mp hr)
  have horth_v : ∀ j : Fin k, ∑ i : m, Q i j * v.ofLp i = 0 := fun j ↦ by
    calc ∑ i : m, Q i j * v.ofLp i
        = ‖r‖⁻¹ * ∑ i : m, Q i j * r.ofLp i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [v]; ring
      _ = 0 := by rw [horth_r j, mul_zero]
  have hU : (appendCol Q v).IsUnitaryCols :=
    (isUnitaryCols_appendCol_iff Q v).mpr ⟨hQ, horth_v, hnorm_v⟩
  have hlin : (appendCol Q v).toEuclideanLin (WithLp.toLp 2 (Fin.lastCases ‖r‖ c)) =
      Q.toEuclideanLin (WithLp.toLp 2 c) + r := by
    apply WithLp.ofLp_injective 2
    ext a
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_toLp, Fin.sum_univ_castSucc, appendCol_apply_castSucc, appendCol_apply_last,
      Fin.lastCases_castSucc, Fin.lastCases_last, PiLp.add_apply]
    congr 1
    calc (v.ofLp a) * ‖r‖ = (‖r‖⁻¹ * r.ofLp a) * ‖r‖ := rfl
      _ = (‖r‖⁻¹ * ‖r‖) * r.ofLp a := by ring
      _ = r.ofLp a := by rw [inv_mul_cancel₀ hr, one_mul]
  exact ⟨hU, hw.trans hlin.symm, horth_v, hnorm_v⟩

end MatrixExtensions

/-! ### 3. Constructive Flexible Arnoldi step (`stepFA`) and breakdown dichotomy -/

section FlexibleArnoldiStep
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The priorconditioned search-direction vector $z_k = (W_k L)^{-1} v_k$ at a step of
Flexible Arnoldi, where $v_k$ is the final column of $V \in \mathbb{R}^{n \times k}$ ($k > 0$). -/
noncomputable def stepFAZ {k : ℕ} (V : Matrix n (Fin k) ℝ) (WL : Matrix n n ℝ)
    (hk : 0 < k) : EuclideanSpace ℝ n :=
  WL⁻¹.toEuclideanLin (WithLp.toLp 2 (V.col ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩))

/-- Definitional expansion of `stepFAZ`. -/
theorem stepFAZ_def {k : ℕ} (V : Matrix n (Fin k) ℝ) (WL : Matrix n n ℝ) (hk : 0 < k) :
    stepFAZ V WL hk =
      WL⁻¹.toEuclideanLin (WithLp.toLp 2 (V.col ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩)) := by rfl

/-- Unnormalized Modified Gram–Schmidt residual $q_{\mathrm{res}}$ after orthogonalizing
$q = A z_k$ against the $k$ columns of $V$. -/
noncomputable def stepFARes {k : ℕ} (A : Matrix n n ℝ) (V : Matrix n (Fin k) ℝ)
    (WL : Matrix n n ℝ) (hk : 0 < k) : EuclideanSpace ℝ n :=
  InnerProductSpace.mgsFinalRes ℝ (fun i : Fin k ↦ WithLp.toLp 2 (V.col i))
    (A.toEuclideanLin (stepFAZ V WL hk))

/-- Definitional expansion of `stepFARes`. -/
theorem stepFARes_def {k : ℕ} (A : Matrix n n ℝ) (V : Matrix n (Fin k) ℝ)
    (WL : Matrix n n ℝ) (hk : 0 < k) :
    stepFARes A V WL hk =
      InnerProductSpace.mgsFinalRes ℝ (fun i : Fin k ↦ WithLp.toLp 2 (V.col i))
        (A.toEuclideanLin (stepFAZ V WL hk)) := by rfl

/-- Upper Hessenberg column $h_k \in \mathbb{R}^{k + 1}$ produced by `step_FA`: entries $0, \dots,
k - 1$ are MGS inner products against $v_0, \dots, v_{k - 1}$ and the trailing entry is
$\|q_{\mathrm{res}}\|_2$. -/
noncomputable def stepFAH {k : ℕ} (A : Matrix n n ℝ) (V : Matrix n (Fin k) ℝ)
    (WL : Matrix n n ℝ) (hk : 0 < k) : Fin (k + 1) → ℝ :=
  Fin.lastCases ‖stepFARes A V WL hk‖
    (InnerProductSpace.mgsCoeff ℝ (fun i : Fin k ↦ WithLp.toLp 2 (V.col i))
      (A.toEuclideanLin (stepFAZ V WL hk)))

/-- Definitional expansion of `stepFAH`. -/
theorem stepFAH_def {k : ℕ} (A : Matrix n n ℝ) (V : Matrix n (Fin k) ℝ)
    (WL : Matrix n n ℝ) (hk : 0 < k) :
    stepFAH A V WL hk =
      Fin.lastCases ‖stepFARes A V WL hk‖
        (InnerProductSpace.mgsCoeff ℝ (fun i : Fin k ↦ WithLp.toLp 2 (V.col i))
          (A.toEuclideanLin (stepFAZ V WL hk))) := by rfl

@[simp, grind =] theorem stepFAH_castSucc {k : ℕ} (A : Matrix n n ℝ) (V : Matrix n (Fin k) ℝ)
    (WL : Matrix n n ℝ) (hk : 0 < k) (i : Fin k) :
    stepFAH A V WL hk i.castSucc =
      InnerProductSpace.mgsCoeff ℝ (fun j : Fin k ↦ WithLp.toLp 2 (V.col j))
        (A.toEuclideanLin (stepFAZ V WL hk)) i := by
  simp [stepFAH_def]

@[simp, grind =] theorem stepFAH_last {k : ℕ} (A : Matrix n n ℝ) (V : Matrix n (Fin k) ℝ)
    (WL : Matrix n n ℝ) (hk : 0 < k) :
    stepFAH A V WL hk (Fin.last k) = ‖stepFARes A V WL hk‖ := by
  simp [stepFAH_def]

/-- Next normalized Flexible Arnoldi basis vector $v_{k + 1} = \|q_{\mathrm{res}}\|_2^{-1}
q_{\mathrm{res}}$ produced by `step_FA`. -/
noncomputable def stepFAV {k : ℕ} (A : Matrix n n ℝ) (V : Matrix n (Fin k) ℝ)
    (WL : Matrix n n ℝ) (hk : 0 < k) : EuclideanSpace ℝ n :=
  ‖stepFARes A V WL hk‖⁻¹ • stepFARes A V WL hk

/-- Definitional expansion of `stepFAV`. -/
theorem stepFAV_def {k : ℕ} (A : Matrix n n ℝ) (V : Matrix n (Fin k) ℝ)
    (WL : Matrix n n ℝ) (hk : 0 < k) :
    stepFAV A V WL hk = ‖stepFARes A V WL hk‖⁻¹ • stepFARes A V WL hk := by rfl

/-- Full output $(z_k, h_k, v_{k + 1})$ of one step of the constructive Flexible Arnoldi
procedure (`step_FA`). -/
noncomputable def stepFA {k : ℕ} (A : Matrix n n ℝ) (V : Matrix n (Fin k) ℝ)
    (WL : Matrix n n ℝ) (hk : 0 < k) :
    EuclideanSpace ℝ n × (Fin (k + 1) → ℝ) × EuclideanSpace ℝ n :=
  (stepFAZ V WL hk, stepFAH A V WL hk, stepFAV A V WL hk)

/-- Definitional expansion of `stepFA`. -/
theorem stepFA_def {k : ℕ} (A : Matrix n n ℝ) (V : Matrix n (Fin k) ℝ)
    (WL : Matrix n n ℝ) (hk : 0 < k) :
    stepFA A V WL hk = (stepFAZ V WL hk, stepFAH A V WL hk, stepFAV A V WL hk) := by rfl

/-- Unconditional MGS decomposition for `step_FA`:
$A z_k = \sum_{i < k} [h_k]_i v_i + q_{\mathrm{res}}$. -/
theorem stepFA_toEuclideanLin_z {k : ℕ} (A : Matrix n n ℝ) (V : Matrix n (Fin k) ℝ)
    (WL : Matrix n n ℝ) (hk : 0 < k) :
    A.toEuclideanLin (stepFAZ V WL hk) =
      V.toEuclideanLin (WithLp.toLp 2 fun i ↦ stepFAH A V WL hk i.castSucc) +
        stepFARes A V WL hk := by
  have hsum : (∑ i : Fin k, stepFAH A V WL hk i.castSucc • WithLp.toLp 2 (V.col i)) =
      V.toEuclideanLin (WithLp.toLp 2 fun i ↦ stepFAH A V WL hk i.castSucc) := by
    apply WithLp.ofLp_injective 2
    ext a
    change (WithLp.linearEquiv 2 ℝ (n → ℝ)
      (∑ i : Fin k, stepFAH A V WL hk i.castSucc • WithLp.toLp 2 (V.col i))) a = _
    rw [map_sum, Finset.sum_apply]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [← hsum]
  simp only [stepFAH_castSucc, stepFARes_def]
  exact InnerProductSpace.eq_sum_mgsCoeff_smul_add_mgsFinalRes ℝ
    (fun i : Fin k ↦ WithLp.toLp 2 (V.col i)) (A.toEuclideanLin (stepFAZ V WL hk))

/-- When `V.IsUnitaryCols` and `[h_k]_{k + 1} ≠ 0`, appending `stepFAV A V WL hk` preserves
column orthonormality. -/
theorem isUnitaryCols_appendCol_stepFAV {k : ℕ} {A : Matrix n n ℝ} {V : Matrix n (Fin k) ℝ}
    (hV : V.IsUnitaryCols) (WL : Matrix n n ℝ) (hk : 0 < k)
    (hbreak : stepFAH A V WL hk (Fin.last k) ≠ 0) :
    (appendCol V (stepFAV A V WL hk)).IsUnitaryCols := by
  rw [stepFAH_last, stepFARes_def] at hbreak
  exact ((mgs_orthogonal_step hV (A.toEuclideanLin (stepFAZ V WL hk))).2.2 hbreak).1

/-- **Flexible Arnoldi step (`stepFA`) soundness**: if `(Z_m, V_{m + 1}, H_m)` satisfies an $m$-step
flexible Arnoldi decomposition `Matrix.IsFlexibleArnoldi` and no breakdown occurs
(`stepFAH A V WL (Nat.succ_pos m) (Fin.last (m + 1)) ≠ 0`), then appending `z_k`, `h_k`, and
`v_{k + 1}` produces a valid `(m + 1)`-step `Matrix.IsFlexibleArnoldi`. -/
theorem isFlexibleArnoldi_stepFA {m : ℕ} {A : Matrix n n ℝ}
    {Z : Matrix n (Fin m) ℝ} {V : Matrix n (Fin (m + 1)) ℝ}
    {H : Matrix (Fin (m + 1)) (Fin m) ℝ} (hFA : A.IsFlexibleArnoldi Z V H)
    (WL : Matrix n n ℝ)
    (hbreak : stepFAH A V WL (Nat.succ_pos m) (Fin.last (m + 1)) ≠ 0) :
    A.IsFlexibleArnoldi (appendCol Z (stepFAZ V WL (Nat.succ_pos m)))
      (appendCol V (stepFAV A V WL (Nat.succ_pos m)))
      (extendRectHessenberg H (stepFAH A V WL (Nat.succ_pos m))) := by
  rcases Matrix.isFlexibleArnoldi_iff.mp hFA with ⟨hV, hH, hAZ⟩
  have hbreak' : ‖InnerProductSpace.mgsFinalRes ℝ
      (fun i : Fin (m + 1) ↦ WithLp.toLp 2 (V.col i))
      (A.toEuclideanLin (stepFAZ V WL (Nat.succ_pos m)))‖ ≠ 0 := by
    simpa only [stepFAH_last, stepFARes_def] using hbreak
  have hmgs := (mgs_orthogonal_step hV
    (A.toEuclideanLin (stepFAZ V WL (Nat.succ_pos m)))).2.2 hbreak'
  rw [Matrix.isFlexibleArnoldi_iff]
  refine ⟨hmgs.1, isRectUpperHessenberg_extendRectHessenberg hH _, ?_⟩
  ext i j
  cases j using Fin.lastCases with
  | last =>
    have hAz : (A * appendCol Z (stepFAZ V WL (Nat.succ_pos m))) i (Fin.last m) =
        (A.toEuclideanLin (stepFAZ V WL (Nat.succ_pos m))).ofLp i := by
      simp [Matrix.mul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct]
    have hVh : (appendCol V (stepFAV A V WL (Nat.succ_pos m)) *
        extendRectHessenberg H (stepFAH A V WL (Nat.succ_pos m))) i (Fin.last m) =
        ((appendCol V (stepFAV A V WL (Nat.succ_pos m))).toEuclideanLin
          (WithLp.toLp 2 (stepFAH A V WL (Nat.succ_pos m)))).ofLp i := by
      simp [Matrix.mul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct]
    have hVeq : stepFAV A V WL (Nat.succ_pos m) =
        ‖InnerProductSpace.mgsFinalRes ℝ (fun i : Fin (m + 1) ↦ WithLp.toLp 2 (V.col i))
          (A.toEuclideanLin (stepFAZ V WL (Nat.succ_pos m)))‖⁻¹ •
        InnerProductSpace.mgsFinalRes ℝ (fun i : Fin (m + 1) ↦ WithLp.toLp 2 (V.col i))
          (A.toEuclideanLin (stepFAZ V WL (Nat.succ_pos m))) := by
      simp [stepFAV_def, stepFARes_def]
    have hHeq : stepFAH A V WL (Nat.succ_pos m) =
        Fin.lastCases
          ‖InnerProductSpace.mgsFinalRes ℝ (fun i : Fin (m + 1) ↦ WithLp.toLp 2 (V.col i))
            (A.toEuclideanLin (stepFAZ V WL (Nat.succ_pos m)))‖
          (InnerProductSpace.mgsCoeff ℝ (fun i : Fin (m + 1) ↦ WithLp.toLp 2 (V.col i))
            (A.toEuclideanLin (stepFAZ V WL (Nat.succ_pos m)))) := by
      simp [stepFAH_def, stepFARes_def]
    rw [hAz, hVh, hVeq, hHeq]
    exact congr_fun (congr_arg WithLp.ofLp hmgs.2.1) i
  | cast j' =>
    have hl : (A * appendCol Z (stepFAZ V WL (Nat.succ_pos m))) i j'.castSucc =
        (A * Z) i j' := by
      simp [Matrix.mul_apply]
    have hr : (appendCol V (stepFAV A V WL (Nat.succ_pos m)) *
        extendRectHessenberg H (stepFAH A V WL (Nat.succ_pos m))) i j'.castSucc =
        (V * H) i j' := by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp [Matrix.mul_apply]
    rw [hl, hr, hAZ]

/-- Columnwise bridge to `Matrix.varPrecondBasis`: appending `stepFAZ V WL (Nat.succ_pos m)` to a
variable-preconditioned basis `varPrecondBasis B V` agrees with `varPrecondBasis` for the
extended preconditioner family whose trailing entry is `WL⁻¹`. -/
theorem appendCol_varPrecondBasis {m : ℕ} (B : Fin (m + 1) → Matrix n n ℝ)
    (V : Matrix n (Fin (m + 1)) ℝ) (vNext : EuclideanSpace ℝ n) (WL : Matrix n n ℝ)
    (hB : B (Fin.last m) = WL⁻¹) :
    appendCol (Matrix.varPrecondBasis (fun j : Fin m ↦ B j.castSucc) V)
        (stepFAZ V WL (Nat.succ_pos m)) =
      Matrix.varPrecondBasis B (appendCol V vNext) := by
  ext i j
  cases j using Fin.lastCases with
  | last =>
    simp [Matrix.varPrecondBasis_apply, stepFAZ_def, hB, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
    rfl
  | cast j' =>
    simp [Matrix.varPrecondBasis_apply]

/-- **Flexible Arnoldi lucky breakdown**: if the trailing subdiagonal entry of `h_k` vanishes
(`stepFAH A V WL hk (Fin.last k) = 0`), then `stepFARes A V WL hk = 0` and $A z_k$ already lies
in the column space $\mathrm{range}(V)$ with explicit expansion
$A z_k = V (h_{k,[0..k-1]})$. -/
theorem stepFA_lucky_breakdown {k : ℕ} (A : Matrix n n ℝ) (V : Matrix n (Fin k) ℝ)
    (WL : Matrix n n ℝ) (hk : 0 < k)
    (hzero : stepFAH A V WL hk (Fin.last k) = 0) :
    stepFARes A V WL hk = 0 ∧
      A.toEuclideanLin (stepFAZ V WL hk) =
        V.toEuclideanLin (WithLp.toLp 2 fun i ↦ stepFAH A V WL hk i.castSucc) ∧
      A.toEuclideanLin (stepFAZ V WL hk) ∈ LinearMap.range V.toEuclideanLin := by
  rw [stepFAH_last] at hzero
  have hres : stepFARes A V WL hk = 0 := norm_eq_zero.mp hzero
  have hlin : A.toEuclideanLin (stepFAZ V WL hk) =
      V.toEuclideanLin (WithLp.toLp 2 fun i ↦ stepFAH A V WL hk i.castSucc) := by
    rw [stepFA_toEuclideanLin_z, hres, add_zero]
  exact ⟨hres, hlin, ⟨WithLp.toLp 2 fun i ↦ stepFAH A V WL hk i.castSucc, hlin.symm⟩⟩

end FlexibleArnoldiStep

/-! ### 4. Flexible Golub–Kahan decompositions and constructive `stepFGK` -/

section FlexibleGolubKahan
variable {m n : Type*} [Fintype m] [Fintype n]

/-- A $k$-step **Flexible Golub–Kahan (FGK) decomposition** of $A \in \mathbb{R}^{m \times n}$:
orthonormal left basis $U_{k + 1} \in \mathbb{R}^{m \times (k + 1)}$, orthonormal right basis
$V_{k + 1} \in \mathbb{R}^{n \times (k + 1)}$, rectangular upper Hessenberg
$M_{k + 1} \in \mathbb{R}^{(k + 1) \times k}$, upper triangular
$S_{k + 1} \in \mathbb{R}^{(k + 1) \times (k + 1)}$, and search-direction matrix
$Z_k \in \mathbb{R}^{n \times k}$ satisfying $A Z_k = U_{k + 1} M_{k + 1}$ and
$A^{\top} U_{k + 1} = V_{k + 1} S_{k + 1}$. -/
def IsFlexibleGolubKahan (A : Matrix m n ℝ) {k : ℕ} (Z : Matrix n (Fin k) ℝ)
    (U : Matrix m (Fin (k + 1)) ℝ) (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (V : Matrix n (Fin (k + 1)) ℝ) (S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) : Prop :=
  U.IsUnitaryCols ∧ V.IsUnitaryCols ∧ M.IsRectUpperHessenberg ∧ S.IsUpperTriangular ∧
    A * Z = U * M ∧ Aᵀ * U = V * S

/-- Definitional expansion of `IsFlexibleGolubKahan`. -/
theorem isFlexibleGolubKahan_def (A : Matrix m n ℝ) {k : ℕ} (Z : Matrix n (Fin k) ℝ)
    (U : Matrix m (Fin (k + 1)) ℝ) (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (V : Matrix n (Fin (k + 1)) ℝ) (S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    IsFlexibleGolubKahan A Z U M V S ↔
      U.IsUnitaryCols ∧ V.IsUnitaryCols ∧ M.IsRectUpperHessenberg ∧ S.IsUpperTriangular ∧
        A * Z = U * M ∧ Aᵀ * U = V * S := by rfl

@[simp, grind =] theorem isFlexibleGolubKahan_iff {A : Matrix m n ℝ} {k : ℕ}
    {Z : Matrix n (Fin k) ℝ} {U : Matrix m (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
    {S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} :
    IsFlexibleGolubKahan A Z U M V S ↔
      U.IsUnitaryCols ∧ V.IsUnitaryCols ∧ M.IsRectUpperHessenberg ∧ S.IsUpperTriangular ∧
        A * Z = U * M ∧ Aᵀ * U = V * S := by rfl

/-- The **partial $k$-step Flexible Golub–Kahan invariant** matching the outer loop state before
the $(k + 1)$-th `step_FGK` invocation: $U_{k + 1} \in \mathbb{R}^{m \times (k + 1)}$ and
$V_k \in \mathbb{R}^{n \times k}$ have orthonormal columns, $M_{k + 1}$ is rectangular upper
Hessenberg, $S_k \in \mathbb{R}^{k \times k}$ is upper triangular, $A Z_k = U_{k + 1} M_{k + 1}$,
and $A^{\top} U_{k + 1,\mathrm{firstCols}} = V_k S_k$. -/
def IsPartialFlexibleGolubKahan (A : Matrix m n ℝ) {k : ℕ} (Z : Matrix n (Fin k) ℝ)
    (U : Matrix m (Fin (k + 1)) ℝ) (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (V : Matrix n (Fin k) ℝ) (S : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  U.IsUnitaryCols ∧ V.IsUnitaryCols ∧ M.IsRectUpperHessenberg ∧ S.IsUpperTriangular ∧
    A * Z = U * M ∧ Aᵀ * U.firstCols = V * S

/-- Definitional expansion of `IsPartialFlexibleGolubKahan`. -/
theorem isPartialFlexibleGolubKahan_def (A : Matrix m n ℝ) {k : ℕ} (Z : Matrix n (Fin k) ℝ)
    (U : Matrix m (Fin (k + 1)) ℝ) (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (V : Matrix n (Fin k) ℝ) (S : Matrix (Fin k) (Fin k) ℝ) :
    IsPartialFlexibleGolubKahan A Z U M V S ↔
      U.IsUnitaryCols ∧ V.IsUnitaryCols ∧ M.IsRectUpperHessenberg ∧ S.IsUpperTriangular ∧
        A * Z = U * M ∧ Aᵀ * U.firstCols = V * S := by rfl

@[simp, grind =] theorem isPartialFlexibleGolubKahan_iff {A : Matrix m n ℝ} {k : ℕ}
    {Z : Matrix n (Fin k) ℝ} {U : Matrix m (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {V : Matrix n (Fin k) ℝ}
    {S : Matrix (Fin k) (Fin k) ℝ} :
    IsPartialFlexibleGolubKahan A Z U M V S ↔
      U.IsUnitaryCols ∧ V.IsUnitaryCols ∧ M.IsRectUpperHessenberg ∧ S.IsUpperTriangular ∧
        A * Z = U * M ∧ Aᵀ * U.firstCols = V * S := by rfl

/-- Initial `0`-step partial Flexible Golub–Kahan state from any unit-norm vector `u₁ = r₀ / ‖r₀‖`
(`U₁ = initUnitCol r₀`). -/
theorem isPartialFlexibleGolubKahan_zero (A : Matrix m n ℝ) {r₀ : EuclideanSpace ℝ m}
    (hr₀ : r₀ ≠ 0) :
    IsPartialFlexibleGolubKahan A (0 : Matrix n (Fin 0) ℝ) (initUnitCol r₀)
      (0 : Matrix (Fin 1) (Fin 0) ℝ) (0 : Matrix n (Fin 0) ℝ) (0 : Matrix (Fin 0) (Fin 0) ℝ) := by
  refine ⟨isUnitaryCols_initUnitCol hr₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isUnitaryCols_iff]
    ext i
    exact Fin.elim0 i
  · rw [Matrix.isRectUpperHessenberg_iff]
    intro _ j
    exact Fin.elim0 j
  · intro i
    exact Fin.elim0 i
  · ext _ j
    exact Fin.elim0 j
  · ext _ j
    exact Fin.elim0 j

/-- Hessenberg compression identity for full FGK: $U^{\top} (A Z) = M$. -/
theorem IsFlexibleGolubKahan.transpose_U_mul_mul {A : Matrix m n ℝ} {k : ℕ}
    {Z : Matrix n (Fin k) ℝ} {U : Matrix m (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
    {S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (h : IsFlexibleGolubKahan A Z U M V S) :
    Uᵀ * (A * Z) = M := by
  rw [h.2.2.2.2.1, ← Matrix.mul_assoc]
  have hUU : Uᵀ * U = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp h.1
  rw [hUU, Matrix.one_mul]

/-- Triangular compression identity for full FGK: $V^{\top} (A^{\top} U) = S$. -/
theorem IsFlexibleGolubKahan.transpose_V_mul_mul {A : Matrix m n ℝ} {k : ℕ}
    {Z : Matrix n (Fin k) ℝ} {U : Matrix m (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
    {S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (h : IsFlexibleGolubKahan A Z U M V S) :
    Vᵀ * (Aᵀ * U) = S := by
  rw [h.2.2.2.2.2, ← Matrix.mul_assoc]
  have hVV : Vᵀ * V = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isUnitaryCols_iff.mp h.2.1
  rw [hVV, Matrix.one_mul]

/-- Hessenberg compression identity for partial FGK: $U^{\top} (A Z) = M$. -/
theorem IsPartialFlexibleGolubKahan.transpose_U_mul_mul {A : Matrix m n ℝ} {k : ℕ}
    {Z : Matrix n (Fin k) ℝ} {U : Matrix m (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {V : Matrix n (Fin k) ℝ}
    {S : Matrix (Fin k) (Fin k) ℝ}
    (h : IsPartialFlexibleGolubKahan A Z U M V S) :
    Uᵀ * (A * Z) = M := by
  rw [h.2.2.2.2.1, ← Matrix.mul_assoc]
  have hUU : Uᵀ * U = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp h.1
  rw [hUU, Matrix.one_mul]

/-- Triangular compression identity for partial FGK:
$V^{\top} (A^{\top} U_{\mathrm{first}}) = S$. -/
theorem IsPartialFlexibleGolubKahan.transpose_V_mul_mul {A : Matrix m n ℝ} {k : ℕ}
    {Z : Matrix n (Fin k) ℝ} {U : Matrix m (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {V : Matrix n (Fin k) ℝ}
    {S : Matrix (Fin k) (Fin k) ℝ}
    (h : IsPartialFlexibleGolubKahan A Z U M V S) :
    Vᵀ * (Aᵀ * U.firstCols) = S := by
  rw [h.2.2.2.2.2, ← Matrix.mul_assoc]
  have hVV : Vᵀ * V = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isUnitaryCols_iff.mp h.2.1
  rw [hVV, Matrix.one_mul]

/-- **Full-to-partial FGK restriction**: dropping the final column of $V_{k + 1}$ and final row
and column of $S_{k + 1}$ restricts `IsFlexibleGolubKahan` to `IsPartialFlexibleGolubKahan`. -/
theorem IsFlexibleGolubKahan.isPartialFlexibleGolubKahan {A : Matrix m n ℝ} {k : ℕ}
    {Z : Matrix n (Fin k) ℝ} {U : Matrix m (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
    {S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (h : IsFlexibleGolubKahan A Z U M V S) :
    IsPartialFlexibleGolubKahan A Z U M V.firstCols (S.submatrix Fin.castSucc Fin.castSucc) := by
  rcases h with ⟨hU, hV, hM, hS, hAZ, hAtU⟩
  refine ⟨hU, ?_, hM, fun _ _ hij ↦ hS (by simpa using hij), hAZ, ?_⟩
  · rw [Matrix.isUnitaryCols_iff] at hV ⊢
    ext r s
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun hV r.castSucc) s.castSucc
  · ext i j
    have hij := congr_fun (congr_fun hAtU i) j.castSucc
    have hleft : (Aᵀ * U.firstCols) i j = (Aᵀ * U) i j.castSucc := by
      simp [Matrix.mul_apply]
    rw [hleft, hij, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hS0 : S (Fin.last k) j.castSucc = 0 := hS (Fin.castSucc_lt_last j)
    have hlast : V i (Fin.last k) * S (Fin.last k) j.castSucc = 0 := by
      rw [hS0, mul_zero]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Matrix.firstCols_apply]

/-- **Leading-prefix closure for `IsFlexibleGolubKahan`**: for every $j \le k$, restricting
$(Z, U, M, V, S)$ to its first $j$ steps preserves `IsFlexibleGolubKahan`. -/
theorem IsFlexibleGolubKahan.prefix {A : Matrix m n ℝ} {j k : ℕ} (hjk : j ≤ k)
    {Z : Matrix n (Fin k) ℝ} {U : Matrix m (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
    {S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (h : IsFlexibleGolubKahan A Z U M V S) :
    IsFlexibleGolubKahan A (Z.submatrix id (Fin.castLE hjk))
      (U.submatrix id (Fin.castLE (Nat.succ_le_succ hjk)))
      (M.submatrix (Fin.castLE (Nat.succ_le_succ hjk)) (Fin.castLE hjk))
      (V.submatrix id (Fin.castLE (Nat.succ_le_succ hjk)))
      (S.submatrix (Fin.castLE (Nat.succ_le_succ hjk)) (Fin.castLE (Nat.succ_le_succ hjk))) := by
  rcases h with ⟨hU, hV, hM, hS, hAZ, hAtU⟩
  have hM' := Matrix.isRectUpperHessenberg_iff.mp hM
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isUnitaryCols_iff] at hU ⊢
    ext r s
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using
      congr_fun (congr_fun hU (Fin.castLE (Nat.succ_le_succ hjk) r))
        (Fin.castLE (Nat.succ_le_succ hjk) s)
  · rw [Matrix.isUnitaryCols_iff] at hV ⊢
    ext r s
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using
      congr_fun (congr_fun hV (Fin.castLE (Nat.succ_le_succ hjk) r))
        (Fin.castLE (Nat.succ_le_succ hjk) s)
  · rw [Matrix.isRectUpperHessenberg_iff]
    intro r c hrc
    exact hM' (Fin.castLE (Nat.succ_le_succ hjk) r) (Fin.castLE hjk c) (by simpa using hrc)
  · intro r c hrc
    exact hS (by simpa using hrc)
  · ext r c
    have hrc := congr_fun (congr_fun hAZ r) (Fin.castLE hjk c)
    have hl : (A * Z.submatrix id (Fin.castLE hjk)) r c = (A * Z) r (Fin.castLE hjk c) := by
      simp [Matrix.mul_apply]
    rw [hl, hrc, Matrix.mul_apply, Matrix.mul_apply]
    symm
    refine Finset.sum_of_injOn (Fin.castLE (Nat.succ_le_succ hjk))
      (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
      (fun _ _ ↦ Finset.mem_univ _) (fun l _ hl' ↦ ?_) (fun _ _ ↦ rfl)
    have hlt : j + 1 ≤ (l : ℕ) := by
      by_contra hnot
      push Not at hnot
      exact hl' ⟨⟨l.1, hnot⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [hM' l (Fin.castLE hjk c) (by simp; omega), mul_zero]
  · ext r c
    have hrc := congr_fun (congr_fun hAtU r) (Fin.castLE (Nat.succ_le_succ hjk) c)
    have hl : (Aᵀ * U.submatrix id (Fin.castLE (Nat.succ_le_succ hjk))) r c =
        (Aᵀ * U) r (Fin.castLE (Nat.succ_le_succ hjk) c) := by
      simp [Matrix.mul_apply]
    rw [hl, hrc, Matrix.mul_apply, Matrix.mul_apply]
    symm
    refine Finset.sum_of_injOn (Fin.castLE (Nat.succ_le_succ hjk))
      (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
      (fun _ _ ↦ Finset.mem_univ _) (fun l _ hl' ↦ ?_) (fun _ _ ↦ rfl)
    have hlt : j + 1 ≤ (l : ℕ) := by
      by_contra hnot
      push Not at hnot
      exact hl' ⟨⟨l.1, hnot⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hc : (Fin.castLE (Nat.succ_le_succ hjk) c) < l := by
      change (c : ℕ) < (l : ℕ)
      omega
    have hS0 : S l (Fin.castLE (Nat.succ_le_succ hjk) c) = 0 := hS hc
    rw [hS0, mul_zero]

/-- **Fixed-preconditioner reduction of FGK**: when the preconditioner is fixed
($Z_k = W_{\mathrm{pre}} V_k$ for $W_{\mathrm{pre}} = (W L)^{-1}$), a Golub–Kahan-type
decomposition for the right-preconditioned operator $A W_{\mathrm{pre}}$ with $S_{k + 1}$ upper
triangular and $A^{\top} U = V S$ gives `IsFlexibleGolubKahan A (W_pre * V.firstCols) U M V S`.
-/
theorem isFlexibleGolubKahan_of_fixedPrecond {A : Matrix m n ℝ}
    (W_pre : Matrix n n ℝ) {k : ℕ} {U : Matrix m (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
    {S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols)
    (hM : M.IsRectUpperHessenberg) (hS : S.IsUpperTriangular)
    (hAW : (A * W_pre) * V.firstCols = U * M) (hAtU : Aᵀ * U = V * S) :
    IsFlexibleGolubKahan A (W_pre * V.firstCols) U M V S :=
  ⟨hU, hV, hM, hS, by rwa [← Matrix.mul_assoc], hAtU⟩

/-- **Variable-preconditioned constructor** for `IsFlexibleGolubKahan`: when `Z` has columns
`B j *ᵥ V_{·, j}` (via `Matrix.varPrecondBasis`), the flexible Golub–Kahan relations hold iff
columnwise $A(B_j v_j) = U M_{\cdot, j}$ and $A^{\top} U = V S$. -/
theorem isFlexibleGolubKahan_of_varPrecond {A : Matrix n n ℝ} {k : ℕ}
    {B : Fin k → Matrix n n ℝ} {U : Matrix n (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
    {S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols)
    (hM : M.IsRectUpperHessenberg) (hS : S.IsUpperTriangular)
    (hcol : ∀ j : Fin k, A *ᵥ (B j *ᵥ fun r ↦ V r j.castSucc) = U *ᵥ fun r ↦ M r j)
    (hAtU : Aᵀ * U = V * S) :
    IsFlexibleGolubKahan A (Matrix.varPrecondBasis B V) U M V S := by
  refine ⟨hU, hV, hM, hS, ?_, hAtU⟩
  ext i j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.varPrecondBasis_apply] using
    congr_fun (hcol j) i

/-- **Fixed-preconditioner Golub–Kahan lower bidiagonalization bridge**: when `B_j = I_n` (`Z =
V.firstCols`), any $k$-step Golub–Kahan lower bidiagonalization `Matrix.IsGolubKahanBidiag` of
`A : Matrix (Fin m') (Fin n') ℝ` with unit continuation vector `uNext` induces
`IsPartialFlexibleGolubKahan` with $U_{k + 1} = [U_k, u_{\mathrm{next}}]$,
$M_{k + 1} = [L_k; \beta_{\mathrm{next}} e_{k - 1}^{\top}]$, and $S_k = L_k^{\top}$. -/
theorem isPartialFlexibleGolubKahan_of_isGolubKahanBidiag {m' n' k : ℕ}
    {A : Matrix (Fin m') (Fin n') ℝ} {r₀ : Fin m' → ℝ}
    {U : Matrix (Fin m') (Fin k) ℝ} {V : Matrix (Fin n') (Fin k) ℝ}
    {α : Fin k → ℝ} {β₁ : ℝ} {β : Fin (k - 1) → ℝ} {βNext : ℝ} {uNext : Fin m' → ℝ}
    (hGK : A.IsGolubKahanBidiag r₀ U V α β₁ β βNext uNext) (huNext : ‖WithLp.toLp 2 uNext‖ = 1) :
    let uVec : EuclideanSpace ℝ (Fin m') := WithLp.toLp 2 uNext
    let Uext : Matrix (Fin m') (Fin (k + 1)) ℝ := appendCol U uVec
    let Mext : Matrix (Fin (k + 1)) (Fin k) ℝ := Matrix.of fun i j ↦
      Fin.lastCases (if (j : ℕ) + 1 = k then βNext else 0) (fun r ↦ Matrix.lowerBidiag α β r j) i
    IsPartialFlexibleGolubKahan A V Uext Mext V (Matrix.lowerBidiag α β)ᵀ := by
  intro uVec Uext Mext
  have hU_unit : U.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hGK.transpose_U_mul_self
  have hV_unit : V.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hGK.transpose_V_mul_self
  have hUext_unit : Uext.IsUnitaryCols := by
    refine (isUnitaryCols_appendCol_iff U uVec).mpr ⟨hU_unit, fun j ↦ ?_, huNext⟩
    have hj := congr_fun hGK.transpose_U_mulVec_uNext j
    simpa [uVec, Matrix.mulVec, dotProduct] using hj
  have hMext_hess : Mext.IsRectUpperHessenberg := by
    rw [Matrix.isRectUpperHessenberg_iff]
    intro i j hij
    cases i using Fin.lastCases with
    | last =>
      have hne : (j : ℕ) + 1 ≠ k := by simp at hij; omega
      simp [Mext, hne]
    | cast i' =>
      simp only [Mext, Matrix.of_apply, Fin.lastCases_castSucc]
      exact Matrix.lowerBidiag_apply_ne α β ⟨by simp at hij; omega, by simp at hij; omega⟩
  have hStri : ((Matrix.lowerBidiag α β)ᵀ).IsUpperTriangular := by
    intro i j hij
    rw [Matrix.transpose_apply]
    have hlt : (j : ℕ) < (i : ℕ) := hij
    exact Matrix.lowerBidiag_apply_ne α β ⟨by omega, by omega⟩
  refine ⟨hUext_unit, hV_unit, hMext_hess, hStri, ?_, ?_⟩
  · ext i j
    have hAV := Matrix.ext_iff.mpr hGK.mul_V_eq i j
    rw [hAV]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [Uext, Mext, Matrix.add_apply, Matrix.mul_apply, appendCol_apply_castSucc,
      appendCol_apply_last, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
    congr 1
    split_ifs with hk0 hj
    · have hj' : j = ⟨k - 1, Nat.sub_one_lt_of_lt hk0⟩ := Fin.ext (by
        change (j : ℕ) = k - 1
        omega)
      simp [Matrix.vecMulVec_apply, hj', uVec, mul_comm]
    · have hjne : j ≠ ⟨k - 1, Nat.sub_one_lt_of_lt hk0⟩ := fun h ↦ by
        have hv : (j : ℕ) = k - 1 := congrArg Fin.val h
        exact hj (by omega)
      simp [Matrix.vecMulVec_apply, hjne]
    · omega
    · simp
  · rw [firstCols_appendCol]
    exact hGK.transpose_A_mul_U

/-- Extending a partial $k$-step FGK decomposition by one Modified Gram–Schmidt orthogonalization of
$A^{\top} u_{k + 1}$ against $V_k$ produces a full `IsFlexibleGolubKahan` decomposition whenever
the trailing norm $\|w_{\mathrm{res}}\|_2 \ne 0$. -/
theorem IsPartialFlexibleGolubKahan.isFlexibleGolubKahan_of_step [DecidableEq m]
    {A : Matrix m n ℝ} {k : ℕ} {Z : Matrix n (Fin k) ℝ} {U : Matrix m (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {V : Matrix n (Fin k) ℝ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hP : IsPartialFlexibleGolubKahan A Z U M V S)
    (hbreak :
      ‖InnerProductSpace.mgsFinalRes ℝ (fun i : Fin k ↦ WithLp.toLp 2 (V.col i))
        (Aᵀ.toEuclideanLin (WithLp.toLp 2 (U.col (Fin.last k))))‖ ≠ 0) :
    let vCol : Fin k → EuclideanSpace ℝ n := fun i ↦ WithLp.toLp 2 (V.col i)
    let w := Aᵀ.toEuclideanLin (WithLp.toLp 2 (U.col (Fin.last k)))
    let wRes := InnerProductSpace.mgsFinalRes ℝ vCol w
    let sCol : Fin (k + 1) → ℝ := Fin.lastCases ‖wRes‖ (InnerProductSpace.mgsCoeff ℝ vCol w)
    let vNext : EuclideanSpace ℝ n := ‖wRes‖⁻¹ • wRes
    IsFlexibleGolubKahan A Z U M (appendCol V vNext) (extendUpperTriangular S sCol) := by
  intro vCol w wRes sCol vNext
  rcases hP with ⟨hU, hV, hM, hS, hAZ, hAtU⟩
  have hmgs := (mgs_orthogonal_step hV w).2.2 hbreak
  refine ⟨hU, hmgs.1, hM, isUpperTriangular_extendUpperTriangular hS sCol, hAZ, ?_⟩
  ext i j
  cases j using Fin.lastCases with
  | last =>
    have hAw : (Aᵀ * U) i (Fin.last k) = w.ofLp i := by
      simp [w, Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hVs : (appendCol V vNext * extendUpperTriangular S sCol) i (Fin.last k) =
        ((appendCol V vNext).toEuclideanLin (WithLp.toLp 2 sCol)).ofLp i := by
      simp [Matrix.mul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct]
    rw [hAw, hVs]
    exact congr_fun (congr_arg WithLp.ofLp hmgs.2.1) i
  | cast j' =>
    have hleft : (Aᵀ * U) i j'.castSucc = (Aᵀ * U.firstCols) i j' := by
      simp [Matrix.mul_apply]
    have hright : (appendCol V vNext * extendUpperTriangular S sCol) i j'.castSucc =
        (V * S) i j' := by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp [Matrix.mul_apply]
    rw [hleft, hright, hAtU]

section StepFGK
variable [DecidableEq m] [DecidableEq n]

/-- Residual $w_{\mathrm{res}}$ after Modified Gram–Schmidt orthogonalization of
$w = A^{\top} u_k$ against the $k - 1$ columns of $V_{k - 1}$ in `stepFGK`. -/
noncomputable def stepFGKWRes {k : ℕ} (A : Matrix m n ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin k) ℝ) : EuclideanSpace ℝ n :=
  InnerProductSpace.mgsFinalRes ℝ (fun i : Fin k ↦ WithLp.toLp 2 (V.col i))
    (Aᵀ.toEuclideanLin (WithLp.toLp 2 (U.col (Fin.last k))))

omit [DecidableEq n] in
/-- Definitional expansion of `stepFGKWRes`. -/
theorem stepFGKWRes_def {k : ℕ} (A : Matrix m n ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin k) ℝ) :
    stepFGKWRes A U V =
      InnerProductSpace.mgsFinalRes ℝ (fun i : Fin k ↦ WithLp.toLp 2 (V.col i))
        (Aᵀ.toEuclideanLin (WithLp.toLp 2 (U.col (Fin.last k)))) := by rfl

/-- Upper-triangular column $s_k \in \mathbb{R}^{k + 1}$ produced by the right-basis MGS pass of
`stepFGK`. -/
noncomputable def stepFGKS {k : ℕ} (A : Matrix m n ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin k) ℝ) : Fin (k + 1) → ℝ :=
  Fin.lastCases ‖stepFGKWRes A U V‖
    (InnerProductSpace.mgsCoeff ℝ (fun i : Fin k ↦ WithLp.toLp 2 (V.col i))
      (Aᵀ.toEuclideanLin (WithLp.toLp 2 (U.col (Fin.last k)))))

omit [DecidableEq n] in
/-- Definitional expansion of `stepFGKS`. -/
theorem stepFGKS_def {k : ℕ} (A : Matrix m n ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin k) ℝ) :
    stepFGKS A U V =
      Fin.lastCases ‖stepFGKWRes A U V‖
        (InnerProductSpace.mgsCoeff ℝ (fun i : Fin k ↦ WithLp.toLp 2 (V.col i))
          (Aᵀ.toEuclideanLin (WithLp.toLp 2 (U.col (Fin.last k))))) := by rfl

omit [DecidableEq n] in
@[simp, grind =] theorem stepFGKS_castSucc {k : ℕ} (A : Matrix m n ℝ)
    (U : Matrix m (Fin (k + 1)) ℝ) (V : Matrix n (Fin k) ℝ) (i : Fin k) :
    stepFGKS A U V i.castSucc =
      InnerProductSpace.mgsCoeff ℝ (fun j : Fin k ↦ WithLp.toLp 2 (V.col j))
        (Aᵀ.toEuclideanLin (WithLp.toLp 2 (U.col (Fin.last k)))) i := by
  simp [stepFGKS_def]

omit [DecidableEq n] in
@[simp, grind =] theorem stepFGKS_last {k : ℕ} (A : Matrix m n ℝ)
    (U : Matrix m (Fin (k + 1)) ℝ) (V : Matrix n (Fin k) ℝ) :
    stepFGKS A U V (Fin.last k) = ‖stepFGKWRes A U V‖ := by
  simp [stepFGKS_def]

/-- Next right basis vector $v_k = [s_k]_k^{-1} w_{\mathrm{res}}$ produced by `stepFGK`. -/
noncomputable def stepFGKV {k : ℕ} (A : Matrix m n ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin k) ℝ) : EuclideanSpace ℝ n :=
  ‖stepFGKWRes A U V‖⁻¹ • stepFGKWRes A U V

omit [DecidableEq n] in
/-- Definitional expansion of `stepFGKV`. -/
theorem stepFGKV_def {k : ℕ} (A : Matrix m n ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin k) ℝ) :
    stepFGKV A U V = ‖stepFGKWRes A U V‖⁻¹ • stepFGKWRes A U V := by rfl

/-- Priorconditioned search direction $z_k = (W_k L)^{-1} v_k$ produced by `stepFGK`. -/
noncomputable def stepFGKZ {k : ℕ} (A : Matrix m n ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin k) ℝ) (WL : Matrix n n ℝ) : EuclideanSpace ℝ n :=
  WL⁻¹.toEuclideanLin (stepFGKV A U V)

/-- Definitional expansion of `stepFGKZ`. -/
theorem stepFGKZ_def {k : ℕ} (A : Matrix m n ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin k) ℝ) (WL : Matrix n n ℝ) :
    stepFGKZ A U V WL = WL⁻¹.toEuclideanLin (stepFGKV A U V) := by rfl

/-- Residual $q_{\mathrm{res}}$ after Modified Gram–Schmidt orthogonalization of $q = A z_k$
against the $k$ columns of $U_k$ in `stepFGK`. -/
noncomputable def stepFGKQRes {k : ℕ} (A : Matrix m n ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin k) ℝ) (WL : Matrix n n ℝ) : EuclideanSpace ℝ m :=
  InnerProductSpace.mgsFinalRes ℝ (fun i : Fin (k + 1) ↦ WithLp.toLp 2 (U.col i))
    (A.toEuclideanLin (stepFGKZ A U V WL))

/-- Definitional expansion of `stepFGKQRes`. -/
theorem stepFGKQRes_def {k : ℕ} (A : Matrix m n ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin k) ℝ) (WL : Matrix n n ℝ) :
    stepFGKQRes A U V WL =
      InnerProductSpace.mgsFinalRes ℝ (fun i : Fin (k + 1) ↦ WithLp.toLp 2 (U.col i))
        (A.toEuclideanLin (stepFGKZ A U V WL)) := by rfl

/-- Hessenberg column $m_k \in \mathbb{R}^{k + 2}$ produced by the left-basis MGS pass of
`stepFGK`. -/
noncomputable def stepFGKM {k : ℕ} (A : Matrix m n ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin k) ℝ) (WL : Matrix n n ℝ) : Fin (k + 2) → ℝ :=
  Fin.lastCases ‖stepFGKQRes A U V WL‖
    (InnerProductSpace.mgsCoeff ℝ (fun i : Fin (k + 1) ↦ WithLp.toLp 2 (U.col i))
      (A.toEuclideanLin (stepFGKZ A U V WL)))

/-- Definitional expansion of `stepFGKM`. -/
theorem stepFGKM_def {k : ℕ} (A : Matrix m n ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin k) ℝ) (WL : Matrix n n ℝ) :
    stepFGKM A U V WL =
      Fin.lastCases ‖stepFGKQRes A U V WL‖
        (InnerProductSpace.mgsCoeff ℝ (fun i : Fin (k + 1) ↦ WithLp.toLp 2 (U.col i))
          (A.toEuclideanLin (stepFGKZ A U V WL))) := by rfl

@[simp, grind =] theorem stepFGKM_castSucc {k : ℕ} (A : Matrix m n ℝ)
    (U : Matrix m (Fin (k + 1)) ℝ) (V : Matrix n (Fin k) ℝ) (WL : Matrix n n ℝ)
    (i : Fin (k + 1)) :
    stepFGKM A U V WL i.castSucc =
      InnerProductSpace.mgsCoeff ℝ (fun j : Fin (k + 1) ↦ WithLp.toLp 2 (U.col j))
        (A.toEuclideanLin (stepFGKZ A U V WL)) i := by
  simp [stepFGKM_def]

@[simp, grind =] theorem stepFGKM_last {k : ℕ} (A : Matrix m n ℝ)
    (U : Matrix m (Fin (k + 1)) ℝ) (V : Matrix n (Fin k) ℝ) (WL : Matrix n n ℝ) :
    stepFGKM A U V WL (Fin.last (k + 1)) = ‖stepFGKQRes A U V WL‖ := by
  simp [stepFGKM_def]

/-- Next left basis vector $u_{k + 1} = [m_k]_{k + 1}^{-1} q_{\mathrm{res}}$ produced by
`stepFGK`. -/
noncomputable def stepFGKU {k : ℕ} (A : Matrix m n ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin k) ℝ) (WL : Matrix n n ℝ) : EuclideanSpace ℝ m :=
  ‖stepFGKQRes A U V WL‖⁻¹ • stepFGKQRes A U V WL

/-- Definitional expansion of `stepFGKU`. -/
theorem stepFGKU_def {k : ℕ} (A : Matrix m n ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin k) ℝ) (WL : Matrix n n ℝ) :
    stepFGKU A U V WL = ‖stepFGKQRes A U V WL‖⁻¹ • stepFGKQRes A U V WL := by rfl

/-- Full output $(z_k, s_k, v_k, m_k, u_{k + 1})$ of one step of `stepFGK`. -/
noncomputable def stepFGK {k : ℕ} (A : Matrix m n ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin k) ℝ) (WL : Matrix n n ℝ) :
    EuclideanSpace ℝ n × (Fin (k + 1) → ℝ) × EuclideanSpace ℝ n ×
      (Fin (k + 2) → ℝ) × EuclideanSpace ℝ m :=
  (stepFGKZ A U V WL, stepFGKS A U V, stepFGKV A U V, stepFGKM A U V WL, stepFGKU A U V WL)

/-- Definitional expansion of `stepFGK`. -/
theorem stepFGK_def {k : ℕ} (A : Matrix m n ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
    (V : Matrix n (Fin k) ℝ) (WL : Matrix n n ℝ) :
    stepFGK A U V WL =
      (stepFGKZ A U V WL, stepFGKS A U V, stepFGKV A U V, stepFGKM A U V WL,
        stepFGKU A U V WL) := by rfl

/-- **Flexible Golub–Kahan step (`stepFGK`) soundness**: if `(Z, U, M, V, S)` satisfies
`IsPartialFlexibleGolubKahan` at step $k$ and neither breakdown condition occurs, then
appending `(z_k, s_k, v_k, m_k, u_{k + 1})` yields `IsPartialFlexibleGolubKahan` at step $k + 1$.
-/
theorem isPartialFlexibleGolubKahan_stepFGK {A : Matrix m n ℝ} {k : ℕ}
    {Z : Matrix n (Fin k) ℝ} {U : Matrix m (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {V : Matrix n (Fin k) ℝ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hP : IsPartialFlexibleGolubKahan A Z U M V S)
    (WL : Matrix n n ℝ)
    (hSbreak : stepFGKS A U V (Fin.last k) ≠ 0)
    (hMbreak : stepFGKM A U V WL (Fin.last (k + 1)) ≠ 0) :
    IsPartialFlexibleGolubKahan A (appendCol Z (stepFGKZ A U V WL))
      (appendCol U (stepFGKU A U V WL)) (extendRectHessenberg M (stepFGKM A U V WL))
      (appendCol V (stepFGKV A U V)) (extendUpperTriangular S (stepFGKS A U V)) := by
  have hSbreak' :
      ‖InnerProductSpace.mgsFinalRes ℝ (fun i : Fin k ↦ WithLp.toLp 2 (V.col i))
        (Aᵀ.toEuclideanLin (WithLp.toLp 2 (U.col (Fin.last k))))‖ ≠ 0 := by
    simpa only [stepFGKS_last, stepFGKWRes_def] using hSbreak
  have hFull := hP.isFlexibleGolubKahan_of_step hSbreak'
  rcases hFull with ⟨hU, hVext, hM, hSext, hAZ, hAtU⟩
  have hMbreak' :
      ‖InnerProductSpace.mgsFinalRes ℝ (fun i : Fin (k + 1) ↦ WithLp.toLp 2 (U.col i))
        (A.toEuclideanLin (stepFGKZ A U V WL))‖ ≠ 0 := by
    simpa only [stepFGKM_last, stepFGKQRes_def] using hMbreak
  have hmgs := (mgs_orthogonal_step hU (A.toEuclideanLin (stepFGKZ A U V WL))).2.2 hMbreak'
  have hVeq : stepFGKV A U V =
      ‖InnerProductSpace.mgsFinalRes ℝ (fun i : Fin k ↦ WithLp.toLp 2 (V.col i))
        (Aᵀ.toEuclideanLin (WithLp.toLp 2 (U.col (Fin.last k))))‖⁻¹ •
      InnerProductSpace.mgsFinalRes ℝ (fun i : Fin k ↦ WithLp.toLp 2 (V.col i))
        (Aᵀ.toEuclideanLin (WithLp.toLp 2 (U.col (Fin.last k)))) := by
    simp [stepFGKV_def, stepFGKWRes_def]
  have hSeq : stepFGKS A U V =
      Fin.lastCases
        ‖InnerProductSpace.mgsFinalRes ℝ (fun i : Fin k ↦ WithLp.toLp 2 (V.col i))
          (Aᵀ.toEuclideanLin (WithLp.toLp 2 (U.col (Fin.last k))))‖
        (InnerProductSpace.mgsCoeff ℝ (fun i : Fin k ↦ WithLp.toLp 2 (V.col i))
          (Aᵀ.toEuclideanLin (WithLp.toLp 2 (U.col (Fin.last k))))) := by
    simp [stepFGKS_def, stepFGKWRes_def]
  have hUeq : stepFGKU A U V WL =
      ‖InnerProductSpace.mgsFinalRes ℝ (fun i : Fin (k + 1) ↦ WithLp.toLp 2 (U.col i))
        (A.toEuclideanLin (stepFGKZ A U V WL))‖⁻¹ •
      InnerProductSpace.mgsFinalRes ℝ (fun i : Fin (k + 1) ↦ WithLp.toLp 2 (U.col i))
        (A.toEuclideanLin (stepFGKZ A U V WL)) := by
    simp [stepFGKU_def, stepFGKQRes_def]
  have hMeq : stepFGKM A U V WL =
      Fin.lastCases
        ‖InnerProductSpace.mgsFinalRes ℝ (fun i : Fin (k + 1) ↦ WithLp.toLp 2 (U.col i))
          (A.toEuclideanLin (stepFGKZ A U V WL))‖
        (InnerProductSpace.mgsCoeff ℝ (fun i : Fin (k + 1) ↦ WithLp.toLp 2 (U.col i))
          (A.toEuclideanLin (stepFGKZ A U V WL))) := by
    simp [stepFGKM_def, stepFGKQRes_def]
  refine ⟨?_, ?_, isRectUpperHessenberg_extendRectHessenberg hM _, ?_, ?_, ?_⟩
  · simpa only [← hUeq] using hmgs.1
  · simpa only [← hVeq] using hVext
  · simpa only [← hSeq] using hSext
  · ext i j
    cases j using Fin.lastCases with
    | last =>
      have hAz : (A * appendCol Z (stepFGKZ A U V WL)) i (Fin.last k) =
          (A.toEuclideanLin (stepFGKZ A U V WL)).ofLp i := by
        simp [Matrix.mul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct]
      have hUm : (appendCol U (stepFGKU A U V WL) *
          extendRectHessenberg M (stepFGKM A U V WL)) i (Fin.last k) =
          ((appendCol U (stepFGKU A U V WL)).toEuclideanLin
            (WithLp.toLp 2 (stepFGKM A U V WL))).ofLp i := by
        simp [Matrix.mul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct]
      rw [hAz, hUm, hUeq, hMeq]
      exact congr_fun (congr_arg WithLp.ofLp hmgs.2.1) i
    | cast j' =>
      have hl : (A * appendCol Z (stepFGKZ A U V WL)) i j'.castSucc = (A * Z) i j' := by
        simp [Matrix.mul_apply]
      have hr : (appendCol U (stepFGKU A U V WL) *
          extendRectHessenberg M (stepFGKM A U V WL)) i j'.castSucc = (U * M) i j' := by
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        simp [Matrix.mul_apply]
      rw [hl, hr, hAZ]
  · rw [firstCols_appendCol]
    simpa only [← hVeq, ← hSeq] using hAtU

end StepFGK

/-- **Concrete nontrivial positive and negative separation witnesses** for `IsFlexibleGolubKahan`
on $3 \times 3$ matrices with genuinely varying preconditioners $B_0 \ne B_1$. -/
theorem exists_isFlexibleGolubKahan_and_not_fin_three :
    (∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
        (U : Matrix (Fin 3) (Fin 3) ℝ) (M : Matrix (Fin 3) (Fin 2) ℝ)
        (V : Matrix (Fin 3) (Fin 3) ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ),
        B 0 ≠ B 1 ∧
        IsFlexibleGolubKahan A (Matrix.varPrecondBasis B V) U M V S) ∧
      (∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (Z : Matrix (Fin 3) (Fin 2) ℝ)
        (U : Matrix (Fin 3) (Fin 3) ℝ) (M : Matrix (Fin 3) (Fin 2) ℝ)
        (V : Matrix (Fin 3) (Fin 3) ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ),
        ¬ IsFlexibleGolubKahan A Z U M V S) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then 1 else 0
  let B0 : Matrix (Fin 3) (Fin 3) ℝ := 1
  let B1 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, (2 : ℝ), 1]
  let B : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun j ↦ if j = 0 then B0 else B1
  let U : Matrix (Fin 3) (Fin 3) ℝ := 1
  let V : Matrix (Fin 3) (Fin 3) ℝ := 1
  let M : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 0
  let S : Matrix (Fin 3) (Fin 3) ℝ := Aᵀ
  have hBne : B 0 ≠ B 1 := fun h ↦ by
    have h11 := congr_fun (congr_fun h 1) 1
    simp [B, B0, B1] at h11
  have hFGK : IsFlexibleGolubKahan A (Matrix.varPrecondBasis B V) U M V S := by
    refine isFlexibleGolubKahan_of_varPrecond Matrix.isUnitaryCols_one Matrix.isUnitaryCols_one
      ?_ ?_ ?_ ?_
    · rw [Matrix.isRectUpperHessenberg_iff]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [M]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [S, A, Function.swap]
    · intro j
      ext i
      fin_cases j <;> fin_cases i <;>
        simp [A, B, B0, B1, U, V, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [S, U, V]
  refine ⟨⟨A, B, U, M, V, S, hBne, hFGK⟩,
    ⟨1, 0, 1, Matrix.of (fun _ _ ↦ (1 : ℝ)), 1, 1, fun h ↦ ?_⟩⟩
  have h00 := congr_fun (congr_fun h.2.2.2.2.1 0) 0
  simp at h00

end FlexibleGolubKahan

end Papers.arxiv_2502_02303
