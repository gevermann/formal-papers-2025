module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajasekhar Anguluri, Abdullah Al Maruf,
   "Mode Participation and Inter-Area-Observability Blocking Controllers for Power Networks",
   arXiv:2504.04023 (v1), https://arxiv.org/abs/2504.04023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Control.ModalAnalysis
public import PaperLib.Optimization.Control.EigenstructureAssignment
public import PaperLib.Optimization.Control.QuotientTransversality
public import Papers.arxiv_2504_04023.SmallSignalDAE
public import Papers.arxiv_2504_04023.ModalObservability

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Surgical Eigenstructure Assignment for Mode-Participation Blocking

Formalizes the participation-blocking full-state feedback controller (`Algorithm 1`, Section III
and Subsection IV.A) and left-eigenvector spillover observation (`main.tex` line 498) from
`arXiv:2504.04023v1` under standard Lean axioms.

## Main declarations

- **Rosenbrock pencil & Step 2 kernel basis**: `assignabilityPencil`,
  `assignabilityPencil_mul_fromRows_eq_zero_iff`,
  `exists_assignabilityPencil_kernel_basis_of_isControllable`.
- **Surgical modal/input matrices & gains**: `surgicalRightModal`, `surgicalInputMatrix`,
  `surgicalComplexGain`, `surgicalRealGain`.
- **Algorithm 1 participation blocking, redistribution & spillover**: `rowSelectSubmatrix`,
  `alg1AssignedEigenvector`, `alg1AssignedInput`, `alg1BlockedSubspace`,
  `alg1_closedLoop_eigenstructure`, `alg1_blocks_participation`,
  `alg1_participation_redistribution`, `alg1_plant_participation_blocking`,
  `alg1_leftModal_col_eq_iff`.
- **Nullspace bounds, quotient transversality & controllable witness**:
  `alg1_exists_nonzero_null_vec`, `alg1_two_le_finrank_ker_rowSelect`,
  `alg1_exists_nonzero_null_eigenvector`, `alg1_exists_gain_of_transverse`,
  `alg1_det_eq_zero_of_le_unperturbedSpan`, `witness_alg1_participation_blocking`.

## Source correspondence

Formalizes Section III (`\label{sec: problem setup1}`), Subsection IV.A (`Algorithm 1`, Steps 1–6,
`\eqref{eq4}`, `\eqref{eq2}`, `\eqref{eq1}`, `\eqref{eq5}`, `\eqref{eq3a}`), and Section V.A
(`main.tex` line 498) of `main.tex` (`arXiv:2504.04023v1`).
-/

public section

namespace Papers.arxiv_2504_04023

open Matrix

/-! ### 1. Rosenbrock Assignability Pencil and Surgical Gain Definitions -/

section SurgicalDefinitions

/-- Complex Rosenbrock assignability pencil $[A - \lambda I_n \;\; B]$ at $\lambda \in \mathbb{C}$.
-/
def assignabilityPencil {n q : Type*} [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (lam : ℂ) : Matrix n (n ⊕ q) ℂ :=
  Matrix.ctrlPencil (A.map Complex.ofReal) (B.map Complex.ofReal) lam

/-- Definitional unfolding lemma for `assignabilityPencil`. -/
theorem assignabilityPencil_def {n q : Type*} [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (lam : ℂ) :
    assignabilityPencil A B lam =
      Matrix.ctrlPencil (A.map Complex.ofReal) (B.map Complex.ofReal) lam := by rfl

/-- Left-block entry evaluation of `assignabilityPencil`. -/
@[simp, grind =]
theorem assignabilityPencil_apply_inl {n q : Type*} [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (lam : ℂ) (r c : n) :
    assignabilityPencil A B lam r (Sum.inl c) =
      (A.map Complex.ofReal - lam • (1 : Matrix n n ℂ)) r c := by
  rw [assignabilityPencil_def, Matrix.ctrlPencil_apply_inl]

/-- Right-block entry evaluation of `assignabilityPencil`. -/
@[simp, grind =]
theorem assignabilityPencil_apply_inr {n q : Type*} [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (lam : ℂ) (r : n) (c : q) :
    assignabilityPencil A B lam r (Sum.inr c) = (B r c : ℂ) := by
  rw [assignabilityPencil_def, Matrix.ctrlPencil_apply_inr]; rfl

/-- Action of `assignabilityPencil A B lam` on a partitioned vector `Sum.elim v z`. -/
@[simp, grind =]
theorem assignabilityPencil_mulVec_elim {n q : Type*} [Fintype n] [Fintype q] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (lam : ℂ) (v : n → ℂ) (z : q → ℂ) :
    assignabilityPencil A B lam *ᵥ Sum.elim v z =
      (A.map Complex.ofReal - lam • 1) *ᵥ v + (B.map Complex.ofReal) *ᵥ z := by
  rw [assignabilityPencil_def, Matrix.ctrlPencil_mulVec_elim]

/-- Block-matrix nullspace equation `[A - λ Iₙ  B] [N₁; N₂] = 0` in separated block form. -/
theorem assignabilityPencil_mul_fromRows_eq_zero_iff {n q r : Type*}
    [Fintype n] [Fintype q] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (lam : ℂ)
    (N₁ : Matrix n r ℂ) (N₂ : Matrix q r ℂ) :
    assignabilityPencil A B lam * Matrix.fromRows N₁ N₂ = 0 ↔
      (A.map Complex.ofReal - lam • 1) * N₁ + (B.map Complex.ofReal) * N₂ = 0 := by
  rw [assignabilityPencil_def, Matrix.ctrlPencil_def, Matrix.fromCols_mul_fromRows]

/-- Step 2 kernel synthesis from controllability: under `Matrix.IsControllable A B`,
`assignabilityPencil A B lam` has full row rank `Fintype.card n` and admits a partitioned kernel
basis `(N₁, N₂)` spanning `LinearMap.ker (assignabilityPencil A B lam).mulVecLin`. -/
theorem exists_assignabilityPencil_kernel_basis_of_isControllable {n q : Type*}
    [Fintype n] [Fintype q] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (hctrl : Matrix.IsControllable A B) (lam : ℂ) :
    (assignabilityPencil A B lam).rank = Fintype.card n ∧
      ∃ (N₁ : Matrix n q ℂ) (N₂ : Matrix q q ℂ),
        LinearIndependent ℂ (Matrix.fromRows N₁ N₂).col ∧
        Submodule.span ℂ (Set.range (Matrix.fromRows N₁ N₂).col) =
          LinearMap.ker (assignabilityPencil A B lam).mulVecLin ∧
        (A.map Complex.ofReal - lam • 1) * N₁ + (B.map Complex.ofReal) * N₂ = 0 := by
  have hrank : (assignabilityPencil A B lam).rank = Fintype.card n := by
    rw [assignabilityPencil_def]; exact Matrix.rank_ctrlPencil_eq_card_of_isControllable hctrl lam
  refine ⟨hrank, ?_⟩
  have hrank' : (Matrix.ctrlPencil (A.map Complex.ofReal) (B.map Complex.ofReal) lam).rank =
      Fintype.card n := by rwa [← assignabilityPencil_def]
  obtain ⟨N, hli, hspan, hker⟩ :=
    Matrix.exists_ctrlPencil_kernel_basis (A.map Complex.ofReal) (B.map Complex.ofReal) lam hrank'
  have hN : Matrix.fromRows (N.submatrix Sum.inl id) (N.submatrix Sum.inr id) = N :=
    Matrix.fromRows_toRows N
  refine ⟨N.submatrix Sum.inl id, N.submatrix Sum.inr id, ?_, ?_, hker⟩
  · rwa [hN]
  · rwa [hN, assignabilityPencil_def]

/-- Surgical right modal matrix $\hat{V}$ replacing columns `i` and `j` with `v_hat` and
`star v_hat`. -/
def surgicalRightModal {n : Type*} [DecidableEq n]
    (V : Matrix n n ℂ) (i j : n) (v_hat : n → ℂ) : Matrix n n ℂ :=
  Matrix.replacePairCols V i j v_hat (star v_hat)

/-- Definitional unfolding lemma for `surgicalRightModal`. -/
theorem surgicalRightModal_def {n : Type*} [DecidableEq n]
    (V : Matrix n n ℂ) (i j : n) (v_hat : n → ℂ) :
    surgicalRightModal V i j v_hat = Matrix.replacePairCols V i j v_hat (star v_hat) := by rfl

/-- Entrywise evaluation of `surgicalRightModal`. -/
@[simp, grind =]
theorem surgicalRightModal_apply {n : Type*} [DecidableEq n]
    (V : Matrix n n ℂ) (i j : n) (v_hat : n → ℂ) (r c : n) :
    surgicalRightModal V i j v_hat r c =
      if c = i then v_hat r else if c = j then star (v_hat r) else V r c := by
  rw [surgicalRightModal_def, Matrix.replacePairCols_apply]; rfl

/-- Column `i` of `surgicalRightModal V i j v_hat` equals `v_hat`. -/
@[simp, grind =]
theorem surgicalRightModal_col_left {n : Type*} [DecidableEq n]
    (V : Matrix n n ℂ) (i j : n) (v_hat : n → ℂ) :
    (surgicalRightModal V i j v_hat).col i = v_hat := by
  rw [surgicalRightModal_def, Matrix.replacePairCols_col_left]

/-- Column `j` of `surgicalRightModal V i j v_hat` equals `star v_hat` when `i ≠ j`. -/
@[simp, grind =]
theorem surgicalRightModal_col_right {n : Type*} [DecidableEq n]
    (V : Matrix n n ℂ) {i j : n} (hij : i ≠ j) (v_hat : n → ℂ) :
    (surgicalRightModal V i j v_hat).col j = star v_hat := by
  rw [surgicalRightModal_def, Matrix.replacePairCols_col_right V hij]

/-- Columns `k ≠ i, j` of `surgicalRightModal V i j v_hat` agree with `V.col k`. -/
@[simp, grind =]
theorem surgicalRightModal_col_ne {n : Type*} [DecidableEq n]
    (V : Matrix n n ℂ) {i j k : n} (hki : k ≠ i) (hkj : k ≠ j) (v_hat : n → ℂ) :
    (surgicalRightModal V i j v_hat).col k = V.col k := by
  rw [surgicalRightModal_def, Matrix.replacePairCols_col_ne V hki hkj]

/-- Surgical input-direction matrix $Z \in M_{q \times n}(\mathbb{C})$ with columns `i`, `j`
equal to `z_hat`, `star z_hat` and all other columns zero. -/
def surgicalInputMatrix (q : Type*) {n : Type*} [DecidableEq n]
    (i j : n) (z_hat : q → ℂ) : Matrix q n ℂ :=
  Matrix.twoColInputMatrix q i j z_hat (star z_hat)

/-- Definitional unfolding lemma for `surgicalInputMatrix`. -/
theorem surgicalInputMatrix_def (q : Type*) {n : Type*} [DecidableEq n]
    (i j : n) (z_hat : q → ℂ) :
    surgicalInputMatrix q i j z_hat = Matrix.twoColInputMatrix q i j z_hat (star z_hat) := by rfl

/-- Entrywise evaluation of `surgicalInputMatrix`. -/
@[simp, grind =]
theorem surgicalInputMatrix_apply (q : Type*) {n : Type*} [DecidableEq n]
    (i j : n) (z_hat : q → ℂ) (r : q) (c : n) :
    surgicalInputMatrix q i j z_hat r c =
      if c = i then z_hat r else if c = j then star (z_hat r) else 0 := by
  rw [surgicalInputMatrix_def, Matrix.twoColInputMatrix_apply]; rfl

/-- Column `i` of `surgicalInputMatrix q i j z_hat` equals `z_hat`. -/
@[simp, grind =]
theorem surgicalInputMatrix_col_left (q : Type*) {n : Type*} [DecidableEq n]
    (i j : n) (z_hat : q → ℂ) :
    (surgicalInputMatrix q i j z_hat).col i = z_hat := by
  rw [surgicalInputMatrix_def, Matrix.twoColInputMatrix_col_left]

/-- Column `j` of `surgicalInputMatrix q i j z_hat` equals `star z_hat` when `i ≠ j`. -/
@[simp, grind =]
theorem surgicalInputMatrix_col_right (q : Type*) {n : Type*} [DecidableEq n]
    {i j : n} (hij : i ≠ j) (z_hat : q → ℂ) :
    (surgicalInputMatrix q i j z_hat).col j = star z_hat := by
  rw [surgicalInputMatrix_def, Matrix.twoColInputMatrix_col_right q hij]

/-- Columns `k ≠ i, j` of `surgicalInputMatrix q i j z_hat` vanish. -/
@[simp, grind =]
theorem surgicalInputMatrix_col_ne (q : Type*) {n : Type*} [DecidableEq n]
    {i j k : n} (hki : k ≠ i) (hkj : k ≠ j) (z_hat : q → ℂ) :
    (surgicalInputMatrix q i j z_hat).col k = 0 := by
  rw [surgicalInputMatrix_def, Matrix.twoColInputMatrix_col_ne q hki hkj]

/-- Complex state-feedback gain matrix $F_{\mathbb{C}} := Z \hat{V}^{-1}$. -/
noncomputable def surgicalComplexGain {n q : Type*} [Fintype n] [DecidableEq n]
    (V_hat : Matrix n n ℂ) (Z : Matrix q n ℂ) : Matrix q n ℂ :=
  Matrix.feedbackGainOfAssign V_hat Z

/-- Definitional unfolding lemma for `surgicalComplexGain`. -/
theorem surgicalComplexGain_def {n q : Type*} [Fintype n] [DecidableEq n]
    (V_hat : Matrix n n ℂ) (Z : Matrix q n ℂ) :
    surgicalComplexGain V_hat Z = Matrix.feedbackGainOfAssign V_hat Z := by rfl

/-- Real state-feedback gain matrix $F_{\mathbb{R}} := \mathrm{Re}(Z \hat{V}^{-1})$. -/
noncomputable def surgicalRealGain {n q : Type*} [Fintype n] [DecidableEq n]
    (V_hat : Matrix n n ℂ) (Z : Matrix q n ℂ) : Matrix q n ℝ :=
  (surgicalComplexGain V_hat Z).map Complex.re

/-- Definitional unfolding lemma for `surgicalRealGain`. -/
theorem surgicalRealGain_def {n q : Type*} [Fintype n] [DecidableEq n]
    (V_hat : Matrix n n ℂ) (Z : Matrix q n ℂ) :
    surgicalRealGain V_hat Z = (surgicalComplexGain V_hat Z).map Complex.re := by rfl

/-- Entrywise evaluation of `surgicalRealGain`. -/
@[simp, grind =]
theorem surgicalRealGain_apply {n q : Type*} [Fintype n] [DecidableEq n]
    (V_hat : Matrix n n ℂ) (Z : Matrix q n ℂ) (r : q) (c : n) :
    surgicalRealGain V_hat Z r c = (surgicalComplexGain V_hat Z r c).re := by rfl

end SurgicalDefinitions

/-! ### 2. Participation-Factor Blocking Controller (Algorithm 1) -/

section ParticipationBlocking

/-- Row-selection submatrix $N_3 \in M_{m \times q}(\mathbb{C})$ extracting rows `rows : m → n`.
-/
def rowSelectSubmatrix {m n q : Type*} (N₁ : Matrix n q ℂ) (rows : m → n) : Matrix m q ℂ :=
  N₁.submatrix rows id

/-- Definitional unfolding lemma for `rowSelectSubmatrix`. -/
theorem rowSelectSubmatrix_def {m n q : Type*} (N₁ : Matrix n q ℂ) (rows : m → n) :
    rowSelectSubmatrix N₁ rows = N₁.submatrix rows id := by rfl

/-- Entrywise evaluation of `rowSelectSubmatrix`. -/
@[simp, grind =]
theorem rowSelectSubmatrix_apply {m n q : Type*}
    (N₁ : Matrix n q ℂ) (rows : m → n) (r : m) (c : q) :
    rowSelectSubmatrix N₁ rows r c = N₁ (rows r) c := by rfl

/-- Matrix-vector action of `rowSelectSubmatrix N₁ rows` evaluates `(N₁ *ᵥ h)` at `rows r`. -/
@[simp, grind =]
theorem rowSelectSubmatrix_mulVec_apply {m n q : Type*} [Fintype q]
    (N₁ : Matrix n q ℂ) (rows : m → n) (h : q → ℂ) (r : m) :
    (rowSelectSubmatrix N₁ rows *ᵥ h) r = (N₁ *ᵥ h) (rows r) := by
  simp [Matrix.mulVec, dotProduct]

/-- Nullspace membership `rowSelectSubmatrix N₁ rows *ᵥ h = 0` iff `(N₁ *ᵥ h)` vanishes on `rows`.
-/
theorem rowSelectSubmatrix_mulVec_eq_zero_iff {m n q : Type*} [Fintype q]
    (N₁ : Matrix n q ℂ) (rows : m → n) (h : q → ℂ) :
    rowSelectSubmatrix N₁ rows *ᵥ h = 0 ↔ ∀ r : m, (N₁ *ᵥ h) (rows r) = 0 := by
  rw [funext_iff]; refine forall_congr' fun r ↦ ?_
  rw [rowSelectSubmatrix_mulVec_apply, Pi.zero_apply]

/-- Assigned closed-loop right eigenvector $\hat{v} := N_1 h \in \mathbb{C}^n$. -/
def alg1AssignedEigenvector {n q : Type*} [Fintype q]
    (N₁ : Matrix n q ℂ) (h : q → ℂ) : n → ℂ := N₁ *ᵥ h

/-- Definitional unfolding lemma for `alg1AssignedEigenvector`. -/
theorem alg1AssignedEigenvector_def {n q : Type*} [Fintype q]
    (N₁ : Matrix n q ℂ) (h : q → ℂ) :
    alg1AssignedEigenvector N₁ h = N₁ *ᵥ h := by rfl

/-- Coordinatewise evaluation of `alg1AssignedEigenvector`. -/
@[simp, grind =]
theorem alg1AssignedEigenvector_apply {n q : Type*} [Fintype q]
    (N₁ : Matrix n q ℂ) (h : q → ℂ) (k : n) :
    alg1AssignedEigenvector N₁ h k = (N₁ *ᵥ h) k := by rfl

/-- Assigned input direction vector $\hat{z} := N_2 h \in \mathbb{C}^q$. -/
def alg1AssignedInput {q : Type*} [Fintype q]
    (N₂ : Matrix q q ℂ) (h : q → ℂ) : q → ℂ := N₂ *ᵥ h

/-- Definitional unfolding lemma for `alg1AssignedInput`. -/
theorem alg1AssignedInput_def {q : Type*} [Fintype q]
    (N₂ : Matrix q q ℂ) (h : q → ℂ) :
    alg1AssignedInput N₂ h = N₂ *ᵥ h := by rfl

/-- Coordinatewise evaluation of `alg1AssignedInput`. -/
@[simp, grind =]
theorem alg1AssignedInput_apply {q : Type*} [Fintype q]
    (N₂ : Matrix q q ℂ) (h : q → ℂ) (k : q) :
    alg1AssignedInput N₂ h k = (N₂ *ᵥ h) k := by rfl

/-- Subspace of assignable eigenvector directions $v \in \mathrm{im}(N_1)$ vanishing on `rows`. -/
def alg1BlockedSubspace {m n q : Type*} [Fintype q]
    (N₁ : Matrix n q ℂ) (rows : m → n) : Submodule ℂ (n → ℂ) where
  carrier := {v : n → ℂ | v ∈ LinearMap.range N₁.mulVecLin ∧ ∀ r : m, v (rows r) = 0}
  add_mem' {a b} ha hb := ⟨(LinearMap.range N₁.mulVecLin).add_mem ha.1 hb.1, fun r ↦ by
    change a (rows r) + b (rows r) = 0; rw [ha.2 r, hb.2 r, add_zero]⟩
  zero_mem' := ⟨(LinearMap.range N₁.mulVecLin).zero_mem, fun _ ↦ rfl⟩
  smul_mem' c {x} hx := ⟨(LinearMap.range N₁.mulVecLin).smul_mem c hx.1, fun r ↦ by
    change c * x (rows r) = 0; rw [hx.2 r, mul_zero]⟩

/-- Membership characterization for `alg1BlockedSubspace`. -/
@[simp, grind =]
theorem mem_alg1BlockedSubspace_iff {m n q : Type*} [Fintype q]
    (N₁ : Matrix n q ℂ) (rows : m → n) (v : n → ℂ) :
    v ∈ alg1BlockedSubspace N₁ rows ↔
      v ∈ LinearMap.range N₁.mulVecLin ∧ ∀ r : m, v (rows r) = 0 := by rfl

private theorem charpoly_eq_diagonal_of_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A V : Matrix n n ℂ) (modes : n → ℂ)
    (hAV : A * V = V * Matrix.diagonal modes) (hV : IsUnit V.det) :
    A.charpoly = (Matrix.diagonal modes).charpoly := by
  have h := Matrix.closedLoop_charpoly_eq_diagonal A (0 : Matrix n n ℂ) modes V 0 (fun j ↦ by
    rw [show (0 : Matrix n n ℂ).col j = 0 from rfl, mulVec_zero, add_zero]; ext r
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.col, mul_comm] using congr_fun (congr_fun hAV r) j) hV
  simpa [zero_mul, add_zero] using h

/-- Closed-loop eigenstructure, characteristic polynomial invariance, and real feedback gain
realization under conjugate-pair surgical eigenvector assignment:
1. `(A_C + B_C * F_C) * V_hat = V_hat * diagonal modes`,
2. `(A_C + B_C * F_C).charpoly = A_C.charpoly`,
3. every entry of `F_C` has zero imaginary part,
4. `F_R.map Complex.ofReal = F_C` for `F_R := surgicalRealGain V_hat Z`,
5. `((A + B * F_R).map Complex.ofReal) * V_hat = V_hat * diagonal modes`, and
6. `((A + B * F_R).map Complex.ofReal).charpoly = A_C.charpoly`. -/
theorem alg1_closedLoop_eigenstructure {n q : Type*} [Fintype n] [Fintype q] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (V : Matrix n n ℂ) (modes : n → ℂ)
    (hAV : A.map Complex.ofReal * V = V * Matrix.diagonal modes) (hVdet : IsUnit V.det)
    {i j : n} (hij : i ≠ j) (hmode : modes j = star (modes i))
    (N₁ : Matrix n q ℂ) (N₂ : Matrix q q ℂ)
    (hker : (A.map Complex.ofReal - modes i • 1) * N₁ + (B.map Complex.ofReal) * N₂ = 0)
    (h : q → ℂ) (hdet : IsUnit (surgicalRightModal V i j (alg1AssignedEigenvector N₁ h)).det)
    (σ : Equiv.Perm n) (hσ : ∀ k, σ (σ k) = k) (hσi : σ i = j) (hσj : σ j = i)
    (hV : ∀ k, k ≠ i → k ≠ j → V.col (σ k) = star (V.col k)) :
    let A_C := A.map Complex.ofReal; let B_C := B.map Complex.ofReal
    let v_hat := alg1AssignedEigenvector N₁ h; let z_hat := alg1AssignedInput N₂ h
    let V_hat := surgicalRightModal V i j v_hat; let Z := surgicalInputMatrix q i j z_hat
    let F_C := surgicalComplexGain V_hat Z; let F_R := surgicalRealGain V_hat Z
    (A_C + B_C * F_C) * V_hat = V_hat * Matrix.diagonal modes ∧
      (A_C + B_C * F_C).charpoly = A_C.charpoly ∧ (∀ r c, (F_C r c).im = 0) ∧
      F_R.map Complex.ofReal = F_C ∧
      ((A + B * F_R).map Complex.ofReal) * V_hat = V_hat * Matrix.diagonal modes ∧
      ((A + B * F_R).map Complex.ofReal).charpoly = A_C.charpoly := by
  intro A_C B_C v_hat z_hat V_hat Z F_C F_R
  have heig : (A_C - modes i • 1) *ᵥ v_hat + B_C *ᵥ z_hat = 0 :=
    Matrix.assignable_eigenpair_of_mul_eq_zero hker h
  have hCL_C : (A_C + B_C * F_C) * V_hat = V_hat * Matrix.diagonal modes := by
    dsimp only [F_C, V_hat, Z]
    rw [surgicalComplexGain_def, surgicalRightModal_def, surgicalInputMatrix_def]
    exact Matrix.conjugatePairAssign_closedLoop A B V modes hAV hij hmode v_hat z_hat heig hdet
  have hchar_A : A_C.charpoly = (Matrix.diagonal modes).charpoly :=
    charpoly_eq_diagonal_of_mul A_C V modes hAV hVdet
  have hchar_C : (A_C + B_C * F_C).charpoly = A_C.charpoly :=
    (charpoly_eq_diagonal_of_mul (A_C + B_C * F_C) V_hat modes hCL_C hdet).trans hchar_A.symm
  have him : ∀ r c, (F_C r c).im = 0 := fun r c ↦ by
    dsimp only [F_C, V_hat, Z]
    rw [surgicalComplexGain_def, surgicalRightModal_def, surgicalInputMatrix_def]
    exact Matrix.conjugatePairAssign_gain_im_eq_zero V hij v_hat z_hat σ hσ hσi hσj hV r c
  have hmap_re : F_R.map Complex.ofReal = F_C := by
    dsimp only [F_R, F_C, V_hat, Z]
    rw [surgicalRealGain_def, surgicalComplexGain_def, surgicalRightModal_def,
      surgicalInputMatrix_def]
    exact Matrix.conjugatePairAssign_gain_map_re_ofReal V hij v_hat z_hat σ hσ hσi hσj hV
  have hCL_R : ((A + B * F_R).map Complex.ofReal) * V_hat = V_hat * Matrix.diagonal modes := by
    dsimp only [F_R, F_C, V_hat, Z]
    rw [surgicalRealGain_def, surgicalComplexGain_def, surgicalRightModal_def,
      surgicalInputMatrix_def]
    exact Matrix.conjugatePairAssign_realFeedback A B V modes hAV hij hmode v_hat z_hat heig hdet
      σ hσ hσi hσj hV
  have hchar_R : ((A + B * F_R).map Complex.ofReal).charpoly = A_C.charpoly :=
    (charpoly_eq_diagonal_of_mul ((A + B * F_R).map Complex.ofReal) V_hat modes hCL_R hdet).trans
      hchar_A.symm
  exact ⟨hCL_C, hchar_C, him, hmap_re, hCL_R, hchar_R⟩

/-- Participation-factor blocking: when `rowSelectSubmatrix N₁ rows *ᵥ h = 0` and
`IsUnit V_hat.det`, the closed-loop modal pair `(V_hat, (V_hat⁻¹)ᵀ)` is biorthogonal and every
selected state `rows r` has zero participation factor in both modes `i` and `j`. -/
theorem alg1_blocks_participation {m n q : Type*} [Fintype n] [Fintype q] [DecidableEq n]
    (V : Matrix n n ℂ) (i j : n) (N₁ : Matrix n q ℂ) (rows : m → n) (h : q → ℂ)
    (hnull : rowSelectSubmatrix N₁ rows *ᵥ h = 0)
    (hdet : IsUnit (surgicalRightModal V i j (alg1AssignedEigenvector N₁ h)).det) :
    let V_hat := surgicalRightModal V i j (alg1AssignedEigenvector N₁ h)
    ((V_hat⁻¹)ᵀ)ᵀ * V_hat = 1 ∧
      ∀ r : m,
        Matrix.participationFactor V_hat (V_hat⁻¹)ᵀ (rows r) i = 0 ∧
        Matrix.participationFactor V_hat (V_hat⁻¹)ᵀ (rows r) j = 0 := by
  intro V_hat
  have hWV : ((V_hat⁻¹)ᵀ)ᵀ * V_hat = 1 := by
    rw [Matrix.transpose_transpose, Matrix.nonsing_inv_mul V_hat hdet]
  have hrow : ∀ r : m, (alg1AssignedEigenvector N₁ h) (rows r) = 0 :=
    (rowSelectSubmatrix_mulVec_eq_zero_iff N₁ rows h).mp hnull
  refine ⟨hWV, fun r ↦ ⟨?_, ?_⟩⟩
  · have hVi : V_hat (rows r) i = 0 :=
      (congr_fun (surgicalRightModal_col_left V i j _) (rows r)).trans (hrow r)
    exact Matrix.participationFactor_eq_zero_of_right_eq_zero hVi
  · by_cases hij : i = j
    · subst hij
      have hVi : V_hat (rows r) i = 0 :=
        (congr_fun (surgicalRightModal_col_left V i i _) (rows r)).trans (hrow r)
      exact Matrix.participationFactor_eq_zero_of_right_eq_zero hVi
    · have hVj : V_hat (rows r) j = 0 := by
        have hcol := congr_fun (surgicalRightModal_col_right V hij (alg1AssignedEigenvector N₁ h))
          (rows r)
        change V_hat.col j (rows r) = 0; dsimp only [V_hat]
        rw [hcol, Pi.star_apply, hrow r, star_zero]
      exact Matrix.participationFactor_eq_zero_of_right_eq_zero hVj

/-- Participation-factor redistribution: when `S = Finset.univ.image rows` is proper, the
participation factors over `Finset.univ \ S` sum to `1` and at least one `k ∉ S` acquires nonzero
participation in modes `i` and `j`. -/
theorem alg1_participation_redistribution {m n q : Type*}
    [Fintype m] [Fintype n] [Fintype q] [DecidableEq n]
    (V : Matrix n n ℂ) (i j : n) (N₁ : Matrix n q ℂ) (rows : m → n) (h : q → ℂ)
    (hnull : rowSelectSubmatrix N₁ rows *ᵥ h = 0)
    (hdet : IsUnit (surgicalRightModal V i j (alg1AssignedEigenvector N₁ h)).det)
    (hSne : Finset.univ.image rows ≠ Finset.univ) :
    let V_hat := surgicalRightModal V i j (alg1AssignedEigenvector N₁ h)
    let S := Finset.univ.image rows
    (∑ k ∈ Finset.univ \ S, Matrix.participationFactor V_hat (V_hat⁻¹)ᵀ k i = 1 ∧
      ∃ k ∉ S, Matrix.participationFactor V_hat (V_hat⁻¹)ᵀ k i ≠ 0) ∧
    (∑ k ∈ Finset.univ \ S, Matrix.participationFactor V_hat (V_hat⁻¹)ᵀ k j = 1 ∧
      ∃ k ∉ S, Matrix.participationFactor V_hat (V_hat⁻¹)ᵀ k j ≠ 0) := by
  intro V_hat S
  obtain ⟨hWV, hpart⟩ := alg1_blocks_participation V i j N₁ rows h hnull hdet
  have hSi : ∀ k ∈ S, Matrix.participationFactor V_hat (V_hat⁻¹)ᵀ k i = 0 := fun k hk ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hk; exact (hpart r).1
  have hSj : ∀ k ∈ S, Matrix.participationFactor V_hat (V_hat⁻¹)ᵀ k j = 0 := fun k hk ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hk; exact (hpart r).2
  exact ⟨⟨Matrix.sum_compl_participationFactor_col hWV i S hSi,
      Matrix.exists_ne_zero_participationFactor_of_subset_zero hWV i S hSi hSne⟩,
    ⟨Matrix.sum_compl_participationFactor_col hWV j S hSj,
      Matrix.exists_ne_zero_participationFactor_of_subset_zero hWV j S hSj hSne⟩⟩

/-- Closed-loop `SmallSignalPlant` realization of Algorithm 1: constructs a closed-loop modal
decomposition `M_cl` of `(plant.closedLoop F_R).complexStateMat` preserving all modes `M.modes`
and eliminating `modeParticipation M_cl (rows r) i` and `modeParticipation M_cl (rows r) j`. -/
theorem alg1_plant_participation_blocking {m n q p : Type*}
    [Fintype n] [Fintype q] [Fintype p] [DecidableEq n]
    (plant : SmallSignalPlant n q p) (M : Matrix.ModalDecomposition plant.complexStateMat)
    {i j : n} (hij : i ≠ j) (hmode : M.modes j = star (M.modes i))
    (N₁ : Matrix n q ℂ) (N₂ : Matrix q q ℂ)
    (hker : (plant.complexStateMat - M.modes i • 1) * N₁ + plant.complexInputMat * N₂ = 0)
    (rows : m → n) (h : q → ℂ) (hnull : rowSelectSubmatrix N₁ rows *ᵥ h = 0)
    (hdet : IsUnit (surgicalRightModal M.rightModal i j (alg1AssignedEigenvector N₁ h)).det)
    (σ : Equiv.Perm n) (hσ : ∀ k, σ (σ k) = k) (hσi : σ i = j) (hσj : σ j = i)
    (hV : ∀ k, k ≠ i → k ≠ j → M.rightModal.col (σ k) = star (M.rightModal.col k)) :
    let V_hat := surgicalRightModal M.rightModal i j (alg1AssignedEigenvector N₁ h)
    let F_R := surgicalRealGain V_hat (surgicalInputMatrix q i j (alg1AssignedInput N₂ h))
    ∃ M_cl : Matrix.ModalDecomposition (plant.closedLoop F_R).complexStateMat,
      M_cl.rightModal = V_hat ∧ M_cl.modes = M.modes ∧
        (plant.closedLoop F_R).complexStateMat.charpoly = plant.complexStateMat.charpoly ∧
        ∀ r : m, modeParticipation M_cl (rows r) i = 0 ∧ modeParticipation M_cl (rows r) j = 0 := by
  intro V_hat F_R
  have hAV : plant.stateMat.map Complex.ofReal * M.rightModal =
      M.rightModal * Matrix.diagonal M.modes := by
    simpa [plant.complexStateMat_def] using M.mul_rightModal
  have hker' : (plant.stateMat.map Complex.ofReal - M.modes i • 1) * N₁ +
      (plant.inputMat.map Complex.ofReal) * N₂ = 0 := by
    simpa [plant.complexStateMat_def, plant.complexInputMat_def] using hker
  obtain ⟨_, _, _, _, hCL_R, hchar_R⟩ :=
    alg1_closedLoop_eigenstructure plant.stateMat plant.inputMat M.rightModal M.modes
      hAV M.isUnit_det_rightModal hij hmode N₁ N₂ hker' h hdet σ hσ hσi hσj hV
  have hmap : (plant.stateMat + plant.inputMat * F_R).map Complex.ofReal =
      (plant.closedLoop F_R).complexStateMat := by
    rw [SmallSignalPlant.complexStateMat_closedLoop, plant.complexStateMat_def,
      plant.complexInputMat_def]
    ext r c; simp [Matrix.mul_apply]
  have hCL_plant : (plant.closedLoop F_R).complexStateMat * V_hat =
      V_hat * Matrix.diagonal M.modes := hmap ▸ hCL_R
  have hchar_plant : (plant.closedLoop F_R).complexStateMat.charpoly =
      plant.complexStateMat.charpoly := by
    rw [← hmap, plant.complexStateMat_def]; exact hchar_R
  let M_cl := Matrix.ModalDecomposition.ofRightModal V_hat M.modes hCL_plant hdet
  obtain ⟨_, hpart⟩ := alg1_blocks_participation M.rightModal i j N₁ rows h hnull hdet
  refine ⟨M_cl, Matrix.ModalDecomposition.ofRightModal_rightModal V_hat M.modes hCL_plant hdet,
    Matrix.ModalDecomposition.ofRightModal_modes V_hat M.modes hCL_plant hdet, hchar_plant,
    fun r ↦ ?_⟩
  simp only [modeParticipation_def, M_cl, Matrix.ModalDecomposition.ofRightModal_rightModal,
    Matrix.ModalDecomposition.ofRightModal_leftModal]
  exact hpart r

/-- Left-eigenstructure transformation and spillover characterization (`main.tex` line 498): for an
unperturbed mode `k` (`k ≠ i`, `k ≠ j`), `((V_hat⁻¹)ᵀ).col k = M.leftModal.col k` iff both
`v_hat` and `star v_hat` have zero open-loop modal variable `modalVariables M · k = 0`. -/
theorem alg1_leftModal_col_eq_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (M : Matrix.ModalDecomposition (A.map Complex.ofReal))
    {i j k : n} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (v_hat : n → ℂ)
    (hdet : IsUnit (surgicalRightModal M.rightModal i j v_hat).det) :
    let V_hat := surgicalRightModal M.rightModal i j v_hat
    ((V_hat⁻¹)ᵀ).col k = M.leftModal.col k ↔
      modalVariables M v_hat k = 0 ∧ modalVariables M (star v_hat) k = 0 := by
  intro V_hat
  dsimp only [V_hat]
  rw [surgicalRightModal_def, modalVariables_def, modalVariables_def]
  exact Matrix.replacePairCols_inv_transpose_col_eq_iff M hij hki hkj v_hat (star v_hat)
    (by simpa [surgicalRightModal_def] using hdet)

/-- Existence of a nontrivial null vector `h ≠ 0` satisfying `rowSelectSubmatrix N₁ rows *ᵥ h = 0`
whenever `Fintype.card m < Fintype.card q`. -/
theorem alg1_exists_nonzero_null_vec {m n q : Type*} [Fintype m] [Fintype q]
    (N₁ : Matrix n q ℂ) (rows : m → n) (hlt : Fintype.card m < Fintype.card q) :
    ∃ h : q → ℂ, h ≠ 0 ∧ rowSelectSubmatrix N₁ rows *ᵥ h = 0 :=
  Matrix.exists_ne_zero_mulVec_of_lt hlt (rowSelectSubmatrix N₁ rows)

/-- Nullspace dimension lower bound for Algorithm 1: whenever `Fintype.card m + 2 ≤ Fintype.card q`,
the nullspace of `rowSelectSubmatrix N₁ rows` has complex dimension at least `2`. -/
theorem alg1_two_le_finrank_ker_rowSelect {m n q : Type*} [Fintype m] [Fintype q]
    (N₁ : Matrix n q ℂ) (rows : m → n) (hle : Fintype.card m + 2 ≤ Fintype.card q) :
    2 ≤ Module.finrank ℂ (LinearMap.ker (rowSelectSubmatrix N₁ rows).mulVecLin) :=
  Matrix.two_le_finrank_ker_of_add_two_le hle (rowSelectSubmatrix N₁ rows)

private theorem injective_mulVec_map_ofReal {n q : Type*} [Fintype q]
    (B : Matrix n q ℝ) (hB : Function.Injective B.mulVec) :
    Function.Injective (B.map Complex.ofReal).mulVec := by
  intro x y hxy
  have hdiff : (B.map Complex.ofReal) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, sub_eq_zero]; exact hxy
  have hre : B *ᵥ (fun k ↦ (x k - y k).re) = 0 := by
    ext r; simpa [Matrix.mulVec, dotProduct, sub_mul] using congrArg Complex.re (congr_fun hdiff r)
  have him : B *ᵥ (fun k ↦ (x k - y k).im) = 0 := by
    ext r; simpa [Matrix.mulVec, dotProduct, sub_mul] using congrArg Complex.im (congr_fun hdiff r)
  have hre0 : (fun k ↦ (x k - y k).re) = 0 := hB (hre.trans (Matrix.mulVec_zero B).symm)
  have him0 : (fun k ↦ (x k - y k).im) = 0 := hB (him.trans (Matrix.mulVec_zero B).symm)
  ext k; exact sub_eq_zero.mp (Complex.ext (congr_fun hre0 k) (congr_fun him0 k))

/-- Existence of a nontrivial null vector `h ≠ 0` with `rowSelectSubmatrix N₁ rows *ᵥ h = 0` and
nonvanishing assigned eigenvector `alg1AssignedEigenvector N₁ h ≠ 0` when `Fintype.card m <
Fintype.card q`, `B.mulVec` is injective, and `Matrix.fromRows N₁ N₂` has linearly independent
columns. -/
theorem alg1_exists_nonzero_null_eigenvector {m n q : Type*}
    [Fintype m] [Fintype n] [Fintype q] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (lam : ℂ)
    (N₁ : Matrix n q ℂ) (N₂ : Matrix q q ℂ)
    (hker : (A.map Complex.ofReal - lam • 1) * N₁ + (B.map Complex.ofReal) * N₂ = 0)
    (hB : Function.Injective B.mulVec)
    (hli : LinearIndependent ℂ (Matrix.fromRows N₁ N₂).col)
    (rows : m → n) (hlt : Fintype.card m < Fintype.card q) :
    ∃ h : q → ℂ,
      h ≠ 0 ∧ rowSelectSubmatrix N₁ rows *ᵥ h = 0 ∧ alg1AssignedEigenvector N₁ h ≠ 0 := by
  obtain ⟨h, hhne, hnull⟩ := alg1_exists_nonzero_null_vec N₁ rows hlt
  exact ⟨h, hhne, hnull,
    Matrix.mulVec_top_ne_zero_of_injective_right hker (injective_mulVec_map_ofReal B hB) hli hhne⟩

/-- Sharp quotient-transversality existence theorem for participation-factor blocking: whenever
`alg1BlockedSubspace N₁ rows ⊔ Matrix.unperturbedSpan V i j = ⊤` and the remaining columns of `V`
are conjugate-closed under an involution `σ` swapping `i` and `j`, there exist `h : q → ℂ` and a
real feedback gain `F_R : Matrix q n ℝ` achieving zero participation on `rows` with preserved modes
and characteristic polynomial. -/
theorem alg1_exists_gain_of_transverse {m n q : Type*}
    [Fintype n] [Fintype q] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (V : Matrix n n ℂ) (modes : n → ℂ)
    (hAV : A.map Complex.ofReal * V = V * Matrix.diagonal modes) (hVdet : IsUnit V.det)
    {i j : n} (hij : i ≠ j) (hmode : modes j = star (modes i))
    (N₁ : Matrix n q ℂ) (N₂ : Matrix q q ℂ)
    (hker : (A.map Complex.ofReal - modes i • 1) * N₁ + (B.map Complex.ofReal) * N₂ = 0)
    (rows : m → n)
    (σ : Equiv.Perm n) (hσ : ∀ k, σ (σ k) = k) (hσi : σ i = j) (hσj : σ j = i)
    (hV : ∀ k, k ≠ i → k ≠ j → V.col (σ k) = star (V.col k))
    (htrans : alg1BlockedSubspace N₁ rows ⊔ Matrix.unperturbedSpan V i j = ⊤) :
    ∃ (h : q → ℂ) (F_R : Matrix q n ℝ),
      let V_hat := surgicalRightModal V i j (alg1AssignedEigenvector N₁ h)
      rowSelectSubmatrix N₁ rows *ᵥ h = 0 ∧ IsUnit V_hat.det ∧
        ((A + B * F_R).map Complex.ofReal) * V_hat = V_hat * Matrix.diagonal modes ∧
        ((A + B * F_R).map Complex.ofReal).charpoly = (A.map Complex.ofReal).charpoly ∧
        ∀ r : m,
          Matrix.participationFactor V_hat (V_hat⁻¹)ᵀ (rows r) i = 0 ∧
          Matrix.participationFactor V_hat (V_hat⁻¹)ᵀ (rows r) j = 0 := by
  have hVli : LinearIndependent ℂ V.col :=
    Matrix.linearIndependent_col_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det V).mpr hVdet)
  obtain ⟨v_hat, hv_mem, hdet_v⟩ :=
    Matrix.exists_isUnit_det_replacePairCols_of_sup_eq_top
      V hVli hij σ hσi hσj hV (alg1BlockedSubspace N₁ rows) htrans
  rw [mem_alg1BlockedSubspace_iff, LinearMap.mem_range] at hv_mem
  obtain ⟨⟨h, hh⟩, hrows⟩ := hv_mem
  have hv_eq : alg1AssignedEigenvector N₁ h = v_hat := by
    simpa [alg1AssignedEigenvector_def] using hh
  have hnull : rowSelectSubmatrix N₁ rows *ᵥ h = 0 := by
    rw [rowSelectSubmatrix_mulVec_eq_zero_iff]
    intro r; rw [← alg1AssignedEigenvector_def, hv_eq]; exact hrows r
  let V_hat := surgicalRightModal V i j (alg1AssignedEigenvector N₁ h)
  let F_R := surgicalRealGain V_hat (surgicalInputMatrix q i j (alg1AssignedInput N₂ h))
  have hdet : IsUnit V_hat.det := by simpa [V_hat, surgicalRightModal_def, hv_eq] using hdet_v
  obtain ⟨_, _, _, _, hCL_R, hchar_R⟩ :=
    alg1_closedLoop_eigenstructure A B V modes hAV hVdet hij hmode N₁ N₂ hker h hdet
      σ hσ hσi hσj hV
  obtain ⟨_, hpart⟩ := alg1_blocks_participation V i j N₁ rows h hnull hdet
  exact ⟨h, F_R, hnull, hdet, hCL_R, hchar_R, hpart⟩

/-- Singularity obstruction for participation blocking: if `alg1BlockedSubspace N₁ rows ≤
Matrix.unperturbedSpan V i j`, every `v_hat ∈ alg1BlockedSubspace N₁ rows` produces a singular
`surgicalRightModal V i j v_hat`. -/
theorem alg1_det_eq_zero_of_le_unperturbedSpan {m n q : Type*}
    [Fintype n] [Fintype q] [DecidableEq n]
    (V : Matrix n n ℂ) {i j : n}
    (σ : Equiv.Perm n) (hσi : σ i = j) (hσj : σ j = i)
    (hV : ∀ k, k ≠ i → k ≠ j → V.col (σ k) = star (V.col k))
    (N₁ : Matrix n q ℂ) (rows : m → n)
    (hle : alg1BlockedSubspace N₁ rows ≤ Matrix.unperturbedSpan V i j)
    {v_hat : n → ℂ} (hv : v_hat ∈ alg1BlockedSubspace N₁ rows) :
    (surgicalRightModal V i j v_hat).det = 0 := by
  rw [surgicalRightModal_def]
  exact Matrix.det_replacePairCols_eq_zero_of_le_unperturbedSpan V i j
    (Matrix.star_mem_unperturbedSpan_of_perm V σ hσi hσj hV)
    (alg1BlockedSubspace N₁ rows) hle hv

end ParticipationBlocking

/-! ### 3. Concrete Controllable `Fin 4`, `q = 3` Participation-Blocking Witness -/

section ConcreteWitness

private theorem isUnit_det_fin4_of_re_im (M : Matrix (Fin 4) (Fin 4) ℂ) (x y : ℝ)
    (hne : x ≠ 0 ∨ y ≠ 0) (hre : M.det.re = x) (him : M.det.im = y) : IsUnit M.det := by
  have hd : M.det = x + y * Complex.I := Complex.ext (by simp [hre]) (by simp [him])
  rw [hd]; refine Ne.isUnit fun h0 ↦ ?_
  rcases hne with hx | hy
  · exact hx (by simpa using congrArg Complex.re h0)
  · exact hy (by simpa using congrArg Complex.im h0)

/-- Concrete controllable `Fin 4`, `q = 3` non-vacuity witness for Algorithm 1 participation
blocking, complement redistribution, and left-eigenvector spillover (`main.tex` line 498): blocking
state `3` (with `rowSelectSubmatrix N₁ rows ≠ 0`) in conjugate mode pair `(0, 1)` preserves all
modes `(-i, i, 2, 3)`, eliminates participation of state `3` in modes `0` and `1`, redistributes
participation sum `1` over `{0, 1, 2}`, leaves left eigenvector `3` unchanged, and alters left
eigenvector `2` via mode spillover. -/
theorem witness_alg1_participation_blocking :
    let A : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 3]]
    let B : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    let V : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of ![![1, 1, 0, 0], ![Complex.I, -Complex.I, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
    let W : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of ![![(1 / 2 : ℂ), (1 / 2 : ℂ), 0, 0],
        ![-(Complex.I / 2), Complex.I / 2, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
    let modes : Fin 4 → ℂ := ![-Complex.I, Complex.I, 2, 3]
    let N₁ : Matrix (Fin 4) (Fin 3) ℂ :=
      Matrix.of ![![1, 0, 0], ![Complex.I, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    let N₂ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![0, 0, 0], ![0, -(2 + Complex.I), 0], ![0, 0, -(3 + Complex.I)]]
    let rows : Fin 1 → Fin 4 := ![3]
    let h : Fin 3 → ℂ := ![1, 1, 0]
    ∃ M : Matrix.ModalDecomposition (A.map Complex.ofReal),
      M.rightModal = V ∧ M.leftModal = W ∧ M.modes = modes ∧
      let V_hat := surgicalRightModal V 0 1 (alg1AssignedEigenvector N₁ h)
      let F_R := surgicalRealGain V_hat (surgicalInputMatrix (Fin 3) 0 1 (alg1AssignedInput N₂ h))
      Matrix.IsControllable A B ∧ rowSelectSubmatrix N₁ rows ≠ 0 ∧
        rowSelectSubmatrix N₁ rows *ᵥ h = 0 ∧ IsUnit V_hat.det ∧
        ((A + B * F_R).map Complex.ofReal) * V_hat = V_hat * Matrix.diagonal modes ∧
        Matrix.participationFactor V_hat (V_hat⁻¹)ᵀ 3 0 = 0 ∧
        Matrix.participationFactor V_hat (V_hat⁻¹)ᵀ 3 1 = 0 ∧
        ∑ k ∈ Finset.univ \ Finset.univ.image rows,
          Matrix.participationFactor V_hat (V_hat⁻¹)ᵀ k 0 = 1 ∧
        ((V_hat⁻¹)ᵀ).col 3 = M.leftModal.col 3 ∧
        ((V_hat⁻¹)ᵀ).col 2 ≠ M.leftModal.col 2 := by
  intro A B V W modes N₁ N₂ rows h
  have hAV : A.map Complex.ofReal * V = V * Matrix.diagonal modes := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [A, V, modes, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal]
  have hWA : Wᵀ * A.map Complex.ofReal = Matrix.diagonal modes * Wᵀ := by
    ext r c; fin_cases r <;> fin_cases c <;>
      apply Complex.ext <;>
        simp [A, W, modes, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal]
  have hWV : Wᵀ * V = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;>
      apply Complex.ext <;> simp [V, W, Matrix.mul_apply, Fin.sum_univ_four]
    all_goals norm_num
  let M : Matrix.ModalDecomposition (A.map Complex.ofReal) := ⟨V, W, modes, hAV, hWA, hWV⟩
  let V_hat := surgicalRightModal V 0 1 (alg1AssignedEigenvector N₁ h)
  have hctrl : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']; intro x
    have hB0 : (![0, 1, 0, 0] : Fin 4 → ℝ) ∈ Matrix.reachableSubmodule A B := by
      convert Matrix.mulVec_mem_reachableSubmodule A B ![1, 0, 0] using 1
      ext r; fin_cases r <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hB1 : (![0, 0, 1, 0] : Fin 4 → ℝ) ∈ Matrix.reachableSubmodule A B := by
      convert Matrix.mulVec_mem_reachableSubmodule A B ![0, 1, 0] using 1
      ext r; fin_cases r <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hB2 : (![0, 0, 0, 1] : Fin 4 → ℝ) ∈ Matrix.reachableSubmodule A B := by
      convert Matrix.mulVec_mem_reachableSubmodule A B ![0, 0, 1] using 1
      ext r; fin_cases r <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hAB0 : (![-1, 0, 0, 0] : Fin 4 → ℝ) ∈ Matrix.reachableSubmodule A B := by
      convert Matrix.map_mulVecLin_reachableSubmodule_le A B ⟨_, hB0, rfl⟩ using 1
      ext r; fin_cases r <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [show x = (-x 0) • ![-1, 0, 0, 0] + x 1 • ![0, 1, 0, 0] + x 2 • ![0, 0, 1, 0] +
        x 3 • ![0, 0, 0, 1] by ext r; fin_cases r <;> simp]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ hAB0) (Submodule.smul_mem _ _ hB0))
      (Submodule.smul_mem _ _ hB1)) (Submodule.smul_mem _ _ hB2)
  have hN3_ne : rowSelectSubmatrix N₁ rows ≠ 0 := fun h0 ↦ by
    have he := congr_fun (congr_fun h0 0) 2; simp [rowSelectSubmatrix_apply, N₁, rows] at he
  have hnull : rowSelectSubmatrix N₁ rows *ᵥ h = 0 := by
    ext r; fin_cases r
    simp [rowSelectSubmatrix_apply, N₁, h, rows, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hVhat_eq : V_hat = Matrix.of
      ![![1, 1, 0, 0], ![Complex.I, -Complex.I, 0, 0], ![1, 1, 1, 0], ![0, 0, 0, 1]] := by
    ext r c; dsimp only [V_hat]; rw [surgicalRightModal_apply]; fin_cases r <;> fin_cases c <;>
      simp [alg1AssignedEigenvector_apply, V, N₁, h, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdet : IsUnit V_hat.det := by
    rw [hVhat_eq]; exact isUnit_det_fin4_of_re_im _ 0 (-2) (Or.inr (by norm_num))
      (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
        Fin.succAbove])
      (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
        Fin.succAbove]; norm_num)
  have hker : (A.map Complex.ofReal - modes 0 • 1) * N₁ + (B.map Complex.ofReal) * N₂ = 0 := by
    ext r c; fin_cases r <;> fin_cases c <;> (apply Complex.ext <;>
      simp [A, B, modes, N₁, N₂, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four,
        Fin.sum_univ_three])
  have hV_conj : ∀ k : Fin 4, k ≠ 0 → k ≠ 1 →
      V.col (Equiv.swap (0 : Fin 4) 1 k) = star (V.col k) := fun k hk0 hk1 ↦ by
    fin_cases k
    · exact False.elim (hk0 rfl)
    · exact False.elim (hk1 rfl)
    · dsimp; rw [show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide]
      ext r; fin_cases r <;> simp [V, Matrix.col]
    · dsimp; rw [show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide]
      ext r; fin_cases r <;> simp [V, Matrix.col]
  obtain ⟨_, _, _, _, hCL_R, _⟩ :=
    alg1_closedLoop_eigenstructure A B V modes hAV M.isUnit_det_rightModal (by decide)
      (by simp [modes]) N₁ N₂ hker h hdet (Equiv.swap (0 : Fin 4) 1)
      (fun k ↦ Equiv.swap_apply_self 0 1 k) (Equiv.swap_apply_left 0 1)
      (Equiv.swap_apply_right 0 1) hV_conj
  obtain ⟨_, hpart⟩ := alg1_blocks_participation V 0 1 N₁ rows h hnull hdet
  have hSne : Finset.univ.image rows ≠ Finset.univ := fun heq ↦ by
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_univ (0 : Fin 4))
    fin_cases r; simp [rows] at hr
  obtain ⟨⟨hsum0, _⟩, _⟩ := alg1_participation_redistribution V 0 1 N₁ rows h hnull hdet hSne
  have hleft3 : ((V_hat⁻¹)ᵀ).col 3 = M.leftModal.col 3 := by
    refine (alg1_leftModal_col_eq_iff A M (k := 3) (by decide) (by decide) (by decide)
      (alg1AssignedEigenvector N₁ h) hdet).mpr ⟨?_, ?_⟩ <;>
      simp [modalVariables_apply, M, W, alg1AssignedEigenvector_apply, N₁, h, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
  have hleft2 : ((V_hat⁻¹)ᵀ).col 2 ≠ M.leftModal.col 2 := by
    have hiff := alg1_leftModal_col_eq_iff A M (k := 2) (by decide) (by decide) (by decide)
      (alg1AssignedEigenvector N₁ h) hdet
    intro heq
    have hval : modalVariables M (alg1AssignedEigenvector N₁ h) 2 = 1 := by
      simp [modalVariables_apply, M, W, alg1AssignedEigenvector_apply, N₁, h, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
    rw [hval] at hiff; exact one_ne_zero (hiff.mp heq).1
  exact ⟨M, rfl, rfl, rfl, hctrl, hN3_ne, hnull, hdet, hCL_R, (hpart 0).1, (hpart 0).2, hsum0,
    hleft3, hleft2⟩

end ConcreteWitness

end Papers.arxiv_2504_04023

end
