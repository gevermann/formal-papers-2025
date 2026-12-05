module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malihe Nobakht Kooshkghazi, Salman
   Ahmadi-Asl, Andre L. F. de Almeida, "Randomized block Krylov method for approximation of
   truncated tensor SVD", arXiv:2504.04989, https://arxiv.org/abs/2504.04989. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.Fourier

/-!
# Third-Order Tensor Slices, Powers, Block Operations, and `tCirc` Algebra

Builds the paper-specific Section 2 extensions on top of the canonical third-order T-product
carriers in `PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.Defs` and `TProduct.Fourier`
(`Fin n₃ → Matrix (Fin n₁) (Fin n₂) R`) for `arXiv:2504.04989` under standard Lean axioms.

## Main declarations

1. **Slices, tubes, conjugation, range, and Algorithm 1**:
   `frontalSlice`, `lateralSlice`, `tube`, `tConj`, `tRange`, `mem_tRange_iff`, and direct bridge
   to `Matrix.tMul_eq_tIfftReal_tConjSymmLift`.
2. **T-product powers and Lemma 3**:
   `tPow`, `tPow_zero`, `tPow_succ`, `tPow_one`, `tPow_succ'`, `tPow_add`, `tPow_mul`,
   `tCirc_tPow`, `tFft_tPow`, `tFftReal_tPow`, and `tCirc_algebra_properties`.
3. **Block tensor operations and Lemma 1**:
   `blockTensor2x2`, `blockTensor2x2_tMul_tConcat1`, `hCatFamily`, `tBlockDiag`, `takeLateral`,
   `dropLateral`, `tMul_hCatFamily`, `tMul_hCatFamily_tBlockDiag`, `tTranspose_tBlockDiag`,
   `tMul_tBlockDiag`, `IsTOrthogonal.tBlockDiag`, `tMul_hCatFamily_tTranspose_self`,
   `takeLateral_tMul_left`, and `tTranspose_takeLateral_tMul_dropLateral`.

## Source correspondence

- `elsarticle-template-num.tex`, Section 2 (lines 140--412):
  - Slices, tubes, conjugation (lines 143--146): `frontalSlice`, `lateralSlice`, `tube`, `tConj`.
  - Range (Definition 3 , lines 215--218): `tRange`, `mem_tRange_iff`.
  - Block tensors & Lemma 1 (Definition 4, lines 220--267): `blockTensor2x2` (via
    `Matrix.tConcat1`/`Matrix.tConcat2`), `blockTensor2x2_tMul_tConcat1`.
  - Lemma 3 (, lines 303--325): `tCirc_algebra_properties`.
  - Algorithm 1 (, lines 392--411): `fastTProduct_eq_tMul`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_04989

/-! ### 1. Frontal slices, lateral slices, tubes, conjugation, range, and Algorithm 1 -/

/-- The `k`-th frontal slice `X^{(k)} ∈ Matrix (Fin n₁) (Fin n₂) R` of a third-order tensor `X`
(Section 2, line 143). -/
def frontalSlice {n₁ n₂ n₃ : ℕ} {R : Type*}
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (k : Fin n₃) : Matrix (Fin n₁) (Fin n₂) R :=
  X k

theorem frontalSlice_def {n₁ n₂ n₃ : ℕ} {R : Type*}
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (k : Fin n₃) :
    frontalSlice X k = X k := by rfl

@[simp, grind =]
theorem frontalSlice_apply {n₁ n₂ n₃ : ℕ} {R : Type*}
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
    frontalSlice X k i j = X k i j := by rfl

/-- The `j`-th lateral slice `X(:, j, :)` of `X`, viewed as a `n₁ × 1 × n₃` tensor
(Section 2, line 143). -/
def lateralSlice {n₁ n₂ n₃ : ℕ} {R : Type*}
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (j : Fin n₂) :
    Fin n₃ → Matrix (Fin n₁) (Fin 1) R :=
  fun k ↦ Matrix.of fun i _ ↦ X k i j

theorem lateralSlice_def {n₁ n₂ n₃ : ℕ} {R : Type*}
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (j : Fin n₂) :
    lateralSlice X j = fun k ↦ Matrix.of fun i _ ↦ X k i j := by rfl

@[simp, grind =]
theorem lateralSlice_apply {n₁ n₂ n₃ : ℕ} {R : Type*}
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (j : Fin n₂) (k : Fin n₃)
    (i : Fin n₁) (u : Fin 1) :
    lateralSlice X j k i u = X k i j := by rfl

/-- The `(i, j)`-th mode-3 tube `X(i, j, :) : Fin n₃ → R` of `X` (Section 2, line 143). -/
def tube {n₁ n₂ n₃ : ℕ} {R : Type*}
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (i : Fin n₁) (j : Fin n₂) : Fin n₃ → R :=
  fun k ↦ X k i j

theorem tube_def {n₁ n₂ n₃ : ℕ} {R : Type*}
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (i : Fin n₁) (j : Fin n₂) :
    tube X i j = fun k ↦ X k i j := by rfl

@[simp, grind =]
theorem tube_apply {n₁ n₂ n₃ : ℕ} {R : Type*}
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    tube X i j k = X k i j := by rfl

theorem tube_eq_zero_iff {n₁ n₂ n₃ : ℕ} {R : Type*} [Zero R]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R} {i : Fin n₁} {j : Fin n₂} :
    tube X i j = 0 ↔ ∀ k : Fin n₃, X k i j = 0 :=
  ⟨fun h k ↦ congrFun h k, fun h ↦ funext h⟩

/-- Componentwise complex conjugation `conj(Y)` of a third-order tensor (Section 2, line 145). -/
def tConj {n₁ n₂ n₃ : ℕ} {R : Type*} [Star R]
    (Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R :=
  fun k ↦ (Y k).map star

theorem tConj_def {n₁ n₂ n₃ : ℕ} {R : Type*} [Star R]
    (Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) :
    tConj Y = fun k ↦ (Y k).map star := by rfl

@[simp, grind =]
theorem tConj_apply {n₁ n₂ n₃ : ℕ} {R : Type*} [Star R]
    (Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :
    tConj Y k i j = star (Y k i j) := by rfl

/-- Tensor-product range `Range(A) = { A * X | X ∈ R^{n₂ × n₄ × n₃} }` (Definition 3 ,
lines 215--218). -/
def tRange {n₁ n₂ n₃ : ℕ} {R : Type*} [Semiring R] (n₄ : ℕ)
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) : Set (Fin n₃ → Matrix (Fin n₁) (Fin n₄) R) :=
  Set.range (fun X : Fin n₃ → Matrix (Fin n₂) (Fin n₄) R ↦ Matrix.tMul A X)

theorem tRange_def {n₁ n₂ n₃ : ℕ} {R : Type*} [Semiring R] (n₄ : ℕ)
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) :
    tRange n₄ A = Set.range (fun X : Fin n₃ → Matrix (Fin n₂) (Fin n₄) R ↦ Matrix.tMul A X) := by
  rfl

@[simp]
theorem mem_tRange_iff {n₁ n₂ n₄ n₃ : ℕ} {R : Type*} [Semiring R]
    {A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R} {Y : Fin n₃ → Matrix (Fin n₁) (Fin n₄) R} :
    Y ∈ tRange n₄ A ↔ ∃ X : Fin n₃ → Matrix (Fin n₂) (Fin n₄) R, Matrix.tMul A X = Y := by
  exact Iff.rfl

/-- Fast half-spectrum Fourier T-product (Algorithm 1 , lines 392--411) equals
`Matrix.tMul X Y`. -/
theorem fastTProduct_eq_tMul {n₁ n₂ n₄ n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (Y : Fin n₃ → Matrix (Fin n₂) (Fin n₄) ℝ) :
    Matrix.tIfftReal (Matrix.tConjSymmLift fun ξ ↦ Matrix.tFftReal X ξ * Matrix.tFftReal Y ξ) =
      Matrix.tMul X Y :=
  (Matrix.tMul_eq_tIfftReal_tConjSymmLift X Y).symm

/-! ### 2. T-product powers and Lemma 3 (`tCirc` algebra) -/

/-- Non-negative T-product power `X^k` for a square tensor `X : Fin n₃ → Matrix (Fin n) (Fin n) R`
with `[NeZero n₃]`: `X^0 = Matrix.tIdentity (Fin n) n₃ R` and `X^(k + 1) = X^k * X`. -/
def tPow {n n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n) (Fin n) R) : ℕ → Fin n₃ → Matrix (Fin n) (Fin n) R
  | 0 => Matrix.tIdentity (Fin n) n₃ R
  | k + 1 => Matrix.tMul (tPow X k) X

@[simp, grind =]
theorem tPow_zero {n n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n) (Fin n) R) :
    tPow X 0 = Matrix.tIdentity (Fin n) n₃ R := by rfl

@[simp, grind =]
theorem tPow_succ {n n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n) (Fin n) R) (k : ℕ) :
    tPow X (k + 1) = Matrix.tMul (tPow X k) X := by rfl

theorem tPow_one {n n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n) (Fin n) R) :
    tPow X 1 = X := by
  rw [tPow_succ, tPow_zero, Matrix.tIdentity_tMul]

theorem tPow_succ' {n n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n) (Fin n) R) (k : ℕ) :
    tPow X (k + 1) = Matrix.tMul X (tPow X k) := by
  induction k with
  | zero => rw [tPow_one, tPow_zero, Matrix.tMul_tIdentity]
  | succ k ih => conv_lhs => rw [tPow_succ, ih, Matrix.tMul_assoc, ← tPow_succ]

theorem tPow_add {n n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n) (Fin n) R) (a b : ℕ) :
    tPow X (a + b) = Matrix.tMul (tPow X a) (tPow X b) := by
  induction b with
  | zero => simp [Matrix.tMul_tIdentity]
  | succ b ih => rw [← add_assoc, tPow_succ, ih, tPow_succ, Matrix.tMul_assoc]

theorem tPow_mul {n n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n) (Fin n) R) (a b : ℕ) :
    tPow X (a * b) = tPow (tPow X a) b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, tPow_add, ih, tPow_succ]

@[simp]
theorem tCirc_tPow {n n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    (X : Fin n₃ → Matrix (Fin n) (Fin n) R) (k : ℕ) :
    Matrix.tCirc (tPow X k) = Matrix.tCirc X ^ k := by
  induction k with
  | zero => rw [tPow_zero, Matrix.tCirc_tIdentity, pow_zero]
  | succ k ih => rw [tPow_succ, Matrix.tCirc_tMul, ih, pow_succ]

@[simp]
theorem tComplexOfReal_tPow {n n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix.tComplexOfReal (tPow X k) = tPow (Matrix.tComplexOfReal X) k := by
  induction k with
  | zero => simp [Matrix.tComplexOfReal_tIdentity]
  | succ k ih => simp [Matrix.tComplexOfReal_tMul, ih]

@[simp]
theorem tFft_tPow {n n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (k : Fin n₃) :
    Matrix.tFft (tPow X m) k = Matrix.tFft X k ^ m := by
  induction m with
  | zero => simp [Matrix.tFft_tIdentity]
  | succ m ih => rw [tPow_succ, Matrix.tFft_tMul, ih, pow_succ]

@[simp]
theorem tFftReal_tPow {n n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (k : Fin n₃) :
    Matrix.tFftReal (tPow X m) k = Matrix.tFftReal X k ^ m := by
  rw [Matrix.tFftReal_def, tComplexOfReal_tPow, tFft_tPow, Matrix.tFftReal_def]

/-- **Lemma 3 (, lines 303--325)**: Algebraic homomorphism properties of
`Matrix.tCirc`: multiplicativity, transposition, powers, and linearity. -/
theorem tCirc_algebra_properties {n₁ n₂ n₄ n₃ : ℕ} [NeZero n₃] {R : Type*} [CommRing R] :
    (∀ (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (B : Fin n₃ → Matrix (Fin n₂) (Fin n₄) R),
        Matrix.tCirc (Matrix.tMul A B) = Matrix.tCirc A * Matrix.tCirc B) ∧
      (∀ A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R,
        Matrix.tCirc (Matrix.tTranspose A) = (Matrix.tCirc A)ᵀ) ∧
      (∀ (A : Fin n₃ → Matrix (Fin n₁) (Fin n₁) R) (k : ℕ),
        Matrix.tCirc (tPow A k) = Matrix.tCirc A ^ k) ∧
      (∀ (a b : R) (A B : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R),
        Matrix.tCirc (a • A + b • B) = a • Matrix.tCirc A + b • Matrix.tCirc B) :=
  ⟨fun A B ↦ Matrix.tCirc_tMul A B,
   fun A ↦ Matrix.tCirc_tTranspose A,
   fun A k ↦ tCirc_tPow A k,
   fun a b A B ↦ by rw [Matrix.tCirc_add, Matrix.tCirc_smul, Matrix.tCirc_smul]⟩

/-! ### 3. Block tensor operations, Lemma 1, Krylov concatenations, and lateral slicing -/

/-- `2 × 2` block tensor `[[A, B]; [C, D]]` built from `Matrix.tConcat1` and `Matrix.tConcat2`
(Definition 4, lines 220--229). -/
def blockTensor2x2 {n₁ m₁ n₂ m₂ n₃ : ℕ} {R : Type*}
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (B : Fin n₃ → Matrix (Fin n₁) (Fin m₂) R)
    (C : Fin n₃ → Matrix (Fin m₁) (Fin n₂) R) (D : Fin n₃ → Matrix (Fin m₁) (Fin m₂) R) :
    Fin n₃ → Matrix (Fin (n₁ + m₁)) (Fin (n₂ + m₂)) R :=
  Matrix.tConcat1 (Matrix.tConcat2 A B) (Matrix.tConcat2 C D)

theorem blockTensor2x2_def {n₁ m₁ n₂ m₂ n₃ : ℕ} {R : Type*}
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (B : Fin n₃ → Matrix (Fin n₁) (Fin m₂) R)
    (C : Fin n₃ → Matrix (Fin m₁) (Fin n₂) R) (D : Fin n₃ → Matrix (Fin m₁) (Fin m₂) R) :
    blockTensor2x2 A B C D = Matrix.tConcat1 (Matrix.tConcat2 A B) (Matrix.tConcat2 C D) := by rfl

theorem tTranspose_blockTensor2x2 {n₁ m₁ n₂ m₂ n₃ : ℕ} {R : Type*}
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (B : Fin n₃ → Matrix (Fin n₁) (Fin m₂) R)
    (C : Fin n₃ → Matrix (Fin m₁) (Fin n₂) R) (D : Fin n₃ → Matrix (Fin m₁) (Fin m₂) R) :
    Matrix.tTranspose (blockTensor2x2 A B C D) =
      blockTensor2x2 (Matrix.tTranspose A) (Matrix.tTranspose C)
        (Matrix.tTranspose B) (Matrix.tTranspose D) := by
  ext k i j
  obtain ⟨i' | i', rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j' | j', rfl⟩ := finSumFinEquiv.surjective j <;>
    simp [blockTensor2x2_def, Matrix.tTranspose_apply, Matrix.tConcat1_castAdd,
      Matrix.tConcat1_natAdd, Matrix.tConcat2_castAdd, Matrix.tConcat2_natAdd]

/-- **Lemma 1 (lines 230--267)**: all four block T-product identities. -/
theorem blockTensor_tMul_properties {n l s p n₃ : ℕ} {R : Type*} [Semiring R] :
    (∀ (F : Fin n₃ → Matrix (Fin n) (Fin n) R) (A : Fin n₃ → Matrix (Fin n) (Fin s) R)
        (B : Fin n₃ → Matrix (Fin n) (Fin p) R),
        Matrix.tMul F (Matrix.tConcat2 A B) =
          Matrix.tConcat2 (Matrix.tMul F A) (Matrix.tMul F B)) ∧
      (∀ (C : Fin n₃ → Matrix (Fin s) (Fin n) R) (D : Fin n₃ → Matrix (Fin p) (Fin n) R)
        (F : Fin n₃ → Matrix (Fin n) (Fin n) R),
        Matrix.tMul (Matrix.tConcat1 C D) F =
          Matrix.tConcat1 (Matrix.tMul C F) (Matrix.tMul D F)) ∧
      (∀ (A : Fin n₃ → Matrix (Fin n) (Fin s) R) (B : Fin n₃ → Matrix (Fin n) (Fin p) R)
        (C : Fin n₃ → Matrix (Fin s) (Fin n) R) (D : Fin n₃ → Matrix (Fin p) (Fin n) R),
        Matrix.tMul (Matrix.tConcat2 A B) (Matrix.tConcat1 C D) =
          Matrix.tMul A C + Matrix.tMul B D) ∧
      (∀ (A₁ : Fin n₃ → Matrix (Fin n) (Fin s) R) (B₁ : Fin n₃ → Matrix (Fin n) (Fin p) R)
        (A₂ : Fin n₃ → Matrix (Fin l) (Fin s) R) (B₂ : Fin n₃ → Matrix (Fin l) (Fin p) R)
        (C : Fin n₃ → Matrix (Fin s) (Fin n) R) (D : Fin n₃ → Matrix (Fin p) (Fin n) R),
        Matrix.tMul (blockTensor2x2 A₁ B₁ A₂ B₂) (Matrix.tConcat1 C D) =
          Matrix.tConcat1 (Matrix.tMul A₁ C + Matrix.tMul B₁ D)
            (Matrix.tMul A₂ C + Matrix.tMul B₂ D)) :=
  ⟨fun F A B ↦ Matrix.tMul_tConcat2 F A B,
   fun C D F ↦ Matrix.tConcat1_tMul C D F,
   fun A B C D ↦ Matrix.tConcat2_tMul_tConcat1 A B C D,
   fun A₁ B₁ A₂ B₂ C D ↦ by
     rw [blockTensor2x2_def, Matrix.tConcat1_tMul, Matrix.tConcat2_tMul_tConcat1,
       Matrix.tConcat2_tMul_tConcat1]⟩

/-- Multi-block horizontal concatenation `[F 0, F 1, ..., F (p - 1)]` along mode 2. -/
def hCatFamily {n₁ r p n₃ : ℕ} {R : Type*}
    (F : Fin p → Fin n₃ → Matrix (Fin n₁) (Fin r) R) :
    Fin n₃ → Matrix (Fin n₁) (Fin (p * r)) R :=
  fun k ↦ Matrix.of fun i j ↦ F (finProdFinEquiv.symm j).1 k i (finProdFinEquiv.symm j).2

theorem hCatFamily_def {n₁ r p n₃ : ℕ} {R : Type*}
    (F : Fin p → Fin n₃ → Matrix (Fin n₁) (Fin r) R) :
    hCatFamily F =
      fun k ↦ Matrix.of fun i j ↦ F (finProdFinEquiv.symm j).1 k i (finProdFinEquiv.symm j).2 :=
  by rfl

@[simp, grind =]
theorem hCatFamily_apply {n₁ r p n₃ : ℕ} {R : Type*}
    (F : Fin p → Fin n₃ → Matrix (Fin n₁) (Fin r) R)
    (k : Fin n₃) (i : Fin n₁) (a : Fin p) (b : Fin r) :
    hCatFamily F k i (finProdFinEquiv (a, b)) = F a k i b := by
  change F (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1 k i
      (finProdFinEquiv.symm (finProdFinEquiv (a, b))).2 = F a k i b
  rw [Equiv.symm_apply_apply]

/-- Block-diagonal third-order tensor `diag(X 0, ..., X (p - 1))` along modes 1 and 2. -/
def tBlockDiag {n r p n₃ : ℕ} {R : Type*} [Zero R]
    (X : Fin p → Fin n₃ → Matrix (Fin n) (Fin r) R) :
    Fin n₃ → Matrix (Fin (p * n)) (Fin (p * r)) R :=
  fun k ↦ Matrix.of fun i j ↦
    let pi := finProdFinEquiv.symm i
    let pj := finProdFinEquiv.symm j
    if pi.1 = pj.1 then X pi.1 k pi.2 pj.2 else 0

theorem tBlockDiag_def {n r p n₃ : ℕ} {R : Type*} [Zero R]
    (X : Fin p → Fin n₃ → Matrix (Fin n) (Fin r) R) :
    tBlockDiag X = fun k ↦ Matrix.of fun i j ↦
      let pi := finProdFinEquiv.symm i
      let pj := finProdFinEquiv.symm j
      if pi.1 = pj.1 then X pi.1 k pi.2 pj.2 else 0 := by rfl

@[simp, grind =]
theorem tBlockDiag_apply {n r p n₃ : ℕ} {R : Type*} [Zero R]
    (X : Fin p → Fin n₃ → Matrix (Fin n) (Fin r) R) (k : Fin n₃)
    (a : Fin p) (i : Fin n) (b : Fin p) (j : Fin r) :
    tBlockDiag X k (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) =
      if a = b then X a k i j else 0 := by
  change (if (finProdFinEquiv.symm (finProdFinEquiv (a, i))).1 =
        (finProdFinEquiv.symm (finProdFinEquiv (b, j))).1 then
      X (finProdFinEquiv.symm (finProdFinEquiv (a, i))).1 k
        (finProdFinEquiv.symm (finProdFinEquiv (a, i))).2
        (finProdFinEquiv.symm (finProdFinEquiv (b, j))).2 else 0) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Extract the leading `r` lateral slices (`0 .. r - 1`) of `X` when `r ≤ n₂`. -/
def takeLateral {n₁ n₂ n₃ : ℕ} {R : Type*} (r : ℕ) (hr : r ≤ n₂)
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) :
    Fin n₃ → Matrix (Fin n₁) (Fin r) R :=
  fun k ↦ (X k).submatrix id (Fin.castLE hr)

theorem takeLateral_def {n₁ n₂ n₃ : ℕ} {R : Type*} (r : ℕ) (hr : r ≤ n₂)
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) :
    takeLateral r hr X = fun k ↦ (X k).submatrix id (Fin.castLE hr) := by rfl

@[simp, grind =]
theorem takeLateral_apply {n₁ n₂ n₃ : ℕ} {R : Type*} (r : ℕ) (hr : r ≤ n₂)
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) (k : Fin n₃) (i : Fin n₁) (j : Fin r) :
    takeLateral r hr X k i j = X k i (Fin.castLE hr j) := by rfl

/-- Extract the trailing `n₂ - r` lateral slices (`r .. n₂ - 1`) of `X` when `r ≤ n₂`. -/
def dropLateral {n₁ n₂ n₃ : ℕ} {R : Type*} (r : ℕ) (hr : r ≤ n₂)
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) :
    Fin n₃ → Matrix (Fin n₁) (Fin (n₂ - r)) R :=
  fun k ↦ (X k).submatrix id fun j : Fin (n₂ - r) ↦ ⟨r + j.1, by omega⟩

theorem dropLateral_def {n₁ n₂ n₃ : ℕ} {R : Type*} (r : ℕ) (hr : r ≤ n₂)
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R) :
    dropLateral r hr X =
      fun k ↦ (X k).submatrix id fun j : Fin (n₂ - r) ↦ ⟨r + j.1, by omega⟩ := by rfl

@[simp, grind =]
theorem dropLateral_apply {n₁ n₂ n₃ : ℕ} {R : Type*} (r : ℕ) (hr : r ≤ n₂)
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R)
    (k : Fin n₃) (i : Fin n₁) (j : Fin (n₂ - r)) :
    dropLateral r hr X k i j = X k i ⟨r + j.1, by omega⟩ := by rfl

@[simp]
theorem tMul_hCatFamily {n₁ n₂ r p n₃ : ℕ} {R : Type*} [Semiring R]
    (A : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R)
    (F : Fin p → Fin n₃ → Matrix (Fin n₂) (Fin r) R) :
    Matrix.tMul A (hCatFamily F) = hCatFamily (fun a ↦ Matrix.tMul A (F a)) := by
  ext m i j
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp [Matrix.tMul_entry]

theorem tMul_hCatFamily_tBlockDiag {n₁ r₁ r₂ p n₃ : ℕ} {R : Type*} [Semiring R]
    (F : Fin p → Fin n₃ → Matrix (Fin n₁) (Fin r₁) R)
    (G : Fin p → Fin n₃ → Matrix (Fin r₁) (Fin r₂) R) :
    Matrix.tMul (hCatFamily F) (tBlockDiag G) = hCatFamily (fun a ↦ Matrix.tMul (F a) (G a)) := by
  ext m i j
  obtain ⟨⟨b, c⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [hCatFamily_apply, Matrix.tMul_entry]
  have hsum (d : Fin n₃) :
      ∑ l : Fin (p * r₁), hCatFamily F (m - d) i l *
          tBlockDiag G d l (finProdFinEquiv (b, c)) =
        ∑ l₁ : Fin r₁, F b (m - d) i l₁ * G b d l₁ c := by
    rw [← Fintype.sum_equiv finProdFinEquiv _ _ fun x ↦ by
      rw [hCatFamily_apply, tBlockDiag_apply]]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
    · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun l₁ _ ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, mul_zero]
    · exact fun hm ↦ absurd (Finset.mem_univ b) hm
  simp_rw [hsum, Matrix.tMul_entry]

theorem tTranspose_tBlockDiag {n r p n₃ : ℕ} {R : Type*} [Zero R]
    (G : Fin p → Fin n₃ → Matrix (Fin n) (Fin r) R) :
    Matrix.tTranspose (tBlockDiag G) = tBlockDiag (fun a : Fin p ↦ Matrix.tTranspose (G a)) := by
  ext m i j
  obtain ⟨⟨a, ia⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b, jb⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Matrix.tTranspose_apply, tBlockDiag_apply]
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := fun h ↦ hab h.symm
    simp [hab, hba]

theorem tMul_tBlockDiag {n r s p n₃ : ℕ} {R : Type*} [Semiring R]
    (F : Fin p → Fin n₃ → Matrix (Fin n) (Fin r) R)
    (G : Fin p → Fin n₃ → Matrix (Fin r) (Fin s) R) :
    Matrix.tMul (tBlockDiag F) (tBlockDiag G) =
      tBlockDiag (fun a : Fin p ↦ Matrix.tMul (F a) (G a)) := by
  ext m i j
  obtain ⟨⟨a, ia⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b, jb⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [Matrix.tMul_entry, tBlockDiag_apply]
  have hsum (d : Fin n₃) :
      ∑ l : Fin (p * r), tBlockDiag F (m - d) (finProdFinEquiv (a, ia)) l *
          tBlockDiag G d l (finProdFinEquiv (b, jb)) =
        if a = b then ∑ l₁ : Fin r, F a (m - d) ia l₁ * G a d l₁ jb else 0 := by
    rw [← Fintype.sum_equiv finProdFinEquiv _ _ fun x ↦ by
      rw [tBlockDiag_apply, tBlockDiag_apply]]
    rw [Fintype.sum_prod_type]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single a]
      · simp
      · intro c _ hc
        refine Finset.sum_eq_zero fun l₁ _ ↦ ?_
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hc, zero_mul]
      · exact fun hm ↦ absurd (Finset.mem_univ a) hm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun l₁ _ ↦ ?_
      by_cases hac : a = c
      · subst hac; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hac, zero_mul]
  simp_rw [hsum]
  split_ifs
  · simp [Matrix.tMul_entry]
  · simp

theorem tBlockDiag_tIdentity (n p n₃ : ℕ) [NeZero n₃] {R : Type*} [Zero R] [One R] :
    tBlockDiag (fun _ : Fin p ↦ Matrix.tIdentity (Fin n) n₃ R) =
      Matrix.tIdentity (Fin (p * n)) n₃ R := by
  ext m i j
  obtain ⟨⟨a, ia⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b, jb⟩, rfl⟩ := finProdFinEquiv.surjective j
  by_cases hm : m = 0
  · subst hm
    simp only [tBlockDiag_apply, Matrix.tIdentity_apply, ↓reduceIte]
    by_cases hab : a = b
    · subst hab
      by_cases hij : ia = jb
      · subst hij; simp
      · have hne : finProdFinEquiv (a, ia) ≠ finProdFinEquiv (a, jb) := by
          intro h; exact hij (Prod.mk.inj (finProdFinEquiv.injective h)).2
        simp [hij, hne]
    · have hne : finProdFinEquiv (a, ia) ≠ finProdFinEquiv (b, jb) := by
        intro h; exact hab (Prod.mk.inj (finProdFinEquiv.injective h)).1
      simp [hab, hne]
  · simp [tBlockDiag_apply, Matrix.tIdentity_apply, hm]

/-- Block-diagonal repetition of a T-orthogonal tensor is T-orthogonal. -/
theorem isTOrthogonal_tBlockDiag {n n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    {V : Fin n₃ → Matrix (Fin n) (Fin n) R} (hV : Matrix.IsTOrthogonal V) (p : ℕ) :
    Matrix.IsTOrthogonal (tBlockDiag fun _ : Fin p ↦ V) := by
  rw [Matrix.isTOrthogonal_iff] at hV ⊢
  refine ⟨?_, ?_⟩
  · rw [tTranspose_tBlockDiag, tMul_tBlockDiag]
    simp only [hV.1, tBlockDiag_tIdentity]
  · rw [tTranspose_tBlockDiag, tMul_tBlockDiag]
    simp only [hV.2, tBlockDiag_tIdentity]

theorem tMul_hCatFamily_tTranspose_self {n₁ r p n₃ : ℕ} {R : Type*} [CommSemiring R]
    (F : Fin p → Fin n₃ → Matrix (Fin n₁) (Fin r) R) :
    Matrix.tMul (hCatFamily F) (Matrix.tTranspose (hCatFamily F)) =
      ∑ a : Fin p, Matrix.tMul (F a) (Matrix.tTranspose (F a)) := by
  ext m i j
  have hsum_rhs :
      (∑ a : Fin p, Matrix.tMul (F a) (Matrix.tTranspose (F a))) m i j =
        ∑ a : Fin p, Matrix.tMul (F a) (Matrix.tTranspose (F a)) m i j := by
    simp only [Finset.sum_apply, Matrix.sum_apply]
  rw [Matrix.tMul_entry, hsum_rhs]
  have hrhs_expand :
      (∑ a : Fin p, Matrix.tMul (F a) (Matrix.tTranspose (F a)) m i j) =
        ∑ d : Fin n₃, ∑ a : Fin p, ∑ b : Fin r, F a (m - d) i b * F a (-d) j b := by
    have h1 :
        (∑ a : Fin p, Matrix.tMul (F a) (Matrix.tTranspose (F a)) m i j) =
          ∑ a : Fin p, ∑ d : Fin n₃, ∑ b : Fin r, F a (m - d) i b * F a (-d) j b := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Matrix.tMul_entry, Matrix.tTranspose_apply, Matrix.transpose_apply]
    rw [h1]
    exact Finset.sum_comm
  rw [hrhs_expand]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun x : Fin p × Fin r ↦ F x.1 (m - d) i x.2 * F x.1 (-d) j x.2)
    (fun l : Fin (p * r) ↦
      hCatFamily F (m - d) i l * Matrix.tTranspose (hCatFamily F) d l j)
    fun ⟨a, b⟩ ↦ by
      simp only [hCatFamily_apply, Matrix.tTranspose_apply, Matrix.transpose_apply]]
  rw [Fintype.sum_prod_type]

theorem takeLateral_tMul_left {n₁ n₂ n₄ n₃ : ℕ} {R : Type*} [Semiring R]
    (k : ℕ) (hk : k ≤ n₄)
    (Q : Fin n₃ → Matrix (Fin n₁) (Fin n₂) R)
    (U : Fin n₃ → Matrix (Fin n₂) (Fin n₄) R) :
    takeLateral k hk (Matrix.tMul Q U) = Matrix.tMul Q (takeLateral k hk U) := by
  ext m i j
  simp [takeLateral_apply, Matrix.tMul_entry]

theorem tTranspose_takeLateral_tMul_dropLateral {n₁ n₃ : ℕ} [NeZero n₃] {R : Type*} [Semiring R]
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) R} (hU : Matrix.IsTOrthonormalCols U)
    (r : ℕ) (hr : r ≤ n₁) :
    Matrix.tMul (Matrix.tTranspose (takeLateral r hr U)) (dropLateral r hr U) = 0 := by
  ext m a b
  have horth :=
    congrFun₂ (congrArg (fun T ↦ T m) (Matrix.isTOrthonormalCols_iff.mp hU))
      (Fin.castLE hr a) ⟨r + b.1, by omega⟩
  have hne : (Fin.castLE hr a : Fin n₁) ≠ ⟨r + b.1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [Matrix.tIdentity_apply] at horth
  split_ifs at horth with hm
  · simp only [Matrix.one_apply, hne, ↓reduceIte] at horth
    simpa [Matrix.tMul_entry, Matrix.tTranspose_apply, takeLateral_apply, dropLateral_apply]
      using horth
  · simp only [Matrix.zero_apply] at horth
    simpa [Matrix.tMul_entry, Matrix.tTranspose_apply, takeLateral_apply, dropLateral_apply]
      using horth

end Papers.arxiv_2504_04989
