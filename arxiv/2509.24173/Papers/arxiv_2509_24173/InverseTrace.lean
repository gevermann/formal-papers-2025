module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun
   Nam, Si-Hyeon Lee, "Fundamental Limit of Discrete Distribution Estimation under
   Utility-Optimized Local Differential Privacy", arXiv:2509.24173 (v1),
   https://arxiv.org/abs/2509.24173, DOI: https://doi.org/10.1109/TIFS.2026.3696567. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Extended-Real Inverse Trace and Block Schur-Complement Bounds

This module formalizes the extended-real inverse trace $\mathrm{tr}_{-1}(A) \in [0, \infty]$ of a
square matrix $A$, its invariance under orthogonal change of basis, Loewner anti-monotonicity,
block-matrix Schur-complement inverse trace inequalities, and arithmetic-harmonic mean trace bounds
from `arXiv:2509.24173v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_24173.trInv`: the extended-real inverse trace $\mathrm{tr}_{-1}(A) \in
  [0, \infty]$ of a square matrix $A$.
- `Papers.arxiv_2509_24173.trInv_transpose_mul_mul`: invariance of $\mathrm{tr}_{-1}(A)$ under
  conjugation by an orthogonal matrix.
- `Papers.arxiv_2509_24173.trInv_anti_of_sub_posSemidef`: Loewner anti-monotonicity
  $A \preceq B \implies \mathrm{tr}_{-1}(B) \le \mathrm{tr}_{-1}(A)$.
- `Papers.arxiv_2509_24173.trInv_fromBlocks_ge_add` and
  `Papers.arxiv_2509_24173.sum_trInv_principal_le_trInv`: block-matrix inverse trace inequalities
  $\mathrm{tr}_{-1}(A) \ge \sum_i \mathrm{tr}_{-1}(B_i)$.
- `Papers.arxiv_2509_24173.div_sq_trace_le_trInv` and
  `Papers.arxiv_2509_24173.sum_sq_card_div_trace_le_trInv`: arithmetic-harmonic mean trace
  inequalities $\mathrm{tr}_{-1}(B) \ge d^2 / \mathrm{tr}(B)$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2509.24173v1`):

- Section I-C (page 2, line 197, $\mathrm{tr}_{-1}$): `trInv`.
- Section V-A, Remark 4: `trInv_transpose_mul_mul`,
  `trInv_submatrix_equiv`.
- Section V-C, eq. (50) and Appendix C-E, eq. (91): `trInv_anti_of_sub_posSemidef`,
  `trInv_fromBlocks_ge_add`,
  `sum_trInv_principal_le_trInv`, `div_sq_trace_le_trInv`, `sum_sq_card_div_trace_le_trInv`.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2509_24173

/-! ### Extended-Real Inverse Trace $\mathrm{tr}_{-1}(A)$ and Basis Invariance -/

/-- The extended-real inverse trace $\mathrm{tr}_{-1}(A) \in [0, \infty]$ of a square matrix $A$,
defined as $\mathrm{ENNReal.ofReal}(\mathrm{tr}(A^{-1}))$ when $A$ is positive definite and $\top$
otherwise. -/
noncomputable def trInv {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) : ℝ≥0∞ := by
  classical
  exact if A.PosDef then ENNReal.ofReal (A⁻¹).trace else ⊤

@[simp, grind =]
theorem trInv_of_posDef {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.PosDef) :
    trInv A = ENNReal.ofReal (A⁻¹).trace := by
  unfold trInv
  simp [hA]

@[simp, grind =]
theorem trInv_of_not_posDef {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : ¬ A.PosDef) :
    trInv A = ⊤ := by
  unfold trInv
  simp [hA]

@[simp]
theorem trInv_of_isEmpty {m : Type*} [Fintype m] [DecidableEq m] [IsEmpty m]
    (A : Matrix m m ℝ) :
    trInv A = 0 := by
  have hA : A.PosDef :=
    ⟨by ext i; exact isEmptyElim i, fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩
  rw [trInv_of_posDef hA]
  simp [Matrix.trace]

/-- Orthogonal conjugation preserves positive definiteness when $U^T U = I$ and $U U^T = I$. -/
theorem posDef_transpose_mul_mul_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℝ) (U : Matrix m n ℝ)
    (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1) :
    (Uᵀ * A * U).PosDef ↔ A.PosDef := by
  have hinjU : Function.Injective U.mulVec := by
    intro x y hxy
    have h1 := congrArg Uᵀ.mulVec hxy
    simpa [Matrix.mulVec_mulVec, hU1] using h1
  have hinjUT : Function.Injective Uᵀ.mulVec := by
    intro x y hxy
    have h1 := congrArg U.mulVec hxy
    simpa [Matrix.mulVec_mulVec, hU2] using h1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := h.conjTranspose_mul_mul_same (B := Uᵀ) hinjUT
    have heq : (Uᵀ)ᴴ * (Uᵀ * A * U) * Uᵀ = A := by
      calc
        (Uᵀ)ᴴ * (Uᵀ * A * U) * Uᵀ = (U * Uᵀ) * A * (U * Uᵀ) := by
          simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
        _ = A := by simp [hU2]
    rwa [heq] at h'
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      h.conjTranspose_mul_mul_same (B := U) hinjU

/-- Invariance of the inverse trace $\mathrm{tr}_{-1}(A)$ under orthogonal change of basis
$A \mapsto U^T A U$ when $U^T U = I$ and $U U^T = I$. -/
theorem trInv_transpose_mul_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℝ) (U : Matrix m n ℝ)
    (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1) :
    trInv (Uᵀ * A * U) = trInv A := by
  by_cases hA : A.PosDef
  · have hUAU : (Uᵀ * A * U).PosDef :=
      (posDef_transpose_mul_mul_iff A U hU1 hU2).mpr hA
    rw [trInv_of_posDef hUAU, trInv_of_posDef hA]
    have hAinv : A * A⁻¹ = 1 :=
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
    have hright : (Uᵀ * A * U) * (Uᵀ * A⁻¹ * U) = 1 := by
      calc
        (Uᵀ * A * U) * (Uᵀ * A⁻¹ * U) = Uᵀ * A * (U * Uᵀ) * A⁻¹ * U := by
          simp only [Matrix.mul_assoc]
        _ = Uᵀ * (A * A⁻¹) * U := by
          rw [hU2, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hAinv, Matrix.mul_one, hU1]
    have hinv_eq : (Uᵀ * A * U)⁻¹ = Uᵀ * A⁻¹ * U :=
      Matrix.inv_eq_right_inv hright
    have htr : ((Uᵀ * A * U)⁻¹).trace = (A⁻¹).trace := by
      rw [hinv_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
    rw [htr]
  · have hUAU : ¬ (Uᵀ * A * U).PosDef := by
      rwa [posDef_transpose_mul_mul_iff A U hU1 hU2]
    rw [trInv_of_not_posDef hUAU, trInv_of_not_posDef hA]

/-- Invariance of $\mathrm{tr}_{-1}(A)$ under reindexing by an equivalence $e : n \simeq m$. -/
@[simp]
theorem trInv_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℝ) (e : n ≃ m) :
    trInv (A.submatrix e e) = trInv A := by
  let U : Matrix m n ℝ := (1 : Matrix m m ℝ).submatrix id e
  have hU1 : Uᵀ * U = 1 := by
    ext i j
    simp [U, Matrix.mul_apply, Matrix.one_apply]
  have hU2 : U * Uᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, ← Equiv.sum_comp e.symm]
    simp [U, Matrix.one_apply]
  have heq : A.submatrix e e = Uᵀ * A * U := by
    ext i j
    simp [U, Matrix.mul_apply, Matrix.one_apply]
  rw [heq, trInv_transpose_mul_mul A U hU1 hU2]

/-! ### Variational Inequality, Loewner Monotonicity, and Block Schur Complement Bounds -/

private theorem dotProduct_mulVec_symm {m : Type*} [Fintype m] {M : Matrix m m ℝ}
    (hM : M.IsHermitian) (u v : m → ℝ) :
    dotProduct u (M *ᵥ v) = dotProduct v (M *ᵥ u) := by
  have hsymm : Mᵀ = M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]

/-- Variational bound for the inverse quadratic form of a positive definite matrix $A$:
$2 \langle v, x \rangle - \langle v, A v \rangle \le \langle x, A^{-1} x \rangle$ for all
$x, v \in \mathbb{R}^m$. -/
theorem two_mul_dotProduct_sub_le_inv_quad {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosDef) (x v : m → ℝ) :
    2 * dotProduct v x - dotProduct v (A *ᵥ v) ≤ dotProduct x (A⁻¹ *ᵥ x) := by
  let u : m → ℝ := A⁻¹ *ᵥ x
  have hAu : A *ᵥ u = x := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
      Matrix.one_mulVec]
  have hnonneg : 0 ≤ dotProduct (u - v) (A *ᵥ (u - v)) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (u - v)
  have hexpand :
      dotProduct (u - v) (A *ᵥ (u - v)) =
        dotProduct x (A⁻¹ *ᵥ x) - 2 * dotProduct v x + dotProduct v (A *ᵥ v) := by
    have hvu : dotProduct u (A *ᵥ v) = dotProduct v x := by
      rw [dotProduct_mulVec_symm hA.1 u v, hAu]
    have huu : dotProduct u x = dotProduct x (A⁻¹ *ᵥ x) := dotProduct_comm u x
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hvu, hAu, huu]
    ring
  linarith

/-- If $A$ is positive definite and $B - A$ is positive semidefinite, then $B$ is positive
definite and $\langle x, B^{-1} x \rangle \le \langle x, A^{-1} x \rangle$ for all $x$. -/
theorem inv_quad_le_of_posDef_of_sub_posSemidef {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℝ} (hA : A.PosDef) (hBA : (B - A).PosSemidef) (x : m → ℝ) :
    dotProduct x (B⁻¹ *ᵥ x) ≤ dotProduct x (A⁻¹ *ᵥ x) := by
  have hB : B.PosDef := by
    have hadd := hA.add_posSemidef hBA
    rwa [add_sub_cancel] at hadd
  let v : m → ℝ := B⁻¹ *ᵥ x
  have hBv : B *ᵥ v = x := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit),
      Matrix.one_mulVec]
  have hdiff : 0 ≤ dotProduct v ((B - A) *ᵥ v) := by
    simpa using hBA.dotProduct_mulVec_nonneg v
  have hAv_le : dotProduct v (A *ᵥ v) ≤ dotProduct x (B⁻¹ *ᵥ x) := by
    have hsub : dotProduct v ((B - A) *ᵥ v) = dotProduct x (B⁻¹ *ᵥ x) - dotProduct v (A *ᵥ v) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hBv, dotProduct_comm]
    linarith
  have hvar := two_mul_dotProduct_sub_le_inv_quad hA x v
  have hvx : dotProduct v x = dotProduct x (B⁻¹ *ᵥ x) := dotProduct_comm _ _
  linarith

/-- If $A$ is positive definite and $B - A$ is positive semidefinite, then
$\mathrm{tr}(B^{-1}) \le \mathrm{tr}(A^{-1})$. -/
theorem trace_inv_le_of_posDef_of_sub_posSemidef {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℝ} (hA : A.PosDef) (hBA : (B - A).PosSemidef) :
    (B⁻¹).trace ≤ (A⁻¹).trace := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hquad := inv_quad_le_of_posDef_of_sub_posSemidef hA hBA (Pi.single i 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hquad

/-- Loewner anti-monotonicity of $\mathrm{tr}_{-1}$: if $B - A$ is positive semidefinite
(i.e. $A \preceq B$), then $\mathrm{tr}_{-1}(B) \le \mathrm{tr}_{-1}(A)$. -/
theorem trInv_anti_of_sub_posSemidef {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℝ} (hBA : (B - A).PosSemidef) :
    trInv B ≤ trInv A := by
  by_cases hA : A.PosDef
  · have hB : B.PosDef := by
      have hadd := hA.add_posSemidef hBA
      rwa [add_sub_cancel] at hadd
    rw [trInv_of_posDef hB, trInv_of_posDef hA]
    exact ENNReal.ofReal_le_ofReal (trace_inv_le_of_posDef_of_sub_posSemidef hA hBA)
  · rw [trInv_of_not_posDef hA]
    exact le_top

/-- For any positive definite matrix $A$ and injective index map $e : k \to m$, each diagonal
entry of the inverse of the principal submatrix $A.\mathrm{submatrix}\,e\,e$ is bounded above by
the corresponding diagonal entry of $A^{-1}$. -/
theorem inv_diag_submatrix_le {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {A : Matrix m m ℝ} (hA : A.PosDef)
    {e : k → m} (he : Function.Injective e) (j : k) :
    ((A.submatrix e e)⁻¹) j j ≤ A⁻¹ (e j) (e j) := by
  let B : Matrix k k ℝ := A.submatrix e e
  have hB : B.PosDef := hA.submatrix he
  let E : Matrix m k ℝ := (1 : Matrix m m ℝ).submatrix id e
  let y : k → ℝ := Pi.single j 1
  let z : k → ℝ := B⁻¹ *ᵥ y
  have hBz : B *ᵥ z = y := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit),
      Matrix.one_mulVec]
  have hEBE : Eᵀ * A * E = B := by
    ext j₁ j₂
    simp [E, B, Matrix.mul_apply, Matrix.one_apply]
  have hEET : Eᵀ * E = 1 := by
    ext j₁ j₂
    simp [E, Matrix.mul_apply, Matrix.one_apply, he.eq_iff]
  have hEy : E *ᵥ y = Pi.single (e j) 1 := by
    ext i
    simp [E, y, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hzj : z j = B⁻¹ j j := by
    simp [z, y]
  have hvar := two_mul_dotProduct_sub_le_inv_quad hA (E *ᵥ y) (E *ᵥ z)
  have h1 : dotProduct (E *ᵥ z) (E *ᵥ y) = B⁻¹ j j := by
    rw [hEy]
    calc
      dotProduct (E *ᵥ z) (Pi.single (e j) 1) = (E *ᵥ z) (e j) := by
        simp [dotProduct, Pi.single_apply]
      _ = z j := by
        simp [E, Matrix.mulVec, dotProduct, Matrix.one_apply, he.eq_iff]
      _ = B⁻¹ j j := hzj
  have h2 : dotProduct (E *ᵥ z) (A *ᵥ (E *ᵥ z)) = B⁻¹ j j := by
    have hAEz : Eᵀ *ᵥ (A *ᵥ (E *ᵥ z)) = B *ᵥ z := by
      rw [← hEBE, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hquad : dotProduct (E *ᵥ z) (A *ᵥ (E *ᵥ z)) = dotProduct z (B *ᵥ z) := by
      calc
        dotProduct (E *ᵥ z) (A *ᵥ (E *ᵥ z))
          = dotProduct (z ᵥ* Eᵀ) (A *ᵥ (E *ᵥ z)) := by rw [Matrix.vecMul_transpose]
        _ = dotProduct z (Eᵀ *ᵥ (A *ᵥ (E *ᵥ z))) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = dotProduct z (B *ᵥ z) := by rw [hAEz]
    rw [hquad, hBz]
    simpa [y, dotProduct, Pi.single_apply] using hzj
  have h3 : dotProduct (E *ᵥ y) (A⁻¹ *ᵥ (E *ᵥ y)) = A⁻¹ (e j) (e j) := by
    rw [hEy]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  linarith

/-- Block matrix inverse trace inequality: for any block matrix
$A = \begin{bmatrix} B & C^T \\ C & D \end{bmatrix}$,
$\mathrm{tr}_{-1}(B) + \mathrm{tr}_{-1}(D) \le \mathrm{tr}_{-1}(A)$. -/
theorem trInv_fromBlocks_ge_add {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (B : Matrix m₁ m₁ ℝ) (C : Matrix m₂ m₁ ℝ)
    (D : Matrix m₂ m₂ ℝ) :
    trInv B + trInv D ≤ trInv (Matrix.fromBlocks B Cᵀ C D) := by
  let A := Matrix.fromBlocks B Cᵀ C D
  by_cases hA : A.PosDef
  · have hB_eq : A.submatrix Sum.inl Sum.inl = B := by ext i j; rfl
    have hD_eq : A.submatrix Sum.inr Sum.inr = D := by ext i j; rfl
    have hB : B.PosDef := hB_eq ▸ hA.submatrix Sum.inl_injective
    have hD : D.PosDef := hD_eq ▸ hA.submatrix Sum.inr_injective
    rw [trInv_of_posDef hB, trInv_of_posDef hD, trInv_of_posDef hA,
      ← ENNReal.ofReal_add hB.inv.posSemidef.trace_nonneg hD.inv.posSemidef.trace_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle1 : (B⁻¹).trace ≤ ∑ i : m₁, A⁻¹ (Sum.inl i) (Sum.inl i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa [hB_eq] using inv_diag_submatrix_le hA Sum.inl_injective i
    have hle2 : (D⁻¹).trace ≤ ∑ j : m₂, A⁻¹ (Sum.inr j) (Sum.inr j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simpa [hD_eq] using inv_diag_submatrix_le hA Sum.inr_injective j
    have htrA :
        (A⁻¹).trace =
          (∑ i : m₁, A⁻¹ (Sum.inl i) (Sum.inl i)) +
            (∑ j : m₂, A⁻¹ (Sum.inr j) (Sum.inr j)) :=
      Fintype.sum_sum_type _
    linarith
  · rw [trInv_of_not_posDef hA]
    exact le_top

/-- Three-block principal submatrix inverse trace inequality: for any matrix $A$ indexed by
$m_1 \oplus m_2 \oplus m_3$ with principal blocks $B_1, B_2, B_3$,
$\mathrm{tr}_{-1}(B_1) + \mathrm{tr}_{-1}(B_2) + \mathrm{tr}_{-1}(B_3) \le \mathrm{tr}_{-1}(A)$. -/
theorem sum_trInv_principal_le_trInv {m₁ m₂ m₃ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype m₃] [DecidableEq m₃]
    (A : Matrix ((m₁ ⊕ m₂) ⊕ m₃) ((m₁ ⊕ m₂) ⊕ m₃) ℝ) :
    trInv (A.submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl)) +
      trInv (A.submatrix (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)) +
      trInv (A.submatrix Sum.inr Sum.inr) ≤ trInv A := by
  by_cases hA : A.PosDef
  · let e₁ : m₁ → (m₁ ⊕ m₂) ⊕ m₃ := Sum.inl ∘ Sum.inl
    let e₂ : m₂ → (m₁ ⊕ m₂) ⊕ m₃ := Sum.inl ∘ Sum.inr
    let e₃ : m₃ → (m₁ ⊕ m₂) ⊕ m₃ := Sum.inr
    have he₁ : Function.Injective e₁ := Sum.inl_injective.comp Sum.inl_injective
    have he₂ : Function.Injective e₂ := Sum.inl_injective.comp Sum.inr_injective
    have he₃ : Function.Injective e₃ := Sum.inr_injective
    have hB1 : (A.submatrix e₁ e₁).PosDef := hA.submatrix he₁
    have hB2 : (A.submatrix e₂ e₂).PosDef := hA.submatrix he₂
    have hB3 : (A.submatrix e₃ e₃).PosDef := hA.submatrix he₃
    rw [trInv_of_posDef hB1, trInv_of_posDef hB2, trInv_of_posDef hB3, trInv_of_posDef hA,
      ← ENNReal.ofReal_add hB1.inv.posSemidef.trace_nonneg hB2.inv.posSemidef.trace_nonneg,
      ← ENNReal.ofReal_add
        (add_nonneg hB1.inv.posSemidef.trace_nonneg hB2.inv.posSemidef.trace_nonneg)
        hB3.inv.posSemidef.trace_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle1 : ((A.submatrix e₁ e₁)⁻¹).trace ≤ ∑ i : m₁, A⁻¹ (e₁ i) (e₁ i) :=
      Finset.sum_le_sum fun i _ ↦ inv_diag_submatrix_le hA he₁ i
    have hle2 : ((A.submatrix e₂ e₂)⁻¹).trace ≤ ∑ i : m₂, A⁻¹ (e₂ i) (e₂ i) :=
      Finset.sum_le_sum fun i _ ↦ inv_diag_submatrix_le hA he₂ i
    have hle3 : ((A.submatrix e₃ e₃)⁻¹).trace ≤ ∑ i : m₃, A⁻¹ (e₃ i) (e₃ i) :=
      Finset.sum_le_sum fun i _ ↦ inv_diag_submatrix_le hA he₃ i
    have htrA :
        (A⁻¹).trace =
          (∑ i : m₁, A⁻¹ (e₁ i) (e₁ i)) +
            (∑ i : m₂, A⁻¹ (e₂ i) (e₂ i)) +
            (∑ i : m₃, A⁻¹ (e₃ i) (e₃ i)) := by
      unfold Matrix.trace Matrix.diag
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      rfl
    linarith
  · rw [trInv_of_not_posDef hA]
    exact le_top

/-! ### Arithmetic-Harmonic Mean Trace Inequalities -/

/-- For any positive definite $d \times d$ matrix $B$, each diagonal entry satisfies
$1 \le B_{i, i} (B^{-1})_{i, i}$, and in fact $2 c - c^2 B_{i, i} \le (B^{-1})_{i, i}$ for all
$c \in \mathbb{R}$. -/
theorem two_mul_sub_sq_mul_diag_le_inv_diag {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : B.PosDef) (c : ℝ) (i : m) :
    2 * c - c ^ 2 * B i i ≤ (B⁻¹) i i := by
  have hvar :=
    two_mul_dotProduct_sub_le_inv_quad hB (Pi.single i 1) (c • Pi.single i 1)
  have h1 : dotProduct (c • Pi.single i 1) (Pi.single i 1) = c := by
    simp [dotProduct, Pi.single_apply]
  have h2 : dotProduct (c • Pi.single i 1) (B *ᵥ (c • Pi.single i 1)) = c ^ 2 * B i i := by
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hBi : dotProduct (Pi.single i 1) (B *ᵥ Pi.single i 1) = B i i := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hBi]
    ring
  have h3 : dotProduct (Pi.single i 1) (B⁻¹ *ᵥ Pi.single i 1) = (B⁻¹) i i := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  linarith

/-- Arithmetic-harmonic mean trace inequality for a positive definite matrix $B$ on a finite index
type $m$: $(\mathrm{card}\,m)^2 \le \mathrm{tr}(B) \cdot \mathrm{tr}(B^{-1})$. -/
theorem sq_card_le_trace_mul_trace_inv {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : B.PosDef) :
    (Fintype.card m : ℝ) ^ 2 ≤ B.trace * (B⁻¹).trace := by
  by_cases hcard : Fintype.card m = 0
  · rw [hcard, Nat.cast_zero, zero_pow two_ne_zero]
    exact mul_nonneg hB.posSemidef.trace_nonneg hB.inv.posSemidef.trace_nonneg
  · have hne : Nonempty m := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hcard)
    have htr_pos : 0 < B.trace := hB.trace_pos
    let c : ℝ := (Fintype.card m : ℝ) / B.trace
    have hsum :
        ∑ i : m, (2 * c - c ^ 2 * B i i) ≤ (B⁻¹).trace :=
      Finset.sum_le_sum fun i _ ↦ two_mul_sub_sq_mul_diag_le_inv_diag hB c i
    have hlhs :
        ∑ i : m, (2 * c - c ^ 2 * B i i) =
          (Fintype.card m : ℝ) ^ 2 / B.trace := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
      change (Fintype.card m : ℝ) * (2 * ((Fintype.card m : ℝ) / B.trace)) -
        ((Fintype.card m : ℝ) / B.trace) ^ 2 * B.trace =
        (Fintype.card m : ℝ) ^ 2 / B.trace
      field_simp [ne_of_gt htr_pos]
      ring
    rw [hlhs, div_le_iff₀ htr_pos] at hsum
    linarith

/-- For any positive definite matrix $B$ on a finite index type $m$,
$\frac{(\mathrm{card}\,m)^2}{\mathrm{tr}(B)} \le \mathrm{tr}(B^{-1})$. -/
theorem div_sq_trace_le_trace_inv {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : B.PosDef) :
    (Fintype.card m : ℝ) ^ 2 / B.trace ≤ (B⁻¹).trace := by
  by_cases hcard : Fintype.card m = 0
  · rw [hcard, Nat.cast_zero, zero_pow two_ne_zero, zero_div]
    exact hB.inv.posSemidef.trace_nonneg
  · have hne : Nonempty m := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hcard)
    have htr_pos : 0 < B.trace := hB.trace_pos
    rw [div_le_iff₀ htr_pos, mul_comm]
    exact sq_card_le_trace_mul_trace_inv hB

/-- Extended-real arithmetic-harmonic mean trace inequality: for any square matrix $B$ on a
finite index type $m$,
$\mathrm{ENNReal.ofReal}\left(\frac{(\mathrm{card}\,m)^2}{\mathrm{tr}(B)}\right) \le
\mathrm{tr}_{-1}(B)$. -/
theorem div_sq_trace_le_trInv {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℝ) :
    ENNReal.ofReal ((Fintype.card m : ℝ) ^ 2 / B.trace) ≤ trInv B := by
  by_cases hB : B.PosDef
  · rw [trInv_of_posDef hB]
    exact ENNReal.ofReal_le_ofReal (div_sq_trace_le_trace_inv hB)
  · rw [trInv_of_not_posDef hB]
    exact le_top

/-- Combined three-block principal submatrix and arithmetic-harmonic mean trace bound: for any
matrix $A$ indexed by $m_1 \oplus m_2 \oplus m_3$ with principal blocks $B_1, B_2, B_3$ of sizes
$d_1, d_2, d_3$,
$\sum_{i=1}^3 \mathrm{ENNReal.ofReal}(d_i^2 / \mathrm{tr}(B_i)) \le \mathrm{tr}_{-1}(A)$. -/
theorem sum_sq_card_div_trace_le_trInv {m₁ m₂ m₃ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype m₃] [DecidableEq m₃]
    (A : Matrix ((m₁ ⊕ m₂) ⊕ m₃) ((m₁ ⊕ m₂) ⊕ m₃) ℝ) :
    ENNReal.ofReal
        ((Fintype.card m₁ : ℝ) ^ 2 /
          (A.submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl)).trace) +
      ENNReal.ofReal
        ((Fintype.card m₂ : ℝ) ^ 2 /
          (A.submatrix (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)).trace) +
      ENNReal.ofReal
        ((Fintype.card m₃ : ℝ) ^ 2 / (A.submatrix Sum.inr Sum.inr).trace) ≤
      trInv A := by
  refine le_trans (add_le_add
    (add_le_add
      (div_sq_trace_le_trInv (A.submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl)))
      (div_sq_trace_le_trInv (A.submatrix (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr))))
    (div_sq_trace_le_trInv (A.submatrix Sum.inr Sum.inr))) ?_
  exact sum_trInv_principal_le_trInv A

end Papers.arxiv_2509_24173
