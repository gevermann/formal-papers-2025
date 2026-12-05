module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austen J. Nelson, Panayot S. Vassilevski,
   "Characterization of the near-null error components utilized in composite adaptive AMG
   solvers", arXiv:2509.09023, https://arxiv.org/abs/2509.09023. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Multigrid
public import PaperLib.NumericalAnalysis.LinearAlgebra.OptimalAMG
public import PaperLib.NumericalAnalysis.LinearAlgebra.SymmetrizedSmoother
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Foundations for Symmetric Preconditioner Composition and Near-Null Analysis

Foundational definitions and matrix inequalities on canonical `Matrix.PosDef`, `Matrix.PosSemidef`,
`Matrix.energyNorm`, `Matrix.energyOpNorm`, and `Matrix.rightSymmSmoother` carriers for
`arXiv:2509.09023` (*Characterization of the near-null error components utilized in composite
adaptive AMG solvers* by Austen J. Nelson and Panayot S. Vassilevski).

## Main declarations

- `Papers.arxiv_2509_09023.posSemidef_l2_opNorm_le_of_le`: Loewner monotonicity of the
  Euclidean `ℓ₂` operator norm on positive-semidefinite real matrices.
- `Papers.arxiv_2509_09023.le_l2_opNorm_mul_dotProduct_inv` and
  `Papers.arxiv_2509_09023.div_l2_opNorm_le_dotProduct_inv`: Rayleigh-type inverse lower
  bound `‖y‖ ^ 2 ≤ ‖B‖ * (y ⬝ᵥ (B⁻¹ *ᵥ y))` for positive-definite `B`.
- `Papers.arxiv_2509_09023.sq_apply_le_diag_mul_diag_of_posDef` and
  `Papers.arxiv_2509_09023.diag_le_l2_opNorm`: entrywise Cauchy–Schwarz and diagonal norm
  bounds for positive-definite real matrices.
- `Papers.arxiv_2509_09023.IsAConvergent`: `A`-norm contraction predicate
  `‖(I - B⁻¹ A) v‖_A ≤ ρ ‖v‖_A` with `0 ≤ ρ < 1` and `IsUnit B`, plus `energyOpNorm` and
  transpose-adjoint equivalences, `dotProduct_mulVec_sq_le`, and `isAConvergent_of_posDef_le`.
- `Papers.arxiv_2509_09023.posDef_add_transpose_sub_of_isAConvergent`,
  `Papers.arxiv_2509_09023.posDef_rightSymmSmoother_of_isAConvergent`, and
  `Papers.arxiv_2509_09023.isAConvergent_rightSymmSmoother`: positive definiteness,
  Loewner lower bound `A ≤ B̄₁`, and `A`-convergence of `B̄₁ = rightSymmSmoother A B₁` for any
  `A`-convergent solver `B₁` (Vassilevski [Vas08, Prop. 3.8]).

## Source correspondence

- `main.tex`, Section 1 and
  Section 2 (`\label{section: composition of solvers}`, Eq. `\eqref{symmetrized B_1}` and cited
  result Proposition 3.8 of Vassilevski [Vas08]).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_09023

open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace Matrix

section BasicMatrixHelpers

variable {n : Type*}

private lemma isSymm_of_posDef {A : Matrix n n ℝ} (hA : A.PosDef) : A.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hA.isHermitian

private lemma isSymm_of_posSemidef {A : Matrix n n ℝ} (hA : A.PosSemidef) : A.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hA.isHermitian

private lemma diag_pos_of_posDef {A : Matrix n n ℝ} (hA : A.PosDef) (i : n) : 0 < A i i := by
  simpa only [RCLike.zero_re, RCLike.re_to_real] using hA.diag_pos (i := i)

/-- Every off-diagonal squared entry of a positive-semidefinite real matrix satisfies
`A i j ^ 2 ≤ A i i * A j j`. -/
theorem sq_apply_le_diag_mul_diag_of_posSemidef {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (i j : n) : A i j ^ 2 ≤ A i i * A j j := by
  have h := hA.normSq_le i j
  simpa only [RCLike.normSq_eq_def', Real.norm_eq_abs, sq_abs, RCLike.re_to_real] using h

/-- Every off-diagonal squared entry of a positive-definite real matrix satisfies
`A i j ^ 2 ≤ A i i * A j j`. -/
theorem sq_apply_le_diag_mul_diag_of_posDef {A : Matrix n n ℝ} (hA : A.PosDef)
    (i j : n) : A i j ^ 2 ≤ A i i * A j j :=
  sq_apply_le_diag_mul_diag_of_posSemidef hA.posSemidef i j

section LoewnerDot

variable [Fintype n]

/-- Loewner order `A ≤ B` on real matrices with symmetric difference is equivalent to
`∀ v, v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)`. -/
theorem loewner_le_iff_dotProduct_mulVec {A B : Matrix n n ℝ} (hsymm : (B - A).IsSymm) :
    A ≤ B ↔ ∀ v : n → ℝ, dotProduct v (A *ᵥ v) ≤ dotProduct v (B *ᵥ v) := by
  rw [Matrix.le_iff]
  refine ⟨fun h v ↦ ?_, fun h ↦ ?_⟩
  · have hv := h.dotProduct_mulVec_nonneg v
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hv
    exact hv
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    exact h v

end LoewnerDot

variable [Fintype n] [DecidableEq n]

/-- Every diagonal entry of a positive-semidefinite real matrix is bounded by `‖A‖`. -/
theorem diag_le_l2_opNorm {A : Matrix n n ℝ} (hA : A.PosSemidef) (i : n) : A i i ≤ ‖A‖ := by
  have h1 := Matrix.norm_apply_le_l2_opNorm A i i
  rw [Real.norm_of_nonneg (by simpa using hA.diag_nonneg (i := i))] at h1
  exact h1

/-- On a nonempty index set, every positive-definite matrix has strictly positive `ℓ₂` norm. -/
theorem l2_opNorm_pos_of_posDef [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosDef) : 0 < ‖A‖ := by
  obtain ⟨i⟩ := ‹Nonempty n›
  exact lt_of_lt_of_le (diag_pos_of_posDef hA i) (diag_le_l2_opNorm hA.posSemidef i)

/-- Inner product of `WithLp.toLp 2 x` and `A.toEuclideanLin (WithLp.toLp 2 y)` equals
`x ⬝ᵥ (A *ᵥ y)`. -/
theorem inner_toEuclideanLin_toLp (A : Matrix n n ℝ) (x y : n → ℝ) :
    ⟪WithLp.toLp 2 x, A.toEuclideanLin (WithLp.toLp 2 y)⟫_ℝ = dotProduct x (A *ᵥ y) := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial,
    dotProduct, Matrix.mulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Squared `A.energyNorm` of `v : EuclideanSpace ℝ n` equals `v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)` when `A` is
positive semidefinite. -/
theorem energyNorm_sq_eq_dotProduct {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (v : EuclideanSpace ℝ n) :
    A.energyNorm v ^ 2 = dotProduct v.ofLp (A *ᵥ v.ofLp) := by
  rw [Matrix.energyNorm_def, RCLike.re_to_real]
  have hinner : ⟪v, A.toEuclideanLin v⟫_ℝ = dotProduct v.ofLp (A *ᵥ v.ofLp) := by
    have hin := inner_toEuclideanLin_toLp A v.ofLp v.ofLp
    rwa [WithLp.toLp_ofLp] at hin
  rw [hinner, Real.sq_sqrt]
  simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v.ofLp

/-- **Loewner monotonicity of the `ℓ₂` operator norm** on positive-semidefinite real matrices:
if `X.PosSemidef` and `X ≤ Y`, then `‖X‖ ≤ ‖Y‖`. -/
theorem posSemidef_l2_opNorm_le_of_le {X Y : Matrix n n ℝ} (hX : X.PosSemidef) (hXY : X ≤ Y) :
    ‖X‖ ≤ ‖Y‖ := by
  by_cases hn : Nonempty n
  · have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hX.isHermitian
    set b := hT.eigenvectorBasis finrank_euclideanSpace
    set idx : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
    set v : EuclideanSpace ℝ n := b idx
    have hv_norm : ‖v‖ = 1 := b.orthonormal.1 idx
    have hv_eig : X.toEuclideanLin v = hX.isHermitian.eigenvalues₀ idx • v :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace idx
    have hX_inner : ⟪v, X.toEuclideanLin v⟫_ℝ = ‖X‖ := by
      rw [hv_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one,
        ← hX.l2_opNorm_eq_eigenvalues₀_zero]
    have hXY_inner : ⟪v, X.toEuclideanLin v⟫_ℝ ≤ ⟪v, Y.toEuclideanLin v⟫_ℝ := by
      have hsub := (Matrix.le_iff.mp hXY).dotProduct_mulVec_nonneg v.ofLp
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hsub
      have hX_in := inner_toEuclideanLin_toLp X v.ofLp v.ofLp
      have hY_in := inner_toEuclideanLin_toLp Y v.ofLp v.ofLp
      rw [WithLp.toLp_ofLp] at hX_in hY_in
      rw [hX_in, hY_in]
      exact hsub
    have hY_inner : ⟪v, Y.toEuclideanLin v⟫_ℝ ≤ ‖Y‖ := by
      calc ⟪v, Y.toEuclideanLin v⟫_ℝ
        _ ≤ ‖v‖ * ‖Y.toEuclideanLin v‖ := real_inner_le_norm v (Y.toEuclideanLin v)
        _ ≤ ‖v‖ * (‖Y‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (Y.l2_opNorm_mulVec v) (norm_nonneg v)
        _ = ‖Y‖ := by rw [hv_norm]; ring
    exact hX_inner ▸ hXY_inner.trans hY_inner
  · have hE : IsEmpty n := not_nonempty_iff.mp hn
    have hX0 : X = 0 := Subsingleton.elim X 0
    have hY0 : Y = 0 := Subsingleton.elim Y 0
    simp [hX0, hY0]

/-- Every positive-semidefinite real matrix satisfies `B ≤ ‖B‖ • (1 : Matrix n n ℝ)` in the
Loewner order. -/
theorem posSemidef_le_l2_opNorm_smul_one {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    B ≤ ‖B‖ • (1 : Matrix n n ℝ) := by
  rw [loewner_le_iff_dotProduct_mulVec]
  · intro v
    let u : EuclideanSpace ℝ n := WithLp.toLp 2 v
    have h1 : dotProduct v (B *ᵥ v) = ⟪u, B.toEuclideanLin u⟫_ℝ :=
      (inner_toEuclideanLin_toLp B v v).symm
    have h2 : ⟪u, B.toEuclideanLin u⟫_ℝ ≤ ‖u‖ * ‖B.toEuclideanLin u‖ :=
      real_inner_le_norm u (B.toEuclideanLin u)
    have h3 : ‖B.toEuclideanLin u‖ ≤ ‖B‖ * ‖u‖ := B.l2_opNorm_mulVec u
    have h4 : ‖u‖ ^ 2 = dotProduct v v := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u, dotProduct, sq]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, h1, ← h4]
    calc ⟪u, B.toEuclideanLin u⟫_ℝ
      _ ≤ ‖u‖ * (‖B‖ * ‖u‖) := h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg u))
      _ = ‖B‖ * ‖u‖ ^ 2 := by ring
  · exact ((Matrix.isSymm_one.smul ‖B‖).sub (isSymm_of_posSemidef hB))

/-- Cleared-denominator inverse Rayleigh lower bound for positive-definite real matrices:
`y ⬝ᵥ y ≤ ‖B‖ * (y ⬝ᵥ (B⁻¹ *ᵥ y))`. -/
theorem le_l2_opNorm_mul_dotProduct_inv {B : Matrix n n ℝ} (hB : B.PosDef) (y : n → ℝ) :
    dotProduct y y ≤ ‖B‖ * dotProduct y (B⁻¹ *ᵥ y) := by
  by_cases hn : Nonempty n
  · have hnorm_pos : 0 < ‖B‖ := l2_opNorm_pos_of_posDef hB
    have hle : B ≤ ‖B‖ • (1 : Matrix n n ℝ) := posSemidef_le_l2_opNorm_smul_one hB.posSemidef
    have hinv_le : (‖B‖ • (1 : Matrix n n ℝ))⁻¹ ≤ B⁻¹ := hB.inv_le_inv hle
    have hinv_eq : (‖B‖ • (1 : Matrix n n ℝ))⁻¹ = ‖B‖⁻¹ • (1 : Matrix n n ℝ) :=
      Matrix.inv_eq_right_inv (by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
          mul_inv_cancel₀ hnorm_pos.ne', one_smul])
    rw [hinv_eq] at hinv_le
    have hsymm : (B⁻¹ - ‖B‖⁻¹ • (1 : Matrix n n ℝ)).IsSymm :=
      (isSymm_of_posDef hB.inv).sub (Matrix.isSymm_one.smul ‖B‖⁻¹)
    have hq := (loewner_le_iff_dotProduct_mulVec hsymm).mp hinv_le y
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hq
    calc dotProduct y y
      _ = ‖B‖ * (‖B‖⁻¹ * dotProduct y y) := by
          rw [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
      _ ≤ ‖B‖ * dotProduct y (B⁻¹ *ᵥ y) := mul_le_mul_of_nonneg_left hq hnorm_pos.le
  · have hE : IsEmpty n := not_nonempty_iff.mp hn
    have hy0 : y = 0 := Subsingleton.elim y 0
    simp [hy0]

/-- Division form of the inverse Rayleigh lower bound on a nonempty index set:
`‖y‖² / ‖B‖ ≤ y ⬝ᵥ (B⁻¹ *ᵥ y)`. -/
theorem div_l2_opNorm_le_dotProduct_inv [Nonempty n] {B : Matrix n n ℝ} (hB : B.PosDef)
    (y : n → ℝ) : dotProduct y y / ‖B‖ ≤ dotProduct y (B⁻¹ *ᵥ y) :=
  (div_le_iff₀ (l2_opNorm_pos_of_posDef hB)).mpr
    ((le_l2_opNorm_mul_dotProduct_inv hB y).trans_eq (mul_comm _ _))

end BasicMatrixHelpers

/-! ### `A`-convergence, energy operator norm, and symmetrized solvers -/

section AConvergence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A linear solver `B` is **`A`-convergent** with contraction factor `ρ ∈ [0, 1)` if `B` is
invertible and the error propagation matrix `E = 1 - B⁻¹ * A` contracts the `A`-energy norm by `ρ`:
`‖(1 - B⁻¹ * A) v‖_A ≤ ρ ‖v‖_A` for all `v`. -/
def IsAConvergent (A B : Matrix n n ℝ) (ρ : ℝ) : Prop :=
  IsUnit B ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ v : EuclideanSpace ℝ n, A.energyNorm ((1 - B⁻¹ * A).toEuclideanLin v) ≤ ρ * A.energyNorm v

/-- Definitional expansion of `IsAConvergent`. -/
theorem isAConvergent_def (A B : Matrix n n ℝ) (ρ : ℝ) :
    IsAConvergent A B ρ =
      (IsUnit B ∧ 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ v : EuclideanSpace ℝ n,
          A.energyNorm ((1 - B⁻¹ * A).toEuclideanLin v) ≤ ρ * A.energyNorm v) := by
  rfl

/-- Simplification characterization of `IsAConvergent`. -/
@[simp]
theorem isAConvergent_iff (A B : Matrix n n ℝ) (ρ : ℝ) :
    IsAConvergent A B ρ ↔
      IsUnit B ∧ 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ v : EuclideanSpace ℝ n,
          A.energyNorm ((1 - B⁻¹ * A).toEuclideanLin v) ≤ ρ * A.energyNorm v := by
  rfl

/-- Characterization of `IsAConvergent` via `Matrix.energyOpNorm`. -/
theorem isAConvergent_iff_energyOpNorm_le {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix n n ℝ) (ρ : ℝ) :
    IsAConvergent A B ρ ↔
      IsUnit B ∧ 0 ≤ ρ ∧ ρ < 1 ∧ Matrix.energyOpNorm A (1 - B⁻¹ * A) ≤ ρ := by
  refine ⟨fun ⟨hB, h0, h1, hbound⟩ ↦ ⟨hB, h0, h1, ?_⟩,
    fun ⟨hB, h0, h1, hop⟩ ↦ ⟨hB, h0, h1, fun v ↦ ?_⟩⟩
  · rw [Matrix.energyOpNorm_eq_sSup hA]
    refine Real.sSup_le (fun _ ⟨v, hv, hr⟩ ↦ hr ▸ ?_) h0
    have hv_pos : 0 < A.energyNorm v :=
      lt_of_le_of_ne (A.energyNorm_nonneg v) (Ne.symm ((A.energyNorm_eq_zero_iff hA).not.mpr hv))
    exact (div_le_iff₀ hv_pos).mpr (hbound v)
  · exact (Matrix.energyNorm_toEuclideanLin_le_energyOpNorm_mul hA (1 - B⁻¹ * A) v).trans
      (mul_le_mul_of_nonneg_right hop (A.energyNorm_nonneg v))

omit [DecidableEq n] in
/-- Cauchy–Schwarz inequality for a positive-semidefinite symmetric real matrix:
`(x ⬝ᵥ (A *ᵥ y)) ^ 2 ≤ energyQuad A x * energyQuad A y`. -/
theorem dotProduct_mulVec_sq_le {A : Matrix n n ℝ} (hA : A.PosSemidef) (hAsym : A.IsSymm)
    (x y : n → ℝ) :
    dotProduct x (A *ᵥ y) ^ 2 ≤ Matrix.energyQuad A x * Matrix.energyQuad A y := by
  let a : ℝ := Matrix.energyQuad A x
  let b : ℝ := dotProduct x (A *ᵥ y)
  let c : ℝ := Matrix.energyQuad A y
  have hq (r s : ℝ) : 0 ≤ r ^ 2 * a + 2 * r * s * b + s ^ 2 * c := by
    have hnn := hA.dotProduct_mulVec_nonneg (r • x + s • y)
    have hba : dotProduct y (A *ᵥ x) = b := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsym.eq, dotProduct_comm]
    rw [star_trivial] at hnn
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul] at hnn
    convert hnn using 1
    dsimp only [a, b, c, Matrix.energyQuad_apply]
    rw [hba]
    ring
  have hc_nn : 0 ≤ c := by
    simpa only [c, Matrix.energyQuad_apply, star_trivial] using hA.dotProduct_mulVec_nonneg y
  rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
  · have h0 := hq (2 * b) (-(a + 1))
    rw [← hc0] at h0
    have h0' : 0 ≤ -(4 * b ^ 2) := by convert h0 using 1; ring
    have hb0 : b ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg b)
    change b ^ 2 ≤ a * c
    rw [← hc0, mul_zero]
    exact hb0.le
  · have h0 := hq c (-b)
    have h1 : 0 ≤ c * (a * c - b ^ 2) := by convert h0 using 1; ring
    have h2 : 0 ≤ a * c - b ^ 2 := nonneg_of_mul_nonneg_right h1 hc_pos
    change b ^ 2 ≤ a * c
    linarith

private lemma energyOpNorm_one_sub_transpose_inv_mul_le {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix n n ℝ) :
    Matrix.energyOpNorm A (1 - (Bᵀ)⁻¹ * A) ≤ Matrix.energyOpNorm A (1 - B⁻¹ * A) := by
  set E : Matrix n n ℝ := 1 - B⁻¹ * A
  set E' : Matrix n n ℝ := 1 - (Bᵀ)⁻¹ * A
  have hAsym : A.IsSymm := isSymm_of_posDef hA
  have hAdj : A * E' = Eᵀ * A := Matrix.mul_one_sub_inv_transpose_mul hAsym B
  rw [Matrix.energyOpNorm_eq_sSup hA]
  refine Real.sSup_le (fun _ ⟨v, hv, hr⟩ ↦ hr ▸ ?_) (Matrix.energyOpNorm_nonneg A E)
  have hv_pos : 0 < A.energyNorm v :=
    lt_of_le_of_ne (A.energyNorm_nonneg v) (Ne.symm ((A.energyNorm_eq_zero_iff hA).not.mpr hv))
  refine (div_le_iff₀ hv_pos).mpr ?_
  by_cases hE'v : A.energyNorm (E'.toEuclideanLin v) = 0
  · rw [hE'v]
    exact mul_nonneg (Matrix.energyOpNorm_nonneg A E) (A.energyNorm_nonneg v)
  · have hE'v_pos : 0 < A.energyNorm (E'.toEuclideanLin v) :=
      lt_of_le_of_ne (A.energyNorm_nonneg _) (Ne.symm hE'v)
    have hpow4 :
        (A.energyNorm (E'.toEuclideanLin v) ^ 2) ^ 2 ≤
          (Matrix.energyOpNorm A E * A.energyNorm (E'.toEuclideanLin v)) ^ 2 *
            A.energyNorm v ^ 2 := by
      have hquad :
          A.energyNorm (E'.toEuclideanLin v) ^ 2 =
            dotProduct (E *ᵥ (E' *ᵥ v.ofLp)) (A *ᵥ v.ofLp) := by
        rw [energyNorm_sq_eq_dotProduct hA.posSemidef]
        change dotProduct (E' *ᵥ v.ofLp) (A *ᵥ (E' *ᵥ v.ofLp)) = _
        rw [Matrix.mulVec_mulVec, hAdj, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
      have hcs := dotProduct_mulVec_sq_le hA.posSemidef hAsym (E *ᵥ (E' *ᵥ v.ofLp)) v.ofLp
      rw [← hquad] at hcs
      have hE_bound :
          Matrix.energyQuad A (E *ᵥ (E' *ᵥ v.ofLp)) ≤
            (Matrix.energyOpNorm A E * A.energyNorm (E'.toEuclideanLin v)) ^ 2 := by
        have hlin :
            A.energyNorm (E.toEuclideanLin (E'.toEuclideanLin v)) ≤
              Matrix.energyOpNorm A E * A.energyNorm (E'.toEuclideanLin v) :=
          Matrix.energyNorm_toEuclideanLin_le_energyOpNorm_mul hA E (E'.toEuclideanLin v)
        have hsq := pow_le_pow_left₀ (A.energyNorm_nonneg _) hlin 2
        rw [energyNorm_sq_eq_dotProduct hA.posSemidef] at hsq
        exact hsq
      have hAv_sq : Matrix.energyQuad A v.ofLp = A.energyNorm v ^ 2 :=
        (energyNorm_sq_eq_dotProduct hA.posSemidef v).symm
      rw [hAv_sq] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hE_bound (sq_nonneg _))
    have hpow2 :
        A.energyNorm (E'.toEuclideanLin v) ^ 2 ≤
          (Matrix.energyOpNorm A E * A.energyNorm (E'.toEuclideanLin v)) * A.energyNorm v := by
      have hsq' :
          (A.energyNorm (E'.toEuclideanLin v) ^ 2) ^ 2 ≤
            ((Matrix.energyOpNorm A E * A.energyNorm (E'.toEuclideanLin v)) *
              A.energyNorm v) ^ 2 := by
        rwa [mul_pow]
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (mul_nonneg (Matrix.energyOpNorm_nonneg A E) (A.energyNorm_nonneg _))
          (A.energyNorm_nonneg _)) hsq'
    have hmul_le :
        A.energyNorm (E'.toEuclideanLin v) * A.energyNorm (E'.toEuclideanLin v) ≤
          (Matrix.energyOpNorm A E * A.energyNorm v) * A.energyNorm (E'.toEuclideanLin v) := by
      convert hpow2 using 1 <;> ring
    exact le_of_mul_le_mul_right hmul_le hE'v_pos

/-- In the `A`-energy operator norm, `1 - (Bᵀ)⁻¹ * A` and `1 - B⁻¹ * A` have the same norm
because they are `A`-adjoints of each other. -/
theorem energyOpNorm_one_sub_transpose_inv_mul_eq {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix n n ℝ) :
    Matrix.energyOpNorm A (1 - (Bᵀ)⁻¹ * A) = Matrix.energyOpNorm A (1 - B⁻¹ * A) := by
  refine le_antisymm (energyOpNorm_one_sub_transpose_inv_mul_le hA B) ?_
  simpa only [Matrix.transpose_transpose] using energyOpNorm_one_sub_transpose_inv_mul_le hA Bᵀ

/-- Transposing a solver preserves `A`-convergence with the exact same contraction factor. -/
theorem IsAConvergent.transpose {A B : Matrix n n ℝ} (hA : A.PosDef) {ρ : ℝ}
    (hB : IsAConvergent A B ρ) : IsAConvergent A Bᵀ ρ := by
  rw [isAConvergent_iff_energyOpNorm_le hA] at hB ⊢
  refine ⟨?_, hB.2.1, hB.2.2.1, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact B.isUnit_iff_isUnit_det.mp hB.1
  · rw [energyOpNorm_one_sub_transpose_inv_mul_eq hA B]
    exact hB.2.2.2

/-- Exact `A`-energy dissipation identity for a single iteration with solver `B`:
`‖v‖_A² - ‖(1 - B⁻¹ A) v‖_A² = u ⬝ᵥ ((Bᵀ + B - A) *ᵥ u)` where `u = B⁻¹ *ᵥ (A *ᵥ v)`. -/
theorem energyQuad_sub_one_sub_inv_mul {A : Matrix n n ℝ} (hA : A.IsSymm) {B : Matrix n n ℝ}
    (hB : IsUnit B) (v : n → ℝ) :
    Matrix.energyQuad A v - Matrix.energyQuad A ((1 - B⁻¹ * A) *ᵥ v) =
      let u := B⁻¹ *ᵥ (A *ᵥ v)
      dotProduct u ((Bᵀ + B - A) *ᵥ u) := by
  dsimp only
  set u := B⁻¹ *ᵥ (A *ᵥ v)
  have hdet : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB
  have hBu : B *ᵥ u = A *ᵥ v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hdet, Matrix.one_mulVec]
  have hEv : (1 - B⁻¹ * A) *ᵥ v = v - u := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  have huv_symm : dotProduct v (A *ᵥ u) = dotProduct u (A *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
  have huBu : dotProduct u (Bᵀ *ᵥ u) = dotProduct u (B *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      dotProduct_comm]
  rw [hEv, Matrix.energyQuad_apply, Matrix.energyQuad_apply]
  simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, huv_symm,
    Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_add, huBu, hBu]
  ring

/-- If `A` is positive definite and `B` is `A`-convergent, then `Bᵀ + B - A` is positive
definite. -/
theorem posDef_add_transpose_sub_of_isAConvergent {A B : Matrix n n ℝ} (hA : A.PosDef) {ρ : ℝ}
    (hB : IsAConvergent A B ρ) : (Bᵀ + B - A).PosDef := by
  have hsymm : (Bᵀ + B - A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_add, Matrix.transpose_transpose, (isSymm_of_posDef hA).eq, add_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun w hw ↦ ?_
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have hdetB : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB.1
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 (A⁻¹ *ᵥ (B *ᵥ w))
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hv0' : A⁻¹ *ᵥ (B *ᵥ w) = 0 := by
      simpa [v] using congr_arg WithLp.ofLp hv0
    have hBw : B *ᵥ w = 0 := by
      have hm := congr_arg (A *ᵥ ·) hv0'
      rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hm
    have hw0 : w = 0 := by
      have hm := congr_arg (B⁻¹ *ᵥ ·) hBw
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hdetB, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hm
    exact hw hw0
  have hu_eq : B⁻¹ *ᵥ (A *ᵥ v.ofLp) = w := by
    have h1 : A *ᵥ (A⁻¹ *ᵥ (B *ᵥ w)) = B *ᵥ w := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdetA, Matrix.one_mulVec]
    change B⁻¹ *ᵥ (A *ᵥ (A⁻¹ *ᵥ (B *ᵥ w))) = w
    rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hdetB, Matrix.one_mulVec]
  have hid := energyQuad_sub_one_sub_inv_mul (isSymm_of_posDef hA) hB.1 v.ofLp
  dsimp only at hid
  rw [hu_eq] at hid
  rw [star_trivial]
  have hEv_sq :
      Matrix.energyQuad A ((1 - B⁻¹ * A) *ᵥ v.ofLp) ≤
        ρ ^ 2 * Matrix.energyQuad A v.ofLp := by
    have hbound := hB.2.2.2 v
    have hsq := pow_le_pow_left₀ (A.energyNorm_nonneg _) hbound 2
    rw [mul_pow, energyNorm_sq_eq_dotProduct hA.posSemidef,
      energyNorm_sq_eq_dotProduct hA.posSemidef] at hsq
    exact hsq
  have hv_pos : 0 < Matrix.energyQuad A v.ofLp := by
    rw [Matrix.energyQuad_apply, ← energyNorm_sq_eq_dotProduct hA.posSemidef]
    exact sq_pos_of_pos (lt_of_le_of_ne (A.energyNorm_nonneg v)
      (Ne.symm ((A.energyNorm_eq_zero_iff hA).not.mpr hv_ne)))
  have hρ_sq : ρ ^ 2 < 1 := by
    nlinarith [hB.2.1, hB.2.2.1]
  rw [← hid]
  nlinarith

/-- For any `A`-convergent solver `B₁`, its symmetrization `B̄₁ = rightSymmSmoother A B₁` is
positive definite (Proposition 3.8 of Vassilevski [Vas08]). -/
theorem posDef_rightSymmSmoother_of_isAConvergent {A B₁ : Matrix n n ℝ} (hA : A.PosDef) {ρ : ℝ}
    (hB₁ : IsAConvergent A B₁ ρ) : (Matrix.rightSymmSmoother A B₁).PosDef := by
  have hS : (B₁ᴴ + B₁ - A).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      posDef_add_transpose_sub_of_isAConvergent hA hB₁
  exact Matrix.posDef_rightSymmSmoother hS hB₁.1

/-- For any `A`-convergent solver `B₁`, its symmetrization `B̄₁ = rightSymmSmoother A B₁` satisfies
`A ≤ B̄₁` in Loewner order. -/
theorem le_rightSymmSmoother_of_isAConvergent {A B₁ : Matrix n n ℝ} (hA : A.PosDef) {ρ : ℝ}
    (hB₁ : IsAConvergent A B₁ ρ) : A ≤ Matrix.rightSymmSmoother A B₁ := by
  have hS : (B₁ᴴ + B₁ - A).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      posDef_add_transpose_sub_of_isAConvergent hA hB₁
  rw [Matrix.le_iff]
  exact Matrix.posSemidef_rightSymmSmoother_sub hA.isHermitian hS

/-- If `B₁` is `A`-convergent with factor `ρ`, then `rightSymmSmoother A B₁` is `A`-convergent with
factor `ρ ^ 2`. -/
theorem isAConvergent_rightSymmSmoother {A B₁ : Matrix n n ℝ} (hA : A.PosDef) {ρ : ℝ}
    (hB₁ : IsAConvergent A B₁ ρ) :
    IsAConvergent A (Matrix.rightSymmSmoother A B₁) (ρ ^ 2) := by
  have hS : (B₁ᴴ + B₁ - A).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      posDef_add_transpose_sub_of_isAConvergent hA hB₁
  have hbar_pd : (Matrix.rightSymmSmoother A B₁).PosDef :=
    posDef_rightSymmSmoother_of_isAConvergent hA hB₁
  have hbar_unit : IsUnit (Matrix.rightSymmSmoother A B₁) := hbar_pd.isUnit
  have hρ0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hρ1 : ρ ^ 2 < 1 := by nlinarith [hB₁.2.1, hB₁.2.2.1]
  refine ⟨hbar_unit, hρ0, hρ1, fun v ↦ ?_⟩
  have hfac := Matrix.one_sub_inv_rightSymmSmoother_mul hB₁.1 hS.isUnit
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hfac
  have hcomp :
      (1 - (Matrix.rightSymmSmoother A B₁)⁻¹ * A).toEuclideanLin v =
        (1 - (B₁ᵀ)⁻¹ * A).toEuclideanLin ((1 - B₁⁻¹ * A).toEuclideanLin v) := by
    rw [hfac]
    exact WithLp.ofLp_injective 2 (by
      change ((1 - (B₁ᵀ)⁻¹ * A) * (1 - B₁⁻¹ * A)) *ᵥ v.ofLp =
        (1 - (B₁ᵀ)⁻¹ * A) *ᵥ ((1 - B₁⁻¹ * A) *ᵥ v.ofLp)
      rw [Matrix.mulVec_mulVec])
  have hB₁T := hB₁.transpose hA
  rw [hcomp]
  calc A.energyNorm ((1 - (B₁ᵀ)⁻¹ * A).toEuclideanLin ((1 - B₁⁻¹ * A).toEuclideanLin v))
    _ ≤ ρ * A.energyNorm ((1 - B₁⁻¹ * A).toEuclideanLin v) := hB₁T.2.2.2 _
    _ ≤ ρ * (ρ * A.energyNorm v) := mul_le_mul_of_nonneg_left (hB₁.2.2.2 v) hB₁.2.1
    _ = ρ ^ 2 * A.energyNorm v := by ring

/-- Any positive-definite solver `B` satisfying `A ≤ B` is automatically `A`-convergent. -/
theorem isAConvergent_of_posDef_le {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : A ≤ B) : ∃ ρ, IsAConvergent A B ρ := by
  by_cases hn : Nonempty n
  · set lam : ℝ := hA.isHermitian.minEigenvalue
    have hlam_pos : 0 < lam := hA.minEigenvalue_pos
    have hnormB_pos : 0 < ‖B‖ := l2_opNorm_pos_of_posDef hB
    have hlam_le_normA : lam ≤ ‖A‖ := by
      have hmin_le_max : lam ≤ hA.isHermitian.maxEigenvalue :=
        hA.isHermitian.minEigenvalue_le_maxEigenvalue
      have hnormA : ‖A‖ = hA.isHermitian.maxEigenvalue :=
        hA.posSemidef.l2_opNorm_eq_maxEigenvalue
      exact hnormA ▸ hmin_le_max
    have hnormAB : ‖A‖ ≤ ‖B‖ := posSemidef_l2_opNorm_le_of_le hA.posSemidef hAB
    have hratio_pos : 0 < lam / ‖B‖ := div_pos hlam_pos hnormB_pos
    have hratio_le : lam / ‖B‖ ≤ 1 := (div_le_one hnormB_pos).mpr (hlam_le_normA.trans hnormAB)
    set ρ : ℝ := Real.sqrt (1 - lam / ‖B‖)
    refine ⟨ρ, hB.isUnit, Real.sqrt_nonneg _, ?_, fun v ↦ ?_⟩
    · rw [Real.sqrt_lt' (by positivity)]
      linarith
    · have hid := energyQuad_sub_one_sub_inv_mul (isSymm_of_posDef hA) hB.isUnit v.ofLp
      set u := B⁻¹ *ᵥ (A *ᵥ v.ofLp)
      have hBA : (B - A).PosSemidef := Matrix.le_iff.mp hAB
      have hB_le : dotProduct u (B *ᵥ u) ≤ dotProduct u ((Bᵀ + B - A) *ᵥ u) := by
        rw [(isSymm_of_posDef hB).eq, show B + B - A = B + (B - A) by abel, Matrix.add_mulVec,
          dotProduct_add]
        exact le_add_of_nonneg_right
          (by simpa only [star_trivial] using hBA.dotProduct_mulVec_nonneg u)
      have hinv : dotProduct (A *ᵥ v.ofLp) (A *ᵥ v.ofLp) / ‖B‖ ≤
          dotProduct (A *ᵥ v.ofLp) (B⁻¹ *ᵥ (A *ᵥ v.ofLp)) :=
        div_l2_opNorm_le_dotProduct_inv hB (A *ᵥ v.ofLp)
      have hBu_eq : dotProduct u (B *ᵥ u) = dotProduct (A *ᵥ v.ofLp) (B⁻¹ *ᵥ (A *ᵥ v.ofLp)) := by
        have hdetB : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB.isUnit
        have hBu : B *ᵥ u = A *ᵥ v.ofLp := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hdetB, Matrix.one_mulVec]
        rw [hBu, dotProduct_comm]
      have hAv_lb : lam * Matrix.energyQuad A v.ofLp ≤ dotProduct (A *ᵥ v.ofLp) (A *ᵥ v.ofLp) := by
        let w : n → ℝ := (CFC.sqrt A) *ᵥ v.ofLp
        have hS_symm : (CFC.sqrt A)ᵀ = CFC.sqrt A :=
          (Matrix.isHermitian_iff_isSymm.mp
            (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian).eq
        have hw_sq : dotProduct w w = Matrix.energyQuad A v.ofLp := by
          rw [Matrix.energyQuad_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            hS_symm, Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg,
            dotProduct_comm]
        have hw_A : dotProduct w (A *ᵥ w) = dotProduct (A *ᵥ v.ofLp) (A *ᵥ v.ofLp) := by
          have hcomm : CFC.sqrt A * A = A * CFC.sqrt A := by
            conv_lhs => rhs; rw [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
            conv_rhs => lhs; rw [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
            rw [Matrix.mul_assoc]
          calc dotProduct w (A *ᵥ w)
            _ = dotProduct ((CFC.sqrt A) *ᵥ v.ofLp) ((A * CFC.sqrt A) *ᵥ v.ofLp) := by
                rw [Matrix.mulVec_mulVec]
            _ = dotProduct ((CFC.sqrt A) *ᵥ v.ofLp) ((CFC.sqrt A * A) *ᵥ v.ofLp) := by
                rw [hcomm]
            _ = dotProduct ((CFC.sqrt A) *ᵥ v.ofLp) ((CFC.sqrt A) *ᵥ (A *ᵥ v.ofLp)) := by
                rw [Matrix.mulVec_mulVec]
            _ = dotProduct v.ofLp ((CFC.sqrt A) *ᵥ ((CFC.sqrt A) *ᵥ (A *ᵥ v.ofLp))) := by
                nth_rw 1 [← hS_symm]
                rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
            _ = dotProduct v.ofLp (A *ᵥ (A *ᵥ v.ofLp)) := by
                rw [Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
            _ = dotProduct (A *ᵥ v.ofLp) (A *ᵥ v.ofLp) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_of_posDef hA).eq]
        rw [← hw_sq, ← hw_A]
        exact hA.isHermitian.minEigenvalue_mul_dotProduct_le w
      have hquad_le :
          Matrix.energyQuad A ((1 - B⁻¹ * A) *ᵥ v.ofLp) ≤
            (1 - lam / ‖B‖) * Matrix.energyQuad A v.ofLp := by
        have hstep : lam / ‖B‖ * Matrix.energyQuad A v.ofLp ≤ dotProduct u (B *ᵥ u) := by
          rw [hBu_eq, div_mul_eq_mul_div]
          exact (div_le_div_of_nonneg_right hAv_lb hnormB_pos.le).trans hinv
        dsimp only at hid
        linarith
      have hsq_norm :
          A.energyNorm ((1 - B⁻¹ * A).toEuclideanLin v) ^ 2 ≤
            (ρ * A.energyNorm v) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith), energyNorm_sq_eq_dotProduct hA.posSemidef,
          energyNorm_sq_eq_dotProduct hA.posSemidef]
        exact hquad_le
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (Real.sqrt_nonneg _) (A.energyNorm_nonneg v)) hsq_norm
  · have hE : IsEmpty n := not_nonempty_iff.mp hn
    refine ⟨0, hB.isUnit, le_rfl, zero_lt_one, fun v ↦ ?_⟩
    have hv0 : v = 0 := Subsingleton.elim v 0
    simp [hv0]

end AConvergence

end Papers.arxiv_2509_09023
