module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Woodruff, Taisuke Yasuda, "John
   Ellipsoids via Lazy Updates", arXiv:2501.01801, https://arxiv.org/abs/2501.01801. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Core Definitions for John Ellipsoids via Lazy Updates

This module defines the fundamental geometric, spectral, and algebraic-complexity objects for
formalizing David P. Woodruff and Taisuke Yasuda, *"John Ellipsoids via Lazy Updates"*
(`arXiv:2501.01801`).

## Main definitions

- `Papers.arxiv_2501_01801.polytope`: the symmetric polytope
  `P = {x ∈ ℝ^d | ‖A x‖_∞ ≤ 1}` associated with `A : Matrix (Fin n) (Fin d) ℝ`.
- `Papers.arxiv_2501_01801.quadEllipsoid`: the centered ellipsoid
  `Q = {x ∈ ℝ^d | xᵀ Q x ≤ 1}` defined by a quadratic form `Q : Matrix (Fin d) (Fin d) ℝ`.
- `Papers.arxiv_2501_01801.IsApproxJohnEllipsoid`: the approximate John ellipsoid guarantee
  `(1 / √(1 + ε)) • Q ⊆ P ⊆ √d • Q` (equation (3) of `main.tex`).
- `Papers.arxiv_2501_01801.IsApproxScalar`, `Papers.arxiv_2501_01801.IsApproxLoewner`:
  multiplicative `(1 ± ε)` scalar and Loewner-order spectral approximations.
- `Papers.arxiv_2501_01801.leverageScore`: the `i`-th leverage score
  `τ_i(A) = a_iᵀ (Aᵀ A)⁺ a_i` using the Moore–Penrose pseudoinverse
  `Matrix.covariancePseudoInverse` (Definition 1.1 of `main.tex`).
- `Papers.arxiv_2501_01801.ArithOp`, `Papers.arxiv_2501_01801.ArithProgram`,
  `Papers.arxiv_2501_01801.MatMulAlgorithm`: straight-line real arithmetic programs with
  exact operation counts and verified matrix-multiplication semantics.

## Main results

- `Papers.arxiv_2501_01801.leverageScore_eq_sSup`: proves the variational characterization
  `τ_i(A) = sup_{Ax ≠ 0} (A x)_i^2 / ‖A x‖_2^2` for arbitrary (possibly rank-deficient) real
  matrices `A` (Definition 1.1, `main.tex:274-279`).
- `Papers.arxiv_2501_01801.leverageScore_nonneg`, `leverageScore_le_one`,
  `sum_leverageScore_of_posDef`, `leverageScore_weighted`, and Loewner monotonicity lemmas.
- `Papers.arxiv_2501_01801.isApproxJohnEllipsoid_of_weighted_quad`: bridges quadratic-form
  bounds to the set-inclusion guarantee `(1 / √(1 + ε)) • Q ⊆ P ⊆ √d • Q`.
-/

public section

open scoped Pointwise Matrix BigOperators MatrixOrder

namespace Papers.arxiv_2501_01801

/-! ### Symmetric Polytopes, Quadratic Ellipsoids, and Approximate John Ellipsoids -/

/-- The symmetric polytope `P = {x ∈ ℝ^d | ‖A x‖_∞ ≤ 1}` associated with an `n × d` real
matrix `A`. -/
def polytope {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ i : Fin n, |A i ⬝ᵥ x| ≤ 1}

/-- Membership characterization for `polytope`. -/
theorem mem_polytope_iff {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {x : Fin d → ℝ} :
    x ∈ polytope A ↔ ∀ i : Fin n, |A i ⬝ᵥ x| ≤ 1 :=
  Iff.rfl

/-- Membership in `polytope A` in terms of `A *ᵥ x`. -/
theorem mem_polytope_iff_mulVec {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {x : Fin d → ℝ} :
    x ∈ polytope A ↔ ∀ i : Fin n, |(A *ᵥ x) i| ≤ 1 := by
  simp only [mem_polytope_iff, Matrix.mulVec, dotProduct]

/-- The centered ellipsoid `{x ∈ ℝ^d | xᵀ Q x ≤ 1}` defined by a quadratic form `Q`. -/
def quadEllipsoid {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) : Set (Fin d → ℝ) :=
  {x | x ⬝ᵥ (Q *ᵥ x) ≤ 1}

/-- Membership characterization for `quadEllipsoid`. -/
theorem mem_quadEllipsoid_iff {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} {x : Fin d → ℝ} :
    x ∈ quadEllipsoid Q ↔ x ⬝ᵥ (Q *ᵥ x) ≤ 1 :=
  Iff.rfl

/-- For a positive definite matrix `Q`, `quadEllipsoid Q` coincides with the canonical centered
ellipsoid `Matrix.ellipsoid Q⁻¹ 0` from `CslibFrontier`. -/
theorem quadEllipsoid_eq_ellipsoid_inv {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    quadEllipsoid Q = Matrix.ellipsoid Q⁻¹ 0 := by
  ext x
  have hinv : (Q⁻¹)⁻¹ = Q := Matrix.nonsing_inv_nonsing_inv Q hQ.det_pos.ne'.isUnit
  simp only [mem_quadEllipsoid_iff, Matrix.mem_ellipsoid, sub_zero, hinv]

/-- Membership in a positively scaled quadratic ellipsoid `r • quadEllipsoid Q`. -/
theorem mem_smul_quadEllipsoid_iff {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} {r : ℝ} (hr : 0 < r)
    {x : Fin d → ℝ} :
    x ∈ r • quadEllipsoid Q ↔ x ⬝ᵥ (Q *ᵥ x) ≤ r ^ 2 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_quadEllipsoid_iff] at hy
    have hmul : (r • y) ⬝ᵥ (Q *ᵥ (r • y)) = r ^ 2 * (y ⬝ᵥ (Q *ᵥ y)) := by
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [hmul]
    nlinarith [sq_nonneg r]
  · intro hx
    refine ⟨r⁻¹ • x, ?_, ?_⟩
    · rw [mem_quadEllipsoid_iff]
      have hmul : (r⁻¹ • x) ⬝ᵥ (Q *ᵥ (r⁻¹ • x)) = (r ^ 2)⁻¹ * (x ⬝ᵥ (Q *ᵥ x)) := by
        simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [hmul, inv_mul_le_iff₀ (sq_pos_of_pos hr)]
      simpa [mul_one] using hx
    · ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

/-- The `(1 + ε)`-approximate symmetric John ellipsoid guarantee (equation (3) of `main.tex`):
`(1 / √(1 + ε)) • Q ⊆ P ⊆ √d • Q`, where `P = polytope A` and `Q = quadEllipsoid M`. -/
def IsApproxJohnEllipsoid {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (ε : ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (1 / Real.sqrt (1 + ε)) • quadEllipsoid M ⊆ polytope A ∧
    polytope A ⊆ Real.sqrt (d : ℝ) • quadEllipsoid M

/-! ### Multiplicative `(1 ± ε)` Scalar and Loewner Approximations -/

/-- Multiplicative scalar approximation `a = (1 ± ε) b`, i.e., `(1 - ε) * b ≤ a ≤ (1 + ε) * b`. -/
def IsApproxScalar (ε a b : ℝ) : Prop :=
  (1 - ε) * b ≤ a ∧ a ≤ (1 + ε) * b

/-- Multiplicative Loewner-order spectral approximation `Q = (1 ± ε) R`, i.e.,
`(1 - ε) • R ≤ Q ≤ (1 + ε) • R` in the PSD Loewner order. -/
def IsApproxLoewner {d : ℕ} (ε : ℝ) (Q R : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (1 - ε) • R ≤ Q ∧ Q ≤ (1 + ε) • R

/-- Scalar `(1 ± ε)` approximation is reflexive for `0 ≤ ε` and `0 ≤ a`. -/
theorem isApproxScalar_refl {ε a : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) : IsApproxScalar ε a a :=
  ⟨by nlinarith, by nlinarith⟩

/-- Loewner `(1 ± ε)` approximation implies quadratic-form `(1 ± ε)` approximation. -/
theorem IsApproxLoewner.quadForm {d : ℕ} {ε : ℝ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    (h : IsApproxLoewner ε Q R) (x : Fin d → ℝ) :
    IsApproxScalar ε (x ⬝ᵥ (Q *ᵥ x)) (x ⬝ᵥ (R *ᵥ x)) := by
  obtain ⟨hlo, hhi⟩ := h
  rw [Matrix.le_iff] at hlo hhi
  have h1 : 0 ≤ star x ⬝ᵥ ((Q - (1 - ε) • R) *ᵥ x) := hlo.dotProduct_mulVec_nonneg x
  have h2 : 0 ≤ star x ⬝ᵥ (((1 + ε) • R - Q) *ᵥ x) := hhi.dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- A matrix Loewner-bounded between positive multiples of a PSD matrix is itself PSD. -/
theorem posSemidef_of_smul_le {d : ℕ} {c : ℝ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    (hc : 0 ≤ c) (hR : R.PosSemidef) (h : c • R ≤ Q) : Q.PosSemidef := by
  have h0 : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ c • R :=
    Matrix.nonneg_iff_posSemidef.mpr (hR.smul hc)
  exact Matrix.nonneg_iff_posSemidef.mp (le_trans h0 h)

/-- A matrix Loewner-lower-bounded by a positive multiple of a PosDef matrix is PosDef. -/
theorem posDef_of_smul_le {d : ℕ} {c : ℝ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    (hc : 0 < c) (hR : R.PosDef) (h : c • R ≤ Q) : Q.PosDef := by
  rw [Matrix.le_iff] at h
  have hsub : Q = c • R + (Q - c • R) := by abel
  rw [hsub]
  exact (hR.smul hc).add_posSemidef h

/-- Quadratic-form characterization of Loewner inequality for Hermitian matrices. -/
theorem matrix_le_iff_quadForm {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ x : Fin d → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h x
    have hx := h.2 x
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hx
    linarith
  · intro h
    refine ⟨hB.sub hA, fun x ↦ ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    linarith [h x]

/-- Congruence preserves the Loewner order on real matrices. -/
theorem matrix_le_conjTranspose_mul_mul {m d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (h : A ≤ B) (C : Matrix (Fin d) (Fin m) ℝ) :
    Cᵀ * A * C ≤ Cᵀ * B * C := by
  rw [Matrix.le_iff] at h ⊢
  have hsub : Cᵀ * B * C - Cᵀ * A * C = Cᴴ * (B - A) * C := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  exact h.conjTranspose_mul_mul_same C

/-- Scalar multiplication inverse formula `(c • A)⁻¹ = c⁻¹ • A⁻¹` for nonzero `c` and invertible
`A`. -/
theorem inv_smul_of_posDef {d : ℕ} {c : ℝ} (hc : c ≠ 0) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv _ hA.det_pos.ne'.isUnit]

/-- Square root of a positive definite matrix is positive definite. -/
theorem posDef_sqrt_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef := by
  have hS_psd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  rw [hS_psd.posDef_iff_mulVec_injective]
  intro x y hxy
  have h1 := congrArg (CFC.sqrt A *ᵥ ·) hxy
  simp only [Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg] at h1
  exact hA.mulVec_injective h1

/-- Monotonicity of positive-definite matrix inversion in the Loewner order: if `0 < A ≤ B`
then `B⁻¹ ≤ A⁻¹`. -/
theorem inv_le_inv_of_posDef_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  have hS : (CFC.sqrt A).PosDef := posDef_sqrt_of_posDef hA
  have hS_inv : (CFC.sqrt A)⁻¹.PosDef := hS.inv
  have hS_inv_symm : ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS_inv.isHermitian
  set Sinv : Matrix (Fin d) (Fin d) ℝ := (CFC.sqrt A)⁻¹
  set M : Matrix (Fin d) (Fin d) ℝ := Sinv * B * Sinv
  have hM_pd : M.PosDef := by
    have hmul : Sinvᴴ * B * Sinv = M := by
      simp only [M, Matrix.conjTranspose_eq_transpose_of_trivial, hS_inv_symm]
    rw [← hmul]
    exact hB.conjTranspose_mul_mul_same hS_inv.mulVec_injective
  have h1M : (1 : Matrix (Fin d) (Fin d) ℝ) ≤ M := by
    have hconj := matrix_le_conjTranspose_mul_mul hAB Sinv
    have hleft : Sinvᵀ * A * Sinv = 1 := by
      rw [hS_inv_symm, ← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
      calc Sinv * (CFC.sqrt A * CFC.sqrt A) * Sinv
          = (Sinv * CFC.sqrt A) * (CFC.sqrt A * Sinv) := by simp [Matrix.mul_assoc]
        _ = 1 * 1 := by
            rw [Matrix.nonsing_inv_mul _ hS.det_pos.ne'.isUnit,
              Matrix.mul_nonsing_inv _ hS.det_pos.ne'.isUnit]
        _ = 1 := one_mul 1
    have hright : Sinvᵀ * B * Sinv = M := by rw [hS_inv_symm]
    rwa [hleft, hright] at hconj
  have hMinv_le : M⁻¹ ≤ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [matrix_le_iff_quadForm hM_pd.inv.isHermitian Matrix.isHermitian_one]
    intro x
    set y := M⁻¹ *ᵥ x
    have hMy : M *ᵥ y = x := by
      simp [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM_pd.det_pos.ne'.isUnit]
    have hyy_le : y ⬝ᵥ y ≤ y ⬝ᵥ (M *ᵥ y) := by
      have hq := (matrix_le_iff_quadForm Matrix.isHermitian_one hM_pd.isHermitian).mp h1M y
      simpa using hq
    have hxy : x ⬝ᵥ y = y ⬝ᵥ (M *ᵥ y) := by
      rw [hMy, dotProduct_comm]
    have hcs : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
      have h1 := real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 y)
      have h2 := sq_le_sq' (by
        have hneg := real_inner_le_norm (WithLp.toLp 2 (-x)) (WithLp.toLp 2 y)
        simp only [WithLp.toLp_neg, inner_neg_left, norm_neg] at hneg
        linarith) h1
      have hxnorm : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, sq]
      have hynorm : ‖WithLp.toLp 2 y‖ ^ 2 = y ⬝ᵥ y := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, sq]
      have hxyinner : @inner ℝ _ _ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = x ⬝ᵥ y := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [hxyinner, mul_pow, hxnorm, hynorm] at h2
      exact h2
    have hnonneg : 0 ≤ x ⬝ᵥ y := by
      rw [hxy]
      simpa using hM_pd.posSemidef.dotProduct_mulVec_nonneg y
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    by_cases h0 : x ⬝ᵥ y = 0
    · rw [Matrix.one_mulVec]
      linarith [h0]
    · have hpos : 0 < x ⬝ᵥ y := lt_of_le_of_ne hnonneg (Ne.symm h0)
      have h1 : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (x ⬝ᵥ y) := by
        calc (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := hcs
          _ ≤ (x ⬝ᵥ x) * (x ⬝ᵥ y) := by
              rw [hxy]
              exact mul_le_mul_of_nonneg_left hyy_le hxx
      have hle : x ⬝ᵥ y ≤ x ⬝ᵥ x := by nlinarith
      simpa [y, Matrix.one_mulVec] using hle
  have hfinal := matrix_le_conjTranspose_mul_mul hMinv_le Sinv
  have hMinv_eq : M⁻¹ = CFC.sqrt A * B⁻¹ * CFC.sqrt A := by
    have hmul : M * (CFC.sqrt A * B⁻¹ * CFC.sqrt A) = 1 := by
      calc (Sinv * B * Sinv) * (CFC.sqrt A * B⁻¹ * CFC.sqrt A)
          = Sinv * B * (Sinv * CFC.sqrt A) * B⁻¹ * CFC.sqrt A := by simp [Matrix.mul_assoc]
        _ = Sinv * (B * B⁻¹) * CFC.sqrt A := by
            rw [Matrix.nonsing_inv_mul _ hS.det_pos.ne'.isUnit]; simp [Matrix.mul_assoc]
        _ = Sinv * CFC.sqrt A := by rw [Matrix.mul_nonsing_inv _ hB.det_pos.ne'.isUnit]; simp
        _ = 1 := Matrix.nonsing_inv_mul _ hS.det_pos.ne'.isUnit
    exact Matrix.inv_eq_right_inv hmul
  have hL : Sinvᵀ * M⁻¹ * Sinv = B⁻¹ := by
    rw [hS_inv_symm, hMinv_eq]
    calc Sinv * (CFC.sqrt A * B⁻¹ * CFC.sqrt A) * Sinv
        = (Sinv * CFC.sqrt A) * B⁻¹ * (CFC.sqrt A * Sinv) := by simp [Matrix.mul_assoc]
      _ = 1 * B⁻¹ * 1 := by
          rw [Matrix.nonsing_inv_mul _ hS.det_pos.ne'.isUnit,
            Matrix.mul_nonsing_inv _ hS.det_pos.ne'.isUnit]
      _ = B⁻¹ := by simp
  have hR : Sinvᵀ * (1 : Matrix (Fin d) (Fin d) ℝ) * Sinv = A⁻¹ := by
    rw [hS_inv_symm, Matrix.mul_one]
    have hS_mul : CFC.sqrt A * Sinv = 1 := Matrix.mul_nonsing_inv _ hS.det_pos.ne'.isUnit
    have hmul : A * (Sinv * Sinv) = 1 := by
      rw [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
      calc (CFC.sqrt A * CFC.sqrt A) * (Sinv * Sinv)
          = CFC.sqrt A * (CFC.sqrt A * Sinv) * Sinv := by simp [Matrix.mul_assoc]
        _ = CFC.sqrt A * 1 * Sinv := by rw [hS_mul]
        _ = CFC.sqrt A * Sinv := by rw [Matrix.mul_one]
        _ = 1 := hS_mul
    exact (Matrix.inv_eq_right_inv hmul).symm
  rwa [hL, hR] at hfinal

/-- If `Q = (1 ± ε) R` with `0 ≤ ε < 1` and `R.PosDef`, then `Q.PosDef` and
`(1 + ε)⁻¹ • R⁻¹ ≤ Q⁻¹ ≤ (1 - ε)⁻¹ • R⁻¹`. -/
theorem IsApproxLoewner.inv_bounds {d : ℕ} {ε : ℝ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hR : R.PosDef) (h : IsApproxLoewner ε Q R) :
    Q.PosDef ∧ (1 + ε)⁻¹ • R⁻¹ ≤ Q⁻¹ ∧ Q⁻¹ ≤ (1 - ε)⁻¹ • R⁻¹ := by
  have h1m : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hQ : Q.PosDef := posDef_of_smul_le h1m hR h.1
  have hlo : (1 + ε)⁻¹ • R⁻¹ ≤ Q⁻¹ := by
    have hinv := inv_le_inv_of_posDef_le hQ (hR.smul h1p) h.2
    rwa [inv_smul_of_posDef h1p.ne' hR] at hinv
  have hhi : Q⁻¹ ≤ (1 - ε)⁻¹ • R⁻¹ := by
    have hinv := inv_le_inv_of_posDef_le (hR.smul h1m) hQ h.1
    rwa [inv_smul_of_posDef h1m.ne' hR] at hinv
  exact ⟨hQ, hlo, hhi⟩

/-! ### Weighted Gram Matrices and Leverage Scores (Definition 1.1) -/

/-- The weighted Gram matrix `Aᵀ Diag(w) A = ∑ i, w i • (a_i a_iᵀ)`. -/
def weightedGram {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (w : Fin n → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Aᵀ * Matrix.diagonal w * A

/-- Explicit quadratic form formula `xᵀ (Aᵀ W A) x = ∑ i, w i * (a_i ⬝ᵥ x)^2`. -/
theorem quadForm_weightedGram {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (w : Fin n → ℝ)
    (x : Fin d → ℝ) :
    x ⬝ᵥ (weightedGram A w *ᵥ x) = ∑ i : Fin n, w i * (A i ⬝ᵥ x) ^ 2 := by
  unfold weightedGram
  calc x ⬝ᵥ ((Aᵀ * Matrix.diagonal w * A) *ᵥ x)
      = x ⬝ᵥ (Aᵀ *ᵥ (Matrix.diagonal w *ᵥ (A *ᵥ x))) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (A *ᵥ x) ⬝ᵥ (Matrix.diagonal w *ᵥ (A *ᵥ x)) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = ∑ i : Fin n, (A *ᵥ x) i * (w i * (A *ᵥ x) i) := by
          simp [dotProduct, Matrix.mulVec_diagonal]
    _ = ∑ i : Fin n, w i * (A i ⬝ᵥ x) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mulVec, sq]
          ring

/-- `weightedGram A w` is symmetric. -/
theorem isHermitian_weightedGram {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (w : Fin n → ℝ) :
    (weightedGram A w).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [weightedGram, Matrix.transpose_mul, Matrix.mul_assoc]

/-- `weightedGram A w` is positive semidefinite whenever all weights `w i ≥ 0`. -/
theorem posSemidef_weightedGram {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) : (weightedGram A w).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_weightedGram A w, fun x ↦ ?_⟩
  simp only [star_trivial, quadForm_weightedGram]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- `weightedGram A w` is positive definite when `Aᵀ * A` is positive definite and `w > 0`. -/
theorem posDef_weightedGram {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hA : (Aᵀ * A).PosDef) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    (weightedGram A w).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_weightedGram A w) fun x hx ↦ ?_
  simp only [star_trivial, quadForm_weightedGram]
  have hAx_ne : A *ᵥ x ≠ 0 := by
    intro h0
    have hpos := hA.dotProduct_mulVec_pos hx
    have hzero : star x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = 0 := by
      simp [← Matrix.mulVec_mulVec, h0]
    linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, A i ⬝ᵥ x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hAx_ne
    ext i
    exact hall i
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hw i₀) (sq_pos_of_ne_zero hi₀)⟩

/-- `weightedGram A w` equals the Gram matrix `(√W A)ᵀ (√W A)` when `w ≥ 0`. -/
theorem weightedGram_eq_sqrt_transpose_mul {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    weightedGram A w =
      (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * A)ᵀ *
        (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * A) := by
  have hdiag : Matrix.diagonal (fun i ↦ Real.sqrt (w i)) *
      Matrix.diagonal (fun i ↦ Real.sqrt (w i)) = Matrix.diagonal w := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (hw i)
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
  calc Aᵀ * Matrix.diagonal w * A
      = Aᵀ * (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (w i))) * A := by rw [hdiag]
    _ = (Aᵀ * Matrix.diagonal (fun i ↦ Real.sqrt (w i))) *
          (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * A) := by
        simp only [Matrix.mul_assoc]

/-- Monotonicity of `weightedGram A w` in the weight vector `w`. -/
theorem weightedGram_mono {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) {w₁ w₂ : Fin n → ℝ}
    (h : ∀ i, w₁ i ≤ w₂ i) : weightedGram A w₁ ≤ weightedGram A w₂ := by
  rw [matrix_le_iff_quadForm (isHermitian_weightedGram A w₁) (isHermitian_weightedGram A w₂)]
  intro x
  simp only [quadForm_weightedGram]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

/-- Scaling property of `weightedGram A (c • w)`. -/
theorem weightedGram_smul {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (c : ℝ) (w : Fin n → ℝ) :
    weightedGram A (fun i ↦ c * w i) = c • weightedGram A w := by
  ext j k
  simp only [weightedGram, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.diagonal_apply, Finset.mul_sum, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The `i`-th leverage score `τ_i(A) = a_iᵀ (Aᵀ A)⁺ a_i` (Definition 1.1, `main.tex:274-279`). -/
noncomputable def leverageScore {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) : ℝ :=
  A i ⬝ᵥ ((Aᵀ * A).covariancePseudoInverse *ᵥ A i)

/-- Auxiliary lemma: `Aᵀ * A` is positive semidefinite for every real matrix `A`. -/
theorem posSemidef_transpose_mul_self {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    (Aᵀ * A).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

/-- Auxiliary lemma: `((Aᵀ * A) * (Aᵀ * A)⁺) *ᵥ A i = A i` for every row `i` of `A`
(every row of `A` lies in the range of `Aᵀ * A`). -/
theorem transpose_mul_self_mul_pinv_mulVec_row {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (i : Fin n) :
    ((Aᵀ * A) * (Aᵀ * A).covariancePseudoInverse) *ᵥ A i = A i := by
  have hpsd := posSemidef_transpose_mul_self A
  set P := (Aᵀ * A) * (Aᵀ * A).covariancePseudoInverse
  have hP_proj : P.toEuclideanLin = (Aᵀ * A).toEuclideanLin.range.starProjection :=
    Matrix.toEuclideanLin_mul_covariancePseudoInverse hpsd
  have hAi_mem : WithLp.toLp 2 (A i) ∈ (Aᵀ * A).toEuclideanLin.range := by
    set T := (Aᵀ * A).toEuclideanLin
    have hT_symm : ∀ x y : EuclideanSpace ℝ (Fin d),
        @inner ℝ _ _ (T x) y = @inner ℝ _ _ x (T y) := by
      intro x y
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, T, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply]
      have hsym : (Aᵀ * A)ᵀ = Aᵀ * A := by
        simp [Matrix.transpose_mul]
      calc y.ofLp ⬝ᵥ ((Aᵀ * A) *ᵥ x.ofLp)
          = (y.ofLp ᵥ* (Aᵀ * A)) ⬝ᵥ x.ofLp := Matrix.dotProduct_mulVec _ _ _
        _ = ((Aᵀ * A)ᵀ *ᵥ y.ofLp) ⬝ᵥ x.ofLp := by rw [Matrix.mulVec_transpose]
        _ = ((Aᵀ * A) *ᵥ y.ofLp) ⬝ᵥ x.ofLp := by rw [hsym]
    have horth : T.rangeᗮ = LinearMap.ker T := by
      ext y
      simp only [Submodule.mem_orthogonal, LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · intro hy
        have hself : @inner ℝ _ _ (T y) (T y) = 0 := by
          have h1 := hy (T (T y)) ⟨T y, rfl⟩
          rwa [hT_symm] at h1
        exact inner_self_eq_zero.mp hself
      · rintro hy _ ⟨x, rfl⟩
        rw [hT_symm, hy, inner_zero_right]
    rw [← Submodule.orthogonal_orthogonal T.range, horth, Submodule.mem_orthogonal]
    intro y hy
    have hTy0 : (Aᵀ * A) *ᵥ y.ofLp = 0 := by
      have hy' : T y = 0 := hy
      ext k
      have hk := congrFun (congrArg WithLp.ofLp hy') k
      simpa [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec] using hk
    have h0 : y.ofLp ⬝ᵥ ((Aᵀ * A) *ᵥ y.ofLp) = 0 := by simp [hTy0]
    have hsum : ∑ k : Fin n, (A k ⬝ᵥ y.ofLp) ^ 2 = 0 := by
      have := quadForm_weightedGram A (fun _ ↦ 1) y.ofLp
      simp only [weightedGram, Matrix.diagonal_one, Matrix.mul_one, one_mul] at this
      linarith
    have hi : (A i ⬝ᵥ y.ofLp) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
    have hdot : A i ⬝ᵥ y.ofLp = 0 := sq_eq_zero_iff.mp hi
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [dotProduct_comm] using hdot
  have hproj_eq : P.toEuclideanLin (WithLp.toLp 2 (A i)) = WithLp.toLp 2 (A i) := by
    rw [hP_proj]
    exact Submodule.starProjection_eq_self_iff.mpr hAi_mem
  ext k
  have hk := congrFun (congrArg WithLp.ofLp hproj_eq) k
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hk

/-- Symmetric half-power identity:
`(CFC.sqrt C)⁺ * (CFC.sqrt C)⁺ = C⁺` for PSD `C`. -/
theorem covariancePseudoInverse_sqrt_mul_self {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.PosSemidef) :
    (CFC.sqrt C).covariancePseudoInverse * (CFC.sqrt C).covariancePseudoInverse =
      C.covariancePseudoInverse := by
  set S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt C
  set Sinv : Matrix (Fin d) (Fin d) ℝ := S.covariancePseudoInverse
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)
  have hS_sq : S * S = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  have hcomm : Commute S Sinv := Matrix.commute_covariancePseudoInverse S
  have hSSinv : S * Sinv * S = S := Matrix.mul_covariancePseudoInverse_mul hS
  have hSinvS : Sinv * S * Sinv = Sinv := Matrix.covariancePseudoInverse_mul_self_mul S
  apply Matrix.eq_covariancePseudoInverse_of_penrose hC
  · calc C * (Sinv * Sinv) * C
        = S * (S * Sinv) * (Sinv * S) * S := by rw [← hS_sq]; simp only [Matrix.mul_assoc]
      _ = S * (Sinv * S) * (S * Sinv) * S := by rw [hcomm.eq]
      _ = (S * Sinv * S) * (S * Sinv * S) := by simp only [Matrix.mul_assoc]
      _ = S * S := by rw [hSSinv]
      _ = C := hS_sq
  · calc (Sinv * Sinv) * C * (Sinv * Sinv)
        = Sinv * (Sinv * S) * (S * Sinv) * Sinv := by rw [← hS_sq]; simp only [Matrix.mul_assoc]
      _ = Sinv * (S * Sinv) * (Sinv * S) * Sinv := by rw [← hcomm.eq]
      _ = (Sinv * S * Sinv) * (Sinv * S * Sinv) := by simp only [Matrix.mul_assoc]
      _ = Sinv * Sinv := by rw [hSinvS]
  · have hmul : C * (Sinv * Sinv) = S * Sinv := by
      calc C * (Sinv * Sinv) = S * (S * Sinv) * Sinv := by
            rw [← hS_sq]; simp only [Matrix.mul_assoc]
        _ = S * (Sinv * S) * Sinv := by rw [hcomm.eq]
        _ = S * (Sinv * S * Sinv) := by simp only [Matrix.mul_assoc]
        _ = S * Sinv := by rw [hSinvS]
    rw [hmul]
    exact Matrix.isHermitian_mul_covariancePseudoInverse S
  · have hmul : (Sinv * Sinv) * C = Sinv * S := by
      calc (Sinv * Sinv) * C = Sinv * (Sinv * S) * S := by
            rw [← hS_sq]; simp only [Matrix.mul_assoc]
        _ = Sinv * (S * Sinv) * S := by rw [← hcomm.eq]
        _ = (Sinv * S * Sinv) * S := by simp only [Matrix.mul_assoc]
        _ = Sinv * S := by rw [hSinvS]
    rw [hmul]
    exact Matrix.isHermitian_covariancePseudoInverse_mul S

/-- For any PSD matrix `C`, `v ⬝ᵥ (C⁺ *ᵥ v) = ‖C^{+/2} v‖_2^2`. -/
theorem quadForm_covariancePseudoInverse_eq_norm_sq {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.PosSemidef) (v : Fin d → ℝ) :
    v ⬝ᵥ (C.covariancePseudoInverse *ᵥ v) =
      ((CFC.sqrt C).covariancePseudoInverse *ᵥ v) ⬝ᵥ
        ((CFC.sqrt C).covariancePseudoInverse *ᵥ v) := by
  have hsym : ((CFC.sqrt C).covariancePseudoInverse)ᵀ = (CFC.sqrt C).covariancePseudoInverse := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_covariancePseudoInverse (CFC.sqrt C)).isHermitian
  rw [← covariancePseudoInverse_sqrt_mul_self hC, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hsym]

/-- Generalized Cauchy–Schwarz for PSD matrices: if `C` is PSD and `(C * C⁺) *ᵥ v = v`, then
`(v ⬝ᵥ x)^2 ≤ (v ⬝ᵥ (C⁺ *ᵥ v)) * (x ⬝ᵥ (C *ᵥ x))`. -/
theorem sq_dotProduct_le_quadForm_pinv_mul_quadForm {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.PosSemidef) {v : Fin d → ℝ} (hv : (C * C.covariancePseudoInverse) *ᵥ v = v)
    (x : Fin d → ℝ) :
    (v ⬝ᵥ x) ^ 2 ≤ (v ⬝ᵥ (C.covariancePseudoInverse *ᵥ v)) * (x ⬝ᵥ (C *ᵥ x)) := by
  set S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt C
  set Sinv : Matrix (Fin d) (Fin d) ℝ := S.covariancePseudoInverse
  have hS_symm : Sᵀ = S := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian
  have hproj : S * Sinv = C * C.covariancePseudoInverse :=
    Matrix.sqrt_mul_covariancePseudoInverse_sqrt C
  have hdot_eq : v ⬝ᵥ x = (Sinv *ᵥ v) ⬝ᵥ (S *ᵥ x) := by
    calc v ⬝ᵥ x = ((C * C.covariancePseudoInverse) *ᵥ v) ⬝ᵥ x := by rw [hv]
      _ = ((S * Sinv) *ᵥ v) ⬝ᵥ x := by rw [hproj]
      _ = (S *ᵥ (Sinv *ᵥ v)) ⬝ᵥ x := by rw [Matrix.mulVec_mulVec]
      _ = (Sinv *ᵥ v) ⬝ᵥ (Sᵀ *ᵥ x) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
      _ = (Sinv *ᵥ v) ⬝ᵥ (S *ᵥ x) := by rw [hS_symm]
  have hnorm1 : (Sinv *ᵥ v) ⬝ᵥ (Sinv *ᵥ v) = v ⬝ᵥ (C.covariancePseudoInverse *ᵥ v) :=
    (quadForm_covariancePseudoInverse_eq_norm_sq hC v).symm
  have hnorm2 : (S *ᵥ x) ⬝ᵥ (S *ᵥ x) = x ⬝ᵥ (C *ᵥ x) := by
    calc (S *ᵥ x) ⬝ᵥ (S *ᵥ x)
        = (x ᵥ* Sᵀ) ⬝ᵥ (S *ᵥ x) := by rw [← Matrix.vecMul_transpose]
      _ = x ⬝ᵥ (Sᵀ *ᵥ (S *ᵥ x)) := by rw [← Matrix.dotProduct_mulVec]
      _ = x ⬝ᵥ ((S * S) *ᵥ x) := by rw [hS_symm, Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ (C *ᵥ x) := by rw [CFC.sqrt_mul_sqrt_self C hC.nonneg]
  rw [hdot_eq, ← hnorm1, ← hnorm2]
  have hcs := real_inner_le_norm (WithLp.toLp 2 (Sinv *ᵥ v)) (WithLp.toLp 2 (S *ᵥ x))
  have hcs_neg := real_inner_le_norm (WithLp.toLp 2 (-(Sinv *ᵥ v))) (WithLp.toLp 2 (S *ᵥ x))
  simp only [WithLp.toLp_neg, inner_neg_left, norm_neg] at hcs_neg
  have hsq := sq_le_sq' (by linarith) hcs
  have hn1 : ‖WithLp.toLp 2 (Sinv *ᵥ v)‖ ^ 2 = (Sinv *ᵥ v) ⬝ᵥ (Sinv *ᵥ v) := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hn2 : ‖WithLp.toLp 2 (S *ᵥ x)‖ ^ 2 = (S *ᵥ x) ⬝ᵥ (S *ᵥ x) := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hin : @inner ℝ _ _ (WithLp.toLp 2 (Sinv *ᵥ v)) (WithLp.toLp 2 (S *ᵥ x)) =
      (Sinv *ᵥ v) ⬝ᵥ (S *ᵥ x) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hin, mul_pow, hn1, hn2] at hsq
  exact hsq

/-- Every leverage score is nonnegative. -/
theorem leverageScore_nonneg {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    0 ≤ leverageScore A i := by
  simpa [leverageScore] using
    (Matrix.posSemidef_covariancePseudoInverse (Aᵀ * A)).dotProduct_mulVec_nonneg (A i)

/-- Every leverage score is at most `1`. -/
theorem leverageScore_le_one {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    leverageScore A i ≤ 1 := by
  set x := (Aᵀ * A).covariancePseudoInverse *ᵥ A i
  have hAx_norm : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = leverageScore A i := by
    have h1 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
      symm
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h1]
    have h2 : (Aᵀ * A) *ᵥ x = A i := by
      rw [Matrix.mulVec_mulVec]
      exact transpose_mul_self_mul_pinv_mulVec_row A i
    rw [h2, dotProduct_comm]
    rfl
  have hAxi : (A *ᵥ x) i = leverageScore A i := rfl
  have hsq_le : ((A *ᵥ x) i) ^ 2 ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    simp only [dotProduct, ← sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [hAxi, hAx_norm] at hsq_le
  nlinarith [leverageScore_nonneg A i]

/-- **Definition 1.1 (`main.tex:274-279`) — Variational Characterization of Leverage Scores**:
for any `A : Matrix (Fin n) (Fin d) ℝ` and `i : Fin n`,
`τ_i(A) = a_iᵀ (Aᵀ A)⁺ a_i = sup_{A x ≠ 0} (A x)_i^2 / ‖A x‖_2^2`. -/
theorem leverageScore_eq_sSup {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    leverageScore A i =
      sSup {r : ℝ | ∃ x : Fin d → ℝ, A *ᵥ x ≠ 0 ∧
        r = ((A *ᵥ x) i) ^ 2 / ((A *ᵥ x) ⬝ᵥ (A *ᵥ x))} := by
  set S := {r : ℝ | ∃ x : Fin d → ℝ, A *ᵥ x ≠ 0 ∧
    r = ((A *ᵥ x) i) ^ 2 / ((A *ᵥ x) ⬝ᵥ (A *ᵥ x))}
  have hpsd := posSemidef_transpose_mul_self A
  have hupper : ∀ r ∈ S, r ≤ leverageScore A i := by
    rintro r ⟨x, hx, rfl⟩
    have hnorm_pos : 0 < (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      obtain ⟨j, hj⟩ : ∃ j, (A *ᵥ x) j ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      simp only [dotProduct, ← sq]
      exact Finset.sum_pos' (fun k _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
    have hquad : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [div_le_iff₀ hnorm_pos, ← hquad]
    have hcs := sq_dotProduct_le_quadForm_pinv_mul_quadForm hpsd
      (transpose_mul_self_mul_pinv_mulVec_row A i) x
    simpa [leverageScore, Matrix.mulVec] using hcs
  by_cases hS : S.Nonempty
  · apply le_antisymm
    · by_cases hzero : leverageScore A i = 0
      · rw [hzero]
        obtain ⟨r, x, hx, rfl⟩ := hS
        exact le_trans
          (div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _))
          (le_csSup ⟨leverageScore A i, hupper⟩ ⟨x, hx, rfl⟩)
      · have hpos : 0 < leverageScore A i :=
          lt_of_le_of_ne (leverageScore_nonneg A i) (Ne.symm hzero)
        set x := (Aᵀ * A).covariancePseudoInverse *ᵥ A i
        have hAx_norm : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = leverageScore A i := by
          have h1 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
            symm
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          rw [h1, Matrix.mulVec_mulVec, transpose_mul_self_mul_pinv_mulVec_row, dotProduct_comm]
          rfl
        have hAx_ne : A *ᵥ x ≠ 0 := by
          intro h0
          rw [h0, dotProduct_zero] at hAx_norm
          linarith
        have hmem : leverageScore A i ∈ S := by
          refine ⟨x, hAx_ne, ?_⟩
          have hAxi : (A *ᵥ x) i = leverageScore A i := rfl
          rw [hAxi, hAx_norm, sq, mul_div_cancel_right₀ _ hpos.ne']
        exact le_csSup ⟨leverageScore A i, hupper⟩ hmem
    · exact csSup_le hS hupper
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
    have hA0 : A = 0 := by
      ext j k
      by_contra hjk
      have hne : A *ᵥ Pi.single k 1 ≠ 0 := by
        intro h0
        have hzero : A j k = 0 := by
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h0 j
        exact hjk hzero
      exact hS ⟨_, ⟨Pi.single k 1, hne, rfl⟩⟩
    simp [leverageScore, hA0]

/-- When `Aᵀ * A` is positive definite, `leverageScore A i = a_iᵀ (Aᵀ A)⁻¹ a_i`. -/
theorem leverageScore_of_posDef {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hA : (Aᵀ * A).PosDef) (i : Fin n) :
    leverageScore A i = A i ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ A i) := by
  simp [leverageScore, Matrix.covariancePseudoInverse_of_posDef hA]

/-- The sum of all leverage scores equals `tr((Aᵀ A) (Aᵀ A)⁺)`. -/
theorem sum_leverageScore_eq_trace {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    ∑ i : Fin n, leverageScore A i = ((Aᵀ * A) * (Aᵀ * A).covariancePseudoInverse).trace := by
  have h1 : ∑ i : Fin n, leverageScore A i =
      (A * (Aᵀ * A).covariancePseudoInverse * Aᵀ).trace := by
    simp only [leverageScore, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, Matrix.trace_mul_cycle, Matrix.mul_assoc]

/-- The sum of all leverage scores of a full-column-rank matrix equals `d`. -/
theorem sum_leverageScore_of_posDef {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hA : (Aᵀ * A).PosDef) :
    ∑ i : Fin n, leverageScore A i = (d : ℝ) := by
  rw [sum_leverageScore_eq_trace, Matrix.covariancePseudoInverse_of_posDef hA,
    Matrix.mul_nonsing_inv _ hA.det_pos.ne'.isUnit, Matrix.trace_one, Fintype.card_fin]

/-- For nonnegative weights `w`, the leverage score of `√W A` equals
`w_i * (a_iᵀ (Aᵀ W A)⁺ a_i)` (equation (2) / (4) of `main.tex`). -/
theorem leverageScore_weighted {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) {w : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (i : Fin n) :
    leverageScore (Matrix.diagonal (fun j ↦ Real.sqrt (w j)) * A) i =
      w i * (A i ⬝ᵥ ((weightedGram A w).covariancePseudoInverse *ᵥ A i)) := by
  unfold leverageScore
  rw [← weightedGram_eq_sqrt_transpose_mul A hw]
  have hrow : (Matrix.diagonal (fun j ↦ Real.sqrt (w j)) * A) i = Real.sqrt (w i) • A i := by
    ext k
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hrow, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, Real.mul_self_sqrt (hw i)]

/-- When `Aᵀ * A` is positive definite and `w > 0`, the leverage score of `√W A` equals
`w_i * (a_iᵀ (Aᵀ W A)⁻¹ a_i)`. -/
theorem leverageScore_weighted_of_posDef {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hA : (Aᵀ * A).PosDef) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (i : Fin n) :
    leverageScore (Matrix.diagonal (fun j ↦ Real.sqrt (w j)) * A) i =
      w i * (A i ⬝ᵥ ((weightedGram A w)⁻¹ *ᵥ A i)) := by
  rw [leverageScore_weighted A (fun j ↦ (hw j).le) i,
    Matrix.covariancePseudoInverse_of_posDef (posDef_weightedGram hA hw)]

/-- Factor-distortion bound for weighted leverage scores (used in `lem:approx-quadratic`):
if `c ≥ 1` and `c⁻¹ * v_i ≤ u_i ≤ c * v_i` for all `i`, then
`τ_i(√V A) ≤ c^2 * τ_i(√U A)` for every `i`. -/
theorem leverageScore_weighted_le_sq_mul {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    (hA : (Aᵀ * A).PosDef) {u v : Fin n → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    {c : ℝ} (hc : 1 ≤ c) (hlo : ∀ i, c⁻¹ * v i ≤ u i) (hhi : ∀ i, u i ≤ c * v i)
    (i : Fin n) :
    leverageScore (Matrix.diagonal (fun j ↦ Real.sqrt (v j)) * A) i ≤
      c ^ 2 * leverageScore (Matrix.diagonal (fun j ↦ Real.sqrt (u j)) * A) i := by
  have hcpos : 0 < c := by linarith
  rw [leverageScore_weighted_of_posDef hA hv, leverageScore_weighted_of_posDef hA hu]
  have hQv : (weightedGram A v).PosDef := posDef_weightedGram hA hv
  have hQu : (weightedGram A u).PosDef := posDef_weightedGram hA hu
  have hgram_le : weightedGram A u ≤ c • weightedGram A v := by
    rw [← weightedGram_smul]
    exact weightedGram_mono A hhi
  have hinv_le : c⁻¹ • (weightedGram A v)⁻¹ ≤ (weightedGram A u)⁻¹ := by
    have h1 := inv_le_inv_of_posDef_le hQu (hQv.smul hcpos) hgram_le
    rwa [inv_smul_of_posDef hcpos.ne' hQv] at h1
  have hquad_le : c⁻¹ * (A i ⬝ᵥ ((weightedGram A v)⁻¹ *ᵥ A i)) ≤
      A i ⬝ᵥ ((weightedGram A u)⁻¹ *ᵥ A i) := by
    have hq := (matrix_le_iff_quadForm (hQv.inv.smul (inv_pos.mpr hcpos)).isHermitian
      hQu.inv.isHermitian).mp hinv_le (A i)
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hq
  have hquad_v_le : A i ⬝ᵥ ((weightedGram A v)⁻¹ *ᵥ A i) ≤
      c * (A i ⬝ᵥ ((weightedGram A u)⁻¹ *ᵥ A i)) := by
    have := mul_le_mul_of_nonneg_left hquad_le hcpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at this
  have hvi_le : v i ≤ c * u i := by
    have := mul_le_mul_of_nonneg_left (hlo i) hcpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at this
  have hquad_nn : 0 ≤ A i ⬝ᵥ ((weightedGram A v)⁻¹ *ᵥ A i) := by
    simpa using hQv.inv.posSemidef.dotProduct_mulVec_nonneg (A i)
  calc v i * (A i ⬝ᵥ ((weightedGram A v)⁻¹ *ᵥ A i))
      ≤ (c * u i) * (c * (A i ⬝ᵥ ((weightedGram A u)⁻¹ *ᵥ A i))) :=
        mul_le_mul hvi_le hquad_v_le hquad_nn (mul_nonneg hcpos.le (hu i).le)
    _ = c ^ 2 * (u i * (A i ⬝ᵥ ((weightedGram A u)⁻¹ *ᵥ A i))) := by ring

/-- Bridge from quadratic-form bounds to the approximate John ellipsoid guarantee
`(1 / √(1 + ε)) • Q ⊆ P ⊆ √d • Q`. -/
theorem isApproxJohnEllipsoid_of_weighted_quad {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ}
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : Fin n, w i ≤ (d : ℝ))
    (hQ : (weightedGram A w).PosDef) {ε : ℝ} (hε : 0 ≤ ε)
    (hquad : ∀ i : Fin n, A i ⬝ᵥ ((weightedGram A w)⁻¹ *ᵥ A i) ≤ 1 + ε) :
    IsApproxJohnEllipsoid A ε (weightedGram A w) := by
  constructor
  · intro x hx
    have h1p : 0 < 1 + ε := by linarith
    have hr : 0 < 1 / Real.sqrt (1 + ε) := div_pos one_pos (Real.sqrt_pos.mpr h1p)
    rw [mem_smul_quadEllipsoid_iff hr] at hx
    have hsq : (1 / Real.sqrt (1 + ε)) ^ 2 = (1 + ε)⁻¹ := by
      rw [div_pow, one_pow, Real.sq_sqrt h1p.le, one_div]
    rw [hsq] at hx
    rw [mem_polytope_iff]
    intro i
    have hproj : (weightedGram A w * (weightedGram A w).covariancePseudoInverse) *ᵥ A i = A i := by
      rw [Matrix.covariancePseudoInverse_of_posDef hQ,
        Matrix.mul_nonsing_inv _ hQ.det_pos.ne'.isUnit, Matrix.one_mulVec]
    have hcs := sq_dotProduct_le_quadForm_pinv_mul_quadForm hQ.posSemidef hproj x
    rw [Matrix.covariancePseudoInverse_of_posDef hQ] at hcs
    have hq_nn : 0 ≤ x ⬝ᵥ (weightedGram A w *ᵥ x) := by
      simpa using hQ.posSemidef.dotProduct_mulVec_nonneg x
    have hle1 : (A i ⬝ᵥ x) ^ 2 ≤ 1 := by
      calc (A i ⬝ᵥ x) ^ 2
          ≤ (A i ⬝ᵥ ((weightedGram A w)⁻¹ *ᵥ A i)) * (x ⬝ᵥ (weightedGram A w *ᵥ x)) := hcs
        _ ≤ (1 + ε) * (1 + ε)⁻¹ := mul_le_mul (hquad i) hx hq_nn h1p.le
        _ = 1 := mul_inv_cancel₀ h1p.ne'
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · intro x hx
    rw [mem_polytope_iff] at hx
    by_cases hd : d = 0
    · subst hd
      refine ⟨0, ?_, ?_⟩
      · simp [mem_quadEllipsoid_iff]
      · ext i; exact Fin.elim0 i
    · have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      rw [mem_smul_quadEllipsoid_iff (Real.sqrt_pos.mpr hdpos), Real.sq_sqrt hdpos.le,
        quadForm_weightedGram]
      calc ∑ i : Fin n, w i * (A i ⬝ᵥ x) ^ 2
          ≤ ∑ i : Fin n, w i * 1 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
            have hi := hx i
            have := sq_le_sq' (abs_le.mp hi).1 (abs_le.mp hi).2
            simpa using this
        _ = ∑ i : Fin n, w i := by simp
        _ ≤ (d : ℝ) := hsum

/-! ### Straight-Line Real Arithmetic Programs (Algebraic Complexity Model) -/

/-- A single elementary real arithmetic operation in a straight-line program, reading from
previously defined wire indices. -/
inductive ArithOp : Type where
  | const (c : ℝ)
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | neg (i : ℕ)
  | mul (i j : ℕ)
  | div (i j : ℕ)
  | sqrt (i : ℕ)

/-- Evaluate one `ArithOp` against a wire valuation `w : ℕ → ℝ`. -/
noncomputable def evalArithOp (w : ℕ → ℝ) : ArithOp → ℝ
  | .const c => c
  | .add i j => w i + w j
  | .sub i j => w i - w j
  | .neg i => -(w i)
  | .mul i j => w i * w j
  | .div i j => w i / w j
  | .sqrt i => Real.sqrt (w i)

/-- Evaluate a constant instruction. -/
@[simp] theorem evalArithOp_const (w : ℕ → ℝ) (c : ℝ) : evalArithOp w (.const c) = c := by rfl
/-- Evaluate an addition instruction. -/
@[simp] theorem evalArithOp_add (w : ℕ → ℝ) (i j : ℕ) :
    evalArithOp w (.add i j) = w i + w j := by rfl
/-- Evaluate a subtraction instruction. -/
@[simp] theorem evalArithOp_sub (w : ℕ → ℝ) (i j : ℕ) :
    evalArithOp w (.sub i j) = w i - w j := by rfl
/-- Evaluate a negation instruction. -/
@[simp] theorem evalArithOp_neg (w : ℕ → ℝ) (i : ℕ) : evalArithOp w (.neg i) = -(w i) := by rfl
/-- Evaluate a multiplication instruction. -/
@[simp] theorem evalArithOp_mul (w : ℕ → ℝ) (i j : ℕ) :
    evalArithOp w (.mul i j) = w i * w j := by rfl
/-- Evaluate a division instruction. -/
@[simp] theorem evalArithOp_div (w : ℕ → ℝ) (i j : ℕ) :
    evalArithOp w (.div i j) = w i / w j := by rfl
/-- Evaluate a square-root instruction. -/
@[simp] theorem evalArithOp_sqrt (w : ℕ → ℝ) (i : ℕ) :
    evalArithOp w (.sqrt i) = Real.sqrt (w i) := by rfl

/-- Execute a list of arithmetic instructions sequentially, writing the `k`-th instruction's
output to wire `base + k`. -/
noncomputable def runArithOps : ℕ → List ArithOp → (ℕ → ℝ) → (ℕ → ℝ)
  | _, [], w => w
  | base, op :: ops, w => runArithOps (base + 1) ops (Function.update w base (evalArithOp w op))

/-- Executing the empty instruction list leaves wires unchanged. -/
@[simp] theorem runArithOps_nil (base : ℕ) (w : ℕ → ℝ) : runArithOps base [] w = w := by rfl

/-- Executing a non-empty instruction list updates wire `base` and continues at `base + 1`. -/
@[simp] theorem runArithOps_cons (base : ℕ) (op : ArithOp) (ops : List ArithOp) (w : ℕ → ℝ) :
    runArithOps base (op :: ops) w =
      runArithOps (base + 1) ops (Function.update w base (evalArithOp w op)) := by rfl

/-- Executing `ops` starting at `base` never overwrites wires `< base`. -/
theorem runArithOps_lt (base : ℕ) (ops : List ArithOp) (w : ℕ → ℝ) {k : ℕ} (hk : k < base) :
    runArithOps base ops w k = w k := by
  induction ops generalizing base w with
  | nil => rfl
  | cons op rest ih =>
    simp only [runArithOps]
    rw [ih (base + 1) _ (Nat.lt_succ_of_lt hk), Function.update_of_ne (Nat.ne_of_lt hk)]

/-- Sequential composition of `runArithOps` across list concatenation. -/
theorem runArithOps_append (base : ℕ) (ops₁ ops₂ : List ArithOp) (w : ℕ → ℝ) :
    runArithOps base (ops₁ ++ ops₂) w =
      runArithOps (base + ops₁.length) ops₂ (runArithOps base ops₁ w) := by
  induction ops₁ generalizing base w with
  | nil => simp [runArithOps]
  | cons op rest ih =>
    simp only [List.cons_append, runArithOps, List.length_cons]
    rw [ih (base + 1)]
    congr 1
    omega

/-- A straight-line real arithmetic program with `nIn` inputs, `nOut` outputs, and exact
operation count `instrs.length`. -/
structure ArithProgram (nIn nOut : ℕ) : Type where
  /-- Sequence of real arithmetic operations; instruction `k` writes to wire `nIn + k`. -/
  instrs : List ArithOp
  /-- Wire indices designating each output coordinate. -/
  outputs : Fin nOut → ℕ

/-- The exact number of real field/arithmetic operations executed by an `ArithProgram`. -/
def ArithProgram.numOps {nIn nOut : ℕ} (p : ArithProgram nIn nOut) : ℕ :=
  p.instrs.length

/-- Equation lemma for `ArithProgram.numOps` on a constructed program. -/
@[simp] theorem ArithProgram.numOps_mk {nIn nOut : ℕ} (instrs : List ArithOp)
    (outputs : Fin nOut → ℕ) :
    (ArithProgram.mk (nIn := nIn) instrs outputs).numOps = instrs.length := by rfl

/-- Initial wire state placing input `x : Fin nIn → ℝ` on wires `0, …, nIn - 1`. -/
def initWires {nIn : ℕ} (x : Fin nIn → ℝ) : ℕ → ℝ :=
  fun k ↦ if h : k < nIn then x ⟨k, h⟩ else 0

/-- Final wire valuation after executing `p` on input `x`. -/
noncomputable def ArithProgram.finalWires {nIn nOut : ℕ} (p : ArithProgram nIn nOut)
    (x : Fin nIn → ℝ) : ℕ → ℝ :=
  runArithOps nIn p.instrs (initWires x)

/-- Output vector computed by executing `p` on input `x`. -/
noncomputable def ArithProgram.eval {nIn nOut : ℕ} (p : ArithProgram nIn nOut)
    (x : Fin nIn → ℝ) : Fin nOut → ℝ :=
  fun i ↦ p.finalWires x (p.outputs i)

/-- Output coordinate formula for `ArithProgram.eval`. -/
theorem ArithProgram.eval_apply {nIn nOut : ℕ} (p : ArithProgram nIn nOut)
    (x : Fin nIn → ℝ) (i : Fin nOut) :
    p.eval x i = runArithOps nIn p.instrs (initWires x) (p.outputs i) := by rfl

/-- Flatten a matrix `A : Matrix (Fin m) (Fin n) ℝ` into a vector `Fin (m * n) → ℝ` in
row-major order. -/
def encodeMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Fin (m * n) → ℝ :=
  fun idx ↦ A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Unflatten a vector `v : Fin (m * n) → ℝ` into a matrix `Matrix (Fin m) (Fin n) ℝ`. -/
def decodeMat {m n : ℕ} (v : Fin (m * n) → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))

/-- Entry formula for `decodeMat`. -/
@[simp] theorem decodeMat_apply {m n : ℕ} (v : Fin (m * n) → ℝ) (i : Fin m) (j : Fin n) :
    decodeMat v i j = v (finProdFinEquiv (i, j)) := by rfl

/-- Encode a pair of matrices `(A, B)` as a flat input vector of length `m * k + k * t`. -/
def encodeMatPair {m k t : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin t) ℝ) :
    Fin (m * k + k * t) → ℝ :=
  Fin.append (encodeMat A) (encodeMat B)

/-- Wire index of entry `(i, j)` of the left matrix `A : Fin m × Fin k` in `encodeMatPair`. -/
def leftMatWire {m k : ℕ} (i : Fin m) (j : Fin k) : ℕ :=
  (finProdFinEquiv (i, j)).val

/-- Wire index bound for `leftMatWire`. -/
theorem leftMatWire_lt {m k : ℕ} (i : Fin m) (j : Fin k) :
    leftMatWire i j < m * k :=
  (finProdFinEquiv (i, j)).isLt

/-- Wire index of entry `(j, r)` of the right matrix `B : Fin k × Fin t` in `encodeMatPair`. -/
def rightMatWire {m k t : ℕ} (j : Fin k) (r : Fin t) : ℕ :=
  m * k + (finProdFinEquiv (j, r)).val

/-- Wire index bound for `rightMatWire`. -/
theorem rightMatWire_lt {m k t : ℕ} (j : Fin k) (r : Fin t) :
    rightMatWire (m := m) j r < m * k + k * t :=
  Nat.add_lt_add_left (finProdFinEquiv (j, r)).isLt (m * k)

/-- `initWires (encodeMatPair A B)` reads `A i j` at `leftMatWire i j`. -/
theorem initWires_encodeMatPair_left {m k t : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin t) ℝ) (i : Fin m) (j : Fin k) :
    initWires (encodeMatPair A B) (leftMatWire i j) = A i j := by
  have hlt : leftMatWire i j < m * k + k * t :=
    Nat.lt_of_lt_of_le (finProdFinEquiv (i, j)).isLt (Nat.le_add_right _ _)
  unfold initWires
  rw [dite_eq_left hlt]
  have hcast : (⟨leftMatWire i j, hlt⟩ : Fin (m * k + k * t)) =
      Fin.castAdd (k * t) (finProdFinEquiv (i, j)) := by
    ext; rfl
  rw [hcast, encodeMatPair, Fin.append_left]
  simp [encodeMat]

/-- `initWires (encodeMatPair A B)` reads `B j r` at `rightMatWire j r`. -/
theorem initWires_encodeMatPair_right {m k t : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin t) ℝ) (j : Fin k) (r : Fin t) :
    initWires (encodeMatPair A B) (rightMatWire (m := m) j r) = B j r := by
  have hlt : rightMatWire (m := m) j r < m * k + k * t :=
    Nat.add_lt_add_left (finProdFinEquiv (j, r)).isLt (m * k)
  unfold initWires
  rw [dite_eq_left hlt]
  have hcast : (⟨rightMatWire (m := m) j r, hlt⟩ : Fin (m * k + k * t)) =
      Fin.natAdd (m * k) (finProdFinEquiv (j, r)) := by
    ext; rfl
  rw [hcast, encodeMatPair, Fin.append_right]
  simp [encodeMat]

/-- A verified real arithmetic straight-line algorithm for multiplying an `m × k` matrix by a
`k × t` matrix, with exact operation count `prog.numOps`. -/
structure MatMulAlgorithm (m k t : ℕ) : Type where
  /-- The underlying straight-line arithmetic program. -/
  prog : ArithProgram (m * k + k * t) (m * t)
  /-- Exactness: executing `prog` on `(A, B)` produces `A * B`. -/
  correct : ∀ (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin t) ℝ),
    decodeMat (prog.eval (encodeMatPair A B)) = A * B

/-- Structurally recursive helper accumulating a sum of wire values into wire `acc`. -/
def emitSumWiresAux (base acc : ℕ) : List ℕ → List ArithOp × ℕ
  | [] => ([], acc)
  | j :: rest =>
    let tail := emitSumWiresAux (base + 1) base rest
    (.add acc j :: tail.1, tail.2)

/-- Length of `emitSumWiresAux` equals `L.length`. -/
theorem emitSumWiresAux_length (base acc : ℕ) (L : List ℕ) :
    (emitSumWiresAux base acc L).1.length = L.length := by
  induction L generalizing base acc with
  | nil => rfl
  | cons j rest ih =>
    simp only [emitSumWiresAux, List.length_cons, ih]

/-- Output wire bound for `emitSumWiresAux`. -/
theorem emitSumWiresAux_wire_lt (base acc : ℕ) (L : List ℕ) (hacc : acc < base) :
    (emitSumWiresAux base acc L).2 < base + L.length := by
  induction L generalizing base acc with
  | nil => simpa [emitSumWiresAux] using hacc
  | cons j rest ih =>
    simp only [emitSumWiresAux, List.length_cons]
    have h := ih (base + 1) base (Nat.lt_succ_self base)
    omega

/-- Correctness of `emitSumWiresAux`. -/
theorem emitSumWiresAux_correct (base acc : ℕ) (L : List ℕ) (w : ℕ → ℝ)
    (hacc : acc < base) (hL : ∀ idx ∈ L, idx < base) :
    runArithOps base (emitSumWiresAux base acc L).1 w (emitSumWiresAux base acc L).2 =
      w acc + (L.map w).sum := by
  induction L generalizing base acc w with
  | nil =>
    simp [emitSumWiresAux]
  | cons j rest ih =>
    simp only [emitSumWiresAux, runArithOps, evalArithOp]
    have hrest : ∀ idx ∈ rest, idx < base + 1 := fun idx hidx ↦
      Nat.lt_succ_of_lt (hL idx (List.mem_cons_of_mem j hidx))
    rw [ih (base + 1) base (Function.update w base (w acc + w j)) (Nat.lt_succ_self base) hrest,
      Function.update_self]
    have hmap : rest.map (Function.update w base (w acc + w j)) = rest.map w := by
      refine List.map_congr_left fun idx hidx ↦ ?_
      exact Function.update_of_ne (Nat.ne_of_lt (hL idx (List.mem_cons_of_mem j hidx))) _ _
    rw [hmap, List.map_cons, List.sum_cons, add_assoc]

/-- Emit instructions computing `∑ l ∈ L, w (wires l)` starting at wire `base`, returning
the emitted instructions and the wire index holding the sum. -/
def emitSumWires (base : ℕ) : List ℕ → List ArithOp × ℕ
  | [] => ([.const 0], base)
  | i :: rest => emitSumWiresAux base i rest

/-- Operation count bound for `emitSumWires`: at most `max 1 L.length`. -/
theorem emitSumWires_length_le (base : ℕ) (L : List ℕ) :
    (emitSumWires base L).1.length ≤ max 1 L.length := by
  cases L with
  | nil => simp [emitSumWires]
  | cons i rest =>
    simp only [emitSumWires, emitSumWiresAux_length, List.length_cons]
    omega

/-- Output wire bound for `emitSumWires`. -/
theorem emitSumWires_wire_lt (base : ℕ) (L : List ℕ) (hL : ∀ idx ∈ L, idx < base) :
    (emitSumWires base L).2 < base + (emitSumWires base L).1.length := by
  cases L with
  | nil => simp [emitSumWires]
  | cons i rest =>
    simp only [emitSumWires, emitSumWiresAux_length]
    exact emitSumWiresAux_wire_lt base i rest (hL i (by simp))

/-- Correctness of `emitSumWires`. -/
theorem emitSumWires_correct (base : ℕ) (L : List ℕ) (w : ℕ → ℝ)
    (hL : ∀ idx ∈ L, idx < base) :
    runArithOps base (emitSumWires base L).1 w (emitSumWires base L).2 = (L.map w).sum := by
  cases L with
  | nil => simp [emitSumWires, runArithOps, evalArithOp]
  | cons i rest =>
    simp only [emitSumWires, List.map_cons, List.sum_cons]
    exact emitSumWiresAux_correct base i rest w (hL i (by simp))
      fun idx hidx ↦ hL idx (List.mem_cons_of_mem i hidx)

/-- Emit instructions computing `∑ j : Fin k, w (a j) * w (b j)` starting at `base`. -/
def emitDotProd {k : ℕ} (base : ℕ) (a b : Fin k → ℕ) : List ArithOp × ℕ :=
  let mulOps : List ArithOp := (List.finRange k).map fun j ↦ .mul (a j) (b j)
  let prodWires : List ℕ := (List.finRange k).map fun j ↦ base + j.val
  let sumRes := emitSumWires (base + k) prodWires
  (mulOps ++ sumRes.1, sumRes.2)

/-- Operation count of `emitDotProd`: at most `2 * k + 1`. -/
theorem emitDotProd_length_le {k : ℕ} (base : ℕ) (a b : Fin k → ℕ) :
    (emitDotProd base a b).1.length ≤ 2 * k + 1 := by
  simp only [emitDotProd, List.length_append, List.length_map, List.length_finRange]
  have h := emitSumWires_length_le (base + k) ((List.finRange k).map fun j ↦ base + j.val)
  simp only [List.length_map, List.length_finRange] at h
  omega

/-- Output wire bound for `emitDotProd`. -/
theorem emitDotProd_wire_lt {k : ℕ} (base : ℕ) (a b : Fin k → ℕ) :
    (emitDotProd base a b).2 < base + (emitDotProd base a b).1.length := by
  simp only [emitDotProd, List.length_append, List.length_map, List.length_finRange]
  have hlt := emitSumWires_wire_lt (base + k) ((List.finRange k).map fun j ↦ base + j.val)
    (fun idx hidx ↦ by
      rcases List.mem_map.mp hidx with ⟨j, _, rfl⟩
      omega)
  omega

/-- Helper: running a list of independent instructions that only read wires `< base` writes the
`j`-th result to wire `base + j`. -/
theorem runArithOps_map_of_lt {α : Type*} (base : ℕ) (L : List α) (f : α → ArithOp)
    (w : ℕ → ℝ) (hf : ∀ x ∈ L, ∀ w', (∀ r < base, w' r = w r) →
      evalArithOp w' (f x) = evalArithOp w (f x)) :
    ∀ (idx : ℕ) (hidx : idx < L.length),
      runArithOps base (L.map f) w (base + idx) = evalArithOp w (f (L[idx])) := by
  induction L generalizing base w with
  | nil =>
    intro idx hidx; simp at hidx
  | cons x rest ih =>
    intro idx hidx
    simp only [List.map_cons, runArithOps]
    cases idx with
    | zero =>
      simp only [Nat.add_zero]
      rw [runArithOps_lt (base + 1) _ _ (Nat.lt_succ_self base), Function.update_self]
      rfl
    | succ idx' =>
      have hidx' : idx' < rest.length := Nat.lt_of_succ_lt_succ hidx
      have heq : base + (idx' + 1) = (base + 1) + idx' := by omega
      rw [heq]
      have hf' : ∀ y ∈ rest, ∀ w',
          (∀ r < base + 1, w' r = Function.update w base (evalArithOp w (f x)) r) →
          evalArithOp w' (f y) =
            evalArithOp (Function.update w base (evalArithOp w (f x))) (f y) := by
        intro y hy w' hw'
        have h1 : evalArithOp w' (f y) = evalArithOp w (f y) :=
          hf y (List.mem_cons_of_mem x hy) w' fun r hr ↦ by
            rw [hw' r (Nat.lt_succ_of_lt hr), Function.update_of_ne (Nat.ne_of_lt hr)]
        have h2 : evalArithOp (Function.update w base (evalArithOp w (f x))) (f y) =
            evalArithOp w (f y) :=
          hf y (List.mem_cons_of_mem x hy) _ fun r hr ↦
            Function.update_of_ne (Nat.ne_of_lt hr) _ _
        rw [h1, h2]
      rw [ih (base + 1) (Function.update w base (evalArithOp w (f x))) hf' idx' hidx']
      exact hf rest[idx'] (List.mem_cons_of_mem x (List.getElem_mem hidx')) _ fun r hr ↦
        Function.update_of_ne (Nat.ne_of_lt hr) _ _

/-- Correctness of `emitDotProd`. -/
theorem emitDotProd_correct {k : ℕ} (base : ℕ) (a b : Fin k → ℕ) (w : ℕ → ℝ)
    (ha : ∀ j, a j < base) (hb : ∀ j, b j < base) :
    runArithOps base (emitDotProd base a b).1 w (emitDotProd base a b).2 =
      ∑ j : Fin k, w (a j) * w (b j) := by
  simp only [emitDotProd]
  rw [runArithOps_append]
  simp only [List.length_map, List.length_finRange]
  set w₁ := runArithOps base ((List.finRange k).map fun j ↦ ArithOp.mul (a j) (b j)) w
  have hlt : ∀ idx ∈ (List.finRange k).map (fun j ↦ base + j.val), idx < base + k := by
    intro idx hidx
    rcases List.mem_map.mp hidx with ⟨j, _, rfl⟩
    omega
  rw [emitSumWires_correct (base + k) _ w₁ hlt, List.map_map]
  have hcongr : List.map (w₁ ∘ fun j : Fin k ↦ base + j.val) (List.finRange k) =
      List.map (fun j : Fin k ↦ w (a j) * w (b j)) (List.finRange k) := by
    refine List.map_congr_left fun j _ ↦ ?_
    simp only [Function.comp_apply]
    have hrun := runArithOps_map_of_lt base (List.finRange k) (fun j ↦ ArithOp.mul (a j) (b j)) w
      (fun x _ w' hw' ↦ by
        simp only [evalArithOp, hw' (a x) (ha x), hw' (b x) (hb x)])
      j.val (by simp)
    simpa [w₁, evalArithOp, List.getElem_finRange] using hrun
  rw [hcongr, ← Fin.sum_univ_def]

/-- Helper emitting dot products for a list of output positions `(i, r)`. -/
def emitStandardMatMulList (m k t : ℕ) (base : ℕ) :
    List (Fin m × Fin t) → List ArithOp × (Fin m × Fin t → ℕ)
  | [] => ([], fun _ ↦ 0)
  | (i, r) :: rest =>
    let res := emitDotProd (k := k) base (fun j : Fin k ↦ leftMatWire i j)
      (fun j : Fin k ↦ rightMatWire (m := m) j r)
    let tail := emitStandardMatMulList m k t (base + res.1.length) rest
    (res.1 ++ tail.1, fun p ↦ if p = (i, r) then res.2 else tail.2 p)

/-- Operation count bound for `emitStandardMatMulList`. -/
theorem emitStandardMatMulList_length_le (m k t base : ℕ) (L : List (Fin m × Fin t)) :
    (emitStandardMatMulList m k t base L).1.length ≤ L.length * (2 * k + 1) := by
  induction L generalizing base with
  | nil => simp [emitStandardMatMulList]
  | cons p rest ih =>
    rcases p with ⟨i, r⟩
    simp only [emitStandardMatMulList, List.length_append, List.length_cons]
    have h1 := emitDotProd_length_le (k := k) base (fun j : Fin k ↦ leftMatWire i j)
      (fun j : Fin k ↦ rightMatWire (m := m) j r)
    have h2 := ih (base + (emitDotProd (k := k) base (fun j : Fin k ↦ leftMatWire i j)
      (fun j : Fin k ↦ rightMatWire (m := m) j r)).1.length)
    calc _ ≤ (2 * k + 1) + rest.length * (2 * k + 1) := Nat.add_le_add h1 h2
      _ = (rest.length + 1) * (2 * k + 1) := by ring

/-- Correctness of `emitStandardMatMulList` on duplicate-free lists of output pairs. -/
theorem emitStandardMatMulList_correct {m k t : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin t) ℝ) (base : ℕ) (L : List (Fin m × Fin t)) (w : ℕ → ℝ)
    (hbase : m * k + k * t ≤ base) (hnodup : L.Nodup)
    (hwL : ∀ i j, w (leftMatWire i j) = A i j)
    (hwR : ∀ j r, w (rightMatWire (m := m) j r) = B j r) :
    ∀ p ∈ L,
      runArithOps base (emitStandardMatMulList m k t base L).1 w
        ((emitStandardMatMulList m k t base L).2 p) = (A * B) p.1 p.2 := by
  induction L generalizing base w with
  | nil => intro p hp; simp at hp
  | cons p₀ rest ih =>
    rcases p₀ with ⟨i₀, r₀⟩
    obtain ⟨_, hnodup_rest⟩ := List.nodup_cons.mp hnodup
    intro p hp
    simp only [emitStandardMatMulList]
    let res := emitDotProd (k := k) base (fun j : Fin k ↦ leftMatWire i₀ j)
      (fun j : Fin k ↦ rightMatWire (m := m) j r₀)
    let w₁ := runArithOps base res.1 w
    rw [runArithOps_append]
    by_cases hpeq : p = (i₀, r₀)
    · subst hpeq
      simp only [ite_true]
      rw [runArithOps_lt (base + res.1.length) _ w₁ (emitDotProd_wire_lt base _ _)]
      have ha : ∀ j : Fin k, leftMatWire i₀ j < base := fun j ↦
        Nat.lt_of_lt_of_le
          (Nat.lt_of_lt_of_le (finProdFinEquiv (i₀, j)).isLt (Nat.le_add_right _ _)) hbase
      have hb : ∀ j : Fin k, rightMatWire (m := m) j r₀ < base := fun j ↦
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (finProdFinEquiv (j, r₀)).isLt (m * k)) hbase
      dsimp only [w₁, res]
      rw [emitDotProd_correct base _ _ w ha hb]
      simp only [Matrix.mul_apply, hwL, hwR]
    · simp only [hpeq, ite_false]
      have hprest : p ∈ rest := (List.mem_cons.mp hp).resolve_left hpeq
      have hw₁L : ∀ i j, w₁ (leftMatWire i j) = A i j := fun i j ↦ by
        have hlt : leftMatWire i j < base :=
          Nat.lt_of_lt_of_le
            (Nat.lt_of_lt_of_le (finProdFinEquiv (i, j)).isLt (Nat.le_add_right _ _)) hbase
        dsimp only [w₁]
        rw [runArithOps_lt base res.1 w hlt, hwL]
      have hw₁R : ∀ j r, w₁ (rightMatWire (m := m) j r) = B j r := fun j r ↦ by
        have hlt : rightMatWire (m := m) j r < base :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (finProdFinEquiv (j, r)).isLt (m * k)) hbase
        dsimp only [w₁]
        rw [runArithOps_lt base res.1 w hlt, hwR]
      exact ih (base + res.1.length) w₁ (Nat.le_trans hbase (Nat.le_add_right _ _))
        hnodup_rest hw₁L hw₁R p hprest

/-- Naive `O(m k t)` matrix multiplication straight-line algorithm (`≤ m * t * (2 * k + 1)` ops). -/
def standardMatMulAlgorithm (m k t : ℕ) : MatMulAlgorithm m k t :=
  let pairs := (List.finRange (m * t)).map finProdFinEquiv.symm
  let built := emitStandardMatMulList m k t (m * k + k * t) pairs
  { prog := ⟨built.1, fun idx ↦ built.2 (finProdFinEquiv.symm idx)⟩
    correct := fun A B ↦ by
      ext i r
      simp only [decodeMat, Matrix.of_apply, ArithProgram.eval, ArithProgram.finalWires,
        Equiv.symm_apply_apply]
      have hnodup : pairs.Nodup :=
        (List.nodup_finRange (m * t)).map finProdFinEquiv.symm.injective
      have hmem : (i, r) ∈ pairs := by
        refine List.mem_map.mpr ⟨finProdFinEquiv (i, r), List.mem_finRange _, ?_⟩
        simp
      exact emitStandardMatMulList_correct A B (m * k + k * t) pairs
        (initWires (encodeMatPair A B)) le_rfl hnodup
        (initWires_encodeMatPair_left A B) (initWires_encodeMatPair_right A B) (i, r) hmem }

/-- Exact operation count bound for `standardMatMulAlgorithm`: at most `m * t * (2 * k + 1)`. -/
theorem standardMatMulAlgorithm_numOps_le (m k t : ℕ) :
    (standardMatMulAlgorithm m k t).prog.numOps ≤ m * t * (2 * k + 1) := by
  simpa [standardMatMulAlgorithm, ArithProgram.numOps, List.length_map, List.length_finRange]
    using emitStandardMatMulList_length_le m k t (m * k + k * t)
      ((List.finRange (m * t)).map finProdFinEquiv.symm)

/-! ### Public Unfolding API Lemmas -/

/-- Characterization of `IsApproxJohnEllipsoid A ε M`. -/
theorem isApproxJohnEllipsoid_iff {n d : ℕ} {A : Matrix (Fin n) (Fin d) ℝ} {ε : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} :
    IsApproxJohnEllipsoid A ε M ↔
      (1 / Real.sqrt (1 + ε)) • quadEllipsoid M ⊆ polytope A ∧
        polytope A ⊆ Real.sqrt (d : ℝ) • quadEllipsoid M := by rfl

/-- Characterization of `IsApproxScalar ε a b` (`a = (1 ± ε) b`). -/
theorem isApproxScalar_iff {ε a b : ℝ} :
    IsApproxScalar ε a b ↔ (1 - ε) * b ≤ a ∧ a ≤ (1 + ε) * b := by rfl

/-- Characterization of `IsApproxLoewner ε Q R` (`Q = (1 ± ε) R`). -/
theorem isApproxLoewner_iff {d : ℕ} {ε : ℝ} {Q R : Matrix (Fin d) (Fin d) ℝ} :
    IsApproxLoewner ε Q R ↔ (1 - ε) • R ≤ Q ∧ Q ≤ (1 + ε) • R := by rfl

/-- Explicit matrix formula for `weightedGram A w`. -/
theorem weightedGram_eq {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (w : Fin n → ℝ) :
    weightedGram A w = Aᵀ * Matrix.diagonal w * A := by rfl

/-- Sum-of-outer-products formula `weightedGram A w = ∑ i, w i • vecMulVec (A i) (A i)`. -/
theorem weightedGram_eq_sum_vecMulVec {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) (w : Fin n → ℝ) :
    weightedGram A w = ∑ i : Fin n, w i • Matrix.vecMulVec (A i) (A i) := by
  ext r c
  simp only [weightedGram, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  trans ∑ i : Fin n, A i r * w i * A i c
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · refine Finset.sum_congr rfl fun i _ ↦ by ring

end Papers.arxiv_2501_01801
