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

public import PaperLib.NumericalAnalysis.LinearAlgebra.LocalMultigrid
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Papers.arxiv_2509_09023.CompositeSolvers

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Near-Null Error Components, Standard Smoothers, and Multilevel Solvers

Formalization of Section 3 of `arXiv:2509.09023` (*Characterization of the near-null error
components utilized in composite adaptive AMG solvers*, A. J. Nelson & P. S. Vassilevski):
Eqs. (5)–(7), Theorem 1, and Proposition 1 (i)–(iii).

## Main declarations

- Theorem 1: `stationaryIterStep`, `nearNullComponent_norm_sq_le`,
  `nearNullComponent_energyNorm_le`.
- Prop. 1 (i)–(iii): `l1Smoother`, `scaledL1Smoother`, `symmGaussSeidelSolver`, `iterSolver`,
  `twoGridSolver`, `MGCycleHierarchy`, `mgCycleSolver`, `compositeSolverList`, and witness.

## Source correspondence

- `main.tex`, Section 3: Eqs. (5)–(7)
  (`\eqref{iteration with B}`, `\eqref{norm equivalence}`, `\eqref{stall inequality}`),
  Theorem 1, and Proposition 1 (i)–(iii).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_09023

open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace Matrix

section MatrixHelpers

private lemma diagonal_le_smul_one {n : Type*} [DecidableEq n] {d : n → ℝ} {c : ℝ}
    (hc : ∀ i, d i ≤ c) : Matrix.diagonal d ≤ c • (1 : Matrix n n ℝ) := by
  rw [Matrix.le_iff]; convert Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hc i) using 1
  ext i j; by_cases h : i = j <;> simp [h]

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inv_inv_u {M : Matrix n n ℝ} (hM : IsUnit M) : M⁻¹⁻¹ = M :=
  Matrix.nonsing_inv_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)

private lemma mul_inv_u {M : Matrix n n ℝ} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)

private lemma inv_mul_u {M : Matrix n n ℝ} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM)

omit [DecidableEq n] in
private lemma dot_nn {M : Matrix n n ℝ} (hM : M.PosSemidef) (x : n → ℝ) :
    0 ≤ dotProduct x (M *ᵥ x) := by simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x

private lemma l2_opNorm_smul_one_le {c : ℝ} (hc : 0 ≤ c) : ‖c • (1 : Matrix n n ℝ)‖ ≤ c := by
  rw [norm_smul, Real.norm_of_nonneg hc]; exact mul_le_of_le_one_right hc Matrix.l2_opNorm_one_le

private lemma conj_one_sub_inv_mul {A B : Matrix n n ℝ} (hA : A.IsSymm) :
    (1 - (Bᵀ)⁻¹ * A)ᴴ = 1 - A * B⁻¹ := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, hA.eq]

private lemma cfcSqrt_inv_mul_inv {A : Matrix n n ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
  set S := CFC.sqrt A; have hS := hA.isStrictlyPositive.isUnit_cfcSqrt A
  refine (Matrix.inv_eq_right_inv ?_).symm; rw [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg,
    Matrix.mul_assoc, ← Matrix.mul_assoc S S⁻¹, mul_inv_u hS, Matrix.one_mul, mul_inv_u hS]

private lemma cfcSqrt_inv_conj_mono (A : Matrix n n ℝ) {X Y : Matrix n n ℝ} (hXY : X ≤ Y) :
    (CFC.sqrt A)⁻¹ * X * (CFC.sqrt A)⁻¹ ≤ (CFC.sqrt A)⁻¹ * Y * (CFC.sqrt A)⁻¹ := by
  have hS_inv : ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.inv.eq
  rw [Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
  nth_rw 1 [← hS_inv]
  exact (Matrix.le_iff.mp hXY).conjTranspose_mul_mul_same _

private lemma cfcSqrt_conj_le_one {A M : Matrix n n ℝ} (hA : A.PosDef) (hM : M ≤ A⁻¹) :
    CFC.sqrt A * M * CFC.sqrt A ≤ 1 := by
  set S := CFC.sqrt A; have hS := hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hS_h : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq
  have hc := Matrix.le_iff.mp hM; rw [Matrix.PosDef.inv_sub_eq_conjugate hA M] at hc
  have h := hc.conjTranspose_mul_mul_same S
  rw [hS_h] at h; rw [Matrix.le_iff]
  rwa [show S * (S⁻¹ * (1 - S * M * S) * S⁻¹) * S = (S * S⁻¹) * (1 - S * M * S) * (S⁻¹ * S) by
    simp only [Matrix.mul_assoc], mul_inv_u hS, inv_mul_u hS, Matrix.one_mul, Matrix.mul_one] at h

end MatrixHelpers

/-! ### Stationary iterative process (Eq. (5)) and Theorem 1 -/

section NearNullCharacterization
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- One step `x + B⁻¹ *ᵥ (b - A *ᵥ x)` of the stationary iterative method (Eq. (5)). -/
noncomputable def stationaryIterStep (A B : Matrix n n ℝ) (b x : n → ℝ) : n → ℝ :=
  x + B⁻¹ *ᵥ (b - A *ᵥ x)

/-- Definitional expansion of `stationaryIterStep`. -/
theorem stationaryIterStep_def (A B : Matrix n n ℝ) (b x : n → ℝ) :
  stationaryIterStep A B b x = x + B⁻¹ *ᵥ (b - A *ᵥ x) := by rfl

/-- Coordinatewise evaluation of `stationaryIterStep`. -/
@[simp] theorem stationaryIterStep_apply (A B : Matrix n n ℝ) (b x : n → ℝ) (i : n) :
  stationaryIterStep A B b x i = x i + (B⁻¹ *ᵥ (b - A *ᵥ x)) i := by rfl

/-- Residual update identity `B *ᵥ (xₖ - xₖ₋₁) = -(A *ᵥ xₖ₋₁)` for `b = 0` (Eq. (5)). -/
theorem mulVec_stationaryIterStep_sub (A : Matrix n n ℝ) {B : Matrix n n ℝ} (hB : IsUnit B)
    (x : n → ℝ) : B *ᵥ (stationaryIterStep A B 0 x - x) = -(A *ᵥ x) := by
  rw [stationaryIterStep_def, add_sub_cancel_left, zero_sub, Matrix.mulVec_mulVec, mul_inv_u hB,
    Matrix.one_mulVec]

/-- Error propagation form `stationaryIterStep A B 0 x = (1 - B⁻¹ * A) *ᵥ x`. -/
theorem stationaryIterStep_zero_eq (A B : Matrix n n ℝ) (x : n → ℝ) :
    stationaryIterStep A B 0 x = (1 - B⁻¹ * A) *ᵥ x := by
  rw [stationaryIterStep_def, zero_sub, Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, sub_eq_add_neg]

/-- Exact `A`-energy dissipation identity for symmetric invertible `B`. -/
theorem energyQuad_sub_one_sub_inv_mul_posDef {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hBu : IsUnit B) (w : n → ℝ) :
    Matrix.energyQuad A w - Matrix.energyQuad A ((1 - B⁻¹ * A) *ᵥ w) =
      dotProduct (A *ᵥ w) (B⁻¹ *ᵥ (A *ᵥ w)) +
        dotProduct (B⁻¹ *ᵥ (A *ᵥ w)) ((B - A) *ᵥ (B⁻¹ *ᵥ (A *ᵥ w))) := by
  have hid := energyQuad_sub_one_sub_inv_mul hA hBu w; dsimp only at hid
  rw [hid, hB.eq, show B + B - A = B + (B - A) by abel, Matrix.add_mulVec, dotProduct_add,
    dotProduct_comm _ (B *ᵥ _), Matrix.mulVec_mulVec, mul_inv_u hBu, Matrix.one_mulVec]

/-- For SPD `B` with `A ≤ B`, a stationary step never increases the `A`-energy quadratic form. -/
theorem energyQuad_one_sub_inv_mul_le {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : A ≤ B) (w : n → ℝ) :
    Matrix.energyQuad A ((1 - B⁻¹ * A) *ᵥ w) ≤ Matrix.energyQuad A w := by
  linarith [energyQuad_sub_one_sub_inv_mul_posDef hA.isHermitian.isSymm hB.isHermitian.isSymm
    hB.isUnit w, dot_nn hB.inv.posSemidef (A *ᵥ w), dot_nn (Matrix.le_iff.mp hAB) (B⁻¹ *ᵥ (A *ᵥ w))]

/-- Near-null bound: `(1 - δ) ‖w‖_A² ≤ ‖(I - B⁻¹ A) w‖_A²` yields `‖A w‖² ≤ ‖B‖ * δ * ‖w‖_A²`. -/
theorem nearNullComponent_norm_sq_le_l2_opNorm {A B : Matrix n n ℝ} (hA : A.PosDef)
    (hB : B.PosDef) (hAB : A ≤ B) {δ : ℝ} {w : n → ℝ}
    (hstall : (1 - δ) * Matrix.energyQuad A w ≤ Matrix.energyQuad A ((1 - B⁻¹ * A) *ᵥ w)) :
    dotProduct (A *ᵥ w) (A *ᵥ w) ≤ ‖B‖ * δ * Matrix.energyQuad A w := by
  have hBinv : dotProduct (A *ᵥ w) (B⁻¹ *ᵥ (A *ᵥ w)) ≤ δ * Matrix.energyQuad A w := by
    linarith [energyQuad_sub_one_sub_inv_mul_posDef hA.isHermitian.isSymm hB.isHermitian.isSymm
      hB.isUnit w, dot_nn (Matrix.le_iff.mp hAB) (B⁻¹ *ᵥ (A *ᵥ w))]
  exact (le_l2_opNorm_mul_dotProduct_inv hB (A *ᵥ w)).trans
    ((mul_le_mul_of_nonneg_left hBinv (norm_nonneg B)).trans_eq (by ring))

/-- When `n` is nonempty, `A.PosDef`, `A ≤ B`, and `‖B‖ ≤ c₀ * ‖A‖`, necessarily `1 ≤ c₀`. -/
theorem one_le_of_posDef_le_l2_opNorm [Nonempty n] {A B : Matrix n n ℝ} (hA : A.PosDef)
    (hAB : A ≤ B) {c₀ : ℝ} (hnorm : ‖B‖ ≤ c₀ * ‖A‖) : 1 ≤ c₀ := by
  have := l2_opNorm_pos_of_posDef hA; nlinarith [posSemidef_l2_opNorm_le_of_le hA.posSemidef hAB]

/-- **Theorem 1**: for SPD `A ≤ B` with `‖B‖ ≤ c₀ * ‖A‖`,
`0 ≤ δ`, and `(1 - δ) ‖w‖_A² ≤ ‖(I - B⁻¹ A) w‖_A²`, `‖A w‖² ≤ c₀ * ‖A‖ * δ * ‖w‖_A²`. -/
theorem nearNullComponent_norm_sq_le {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : A ≤ B) {c₀ δ : ℝ} (hnorm : ‖B‖ ≤ c₀ * ‖A‖) (hδ : 0 ≤ δ) {w : n → ℝ}
    (hstall : (1 - δ) * Matrix.energyQuad A w ≤ Matrix.energyQuad A ((1 - B⁻¹ * A) *ᵥ w)) :
    dotProduct (A *ᵥ w) (A *ᵥ w) ≤ c₀ * ‖A‖ * δ * Matrix.energyQuad A w :=
  ((nearNullComponent_norm_sq_le_l2_opNorm hA hB hAB hstall).trans_eq (mul_assoc _ _ _)).trans
    ((mul_le_mul_of_nonneg_right hnorm (mul_nonneg hδ (hA.energyQuad_nonneg w))).trans_eq
      (by ring))

/-- `EuclideanSpace` norm version of Theorem 1. -/
theorem nearNullComponent_energyNorm_le {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : A ≤ B) {c₀ δ : ℝ} (hnorm : ‖B‖ ≤ c₀ * ‖A‖) (hδ : 0 ≤ δ) {w : EuclideanSpace ℝ n}
    (hstall : (1 - δ) * A.energyNorm w ^ 2 ≤
      A.energyNorm ((1 - B⁻¹ * A).toEuclideanLin w) ^ 2) :
    ‖A.toEuclideanLin w‖ ^ 2 ≤ c₀ * ‖A‖ * δ * A.energyNorm w ^ 2 := by
  have hb := nearNullComponent_norm_sq_le hA hB hAB hnorm hδ
    (by simpa only [energyNorm_sq_eq_dotProduct hA.posSemidef, ← Matrix.energyQuad_apply,
      Matrix.toLpLin_apply] using hstall)
  simpa only [EuclideanSpace.norm_sq_eq, energyNorm_sq_eq_dotProduct hA.posSemidef,
    Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs, dotProduct, ← pow_two,
    Matrix.energyQuad_apply] using hb

/-- Componentwise corollary of Theorem 1: if `‖A‖ = 1` and `‖w‖_A = 1`, `|(A w)_i| ≤ √(c₀ δ)`. -/
theorem abs_mulVec_le_sqrt_of_unit {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : A ≤ B) {c₀ δ : ℝ} (hnorm : ‖B‖ ≤ c₀ * ‖A‖) (hδ : 0 ≤ δ) (hAnorm : ‖A‖ = 1)
    {w : EuclideanSpace ℝ n} (hw : A.energyNorm w = 1) (hstall : (1 - δ) * A.energyNorm w ^ 2 ≤
      A.energyNorm ((1 - B⁻¹ * A).toEuclideanLin w) ^ 2) (i : n) :
    |(A *ᵥ w.ofLp) i| ≤ Real.sqrt (c₀ * δ) := by
  have hb := nearNullComponent_energyNorm_le hA hB hAB hnorm hδ hstall
  rw [hAnorm, hw, mul_one, one_pow, mul_one, EuclideanSpace.norm_sq_eq] at hb
  have hi : (A *ᵥ w.ofLp) i ^ 2 ≤ ∑ j : n, ‖(A.toEuclideanLin w) j‖ ^ 2 := by
    simpa [Matrix.toLpLin_apply] using Finset.single_le_sum
      (fun j _ ↦ sq_nonneg ((A.toEuclideanLin w) j)) (Finset.mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (hi.trans hb)

end NearNullCharacterization

/-! ### Proposition 1 (i): Standard smoothers (`ℓ₁`-smoother and symmetric Gauss–Seidel) -/

section L1Smoother
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The `ℓ₁`-smoother `D_{ℓ₁}(A) = diag_i (∑_j |A i j|)`. -/
def l1Smoother (A : Matrix n n ℝ) : Matrix n n ℝ := Matrix.diagonal fun i ↦ ∑ j : n, |A i j|

/-- Definitional expansion of `l1Smoother`. -/
theorem l1Smoother_def (A : Matrix n n ℝ) :
  l1Smoother A = Matrix.diagonal fun i ↦ ∑ j : n, |A i j| := by rfl

/-- Entrywise formula for `l1Smoother`. -/
@[simp] theorem l1Smoother_apply (A : Matrix n n ℝ) (i j : n) :
    l1Smoother A i j = if i = j then ∑ k : n, |A i k| else 0 := by
  simp [l1Smoother_def, Matrix.diagonal_apply]

/-- `l1Smoother A` is always symmetric. -/
theorem isSymm_l1Smoother (A : Matrix n n ℝ) : (l1Smoother A).IsSymm :=
  l1Smoother_def A ▸ Matrix.isSymm_diagonal _

/-- If `A` is positive definite, then `l1Smoother A` is positive definite. -/
theorem posDef_l1Smoother {A : Matrix n n ℝ} (hA : A.PosDef) : (l1Smoother A).PosDef :=
  l1Smoother_def A ▸ Matrix.PosDef.diagonal fun i ↦ by
    linarith [show 0 < A i i by simpa using hA.diag_pos (i := i), le_abs_self (A i i),
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (A i j)) (Finset.mem_univ i)]

/-- For any symmetric matrix `A`, `A ≤ l1Smoother A` in the Loewner order. -/
theorem le_l1Smoother {A : Matrix n n ℝ} (hA : A.IsSymm) : A ≤ l1Smoother A := by
  rw [loewner_le_iff_dotProduct_mulVec ((isSymm_l1Smoother A).sub hA)]; intro v
  have hL : dotProduct v (l1Smoother A *ᵥ v) = ∑ i : n, ∑ j : n, |A i j| * v i ^ 2 := by
    simp only [l1Smoother_def, Matrix.mulVec_diagonal, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hR : dotProduct v (l1Smoother A *ᵥ v) = ∑ i : n, ∑ j : n, |A i j| * v j ^ 2 := by
    rw [hL, Finset.sum_comm]; simp_rw [hA.apply]
  have hnn : 0 ≤ ∑ i : n, ∑ j : n,
      (|A i j| * v i ^ 2 + |A i j| * v j ^ 2 - 2 * A i j * v i * v j) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      rcases le_total 0 (A i j) with h | h
      · rw [abs_of_nonneg h]; nlinarith [mul_nonneg h (sq_nonneg (v i - v j))]
      · rw [abs_of_nonpos h]; nlinarith [mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (v i + v j))]
  have hA_eq : ∑ i : n, ∑ j : n, 2 * A i j * v i * v j = 2 * dotProduct v (A *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hL, ← hR, hA_eq] at hnn; linarith

/-- For positive-definite `A`, `l1Smoother A` is `A`-convergent. -/
theorem isAConvergent_l1Smoother {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∃ ρ, IsAConvergent A (l1Smoother A) ρ :=
  isAConvergent_of_posDef_le hA (posDef_l1Smoother hA) (le_l1Smoother hA.isHermitian.isSymm)

/-- Sparsity norm equivalence for `l1Smoother` (Prop. 1 (i)): `‖l1Smoother A‖ ≤ √k * ‖A‖`. -/
theorem l2_opNorm_l1Smoother_le {A : Matrix n n ℝ} (hA : A.PosDef) {k : ℕ}
    (hk : ∀ i : n, (Finset.univ.filter fun j : n ↦ A i j ≠ 0).card ≤ k) :
    ‖l1Smoother A‖ ≤ Real.sqrt k * ‖A‖ := by
  refine (posSemidef_l2_opNorm_le_of_le (posDef_l1Smoother hA).posSemidef
    (l1Smoother_def A ▸ diagonal_le_smul_one fun i ↦ ?_)).trans
    (l2_opNorm_smul_one_le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
  set S := Finset.univ.filter fun j : n ↦ A i j ≠ 0
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun j ↦ |A i j|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hsum_eq : ∑ j : n, |A i j| = ∑ j ∈ S, |A i j| := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp_all
  have hrow : ∑ j : n, A i j ^ 2 ≤ ‖A‖ ^ 2 := by
    let e : EuclideanSpace ℝ n := WithLp.toLp 2 (Pi.single i (1 : ℝ))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec e) 2
    simpa [e, EuclideanSpace.norm_sq_eq, Pi.single_apply, Matrix.mulVec_single,
      hA.isHermitian.isSymm.apply i] using hsq
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
  rw [hsum_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  exact hcs.trans (mul_le_mul (by exact_mod_cast hk i) ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _).trans hrow)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg k))

/-- Polynomial sparsity norm bound `‖l1Smoother A‖ ≤ k * ‖A‖`. -/
theorem l2_opNorm_l1Smoother_le_nat_mul {A : Matrix n n ℝ} (hA : A.PosDef) {k : ℕ}
    (hk : ∀ i : n, (Finset.univ.filter fun j : n ↦ A i j ≠ 0).card ≤ k) :
    ‖l1Smoother A‖ ≤ (k : ℝ) * ‖A‖ :=
  (l2_opNorm_l1Smoother_le hA hk).trans (mul_le_mul_of_nonneg_right (by
    simpa [Real.sqrt_sq (Nat.cast_nonneg k)] using Real.sqrt_le_sqrt
      (show (k : ℝ) ≤ (k : ℝ) ^ 2 by exact_mod_cast Nat.le_self_pow two_ne_zero k))
    (norm_nonneg A))

/-- Scaled `ℓ₁`-smoother `α • l1Smoother A`. -/
def scaledL1Smoother (A : Matrix n n ℝ) (α : ℝ) : Matrix n n ℝ := α • l1Smoother A

/-- Definitional expansion of `scaledL1Smoother`. -/
theorem scaledL1Smoother_def (A : Matrix n n ℝ) (α : ℝ) :
  scaledL1Smoother A α = α • l1Smoother A := by rfl

/-- Entrywise formula for `scaledL1Smoother`. -/
@[simp] theorem scaledL1Smoother_apply (A : Matrix n n ℝ) (α : ℝ) (i j : n) :
    scaledL1Smoother A α i j = α * (if i = j then ∑ k : n, |A i k| else 0) := by
  simp [scaledL1Smoother_def]

/-- `scaledL1Smoother A α` is symmetric. -/
theorem isSymm_scaledL1Smoother (A : Matrix n n ℝ) (α : ℝ) : (scaledL1Smoother A α).IsSymm :=
  (isSymm_l1Smoother A).smul α

/-- For positive-definite `A` and `0 < α`, `scaledL1Smoother A α` is positive definite. -/
theorem posDef_scaledL1Smoother {A : Matrix n n ℝ} (hA : A.PosDef) {α : ℝ} (hα : 0 < α) :
    (scaledL1Smoother A α).PosDef := (posDef_l1Smoother hA).smul hα

/-- For symmetric `A` and `1 ≤ α`, `A ≤ scaledL1Smoother A α`. -/
theorem le_scaledL1Smoother {A : Matrix n n ℝ} (hA : A.IsSymm) {α : ℝ} (hα : 1 ≤ α) :
    A ≤ scaledL1Smoother A α := by
  refine (le_l1Smoother hA).trans (Matrix.le_iff.mpr ?_)
  rw [scaledL1Smoother_def, show α • l1Smoother A - l1Smoother A = (α - 1) • l1Smoother A by
    rw [sub_smul, one_smul]]
  exact (l1Smoother_def A ▸ Matrix.PosSemidef.diagonal
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).smul (sub_nonneg.mpr hα)

/-- For positive-definite `A` and `1 ≤ α`, `scaledL1Smoother A α` is `A`-convergent. -/
theorem isAConvergent_scaledL1Smoother {A : Matrix n n ℝ} (hA : A.PosDef) {α : ℝ} (hα : 1 ≤ α) :
    ∃ ρ, IsAConvergent A (scaledL1Smoother A α) ρ :=
  isAConvergent_of_posDef_le hA (posDef_scaledL1Smoother hA (by linarith))
    (le_scaledL1Smoother hA.isHermitian.isSymm hα)

/-- Norm bound `‖scaledL1Smoother A α‖ ≤ α * √k * ‖A‖` for `0 ≤ α`. -/
theorem l2_opNorm_scaledL1Smoother_le {A : Matrix n n ℝ} (hA : A.PosDef) {α : ℝ} (hα : 0 ≤ α)
    {k : ℕ} (hk : ∀ i : n, (Finset.univ.filter fun j : n ↦ A i j ≠ 0).card ≤ k) :
    ‖scaledL1Smoother A α‖ ≤ α * Real.sqrt k * ‖A‖ := by
  rw [scaledL1Smoother_def, norm_smul, Real.norm_of_nonneg hα, mul_assoc]
  exact mul_le_mul_of_nonneg_left (l2_opNorm_l1Smoother_le hA hk) hα

end L1Smoother

section SymmGaussSeidel
variable {n : Type*} [LinearOrder n] [Fintype n]

/-- Symmetric Gauss–Seidel preconditioner `Matrix.rightSymmSmoother A (D - L)`. -/
noncomputable def symmGaussSeidelSolver (A : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.rightSymmSmoother A (A.diagPart - A.strictLowerNegPart)

/-- Definitional expansion of `symmGaussSeidelSolver`. -/
theorem symmGaussSeidelSolver_def (A : Matrix n n ℝ) : symmGaussSeidelSolver A =
    Matrix.rightSymmSmoother A (A.diagPart - A.strictLowerNegPart) := by rfl

omit [Fintype n] in
private lemma diagPart_posDef_of_posDef {A : Matrix n n ℝ} (hA : A.PosDef) : A.diagPart.PosDef :=
  Matrix.diagPart_def A ▸ Matrix.PosDef.diagonal fun i ↦ by simpa using hA.diag_pos (i := i)

/-- Inverse bridge `(symmGaussSeidelSolver A)⁻¹ = A.symmGaussSeidelPrecond` for SPD `A`. -/
theorem inv_symmGaussSeidelSolver {A : Matrix n n ℝ} (hA : A.PosDef) :
    (symmGaussSeidelSolver A)⁻¹ = A.symmGaussSeidelPrecond :=
  have hd : ∀ i : n, A i i ≠ 0 := fun i ↦ by simpa using (hA.diag_pos (i := i)).ne'
  Matrix.inv_rightSymmSmoother_diagPart_sub_strictLowerNegPart hA.isHermitian.isSymm
    (Matrix.isMatrixSplitting_gaussSeidel hd).isUnit (Matrix.isUnit_diagPart_iff.mpr hd)

/-- Identity `1 - (symmGaussSeidelSolver A)⁻¹ * A = A.symmGaussSeidelErrorMatrix`. -/
theorem one_sub_inv_symmGaussSeidelSolver_mul {A : Matrix n n ℝ} (hA : A.PosDef) :
    1 - (symmGaussSeidelSolver A)⁻¹ * A = A.symmGaussSeidelErrorMatrix := by
  rw [inv_symmGaussSeidelSolver hA, Matrix.symmGaussSeidelErrorMatrix_def]

omit [Fintype n] in
private lemma diagPart_sub_strictLower_conjTranspose {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (A.diagPart - A.strictLowerNegPart)ᴴ = A.diagPart - A.strictUpperNegPart := by
  rw [Matrix.conjTranspose_sub, ← Matrix.diagPart_conjTranspose,
    ← Matrix.strictUpperNegPart_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]

omit [Fintype n] in
private lemma add_sub_diagPart_sub_strictLowerNegPart {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (A.diagPart - A.strictLowerNegPart)ᴴ + (A.diagPart - A.strictLowerNegPart) - A =
      A.diagPart := by
  rw [diagPart_sub_strictLower_conjTranspose hA]
  conv_lhs => rhs; rw [Matrix.eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A]
  abel

/-- Positive definiteness of `symmGaussSeidelSolver A` for positive-definite `A`. -/
theorem posDef_symmGaussSeidelSolver {A : Matrix n n ℝ} (hA : A.PosDef) :
    (symmGaussSeidelSolver A).PosDef :=
  have hd : ∀ i : n, A i i ≠ 0 := fun i ↦ by simpa using (hA.diag_pos (i := i)).ne'
  Matrix.posDef_rightSymmSmoother (by
    rw [add_sub_diagPart_sub_strictLowerNegPart hA.isHermitian.isSymm]
    exact diagPart_posDef_of_posDef hA) (Matrix.isMatrixSplitting_gaussSeidel hd).isUnit

/-- Loewner lower bound `A ≤ symmGaussSeidelSolver A` for positive-definite `A`. -/
theorem le_symmGaussSeidelSolver {A : Matrix n n ℝ} (hA : A.PosDef) :
    A ≤ symmGaussSeidelSolver A :=
  Matrix.le_iff.mpr <| symmGaussSeidelSolver_def A ▸ Matrix.posSemidef_rightSymmSmoother_sub
    hA.isHermitian (by
      rw [add_sub_diagPart_sub_strictLowerNegPart hA.isHermitian.isSymm]
      exact diagPart_posDef_of_posDef hA)

/-- Symmetric Gauss–Seidel is `A`-convergent for any positive-definite `A`. -/
theorem isAConvergent_symmGaussSeidelSolver {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∃ ρ, IsAConvergent A (symmGaussSeidelSolver A) ρ :=
  isAConvergent_of_posDef_le hA (posDef_symmGaussSeidelSolver hA) (le_symmGaussSeidelSolver hA)

/-- Forward Gauss–Seidel `D - L` is `A`-convergent for any positive-definite `A`. -/
theorem isAConvergent_gaussSeidel {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∃ ρ, IsAConvergent A (A.diagPart - A.strictLowerNegPart) ρ := by
  obtain ⟨ρs, hSGS⟩ := isAConvergent_symmGaussSeidelSolver hA
  rw [isAConvergent_iff_energyOpNorm_le hA] at hSGS
  have hAsym := hA.isHermitian.isSymm
  have hd : ∀ i : n, A i i ≠ 0 := fun i ↦ by simpa using (hA.diag_pos (i := i)).ne'
  have hDL := (Matrix.isMatrixSplitting_gaussSeidel hd).isUnit
  have hfac := Matrix.one_sub_inv_rightSymmSmoother_mul hDL
    (add_sub_diagPart_sub_strictLowerNegPart hAsym ▸ Matrix.isUnit_diagPart_iff.mpr hd)
  rw [← symmGaussSeidelSolver_def, Matrix.conjTranspose_eq_transpose_of_trivial] at hfac
  set S := CFC.sqrt A; have hSu := hA.isStrictlyPositive.isUnit_cfcSqrt A
  set E := 1 - (A.diagPart - A.strictLowerNegPart)⁻¹ * A; set T := S * E * S⁻¹
  have hTT : Tᴴ * T = S * (1 - (symmGaussSeidelSolver A)⁻¹ * A) * S⁻¹ := by
    have hS_herm : S.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian
    have hS_t : Sᵀ = S := hS_herm.eq
    have hSi_t : (S⁻¹)ᵀ = S⁻¹ := hS_herm.inv.eq
    have hTh : Tᴴ = S⁻¹ * Eᵀ * S := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [T, Matrix.transpose_mul, hS_t, hSi_t, Matrix.mul_assoc]
    have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
    have hAdj := Matrix.mul_one_sub_inv_transpose_mul hAsym (A.diagPart - A.strictLowerNegPart)
    have hE_adj : Eᵀ * A = A * (1 - (A.diagPart - A.strictLowerNegPart)ᵀ⁻¹ * A) := by
      simpa only [E] using hAdj.symm
    calc Tᴴ * T
      _ = (S⁻¹ * Eᵀ * S) * (S * E * S⁻¹) := by rw [hTh]
      _ = S⁻¹ * (Eᵀ * (S * S) * E) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * ((Eᵀ * A) * E) * S⁻¹ := by rw [hSS]
      _ = S⁻¹ * (A * ((1 - (A.diagPart - A.strictLowerNegPart)ᵀ⁻¹ * A) * E)) * S⁻¹ := by
          rw [hE_adj]; simp only [Matrix.mul_assoc]
      _ = S⁻¹ * ((S * S) * (1 - (symmGaussSeidelSolver A)⁻¹ * A)) * S⁻¹ := by
          rw [← hfac, hSS]
      _ = S * (1 - (symmGaussSeidelSolver A)⁻¹ * A) * S⁻¹ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc S⁻¹ S, inv_mul_u hSu, Matrix.one_mul]
  refine ⟨Real.sqrt ρs, (isAConvergent_iff_energyOpNorm_le hA _ _).mpr
    ⟨hDL, Real.sqrt_nonneg _, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hSGS.2.2.1), ?_⟩⟩
  rw [Matrix.energyOpNorm_eq_l2_opNorm, ← Real.sqrt_sq (norm_nonneg T)]
  exact Real.sqrt_le_sqrt (by rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hTT,
    ← Matrix.energyOpNorm_eq_l2_opNorm]; exact hSGS.2.2.2)

/-- Diagonal spectral equivalence for symmetric Gauss–Seidel: if each row of `A` has at most `k`
nonzeros, then `symmGaussSeidelSolver A ≤ k ^ 2 • A.diagPart`. -/
theorem symmGaussSeidelSolver_le_sq_smul_diagPart {A : Matrix n n ℝ} (hA : A.PosDef) {k : ℕ}
    (hk : ∀ i : n, (Finset.univ.filter fun j : n ↦ A i j ≠ 0).card ≤ k) :
    symmGaussSeidelSolver A ≤ ((k : ℝ) ^ 2) • A.diagPart := by
  have hAsym := hA.isHermitian.isSymm
  have hdp (i : n) : 0 < A i i := by simpa using hA.diag_pos (i := i)
  rw [loewner_le_iff_dotProduct_mulVec (((Matrix.diagPart_def A ▸
    Matrix.isSymm_diagonal _).smul _).sub (posDef_symmGaussSeidelSolver hA).isHermitian.isSymm)]
  intro v; set y := (A.diagPart - A.strictUpperNegPart) *ᵥ v
  have hdiag_inv : (A.diagPart)⁻¹ = Matrix.diagonal fun i : n ↦ (A i i)⁻¹ :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.diagPart_def, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [(hdp i).ne']
      · simp [hij])
  have hquad_eq : dotProduct v (symmGaussSeidelSolver A *ᵥ v) = ∑ i : n, y i ^ 2 / A i i := by
    rw [symmGaussSeidelSolver_def, Matrix.rightSymmSmoother_def,
      add_sub_diagPart_sub_strictLowerNegPart hAsym, diagPart_sub_strictLower_conjTranspose hAsym,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      diagPart_sub_strictLower_conjTranspose hAsym, hdiag_inv]
    simp only [y, Matrix.mulVec_diagonal, dotProduct, div_eq_mul_inv, sq]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrow (i : n) : y i ^ 2 / A i i ≤
      (k : ℝ) * ∑ j ∈ Finset.univ.filter (fun j : n ↦ A i j ≠ 0), A j j * v j ^ 2 := by
    set R := Finset.univ.filter fun j : n ↦ A i j ≠ 0; set S := R.filter (i ≤ ·)
    have hyS : y i = ∑ j ∈ S, A i j * v j := by
      simp only [y, S, R, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.diagPart_def,
        Matrix.diagonal_apply, Matrix.strictUpperNegPart_apply, Matrix.diag_apply,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy i j with hij | rfl | hji
      · by_cases h0 : A i j = 0 <;> simp [h0, hij.ne, hij.le, hij]
      · simp [(hdp i).ne']
      · simp [hji.ne', not_lt_of_gt hji, not_le_of_gt hji]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun j ↦ A i j * v j)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, ← hyS] at hcs
    have hsum_sq : ∑ j ∈ S, (A i j * v j) ^ 2 ≤ (∑ j ∈ R, A j j * v j ^ 2) * A i i :=
      ((Finset.sum_le_sum fun j _ ↦ by rw [mul_pow]; exact (mul_le_mul_of_nonneg_right
        (sq_apply_le_diag_mul_diag_of_posDef hA i j) (sq_nonneg _)).trans_eq (by ring)).trans_eq
        (Finset.sum_mul _ _ _).symm).trans (mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
          mul_nonneg (hdp j).le (sq_nonneg _)) (hdp i).le)
    have hcard_le : (S.card : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans (hk i))
    rw [div_le_iff₀ (hdp i)]; exact (hcs.trans (mul_le_mul hcard_le hsum_sq
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg k))).trans_eq (by ring)
  rw [hquad_eq]; refine (Finset.sum_le_sum fun i _ ↦ hrow i).trans ?_
  rw [← Finset.mul_sum]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  have hcol : ∑ j : n, ∑ i : n, (if A i j ≠ 0 then A j j * v j ^ 2 else 0) ≤
      ∑ j : n, (k : ℝ) * (A j j * v j ^ 2) := Finset.sum_le_sum fun j _ ↦ by
    simp_rw [hAsym.apply j, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk j)) (mul_nonneg (hdp j).le (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left hcol (Nat.cast_nonneg k)).trans_eq ?_
  simp only [Matrix.smul_mulVec, Matrix.diagPart_def, Matrix.mulVec_diagonal, dotProduct,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Matrix.diag_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Sparsity norm equivalence for symmetric Gauss–Seidel (Prop. 1 (i)):
`‖symmGaussSeidelSolver A‖ ≤ k ^ 2 * ‖A‖`. -/
theorem l2_opNorm_symmGaussSeidelSolver_le {A : Matrix n n ℝ} (hA : A.PosDef) {k : ℕ}
    (hk : ∀ i : n, (Finset.univ.filter fun j : n ↦ A i j ≠ 0).card ≤ k) :
    ‖symmGaussSeidelSolver A‖ ≤ (k : ℝ) ^ 2 * ‖A‖ :=
  (posSemidef_l2_opNorm_le_of_le (posDef_symmGaussSeidelSolver hA).posSemidef
    ((symmGaussSeidelSolver_le_sq_smul_diagPart hA hk).trans (by
      rw [← smul_smul, Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp (Matrix.diagPart_def A ▸ diagonal_le_smul_one fun i ↦
        diag_le_l2_opNorm hA.posSemidef i)).smul (sq_nonneg _)))).trans
    (l2_opNorm_smul_one_le (mul_nonneg (sq_nonneg _) (norm_nonneg _)))

end SymmGaussSeidel

/-! ### Proposition 1 (ii): Multilevel symmetric `μ`-cycle solvers -/

section IteratedSolver
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Inverse of `μ` stationary iterations: `(∑ j < μ, (1 - B⁻¹ * A) ^ j) * B⁻¹`. -/
noncomputable def iterSolverInv (A B : Matrix m m ℝ) (μ : ℕ) : Matrix m m ℝ :=
  (∑ j ∈ Finset.range μ, (1 - B⁻¹ * A) ^ j) * B⁻¹

/-- Definitional expansion of `iterSolverInv`. -/
theorem iterSolverInv_def (A B : Matrix m m ℝ) (μ : ℕ) :
  iterSolverInv A B μ = (∑ j ∈ Finset.range μ, (1 - B⁻¹ * A) ^ j) * B⁻¹ := by rfl

/-- At `μ = 0`, `iterSolverInv` vanishes. -/
@[simp] theorem iterSolverInv_zero (A B : Matrix m m ℝ) :
  iterSolverInv A B 0 = 0 := by simp [iterSolverInv_def]

/-- At `μ = 1`, `iterSolverInv` reduces to `B⁻¹`. -/
@[simp] theorem iterSolverInv_one (A B : Matrix m m ℝ) :
  iterSolverInv A B 1 = B⁻¹ := by simp [iterSolverInv_def]

/-- `μ`-fold stationary solver `iterSolver A B μ = (iterSolverInv A B μ)⁻¹`. -/
noncomputable def iterSolver (A B : Matrix m m ℝ) (μ : ℕ) : Matrix m m ℝ :=
  (iterSolverInv A B μ)⁻¹

/-- Definitional expansion of `iterSolver`. -/
theorem iterSolver_def (A B : Matrix m m ℝ) (μ : ℕ) :
  iterSolver A B μ = (iterSolverInv A B μ)⁻¹ := by rfl

/-- At `μ = 1` and invertible `B`, `iterSolver A B 1 = B`. -/
theorem iterSolver_one (A : Matrix m m ℝ) {B : Matrix m m ℝ} (hB : IsUnit B) :
    iterSolver A B 1 = B := by rw [iterSolver_def, iterSolverInv_one, inv_inv_u hB]

/-- Exact error propagation power identity `1 - iterSolverInv A B μ * A = (1 - B⁻¹ * A) ^ μ`. -/
theorem one_sub_iterSolverInv_mul (A B : Matrix m m ℝ) (μ : ℕ) :
    1 - iterSolverInv A B μ * A = (1 - B⁻¹ * A) ^ μ := by
  induction μ with
  | zero => simp
  | succ μ ih =>
    rw [iterSolverInv_def, Finset.sum_range_succ, Matrix.add_mul, Matrix.add_mul,
      ← iterSolverInv_def, Matrix.mul_assoc ((1 - B⁻¹ * A) ^ μ) B⁻¹ A, show B⁻¹ * A =
      1 - (1 - B⁻¹ * A) by simp, Matrix.mul_sub, Matrix.mul_one, ← sub_sub, ih, pow_succ]
    noncomm_ring

private lemma iterSolverInv_eq_conj_cfcSqrt {A B : Matrix m m ℝ} (hA : A.PosDef) (μ : ℕ) :
    iterSolverInv A B μ =
      (CFC.sqrt A)⁻¹ * (1 - (1 - CFC.sqrt A * B⁻¹ * CFC.sqrt A) ^ μ) * (CFC.sqrt A)⁻¹ := by
  set S := CFC.sqrt A; have hS := hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hpow (k : ℕ) : S * (1 - B⁻¹ * A) ^ k = (1 - S * B⁻¹ * S) ^ k * S := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
        show S * (1 - B⁻¹ * A) = (1 - S * B⁻¹ * S) * S by
          rw [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]; noncomm_ring]; noncomm_ring
  have h1 := congrArg (fun M ↦ S * (1 - M) * S⁻¹) (one_sub_iterSolverInv_mul A B μ)
  rw [sub_sub_cancel, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_inv_u hS, hpow,
    Matrix.mul_assoc _ S S⁻¹, mul_inv_u hS, Matrix.mul_one] at h1
  rw [← h1, ← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S⁻¹ S, inv_mul_u hS, Matrix.one_mul, ← Matrix.mul_assoc S S⁻¹ S⁻¹,
    mul_inv_u hS, Matrix.one_mul, mul_inv_u hS, Matrix.mul_one]

private lemma posDef_and_bounds_one_sub_pow {X : Matrix m m ℝ} (hX : X.PosDef) (hX1 : X ≤ 1)
    {μ : ℕ} (hμ : 1 ≤ μ) :
    (1 - (1 - X) ^ μ).PosDef ∧ X ≤ 1 - (1 - X) ^ μ ∧ 1 - (1 - X) ^ μ ≤ 1 := by
  rcases isEmpty_or_nonempty m with _ | _
  · rw [Subsingleton.elim (1 - (1 - X) ^ μ) X]; exact ⟨hX, le_rfl, by rw [Subsingleton.elim X 1]⟩
  set U := hX.isHermitian.eigenvectorUnitary; set e := Unitary.conjStarAlgAut ℝ (Matrix m m ℝ) U
  set lam := hX.isHermitian.eigenvalues
  have hspec : X = e (Matrix.diagonal lam) := by
    rw [Unitary.conjStarAlgAut_apply]; exact hX.isHermitian.spectral_theorem
  have hU : IsUnit (U : Matrix m m ℝ) := isUnit_iff_exists_inv.mpr ⟨_, Unitary.coe_mul_star_self U⟩
  have he_mono {f g : m → ℝ} (hfg : ∀ i, f i ≤ g i) :
      e (Matrix.diagonal f) ≤ e (Matrix.diagonal g) := by
    rw [Matrix.le_iff, ← map_sub, Matrix.diagonal_sub, Unitary.conjStarAlgAut_apply]
    exact (Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hfg i)).mul_mul_conjTranspose_same _
  have h1_sub : 1 - (1 - X) ^ μ = e (Matrix.diagonal fun i ↦ 1 - (1 - lam i) ^ μ) := by
    rw [hspec, ← map_one e, ← map_sub, ← map_pow, ← map_sub, ← Matrix.diagonal_one,
      Matrix.diagonal_sub, Matrix.diagonal_pow, Matrix.diagonal_sub]; rfl
  have hlam_pos (i : m) : 0 < lam i :=
    lt_of_lt_of_le hX.minEigenvalue_pos (hX.isHermitian.minEigenvalue_le_eigenvalues i)
  have hlam_le (i : m) : lam i ≤ 1 := (hX.isHermitian.eigenvalues_le_maxEigenvalue i).trans
    (hX.posSemidef.l2_opNorm_eq_maxEigenvalue.symm ▸
      (posSemidef_l2_opNorm_le_of_le hX.posSemidef hX1).trans Matrix.l2_opNorm_one_le)
  have hμ_ne := Nat.ne_of_gt hμ; refine ⟨?_, ?_, ?_⟩
  · rw [h1_sub, Unitary.conjStarAlgAut_apply]
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using
      (Matrix.PosDef.diagonal fun i ↦ sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr (hlam_le i))
        (sub_lt_self _ (hlam_pos i)) hμ_ne)).conjTranspose_mul_mul_same
        (Matrix.mulVec_injective_of_isUnit hU.star)
  · rw [h1_sub, hspec]; exact he_mono fun i ↦
      by linarith [pow_le_of_le_one (sub_nonneg.mpr (hlam_le i)) (by linarith [hlam_pos i]) hμ_ne]
  · rw [h1_sub, ← map_one e, ← Matrix.diagonal_one]
    exact he_mono fun i ↦ sub_le_self _ (pow_nonneg (sub_nonneg.mpr (hlam_le i)) μ)

private lemma iterSolverInv_posDef_and_bounds {A B : Matrix m m ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : A ≤ B) {μ : ℕ} (hμ : 1 ≤ μ) :
    (iterSolverInv A B μ).PosDef ∧ B⁻¹ ≤ iterSolverInv A B μ ∧ iterSolverInv A B μ ≤ A⁻¹ := by
  set S := CFC.sqrt A
  have hS_h : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq
  have hSi_h : ((CFC.sqrt A)⁻¹)ᴴ = (CFC.sqrt A)⁻¹ :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.inv.eq
  have hS_unit := hA.isStrictlyPositive.isUnit_cfcSqrt A; set X := S * B⁻¹ * S
  have hX_pd : X.PosDef := by simpa only [X, S, hS_h] using
    hB.inv.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hS_unit)
  obtain ⟨hpd, hge, hle⟩ :=
    posDef_and_bounds_one_sub_pow hX_pd (cfcSqrt_conj_le_one hA (hA.inv_le_inv hAB)) hμ
  have hconj : iterSolverInv A B μ = S⁻¹ * (1 - (1 - X) ^ μ) * S⁻¹ :=
    iterSolverInv_eq_conj_cfcSqrt hA μ
  refine ⟨?_, ?_, ?_⟩
  · rw [hconj]; simpa only [S, hSi_h] using hpd.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hS_unit))
  · rw [hconj, show B⁻¹ = S⁻¹ * X * S⁻¹ by simp only [X, Matrix.mul_assoc]; rw [← Matrix.mul_assoc
      S⁻¹ S, inv_mul_u hS_unit, Matrix.one_mul, mul_inv_u hS_unit, Matrix.mul_one]]
    exact cfcSqrt_inv_conj_mono A hge
  · rw [hconj, ← cfcSqrt_inv_mul_inv hA, show S⁻¹ * S⁻¹ = S⁻¹ * 1 * S⁻¹ by rw [Matrix.mul_one]]
    exact cfcSqrt_inv_conj_mono A hle

/-- Positive definiteness of `iterSolverInv A B μ` for `1 ≤ μ`, `A.PosDef`, `B.PosDef`, `A ≤ B`. -/
theorem posDef_iterSolverInv {A B : Matrix m m ℝ} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B)
    {μ : ℕ} (hμ : 1 ≤ μ) : (iterSolverInv A B μ).PosDef :=
  (iterSolverInv_posDef_and_bounds hA hB hAB hμ).1

/-- Loewner lower bound `B⁻¹ ≤ iterSolverInv A B μ`. -/
theorem inv_le_iterSolverInv {A B : Matrix m m ℝ} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B)
    {μ : ℕ} (hμ : 1 ≤ μ) : B⁻¹ ≤ iterSolverInv A B μ :=
  (iterSolverInv_posDef_and_bounds hA hB hAB hμ).2.1

/-- Loewner upper bound `iterSolverInv A B μ ≤ A⁻¹`. -/
theorem iterSolverInv_le_inv {A B : Matrix m m ℝ} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B)
    {μ : ℕ} (hμ : 1 ≤ μ) : iterSolverInv A B μ ≤ A⁻¹ :=
  (iterSolverInv_posDef_and_bounds hA hB hAB hμ).2.2

/-- Positive definiteness of `iterSolver A B μ` for `1 ≤ μ`, `A.PosDef`, `B.PosDef`, `A ≤ B`. -/
theorem posDef_iterSolver {A B : Matrix m m ℝ} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B)
    {μ : ℕ} (hμ : 1 ≤ μ) : (iterSolver A B μ).PosDef := (posDef_iterSolverInv hA hB hAB hμ).inv

/-- Loewner lower bound `A ≤ iterSolver A B μ`. -/
theorem le_iterSolver {A B : Matrix m m ℝ} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B)
    {μ : ℕ} (hμ : 1 ≤ μ) : A ≤ iterSolver A B μ := by
  have h := (posDef_iterSolverInv hA hB hAB hμ).inv_le_inv (iterSolverInv_le_inv hA hB hAB hμ)
  rwa [inv_inv_u hA.isUnit, ← iterSolver_def] at h

/-- Loewner upper bound `iterSolver A B μ ≤ B`. -/
theorem iterSolver_le {A B : Matrix m m ℝ} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B)
    {μ : ℕ} (hμ : 1 ≤ μ) : iterSolver A B μ ≤ B := by
  have h := hB.inv.inv_le_inv (inv_le_iterSolverInv hA hB hAB hμ)
  rwa [inv_inv_u hB.isUnit, ← iterSolver_def] at h

/-- `A`-convergence of `iterSolver A B μ` with contraction factor `ρ ^ μ`. -/
theorem isAConvergent_iterSolver {A B : Matrix m m ℝ} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B)
    {ρ : ℝ} (hBc : IsAConvergent A B ρ) {μ : ℕ} (hμ : 1 ≤ μ) :
    IsAConvergent A (iterSolver A B μ) (ρ ^ μ) := by
  rw [isAConvergent_iff_energyOpNorm_le hA] at hBc ⊢
  refine ⟨(posDef_iterSolver hA hB hAB hμ).isUnit, pow_nonneg hBc.2.1 μ,
    pow_lt_one₀ hBc.2.1 hBc.2.2.1 (Nat.ne_of_gt hμ), ?_⟩
  rw [iterSolver_def, inv_inv_u (posDef_iterSolverInv hA hB hAB hμ).isUnit,
    one_sub_iterSolverInv_mul]
  have hpow (k : ℕ) :
      Matrix.energyOpNorm A ((1 - B⁻¹ * A) ^ k) ≤ Matrix.energyOpNorm A (1 - B⁻¹ * A) ^ k := by
    induction k with
    | zero =>
      rcases isEmpty_or_nonempty m with _ | _
      · simp [Subsingleton.elim (1 : Matrix m m ℝ) 0]
      · rw [pow_zero, pow_zero, Matrix.energyOpNorm_one hA]
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (Matrix.energyOpNorm_mul_le hA _ _).trans
        (mul_le_mul_of_nonneg_right ih (Matrix.energyOpNorm_nonneg _ _))
  exact (hpow μ).trans (pow_le_pow_left₀ (Matrix.energyOpNorm_nonneg _ _) hBc.2.2.2 μ)

end IteratedSolver

section TwoGridAndMGCycle
section TwoGrid
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Inverse of the symmetric two-grid preconditioner using `B₁`, `P * B_c_inv * Pᵀ`, and `B₁ᵀ`. -/
noncomputable def twoGridInv (A B₁ : Matrix n n ℝ) (P : Matrix n m ℝ) (B_c_inv : Matrix m m ℝ) :
    Matrix n n ℝ :=
  (Matrix.rightSymmSmoother A B₁)⁻¹ + (1 - (B₁ᵀ)⁻¹ * A) * (P * B_c_inv * Pᵀ) * (1 - A * B₁⁻¹)

/-- Definitional expansion of `twoGridInv`. -/
theorem twoGridInv_def (A B₁ : Matrix n n ℝ) (P : Matrix n m ℝ) (B_c_inv : Matrix m m ℝ) :
    twoGridInv A B₁ P B_c_inv = (Matrix.rightSymmSmoother A B₁)⁻¹ +
      (1 - (B₁ᵀ)⁻¹ * A) * (P * B_c_inv * Pᵀ) * (1 - A * B₁⁻¹) := by rfl

/-- Symmetric two-grid preconditioner `twoGridSolver A B₁ P B_c_inv = (twoGridInv ...)⁻¹`. -/
noncomputable def twoGridSolver (A B₁ : Matrix n n ℝ) (P : Matrix n m ℝ)
    (B_c_inv : Matrix m m ℝ) : Matrix n n ℝ := (twoGridInv A B₁ P B_c_inv)⁻¹

/-- Definitional expansion of `twoGridSolver`. -/
theorem twoGridSolver_def (A B₁ : Matrix n n ℝ) (P : Matrix n m ℝ) (B_c_inv : Matrix m m ℝ) :
    twoGridSolver A B₁ P B_c_inv = (twoGridInv A B₁ P B_c_inv)⁻¹ := by rfl

/-- Multiplicative two-grid error propagation factorization. -/
theorem one_sub_twoGridInv_mul (A B₁ : Matrix n n ℝ) (P : Matrix n m ℝ) (B_c_inv : Matrix m m ℝ)
    (hB₁ : IsUnit B₁) (hS : IsUnit (B₁ᵀ + B₁ - A)) : 1 - twoGridInv A B₁ P B_c_inv * A =
      (1 - (B₁ᵀ)⁻¹ * A) * (1 - P * B_c_inv * Pᵀ * A) * (1 - B₁⁻¹ * A) := by
  rw [twoGridInv_def, Matrix.add_mul, ← sub_sub, Matrix.one_sub_inv_rightSymmSmoother_mul hB₁
    (Matrix.conjTranspose_eq_transpose_of_trivial B₁ ▸ hS),
    Matrix.conjTranspose_eq_transpose_of_trivial]; noncomm_ring

private lemma posSemidef_twoGrid_middle {A : Matrix n n ℝ} (hAsym : A.IsSymm) (B₁ : Matrix n n ℝ)
    (P : Matrix n m ℝ) {B_c_inv : Matrix m m ℝ} (hBc : B_c_inv.PosSemidef) :
    ((1 - (B₁ᵀ)⁻¹ * A) * (P * B_c_inv * Pᵀ) * (1 - A * B₁⁻¹)).PosSemidef := by
  rw [← conj_one_sub_inv_mul (B := B₁) hAsym, ← Matrix.conjTranspose_eq_transpose_of_trivial P]
  exact (hBc.mul_mul_conjTranspose_same P).mul_mul_conjTranspose_same _

/-- Positive definiteness of `twoGridInv`. -/
theorem posDef_twoGridInv {A B₁ : Matrix n n ℝ} (hA : A.PosDef) {ρ₁ : ℝ}
    (hB₁ : IsAConvergent A B₁ ρ₁) (P : Matrix n m ℝ) {B_c_inv : Matrix m m ℝ}
    (hBc : B_c_inv.PosSemidef) : (twoGridInv A B₁ P B_c_inv).PosDef :=
  (posDef_rightSymmSmoother_of_isAConvergent hA hB₁).inv.add_posSemidef
    (posSemidef_twoGrid_middle hA.isHermitian.isSymm B₁ P hBc)

/-- Positive definiteness of `twoGridSolver`. -/
theorem posDef_twoGridSolver {A B₁ : Matrix n n ℝ} (hA : A.PosDef) {ρ₁ : ℝ}
    (hB₁ : IsAConvergent A B₁ ρ₁) (P : Matrix n m ℝ) {B_c_inv : Matrix m m ℝ}
    (hBc : B_c_inv.PosSemidef) : (twoGridSolver A B₁ P B_c_inv).PosDef :=
  (posDef_twoGridInv hA hB₁ P hBc).inv

/-- Under `A.PosDef`, `IsAConvergent A B₁ ρ₁`, and `B_c_inv.PosSemidef`, `(twoGridSolver ...)⁻¹`
recovers `twoGridInv`. -/
theorem inv_twoGridSolver_eq {A B₁ : Matrix n n ℝ} (hA : A.PosDef) {ρ₁ : ℝ}
    (hB₁ : IsAConvergent A B₁ ρ₁) (P : Matrix n m ℝ) {B_c_inv : Matrix m m ℝ}
    (hBc : B_c_inv.PosSemidef) : (twoGridSolver A B₁ P B_c_inv)⁻¹ = twoGridInv A B₁ P B_c_inv :=
  inv_inv_u (posDef_twoGridInv hA hB₁ P hBc).isUnit

/-- Loewner upper bound `twoGridSolver A B₁ P B_c_inv ≤ Matrix.rightSymmSmoother A B₁`. -/
theorem twoGridSolver_le_rightSymmSmoother {A B₁ : Matrix n n ℝ} (hA : A.PosDef) {ρ₁ : ℝ}
    (hB₁ : IsAConvergent A B₁ ρ₁) (P : Matrix n m ℝ) {B_c_inv : Matrix m m ℝ}
    (hBc : B_c_inv.PosSemidef) : twoGridSolver A B₁ P B_c_inv ≤ Matrix.rightSymmSmoother A B₁ := by
  have hbar := posDef_rightSymmSmoother_of_isAConvergent hA hB₁
  have hle : (Matrix.rightSymmSmoother A B₁)⁻¹ ≤ twoGridInv A B₁ P B_c_inv := by
    rw [Matrix.le_iff, twoGridInv_def, add_sub_cancel_left]
    exact posSemidef_twoGrid_middle hA.isHermitian.isSymm B₁ P hBc
  simpa only [← twoGridSolver_def, inv_inv_u hbar.isUnit] using hbar.inv.inv_le_inv hle

/-- Norm estimate `‖twoGridSolver A B₁ P B_c_inv‖ ≤ ‖Matrix.rightSymmSmoother A B₁‖`. -/
theorem l2_opNorm_twoGridSolver_le {A B₁ : Matrix n n ℝ} (hA : A.PosDef) {ρ₁ : ℝ}
    (hB₁ : IsAConvergent A B₁ ρ₁) (P : Matrix n m ℝ) {B_c_inv : Matrix m m ℝ}
    (hBc : B_c_inv.PosSemidef) : ‖twoGridSolver A B₁ P B_c_inv‖ ≤ ‖Matrix.rightSymmSmoother A B₁‖ :=
  posSemidef_l2_opNorm_le_of_le (posDef_twoGridSolver hA hB₁ P hBc).posSemidef
    (twoGridSolver_le_rightSymmSmoother hA hB₁ P hBc)

variable [DecidableEq m]

/-- `A * Matrix.amgErrorPropagation Pᵀ A P` is positive semidefinite for SPD `A`, injective `P`. -/
theorem mul_amgErrorPropagation_posSemidef {A : Matrix n n ℝ} (hA : A.PosDef) {P : Matrix n m ℝ}
    (hP : Function.Injective P.mulVec) : (A * Matrix.amgErrorPropagation Pᵀ A P).PosSemidef := by
  rw [show A * Matrix.amgErrorPropagation Pᵀ A P = (Matrix.amgErrorPropagation Pᵀ A P)ᴴ * A *
    Matrix.amgErrorPropagation Pᵀ A P by rw [Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.mul_amgErrorPropagation_eq_transpose_mul hA.isHermitian.isSymm P, Matrix.mul_assoc,
      Matrix.amgErrorPropagation_mul_self (Matrix.conjTranspose_eq_transpose_of_trivial P ▸
        Matrix.posDef_amgCoarseMatrix hA hP).isUnit]]
  exact hA.posSemidef.conjTranspose_mul_mul_same _

/-- Galerkin coarse-grid inverse inequality `P * (Pᵀ * A * P)⁻¹ * Pᵀ ≤ A⁻¹`. -/
theorem prolongation_mul_inv_mul_transpose_le_inv {A : Matrix n n ℝ} (hA : A.PosDef)
    {P : Matrix n m ℝ} (hP : Function.Injective P.mulVec) :
    P * (Matrix.amgCoarseMatrix Pᵀ A P)⁻¹ * Pᵀ ≤ A⁻¹ := by
  have hconj := (mul_amgErrorPropagation_posSemidef hA hP).conjTranspose_mul_mul_same A⁻¹
  rwa [Matrix.le_iff, ← show (A⁻¹)ᴴ * (A * Matrix.amgErrorPropagation Pᵀ A P) * A⁻¹ =
      A⁻¹ - P * (Matrix.amgCoarseMatrix Pᵀ A P)⁻¹ * Pᵀ by
    rw [hA.inv.isHermitian.eq, Matrix.amgErrorPropagation_def, Matrix.amgCoarseCorrection_def,
      Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, inv_mul_u hA.isUnit,
      Matrix.one_mul, ← Matrix.mul_assoc A⁻¹ A, inv_mul_u hA.isUnit, Matrix.one_mul,
      Matrix.mul_assoc _ A A⁻¹, mul_inv_u hA.isUnit, Matrix.mul_one]]

private lemma prolongation_mul_le_inv {A : Matrix n n ℝ} (hA : A.PosDef) {P : Matrix n m ℝ}
    (hP : Function.Injective P.mulVec) {B_c_inv : Matrix m m ℝ}
    (hBc_le : B_c_inv ≤ (Matrix.amgCoarseMatrix Pᵀ A P)⁻¹) : P * B_c_inv * Pᵀ ≤ A⁻¹ := by
  refine le_trans ?_ (prolongation_mul_inv_mul_transpose_le_inv hA hP)
  rw [Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub,
    ← Matrix.conjTranspose_eq_transpose_of_trivial P]
  exact (Matrix.le_iff.mp hBc_le).mul_mul_conjTranspose_same P

/-- Loewner lower bound `A ≤ twoGridSolver A B₁ P B_c_inv`. -/
theorem le_twoGridSolver {A B₁ : Matrix n n ℝ} (hA : A.PosDef) {ρ₁ : ℝ}
    (hB₁ : IsAConvergent A B₁ ρ₁) {P : Matrix n m ℝ} (hP : Function.Injective P.mulVec)
    {B_c_inv : Matrix m m ℝ} (hBc_psd : B_c_inv.PosSemidef)
    (hBc_le : B_c_inv ≤ (Matrix.amgCoarseMatrix Pᵀ A P)⁻¹) : A ≤ twoGridSolver A B₁ P B_c_inv := by
  have hle : twoGridInv A B₁ P B_c_inv ≤ A⁻¹ := by
    rw [Matrix.le_iff, ← compositeSolverInv_self_eq_inv hA.isUnit
        ((isAConvergent_iff A B₁ ρ₁).mp hB₁).1 (posDef_add_transpose_sub_of_isAConvergent hA
        hB₁).isUnit, compositeSolverInv_def, twoGridInv_def, add_sub_add_left_eq_sub,
      ← Matrix.sub_mul, ← Matrix.mul_sub, ← conj_one_sub_inv_mul hA.isHermitian.isSymm]
    exact (Matrix.le_iff.mp (prolongation_mul_le_inv hA hP hBc_le)).mul_mul_conjTranspose_same _
  simpa only [inv_inv_u hA.isUnit, ← twoGridSolver_def] using
    (posDef_twoGridInv hA hB₁ P hBc_psd).inv_le_inv hle

/-- `A`-convergence of `twoGridSolver` with explicit contraction factor `ρ₁ ^ 2`. -/
theorem isAConvergent_twoGridSolver {A B₁ : Matrix n n ℝ} (hA : A.PosDef) {ρ₁ : ℝ}
    (hB₁ : IsAConvergent A B₁ ρ₁) {P : Matrix n m ℝ} (hP : Function.Injective P.mulVec)
    {B_c_inv : Matrix m m ℝ} (hBc_psd : B_c_inv.PosSemidef)
    (hBc_le : B_c_inv ≤ (Matrix.amgCoarseMatrix Pᵀ A P)⁻¹) :
    IsAConvergent A (twoGridSolver A B₁ P B_c_inv) (ρ₁ ^ 2) := by
  have hB₁o := hB₁; have hB₁T := hB₁.transpose hA
  rw [isAConvergent_iff_energyOpNorm_le hA] at hB₁ hB₁T ⊢
  have hnorm_c : Matrix.energyOpNorm A (1 - P * B_c_inv * Pᵀ * A) ≤ 1 := by
    set S := CFC.sqrt A; have hSu := hA.isStrictlyPositive.isUnit_cfcSqrt A
    have hconj_eq : S * (1 - P * B_c_inv * Pᵀ * A) * S⁻¹ = 1 - S * (P * B_c_inv * Pᵀ) * S := by
      have hSS : A * S⁻¹ = S := by
        rw [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, Matrix.mul_assoc, mul_inv_u hSu,
          Matrix.mul_one]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_inv_u hSu]
      congr 1
      calc S * (P * B_c_inv * Pᵀ * A) * S⁻¹
        _ = S * (P * B_c_inv * Pᵀ) * (A * S⁻¹) := by simp only [Matrix.mul_assoc]
        _ = S * (P * B_c_inv * Pᵀ) * S := by rw [hSS]
    rw [Matrix.energyOpNorm_eq_l2_opNorm, hconj_eq]
    refine (posSemidef_l2_opNorm_le_of_le (Matrix.le_iff.mp (cfcSqrt_conj_le_one hA
      (prolongation_mul_le_inv hA hP hBc_le))) (Matrix.le_iff.mpr ?_)).trans
      Matrix.l2_opNorm_one_le
    have hS_h : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq
    rw [sub_sub_cancel]; nth_rw 1 [← hS_h]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial P]
    exact (hBc_psd.mul_mul_conjTranspose_same P).conjTranspose_mul_mul_same (CFC.sqrt A)
  refine ⟨(posDef_twoGridSolver hA hB₁o P hBc_psd).isUnit, sq_nonneg _,
    by nlinarith [hB₁.2.1, hB₁.2.2.1], ?_⟩
  rw [inv_twoGridSolver_eq hA hB₁o P hBc_psd, one_sub_twoGridInv_mul A B₁ P B_c_inv hB₁.1
    (posDef_add_transpose_sub_of_isAConvergent hA hB₁o).isUnit]
  have hn := Matrix.energyOpNorm_nonneg A
  have h12 := (Matrix.energyOpNorm_mul_le hA _ _).trans (mul_le_mul hB₁T.2.2.2 hnorm_c
    (hn _) hB₁.2.1)
  exact ((Matrix.energyOpNorm_mul_le hA _ _).trans (mul_le_mul_of_nonneg_right h12 (hn _))).trans
    (by nlinarith [hB₁.2.1, hB₁.2.2.2, hn (1 - B₁⁻¹ * A)])

end TwoGrid

universe u

/-- Arbitrary-depth symmetric multigrid hierarchy over universe `u`. -/
inductive MGCycleHierarchy : Type u → Type (u + 1)
  | base {n : Type u} (A B₀ : Matrix n n ℝ) : MGCycleHierarchy n
  | step {n m : Type u} [Fintype m] [DecidableEq m]
      (A B₁ : Matrix n n ℝ) (P : Matrix n m ℝ) (coarse : MGCycleHierarchy m) : MGCycleHierarchy n

/-- Fine-level system matrix of an `MGCycleHierarchy`. -/
def mgFineMatrix {n : Type u} : MGCycleHierarchy n → Matrix n n ℝ
  | .base A _ => A
  | @MGCycleHierarchy.step _ _ _ _ A _ _ _ => A

/-- Definitional equation for `mgFineMatrix` at `base`. -/
@[simp] theorem mgFineMatrix_base {n : Type u} (A B₀ : Matrix n n ℝ) :
    mgFineMatrix (.base A B₀) = A := by rfl

/-- Definitional equation for `mgFineMatrix` at `step`. -/
@[simp] theorem mgFineMatrix_step {n m : Type u} [Fintype m] [DecidableEq m] (A B₁ : Matrix n n ℝ)
    (P : Matrix n m ℝ) (coarse : MGCycleHierarchy m) :
    mgFineMatrix (.step A B₁ P coarse) = A := by rfl

/-- Finest-level solver/smoother attached to an `MGCycleHierarchy`. -/
def mgFinestSmoother {n : Type u} : MGCycleHierarchy n → Matrix n n ℝ
  | .base _ B₀ => B₀
  | @MGCycleHierarchy.step _ _ _ _ _ B₁ _ _ => B₁

/-- Definitional equation for `mgFinestSmoother` at `base`. -/
@[simp] theorem mgFinestSmoother_base {n : Type u} (A B₀ : Matrix n n ℝ) :
    mgFinestSmoother (.base A B₀) = B₀ := by rfl

/-- Definitional equation for `mgFinestSmoother` at `step`. -/
@[simp] theorem mgFinestSmoother_step {n m : Type u} [Fintype m] [DecidableEq m]
    (A B₁ : Matrix n n ℝ) (P : Matrix n m ℝ) (coarse : MGCycleHierarchy m) :
    mgFinestSmoother (.step A B₁ P coarse) = B₁ := by rfl

/-- Inverse of the recursive symmetric `μ`-cycle multigrid preconditioner. -/
noncomputable def mgCycleSolverInv (μ : ℕ) {n : Type u} [Fintype n] [DecidableEq n] :
    MGCycleHierarchy n → Matrix n n ℝ
  | .base _ B₀ => B₀⁻¹
  | @MGCycleHierarchy.step _ _ _ _ A B₁ P coarse =>
      twoGridInv A B₁ P (iterSolverInv (mgFineMatrix coarse) (mgCycleSolverInv μ coarse)⁻¹ μ)

/-- Symmetric `μ`-cycle preconditioner `mgCycleSolver μ h = (mgCycleSolverInv μ h)⁻¹`. -/
noncomputable def mgCycleSolver (μ : ℕ) {n : Type u} [Fintype n] [DecidableEq n]
    (h : MGCycleHierarchy n) : Matrix n n ℝ := (mgCycleSolverInv μ h)⁻¹

/-- Definitional expansion of `mgCycleSolver`. -/
theorem mgCycleSolver_def (μ : ℕ) {n : Type u} [Fintype n] [DecidableEq n]
    (h : MGCycleHierarchy n) : mgCycleSolver μ h = (mgCycleSolverInv μ h)⁻¹ := by rfl

/-- At `base A B₀`, `mgCycleSolverInv` is `B₀⁻¹`. -/
@[simp] theorem mgCycleSolverInv_base (μ : ℕ) {n : Type u} [Fintype n] [DecidableEq n]
    (A B₀ : Matrix n n ℝ) : mgCycleSolverInv μ (.base A B₀) = B₀⁻¹ := by rfl

/-- At `step A B₁ P coarse`, `mgCycleSolverInv` is `twoGridInv` with `μ` coarse cycles. -/
@[simp] theorem mgCycleSolverInv_step (μ : ℕ) {n m : Type u} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A B₁ : Matrix n n ℝ) (P : Matrix n m ℝ)
    (coarse : MGCycleHierarchy m) : mgCycleSolverInv μ (.step A B₁ P coarse) =
      twoGridInv A B₁ P (iterSolverInv (mgFineMatrix coarse) (mgCycleSolver μ coarse) μ) := by rfl

/-- At `step A B₁ P coarse`, `mgCycleSolver` is `twoGridSolver` with `μ` coarse cycles. -/
@[simp] theorem mgCycleSolver_step (μ : ℕ) {n m : Type u} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (A B₁ : Matrix n n ℝ) (P : Matrix n m ℝ) (coarse : MGCycleHierarchy m) :
    mgCycleSolver μ (.step A B₁ P coarse) = twoGridSolver A B₁ P
      (iterSolverInv (mgFineMatrix coarse) (mgCycleSolver μ coarse) μ) := by rfl

/-- Validity predicate for `MGCycleHierarchy`: SPD operators, `A`-convergent smoothers,
injective prolongations, and Galerkin coarse operators `A_c = Pᵀ A P`. -/
def IsValidMGCycleHierarchy {n : Type u} [Fintype n] [DecidableEq n] : MGCycleHierarchy n → Prop
  | .base A B₀ => A.PosDef ∧ B₀.PosDef ∧ A ≤ B₀
  | @MGCycleHierarchy.step _ _ _ _ A B₁ P coarse =>
      A.PosDef ∧ (∃ ρ₁, IsAConvergent A B₁ ρ₁) ∧ Function.Injective P.mulVec ∧
        mgFineMatrix coarse = Matrix.amgCoarseMatrix Pᵀ A P ∧ IsValidMGCycleHierarchy coarse

/-- Definitional characterization of `IsValidMGCycleHierarchy` at `base`. -/
@[simp] theorem isValidMGCycleHierarchy_base {n : Type u} [Fintype n] [DecidableEq n]
    (A B₀ : Matrix n n ℝ) :
    IsValidMGCycleHierarchy (.base A B₀) ↔ A.PosDef ∧ B₀.PosDef ∧ A ≤ B₀ := by rfl

/-- Definitional characterization of `IsValidMGCycleHierarchy` at `step`. -/
@[simp] theorem isValidMGCycleHierarchy_step {n m : Type u} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (A B₁ : Matrix n n ℝ) (P : Matrix n m ℝ) (coarse : MGCycleHierarchy m) :
    IsValidMGCycleHierarchy (.step A B₁ P coarse) ↔ A.PosDef ∧ (∃ ρ₁, IsAConvergent A B₁ ρ₁) ∧
      Function.Injective P.mulVec ∧ mgFineMatrix coarse = Matrix.amgCoarseMatrix Pᵀ A P ∧
      IsValidMGCycleHierarchy coarse := by rfl

/-- Positive definiteness of the fine-level matrix of a valid `MGCycleHierarchy`. -/
theorem IsValidMGCycleHierarchy.posDef_fine {n : Type u} [Fintype n] [DecidableEq n]
    {h : MGCycleHierarchy n} (hv : IsValidMGCycleHierarchy h) : (mgFineMatrix h).PosDef := by
  cases h <;> exact hv.1

/-- Joint inductive properties for symmetric `μ`-cycles (`μ ≥ 1`) on valid hierarchies:
`mgCycleSolverInv` and `mgCycleSolver` are SPD, and `mgFineMatrix h ≤ mgCycleSolver μ h`. -/
theorem mgCycleSolver_props {μ : ℕ} (hμ : 1 ≤ μ) :
    ∀ {n : Type u} [Fintype n] [DecidableEq n] (h : MGCycleHierarchy n),
      IsValidMGCycleHierarchy h → (mgCycleSolverInv μ h).PosDef ∧ (mgCycleSolver μ h).PosDef ∧
        mgFineMatrix h ≤ mgCycleSolver μ h
  | _, _, _, .base A B₀, hv => by
    obtain ⟨_, hB₀, hAB₀⟩ := (isValidMGCycleHierarchy_base A B₀).mp hv
    rw [mgCycleSolver_def, mgCycleSolverInv_base, inv_inv_u hB₀.isUnit]; exact ⟨hB₀.inv, hB₀, hAB₀⟩
  | _, _, _, @MGCycleHierarchy.step _ _ _ _ A B₁ P coarse, hv => by
    obtain ⟨hA, ⟨_, hB₁⟩, hP, hAc, hvc⟩ := (isValidMGCycleHierarchy_step A B₁ P coarse).mp hv
    obtain ⟨_, hBc, hAc_le⟩ := mgCycleSolver_props hμ coarse hvc
    have hIt := (posDef_iterSolverInv hvc.posDef_fine hBc hAc_le hμ).posSemidef
    exact ⟨posDef_twoGridInv hA hB₁ P hIt, posDef_twoGridSolver hA hB₁ P hIt,
      le_twoGridSolver hA hB₁ hP hIt
        (by rw [← hAc]; exact iterSolverInv_le_inv hvc.posDef_fine hBc hAc_le hμ)⟩

/-- **Proposition 1 (ii)** (positive definiteness): for `μ ≥ 1`, `mgCycleSolver μ h` is SPD. -/
theorem posDef_mgCycleSolver {μ : ℕ} (hμ : 1 ≤ μ) {n : Type u} [Fintype n] [DecidableEq n]
    {h : MGCycleHierarchy n} (hv : IsValidMGCycleHierarchy h) : (mgCycleSolver μ h).PosDef :=
  (mgCycleSolver_props hμ h hv).2.1

/-- **Proposition 1 (ii)**: Loewner lower bound `mgFineMatrix h ≤ mgCycleSolver μ h`. -/
theorem le_mgCycleSolver {μ : ℕ} (hμ : 1 ≤ μ) {n : Type u} [Fintype n] [DecidableEq n]
    {h : MGCycleHierarchy n} (hv : IsValidMGCycleHierarchy h) :
    mgFineMatrix h ≤ mgCycleSolver μ h := (mgCycleSolver_props hμ h hv).2.2

/-- **Proposition 1 (ii)**: `A`-convergence of `mgCycleSolver μ h` for `μ ≥ 1`. -/
theorem isAConvergent_mgCycleSolver {μ : ℕ} (hμ : 1 ≤ μ) {n : Type u} [Fintype n] [DecidableEq n]
    {h : MGCycleHierarchy n} (hv : IsValidMGCycleHierarchy h) :
    ∃ ρ, IsAConvergent (mgFineMatrix h) (mgCycleSolver μ h) ρ :=
  isAConvergent_of_posDef_le hv.posDef_fine (posDef_mgCycleSolver hμ hv) (le_mgCycleSolver hμ hv)

/-- Loewner upper bound `mgCycleSolver μ (.step A B₁ P coarse) ≤ rightSymmSmoother A B₁`. -/
theorem mgCycleSolver_step_le_rightSymmSmoother {μ : ℕ} (hμ : 1 ≤ μ) {n m : Type u} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] {A B₁ : Matrix n n ℝ} {P : Matrix n m ℝ}
    {coarse : MGCycleHierarchy m} (hv : IsValidMGCycleHierarchy (.step A B₁ P coarse)) :
    mgCycleSolver μ (.step A B₁ P coarse) ≤ Matrix.rightSymmSmoother A B₁ :=
  have ⟨hA, ⟨_, hB₁⟩, _, _, hvc⟩ := (isValidMGCycleHierarchy_step A B₁ P coarse).mp hv
  have ⟨_, hBc, hAc_le⟩ := mgCycleSolver_props hμ _ hvc
  twoGridSolver_le_rightSymmSmoother hA hB₁ P
    (posDef_iterSolverInv hvc.posDef_fine hBc hAc_le hμ).posSemidef

/-- Norm equivalence inheritance at a recursive `step` (Proposition 1 (ii)). -/
theorem l2_opNorm_mgCycleSolver_step_le {μ : ℕ} (hμ : 1 ≤ μ) {n m : Type u} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] {A B₁ : Matrix n n ℝ} {P : Matrix n m ℝ}
    {coarse : MGCycleHierarchy m} (hv : IsValidMGCycleHierarchy (.step A B₁ P coarse)) {c₀ : ℝ}
    (hnorm : ‖Matrix.rightSymmSmoother A B₁‖ ≤ c₀ * ‖A‖) :
    ‖mgCycleSolver μ (.step A B₁ P coarse)‖ ≤ c₀ * ‖A‖ :=
  (posSemidef_l2_opNorm_le_of_le (posDef_mgCycleSolver hμ hv).posSemidef
    (mgCycleSolver_step_le_rightSymmSmoother hμ hv)).trans hnorm

/-- Norm equivalence for valid `MGCycleHierarchy` from finest-level norm equivalence. -/
theorem l2_opNorm_mgCycleSolver_le {μ : ℕ} (hμ : 1 ≤ μ) {n : Type u} [Fintype n] [DecidableEq n]
    {h : MGCycleHierarchy n} (hv : IsValidMGCycleHierarchy h) {c₀ : ℝ}
    (hnorm : match h with
      | .base A B₀ => ‖B₀‖ ≤ c₀ * ‖A‖
      | @MGCycleHierarchy.step _ _ _ _ A B₁ _ _ => ‖Matrix.rightSymmSmoother A B₁‖ ≤ c₀ * ‖A‖) :
    ‖mgCycleSolver μ h‖ ≤ c₀ * ‖mgFineMatrix h‖ := by
  cases h with
  | base A B₀ => rw [mgCycleSolver_def, mgCycleSolverInv_base,
      inv_inv_u ((isValidMGCycleHierarchy_base A B₀).mp hv).2.1.isUnit]; exact hnorm
  | step => exact l2_opNorm_mgCycleSolver_step_le hμ hv hnorm

/-- Specialization of Proposition 1 (ii) to `μ`-cycle with finest-level `l1Smoother A`. -/
theorem l2_opNorm_mgCycleSolver_l1Smoother_le {μ : ℕ} (hμ : 1 ≤ μ) {n m : Type u} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {P : Matrix n m ℝ}
    {coarse : MGCycleHierarchy m} (hv : IsValidMGCycleHierarchy (.step A (l1Smoother A) P coarse))
    {k : ℕ} (hk : ∀ i : n, (Finset.univ.filter fun j : n ↦ A i j ≠ 0).card ≤ k) :
    ‖mgCycleSolver μ (.step A (l1Smoother A) P coarse)‖ ≤ Real.sqrt k * ‖A‖ :=
  l2_opNorm_mgCycleSolver_step_le hμ hv ((l2_opNorm_rightSymmSmoother_le_of_posDef_le
    (posDef_l1Smoother hv.posDef_fine) (le_l1Smoother hv.posDef_fine.isHermitian.isSymm)).trans
    (l2_opNorm_l1Smoother_le hv.posDef_fine hk))

/-- Specialization of Proposition 1 (ii) to `μ`-cycle with forward Gauss–Seidel smoother. -/
theorem l2_opNorm_mgCycleSolver_gaussSeidel_le {μ : ℕ} (hμ : 1 ≤ μ) {n m : Type u} [LinearOrder n]
    [Fintype n] [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {P : Matrix n m ℝ}
    {coarse : MGCycleHierarchy m}
    (hv : IsValidMGCycleHierarchy (.step A (A.diagPart - A.strictLowerNegPart) P coarse)) {k : ℕ}
    (hk : ∀ i : n, (Finset.univ.filter fun j : n ↦ A i j ≠ 0).card ≤ k) :
    ‖mgCycleSolver μ (.step A (A.diagPart - A.strictLowerNegPart) P coarse)‖ ≤
      (k : ℝ) ^ 2 * ‖A‖ :=
  l2_opNorm_mgCycleSolver_step_le hμ hv (l2_opNorm_symmGaussSeidelSolver_le hv.posDef_fine hk)

/-- Specialization of Proposition 1 (ii) to `μ`-cycle with `symmGaussSeidelSolver A`. -/
theorem l2_opNorm_mgCycleSolver_symmGaussSeidel_le {μ : ℕ} (hμ : 1 ≤ μ) {n m : Type u}
    [LinearOrder n] [Fintype n] [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {P : Matrix n m ℝ}
    {coarse : MGCycleHierarchy m}
    (hv : IsValidMGCycleHierarchy (.step A (symmGaussSeidelSolver A) P coarse)) {k : ℕ}
    (hk : ∀ i : n, (Finset.univ.filter fun j : n ↦ A i j ≠ 0).card ≤ k) :
    ‖mgCycleSolver μ (.step A (symmGaussSeidelSolver A) P coarse)‖ ≤ (k : ℝ) ^ 2 * ‖A‖ :=
  l2_opNorm_mgCycleSolver_step_le hμ hv ((l2_opNorm_rightSymmSmoother_le_of_posDef_le
    (posDef_symmGaussSeidelSolver hv.posDef_fine) (le_symmGaussSeidelSolver hv.posDef_fine)).trans
    (l2_opNorm_symmGaussSeidelSolver_le hv.posDef_fine hk))

end TwoGridAndMGCycle

/-! ### Proposition 1 (iii): Iterated composite solvers -/

section CompositeSolverList
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Iterated symmetric composition of an initial solver `B₀` with a list `Bs` of solvers. -/
noncomputable def compositeSolverList (A B₀ : Matrix n n ℝ) (Bs : List (Matrix n n ℝ)) :
    Matrix n n ℝ := Bs.foldl (fun acc B_k ↦ compositeSolver A acc B_k) B₀

/-- Definitional expansion of `compositeSolverList`. -/
theorem compositeSolverList_def (A B₀ : Matrix n n ℝ) (Bs : List (Matrix n n ℝ)) :
    compositeSolverList A B₀ Bs = Bs.foldl (fun acc B_k ↦ compositeSolver A acc B_k) B₀ := by rfl

/-- Base case `compositeSolverList A B₀ [] = B₀`. -/
@[simp] theorem compositeSolverList_nil (A B₀ : Matrix n n ℝ) :
    compositeSolverList A B₀ [] = B₀ := by rfl

/-- Cons step for `compositeSolverList`. -/
@[simp] theorem compositeSolverList_cons (A B₀ B₁ : Matrix n n ℝ) (Bs : List (Matrix n n ℝ)) :
    compositeSolverList A B₀ (B₁ :: Bs) =
      compositeSolverList A (compositeSolver A B₀ B₁) Bs := by rfl

/-- Snoc step for `compositeSolverList`. -/
theorem compositeSolverList_snoc (A B₀ B_k : Matrix n n ℝ) (Bs : List (Matrix n n ℝ)) :
    compositeSolverList A B₀ (Bs ++ [B_k]) =
      compositeSolver A (compositeSolverList A B₀ Bs) B_k := by simp [compositeSolverList_def]

/-- Positive definiteness of `compositeSolverList A B₀ Bs`. -/
theorem posDef_compositeSolverList {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∀ (Bs : List (Matrix n n ℝ)) {B₀ : Matrix n n ℝ}, B₀.PosDef →
      (∀ B ∈ Bs, ∃ ρ, IsAConvergent A B ρ) → (compositeSolverList A B₀ Bs).PosDef
  | [], _, hB₀, _ => hB₀
  | B₁ :: Bs, _, hB₀, hBs => posDef_compositeSolverList hA Bs
      (posDef_compositeSolver hA hB₀ (hBs B₁ List.mem_cons_self).choose_spec)
      fun B hB ↦ hBs B (List.mem_cons_of_mem B₁ hB)

/-- Loewner lower bound `A ≤ compositeSolverList A B₀ Bs`. -/
theorem le_compositeSolverList {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∀ (Bs : List (Matrix n n ℝ)) {B₀ : Matrix n n ℝ}, B₀.PosDef → A ≤ B₀ →
      (∀ B ∈ Bs, ∃ ρ, IsAConvergent A B ρ) → A ≤ compositeSolverList A B₀ Bs
  | [], _, _, hAB₀, _ => hAB₀
  | B₁ :: Bs, _, hB₀, hAB₀, hBs => le_compositeSolverList hA Bs
      (posDef_compositeSolver hA hB₀ (hBs B₁ List.mem_cons_self).choose_spec)
      (le_compositeSolver hA hB₀ hAB₀ (hBs B₁ List.mem_cons_self).choose_spec)
      fun B hB ↦ hBs B (List.mem_cons_of_mem B₁ hB)

/-- `A`-convergence of `compositeSolverList A B₀ Bs`. -/
theorem isAConvergent_compositeSolverList {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∀ (Bs : List (Matrix n n ℝ)) {B₀ : Matrix n n ℝ}, B₀.PosDef →
      (∃ ρ₀, IsAConvergent A B₀ ρ₀) → (∀ B ∈ Bs, ∃ ρ, IsAConvergent A B ρ) →
      ∃ ρ, IsAConvergent A (compositeSolverList A B₀ Bs) ρ
  | [], _, _, hB₀c, _ => hB₀c
  | B₁ :: Bs, _, hB₀, ⟨ρ₀, hB₀c⟩, hBs =>
    have ⟨ρ₁, hB₁⟩ := hBs B₁ List.mem_cons_self
    isAConvergent_compositeSolverList hA Bs (posDef_compositeSolver hA hB₀ hB₁)
      ⟨ρ₁ ^ 2 * ρ₀, isAConvergent_compositeSolver hA hB₀ hB₀c hB₁⟩
      fun B hB ↦ hBs B (List.mem_cons_of_mem B₁ hB)

/-- Multi-step symmetric product error-propagation identity for `compositeSolverList`. -/
theorem one_sub_inv_compositeSolverList_mul {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∀ (Bs : List (Matrix n n ℝ)) {B₀ : Matrix n n ℝ}, B₀.PosDef →
      (∀ B ∈ Bs, ∃ ρ, IsAConvergent A B ρ) → 1 - (compositeSolverList A B₀ Bs)⁻¹ * A =
        (Bs.reverse.map (fun B ↦ 1 - (Bᵀ)⁻¹ * A)).prod * (1 - B₀⁻¹ * A) *
          (Bs.map (fun B ↦ 1 - B⁻¹ * A)).prod
  | [], _, _, _ => by simp
  | B₁ :: Bs, B₀, hB₀, hBs => by
    obtain ⟨_, hB₁⟩ := hBs B₁ List.mem_cons_self
    rw [compositeSolverList_cons, one_sub_inv_compositeSolverList_mul hA Bs
        (posDef_compositeSolver hA hB₀ hB₁) fun B hB ↦ hBs B (List.mem_cons_of_mem B₁ hB),
      one_sub_inv_compositeSolver_mul hA hB₀ hB₁]; simp [Matrix.mul_assoc]

/-- **Proposition 1 (iii)**: norm equivalence `‖compositeSolverList A B₀ Bs‖ ≤ c₀ * ‖A‖`. -/
theorem l2_opNorm_compositeSolverList_le {A : Matrix n n ℝ} (hA : A.PosDef) {c₀ : ℝ} :
    ∀ (Bs : List (Matrix n n ℝ)) {B₀ : Matrix n n ℝ}, B₀.PosDef → ‖B₀‖ ≤ c₀ * ‖A‖ →
      (∀ B ∈ Bs, ∃ ρ, IsAConvergent A B ρ) →
      (∀ B ∈ Bs, ‖Matrix.rightSymmSmoother A B‖ ≤ c₀ * ‖A‖) →
      ‖compositeSolverList A B₀ Bs‖ ≤ c₀ * ‖A‖
  | [], _, _, hnorm₀, _, _ => hnorm₀
  | B₁ :: Bs, _, hB₀, _, hBs, hnorms =>
    have ⟨_, hB₁⟩ := hBs B₁ List.mem_cons_self
    l2_opNorm_compositeSolverList_le hA Bs (posDef_compositeSolver hA hB₀ hB₁)
      (l2_opNorm_compositeSolver_le_mul hA hB₀ hB₁ (hnorms B₁ List.mem_cons_self))
      (fun B hB ↦ hBs B (List.mem_cons_of_mem B₁ hB))
      (fun B hB ↦ hnorms B (List.mem_cons_of_mem B₁ hB))

/-- Bundled Proposition 1 (iii) for lists of SPD solvers with `A ≤ B` and `‖B‖ ≤ c₀ * ‖A‖`. -/
theorem compositeSolverList_norm_equiv_of_posDef_le {A B₀ : Matrix n n ℝ} (hA : A.PosDef)
    (hB₀ : B₀.PosDef) (hAB₀ : A ≤ B₀) {c₀ : ℝ} (hnorm₀ : ‖B₀‖ ≤ c₀ * ‖A‖)
    {Bs : List (Matrix n n ℝ)} (hBs : ∀ B ∈ Bs, B.PosDef ∧ A ≤ B ∧ ‖B‖ ≤ c₀ * ‖A‖) :
    (compositeSolverList A B₀ Bs).PosDef ∧ A ≤ compositeSolverList A B₀ Bs ∧
      (∃ ρ, IsAConvergent A (compositeSolverList A B₀ Bs) ρ) ∧
      ‖compositeSolverList A B₀ Bs‖ ≤ c₀ * ‖A‖ :=
  let hBc := fun B hB ↦ isAConvergent_of_posDef_le hA (hBs B hB).1 (hBs B hB).2.1
  ⟨posDef_compositeSolverList hA Bs hB₀ hBc, le_compositeSolverList hA Bs hB₀ hAB₀ hBc,
    isAConvergent_compositeSolverList hA Bs hB₀ (isAConvergent_of_posDef_le hA hB₀ hAB₀) hBc,
    l2_opNorm_compositeSolverList_le hA Bs hB₀ hnorm₀ hBc fun B hB ↦
      (l2_opNorm_rightSymmSmoother_le_of_posDef_le (hBs B hB).1 (hBs B hB).2.1).trans
        (hBs B hB).2.2⟩

end CompositeSolverList

/-! ### Concrete finite-dimensional witness -/

section ConcreteWitnesses

private def witTridiag : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else -1

private lemma tridiag_fin_two_posDef : witTridiag.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [witTridiag]) fun x hx ↦ ?_
  rw [show star x ⬝ᵥ (witTridiag *ᵥ x) = (x 0 - x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 by
    simp [witTridiag, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
  by_contra h
  push Not at h
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp
    (le_antisymm (by linarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]) (sq_nonneg _))
  have hx1 : x 1 = 0 := sq_eq_zero_iff.mp
    (le_antisymm (by linarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]) (sq_nonneg _))
  exact hx (by ext i; fin_cases i <;> simp [hx0, hx1])

/-- Non-vacuity witness for **Theorem 1** and **Proposition 1 (i)–(iii)** on `Fin 2 → Fin 1`. -/
theorem exists_nearNull_and_prop1_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) (c₀ δ : ℝ),
      A 0 1 ≠ 0 ∧ 1 ≤ c₀ ∧ 0 < δ ∧ δ < 1 ∧ w ≠ 0 ∧ A.PosDef ∧ (l1Smoother A).PosDef ∧
        A ≤ l1Smoother A ∧ ‖l1Smoother A‖ ≤ c₀ * ‖A‖ ∧
        (1 - δ) * Matrix.energyQuad A w ≤ Matrix.energyQuad A ((1 - (l1Smoother A)⁻¹ * A) *ᵥ w) ∧
        dotProduct (A *ᵥ w) (A *ᵥ w) ≤ c₀ * ‖A‖ * δ * Matrix.energyQuad A w ∧
        (symmGaussSeidelSolver A).PosDef ∧ A ≤ symmGaussSeidelSolver A ∧
        ‖symmGaussSeidelSolver A‖ ≤ (2 : ℝ) ^ 2 * ‖A‖ ∧
        ∃ h : MGCycleHierarchy (Fin 2), IsValidMGCycleHierarchy h ∧ (mgCycleSolver 2 h).PosDef ∧
          mgFineMatrix h ≤ mgCycleSolver 2 h ∧ ‖mgCycleSolver 2 h‖ ≤ c₀ * ‖mgFineMatrix h‖ ∧
          (compositeSolverList A (l1Smoother A) [mgCycleSolver 2 h]).PosDef ∧
          A ≤ compositeSolverList A (l1Smoother A) [mgCycleSolver 2 h] ∧
          ‖compositeSolverList A (l1Smoother A) [mgCycleSolver 2 h]‖ ≤ c₀ * ‖A‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := witTridiag
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hA := tridiag_fin_two_posDef; have hL1_pd := posDef_l1Smoother hA
  have hL1_le := le_l1Smoother hA.isHermitian.isSymm
  have hk : ∀ i : Fin 2, (Finset.univ.filter fun j : Fin 2 ↦ A i j ≠ 0).card ≤ 2 :=
    fun _ ↦ (Finset.card_filter_le _ _).trans (by simp)
  have hL1_norm := l2_opNorm_l1Smoother_le_nat_mul hA hk
  have hstall : (1 - (5 / 9 : ℝ)) * Matrix.energyQuad A w ≤
      Matrix.energyQuad A ((1 - (l1Smoother A)⁻¹ * A) *ᵥ w) := by
    have hL1_inv : (l1Smoother A)⁻¹ = (3⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, witTridiag, Fin.sum_univ_two] <;> norm_num)
    have hw_eq : (1 - (l1Smoother A)⁻¹ * A) *ᵥ w = (2 / 3 : ℝ) • w := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hL1_inv,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i; fin_cases i <;>
        simp [A, witTridiag, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    rw [hw_eq, Matrix.energyQuad_smul]
    linarith [hA.energyQuad_nonneg w]
  have hP_inj : Function.Injective P.mulVec := fun x y hxy ↦ by
    ext i; fin_cases i; simpa [P, Matrix.mulVec, dotProduct] using congr_fun hxy 0
  have hAc_pd : (Matrix.amgCoarseMatrix Pᵀ A P).PosDef :=
    Matrix.conjTranspose_eq_transpose_of_trivial P ▸ Matrix.posDef_amgCoarseMatrix hA hP_inj
  let Ac := Matrix.amgCoarseMatrix Pᵀ A P
  let hMG : MGCycleHierarchy (Fin 2) := .step A (l1Smoother A) P (.base Ac Ac)
  have hvMG : IsValidMGCycleHierarchy hMG := (isValidMGCycleHierarchy_step A _ P _).mpr ⟨hA,
    isAConvergent_l1Smoother hA, hP_inj, rfl,
    (isValidMGCycleHierarchy_base Ac Ac).mpr ⟨hAc_pd, hAc_pd, le_rfl⟩⟩
  have hMG_norm : ‖mgCycleSolver 2 hMG‖ ≤ (2 : ℝ) * ‖mgFineMatrix hMG‖ :=
    l2_opNorm_mgCycleSolver_step_le (Nat.le_succ 1) hvMG
      ((l2_opNorm_rightSymmSmoother_le_of_posDef_le hL1_pd hL1_le).trans hL1_norm)
  have hcomp := compositeSolverList_norm_equiv_of_posDef_le hA hL1_pd hL1_le hL1_norm
    (Bs := [mgCycleSolver 2 hMG]) fun B hB ↦ by rcases List.mem_singleton.mp hB with rfl; exact
      ⟨posDef_mgCycleSolver (Nat.le_succ 1) hvMG, le_mgCycleSolver (Nat.le_succ 1) hvMG, hMG_norm⟩
  exact ⟨A, w, 2, 5 / 9, by simp [A, witTridiag], by norm_num, by norm_num, by norm_num,
    fun hw0 ↦ by have h0 := congr_fun hw0 0; simp [w] at h0, hA, hL1_pd, hL1_le, hL1_norm,
    hstall, nearNullComponent_norm_sq_le hA hL1_pd hL1_le hL1_norm (by norm_num) hstall,
    posDef_symmGaussSeidelSolver hA, le_symmGaussSeidelSolver hA,
    l2_opNorm_symmGaussSeidelSolver_le hA hk, hMG, hvMG, posDef_mgCycleSolver (Nat.le_succ 1) hvMG,
    le_mgCycleSolver (Nat.le_succ 1) hvMG, hMG_norm, hcomp.1, hcomp.2.1, hcomp.2.2.2⟩

end ConcreteWitnesses

end Papers.arxiv_2509_09023
