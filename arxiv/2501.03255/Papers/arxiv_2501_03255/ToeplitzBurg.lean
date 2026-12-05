module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Mian Li, Jian-Yi Chen, Bing-Zhao Li, "A
   novel STAP algorithm via volume cross-correlation function on the Grassmann manifold",
   arXiv:2501.03255 (v1), https://arxiv.org/abs/2501.03255. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SignRegularity.Basic
public import PaperLib.Analysis.Toeplitz.Basic
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Toeplitz Hermitian Positive Definite Covariance Matrices and the Regularized Burg Algorithm

This module formalizes the Toeplitz Hermitian positive definite (THPD) covariance matrix model,
the regularized Burg reflection-coefficient algorithm, and the Verblunsky–Barbaresco recursive
covariance construction under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_03255.IsTHPD`, `Papers.arxiv_2501_03255.hermitianToeplitz`,
  `Papers.arxiv_2501_03255.exchangeMatrix_mul_hermitianToeplitz_mul`: THPD predicate, Hermitian
  Toeplitz constructor from autocorrelation lags, convex cone closure properties, failure of
  positive definiteness under negative real scaling, and persymmetry with respect to the canonical
  exchange matrix `Matrix.exchangeMatrix`.
- `Papers.arxiv_2501_03255.snapshotPower`, `Papers.arxiv_2501_03255.burgRegWeight`,
  `Papers.arxiv_2501_03255.burgNumerator`, `Papers.arxiv_2501_03255.burgDenominator`,
  `Papers.arxiv_2501_03255.burgReflectionStep`, `Papers.arxiv_2501_03255.burgARStep`,
  `Papers.arxiv_2501_03255.burgFwdStep`, `Papers.arxiv_2501_03255.burgBwdStep`,
  `Papers.arxiv_2501_03255.burgState`, `Papers.arxiv_2501_03255.burgReflectionCoeff`:
  regularized Burg recursion, completing-the-square variational optimality
  (`burgStepCost_eq_min_add_sq`, `burgReflectionStep_isUniqueGlobalMin`), and reflection-coefficient
  contraction bounds.
- `Papers.arxiv_2501_03255.burgResidualPower`, `Papers.arxiv_2501_03255.verblunskyLag`,
  `Papers.arxiv_2501_03255.verblunskyToeplitz`,
  `Papers.arxiv_2501_03255.isTHPD_verblunskyToeplitz`,
  `Papers.arxiv_2501_03255.det_verblunskyToeplitz`: the Verblunsky–Barbaresco additive lag
  recursion and proof via `2 × 2` Schur complements that unit-disk reflection coefficients yield a
  THPD matrix whose determinant is the product of residual powers.
- `Papers.arxiv_2501_03255.printedMultLag`, `Papers.arxiv_2501_03255.printedMultToeplitz`,
  `Papers.arxiv_2501_03255.not_posDef_printedMultToeplitz_witness`,
  `Papers.arxiv_2501_03255.not_isTHPD_printedMultToeplitz_witness`: explicit STAP snapshot
  counterexample showing that the printed multiplicative lag formula fails positive definiteness
  whereas the additive Verblunsky–Barbaresco recursion produces a genuine THPD covariance matrix.

## Source correspondence

Corresponds to `arXiv:2501.03255v1`:
- Section 2.2, Eqs. (9)–(15): THPD covariance structure and the
  regularized Burg reflection-coefficient recursion.
- Section 3.1, Eqs. (20)–(24): recursive construction of the `MN × MN` THPD covariance matrix from
  `P_0` and reflection coefficients `μ_i`.
- Section 3.3, line 427: non-preservation of positive definiteness under negative real scalar
  multiplication in Euclidean matrix space.

## Formalization Notes

In `arXiv:2501.03255v1`, Section 3.1, Eq. (21) prints the higher-order lag update for `i ≥ 2` as
the product `r_i = -P_{i-1} μ_i α_{i-1}^T J_{i-1} R_{i-1}^{-1} α_{i-1}`, omitting the `+` sign in
Barbaresco's Verblunsky recursion `r_i = -P_{i-1} μ_i + α_{i-1}^T J_{i-1} R_{i-1}^{-1} α_{i-1}`
(and writing `R(2:i, 1:k-1)` in Eq. (23) for the `(i - 1) × (i - 1)` principal Toeplitz block
`R_{i-1}`). Both the printed multiplicative formula (`printedMultToeplitz`, refuted on a `4`-sample
STAP snapshot with strictly contractive regularized Burg reflection coefficients) and the repaired
additive Verblunsky–Barbaresco recursion (`verblunskyToeplitz`, proved THPD for all contractive
reflection sequences) are formalized below.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_03255

open scoped Matrix ComplexOrder

/-! ### 1. THPD Covariance Matrices, Cone Geometry, and Persymmetry -/

/-- A complex `n × n` matrix is **Toeplitz Hermitian positive definite (THPD)** if it is Toeplitz,
Hermitian, and positive definite. -/
def IsTHPD {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  C.IsToeplitz ∧ C.IsHermitian ∧ C.PosDef

theorem isTHPD_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) :
    IsTHPD C ↔ C.IsToeplitz ∧ C.IsHermitian ∧ C.PosDef := Iff.rfl

@[simp, grind =] theorem isTHPD_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ} :
    IsTHPD C ↔ C.IsToeplitz ∧ C.IsHermitian ∧ C.PosDef := Iff.rfl

theorem IsTHPD.isToeplitz {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ} (hC : IsTHPD C) :
    C.IsToeplitz := hC.1

theorem IsTHPD.isHermitian {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ} (hC : IsTHPD C) :
    C.IsHermitian := hC.2.1

theorem IsTHPD.posDef {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ} (hC : IsTHPD C) :
    C.PosDef := hC.2.2

/-- Construct a THPD witness from Toeplitz and positive-definiteness proofs (since `Matrix.PosDef`
already carries `Matrix.IsHermitian`). -/
theorem IsTHPD.of_isToeplitz_posDef {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hT : C.IsToeplitz) (hP : C.PosDef) : IsTHPD C := ⟨hT, hP.isHermitian, hP⟩

/-- Hermitian Toeplitz `n × n` matrix over `ℂ` with real main-diagonal value `r0`, subdiagonal
lags `r ((i : ℕ) - j)` for `j < i`, and conjugated superdiagonal lags `star (r ((j : ℕ) - i))`
for `i < j`. -/
def hermitianToeplitz (n : ℕ) (r0 : ℝ) (r : ℕ → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) then (r0 : ℂ)
    else if (j : ℕ) < (i : ℕ) then r ((i : ℕ) - (j : ℕ))
    else star (r ((j : ℕ) - (i : ℕ)))

theorem hermitianToeplitz_def (n : ℕ) (r0 : ℝ) (r : ℕ → ℂ) :
    hermitianToeplitz n r0 r = Matrix.of fun (i j : Fin n) ↦
      if (i : ℕ) = (j : ℕ) then (r0 : ℂ)
      else if (j : ℕ) < (i : ℕ) then r ((i : ℕ) - (j : ℕ))
      else star (r ((j : ℕ) - (i : ℕ))) := by rfl

/-- Diagonal entries of `hermitianToeplitz n r0 r` equal `(r0 : ℂ)`. -/
@[simp, grind =] theorem hermitianToeplitz_apply_self {n : ℕ} (r0 : ℝ) (r : ℕ → ℂ) (i : Fin n) :
    hermitianToeplitz n r0 r i i = (r0 : ℂ) := by
  rw [hermitianToeplitz_def, Matrix.of_apply, ite_eq_left rfl]

/-- Strict subdiagonal entries (`j < i`) of `hermitianToeplitz n r0 r`. -/
@[simp, grind =] theorem hermitianToeplitz_apply_of_gt {n : ℕ} (r0 : ℝ) (r : ℕ → ℂ)
    {i j : Fin n} (h : (j : ℕ) < (i : ℕ)) :
    hermitianToeplitz n r0 r i j = r ((i : ℕ) - (j : ℕ)) := by
  rw [hermitianToeplitz_def, Matrix.of_apply, ite_eq_right (by omega), ite_eq_left h]

/-- Strict superdiagonal entries (`i < j`) of `hermitianToeplitz n r0 r`. -/
@[simp, grind =] theorem hermitianToeplitz_apply_of_lt {n : ℕ} (r0 : ℝ) (r : ℕ → ℂ)
    {i j : Fin n} (h : (i : ℕ) < (j : ℕ)) :
    hermitianToeplitz n r0 r i j = star (r ((j : ℕ) - (i : ℕ))) := by
  rw [hermitianToeplitz_def, Matrix.of_apply, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Every `hermitianToeplitz n r0 r` is a Toeplitz matrix. -/
theorem isToeplitz_hermitianToeplitz (n : ℕ) (r0 : ℝ) (r : ℕ → ℂ) :
    (hermitianToeplitz n r0 r).IsToeplitz := by
  intro i j i' j' hij
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · rw [hermitianToeplitz_apply_of_lt r0 r hlt,
      hermitianToeplitz_apply_of_lt r0 r (show (i' : ℕ) < (j' : ℕ) by omega)]
    congr 2; omega
  · have hij_eq : i = j := Fin.ext heq
    have hij'_eq : i' = j' := Fin.ext (by omega)
    subst hij_eq hij'_eq; simp
  · rw [hermitianToeplitz_apply_of_gt r0 r hgt,
      hermitianToeplitz_apply_of_gt r0 r (show (j' : ℕ) < (i' : ℕ) by omega)]
    congr 1; omega

/-- Every `hermitianToeplitz n r0 r` is Hermitian. -/
theorem isHermitian_hermitianToeplitz (n : ℕ) (r0 : ℝ) (r : ℕ → ℂ) :
    (hermitianToeplitz n r0 r).IsHermitian := by
  ext i j; rw [Matrix.conjTranspose_apply]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · rw [hermitianToeplitz_apply_of_gt r0 r hlt, hermitianToeplitz_apply_of_lt r0 r hlt]
  · have hij : i = j := Fin.ext heq; subst hij; simp
  · rw [hermitianToeplitz_apply_of_lt r0 r hgt, hermitianToeplitz_apply_of_gt r0 r hgt, star_star]

/-- Shifting a `hermitianToeplitz` matrix along any constant-offset embedding `Fin m → Fin n`
preserves the same lag parameters `(r0, r)`. -/
theorem hermitianToeplitz_submatrix_add (m n c : ℕ) (hc : m + c ≤ n) (r0 : ℝ) (r : ℕ → ℂ) :
    (hermitianToeplitz n r0 r).submatrix
      (fun k : Fin m ↦ (⟨(k : ℕ) + c, by omega⟩ : Fin n))
      (fun k : Fin m ↦ (⟨(k : ℕ) + c, by omega⟩ : Fin n)) =
    hermitianToeplitz m r0 r := by
  ext i j; rw [Matrix.submatrix_apply]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · rw [hermitianToeplitz_apply_of_lt r0 r (show (i : ℕ) + c < (j : ℕ) + c by omega),
      hermitianToeplitz_apply_of_lt r0 r hlt]
    congr 2; dsimp; omega
  · have hij : i = j := Fin.ext heq; subst hij; simp
  · rw [hermitianToeplitz_apply_of_gt r0 r (show (j : ℕ) + c < (i : ℕ) + c by omega),
      hermitianToeplitz_apply_of_gt r0 r hgt]
    congr 1; dsimp; omega

/-- THPD matrices are closed under matrix addition. -/
theorem IsTHPD.add {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsTHPD A) (hB : IsTHPD B) : IsTHPD (A + B) :=
  ⟨hA.isToeplitz.add hB.isToeplitz, hA.isHermitian.add hB.isHermitian, hA.posDef.add hB.posDef⟩

/-- THPD matrices are closed under positive real scalar multiplication. -/
theorem IsTHPD.smul_of_pos {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ} (hC : IsTHPD C)
    {c : ℝ} (hc : 0 < c) : IsTHPD (c • C) :=
  ⟨hC.isToeplitz.smul c, (hC.posDef.smul hc).isHermitian, hC.posDef.smul hc⟩

/-- THPD matrices form a convex cone: any convex combination with nonnegative weights summing to
`1` remains THPD. -/
theorem IsTHPD.convex_combo {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsTHPD A) (hB : IsTHPD B) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsTHPD (a • A + b • B) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hB
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using hA
    · exact (hA.smul_of_pos ha_pos).add (hB.smul_of_pos hb_pos)

/-- Scaling a positive definite matrix of positive order `1 ≤ n` by a negative real scalar `c < 0`
destroys positive definiteness. -/
theorem not_posDef_smul_of_neg {n : ℕ} (hn : 1 ≤ n) {C : Matrix (Fin n) (Fin n) ℂ}
    (hC : C.PosDef) {c : ℝ} (hc : c < 0) : ¬ (c • C).PosDef := by
  intro hneg
  let i₀ : Fin n := ⟨0, hn⟩
  have hdiagC : (0 : ℂ) < C i₀ i₀ := hC.diag_pos
  have hdiagSc : (0 : ℂ) < (c • C) i₀ i₀ := hneg.diag_pos
  rw [Matrix.smul_apply, Complex.real_smul] at hdiagSc
  have hreC : 0 < (C i₀ i₀).re := (Complex.pos_iff.mp hdiagC).1
  have hreSc : 0 < ((c : ℂ) * C i₀ i₀).re := (Complex.pos_iff.mp hdiagSc).1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hreSc
  nlinarith

/-- Scaling a THPD covariance matrix of positive order `1 ≤ n` by a negative real scalar `c < 0`
yields a matrix that is not THPD. -/
theorem not_isTHPD_smul_of_neg {n : ℕ} (hn : 1 ≤ n) {C : Matrix (Fin n) (Fin n) ℂ}
    (hC : IsTHPD C) {c : ℝ} (hc : c < 0) : ¬ IsTHPD (c • C) :=
  fun h ↦ not_posDef_smul_of_neg hn hC.posDef hc h.posDef

private lemma exchangeMatrix_mulVec {m : ℕ} (v : Fin m → ℂ) :
    Matrix.exchangeMatrix m ℂ *ᵥ v = v ∘ Fin.rev := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.exchangeMatrix_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (Fin.rev i)]
  · simp
  · intro j _ hj; simp [hj]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Persymmetry of `hermitianToeplitz`: conjugating by `Matrix.exchangeMatrix n ℂ` yields the
transpose (which equals entrywise complex conjugation by Hermitian symmetry). -/
theorem exchangeMatrix_mul_hermitianToeplitz_mul (n : ℕ) (r0 : ℝ) (r : ℕ → ℂ) :
    Matrix.exchangeMatrix n ℂ * hermitianToeplitz n r0 r * Matrix.exchangeMatrix n ℂ =
      (hermitianToeplitz n r0 r)ᵀ := by
  rw [Matrix.exchangeMatrix_mul, Matrix.mul_exchangeMatrix]
  ext i j
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply]
  exact isToeplitz_hermitianToeplitz n r0 r (Fin.rev i) (Fin.rev j) j i
    (by simp only [Fin.val_rev]; omega)

theorem hermitianToeplitz_transpose_eq_map_star (n : ℕ) (r0 : ℝ) (r : ℕ → ℂ) :
    (hermitianToeplitz n r0 r)ᵀ = (hermitianToeplitz n r0 r).map star := by
  ext i j
  have hH := congr_fun (congr_fun (isHermitian_hermitianToeplitz n r0 r).eq j) i
  rw [Matrix.conjTranspose_apply] at hH; rw [Matrix.transpose_apply, Matrix.map_apply, hH]

/-! ### 2. Regularized Burg Algorithm and Variational Optimality -/

/-- Average snapshot power `P_0 = N⁻¹ ∑_{k=0}^{N-1} ‖x_k‖²` of an `N`-sample complex vector. -/
def snapshotPower {N : ℕ} (x : Fin N → ℂ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, ‖x k‖ ^ 2

theorem snapshotPower_def {N : ℕ} (x : Fin N → ℂ) :
    snapshotPower x = (N : ℝ)⁻¹ * ∑ k : Fin N, ‖x k‖ ^ 2 := by
  rfl

/-- Snapshot power is always nonnegative. -/
theorem snapshotPower_nonneg {N : ℕ} (x : Fin N → ℂ) : 0 ≤ snapshotPower x := by
  rw [snapshotPower_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `0 < N`, `snapshotPower x` is strictly positive if and only if `x ≠ 0`. -/
theorem snapshotPower_pos_iff {N : ℕ} (hN : 0 < N) (x : Fin N → ℂ) :
    0 < snapshotPower x ↔ x ≠ 0 := by
  rw [snapshotPower_def]
  have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  constructor
  · intro h hx
    subst hx
    simp at h
  · intro hx
    have hex : ∃ k : Fin N, x k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    obtain ⟨k₀, hk₀⟩ := hex
    refine mul_pos hNpos (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ _, ?_⟩)
    exact sq_pos_of_pos (norm_pos_iff.mpr hk₀)

/-- Spectral smoothness regularization weight `ν_k^{(n)} = ψ₁ (2π)² (k - n)²` of the regularized
Burg recursion. -/
def burgRegWeight (ψ₁ : ℝ) (n k : ℕ) : ℝ :=
  ψ₁ * (2 * Real.pi) ^ 2 * ((k : ℝ) - (n : ℝ)) ^ 2

theorem burgRegWeight_def (ψ₁ : ℝ) (n k : ℕ) :
    burgRegWeight ψ₁ n k = ψ₁ * (2 * Real.pi) ^ 2 * ((k : ℝ) - (n : ℝ)) ^ 2 := by
  rfl

@[simp] theorem burgRegWeight_zero_left (n k : ℕ) : burgRegWeight 0 n k = 0 := by
  simp [burgRegWeight_def]

theorem burgRegWeight_nonneg {ψ₁ : ℝ} (hψ : 0 ≤ ψ₁) (n k : ℕ) :
    0 ≤ burgRegWeight ψ₁ n k := by
  rw [burgRegWeight_def]
  positivity

theorem burgRegWeight_pos {ψ₁ : ℝ} (hψ : 0 < ψ₁) {n k : ℕ} (hkn : k ≠ n) :
    0 < burgRegWeight ψ₁ n k := by
  rw [burgRegWeight_def]
  have hpi : 0 < (2 * Real.pi) ^ 2 := by positivity
  have hdiff : ((k : ℝ) - (n : ℝ)) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hkn)
  exact mul_pos (mul_pos hψ hpi) (sq_pos_of_ne_zero hdiff)

/-- Numerator of the regularized Burg reflection coefficient at order `n < N`. -/
def burgNumerator {N : ℕ} (ψ₁ : ℝ) (n : ℕ) (hn : n < N)
    (f b : Fin N → ℂ) (a : ℕ → ℂ) : ℂ :=
  ((2 : ℝ) / (N - n : ℝ) : ℂ) *
    (∑ s : Fin (N - n), f ⟨n + s, by omega⟩ * star (b ⟨n - 1 + s, by omega⟩)) +
  2 * ∑ k ∈ Finset.Ico 1 n, (burgRegWeight ψ₁ n k : ℂ) * a k * a (n - k)

theorem burgNumerator_def {N : ℕ} (ψ₁ : ℝ) (n : ℕ) (hn : n < N)
    (f b : Fin N → ℂ) (a : ℕ → ℂ) :
    burgNumerator ψ₁ n hn f b a =
      ((2 : ℝ) / (N - n : ℝ) : ℂ) *
        (∑ s : Fin (N - n), f ⟨n + s, by omega⟩ * star (b ⟨n - 1 + s, by omega⟩)) +
      2 * ∑ k ∈ Finset.Ico 1 n, (burgRegWeight ψ₁ n k : ℂ) * a k * a (n - k) := by rfl

/-- Real denominator of the regularized Burg reflection coefficient at order `n < N`. -/
def burgDenominator {N : ℕ} (ψ₁ : ℝ) (n : ℕ) (hn : n < N)
    (f b : Fin N → ℂ) (a : ℕ → ℂ) : ℝ :=
  (1 / (N - n : ℝ)) *
    (∑ s : Fin (N - n), (‖f ⟨n + s, by omega⟩‖ ^ 2 + ‖b ⟨n - 1 + s, by omega⟩‖ ^ 2)) +
  2 * ∑ k ∈ Finset.range n, burgRegWeight ψ₁ n k * ‖a k‖ ^ 2

theorem burgDenominator_def {N : ℕ} (ψ₁ : ℝ) (n : ℕ) (hn : n < N)
    (f b : Fin N → ℂ) (a : ℕ → ℂ) :
    burgDenominator ψ₁ n hn f b a =
      (1 / (N - n : ℝ)) *
        (∑ s : Fin (N - n), (‖f ⟨n + s, by omega⟩‖ ^ 2 + ‖b ⟨n - 1 + s, by omega⟩‖ ^ 2)) +
      2 * ∑ k ∈ Finset.range n, burgRegWeight ψ₁ n k * ‖a k‖ ^ 2 := by rfl

/-- Single-step regularized Burg reflection coefficient `μ_n = - Num / Den`. -/
def burgReflectionStep {N : ℕ} (ψ₁ : ℝ) (n : ℕ) (hn : n < N)
    (f b : Fin N → ℂ) (a : ℕ → ℂ) : ℂ :=
  -(burgNumerator ψ₁ n hn f b a / (burgDenominator ψ₁ n hn f b a : ℂ))

theorem burgReflectionStep_def {N : ℕ} (ψ₁ : ℝ) (n : ℕ) (hn : n < N)
    (f b : Fin N → ℂ) (a : ℕ → ℂ) :
    burgReflectionStep ψ₁ n hn f b a =
      -(burgNumerator ψ₁ n hn f b a / (burgDenominator ψ₁ n hn f b a : ℂ)) := by rfl

/-- Levinson–Burg autoregressive parameter update `a^{(n)}` at order `n` from `a^{(n-1)}` and
reflection coefficient `μ`. -/
def burgARStep (n : ℕ) (a : ℕ → ℂ) (μ : ℂ) : ℕ → ℂ :=
  fun k ↦ if k = 0 then 1 else if k < n then a k + μ * star (a (n - k))
    else if k = n then μ else 0

theorem burgARStep_def (n : ℕ) (a : ℕ → ℂ) (μ : ℂ) :
    burgARStep n a μ = fun k ↦ if k = 0 then 1 else if k < n then a k + μ * star (a (n - k))
      else if k = n then μ else 0 := by rfl

@[simp, grind =] theorem burgARStep_zero (n : ℕ) (a : ℕ → ℂ) (μ : ℂ) :
    burgARStep n a μ 0 = 1 := by rfl

@[simp, grind =] theorem burgARStep_of_lt {n k : ℕ} (hk0 : k ≠ 0) (hkn : k < n)
    (a : ℕ → ℂ) (μ : ℂ) :
    burgARStep n a μ k = a k + μ * star (a (n - k)) := by
  rw [burgARStep_def]; dsimp; rw [ite_eq_right hk0, ite_eq_left hkn]

@[simp, grind =] theorem burgARStep_self {n : ℕ} (hn : n ≠ 0) (a : ℕ → ℂ) (μ : ℂ) :
    burgARStep n a μ n = μ := by
  rw [burgARStep_def]; dsimp
  rw [ite_eq_right hn, ite_eq_right (Nat.lt_irrefl n), ite_eq_left rfl]

/-- Forward prediction error update `f_n(k) = f_{n-1}(k) + μ b_{n-1}(k - 1)` for `0 < k`. -/
def burgFwdStep {N : ℕ} (f b : Fin N → ℂ) (μ : ℂ) : Fin N → ℂ :=
  fun k ↦ if h : 0 < (k : ℕ) then f k + μ * b ⟨(k : ℕ) - 1, by omega⟩ else f k

theorem burgFwdStep_def {N : ℕ} (f b : Fin N → ℂ) (μ : ℂ) :
    burgFwdStep f b μ =
      fun (k : Fin N) ↦ if h : 0 < (k : ℕ) then f k + μ * b ⟨(k : ℕ) - 1, by omega⟩
      else f k := by rfl

@[simp] theorem burgFwdStep_apply_pos {N : ℕ} (f b : Fin N → ℂ) (μ : ℂ)
    {k : Fin N} (hk : 0 < (k : ℕ)) :
    burgFwdStep f b μ k = f k + μ * b ⟨(k : ℕ) - 1, by omega⟩ := by
  rw [burgFwdStep_def]; dsimp; rw [dite_eq_left hk]

/-- Backward prediction error update `b_n(k) = b_{n-1}(k - 1) + conj(μ) f_{n-1}(k)` for `0 < k`. -/
def burgBwdStep {N : ℕ} (f b : Fin N → ℂ) (μ : ℂ) : Fin N → ℂ :=
  fun k ↦ if h : 0 < (k : ℕ) then b ⟨(k : ℕ) - 1, by omega⟩ + star μ * f k else b k

theorem burgBwdStep_def {N : ℕ} (f b : Fin N → ℂ) (μ : ℂ) :
    burgBwdStep f b μ =
      fun (k : Fin N) ↦ if h : 0 < (k : ℕ) then b ⟨(k : ℕ) - 1, by omega⟩ + star μ * f k
      else b k := by rfl

@[simp] theorem burgBwdStep_apply_pos {N : ℕ} (f b : Fin N → ℂ) (μ : ℂ)
    {k : Fin N} (hk : 0 < (k : ℕ)) :
    burgBwdStep f b μ k = b ⟨(k : ℕ) - 1, by omega⟩ + star μ * f k := by
  rw [burgBwdStep_def]; dsimp; rw [dite_eq_left hk]

/-- Full recursive state `(f_n, b_n, a^{(n)})` of the regularized Burg algorithm starting from
snapshot `x : Fin N → ℂ` at order `0`. -/
def burgState {N : ℕ} (ψ₁ : ℝ) (x : Fin N → ℂ) :
    ℕ → (Fin N → ℂ) × (Fin N → ℂ) × (ℕ → ℂ)
  | 0 => (x, x, fun k ↦ if k = 0 then 1 else 0)
  | m + 1 =>
    let prev := burgState ψ₁ x m
    if hm : m + 1 < N then
      let μ := burgReflectionStep ψ₁ (m + 1) hm prev.1 prev.2.1 prev.2.2
      (burgFwdStep prev.1 prev.2.1 μ, burgBwdStep prev.1 prev.2.1 μ,
        burgARStep (m + 1) prev.2.2 μ)
    else prev

@[simp] theorem burgState_zero {N : ℕ} (ψ₁ : ℝ) (x : Fin N → ℂ) :
    burgState ψ₁ x 0 = (x, x, fun k ↦ if k = 0 then 1 else 0) := by rfl

theorem burgState_succ_of_lt {N : ℕ} (ψ₁ : ℝ) (x : Fin N → ℂ) {m : ℕ} (hm : m + 1 < N) :
    burgState ψ₁ x (m + 1) =
      let prev := burgState ψ₁ x m
      let μ := burgReflectionStep ψ₁ (m + 1) hm prev.1 prev.2.1 prev.2.2
      (burgFwdStep prev.1 prev.2.1 μ, burgBwdStep prev.1 prev.2.1 μ,
        burgARStep (m + 1) prev.2.2 μ) := by
  rw [burgState, dite_eq_left hm]

/-- At every order `m`, the zeroth autoregressive coefficient in `burgState ψ₁ x m` is `1`. -/
@[simp] theorem burgState_ar_zero {N : ℕ} (ψ₁ : ℝ) (x : Fin N → ℂ) (m : ℕ) :
    (burgState ψ₁ x m).2.2 0 = 1 := by
  induction m with
  | zero => simp [burgState_zero]
  | succ m ih =>
    by_cases hm : m + 1 < N
    · rw [burgState_succ_of_lt ψ₁ x hm]; simp
    · rw [burgState, dite_eq_right hm]; exact ih

/-- Regularized Burg reflection coefficient `μ_n` (`1 ≤ n < N`) computed recursively from snapshot
`x : Fin N → ℂ`. -/
def burgReflectionCoeff {N : ℕ} (ψ₁ : ℝ) (x : Fin N → ℂ) (n : ℕ) (hn : n < N) : ℂ :=
  if n = 0 then 0 else
    let prev := burgState ψ₁ x (n - 1)
    burgReflectionStep ψ₁ n hn prev.1 prev.2.1 prev.2.2

theorem burgReflectionCoeff_def {N : ℕ} (ψ₁ : ℝ) (x : Fin N → ℂ) (n : ℕ) (hn : n < N) :
    burgReflectionCoeff ψ₁ x n hn =
      if n = 0 then 0 else
        let prev := burgState ψ₁ x (n - 1)
        burgReflectionStep ψ₁ n hn prev.1 prev.2.1 prev.2.2 := by rfl

@[simp] theorem burgReflectionCoeff_of_pos {N : ℕ} (ψ₁ : ℝ) (x : Fin N → ℂ)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n < N) :
    burgReflectionCoeff ψ₁ x n hn =
      let prev := burgState ψ₁ x (n - 1)
      burgReflectionStep ψ₁ n hn prev.1 prev.2.1 prev.2.2 := by
  rw [burgReflectionCoeff_def, ite_eq_right (by omega)]

/-- Single-step regularized Burg variational objective at order `n < N`: mean forward-plus-backward
prediction error power plus spectral-derivative smoothness penalty on `a^{(n)}`. -/
def burgStepCost {N : ℕ} (ψ₁ : ℝ) (n : ℕ) (hn : n < N)
    (f b : Fin N → ℂ) (a : ℕ → ℂ) (μ : ℂ) : ℝ :=
  (1 / (2 * (N - n : ℝ))) *
    (∑ s : Fin (N - n),
      (‖f ⟨n + s, by omega⟩ + μ * b ⟨n - 1 + s, by omega⟩‖ ^ 2 +
       ‖b ⟨n - 1 + s, by omega⟩ + star μ * f ⟨n + s, by omega⟩‖ ^ 2)) +
  ∑ j ∈ Finset.Icc 1 n, ψ₁ * (2 * Real.pi) ^ 2 * (j : ℝ) ^ 2 * ‖burgARStep n a μ j‖ ^ 2

theorem burgStepCost_def {N : ℕ} (ψ₁ : ℝ) (n : ℕ) (hn : n < N)
    (f b : Fin N → ℂ) (a : ℕ → ℂ) (μ : ℂ) :
    burgStepCost ψ₁ n hn f b a μ =
      (1 / (2 * (N - n : ℝ))) *
        (∑ s : Fin (N - n),
          (‖f ⟨n + s, by omega⟩ + μ * b ⟨n - 1 + s, by omega⟩‖ ^ 2 +
           ‖b ⟨n - 1 + s, by omega⟩ + star μ * f ⟨n + s, by omega⟩‖ ^ 2)) +
      ∑ j ∈ Finset.Icc 1 n,
        ψ₁ * (2 * Real.pi) ^ 2 * (j : ℝ) ^ 2 * ‖burgARStep n a μ j‖ ^ 2 := by rfl

private lemma norm_sq_pred_pair (u v μ : ℂ) :
    ‖u + μ * v‖ ^ 2 + ‖v + star μ * u‖ ^ 2 =
      (‖u‖ ^ 2 + ‖v‖ ^ 2) + ‖μ‖ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) +
        2 * (μ * star (2 * (u * star v))).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma norm_sq_ar_pair (u v μ : ℂ) :
    ‖u + μ * star v‖ ^ 2 =
      ‖u‖ ^ 2 + ‖μ‖ ^ 2 * ‖v‖ ^ 2 + (μ * star (2 * v * u)).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma burgStepCost_quadratic_form {N : ℕ} (ψ₁ : ℝ) {n : ℕ} (hn1 : 1 ≤ n) (hn : n < N)
    (f b : Fin N → ℂ) (a : ℕ → ℂ) (ha0 : a 0 = 1) (μ : ℂ) :
    burgStepCost ψ₁ n hn f b a μ =
      burgStepCost ψ₁ n hn f b a 0 +
      (burgDenominator ψ₁ n hn f b a / 2) * ‖μ‖ ^ 2 +
      (μ * star (burgNumerator ψ₁ n hn f b a)).re := by
  have hNn : (N - n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (N : ℝ) - (n : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hn)
    linarith
  have hpred : (1 / (2 * (N - n : ℝ))) *
      (∑ s : Fin (N - n),
        (‖f ⟨n + s, by omega⟩ + μ * b ⟨n - 1 + s, by omega⟩‖ ^ 2 +
         ‖b ⟨n - 1 + s, by omega⟩ + star μ * f ⟨n + s, by omega⟩‖ ^ 2)) =
      (1 / (2 * (N - n : ℝ))) *
        (∑ s : Fin (N - n), (‖f ⟨n + s, by omega⟩‖ ^ 2 + ‖b ⟨n - 1 + s, by omega⟩‖ ^ 2)) +
      ((1 / (N - n : ℝ)) *
        (∑ s : Fin (N - n), (‖f ⟨n + s, by omega⟩‖ ^ 2 + ‖b ⟨n - 1 + s, by omega⟩‖ ^ 2)) / 2) *
        ‖μ‖ ^ 2 +
      (μ * star (((2 : ℝ) / (N - n : ℝ) : ℂ) *
        (∑ s : Fin (N - n), f ⟨n + s, by omega⟩ * star (b ⟨n - 1 + s, by omega⟩)))).re := by
    simp_rw [norm_sq_pred_pair, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hre : (∑ s : Fin (N - n),
        (μ * star (2 * (f ⟨n + s, by omega⟩ * star (b ⟨n - 1 + s, by omega⟩)))).re) =
        2 * (μ * star (∑ s : Fin (N - n),
          f ⟨n + s, by omega⟩ * star (b ⟨n - 1 + s, by omega⟩))).re := by
      rw [← Complex.re_sum, ← Finset.mul_sum, ← star_sum]
      have hpull : (∑ s : Fin (N - n),
          2 * (f ⟨n + s, by omega⟩ * star (b ⟨n - 1 + s, by omega⟩))) =
          2 * ∑ s : Fin (N - n), f ⟨n + s, by omega⟩ * star (b ⟨n - 1 + s, by omega⟩) :=
        (Finset.mul_sum _ _ _).symm
      rw [hpull, star_mul', show star (2 : ℂ) = 2 by simp]
      have hcomm : μ * (2 * star (∑ s : Fin (N - n),
          f ⟨n + s, by omega⟩ * star (b ⟨n - 1 + s, by omega⟩))) =
          (2 : ℝ) * (μ * star (∑ s : Fin (N - n),
            f ⟨n + s, by omega⟩ * star (b ⟨n - 1 + s, by omega⟩))) := by
        push_cast; ring
      rw [hcomm, Complex.re_ofReal_mul]
    rw [hre]
    have hsc : star (((2 : ℝ) / (N - n : ℝ) : ℂ) *
        (∑ s : Fin (N - n), f ⟨n + s, by omega⟩ * star (b ⟨n - 1 + s, by omega⟩))) =
        ((2 : ℝ) / (N - n : ℝ) : ℝ) *
          star (∑ s : Fin (N - n), f ⟨n + s, by omega⟩ * star (b ⟨n - 1 + s, by omega⟩)) := by
      simp [mul_comm]
    rw [hsc]
    have hmulre : (μ * (((2 : ℝ) / (N - n : ℝ) : ℝ) *
        star (∑ s : Fin (N - n), f ⟨n + s, by omega⟩ * star (b ⟨n - 1 + s, by omega⟩)))).re =
        ((2 : ℝ) / (N - n : ℝ)) *
          (μ * star (∑ s : Fin (N - n),
            f ⟨n + s, by omega⟩ * star (b ⟨n - 1 + s, by omega⟩))).re := by
      rw [← mul_assoc, mul_comm μ _, mul_assoc, Complex.re_ofReal_mul]
    rw [hmulre, Finset.sum_add_distrib]
    field_simp [hNn]
  have hIcc : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hn_not_mem : n ∉ Finset.Ico 1 n := by simp
  have hbij : ∀ (g : ℕ → ℝ),
      (∑ j ∈ Finset.Ico 1 n, g j) = ∑ k ∈ Finset.Ico 1 n, g (n - k) := by
    intro g
    refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk
      exact ⟨n - k, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro j hj; simp only [Finset.mem_Ico] at hj
      congr 1; omega
  have hreg : (∑ j ∈ Finset.Icc 1 n,
      ψ₁ * (2 * Real.pi) ^ 2 * (j : ℝ) ^ 2 * ‖burgARStep n a μ j‖ ^ 2) =
      (∑ j ∈ Finset.Icc 1 n,
        ψ₁ * (2 * Real.pi) ^ 2 * (j : ℝ) ^ 2 * ‖burgARStep n a 0 j‖ ^ 2) +
      (∑ k ∈ Finset.range n, burgRegWeight ψ₁ n k * ‖a k‖ ^ 2) * ‖μ‖ ^ 2 +
      (μ * star (2 * ∑ k ∈ Finset.Ico 1 n,
        (burgRegWeight ψ₁ n k : ℂ) * a k * a (n - k))).re := by
    rw [hIcc, Finset.sum_insert hn_not_mem, Finset.sum_insert hn_not_mem]
    rw [burgARStep_self (by omega), burgARStep_self (by omega), norm_zero]
    have hweight_symm : ∀ k : ℕ, k ≤ n →
        ψ₁ * (2 * Real.pi) ^ 2 * ((n - k : ℕ) : ℝ) ^ 2 = burgRegWeight ψ₁ n k := by
      intro k hkn
      rw [burgRegWeight_def, Nat.cast_sub hkn]
      ring
    have hsum_mu : (∑ j ∈ Finset.Ico 1 n,
        ψ₁ * (2 * Real.pi) ^ 2 * (j : ℝ) ^ 2 * ‖burgARStep n a μ j‖ ^ 2) =
        ∑ k ∈ Finset.Ico 1 n,
          burgRegWeight ψ₁ n k * (‖a (n - k)‖ ^ 2 + ‖μ‖ ^ 2 * ‖a k‖ ^ 2 +
            (μ * star (2 * a k * a (n - k))).re) := by
      rw [hbij]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_Ico.mp hk
      rw [hweight_symm k (by omega), burgARStep_of_lt (by omega) (by omega),
        show n - (n - k) = k by omega, norm_sq_ar_pair]
    have hsum_zero : (∑ j ∈ Finset.Ico 1 n,
        ψ₁ * (2 * Real.pi) ^ 2 * (j : ℝ) ^ 2 * ‖burgARStep n a 0 j‖ ^ 2) =
        ∑ k ∈ Finset.Ico 1 n, burgRegWeight ψ₁ n k * ‖a (n - k)‖ ^ 2 := by
      rw [hbij]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_Ico.mp hk
      rw [hweight_symm k (by omega), burgARStep_of_lt (by omega) (by omega), zero_mul, add_zero]
    have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0_not_mem : (0 : ℕ) ∉ Finset.Ico 1 n := by simp
    rw [hsum_mu, hsum_zero, hrange, Finset.sum_insert h0_not_mem]
    have hw0 : ψ₁ * (2 * Real.pi) ^ 2 * (n : ℝ) ^ 2 = burgRegWeight ψ₁ n 0 * ‖a 0‖ ^ 2 := by
      rw [ha0, norm_one, one_pow, mul_one, burgRegWeight_def]
      ring
    rw [hw0]
    have hlin : (∑ k ∈ Finset.Ico 1 n,
        burgRegWeight ψ₁ n k * (μ * star (2 * a k * a (n - k))).re) =
        (μ * star (2 * ∑ k ∈ Finset.Ico 1 n,
          (burgRegWeight ψ₁ n k : ℂ) * a k * a (n - k))).re := by
      rw [Finset.mul_sum, star_sum, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.re_ofReal_mul]
      congr 1
      simp only [Complex.star_def, map_mul, map_ofNat, Complex.conj_ofReal]
      ring
    simp_rw [mul_add, Finset.sum_add_distrib, hlin]
    have hquad : (∑ k ∈ Finset.Ico 1 n, burgRegWeight ψ₁ n k * (‖μ‖ ^ 2 * ‖a k‖ ^ 2)) =
        (∑ k ∈ Finset.Ico 1 n, burgRegWeight ψ₁ n k * ‖a k‖ ^ 2) * ‖μ‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hquad]
    ring
  have hcost0 : burgStepCost ψ₁ n hn f b a 0 =
      (1 / (2 * (N - n : ℝ))) *
        (∑ s : Fin (N - n), (‖f ⟨n + s, by omega⟩‖ ^ 2 + ‖b ⟨n - 1 + s, by omega⟩‖ ^ 2)) +
      ∑ j ∈ Finset.Icc 1 n,
        ψ₁ * (2 * Real.pi) ^ 2 * (j : ℝ) ^ 2 * ‖burgARStep n a 0 j‖ ^ 2 := by
    rw [burgStepCost_def]
    simp
  rw [burgStepCost_def, hpred, hreg, hcost0, burgDenominator_def, burgNumerator_def,
    star_add, mul_add, Complex.add_re]
  ring

/-- Completing-the-square identity for the single-step regularized Burg objective: when `1 ≤ n`,
`a 0 = 1`, and `0 < burgDenominator ψ₁ n hn f b a`, `burgStepCost` equals its minimum value at
`burgReflectionStep` plus `(Den / 2) * ‖μ - burgReflectionStep‖²`. -/
theorem burgStepCost_eq_min_add_sq {N : ℕ} (ψ₁ : ℝ) {n : ℕ} (hn1 : 1 ≤ n) (hn : n < N)
    (f b : Fin N → ℂ) (a : ℕ → ℂ) (ha0 : a 0 = 1)
    (hden : 0 < burgDenominator ψ₁ n hn f b a) (μ : ℂ) :
    burgStepCost ψ₁ n hn f b a μ =
      burgStepCost ψ₁ n hn f b a (burgReflectionStep ψ₁ n hn f b a) +
        (burgDenominator ψ₁ n hn f b a / 2) *
          ‖μ - burgReflectionStep ψ₁ n hn f b a‖ ^ 2 := by
  rw [burgStepCost_quadratic_form ψ₁ hn1 hn f b a ha0 μ,
    burgStepCost_quadratic_form ψ₁ hn1 hn f b a ha0 (burgReflectionStep ψ₁ n hn f b a),
    burgReflectionStep_def]
  set D := burgDenominator ψ₁ n hn f b a
  set Num := burgNumerator ψ₁ n hn f b a
  have hD0 : D ≠ 0 := hden.ne'
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  field_simp [hD0]
  ring

/-- `burgReflectionStep` is the strict unique global minimizer of `burgStepCost` over `ℂ`: every
`μ : ℂ` satisfies `burgStepCost μ₀ ≤ burgStepCost μ`, with equality if and only if `μ = μ₀`. -/
theorem burgReflectionStep_isUniqueGlobalMin {N : ℕ} (ψ₁ : ℝ) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n < N) (f b : Fin N → ℂ) (a : ℕ → ℂ) (ha0 : a 0 = 1)
    (hden : 0 < burgDenominator ψ₁ n hn f b a) (μ : ℂ) :
    burgStepCost ψ₁ n hn f b a (burgReflectionStep ψ₁ n hn f b a) ≤
        burgStepCost ψ₁ n hn f b a μ ∧
      (burgStepCost ψ₁ n hn f b a μ =
          burgStepCost ψ₁ n hn f b a (burgReflectionStep ψ₁ n hn f b a) ↔
        μ = burgReflectionStep ψ₁ n hn f b a) := by
  rw [burgStepCost_eq_min_add_sq ψ₁ hn1 hn f b a ha0 hden μ]
  set μ₀ := burgReflectionStep ψ₁ n hn f b a
  set D := burgDenominator ψ₁ n hn f b a
  have hD2 : 0 < D / 2 := by linarith
  constructor
  · have hnonneg : 0 ≤ (D / 2) * ‖μ - μ₀‖ ^ 2 := mul_nonneg hD2.le (sq_nonneg _)
    linarith
  · constructor
    · intro heq
      have hzero : (D / 2) * ‖μ - μ₀‖ ^ 2 = 0 := by linarith
      have hsq : ‖μ - μ₀‖ ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left hD2.ne'
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · rintro rfl
      simp

/-- Unregularized (`ψ₁ = 0`) Burg numerator is bounded in norm by the unregularized denominator. -/
theorem norm_burgNumerator_zero_le_burgDenominator_zero {N : ℕ} (n : ℕ) (hn : n < N)
    (f b : Fin N → ℂ) (a : ℕ → ℂ) :
    ‖burgNumerator 0 n hn f b a‖ ≤ burgDenominator 0 n hn f b a := by
  rw [burgNumerator_def, burgDenominator_def]
  simp only [burgRegWeight_zero_left, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero,
    mul_zero, add_zero]
  have hpos : (0 : ℝ) < (N - n : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hn)
  have hcast : (((2 : ℝ) / (N - n : ℝ) : ℂ)) = (((2 : ℝ) / (N - n : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, norm_mul, Complex.norm_of_nonneg (div_nonneg (by norm_num) hpos.le)]
  have htri : ‖∑ s : Fin (N - n), f ⟨n + s, by omega⟩ * star (b ⟨n - 1 + s, by omega⟩)‖ ≤
      ∑ s : Fin (N - n), ‖f ⟨n + s, by omega⟩‖ * ‖b ⟨n - 1 + s, by omega⟩‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [norm_mul, norm_star]
  have h2ab : 2 * (∑ s : Fin (N - n), ‖f ⟨n + s, by omega⟩‖ * ‖b ⟨n - 1 + s, by omega⟩‖) ≤
      ∑ s : Fin (N - n), (‖f ⟨n + s, by omega⟩‖ ^ 2 + ‖b ⟨n - 1 + s, by omega⟩‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    nlinarith [sq_nonneg (‖f ⟨n + s, by omega⟩‖ - ‖b ⟨n - 1 + s, by omega⟩‖)]
  calc
    (2 / (N - n : ℝ)) *
        ‖∑ s : Fin (N - n), f ⟨n + s, by omega⟩ * star (b ⟨n - 1 + s, by omega⟩)‖
      ≤ (2 / (N - n : ℝ)) *
          (∑ s : Fin (N - n), ‖f ⟨n + s, by omega⟩‖ * ‖b ⟨n - 1 + s, by omega⟩‖) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (1 / (N - n : ℝ)) *
          (2 * ∑ s : Fin (N - n), ‖f ⟨n + s, by omega⟩‖ * ‖b ⟨n - 1 + s, by omega⟩‖) := by ring
    _ ≤ (1 / (N - n : ℝ)) *
          (∑ s : Fin (N - n), (‖f ⟨n + s, by omega⟩‖ ^ 2 + ‖b ⟨n - 1 + s, by omega⟩‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h2ab (by positivity)

/-- Unconditional contraction bound `‖μ_n‖ ≤ 1` for the unregularized (`ψ₁ = 0`) Burg step. -/
theorem norm_burgReflectionStep_zero_le_one {N : ℕ} (n : ℕ) (hn : n < N)
    (f b : Fin N → ℂ) (a : ℕ → ℂ) :
    ‖burgReflectionStep 0 n hn f b a‖ ≤ 1 := by
  rw [burgReflectionStep_def, norm_neg, norm_div, Complex.norm_real]
  have hle := norm_burgNumerator_zero_le_burgDenominator_zero n hn f b a
  have hden_nonneg : 0 ≤ burgDenominator 0 n hn f b a := (norm_nonneg _).trans hle
  rw [Real.norm_of_nonneg hden_nonneg]
  rcases eq_or_lt_of_le hden_nonneg with hzero | hpos
  · rw [← hzero, div_zero]; norm_num
  · exact (div_le_one hpos).mpr hle

/-- Strict unit-disk bound `‖μ_n‖ < 1` for the unregularized (`ψ₁ = 0`) Burg step whenever the
forward and backward error slices are not collinear with equal norms (`0 < Den - ‖Num‖`). -/
theorem norm_burgReflectionStep_zero_lt_one {N : ℕ} (n : ℕ) (hn : n < N)
    (f b : Fin N → ℂ) (a : ℕ → ℂ)
    (hstrict : 0 < burgDenominator 0 n hn f b a - ‖burgNumerator 0 n hn f b a‖) :
    ‖burgReflectionStep 0 n hn f b a‖ < 1 := by
  have hlt : ‖burgNumerator 0 n hn f b a‖ < burgDenominator 0 n hn f b a := by linarith
  have hden_pos : 0 < burgDenominator 0 n hn f b a := (norm_nonneg _).trans_lt hlt
  rw [burgReflectionStep_def, norm_neg, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hden_pos.le]
  exact (div_lt_one hden_pos).mpr hlt

/-- For any positive regularization `0 < ψ₁`, order `1 ≤ n < N`, and `a 0 = 1`, the regularized
Burg denominator is strictly positive regardless of the snapshot values. -/
theorem burgDenominator_pos_of_pos {N : ℕ} {ψ₁ : ℝ} (hψ : 0 < ψ₁) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n < N) (f b : Fin N → ℂ) (a : ℕ → ℂ) (ha0 : a 0 = 1) :
    0 < burgDenominator ψ₁ n hn f b a := by
  rw [burgDenominator_def]
  have hpred_nonneg : 0 ≤ (1 / (N - n : ℝ)) *
      (∑ s : Fin (N - n), (‖f ⟨n + s, by omega⟩‖ ^ 2 + ‖b ⟨n - 1 + s, by omega⟩‖ ^ 2)) := by
    refine mul_nonneg ?_ (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have : (0 : ℝ) < (N - n : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hn)
    positivity
  have hreg_pos : 0 < ∑ k ∈ Finset.range n, burgRegWeight ψ₁ n k * ‖a k‖ ^ 2 := by
    refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (burgRegWeight_nonneg hψ.le n k) (sq_nonneg _))
      ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    rw [ha0, norm_one, one_pow, mul_one]; exact burgRegWeight_pos hψ (by omega)
  linarith

/-- For `0 < ψ₁` and EVERY snapshot `x : Fin N → ℂ` (`1 < N`), the first-order regularized Burg
denominator is positive and `‖μ₁‖ < 1` holds unconditionally. -/
theorem norm_burgReflectionCoeff_one_lt_one {N : ℕ} {ψ₁ : ℝ} (hψ : 0 < ψ₁)
    (x : Fin N → ℂ) (h1 : 1 < N) :
    0 < burgDenominator ψ₁ 1 h1 (burgState ψ₁ x 0).1 (burgState ψ₁ x 0).2.1
          (burgState ψ₁ x 0).2.2 ∧
      ‖burgReflectionCoeff ψ₁ x 1 h1‖ < 1 := by
  set f := (burgState ψ₁ x 0).1; set b := (burgState ψ₁ x 0).2.1; set a := (burgState ψ₁ x 0).2.2
  have ha0 : a 0 = 1 := burgState_ar_zero ψ₁ x 0
  have hden_pos := burgDenominator_pos_of_pos hψ (le_refl 1) h1 f b a ha0
  refine ⟨hden_pos, ?_⟩
  rw [burgReflectionCoeff_of_pos ψ₁ x (le_refl 1) h1]
  change ‖burgReflectionStep ψ₁ 1 h1 f b a‖ < 1
  have hnum_eq : burgNumerator ψ₁ 1 h1 f b a = burgNumerator 0 1 h1 f b a := by
    simp [burgNumerator_def]
  have hden_eq : burgDenominator ψ₁ 1 h1 f b a =
      burgDenominator 0 1 h1 f b a + 2 * burgRegWeight ψ₁ 1 0 := by
    rw [burgDenominator_def, burgDenominator_def]; simp [ha0]
  have hw_pos : 0 < burgRegWeight ψ₁ 1 0 := burgRegWeight_pos hψ (by omega)
  have hle := norm_burgNumerator_zero_le_burgDenominator_zero 1 h1 f b a
  have hlt : ‖burgNumerator ψ₁ 1 h1 f b a‖ < burgDenominator ψ₁ 1 h1 f b a := by
    rw [hnum_eq, hden_eq]; linarith
  rw [burgReflectionStep_def, norm_neg, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hden_pos.le]
  exact (div_lt_one hden_pos).mpr hlt

/-- For `0 < ψ₁` and EVERY snapshot `x : Fin N → ℂ` (`2 < N`), the second-order regularized Burg
denominator is positive and `‖μ₂‖ < 1` holds unconditionally. -/
theorem norm_burgReflectionCoeff_two_lt_one {N : ℕ} {ψ₁ : ℝ} (hψ : 0 < ψ₁)
    (x : Fin N → ℂ) (h2 : 2 < N) :
    0 < burgDenominator ψ₁ 2 h2 (burgState ψ₁ x 1).1 (burgState ψ₁ x 1).2.1
          (burgState ψ₁ x 1).2.2 ∧
      ‖burgReflectionCoeff ψ₁ x 2 h2‖ < 1 := by
  set f := (burgState ψ₁ x 1).1; set b := (burgState ψ₁ x 1).2.1; set a := (burgState ψ₁ x 1).2.2
  have ha0 : a 0 = 1 := burgState_ar_zero ψ₁ x 1
  have hden_pos := burgDenominator_pos_of_pos hψ (by omega) h2 f b a ha0
  refine ⟨hden_pos, ?_⟩
  rw [burgReflectionCoeff_of_pos ψ₁ x (by omega) h2]
  change ‖burgReflectionStep ψ₁ 2 h2 f b a‖ < 1
  have hw1_nonneg : 0 ≤ burgRegWeight ψ₁ 2 1 := burgRegWeight_nonneg hψ.le 2 1
  have hw0_pos : 0 < burgRegWeight ψ₁ 2 0 := burgRegWeight_pos hψ (by omega)
  have hnum_le : ‖burgNumerator ψ₁ 2 h2 f b a‖ ≤
      ‖burgNumerator 0 2 h2 f b a‖ + 2 * (burgRegWeight ψ₁ 2 1 * ‖a 1‖ ^ 2) := by
    have hsplit : burgNumerator ψ₁ 2 h2 f b a =
        burgNumerator 0 2 h2 f b a + 2 * ((burgRegWeight ψ₁ 2 1 : ℂ) * a 1 * a 1) := by
      rw [burgNumerator_def, burgNumerator_def, show Finset.Ico 1 2 = {1} by decide]
      simp
    rw [hsplit]
    have hterm : ‖2 * ((burgRegWeight ψ₁ 2 1 : ℂ) * a 1 * a 1)‖ =
        2 * (burgRegWeight ψ₁ 2 1 * ‖a 1‖ ^ 2) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_of_nonneg hw1_nonneg, sq, mul_assoc]
    linarith [norm_add_le (burgNumerator 0 2 h2 f b a)
      (2 * ((burgRegWeight ψ₁ 2 1 : ℂ) * a 1 * a 1))]
  have hden_eq : burgDenominator ψ₁ 2 h2 f b a =
      burgDenominator 0 2 h2 f b a +
        2 * (burgRegWeight ψ₁ 2 0 + burgRegWeight ψ₁ 2 1 * ‖a 1‖ ^ 2) := by
    rw [burgDenominator_def, burgDenominator_def, show Finset.range 2 = {0, 1} by decide]
    simp [ha0]
  have hle0 := norm_burgNumerator_zero_le_burgDenominator_zero 2 h2 f b a
  have hlt : ‖burgNumerator ψ₁ 2 h2 f b a‖ < burgDenominator ψ₁ 2 h2 f b a := by
    rw [hden_eq]; linarith
  rw [burgReflectionStep_def, norm_neg, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hden_pos.le]
  exact (div_lt_one hden_pos).mpr hlt

/-! ### 3. Verblunsky–Barbaresco THPD Construction and Multiplicative-Formula Counterexample -/

/-- Order-`m` Burg residual prediction error power `P_m = P_0 ∏_{j=1}^m (1 - ‖μ_j‖²)`. -/
def burgResidualPower (P₀ : ℝ) (μ : ℕ → ℂ) (m : ℕ) : ℝ :=
  P₀ * ∏ j ∈ Finset.Icc 1 m, (1 - ‖μ j‖ ^ 2)

theorem burgResidualPower_def (P₀ : ℝ) (μ : ℕ → ℂ) (m : ℕ) :
    burgResidualPower P₀ μ m = P₀ * ∏ j ∈ Finset.Icc 1 m, (1 - ‖μ j‖ ^ 2) := by rfl

@[simp, grind =] theorem burgResidualPower_zero (P₀ : ℝ) (μ : ℕ → ℂ) :
    burgResidualPower P₀ μ 0 = P₀ := by simp [burgResidualPower_def]

theorem burgResidualPower_succ (P₀ : ℝ) (μ : ℕ → ℂ) (m : ℕ) :
    burgResidualPower P₀ μ (m + 1) = burgResidualPower P₀ μ m * (1 - ‖μ (m + 1)‖ ^ 2) := by
  rw [burgResidualPower_def, burgResidualPower_def]
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp)]; ring

/-- `burgResidualPower P₀ μ m` is strictly positive whenever `0 < P₀` and `‖μ j‖ < 1` for all
`j ∈ {1, ..., m}`. -/
theorem burgResidualPower_pos {P₀ : ℝ} (hP₀ : 0 < P₀) {μ : ℕ → ℂ} {m : ℕ}
    (hμ : ∀ j ∈ Finset.Icc 1 m, ‖μ j‖ < 1) :
    0 < burgResidualPower P₀ μ m := by
  rw [burgResidualPower_def]
  exact mul_pos hP₀ (Finset.prod_pos fun j hj ↦ by nlinarith [hμ j hj, norm_nonneg (μ j)])

/-- Autocorrelation lag sequence `r_i` generated by the additive Verblunsky–Barbaresco recursion:
`r_0 = P_0`, `r_1 = -P_0 μ_1`, and for `i ≥ 2`,
`r_i = -P_{i-1} μ_i + α_{i-1}^T J_{i-1} R_{i-1}^{-1} α_{i-1}`. -/
def verblunskyLag (P₀ : ℝ) (μ : ℕ → ℂ) (i : ℕ) : ℂ :=
  match i with
  | 0 => (P₀ : ℂ)
  | 1 => -(P₀ : ℂ) * μ 1
  | m + 2 =>
    let rPrev : ℕ → ℂ := fun k ↦ if _hk : k < m + 2 then verblunskyLag P₀ μ k else 0
    let α : Fin (m + 1) → ℂ := fun k ↦ rPrev (k.1 + 1)
    let J := Matrix.exchangeMatrix (m + 1) ℂ
    let T := hermitianToeplitz (m + 1) P₀ rPrev
    (-(burgResidualPower P₀ μ (m + 1) : ℂ) * μ (m + 2) + α ⬝ᵥ ((J * T⁻¹) *ᵥ α))
termination_by i
decreasing_by omega

@[simp] theorem verblunskyLag_zero (P₀ : ℝ) (μ : ℕ → ℂ) :
    verblunskyLag P₀ μ 0 = (P₀ : ℂ) := by rw [verblunskyLag]

@[simp] theorem verblunskyLag_one (P₀ : ℝ) (μ : ℕ → ℂ) :
    verblunskyLag P₀ μ 1 = -(P₀ : ℂ) * μ 1 := by rw [verblunskyLag]

private lemma hermitianToeplitz_congr_lags {n : ℕ} (r0 : ℝ) {r₁ r₂ : ℕ → ℂ}
    (h : ∀ k, 1 ≤ k → k < n → r₁ k = r₂ k) :
    hermitianToeplitz n r0 r₁ = hermitianToeplitz n r0 r₂ := by
  ext i j
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
  · rw [hermitianToeplitz_apply_of_lt r0 r₁ hlt, hermitianToeplitz_apply_of_lt r0 r₂ hlt,
      h ((j : ℕ) - (i : ℕ)) (by omega) (by omega)]
  · have hij : i = j := Fin.ext heq; subst hij; simp
  · rw [hermitianToeplitz_apply_of_gt r0 r₁ hgt, hermitianToeplitz_apply_of_gt r0 r₂ hgt,
      h ((i : ℕ) - (j : ℕ)) (by omega) (by omega)]

/-- Unfolding formula for `verblunskyLag P₀ μ (m + 2)` in terms of `verblunskyLag P₀ μ` and
`hermitianToeplitz (m + 1) P₀ (verblunskyLag P₀ μ)`. -/
theorem verblunskyLag_add_two (P₀ : ℝ) (μ : ℕ → ℂ) (m : ℕ) :
    verblunskyLag P₀ μ (m + 2) =
      -(burgResidualPower P₀ μ (m + 1) : ℂ) * μ (m + 2) +
        (fun k : Fin (m + 1) ↦ verblunskyLag P₀ μ (k.1 + 1)) ⬝ᵥ
          ((Matrix.exchangeMatrix (m + 1) ℂ *
            (hermitianToeplitz (m + 1) P₀ (verblunskyLag P₀ μ))⁻¹) *ᵥ
              (fun k : Fin (m + 1) ↦ verblunskyLag P₀ μ (k.1 + 1))) := by
  conv_lhs => rw [verblunskyLag]
  dsimp only; congr 1
  have hα : (fun k : Fin (m + 1) ↦
      if _hk : k.1 + 1 < m + 2 then verblunskyLag P₀ μ (k.1 + 1) else 0) =
      (fun k : Fin (m + 1) ↦ verblunskyLag P₀ μ (k.1 + 1)) :=
    funext fun _ ↦ dite_eq_left (by omega)
  have hT : hermitianToeplitz (m + 1) P₀
      (fun k ↦ if _hk : k < m + 2 then verblunskyLag P₀ μ k else 0) =
      hermitianToeplitz (m + 1) P₀ (verblunskyLag P₀ μ) :=
    hermitianToeplitz_congr_lags P₀ fun _ _ _ ↦ dite_eq_left (by omega)
  rw [hα, hT]

/-- The `n × n` Hermitian Toeplitz covariance matrix generated from `P₀` and reflection
coefficients `μ` via the additive Verblunsky–Barbaresco recursion. -/
def verblunskyToeplitz (n : ℕ) (P₀ : ℝ) (μ : ℕ → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  hermitianToeplitz n P₀ (verblunskyLag P₀ μ)

theorem verblunskyToeplitz_def (n : ℕ) (P₀ : ℝ) (μ : ℕ → ℂ) :
    verblunskyToeplitz n P₀ μ = hermitianToeplitz n P₀ (verblunskyLag P₀ μ) := by rfl

/-- `2 × 2` Hermitian Toeplitz block `[d, -d * conj(c); -d * c, d]` arising as both the `n = 2`
base matrix and the `2 × 2` Schur complement at order `i + 1`. -/
private def twoByTwoModel (d : ℝ) (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦
    if (a : ℕ) = (b : ℕ) then (d : ℂ)
    else if (a : ℕ) = 0 then -(d : ℂ) * star c else -(d : ℂ) * c

private lemma twoByTwoModel_posDef_and_det {d : ℝ} (hd : 0 < d) {c : ℂ} (hc : ‖c‖ < 1) :
    (twoByTwoModel d c).PosDef ∧
      (twoByTwoModel d c).det = ((d ^ 2 * (1 - ‖c‖ ^ 2) : ℝ) : ℂ) := by
  have hH : (twoByTwoModel d c).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [twoByTwoModel, Matrix.conjTranspose_apply]
  have h00 : twoByTwoModel d c 0 0 = (d : ℂ) := rfl
  have h11 : twoByTwoModel d c 1 1 = (d : ℂ) := rfl
  have h01 : twoByTwoModel d c 0 1 = -(d : ℂ) * star c := rfl
  have h10 : twoByTwoModel d c 1 0 = -(d : ℂ) * c := rfl
  have hdet : (twoByTwoModel d c).det = ((d ^ 2 * (1 - ‖c‖ ^ 2) : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two, h00, h11, h01, h10]
    have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hring : (d : ℂ) * (d : ℂ) - (-(d : ℂ) * star c) * (-(d : ℂ) * c) =
        (d : ℂ) ^ 2 * (1 - star c * c) := by ring
    rw [hring, hcc]; push_cast; ring
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_, hdet⟩
  have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hall; push Not at hall; apply hv
    ext i; fin_cases i <;> simp [hall.1, hall.2]
  set q : ℝ := d * (‖v 0 - star c * v 1‖ ^ 2 + (1 - ‖c‖ ^ 2) * ‖v 1‖ ^ 2)
  have hexpand : star v ⬝ᵥ (twoByTwoModel d c *ᵥ v) = (q : ℂ) := by
    simp only [Fin.sum_univ_two, dotProduct, Matrix.mulVec, Pi.star_apply, h00, h11, h01, h10]
    have hq : q = d * (Complex.normSq (v 0 - star c * v 1) +
        (1 - Complex.normSq c) * Complex.normSq (v 1)) := by
      simp only [q, Complex.normSq_eq_norm_sq]
    rw [hq]; apply Complex.ext <;>
    · simp only [Complex.normSq_apply, Complex.star_def, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.conj_re, Complex.conj_im]; ring
  rw [hexpand, Complex.pos_iff]
  refine ⟨?_, by simp⟩
  simp only [Complex.ofReal_re, q]
  have h1c : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  refine mul_pos hd ?_
  by_cases hv1 : v 1 = 0
  · rw [hv1, mul_zero, sub_zero, norm_zero, zero_pow (by norm_num), mul_zero, add_zero]
    exact sq_pos_of_pos (norm_pos_iff.mpr (hv_ne.resolve_right (not_not.mpr hv1)))
  · linarith [mul_pos h1c (sq_pos_of_pos (norm_pos_iff.mpr hv1)),
      sq_nonneg ‖v 0 - star c * v 1‖]

private lemma posDef_fromBlocks₁₁_of_posDef {p q : Type*} [Fintype p] [Finite q]
    [DecidableEq p] {A : Matrix p p ℂ} (B : Matrix p q ℂ) (D : Matrix q q ℂ)
    (hA : A.PosDef) (hS : (D - Bᴴ * A⁻¹ * B).PosDef) :
    (Matrix.fromBlocks A B Bᴴ D).PosDef := by
  classical
  let _ : Fintype q := Fintype.ofFinite q
  let _ : Invertible A := hA.isUnit.invertible
  have hpsd := (Matrix.PosDef.fromBlocks₁₁ B D hA).mpr hS.posSemidef
  rw [hpsd.posDef_iff_det_ne_zero, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  exact mul_ne_zero hA.det_pos.ne' hS.det_pos.ne'

private def splitInnerOuterEquiv (m : ℕ) : Fin (m + 1) ⊕ Fin 2 ≃ Fin (m + 3) where
  toFun
    | Sum.inl k => ⟨k.1 + 1, by omega⟩
    | Sum.inr a => if (a : ℕ) = 0 then ⟨0, by omega⟩ else ⟨m + 2, by omega⟩
  invFun x :=
    if _hx0 : (x : ℕ) = 0 then Sum.inr 0
    else if _hxm : (x : ℕ) = m + 2 then Sum.inr 1
    else Sum.inl ⟨(x : ℕ) - 1, by omega⟩
  left_inv s := by
    rcases s with k | a
    · have hklt : k.1 < m + 1 := k.isLt
      dsimp; split_ifs with h1
      · exfalso; omega
      · rfl
    · fin_cases a <;> simp
  right_inv x := by
    dsimp; split_ifs with hx0 hxm
    · ext; simpa using hx0.symm
    · ext; simpa using hxm.symm
    · ext; dsimp; omega

@[simp] private lemma splitInnerOuterEquiv_inl (m : ℕ) (k : Fin (m + 1)) :
    splitInnerOuterEquiv m (Sum.inl k) = ⟨k.1 + 1, by omega⟩ := rfl

@[simp] private lemma splitInnerOuterEquiv_inr_zero (m : ℕ) :
    splitInnerOuterEquiv m (Sum.inr 0) = ⟨0, by omega⟩ := rfl

@[simp] private lemma splitInnerOuterEquiv_inr_one (m : ℕ) :
    splitInnerOuterEquiv m (Sum.inr 1) = ⟨m + 2, by omega⟩ := rfl

private def splitInnerZeroEquiv (m : ℕ) : Fin (m + 1) ⊕ Fin 1 ≃ Fin (m + 2) where
  toFun
    | Sum.inl k => ⟨k.1 + 1, by omega⟩
    | Sum.inr _ => ⟨0, by omega⟩
  invFun x :=
    if _hx0 : (x : ℕ) = 0 then Sum.inr 0 else Sum.inl ⟨(x : ℕ) - 1, by omega⟩
  left_inv s := by
    rcases s with k | a
    · dsimp
    · fin_cases a; simp
  right_inv x := by
    dsimp; split_ifs with hx0
    · ext; simpa using hx0.symm
    · ext; dsimp; omega

@[simp] private lemma splitInnerZeroEquiv_inl (m : ℕ) (k : Fin (m + 1)) :
    splitInnerZeroEquiv m (Sum.inl k) = ⟨k.1 + 1, by omega⟩ := rfl

@[simp] private lemma splitInnerZeroEquiv_inr (m : ℕ) (a : Fin 1) :
    splitInnerZeroEquiv m (Sum.inr a) = ⟨0, by omega⟩ := rfl

private lemma inv_exchange_conj {m : ℕ} {T : Matrix (Fin m) (Fin m) ℂ} (hUnit : IsUnit T)
    (hpersym : Matrix.exchangeMatrix m ℂ * T * Matrix.exchangeMatrix m ℂ = T.map star) :
    Matrix.exchangeMatrix m ℂ * T⁻¹ * Matrix.exchangeMatrix m ℂ = (T⁻¹).map star := by
  let J := Matrix.exchangeMatrix m ℂ
  have hJ2 : J * J = 1 := Matrix.exchangeMatrix_mul_exchangeMatrix m ℂ
  have hTinv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hUnit)
  have hmap_mul : T.map star * (T⁻¹).map star = 1 := by
    have := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M.map star) hTinv
    have hmul_star : (T * T⁻¹).map star = T.map star * (T⁻¹).map star := by
      ext i j; simp [Matrix.mul_apply]
    have hone_star : (1 : Matrix (Fin m) (Fin m) ℂ).map star = 1 := by
      ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
    rwa [hmul_star, hone_star] at this
  have hleft : (J * T * J) * (J * T⁻¹ * J) = 1 := by
    have ha1 : (J * T * J) * (J * T⁻¹ * J) = J * T * (J * J) * T⁻¹ * J := by
      simp only [Matrix.mul_assoc]
    have ha2 : J * T * (1 : Matrix (Fin m) (Fin m) ℂ) * T⁻¹ * J = J * (T * T⁻¹) * J := by
      simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [ha1, hJ2, ha2, hTinv, Matrix.mul_one, hJ2]
  rw [hpersym] at hleft
  exact Matrix.inv_eq_right_inv hleft |>.symm.trans (Matrix.inv_eq_right_inv hmap_mul)

private lemma verblunskyToeplitz_posDef_and_det :
    ∀ (n : ℕ), 1 ≤ n → ∀ {P₀ : ℝ}, 0 < P₀ →
      ∀ {μ : ℕ → ℂ}, (∀ j ∈ Finset.Icc 1 (n - 1), ‖μ j‖ < 1) →
        (verblunskyToeplitz n P₀ μ).PosDef ∧
          (verblunskyToeplitz n P₀ μ).det =
            ((∏ k ∈ Finset.range n, burgResidualPower P₀ μ k : ℝ) : ℂ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1 P₀ hP₀ μ hμ
    match n with
    | 0 => omega
    | 1 =>
      have hdiag : verblunskyToeplitz 1 P₀ μ = Matrix.diagonal (fun _ : Fin 1 ↦ (P₀ : ℂ)) := by
        ext i j; fin_cases i; fin_cases j; simp [verblunskyToeplitz_def]
      rw [hdiag]
      exact ⟨Matrix.PosDef.diagonal fun _ ↦ Complex.pos_iff.mpr ⟨by simpa using hP₀, by simp⟩,
        by simp⟩
    | 2 =>
      have heq : verblunskyToeplitz 2 P₀ μ = twoByTwoModel P₀ (μ 1) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [verblunskyToeplitz_def, twoByTwoModel]
      obtain ⟨hpd, hdet⟩ := twoByTwoModel_posDef_and_det hP₀ (hμ 1 (by simp))
      rw [heq]; refine ⟨hpd, hdet.trans ?_⟩
      rw [show Finset.range 2 = {0, 1} by decide, Finset.prod_pair (by decide),
        burgResidualPower_zero, burgResidualPower_succ P₀ μ 0, burgResidualPower_zero]
      push_cast; ring
    | m + 3 =>
      have hμ_sub : ∀ c, c ≤ m + 2 → ∀ j ∈ Finset.Icc 1 c, ‖μ j‖ < 1 := fun c hc j hj ↦
        hμ j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
          have := (Finset.mem_Icc.mp hj).2; omega⟩)
      obtain ⟨hT_pd, hT_det⟩ := ih (m + 1) (by omega) (by omega) hP₀ (hμ_sub m (by omega))
      obtain ⟨_, hTm2_det⟩ := ih (m + 2) (by omega) (by omega) hP₀ (hμ_sub (m + 1) (by omega))
      set r := verblunskyLag P₀ μ
      set T := verblunskyToeplitz (m + 1) P₀ μ
      set J := Matrix.exchangeMatrix (m + 1) ℂ
      set α : Fin (m + 1) → ℂ := fun k ↦ r (k.1 + 1)
      let _ : Invertible T := hT_pd.isUnit.invertible
      let B₁ : Matrix (Fin (m + 1)) (Fin 1) ℂ := Matrix.of fun k _ ↦ α k
      let D₁ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (P₀ : ℂ)
      have hsub1 : (verblunskyToeplitz (m + 2) P₀ μ).submatrix
          (splitInnerZeroEquiv m) (splitInnerZeroEquiv m) =
          Matrix.fromBlocks T B₁ B₁ᴴ D₁ := by
        ext x y; rcases x with k | a <;> rcases y with l | b
        · simp only [Matrix.submatrix_apply, splitInnerZeroEquiv_inl, Matrix.fromBlocks_apply₁₁,
            T, verblunskyToeplitz_def]
          simpa [Matrix.submatrix_apply] using congr_fun (congr_fun
            (hermitianToeplitz_submatrix_add (m + 1) (m + 2) 1 (by omega) P₀ r) k) l
        · fin_cases b; simp only [Matrix.submatrix_apply, splitInnerZeroEquiv_inl,
            splitInnerZeroEquiv_inr, Matrix.fromBlocks_apply₁₂, B₁, Matrix.of_apply,
            verblunskyToeplitz_def]
          rw [hermitianToeplitz_apply_of_gt P₀ r (by dsimp; omega)]; simp [α, r]
        · fin_cases a; simp only [Matrix.submatrix_apply, splitInnerZeroEquiv_inl,
            splitInnerZeroEquiv_inr, Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, B₁,
            Matrix.of_apply, verblunskyToeplitz_def]
          rw [hermitianToeplitz_apply_of_lt P₀ r (by dsimp; omega)]; simp [α, r]
        · fin_cases a; fin_cases b
          simp [Matrix.submatrix_apply, verblunskyToeplitz_def, D₁]
      have hschur_scalar : (P₀ : ℂ) - star α ⬝ᵥ (T⁻¹ *ᵥ α) =
          (burgResidualPower P₀ μ (m + 1) : ℂ) := by
        have hd_eq : (Matrix.fromBlocks T B₁ B₁ᴴ D₁).det =
            (verblunskyToeplitz (m + 2) P₀ μ).det := by
          rw [← hsub1, Matrix.det_submatrix_equiv_self]
        rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.det_fin_one,
          hT_det, hTm2_det, show m + 2 = (m + 1) + 1 by rfl,
          Finset.prod_range_succ _ (m + 1), Complex.ofReal_mul] at hd_eq
        have hT_ne : ((∏ k ∈ Finset.range (m + 1), burgResidualPower P₀ μ k : ℝ) : ℂ) ≠ 0 := by
          rw [← hT_det]; exact hT_pd.det_pos.ne'
        have hdet1 := mul_left_cancel₀ hT_ne hd_eq
        rw [← hdet1]
        simp only [Matrix.sub_apply, D₁, Matrix.of_apply, Matrix.mul_assoc,
          Matrix.mul_apply, Matrix.conjTranspose_apply, B₁, dotProduct, Matrix.mulVec,
          Pi.star_apply]
      let β : Fin (m + 1) → ℂ := J *ᵥ star α
      let B₂ : Matrix (Fin (m + 1)) (Fin 2) ℂ :=
        Matrix.of fun k b ↦ if (b : ℕ) = 0 then α k else β k
      let D₂ : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.of fun a b ↦
          if (a : ℕ) = (b : ℕ) then (P₀ : ℂ)
          else if (a : ℕ) = 0 then star (r (m + 2)) else r (m + 2)
      have hsub2 : (verblunskyToeplitz (m + 3) P₀ μ).submatrix
          (splitInnerOuterEquiv m) (splitInnerOuterEquiv m) =
          Matrix.fromBlocks T B₂ B₂ᴴ D₂ := by
        ext x y; rcases x with k | a <;> rcases y with l | b
        · simp only [Matrix.submatrix_apply, splitInnerOuterEquiv_inl, Matrix.fromBlocks_apply₁₁,
            T, verblunskyToeplitz_def]
          simpa [Matrix.submatrix_apply] using congr_fun (congr_fun
            (hermitianToeplitz_submatrix_add (m + 1) (m + 3) 1 (by omega) P₀ r) k) l
        · fin_cases b
          · rw [Fin.zero_eta, Matrix.submatrix_apply, splitInnerOuterEquiv_inl,
              splitInnerOuterEquiv_inr_zero, Matrix.fromBlocks_apply₁₂, verblunskyToeplitz_def,
              hermitianToeplitz_apply_of_gt P₀ r (by dsimp; omega)]
            simp [B₂, α, r]
          · rw [Fin.mk_one, Matrix.submatrix_apply, splitInnerOuterEquiv_inl,
              splitInnerOuterEquiv_inr_one, Matrix.fromBlocks_apply₁₂, verblunskyToeplitz_def,
              hermitianToeplitz_apply_of_lt P₀ r (by dsimp; omega)]
            have hB₂ : B₂ k 1 = β k := rfl
            rw [hB₂]
            simp only [β, J, exchangeMatrix_mulVec, Function.comp_apply, Pi.star_apply, α,
              Fin.val_rev]
            congr 2; omega
        · fin_cases a
          · rw [Fin.zero_eta, Matrix.submatrix_apply, splitInnerOuterEquiv_inl,
              splitInnerOuterEquiv_inr_zero, Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply,
              verblunskyToeplitz_def, hermitianToeplitz_apply_of_lt P₀ r (by dsimp; omega)]
            simp [B₂, α, r]
          · rw [Fin.mk_one, Matrix.submatrix_apply, splitInnerOuterEquiv_inl,
              splitInnerOuterEquiv_inr_one, Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply,
              verblunskyToeplitz_def, hermitianToeplitz_apply_of_gt P₀ r (by dsimp; omega)]
            have hB₂ : B₂ l 1 = β l := rfl
            rw [hB₂]
            simp only [β, J, exchangeMatrix_mulVec, Function.comp_apply, Pi.star_apply, star_star,
              α, Fin.val_rev]
            congr 1; omega
        · fin_cases a <;> fin_cases b
          · simp [Matrix.submatrix_apply, verblunskyToeplitz_def, D₂]
          · rw [Fin.zero_eta, Fin.mk_one, Matrix.submatrix_apply, splitInnerOuterEquiv_inr_zero,
              splitInnerOuterEquiv_inr_one, Matrix.fromBlocks_apply₂₂, verblunskyToeplitz_def,
              hermitianToeplitz_apply_of_lt P₀ r (by dsimp; omega)]
            rfl
          · rw [Fin.mk_one, Fin.zero_eta, Matrix.submatrix_apply, splitInnerOuterEquiv_inr_one,
              splitInnerOuterEquiv_inr_zero, Matrix.fromBlocks_apply₂₂, verblunskyToeplitz_def,
              hermitianToeplitz_apply_of_gt P₀ r (by dsimp; omega)]
            rfl
          · simp [Matrix.submatrix_apply, verblunskyToeplitz_def, D₂]
      have hpersym : J * T * J = T.map star := by
        simpa only [T, verblunskyToeplitz_def, hermitianToeplitz_transpose_eq_map_star] using
          exchangeMatrix_mul_hermitianToeplitz_mul (m + 1) P₀ r
      have hJinv : J * T⁻¹ * J = (T⁻¹).map star := inv_exchange_conj hT_pd.isUnit hpersym
      have hTinvH : (T⁻¹).IsHermitian := hT_pd.inv.isHermitian
      have hquad_symm : ∀ (u w : Fin (m + 1) → ℂ),
          star (star u ⬝ᵥ (T⁻¹ *ᵥ w)) = star w ⬝ᵥ (T⁻¹ *ᵥ u) := by
        intro u w
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star]
        calc
          (∑ k : Fin (m + 1), u k * ∑ l : Fin (m + 1), star (T⁻¹ k l) * star (w l))
            = ∑ k : Fin (m + 1), ∑ l : Fin (m + 1), u k * (star (T⁻¹ k l) * star (w l)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
          _ = ∑ l : Fin (m + 1), ∑ k : Fin (m + 1), star (w l) * (T⁻¹ l k * u k) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
              have hlk : star (T⁻¹ k l) = T⁻¹ l k := by
                have := congr_fun (congr_fun hTinvH.eq l) k
                rwa [Matrix.conjTranspose_apply] at this
              rw [hlk]; ring
          _ = ∑ l : Fin (m + 1), star (w l) * (∑ k : Fin (m + 1), T⁻¹ l k * u k) :=
              Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      have hJ_dot : ∀ (v w : Fin (m + 1) → ℂ), (J *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (J *ᵥ w) := by
        intro v w
        simp only [dotProduct, Matrix.mulVec]
        have hsym : ∀ k l : Fin (m + 1), J k l = J l k := fun k l ↦ by
          have := congr_fun (congr_fun (Matrix.exchangeMatrix_transpose (m + 1) ℂ) l) k
          rwa [Matrix.transpose_apply] at this
        calc
          (∑ k : Fin (m + 1), (∑ l : Fin (m + 1), J k l * v l) * w k)
            = ∑ k : Fin (m + 1), ∑ l : Fin (m + 1), (J k l * v l) * w k :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
          _ = ∑ l : Fin (m + 1), ∑ k : Fin (m + 1), v l * (J l k * w k) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hsym k l]; ring
          _ = ∑ l : Fin (m + 1), v l * (∑ k : Fin (m + 1), J l k * w k) :=
              Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      have hS_eq : D₂ - B₂ᴴ * T⁻¹ * B₂ =
          twoByTwoModel (burgResidualPower P₀ μ (m + 1)) (μ (m + 2)) := by
        have hcol : ∀ (a b : Fin 2), (B₂ᴴ * T⁻¹ * B₂) a b =
            (star (if (a : ℕ) = 0 then α else β)) ⬝ᵥ (T⁻¹ *ᵥ (if (b : ℕ) = 0 then α else β)) := by
          intro a b; rw [Matrix.mul_assoc]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B₂,
            Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          · split_ifs <;> rfl
          · refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> rfl
        have hst_β : star β = J *ᵥ α := by
          ext k; simp [β, J, exchangeMatrix_mulVec, Pi.star_apply]
        have h11 : star β ⬝ᵥ (T⁻¹ *ᵥ β) = star α ⬝ᵥ (T⁻¹ *ᵥ α) := by
          have hquad : (J *ᵥ α) ⬝ᵥ (T⁻¹ *ᵥ (J *ᵥ star α)) =
              α ⬝ᵥ (((J * T⁻¹ * J) *ᵥ star α)) := by
            rw [hJ_dot, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          rw [hst_β, hquad, hJinv]
          have hconj_dot : α ⬝ᵥ ((T⁻¹).map star *ᵥ star α) = star (star α ⬝ᵥ (T⁻¹ *ᵥ α)) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, star_sum,
              star_mul', star_star]
          rw [hconj_dot, hquad_symm α α]
        have h10 : star β ⬝ᵥ (T⁻¹ *ᵥ α) = α ⬝ᵥ ((J * T⁻¹) *ᵥ α) := by
          rw [hst_β, hJ_dot, Matrix.mulVec_mulVec]
        have hr_m2 : r (m + 2) - α ⬝ᵥ ((J * T⁻¹) *ᵥ α) =
            -(burgResidualPower P₀ μ (m + 1) : ℂ) * μ (m + 2) := by
          have hlag := verblunskyLag_add_two P₀ μ m
          change verblunskyLag P₀ μ (m + 2) - α ⬝ᵥ ((J * T⁻¹) *ᵥ α) = _
          rw [hlag]
          change (-(burgResidualPower P₀ μ (m + 1) : ℂ) * μ (m + 2) +
              α ⬝ᵥ ((J * T⁻¹) *ᵥ α)) - α ⬝ᵥ ((J * T⁻¹) *ᵥ α) = _
          ring
        have h01 : star (r (m + 2)) - star α ⬝ᵥ (T⁻¹ *ᵥ β) =
            -(burgResidualPower P₀ μ (m + 1) : ℂ) * star (μ (m + 2)) := by
          rw [← hquad_symm β α, h10, ← star_sub]
          simpa [star_mul', Complex.star_def, mul_comm] using congrArg star hr_m2
        ext a b; have hc := hcol a b
        fin_cases a <;> fin_cases b
        · simp only [Matrix.sub_apply, hc, D₂, twoByTwoModel, Matrix.of_apply,
            ite_true, hschur_scalar]
        · simp only [Matrix.sub_apply, hc, D₂, twoByTwoModel, Matrix.of_apply,
            zero_ne_one, one_ne_zero, ite_true, ite_false, h01]
        · simp only [Matrix.sub_apply, hc, D₂, twoByTwoModel, Matrix.of_apply,
            one_ne_zero, ite_true, ite_false, h10, hr_m2]
        · simp only [Matrix.sub_apply, hc, D₂, twoByTwoModel, Matrix.of_apply,
            one_ne_zero, ite_true, ite_false, h11, hschur_scalar]
      obtain ⟨hS_pd, hS_det⟩ := twoByTwoModel_posDef_and_det
        (burgResidualPower_pos hP₀ (hμ_sub (m + 1) (by omega))) (hμ (m + 2) (by simp))
      have hFB_pd := posDef_fromBlocks₁₁_of_posDef B₂ D₂ hT_pd (hS_eq ▸ hS_pd)
      have hM_pd : (verblunskyToeplitz (m + 3) P₀ μ).PosDef := by
        have hsub_pd := hFB_pd.submatrix (splitInnerOuterEquiv m).symm.injective
        rwa [← hsub2, Matrix.submatrix_submatrix, Equiv.self_comp_symm,
          Matrix.submatrix_id_id] at hsub_pd
      have hM_det : (verblunskyToeplitz (m + 3) P₀ μ).det =
          ((∏ k ∈ Finset.range (m + 3), burgResidualPower P₀ μ k : ℝ) : ℂ) := by
        rw [← Matrix.det_submatrix_equiv_self (splitInnerOuterEquiv m), hsub2,
          Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hS_eq, hT_det, hS_det,
          show m + 3 = (m + 1) + 1 + 1 by rfl,
          Finset.prod_range_succ _ ((m + 1) + 1), Finset.prod_range_succ _ (m + 1),
          burgResidualPower_succ P₀ μ (m + 1)]
        push_cast; ring
      exact ⟨hM_pd, hM_det⟩

/-- **Verblunsky–Barbaresco THPD Theorem**: for every positive matrix order `1 ≤ n`, strictly
positive zero-lag power `0 < P₀`, and reflection coefficients satisfying `‖μ_j‖ < 1` for
`1 ≤ j ≤ n - 1`, `verblunskyToeplitz n P₀ μ` is Toeplitz, Hermitian, and positive definite. -/
theorem isTHPD_verblunskyToeplitz {n : ℕ} (hn : 1 ≤ n) {P₀ : ℝ} (hP₀ : 0 < P₀)
    {μ : ℕ → ℂ} (hμ : ∀ j ∈ Finset.Icc 1 (n - 1), ‖μ j‖ < 1) :
    IsTHPD (verblunskyToeplitz n P₀ μ) :=
  IsTHPD.of_isToeplitz_posDef
    (isToeplitz_hermitianToeplitz n P₀ (verblunskyLag P₀ μ))
    (verblunskyToeplitz_posDef_and_det n hn hP₀ hμ).1

/-- **Szegő–Verblunsky Determinant Identity**: under `1 ≤ n`, `0 < P₀`, and `‖μ_j‖ < 1` for
`1 ≤ j ≤ n - 1`, `det (verblunskyToeplitz n P₀ μ) = ∏_{k=0}^{n-1} P_k`. -/
theorem det_verblunskyToeplitz {n : ℕ} (hn : 1 ≤ n) {P₀ : ℝ} (hP₀ : 0 < P₀)
    {μ : ℕ → ℂ} (hμ : ∀ j ∈ Finset.Icc 1 (n - 1), ‖μ j‖ < 1) :
    (verblunskyToeplitz n P₀ μ).det =
      ((∏ k ∈ Finset.range n, burgResidualPower P₀ μ k : ℝ) : ℂ) :=
  (verblunskyToeplitz_posDef_and_det n hn hP₀ hμ).2

/-- Autocorrelation lag sequence produced by the printed multiplicative formula
`r_i = -P_{i-1} μ_i α_{i-1}^T J_{i-1} R_{i-1}^{-1} α_{i-1}` (without the `+` sign). -/
def printedMultLag (P₀ : ℝ) (μ : ℕ → ℂ) (i : ℕ) : ℂ :=
  match i with
  | 0 => (P₀ : ℂ)
  | 1 => -(P₀ : ℂ) * μ 1
  | m + 2 =>
    let rPrev : ℕ → ℂ := fun k ↦ if _hk : k < m + 2 then printedMultLag P₀ μ k else 0
    let α : Fin (m + 1) → ℂ := fun k ↦ rPrev (k.1 + 1)
    let J := Matrix.exchangeMatrix (m + 1) ℂ
    let T := hermitianToeplitz (m + 1) P₀ rPrev
    (-(burgResidualPower P₀ μ (m + 1) : ℂ) * μ (m + 2) * (α ⬝ᵥ ((J * T⁻¹) *ᵥ α)))
termination_by i
decreasing_by omega

/-- Hermitian Toeplitz matrix built from the printed multiplicative lag formula `printedMultLag`. -/
def printedMultToeplitz (n : ℕ) (P₀ : ℝ) (μ : ℕ → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  hermitianToeplitz n P₀ (printedMultLag P₀ μ)

/-- Definitional expansion of `printedMultToeplitz`. -/
theorem printedMultToeplitz_def (n : ℕ) (P₀ : ℝ) (μ : ℕ → ℂ) :
    printedMultToeplitz n P₀ μ = hermitianToeplitz n P₀ (printedMultLag P₀ μ) := by
  unfold printedMultToeplitz
  rfl

/-- Concrete `4`-sample STAP radar snapshot `x = ![1, -1/2, 1/2, -1/2]` used to test the printed
multiplicative lag formula against the additive Verblunsky–Barbaresco recursion. -/
def witnessSnapshot : Fin 4 → ℂ := ![(1 : ℂ), -(1 / 2 : ℂ), (1 / 2 : ℂ), -(1 / 2 : ℂ)]

/-- Positive regularization parameter `ψ₁ = 1 / (64 π²)` for the counterexample witness. -/
def witnessRegParam : ℝ := 1 / (64 * Real.pi ^ 2)

/-- Reflection-coefficient sequence generated by the regularized Burg algorithm on
`witnessSnapshot` with regularization `witnessRegParam`. -/
def witnessReflectionSeq (j : ℕ) : ℂ :=
  if hj : j < 4 then burgReflectionCoeff witnessRegParam witnessSnapshot j hj else 0

/-- All standing STAP/Burg assumptions hold on `(witnessSnapshot, witnessRegParam)`, yet the `3 × 3`
matrix `printedMultToeplitz` fails positive definiteness while `verblunskyToeplitz` is THPD. -/
theorem not_posDef_printedMultToeplitz_witness :
    0 < witnessRegParam ∧
      0 < snapshotPower witnessSnapshot ∧
      (∀ j ∈ Finset.Icc 1 2, ‖witnessReflectionSeq j‖ < 1) ∧
      IsTHPD (verblunskyToeplitz 3 (snapshotPower witnessSnapshot) witnessReflectionSeq) ∧
      ¬ (printedMultToeplitz 3 (snapshotPower witnessSnapshot) witnessReflectionSeq).PosDef := by
  have hψ : 0 < witnessRegParam := by rw [witnessRegParam]; positivity
  have hP₀_eq : snapshotPower witnessSnapshot = 7 / 16 := by
    rw [snapshotPower_def, Fin.sum_univ_four]; simp [witnessSnapshot]; norm_num
  have hP₀ : 0 < snapshotPower witnessSnapshot := by linarith
  have hμ1_val : witnessReflectionSeq 1 = (16 / 21 : ℂ) := by
    rw [witnessReflectionSeq, dite_eq_left (by omega),
      burgReflectionCoeff_of_pos _ _ (le_refl 1) (by omega)]
    dsimp only [Nat.sub_self, burgState_zero]
    rw [burgReflectionStep_def, burgNumerator_def, burgDenominator_def]
    have hw : burgRegWeight witnessRegParam 1 0 = 1 / 16 := by
      rw [burgRegWeight_def, witnessRegParam]; field_simp [Real.pi_ne_zero]; ring
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp [witnessSnapshot, hw]; norm_num
  have hμ2_val : witnessReflectionSeq 2 = -(566 / 2771 : ℂ) := by
    have hst1 : burgReflectionStep witnessRegParam 1 (by omega)
        (burgState witnessRegParam witnessSnapshot 0).1
        (burgState witnessRegParam witnessSnapshot 0).2.1
        (burgState witnessRegParam witnessSnapshot 0).2.2 = (16 / 21 : ℂ) := by
      have := hμ1_val
      rwa [witnessReflectionSeq, dite_eq_left (by omega),
        burgReflectionCoeff_of_pos _ _ (le_refl 1) (by omega)] at this
    rw [witnessReflectionSeq, dite_eq_left (by omega),
      burgReflectionCoeff_of_pos _ _ (by omega) (by omega)]
    dsimp only [show 2 - 1 = 1 by rfl]
    rw [burgState_succ_of_lt _ _ (by omega)]; dsimp only [Nat.zero_add]
    rw [hst1, burgReflectionStep_def, burgNumerator_def, burgDenominator_def]
    have hw20 : burgRegWeight witnessRegParam 2 0 = 1 / 4 := by
      rw [burgRegWeight_def, witnessRegParam]; field_simp [Real.pi_ne_zero]; ring
    have hw21 : burgRegWeight witnessRegParam 2 1 = 1 / 16 := by
      rw [burgRegWeight_def, witnessRegParam]; field_simp [Real.pi_ne_zero]; ring
    have hn1 : ‖(2⁻¹ + -(16 / 21 * 2⁻¹) : ℂ)‖ = 5 / 42 := by
      rw [show (2⁻¹ + -(16 / 21 * 2⁻¹) : ℂ) = ((5 / 42 : ℝ) : ℂ) by push_cast; norm_num,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hn2 : ‖(1 + -(16 / 21 * 2⁻¹) : ℂ)‖ = 13 / 21 := by
      rw [show (1 + -(16 / 21 * 2⁻¹) : ℂ) = ((13 / 21 : ℝ) : ℂ) by push_cast; norm_num,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hn3 : ‖(-2⁻¹ + 16 / 21 * 2⁻¹ : ℂ)‖ = 5 / 42 := by
      rw [show (-2⁻¹ + 16 / 21 * 2⁻¹ : ℂ) = (-(5 / 42 : ℝ) : ℂ) by push_cast; norm_num,
        norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    rw [show Finset.Ico 1 2 = {1} by decide, show Finset.range 2 = {0, 1} by decide,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [burgState_zero, burgARStep_def, witnessSnapshot, hw20, hw21, hn1, hn2, hn3]; norm_num
  have hμ_lt : ∀ j ∈ Finset.Icc 1 2, ‖witnessReflectionSeq j‖ < 1 := by
    intro j hj; rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
    interval_cases j <;> [rw [hμ1_val]; rw [hμ2_val]] <;> norm_num
  refine ⟨hψ, hP₀, hμ_lt, isTHPD_verblunskyToeplitz (n := 3) (by omega) hP₀ hμ_lt, ?_⟩
  intro hpd
  let v : Fin 3 → ℂ := ![(1 : ℂ), (2 : ℂ), (1 : ℂ)]
  have hv_ne : v ≠ 0 := fun h ↦ by simpa [v] using congr_fun h 0
  have hpos := hpd.dotProduct_mulVec_pos hv_ne
  have hr1 : printedMultLag (snapshotPower witnessSnapshot) witnessReflectionSeq 1 =
      -(1 / 3 : ℂ) := by
    rw [printedMultLag, hP₀_eq, hμ1_val]; norm_num
  have hr2 : printedMultLag (snapshotPower witnessSnapshot) witnessReflectionSeq 2 =
      (104710 / 10998099 : ℂ) := by
    conv_lhs => rw [printedMultLag]
    dsimp only
    have hT : (hermitianToeplitz 1 (snapshotPower witnessSnapshot)
        (fun k ↦ if _hk : k < 2
          then printedMultLag (snapshotPower witnessSnapshot) witnessReflectionSeq k else 0))⁻¹ =
        Matrix.diagonal (fun _ : Fin 1 ↦ (16 / 7 : ℂ)) := by
      have hdiag : hermitianToeplitz 1 (snapshotPower witnessSnapshot)
          (fun k ↦ if _hk : k < 2
            then printedMultLag (snapshotPower witnessSnapshot) witnessReflectionSeq k else 0) =
          Matrix.diagonal (fun _ : Fin 1 ↦ (7 / 16 : ℂ)) := by
        ext i j; fin_cases i; fin_cases j; simp [hP₀_eq]
      have hmul : Matrix.diagonal (fun _ : Fin 1 ↦ (7 / 16 : ℂ)) *
          Matrix.diagonal (fun _ : Fin 1 ↦ (16 / 7 : ℂ)) = 1 := by
        ext i j; fin_cases i; fin_cases j; simp
      rw [hdiag]; exact Matrix.inv_eq_right_inv hmul
    have hP1 : burgResidualPower (snapshotPower witnessSnapshot) witnessReflectionSeq 1 =
        185 / 1008 := by
      rw [burgResidualPower_succ _ _ 0, burgResidualPower_zero, hP₀_eq, hμ1_val]; norm_num
    rw [hT, hP1, hμ2_val]
    simp [dotProduct, Matrix.mulVec, Matrix.exchangeMatrix_apply, hr1]; norm_num
  have hquad : star v ⬝ᵥ
      (printedMultToeplitz 3 (snapshotPower witnessSnapshot) witnessReflectionSeq *ᵥ v) =
      -(1990673 / 87984792 : ℂ) := by
    let P₀ := snapshotPower witnessSnapshot
    let r := printedMultLag P₀ witnessReflectionSeq
    have h01 := hermitianToeplitz_apply_of_lt (n := 3) P₀ r (i := 0) (j := 1) (by decide)
    have h02 := hermitianToeplitz_apply_of_lt (n := 3) P₀ r (i := 0) (j := 2) (by decide)
    have h12 := hermitianToeplitz_apply_of_lt (n := 3) P₀ r (i := 1) (j := 2) (by decide)
    have h10 := hermitianToeplitz_apply_of_gt (n := 3) P₀ r (i := 1) (j := 0) (by decide)
    have h20 := hermitianToeplitz_apply_of_gt (n := 3) P₀ r (i := 2) (j := 0) (by decide)
    have h21 := hermitianToeplitz_apply_of_gt (n := 3) P₀ r (i := 2) (j := 1) (by decide)
    change star v ⬝ᵥ (hermitianToeplitz 3 P₀ r *ᵥ v) = _
    simp only [Fin.sum_univ_three, dotProduct, Matrix.mulVec, hermitianToeplitz_apply_self,
      h01, h02, h12, h10, h20, h21, v, Pi.star_apply]
    change star (1 : ℂ) * ((P₀ : ℂ) * 1 + star (r 1) * 2 + star (r 2) * 1) +
        star (2 : ℂ) * (r 1 * 1 + (P₀ : ℂ) * 2 + star (r 1) * 1) +
        star (1 : ℂ) * (r 2 * 1 + r 1 * 2 + (P₀ : ℂ) * 1) = _
    dsimp only [P₀, r]
    rw [hr1, hr2, hP₀_eq]; norm_num
  rw [hquad, Complex.pos_iff] at hpos; norm_num at hpos

/-- Corollary: `printedMultToeplitz 3` on `witnessSnapshot` is not THPD. -/
theorem not_isTHPD_printedMultToeplitz_witness :
    ¬ IsTHPD (printedMultToeplitz 3 (snapshotPower witnessSnapshot) witnessReflectionSeq) :=
  fun h ↦ not_posDef_printedMultToeplitz_witness.2.2.2.2 h.posDef

end Papers.arxiv_2501_03255
