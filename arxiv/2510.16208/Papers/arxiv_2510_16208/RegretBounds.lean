module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunmook Choi, Yahya Sattar, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Explore-then-Commit for Nonstationary Linear Bandits with Latent
   Dynamics", arXiv:2510.16208 (v1), https://arxiv.org/abs/2510.16208. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16208.ProblemFormulation

/-!
# Regret Decomposition and Regret Bounds for Explore-then-Commit

This module formalizes the deterministic quadratic-form bounds and regret decomposition bounds of
Sunmook Choi, Yahya Sattar, Yassir Jedra, Maryam Fazel, and Sarah Dean, *Explore-then-Commit for
Nonstationary Linear Bandits with Latent Dynamics* (`arXiv:2510.16208v1`), under standard Lean
axioms:

1. Rectangular and square hypercube bilinear bounds in Frobenius and spectral operator norms.
2. Block-splitting upper bound for hypercube quadratic forms.
3. Exact telescoping decomposition `R_T(π) = (1 / 2) (R_{1,T} + R_{2,T} + R_{3,T})`.
4. Linear-in-`H` horizon-truncation bound for `R_{1,T}`.
5. Repaired commit-phase estimation and truncation bound for `max R_{2,T} R_{3,T}` including the
   `√L` Cauchy–Schwarz lag factor.

## Main declarations

* `Papers.arxiv_2510_16208.dotProduct_mulVec_le_sqrt_mul_matrixFrobNorm`,
  `Papers.arxiv_2510_16208.dotProduct_mulVec_le_sqrt_mul_opNorm`,
  `Papers.arxiv_2510_16208.quadForm_le_card_mul_matrixFrobNorm`,
  `Papers.arxiv_2510_16208.quadForm_le_card_mul_opNorm`
* `Papers.arxiv_2510_16208.matrixBlock`,
  `Papers.arxiv_2510_16208.quadForm_le_block_split`,
  `Papers.arxiv_2510_16208.sSup_quadForm_hypercubeSet_le_block_split`
* `Papers.arxiv_2510_16208.openLoopRegret_eq_half_sum_regretR`
* `Papers.arxiv_2510_16208.regretR1_le_of_isMax`
* `Papers.arxiv_2510_16208.regretR2_regretR3_max_le`

## Source correspondence

* `main.tex` (`arXiv:2510.16208v1`): Section
  `\label{sec:regret-analysis}`,
  Proposition 5, and Proposition 6.
* `supplement.tex` (`arXiv:2510.16208v1`): Section 3
  (lines 676–938), Lemma 3, and Proposition 8.

## Formalization Notes

* In `main.tex` `\label{prop:regret-b-c}` and `supplement.tex` line 839, the sum of Frobenius
  norms of the `L` lag blocks of `G - Ĝ` is stated as `‖G - Ĝ‖_F ≤ ε` rather than the sharp
  Cauchy–Schwarz bound `√L ‖G - Ĝ‖_F ≤ √L ε`; `regretR2_regretR3_max_le` formalizes the repaired
  bound with `Real.sqrt L * ε` and `1 ≤ L`.
-/

public section

open Filter Finset Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2510_16208

/-! ### 1. Hypercube Bilinear and Quadratic Norm Bounds (`lem:frob`) -/

/-- Rectangular bilinear form bound `xᵀ M y ≤ √(|ι| |κ|) ‖M‖_F` when `‖x‖_∞ ≤ 1` and
`‖y‖_∞ ≤ 1`. -/
theorem dotProduct_mulVec_le_sqrt_mul_matrixFrobNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) {x : ι → ℝ} {y : κ → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1) :
    dotProduct x (M.mulVec y) ≤
      Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) * M.matrixFrobNorm := by
  have hsum : dotProduct x (M.mulVec y) ≤ ∑ ij : ι × κ, |M ij.1 ij.2| := by
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    calc
      |x i| * (|M i j| * |y j|) ≤ 1 * (|M i j| * 1) :=
        mul_le_mul (hx i) (mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _))
          (by positivity) zero_le_one
      _ = |M i j| := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × κ))
    (fun _ ↦ (1 : ℝ)) (fun ij ↦ |M ij.1 ij.2|)
  have hsq : (∑ ij : ι × κ, |M ij.1 ij.2|) ^ 2 ≤
      ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) * M.matrixFrobNorm ^ 2 := by
    have h3 : (∑ ij : ι × κ, M ij.1 ij.2 ^ 2) = M.matrixFrobNorm ^ 2 := by
      rw [Matrix.matrixFrobNorm_sq, Fintype.sum_prod_type]
      simp [Real.norm_eq_abs]
    simpa [h3] using hcs
  have hle := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Matrix.matrixFrobNorm_nonneg M)] at hle
  exact hsum.trans hle

private lemma norm_toLp_le_sqrt_card {α : Type*} [Fintype α] (v : α → ℝ) (hv : ∀ a, |v a| ≤ 1) :
    ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (Fintype.card α : ℝ) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.norm_sq_eq]
  calc
    ∑ a : α, ‖(WithLp.toLp 2 v) a‖ ^ 2 ≤ ∑ _a : α, (1 : ℝ) := Finset.sum_le_sum fun a _ ↦ by
      simpa [Real.norm_eq_abs, sq_abs] using show |v a| ^ 2 ≤ 1 by
        nlinarith [hv a, abs_nonneg (v a)]
    _ = (Fintype.card α : ℝ) := by simp

/-- Rectangular bilinear form bound `xᵀ M y ≤ √(|ι| |κ|) ‖M‖` when `‖x‖_∞ ≤ 1` and
`‖y‖_∞ ≤ 1`. -/
theorem dotProduct_mulVec_le_sqrt_mul_opNorm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) {x : ι → ℝ} {y : κ → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1) :
    dotProduct x (M.mulVec y) ≤
      Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) * ‖M‖ := by
  let xL : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  let yL : EuclideanSpace ℝ κ := WithLp.toLp 2 y
  have hinner : dotProduct x (M.mulVec y) =
      inner ℝ ((EuclideanSpace.equiv ι ℝ).symm (M.mulVec y)) xL := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [xL]
  rw [hinner]
  calc
    inner ℝ ((EuclideanSpace.equiv ι ℝ).symm (M.mulVec y)) xL
      ≤ ‖(EuclideanSpace.equiv ι ℝ).symm (M.mulVec y)‖ * ‖xL‖ := real_inner_le_norm _ _
    _ ≤ (‖M‖ * ‖yL‖) * ‖xL‖ := by
        gcongr
        simpa [yL] using M.l2_opNorm_mulVec yL
    _ ≤ (‖M‖ * Real.sqrt (Fintype.card κ : ℝ)) * Real.sqrt (Fintype.card ι : ℝ) := by
        gcongr
        · exact norm_toLp_le_sqrt_card y hy
        · exact norm_toLp_le_sqrt_card x hx
    _ = Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) * ‖M‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]
        ring

/-- Square hypercube Frobenius bound `xᵀ M x ≤ |ι| ‖M‖_F`. -/
theorem quadForm_le_card_mul_matrixFrobNorm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    {x : ι → ℝ} (hx : x ∈ hypercubeSet ι) :
    quadForm M x ≤ (Fintype.card ι : ℝ) * M.matrixFrobNorm := by
  have hx_abs : ∀ i : ι, |x i| ≤ 1 := fun i ↦ abs_le.mpr ((mem_hypercubeSet_iff.mp hx) i)
  simpa [quadForm_def, Real.sqrt_mul_self (Nat.cast_nonneg _)] using
    dotProduct_mulVec_le_sqrt_mul_matrixFrobNorm M hx_abs hx_abs

/-- Square hypercube operator-norm bound `xᵀ M x ≤ |ι| ‖M‖`. -/
theorem quadForm_le_card_mul_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    {x : ι → ℝ} (hx : x ∈ hypercubeSet ι) :
    quadForm M x ≤ (Fintype.card ι : ℝ) * ‖M‖ := by
  have hx_abs : ∀ i : ι, |x i| ≤ 1 := fun i ↦ abs_le.mpr ((mem_hypercubeSet_iff.mp hx) i)
  simpa [quadForm_def, Real.sqrt_mul_self (Nat.cast_nonneg _)] using
    dotProduct_mulVec_le_sqrt_mul_opNorm M hx_abs hx_abs

/-! ### 2. Block-Splitting Quadratic Form Upper Bound (`prop:upperbound`) -/

/-- The `(i, j)`-th `p × p` block submatrix of a `(N p) × (N p)` block matrix `A`. -/
def matrixBlock {N p : ℕ} (A : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ) (i j : Fin N) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun a b ↦ A (i, a) (j, b)

theorem matrixBlock_def {N p : ℕ} (A : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ) (i j : Fin N) :
    matrixBlock A i j = Matrix.of fun a b ↦ A (i, a) (j, b) := by rfl

@[simp]
theorem matrixBlock_apply {N p : ℕ} (A : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ) (i j : Fin N)
    (a b : Fin p) : matrixBlock A i j a b = A (i, a) (j, b) := by rfl

/-- Block-splitting hypercube quadratic form bound. -/
theorem quadForm_le_block_split {N p : ℕ} (A : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ)
    (I : Finset (Fin N × Fin N)) {x : Fin N × Fin p → ℝ}
    (hx : x ∈ hypercubeSet (Fin N × Fin p)) :
    quadForm A x ≤
      (p : ℝ) * (∑ ij ∈ I, ‖matrixBlock A ij.1 ij.2‖ +
        ∑ ij ∈ Iᶜ, (matrixBlock A ij.1 ij.2).matrixFrobNorm) := by
  have hx_blk : ∀ (i : Fin N) (a : Fin p), |x (i, a)| ≤ 1 :=
    fun i a ↦ abs_le.mpr ((mem_hypercubeSet_iff.mp hx) (i, a))
  let f : Fin N × Fin N → ℝ := fun ij ↦
    dotProduct (fun a ↦ x (ij.1, a)) ((matrixBlock A ij.1 ij.2).mulVec fun b ↦ x (ij.2, b))
  have hsplit : quadForm A x = ∑ ij : Fin N × Fin N, f ij := by
    rw [quadForm_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, dotProduct, Matrix.mulVec, matrixBlock_apply, Finset.mul_sum, mul_assoc]
  have hI : ∑ ij ∈ I, f ij ≤ ∑ ij ∈ I, (p : ℝ) * ‖matrixBlock A ij.1 ij.2‖ :=
    Finset.sum_le_sum fun ij _ ↦ by
      simpa [f, Real.sqrt_mul_self (Nat.cast_nonneg p)] using
        dotProduct_mulVec_le_sqrt_mul_opNorm (matrixBlock A ij.1 ij.2)
          (hx_blk ij.1) (hx_blk ij.2)
  have hIc : ∑ ij ∈ Iᶜ, f ij ≤ ∑ ij ∈ Iᶜ, (p : ℝ) * (matrixBlock A ij.1 ij.2).matrixFrobNorm :=
    Finset.sum_le_sum fun ij _ ↦ by
      simpa [f, Real.sqrt_mul_self (Nat.cast_nonneg p)] using
        dotProduct_mulVec_le_sqrt_mul_matrixFrobNorm (matrixBlock A ij.1 ij.2)
          (hx_blk ij.1) (hx_blk ij.2)
  rw [hsplit, ← Finset.sum_add_sum_compl I]
  calc
    (∑ ij ∈ I, f ij) + ∑ ij ∈ Iᶜ, f ij
      ≤ (∑ ij ∈ I, (p : ℝ) * ‖matrixBlock A ij.1 ij.2‖) +
          (∑ ij ∈ Iᶜ, (p : ℝ) * (matrixBlock A ij.1 ij.2).matrixFrobNorm) := add_le_add hI hIc
    _ = (p : ℝ) * (∑ ij ∈ I, ‖matrixBlock A ij.1 ij.2‖ +
          ∑ ij ∈ Iᶜ, (matrixBlock A ij.1 ij.2).matrixFrobNorm) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]

/-- Hypercube supremum version of the block-splitting bound. -/
theorem sSup_quadForm_hypercubeSet_le_block_split {N p : ℕ}
    (A : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ) (I : Finset (Fin N × Fin N)) :
    sSup (quadForm A '' hypercubeSet (Fin N × Fin p)) ≤
      (p : ℝ) * (∑ ij ∈ I, ‖matrixBlock A ij.1 ij.2‖ +
        ∑ ij ∈ Iᶜ, (matrixBlock A ij.1 ij.2).matrixFrobNorm) := by
  refine csSup_le ((hypercubeSet_nonempty (Fin N × Fin p)).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact quadForm_le_block_split A I hx

/-! ### 3. Regret Decomposition -/

/-- Exact telescoping regret decomposition `R_T(π) = (1 / 2) (R_{1,T} + R_{2,T} + R_{3,T})`. -/
theorem openLoopRegret_eq_half_sum_regretR {n p L : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Ghat : Matrix (Fin p) (Fin L × Fin p) ℝ) (T H : ℕ)
    (uStar : Fin (T + 1) × Fin p → ℝ) (uTilde uPi : Fin (T - H) × Fin p → ℝ) :
    openLoopRegret A B C T H uStar uPi =
      (1 / 2 : ℝ) *
        (regretR1 A B C T H uStar uTilde + regretR2 A B C Ghat T H uTilde uPi +
          regretR3 A B C Ghat T H uPi) := by
  rw [openLoopRegret_def, regretR1_def, regretR2_def, regretR3_def, quadForm_sub_left]
  ring

/-! ### 4. Shared Operator-Norm and Geometric-Series Helpers -/

private lemma norm_markovBlock_zero_le {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    ‖markovBlock A B C 0‖ ≤ ‖B‖ * ‖C‖ := by
  rw [markovBlock_zero]
  exact (Matrix.l2_opNorm_mul C B).trans_eq (mul_comm _ _)

private lemma norm_markovBlock_le {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) {ρ : ℝ}
    (hρ : realSpectralRadius A < ρ) {k : ℕ} (hk : 1 ≤ k) :
    ‖markovBlock A B C k‖ ≤ ‖B‖ * ‖C‖ * (phiGelfand A ρ * ρ ^ k) := by
  rw [markovBlock_def]
  calc
    ‖C * (A ^ k) * B‖ ≤ ‖C * (A ^ k)‖ * ‖B‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖C‖ * ‖A ^ k‖) * ‖B‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (‖C‖ * (phiGelfand A ρ * ρ ^ k)) * ‖B‖ := by
        gcongr
        exact norm_pow_le_phiGelfand_mul_pow hρ hk
    _ = ‖B‖ * ‖C‖ * (phiGelfand A ρ * ρ ^ k) := by ring

private lemma mul_le_sq_max_norm {n p : ℕ} (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : ‖B‖ * ‖C‖ ≤ (max ‖B‖ ‖C‖) ^ 2 := by
  rw [sq]
  exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _)
    (le_max_of_le_left (norm_nonneg _))

private lemma sum_Ico_pow_le_div_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (L m : ℕ) :
    ∑ k ∈ Finset.Ico L m, ρ ^ k ≤ ρ ^ L / (1 - ρ) := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  by_cases hLm : L ≤ m
  · have hsum_range : ∀ r : ℕ, ∑ i ∈ Finset.range r, ρ ^ i ≤ 1 / (1 - ρ) := fun r ↦ by
      have hgeom := geom_sum_mul ρ r
      have hmul : (∑ i ∈ Finset.range r, ρ ^ i) * (1 - ρ) = 1 - ρ ^ r := by linarith
      rw [le_div_iff₀ h1m, hmul]
      linarith [pow_nonneg hρ0 r]
    have hshift : ∑ k ∈ Finset.Ico L m, ρ ^ k = ρ ^ L * ∑ i ∈ Finset.range (m - L), ρ ^ i := by
      rw [Finset.mul_sum]
      refine (Finset.sum_bij (fun i _ ↦ L + i)
        (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - L, by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega,
          by rw [Finset.mem_Ico] at hk; omega⟩)
        (fun i _ ↦ by rw [pow_add])).symm
    calc
      ∑ k ∈ Finset.Ico L m, ρ ^ k = ρ ^ L * ∑ i ∈ Finset.range (m - L), ρ ^ i := hshift
      _ ≤ ρ ^ L * (1 / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left (hsum_range (m - L)) (pow_nonneg hρ0 L)
      _ = ρ ^ L / (1 - ρ) := by ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (pow_nonneg hρ0 L) h1m.le

/-! ### 5. Horizon-Truncation Regret Bound `R_{1,T}` (Proposition 5) -/

private def padBlockToeplitzM {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N₁ N₂ : ℕ) :
    Matrix (Fin N₁ × Fin p) (Fin N₁ × Fin p) ℝ :=
  Matrix.of fun ia jb ↦
    if hi : (ia.1 : ℕ) < N₂ then
      if hj : (jb.1 : ℕ) < N₂ then
        blockToeplitzM A B C N₂ (⟨ia.1, hi⟩, ia.2) (⟨jb.1, hj⟩, jb.2)
      else 0
    else 0

private lemma quadForm_padBlockToeplitzM_eq {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) {N₁ N₂ : ℕ}
    (hN : N₂ ≤ N₁) (u : Fin N₁ × Fin p → ℝ) :
    quadForm (padBlockToeplitzM A B C N₁ N₂) u =
      quadForm (blockToeplitzM A B C N₂)
        (fun ia ↦ u (⟨ia.1.1, lt_of_lt_of_le ia.1.2 hN⟩, ia.2)) := by
  let S : Finset (Fin N₁ × Fin p) := Finset.univ.filter fun ia ↦ (ia.1 : ℕ) < N₂
  have hzero1 : ∀ ia ∉ S, ∑ jb : Fin N₁ × Fin p,
      u ia * padBlockToeplitzM A B C N₁ N₂ ia jb * u jb = 0 := fun ia hia ↦ by
    have hnot : ¬ (ia.1 : ℕ) < N₂ :=
      fun hlt ↦ hia (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    exact Finset.sum_eq_zero fun jb _ ↦ by simp [padBlockToeplitzM, hnot]
  have hzero2 : ∀ ia ∈ S, ∀ jb ∉ S,
      u ia * padBlockToeplitzM A B C N₁ N₂ ia jb * u jb = 0 := fun _ _ jb hjb ↦ by
    have hnot : ¬ (jb.1 : ℕ) < N₂ :=
      fun hlt ↦ hjb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    simp [padBlockToeplitzM, hnot]
  rw [quadForm_eq_sum, quadForm_eq_sum,
    ← Finset.sum_subset (Finset.subset_univ S) (fun ia _ hia ↦ hzero1 ia hia)]
  rw [Finset.sum_congr rfl fun ia hia ↦
    (Finset.sum_subset (Finset.subset_univ S) (fun jb _ hjb ↦ hzero2 ia hia jb hjb)).symm]
  refine (Finset.sum_bij (fun ia _ ↦ (⟨ia.1.1, lt_of_lt_of_le ia.1.2 hN⟩, ia.2))
    (fun ia _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ia.1.2⟩)
    (fun a _ b _ h ↦ by
      cases a; cases b; simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) h.2)
    (fun ia hia ↦ ⟨(⟨ia.1.1, (Finset.mem_filter.mp hia).2⟩, ia.2), Finset.mem_univ _, rfl⟩)
    fun ia _ ↦ ?_).symm
  refine Finset.sum_bij (fun jb _ ↦ (⟨jb.1.1, lt_of_lt_of_le jb.1.2 hN⟩, jb.2))
    (fun jb _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, jb.1.2⟩)
    (fun a _ b _ h ↦ by
      cases a; cases b; simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) h.2)
    (fun jb hjb ↦ ⟨(⟨jb.1.1, (Finset.mem_filter.mp hjb).2⟩, jb.2), Finset.mem_univ _, rfl⟩)
    fun jb _ ↦ ?_
  dsimp only [padBlockToeplitzM, Matrix.of_apply]
  simp only [ia.1.2, jb.1.2, ↓reduceDIte]

private lemma matrixBlock_sub_padBlockToeplitzM {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (T H : ℕ)
    (i j : Fin (T + 1)) :
    matrixBlock (blockToeplitzM A B C (T + 1) - padBlockToeplitzM A B C (T + 1) (T - H)) i j =
      if (i : ℕ) < (j : ℕ) ∧ T - H ≤ (j : ℕ) then
        markovBlock A B C ((j : ℕ) - (i : ℕ) - 1)
      else 0 := by
  ext a b
  simp only [matrixBlock_apply, Matrix.sub_apply, blockToeplitzM_apply, padBlockToeplitzM,
    Matrix.of_apply]
  by_cases hij : (i : ℕ) < (j : ℕ)
  · by_cases hj : T - H ≤ (j : ℕ)
    · simp [hij, hj, not_lt.mpr hj]
    · have hj_lt : (j : ℕ) < T - H := lt_of_not_ge hj
      simp [hij, hj, hj_lt, hij.trans hj_lt]
  · by_cases hi_lt : (i : ℕ) < T - H <;> by_cases hj_lt : (j : ℕ) < T - H <;>
      simp [hij, hi_lt, hj_lt]

/-- Proposition 5: linear-in-`H` horizon-truncation bound for
`R_{1,T}`. -/
theorem regretR1_le_of_isMax {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (T H : ℕ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (realSpectralRadius A) 1)
    {uStar : Fin (T + 1) × Fin p → ℝ} (huStar : uStar ∈ hypercubeSet (Fin (T + 1) × Fin p))
    {uTilde : Fin (T - H) × Fin p → ℝ} (huTilde : uTilde ∈ vertexSet (Fin (T - H) × Fin p))
    (huTilde_max : ∀ v ∈ vertexSet (Fin (T - H) × Fin p),
      quadForm (symmToeplitzS A B C (T - H)) v ≤
        quadForm (symmToeplitzS A B C (T - H)) uTilde) :
    regretR1 A B C T H uStar uTilde ≤
      2 * (p : ℝ) * (max ‖B‖ ‖C‖) ^ 2 *
        ((1 + phiGelfand A ρ * ρ / (1 - ρ)) * (H : ℝ) +
          (phiGelfand A ρ * ρ / (1 - ρ) ^ 2 + 1)) := by
  have hρ_pos : 0 < ρ := (realSpectralRadius_nonneg A).trans_lt hρ.1
  have hρ_nonneg : 0 ≤ ρ := hρ_pos.le
  have hρ1 : ρ < 1 := hρ.2
  have h1m_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hφ_nonneg : 0 ≤ phiGelfand A ρ := (bddAbove_phiGelfand_set hρ.1).2
  have hSub_le : T - H ≤ T + 1 := by omega
  let Mtil := padBlockToeplitzM A B C (T + 1) (T - H)
  let vStar : Fin (T - H) × Fin p → ℝ :=
    fun ia ↦ uStar (⟨ia.1.1, lt_of_lt_of_le ia.1.2 hSub_le⟩, ia.2)
  have hvStar_mem : vStar ∈ hypercubeSet (Fin (T - H) × Fin p) :=
    mem_hypercubeSet_iff.mpr fun ia ↦ (mem_hypercubeSet_iff.mp huStar) _
  have hBdd : BddAbove (quadForm (symmToeplitzS A B C (T - H)) ''
      hypercubeSet (Fin (T - H) × Fin p)) :=
    ⟨(Fintype.card (Fin (T - H) × Fin p) : ℝ) * ‖symmToeplitzS A B C (T - H)‖,
      by rintro _ ⟨x, hx, rfl⟩; exact quadForm_le_card_mul_opNorm _ hx⟩
  have hV_eq : sSup (quadForm (symmToeplitzS A B C (T - H)) '' vertexSet (Fin (T - H) × Fin p)) =
      quadForm (symmToeplitzS A B C (T - H)) uTilde :=
    le_antisymm
      (csSup_le ⟨_, ⟨uTilde, huTilde, rfl⟩⟩ (by rintro _ ⟨v, hv, rfl⟩; exact huTilde_max v hv))
      (le_csSup ⟨_, by rintro _ ⟨v, hv, rfl⟩; exact huTilde_max v hv⟩ ⟨uTilde, huTilde, rfl⟩)
  have hpad_le_uTilde : quadForm (Mtil + Mtilᵀ) uStar ≤
      quadForm (symmToeplitzS A B C (T - H)) uTilde := by
    calc
      quadForm (Mtil + Mtilᵀ) uStar = 2 * quadForm Mtil uStar := by
        rw [quadForm_add_left, quadForm_transpose]; ring
      _ = 2 * quadForm (blockToeplitzM A B C (T - H)) vStar := by
        rw [quadForm_padBlockToeplitzM_eq A B C hSub_le uStar]
      _ = quadForm (symmToeplitzS A B C (T - H)) vStar := by
        rw [symmToeplitzS_def, quadForm_add_left, quadForm_transpose]; ring
      _ ≤ sSup (quadForm (symmToeplitzS A B C (T - H)) ''
            hypercubeSet (Fin (T - H) × Fin p)) := le_csSup hBdd ⟨vStar, hvStar_mem, rfl⟩
      _ = quadForm (symmToeplitzS A B C (T - H)) uTilde := by
        rw [sSup_symmToeplitzS_hypercubeSet_eq_vertexSet, hV_eq]
  have hR1_le : regretR1 A B C T H uStar uTilde ≤
      2 * quadForm (blockToeplitzM A B C (T + 1) - Mtil) uStar := by
    rw [regretR1_def]
    calc
      quadForm (symmToeplitzS A B C (T + 1)) uStar -
          quadForm (symmToeplitzS A B C (T - H)) uTilde
        ≤ quadForm (symmToeplitzS A B C (T + 1)) uStar - quadForm (Mtil + Mtilᵀ) uStar :=
          sub_le_sub_left hpad_le_uTilde _
      _ = 2 * quadForm (blockToeplitzM A B C (T + 1) - Mtil) uStar := by
          rw [symmToeplitzS_def, quadForm_add_left, quadForm_transpose, quadForm_add_left,
            quadForm_transpose, quadForm_sub_left]
          ring
  let D := blockToeplitzM A B C (T + 1) - Mtil
  have hblock_le := quadForm_le_block_split D Finset.univ huStar
  simp only [Finset.compl_univ, Finset.sum_empty, add_zero] at hblock_le
  let J : Finset (Fin (T + 1)) :=
    Finset.univ.filter fun j : Fin (T + 1) ↦ max 1 (T - H) ≤ (j : ℕ)
  have h1_nonneg : 0 ≤ 1 + phiGelfand A ρ * ρ / (1 - ρ) :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg hφ_nonneg hρ_nonneg) h1m_pos.le)
  have hcol_nonneg : 0 ≤ ‖B‖ * ‖C‖ * (1 + phiGelfand A ρ * ρ / (1 - ρ)) :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1_nonneg
  have hcol_le : ∀ j : Fin (T + 1),
      (∑ i : Fin (T + 1), ‖matrixBlock D i j‖) ≤
        if j ∈ J then ‖B‖ * ‖C‖ * (1 + phiGelfand A ρ * ρ / (1 - ρ)) else 0 := fun j ↦ by
    by_cases hj : j ∈ J
    · simp only [hj, ↓reduceIte]
      have hj_ge : 1 ≤ (j : ℕ) ∧ T - H ≤ (j : ℕ) :=
        max_le_iff.mp (Finset.mem_filter.mp hj).2
      have hj_lt : (j : ℕ) < T + 1 := j.2
      have hrewrite : (∑ i : Fin (T + 1), ‖matrixBlock D i j‖) =
          ∑ k ∈ Finset.range (j : ℕ), ‖markovBlock A B C k‖ := by
        have hzero : ∀ i : Fin (T + 1), ¬ (i : ℕ) < (j : ℕ) → ‖matrixBlock D i j‖ = 0 := by
          intro i hi; rw [matrixBlock_sub_padBlockToeplitzM]; simp [hi]
        rw [← Finset.sum_filter_of_ne (p := fun i : Fin (T + 1) ↦ (i : ℕ) < (j : ℕ))
          (fun i _ hne ↦ by_contra fun hnot ↦ hne (hzero i hnot))]
        refine Finset.sum_bij (fun i _ ↦ (j : ℕ) - (i : ℕ) - 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_range]; omega
        · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_filter] at hi₁ hi₂; exact Fin.ext (by omega)
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨⟨(j : ℕ) - 1 - k, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
        · intro i hi; rw [Finset.mem_filter] at hi; rw [matrixBlock_sub_padBlockToeplitzM]
          simp [hi.2, hj_ge.2]
      rw [hrewrite, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hj_ge.1]
      have htail : ∑ k ∈ Finset.Ico 1 (j : ℕ), ‖markovBlock A B C k‖ ≤
          ‖B‖ * ‖C‖ * (phiGelfand A ρ * ρ / (1 - ρ)) := by
        calc
          ∑ k ∈ Finset.Ico 1 (j : ℕ), ‖markovBlock A B C k‖
            ≤ ∑ k ∈ Finset.Ico 1 (j : ℕ), ‖B‖ * ‖C‖ * (phiGelfand A ρ * ρ ^ k) :=
              Finset.sum_le_sum fun k hk ↦ norm_markovBlock_le B C hρ.1 (Finset.mem_Ico.mp hk).1
          _ = ‖B‖ * ‖C‖ * phiGelfand A ρ * ∑ k ∈ Finset.Ico 1 (j : ℕ), ρ ^ k := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ ‖B‖ * ‖C‖ * phiGelfand A ρ * (ρ ^ 1 / (1 - ρ)) :=
              mul_le_mul_of_nonneg_left (sum_Ico_pow_le_div_one_sub hρ_nonneg hρ1 1 j)
                (by positivity)
          _ = ‖B‖ * ‖C‖ * (phiGelfand A ρ * ρ / (1 - ρ)) := by rw [pow_one]; ring
      linarith [norm_markovBlock_zero_le A B C]
    · simp only [hj, ↓reduceIte]
      have hmem : ¬ max 1 (T - H) ≤ (j : ℕ) :=
        fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hnot : (j : ℕ) = 0 ∨ (j : ℕ) < T - H := by omega
      refine le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_)
      rw [matrixBlock_sub_padBlockToeplitzM]
      rcases hnot with hj0 | hj_lt
      · simp [hj0]
      · simp [not_le.mpr hj_lt]
  have hJ_card : J.card ≤ H + 1 := by
    have hinj : J.card ≤ (Finset.Ico (max 1 (T - H)) (T + 1)).card := by
      refine Finset.card_le_card_of_injOn Fin.val (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
    rw [Nat.card_Ico] at hinj
    omega
  have hsum_all : ∑ ij : Fin (T + 1) × Fin (T + 1), ‖matrixBlock D ij.1 ij.2‖ ≤
      ((H : ℝ) + 1) * (‖B‖ * ‖C‖ * (1 + phiGelfand A ρ * ρ / (1 - ρ))) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc
      ∑ j : Fin (T + 1), ∑ i : Fin (T + 1), ‖matrixBlock D i j‖
        ≤ ∑ j : Fin (T + 1),
            if j ∈ J then ‖B‖ * ‖C‖ * (1 + phiGelfand A ρ * ρ / (1 - ρ)) else 0 :=
          Finset.sum_le_sum fun j _ ↦ hcol_le j
      _ = (J.card : ℝ) * (‖B‖ * ‖C‖ * (1 + phiGelfand A ρ * ρ / (1 - ρ))) := by
          rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter,
            Finset.univ_inter, nsmul_eq_mul]
      _ ≤ ((H : ℝ) + 1) * (‖B‖ * ‖C‖ * (1 + phiGelfand A ρ * ρ / (1 - ρ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hJ_card) hcol_nonneg
  have htail_le : phiGelfand A ρ * ρ / (1 - ρ) ≤ phiGelfand A ρ * ρ / (1 - ρ) ^ 2 :=
    div_le_div_of_nonneg_left (mul_nonneg hφ_nonneg hρ_nonneg) (pow_pos h1m_pos 2)
      (by nlinarith)
  have hnorm_le : ‖B‖ * ‖C‖ * (((H : ℝ) + 1) * (1 + phiGelfand A ρ * ρ / (1 - ρ))) ≤
      (max ‖B‖ ‖C‖) ^ 2 * ((1 + phiGelfand A ρ * ρ / (1 - ρ)) * (H : ℝ) +
        (phiGelfand A ρ * ρ / (1 - ρ) ^ 2 + 1)) := by
    calc
      ‖B‖ * ‖C‖ * (((H : ℝ) + 1) * (1 + phiGelfand A ρ * ρ / (1 - ρ)))
        ≤ (max ‖B‖ ‖C‖) ^ 2 * (((H : ℝ) + 1) * (1 + phiGelfand A ρ * ρ / (1 - ρ))) :=
          mul_le_mul_of_nonneg_right (mul_le_sq_max_norm B C)
            (mul_nonneg (by positivity) h1_nonneg)
      _ ≤ (max ‖B‖ ‖C‖) ^ 2 * ((1 + phiGelfand A ρ * ρ / (1 - ρ)) * (H : ℝ) +
            (phiGelfand A ρ * ρ / (1 - ρ) ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  calc
    regretR1 A B C T H uStar uTilde ≤ 2 * quadForm D uStar := hR1_le
    _ ≤ 2 * ((p : ℝ) * ∑ ij : Fin (T + 1) × Fin (T + 1), ‖matrixBlock D ij.1 ij.2‖) :=
        mul_le_mul_of_nonneg_left hblock_le (by norm_num)
    _ ≤ 2 * ((p : ℝ) * (((H : ℝ) + 1) * (‖B‖ * ‖C‖ * (1 + phiGelfand A ρ * ρ / (1 - ρ))))) := by
        gcongr
    _ = 2 * (p : ℝ) * (‖B‖ * ‖C‖ * (((H : ℝ) + 1) * (1 + phiGelfand A ρ * ρ / (1 - ρ)))) := by
        ring
    _ ≤ 2 * (p : ℝ) * (max ‖B‖ ‖C‖) ^ 2 *
          ((1 + phiGelfand A ρ * ρ / (1 - ρ)) * (H : ℝ) +
            (phiGelfand A ρ * ρ / (1 - ρ) ^ 2 + 1)) := by
        rw [mul_assoc (2 * (p : ℝ))]
        exact mul_le_mul_of_nonneg_left hnorm_le (by positivity)

/-! ### 6. Repaired Commit-Phase Regret Bound for `R_{2,T}` and `R_{3,T}` (Proposition 6) -/

private lemma matrixBlock_toeplitz_sub_eq {n p L N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Ghat : Matrix (Fin p) (Fin L × Fin p) ℝ) (i j : Fin N) :
    matrixBlock (blockToeplitzM A B C N - estToeplitzM Ghat N) i j =
      if (i : ℕ) < (j : ℕ) then
        if hlag : (j : ℕ) - (i : ℕ) - 1 < L then
          Matrix.of fun a b ↦
            (markovParamMatrix A B C L - Ghat) a (⟨(j : ℕ) - (i : ℕ) - 1, hlag⟩, b)
        else markovBlock A B C ((j : ℕ) - (i : ℕ) - 1)
      else 0 := by
  ext a b
  simp only [matrixBlock_apply, Matrix.sub_apply, blockToeplitzM_apply, estToeplitzM_apply]
  split_ifs with hij hlag <;> simp [markovParamMatrix_apply]

private lemma sum_lag_frobNorm_le {p L : ℕ} (E : Matrix (Fin p) (Fin L × Fin p) ℝ) :
    (∑ k : Fin L, (Matrix.of fun a b : Fin p ↦ E a (k, b)).matrixFrobNorm) ≤
      Real.sqrt (L : ℝ) * E.matrixFrobNorm := by
  let f : Fin L → ℝ := fun k ↦ (Matrix.of fun a b : Fin p ↦ E a (k, b)).matrixFrobNorm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L)) (fun _ ↦ (1 : ℝ)) f
  have h3 : (∑ k : Fin L, f k ^ 2) = E.matrixFrobNorm ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [f, Matrix.matrixFrobNorm_sq]
  have hsq : (∑ k : Fin L, f k) ^ 2 ≤ (L : ℝ) * E.matrixFrobNorm ^ 2 := by
    simpa [h3] using hcs
  have hle := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Matrix.matrixFrobNorm_nonneg E)] at hle
  exact hle

/-- Repaired Proposition 6: bound on `max R_{2,T} R_{3,T}` including
the mathematically necessary `√L` Cauchy–Schwarz lag factor (`1 ≤ L`). -/
theorem regretR2_regretR3_max_le {n p L T H : ℕ} (hHT : H ≤ T) (hL : 1 ≤ L)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Ghat : Matrix (Fin p) (Fin L × Fin p) ℝ)
    {ρ ε : ℝ} (hρ : ρ ∈ Set.Ioo (realSpectralRadius A) 1)
    (hε : (markovParamMatrix A B C L - Ghat).matrixFrobNorm ≤ ε)
    {uTilde : Fin (T - H) × Fin p → ℝ} (huTilde : uTilde ∈ vertexSet (Fin (T - H) × Fin p))
    {uPi : Fin (T - H) × Fin p → ℝ} (huPi : uPi ∈ vertexSet (Fin (T - H) × Fin p))
    (huPi_max : ∀ v ∈ vertexSet (Fin (T - H) × Fin p),
      quadForm (estSymmToeplitzS Ghat (T - H)) v ≤
        quadForm (estSymmToeplitzS Ghat (T - H)) uPi) :
    max (regretR2 A B C Ghat T H uTilde uPi) (regretR3 A B C Ghat T H uPi) ≤
      2 * (p : ℝ) * ((T : ℝ) - (H : ℝ)) *
        (Real.sqrt (L : ℝ) * ε + (max ‖B‖ ‖C‖) ^ 2 * (phiGelfand A ρ * ρ ^ L / (1 - ρ))) := by
  have hρ_pos : 0 < ρ := (realSpectralRadius_nonneg A).trans_lt hρ.1
  have hρ_nonneg : 0 ≤ ρ := hρ_pos.le
  have hρ1 : ρ < 1 := hρ.2
  have hφ_nonneg : 0 ≤ phiGelfand A ρ := (bddAbove_phiGelfand_set hρ.1).2
  let N : ℕ := T - H
  let D : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ := blockToeplitzM A B C N - estToeplitzM Ghat N
  let I : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun ij ↦ (ij.1 : ℕ) < (ij.2 : ℕ) ∧ L ≤ (ij.2 : ℕ) - (ij.1 : ℕ) - 1
  have hI_sum : ∑ ij ∈ I, ‖matrixBlock D ij.1 ij.2‖ ≤
      (N : ℝ) * ((max ‖B‖ ‖C‖) ^ 2 * (phiGelfand A ρ * ρ ^ L / (1 - ρ))) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    calc
      ∑ i : Fin N, ∑ j : Fin N,
          (if (i : ℕ) < (j : ℕ) ∧ L ≤ (j : ℕ) - (i : ℕ) - 1 then ‖matrixBlock D i j‖ else 0)
        ≤ ∑ _i : Fin N, ((max ‖B‖ ‖C‖) ^ 2 * (phiGelfand A ρ * ρ ^ L / (1 - ρ))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hrow : (∑ j : Fin N, if (i : ℕ) < (j : ℕ) ∧ L ≤ (j : ℕ) - (i : ℕ) - 1 then
              ‖matrixBlock D i j‖ else 0) =
              ∑ k ∈ Finset.Ico L (N - 1 - (i : ℕ)), ‖markovBlock A B C k‖ := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun j _ ↦ (j : ℕ) - (i : ℕ) - 1) ?_ ?_ ?_ ?_
            · intro j hj; have hj_lt : (j : ℕ) < N := j.2
              rw [Finset.mem_filter] at hj; rw [Finset.mem_Ico]; omega
            · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_filter] at hj₁ hj₂; exact Fin.ext (by omega)
            · intro k hk; rw [Finset.mem_Ico] at hk
              exact ⟨⟨(i : ℕ) + 1 + k, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
            · intro j hj; rw [Finset.mem_filter] at hj; rw [matrixBlock_toeplitz_sub_eq]
              simp [hj.2.1, not_lt.mpr hj.2.2]
          rw [hrow]
          have hgam : 0 ≤ phiGelfand A ρ * ρ ^ L / (1 - ρ) :=
            div_nonneg (mul_nonneg hφ_nonneg (pow_nonneg hρ_nonneg L)) (sub_pos.mpr hρ1).le
          calc
            ∑ k ∈ Finset.Ico L (N - 1 - (i : ℕ)), ‖markovBlock A B C k‖
              ≤ ∑ k ∈ Finset.Ico L (N - 1 - (i : ℕ)), ‖B‖ * ‖C‖ * (phiGelfand A ρ * ρ ^ k) :=
                Finset.sum_le_sum fun k hk ↦
                  norm_markovBlock_le B C hρ.1 (hL.trans (Finset.mem_Ico.mp hk).1)
            _ = ‖B‖ * ‖C‖ * phiGelfand A ρ * ∑ k ∈ Finset.Ico L (N - 1 - (i : ℕ)), ρ ^ k := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
            _ ≤ ‖B‖ * ‖C‖ * phiGelfand A ρ * (ρ ^ L / (1 - ρ)) :=
                mul_le_mul_of_nonneg_left (sum_Ico_pow_le_div_one_sub hρ_nonneg hρ1 L _)
                  (by positivity)
            _ ≤ (max ‖B‖ ‖C‖) ^ 2 * (phiGelfand A ρ * ρ ^ L / (1 - ρ)) := by
                rw [show ‖B‖ * ‖C‖ * phiGelfand A ρ * (ρ ^ L / (1 - ρ)) =
                  (‖B‖ * ‖C‖) * (phiGelfand A ρ * ρ ^ L / (1 - ρ)) by ring]
                exact mul_le_mul_of_nonneg_right (mul_le_sq_max_norm B C) hgam
      _ = (N : ℝ) * ((max ‖B‖ ‖C‖) ^ 2 * (phiGelfand A ρ * ρ ^ L / (1 - ρ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hIc_sum : ∑ ij ∈ Iᶜ, (matrixBlock D ij.1 ij.2).matrixFrobNorm ≤
      (N : ℝ) * (Real.sqrt (L : ℝ) * ε) := by
    let E := markovParamMatrix A B C L - Ghat
    let lagBlock : Fin L → Matrix (Fin p) (Fin p) ℝ := fun k ↦ Matrix.of fun a b ↦ E a (k, b)
    have hrewrite : ∑ ij ∈ Iᶜ, (matrixBlock D ij.1 ij.2).matrixFrobNorm =
        ∑ i : Fin N, ∑ j : Fin N,
          if (i : ℕ) < (j : ℕ) ∧ (j : ℕ) - (i : ℕ) - 1 < L then
            (matrixBlock D i j).matrixFrobNorm else 0 := by
      rw [Finset.compl_filter, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hlt : (i : ℕ) < (j : ℕ)
      · by_cases hlag : (j : ℕ) - (i : ℕ) - 1 < L
        · simp [hlt, hlag, not_le.mpr hlag]
        · simp [hlt, hlag, le_of_not_gt hlag]
      · have hzero : matrixBlock D i j = 0 := by rw [matrixBlock_toeplitz_sub_eq]; simp [hlt]
        simp [hlt, hzero, Matrix.matrixFrobNorm_zero]
    rw [hrewrite]
    calc
      ∑ i : Fin N, ∑ j : Fin N,
          (if (i : ℕ) < (j : ℕ) ∧ (j : ℕ) - (i : ℕ) - 1 < L then
            (matrixBlock D i j).matrixFrobNorm else 0)
        ≤ ∑ _i : Fin N, (Real.sqrt (L : ℝ) * ε) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← Finset.sum_filter]
          have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦
                (i : ℕ) < (j : ℕ) ∧ (j : ℕ) - (i : ℕ) - 1 < L),
              (matrixBlock D i j).matrixFrobNorm) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ (i : ℕ) + 1 + (k : ℕ) < N),
                (lagBlock k).matrixFrobNorm :=
            Finset.sum_bij
              (fun j hj ↦ ⟨(j : ℕ) - (i : ℕ) - 1, (Finset.mem_filter.mp hj).2.2⟩)
              (fun j hj ↦ by
                have hj_lt : (j : ℕ) < N := j.2
                rw [Finset.mem_filter] at hj ⊢
                exact ⟨Finset.mem_univ _, by dsimp only; omega⟩)
              (fun j₁ hj₁ j₂ hj₂ h ↦ by
                rw [Finset.mem_filter] at hj₁ hj₂
                exact Fin.ext (by have := Fin.mk.inj h; omega))
              (fun k hk ↦ by
                have hk_lt : (k : ℕ) < L := k.2
                rw [Finset.mem_filter] at hk
                exact ⟨⟨(i : ℕ) + 1 + (k : ℕ), hk.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                  Fin.ext (by dsimp; omega)⟩)
              (fun j hj ↦ by
                rw [Finset.mem_filter] at hj; rw [matrixBlock_toeplitz_sub_eq]
                simp only [hj.2.1, hj.2.2, ↓reduceIte, ↓reduceDIte]
                congr 1)
          calc
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦
                  (i : ℕ) < (j : ℕ) ∧ (j : ℕ) - (i : ℕ) - 1 < L),
                (matrixBlock D i j).matrixFrobNorm
              = ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ (i : ℕ) + 1 + (k : ℕ) < N),
                  (lagBlock k).matrixFrobNorm := hbij
            _ ≤ ∑ k : Fin L, (lagBlock k).matrixFrobNorm :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun _ _ _ ↦ Matrix.matrixFrobNorm_nonneg _
            _ ≤ Real.sqrt (L : ℝ) * E.matrixFrobNorm := sum_lag_frobNorm_le E
            _ ≤ Real.sqrt (L : ℝ) * ε := mul_le_mul_of_nonneg_left hε (Real.sqrt_nonneg _)
      _ = (N : ℝ) * (Real.sqrt (L : ℝ) * ε) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hquad_bound : ∀ {D' : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ}
      (hblk : ∀ i j : Fin N,
        ‖matrixBlock D' i j‖ = ‖matrixBlock D i j‖ ∧
          (matrixBlock D' i j).matrixFrobNorm = (matrixBlock D i j).matrixFrobNorm)
      {u : Fin N × Fin p → ℝ}, u ∈ vertexSet (Fin N × Fin p) →
      2 * quadForm D' u ≤ 2 * (p : ℝ) * ((T : ℝ) - (H : ℝ)) *
        (Real.sqrt (L : ℝ) * ε + (max ‖B‖ ‖C‖) ^ 2 * (phiGelfand A ρ * ρ ^ L / (1 - ρ))) := by
    intro D' hblk u hu
    have hsplit := quadForm_le_block_split D' I (vertexSet_subset_hypercubeSet _ hu)
    simp_rw [fun ij : Fin N × Fin N ↦ (hblk ij.1 ij.2).1,
      fun ij : Fin N × Fin N ↦ (hblk ij.1 ij.2).2] at hsplit
    have hNcast : (N : ℝ) = (T : ℝ) - (H : ℝ) := Nat.cast_sub hHT
    calc
      2 * quadForm D' u ≤ 2 * ((p : ℝ) * (∑ ij ∈ I, ‖matrixBlock D ij.1 ij.2‖ +
          ∑ ij ∈ Iᶜ, (matrixBlock D ij.1 ij.2).matrixFrobNorm)) :=
          mul_le_mul_of_nonneg_left hsplit (by norm_num)
      _ ≤ 2 * ((p : ℝ) * ((N : ℝ) * ((max ‖B‖ ‖C‖) ^ 2 * (phiGelfand A ρ * ρ ^ L / (1 - ρ))) +
            (N : ℝ) * (Real.sqrt (L : ℝ) * ε))) := by gcongr
      _ = 2 * (p : ℝ) * ((T : ℝ) - (H : ℝ)) * (Real.sqrt (L : ℝ) * ε +
            (max ‖B‖ ‖C‖) ^ 2 * (phiGelfand A ρ * ρ ^ L / (1 - ρ))) := by rw [hNcast]; ring
  have hR2 : regretR2 A B C Ghat T H uTilde uPi ≤ 2 * (p : ℝ) * ((T : ℝ) - (H : ℝ)) *
      (Real.sqrt (L : ℝ) * ε + (max ‖B‖ ‖C‖) ^ 2 * (phiGelfand A ρ * ρ ^ L / (1 - ρ))) := by
    have hsub_le : regretR2 A B C Ghat T H uTilde uPi ≤ 2 * quadForm D uTilde := by
      rw [regretR2_def]
      calc
        quadForm (symmToeplitzS A B C N) uTilde - quadForm (estSymmToeplitzS Ghat N) uPi
          ≤ quadForm (symmToeplitzS A B C N) uTilde - quadForm (estSymmToeplitzS Ghat N) uTilde :=
            sub_le_sub_left (huPi_max uTilde huTilde) _
        _ = 2 * quadForm D uTilde := by
            rw [symmToeplitzS_def, estSymmToeplitzS_def, quadForm_add_left, quadForm_transpose,
              quadForm_add_left, quadForm_transpose, quadForm_sub_left]
            ring
    exact hsub_le.trans (hquad_bound (fun _ _ ↦ ⟨rfl, rfl⟩) huTilde)
  have hR3 : regretR3 A B C Ghat T H uPi ≤ 2 * (p : ℝ) * ((T : ℝ) - (H : ℝ)) *
      (Real.sqrt (L : ℝ) * ε + (max ‖B‖ ‖C‖) ^ 2 * (phiGelfand A ρ * ρ ^ L / (1 - ρ))) := by
    have hsub_eq : regretR3 A B C Ghat T H uPi = 2 * quadForm (-D) uPi := by
      rw [regretR3_def, estSymmToeplitzS_def, symmToeplitzS_def, quadForm_sub_left,
        quadForm_add_left, quadForm_transpose, quadForm_add_left, quadForm_transpose,
        show (-D) = estToeplitzM Ghat N - blockToeplitzM A B C N by ext; simp [D],
        quadForm_sub_left]
      ring
    have hneg_blk : ∀ i j : Fin N, ‖matrixBlock (-D) i j‖ = ‖matrixBlock D i j‖ ∧
        (matrixBlock (-D) i j).matrixFrobNorm = (matrixBlock D i j).matrixFrobNorm := fun i j ↦ by
      have heq : matrixBlock (-D) i j = -matrixBlock D i j := by ext a b; simp [matrixBlock]
      rw [heq, norm_neg, Matrix.matrixFrobNorm_neg]
      exact ⟨rfl, rfl⟩
    exact hsub_eq.le.trans (hquad_bound hneg_blk huPi)
  exact max_le hR2 hR3

end Papers.arxiv_2510_16208
