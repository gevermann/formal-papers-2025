module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn Linehan, Radu Balan, "CUR Matrix
   Approximation through Convex Optimization for Feature Selection", arXiv:2505.16032v1,
   https://arxiv.org/abs/2505.16032v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16032.CriticalLambda
public import Papers.arxiv_2505_16032.OperatorBounds
public import Papers.arxiv_2505_16032.SurrogateMinimizer
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Convergence and Uniqueness of the CUR Surrogate Functional Iteration

Completes Section 4 of Linehan and Balan (`arXiv:2505.16032v1`) under
standard Lean axioms: Lemma 4.6, global minimizer existence and
fixed-point characterization, Theorem 4.1(a)–(c) and row-selection
counterparts (`main.tex:294, 345`), and a non-degenerate `2 × 2` end-to-end CUR witness.

## Main declarations

* `Papers.arxiv_2505_16032.colObjective_surrogateStep_add_le`,
  `Papers.arxiv_2505_16032.isAsymptoticallyRegularOn_surrogateStep`,
  `Papers.arxiv_2505_16032.isAsymptoticallyRegularOn_rowSurrogateStep`: Lemma 4.6 descent and
  asymptotic regularity.
* `Papers.arxiv_2505_16032.exists_isMinOn_colObjective`,
  `Papers.arxiv_2505_16032.isFixedPt_surrogateStep_of_isMinOn`,
  `Papers.arxiv_2505_16032.exists_isMinOn_rowObjective`,
  `Papers.arxiv_2505_16032.isFixedPt_rowSurrogateStep_of_isMinOn`: minimizers and fixed points.
* `Papers.arxiv_2505_16032.isMinOn_colObjective_of_isFixedPt_surrogateStep`,
  `Papers.arxiv_2505_16032.tendsto_surrogateIterates_of_spectralNorm_lt`,
  `Papers.arxiv_2505_16032.strictConvexOn_colObjective_of_square_fullRank`,
  `Papers.arxiv_2505_16032.existsUnique_isMinOn_colObjective_of_square_fullRank`:
  Theorem 4.1(a)–(c) and row-selection counterparts.
* `Papers.arxiv_2505_16032.cur_end_to_end_diag_fin_two_witness`: `2 × 2` end-to-end witness.

## Source correspondence

* Section 4 (`main.tex:360-373, 479-496, 617-625`) & Section 3.3 (`main.tex:294, 345`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_16032

open Matrix Filter
open scoped Kronecker Matrix.Norms.Frobenius

/-! ### 1. Surrogate Descent and Asymptotic Regularity (Lemma 4.6) -/

section DescentAndAsymptoticRegularity

private theorem frobenius_norm_sandwich_sub_sq_le {p q r s : Type*}
    [Fintype p] [Fintype q] [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq q]
    (A : Matrix p r ℝ) (S Z : Matrix r s ℝ) (B : Matrix s q ℝ) :
    ‖A * S * B - A * Z * B‖ ^ 2 ≤
      Matrix.spectralNorm A ^ 2 * Matrix.spectralNorm B ^ 2 * ‖S - Z‖ ^ 2 := by
  rw [show A * S * B - A * Z * B = A * (S - Z) * B by simp only [Matrix.mul_sub, Matrix.sub_mul]]
  have h1 : ‖A * (S - Z) * B‖ ≤ Matrix.spectralNorm A * Matrix.spectralNorm B * ‖S - Z‖ := by
    have hLR := (Matrix.frobenius_norm_mul_le_spectralNorm_mul A ((S - Z) * B)).trans
      (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul_le_mul_spectralNorm (S - Z) B)
        (Matrix.spectralNorm_nonneg A))
    rw [Matrix.mul_assoc]; linarith
  linarith [pow_le_pow_left₀ (norm_nonneg _) h1 2,
    show (Matrix.spectralNorm A * Matrix.spectralNorm B * ‖S - Z‖) ^ 2 =
      Matrix.spectralNorm A ^ 2 * Matrix.spectralNorm B ^ 2 * ‖S - Z‖ ^ 2 by ring]

private theorem tendsto_zero_of_descent_sq (φ d : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hφ : ∀ k, 0 ≤ φ k) (hd : ∀ k, 0 ≤ d k) (hdesc : ∀ k, φ (k + 1) + c * d k ^ 2 ≤ φ k) :
    Filter.Tendsto d Filter.atTop (nhds 0) := by
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, d k ^ 2 ≤ φ 0 / c := fun N ↦ by
    have htele : c * ∑ k ∈ Finset.range N, d k ^ 2 ≤ φ 0 - φ N := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, mul_add]; linarith [hdesc N]
    exact (le_div_iff₀ hc).mpr (by linarith [hφ N])
  have hsumm := summable_of_sum_range_le (fun k ↦ sq_nonneg (d k)) hsum_le
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsumm.tendsto_atTop_zero
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun k ↦ Real.sqrt_sq (hd k)

/-- Strengthened surrogate descent bound for `surrogateStep` (`0 < μ`, `0 ≤ lamC`). -/
theorem colObjective_surrogateStep_add_two_mul_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (X : Matrix m n ℝ) {μ lamC : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lamC)
    (Z : Matrix n m ℝ) :
    colObjective X lamC (surrogateStep X μ lamC Z) +
        (2 * μ - Matrix.spectralNorm X ^ 4) * ‖surrogateStep X μ lamC Z - Z‖ ^ 2 ≤
      colObjective X lamC Z := by
  let S := surrogateStep X μ lamC Z
  have hge := surrogateObjective_surrogateStep_add_ge X hμ hlam Z (Z - S)
  change surrogateObjective X lamC μ S Z + μ * ‖Z - S‖ ^ 2 ≤
      surrogateObjective X lamC μ (S + (Z - S)) Z at hge
  rw [add_sub_cancel, surrogateObjective_self, surrogateObjective_eq_colObjective_add,
    norm_sub_rev Z S] at hge
  have hsand := frobenius_norm_sandwich_sub_sq_le X S Z X
  linarith [show Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm X ^ 2 * ‖S - Z‖ ^ 2 =
    Matrix.spectralNorm X ^ 4 * ‖S - Z‖ ^ 2 by ring]

/-- Surrogate descent inequality (Lemma 4.6): for `0 < μ` and `0 ≤ lamC`,
`colObjective X lamC (surrogateStep X μ lamC Z) + (μ - ‖X‖_2^4) * ‖T Z - Z‖^2 ≤ J(Z)`. -/
theorem colObjective_surrogateStep_add_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) {μ lamC : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lamC) (Z : Matrix n m ℝ) :
    colObjective X lamC (surrogateStep X μ lamC Z) +
        (μ - Matrix.spectralNorm X ^ 4) * ‖surrogateStep X μ lamC Z - Z‖ ^ 2 ≤
      colObjective X lamC Z := by
  have h2 := colObjective_surrogateStep_add_two_mul_le X hμ hlam Z
  linarith [show 0 ≤ μ * ‖surrogateStep X μ lamC Z - Z‖ ^ 2 by positivity]

/-- Surrogate descent inequality along Algorithm 2 iterates `surrogateIterates X μ lamC W₀`. -/
theorem colObjective_surrogateIterates_add_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (X : Matrix m n ℝ) {μ lamC : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lamC)
    (W₀ : Matrix n m ℝ) (k : ℕ) :
    colObjective X lamC (surrogateIterates X μ lamC W₀ (k + 1)) +
        (μ - Matrix.spectralNorm X ^ 4) *
          ‖surrogateIterates X μ lamC W₀ (k + 1) - surrogateIterates X μ lamC W₀ k‖ ^ 2 ≤
      colObjective X lamC (surrogateIterates X μ lamC W₀ k) := by
  rw [surrogateIterates_succ]; exact colObjective_surrogateStep_add_le X hμ hlam _

/-- Strengthened descent inequality with `2 * μ - ‖X‖_2^4` along `surrogateIterates`. -/
theorem colObjective_surrogateIterates_add_two_mul_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (X : Matrix m n ℝ) {μ lamC : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lamC)
    (W₀ : Matrix n m ℝ) (k : ℕ) :
    colObjective X lamC (surrogateIterates X μ lamC W₀ (k + 1)) +
        (2 * μ - Matrix.spectralNorm X ^ 4) *
          ‖surrogateIterates X μ lamC W₀ (k + 1) - surrogateIterates X μ lamC W₀ k‖ ^ 2 ≤
      colObjective X lamC (surrogateIterates X μ lamC W₀ k) := by
  rw [surrogateIterates_succ]; exact colObjective_surrogateStep_add_two_mul_le X hμ hlam _

/-- Lemma 4.6: when `0 ≤ lamC` and
`Matrix.spectralNorm X ^ 4 < μ`, `surrogateStep X μ lamC` is asymptotically regular on
`Set.univ`. -/
theorem isAsymptoticallyRegularOn_surrogateStep {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (X : Matrix m n ℝ) {μ lamC : ℝ} (hlam : 0 ≤ lamC)
    (hbound : Matrix.spectralNorm X ^ 4 < μ) :
    IsAsymptoticallyRegularOn Set.univ (surrogateStep X μ lamC) := by
  have hμ : 0 < μ := (by positivity : 0 ≤ Matrix.spectralNorm X ^ 4).trans_lt hbound
  intro W₀ _; simp_rw [← surrogateIterates_def]
  exact tendsto_zero_of_descent_sq
    (fun k ↦ colObjective X lamC (surrogateIterates X μ lamC W₀ k))
    (fun k ↦ ‖surrogateIterates X μ lamC W₀ (k + 1) - surrogateIterates X μ lamC W₀ k‖)
    (sub_pos.mpr hbound) (fun k ↦ colObjective_nonneg X hlam _) (fun k ↦ norm_nonneg _)
    (colObjective_surrogateIterates_add_le X hμ hlam W₀)

/-- Strengthened surrogate descent bound for `rowSurrogateStep`. -/
theorem rowObjective_rowSurrogateStep_add_two_mul_le {m n c : Type*}
    [Fintype m] [Fintype n] [Fintype c] [DecidableEq n] [DecidableEq c]
    (X : Matrix m n ℝ) (C : Matrix m c ℝ) {μ_R lamR : ℝ} (hμ : 0 < μ_R) (hlam : 0 ≤ lamR)
    (Z : Matrix c m ℝ) :
    rowObjective X C lamR (rowSurrogateStep X C μ_R lamR Z) +
        (2 * μ_R - Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2) *
          ‖rowSurrogateStep X C μ_R lamR Z - Z‖ ^ 2 ≤
      rowObjective X C lamR Z := by
  let S := rowSurrogateStep X C μ_R lamR Z
  have hge := rowSurrogateObjective_rowSurrogateStep_add_ge X C hμ hlam Z (Z - S)
  change rowSurrogateObjective X C lamR μ_R S Z + μ_R * ‖Z - S‖ ^ 2 ≤
      rowSurrogateObjective X C lamR μ_R (S + (Z - S)) Z at hge
  rw [add_sub_cancel, rowSurrogateObjective_self, rowSurrogateObjective_def, rowObjective_def,
    norm_sub_rev Z S] at hge
  have hsand := frobenius_norm_sandwich_sub_sq_le C S Z X
  rw [rowObjective_def, rowObjective_def]
  linarith [show Matrix.spectralNorm C ^ 2 * Matrix.spectralNorm X ^ 2 * ‖S - Z‖ ^ 2 =
    (Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2) * ‖S - Z‖ ^ 2 by ring]

/-- Row-selection surrogate descent inequality (`0 < μ_R`, `0 ≤ lamR`). -/
theorem rowObjective_rowSurrogateStep_add_le {m n c : Type*}
    [Fintype m] [Fintype n] [Fintype c] [DecidableEq n] [DecidableEq c]
    (X : Matrix m n ℝ) (C : Matrix m c ℝ) {μ_R lamR : ℝ} (hμ : 0 < μ_R) (hlam : 0 ≤ lamR)
    (Z : Matrix c m ℝ) :
    rowObjective X C lamR (rowSurrogateStep X C μ_R lamR Z) +
        (μ_R - Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2) *
          ‖rowSurrogateStep X C μ_R lamR Z - Z‖ ^ 2 ≤
      rowObjective X C lamR Z := by
  have h2 := rowObjective_rowSurrogateStep_add_two_mul_le X C hμ hlam Z
  linarith [show 0 ≤ μ_R * ‖rowSurrogateStep X C μ_R lamR Z - Z‖ ^ 2 by positivity]

/-- Row-selection surrogate descent inequality along `rowSurrogateIterates X C μ_R lamR W₀`. -/
theorem rowObjective_rowSurrogateIterates_add_le {m n c : Type*}
    [Fintype m] [Fintype n] [Fintype c] [DecidableEq n] [DecidableEq c]
    (X : Matrix m n ℝ) (C : Matrix m c ℝ) {μ_R lamR : ℝ} (hμ : 0 < μ_R) (hlam : 0 ≤ lamR)
    (W₀ : Matrix c m ℝ) (k : ℕ) :
    rowObjective X C lamR (rowSurrogateIterates X C μ_R lamR W₀ (k + 1)) +
        (μ_R - Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2) *
          ‖rowSurrogateIterates X C μ_R lamR W₀ (k + 1) -
            rowSurrogateIterates X C μ_R lamR W₀ k‖ ^ 2 ≤
      rowObjective X C lamR (rowSurrogateIterates X C μ_R lamR W₀ k) := by
  rw [rowSurrogateIterates_succ]; exact rowObjective_rowSurrogateStep_add_le X C hμ hlam _

/-- Row-selection counterpart to Lemma 4.6: when `0 ≤ lamR` and
`Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 < μ_R`, `rowSurrogateStep X C μ_R lamR`
is asymptotically regular on `Set.univ`. -/
theorem isAsymptoticallyRegularOn_rowSurrogateStep {m n c : Type*}
    [Fintype m] [Fintype n] [Fintype c] [DecidableEq n] [DecidableEq c]
    (X : Matrix m n ℝ) (C : Matrix m c ℝ) {μ_R lamR : ℝ} (hlam : 0 ≤ lamR)
    (hbound : Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 < μ_R) :
    IsAsymptoticallyRegularOn Set.univ (rowSurrogateStep X C μ_R lamR) := by
  have hμ : 0 < μ_R := (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans_lt hbound
  intro W₀ _; simp_rw [← rowSurrogateIterates_def]
  exact tendsto_zero_of_descent_sq
    (fun k ↦ rowObjective X C lamR (rowSurrogateIterates X C μ_R lamR W₀ k))
    (fun k ↦ ‖rowSurrogateIterates X C μ_R lamR W₀ (k + 1) -
      rowSurrogateIterates X C μ_R lamR W₀ k‖)
    (sub_pos.mpr hbound) (fun k ↦ rowObjective_nonneg X C hlam _) (fun k ↦ norm_nonneg _)
    (rowObjective_rowSurrogateIterates_add_le X C hμ hlam W₀)

end DescentAndAsymptoticRegularity

/-! ### 2. Global Minimizer Existence and Fixed-Point Characterization -/

section MinimizerExistenceAndFixedPoints

private def sandwichLM {p q r s : Type*} [Fintype q] [Fintype r]
    (A : Matrix p q ℝ) (B : Matrix r s ℝ) : Matrix q r ℝ →ₗ[ℝ] Matrix p s ℝ where
  toFun W := A * W * B
  map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Frobenius norm bound `‖W‖ ≤ Fintype.card m * rowLinftyPenalty W` on `Matrix n m ℝ`. -/
theorem norm_le_card_mul_rowLinftyPenalty {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix n m ℝ) : ‖W‖ ≤ (Fintype.card m : ℝ) * rowLinftyPenalty W := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (rowLinftyPenalty_nonneg W))).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, mul_pow, rowLinftyPenalty_def]
  have hrow : ∀ i : n, (∑ j : m, (W i j) ^ 2) ≤ (Fintype.card m : ℝ) * ‖W i‖ ^ 2 := fun i ↦ by
    have hle : ∑ j : m, (W i j) ^ 2 ≤ ∑ _j : m, ‖W i‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
      have h1 : |W i j| ≤ ‖W i‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (W i) j
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (W i j)) h1 2
    simpa using hle
  have hsum_sq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    fun (i : n) _ ↦ norm_nonneg (W i)
  have h1 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hrow i).trans_eq
    (Finset.mul_sum Finset.univ (fun i ↦ ‖W i‖ ^ 2) (Fintype.card m : ℝ)).symm
  refine (h1.trans (mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _))).trans
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact_mod_cast (by nlinarith : Fintype.card m ≤ Fintype.card m ^ 2)

private theorem continuous_rowLinftyPenalty {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (rowLinftyPenalty : Matrix n m ℝ → ℝ) := by
  rw [show (rowLinftyPenalty : Matrix n m ℝ → ℝ) = fun W ↦ ∑ i : n, ‖W i‖ from
    funext rowLinftyPenalty_def]
  have hsum : ∀ s : Finset n, Continuous (fun W : Matrix n m ℝ ↦ ∑ i ∈ s, ‖W i‖) := fun s ↦ by
    classical
    refine Finset.induction_on s continuous_const fun a s has ih ↦ ?_
    simp only [Finset.sum_insert has]; exact (continuous_apply a).norm.add ih
  exact hsum Finset.univ

private theorem continuous_colObjective {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) (lamC : ℝ) : Continuous (colObjective X lamC) := by
  rw [show colObjective X lamC = fun W ↦ ‖X - sandwichLM X X W‖ ^ 2 + lamC * rowLinftyPenalty W
    from funext (colObjective_def X lamC)]
  exact ((continuous_const.sub (sandwichLM X X).continuous_of_finiteDimensional).norm.pow 2).add
    (continuous_const.mul continuous_rowLinftyPenalty)

private theorem exists_isMinOn_of_coercive {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} (hf : Continuous f)
    (hc : ∃ R > (0 : ℝ), ∀ x : E, R < ‖x‖ → f 0 ≤ f x) : ∃ x : E, IsMinOn f Set.univ x := by
  obtain ⟨R, hR, hbig⟩ := hc
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hR.le) hf.continuousOn
  refine ⟨x₀, fun y _ ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : E) R
  · exact hx₀ hy
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    exact (hx₀ (Metric.mem_closedBall_self hR.le)).trans (hbig y hy)

private theorem norm_sq_lt_lam_mul_of_norm_gt {E : Type*} [NormedAddCommGroup E]
    (pen : E → ℝ) (k : ℕ) (hk : ∀ x : E, ‖x‖ ≤ (k : ℝ) * pen x) {c lam : ℝ}
    (hlam : 0 < lam) {x : E} (hx : (k : ℝ) * (c / lam) + 1 < ‖x‖) : c < lam * pen x := by
  have hk_pos : (0 : ℝ) < k := by
    by_contra hle; push Not at hle
    have hk0 : (k : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [hk0, zero_mul, zero_add] at hx; have := hk x; rw [hk0, zero_mul] at this; linarith
  have h1 : (k : ℝ) * (c / lam) < (k : ℝ) * pen x := by linarith [hk x]
  have h2 := mul_lt_mul_of_pos_left (lt_of_mul_lt_mul_left h1 hk_pos.le) hlam
  rwa [mul_div_cancel₀ _ hlam.ne'] at h2

private theorem eq_of_add_mul_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    {a b c : ℝ} {x y : E} (hc : 0 < c) (hdesc : a + c * ‖x - y‖ ^ 2 ≤ b) (hle : b ≤ a) :
    x = y :=
  sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hc) (sq_nonneg _))))

/-- Global minimizer existence for `colObjective X lamC` whenever `0 ≤ lamC`. -/
theorem exists_isMinOn_colObjective {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ)
    {lamC : ℝ} (hlam : 0 ≤ lamC) :
    ∃ W : Matrix n m ℝ, IsMinOn (colObjective X lamC) Set.univ W := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · refine ⟨X.pinv, fun Y _ ↦ ?_⟩
    change colObjective X 0 X.pinv ≤ colObjective X 0 Y
    rw [colObjective_def, X.mul_pinv_mul_self, sub_self, norm_zero, sq, mul_zero, zero_mul,
      add_zero]
    exact colObjective_nonneg X le_rfl Y
  · refine exists_isMinOn_of_coercive (continuous_colObjective X lamC)
      ⟨(Fintype.card m : ℝ) * (‖X‖ ^ 2 / lamC) + 1, by positivity, fun Y hY ↦ ?_⟩
    rw [colObjective_zero_right, colObjective_def]
    linarith [sq_nonneg ‖X - X * Y * X‖, norm_sq_lt_lam_mul_of_norm_gt rowLinftyPenalty
      (Fintype.card m) norm_le_card_mul_rowLinftyPenalty hlam_pos hY]

/-- Global minimizers of `colObjective X lamC` are fixed points of `surrogateStep X μ lamC`
when `0 < μ`, `0 ≤ lamC`, and `Matrix.spectralNorm X ^ 4 ≤ μ`. -/
theorem isFixedPt_surrogateStep_of_isMinOn {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) {μ lamC : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lamC)
    (hbound : Matrix.spectralNorm X ^ 4 ≤ μ) {W : Matrix n m ℝ}
    (hmin : IsMinOn (colObjective X lamC) Set.univ W) :
    Function.IsFixedPt (surrogateStep X μ lamC) W :=
  eq_of_add_mul_norm_sq_le (by linarith) (colObjective_surrogateStep_add_two_mul_le X hμ hlam W)
    (hmin (Set.mem_univ _))

/-- Existence of a fixed point of `surrogateStep X μ lamC` under `‖X‖_2^4 ≤ μ`. -/
theorem fixedPoints_surrogateStep_nonempty {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) {μ lamC : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lamC)
    (hbound : Matrix.spectralNorm X ^ 4 ≤ μ) :
    (Function.fixedPoints (surrogateStep X μ lamC)).Nonempty :=
  let ⟨W, hW⟩ := exists_isMinOn_colObjective X hlam
  ⟨W, isFixedPt_surrogateStep_of_isMinOn X hμ hlam hbound hW⟩

/-- Frobenius norm bound `‖W‖ ≤ Fintype.card c * colLinftyPenalty W` on `Matrix c m ℝ`. -/
theorem norm_le_card_mul_colLinftyPenalty {m c : Type*} [Fintype m] [Fintype c]
    (W : Matrix c m ℝ) : ‖W‖ ≤ (Fintype.card c : ℝ) * colLinftyPenalty W := by
  rw [← Matrix.frobenius_norm_transpose W, colLinftyPenalty_eq_rowLinftyPenalty_transpose]
  exact norm_le_card_mul_rowLinftyPenalty Wᵀ

private theorem continuous_rowObjective {m n c : Type*} [Fintype m] [Fintype n] [Fintype c]
    (X : Matrix m n ℝ) (C : Matrix m c ℝ) (lamR : ℝ) : Continuous (rowObjective X C lamR) := by
  have hfun : rowObjective X C lamR =
      fun W ↦ ‖X - sandwichLM C X W‖ ^ 2 + lamR * rowLinftyPenalty Wᵀ := by
    ext W; rw [rowObjective_def, colLinftyPenalty_eq_rowLinftyPenalty_transpose]; rfl
  rw [hfun]
  have htr : Continuous (fun W : Matrix c m ℝ ↦ Wᵀ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
  exact ((continuous_const.sub (sandwichLM C X).continuous_of_finiteDimensional).norm.pow 2).add
    (continuous_const.mul (continuous_rowLinftyPenalty.comp htr))

/-- Global minimizer existence for `rowObjective X C lamR` whenever `0 ≤ lamR`. -/
theorem exists_isMinOn_rowObjective {m n c : Type*} [Fintype m] [Fintype n] [Fintype c]
    (X : Matrix m n ℝ) (C : Matrix m c ℝ) {lamR : ℝ} (hlam : 0 ≤ lamR) :
    ∃ W : Matrix c m ℝ, IsMinOn (rowObjective X C lamR) Set.univ W := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · refine ⟨curMiddleFactor C X X, fun Y hY ↦ ?_⟩
    change rowObjective X C 0 (curMiddleFactor C X X) ≤ rowObjective X C 0 Y
    rw [rowObjective_def, rowObjective_def, zero_mul, zero_mul, add_zero, add_zero]
    exact isMinOn_curMiddleFactor_sq C X X hY
  · refine exists_isMinOn_of_coercive (continuous_rowObjective X C lamR)
      ⟨(Fintype.card c : ℝ) * (‖X‖ ^ 2 / lamR) + 1, by positivity, fun Y hY ↦ ?_⟩
    rw [rowObjective_zero_right, rowObjective_def]
    linarith [sq_nonneg ‖X - C * Y * X‖, norm_sq_lt_lam_mul_of_norm_gt colLinftyPenalty
      (Fintype.card c) norm_le_card_mul_colLinftyPenalty hlam_pos hY]

/-- Global minimizers of `rowObjective X C lamR` are fixed points of `rowSurrogateStep` when
`0 < μ_R`, `0 ≤ lamR`, and `Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 ≤ μ_R`. -/
theorem isFixedPt_rowSurrogateStep_of_isMinOn {m n c : Type*}
    [Fintype m] [Fintype n] [Fintype c] [DecidableEq n] [DecidableEq c]
    (X : Matrix m n ℝ) (C : Matrix m c ℝ) {μ_R lamR : ℝ} (hμ : 0 < μ_R) (hlam : 0 ≤ lamR)
    (hbound : Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 ≤ μ_R)
    {W : Matrix c m ℝ} (hmin : IsMinOn (rowObjective X C lamR) Set.univ W) :
    Function.IsFixedPt (rowSurrogateStep X C μ_R lamR) W :=
  eq_of_add_mul_norm_sq_le (by linarith)
    (rowObjective_rowSurrogateStep_add_two_mul_le X C hμ hlam W) (hmin (Set.mem_univ _))

/-- Existence of a fixed point of `rowSurrogateStep` under `‖X‖_2^2 * ‖C‖_2^2 ≤ μ_R`. -/
theorem fixedPoints_rowSurrogateStep_nonempty {m n c : Type*}
    [Fintype m] [Fintype n] [Fintype c] [DecidableEq n] [DecidableEq c]
    (X : Matrix m n ℝ) (C : Matrix m c ℝ) {μ_R lamR : ℝ} (hμ : 0 < μ_R) (hlam : 0 ≤ lamR)
    (hbound : Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 ≤ μ_R) :
    (Function.fixedPoints (rowSurrogateStep X C μ_R lamR)).Nonempty :=
  let ⟨W, hW⟩ := exists_isMinOn_rowObjective X C hlam
  ⟨W, isFixedPt_rowSurrogateStep_of_isMinOn X C hμ hlam hbound hW⟩

end MinimizerExistenceAndFixedPoints

/-! ### 3. Theorem 4.1: Convergence, Fixed-Point Optimality, and Uniqueness -/

section Theorem41Column

/-- Sharp optimality bound for fixed points of `surrogateStep X μ lamC` (for all `0 < μ`,
`0 ≤ lamC` without spectral-norm hypotheses). -/
theorem colObjective_add_norm_sq_le_of_isFixedPt {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) {μ lamC : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lamC)
    {W : Matrix n m ℝ} (hfix : Function.IsFixedPt (surrogateStep X μ lamC) W)
    (Y : Matrix n m ℝ) :
    colObjective X lamC W + ‖X * Y * X - X * W * X‖ ^ 2 ≤ colObjective X lamC Y := by
  have hge := surrogateObjective_surrogateStep_add_ge X hμ hlam W (Y - W)
  rw [hfix.eq, add_sub_cancel, surrogateObjective_self, surrogateObjective_eq_colObjective_add]
    at hge
  linarith

/-- Theorem 4.1(b): for ALL `0 < μ` and `0 ≤ lamC`, every fixed
point of `surrogateStep X μ lamC` is a global minimizer of `colObjective X lamC`. -/
theorem isMinOn_colObjective_of_isFixedPt_surrogateStep {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) {μ lamC : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lamC)
    {W : Matrix n m ℝ} (hfix : Function.IsFixedPt (surrogateStep X μ lamC) W) :
    IsMinOn (colObjective X lamC) Set.univ W := fun Y _ ↦
  (le_add_of_nonneg_right (sq_nonneg ‖X * Y * X - X * W * X‖)).trans
    (colObjective_add_norm_sq_le_of_isFixedPt X hμ hlam hfix Y)

/-- Fixed points of `surrogateStep X μ lamC` coincide with global minimizers of `colObjective`
under `0 < μ`, `0 ≤ lamC`, and `Matrix.spectralNorm X ^ 4 ≤ μ`. -/
theorem isFixedPt_surrogateStep_iff_isMinOn_colObjective {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (X : Matrix m n ℝ) {μ lamC : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lamC)
    (hbound : Matrix.spectralNorm X ^ 4 ≤ μ) (W : Matrix n m ℝ) :
    Function.IsFixedPt (surrogateStep X μ lamC) W ↔ IsMinOn (colObjective X lamC) Set.univ W :=
  ⟨isMinOn_colObjective_of_isFixedPt_surrogateStep X hμ hlam,
    isFixedPt_surrogateStep_of_isMinOn X hμ hlam hbound⟩

/-- Theorem 4.1(a)–(b): when `0 ≤ lamC` and
`Matrix.spectralNorm X ^ 4 < μ`, `surrogateIterates X μ lamC W₀` converges to a fixed point of
`surrogateStep X μ lamC`, which is a global minimizer of `colObjective X lamC`. -/
theorem tendsto_surrogateIterates_of_spectralNorm_lt {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (X : Matrix m n ℝ) {μ lamC : ℝ} (hlam : 0 ≤ lamC)
    (hbound : Matrix.spectralNorm X ^ 4 < μ) (W₀ : Matrix n m ℝ) :
    ∃ W_star ∈ Function.fixedPoints (surrogateStep X μ lamC),
      IsMinOn (colObjective X lamC) Set.univ W_star ∧
      Filter.Tendsto (fun k : ℕ ↦ surrogateIterates X μ lamC W₀ k) Filter.atTop (nhds W_star) := by
  have hμ : 0 < μ := (by positivity : 0 ≤ Matrix.spectralNorm X ^ 4).trans_lt hbound
  obtain ⟨W_star, hW_fix, hconv⟩ := tendsto_iterate_of_nonexpansive_of_asymptoticallyRegular
    (isNonexpansiveOn_surrogateStep X hμ hlam hbound.le)
    (isAsymptoticallyRegularOn_surrogateStep X hlam hbound)
    (fixedPoints_surrogateStep_nonempty X hμ hlam hbound.le) W₀
  exact ⟨W_star, hW_fix, isMinOn_colObjective_of_isFixedPt_surrogateStep X hμ hlam hW_fix,
    hconv.congr fun k ↦ (surrogateIterates_def X μ lamC W₀ k).symm⟩

/-- Specialization of Theorem 4.1(a)–(b) to `W₀ = 0` (`\label{alg:sf_iter}`, `main.tex:275`). -/
theorem tendsto_surrogateIterates_zero_of_spectralNorm_lt {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (X : Matrix m n ℝ) {μ lamC : ℝ} (hlam : 0 ≤ lamC)
    (hbound : Matrix.spectralNorm X ^ 4 < μ) :
    ∃ W_star ∈ Function.fixedPoints (surrogateStep X μ lamC),
      IsMinOn (colObjective X lamC) Set.univ W_star ∧
      Filter.Tendsto (fun k : ℕ ↦ surrogateIterates X μ lamC 0 k) Filter.atTop (nhds W_star) :=
  tendsto_surrogateIterates_of_spectralNorm_lt X hlam hbound 0

private theorem injective_mul_sandwich_of_ranks {p q r s : Type*}
    [Finite p] [Fintype q] [Fintype r] [Fintype s]
    {A : Matrix p q ℝ} {B : Matrix r s ℝ}
    (hA : A.rank = Fintype.card q) (hB : B.rank = Fintype.card r) :
    Function.Injective (Bᵀ ⊗ₖ A).mulVec ∧
      Function.Injective (fun W : Matrix q r ℝ ↦ A * W * B) := by
  have := Fintype.ofFinite p
  have hAi := (Matrix.rank_eq_card_iff_mulVec_injective A).mp hA
  have hBti := (Matrix.rank_eq_card_iff_mulVec_injective Bᵀ).mp ((Matrix.rank_transpose B).trans hB)
  refine ⟨Matrix.mulVec_kronecker_injective hBti hAi, fun W₁ W₂ hEq ↦ ?_⟩
  dsimp only at hEq
  have hvec : (Bᵀ ⊗ₖ A) *ᵥ W₁.vec = (Bᵀ ⊗ₖ A) *ᵥ W₂.vec := by
    rw [Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec, transpose_transpose, hEq]
  exact Matrix.vec_inj.mp ((Matrix.mulVec_kronecker_injective hBti hAi) hvec)

/-- When `X : Matrix m n ℝ` is square and full rank, `(Xᵀ ⊗ₖ X).mulVec` and `W ↦ X * W * X`
are injective. -/
theorem injective_mul_sandwich_of_square_fullRank {m n : Type*} [Fintype m] [Fintype n]
    {X : Matrix m n ℝ} (hsq : Fintype.card m = Fintype.card n) (hrank : X.rank = Fintype.card m) :
    Function.Injective (Xᵀ ⊗ₖ X).mulVec ∧
      Function.Injective (fun W : Matrix n m ℝ ↦ X * W * X) :=
  injective_mul_sandwich_of_ranks (hrank.trans hsq) hrank

private theorem strictConvexOn_norm_sub_linearMap_sq {p q r s : Type*} [Fintype p] [Fintype q]
    (B : Matrix p q ℝ) (L : Matrix r s ℝ →ₗ[ℝ] Matrix p q ℝ) (hL : Function.Injective L) :
    StrictConvexOn ℝ Set.univ (fun W : Matrix r s ℝ ↦ ‖B - L W‖ ^ 2) := by
  refine ⟨convex_univ, fun W₁ _ W₂ _ hne a b ha hb hab ↦ ?_⟩
  have hb' : b = 1 - a := by linarith
  have hcomb : B - L (a • W₁ + b • W₂) = a • (B - L W₁) + b • (B - L W₂) := by
    ext i j
    simp only [map_add, map_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [hb']; ring
  have hsq : ‖a • (B - L W₁) + b • (B - L W₂)‖ ^ 2 = a * ‖B - L W₁‖ ^ 2 +
      b * ‖B - L W₂‖ ^ 2 - a * b * ‖(B - L W₁) - (B - L W₂)‖ ^ 2 := by
    simp only [frobenius_norm_sq_eq_sum_sq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hb']; ring
  have hdiff_ne : (B - L W₁) - (B - L W₂) ≠ 0 := by
    rw [show (B - L W₁) - (B - L W₂) = L (W₂ - W₁) by rw [map_sub]; abel]
    intro h0; exact hne (sub_eq_zero.mp (hL (h0.trans (map_zero L).symm))).symm
  have hpos : 0 < a * b * ‖(B - L W₁) - (B - L W₂)‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr hdiff_ne))
  dsimp only; simp only [smul_eq_mul]; rw [hcomb, hsq]; linarith

private theorem convexOn_rowLinftyPenalty {m n : Type*} [Fintype m] [Fintype n] :
    ConvexOn ℝ Set.univ (rowLinftyPenalty : Matrix n m ℝ → ℝ) := by
  refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul, rowLinftyPenalty_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := norm_add_le (a • W₁ i) (b • W₂ i)
  rwa [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
    abs_of_nonneg hb] at h1

/-- Theorem 4.1(c), strict convexity: if `0 ≤ lamC` and `X : Matrix m n ℝ` is square and full
rank, then `colObjective X lamC` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_colObjective_of_square_fullRank {m n : Type*} [Fintype m] [Fintype n]
    {X : Matrix m n ℝ} {lamC : ℝ} (hlam : 0 ≤ lamC) (hsq : Fintype.card m = Fintype.card n)
    (hrank : X.rank = Fintype.card m) : StrictConvexOn ℝ Set.univ (colObjective X lamC) := by
  have hL_inj := (injective_mul_sandwich_of_square_fullRank hsq hrank).2
  rw [show colObjective X lamC =
      (fun W ↦ ‖X - sandwichLM X X W‖ ^ 2) + (fun W ↦ lamC * rowLinftyPenalty W) from
    funext (colObjective_def X lamC)]
  exact (strictConvexOn_norm_sub_linearMap_sq X (sandwichLM X X) hL_inj).add_convexOn
    (convexOn_rowLinftyPenalty.smul hlam)

private theorem existsUnique_isMinOn_of_strictConvexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hex : ∃ W : E, IsMinOn f Set.univ W) (hsc : StrictConvexOn ℝ Set.univ f) :
    ∃! W : E, IsMinOn f Set.univ W := by
  obtain ⟨W₀, hW₀⟩ := hex; refine ⟨W₀, hW₀, fun W hW ↦ ?_⟩; by_contra hne
  have hmid := hsc.2 (Set.mem_univ W) (Set.mem_univ W₀) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have h1 : f W₀ ≤ f W := hW₀ (Set.mem_univ W); have h2 : f W ≤ f W₀ := hW (Set.mem_univ W₀)
  have h3 : f W₀ ≤ f ((1 / 2 : ℝ) • W + (1 / 2 : ℝ) • W₀) := hW₀ (Set.mem_univ _); linarith

/-- Theorem 4.1(c): when `0 ≤ lamC` and `X : Matrix m n ℝ` is
square and full rank, `colObjective X lamC` has a unique global minimizer. -/
theorem existsUnique_isMinOn_colObjective_of_square_fullRank {m n : Type*} [Fintype m] [Fintype n]
    {X : Matrix m n ℝ} {lamC : ℝ} (hlam : 0 ≤ lamC) (hsq : Fintype.card m = Fintype.card n)
    (hrank : X.rank = Fintype.card m) :
    ∃! W : Matrix n m ℝ, IsMinOn (colObjective X lamC) Set.univ W :=
  existsUnique_isMinOn_of_strictConvexOn (exists_isMinOn_colObjective X hlam)
    (strictConvexOn_colObjective_of_square_fullRank hlam hsq hrank)

/-- Square-matrix specialization of Theorem 4.1(c) for `X : Matrix n n ℝ`. -/
theorem existsUnique_isMinOn_colObjective_of_fullRank {n : Type*} [Fintype n]
    {X : Matrix n n ℝ} {lamC : ℝ} (hlam : 0 ≤ lamC) (hrank : X.rank = Fintype.card n) :
    ∃! W : Matrix n n ℝ, IsMinOn (colObjective X lamC) Set.univ W :=
  existsUnique_isMinOn_colObjective_of_square_fullRank hlam rfl hrank

/-- Uniqueness of the Algorithm 2 limit for square full-rank `X` when `‖X‖_2^4 < μ`. -/
theorem tendsto_surrogateIterates_unique_minimizer_of_square_fullRank {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {X : Matrix m n ℝ} {μ lamC : ℝ} (hlam : 0 ≤ lamC)
    (hbound : Matrix.spectralNorm X ^ 4 < μ) (hsq : Fintype.card m = Fintype.card n)
    (hrank : X.rank = Fintype.card m) {W_star : Matrix n m ℝ}
    (hmin : IsMinOn (colObjective X lamC) Set.univ W_star) (W₀ : Matrix n m ℝ) :
    Function.IsFixedPt (surrogateStep X μ lamC) W_star ∧
      Filter.Tendsto (fun k : ℕ ↦ surrogateIterates X μ lamC W₀ k) Filter.atTop (nhds W_star) := by
  have hμ : 0 < μ := (by positivity : 0 ≤ Matrix.spectralNorm X ^ 4).trans_lt hbound
  obtain ⟨W_lim, _, hminL, hc⟩ := tendsto_surrogateIterates_of_spectralNorm_lt X hlam hbound W₀
  obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_colObjective_of_square_fullRank hlam hsq hrank
  exact ⟨isFixedPt_surrogateStep_of_isMinOn X hμ hlam hbound.le hmin,
    ((huniq W_lim hminL).trans (huniq W_star hmin).symm) ▸ hc⟩

end Theorem41Column

section Theorem41Row

/-- Sharp optimality bound for fixed points of `rowSurrogateStep X C μ_R lamR` (for all
`0 < μ_R`, `0 ≤ lamR` without spectral-norm hypotheses). -/
theorem rowObjective_add_norm_sq_le_of_isFixedPt {m n c : Type*} [Fintype m] [Fintype n]
    [Fintype c] (X : Matrix m n ℝ) (C : Matrix m c ℝ) {μ_R lamR : ℝ} (hμ : 0 < μ_R)
    (hlam : 0 ≤ lamR) {W : Matrix c m ℝ}
    (hfix : Function.IsFixedPt (rowSurrogateStep X C μ_R lamR) W) (Y : Matrix c m ℝ) :
    rowObjective X C lamR W + ‖C * Y * X - C * W * X‖ ^ 2 ≤ rowObjective X C lamR Y := by
  have hge := rowSurrogateObjective_rowSurrogateStep_add_ge X C hμ hlam W (Y - W)
  rw [hfix.eq, add_sub_cancel, rowSurrogateObjective_self, rowSurrogateObjective_def,
    rowObjective_def] at hge
  rw [rowObjective_def, rowObjective_def]; linarith

/-- Row-selection counterpart to Theorem 4.1(b): for ALL `0 < μ_R` and `0 ≤ lamR`, every fixed
point of `rowSurrogateStep X C μ_R lamR` is a global minimizer of `rowObjective X C lamR`. -/
theorem isMinOn_rowObjective_of_isFixedPt_rowSurrogateStep {m n c : Type*} [Fintype m] [Fintype n]
    [Fintype c] (X : Matrix m n ℝ) (C : Matrix m c ℝ) {μ_R lamR : ℝ} (hμ : 0 < μ_R)
    (hlam : 0 ≤ lamR) {W : Matrix c m ℝ}
    (hfix : Function.IsFixedPt (rowSurrogateStep X C μ_R lamR) W) :
    IsMinOn (rowObjective X C lamR) Set.univ W := fun Y _ ↦
  (le_add_of_nonneg_right (sq_nonneg ‖C * Y * X - C * W * X‖)).trans
    (rowObjective_add_norm_sq_le_of_isFixedPt X C hμ hlam hfix Y)

/-- Fixed points of `rowSurrogateStep` coincide with global minimizers of `rowObjective` under
`0 < μ_R`, `0 ≤ lamR`, and `Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 ≤ μ_R`. -/
theorem isFixedPt_rowSurrogateStep_iff_isMinOn_rowObjective {m n c : Type*} [Fintype m] [Fintype n]
    [Fintype c] [DecidableEq n] [DecidableEq c] (X : Matrix m n ℝ) (C : Matrix m c ℝ)
    {μ_R lamR : ℝ} (hμ : 0 < μ_R) (hlam : 0 ≤ lamR)
    (hbound : Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 ≤ μ_R) (W : Matrix c m ℝ) :
    Function.IsFixedPt (rowSurrogateStep X C μ_R lamR) W ↔
      IsMinOn (rowObjective X C lamR) Set.univ W :=
  ⟨isMinOn_rowObjective_of_isFixedPt_rowSurrogateStep X C hμ hlam,
    isFixedPt_rowSurrogateStep_of_isMinOn X C hμ hlam hbound⟩

/-- Row-selection counterpart to Theorem 4.1(a)–(b): convergence of `rowSurrogateIterates` to a
fixed point and global minimizer when `‖X‖_2^2 * ‖C‖_2^2 < μ_R`. -/
theorem tendsto_rowSurrogateIterates_of_spectralNorm_lt {m n c : Type*} [Fintype m] [Fintype n]
    [Fintype c] [DecidableEq n] [DecidableEq c] (X : Matrix m n ℝ) (C : Matrix m c ℝ)
    {μ_R lamR : ℝ} (hlam : 0 ≤ lamR)
    (hbound : Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 < μ_R) (W₀ : Matrix c m ℝ) :
    ∃ W_star ∈ Function.fixedPoints (rowSurrogateStep X C μ_R lamR),
      IsMinOn (rowObjective X C lamR) Set.univ W_star ∧
      Filter.Tendsto (fun k : ℕ ↦ rowSurrogateIterates X C μ_R lamR W₀ k)
        Filter.atTop (nhds W_star) := by
  have hμ : 0 < μ_R := (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans_lt hbound
  obtain ⟨W_star, hW_fix, hconv⟩ := tendsto_iterate_of_nonexpansive_of_asymptoticallyRegular
    (isNonexpansiveOn_rowSurrogateStep X C hμ hlam hbound.le)
    (isAsymptoticallyRegularOn_rowSurrogateStep X C hlam hbound)
    (fixedPoints_rowSurrogateStep_nonempty X C hμ hlam hbound.le) W₀
  exact ⟨W_star, hW_fix, isMinOn_rowObjective_of_isFixedPt_rowSurrogateStep X C hμ hlam hW_fix,
    hconv.congr fun k ↦ (rowSurrogateIterates_def X C μ_R lamR W₀ k).symm⟩

/-- Specialization of the row-selection convergence theorem to `W₀ = 0`. -/
theorem tendsto_rowSurrogateIterates_zero_of_spectralNorm_lt {m n c : Type*} [Fintype m]
    [Fintype n] [Fintype c] [DecidableEq n] [DecidableEq c] (X : Matrix m n ℝ) (C : Matrix m c ℝ)
    {μ_R lamR : ℝ} (hlam : 0 ≤ lamR)
    (hbound : Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 < μ_R) :
    ∃ W_star ∈ Function.fixedPoints (rowSurrogateStep X C μ_R lamR),
      IsMinOn (rowObjective X C lamR) Set.univ W_star ∧
      Filter.Tendsto (fun k : ℕ ↦ rowSurrogateIterates X C μ_R lamR 0 k)
        Filter.atTop (nhds W_star) :=
  tendsto_rowSurrogateIterates_of_spectralNorm_lt X C hlam hbound 0

/-- When `C.rank = Fintype.card c` and `X.rank = Fintype.card m`, `(Xᵀ ⊗ₖ C).mulVec` and
`W ↦ C * W * X` are injective. -/
theorem injective_mul_row_sandwich_of_fullRank {m n c : Type*} [Fintype m] [Fintype n] [Fintype c]
    {X : Matrix m n ℝ} {C : Matrix m c ℝ} (hC : C.rank = Fintype.card c)
    (hX : X.rank = Fintype.card m) :
    Function.Injective (Xᵀ ⊗ₖ C).mulVec ∧
      Function.Injective (fun W : Matrix c m ℝ ↦ C * W * X) :=
  injective_mul_sandwich_of_ranks hC hX

private theorem convexOn_colLinftyPenalty {m c : Type*} [Fintype m] [Fintype c] :
    ConvexOn ℝ Set.univ (colLinftyPenalty : Matrix c m ℝ → ℝ) := by
  refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb huv ↦ ?_⟩
  rw [colLinftyPenalty_eq_rowLinftyPenalty_transpose,
    show (a • W₁ + b • W₂)ᵀ = a • W₁ᵀ + b • W₂ᵀ by rw [transpose_add, transpose_smul,
      transpose_smul],
    colLinftyPenalty_eq_rowLinftyPenalty_transpose, colLinftyPenalty_eq_rowLinftyPenalty_transpose]
  exact convexOn_rowLinftyPenalty.2 (Set.mem_univ W₁ᵀ) (Set.mem_univ W₂ᵀ) ha hb huv

/-- Row-selection strict convexity when `0 ≤ lamR`, `C.rank = Fintype.card c`, and
`X.rank = Fintype.card m`. -/
theorem strictConvexOn_rowObjective_of_fullRank {m n c : Type*} [Fintype m] [Fintype n] [Fintype c]
    {X : Matrix m n ℝ} {C : Matrix m c ℝ} {lamR : ℝ} (hlam : 0 ≤ lamR)
    (hC : C.rank = Fintype.card c) (hX : X.rank = Fintype.card m) :
    StrictConvexOn ℝ Set.univ (rowObjective X C lamR) := by
  have hL_inj := (injective_mul_row_sandwich_of_fullRank hC hX).2
  rw [show rowObjective X C lamR =
      (fun W ↦ ‖X - sandwichLM C X W‖ ^ 2) + (fun W ↦ lamR * colLinftyPenalty W) from
    funext (rowObjective_def X C lamR)]
  exact (strictConvexOn_norm_sub_linearMap_sq X (sandwichLM C X) hL_inj).add_convexOn
    (convexOn_colLinftyPenalty.smul hlam)

/-- Row-selection counterpart to Theorem 4.1(c): uniqueness of the global minimizer when
`0 ≤ lamR`, `C.rank = Fintype.card c`, and `X.rank = Fintype.card m`. -/
theorem existsUnique_isMinOn_rowObjective_of_fullRank {m n c : Type*} [Fintype m] [Fintype n]
    [Fintype c] {X : Matrix m n ℝ} {C : Matrix m c ℝ} {lamR : ℝ} (hlam : 0 ≤ lamR)
    (hC : C.rank = Fintype.card c) (hX : X.rank = Fintype.card m) :
    ∃! W : Matrix c m ℝ, IsMinOn (rowObjective X C lamR) Set.univ W :=
  existsUnique_isMinOn_of_strictConvexOn (exists_isMinOn_rowObjective X C hlam)
    (strictConvexOn_rowObjective_of_fullRank hlam hC hX)

/-- Uniqueness of the row-selection Algorithm 2 limit when `‖X‖_2^2 * ‖C‖_2^2 < μ_R` and
`C`, `X` have full rank. -/
theorem tendsto_rowSurrogateIterates_unique_minimizer_of_fullRank {m n c : Type*} [Fintype m]
    [Fintype n] [Fintype c] [DecidableEq n] [DecidableEq c] {X : Matrix m n ℝ}
    {C : Matrix m c ℝ} {μ_R lamR : ℝ} (hlam : 0 ≤ lamR)
    (hbound : Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 < μ_R)
    (hC : C.rank = Fintype.card c) (hX : X.rank = Fintype.card m) {W_star : Matrix c m ℝ}
    (hmin : IsMinOn (rowObjective X C lamR) Set.univ W_star) (W₀ : Matrix c m ℝ) :
    Function.IsFixedPt (rowSurrogateStep X C μ_R lamR) W_star ∧
      Filter.Tendsto (fun k : ℕ ↦ rowSurrogateIterates X C μ_R lamR W₀ k)
        Filter.atTop (nhds W_star) := by
  have hμ : 0 < μ_R := (mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans_lt hbound
  obtain ⟨W_lim, _, hminL, hc⟩ := tendsto_rowSurrogateIterates_of_spectralNorm_lt X C hlam hbound W₀
  obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_rowObjective_of_fullRank hlam hC hX
  exact ⟨isFixedPt_rowSurrogateStep_of_isMinOn X C hμ hlam hbound.le hmin,
    ((huniq W_lim hminL).trans (huniq W_star hmin).symm) ▸ hc⟩

end Theorem41Row

/-! ### 4. Intended-Domain Joint-Satisfiability and End-to-End CUR Witness -/

section EndToEndWitness

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 :=
  match i with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma entry_le_pi_norm {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) : f i ≤ ‖f‖ :=
  (le_abs_self (f i)).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm f i)

private lemma sum_subtype_fin_two {S : Finset (Fin 2)} (j0 j1 : S) (hj0 : j0.1 = 0)
    (hj1 : j1.1 = 1) (f : S → ℝ) : (∑ j : S, f j) = f j0 + f j1 := by
  have huniv : (Finset.univ : Finset S) = {j0, j1} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases fin_two_cases i.1 with hi | hi <;>
      [exact Or.inl (Subtype.ext (hi.trans hj0.symm));
       exact Or.inr (Subtype.ext (hi.trans hj1.symm))]
  rw [huniv, Finset.sum_pair
    (fun h ↦ Fin.zero_ne_one (hj0.symm.trans ((congrArg Subtype.val h).trans hj1)))]

private theorem diag_fin_two_mulVec_injective {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Injective (Matrix.diagonal (![a, b] : Fin 2 → ℝ)).mulVec := by
  intro u v huv; have h0 := congrFun huv 0; have h1 := congrFun huv 1
  simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  ext i; rcases fin_two_cases i with rfl | rfl <;>
    [exact mul_left_cancel₀ ha h0; exact mul_left_cancel₀ hb h1]

private theorem spectralNorm_fin_two_cols_le {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix (Fin 2) S ℝ) (j0 j1 : S) (hsum : ∀ f : S → ℝ, (∑ j, f j) = f j0 + f j1)
    (h00 : |A 0 j0| ≤ 2) (h01 : A 0 j1 = 0) (h10 : A 1 j0 = 0) (h11 : |A 1 j1| ≤ 2) :
    Matrix.spectralNorm A ≤ 2 := by
  refine (Matrix.spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hsum]
  have hc0 : A.toEuclideanLin x 0 = A 0 j0 * x j0 := by
    change (∑ j, A 0 j * x.ofLp j) = _; rw [hsum, h01, zero_mul, add_zero]
  have hc1 : A.toEuclideanLin x 1 = A 1 j1 * x j1 := by
    change (∑ j, A 1 j * x.ofLp j) = _; rw [hsum, h10, zero_mul, zero_add]
  rw [hc0, hc1]; simp only [Real.norm_eq_abs, sq_abs]
  have h00' : A 0 j0 ^ 2 ≤ 2 ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h00 2
  have h11' : A 1 j1 ^ 2 ≤ 2 ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h11 2
  nlinarith [sq_nonneg (x j0), sq_nonneg (x j1)]

private theorem witness_quad_bound (a b c d r0 r1 : ℝ) (hr0 : a ≤ r0) (hr1 : d ≤ r1) :
    (1 / 8 : ℝ) ^ 2 + (1 / 2) ^ 2 + (15 / 32 + 1 / 2) ≤
      (2 - 4 * a) ^ 2 + (-(2 * b)) ^ 2 + (-(2 * c)) ^ 2 + (1 - d) ^ 2 + (r0 + r1) := by
  nlinarith [sq_nonneg (4 * a - 15 / 8), sq_nonneg (d - 1 / 2), sq_nonneg b, sq_nonneg c]

private theorem witness_diag_colObjective_isMinOn :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![2, 1] : Fin 2 → ℝ)
    let W_C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![15 / 32, 1 / 2] : Fin 2 → ℝ)
    IsMinOn (colObjective X 1) Set.univ W_C := by
  intro X W_C W _; change colObjective X 1 W_C ≤ colObjective X 1 W
  rw [colObjective_def, colObjective_def, one_mul, one_mul, rowLinftyPenalty_def,
    rowLinftyPenalty_def, Fin.sum_univ_two, Fin.sum_univ_two]
  have hres : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, ‖X - X * M * X‖ ^ 2 = (2 - 4 * M 0 0) ^ 2 +
      (-(2 * M 0 1)) ^ 2 + (-(2 * M 1 0)) ^ 2 + (1 - M 1 1) ^ 2 := fun M ↦ by
    rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, X]; norm_num; ring
  have hpen0 : ‖W_C 0‖ ≤ 15 / 32 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ by
    rcases fin_two_cases j with rfl | rfl <;> simp [W_C]; norm_num
  have hpen1 : ‖W_C 1‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ by
    rcases fin_two_cases j with rfl | rfl <;> simp [W_C]
  rw [hres W_C, hres W, show (2 - 4 * W_C 0 0) ^ 2 + (-(2 * W_C 0 1)) ^ 2 +
      (-(2 * W_C 1 0)) ^ 2 + (1 - W_C 1 1) ^ 2 = (1 / 8 : ℝ) ^ 2 + (1 / 2) ^ 2 by
    simp [W_C]; norm_num]
  linarith [witness_quad_bound (W 0 0) (W 0 1) (W 1 0) (W 1 1) ‖W 0‖ ‖W 1‖
    (entry_le_pi_norm (W 0) 0) (entry_le_pi_norm (W 1) 1)]

/-- Non-degenerate intended-domain joint-satisfiability and end-to-end CUR witness on
`X = Matrix.diagonal (![2, 1] : Fin 2 → ℝ)` with `lamC = 1`, `lamR = 1`, and `μ = μ_R = 17`. -/
theorem cur_end_to_end_diag_fin_two_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![2, 1] : Fin 2 → ℝ)
    (0 : ℝ) < 1 ∧ (1 : ℝ) < criticalLambdaC X ∧ X.rank = 2 ∧
      Matrix.spectralNorm X ^ 4 < (17 : ℝ) ∧
      ∃ W_C : Matrix (Fin 2) (Fin 2) ℝ,
        (IsMinOn (colObjective X 1) Set.univ W_C ∧
          ∀ W' : Matrix (Fin 2) (Fin 2) ℝ, IsMinOn (colObjective X 1) Set.univ W' → W' = W_C) ∧
        Filter.Tendsto (fun k : ℕ ↦ surrogateIterates X 17 1 0 k) Filter.atTop (nhds W_C) ∧
        (nonzeroRowIndices W_C).Nonempty ∧
        let C := selectedColMatrix X W_C
        Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 < (17 : ℝ) ∧
          (0 : ℝ) < 1 ∧ (1 : ℝ) < criticalLambdaR X C ∧
          C.rank = Fintype.card (nonzeroRowIndices W_C) ∧
          ∃ W_R : Matrix (nonzeroRowIndices W_C) (Fin 2) ℝ,
            (IsMinOn (rowObjective X C 1) Set.univ W_R ∧
              ∀ W' : Matrix (nonzeroRowIndices W_C) (Fin 2) ℝ,
                IsMinOn (rowObjective X C 1) Set.univ W' → W' = W_R) ∧
            Filter.Tendsto (fun k : ℕ ↦ rowSurrogateIterates X C 17 1 0 k)
              Filter.atTop (nhds W_R) ∧
            (nonzeroColIndices W_R).Nonempty ∧
            let R := selectedRowMatrix X W_R
            IsMinOn (fun U ↦ ‖X - C * U * R‖) Set.univ (curMiddleFactor C X R) ∧
              curApproximation C X R = X := by
  intro X
  have hcritC : criticalLambdaC X = 16 := by
    rw [criticalLambdaC_eq_two_mul_sup'_row_l1]
    have hrow0 : (∑ j : Fin 2, |colGradientMatrix X 0 j|) = 8 := by
      simp [X, colGradientMatrix_eq, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 2 ↦ ∑ j : Fin 2, |colGradientMatrix X i j|) = 8 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
        (hrow0 ▸ Finset.le_sup' (fun i : Fin 2 ↦ ∑ j : Fin 2, |colGradientMatrix X i j|)
          (Finset.mem_univ 0))
      rcases fin_two_cases i with rfl | rfl
      · rw [hrow0]
      · simp [X, colGradientMatrix_eq, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hsup]; norm_num
  have hrankX : X.rank = 2 :=
    ((Matrix.rank_eq_card_iff_mulVec_injective X).mpr
      (diag_fin_two_mulVec_injective (by norm_num) one_ne_zero)).trans (Fintype.card_fin 2)
  have hspecX : Matrix.spectralNorm X ≤ 2 :=
    spectralNorm_fin_two_cols_le X 0 1 Fin.sum_univ_two
      (by simp [X]) (by simp [X]) (by simp [X]) (by simp [X])
  have hmuX : Matrix.spectralNorm X ^ 4 < (17 : ℝ) := by
    linarith [pow_le_pow_left₀ (Matrix.spectralNorm_nonneg X) hspecX 4]
  let W_C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![15 / 32, 1 / 2] : Fin 2 → ℝ)
  have hW_C_min : IsMinOn (colObjective X 1) Set.univ W_C := witness_diag_colObjective_isMinOn
  obtain ⟨_, _, hW_C_uniq⟩ :=
    existsUnique_isMinOn_colObjective_of_fullRank (X := X) zero_le_one hrankX
  have hconvC := tendsto_surrogateIterates_unique_minimizer_of_square_fullRank (X := X)
    zero_le_one hmuX rfl hrankX hW_C_min 0
  have hWC_rows : nonzeroRowIndices W_C = Finset.univ := by
    ext i; simp only [mem_nonzeroRowIndices_iff, Finset.mem_univ, iff_true]
    rcases fin_two_cases i with rfl | rfl <;>
      [intro h0; intro h0] <;> [have := congrFun h0 0; have := congrFun h0 1] <;> simp [W_C] at this
  refine ⟨one_pos, by linarith, hrankX, hmuX, W_C,
    ⟨hW_C_min, fun W' hW' ↦ (hW_C_uniq W' hW').trans (hW_C_uniq W_C hW_C_min).symm⟩,
    hconvC.2, hWC_rows ▸ Finset.univ_nonempty, ?_⟩
  intro C
  have hC_apply : ∀ (i : Fin 2) (j : nonzeroRowIndices W_C), C i j = X i j.1 :=
    selectedColMatrix_apply X W_C
  let j0 : nonzeroRowIndices W_C := ⟨0, hWC_rows ▸ Finset.mem_univ 0⟩
  let j1 : nonzeroRowIndices W_C := ⟨1, hWC_rows ▸ Finset.mem_univ 1⟩
  have hsumC : ∀ f : nonzeroRowIndices W_C → ℝ, (∑ j, f j) = f j0 + f j1 :=
    sum_subtype_fin_two j0 j1 rfl rfl
  have hC_inj : Function.Injective C.mulVec := by
    intro u v huv; have h0 := congrFun huv 0; have h1 := congrFun huv 1
    simp only [Matrix.mulVec, dotProduct, hsumC, hC_apply, X, j0, j1, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), zero_mul, add_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h0 h1
    ext i; rcases fin_two_cases i.1 with hi | hi
    · obtain rfl : i = j0 := Subtype.ext hi; exact mul_left_cancel₀ (by norm_num) h0
    · obtain rfl : i = j1 := Subtype.ext hi; exact h1
  have hrankC := (Matrix.rank_eq_card_iff_mulVec_injective C).mpr hC_inj
  have hspecC : Matrix.spectralNorm C ≤ 2 :=
    spectralNorm_fin_two_cols_le C j0 j1 hsumC
      (by simp [hC_apply, X, j0]) (by simp [hC_apply, X, j1])
      (by simp [hC_apply, X, j0]) (by simp [hC_apply, X, j1])
  have hmuR : Matrix.spectralNorm X ^ 2 * Matrix.spectralNorm C ^ 2 < (17 : ℝ) := by
    nlinarith [pow_le_pow_left₀ (Matrix.spectralNorm_nonneg X) hspecX 2,
      pow_le_pow_left₀ (Matrix.spectralNorm_nonneg C) hspecC 2,
      sq_nonneg (Matrix.spectralNorm X), sq_nonneg (Matrix.spectralNorm C)]
  have hcritR : 16 ≤ criticalLambdaR X C := by
    rw [criticalLambdaR_def]
    have hcol0 : (∑ i : nonzeroRowIndices W_C, |rowGradientMatrix X C i 0|) = 8 := by
      rw [hsumC,
        show rowGradientMatrix X C j0 0 = 8 by
          simp [rowGradientMatrix_eq, Matrix.mul_apply, Fin.sum_univ_two, hC_apply, X, j0]
          norm_num,
        show rowGradientMatrix X C j1 0 = 0 by
          simp [rowGradientMatrix_eq, Matrix.mul_apply, Fin.sum_univ_two, hC_apply, X, j1]]
      norm_num
    linarith [col_l1_le_l1OpNorm (rowGradientMatrix X C) 0]
  let W_R : Matrix (nonzeroRowIndices W_C) (Fin 2) ℝ := Matrix.of fun i j ↦ W_C i.1 j
  have hW_R_min : IsMinOn (rowObjective X C 1) Set.univ W_R := by
    intro W _; change rowObjective X C 1 W_R ≤ rowObjective X C 1 W
    rw [rowObjective_def, rowObjective_def, one_mul, one_mul, colLinftyPenalty_def,
      colLinftyPenalty_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hCWX : ∀ (M : Matrix (nonzeroRowIndices W_C) (Fin 2) ℝ) (a b : Fin 2),
        (C * M * X) a b = (C a j0 * M j0 0 + C a j1 * M j1 0) * X 0 b +
          (C a j0 * M j0 1 + C a j1 * M j1 1) * X 1 b := fun M a b ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, hsumC, Matrix.mul_apply, hsumC]
    have hres : ∀ M : Matrix (nonzeroRowIndices W_C) (Fin 2) ℝ, ‖X - C * M * X‖ ^ 2 =
        (2 - 4 * M j0 0) ^ 2 + (-(2 * M j0 1)) ^ 2 + (-(2 * M j1 0)) ^ 2 +
          (1 - M j1 1) ^ 2 := fun M ↦ by
      rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.sub_apply, hCWX, hC_apply, X, j0, j1]; norm_num; ring
    have hpen0 : ‖W_R.col 0‖ ≤ 15 / 32 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      rcases fin_two_cases i.1 with hi | hi <;> simp [W_R, W_C, hi]; norm_num
    have hpen1 : ‖W_R.col 1‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      rcases fin_two_cases i.1 with hi | hi <;> simp [W_R, W_C, hi]
    rw [hres W_R, hres W, show (2 - 4 * W_R j0 0) ^ 2 + (-(2 * W_R j0 1)) ^ 2 +
        (-(2 * W_R j1 0)) ^ 2 + (1 - W_R j1 1) ^ 2 = (1 / 8 : ℝ) ^ 2 + (1 / 2) ^ 2 by
      simp [W_R, W_C, j0, j1]; norm_num]
    linarith [witness_quad_bound (W j0 0) (W j0 1) (W j1 0) (W j1 1) ‖W.col 0‖ ‖W.col 1‖
      (entry_le_pi_norm (W.col 0) j0) (entry_le_pi_norm (W.col 1) j1)]
  obtain ⟨_, _, hW_R_uniq⟩ :=
    existsUnique_isMinOn_rowObjective_of_fullRank (X := X) (C := C) zero_le_one hrankC hrankX
  have hconvR := tendsto_rowSurrogateIterates_unique_minimizer_of_fullRank (X := X) (C := C)
    zero_le_one hmuR hrankC hrankX hW_R_min 0
  have hWR_cols : nonzeroColIndices W_R = Finset.univ := by
    ext j; simp only [mem_nonzeroColIndices_iff, Finset.mem_univ, iff_true]
    rcases fin_two_cases j with rfl | rfl <;>
      [intro h0; intro h0] <;> [have := congrFun h0 j0; have := congrFun h0 j1] <;>
      simp [W_R, W_C, j0, j1] at this
  refine ⟨hmuR, one_pos, by linarith, hrankC, W_R,
    ⟨hW_R_min, fun W' hW' ↦ (hW_R_uniq W' hW').trans (hW_R_uniq W_R hW_R_min).symm⟩,
    hconvR.2, hWR_cols ▸ Finset.univ_nonempty, ?_⟩
  intro R; refine ⟨isMinOn_curMiddleFactor C X R, ?_⟩
  let U₀ : Matrix (nonzeroRowIndices W_C) (nonzeroColIndices W_R) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then (X i.1 i.1)⁻¹ else 0
  have hR_apply : ∀ (i : nonzeroColIndices W_R) (j : Fin 2), R i j = X i.1 j :=
    selectedRowMatrix_apply X W_R
  have hCUR_eq : C * U₀ * R = X := by
    let k0 : nonzeroColIndices W_R := ⟨0, hWR_cols ▸ Finset.mem_univ 0⟩
    let k1 : nonzeroColIndices W_R := ⟨1, hWR_cols ▸ Finset.mem_univ 1⟩
    have hsumR : ∀ f : nonzeroColIndices W_R → ℝ, (∑ k, f k) = f k0 + f k1 :=
      sum_subtype_fin_two k0 k1 rfl rfl
    ext a b; rw [Matrix.mul_apply, hsumR, Matrix.mul_apply, hsumC, Matrix.mul_apply, hsumC]
    simp only [hC_apply, hR_apply, U₀, Matrix.of_apply, j0, j1, k0, k1]
    rcases fin_two_cases a with rfl | rfl <;> rcases fin_two_cases b with rfl | rfl <;> simp [X]
  have hminU := isMinOn_curMiddleFactor C X R (Set.mem_univ U₀)
  change ‖X - C * curMiddleFactor C X R * R‖ ≤ ‖X - C * U₀ * R‖ at hminU
  rw [← curApproximation_def, hCUR_eq, sub_self, norm_zero] at hminU
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hminU (norm_nonneg _)))).symm

end EndToEndWitness

end Papers.arxiv_2505_16032
