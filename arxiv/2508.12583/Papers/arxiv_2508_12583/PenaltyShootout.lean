module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adil Faisal, "Feedback Linearization for
   Replicator Dynamics: A Control Framework for Evolutionary Game Convergence", arXiv:2508.12583
   (v1), https://arxiv.org/abs/2508.12583. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12583.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Polynomial.Roots

/-!
# Penalty Shootout Zero-Sum Game, Spectral Analysis, and Equilibrium Uniqueness

Formalization of the $3 \times 3$ non-symmetric zero-sum penalty-shootout game from Sections 3–6 of
`arXiv:2508.12583v1`, including the striker and goalkeeper payoff matrices, the symmetric part
$A_s = \frac{1}{2}(A + A^T)$ and its indefiniteness and eigenvalue bounds, the exact and
three-decimal approximate interior mixed Nash equilibrium $(x^*, y^*)$ and its uniqueness, and
counterexamples to the three algebraic discrepancies in the source preprint.

## Main declarations

- `Papers.arxiv_2508_12583.penaltyMatrix`, `Papers.arxiv_2508_12583.penaltyGoalMatrix`,
  `Papers.arxiv_2508_12583.penaltySymmPart` (with `penaltyMatrix_def`, `penaltyGoalMatrix_def`,
  `penaltySymmPart_def`): striker payoff matrix $A$, goalkeeper payoff matrix $B = -A^T$, and
  symmetric part $A_s = \frac{1}{2}(A + A^T)$.
- `Papers.arxiv_2508_12583.penaltySymmPart_isHermitian`,
  `Papers.arxiv_2508_12583.penaltySymmPart_not_posSemidef`,
  `Papers.arxiv_2508_12583.penaltySymmPart_not_negSemidef`: symmetry and indefiniteness of $A_s$.
- `Papers.arxiv_2508_12583.penaltySymmPart_charpoly`,
  `Papers.arxiv_2508_12583.penaltySymmPart_eigenvalues₀_bounds`: characteristic polynomial of
  $A_s$ and tight rational brackets around its three eigenvalues ($\lambda_1 \approx 1.29$,
  $\lambda_2 \approx -0.970$, $\lambda_3 \approx -0.320$).
- `Papers.arxiv_2508_12583.penaltyXStar`, `Papers.arxiv_2508_12583.penaltyYStar`,
  `Papers.arxiv_2508_12583.penaltyGameValue` (with `penaltyXStar_def`, `penaltyYStar_def`,
  `penaltyGameValue_def`), `Papers.arxiv_2508_12583.penalty_isInteriorEquilibrium`,
  `Papers.arxiv_2508_12583.penalty_isMixedNashEquilibrium`,
  `Papers.arxiv_2508_12583.penalty_isSaddlePointOn`,
  `Papers.arxiv_2508_12583.penalty_unique_mixedNashEquilibrium`,
  `Papers.arxiv_2508_12583.penalty_equilibrium_approx`: exact interior mixed Nash equilibrium,
  saddle-point property, uniqueness among mixed Nash equilibria, and three-decimal approximations.
- `Papers.arxiv_2508_12583.erratum_pure_strategy_not_indifference`,
  `Papers.arxiv_2508_12583.erratum_kl_derivative_formula_mismatch`,
  `Papers.arxiv_2508_12583.unparenthesizedFlControl₁` (with `unparenthesizedFlControl₁_def`),
  `Papers.arxiv_2508_12583.erratum_unparenthesized_fl_control_mismatch`: verified counterexamples
  for the three errata in `arXiv:2508.12583v1`.

## Source correspondence

- Equations (1)–(2) and (6)–(7) (`main.tex`, Section 3): striker
  payoff matrix $A$, goalkeeper payoff matrix $B = -A^T$, and pure-strategy fixed points vs.
  indifference equations.
- Proof 1 and symmetric matrix $A_s = \frac{1}{2}(A + A^T)$
  (`main.tex`, Section 4): KL Lyapunov derivative along zero-sum
  replicator dynamics, explicit entries of $A_s$, indefiniteness, and eigenvalues.
- Tables 1–2 and Figure 2 (`main.tex`, Section 5): equilibrium
  strategies $x^* \approx [0.503, 0.422, 0.075]$, $y^* \approx [0.416, 0.276, 0.308]$, optimal
  payoff $\pm 0.436$, and trajectory initial condition $x = [0.51, 0.42, 0.07]$,
  $y = [0.42, 0.27, 0.31]$.
- Equations (12)–(14) (`main.tex`, Section 6): unparenthesized
  feedback-linearization control formula.

## Formalization Notes

Documents and refutes three algebraic slips in `arXiv:2508.12583v1`: (1) Section 3 states that
pure strategies can be fixed points in Equations (6)–(7), whereas they are fixed points of the
replicator ODEs (4)–(5) that fail the indifference Equations (6)–(7); (2) Section 4 Proof 1 writes
$\dot{V} = -(x^* - x)^T A (y - y^*)$ off equilibrium, whereas the true KL time derivative under
$B = -A^T$ vanishes identically on $\Delta_3 \times \Delta_3$; (3) Section 6 Equations (12)–(14)
omit parentheses around $\{Ay\}_i - x^T A y$. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2508_12583

public section

open Matrix GameTheory Polynomial

section MatricesAndSpectrum

/-- Striker payoff matrix $A$ for the three-direction penalty shootout (Equation (1)). -/
@[nolint defsWithUnderscore]
noncomputable def penaltyMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 4 / 5, 7 / 10; 9 / 10, 0, 1 / 5; 3 / 4, 9 / 20, 0]

lemma penaltyMatrix_def :
    penaltyMatrix = !![0, 4 / 5, 7 / 10; 9 / 10, 0, 1 / 5; 3 / 4, 9 / 20, 0] := by
  rw [penaltyMatrix]

@[simp] theorem penaltyMatrix_00 : penaltyMatrix 0 0 = 0 := by simp [penaltyMatrix]
@[simp] theorem penaltyMatrix_01 : penaltyMatrix 0 1 = 4 / 5 := by simp [penaltyMatrix]
@[simp] theorem penaltyMatrix_02 : penaltyMatrix 0 2 = 7 / 10 := by simp [penaltyMatrix]
@[simp] theorem penaltyMatrix_10 : penaltyMatrix 1 0 = 9 / 10 := by simp [penaltyMatrix]
@[simp] theorem penaltyMatrix_11 : penaltyMatrix 1 1 = 0 := by simp [penaltyMatrix]
@[simp] theorem penaltyMatrix_12 : penaltyMatrix 1 2 = 1 / 5 := by simp [penaltyMatrix]
@[simp] theorem penaltyMatrix_20 : penaltyMatrix 2 0 = 3 / 4 := by simp [penaltyMatrix]
@[simp] theorem penaltyMatrix_21 : penaltyMatrix 2 1 = 9 / 20 := by simp [penaltyMatrix]
@[simp] theorem penaltyMatrix_22 : penaltyMatrix 2 2 = 0 := by simp [penaltyMatrix]

/-- Goalkeeper payoff matrix $B = -A^T$ for the zero-sum penalty shootout (Equation (2)). -/
@[nolint defsWithUnderscore]
noncomputable def penaltyGoalMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  -penaltyMatrixᵀ

lemma penaltyGoalMatrix_def : penaltyGoalMatrix = -penaltyMatrixᵀ := by
  rw [penaltyGoalMatrix]

@[simp]
theorem penaltyGoalMatrix_apply (i j : Fin 3) :
    penaltyGoalMatrix i j = -penaltyMatrix j i := by
  simp [penaltyGoalMatrix]

/-- Symmetric part $A_s = \frac{1}{2}(A + A^T)$ of the striker payoff matrix (Section 4). -/
@[nolint defsWithUnderscore]
noncomputable def penaltySymmPart : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (penaltyMatrix + penaltyMatrixᵀ)

lemma penaltySymmPart_def :
    penaltySymmPart = (1 / 2 : ℝ) • (penaltyMatrix + penaltyMatrixᵀ) := by
  rw [penaltySymmPart]

@[simp]
theorem penaltySymmPart_00 : penaltySymmPart 0 0 = 0 := by
  simp [penaltySymmPart]

@[simp]
theorem penaltySymmPart_01 : penaltySymmPart 0 1 = 17 / 20 := by
  simp [penaltySymmPart]; norm_num

@[simp]
theorem penaltySymmPart_02 : penaltySymmPart 0 2 = 29 / 40 := by
  simp [penaltySymmPart]; norm_num

@[simp]
theorem penaltySymmPart_10 : penaltySymmPart 1 0 = 17 / 20 := by
  simp [penaltySymmPart]; norm_num

@[simp]
theorem penaltySymmPart_11 : penaltySymmPart 1 1 = 0 := by
  simp [penaltySymmPart]

@[simp]
theorem penaltySymmPart_12 : penaltySymmPart 1 2 = 13 / 40 := by
  simp [penaltySymmPart]; norm_num

@[simp]
theorem penaltySymmPart_20 : penaltySymmPart 2 0 = 29 / 40 := by
  simp [penaltySymmPart]; norm_num

@[simp]
theorem penaltySymmPart_21 : penaltySymmPart 2 1 = 13 / 40 := by
  simp [penaltySymmPart]; norm_num

@[simp]
theorem penaltySymmPart_22 : penaltySymmPart 2 2 = 0 := by
  simp [penaltySymmPart]

/-- Explicit matrix representation of `penaltySymmPart` matching Section 4 of `main.tex`. -/
theorem penaltySymmPart_eq_explicit :
    penaltySymmPart = !![0, 17 / 20, 29 / 40; 17 / 20, 0, 13 / 40; 29 / 40, 13 / 40, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `penaltySymmPart` is real symmetric (`IsHermitian`). -/
theorem penaltySymmPart_isHermitian : penaltySymmPart.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial]
  fin_cases i <;> fin_cases j <;> simp

/-- `penaltySymmPart` is not positive semidefinite: its quadratic form at `![1, -1, 0]` is
`-17 / 10 < 0`. -/
theorem penaltySymmPart_not_posSemidef : ¬ penaltySymmPart.PosSemidef := by
  intro hpos
  have hnonneg := hpos.dotProduct_mulVec_nonneg ![1, -1, 0]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    penaltySymmPart_00, penaltySymmPart_01, penaltySymmPart_02,
    penaltySymmPart_10, penaltySymmPart_11, penaltySymmPart_12,
    penaltySymmPart_20, penaltySymmPart_21, penaltySymmPart_22] at hnonneg
  norm_num at hnonneg

/-- `penaltySymmPart` is not negative semidefinite: the quadratic form of `-penaltySymmPart` at
`![1, 1, 0]` is `-17 / 10 < 0`. -/
theorem penaltySymmPart_not_negSemidef : ¬ (-penaltySymmPart).PosSemidef := by
  intro hneg
  have hnonneg := hneg.dotProduct_mulVec_nonneg ![1, 1, 0]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    penaltySymmPart_00, penaltySymmPart_01, penaltySymmPart_02,
    penaltySymmPart_10, penaltySymmPart_11, penaltySymmPart_12,
    penaltySymmPart_20, penaltySymmPart_21, penaltySymmPart_22] at hnonneg
  norm_num at hnonneg

/-- Characteristic polynomial of `penaltySymmPart`:
$\chi_{A_s}(X) = X^3 - \frac{1083}{800} X - \frac{6409}{16000}$. -/
theorem penaltySymmPart_charpoly :
    penaltySymmPart.charpoly =
      Polynomial.X ^ 3 - Polynomial.C (1083 / 800 : ℝ) * Polynomial.X -
        Polynomial.C (6409 / 16000 : ℝ) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Fin.isValue, charmatrix_apply_eq, penaltySymmPart_00, map_zero, sub_zero,
    penaltySymmPart_11, penaltySymmPart_22, ne_eq, Fin.reduceEq, not_false_eq_true,
    charmatrix_apply_ne, penaltySymmPart_12, mul_neg, X_mul_C, penaltySymmPart_21,
    neg_mul, neg_neg, zero_ne_one, penaltySymmPart_01, one_ne_zero, penaltySymmPart_10,
    penaltySymmPart_20, penaltySymmPart_02]
  have hc1 : Polynomial.C (13 / 40 : ℝ) ^ 2 + Polynomial.C (17 / 20 : ℝ) ^ 2 +
      Polynomial.C (29 / 40 : ℝ) ^ 2 = Polynomial.C (1083 / 800 : ℝ) := by
    rw [← map_pow, ← map_pow, ← map_pow, ← map_add, ← map_add]
    norm_num
  have hc2 : Polynomial.C (13 / 40 : ℝ) * Polynomial.C (17 / 20 : ℝ) *
      Polynomial.C (29 / 40 : ℝ) * 2 = Polynomial.C (6409 / 16000 : ℝ) := by
    have h2 : (2 : Polynomial ℝ) = Polynomial.C 2 := rfl
    rw [h2, ← map_mul, ← map_mul, ← map_mul]
    norm_num
  linear_combination -Polynomial.X * hc1 - hc2

private noncomputable def penaltyCharPoly : Polynomial ℝ :=
  Polynomial.X ^ 3 - Polynomial.C (1083 / 800 : ℝ) * Polynomial.X -
    Polynomial.C (6409 / 16000 : ℝ)

private noncomputable def penaltyCharFun (x : ℝ) : ℝ :=
  x ^ 3 - (1083 / 800 : ℝ) * x - 6409 / 16000

private lemma penaltyCharPoly_eval (x : ℝ) :
    penaltyCharPoly.eval x = penaltyCharFun x := by
  simp [penaltyCharPoly, penaltyCharFun]

private lemma continuous_penaltyCharFun : Continuous penaltyCharFun := by
  unfold penaltyCharFun
  continuity

private lemma penaltyCharPoly_ne_zero : penaltyCharPoly ≠ 0 := by
  intro h0
  have hval := congrArg (fun p : Polynomial ℝ ↦ p.eval 0) h0
  rw [penaltyCharPoly_eval] at hval
  simp only [penaltyCharFun] at hval
  norm_num at hval

private lemma penaltyCharPoly_natDegree : penaltyCharPoly.natDegree = 3 := by
  rw [penaltyCharPoly, ← penaltySymmPart_charpoly, Matrix.charpoly_natDegree_eq_dim]
  simp

private lemma exists_root_in_Ioo {a b : ℝ} (hab : a ≤ b)
    (h0 : (0 : ℝ) ∈ Set.Ioo (penaltyCharFun a) (penaltyCharFun b) ∨
          (0 : ℝ) ∈ Set.Ioo (penaltyCharFun b) (penaltyCharFun a)) :
    ∃ r ∈ Set.Ioo a b, penaltyCharPoly.eval r = 0 := by
  rcases h0 with hlt | hgt
  · obtain ⟨r, hr_mem, hr_eq⟩ :=
      intermediate_value_Ioo hab continuous_penaltyCharFun.continuousOn hlt
    exact ⟨r, hr_mem, by rw [penaltyCharPoly_eval, hr_eq]⟩
  · obtain ⟨r, hr_mem, hr_eq⟩ :=
      intermediate_value_Ioo hab continuous_penaltyCharFun.neg.continuousOn
        ⟨neg_lt_zero.mpr hgt.2, neg_pos.mpr hgt.1⟩
    refine ⟨r, hr_mem, ?_⟩
    rw [penaltyCharPoly_eval]
    have hneg : -penaltyCharFun r = 0 := hr_eq
    linarith

private lemma penaltyCharPoly_exists_three_roots :
    ∃ r₀ r₁ r₂ : ℝ,
      r₀ ∈ Set.Ioo (1289 / 1000 : ℝ) (1291 / 1000) ∧
      r₁ ∈ Set.Ioo (-321 / 1000 : ℝ) (-319 / 1000) ∧
      r₂ ∈ Set.Ioo (-971 / 1000 : ℝ) (-969 / 1000) ∧
      penaltyCharPoly.eval r₀ = 0 ∧
      penaltyCharPoly.eval r₁ = 0 ∧
      penaltyCharPoly.eval r₂ = 0 := by
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := exists_root_in_Ioo (by norm_num : (1289 / 1000 : ℝ) ≤ 1291 / 1000)
    (Or.inl ⟨by simp [penaltyCharFun]; norm_num, by simp [penaltyCharFun]; norm_num⟩)
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := exists_root_in_Ioo (by norm_num : (-321 / 1000 : ℝ) ≤ -319 / 1000)
    (Or.inr ⟨by simp [penaltyCharFun]; norm_num, by simp [penaltyCharFun]; norm_num⟩)
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := exists_root_in_Ioo (by norm_num : (-971 / 1000 : ℝ) ≤ -969 / 1000)
    (Or.inl ⟨by simp [penaltyCharFun]; norm_num, by simp [penaltyCharFun]; norm_num⟩)
  exact ⟨r₀, r₁, r₂, hr₀_mem, hr₁_mem, hr₂_mem, hr₀_eq, hr₁_eq, hr₂_eq⟩

/-- Tight rational brackets for the three ordered eigenvalues of `penaltySymmPart`
($\lambda_0 \approx 1.29$, $\lambda_1 \approx -0.320$, $\lambda_2 \approx -0.970$, Section 4). -/
theorem penaltySymmPart_eigenvalues₀_bounds (hA : penaltySymmPart.IsHermitian) :
    (1289 / 1000 < hA.eigenvalues₀ 0 ∧ hA.eigenvalues₀ 0 < 1291 / 1000) ∧
    (-321 / 1000 < hA.eigenvalues₀ 1 ∧ hA.eigenvalues₀ 1 < -319 / 1000) ∧
    (-971 / 1000 < hA.eigenvalues₀ 2 ∧ hA.eigenvalues₀ 2 < -969 / 1000) := by
  obtain ⟨r₀, r₁, r₂, hr₀_mem, hr₁_mem, hr₂_mem, hr₀_eq, hr₁_eq, hr₂_eq⟩ :=
    penaltyCharPoly_exists_three_roots
  have hr₀_lo : (1289 / 1000 : ℝ) < r₀ := hr₀_mem.1
  have hr₀_hi : r₀ < 1291 / 1000 := hr₀_mem.2
  have hr₁_lo : (-321 / 1000 : ℝ) < r₁ := hr₁_mem.1
  have hr₁_hi : r₁ < -319 / 1000 := hr₁_mem.2
  have hr₂_lo : (-971 / 1000 : ℝ) < r₂ := hr₂_mem.1
  have hr₂_hi : r₂ < -969 / 1000 := hr₂_mem.2
  have hr₂_lt_r₁ : r₂ < r₁ := by linarith
  have hr₁_lt_r₀ : r₁ < r₀ := by linarith
  let S : Finset ℝ := {r₀, r₁, r₂}
  have hS_card : S.card = 3 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp; linarith
    · simp; constructor <;> linarith
  have hS_le : S.val ≤ penaltyCharPoly.roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ S
    · have hcount : S.val.count x = 1 := Multiset.count_eq_one_of_mem S.nodup hx
      rw [hcount, Nat.succ_le_iff, Multiset.count_pos, Polynomial.mem_roots penaltyCharPoly_ne_zero,
        Polynomial.IsRoot]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · have hcount : S.val.count x = 0 := Multiset.count_eq_zero.mpr hx
      rw [hcount]
      exact Nat.zero_le _
  have hroots_eq : penaltyCharPoly.roots = S.val := by
    refine (Multiset.eq_of_le_of_card_le hS_le ?_).symm
    calc penaltyCharPoly.roots.card
        ≤ penaltyCharPoly.natDegree := Polynomial.card_roots' penaltyCharPoly
      _ = 3 := penaltyCharPoly_natDegree
      _ = S.val.card := by simp [hS_card]
  let e : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := Fintype.equivOfCardEq (Fintype.card_fin 3)
  have heig_eq : ∀ k : Fin 3, hA.eigenvalues (e k) = hA.eigenvalues₀ k := by
    intro k
    simp only [Matrix.IsHermitian.eigenvalues]
    exact congrArg hA.eigenvalues₀ (e.symm_apply_apply k)
  have heig_mem : ∀ k : Fin 3, hA.eigenvalues₀ k ∈ S := by
    intro k
    have hchar : penaltySymmPart.charpoly = penaltyCharPoly := penaltySymmPart_charpoly
    have hprod := congrArg (fun p : Polynomial ℝ ↦ p.eval (hA.eigenvalues₀ k)) hA.charpoly_eq
    rw [hchar] at hprod
    have hzero : penaltyCharPoly.eval (hA.eigenvalues₀ k) = 0 := by
      rw [hprod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (e k)) ?_
      simp [heig_eq k]
    have hroot : hA.eigenvalues₀ k ∈ penaltyCharPoly.roots :=
      (Polynomial.mem_roots penaltyCharPoly_ne_zero).mpr hzero
    rw [hroots_eq, Finset.mem_val] at hroot
    exact hroot
  have h0_mem : hA.eigenvalues₀ 0 ∈ S := heig_mem 0
  have h1_mem : hA.eigenvalues₀ 1 ∈ S := heig_mem 1
  have h2_mem : hA.eigenvalues₀ 2 ∈ S := heig_mem 2
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at h0_mem h1_mem h2_mem
  have hanti01 : hA.eigenvalues₀ 1 ≤ hA.eigenvalues₀ 0 :=
    hA.eigenvalues₀_antitone (by decide : (0 : Fin 3) ≤ 1)
  have hanti12 : hA.eigenvalues₀ 2 ≤ hA.eigenvalues₀ 1 :=
    hA.eigenvalues₀_antitone (by decide : (1 : Fin 3) ≤ 2)
  have htrace : hA.eigenvalues₀ 0 + hA.eigenvalues₀ 1 + hA.eigenvalues₀ 2 = 0 := by
    have htr := hA.trace_eq_sum_eigenvalues
    have htr0 : penaltySymmPart.trace = 0 := by
      simp [Matrix.trace, Fin.sum_univ_three]
    have hsum : ∑ i : Fin 3, (RCLike.ofReal (hA.eigenvalues i) : ℝ) =
        ∑ k : Fin 3, (RCLike.ofReal (hA.eigenvalues (e k)) : ℝ) :=
      (e.sum_comp (fun x ↦ (RCLike.ofReal (hA.eigenvalues x) : ℝ))).symm
    rw [htr0, hsum] at htr
    simp only [RCLike.ofReal_real_eq_id, id_eq, heig_eq] at htr
    have hsum3 : (∑ x : Fin (Fintype.card (Fin 3)), hA.eigenvalues₀ x) =
        hA.eigenvalues₀ 0 + hA.eigenvalues₀ 1 + hA.eigenvalues₀ 2 :=
      Fin.sum_univ_three (fun i : Fin 3 ↦ hA.eigenvalues₀ i)
    exact (htr.trans hsum3).symm
  rcases h0_mem with h0 | h0 | h0 <;>
    rcases h1_mem with h1 | h1 | h1 <;>
    rcases h2_mem with h2 | h2 | h2 <;>
    simp only [h0, h1, h2] at hanti01 hanti12 htrace ⊢ <;>
    try linarith
  exact ⟨⟨hr₀_lo, hr₀_hi⟩, ⟨hr₁_lo, hr₁_hi⟩, ⟨hr₂_lo, hr₂_hi⟩⟩

end MatricesAndSpectrum

section EquilibriumAndUniqueness

/-- Exact interior equilibrium mixed strategy $x^* = [93/185, 78/185, 14/185]^T$ for the
striker (Section 5). -/
@[nolint defsWithUnderscore]
noncomputable def penaltyXStar : Fin 3 → ℝ :=
  ![93 / 185, 78 / 185, 14 / 185]

lemma penaltyXStar_def : penaltyXStar = ![93 / 185, 78 / 185, 14 / 185] := by
  rw [penaltyXStar]

@[simp] theorem penaltyXStar_0 : penaltyXStar 0 = 93 / 185 := by simp [penaltyXStar]
@[simp] theorem penaltyXStar_1 : penaltyXStar 1 = 78 / 185 := by simp [penaltyXStar]
@[simp] theorem penaltyXStar_2 : penaltyXStar 2 = 14 / 185 := by simp [penaltyXStar]

/-- Exact interior equilibrium mixed strategy $y^* = [77/185, 51/185, 57/185]^T$ for the
goalkeeper (Section 5). -/
@[nolint defsWithUnderscore]
noncomputable def penaltyYStar : Fin 3 → ℝ :=
  ![77 / 185, 51 / 185, 57 / 185]

lemma penaltyYStar_def : penaltyYStar = ![77 / 185, 51 / 185, 57 / 185] := by
  rw [penaltyYStar]

@[simp] theorem penaltyYStar_0 : penaltyYStar 0 = 77 / 185 := by simp [penaltyYStar]
@[simp] theorem penaltyYStar_1 : penaltyYStar 1 = 51 / 185 := by simp [penaltyYStar]
@[simp] theorem penaltyYStar_2 : penaltyYStar 2 = 57 / 185 := by simp [penaltyYStar]

/-- Exact zero-sum game value $v^* = 807 / 1850 \approx 0.436$ for the striker (Tables 1–2). -/
@[nolint defsWithUnderscore]
noncomputable def penaltyGameValue : ℝ :=
  807 / 1850

lemma penaltyGameValue_def : penaltyGameValue = 807 / 1850 := by
  rw [penaltyGameValue]

private theorem penaltyMatrix_mulVec_yStar (i : Fin 3) :
    penaltyMatrix.mulVec penaltyYStar i = penaltyGameValue := by
  rw [penaltyGameValue_def]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    norm_num

private theorem penaltyGoalMatrix_mulVec_xStar (j : Fin 3) :
    penaltyGoalMatrix.mulVec penaltyXStar j = -penaltyGameValue := by
  rw [penaltyGameValue_def]
  fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    norm_num

/-- Expected equilibrium payoffs $x^{*T} A y^* = 807 / 1850$ and $y^{*T} B x^* = -807 / 1850$
(Tables 1–2). -/
theorem penalty_expected_payoffs :
    dotProduct penaltyXStar (penaltyMatrix.mulVec penaltyYStar) = penaltyGameValue ∧
      dotProduct penaltyYStar (penaltyGoalMatrix.mulVec penaltyXStar) = -penaltyGameValue := by
  simp only [dotProduct, penaltyMatrix_mulVec_yStar, penaltyGoalMatrix_mulVec_xStar,
    Fin.sum_univ_three, penaltyXStar_0, penaltyXStar_1, penaltyXStar_2,
    penaltyYStar_0, penaltyYStar_1, penaltyYStar_2]
  constructor <;> ring

/-- `(penaltyXStar, penaltyYStar)` satisfies the strict interior mixed equilibrium conditions
(Equations (6)–(7)) for `(penaltyMatrix, penaltyGoalMatrix)`. -/
theorem penalty_isInteriorEquilibrium :
    IsInteriorEquilibrium penaltyMatrix penaltyGoalMatrix penaltyXStar penaltyYStar := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [GameTheory.mem_simplexSet_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp <;> norm_num
    · simp [Fin.sum_univ_three]; norm_num
  · rw [GameTheory.mem_simplexSet_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · fin_cases j <;> simp <;> norm_num
    · simp [Fin.sum_univ_three]; norm_num
  · intro i; fin_cases i <;> simp
  · intro j; fin_cases j <;> simp
  · intro i
    rw [penaltyMatrix_mulVec_yStar, penalty_expected_payoffs.1]
  · intro j
    rw [penaltyGoalMatrix_mulVec_xStar, penalty_expected_payoffs.2]

/-- Componentwise `Fintype` instance for `twoPlayerSpace (Fin 3) (Fin 3)`. -/
@[nolint defsWithUnderscore]
local instance instFintypeTwoPlayerSpace3 :
    ∀ b : Bool, Fintype (twoPlayerSpace (Fin 3) (Fin 3) b)
  | true => inferInstanceAs (Fintype (Fin 3))
  | false => inferInstanceAs (Fintype (Fin 3))

/-- `(penaltyXStar, penaltyYStar)` is a mixed Nash equilibrium of the two-player penalty shootout
game `twoPlayerMatrixPayoff penaltyMatrix penaltyGoalMatrix`. -/
theorem penalty_isMixedNashEquilibrium :
    GameTheory.IsMixedNashEquilibrium (twoPlayerMatrixPayoff penaltyMatrix penaltyGoalMatrix)
      (twoPlayerMixedProfile penalty_isInteriorEquilibrium.1 penalty_isInteriorEquilibrium.2.1) :=
  penalty_isInteriorEquilibrium.isMixedNashEquilibrium

/-- `(penaltyXStar, penaltyYStar)` is a saddle point of the bilinear zero-sum payoff
`GameTheory.matrixBilinearPayoff fun i j ↦ -penaltyMatrix i j`. -/
theorem penalty_isSaddlePointOn :
    IsSaddlePointOn Set.univ Set.univ
      (GameTheory.matrixBilinearPayoff fun i j ↦ -penaltyMatrix i j)
      (simplexSetToStdSimplex penalty_isInteriorEquilibrium.1)
      (simplexSetToStdSimplex penalty_isInteriorEquilibrium.2.1) :=
  penalty_isInteriorEquilibrium.isSaddlePointOn_neg_matrixBilinearPayoff

private lemma isMixedNashEquilibrium_imp_isSaddlePointOn
    (σ : ∀ b : Bool, Convexity.StdSimplex ℝ (twoPlayerSpace (Fin 3) (Fin 3) b))
    (hσ : GameTheory.IsMixedNashEquilibrium
      (twoPlayerMatrixPayoff penaltyMatrix penaltyGoalMatrix) σ) :
    IsSaddlePointOn Set.univ Set.univ
      (GameTheory.matrixBilinearPayoff fun i j ↦ -penaltyMatrix i j) (σ true) (σ false) := by
  classical
  rw [GameTheory.isMixedNashEquilibrium_iff, Bool.forall_bool] at hσ
  intro p _ q _
  have h0 := hσ.2 p
  rw [mixedPayoff_twoPlayerMatrixPayoff_true, mixedPayoff_twoPlayerMatrixPayoff_true] at h0
  simp only [Function.update_self, Function.update_of_ne (by decide : false ≠ true)] at h0
  have h1 := hσ.1 q
  rw [mixedPayoff_twoPlayerMatrixPayoff_false, mixedPayoff_twoPlayerMatrixPayoff_false] at h1
  simp only [Function.update_self, Function.update_of_ne (by decide : true ≠ false)] at h1
  simp only [GameTheory.matrixBilinearPayoff_apply]
  have h_rewrite_row (u : Convexity.StdSimplex ℝ (Fin 3)) (v : Convexity.StdSimplex ℝ (Fin 3)) :
      ∑ i : Fin 3, ∑ j : Fin 3, u.weights i * (-penaltyMatrix i j) * v.weights j =
        -dotProduct (fun i ↦ u.weights i) (penaltyMatrix.mulVec fun j ↦ v.weights j) := by
    simp only [dotProduct, Matrix.mulVec, neg_mul, mul_neg, Finset.sum_neg_distrib,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h_rewrite_col (u : Convexity.StdSimplex ℝ (Fin 3)) (v : Convexity.StdSimplex ℝ (Fin 3)) :
      ∑ i : Fin 3, ∑ j : Fin 3, u.weights i * (-penaltyMatrix i j) * v.weights j =
        dotProduct (fun j ↦ v.weights j)
          (penaltyGoalMatrix.mulVec fun i ↦ u.weights i) := by
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, penaltyGoalMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h_rewrite_col (σ true) q, h_rewrite_row p (σ false)]
  have h_mid :
      -dotProduct (fun i ↦ (σ true).weights i)
        (penaltyMatrix.mulVec fun j ↦ (σ false).weights j) =
      dotProduct (fun j ↦ (σ false).weights j)
        (penaltyGoalMatrix.mulVec fun i ↦ (σ true).weights i) := by
    rw [← h_rewrite_row (σ true) (σ false), h_rewrite_col (σ true) (σ false)]
  linarith

private lemma solve_penaltyMatrix_mulVec_eq {y : Fin 3 → ℝ}
    (h0 : penaltyMatrix.mulVec y 0 = penaltyGameValue)
    (h1 : penaltyMatrix.mulVec y 1 = penaltyGameValue)
    (h2 : penaltyMatrix.mulVec y 2 = penaltyGameValue) :
    y = penaltyYStar := by
  rw [penaltyGameValue_def] at h0 h1 h2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    penaltyMatrix_00, penaltyMatrix_01, penaltyMatrix_02,
    penaltyMatrix_10, penaltyMatrix_11, penaltyMatrix_12,
    penaltyMatrix_20, penaltyMatrix_21, penaltyMatrix_22] at h0 h1 h2
  ext j
  fin_cases j <;> simp <;> linarith

private lemma solve_penaltyMatrix_transpose_mulVec_eq {x : Fin 3 → ℝ}
    (h0 : penaltyMatrixᵀ.mulVec x 0 = penaltyGameValue)
    (h1 : penaltyMatrixᵀ.mulVec x 1 = penaltyGameValue)
    (h2 : penaltyMatrixᵀ.mulVec x 2 = penaltyGameValue) :
    x = penaltyXStar := by
  rw [penaltyGameValue_def] at h0 h1 h2
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
    penaltyMatrix_00, penaltyMatrix_01, penaltyMatrix_02,
    penaltyMatrix_10, penaltyMatrix_11, penaltyMatrix_12,
    penaltyMatrix_20, penaltyMatrix_21, penaltyMatrix_22] at h0 h1 h2
  ext i
  fin_cases i <;> simp <;> linarith

/-- Uniqueness of the mixed Nash equilibrium in the penalty shootout game: every mixed Nash
equilibrium `σ` has component weight vectors equal to `(penaltyXStar, penaltyYStar)`. -/
theorem penalty_unique_mixedNashEquilibrium
    (σ : ∀ b : Bool, Convexity.StdSimplex ℝ (twoPlayerSpace (Fin 3) (Fin 3) b))
    (hσ : GameTheory.IsMixedNashEquilibrium
      (twoPlayerMatrixPayoff penaltyMatrix penaltyGoalMatrix) σ) :
    (fun i ↦ (σ true).weights i) = penaltyXStar ∧
      (fun j ↦ (σ false).weights j) = penaltyYStar := by
  let pStar := simplexSetToStdSimplex penalty_isInteriorEquilibrium.1
  let qStar := simplexSetToStdSimplex penalty_isInteriorEquilibrium.2.1
  have hs_star := penalty_isSaddlePointOn
  have hs_sig := isMixedNashEquilibrium_imp_isSaddlePointOn σ hσ
  obtain ⟨hs_star_sig, hs_sig_star, hval_1, hval_2, _⟩ :=
    GameTheory.isSaddlePointOn_rectangular_value
      (Set.mem_univ pStar) (Set.mem_univ qStar)
      (Set.mem_univ (σ true)) (Set.mem_univ (σ false)) hs_star hs_sig
  have hval_star :
      GameTheory.matrixBilinearPayoff (fun i j ↦ -penaltyMatrix i j) pStar qStar =
        -penaltyGameValue := by
    simp only [GameTheory.matrixBilinearPayoff_apply, pStar, qStar,
      simplexSetToStdSimplex_weights_apply]
    have hdot := penalty_expected_payoffs.1
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at hdot ⊢
    linarith
  have h_Ay_le : ∀ i : Fin 3, penaltyMatrix.mulVec (fun j ↦ (σ false).weights j) i ≤
      penaltyGameValue := by
    intro i
    have hle := hs_star_sig (Convexity.StdSimplex.single i) (Set.mem_univ _)
      (σ false) (Set.mem_univ _)
    rw [GameTheory.matrixBilinearPayoff_single_left, ← hval_1, hval_star] at hle
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hle ⊢
    linarith
  have h_Ay_dot :
      ∑ i : Fin 3, penaltyXStar i *
        (penaltyGameValue - penaltyMatrix.mulVec (fun j ↦ (σ false).weights j) i) = 0 := by
    have heq := hval_1.symm.trans hval_star
    simp only [GameTheory.matrixBilinearPayoff_apply, pStar,
      simplexSetToStdSimplex_weights_apply] at heq
    have hxsum : ∑ i : Fin 3, penaltyXStar i = 1 :=
      (GameTheory.mem_simplexSet_iff.mp penalty_isInteriorEquilibrium.1).2
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hxsum, one_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] at heq ⊢
    linarith
  have h_Ay_eq : ∀ i : Fin 3, penaltyMatrix.mulVec (fun j ↦ (σ false).weights j) i =
      penaltyGameValue := by
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        0 ≤ penaltyXStar i *
          (penaltyGameValue - penaltyMatrix.mulVec (fun j ↦ (σ false).weights j) i) := by
      intro i _
      exact mul_nonneg (le_of_lt (penalty_isInteriorEquilibrium.2.2.1 i))
        (sub_nonneg.mpr (h_Ay_le i))
    rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at h_Ay_dot
    intro i
    rcases mul_eq_zero.mp (h_Ay_dot i (Finset.mem_univ i)) with hx0 | hdiff0
    · exact absurd hx0 (ne_of_gt (penalty_isInteriorEquilibrium.2.2.1 i))
    · linarith
  have h_ATx_ge : ∀ j : Fin 3, penaltyGameValue ≤
      penaltyMatrixᵀ.mulVec (fun i ↦ (σ true).weights i) j := by
    intro j
    calc penaltyGameValue
        = -GameTheory.matrixBilinearPayoff (fun i j ↦ -penaltyMatrix i j) (σ true) qStar := by
          rw [← hval_2, ← hval_1, hval_star, neg_neg]
      _ ≤ -GameTheory.matrixBilinearPayoff (fun i j ↦ -penaltyMatrix i j)
            (σ true) (Convexity.StdSimplex.single j) :=
          neg_le_neg (hs_sig_star (σ true) (Set.mem_univ _)
            (Convexity.StdSimplex.single j) (Set.mem_univ _))
      _ = penaltyMatrixᵀ.mulVec (fun i ↦ (σ true).weights i) j := by
          rw [GameTheory.matrixBilinearPayoff_single_right]
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
          ring
  have h_ATx_dot :
      ∑ j : Fin 3, penaltyYStar j *
        (penaltyMatrixᵀ.mulVec (fun i ↦ (σ true).weights i) j - penaltyGameValue) = 0 := by
    have heq := (hval_1.trans hval_2).symm.trans hval_star
    simp only [GameTheory.matrixBilinearPayoff_apply, qStar,
      simplexSetToStdSimplex_weights_apply] at heq
    have hysum : ∑ j : Fin 3, penaltyYStar j = 1 :=
      (GameTheory.mem_simplexSet_iff.mp penalty_isInteriorEquilibrium.2.1).2
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hysum, one_mul,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three] at heq ⊢
    linarith
  have h_ATx_eq : ∀ j : Fin 3, penaltyMatrixᵀ.mulVec (fun i ↦ (σ true).weights i) j =
      penaltyGameValue := by
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
        0 ≤ penaltyYStar j *
          (penaltyMatrixᵀ.mulVec (fun i ↦ (σ true).weights i) j - penaltyGameValue) := by
      intro j _
      exact mul_nonneg (le_of_lt (penalty_isInteriorEquilibrium.2.2.2.1 j))
        (sub_nonneg.mpr (h_ATx_ge j))
    rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at h_ATx_dot
    intro j
    rcases mul_eq_zero.mp (h_ATx_dot j (Finset.mem_univ j)) with hy0 | hdiff0
    · exact absurd hy0 (ne_of_gt (penalty_isInteriorEquilibrium.2.2.2.1 j))
    · linarith
  exact ⟨solve_penaltyMatrix_transpose_mulVec_eq (h_ATx_eq 0) (h_ATx_eq 1) (h_ATx_eq 2),
    solve_penaltyMatrix_mulVec_eq (h_Ay_eq 0) (h_Ay_eq 1) (h_Ay_eq 2)⟩

/-- Componentwise three-decimal approximations of `penaltyXStar`, `penaltyYStar`, and
`penaltyGameValue` reported in Section 5 and Tables 1–2 of `main.tex`. -/
theorem penalty_equilibrium_approx :
    |penaltyXStar 0 - 503 / 1000| < 1 / 1000 ∧
    |penaltyXStar 1 - 422 / 1000| < 1 / 1000 ∧
    |penaltyXStar 2 - 75 / 1000| < 1 / 1000 ∧
    |penaltyYStar 0 - 416 / 1000| < 1 / 1000 ∧
    |penaltyYStar 1 - 276 / 1000| < 1 / 1000 ∧
    |penaltyYStar 2 - 308 / 1000| < 1 / 1000 ∧
    |penaltyGameValue - 436 / 1000| < 1 / 1000 := by
  rw [penaltyGameValue_def]
  simp only [penaltyXStar_0, penaltyXStar_1, penaltyXStar_2,
    penaltyYStar_0, penaltyYStar_1, penaltyYStar_2]
  norm_num

end EquilibriumAndUniqueness

section ErrataCounterexamples

/-- Counterexample for Erratum 1 (`arXiv:2508.12583v1`, Section 3): the pure-strategy pair
`(Pi.single 0 1, Pi.single 0 1)` is a rest point of the replicator vector field (Equations (4)–(5))
but violates the indifference condition (Equation (6)). -/
theorem erratum_pure_strategy_not_indifference :
    (bimatrixReplicatorVecField₁ penaltyMatrix (Pi.single 0 1) (Pi.single 0 1) = 0 ∧
      bimatrixReplicatorVecField₂ penaltyGoalMatrix (Pi.single 0 1) (Pi.single 0 1) = 0) ∧
    penaltyMatrix.mulVec (Pi.single 0 1) 1 ≠
      dotProduct (Pi.single 0 1) (penaltyMatrix.mulVec (Pi.single 0 1)) := by
  refine ⟨bimatrixReplicatorVecField_pi_single penaltyMatrix penaltyGoalMatrix 0 0, ?_⟩
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Counterexample for Erratum 2 (`arXiv:2508.12583v1`, Section 4, Proof 1): at the Figure 2
simplex state `x = ![51/100, 42/100, 7/100]` and `y = ![42/100, 27/100, 31/100]`, the true
Kullback–Leibler Lyapunov time derivative along the zero-sum replicator flow vanishes (`= 0`),
whereas the unsimplified expression `-(x^* - x)^T A (y - y^*)` in Proof 1 is strictly nonzero. -/
theorem erratum_kl_derivative_formula_mismatch :
    let x : Fin 3 → ℝ := ![51 / 100, 42 / 100, 7 / 100]
    let y : Fin 3 → ℝ := ![42 / 100, 27 / 100, 31 / 100]
    x ∈ GameTheory.simplexSet (Fin 3) ∧
    y ∈ GameTheory.simplexSet (Fin 3) ∧
    -(dotProduct penaltyXStar (bimatrixPayoffDiff₁ penaltyMatrix x y) +
      dotProduct penaltyYStar (bimatrixPayoffDiff₂ penaltyGoalMatrix x y)) = 0 ∧
    -dotProduct (penaltyXStar - x) (penaltyMatrix.mulVec (y - penaltyYStar)) ≠ 0 := by
  intro x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [GameTheory.mem_simplexSet_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [x] <;> norm_num
    · simp [x, Fin.sum_univ_three]; norm_num
  · rw [GameTheory.mem_simplexSet_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · fin_cases j <;> simp [y] <;> norm_num
    · simp [y, Fin.sum_univ_three]; norm_num
  · simp only [dotProduct, Matrix.mulVec, bimatrixPayoffDiff₁_apply, bimatrixPayoffDiff₂_apply,
      Fin.sum_univ_three, x, y, penaltyXStar_0, penaltyXStar_1, penaltyXStar_2,
      penaltyYStar_0, penaltyYStar_1, penaltyYStar_2, penaltyGoalMatrix_apply,
      penaltyMatrix_00, penaltyMatrix_01, penaltyMatrix_02,
      penaltyMatrix_10, penaltyMatrix_11, penaltyMatrix_12,
      penaltyMatrix_20, penaltyMatrix_21, penaltyMatrix_22,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  · simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Fin.sum_univ_three, x, y,
      penaltyXStar_0, penaltyXStar_1, penaltyXStar_2,
      penaltyYStar_0, penaltyYStar_1, penaltyYStar_2,
      penaltyMatrix_00, penaltyMatrix_01, penaltyMatrix_02,
      penaltyMatrix_10, penaltyMatrix_11, penaltyMatrix_12,
      penaltyMatrix_20, penaltyMatrix_21, penaltyMatrix_22,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num

/-- Unparenthesized feedback-linearization control formula
`-x_i (A y)_i + x^T A y - k_i (x_i - x_i^*)` appearing in Equations (12)–(14) of
`arXiv:2508.12583v1`. -/
@[nolint defsWithUnderscore]
noncomputable def unparenthesizedFlControl₁ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₂ ℝ) (xStar : ι₁ → ℝ) (k : ι₁ → ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (i : ι₁) : ℝ :=
  -x i * A.mulVec y i + dotProduct x (A.mulVec y) - k i * (x i - xStar i)

lemma unparenthesizedFlControl₁_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₂ ℝ) (xStar : ι₁ → ℝ) (k : ι₁ → ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    unparenthesizedFlControl₁ A xStar k x y =
      fun i ↦ -x i * A.mulVec y i + dotProduct x (A.mulVec y) - k i * (x i - xStar i) := by
  funext i
  rw [unparenthesizedFlControl₁]

/-- Counterexample for Erratum 3 (`arXiv:2508.12583v1`, Section 6, Equations (12)–(14)): at
`(penaltyXStar, penaltyYStar)` with gain `k = fun _ ↦ 1 / 2`, the unparenthesized control
`unparenthesizedFlControl₁` fails to cancel the replicator drift into `closedLoopVecField₁` and
has nonzero component sum (`807 / 925 ≠ 0`), breaking simplex invariance. -/
theorem erratum_unparenthesized_fl_control_mismatch :
    let k : Fin 3 → ℝ := fun _ ↦ 1 / 2
    controlledReplicatorVecField₁ penaltyMatrix penaltyXStar penaltyYStar
        (unparenthesizedFlControl₁ penaltyMatrix penaltyXStar k penaltyXStar penaltyYStar) ≠
      closedLoopVecField₁ penaltyXStar k penaltyXStar ∧
    (∑ i : Fin 3,
      unparenthesizedFlControl₁ penaltyMatrix penaltyXStar k penaltyXStar penaltyYStar i) ≠ 0 := by
  intro k
  refine ⟨?_, ?_⟩
  · intro hfun
    have h0 := congrFun hfun 0
    simp only [controlledReplicatorVecField₁_apply, unparenthesizedFlControl₁,
      closedLoopVecField₁_apply, penaltyMatrix_mulVec_yStar, penalty_expected_payoffs.1,
      penaltyGameValue_def, penaltyXStar_0, k] at h0
    norm_num at h0
  · simp only [unparenthesizedFlControl₁, Fin.sum_univ_three, penaltyMatrix_mulVec_yStar,
      penalty_expected_payoffs.1, penaltyGameValue_def,
      penaltyXStar_0, penaltyXStar_1, penaltyXStar_2, k]
    norm_num

end ErrataCounterexamples

end

end Papers.arxiv_2508_12583
