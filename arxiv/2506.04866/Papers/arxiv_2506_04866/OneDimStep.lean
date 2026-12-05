module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. V. Pletnev, "On the construction of a
   gradient method of quadratic optimization, optimal from the point of view of minimizing the
   distance to the exact solution", arXiv:2506.04866 (v1), https://arxiv.org/abs/2506.04866.
   Original paper copyright (c) 2025 N. V. Pletnev (© 2025 г. Н.В. Плетнев), licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2506_04866.Basic

/-!
# One-Dimensional Minimal-Error Steps and Pythagorean Telescoping Series

This module formalizes the general one-dimensional minimal-error step and Pythagorean telescoping
convergence analysis of Section 3.1 of N. V. Pletnev, *On the construction of a gradient method of
quadratic optimization, optimal from the point of view of minimizing the distance to the exact
solution* (`arXiv:2506.04866v1`, equations `\label{step}`, and
`\label{limNorm2}`), under standard Lean axioms.

## Main declarations

* **1D minimal-error step**: `minErrorStepSize`, `minErrorDirStep`,
  `norm_add_smul_sub_sq_eq`, `norm_add_smul_sub_sq_eq_minErrorDirStep`,
  `isLeast_norm_add_smul_sub_sq`, `isLeast_Ici_norm_add_smul_sub_sq`,
  `norm_add_smul_sub_sq_eq_minErrorDirStep_iff`, `inner_minErrorDirStep_sub_right`,
  `norm_minErrorDirStep_sub_sq`, `norm_minErrorDirStep_sub_sq_eq_sub_div`.
* **Pythagorean telescoping and series criteria**:
  `sub_norm_sub_sq_eq_sum_range_of_pythagorean`, `antitone_norm_sub_sq_of_pythagorean`,
  `antitone_norm_sub_of_pythagorean`, `summable_norm_succ_sub_sq_of_pythagorean`,
  `tsum_norm_succ_sub_sq_le_of_pythagorean`, `tendsto_norm_sub_sq_of_pythagorean`,
  `tsum_norm_succ_sub_sq_eq_iff_tendsto_norm_sub_sq_zero`,
  `tsum_norm_succ_sub_sq_eq_iff_tendsto`, `tendsto_norm_succ_sub_zero_of_pythagorean`,
  `frequently_norm_succ_sub_lt_mul_sqrt_of_pythagorean`,
  `tendsto_sqrt_mul_inf_norm_succ_sub_zero_of_pythagorean`,
  `tendsto_sqrt_mul_norm_succ_sub_zero_of_pythagorean_of_antitone`, together with their
  `minErrorDirStep` sequence specializations and the non-monotone counterexample
  `exists_minErrorDirStep_seq_not_tendsto_sqrt_mul_norm_succ_sub`.

## Source correspondence

Read against `arXiv:2506.04866v1` (`main.tex`):

* Section 3.1, and four bullets
  (`main.tex` lines 111–142): `minErrorStepSize`, `minErrorDirStep`,
  `isLeast_Ici_norm_add_smul_sub_sq`, `norm_minErrorDirStep_sub_sq`,
  `tendsto_norm_sub_sq_of_minErrorDirStep`,
  `tsum_norm_succ_sub_sq_eq_iff_tendsto_of_minErrorDirStep`,
  `tendsto_norm_succ_sub_zero_of_minErrorDirStep`,
  `frequently_norm_succ_sub_lt_mul_sqrt_of_minErrorDirStep`,
  `tendsto_sqrt_mul_inf_norm_succ_sub_zero_of_minErrorDirStep`,
  `tendsto_sqrt_mul_norm_succ_sub_zero_of_minErrorDirStep_of_antitone`.

## Formalization Notes

* **Step-length decay from series comparison (`arXiv:2506.04866v1`, Section 3.1, fourth bullet
  after eq. (6), `main.tex` line 141)**: square-summability `∑' k, ‖q (k + 1) - q k‖ ^ 2 < ∞`
  implies `‖q (k + 1) - q k‖ → 0`, `∃ᶠ k in atTop, ‖q (k + 1) - q k‖ < ε * √(x k)` for every
  positive non-summable sequence `x`, and `√k * min_{j ≤ k} ‖q (j + 1) - q j‖ → 0`, whereas
  pointwise `√k * ‖q (k + 1) - q k‖ → 0` requires step-norm monotonicity (Olivier's theorem) and
  fails for general strongly convergent 1D minimal-error directional sequences
  (`exists_minErrorDirStep_seq_not_tendsto_sqrt_mul_norm_succ_sub`).
-/

public section

namespace Papers.arxiv_2506_04866

open Filter Topology
open scoped InnerProductSpace NNReal

/-! ### 1. One-Dimensional Minimal-Error Step -/

section MinErrorDirStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact 1D error-minimizing step length `-⟪q - q_star, s⟫ / ‖s‖ ^ 2` from `q` along direction `s`
toward `q_star` (equal to `0` when `s = 0`). -/
noncomputable def minErrorStepSize (q_star q s : H) : ℝ :=
  -⟪q - q_star, s⟫_ℝ / ‖s‖ ^ 2

theorem minErrorStepSize_def (q_star q s : H) :
    minErrorStepSize q_star q s = -⟪q - q_star, s⟫_ℝ / ‖s‖ ^ 2 := by rfl

@[simp, grind =]
theorem minErrorStepSize_zero_right (q_star q : H) : minErrorStepSize q_star q 0 = 0 := by
  simp [minErrorStepSize_def]

@[simp, grind =]
theorem minErrorStepSize_self (q_star s : H) : minErrorStepSize q_star q_star s = 0 := by
  simp [minErrorStepSize_def]

/-- Reversing the search direction `s` negates `minErrorStepSize`. -/
theorem minErrorStepSize_neg_right (q_star q s : H) :
    minErrorStepSize q_star q (-s) = -minErrorStepSize q_star q s := by
  rw [minErrorStepSize_def, minErrorStepSize_def, inner_neg_right, neg_neg, norm_neg]
  ring

/-- When `s` forms a non-acute angle with `q_star - q` (`⟪q - q_star, s⟫ ≤ 0`), the minimal-error
step size is nonnegative. -/
theorem minErrorStepSize_nonneg_of_inner_nonpos {q_star q s : H} (hs : ⟪q - q_star, s⟫_ℝ ≤ 0) :
    0 ≤ minErrorStepSize q_star q s :=
  div_nonneg (neg_nonneg.mpr hs) (sq_nonneg _)

/-- Exact 1D minimal-error update `q + minErrorStepSize q_star q s • s`. -/
noncomputable def minErrorDirStep (q_star q s : H) : H :=
  q + minErrorStepSize q_star q s • s

theorem minErrorDirStep_def (q_star q s : H) :
    minErrorDirStep q_star q s = q + minErrorStepSize q_star q s • s := by rfl

@[simp, grind =]
theorem minErrorDirStep_zero_right (q_star q : H) : minErrorDirStep q_star q 0 = q := by
  simp [minErrorDirStep_def]

@[simp, grind =]
theorem minErrorDirStep_self (q_star s : H) : minErrorDirStep q_star q_star s = q_star := by
  simp [minErrorDirStep_def]

/-- Invariance of `minErrorDirStep` under reversing the search direction `s`. -/
theorem minErrorDirStep_neg_right (q_star q s : H) :
    minErrorDirStep q_star q (-s) = minErrorDirStep q_star q s := by
  rw [minErrorDirStep_def, minErrorStepSize_neg_right, neg_smul, smul_neg, neg_neg,
    minErrorDirStep_def]

/-- Step displacement `minErrorDirStep q_star q s - q = minErrorStepSize q_star q s • s`. -/
theorem minErrorDirStep_sub_self (q_star q s : H) :
    minErrorDirStep q_star q s - q = minErrorStepSize q_star q s • s :=
  add_sub_cancel_left _ _

/-- Quadratic expansion of `‖q + α • s - q_star‖ ^ 2` along the line `α ↦ q + α • s`. -/
theorem norm_add_smul_sub_sq_eq (q_star q s : H) (α : ℝ) :
    ‖q + α • s - q_star‖ ^ 2 =
      ‖q - q_star‖ ^ 2 + 2 * α * ⟪q - q_star, s⟫_ℝ + α ^ 2 * ‖s‖ ^ 2 := by
  have hrew : q + α • s - q_star = (q - q_star) + α • s := by abel
  rw [hrew, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Orthogonality of the post-step error `minErrorDirStep q_star q s - q_star` to the search
direction `s`. -/
theorem inner_minErrorDirStep_sub_right (q_star q s : H) :
    ⟪minErrorDirStep q_star q s - q_star, s⟫_ℝ = 0 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have hsn : ‖s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hs)
    rw [minErrorDirStep_def, show q + minErrorStepSize q_star q s • s - q_star =
      (q - q_star) + minErrorStepSize q_star q s • s by abel,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, minErrorStepSize_def,
      div_mul_cancel₀ _ hsn, add_neg_cancel]

/-- Completion of the square for `‖q + α • s - q_star‖ ^ 2` around `minErrorStepSize q_star q s`. -/
theorem norm_add_smul_sub_sq_eq_minErrorDirStep (q_star q s : H) (α : ℝ) :
    ‖q + α • s - q_star‖ ^ 2 =
      ‖minErrorDirStep q_star q s - q_star‖ ^ 2 +
        (α - minErrorStepSize q_star q s) ^ 2 * ‖s‖ ^ 2 := by
  have hrew : q + α • s - q_star =
      (minErrorDirStep q_star q s - q_star) + (α - minErrorStepSize q_star q s) • s := by
    rw [minErrorDirStep_def, sub_smul]; abel
  rw [hrew, norm_add_sq_real, real_inner_smul_right, inner_minErrorDirStep_sub_right, mul_zero,
    mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Unconstrained 1D optimality: `‖minErrorDirStep q_star q s - q_star‖ ^ 2` is the least value of
`α ↦ ‖q + α • s - q_star‖ ^ 2` over `ℝ`. -/
theorem isLeast_norm_add_smul_sub_sq (q_star q s : H) :
    IsLeast (Set.range fun α : ℝ ↦ ‖q + α • s - q_star‖ ^ 2)
      (‖minErrorDirStep q_star q s - q_star‖ ^ 2) :=
  ⟨⟨minErrorStepSize q_star q s, rfl⟩, by
    rintro _ ⟨α, rfl⟩
    dsimp only
    rw [norm_add_smul_sub_sq_eq_minErrorDirStep]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))⟩

/-- Nonnegative-ray 1D optimality: when `⟪q - q_star, s⟫ ≤ 0`,
`‖minErrorDirStep q_star q s - q_star‖ ^ 2` is the least value of `α ↦ ‖q + α • s - q_star‖ ^ 2`
over `α ∈ Set.Ici 0`. -/
theorem isLeast_Ici_norm_add_smul_sub_sq {q_star q s : H} (hs : ⟪q - q_star, s⟫_ℝ ≤ 0) :
    IsLeast ((fun α : ℝ ↦ ‖q + α • s - q_star‖ ^ 2) '' Set.Ici 0)
      (‖minErrorDirStep q_star q s - q_star‖ ^ 2) :=
  ⟨⟨minErrorStepSize q_star q s, minErrorStepSize_nonneg_of_inner_nonpos hs, rfl⟩, by
    rintro _ ⟨α, -, rfl⟩
    dsimp only
    rw [norm_add_smul_sub_sq_eq_minErrorDirStep]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))⟩

/-- Uniqueness of the 1D minimal-error step size when `s ≠ 0`. -/
theorem norm_add_smul_sub_sq_eq_minErrorDirStep_iff {q_star q s : H} (hs : s ≠ 0) (α : ℝ) :
    ‖q + α • s - q_star‖ ^ 2 = ‖minErrorDirStep q_star q s - q_star‖ ^ 2 ↔
      α = minErrorStepSize q_star q s := by
  rw [norm_add_smul_sub_sq_eq_minErrorDirStep, add_eq_left, mul_eq_zero,
    or_iff_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hs)), sq_eq_zero_iff, sub_eq_zero]

/-- Strict optimality of `minErrorStepSize q_star q s` when `s ≠ 0` and
`α ≠ minErrorStepSize q_star q s`. -/
theorem norm_minErrorDirStep_sub_sq_lt {q_star q s : H} (hs : s ≠ 0) {α : ℝ}
    (hα : α ≠ minErrorStepSize q_star q s) :
    ‖minErrorDirStep q_star q s - q_star‖ ^ 2 < ‖q + α • s - q_star‖ ^ 2 := by
  rw [norm_add_smul_sub_sq_eq_minErrorDirStep, lt_add_iff_pos_right]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hα)) (sq_pos_of_pos (norm_pos_iff.mpr hs))

/-- Exact Pythagorean error decrease in terms of the step displacement
`minErrorDirStep q_star q s - q`. -/
theorem norm_minErrorDirStep_sub_sq (q_star q s : H) :
    ‖minErrorDirStep q_star q s - q_star‖ ^ 2 =
      ‖q - q_star‖ ^ 2 - ‖minErrorDirStep q_star q s - q‖ ^ 2 := by
  have h0 := norm_add_smul_sub_sq_eq_minErrorDirStep q_star q s 0
  rw [zero_smul, add_zero, zero_sub, neg_sq] at h0
  have hstep : ‖minErrorDirStep q_star q s - q‖ ^ 2 =
      minErrorStepSize q_star q s ^ 2 * ‖s‖ ^ 2 := by
    rw [minErrorDirStep_sub_self, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith

/-- Explicit inner-product quotient form of the 1D minimal-error squared-distance decrease. -/
theorem norm_minErrorDirStep_sub_sq_eq_sub_div (q_star q s : H) :
    ‖minErrorDirStep q_star q s - q_star‖ ^ 2 =
      ‖q - q_star‖ ^ 2 - ⟪q - q_star, s⟫_ℝ ^ 2 / ‖s‖ ^ 2 := by
  rw [norm_minErrorDirStep_sub_sq, minErrorDirStep_sub_self, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, minErrorStepSize_def]
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have hsn : ‖s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hs)
    field_simp

end MinErrorDirStep

/-! ### 2. Pythagorean Telescoping and Directional Sequence Theory -/

section PythagoreanTelescoping

variable {H : Type*} [NormedAddCommGroup H]

private lemma tendsto_sqrt_mul_inf_zero_of_summable_sq {a : ℕ → ℝ} (ha_nn : ∀ j, 0 ≤ a j)
    (hsum : Summable (fun j ↦ a j ^ 2)) :
    Tendsto (fun k : ℕ ↦ Real.sqrt (k : ℝ) *
      (Finset.Iic k).inf' Finset.nonempty_Iic a) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε ^ 2 / 2 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum.hasSum.tendsto_sum_nat (ε ^ 2 / 2) hε2
  refine ⟨2 * N, fun k hk ↦ ?_⟩
  set mk := (Finset.Iic k).inf' Finset.nonempty_Iic a
  have hmk_nn : 0 ≤ mk := Finset.le_inf' Finset.nonempty_Iic a fun j _ ↦ ha_nn j
  have hSN : dist (∑ j ∈ Finset.range N, a j ^ 2) (∑' j, a j ^ 2) < ε ^ 2 / 2 := hN N le_rfl
  rw [Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _))] at hSN
  have hSk : ∑ j ∈ Finset.range (k + 1), a j ^ 2 ≤ ∑' j, a j ^ 2 :=
    hsum.sum_le_tsum (Finset.range (k + 1)) fun _ _ ↦ sq_nonneg _
  have hsplit := Finset.sum_range_add_sum_Ico (fun j ↦ a j ^ 2) (by omega : N ≤ k + 1)
  have htail : ∑ j ∈ Finset.Ico N (k + 1), a j ^ 2 < ε ^ 2 / 2 := by linarith
  have hlow : ((k + 1 - N : ℕ) : ℝ) * mk ^ 2 ≤ ∑ j ∈ Finset.Ico N (k + 1), a j ^ 2 := by
    calc ((k + 1 - N : ℕ) : ℝ) * mk ^ 2
        = ∑ _j ∈ Finset.Ico N (k + 1), mk ^ 2 := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Ico N (k + 1), a j ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ pow_le_pow_left₀ hmk_nn
            (Finset.inf'_le a (Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2))) 2
  have hk_le : (k : ℝ) ≤ 2 * ((k + 1 - N : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k ≤ 2 * (k + 1 - N))
  have hprod_sq : (Real.sqrt (k : ℝ) * mk) ^ 2 < ε ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    calc (k : ℝ) * mk ^ 2
        ≤ 2 * ((k + 1 - N : ℕ) : ℝ) * mk ^ 2 :=
          mul_le_mul_of_nonneg_right hk_le (sq_nonneg mk)
      _ = 2 * (((k + 1 - N : ℕ) : ℝ) * mk ^ 2) := by ring
      _ ≤ 2 * ∑ j ∈ Finset.Ico N (k + 1), a j ^ 2 := by gcongr
      _ < 2 * (ε ^ 2 / 2) := by linarith
      _ = ε ^ 2 := by ring
  have hprod_nn : 0 ≤ Real.sqrt (k : ℝ) * mk := mul_nonneg (Real.sqrt_nonneg _) hmk_nn
  rw [dist_zero_right, Real.norm_of_nonneg hprod_nn, ← Real.sqrt_sq hprod_nn, ← Real.sqrt_sq hε.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hprod_sq

/-- Finite telescoping identity for any sequence `q : ℕ → H` satisfying the Pythagorean step
relation `‖q (k + 1) - q_star‖ ^ 2 = ‖q k - q_star‖ ^ 2 - ‖q (k + 1) - q k‖ ^ 2`. -/
theorem sub_norm_sub_sq_eq_sum_range_of_pythagorean {q : ℕ → H} {q_star : H}
    (hpyth : ∀ k, ‖q (k + 1) - q_star‖ ^ 2 = ‖q k - q_star‖ ^ 2 - ‖q (k + 1) - q k‖ ^ 2)
    (n : ℕ) :
    ‖q 0 - q_star‖ ^ 2 - ‖q n - q_star‖ ^ 2 =
      ∑ k ∈ Finset.range n, ‖q (k + 1) - q k‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih, hpyth n]; ring

/-- Squared distance `‖q n - q_star‖ ^ 2` is antitone along any Pythagorean step sequence. -/
theorem antitone_norm_sub_sq_of_pythagorean {q : ℕ → H} {q_star : H}
    (hpyth : ∀ k, ‖q (k + 1) - q_star‖ ^ 2 = ‖q k - q_star‖ ^ 2 - ‖q (k + 1) - q k‖ ^ 2) :
    Antitone (fun n ↦ ‖q n - q_star‖ ^ 2) :=
  antitone_nat_of_succ_le fun k ↦ by rw [hpyth k]; exact sub_le_self _ (sq_nonneg _)

/-- Distance `‖q n - q_star‖` is antitone along any Pythagorean step sequence. -/
theorem antitone_norm_sub_of_pythagorean {q : ℕ → H} {q_star : H}
    (hpyth : ∀ k, ‖q (k + 1) - q_star‖ ^ 2 = ‖q k - q_star‖ ^ 2 - ‖q (k + 1) - q k‖ ^ 2) :
    Antitone (fun n ↦ ‖q n - q_star‖) :=
  antitone_nat_of_succ_le fun k ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (antitone_norm_sub_sq_of_pythagorean hpyth (Nat.le_succ k))

/-- Square-summability of consecutive step displacements `‖q (k + 1) - q k‖ ^ 2` along any
Pythagorean step sequence. -/
theorem summable_norm_succ_sub_sq_of_pythagorean {q : ℕ → H} {q_star : H}
    (hpyth : ∀ k, ‖q (k + 1) - q_star‖ ^ 2 = ‖q k - q_star‖ ^ 2 - ‖q (k + 1) - q k‖ ^ 2) :
    Summable (fun k ↦ ‖q (k + 1) - q k‖ ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ sq_nonneg _) fun n ↦ by
    rw [← sub_norm_sub_sq_eq_sum_range_of_pythagorean hpyth n]
    exact sub_le_self _ (sq_nonneg _)

/-- Total squared step-length bound `∑' k, ‖q (k + 1) - q k‖ ^ 2 ≤ ‖q 0 - q_star‖ ^ 2` along any
Pythagorean step sequence. -/
theorem tsum_norm_succ_sub_sq_le_of_pythagorean {q : ℕ → H} {q_star : H}
    (hpyth : ∀ k, ‖q (k + 1) - q_star‖ ^ 2 = ‖q k - q_star‖ ^ 2 - ‖q (k + 1) - q k‖ ^ 2) :
    ∑' k, ‖q (k + 1) - q k‖ ^ 2 ≤ ‖q 0 - q_star‖ ^ 2 :=
  (summable_norm_succ_sub_sq_of_pythagorean hpyth).tsum_le_of_sum_range_le fun n ↦ by
    rw [← sub_norm_sub_sq_eq_sum_range_of_pythagorean hpyth n]
    exact sub_le_self _ (sq_nonneg _)

/-- Exact asymptotic squared-error limit identity
`‖q n - q_star‖ ^ 2 → ‖q 0 - q_star‖ ^ 2 - ∑' k, ‖q (k + 1) - q k‖ ^ 2` along any Pythagorean step
sequence. -/
theorem tendsto_norm_sub_sq_of_pythagorean {q : ℕ → H} {q_star : H}
    (hpyth : ∀ k, ‖q (k + 1) - q_star‖ ^ 2 = ‖q k - q_star‖ ^ 2 - ‖q (k + 1) - q k‖ ^ 2) :
    Tendsto (fun n ↦ ‖q n - q_star‖ ^ 2) atTop
      (nhds (‖q 0 - q_star‖ ^ 2 - ∑' k, ‖q (k + 1) - q k‖ ^ 2)) := by
  have heq : (fun n ↦ ‖q n - q_star‖ ^ 2) =
      fun n ↦ ‖q 0 - q_star‖ ^ 2 - ∑ k ∈ Finset.range n, ‖q (k + 1) - q k‖ ^ 2 := by
    ext n; linarith [sub_norm_sub_sq_eq_sum_range_of_pythagorean hpyth n]
  rw [heq]
  exact tendsto_const_nhds.sub
    (summable_norm_succ_sub_sq_of_pythagorean hpyth).hasSum.tendsto_sum_nat

/-- Necessary and sufficient series-sum criterion for `‖q n - q_star‖ ^ 2 → 0` along any
Pythagorean step sequence. -/
theorem tsum_norm_succ_sub_sq_eq_iff_tendsto_norm_sub_sq_zero {q : ℕ → H} {q_star : H}
    (hpyth : ∀ k, ‖q (k + 1) - q_star‖ ^ 2 = ‖q k - q_star‖ ^ 2 - ‖q (k + 1) - q k‖ ^ 2) :
    ∑' k, ‖q (k + 1) - q k‖ ^ 2 = ‖q 0 - q_star‖ ^ 2 ↔
      Tendsto (fun n ↦ ‖q n - q_star‖ ^ 2) atTop (nhds 0) := by
  have ht := tendsto_norm_sub_sq_of_pythagorean hpyth
  refine ⟨fun hsum ↦ ?_, fun ht0 ↦ ?_⟩
  · simpa only [hsum, sub_self] using ht
  · linarith [tendsto_nhds_unique ht ht0]

/-- Necessary and sufficient series-sum criterion for strong convergence `q n → q_star` along any
Pythagorean step sequence. -/
theorem tsum_norm_succ_sub_sq_eq_iff_tendsto {q : ℕ → H} {q_star : H}
    (hpyth : ∀ k, ‖q (k + 1) - q_star‖ ^ 2 = ‖q k - q_star‖ ^ 2 - ‖q (k + 1) - q k‖ ^ 2) :
    ∑' k, ‖q (k + 1) - q k‖ ^ 2 = ‖q 0 - q_star‖ ^ 2 ↔ Tendsto q atTop (nhds q_star) := by
  refine (tsum_norm_succ_sub_sq_eq_iff_tendsto_norm_sub_sq_zero hpyth).trans
    (Iff.trans ?_ tendsto_iff_dist_tendsto_zero.symm)
  simp_rw [dist_eq_norm]
  refine ⟨fun hsq ↦ ?_, fun hn ↦ ?_⟩
  · simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  · simpa only [Function.comp_def, zero_pow two_ne_zero] using
      ((continuous_pow 2).tendsto (0 : ℝ)).comp hn

/-- Consecutive step lengths `‖q (k + 1) - q k‖` converge to `0` along any Pythagorean step
sequence. -/
theorem tendsto_norm_succ_sub_zero_of_pythagorean {q : ℕ → H} {q_star : H}
    (hpyth : ∀ k, ‖q (k + 1) - q_star‖ ^ 2 = ‖q k - q_star‖ ^ 2 - ‖q (k + 1) - q k‖ ^ 2) :
    Tendsto (fun k ↦ ‖q (k + 1) - q k‖) atTop (nhds 0) := by
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (summable_norm_succ_sub_sq_of_pythagorean hpyth).tendsto_atTop_zero.sqrt

/-- For every positive non-summable sequence `x : ℕ → ℝ` and every `ε > 0`, a Pythagorean step
sequence satisfies `‖q (k + 1) - q k‖ < ε * √(x k)` infinitely often. -/
theorem frequently_norm_succ_sub_lt_mul_sqrt_of_pythagorean {q : ℕ → H} {q_star : H}
    (hpyth : ∀ k, ‖q (k + 1) - q_star‖ ^ 2 = ‖q k - q_star‖ ^ 2 - ‖q (k + 1) - q k‖ ^ 2)
    {x : ℕ → ℝ} (hx_pos : ∀ k, 0 < x k) (hx_div : ¬ Summable x) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, ‖q (k + 1) - q k‖ < ε * Real.sqrt (x k) := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  push Not at hnot
  obtain ⟨K, hK⟩ := eventually_atTop.mp hnot
  have hshift_sum : Summable (fun n ↦ ‖q (n + K + 1) - q (n + K)‖ ^ 2) :=
    (summable_nat_add_iff K).mpr (summable_norm_succ_sub_sq_of_pythagorean hpyth)
  have hcmp : Summable (fun n ↦ ε ^ 2 * x (n + K)) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg ε) (hx_pos (n + K)).le)
      (fun n ↦ by
        have hle := pow_le_pow_left₀ (mul_nonneg hε.le (Real.sqrt_nonneg _))
          (hK (n + K) (Nat.le_add_left K n)) 2
        rwa [mul_pow, Real.sq_sqrt (hx_pos (n + K)).le] at hle)
      hshift_sum
  have hx_sum : Summable x :=
    (summable_mul_left_iff (pow_ne_zero 2 hε.ne')).mp ((summable_nat_add_iff K).mp hcmp)
  exact hx_div hx_sum

/-- Unconditional `o(1 / √k)` decay of the running minimum `min_{j ≤ k} ‖q (j + 1) - q j‖` along
any Pythagorean step sequence. -/
theorem tendsto_sqrt_mul_inf_norm_succ_sub_zero_of_pythagorean {q : ℕ → H} {q_star : H}
    (hpyth : ∀ k, ‖q (k + 1) - q_star‖ ^ 2 = ‖q k - q_star‖ ^ 2 - ‖q (k + 1) - q k‖ ^ 2) :
    Tendsto (fun k : ℕ ↦ Real.sqrt (k : ℝ) *
      (Finset.Iic k).inf' Finset.nonempty_Iic (fun j ↦ ‖q (j + 1) - q j‖)) atTop (nhds 0) :=
  tendsto_sqrt_mul_inf_zero_of_summable_sq (fun _ ↦ norm_nonneg _)
    (summable_norm_succ_sub_sq_of_pythagorean hpyth)

/-- Pointwise Olivier `o(1 / √k)` step-length rate `√k * ‖q (k + 1) - q k‖ → 0` for any Pythagorean
step sequence whose step norms `‖q (k + 1) - q k‖` are antitone. -/
theorem tendsto_sqrt_mul_norm_succ_sub_zero_of_pythagorean_of_antitone {q : ℕ → H} {q_star : H}
    (hpyth : ∀ k, ‖q (k + 1) - q_star‖ ^ 2 = ‖q k - q_star‖ ^ 2 - ‖q (k + 1) - q k‖ ^ 2)
    (hant : Antitone (fun k ↦ ‖q (k + 1) - q k‖)) :
    Tendsto (fun k : ℕ ↦ Real.sqrt (k : ℝ) * ‖q (k + 1) - q k‖) atTop (nhds 0) := by
  have hinf : ∀ k : ℕ, (Finset.Iic k).inf' Finset.nonempty_Iic (fun j ↦ ‖q (j + 1) - q j‖) =
      ‖q (k + 1) - q k‖ := fun k ↦
    le_antisymm (Finset.inf'_le _ (Finset.mem_Iic.mpr le_rfl))
      (Finset.le_inf' Finset.nonempty_Iic _ fun j hj ↦ hant (Finset.mem_Iic.mp hj))
  simpa only [hinf] using tendsto_sqrt_mul_inf_norm_succ_sub_zero_of_pythagorean hpyth

end PythagoreanTelescoping

section MinErrorDirStepSeq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every sequence generated by `q (k + 1) = minErrorDirStep q_star (q k) (s k)` satisfies the
Pythagorean step identity. -/
theorem norm_succ_sub_sq_of_minErrorDirStep {q s : ℕ → H} {q_star : H}
    (hstep : ∀ k, q (k + 1) = minErrorDirStep q_star (q k) (s k)) (k : ℕ) :
    ‖q (k + 1) - q_star‖ ^ 2 = ‖q k - q_star‖ ^ 2 - ‖q (k + 1) - q k‖ ^ 2 := by
  rw [hstep k, norm_minErrorDirStep_sub_sq]

/-- Finite telescoping identity for a 1D minimal-error directional sequence. -/
theorem sub_norm_sub_sq_eq_sum_range_of_minErrorDirStep {q s : ℕ → H} {q_star : H}
    (hstep : ∀ k, q (k + 1) = minErrorDirStep q_star (q k) (s k)) (n : ℕ) :
    ‖q 0 - q_star‖ ^ 2 - ‖q n - q_star‖ ^ 2 =
      ∑ k ∈ Finset.range n, ‖q (k + 1) - q k‖ ^ 2 :=
  sub_norm_sub_sq_eq_sum_range_of_pythagorean (norm_succ_sub_sq_of_minErrorDirStep hstep) n

/-- Monotone decrease of `‖q n - q_star‖ ^ 2` along a 1D minimal-error directional sequence. -/
theorem antitone_norm_sub_sq_of_minErrorDirStep {q s : ℕ → H} {q_star : H}
    (hstep : ∀ k, q (k + 1) = minErrorDirStep q_star (q k) (s k)) :
    Antitone (fun n ↦ ‖q n - q_star‖ ^ 2) :=
  antitone_norm_sub_sq_of_pythagorean (norm_succ_sub_sq_of_minErrorDirStep hstep)

/-- Monotone decrease of `‖q n - q_star‖` along a 1D minimal-error directional sequence. -/
theorem antitone_norm_sub_of_minErrorDirStep {q s : ℕ → H} {q_star : H}
    (hstep : ∀ k, q (k + 1) = minErrorDirStep q_star (q k) (s k)) :
    Antitone (fun n ↦ ‖q n - q_star‖) :=
  antitone_norm_sub_of_pythagorean (norm_succ_sub_sq_of_minErrorDirStep hstep)

/-- Square-summability of `‖q (k + 1) - q k‖ ^ 2` along a 1D minimal-error directional sequence. -/
theorem summable_norm_succ_sub_sq_of_minErrorDirStep {q s : ℕ → H} {q_star : H}
    (hstep : ∀ k, q (k + 1) = minErrorDirStep q_star (q k) (s k)) :
    Summable (fun k ↦ ‖q (k + 1) - q k‖ ^ 2) :=
  summable_norm_succ_sub_sq_of_pythagorean (norm_succ_sub_sq_of_minErrorDirStep hstep)

/-- Upper bound `∑' k, ‖q (k + 1) - q k‖ ^ 2 ≤ ‖q 0 - q_star‖ ^ 2` along a 1D minimal-error
directional sequence. -/
theorem tsum_norm_succ_sub_sq_le_of_minErrorDirStep {q s : ℕ → H} {q_star : H}
    (hstep : ∀ k, q (k + 1) = minErrorDirStep q_star (q k) (s k)) :
    ∑' k, ‖q (k + 1) - q k‖ ^ 2 ≤ ‖q 0 - q_star‖ ^ 2 :=
  tsum_norm_succ_sub_sq_le_of_pythagorean (norm_succ_sub_sq_of_minErrorDirStep hstep)

/-- Limit identity `‖q n - q_star‖ ^ 2 → ‖q 0 - q_star‖ ^ 2 - ∑' k, ‖q (k + 1) - q k‖ ^ 2` along a
1D minimal-error directional sequence. -/
theorem tendsto_norm_sub_sq_of_minErrorDirStep {q s : ℕ → H} {q_star : H}
    (hstep : ∀ k, q (k + 1) = minErrorDirStep q_star (q k) (s k)) :
    Tendsto (fun n ↦ ‖q n - q_star‖ ^ 2) atTop
      (nhds (‖q 0 - q_star‖ ^ 2 - ∑' k, ‖q (k + 1) - q k‖ ^ 2)) :=
  tendsto_norm_sub_sq_of_pythagorean (norm_succ_sub_sq_of_minErrorDirStep hstep)

/-- Strong convergence criterion `∑' k, ‖q (k + 1) - q k‖ ^ 2 = ‖q 0 - q_star‖ ^ 2 ↔ q n → q_star`
for a 1D minimal-error directional sequence. -/
theorem tsum_norm_succ_sub_sq_eq_iff_tendsto_of_minErrorDirStep {q s : ℕ → H} {q_star : H}
    (hstep : ∀ k, q (k + 1) = minErrorDirStep q_star (q k) (s k)) :
    ∑' k, ‖q (k + 1) - q k‖ ^ 2 = ‖q 0 - q_star‖ ^ 2 ↔ Tendsto q atTop (nhds q_star) :=
  tsum_norm_succ_sub_sq_eq_iff_tendsto (norm_succ_sub_sq_of_minErrorDirStep hstep)

/-- Convergence `‖q (k + 1) - q k‖ → 0` along a 1D minimal-error directional sequence. -/
theorem tendsto_norm_succ_sub_zero_of_minErrorDirStep {q s : ℕ → H} {q_star : H}
    (hstep : ∀ k, q (k + 1) = minErrorDirStep q_star (q k) (s k)) :
    Tendsto (fun k ↦ ‖q (k + 1) - q k‖) atTop (nhds 0) :=
  tendsto_norm_succ_sub_zero_of_pythagorean (norm_succ_sub_sq_of_minErrorDirStep hstep)

/-- Infinitely-often comparison bound `∃ᶠ k in atTop, ‖q (k + 1) - q k‖ < ε * √(x k)` along a 1D
minimal-error directional sequence for any positive non-summable `x : ℕ → ℝ`. -/
theorem frequently_norm_succ_sub_lt_mul_sqrt_of_minErrorDirStep {q s : ℕ → H} {q_star : H}
    (hstep : ∀ k, q (k + 1) = minErrorDirStep q_star (q k) (s k)) {x : ℕ → ℝ}
    (hx_pos : ∀ k, 0 < x k) (hx_div : ¬ Summable x) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, ‖q (k + 1) - q k‖ < ε * Real.sqrt (x k) :=
  frequently_norm_succ_sub_lt_mul_sqrt_of_pythagorean (norm_succ_sub_sq_of_minErrorDirStep hstep)
    hx_pos hx_div hε

/-- Running-minimum `o(1 / √k)` step-length rate along a 1D minimal-error directional sequence. -/
theorem tendsto_sqrt_mul_inf_norm_succ_sub_zero_of_minErrorDirStep {q s : ℕ → H} {q_star : H}
    (hstep : ∀ k, q (k + 1) = minErrorDirStep q_star (q k) (s k)) :
    Tendsto (fun k : ℕ ↦ Real.sqrt (k : ℝ) *
      (Finset.Iic k).inf' Finset.nonempty_Iic (fun j ↦ ‖q (j + 1) - q j‖)) atTop (nhds 0) :=
  tendsto_sqrt_mul_inf_norm_succ_sub_zero_of_pythagorean (norm_succ_sub_sq_of_minErrorDirStep hstep)

/-- Pointwise Olivier `o(1 / √k)` step-length rate along a 1D minimal-error directional sequence
with antitone step norms. -/
theorem tendsto_sqrt_mul_norm_succ_sub_zero_of_minErrorDirStep_of_antitone {q s : ℕ → H}
    {q_star : H} (hstep : ∀ k, q (k + 1) = minErrorDirStep q_star (q k) (s k))
    (hant : Antitone (fun k ↦ ‖q (k + 1) - q k‖)) :
    Tendsto (fun k : ℕ ↦ Real.sqrt (k : ℝ) * ‖q (k + 1) - q k‖) atTop (nhds 0) :=
  tendsto_sqrt_mul_norm_succ_sub_zero_of_pythagorean_of_antitone
    (norm_succ_sub_sq_of_minErrorDirStep hstep) hant

end MinErrorDirStepSeq

/-! ### 3. Counterexample to Pointwise `o(1 / √k)` Step Decay Without Monotonicity -/

section CounterexamplePointwiseRate

private def isFourthPowPos (k : ℕ) : Bool :=
  let m := Nat.sqrt (Nat.sqrt k)
  decide (1 ≤ m ∧ m ^ 4 = k)

private noncomputable def sparseSqStep (k : ℕ) : ℝ :=
  if isFourthPowPos k then 1 / ((Nat.sqrt (Nat.sqrt k) : ℝ) ^ 2) else 0

private lemma sparseSqStep_def (k : ℕ) :
    sparseSqStep k = if isFourthPowPos k then 1 / ((Nat.sqrt (Nat.sqrt k) : ℝ) ^ 2) else 0 := by
  rfl

private lemma sparseSqStep_nonneg (k : ℕ) : 0 ≤ sparseSqStep k := by
  rw [sparseSqStep_def]
  split_ifs <;> positivity

private lemma nat_sqrt_sqrt_pow_four (m : ℕ) : Nat.sqrt (Nat.sqrt (m ^ 4)) = m := by
  rw [show m ^ 4 = (m * m) * (m * m) by ring, Nat.sqrt_eq, Nat.sqrt_eq]

private lemma sparseSqStep_pow_four {m : ℕ} (hm : 1 ≤ m) :
    sparseSqStep (m ^ 4) = 1 / (m : ℝ) ^ 2 := by
  simp [sparseSqStep_def, isFourthPowPos, nat_sqrt_sqrt_pow_four, hm]

private lemma sum_range_inv_succ_sq_le (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / ((j + 1 : ℕ) : ℝ) ^ 2) ≤ 2 - 2 / ((N + 1 : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep : 1 / ((N + 1 : ℕ) : ℝ) ^ 2 ≤
        2 / ((N + 1 : ℕ) : ℝ) - 2 / ((N + 2 : ℕ) : ℝ) := by
      have h1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
      rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (sq_pos_of_pos h1) (mul_pos h1 h2)]
      push_cast
      nlinarith
    linarith [show ((N + 1 + 1 : ℕ) : ℝ) = ((N + 2 : ℕ) : ℝ) by push_cast; ring]

private lemma summable_sparseSqStep : Summable sparseSqStep := by
  refine summable_of_sum_range_le sparseSqStep_nonneg (c := 2) fun N ↦ ?_
  let S := (Finset.range N).filter (fun k ↦ isFourthPowPos k = true)
  let g : ℕ → ℕ := fun k ↦ Nat.sqrt (Nat.sqrt k) - 1
  have hsum_eq : ∑ k ∈ Finset.range N, sparseSqStep k =
      ∑ k ∈ S, (1 / ((Nat.sqrt (Nat.sqrt k) : ℝ) ^ 2)) := by
    simp only [S, sparseSqStep_def, Finset.sum_filter]
  have hmem_S : ∀ k ∈ S, 1 ≤ Nat.sqrt (Nat.sqrt k) ∧ (Nat.sqrt (Nat.sqrt k)) ^ 4 = k ∧ k < N := by
    intro k hk
    obtain ⟨hkN, hok⟩ := Finset.mem_filter.mp hk
    obtain ⟨hm1, hm4⟩ := of_decide_eq_true hok
    exact ⟨hm1, hm4, Finset.mem_range.mp hkN⟩
  have hinj : Set.InjOn g S := by
    intro k₁ hk₁ k₂ hk₂ hgk
    obtain ⟨hm1₁, hm4₁, -⟩ := hmem_S k₁ hk₁
    obtain ⟨hm1₂, hm4₂, -⟩ := hmem_S k₂ hk₂
    have hm_eq : Nat.sqrt (Nat.sqrt k₁) = Nat.sqrt (Nat.sqrt k₂) := by
      dsimp only [g] at hgk; omega
    rw [← hm4₁, ← hm4₂, hm_eq]
  have himg_sub : S.image g ⊆ Finset.range N := by
    intro j hj
    obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hm1, hm4, hkN⟩ := hmem_S k hkS
    have hm_le : Nat.sqrt (Nat.sqrt k) ≤ k := by
      calc Nat.sqrt (Nat.sqrt k)
          = (Nat.sqrt (Nat.sqrt k)) ^ 1 := (pow_one _).symm
        _ ≤ (Nat.sqrt (Nat.sqrt k)) ^ 4 := Nat.pow_le_pow_right hm1 (by decide)
        _ = k := hm4
    exact Finset.mem_range.mpr (by dsimp only [g]; omega)
  have hterm_eq : ∀ k ∈ S,
      (1 / ((Nat.sqrt (Nat.sqrt k) : ℝ) ^ 2)) = 1 / ((g k + 1 : ℕ) : ℝ) ^ 2 := by
    intro k hkS
    obtain ⟨hm1, -, -⟩ := hmem_S k hkS
    have hg1 : g k + 1 = Nat.sqrt (Nat.sqrt k) := by dsimp only [g]; omega
    rw [hg1]
  calc ∑ k ∈ Finset.range N, sparseSqStep k
      = ∑ k ∈ S, (1 / ((g k + 1 : ℕ) : ℝ) ^ 2) :=
        hsum_eq.trans (Finset.sum_congr rfl hterm_eq)
    _ = ∑ j ∈ S.image g, (1 / ((j + 1 : ℕ) : ℝ) ^ 2) :=
        (Finset.sum_image (f := fun j ↦ 1 / ((j + 1 : ℕ) : ℝ) ^ 2) hinj).symm
    _ ≤ ∑ j ∈ Finset.range N, (1 / ((j + 1 : ℕ) : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity
    _ ≤ 2 - 2 / ((N + 1 : ℕ) : ℝ) := sum_range_inv_succ_sq_le N
    _ ≤ 2 := sub_le_self 2 (by positivity)

private lemma tail_sparseSqStep_pos (n : ℕ) : 0 < ∑' j, sparseSqStep (j + n) := by
  have hsum_shift : Summable (fun j ↦ sparseSqStep (j + n)) :=
    (summable_nat_add_iff n).mpr summable_sparseSqStep
  let m : ℕ := n + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 n
  have hle_m4 : n ≤ m ^ 4 := by
    calc n ≤ m := Nat.le_succ n
      _ = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by decide)
  have hterm_pos : 0 < sparseSqStep (m ^ 4 - n + n) := by
    rw [Nat.sub_add_cancel hle_m4, sparseSqStep_pow_four hm1]
    positivity
  exact hterm_pos.trans_le (hsum_shift.le_tsum (m ^ 4 - n) fun j _ ↦ sparseSqStep_nonneg (j + n))

private noncomputable def planarRotStep (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then -t * q 0 - Real.sqrt (1 - t ^ 2) * q 1
    else -t * q 1 + Real.sqrt (1 - t ^ 2) * q 0

private lemma inner_planarRotStep (q : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht1 : t ^ 2 ≤ 1) :
    ⟪q, planarRotStep q t⟫_ℝ = -t * ‖q‖ ^ 2 ∧ ‖planarRotStep q t‖ ^ 2 = ‖q‖ ^ 2 := by
  have h1mt : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr ht1
  have hq_sq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  constructor
  · rw [PiLp.inner_apply, Fin.sum_univ_two, hq_sq]
    simp only [planarRotStep, WithLp.ofLp_toLp, Fin.isValue, ↓reduceIte, one_ne_zero,
      RCLike.inner_apply, conj_trivial]
    ring
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hq_sq]
    simp only [planarRotStep, WithLp.ofLp_toLp, Fin.isValue, ↓reduceIte, one_ne_zero,
      Real.norm_eq_abs, sq_abs]
    calc (-t * q 0 - Real.sqrt (1 - t ^ 2) * q 1) ^ 2 +
          (-t * q 1 + Real.sqrt (1 - t ^ 2) * q 0) ^ 2
        = (t ^ 2 + Real.sqrt (1 - t ^ 2) ^ 2) * (q 0 ^ 2 + q 1 ^ 2) := by ring
      _ = q 0 ^ 2 + q 1 ^ 2 := by rw [Real.sq_sqrt h1mt]; ring

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` showing that a strongly convergent 1D
minimal-error directional sequence `q (k + 1) = minErrorDirStep 0 (q k) (s k)` with nonzero
descent directions (`s k ≠ 0`, `⟪q k, s k⟫ ≤ 0`) need not satisfy the pointwise rate
`√k * ‖q (k + 1) - q k‖ → 0` when `‖q (k + 1) - q k‖` is not antitone. -/
theorem exists_minErrorDirStep_seq_not_tendsto_sqrt_mul_norm_succ_sub :
    ∃ (q s : ℕ → EuclideanSpace ℝ (Fin 2)),
      (∀ k, s k ≠ 0) ∧
      (∀ k, ⟪q k - 0, s k⟫_ℝ ≤ 0) ∧
      (∀ k, q (k + 1) = minErrorDirStep 0 (q k) (s k)) ∧
      Tendsto q atTop (nhds 0) ∧
      ¬ Tendsto (fun k : ℕ ↦ Real.sqrt (k : ℝ) * ‖q (k + 1) - q k‖) atTop (nhds 0) := by
  let R : ℕ → ℝ := fun n ↦ ∑' j, sparseSqStep (j + n)
  have hR_pos : ∀ n, 0 < R n := tail_sparseSqStep_pos
  have hR_step : ∀ k, R k = sparseSqStep k + R (k + 1) := fun k ↦ by
    have hsum_k : Summable (fun j ↦ sparseSqStep (j + k)) :=
      (summable_nat_add_iff k).mpr summable_sparseSqStep
    have h0 := hsum_k.tsum_eq_zero_add
    rw [zero_add] at h0
    refine h0.trans (congrArg (sparseSqStep k + ·) (tsum_congr fun j ↦ ?_))
    rw [Nat.add_assoc, Nat.add_comm 1 k]
  let t : ℕ → ℝ := fun k ↦ Real.sqrt (sparseSqStep k / R k)
  have ht_nn : ∀ k, 0 ≤ t k := fun _ ↦ Real.sqrt_nonneg _
  have ht_sq : ∀ k, t k ^ 2 = sparseSqStep k / R k := fun k ↦
    Real.sq_sqrt (div_nonneg (sparseSqStep_nonneg k) (hR_pos k).le)
  have ht_le_one : ∀ k, t k ^ 2 ≤ 1 := fun k ↦ by
    rw [ht_sq k, div_le_one (hR_pos k), hR_step k]
    linarith [(hR_pos (k + 1)).le]
  let q0 : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then Real.sqrt (R 0) else 0
  let q : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec q0 fun k qk ↦ minErrorDirStep 0 qk (planarRotStep qk (t k))
  let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ planarRotStep (q k) (t k)
  have hstep : ∀ k, q (k + 1) = minErrorDirStep 0 (q k) (s k) := fun _ ↦ rfl
  have hnorm_sq : ∀ n, ‖q n‖ ^ 2 = R n := by
    intro n
    induction n with
    | zero =>
      change ‖q0‖ ^ 2 = R 0
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [q0, Real.norm_eq_abs, sq_abs, (hR_pos 0).le]
    | succ k ih =>
      have hrot := inner_planarRotStep (q k) (ht_le_one k)
      have hsk_sq : ‖s k‖ ^ 2 = R k := hrot.2.trans ih
      have hpy := norm_minErrorDirStep_sub_sq_eq_sub_div 0 (q k) (s k)
      rw [sub_zero, sub_zero] at hpy
      rw [hstep k, hpy, hrot.1, ih, hsk_sq, mul_pow, neg_sq, ht_sq k]
      have hRk_ne : R k ≠ 0 := (hR_pos k).ne'
      have hsimpl : R k - sparseSqStep k / R k * R k ^ 2 / R k = R k - sparseSqStep k := by
        field_simp
      rw [hsimpl, hR_step k]; ring
  have hs_ne : ∀ k, s k ≠ 0 := fun k hk0 ↦ by
    have hrot := (inner_planarRotStep (q k) (ht_le_one k)).2
    rw [show planarRotStep (q k) (t k) = s k from rfl, hk0, norm_zero, zero_pow two_ne_zero,
      hnorm_sq k] at hrot
    exact (hR_pos k).ne hrot
  have hs_inner : ∀ k, ⟪q k - 0, s k⟫_ℝ ≤ 0 := fun k ↦ by
    rw [sub_zero, (inner_planarRotStep (q k) (ht_le_one k)).1]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ht_nn k)) (sq_nonneg _)
  have hstep_norm_sq : ∀ k, ‖q (k + 1) - q k‖ ^ 2 = sparseSqStep k := fun k ↦ by
    have hpy := norm_succ_sub_sq_of_minErrorDirStep hstep k
    rw [sub_zero, sub_zero, hnorm_sq (k + 1), hnorm_sq k, hR_step k] at hpy
    linarith
  have hq_tendsto : Tendsto q atTop (nhds 0) := by
    rw [← tsum_norm_succ_sub_sq_eq_iff_tendsto_of_minErrorDirStep hstep, sub_zero, hnorm_sq 0]
    exact tsum_congr fun j ↦ by rw [hstep_norm_sq j, Nat.add_zero]
  have hnot_rate :
      ¬ Tendsto (fun k : ℕ ↦ Real.sqrt (k : ℝ) * ‖q (k + 1) - q k‖) atTop (nhds 0) := by
    intro hrate
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hrate (1 / 2) (by norm_num)
    let m : ℕ := K + 1
    have hm1 : 1 ≤ m := Nat.le_add_left 1 K
    have hm4_ge : K ≤ m ^ 4 := by
      calc K ≤ m := Nat.le_succ K
        _ = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by decide)
    have hval_sq : (Real.sqrt ((m ^ 4 : ℕ) : ℝ) * ‖q (m ^ 4 + 1) - q (m ^ 4)‖) ^ 2 =
        (m : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hstep_norm_sq (m ^ 4),
        sparseSqStep_pow_four hm1, Nat.cast_pow]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hge_one : 1 ≤ Real.sqrt ((m ^ 4 : ℕ) : ℝ) * ‖q (m ^ 4 + 1) - q (m ^ 4)‖ := by
      have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      nlinarith [mul_nonneg (Real.sqrt_nonneg ((m ^ 4 : ℕ) : ℝ))
        (norm_nonneg (q (m ^ 4 + 1) - q (m ^ 4)))]
    have hlt := hK (m ^ 4) hm4_ge
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hlt
    linarith
  exact ⟨q, s, hs_ne, hs_inner, hstep, hq_tendsto, hnot_rate⟩

end CounterexamplePointwiseRate

end Papers.arxiv_2506_04866
