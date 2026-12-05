module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessica Bariffi, Antonia Wachter-Zeh, Eitan
   Yaakobi, "Sequence Reconstruction over Coloring Channels for Protein Identification",
   arXiv:2508.02229 (v1), https://arxiv.org/abs/2508.02229v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02229.TwoColoringCount

/-!
# Capacity of Two Distinct `(q - 1)`-Colorings

This module formalizes Theorem 2 and its large-alphabet limit
$\lim_{q \to \infty} \mathcal{C}(q, q-1, (I_1, I_2)) = 1$ from Section III
(`Sections/InfoRate_colorings.tex`) of Jessica Bariffi, Antonia Wachter-Zeh, and Eitan Yaakobi,
*Sequence Reconstruction over Coloring Channels for Protein Identification* (`arXiv:2508.02229v1`).

## Main declarations

- `Papers.arxiv_2508_02229.twoColoringOptParam`,
  `Papers.arxiv_2508_02229.twoColoringOptParam_mem_Ioo`,
  `Papers.arxiv_2508_02229.twoColoringOptParam_mul_one_sub`,
  `Papers.arxiv_2508_02229.twoColoringOptParam_sq_identity`: the optimal normalized deletion
  fraction $s(q) = \frac{1}{2} - \frac{\sqrt{(q+2)(q-2)}}{2(q+2)}$ and its algebraic identities.
- `Papers.arxiv_2508_02229.twoColoringCapacityFormula`,
  `Papers.arxiv_2508_02229.twoColoringCapacityFormula_eq_logb_ratio`: the closed-form capacity
  expression $\log_q(4)(1-s)\mathrm{H}\!\left(\frac{s}{1-s}\right) + (1-2s)\log_q(q-2)$ and its
  simplification $\log_q\!\left(\frac{1-s}{s}\right)$.
- `Papers.arxiv_2508_02229.tendsto_infoRate_two_sub_one`,
  `Papers.arxiv_2508_02229.capacity_two_sub_one`,
  `capacity_two_sub_one_pair`: Theorem 2, proving that for $q \ge 3$ and any two distinct
  $(q-1)$-colorings $I_1, I_2$, the joint channel information rate converges to and the capacity
  equals `twoColoringCapacityFormula q`.
- `Papers.arxiv_2508_02229.tendsto_twoColoringCapacityFormula_atTop`,
  `Papers.arxiv_2508_02229.tendsto_capacity_two_sub_one_atTop`: the asymptotic limit
  $\lim_{q \to \infty} \mathcal{C}(q, q-1, (I_1, I_2)) = 1$ (`Sections/InfoRate_colorings.tex:54`).

## Source correspondence

- `Sections/InfoRate_colorings.tex:47-138`:
  - Theorem 2: `twoColoringOptParam`,
    `twoColoringOptParam_mem_Ioo`, `twoColoringOptParam_mul_one_sub`,
    `twoColoringOptParam_sq_identity`, `twoColoringCapacityFormula`,
    `twoColoringCapacityFormula_eq_logb_ratio`, `tendsto_infoRate_two_sub_one`,
    `capacity_two_sub_one`, `capacity_two_sub_one_pair`.
  - Line 54 ($\lim_{q \to \infty} \mathcal{C}(q, q-1, (I_1, I_2)) = 1$):
    `tendsto_twoColoringCapacityFormula_atTop`, `tendsto_capacity_two_sub_one_atTop`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_02229

section TwoColoringCapacity

/-- The optimal normalized symbol-deletion parameter
$s(q) := \frac{1}{2} - \frac{\sqrt{(q+2)(q-2)}}{2(q+2)}$. -/
noncomputable def twoColoringOptParam (q : ℝ) : ℝ :=
  1 / 2 - Real.sqrt ((q + 2) * (q - 2)) / (2 * (q + 2))

/-- Definitional unfolding of `twoColoringOptParam`. -/
lemma twoColoringOptParam_def (q : ℝ) :
    twoColoringOptParam q = 1 / 2 - Real.sqrt ((q + 2) * (q - 2)) / (2 * (q + 2)) :=
  rfl

/-- For `q ≥ 3`, the optimal parameter `s = twoColoringOptParam q` satisfies `0 < s < 1 / 2`. -/
theorem twoColoringOptParam_mem_Ioo {q : ℝ} (hq : 3 ≤ q) :
    twoColoringOptParam q ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have hrad_pos : 0 < (q + 2) * (q - 2) := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt ((q + 2) * (q - 2)) := Real.sqrt_pos.mpr hrad_pos
  have hsq_lt : (q + 2) * (q - 2) < (q + 2) ^ 2 := by nlinarith
  have hsqrt_lt : Real.sqrt ((q + 2) * (q - 2)) < q + 2 := by
    calc Real.sqrt ((q + 2) * (q - 2))
        < Real.sqrt ((q + 2) ^ 2) := Real.sqrt_lt_sqrt hrad_pos.le hsq_lt
      _ = q + 2 := Real.sqrt_sq (by linarith)
  have hq2 : 0 < 2 * (q + 2) := by linarith
  refine ⟨?_, ?_⟩
  · rw [twoColoringOptParam_def, sub_pos, div_lt_div_iff₀ hq2 (by norm_num : (0 : ℝ) < 2)]
    linarith
  · rw [twoColoringOptParam_def]
    have hdiv_pos : 0 < Real.sqrt ((q + 2) * (q - 2)) / (2 * (q + 2)) := div_pos hsqrt_pos hq2
    linarith

/-- For `q ≥ 3`, the optimal parameter `s = twoColoringOptParam q` satisfies the quadratic
identity `(q + 2) * s * (1 - s) = 1`. -/
theorem twoColoringOptParam_mul_one_sub {q : ℝ} (hq : 3 ≤ q) :
    (q + 2) * (twoColoringOptParam q * (1 - twoColoringOptParam q)) = 1 := by
  have hq2 : q + 2 ≠ 0 := by linarith
  have hsq : Real.sqrt ((q + 2) * (q - 2)) ^ 2 = (q + 2) * (q - 2) :=
    Real.sq_sqrt (by nlinarith)
  rw [twoColoringOptParam_def]
  field_simp [hq2]
  nlinarith

/-- For `q ≥ 3`, the optimal parameter `s = twoColoringOptParam q` satisfies
`(q - 2) * s * (1 - s) = (1 - 2 * s) ^ 2`. -/
theorem twoColoringOptParam_sq_identity {q : ℝ} (hq : 3 ≤ q) :
    (q - 2) * (twoColoringOptParam q * (1 - twoColoringOptParam q)) =
      (1 - 2 * twoColoringOptParam q) ^ 2 := by
  have h1 := twoColoringOptParam_mul_one_sub hq
  nlinarith

/-- Closed-form capacity formula for two distinct `(q - 1)`-colorings over `Fin q`:
$$\log_q(4)(1-s)\mathrm{H}\!\left(\frac{s}{1-s}\right) + (1-2s)\log_q(q-2).$$ -/
noncomputable def twoColoringCapacityFormula (q : ℝ) : ℝ :=
  let s := twoColoringOptParam q
  Real.logb q 4 * (1 - s) * Real.qaryEntropyBase 2 (s / (1 - s)) +
    (1 - 2 * s) * Real.logb q (q - 2)

/-- Definitional unfolding of `twoColoringCapacityFormula`. -/
lemma twoColoringCapacityFormula_def (q : ℝ) :
    twoColoringCapacityFormula q =
      let s := twoColoringOptParam q
      Real.logb q 4 * (1 - s) * Real.qaryEntropyBase 2 (s / (1 - s)) +
        (1 - 2 * s) * Real.logb q (q - 2) :=
  rfl

/-- Algebraic simplification of `twoColoringCapacityFormula q` to `Real.logb q ((1 - s) / s)` for
all `q ≥ 3`. -/
theorem twoColoringCapacityFormula_eq_logb_ratio {q : ℝ} (hq : 3 ≤ q) :
    twoColoringCapacityFormula q =
      Real.logb q ((1 - twoColoringOptParam q) / twoColoringOptParam q) := by
  set s := twoColoringOptParam q
  obtain ⟨hs0, hshalf⟩ := twoColoringOptParam_mem_Ioo hq
  have h1s : 0 < 1 - s := by linarith
  have h12s : 0 < 1 - 2 * s := by linarith
  have hq_pos : 0 < q := by linarith
  have hq2_pos : 0 < q - 2 := by linarith
  have hlogq_ne : Real.log q ≠ 0 := (Real.log_pos (by linarith : 1 < q)).ne'
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hent : Real.log 2 * Real.qaryEntropyBase 2 (s / (1 - s)) =
      -s / (1 - s) * Real.log (s / (1 - s)) -
        ((1 - 2 * s) / (1 - s)) * Real.log ((1 - 2 * s) / (1 - s)) := by
    rw [Real.qaryEntropyBase_eq_logb]
    have h21 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    have hsub : 1 - s / (1 - s) = (1 - 2 * s) / (1 - s) := by
      field_simp [h1s.ne']
      ring
    rw [h21, Real.logb_one, mul_zero, zero_sub, hsub, Real.logb, Real.logb]
    field_simp [hlog2_ne, h1s.ne']
    ring_nf
  have hlog_qm2 : Real.log (q - 2) =
      2 * Real.log (1 - 2 * s) - Real.log s - Real.log (1 - s) := by
    have hsq := twoColoringOptParam_sq_identity hq
    have hlog_eq : Real.log ((q - 2) * (s * (1 - s))) = Real.log ((1 - 2 * s) ^ 2) :=
      congrArg Real.log hsq
    rw [Real.log_mul hq2_pos.ne' (mul_pos hs0 h1s).ne', Real.log_mul hs0.ne' h1s.ne',
      Real.log_pow] at hlog_eq
    dsimp only [s] at hlog_eq ⊢
    norm_num at hlog_eq
    linarith
  have hlog_ratio1 : Real.log (s / (1 - s)) = Real.log s - Real.log (1 - s) :=
    Real.log_div hs0.ne' h1s.ne'
  have hlog_ratio2 : Real.log ((1 - 2 * s) / (1 - s)) = Real.log (1 - 2 * s) - Real.log (1 - s) :=
    Real.log_div h12s.ne' h1s.ne'
  have hlog_ratio3 : Real.log ((1 - s) / s) = Real.log (1 - s) - Real.log s :=
    Real.log_div h1s.ne' hs0.ne'
  rw [twoColoringCapacityFormula_def, Real.logb, Real.logb, Real.logb, hlog4]
  dsimp only [s]
  have hmul : Real.log q *
      (2 * Real.log 2 / Real.log q * (1 - s) * Real.qaryEntropyBase 2 (s / (1 - s)) +
        (1 - 2 * s) * (Real.log (q - 2) / Real.log q)) =
      Real.log q * (Real.log ((1 - s) / s) / Real.log q) := by
    have hstep1 : Real.log q *
        (2 * Real.log 2 / Real.log q * (1 - s) * Real.qaryEntropyBase 2 (s / (1 - s)) +
          (1 - 2 * s) * (Real.log (q - 2) / Real.log q)) =
        2 * (1 - s) * (Real.log 2 * Real.qaryEntropyBase 2 (s / (1 - s))) +
          (1 - 2 * s) * Real.log (q - 2) := by
      field_simp [hlogq_ne]
    have hstep2 : Real.log q * (Real.log ((1 - s) / s) / Real.log q) = Real.log ((1 - s) / s) := by
      field_simp [hlogq_ne]
    rw [hstep1, hstep2, hent, hlog_qm2, hlog_ratio1, hlog_ratio2, hlog_ratio3]
    have hcancel : (1 - s) * (-s / (1 - s) * (Real.log s - Real.log (1 - s)) -
        (1 - 2 * s) / (1 - s) * (Real.log (1 - 2 * s) - Real.log (1 - s))) =
        -s * (Real.log s - Real.log (1 - s)) -
          (1 - 2 * s) * (Real.log (1 - 2 * s) - Real.log (1 - s)) := by
      field_simp [h1s.ne']
    calc 2 * (1 - s) * (-s / (1 - s) * (Real.log s - Real.log (1 - s)) -
            (1 - 2 * s) / (1 - s) * (Real.log (1 - 2 * s) - Real.log (1 - s))) +
          (1 - 2 * s) * (2 * Real.log (1 - 2 * s) - Real.log s - Real.log (1 - s))
        = 2 * ((1 - s) * (-s / (1 - s) * (Real.log s - Real.log (1 - s)) -
            (1 - 2 * s) / (1 - s) * (Real.log (1 - 2 * s) - Real.log (1 - s)))) +
          (1 - 2 * s) * (2 * Real.log (1 - 2 * s) - Real.log s - Real.log (1 - s)) := by ring
      _ = 2 * (-s * (Real.log s - Real.log (1 - s)) -
            (1 - 2 * s) * (Real.log (1 - 2 * s) - Real.log (1 - s))) +
          (1 - 2 * s) * (2 * Real.log (1 - 2 * s) - Real.log s - Real.log (1 - s)) := by
            rw [hcancel]
      _ = Real.log (1 - s) - Real.log s := by ring
  exact mul_left_cancel₀ hlogq_ne hmul

/-- Helper: Bernoulli Gibbs inequality `H(p) ln 2 ≤ -p ln p₀ - (1 - p) ln (1 - p₀)` for
`p ∈ [0, 1]` and `p₀ ∈ (0, 1)`. -/
private lemma log_two_mul_binEntropy_le_cross {p p₀ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) :
    Real.log 2 * Real.qaryEntropyBase 2 p ≤ -p * Real.log p₀ - (1 - p) * Real.log (1 - p₀) := by
  have h1p₀ : 0 < 1 - p₀ := by linarith
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · rw [Real.qaryEntropyBase_zero, mul_zero]
    have hlog_neg : Real.log (1 - p₀) < 0 := Real.log_neg h1p₀ (by linarith)
    linarith
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
  · have h1 : Real.qaryEntropyBase 2 1 = 0 := by
      rw [Real.qaryEntropyBase_one]
      norm_num
    rw [h1, mul_zero]
    have hlog_neg : Real.log p₀ < 0 := Real.log_neg hp₀0 hp₀1
    linarith
  have h1p : 0 < 1 - p := by linarith
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hent : Real.log 2 * Real.qaryEntropyBase 2 p =
      -p * Real.log p - (1 - p) * Real.log (1 - p) := by
    rw [Real.qaryEntropyBase_eq_logb]
    have h21 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [h21, Real.logb_one, mul_zero, zero_sub, Real.logb, Real.logb]
    field_simp [hlog2_ne]
    ring_nf
  have hgb1 : p * Real.log (p₀ / p) ≤ p₀ - p := by
    have h := Real.log_le_sub_one_of_pos (div_pos hp₀0 hp_pos)
    have hmul := mul_le_mul_of_nonneg_left h hp_pos.le
    have hsimp : p * (p₀ / p - 1) = p₀ - p := by
      field_simp [hp_pos.ne']
    linarith
  have hgb2 : (1 - p) * Real.log ((1 - p₀) / (1 - p)) ≤ (1 - p₀) - (1 - p) := by
    have h := Real.log_le_sub_one_of_pos (div_pos h1p₀ h1p)
    have hmul := mul_le_mul_of_nonneg_left h h1p.le
    have hsimp : (1 - p) * ((1 - p₀) / (1 - p) - 1) = (1 - p₀) - (1 - p) := by
      field_simp [h1p.ne']
    linarith
  rw [hent, Real.log_div hp₀0.ne' hp_pos.ne', Real.log_div h1p₀.ne' h1p.ne'] at *
  linarith

/-- Helper: homogeneous perspective form of `log_two_mul_binEntropy_le_cross`:
`a * (ln 2 * H(b / a)) ≤ -b * ln p₀ - (a - b) * ln (1 - p₀)` for `0 ≤ b ≤ a` and `0 < p₀ < 1`. -/
private lemma scaled_binEntropy_le_cross {a b p₀ : ℝ}
    (hb0 : 0 ≤ b) (hba : b ≤ a) (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) :
    a * (Real.log 2 * Real.qaryEntropyBase 2 (b / a)) ≤
      -b * Real.log p₀ - (a - b) * Real.log (1 - p₀) := by
  rcases eq_or_lt_of_le (hb0.trans hba) with rfl | ha_pos
  · have hb_zero : b = 0 := by linarith
    simp [hb_zero]
  have hdiv0 : 0 ≤ b / a := div_nonneg hb0 ha_pos.le
  have hdiv1 : b / a ≤ 1 := (div_le_one ha_pos).mpr hba
  have h := log_two_mul_binEntropy_le_cross hdiv0 hdiv1 hp₀0 hp₀1
  have hmul := mul_le_mul_of_nonneg_left h ha_pos.le
  have hsimp : a * (-(b / a) * Real.log p₀ - (1 - b / a) * Real.log (1 - p₀)) =
      -b * Real.log p₀ - (a - b) * Real.log (1 - p₀) := by
    field_simp [ha_pos.ne']
  linarith

/-- Helper: global upper bound on the natural-log exponent objective
`(1 - x) ln 2 * H(y / (1 - x)) + (1 - y) ln 2 * H(x / (1 - y)) + (1 - x - y) ln (q - 2)`
over the simplex `0 ≤ x`, `0 ≤ y`, `x + y ≤ 1`. -/
private lemma twoColoring_exponent_le {q x y : ℝ}
    (hq : 3 ≤ q) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hxy : x + y ≤ 1) :
    (1 - x) * (Real.log 2 * Real.qaryEntropyBase 2 (y / (1 - x))) +
      (1 - y) * (Real.log 2 * Real.qaryEntropyBase 2 (x / (1 - y))) +
      (1 - x - y) * Real.log (q - 2) ≤
      Real.log ((1 - twoColoringOptParam q) / twoColoringOptParam q) := by
  set s := twoColoringOptParam q
  obtain ⟨hs0, hshalf⟩ := twoColoringOptParam_mem_Ioo hq
  have h1s : 0 < 1 - s := by linarith
  have h12s : 0 < 1 - 2 * s := by linarith
  set p₀ := s / (1 - s)
  have hp₀0 : 0 < p₀ := div_pos hs0 h1s
  have hp₀1 : p₀ < 1 := (div_lt_one h1s).mpr (by linarith)
  have h1p₀ : 1 - p₀ = (1 - 2 * s) / (1 - s) := by
    dsimp only [p₀]
    field_simp [h1s.ne']
    ring
  have hb1 := scaled_binEntropy_le_cross (a := 1 - x) (b := y) hy0 (by linarith) hp₀0 hp₀1
  have hb2 := scaled_binEntropy_le_cross (a := 1 - y) (b := x) hx0 (by linarith) hp₀0 hp₀1
  have hrel : 2 * Real.log (1 - p₀) - Real.log (q - 2) = Real.log p₀ := by
    have hq2_pos : 0 < q - 2 := by linarith
    have hsq := twoColoringOptParam_sq_identity hq
    have hlog_qm2 : Real.log (q - 2) =
        2 * Real.log (1 - 2 * s) - Real.log s - Real.log (1 - s) := by
      have hlog_eq : Real.log ((q - 2) * (s * (1 - s))) = Real.log ((1 - 2 * s) ^ 2) :=
        congrArg Real.log hsq
      rw [Real.log_mul hq2_pos.ne' (mul_pos hs0 h1s).ne', Real.log_mul hs0.ne' h1s.ne',
        Real.log_pow] at hlog_eq
      dsimp only [s] at hlog_eq ⊢
      norm_num at hlog_eq
      linarith
    rw [h1p₀, Real.log_div h12s.ne' h1s.ne', hlog_qm2]
    dsimp only [p₀]
    rw [Real.log_div hs0.ne' h1s.ne']
    ring
  have hlog_inv : Real.log ((1 - s) / s) = -Real.log p₀ := by
    dsimp only [p₀]
    rw [Real.log_div h1s.ne' hs0.ne', Real.log_div hs0.ne' h1s.ne']
    ring
  have hsum :
      (-y * Real.log p₀ - (1 - x - y) * Real.log (1 - p₀)) +
        (-x * Real.log p₀ - (1 - y - x) * Real.log (1 - p₀)) +
        (1 - x - y) * Real.log (q - 2) =
      -Real.log p₀ := by
    calc (-y * Real.log p₀ - (1 - x - y) * Real.log (1 - p₀)) +
            (-x * Real.log p₀ - (1 - y - x) * Real.log (1 - p₀)) +
            (1 - x - y) * Real.log (q - 2)
        = -(x + y) * Real.log p₀ - (1 - x - y) * (2 * Real.log (1 - p₀) - Real.log (q - 2)) := by
            ring
      _ = -(x + y) * Real.log p₀ - (1 - x - y) * Real.log p₀ := by rw [hrel]
      _ = -Real.log p₀ := by ring
  linarith

/-- Helper: each summand `(n - i).choose j * (n - j).choose i * (q - 2) ^ (n - i - j)` in
Proposition 1 is bounded above by `q ^ (n * twoColoringCapacityFormula q)`. -/
private lemma twoColoring_summand_le_rpow {q n i j : ℕ} (hq : 3 ≤ q) (hn : 1 ≤ n)
    (hi : i ≤ n) (hj : j ≤ n - i) :
    (((n - i).choose j * (n - j).choose i * (q - 2) ^ (n - i - j) : ℕ) : ℝ) ≤
      (q : ℝ) ^ ((n : ℝ) * twoColoringCapacityFormula q) := by
  have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hq2_cast : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := Nat.cast_sub (by omega)
  have hc1 := choose_le_two_pow_binEntropy (n := n - i) (k := j) hj
  have hc2 := choose_le_two_pow_binEntropy (n := n - j) (k := i) (by omega : i ≤ n - j)
  have hni_cast : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub hi
  have hnj_cast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
  have hnij_cast : ((n - i - j : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) - (j : ℝ) := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    ring
  set x : ℝ := (i : ℝ) / (n : ℝ)
  set y : ℝ := (j : ℝ) / (n : ℝ)
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg i) hn_pos.le
  have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg j) hn_pos.le
  have hxy : x + y ≤ 1 := by
    have hij_real : (i : ℝ) + (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show i + j ≤ n by omega)
    dsimp only [x, y]
    rw [← add_div, div_le_one hn_pos]
    exact hij_real
  have hratio1 : (j : ℝ) / ((n - i : ℕ) : ℝ) = y / (1 - x) := by
    rw [hni_cast]
    dsimp only [x, y]
    field_simp [hn_pos.ne']
  have hratio2 : (i : ℝ) / ((n - j : ℕ) : ℝ) = x / (1 - y) := by
    rw [hnj_cast]
    dsimp only [x, y]
    field_simp [hn_pos.ne']
  have hexp1 : ((n - i : ℕ) : ℝ) * Real.qaryEntropyBase 2 ((j : ℝ) / ((n - i : ℕ) : ℝ)) =
      (n : ℝ) * ((1 - x) * Real.qaryEntropyBase 2 (y / (1 - x))) := by
    rw [hratio1, hni_cast]
    dsimp only [x]
    field_simp [hn_pos.ne']
  have hexp2 : ((n - j : ℕ) : ℝ) * Real.qaryEntropyBase 2 ((i : ℝ) / ((n - j : ℕ) : ℝ)) =
      (n : ℝ) * ((1 - y) * Real.qaryEntropyBase 2 (x / (1 - y))) := by
    rw [hratio2, hnj_cast]
    dsimp only [y]
    field_simp [hn_pos.ne']
  have hpow2_1 :
      (2 : ℝ) ^ (((n - i : ℕ) : ℝ) * Real.qaryEntropyBase 2 ((j : ℝ) / ((n - i : ℕ) : ℝ))) =
      Real.exp ((n : ℝ) * ((1 - x) * (Real.log 2 * Real.qaryEntropyBase 2 (y / (1 - x))))) := by
    rw [hexp1, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have hpow2_2 :
      (2 : ℝ) ^ (((n - j : ℕ) : ℝ) * Real.qaryEntropyBase 2 ((i : ℝ) / ((n - j : ℕ) : ℝ))) =
      Real.exp ((n : ℝ) * ((1 - y) * (Real.log 2 * Real.qaryEntropyBase 2 (x / (1 - y))))) := by
    rw [hexp2, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have hpowq2 : (((q - 2) ^ (n - i - j) : ℕ) : ℝ) =
      Real.exp ((n : ℝ) * ((1 - x - y) * Real.log (q - 2))) := by
    rw [Nat.cast_pow, hq2_cast, ← Real.rpow_natCast, hnij_cast,
      Real.rpow_def_of_pos hq2_pos]
    have h1xy : (n : ℝ) - (i : ℝ) - (j : ℝ) = (n : ℝ) * (1 - x - y) := by
      dsimp only [x, y]
      field_simp [hn_pos.ne']
    rw [h1xy]
    ring_nf
  have hF_le := twoColoring_exponent_le hq_real hx0 hy0 hxy
  have hprod_le :
      (((n - i).choose j * (n - j).choose i * (q - 2) ^ (n - i - j) : ℕ) : ℝ) ≤
        Real.exp ((n : ℝ) * Real.log ((1 - twoColoringOptParam q) / twoColoringOptParam q)) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    calc (((n - i).choose j : ℕ) : ℝ) * (((n - j).choose i : ℕ) : ℝ) *
            (((q - 2) ^ (n - i - j) : ℕ) : ℝ)
        ≤ Real.exp ((n : ℝ) * ((1 - x) * (Real.log 2 * Real.qaryEntropyBase 2 (y / (1 - x))))) *
            Real.exp ((n : ℝ) * ((1 - y) * (Real.log 2 * Real.qaryEntropyBase 2 (x / (1 - y))))) *
            Real.exp ((n : ℝ) * ((1 - x - y) * Real.log (q - 2))) := by
          rw [← hpow2_1, ← hpow2_2, ← hpowq2]
          exact mul_le_mul
            (mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _))
            le_rfl (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
              (Real.rpow_nonneg (by norm_num) _))
      _ = Real.exp ((n : ℝ) *
            ((1 - x) * (Real.log 2 * Real.qaryEntropyBase 2 (y / (1 - x))) +
              (1 - y) * (Real.log 2 * Real.qaryEntropyBase 2 (x / (1 - y))) +
              (1 - x - y) * Real.log (q - 2))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
      _ ≤ Real.exp ((n : ℝ) * Real.log ((1 - twoColoringOptParam q) / twoColoringOptParam q)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hF_le hn_pos.le)
  have hformula := twoColoringCapacityFormula_eq_logb_ratio hq_real
  have hratio_pos : 0 < (1 - twoColoringOptParam q) / twoColoringOptParam q := by
    obtain ⟨hs0, hshalf⟩ := twoColoringOptParam_mem_Ioo hq_real
    exact div_pos (by linarith) hs0
  have hlogq_ne : Real.log (q : ℝ) ≠ 0 := (Real.log_pos (by linarith : (1 : ℝ) < (q : ℝ))).ne'
  have hrhs_eq :
      Real.exp ((n : ℝ) * Real.log ((1 - twoColoringOptParam q) / twoColoringOptParam q)) =
        (q : ℝ) ^ ((n : ℝ) * twoColoringCapacityFormula q) := by
    rw [hformula, Real.rpow_def_of_pos hq_pos, Real.logb]
    congr 1
    field_simp [hlogq_ne]
  exact hprod_le.trans_eq hrhs_eq

/-- Helper: finite-`n` upper bound on the information rate of two distinct `(q - 1)`-colorings. -/
private lemma infoRate_two_sub_one_le {q n : ℕ} (hq : 3 ≤ q) (hn : 1 ≤ n)
    {I : Fin 2 → Finset (Fin q)} (hI : IsColoringProfile (q - 1) I) :
    infoRate q n I ≤
      twoColoringCapacityFormula q + 2 * Real.logb (q : ℝ) ((n : ℝ) + 1) / (n : ℝ) := by
  have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < (q : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcard_eq := card_outputSet_two_sub_one_profile (n := n) hI
  have hcard_le : ((outputSet q n I).card : ℝ) ≤
      (((n + 1) ^ 2 : ℕ) : ℝ) * (q : ℝ) ^ ((n : ℝ) * twoColoringCapacityFormula q) := by
    rw [hcard_eq]
    push_cast
    calc ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
          (((n - i).choose j : ℕ) : ℝ) * (((n - j).choose i : ℕ) : ℝ) *
            (((q - 2 : ℕ) : ℝ) ^ (n - i - j))
        ≤ ∑ i ∈ Finset.range (n + 1), ∑ _j ∈ Finset.range (n - i + 1),
            (q : ℝ) ^ ((n : ℝ) * twoColoringCapacityFormula q) := by
          refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
          have h := twoColoring_summand_le_rpow hq hn
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          push_cast at h
          exact h
      _ ≤ ∑ _i ∈ Finset.range (n + 1), ∑ _j ∈ Finset.range (n + 1),
            (q : ℝ) ^ ((n : ℝ) * twoColoringCapacityFormula q) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega)) (fun _ _ _ ↦ Real.rpow_nonneg (by linarith) _)
      _ = ((n : ℝ) + 1) ^ 2 * (q : ℝ) ^ ((n : ℝ) * twoColoringCapacityFormula q) := by
          simp [Finset.sum_const, Finset.card_range, sq, mul_assoc]
  have hpos : (0 : ℝ) < ((outputSet q n I).card : ℝ) :=
    Nat.cast_pos.mpr (card_outputSet_pos (by omega) n I)
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hrpow_pos : (0 : ℝ) < (q : ℝ) ^ ((n : ℝ) * twoColoringCapacityFormula q) :=
    Real.rpow_pos_of_pos (by linarith) _
  rw [infoRate_def, div_le_iff₀ hn_pos]
  calc Real.logb (q : ℝ) ((outputSet q n I).card : ℝ)
      ≤ Real.logb (q : ℝ) ((((n + 1) ^ 2 : ℕ) : ℝ) *
          (q : ℝ) ^ ((n : ℝ) * twoColoringCapacityFormula q)) :=
        (Real.logb_le_logb hq1 hpos (mul_pos (Nat.cast_pos.mpr (by positivity)) hrpow_pos)).mpr
          hcard_le
    _ = Real.logb (q : ℝ) (((n + 1) ^ 2 : ℕ) : ℝ) +
          Real.logb (q : ℝ) ((q : ℝ) ^ ((n : ℝ) * twoColoringCapacityFormula q)) :=
        Real.logb_mul (Nat.cast_ne_zero.mpr (by positivity)) hrpow_pos.ne'
    _ = 2 * Real.logb (q : ℝ) ((n : ℝ) + 1) + (n : ℝ) * twoColoringCapacityFormula q := by
        rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.logb_pow,
          Real.logb_rpow (by linarith) hq1.ne']
        norm_num
    _ = (twoColoringCapacityFormula q + 2 * Real.logb (q : ℝ) ((n : ℝ) + 1) / (n : ℝ)) *
          (n : ℝ) := by
        field_simp [hn_pos.ne']
        ring

/-- Helper: finite-`n` lower bound on the information rate of two distinct `(q - 1)`-colorings
evaluated at `m = ⌊twoColoringOptParam q * n⌋₊`. -/
private lemma le_infoRate_two_sub_one {q n : ℕ} (hq : 3 ≤ q) (hn : 1 ≤ n)
    {I : Fin 2 → Finset (Fin q)} (hI : IsColoringProfile (q - 1) I) :
    let m := ⌊twoColoringOptParam q * (n : ℝ)⌋₊
    let r : ℝ := (m : ℝ) / (n : ℝ)
    2 * (1 - r) * Real.logb (q : ℝ) 2 * Real.qaryEntropyBase 2 (r / (1 - r)) +
      (1 - 2 * r) * Real.logb (q : ℝ) ((q : ℝ) - 2) -
      2 * Real.logb (q : ℝ) ((n : ℝ) + 1) / (n : ℝ) ≤
      infoRate q n I := by
  intro m r
  have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < (q : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hs0, hshalf⟩ := twoColoringOptParam_mem_Ioo hq_real
  have hm_le_real : (m : ℝ) ≤ twoColoringOptParam q * (n : ℝ) :=
    Nat.floor_le (mul_nonneg hs0.le hn_pos.le)
  have hm_lt_half : (2 : ℝ) * (m : ℝ) < (n : ℝ) := by
    have h1 : twoColoringOptParam q * (n : ℝ) < (1 / 2) * (n : ℝ) :=
      mul_lt_mul_of_pos_right hshalf hn_pos
    linarith
  have h2m_lt_n : 2 * m < n := by exact_mod_cast hm_lt_half
  have hcard_eq := card_outputSet_two_sub_one_profile (n := n) hI
  have hterm_le :
      (((n - m).choose m * (n - m).choose m * (q - 2) ^ (n - m - m) : ℕ) : ℝ) ≤
        ((outputSet q n I).card : ℝ) := by
    rw [hcard_eq]
    exact_mod_cast Finset.single_le_sum
      (f := fun i ↦ ∑ j ∈ Finset.range (n - i + 1),
        (n - i).choose j * (n - j).choose i * (q - 2) ^ (n - i - j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    |>.trans' (Finset.single_le_sum
      (f := fun j ↦ (n - m).choose j * (n - j).choose m * (q - 2) ^ (n - m - j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega)))
  have hc := two_pow_binEntropy_div_le_choose (n := n - m) (k := m) (by omega)
  have hnm_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
  have hnm_pos : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by linarith
  have hdiv_le :
      (2 : ℝ) ^ (((n - m : ℕ) : ℝ) * Real.qaryEntropyBase 2 ((m : ℝ) / ((n - m : ℕ) : ℝ))) /
        ((n : ℝ) + 1) ≤
      (((n - m).choose m : ℕ) : ℝ) := by
    have hden : ((n - m : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (div_le_div_of_nonneg_left (Real.rpow_nonneg (by norm_num) _)
      (by linarith) hden).trans hc
  set E : ℝ := ((n - m : ℕ) : ℝ) * Real.qaryEntropyBase 2 ((m : ℝ) / ((n - m : ℕ) : ℝ))
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hq2_cast : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := Nat.cast_sub (by omega)
  have hnmm_cast : ((n - m - m : ℕ) : ℝ) = (n : ℝ) - 2 * (m : ℝ) := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hlow_prod :
      ((2 : ℝ) ^ E) ^ 2 * ((q : ℝ) - 2) ^ ((n : ℝ) - 2 * (m : ℝ)) / ((n : ℝ) + 1) ^ 2 ≤
        ((outputSet q n I).card : ℝ) := by
    have hsq := mul_self_le_mul_self
      (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)) hdiv_le
    rw [← sq, div_pow] at hsq
    calc ((2 : ℝ) ^ E) ^ 2 * ((q : ℝ) - 2) ^ ((n : ℝ) - 2 * (m : ℝ)) / ((n : ℝ) + 1) ^ 2
        = (((2 : ℝ) ^ E) ^ 2 / ((n : ℝ) + 1) ^ 2) * ((q : ℝ) - 2) ^ ((n : ℝ) - 2 * (m : ℝ)) := by
            ring
      _ ≤ ((((n - m).choose m : ℕ) : ℝ) * (((n - m).choose m : ℕ) : ℝ)) *
            (((q - 2 : ℕ) : ℝ) ^ (n - m - m)) := by
          rw [hq2_cast, ← Real.rpow_natCast ((q : ℝ) - 2) (n - m - m), hnmm_cast]
          exact mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hq2_pos.le _)
      _ ≤ ((outputSet q n I).card : ℝ) := by
          push_cast at hterm_le
          exact hterm_le
  have hlow_pos :
      0 < ((2 : ℝ) ^ E) ^ 2 * ((q : ℝ) - 2) ^ ((n : ℝ) - 2 * (m : ℝ)) / ((n : ℝ) + 1) ^ 2 := by
    positivity
  have hE_eq : E = (n : ℝ) * ((1 - r) * Real.qaryEntropyBase 2 (r / (1 - r))) := by
    dsimp only [E, r]
    rw [hnm_cast]
    field_simp [hn_pos.ne']
  have hn2m_eq : (n : ℝ) - 2 * (m : ℝ) = (n : ℝ) * (1 - 2 * r) := by
    dsimp only [r]
    field_simp [hn_pos.ne']
  rw [infoRate_def, le_div_iff₀ hn_pos]
  calc (2 * (1 - r) * Real.logb (q : ℝ) 2 * Real.qaryEntropyBase 2 (r / (1 - r)) +
          (1 - 2 * r) * Real.logb (q : ℝ) ((q : ℝ) - 2) -
          2 * Real.logb (q : ℝ) ((n : ℝ) + 1) / (n : ℝ)) * (n : ℝ)
      = 2 * E * Real.logb (q : ℝ) 2 +
          ((n : ℝ) - 2 * (m : ℝ)) * Real.logb (q : ℝ) ((q : ℝ) - 2) -
          2 * Real.logb (q : ℝ) ((n : ℝ) + 1) := by
        rw [hE_eq, hn2m_eq]
        field_simp [hn_pos.ne']
    _ = Real.logb (q : ℝ) (((2 : ℝ) ^ E) ^ 2 * ((q : ℝ) - 2) ^ ((n : ℝ) - 2 * (m : ℝ)) /
          ((n : ℝ) + 1) ^ 2) := by
        rw [Real.logb, Real.logb, Real.logb, Real.logb,
          Real.log_div (mul_ne_zero (pow_ne_zero 2 (Real.rpow_pos_of_pos (by norm_num) _).ne')
            (Real.rpow_pos_of_pos hq2_pos _).ne') (pow_ne_zero 2 (by linarith)),
          Real.log_mul (pow_ne_zero 2 (Real.rpow_pos_of_pos (by norm_num) _).ne')
            (Real.rpow_pos_of_pos hq2_pos _).ne',
          Real.log_pow, Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2),
          Real.log_rpow hq2_pos]
        norm_num
        ring
    _ ≤ Real.logb (q : ℝ) ((outputSet q n I).card : ℝ) :=
        (Real.logb_le_logb hq1 hlow_pos (Nat.cast_pos.mpr (card_outputSet_pos (by omega) n I))).mpr
          hlow_prod

/-- Helper: `Real.logb b (n + 1) / n → 0` as `n → ∞` for any base `b > 1`. -/
private lemma tendsto_logb_add_one_div {b : ℝ} (hb : 1 < b) :
    Filter.Tendsto (fun n : ℕ ↦ Real.logb b ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb
  have hsqrt_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ 2 * Real.sqrt ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun n : ℕ ↦ (2 * Real.sqrt ((n : ℝ) + 1) / (n : ℝ)) ^ 2)
        Filter.atTop (nhds 0) := by
      have heq : ∀ᶠ n : ℕ in Filter.atTop,
          (2 * Real.sqrt ((n : ℝ) + 1) / (n : ℝ)) ^ 2 =
            4 * (1 / (n : ℝ)) + 4 * ((1 / (n : ℝ)) ^ 2) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
        field_simp [hn0.ne']
        ring
      rw [Filter.tendsto_congr' heq]
      have hinv0 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) := by
        simpa only [one_div] using hinv0
      simpa using (hinv.const_mul 4).add ((hinv.pow 2).const_mul 4)
    rw [tendsto_zero_iff_norm_tendsto_zero] at hsq ⊢
    have hnorm : ∀ᶠ n : ℕ in Filter.atTop,
        ‖2 * Real.sqrt ((n : ℝ) + 1) / (n : ℝ)‖ ^ 2 =
          ‖(2 * Real.sqrt ((n : ℝ) + 1) / (n : ℝ)) ^ 2‖ := by
      filter_upwards with n
      simp [Real.norm_eq_abs]
    have hcont : Continuous fun x : ℝ ↦ Real.sqrt x := Real.continuous_sqrt
    have hlim := hcont.tendsto 0 |>.comp hsq
    rw [Real.sqrt_zero] at hlim
    refine Filter.Tendsto.congr' ?_ hlim
    filter_upwards [hnorm] with n hn
    rw [Function.comp_apply, ← hn, Real.sqrt_sq (norm_nonneg _)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hsqrt_tendsto.div_const (Real.log b)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact div_nonneg (Real.logb_nonneg hb (by linarith)) hn0.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have hlog_le : Real.log ((n : ℝ) + 1) ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by
      have h1 : Real.log ((n : ℝ) + 1) = 2 * Real.log (Real.sqrt ((n : ℝ) + 1)) := by
        have h2 : ((n : ℝ) + 1) = Real.sqrt ((n : ℝ) + 1) ^ (2 : ℕ) :=
          (Real.sq_sqrt (by linarith)).symm
        conv_lhs => rw [h2, Real.log_pow]
        norm_num
      have h2 := Real.log_le_sub_one_of_pos hsqrt_pos
      linarith
    rw [Real.logb, div_right_comm]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlog_le hn0.le) hlogb_pos.le

/-- Convergence of the joint information rate $\mathcal{R}_n(q, q-1, (I_1, I_2))$ as
$n \to \infty$ for any $q \ge 3$ and any two distinct $(q-1)$-colorings $I_1, I_2$. -/
theorem tendsto_infoRate_two_sub_one {q : ℕ} (hq : 3 ≤ q)
    {I : Fin 2 → Finset (Fin q)} (hI : IsColoringProfile (q - 1) I) :
    Filter.Tendsto (fun n : ℕ ↦ infoRate q n I) Filter.atTop
      (nhds (twoColoringCapacityFormula q)) := by
  have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) < (q : ℝ) := by linarith
  set s := twoColoringOptParam q
  obtain ⟨hs0, hshalf⟩ := twoColoringOptParam_mem_Ioo hq_real
  have h1s_ne : 1 - s ≠ 0 := by linarith
  have hlog_err := tendsto_logb_add_one_div hq1
  have hr_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ (⌊s * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) Filter.atTop (nhds s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ ↦ s - 1 / (n : ℝ)) (h := fun _ : ℕ ↦ s) ?_ tendsto_const_nhds ?_ ?_
    · have hinv0 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) := by
        simpa only [one_div] using hinv0
      simpa using tendsto_const_nhds.sub hinv
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hgt := Nat.sub_one_lt_floor (s * (n : ℝ))
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn0]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [div_le_iff₀ hn0]
      exact Nat.floor_le (mul_nonneg hs0.le hn0.le)
  have hlow_tendsto : Filter.Tendsto
      (fun n : ℕ ↦
        let r := (⌊s * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)
        2 * (1 - r) * Real.logb (q : ℝ) 2 * Real.qaryEntropyBase 2 (r / (1 - r)) +
          (1 - 2 * r) * Real.logb (q : ℝ) ((q : ℝ) - 2) -
          2 * Real.logb (q : ℝ) ((n : ℝ) + 1) / (n : ℝ))
      Filter.atTop (nhds (twoColoringCapacityFormula q)) := by
    have h1r : Filter.Tendsto (fun n : ℕ ↦ 1 - (⌊s * (n : ℝ)⌋₊ : ℝ) / (n : ℝ))
        Filter.atTop (nhds (1 - s)) := tendsto_const_nhds.sub hr_tendsto
    have hratio : Filter.Tendsto
        (fun n : ℕ ↦ ((⌊s * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) /
          (1 - (⌊s * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)))
        Filter.atTop (nhds (s / (1 - s))) := hr_tendsto.div h1r h1s_ne
    have hent := (Real.qaryEntropyBase_continuous 2).continuousAt.tendsto.comp hratio
    have hterm1 := ((h1r.const_mul 2).mul_const (Real.logb (q : ℝ) 2)).mul hent
    have hterm2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hr_tendsto.const_mul 2)).mul_const
      (Real.logb (q : ℝ) ((q : ℝ) - 2))
    have hterm3 : Filter.Tendsto
        (fun n : ℕ ↦ 2 * Real.logb (q : ℝ) ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds 0) := by
      simpa [mul_div_assoc] using hlog_err.const_mul 2
    have hlim_eq :
        2 * (1 - s) * Real.logb (q : ℝ) 2 * Real.qaryEntropyBase 2 (s / (1 - s)) +
          (1 - 2 * s) * Real.logb (q : ℝ) ((q : ℝ) - 2) - 0 =
        twoColoringCapacityFormula q := by
      have hlog4 : Real.logb (q : ℝ) 4 = 2 * Real.logb (q : ℝ) 2 := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [h4, Real.logb_pow]
        norm_num
      rw [twoColoringCapacityFormula_def]
      dsimp only [s]
      rw [hlog4]
      ring
    have htot := (hterm1.add hterm2).sub hterm3
    rwa [hlim_eq] at htot
  have hup_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ twoColoringCapacityFormula q +
        2 * Real.logb (q : ℝ) ((n : ℝ) + 1) / (n : ℝ))
      Filter.atTop (nhds (twoColoringCapacityFormula q)) := by
    have hterm3 : Filter.Tendsto
        (fun n : ℕ ↦ 2 * Real.logb (q : ℝ) ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds 0) := by
      simpa [mul_div_assoc] using hlog_err.const_mul 2
    simpa using tendsto_const_nhds.add hterm3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto hup_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact le_infoRate_two_sub_one hq hn hI
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact infoRate_two_sub_one_le hq hn hI

/-- For any $q \ge 3$ and any `(q - 1)`-coloring profile `I : Fin 2 → Finset (Fin q)`,
$$\mathcal{C}(q, q-1, \mathbf{I}) =
  \log_q(4)(1-s)\mathrm{H}\!\left(\frac{s}{1-s}\right) + (1-2s)\log_q(q-2),$$
where $s = \frac{1}{2} - \frac{\sqrt{(q+2)(q-2)}}{2(q+2)}$. -/
theorem capacity_two_sub_one {q : ℕ} (hq : 3 ≤ q) {I : Fin 2 → Finset (Fin q)}
    (hI : IsColoringProfile (q - 1) I) :
    capacity q I =
      let s := twoColoringOptParam q
      Real.logb q 4 * (1 - s) * Real.qaryEntropyBase 2 (s / (1 - s)) +
        (1 - 2 * s) * Real.logb q (q - 2) :=
  (tendsto_infoRate_two_sub_one hq hI).limsup_eq

/-- Pair formulation for two distinct `(q - 1)`-colorings `I₁, I₂` over `Fin q` (`3 ≤ q`):
$$\mathcal{C}(q, q-1, (I_1, I_2)) =
  \log_q(4)(1-s)\mathrm{H}\!\left(\frac{s}{1-s}\right) + (1-2s)\log_q(q-2).$$ -/
theorem capacity_two_sub_one_pair {q : ℕ} (hq : 3 ≤ q) {I₁ I₂ : Finset (Fin q)}
    (hI₁ : I₁.card = q - 1) (hI₂ : I₂.card = q - 1) (hne : I₁ ≠ I₂) :
    capacity q (twoColoringProfile I₁ I₂) =
      let s := twoColoringOptParam q
      Real.logb q 4 * (1 - s) * Real.qaryEntropyBase 2 (s / (1 - s)) +
        (1 - 2 * s) * Real.logb q (q - 2) :=
  capacity_two_sub_one hq (isColoringProfile_twoColoringProfile_iff.mpr ⟨hne, hI₁, hI₂⟩)

/-- Large-alphabet limit of the two `(q - 1)`-coloring capacity formula:
$\lim_{q \to \infty} \text{twoColoringCapacityFormula}(q) = 1$. -/
theorem tendsto_twoColoringCapacityFormula_atTop :
    Filter.Tendsto (fun q : ℕ ↦ twoColoringCapacityFormula q) Filter.atTop (nhds 1) := by
  have hlog_inv0 : Filter.Tendsto (fun q : ℕ ↦ (Real.log (q : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog_inv : Filter.Tendsto (fun q : ℕ ↦ 1 / Real.log (q : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [one_div] using hlog_inv0
  have hlow : Filter.Tendsto (fun q : ℕ ↦ 1 - Real.log 4 * (1 / Real.log (q : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (hlog_inv.const_mul (Real.log 4))
  have hup : Filter.Tendsto (fun q : ℕ ↦ 1 + Real.log 2 * (1 / Real.log (q : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (hlog_inv.const_mul (Real.log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4] with q hq
    have hq_real : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq1 : (1 : ℝ) < (q : ℝ) := by linarith
    set s := twoColoringOptParam q
    obtain ⟨hs0, hshalf⟩ := twoColoringOptParam_mem_Ioo (by linarith : (3 : ℝ) ≤ q)
    have hmul := twoColoringOptParam_mul_one_sub (by linarith : (3 : ℝ) ≤ q)
    have h1s_gt : (1 : ℝ) / 2 < 1 - s := by linarith
    have hratio_gt : (q : ℝ) / 4 < (1 - s) / s := by
      have h1 : (q + 2) * (1 - s) ^ 2 = (1 - s) / s := by
        have hpos : s ≠ 0 := hs0.ne'
        calc (q + 2) * (1 - s) ^ 2 = ((q + 2) * (s * (1 - s))) * ((1 - s) / s) := by
              field_simp [hpos]
          _ = (1 - s) / s := by rw [hmul, one_mul]
      nlinarith
    rw [twoColoringCapacityFormula_eq_logb_ratio (by linarith)]
    calc 1 - Real.log 4 * (1 / Real.log (q : ℝ))
        = Real.logb (q : ℝ) (q : ℝ) - Real.logb (q : ℝ) 4 := by
          rw [Real.logb_self_eq_one hq1, Real.logb]
          ring
      _ = Real.logb (q : ℝ) ((q : ℝ) / 4) :=
          (Real.logb_div (by linarith) (by norm_num)).symm
      _ ≤ Real.logb (q : ℝ) ((1 - s) / s) :=
          (Real.logb_le_logb hq1 (by linarith) (div_pos (by linarith) hs0)).mpr hratio_gt.le
  · filter_upwards [Filter.eventually_ge_atTop 3] with q hq
    have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq1 : (1 : ℝ) < (q : ℝ) := by linarith
    set s := twoColoringOptParam q
    obtain ⟨hs0, hshalf⟩ := twoColoringOptParam_mem_Ioo hq_real
    have hmul := twoColoringOptParam_mul_one_sub hq_real
    have hratio_lt : (1 - s) / s < 2 * (q : ℝ) := by
      have h1 : (q + 2) * (1 - s) ^ 2 = (1 - s) / s := by
        have hpos : s ≠ 0 := hs0.ne'
        calc (q + 2) * (1 - s) ^ 2 = ((q + 2) * (s * (1 - s))) * ((1 - s) / s) := by
              field_simp [hpos]
          _ = (1 - s) / s := by rw [hmul, one_mul]
      have h1s_sq : (1 - s) ^ 2 < 1 := by nlinarith
      nlinarith
    rw [twoColoringCapacityFormula_eq_logb_ratio hq_real]
    calc Real.logb (q : ℝ) ((1 - s) / s)
        ≤ Real.logb (q : ℝ) (2 * (q : ℝ)) :=
          (Real.logb_le_logb hq1 (div_pos (by linarith) hs0) (by linarith)).mpr hratio_lt.le
      _ = Real.logb (q : ℝ) 2 + Real.logb (q : ℝ) (q : ℝ) :=
          Real.logb_mul (by norm_num) (by linarith)
      _ = 1 + Real.log 2 * (1 / Real.log (q : ℝ)) := by
          rw [Real.logb_self_eq_one hq1, Real.logb, div_eq_mul_inv, one_div]
          ring

/-- For any family of `(q - 1)`-coloring profiles `I q` of size `2`, the channel capacity
$\mathcal{C}(q, q-1, \mathbf{I}_q)$ converges to $1$ as $q \to \infty$. -/
theorem tendsto_capacity_two_sub_one_atTop
    (I : ∀ q : ℕ, Fin 2 → Finset (Fin q))
    (hI : ∀ᶠ q in Filter.atTop, IsColoringProfile (q - 1) (I q)) :
    Filter.Tendsto (fun q : ℕ ↦ capacity q (I q)) Filter.atTop (nhds 1) := by
  refine tendsto_twoColoringCapacityFormula_atTop.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3, hI] with q hq hIq
  exact (capacity_two_sub_one hq hIq).symm

/-- Non-vacuity check on `q = 3` (`I₁ = {0, 1}`, `I₂ = {1, 2}`): `IsColoringProfile 2` holds and
the capacity equals `twoColoringCapacityFormula 3 = Real.logb 3 ((1 - s) / s) > 0`. -/
private theorem capacity_two_sub_one_nonvacuity_three :
    let I : Fin 2 → Finset (Fin 3) :=
      twoColoringProfile ({0, 1} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))
    IsColoringProfile 2 I ∧ 0 < capacity 3 I := by
  intro I
  have hI : IsColoringProfile 2 I :=
    isColoringProfile_twoColoringProfile_iff.mpr ⟨by decide, by decide, by decide⟩
  refine ⟨hI, ?_⟩
  rw [capacity_two_sub_one (by omega) hI]
  change 0 < twoColoringCapacityFormula 3
  rw [twoColoringCapacityFormula_eq_logb_ratio (by norm_num)]
  obtain ⟨hs0, hshalf⟩ := twoColoringOptParam_mem_Ioo (by norm_num : (3 : ℝ) ≤ 3)
  exact Real.logb_pos (by norm_num) ((one_lt_div hs0).mpr (by linarith))

end TwoColoringCapacity

end Papers.arxiv_2508_02229
