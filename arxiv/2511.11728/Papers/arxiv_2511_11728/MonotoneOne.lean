module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Goto, Genki Shibukawa,
   "Monotonicity of solutions to second order linear difference equations with constant
   coefficients", arXiv:2511.11728 (v1), https://arxiv.org/abs/2511.11728. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11728.Preliminaries

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Monotone Property 1 for Second-Order Linear Difference Equations

Formalizes Theorem 1.1 (`thm:monot1-2`), Theorem 1.3 (`thm:monot1`), Corollary 1.4
(`cor:monot1`), and Remark 3.1 (`rmk:Hartman-Aurel`) of Goto and Shibukawa
(`arXiv:2511.11728v1`, `GS_monotone.tex`).

## Main declarations

* Asymptotic monotone property 1 (Theorem 1.1): `eventually_monotone_prop1_iff`,
  `eventually_monotone_prop1_of_paper_cond`, `errata_thm1_1_counterexample_constant`,
  `errata_thm1_1_counterexample_alphaMinus`, `errata_thm1_1_counterexample_neg_a`.
* Monotone property 1 from index `k - 1` (Theorem 1.3): `monotone_prop1_of_init_and_eventually`,
  `monotone_prop1_from_iff`, `monotone_prop1_nat_iff`,
  `errata_thm1_3_nat_neg_one_counterexample`.
* Special values of complete homogeneous symmetric polynomials (Corollary 1.4): `cor_monot1_iff`.
* Hartman--Wintner sufficient condition (Remark 3.1): `seq_diff_succ_eq_hartman_wintner`,
  `strict_mono_of_hartman_wintner`.

## Source correspondence

* `GS_monotone.tex` (`arXiv:2511.11728v1`, Sections 1 and 3):
  `\label{thm:monot1-2}`,
  `\label{rmk:Hartman-Aurel}`.

## Formalization Notes

* In Theorem 1.1 (`thm:monot1-2`) and Theorem 1.3 (`thm:monot1`), the single-mode geometric
  eigenmodes `c₁ = c₀ * α₊` (when `α₊ > 0` and `c₀ * (α₊ - 1) ≥ 0`) and `c₁ = c₀ * α₋` (when
  `α₋ > 0` and `c₀ * (α₋ - 1) ≥ 0`) also yield eventually nondecreasing solutions; see
  `errata_thm1_1_counterexample_constant`, `errata_thm1_1_counterexample_alphaMinus`, and
  `errata_thm1_1_counterexample_neg_a`.
* In the `k = 0` specialization of Theorem 1.3 (`\label{eq:cond1 monot}`--
  `\label{eq:cond1 another monot}`), the condition `a_{-1} ≤ a_0 ≤ a_1` characterizes
  monotonicity for `n ≥ -1` (equivalently `a_{-1} ≤ a_0` together with `a_n ≤ a_{n+1}` for all
  `n : ℕ`); see `errata_thm1_3_nat_neg_one_counterexample`.
-/

public section

namespace Papers.arxiv_2511_11728

/-! ### Private difference identities and propagation helpers -/

private lemma seq_diff_binet {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0) (hΔ : 0 < a ^ 2 - 4 * b) (n : ℕ) :
    seq a b c₀ c₁ (n + 1) - seq a b c₀ c₁ n =
      (alphaPlus a b ^ n / Real.sqrt (a ^ 2 - 4 * b)) *
        ((alphaPlus a b - 1) * (c₁ - c₀ * alphaMinus a b) -
          (alphaMinus a b / alphaPlus a b) ^ n *
            (alphaMinus a b - 1) * (c₁ - c₀ * alphaPlus a b)) := by
  have hp0 : alphaPlus a b ≠ 0 := alphaPlus_ne_zero hab
  have hsq : Real.sqrt (a ^ 2 - 4 * b) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  rw [seq_eq_binet c₀ c₁ hΔ (n + 1), seq_eq_binet c₀ c₁ hΔ n, pow_succ, pow_succ, div_pow]
  have hpow : alphaPlus a b ^ n ≠ 0 := pow_ne_zero n hp0
  field_simp [hsq, hpow]
  ring

private lemma seq_diff_parabolic {a b c₀ c₁ : ℝ} (ha : a ≠ 0) (hΔ : a ^ 2 - 4 * b = 0) (n : ℕ) :
    seq a b c₀ c₁ (n + 2) - seq a b c₀ c₁ (n + 1) =
      alphaPlus a b ^ n *
        (((n + 1 : ℕ) : ℝ) * (alphaPlus a b - 1) * (c₁ - c₀ * alphaPlus a b) +
          alphaPlus a b * (c₁ - c₀ * alphaPlus a b) +
          c₀ * alphaPlus a b * (alphaPlus a b - 1)) := by
  have hp : alphaPlus a b = a / 2 := by rw [alphaPlus_def, hΔ, Real.sqrt_zero]; ring
  have hdom : domRootR a b = alphaPlus a b := by
    by_cases ha_pos : 0 < a
    · exact domRootR_eq_alphaPlus_of_pos ha_pos hΔ.symm.le
    · have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) ha
      have hm : alphaMinus a b = a / 2 := by rw [alphaMinus_def, hΔ, Real.sqrt_zero]; ring
      rw [domRootR_eq_alphaMinus_of_neg ha_neg hΔ.symm.le, hm, hp]
  rw [seq_eq_parabolic c₀ c₁ ha hΔ (n + 2), seq_eq_parabolic c₀ c₁ ha hΔ (n + 1),
    show n + 2 - 1 = n + 1 from rfl, Nat.add_sub_cancel, hdom,
    pow_succ (a := alphaPlus a b) (n := n + 1), pow_succ (a := alphaPlus a b) (n := n)]
  push_cast
  ring

private lemma b_eq_sub_one_of_alphaPlus_one {a b : ℝ} (hΔ : 0 ≤ a ^ 2 - 4 * b)
    (hp1 : alphaPlus a b = 1) : b = a - 1 := by
  have hsum := alphaPlus_add_alphaMinus a b
  have hmul := alphaPlus_mul_alphaMinus hΔ
  rw [hp1] at hsum hmul
  linarith

private lemma seq_diff_alphaPlus_one {a b c₀ c₁ : ℝ} (hΔ : 0 ≤ a ^ 2 - 4 * b)
    (hp1 : alphaPlus a b = 1) (n : ℕ) :
    seq a b c₀ c₁ (n + 1) - seq a b c₀ c₁ n = (a - 1) ^ n * (c₁ - c₀) := by
  have hb : b = a - 1 := b_eq_sub_one_of_alphaPlus_one hΔ hp1
  induction n with
  | zero => simp [seq_zero, seq_one]
  | succ k ih =>
    rw [seq_add_two_eq, pow_succ']
    linear_combination (a - 1) * ih - seq a b c₀ c₁ k * hb

private lemma seqZ_diff_alphaPlus_one {a b c₀ c₁ : ℝ} (hb : b ≠ 0) (hΔ : 0 ≤ a ^ 2 - 4 * b)
    (hp1 : alphaPlus a b = 1) (k m : ℕ) :
    seqZ a b c₀ c₁ ((k : ℤ) - 1 + m + 1) - seqZ a b c₀ c₁ ((k : ℤ) - 1 + m) =
      (a - 1) ^ m * (seqZ a b c₀ c₁ k - seqZ a b c₀ c₁ ((k : ℤ) - 1)) := by
  have hb_eq : b = a - 1 := b_eq_sub_one_of_alphaPlus_one hΔ hp1
  induction m with
  | zero => simp
  | succ r ih =>
    set z : ℤ := (k : ℤ) - 1 + r
    have hrec := seqZ_add_two (a := a) (c₀ := c₀) (c₁ := c₁) hb z
    have hz1 : z + 1 = (k : ℤ) - 1 + ((r + 1 : ℕ) : ℤ) := by dsimp [z]; omega
    have hz2 : z + 2 = (k : ℤ) - 1 + ((r + 1 : ℕ) : ℤ) + 1 := by dsimp [z]; omega
    rw [← hz2, ← hz1, pow_succ']
    linear_combination hrec - seqZ a b c₀ c₁ z * hb_eq + (a - 1) * ih

private lemma seqZ_diff_binet_ge_neg_one {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0)
    (hΔ : 0 < a ^ 2 - 4 * b) (j : ℤ) (hj : -1 ≤ j) :
    seqZ a b c₀ c₁ (j + 1) - seqZ a b c₀ c₁ j =
      (alphaPlus a b ^ j / Real.sqrt (a ^ 2 - 4 * b)) *
        ((alphaPlus a b - 1) * (c₁ - c₀ * alphaMinus a b) -
          (alphaMinus a b / alphaPlus a b) ^ j *
            (alphaMinus a b - 1) * (c₁ - c₀ * alphaPlus a b)) := by
  cases j with
  | ofNat n =>
    change seqZ a b c₀ c₁ ((n + 1 : ℕ) : ℤ) - seqZ a b c₀ c₁ (n : ℤ) =
      (alphaPlus a b ^ (n : ℤ) / Real.sqrt (a ^ 2 - 4 * b)) *
        ((alphaPlus a b - 1) * (c₁ - c₀ * alphaMinus a b) -
          (alphaMinus a b / alphaPlus a b) ^ (n : ℤ) *
            (alphaMinus a b - 1) * (c₁ - c₀ * alphaPlus a b))
    rw [seqZ_natCast, seqZ_natCast, zpow_natCast, zpow_natCast]
    exact seq_diff_binet hab hΔ n
  | negSucc m =>
    have hm : m = 0 := by omega
    subst hm
    have hb : b ≠ 0 := right_ne_zero_of_mul hab
    have hp0 : alphaPlus a b ≠ 0 := alphaPlus_ne_zero hab
    have hm0 : alphaMinus a b ≠ 0 := alphaMinus_ne_zero hab
    have hsq : Real.sqrt (a ^ 2 - 4 * b) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
    have hsum := alphaPlus_add_alphaMinus a b
    have hmul := alphaPlus_mul_alphaMinus hΔ.le
    have hsub := alphaPlus_sub_alphaMinus a b
    rw [show Int.negSucc 0 + 1 = (0 : ℤ) by rfl, show Int.negSucc 0 = (-1 : ℤ) by rfl,
      seqZ_zero, seqZ_neg_one hb, zpow_neg_one, zpow_neg_one, inv_div]
    set s : ℝ := Real.sqrt (a ^ 2 - 4 * b)
    have hs : alphaPlus a b - alphaMinus a b ≠ 0 := by rwa [hsub]
    calc
      c₀ - (a * c₀ - c₁) / b
        = (b * c₀ - a * c₀ + c₁) / b := by
          field_simp [hb]; ring
      _ = (alphaPlus a b * alphaMinus a b * c₀ -
            (alphaPlus a b + alphaMinus a b) * c₀ + c₁) /
            (alphaPlus a b * alphaMinus a b) := by
          congr 1
          · linear_combination c₀ * hsum - c₀ * hmul
          · exact hmul.symm
      _ = (alphaPlus a b)⁻¹ / s *
            ((alphaPlus a b - 1) * (c₁ - c₀ * alphaMinus a b) -
              alphaPlus a b / alphaMinus a b *
                (alphaMinus a b - 1) * (c₁ - c₀ * alphaPlus a b)) := by
          rw [← hsub]
          field_simp [hp0, hm0, hs]
          ring

private lemma seqZ_succ_eq_of_eigenmode {a b c₀ ρ : ℝ} (hab : a * b ≠ 0) (hΔ : 0 ≤ a ^ 2 - 4 * b)
    (hρ : ρ = alphaPlus a b ∨ ρ = alphaMinus a b) (z : ℤ) (hz : -1 ≤ z) :
    seqZ a b c₀ (c₀ * ρ) (z + 1) = ρ * seqZ a b c₀ (c₀ * ρ) z := by
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  have hsum := alphaPlus_add_alphaMinus a b
  have hmul := alphaPlus_mul_alphaMinus hΔ
  have hρ0 : ρ ≠ 0 := by
    rcases hρ with rfl | rfl
    · exact alphaPlus_ne_zero hab
    · exact alphaMinus_ne_zero hab
  have hquad : ρ ^ 2 - a * ρ + b = 0 := by
    rcases hρ with rfl | rfl
    · linear_combination alphaPlus a b * hsum - hmul
    · linear_combination alphaMinus a b * hsum - hmul
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = (m : ℤ) - 1 := ⟨(z + 1).toNat, by omega⟩
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_sub, neg_add_cancel, seqZ_zero, seqZ_neg_one hb]
    have hnum : a * c₀ - c₀ * ρ = c₀ * (b / ρ) := by
      field_simp [hρ0]
      linear_combination -c₀ * hquad
    rw [hnum]
    field_simp [hb, hρ0]
  | succ r ih =>
    set w : ℤ := (r : ℤ) - 1
    have hw1 : ((r + 1 : ℕ) : ℤ) - 1 = w + 1 := by dsimp [w]; omega
    have hw2 : ((r + 1 : ℕ) : ℤ) - 1 + 1 = w + 2 := by dsimp [w]; omega
    rw [hw2, hw1, ih (by dsimp [w]; omega)]
    have hrec := seqZ_add_two (a := a) (c₀ := c₀) (c₁ := c₀ * ρ) hb w
    rw [ih (by dsimp [w]; omega)] at hrec
    linear_combination hrec - seqZ a b c₀ (c₀ * ρ) w * hquad

private lemma seqZ_diff_geom {a b c₀ ρ : ℝ} (hab : a * b ≠ 0) (hΔ : 0 ≤ a ^ 2 - 4 * b)
    (hρ : ρ = alphaPlus a b ∨ ρ = alphaMinus a b) (k m : ℕ) :
    seqZ a b c₀ (c₀ * ρ) ((k : ℤ) - 1 + m + 1) - seqZ a b c₀ (c₀ * ρ) ((k : ℤ) - 1 + m) =
      ρ ^ m * (seqZ a b c₀ (c₀ * ρ) k - seqZ a b c₀ (c₀ * ρ) ((k : ℤ) - 1)) := by
  induction m with
  | zero => simp
  | succ r ih =>
    set z : ℤ := (k : ℤ) - 1 + r
    have hz1 : z + 1 = (k : ℤ) - 1 + ((r + 1 : ℕ) : ℤ) := by dsimp [z]; omega
    have hz2 : z + 1 + 1 = (k : ℤ) - 1 + ((r + 1 : ℕ) : ℤ) + 1 := by dsimp [z]; omega
    have h1 := seqZ_succ_eq_of_eigenmode (c₀ := c₀) hab hΔ hρ (z + 1) (by omega)
    have h0 := seqZ_succ_eq_of_eigenmode (c₀ := c₀) hab hΔ hρ z (by dsimp [z]; omega)
    rw [← hz2, ← hz1, pow_succ']
    linear_combination h1 - h0 + ρ * ih

private lemma nonneg_of_diff_geom {d : ℕ → ℝ} {q d0 : ℝ}
    (hstep : ∀ m : ℕ, d m = q ^ m * d0) (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d 1) (m : ℕ) :
    0 ≤ d m := by
  rw [hstep m]
  rcases hd0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
  · have hd1' : 0 ≤ q * d0 := by rwa [hstep 1, pow_one] at hd1
    exact mul_nonneg (pow_nonneg (nonneg_of_mul_nonneg_left hd1' hpos) m) hd0

/-! ### Private case analysis for Theorem 1.1 (`(a1)`--`(c2)` and negative discriminant) -/

private lemma not_seq_two_zeros {a b c₀ c₁ : ℝ} (hb : b ≠ 0) (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) (n : ℕ) :
    ¬ (seq a b c₀ c₁ n = 0 ∧ seq a b c₀ c₁ (n + 1) = 0) := by
  induction n with
  | zero =>
    rintro ⟨h0, h1⟩
    rw [seq_zero] at h0; rw [seq_one] at h1
    rcases hc with hc₀ | hc₁
    · exact hc₀ h0
    · exact hc₁ h1
  | succ k ih =>
    rintro ⟨h1, h2⟩
    apply ih
    refine ⟨?_, h1⟩
    have hrec := seq_add_two_eq a b c₀ c₁ k
    rw [h2, h1, mul_zero, zero_sub, eq_comm, neg_eq_zero, mul_eq_zero] at hrec
    exact hrec.resolve_left hb

private lemma ratio_step_identity {a b c₀ c₁ : ℝ} (n : ℕ)
    (ha0 : seq a b c₀ c₁ n ≠ 0) (ha1 : seq a b c₀ c₁ (n + 1) ≠ 0) :
    seq a b c₀ c₁ (n + 2) / seq a b c₀ c₁ (n + 1) =
      seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n -
        ((seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n) ^ 2 -
          a * (seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n) + b) /
          (seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n) := by
  rw [seq_add_two_eq]
  field_simp [ha0, ha1]
  ring

private lemma not_eventually_mono_of_disc_neg {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0)
    (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) (hΔ : a ^ 2 - 4 * b < 0) :
    ¬ (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → seq a b c₀ c₁ n ≤ seq a b c₀ c₁ (n + 1)) := by
  rintro ⟨n₀, hmono⟩
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  set δ : ℝ := (4 * b - a ^ 2) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hquad (x : ℝ) : δ ≤ x ^ 2 - a * x + b := by dsimp [δ]; nlinarith [sq_nonneg (x - a / 2)]
  have hnondec {m n : ℕ} (hm : n₀ ≤ m) (hmn : m ≤ n) : seq a b c₀ c₁ m ≤ seq a b c₀ c₁ n := by
    induction hmn with
    | refl => exact le_rfl
    | step hle ih => exact ih.trans (hmono _ (hm.trans hle))
  set r : ℕ → ℝ := fun n ↦ seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n
  by_cases hex_pos : ∃ N : ℕ, n₀ ≤ N ∧ 0 < seq a b c₀ c₁ N
  · obtain ⟨N, hN0, hNpos⟩ := hex_pos
    have hpos : ∀ n : ℕ, N ≤ n → 0 < seq a b c₀ c₁ n := fun n hn ↦
      lt_of_lt_of_le hNpos (hnondec hN0 hn)
    have hr1 : ∀ n : ℕ, N ≤ n → 1 ≤ r n := fun n hn ↦
      (one_le_div (hpos n hn)).mpr (hmono n (hN0.trans hn))
    have hstep_pos : 0 < δ / r N := div_pos hδ (lt_of_lt_of_le zero_lt_one (hr1 N le_rfl))
    have hstep (k : ℕ) :
        1 ≤ r (N + k) ∧ r (N + k) ≤ r N ∧ r (N + k) ≤ r N - (k : ℝ) * (δ / r N) := by
      induction k with
      | zero => simp [hr1 N le_rfl]
      | succ m ih =>
        obtain ⟨ih1, ihle, ihbd⟩ := ih
        have hr_step : r (N + (m + 1)) =
            r (N + m) - (r (N + m) ^ 2 - a * r (N + m) + b) / r (N + m) := by
          dsimp [r]; rw [show N + (m + 1) = N + m + 1 by omega]
          exact ratio_step_identity (N + m) (hpos _ (by omega)).ne' (hpos _ (by omega)).ne'
        have hrNm_pos : 0 < r (N + m) := lt_of_lt_of_le zero_lt_one ih1
        have hdrop : δ / r N ≤ (r (N + m) ^ 2 - a * r (N + m) + b) / r (N + m) :=
          calc δ / r N ≤ δ / r (N + m) := div_le_div_of_nonneg_left hδ.le hrNm_pos ihle
            _ ≤ (r (N + m) ^ 2 - a * r (N + m) + b) / r (N + m) :=
              div_le_div_of_nonneg_right (hquad _) hrNm_pos.le
        refine ⟨hr1 _ (by omega), ?_, ?_⟩
        · linarith
        · push_cast; linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (r N / (δ / r N))
    have hmulK : r N < (K : ℝ) * (δ / r N) := (div_lt_iff₀ hstep_pos).mp hK
    linarith [hstep K]
  · push Not at hex_pos
    have hneg : ∀ n : ℕ, n₀ ≤ n → seq a b c₀ c₁ n < 0 := fun n hn ↦
      lt_of_le_of_ne (hex_pos n hn) fun h0 ↦ not_seq_two_zeros hb hc n
        ⟨h0, le_antisymm (hex_pos (n + 1) (by omega)) (h0 ▸ hmono n hn)⟩
    have hr_bounds (n : ℕ) (hn : n₀ ≤ n) : 0 < r n ∧ r n ≤ 1 := by
      refine ⟨div_pos_of_neg_of_neg (hneg (n + 1) (by omega)) (hneg n hn), ?_⟩
      exact (div_le_iff_of_neg (hneg n hn)).mpr (by linarith [hmono n hn])
    have hstep (k : ℕ) : 0 < r (n₀ + k) ∧ r (n₀ + k) ≤ r n₀ - (k : ℝ) * δ := by
      induction k with
      | zero => simp [(hr_bounds n₀ le_rfl).1]
      | succ m ih =>
        obtain ⟨ih_pos, ihbd⟩ := ih
        have h_le1 : r (n₀ + m) ≤ 1 := (hr_bounds _ (by omega)).2
        have hr_step : r (n₀ + (m + 1)) =
            r (n₀ + m) - (r (n₀ + m) ^ 2 - a * r (n₀ + m) + b) / r (n₀ + m) := by
          dsimp [r]; rw [show n₀ + (m + 1) = n₀ + m + 1 by omega]
          exact ratio_step_identity (n₀ + m) (hneg _ (by omega)).ne (hneg _ (by omega)).ne
        have hdrop : δ ≤ (r (n₀ + m) ^ 2 - a * r (n₀ + m) + b) / r (n₀ + m) := by
          rw [le_div_iff₀ ih_pos]; nlinarith [hquad (r (n₀ + m))]
        refine ⟨(hr_bounds _ (by omega)).1, ?_⟩
        push_cast; linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (r n₀ / δ)
    have hmulK : r n₀ < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
    linarith [hstep K]

private lemma eventually_mono_eigenmode_iff {a b c₀ c₁ ρ : ℝ} (hab : a * b ≠ 0)
    (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) (hΔ : 0 ≤ a ^ 2 - 4 * b)
    (hρ : ρ = alphaPlus a b ∨ ρ = alphaMinus a b) (heig : c₁ = c₀ * ρ) :
    (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → seq a b c₀ c₁ n ≤ seq a b c₀ c₁ (n + 1)) ↔
      0 < ρ ∧ 0 ≤ c₀ * (ρ - 1) := by
  have hc₀ : c₀ ≠ 0 := by
    intro h0
    rcases hc with hc₀' | hc₁'
    · exact hc₀' h0
    · rw [heig, h0, zero_mul] at hc₁'; exact hc₁' rfl
  have hρ0 : ρ ≠ 0 := by
    rcases hρ with rfl | rfl
    · exact alphaPlus_ne_zero hab
    · exact alphaMinus_ne_zero hab
  have hdiff (n : ℕ) : seq a b c₀ c₁ (n + 1) - seq a b c₀ c₁ n = c₀ * (ρ - 1) * ρ ^ n := by
    rw [seq_eq_geom_of_eigenmode hΔ hρ heig (n + 1),
      seq_eq_geom_of_eigenmode hΔ hρ heig n, pow_succ']
    ring
  constructor
  · rintro ⟨n₀, hmono⟩
    have h0 : 0 ≤ c₀ * (ρ - 1) * ρ ^ n₀ := by
      rw [← hdiff n₀]; exact sub_nonneg.mpr (hmono n₀ le_rfl)
    have h1 : 0 ≤ c₀ * (ρ - 1) * ρ ^ (n₀ + 1) := by
      rw [← hdiff (n₀ + 1)]; exact sub_nonneg.mpr (hmono (n₀ + 1) (by omega))
    rcases lt_or_gt_of_ne hρ0 with hρ_neg | hρ_pos
    · exfalso
      have hcoeff : c₀ * (ρ - 1) ≠ 0 := mul_ne_zero hc₀ (by linarith)
      rw [pow_succ] at h1
      have h0_pos : 0 < c₀ * (ρ - 1) * ρ ^ n₀ :=
        lt_of_le_of_ne h0 (mul_ne_zero hcoeff (pow_ne_zero n₀ hρ0)).symm
      nlinarith
    · exact ⟨hρ_pos, nonneg_of_mul_nonneg_left h0 (pow_pos hρ_pos n₀)⟩
  · rintro ⟨hρ_pos, hcoeff⟩
    refine ⟨0, fun n _ ↦ ?_⟩
    rw [← sub_nonneg, hdiff n]
    exact mul_nonneg hcoeff (pow_nonneg hρ_pos.le n)

private lemma eventually_mono_case_a1_b1 {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0)
    (hΔ : 0 < a ^ 2 - 4 * b) (ha : 0 < a) (hp_ne : 1 ≠ alphaPlus a b)
    (hcoeff_ne : c₁ - c₀ * alphaMinus a b ≠ 0) :
    (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → seq a b c₀ c₁ n ≤ seq a b c₀ c₁ (n + 1)) ↔
      0 < (alphaPlus a b - 1) * (c₁ - c₀ * alphaMinus a b) := by
  have ⟨hp_abs, hlt_abs⟩ := (pos_and_disc_pos_iff_abs_alphaPlus_gt hab hΔ.le).mp ⟨ha, hΔ⟩
  have hp_pos : 0 < alphaPlus a b := by
    by_contra! hle
    have hp_neg : alphaPlus a b < 0 := lt_of_le_of_ne hle (alphaPlus_ne_zero hab)
    rw [abs_of_neg hp_neg] at hp_abs
    linarith
  have hsqrt_pos : 0 < Real.sqrt (a ^ 2 - 4 * b) := Real.sqrt_pos.mpr hΔ
  set L : ℝ := (alphaPlus a b - 1) * (c₁ - c₀ * alphaMinus a b)
  set K : ℝ := (alphaMinus a b - 1) * (c₁ - c₀ * alphaPlus a b)
  set q : ℝ := alphaMinus a b / alphaPlus a b
  have hq_abs : |q| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.mpr hp_pos.ne')]; exact hlt_abs
  have hlim : Filter.Tendsto (fun n : ℕ ↦ L - q ^ n * K) Filter.atTop (nhds L) := by
    simpa using tendsto_const_nhds (x := L).sub
      ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq_abs).mul_const K)
  have hL_ne : L ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hp_ne.symm) hcoeff_ne
  constructor
  · rintro ⟨n₀, hmono⟩
    refine lt_of_le_of_ne (ge_of_tendsto hlim ?_) hL_ne.symm
    refine Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
    have hsub : 0 ≤ seq a b c₀ c₁ (n + 1) - seq a b c₀ c₁ n := sub_nonneg.mpr (hmono n hn)
    rw [seq_diff_binet hab hΔ n] at hsub
    have hfac := nonneg_of_mul_nonneg_right hsub (div_pos (pow_pos hp_pos n) hsqrt_pos)
    dsimp [L, K, q]
    linarith
  · intro hL_pos
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
      (hlim.eventually (Ioi_mem_nhds (show L / 2 < L by linarith)))
    refine ⟨n₀, fun n hn ↦ ?_⟩
    rw [← sub_nonneg, seq_diff_binet hab hΔ n]
    refine mul_nonneg (div_nonneg (pow_nonneg hp_pos.le n) hsqrt_pos.le) ?_
    have hgt := hn₀ n hn
    linarith

private lemma not_eventually_mono_case_a2_b2 {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0)
    (hΔ : 0 < a ^ 2 - 4 * b) (ha : a < 0) (hcoeff_ne : c₁ - c₀ * alphaPlus a b ≠ 0) :
    ¬ (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → seq a b c₀ c₁ n ≤ seq a b c₀ c₁ (n + 1)) := by
  rintro ⟨n₀, hmono⟩
  have hlt_abs : |alphaPlus a b| < |alphaMinus a b| :=
    (neg_and_disc_pos_iff_abs_alphaPlus_lt hab hΔ.le).mp ⟨ha, hΔ⟩
  have hsqrt_pos : 0 < Real.sqrt (a ^ 2 - 4 * b) := Real.sqrt_pos.mpr hΔ
  have hm_neg : alphaMinus a b < 0 := by rw [alphaMinus_def]; linarith
  have hm0 : alphaMinus a b ≠ 0 := hm_neg.ne
  have hp0 : alphaPlus a b ≠ 0 := alphaPlus_ne_zero hab
  set L : ℝ := -((alphaMinus a b - 1) * (c₁ - c₀ * alphaPlus a b))
  set K : ℝ := (alphaPlus a b - 1) * (c₁ - c₀ * alphaMinus a b)
  set q : ℝ := alphaPlus a b / alphaMinus a b
  have hq_abs : |q| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.mpr hm0)]; exact hlt_abs
  have hL_ne : L ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by linarith) hcoeff_ne)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ q ^ n * K + L) Filter.atTop (nhds L) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq_abs).mul_const K).add
      (tendsto_const_nhds (x := L))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp hlim (|L| / 2) (half_pos (abs_pos.mpr hL_ne)))
  set m : ℕ := max n₀ N
  have hfactor (k : ℕ) :
      seq a b c₀ c₁ (k + 1) - seq a b c₀ c₁ k =
        (alphaMinus a b ^ k / Real.sqrt (a ^ 2 - 4 * b)) * (q ^ k * K + L) := by
    rw [seq_diff_binet hab hΔ k]
    have hp_pow : alphaPlus a b ^ k ≠ 0 := pow_ne_zero k hp0
    have hm_pow : alphaMinus a b ^ k ≠ 0 := pow_ne_zero k hm0
    dsimp [q, K, L]
    rw [div_pow, div_pow]
    field_simp [hsqrt_pos.ne', hp_pow, hm_pow]
    ring
  have hsign (k : ℕ) (hkm : n₀ ≤ k) (hkN : N ≤ k) : 0 ≤ L * alphaMinus a b ^ k := by
    have hbd : |q ^ k * K + L - L| < |L| / 2 := by simpa [Real.dist_eq] using hN k hkN
    have habs : |L * (q ^ k * K + L - L)| ≤ |L| * (|L| / 2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbd.le (abs_nonneg L)
    have htri := (abs_le.mp habs).1
    have hL_pos : 0 < L * (q ^ k * K + L) := by nlinarith [sq_pos_of_ne_zero hL_ne, sq_abs L]
    have hsub : 0 ≤ (alphaMinus a b ^ k / Real.sqrt (a ^ 2 - 4 * b)) * (q ^ k * K + L) := by
      rw [← hfactor k]; exact sub_nonneg.mpr (hmono k hkm)
    have hmul : 0 ≤ (L * alphaMinus a b ^ k) * (L * (q ^ k * K + L)) := by
      have hid : (L * alphaMinus a b ^ k) * (L * (q ^ k * K + L)) =
          (L ^ 2 * Real.sqrt (a ^ 2 - 4 * b)) *
            ((alphaMinus a b ^ k / Real.sqrt (a ^ 2 - 4 * b)) * (q ^ k * K + L)) := by
        field_simp [hsqrt_pos.ne']
      rw [hid]
      exact mul_nonneg (by positivity) hsub
    exact nonneg_of_mul_nonneg_left hmul hL_pos
  have hs0 : 0 < L * alphaMinus a b ^ m :=
    lt_of_le_of_ne (hsign m (le_max_left n₀ N) (le_max_right n₀ N))
      (mul_ne_zero hL_ne (pow_ne_zero m hm0)).symm
  have hs1 := hsign (m + 1) (by omega) (by omega)
  rw [pow_succ] at hs1
  nlinarith

private lemma eventually_mono_case_a3_b3 {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0)
    (hΔ : a ^ 2 - 4 * b = 0) (hp_ne : 1 ≠ alphaPlus a b)
    (hcoeff_ne : c₁ - c₀ * alphaPlus a b ≠ 0) :
    (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → seq a b c₀ c₁ n ≤ seq a b c₀ c₁ (n + 1)) ↔
      0 < a ∧ 0 < (alphaPlus a b - 1) * (c₁ - c₀ * alphaMinus a b) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hp_eq : alphaPlus a b = a / 2 := by rw [alphaPlus_def, hΔ, Real.sqrt_zero]; ring
  have hm_eq : alphaMinus a b = a / 2 := by rw [alphaMinus_def, hΔ, Real.sqrt_zero]; ring
  have hp0 : alphaPlus a b ≠ 0 := alphaPlus_ne_zero hab
  set A : ℝ := (alphaPlus a b - 1) * (c₁ - c₀ * alphaPlus a b)
  set B : ℝ := alphaPlus a b * (c₁ - c₀ * alphaPlus a b) +
    c₀ * alphaPlus a b * (alphaPlus a b - 1)
  have hA_ne : A ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hp_ne.symm) hcoeff_ne
  have hpar (k : ℕ) :
      seq a b c₀ c₁ (k + 2) - seq a b c₀ c₁ (k + 1) =
        alphaPlus a b ^ k * (((k + 1 : ℕ) : ℝ) * A + B) := by
    rw [seq_diff_parabolic ha hΔ k]; dsimp [A, B]; ring
  constructor
  · rintro ⟨n₀, hmono⟩
    have hp_pos : 0 < alphaPlus a b := by
      by_contra! hle
      have hp_neg : alphaPlus a b < 0 := lt_of_le_of_ne hle hp0
      obtain ⟨N, hN⟩ := exists_nat_gt (|B| / |A|)
      set m : ℕ := max n₀ N
      have hsign (k : ℕ) (hkm : n₀ ≤ k) (hkN : N ≤ k) : 0 ≤ A * alphaPlus a b ^ k := by
        have hlt : |B| < (k : ℝ) * |A| := (div_lt_iff₀ (abs_pos.mpr hA_ne)).mp
          (lt_of_lt_of_le hN (Nat.cast_le.mpr hkN))
        have htri := (abs_le.mp (by rw [abs_mul] : |A * B| ≤ |A| * |B|)).1
        have hlin : 0 < A * (((k + 1 : ℕ) : ℝ) * A + B) := by
          have hA_pos_sq : 0 < A ^ 2 := sq_pos_of_ne_zero hA_ne
          have hA_abs_pos : 0 < |A| := abs_pos.mpr hA_ne
          push_cast
          nlinarith [sq_abs A]
        have hsub : 0 ≤ alphaPlus a b ^ k * (((k + 1 : ℕ) : ℝ) * A + B) := by
          rw [← hpar k]; exact sub_nonneg.mpr (hmono (k + 1) (by omega))
        have hmul : 0 ≤ (A * alphaPlus a b ^ k) * (A * (((k + 1 : ℕ) : ℝ) * A + B)) := by
          have hid : (A * alphaPlus a b ^ k) * (A * (((k + 1 : ℕ) : ℝ) * A + B)) =
              A ^ 2 * (alphaPlus a b ^ k * (((k + 1 : ℕ) : ℝ) * A + B)) := by ring
          rw [hid]; exact mul_nonneg (sq_nonneg A) hsub
        exact nonneg_of_mul_nonneg_left hmul hlin
      have hs0 : 0 < A * alphaPlus a b ^ m :=
        lt_of_le_of_ne (hsign m (le_max_left n₀ N) (le_max_right n₀ N))
          (mul_ne_zero hA_ne (pow_ne_zero m hp0)).symm
      have hs1 := hsign (m + 1) (by omega) (by omega)
      rw [pow_succ] at hs1
      nlinarith
    have ha_pos : 0 < a := by linarith
    have hA_pos : 0 < A := by
      by_contra! hle
      have hA_neg : A < 0 := lt_of_le_of_ne hle hA_ne
      obtain ⟨N, hN⟩ := exists_nat_gt (B / (-A))
      set m : ℕ := max n₀ N
      have hsub : 0 ≤ alphaPlus a b ^ m * (((m + 1 : ℕ) : ℝ) * A + B) := by
        rw [← hpar m]; exact sub_nonneg.mpr (hmono (m + 1) (by omega))
      have hlin_nonneg : 0 ≤ ((m + 1 : ℕ) : ℝ) * A + B :=
        nonneg_of_mul_nonneg_right hsub (pow_pos hp_pos m)
      have hlt : B < (m : ℝ) * (-A) := (div_lt_iff₀ (neg_pos.mpr hA_neg)).mp
        (lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_right n₀ N)))
      push_cast at hlin_nonneg
      nlinarith
    refine ⟨ha_pos, ?_⟩
    rw [hm_eq, ← hp_eq]
    exact hA_pos
  · rintro ⟨ha_pos, hA_pos⟩
    have hp_pos : 0 < alphaPlus a b := by linarith
    have hpm : alphaPlus a b = alphaMinus a b := by rw [hp_eq, hm_eq]
    have hA_pos' : 0 < A := by
      dsimp [A]; conv_rhs => rhs; rw [hpm]
      exact hA_pos
    obtain ⟨N, hN⟩ := exists_nat_gt (|B| / A)
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    rw [← sub_nonneg, hpar m]
    refine mul_nonneg (pow_nonneg hp_pos.le m) ?_
    have hlt : |B| < (m : ℝ) * A := (div_lt_iff₀ hA_pos').mp
      (lt_of_lt_of_le hN (Nat.cast_le.mpr (by omega)))
    have hB : -|B| ≤ B := neg_abs_le B
    push_cast
    nlinarith

private lemma eventually_mono_case_c1_c2 {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0)
    (hΔ : 0 ≤ a ^ 2 - 4 * b) (hp1 : alphaPlus a b = 1) :
    (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → seq a b c₀ c₁ n ≤ seq a b c₀ c₁ (n + 1)) ↔
      seq a b c₀ c₁ 0 ≤ seq a b c₀ c₁ 1 ∧ seq a b c₀ c₁ 1 ≤ seq a b c₀ c₁ 2 := by
  have hb : b = a - 1 := b_eq_sub_one_of_alphaPlus_one hΔ hp1
  have ha1_ne : a - 1 ≠ 0 := by rw [← hb]; exact right_ne_zero_of_mul hab
  constructor
  · rintro ⟨n₀, hmono⟩
    by_cases hd0 : c₁ - c₀ = 0
    · refine ⟨?_, ?_⟩ <;> rw [← sub_nonneg, seq_diff_alphaPlus_one hΔ hp1, hd0, mul_zero]
    · have h0 : 0 ≤ (a - 1) ^ n₀ * (c₁ - c₀) := by
        rw [← seq_diff_alphaPlus_one hΔ hp1 n₀]; exact sub_nonneg.mpr (hmono n₀ le_rfl)
      have h1 : 0 ≤ (a - 1) ^ (n₀ + 1) * (c₁ - c₀) := by
        rw [← seq_diff_alphaPlus_one hΔ hp1 (n₀ + 1)]
        exact sub_nonneg.mpr (hmono (n₀ + 1) (by omega))
      have ha1_pos : 0 < a - 1 := by
        by_contra! hle
        have h0_pos : 0 < (a - 1) ^ n₀ * (c₁ - c₀) :=
          lt_of_le_of_ne h0 (mul_ne_zero (pow_ne_zero n₀ ha1_ne) hd0).symm
        rw [pow_succ'] at h1
        nlinarith [lt_of_le_of_ne hle ha1_ne]
      have h0_pos : 0 < (a - 1) ^ n₀ * (c₁ - c₀) :=
        lt_of_le_of_ne h0 (mul_ne_zero (pow_ne_zero n₀ ha1_ne) hd0).symm
      have hd_pos : 0 < c₁ - c₀ := pos_of_mul_pos_right h0_pos (pow_nonneg ha1_pos.le n₀)
      refine ⟨?_, ?_⟩
      · rw [← sub_nonneg, seq_diff_alphaPlus_one hΔ hp1 0]; simp [hd_pos.le]
      · rw [← sub_nonneg, seq_diff_alphaPlus_one hΔ hp1 1]
        simp only [pow_one]
        exact mul_nonneg ha1_pos.le hd_pos.le
  · rintro ⟨h01, h12⟩
    refine ⟨0, fun n _ ↦ ?_⟩
    rw [← sub_nonneg]
    exact nonneg_of_diff_geom (d := fun m : ℕ ↦ seq a b c₀ c₁ (m + 1) - seq a b c₀ c₁ m)
      (q := a - 1) (d0 := c₁ - c₀) (seq_diff_alphaPlus_one hΔ hp1)
      (by simpa [seq_zero, seq_one] using sub_nonneg.mpr h01) (sub_nonneg.mpr h12) n

/-! ### Theorem 1.1 (`thm:monot1-2`): asymptotic monotone property 1 and errata -/

/-- Sharp repaired characterization of asymptotic monotone property 1 (Theorem 1.1 of Goto and
Shibukawa), incorporating the single-mode geometric eigenmodes `c₁ = c₀ * α₊` and
`c₁ = c₀ * α₋`. -/
theorem eventually_monotone_prop1_iff {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0)
    (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) :
    (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → seq a b c₀ c₁ n ≤ seq a b c₀ c₁ (n + 1)) ↔
      0 ≤ a ^ 2 - 4 * b ∧
        ((1 ≠ alphaPlus a b ∧ 0 < alphaPlus a b ∧ 0 < a ∧
            0 < (alphaPlus a b - 1) * (c₁ - c₀ * alphaMinus a b)) ∨
         (alphaPlus a b = 1 ∧
            seq a b c₀ c₁ 0 ≤ seq a b c₀ c₁ 1 ∧ seq a b c₀ c₁ 1 ≤ seq a b c₀ c₁ 2) ∨
         (c₁ = c₀ * alphaPlus a b ∧ 0 < alphaPlus a b ∧
            0 ≤ c₀ * (alphaPlus a b - 1)) ∨
         (c₁ = c₀ * alphaMinus a b ∧ 0 < alphaMinus a b ∧
            0 ≤ c₀ * (alphaMinus a b - 1))) := by
  by_cases hΔ_neg : a ^ 2 - 4 * b < 0
  · exact ⟨fun h ↦ absurd h (not_eventually_mono_of_disc_neg hab hc hΔ_neg),
      fun ⟨hΔ, _⟩ ↦ absurd hΔ (not_le_of_gt hΔ_neg)⟩
  have hΔ : 0 ≤ a ^ 2 - 4 * b := not_lt.mp hΔ_neg
  by_cases hp_eig : c₁ = c₀ * alphaPlus a b
  · constructor
    · intro h
      have ⟨hp_pos, hcoeff⟩ :=
        (eventually_mono_eigenmode_iff hab hc hΔ (Or.inl rfl) hp_eig).mp h
      exact ⟨hΔ, Or.inr (Or.inr (Or.inl ⟨hp_eig, hp_pos, hcoeff⟩))⟩
    · rintro ⟨_, h1 | h2 | ⟨_, hp_pos, hcoeff⟩ | ⟨heig'', hm_pos, hcoeff⟩⟩
      · refine (eventually_mono_eigenmode_iff hab hc hΔ (Or.inl rfl) hp_eig).mpr ⟨h1.2.1, ?_⟩
        have hsub : c₁ - c₀ * alphaMinus a b = c₀ * Real.sqrt (a ^ 2 - 4 * b) := by
          rw [hp_eig, ← alphaPlus_sub_alphaMinus]; ring
        have h2 := h1.2.2.2
        rw [hsub] at h2
        have hΔ_pos : 0 < a ^ 2 - 4 * b := by
          rcases hΔ.eq_or_lt with h0 | hpos
          · rw [← h0, Real.sqrt_zero, mul_zero, mul_zero] at h2; exact absurd h2 (lt_irrefl 0)
          · exact hpos
        have hid : c₀ * (alphaPlus a b - 1) * Real.sqrt (a ^ 2 - 4 * b) =
            (alphaPlus a b - 1) * (c₀ * Real.sqrt (a ^ 2 - 4 * b)) := by ring
        exact nonneg_of_mul_nonneg_left (hid ▸ h2.le) (Real.sqrt_pos.mpr hΔ_pos)
      · exact (eventually_mono_case_c1_c2 hab hΔ h2.1).mpr h2.2
      · exact (eventually_mono_eigenmode_iff hab hc hΔ (Or.inl rfl) hp_eig).mpr ⟨hp_pos, hcoeff⟩
      · exact (eventually_mono_eigenmode_iff hab hc hΔ (Or.inr rfl) heig'').mpr ⟨hm_pos, hcoeff⟩
  by_cases hm_eig : c₁ = c₀ * alphaMinus a b
  · constructor
    · intro h
      have ⟨hm_pos, hcoeff⟩ :=
        (eventually_mono_eigenmode_iff hab hc hΔ (Or.inr rfl) hm_eig).mp h
      exact ⟨hΔ, Or.inr (Or.inr (Or.inr ⟨hm_eig, hm_pos, hcoeff⟩))⟩
    · rintro ⟨_, h1 | h2 | ⟨heig', _, _⟩ | ⟨_, hm_pos, hcoeff⟩⟩
      · have hprod := h1.2.2.2
        rw [hm_eig, sub_self, mul_zero] at hprod
        exact absurd hprod (lt_irrefl 0)
      · exact (eventually_mono_case_c1_c2 hab hΔ h2.1).mpr h2.2
      · exact absurd heig' hp_eig
      · exact (eventually_mono_eigenmode_iff hab hc hΔ (Or.inr rfl) hm_eig).mpr ⟨hm_pos, hcoeff⟩
  have hp_diff_ne : c₁ - c₀ * alphaPlus a b ≠ 0 := sub_ne_zero.mpr hp_eig
  have hm_diff_ne : c₁ - c₀ * alphaMinus a b ≠ 0 := sub_ne_zero.mpr hm_eig
  by_cases hp1 : alphaPlus a b = 1
  · constructor
    · intro h
      exact ⟨hΔ, Or.inr (Or.inl ⟨hp1, (eventually_mono_case_c1_c2 hab hΔ hp1).mp h⟩)⟩
    · rintro ⟨_, h1 | h2 | ⟨heig', _, _⟩ | ⟨heig'', _, _⟩⟩
      · exact absurd hp1 h1.1.symm
      · exact (eventually_mono_case_c1_c2 hab hΔ hp1).mpr h2.2
      · exact absurd heig' hp_eig
      · exact absurd heig'' hm_eig
  have hp_ne : 1 ≠ alphaPlus a b := Ne.symm hp1
  rcases hΔ.eq_or_lt with hΔ_zero | hΔ_pos
  · replace hΔ_zero := hΔ_zero.symm
    constructor
    · intro h
      have ⟨ha_pos, hprod⟩ := (eventually_mono_case_a3_b3 hab hΔ_zero hp_ne hp_diff_ne).mp h
      have hp_pos : 0 < alphaPlus a b := by rw [alphaPlus_def, hΔ_zero, Real.sqrt_zero]; linarith
      exact ⟨hΔ, Or.inl ⟨hp_ne, hp_pos, ha_pos, hprod⟩⟩
    · rintro ⟨_, h1 | h2 | ⟨heig', _, _⟩ | ⟨heig'', _, _⟩⟩
      · exact (eventually_mono_case_a3_b3 hab hΔ_zero hp_ne hp_diff_ne).mpr ⟨h1.2.2.1, h1.2.2.2⟩
      · exact absurd h2.1 hp1
      · exact absurd heig' hp_eig
      · exact absurd heig'' hm_eig
  · rcases lt_or_gt_of_ne (left_ne_zero_of_mul hab) with ha_neg | ha_pos
    · constructor
      · intro h; exact absurd h (not_eventually_mono_case_a2_b2 hab hΔ_pos ha_neg hp_diff_ne)
      · rintro ⟨_, h1 | h2 | ⟨heig', _, _⟩ | ⟨heig'', _, _⟩⟩
        · linarith [h1.2.2.1]
        · exact absurd h2.1 hp1
        · exact absurd heig' hp_eig
        · exact absurd heig'' hm_eig
    · constructor
      · intro h
        have hprod := (eventually_mono_case_a1_b1 hab hΔ_pos ha_pos hp_ne hm_diff_ne).mp h
        have hp_pos : 0 < alphaPlus a b := by
          have := Real.sqrt_nonneg (a ^ 2 - 4 * b); rw [alphaPlus_def]; linarith
        exact ⟨hΔ, Or.inl ⟨hp_ne, hp_pos, ha_pos, hprod⟩⟩
      · rintro ⟨_, h1 | h2 | ⟨heig', _, _⟩ | ⟨heig'', _, _⟩⟩
        · exact (eventually_mono_case_a1_b1 hab hΔ_pos ha_pos hp_ne hm_diff_ne).mpr h1.2.2.2
        · exact absurd h2.1 hp1
        · exact absurd heig' hp_eig
        · exact absurd heig'' hm_eig

/-- Sufficiency of the paper's original condition in Theorem 1.1 (`\label{eq:monotonic cond 1}`
and `\label{eq:monotonic cond 2}`). -/
theorem eventually_monotone_prop1_of_paper_cond {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0)
    (hΔ : 0 ≤ a ^ 2 - 4 * b)
    (hcond :
      (1 ≠ alphaPlus a b ∧ 0 < alphaPlus a b ∧ 0 < a ∧
          0 < (alphaPlus a b - 1) * (c₁ - c₀ * alphaMinus a b)) ∨
      (alphaPlus a b = 1 ∧
          seq a b c₀ c₁ 0 ≤ seq a b c₀ c₁ 1 ∧ seq a b c₀ c₁ 1 ≤ seq a b c₀ c₁ 2)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → seq a b c₀ c₁ n ≤ seq a b c₀ c₁ (n + 1) := by
  by_cases hc : c₀ ≠ 0 ∨ c₁ ≠ 0
  · exact (eventually_monotone_prop1_iff hab hc).mpr ⟨hΔ, hcond.imp id (fun h ↦ Or.inl h)⟩
  · push Not at hc
    rcases hc with ⟨rfl, rfl⟩
    refine ⟨0, fun n _ ↦ ?_⟩
    have h0 : ∀ m : ℕ, seq a b 0 0 m = 0 := fun m ↦ by
      induction m using Nat.twoStepInduction with
      | zero => simp
      | one => simp
      | more k ih0 ih1 => rw [seq_add_two_eq, ih0, ih1]; ring
    rw [h0 n, h0 (n + 1)]

/-- Compiled-source erratum witness for Theorem 1.1: `(a, b, c₀, c₁) = (3, 2, 1, 1)` gives the
constant sequence `a_n = 1` with `α₊ = 2`, `α₋ = 1`, and `c₁ - c₀ * α₋ = 0`. -/
theorem errata_thm1_1_counterexample_constant :
    (3 : ℝ) * 2 ≠ 0 ∧ ((1 : ℝ) ≠ 0 ∨ (1 : ℝ) ≠ 0) ∧
      (∀ n : ℕ, seq 3 2 1 1 n ≤ seq 3 2 1 1 (n + 1)) ∧
      alphaPlus 3 2 = 2 ∧ alphaMinus 3 2 = 1 ∧
      (1 : ℝ) - 1 * alphaMinus 3 2 = 0 := by
  have hsqrt : Real.sqrt ((3 : ℝ) ^ 2 - 4 * 2) = 1 := by norm_num
  have hp : alphaPlus 3 2 = 2 := by rw [alphaPlus_def, hsqrt]; norm_num
  have hm : alphaMinus 3 2 = 1 := by rw [alphaMinus_def, hsqrt]; norm_num
  refine ⟨by norm_num, Or.inl one_ne_zero, fun n ↦ ?_, hp, hm, by rw [hm]; ring⟩
  have hseq (k : ℕ) : seq 3 2 1 1 k = 1 := by
    rw [seq_eq_geom_of_eigenmode (by norm_num) (Or.inr rfl) (by rw [hm]; ring) k, hm, one_pow,
      mul_one]
  rw [hseq n, hseq (n + 1)]

/-- Compiled-source erratum witness for Theorem 1.1: `(a, b, c₀, c₁) = (3/4, 1/8, -1, -1/4)`
gives `a_n = -(1/4)^n` with `α₊ = 1/2`, `α₋ = 1/4`, and `c₁ - c₀ * α₋ = 0`. -/
theorem errata_thm1_1_counterexample_alphaMinus :
    (3 / 4 : ℝ) * (1 / 8) ≠ 0 ∧ ((-1 : ℝ) ≠ 0 ∨ (-1 / 4 : ℝ) ≠ 0) ∧
      (∀ n : ℕ, seq (3 / 4) (1 / 8) (-1) (-1 / 4) n ≤
        seq (3 / 4) (1 / 8) (-1) (-1 / 4) (n + 1)) ∧
      alphaPlus (3 / 4) (1 / 8) = 1 / 2 ∧ alphaMinus (3 / 4) (1 / 8) = 1 / 4 ∧
      (-1 / 4 : ℝ) - (-1) * alphaMinus (3 / 4) (1 / 8) = 0 := by
  have hsqrt : Real.sqrt ((3 / 4 : ℝ) ^ 2 - 4 * (1 / 8)) = 1 / 4 := by
    rw [show (3 / 4 : ℝ) ^ 2 - 4 * (1 / 8) = (1 / 4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hp : alphaPlus (3 / 4) (1 / 8) = 1 / 2 := by rw [alphaPlus_def, hsqrt]; norm_num
  have hm : alphaMinus (3 / 4) (1 / 8) = 1 / 4 := by rw [alphaMinus_def, hsqrt]; norm_num
  refine ⟨by norm_num, Or.inl (by norm_num), fun n ↦ ?_, hp, hm, by rw [hm]; ring⟩
  have hseq (k : ℕ) : seq (3 / 4) (1 / 8) (-1) (-1 / 4) k = -((1 / 4 : ℝ) ^ k) := by
    rw [seq_eq_geom_of_eigenmode (by norm_num) (Or.inr rfl) (by rw [hm]; ring) k, hm]; ring
  rw [hseq n, hseq (n + 1), pow_succ']
  linarith [show 0 ≤ (1 / 4 : ℝ) ^ n by positivity]

/-- Compiled-source erratum witness for Theorem 1.1: `(a, b, c₀, c₁) = (-3/2, -1, -1, -1/2)`
gives `a_n = -(1/2)^n` with `a = -3/2 < 0` and `α₊ = 1/2 ≠ 1`. -/
theorem errata_thm1_1_counterexample_neg_a :
    (-3 / 2 : ℝ) * (-1) ≠ 0 ∧ ((-1 : ℝ) ≠ 0 ∨ (-1 / 2 : ℝ) ≠ 0) ∧
      (∀ n : ℕ, seq (-3 / 2) (-1) (-1) (-1 / 2) n ≤
        seq (-3 / 2) (-1) (-1) (-1 / 2) (n + 1)) ∧
      (-3 / 2 : ℝ) < 0 ∧ alphaPlus (-3 / 2) (-1) = 1 / 2 := by
  have hsqrt : Real.sqrt ((-3 / 2 : ℝ) ^ 2 - 4 * (-1)) = 5 / 2 := by
    rw [show (-3 / 2 : ℝ) ^ 2 - 4 * (-1) = (5 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hp : alphaPlus (-3 / 2) (-1) = 1 / 2 := by rw [alphaPlus_def, hsqrt]; norm_num
  refine ⟨by norm_num, Or.inl (by norm_num), fun n ↦ ?_, by norm_num, hp⟩
  have hseq (k : ℕ) : seq (-3 / 2) (-1) (-1) (-1 / 2) k = -((1 / 2 : ℝ) ^ k) := by
    rw [seq_eq_geom_of_eigenmode (by norm_num) (Or.inl rfl) (by rw [hp]; ring) k, hp]; ring
  rw [hseq n, hseq (n + 1), pow_succ']
  linarith [show 0 ≤ (1 / 2 : ℝ) ^ n by positivity]

/-! ### Theorem 1.3 (`thm:monot1`): propagation from `k - 1` and characterizations -/

private lemma prop1_even_step_neg_ratio {r C₁ C₂ : ℝ} (hr0 : r ≠ 0) (hr2_le1 : r ^ 2 ≤ 1)
    (hC₁ : 0 < C₁) (z : ℤ) (hgz : 0 ≤ C₁ - r ^ z * C₂) (s : ℕ) :
    0 ≤ C₁ - r ^ (z + ((2 * s : ℕ) : ℤ)) * C₂ := by
  rw [zpow_add₀ hr0, zpow_natCast, pow_mul]
  have hle : (r ^ 2) ^ s ≤ 1 := pow_le_one₀ (sq_nonneg r) hr2_le1
  have hnonneg : 0 ≤ (r ^ 2) ^ s := pow_nonneg (sq_nonneg r) s
  rcases le_total 0 C₂ with hC₂ | hC₂
  · rcases le_total 0 (r ^ z) with hz | hz
    · nlinarith
    · linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hz hnonneg) hC₂]
  · rcases le_total 0 (r ^ z) with hz | hz
    · linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hz hnonneg) hC₂]
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos hz hC₂]

private lemma prop1_binet_branch_A1_A2_B1_B2 {r C₁ C₂ : ℝ} (hr_abs : |r| < 1) (hr0 : r ≠ 0)
    (hC₁ : 0 < C₁) (j₀ : ℤ) (hg0 : 0 ≤ C₁ - r ^ j₀ * C₂)
    (hg1 : 0 ≤ C₁ - r ^ (j₀ + 1) * C₂) (m : ℕ) :
    0 ≤ C₁ - r ^ (j₀ + m) * C₂ := by
  have hr2_le1 : r ^ 2 ≤ 1 := by
    have : |r| ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by simpa [abs_one] using hr_abs.le)
    simpa [sq_abs] using this
  rcases lt_or_gt_of_ne hr0 with hr_neg | hr_pos
  · -- Cases (A2) and (B2): `r < 0`, parity step from `j₀` or `j₀ + 1`
    rcases Nat.even_or_odd m with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · have hidx : j₀ + ((s + s : ℕ) : ℤ) = j₀ + ((2 * s : ℕ) : ℤ) := by omega
      rw [hidx]
      exact prop1_even_step_neg_ratio hr0 hr2_le1 hC₁ j₀ hg0 s
    · have hidx : j₀ + ((2 * s + 1 : ℕ) : ℤ) = (j₀ + 1) + ((2 * s : ℕ) : ℤ) := by omega
      rw [hidx]
      exact prop1_even_step_neg_ratio hr0 hr2_le1 hC₁ (j₀ + 1) hg1 s
  · rcases le_total 0 C₂ with hC₂_nonneg | hC₂_nonpos
    · -- Case (A1): `C₂ ≥ 0` and `r > 0`
      cases m with
      | zero => simpa using hg0
      | succ d =>
        have hidx : j₀ + ((d + 1 : ℕ) : ℤ) = (j₀ + 1) + (d : ℤ) := by omega
        rw [hidx, zpow_add₀ hr0, zpow_natCast]
        have hr_lt1 : r < 1 := by rwa [abs_of_pos hr_pos] at hr_abs
        have hpow_le : r ^ d ≤ 1 := pow_le_one₀ hr_pos.le hr_lt1.le
        have hj1_nonneg : 0 ≤ r ^ (j₀ + 1) := (zpow_pos hr_pos _).le
        nlinarith [mul_nonneg hj1_nonneg hC₂_nonneg]
    · -- Case (B1): `C₂ ≤ 0` and `r > 0`
      rw [zpow_add₀ hr0, zpow_natCast]
      have hnonpos : r ^ j₀ * r ^ m * C₂ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (zpow_nonneg hr_pos.le _)
          (pow_nonneg hr_pos.le m)) hC₂_nonpos
      linarith

private lemma prop1_parabolic_branch {a b c₀ c₁ : ℝ} (hb : b ≠ 0) (hΔ : a ^ 2 - 4 * b = 0)
    (hp_pos : 0 < alphaPlus a b) (k : ℕ)
    (hk0 : seqZ a b c₀ c₁ ((k : ℤ) - 1) ≤ seqZ a b c₀ c₁ k)
    (hk1 : seqZ a b c₀ c₁ k ≤ seqZ a b c₀ c₁ ((k : ℤ) + 1))
    (hev : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → seq a b c₀ c₁ n ≤ seq a b c₀ c₁ (n + 1)) (m : ℕ) :
    seqZ a b c₀ c₁ ((k : ℤ) - 1 + m) ≤ seqZ a b c₀ c₁ ((k : ℤ) - 1 + m + 1) := by
  have hp_eq : alphaPlus a b = a / 2 := by rw [alphaPlus_def, hΔ, Real.sqrt_zero]; ring
  have ha_eq : a = 2 * alphaPlus a b := by linarith
  have hb_eq : b = alphaPlus a b ^ 2 := by nlinarith
  set d : ℕ → ℝ := fun r ↦
    seqZ a b c₀ c₁ ((k : ℤ) - 1 + r + 1) - seqZ a b c₀ c₁ ((k : ℤ) - 1 + r)
  have hd_rec (r : ℕ) : d (r + 2) = 2 * alphaPlus a b * d (r + 1) - alphaPlus a b ^ 2 * d r := by
    set z : ℤ := (k : ℤ) - 1 + r
    have hz1 : z + 1 = (k : ℤ) - 1 + ((r + 1 : ℕ) : ℤ) := by dsimp [z]; omega
    have hz2 : z + 2 = (k : ℤ) - 1 + ((r + 1 : ℕ) : ℤ) + 1 := by dsimp [z]; omega
    have hz2' : z + 2 = (k : ℤ) - 1 + ((r + 2 : ℕ) : ℤ) := by dsimp [z]; omega
    have hz3 : z + 3 = (k : ℤ) - 1 + ((r + 2 : ℕ) : ℤ) + 1 := by dsimp [z]; omega
    have hrec1 := seqZ_add_two (a := a) (c₀ := c₀) (c₁ := c₁) hb (z + 1)
    have hrec0 := seqZ_add_two (a := a) (c₀ := c₀) (c₁ := c₁) hb z
    change seqZ a b c₀ c₁ ((k : ℤ) - 1 + ((r + 2 : ℕ) : ℤ) + 1) -
        seqZ a b c₀ c₁ ((k : ℤ) - 1 + ((r + 2 : ℕ) : ℤ)) =
      2 * alphaPlus a b *
          (seqZ a b c₀ c₁ ((k : ℤ) - 1 + ((r + 1 : ℕ) : ℤ) + 1) -
            seqZ a b c₀ c₁ ((k : ℤ) - 1 + ((r + 1 : ℕ) : ℤ))) -
        alphaPlus a b ^ 2 *
          (seqZ a b c₀ c₁ ((k : ℤ) - 1 + (r : ℤ) + 1) - seqZ a b c₀ c₁ ((k : ℤ) - 1 + (r : ℤ)))
    rw [← hz3, ← hz2', ← hz2, ← hz1]
    rw [show z + 1 + 2 = z + 3 by omega, show z + 1 + 1 = z + 2 by omega] at hrec1
    linear_combination hrec1 - hrec0 +
      (seqZ a b c₀ c₁ (z + 2) - seqZ a b c₀ c₁ (z + 1)) * ha_eq -
      (seqZ a b c₀ c₁ (z + 1) - seqZ a b c₀ c₁ z) * hb_eq
  have hd_form (r : ℕ) :
      d r = alphaPlus a b ^ r * (d 0 + (r : ℝ) * (d 1 / alphaPlus a b - d 0)) := by
    induction r using Nat.twoStepInduction with
    | zero => simp
    | one => field_simp [hp_pos.ne']; ring
    | more s ih0 ih1 =>
      rw [hd_rec s, ih1, ih0, pow_succ (a := alphaPlus a b) (n := s + 1),
        pow_succ (a := alphaPlus a b) (n := s)]
      push_cast; ring
  have hd0 : 0 ≤ d 0 := by dsimp [d]; simpa using sub_nonneg.mpr hk0
  have hd1 : 0 ≤ d 1 := by
    dsimp [d]; simp only [sub_add_cancel]; exact sub_nonneg.mpr hk1
  have hslope : 0 ≤ d 1 / alphaPlus a b - d 0 := by
    by_contra! hsl
    obtain ⟨n₀, hmono⟩ := hev
    obtain ⟨N, hN⟩ := exists_nat_gt (d 0 / (d 0 - d 1 / alphaPlus a b))
    set r : ℕ := max (n₀ + 1) N
    have hsub_nat : 0 ≤ seq a b c₀ c₁ (k + r - 1 + 1) - seq a b c₀ c₁ (k + r - 1) :=
      sub_nonneg.mpr (hmono _ (by omega))
    have hid_z : (k : ℤ) - 1 + (r : ℤ) = ((k + r - 1 : ℕ) : ℤ) := by omega
    have hdr_nonneg : 0 ≤ d r := by
      dsimp [d]
      rw [hid_z, show ((k + r - 1 : ℕ) : ℤ) + 1 = ((k + r - 1 + 1 : ℕ) : ℤ) from rfl,
        seqZ_natCast, seqZ_natCast]
      exact hsub_nat
    rw [hd_form r] at hdr_nonneg
    have hlin_nonneg : 0 ≤ d 0 + (r : ℝ) * (d 1 / alphaPlus a b - d 0) :=
      nonneg_of_mul_nonneg_right hdr_nonneg (pow_pos hp_pos r)
    have hlt : d 0 < (r : ℝ) * (d 0 - d 1 / alphaPlus a b) :=
      (div_lt_iff₀ (sub_pos.mpr (show d 1 / alphaPlus a b < d 0 by linarith))).mp
        (lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_right (n₀ + 1) N)))
    linarith
  rw [← sub_nonneg]
  change 0 ≤ d m
  rw [hd_form m]
  exact mul_nonneg (pow_nonneg hp_pos.le m) (by positivity)

/-- Three-point propagation property (Section 3, lines 981--983): if `a_{k-1} ≤ a_k ≤ a_{k+1}`
and `a_n ≤ a_{n+1}` holds for sufficiently large `n`, then `a_n ≤ a_{n+1}` holds for all
`n ≥ k - 1`. -/
theorem monotone_prop1_of_init_and_eventually {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0) (k : ℕ)
    (hk0 : seqZ a b c₀ c₁ ((k : ℤ) - 1) ≤ seqZ a b c₀ c₁ k)
    (hk1 : seqZ a b c₀ c₁ k ≤ seqZ a b c₀ c₁ ((k : ℤ) + 1))
    (hev : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → seq a b c₀ c₁ n ≤ seq a b c₀ c₁ (n + 1)) :
    ∀ n : ℤ, (k : ℤ) - 1 ≤ n → seqZ a b c₀ c₁ n ≤ seqZ a b c₀ c₁ (n + 1) := by
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  by_cases hc : c₀ ≠ 0 ∨ c₁ ≠ 0
  · obtain ⟨hΔ, hcases⟩ := (eventually_monotone_prop1_iff hab hc).mp hev
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (k : ℤ) - 1 + m := ⟨(n - ((k : ℤ) - 1)).toNat, by omega⟩
    have hk_eq : (k : ℤ) - 1 + 1 = (k : ℤ) := sub_add_cancel (k : ℤ) 1
    rcases hcases with ⟨_, hp_pos, ha_pos, hprod⟩ | ⟨hp1, _, _⟩ | ⟨heig, _, _⟩ | ⟨heig, _, _⟩
    · rcases hΔ.eq_or_lt with hΔ_zero | hΔ_pos
      · exact prop1_parabolic_branch hb hΔ_zero.symm hp_pos k hk0 hk1 hev m
      · have hlt_abs : |alphaMinus a b| < |alphaPlus a b| :=
          ((pos_and_disc_pos_iff_abs_alphaPlus_gt hab hΔ).mp ⟨ha_pos, hΔ_pos⟩).2
        have hsqrt_pos : 0 < Real.sqrt (a ^ 2 - 4 * b) := Real.sqrt_pos.mpr hΔ_pos
        set j₀ : ℤ := (k : ℤ) - 1
        set r : ℝ := alphaMinus a b / alphaPlus a b
        set C₁ : ℝ := (alphaPlus a b - 1) * (c₁ - c₀ * alphaMinus a b)
        set C₂ : ℝ := (alphaMinus a b - 1) * (c₁ - c₀ * alphaPlus a b)
        have hdiff_z (z : ℤ) (hz : -1 ≤ z) :
            seqZ a b c₀ c₁ (z + 1) - seqZ a b c₀ c₁ z =
              (alphaPlus a b ^ z / Real.sqrt (a ^ 2 - 4 * b)) * (C₁ - r ^ z * C₂) := by
          dsimp [C₁, C₂, r]
          rw [seqZ_diff_binet_ge_neg_one hab hΔ_pos z hz]
          ring
        have hr_abs : |r| < 1 := by
          rw [abs_div, div_lt_one (abs_pos.mpr hp_pos.ne')]; exact hlt_abs
        have hg0 : 0 ≤ C₁ - r ^ j₀ * C₂ := by
          have hsub : 0 ≤ seqZ a b c₀ c₁ (j₀ + 1) - seqZ a b c₀ c₁ j₀ := by
            rw [hk_eq]; exact sub_nonneg.mpr hk0
          rw [hdiff_z j₀ (by dsimp [j₀]; omega)] at hsub
          exact nonneg_of_mul_nonneg_right hsub (div_pos (zpow_pos hp_pos j₀) hsqrt_pos)
        have hg1 : 0 ≤ C₁ - r ^ (j₀ + 1) * C₂ := by
          have hsub : 0 ≤ seqZ a b c₀ c₁ (j₀ + 1 + 1) - seqZ a b c₀ c₁ (j₀ + 1) := by
            rw [hk_eq]; exact sub_nonneg.mpr hk1
          rw [hdiff_z (j₀ + 1) (by dsimp [j₀]; omega)] at hsub
          exact nonneg_of_mul_nonneg_right hsub (div_pos (zpow_pos hp_pos (j₀ + 1)) hsqrt_pos)
        rw [← sub_nonneg, hdiff_z (j₀ + m) (by dsimp [j₀]; omega)]
        exact mul_nonneg (div_nonneg (zpow_nonneg hp_pos.le _) hsqrt_pos.le)
          (prop1_binet_branch_A1_A2_B1_B2 hr_abs (div_ne_zero (alphaMinus_ne_zero hab) hp_pos.ne')
            hprod j₀ hg0 hg1 m)
    · rw [← sub_nonneg]
      exact nonneg_of_diff_geom
        (d := fun r : ℕ ↦ seqZ a b c₀ c₁ ((k : ℤ) - 1 + r + 1) - seqZ a b c₀ c₁ ((k : ℤ) - 1 + r))
        (q := a - 1) (d0 := seqZ a b c₀ c₁ k - seqZ a b c₀ c₁ ((k : ℤ) - 1))
        (seqZ_diff_alphaPlus_one hb hΔ hp1 k)
        (sub_nonneg.mpr hk0) (by simpa [hk_eq] using sub_nonneg.mpr hk1) m
    · subst heig
      rw [← sub_nonneg]
      exact nonneg_of_diff_geom
        (d := fun r : ℕ ↦
          seqZ a b c₀ (c₀ * alphaPlus a b) ((k : ℤ) - 1 + r + 1) -
            seqZ a b c₀ (c₀ * alphaPlus a b) ((k : ℤ) - 1 + r))
        (q := alphaPlus a b)
        (d0 := seqZ a b c₀ (c₀ * alphaPlus a b) k - seqZ a b c₀ (c₀ * alphaPlus a b) ((k : ℤ) - 1))
        (seqZ_diff_geom hab hΔ (Or.inl rfl) k)
        (sub_nonneg.mpr hk0) (by simpa [hk_eq] using sub_nonneg.mpr hk1) m
    · subst heig
      rw [← sub_nonneg]
      exact nonneg_of_diff_geom
        (d := fun r : ℕ ↦
          seqZ a b c₀ (c₀ * alphaMinus a b) ((k : ℤ) - 1 + r + 1) -
            seqZ a b c₀ (c₀ * alphaMinus a b) ((k : ℤ) - 1 + r))
        (q := alphaMinus a b)
        (d0 :=
          seqZ a b c₀ (c₀ * alphaMinus a b) k - seqZ a b c₀ (c₀ * alphaMinus a b) ((k : ℤ) - 1))
        (seqZ_diff_geom hab hΔ (Or.inr rfl) k)
        (sub_nonneg.mpr hk0) (by simpa [hk_eq] using sub_nonneg.mpr hk1) m
  · push Not at hc
    rcases hc with ⟨rfl, rfl⟩
    intro n _
    have h0 (z : ℤ) : seqZ a b 0 0 z = 0 := by simp [seqZ_def]
    rw [h0 n, h0 (n + 1)]

/-- Sharp repaired characterization of monotone property 1 for `n ≥ k - 1` (Theorem 1.3 of
Goto and Shibukawa). -/
theorem monotone_prop1_from_iff {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0) (hc : c₀ ≠ 0 ∨ c₁ ≠ 0)
    (k : ℕ) :
    (∀ n : ℤ, (k : ℤ) - 1 ≤ n → seqZ a b c₀ c₁ n ≤ seqZ a b c₀ c₁ (n + 1)) ↔
      0 ≤ a ^ 2 - 4 * b ∧
        seqZ a b c₀ c₁ ((k : ℤ) - 1) ≤ seqZ a b c₀ c₁ k ∧
        seqZ a b c₀ c₁ k ≤ seqZ a b c₀ c₁ ((k : ℤ) + 1) ∧
        ((1 ≠ alphaPlus a b ∧ 0 < alphaPlus a b ∧ 0 < a ∧
            0 < (alphaPlus a b - 1) * (c₁ - c₀ * alphaMinus a b)) ∨
         (alphaPlus a b = 1) ∨
         (c₁ = c₀ * alphaPlus a b ∧ 0 < alphaPlus a b ∧
            0 ≤ c₀ * (alphaPlus a b - 1)) ∨
         (c₁ = c₀ * alphaMinus a b ∧ 0 < alphaMinus a b ∧
            0 ≤ c₀ * (alphaMinus a b - 1))) := by
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  constructor
  · intro h
    have hk0 : seqZ a b c₀ c₁ ((k : ℤ) - 1) ≤ seqZ a b c₀ c₁ k := by
      simpa using h ((k : ℤ) - 1) le_rfl
    have hk1 : seqZ a b c₀ c₁ k ≤ seqZ a b c₀ c₁ ((k : ℤ) + 1) := h k (by omega)
    have hev : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → seq a b c₀ c₁ n ≤ seq a b c₀ c₁ (n + 1) := by
      refine ⟨k, fun n hn ↦ ?_⟩
      have hzn := h n (by omega)
      have hn1 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := rfl
      rw [hn1, seqZ_natCast, seqZ_natCast] at hzn
      exact hzn
    obtain ⟨hΔ, hdisj⟩ := (eventually_monotone_prop1_iff hab hc).mp hev
    exact ⟨hΔ, hk0, hk1, hdisj.imp id (fun h2 ↦ h2.imp (fun h2' ↦ h2'.1) id)⟩
  · rintro ⟨hΔ, hk0, hk1, hdisj⟩
    rcases hdisj with h1 | hp1 | h3 | h4
    · exact monotone_prop1_of_init_and_eventually hab k hk0 hk1
        ((eventually_monotone_prop1_iff hab hc).mpr ⟨hΔ, Or.inl h1⟩)
    · intro n hn
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (k : ℤ) - 1 + m := ⟨(n - ((k : ℤ) - 1)).toNat, by omega⟩
      have hk_eq : (k : ℤ) - 1 + 1 = (k : ℤ) := sub_add_cancel (k : ℤ) 1
      rw [← sub_nonneg]
      exact nonneg_of_diff_geom
        (d := fun r : ℕ ↦ seqZ a b c₀ c₁ ((k : ℤ) - 1 + r + 1) - seqZ a b c₀ c₁ ((k : ℤ) - 1 + r))
        (q := a - 1) (d0 := seqZ a b c₀ c₁ k - seqZ a b c₀ c₁ ((k : ℤ) - 1))
        (seqZ_diff_alphaPlus_one hb hΔ hp1 k)
        (sub_nonneg.mpr hk0) (by simpa [hk_eq] using sub_nonneg.mpr hk1) m
    · exact monotone_prop1_of_init_and_eventually hab k hk0 hk1
        ((eventually_monotone_prop1_iff hab hc).mpr ⟨hΔ, Or.inr (Or.inr (Or.inl h3))⟩)
    · exact monotone_prop1_of_init_and_eventually hab k hk0 hk1
        ((eventually_monotone_prop1_iff hab hc).mpr ⟨hΔ, Or.inr (Or.inr (Or.inr h4))⟩)

/-- Particular `k = 0` specialization of Theorem 1.3 (`\label{eq:cond1 monot}`--
`\label{eq:cond1 another monot}`): monotonicity from index `-1` (equivalently `a_{-1} ≤ a_0`
together with `a_n ≤ a_{n+1}` for all `n : ℕ`). -/
theorem monotone_prop1_nat_iff {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0) (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) :
    (seqZ a b c₀ c₁ (-1) ≤ seqZ a b c₀ c₁ 0 ∧
        ∀ n : ℕ, seq a b c₀ c₁ n ≤ seq a b c₀ c₁ (n + 1)) ↔
      0 ≤ a ^ 2 - 4 * b ∧
        seqZ a b c₀ c₁ (-1) ≤ seqZ a b c₀ c₁ 0 ∧
        seqZ a b c₀ c₁ 0 ≤ seqZ a b c₀ c₁ 1 ∧
        ((1 ≠ alphaPlus a b ∧ 0 < alphaPlus a b ∧ 0 < a ∧
            0 < (alphaPlus a b - 1) * (c₁ - c₀ * alphaMinus a b)) ∨
         (alphaPlus a b = 1) ∨
         (c₁ = c₀ * alphaPlus a b ∧ 0 < alphaPlus a b ∧
            0 ≤ c₀ * (alphaPlus a b - 1)) ∨
         (c₁ = c₀ * alphaMinus a b ∧ 0 < alphaMinus a b ∧
            0 ≤ c₀ * (alphaMinus a b - 1))) := by
  have hall :
      (seqZ a b c₀ c₁ (-1) ≤ seqZ a b c₀ c₁ 0 ∧
          ∀ n : ℕ, seq a b c₀ c₁ n ≤ seq a b c₀ c₁ (n + 1)) ↔
        ∀ n : ℤ, ((0 : ℕ) : ℤ) - 1 ≤ n → seqZ a b c₀ c₁ n ≤ seqZ a b c₀ c₁ (n + 1) := by
    constructor
    · rintro ⟨hm1, hnat⟩ n hn
      cases n with
      | ofNat m =>
        change seqZ a b c₀ c₁ (m : ℤ) ≤ seqZ a b c₀ c₁ ((m + 1 : ℕ) : ℤ)
        rw [seqZ_natCast, seqZ_natCast]
        exact hnat m
      | negSucc r =>
        have hr : r = 0 := by omega
        subst hr
        exact hm1
    · intro h
      refine ⟨h (-1) le_rfl, fun n ↦ ?_⟩
      have hzn := h n (by omega)
      change seqZ a b c₀ c₁ (n : ℤ) ≤ seqZ a b c₀ c₁ ((n + 1 : ℕ) : ℤ) at hzn
      rwa [seqZ_natCast, seqZ_natCast] at hzn
  simpa only [Nat.cast_zero, zero_sub, zero_add] using
    hall.trans (monotone_prop1_from_iff hab hc 0)

/-- Counterexample showing that `a_n ≤ a_{n+1}` for all `n : ℕ` does not by itself imply
`a_{-1} ≤ a_0`: for `(a, b, c₀, c₁) = (1, -2, 0, 1)`, `a_n` is nondecreasing on `ℕ` while
`a_{-1} = 1/2 > 0 = a_0`. -/
theorem errata_thm1_3_nat_neg_one_counterexample :
    (∀ n : ℕ, seq 1 (-2) 0 1 n ≤ seq 1 (-2) 0 1 (n + 1)) ∧
      seqZ 1 (-2) 0 1 0 < seqZ 1 (-2) 0 1 (-1) := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · have hpos_le : ∀ m : ℕ, 0 ≤ seq 1 (-2) 0 1 m ∧ seq 1 (-2) 0 1 m ≤ seq 1 (-2) 0 1 (m + 1) := by
      intro m
      induction m with
      | zero => norm_num
      | succ k ih =>
        refine ⟨ih.1.trans ih.2, ?_⟩
        rw [seq_add_two_eq]; linarith [ih.1]
    exact (hpos_le n).2
  · rw [seqZ_zero, seqZ_neg_one (by norm_num)]; norm_num

/-! ### Corollary 1.4 (`cor:monot1`) and Remark 3.1 (`rmk:Hartman-Aurel`) -/

/-- Characterization of monotone property 1 for special values of the complete homogeneous
symmetric polynomials (`a_{-1} = 0`, `a_0 = c₀ ≠ 0`, `a_1 = a * c₀`, Corollary 1.4). -/
theorem cor_monot1_iff {a b c₀ : ℝ} (hab : a * b ≠ 0) (hc₀ : c₀ ≠ 0) :
    (∀ n : ℕ, 0 < c₀ ∧ c₀ ≤ seq a b c₀ (a * c₀) n ∧
        seq a b c₀ (a * c₀) n ≤ seq a b c₀ (a * c₀) (n + 1)) ↔
      0 ≤ a ^ 2 - 4 * b ∧ 0 < c₀ ∧ 1 ≤ a ∧ 1 ≤ alphaPlus a b := by
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  have hm1 : seqZ a b c₀ (a * c₀) (-1) = 0 := by rw [seqZ_neg_one hb]; ring
  have h0 : seqZ a b c₀ (a * c₀) 0 = c₀ := seqZ_zero a b c₀ (a * c₀)
  have h1 : seqZ a b c₀ (a * c₀) 1 = a * c₀ := seqZ_one hb
  have hc : c₀ ≠ 0 ∨ a * c₀ ≠ 0 := Or.inl hc₀
  constructor
  · intro hall
    have hc₀_pos : 0 < c₀ := (hall 0).1
    have ha_ge1 : 1 ≤ a := by
      have h01 := (hall 0).2.2
      rw [seq_zero, seq_one] at h01
      nlinarith
    have hnat : seqZ a b c₀ (a * c₀) (-1) ≤ seqZ a b c₀ (a * c₀) 0 ∧
        ∀ n : ℕ, seq a b c₀ (a * c₀) n ≤ seq a b c₀ (a * c₀) (n + 1) :=
      ⟨by rw [hm1, h0]; exact hc₀_pos.le, fun n ↦ (hall n).2.2⟩
    obtain ⟨hΔ, _, _, hdisj⟩ := (monotone_prop1_nat_iff hab hc).mp hnat
    refine ⟨hΔ, hc₀_pos, ha_ge1, ?_⟩
    rcases hdisj with ⟨_, hp_pos, _, hprod⟩ | hp1 | ⟨heig, _, _⟩ | ⟨heig, _, _⟩
    · have hsub : a * c₀ - c₀ * alphaMinus a b = c₀ * alphaPlus a b := by
        linear_combination -c₀ * alphaPlus_add_alphaMinus a b
      rw [hsub] at hprod
      have hid : (alphaPlus a b - 1) * (c₀ * alphaPlus a b) =
          (c₀ * alphaPlus a b) * (alphaPlus a b - 1) := by ring
      have hp_sub_pos : 0 < alphaPlus a b - 1 :=
        pos_of_mul_pos_right (hid ▸ hprod) (mul_nonneg hc₀_pos.le hp_pos.le)
      linarith
    · linarith
    · exfalso
      have h0_eq : c₀ * alphaMinus a b = 0 := by
        linear_combination c₀ * alphaPlus_add_alphaMinus a b + heig
      exact mul_ne_zero hc₀ (alphaMinus_ne_zero hab) h0_eq
    · exfalso
      have h0_eq : c₀ * alphaPlus a b = 0 := by
        linear_combination c₀ * alphaPlus_add_alphaMinus a b + heig
      exact mul_ne_zero hc₀ (alphaPlus_ne_zero hab) h0_eq
  · rintro ⟨hΔ, hc₀_pos, ha_ge1, hp_ge1⟩
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha_ge1
    have hdisj :
        (1 ≠ alphaPlus a b ∧ 0 < alphaPlus a b ∧ 0 < a ∧
            0 < (alphaPlus a b - 1) * (a * c₀ - c₀ * alphaMinus a b)) ∨
         (alphaPlus a b = 1) ∨
         (a * c₀ = c₀ * alphaPlus a b ∧ 0 < alphaPlus a b ∧ 0 ≤ c₀ * (alphaPlus a b - 1)) ∨
         (a * c₀ = c₀ * alphaMinus a b ∧ 0 < alphaMinus a b ∧ 0 ≤ c₀ * (alphaMinus a b - 1)) := by
      rcases hp_ge1.eq_or_lt with hp1 | hp_gt1
      · exact Or.inr (Or.inl hp1.symm)
      · left
        have hsub : a * c₀ - c₀ * alphaMinus a b = c₀ * alphaPlus a b := by
          linear_combination -c₀ * alphaPlus_add_alphaMinus a b
        refine ⟨hp_gt1.ne, lt_trans zero_lt_one hp_gt1, ha_pos, ?_⟩
        rw [hsub]
        exact mul_pos (sub_pos.mpr hp_gt1) (mul_pos hc₀_pos (lt_trans zero_lt_one hp_gt1))
    have hnat := ((monotone_prop1_nat_iff hab hc).mpr
      ⟨hΔ, by rw [hm1, h0]; exact hc₀_pos.le, by rw [h0, h1]; nlinarith, hdisj⟩).2
    intro n
    refine ⟨hc₀_pos, ?_, hnat n⟩
    induction n with
    | zero => simp
    | succ k ih => exact ih.trans (hnat k)

/-- Difference identity used in the Hartman--Wintner sufficient condition (Remark 3.1). -/
theorem seq_diff_succ_eq_hartman_wintner (a b c₀ c₁ : ℝ) (n : ℕ) :
    seq a b c₀ c₁ (n + 2) - seq a b c₀ c₁ (n + 1) =
      (a - 1 - b) * seq a b c₀ c₁ (n + 1) +
        b * (seq a b c₀ c₁ (n + 1) - seq a b c₀ c₁ n) := by
  rw [seq_add_two_eq]
  ring

/-- Hartman--Wintner sufficient condition for strict monotonicity (Remark 3.1): if
`a - 1 - b > 0`, `b > 0`, and `0 < c₀ < c₁`, then `a_n < a_{n+1}` for all `n : ℕ`. -/
theorem strict_mono_of_hartman_wintner {a b c₀ c₁ : ℝ} (hab : 0 < a - 1 - b) (hb : 0 < b)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ < c₁) (n : ℕ) :
    seq a b c₀ c₁ n < seq a b c₀ c₁ (n + 1) := by
  have hboth (m : ℕ) :
      0 < seq a b c₀ c₁ (m + 1) ∧ seq a b c₀ c₁ m < seq a b c₀ c₁ (m + 1) := by
    induction m with
    | zero =>
      simp only [zero_add, seq_zero, seq_one]
      exact ⟨hc₀.trans hc₀₁, hc₀₁⟩
    | succ k ih =>
      obtain ⟨hpos, hlt⟩ := ih
      have hdiff : 0 < seq a b c₀ c₁ (k + 2) - seq a b c₀ c₁ (k + 1) := by
        rw [seq_diff_succ_eq_hartman_wintner]
        exact add_pos (mul_pos hab hpos) (mul_pos hb (sub_pos.mpr hlt))
      have hlt' : seq a b c₀ c₁ (k + 1) < seq a b c₀ c₁ (k + 2) := sub_pos.mp hdiff
      exact ⟨hpos.trans hlt', hlt'⟩
  exact (hboth n).2

end Papers.arxiv_2511_11728
