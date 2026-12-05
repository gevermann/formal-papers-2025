module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery Asiryan, "The Linear Slicing Method
   for Equal Sums of Like Powers: Modular and Geometric Constraints", arXiv:2512.00551
   (2025-12-06), https://arxiv.org/abs/2512.00551. Original paper copyright (c) 2025 Valery
   Asiryan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotic Dominance on Fixed Linear Slices

Formalization under standard Lean axioms of the asymptotic dominance bounds for equal sums of
two like powers $a^k + b^k = c^k + d^k$ along fixed shifted linear slices
$(a + b = S, c + d = S + h)$ with $h \ne 0$, following Section 6 of Valery Asiryan, *The Linear
Slicing Method for Equal Sums of Like Powers: Modular and Geometric Constraints*
(`arXiv:2512.00551`).

## Main declarations

- **Slice and base bounds**:
  - `Papers.arxiv_2512_00551.maxQuad`, `Papers.arxiv_2512_00551.maxQuad_def`,
    `Papers.arxiv_2512_00551.maxQuad_le_iff`, `Papers.arxiv_2512_00551.le_maxQuad_first`,
    `Papers.arxiv_2512_00551.le_maxQuad_second`, `Papers.arxiv_2512_00551.le_maxQuad_third`,
    `Papers.arxiv_2512_00551.le_maxQuad_fourth`, `Papers.arxiv_2512_00551.maxQuad_mem`,
    `Papers.arxiv_2512_00551.maxQuad_le_max_add`.
  - `Papers.arxiv_2512_00551.dominanceThreshold`,
    `Papers.arxiv_2512_00551.dominanceThreshold_def`,
    `Papers.arxiv_2512_00551.dominanceThreshold_zero_right`,
    `Papers.arxiv_2512_00551.dominanceThreshold_nonneg`,
    `Papers.arxiv_2512_00551.dominanceThreshold_eq_max_natCast`.
- **Largest-gap growth inequality**:
  - `Papers.arxiv_2512_00551.two_mul_rpow_sub_one_lt_rpow_of_mul_log_two_lt`,
    `Papers.arxiv_2512_00551.rpow_sub_one_lt_rpow_sub_of_mul_log_two_lt`,
    `Papers.arxiv_2512_00551.largest_gap_rpow`.
  - `Papers.arxiv_2512_00551.two_mul_pow_sub_one_lt_pow_of_mul_log_two_lt`,
    `Papers.arxiv_2512_00551.pow_sub_one_lt_pow_sub_of_mul_log_two_lt`,
    `Papers.arxiv_2512_00551.largest_gap_pow`.
- **Asymptotic dominance and fixed-slice finiteness**:
  - `Papers.arxiv_2512_00551.asymptotic_dominance_rpow`,
    `Papers.arxiv_2512_00551.asymptotic_dominance`.
  - `Papers.arxiv_2512_00551.no_solution_of_dominanceThreshold_lt`,
    `Papers.arxiv_2512_00551.no_rpow_solution_of_dominanceThreshold_lt`,
    `Papers.arxiv_2512_00551.finite_exponents_on_shifted_slice`.
- **Concrete checks and hypothesis sharpness**:
  - `Papers.arxiv_2512_00551.pythagorean_asymptotic_dominance`,
    `Papers.arxiv_2512_00551.ramanujanHardy_asymptotic_dominance`,
    `Papers.arxiv_2512_00551.euler_asymptotic_dominance`,
    `Papers.arxiv_2512_00551.no_solution_slice_one_one_two`.
  - `Papers.arxiv_2512_00551.not_asymptotic_dominance_of_shift_zero`,
    `Papers.arxiv_2512_00551.not_asymptotic_dominance_of_exp_zero`.

## Source correspondence

All references are to `ak+bk=ck+dk.tex`:
- Section 6 (`\label{sec:asymptotic-dominance}`, lines 592–635):
  - Lemma 6.1 (`\label{lem:largest-gap}`, lines 597–606):
    `Papers.arxiv_2512_00551.rpow_sub_one_lt_rpow_sub_of_mul_log_two_lt`,
    `Papers.arxiv_2512_00551.two_mul_rpow_sub_one_lt_rpow_of_mul_log_two_lt`,
    `Papers.arxiv_2512_00551.largest_gap_rpow`,
    `Papers.arxiv_2512_00551.pow_sub_one_lt_pow_sub_of_mul_log_two_lt`,
    `Papers.arxiv_2512_00551.two_mul_pow_sub_one_lt_pow_of_mul_log_two_lt`,
    `Papers.arxiv_2512_00551.largest_gap_pow`.
  - Theorem 6.2 (`\label{thm:asymptotic}`, lines 608–627):
    `Papers.arxiv_2512_00551.maxQuad`, `Papers.arxiv_2512_00551.dominanceThreshold`,
    `Papers.arxiv_2512_00551.asymptotic_dominance`,
    `Papers.arxiv_2512_00551.asymptotic_dominance_rpow`,
    `Papers.arxiv_2512_00551.no_solution_of_dominanceThreshold_lt`,
    `Papers.arxiv_2512_00551.no_rpow_solution_of_dominanceThreshold_lt`.
- Section 7 (`\label{sec:conclusion}`, lines 656–657, "only finitely many exponents can occur"):
  `Papers.arxiv_2512_00551.finite_exponents_on_shifted_slice`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_00551

section BaseBounds

/-- The maximum base $\max\{a, b, c, d\}$ of a four-term power-sum tuple `(a, b, c, d)`. -/
@[expose] def maxQuad (a b c d : ℕ) : ℕ :=
  max (max a b) (max c d)

/-- Definitional formula for `Papers.arxiv_2512_00551.maxQuad`. -/
theorem maxQuad_def (a b c d : ℕ) :
    maxQuad a b c d = max (max a b) (max c d) := rfl

/-- Upper-bound characterization for `Papers.arxiv_2512_00551.maxQuad`. -/
@[simp, grind =]
theorem maxQuad_le_iff {a b c d m : ℕ} :
    maxQuad a b c d ≤ m ↔ a ≤ m ∧ b ≤ m ∧ c ≤ m ∧ d ≤ m := by
  rw [maxQuad_def, max_le_iff, max_le_iff, max_le_iff, and_assoc]

/-- The first component `a` is at most `maxQuad a b c d`. -/
theorem le_maxQuad_first (a b c d : ℕ) : a ≤ maxQuad a b c d :=
  (maxQuad_le_iff.mp le_rfl).1

/-- The second component `b` is at most `maxQuad a b c d`. -/
theorem le_maxQuad_second (a b c d : ℕ) : b ≤ maxQuad a b c d :=
  (maxQuad_le_iff.mp le_rfl).2.1

/-- The third component `c` is at most `maxQuad a b c d`. -/
theorem le_maxQuad_third (a b c d : ℕ) : c ≤ maxQuad a b c d :=
  (maxQuad_le_iff.mp le_rfl).2.2.1

/-- The fourth component `d` is at most `maxQuad a b c d`. -/
theorem le_maxQuad_fourth (a b c d : ℕ) : d ≤ maxQuad a b c d :=
  (maxQuad_le_iff.mp le_rfl).2.2.2

/-- The maximum `maxQuad a b c d` is attained by one of `a`, `b`, `c`, or `d`. -/
theorem maxQuad_mem (a b c d : ℕ) :
    maxQuad a b c d = a ∨ maxQuad a b c d = b ∨
      maxQuad a b c d = c ∨ maxQuad a b c d = d := by
  rw [maxQuad_def]
  rcases max_choice (max a b) (max c d) with h12 | h34
  · rw [h12]
    rcases max_choice a b with ha | hb
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
  · rw [h34]
    rcases max_choice c d with hc | hd
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hd))

/-- Every individual base in `(a, b, c, d)` is bounded by `max (a + b) (c + d)`. -/
theorem maxQuad_le_max_add (a b c d : ℕ) :
    maxQuad a b c d ≤ max (a + b) (c + d) := by
  rw [maxQuad_le_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The asymptotic dominance exponent threshold $K_0(S, h) = \max\{S, S + h\} \log 2$ for a
fixed slice `(S, h)` with $S = a + b$ and $c + d = S + h$. -/
noncomputable def dominanceThreshold (S : ℕ) (h : ℤ) : ℝ :=
  (max (S : ℤ) ((S : ℤ) + h) : ℝ) * Real.log 2

/-- Definitional formula for `Papers.arxiv_2512_00551.dominanceThreshold`. -/
theorem dominanceThreshold_def (S : ℕ) (h : ℤ) :
    dominanceThreshold S h = (max (S : ℤ) ((S : ℤ) + h) : ℝ) * Real.log 2 := by
  unfold dominanceThreshold
  rfl

/-- On the central slice `h = 0`, `dominanceThreshold S 0` simplifies to `S * Real.log 2`. -/
@[simp, grind =]
theorem dominanceThreshold_zero_right (S : ℕ) :
    dominanceThreshold S 0 = (S : ℝ) * Real.log 2 := by
  simp [dominanceThreshold_def]

/-- The dominance threshold `dominanceThreshold S h` is always nonnegative because
$0 \le S \le \max\{S, S + h\}$ and $0 \le \log 2$. -/
theorem dominanceThreshold_nonneg (S : ℕ) (h : ℤ) :
    0 ≤ dominanceThreshold S h := by
  rw [dominanceThreshold_def]
  refine mul_nonneg ?_ (Real.log_pos one_lt_two).le
  exact_mod_cast le_trans (Int.natCast_nonneg S) (le_max_left (S : ℤ) ((S : ℤ) + h))

/-- When $S_2 - S_1 = h$ for natural slice sums $S_1, S_2$, the dominance threshold equals
$(\max\{S_1, S_2\}) \log 2$. -/
theorem dominanceThreshold_eq_max_natCast {S₁ S₂ : ℕ} {h : ℤ}
    (hh : (S₂ : ℤ) - (S₁ : ℤ) = h) :
    dominanceThreshold S₁ h = (max S₁ S₂ : ℝ) * Real.log 2 := by
  rw [dominanceThreshold_def]
  have hsum : ((S₁ : ℤ) : ℝ) + (h : ℝ) = ((S₂ : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (S₁ : ℤ) + h = S₂)
  rw [hsum]
  simp

end BaseBounds

section LargestGap

/-- If $M \ge 2$ and $k > M \log 2$, then $M^k > 2 (M - 1)^k$. -/
theorem two_mul_rpow_sub_one_lt_rpow_of_mul_log_two_lt {M k : ℝ}
    (hM : 2 ≤ M) (hk : M * Real.log 2 < k) :
    2 * (M - 1) ^ k < M ^ k := by
  have hM0 : 0 < M := by linarith
  have hM1 : 0 < M - 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk0 : 0 < k := lt_trans (mul_pos hM0 hlog2) hk
  set u : ℝ := M / (M - 1)
  have hu0 : 0 < u := div_pos hM0 hM1
  have hu1 : 1 < u := by
    rw [one_lt_div hM1]
    linarith
  have hlog_u_ne : -Real.log u ≠ 0 :=
    neg_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hu0 hu1.ne')
  have hexp_neg : -Real.log u + 1 < Real.exp (-Real.log u) :=
    Real.add_one_lt_exp hlog_u_ne
  rw [Real.exp_neg, Real.exp_log hu0] at hexp_neg
  have hu_inv : 1 - u⁻¹ = 1 / M := by
    dsimp [u]
    field_simp
    ring
  have hinvM_lt_log : 1 / M < Real.log u := by
    linarith
  have hlog2_lt : Real.log 2 < k * Real.log u := by
    have h1 : Real.log 2 < k * (1 / M) := by
      rw [← mul_div_assoc, mul_one, lt_div_iff₀ hM0]
      linarith
    have h2 : k * (1 / M) < k * Real.log u :=
      mul_lt_mul_of_pos_left hinvM_lt_log hk0
    exact lt_trans h1 h2
  have h2_lt_uk : 2 < u ^ k := by
    have hexp_lt : Real.exp (Real.log 2) < Real.exp (Real.log u * k) := by
      rw [mul_comm]
      exact Real.exp_lt_exp.mpr hlog2_lt
    rwa [Real.exp_log zero_lt_two, ← Real.rpow_def_of_pos hu0] at hexp_lt
  have huk_eq : u ^ k = M ^ k / (M - 1) ^ k :=
    Real.div_rpow hM0.le hM1.le k
  rw [huk_eq, lt_div_iff₀ (Real.rpow_pos_of_pos hM1 k)] at h2_lt_uk
  exact h2_lt_uk

/-- If $M \ge 2$ and $k > M \log 2$, then $(M - 1)^k < M^k - (M - 1)^k$. -/
theorem rpow_sub_one_lt_rpow_sub_of_mul_log_two_lt {M k : ℝ}
    (hM : 2 ≤ M) (hk : M * Real.log 2 < k) :
    (M - 1) ^ k < M ^ k - (M - 1) ^ k := by
  have h := two_mul_rpow_sub_one_lt_rpow_of_mul_log_two_lt hM hk
  linarith

/-- Largest-gap growth inequality for real bases and exponents: if $M \ge 2$ and $k > M \log 2$,
then $(M - 1)^k < M^k - (M - 1)^k$ and $2 (M - 1)^k < M^k$. -/
theorem largest_gap_rpow {M k : ℝ}
    (hM : 2 ≤ M) (hk : M * Real.log 2 < k) :
    (M - 1) ^ k < M ^ k - (M - 1) ^ k ∧ 2 * (M - 1) ^ k < M ^ k :=
  ⟨rpow_sub_one_lt_rpow_sub_of_mul_log_two_lt hM hk,
    two_mul_rpow_sub_one_lt_rpow_of_mul_log_two_lt hM hk⟩

/-- Natural-number specialization of `two_mul_rpow_sub_one_lt_rpow_of_mul_log_two_lt`: if
$M \ge 2$ and $k > M \log 2$, then $2 (M - 1)^k < M^k$. -/
theorem two_mul_pow_sub_one_lt_pow_of_mul_log_two_lt {M k : ℕ}
    (hM : 2 ≤ M) (hk : (M : ℝ) * Real.log 2 < (k : ℝ)) :
    2 * (M - 1) ^ k < M ^ k := by
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hr := two_mul_rpow_sub_one_lt_rpow_of_mul_log_two_lt hM_real hk
  have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  rw [← hsub, Real.rpow_natCast, Real.rpow_natCast] at hr
  exact_mod_cast hr

/-- Natural-number specialization of `rpow_sub_one_lt_rpow_sub_of_mul_log_two_lt`: if $M \ge 2$
and $k > M \log 2$, then $(M - 1)^k < M^k - (M - 1)^k$. -/
theorem pow_sub_one_lt_pow_sub_of_mul_log_two_lt {M k : ℕ}
    (hM : 2 ≤ M) (hk : (M : ℝ) * Real.log 2 < (k : ℝ)) :
    (M - 1) ^ k < M ^ k - (M - 1) ^ k := by
  have h := two_mul_pow_sub_one_lt_pow_of_mul_log_two_lt hM hk
  omega

/-- Largest-gap growth inequality for natural-number bases and exponents: if $M \ge 2$ and
$k > M \log 2$, then $(M - 1)^k < M^k - (M - 1)^k$ and $2 (M - 1)^k < M^k$. -/
theorem largest_gap_pow {M k : ℕ}
    (hM : 2 ≤ M) (hk : (M : ℝ) * Real.log 2 < (k : ℝ)) :
    (M - 1) ^ k < M ^ k - (M - 1) ^ k ∧ 2 * (M - 1) ^ k < M ^ k :=
  ⟨pow_sub_one_lt_pow_sub_of_mul_log_two_lt hM hk,
    two_mul_pow_sub_one_lt_pow_of_mul_log_two_lt hM hk⟩

end LargestGap

section AsymptoticDominance

private theorem k_le_mul_log_two_of_fst_eq {M b c d : ℕ} {h : ℤ} {k : ℝ}
    (hh : h ≠ 0) (hk : 0 < k) (hM2 : 2 ≤ M)
    (hc : c ≤ M) (hd : d ≤ M)
    (hpow : (M : ℝ) ^ k + (b : ℝ) ^ k = (c : ℝ) ^ k + (d : ℝ) ^ k)
    (hshift : (c + d : ℤ) - (M + b : ℤ) = h) :
    k ≤ (M : ℝ) * Real.log 2 := by
  have hc_ne : c ≠ M := by
    rintro rfl
    have hbd_pow : (b : ℝ) ^ k = (d : ℝ) ^ k := by linarith
    have hbd_real : (b : ℝ) = (d : ℝ) :=
      (Real.rpow_left_inj b.cast_nonneg d.cast_nonneg hk.ne').mp hbd_pow
    have hbd : b = d := Nat.cast_injective hbd_real
    subst hbd
    exact hh (by omega)
  have hd_ne : d ≠ M := by
    rintro rfl
    have hbc_pow : (b : ℝ) ^ k = (c : ℝ) ^ k := by linarith
    have hbc_real : (b : ℝ) = (c : ℝ) :=
      (Real.rpow_left_inj b.cast_nonneg c.cast_nonneg hk.ne').mp hbc_pow
    have hbc : b = c := Nat.cast_injective hbc_real
    subst hbc
    exact hh (by omega)
  have hc_le : c ≤ M - 1 := by omega
  have hd_le : d ≤ M - 1 := by omega
  have hM_sub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  have hcr : (c : ℝ) ^ k ≤ ((M : ℝ) - 1) ^ k := by
    rw [← hM_sub]
    exact Real.rpow_le_rpow c.cast_nonneg (by exact_mod_cast hc_le) hk.le
  have hdr : (d : ℝ) ^ k ≤ ((M : ℝ) - 1) ^ k := by
    rw [← hM_sub]
    exact Real.rpow_le_rpow d.cast_nonneg (by exact_mod_cast hd_le) hk.le
  have hb0 : 0 ≤ (b : ℝ) ^ k := Real.rpow_nonneg b.cast_nonneg k
  have hM_le_two : (M : ℝ) ^ k ≤ 2 * ((M : ℝ) - 1) ^ k := by linarith
  by_contra hk_gt
  push Not at hk_gt
  have hgap := two_mul_rpow_sub_one_lt_rpow_of_mul_log_two_lt
    (by exact_mod_cast hM2 : (2 : ℝ) ≤ (M : ℝ)) hk_gt
  linarith

private theorem two_le_maxQuad_of_rpow {a b c d : ℕ} {h : ℤ} {k : ℝ}
    (hh : h ≠ 0) (hk : 0 < k)
    (hpow : (a : ℝ) ^ k + (b : ℝ) ^ k = (c : ℝ) ^ k + (d : ℝ) ^ k)
    (hshift : (c + d : ℤ) - (a + b : ℤ) = h) :
    2 ≤ maxQuad a b c d := by
  have rpow_eq_self_of_le_one : ∀ x : ℕ, x ≤ 1 → (x : ℝ) ^ k = (x : ℝ) := by
    intro x hx
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with rfl | rfl
    · simp [Real.zero_rpow hk.ne']
    · simp
  by_contra hM_lt
  have hM1 : maxQuad a b c d ≤ 1 := by omega
  rcases maxQuad_le_iff.mp hM1 with ⟨ha, hb, hc, hd⟩
  rw [rpow_eq_self_of_le_one a ha, rpow_eq_self_of_le_one b hb,
    rpow_eq_self_of_le_one c hc, rpow_eq_self_of_le_one d hd] at hpow
  have hsum : a + b = c + d := by exact_mod_cast hpow
  exact hh (by omega)

private theorem asymptotic_dominance_rpow_pos {a b c d : ℕ} {h : ℤ} {k : ℝ}
    (hh : h ≠ 0) (hk : 0 < k)
    (hpow : (a : ℝ) ^ k + (b : ℝ) ^ k = (c : ℝ) ^ k + (d : ℝ) ^ k)
    (hshift : (c + d : ℤ) - (a + b : ℤ) = h) :
    2 ≤ maxQuad a b c d ∧ k ≤ (maxQuad a b c d : ℝ) * Real.log 2 ∧
      (maxQuad a b c d : ℝ) * Real.log 2 ≤ (max (a + b) (c + d) : ℝ) * Real.log 2 := by
  have hM2 : 2 ≤ maxQuad a b c d := two_le_maxQuad_of_rpow hh hk hpow hshift
  refine ⟨hM2, ?_, ?_⟩
  · have ha := le_maxQuad_first a b c d
    have hb := le_maxQuad_second a b c d
    have hc := le_maxQuad_third a b c d
    have hd := le_maxQuad_fourth a b c d
    rcases maxQuad_mem a b c d with hM | hM | hM | hM
    · rw [hM] at hc hd hM2 ⊢
      exact k_le_mul_log_two_of_fst_eq (b := b) hh hk hM2 hc hd hpow hshift
    · rw [hM] at hc hd hM2 ⊢
      exact k_le_mul_log_two_of_fst_eq (b := a) hh hk hM2 hc hd
        (by rw [add_comm, hpow]) (by omega)
    · rw [hM] at ha hb hM2 ⊢
      exact k_le_mul_log_two_of_fst_eq (b := d) (neg_ne_zero.mpr hh) hk hM2 ha hb
        hpow.symm (by omega)
    · rw [hM] at ha hb hM2 ⊢
      exact k_le_mul_log_two_of_fst_eq (b := c) (neg_ne_zero.mpr hh) hk hM2 ha hb
        (by rw [add_comm, hpow.symm]) (by omega)
  · exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast maxQuad_le_max_add a b c d)
      (Real.log_pos one_lt_two).le

/-- Asymptotic dominance bound on a shifted slice for real exponents $k \ge 1$: any solution
$a^k + b^k = c^k + d^k$ in nonnegative integers with $(c + d) - (a + b) = h \ne 0$ satisfies
$M \ge 2$ and $k \le M \log 2 \le S_0 \log 2$, where $M = \max\{a, b, c, d\}$ and
$S_0 = \max\{a + b, c + d\}$. -/
theorem asymptotic_dominance_rpow {a b c d : ℕ} {h : ℤ} {k : ℝ}
    (hh : h ≠ 0) (hk : 1 ≤ k)
    (hpow : (a : ℝ) ^ k + (b : ℝ) ^ k = (c : ℝ) ^ k + (d : ℝ) ^ k)
    (hshift : (c + d : ℤ) - (a + b : ℤ) = h) :
    2 ≤ maxQuad a b c d ∧ k ≤ (maxQuad a b c d : ℝ) * Real.log 2 ∧
      (maxQuad a b c d : ℝ) * Real.log 2 ≤ (max (a + b) (c + d) : ℝ) * Real.log 2 :=
  asymptotic_dominance_rpow_pos hh (lt_of_lt_of_le zero_lt_one hk) hpow hshift

/-- Asymptotic dominance bound on a shifted slice for natural-number exponents $k \ge 1$: any
solution $a^k + b^k = c^k + d^k$ in nonnegative integers with $(c + d) - (a + b) = h \ne 0$
satisfies $M \ge 2$ and $k \le M \log 2 \le S_0 \log 2$, where $M = \max\{a, b, c, d\}$ and
$S_0 = \max\{a + b, c + d\}$. -/
theorem asymptotic_dominance {a b c d k : ℕ} {h : ℤ}
    (hh : h ≠ 0) (hk : 1 ≤ k)
    (hpow : a ^ k + b ^ k = c ^ k + d ^ k)
    (hshift : (c + d : ℤ) - (a + b : ℤ) = h) :
    2 ≤ maxQuad a b c d ∧ (k : ℝ) ≤ (maxQuad a b c d : ℝ) * Real.log 2 ∧
      (maxQuad a b c d : ℝ) * Real.log 2 ≤ (max (a + b) (c + d) : ℝ) * Real.log 2 := by
  have hpow_r : (a : ℝ) ^ (k : ℝ) + (b : ℝ) ^ (k : ℝ) =
      (c : ℝ) ^ (k : ℝ) + (d : ℝ) ^ (k : ℝ) := by
    simp only [Real.rpow_natCast]
    exact_mod_cast hpow
  exact asymptotic_dominance_rpow hh (Nat.one_le_cast.mpr hk) hpow_r hshift

/-- Fixed-slice non-existence corollary for natural-number exponents: if $h \ne 0$ and
$k > K_0(S, h) = \max\{S, S + h\} \log 2$, then no nonnegative integers $a, b, c, d$ satisfy
$a + b = S$, $c + d = S + h$, and $a^k + b^k = c^k + d^k$. -/
theorem no_solution_of_dominanceThreshold_lt {S k : ℕ} {h : ℤ}
    (hh : h ≠ 0) (hk : dominanceThreshold S h < (k : ℝ)) :
    ¬ ∃ a b c d : ℕ, a + b = S ∧ (c + d : ℤ) = (S : ℤ) + h ∧ a ^ k + b ^ k = c ^ k + d ^ k := by
  rintro ⟨a, b, c, d, hab, hcd, hpow⟩
  have hk_pos : 0 < k := by
    have h0k : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (dominanceThreshold_nonneg S h) hk
    exact_mod_cast h0k
  have hshift : (c + d : ℤ) - (a + b : ℤ) = h := by omega
  have hdom := asymptotic_dominance hh hk_pos hpow hshift
  have hthresh : dominanceThreshold S h = (max (a + b) (c + d) : ℝ) * Real.log 2 := by
    rw [← hab]
    simpa [Nat.cast_add] using dominanceThreshold_eq_max_natCast hshift
  linarith

/-- Fixed-slice non-existence corollary for real exponents: if $h \ne 0$ and
$k > K_0(S, h) = \max\{S, S + h\} \log 2$, then no nonnegative integers $a, b, c, d$ satisfy
$a + b = S$, $c + d = S + h$, and $a^k + b^k = c^k + d^k$. -/
theorem no_rpow_solution_of_dominanceThreshold_lt {S : ℕ} {h : ℤ} {k : ℝ}
    (hh : h ≠ 0) (hk : dominanceThreshold S h < k) :
    ¬ ∃ a b c d : ℕ, a + b = S ∧ (c + d : ℤ) = (S : ℤ) + h ∧
      (a : ℝ) ^ k + (b : ℝ) ^ k = (c : ℝ) ^ k + (d : ℝ) ^ k := by
  rintro ⟨a, b, c, d, hab, hcd, hpow⟩
  have hk_pos : 0 < k := lt_of_le_of_lt (dominanceThreshold_nonneg S h) hk
  have hshift : (c + d : ℤ) - (a + b : ℤ) = h := by omega
  have hdom := asymptotic_dominance_rpow_pos hh hk_pos hpow hshift
  have hthresh : dominanceThreshold S h = (max (a + b) (c + d) : ℝ) * Real.log 2 := by
    rw [← hab]
    simpa [Nat.cast_add] using dominanceThreshold_eq_max_natCast hshift
  linarith

/-- Along any fixed shifted slice $(S, h)$ with $h \ne 0$, only finitely many natural-number
exponents $k$ can admit a nonnegative integer solution to $a^k + b^k = c^k + d^k$ with
$a + b = S$ and $c + d = S + h$. -/
theorem finite_exponents_on_shifted_slice (S : ℕ) {h : ℤ} (hh : h ≠ 0) :
    {k : ℕ | ∃ a b c d : ℕ, a + b = S ∧ (c + d : ℤ) = (S : ℤ) + h ∧
      a ^ k + b ^ k = c ^ k + d ^ k}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (dominanceThreshold S h)
  refine (Set.finite_lt_nat N).subset ?_
  intro k hk
  change k < N
  by_contra hk_ge
  have hk_gt : dominanceThreshold S h < (k : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast Nat.le_of_not_lt hk_ge)
  exact no_solution_of_dominanceThreshold_lt hh hk_gt hk

end AsymptoticDominance

section NonVacuityAndSharpness

/-- Non-vacuity check on the Pythagorean configuration $(0, 5, 3, 4)$ at $k = 2$ ($h = 2$,
$M = 5$, $S_0 = 7$): instantiates `asymptotic_dominance` and records the exact threshold. -/
theorem pythagorean_asymptotic_dominance :
    maxQuad 0 5 3 4 = 5 ∧ max (0 + 5) (3 + 4) = 7 ∧
      dominanceThreshold 5 2 = (7 : ℝ) * Real.log 2 ∧
      2 ≤ maxQuad 0 5 3 4 ∧ (2 : ℝ) ≤ (5 : ℝ) * Real.log 2 ∧
      (5 : ℝ) * Real.log 2 ≤ (7 : ℝ) * Real.log 2 := by
  have hdom := asymptotic_dominance (a := 0) (b := 5) (c := 3) (d := 4) (k := 2) (h := 2)
    (by decide) (by decide) (by norm_num) (by decide)
  have hM : maxQuad 0 5 3 4 = 5 := by decide
  have hS : max (0 + 5) (3 + 4) = 7 := by decide
  have hK : dominanceThreshold 5 2 = (7 : ℝ) * Real.log 2 := by
    rw [dominanceThreshold_eq_max_natCast (S₁ := 5) (S₂ := 7) (h := 2) (by decide)]
    norm_num
  rcases hdom with ⟨h1, h2, h3⟩
  rw [hM] at h2 h3
  norm_num at h2 h3
  exact ⟨hM, hS, hK, h1, h2, h3⟩

/-- Non-vacuity check on the Ramanujan–Hardy taxicab configuration $(1, 12, 9, 10)$ at $k = 3$
($h = 6$, $M = 12$, $S_0 = 19$): instantiates `asymptotic_dominance` and records the threshold. -/
theorem ramanujanHardy_asymptotic_dominance :
    maxQuad 1 12 9 10 = 12 ∧ max (1 + 12) (9 + 10) = 19 ∧
      dominanceThreshold 13 6 = (19 : ℝ) * Real.log 2 ∧
      2 ≤ maxQuad 1 12 9 10 ∧ (3 : ℝ) ≤ (12 : ℝ) * Real.log 2 ∧
      (12 : ℝ) * Real.log 2 ≤ (19 : ℝ) * Real.log 2 := by
  have hdom := asymptotic_dominance (a := 1) (b := 12) (c := 9) (d := 10) (k := 3) (h := 6)
    (by decide) (by decide) (by norm_num) (by decide)
  have hM : maxQuad 1 12 9 10 = 12 := by decide
  have hS : max (1 + 12) (9 + 10) = 19 := by decide
  have hK : dominanceThreshold 13 6 = (19 : ℝ) * Real.log 2 := by
    rw [dominanceThreshold_eq_max_natCast (S₁ := 13) (S₂ := 19) (h := 6) (by decide)]
    norm_num
  rcases hdom with ⟨h1, h2, h3⟩
  rw [hM] at h2 h3
  norm_num at h2 h3
  exact ⟨hM, hS, hK, h1, h2, h3⟩

/-- Non-vacuity check on Euler's fourth-power identity $(59, 158, 133, 134)$ at $k = 4$ ($h = 50$,
$M = 158$, $S_0 = 267$): instantiates `asymptotic_dominance` and records the threshold. -/
theorem euler_asymptotic_dominance :
    maxQuad 59 158 133 134 = 158 ∧ max (59 + 158) (133 + 134) = 267 ∧
      dominanceThreshold 217 50 = (267 : ℝ) * Real.log 2 ∧
      2 ≤ maxQuad 59 158 133 134 ∧ (4 : ℝ) ≤ (158 : ℝ) * Real.log 2 ∧
      (158 : ℝ) * Real.log 2 ≤ (267 : ℝ) * Real.log 2 := by
  have hdom := asymptotic_dominance (a := 59) (b := 158) (c := 133) (d := 134) (k := 4) (h := 50)
    (by decide) (by decide) (by norm_num) (by decide)
  have hM : maxQuad 59 158 133 134 = 158 := by decide
  have hS : max (59 + 158) (133 + 134) = 267 := by decide
  have hK : dominanceThreshold 217 50 = (267 : ℝ) * Real.log 2 := by
    rw [dominanceThreshold_eq_max_natCast (S₁ := 217) (S₂ := 267) (h := 50) (by decide)]
    norm_num
  rcases hdom with ⟨h1, h2, h3⟩
  rw [hM] at h2 h3
  norm_num at h2 h3
  exact ⟨hM, hS, hK, h1, h2, h3⟩

/-- Sharpness check for the `h ≠ 0` hypothesis in `asymptotic_dominance`: on the central slice
`h = 0`, the configuration `(0, 1, 0, 1)` satisfies `0 ^ 2 + 1 ^ 2 = 0 ^ 2 + 1 ^ 2` with
`maxQuad 0 1 0 1 = 1 < 2` and `(maxQuad 0 1 0 1 : ℝ) * Real.log 2 < 2`. -/
theorem not_asymptotic_dominance_of_shift_zero :
    (0 : ℕ) ^ 2 + 1 ^ 2 = 0 ^ 2 + 1 ^ 2 ∧ ((0 + 1 : ℤ) - (0 + 1 : ℤ) = 0) ∧
      maxQuad 0 1 0 1 < 2 ∧ (maxQuad 0 1 0 1 : ℝ) * Real.log 2 < (2 : ℝ) := by
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num)
    linarith
  have hM : maxQuad 0 1 0 1 = 1 := by decide
  refine ⟨by norm_num, by decide, by omega, ?_⟩
  rw [hM]
  simpa using lt_trans hlog2 one_lt_two

/-- Sharpness check for the `1 ≤ k` hypothesis in `asymptotic_dominance`: at `k = 0`, the
configuration `(0, 0, 0, 1)` satisfies `0 ^ 0 + 0 ^ 0 = 0 ^ 0 + 1 ^ 0` with shift `h = 1 ≠ 0`,
yet `maxQuad 0 0 0 1 = 1 < 2`. -/
theorem not_asymptotic_dominance_of_exp_zero :
    (0 : ℕ) ^ 0 + 0 ^ 0 = 0 ^ 0 + 1 ^ 0 ∧ ((0 + 1 : ℤ) - (0 + 0 : ℤ) = 1) ∧
      (1 : ℤ) ≠ 0 ∧ maxQuad 0 0 0 1 < 2 := by
  refine ⟨by norm_num, by decide, by decide, by decide⟩

/-- Concrete check of `no_solution_of_dominanceThreshold_lt` on the slice `(S, h) = (1, 1)` at
`k = 2`: since `dominanceThreshold 1 1 = 2 * Real.log 2 < 2`, no nonnegative integers satisfy
`a + b = 1`, `c + d = 2`, and `a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2`. -/
theorem no_solution_slice_one_one_two :
    ¬ ∃ a b c d : ℕ, a + b = 1 ∧ (c + d : ℤ) = (1 : ℤ) + 1 ∧ a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 := by
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num)
    linarith
  have hthresh : dominanceThreshold 1 1 < (2 : ℕ) := by
    rw [dominanceThreshold_eq_max_natCast (S₁ := 1) (S₂ := 2) (h := 1) (by decide)]
    norm_num
    linarith
  exact no_solution_of_dominanceThreshold_lt (by decide) hthresh

end NonVacuityAndSharpness

end Papers.arxiv_2512_00551
