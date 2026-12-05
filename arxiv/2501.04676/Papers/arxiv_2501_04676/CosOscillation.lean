module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Claudio A. Gallegos,
   Néstor Jara, "Discrete $\mu$-dichotomy spectrum: beyond uniformity and new insights",
   arXiv:2501.04676v1, https://arxiv.org/abs/2501.04676. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2501_04676.TrigDensity

/-!
# Scalar Cosine-Oscillation Difference System on $\mathbb{Z}$

Formalizes the scalar nonautonomous cosine-oscillation difference equation on $\mathbb{Z}$ used
throughout the counterexample and spectral-separation constructions in `arXiv:2501.04676v1`:
single-step multiplier, two-sided evolution operator, cocycle and telescoping product identities,
kinematic-similarity intertwining under parameter shift, sharp exponential forward/backward/growth
upper bounds, trajectory unboundedness outside the slow spectrum, and sharp lower bounds on
$\gamma$-weighted forward and backward dichotomy rates and nonuniform error exponents.

## Main declarations

- **Difference equation and evolution operator**:
  - `Papers.arxiv_2501_04676.cosOscExponent`, `Papers.arxiv_2501_04676.cosOscStep`,
    `Papers.arxiv_2501_04676.cosOscStep_eq`,
    `Papers.arxiv_2501_04676.cosOscStep_intertwine_shift`,
    `Papers.arxiv_2501_04676.cosOscEvol`, `Papers.arxiv_2501_04676.cosOscEvol_comp`,
    `Papers.arxiv_2501_04676.cosOscEvol_add_nat`,
    `Papers.arxiv_2501_04676.cosOscEvol_eq_prod_Ico`,
    `Papers.arxiv_2501_04676.eq_cosOscEvol_mul_of_step`,
    `Papers.arxiv_2501_04676.cosOscEvol_eq`.
- **Upper growth bounds and trajectory unboundedness**:
  - `Papers.arxiv_2501_04676.cosOscEvol_le_of_le`,
    `Papers.arxiv_2501_04676.cosOscEvol_le_of_ge`,
    `Papers.arxiv_2501_04676.cosOscEvol_le_growth`,
    `Papers.arxiv_2501_04676.cosOscEvol_le_growth_of_nonneg`.
  - `Papers.arxiv_2501_04676.cosOscEvol_unbounded_atBot_of_gt`,
    `Papers.arxiv_2501_04676.cosOscEvol_unbounded_atTop_of_lt`.
- **Sharp dichotomy parameter bounds**:
  - `Papers.arxiv_2501_04676.le_alpha_of_cosOsc_fwd`,
    `Papers.arxiv_2501_04676.two_mul_le_theta_of_cosOsc_fwd`,
    `Papers.arxiv_2501_04676.beta_le_of_cosOsc_bwd`,
    `Papers.arxiv_2501_04676.two_mul_le_nu_of_cosOsc_bwd`.

## Source correspondence

Corresponds to `Newintroresumida.tex` (`arXiv:2501.04676v1`):
- `\label{708}` and `\label{798}`: difference equation, evolution operator, slow exponential
  dichotomy estimate, and backward/forward trajectory unboundedness.
- `\label{773}` (`\label{731}`–`\label{735}`, Claims 1–3): nonuniform bounded growth estimate,
  forward and backward $\gamma$-weighted estimates, sharp spectral/exponent bounds, and the
  intertwining identity for $S(n) = e^{-an}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_04676

/-- Exponent function `n ↦ -ω * n + a * n * cos n - a * sin n` of the discrete
cosine-oscillation system on `ℤ`. -/
noncomputable def cosOscExponent (ω a : ℝ) (n : ℤ) : ℝ :=
  -ω * (n : ℝ) + a * (n : ℝ) * Real.cos (n : ℝ) - a * Real.sin (n : ℝ)

/-- Definitional expansion of `cosOscExponent ω a n`. -/
lemma cosOscExponent_def (ω a : ℝ) (n : ℤ) :
    cosOscExponent ω a n =
      -ω * (n : ℝ) + a * (n : ℝ) * Real.cos (n : ℝ) - a * Real.sin (n : ℝ) := by rfl

/-- Evaluation of `cosOscExponent ω a` at `0`. -/
@[simp, grind =]
lemma cosOscExponent_zero (ω a : ℝ) : cosOscExponent ω a 0 = 0 := by
  simp only [cosOscExponent_def, Int.cast_zero, mul_zero, Real.cos_zero, mul_one,
    add_zero, Real.sin_zero, sub_self]

/-- Single-step multiplier `A(n) = exp (cosOscExponent ω a (n + 1) - cosOscExponent ω a n)`
of the discrete cosine-oscillation difference equation `x(n + 1) = A(n) * x(n)` on `ℤ`. -/
noncomputable def cosOscStep (ω a : ℝ) (n : ℤ) : ℝ :=
  Real.exp (cosOscExponent ω a (n + 1) - cosOscExponent ω a n)

/-- Definitional expansion of `cosOscStep ω a n`. -/
lemma cosOscStep_def (ω a : ℝ) (n : ℤ) :
    cosOscStep ω a n = Real.exp (cosOscExponent ω a (n + 1) - cosOscExponent ω a n) := by rfl

/-- Positivity of the one-step multiplier `cosOscStep ω a n`. -/
lemma cosOscStep_pos (ω a : ℝ) (n : ℤ) : 0 < cosOscStep ω a n :=
  Real.exp_pos _

/-- Nonvanishing of the one-step multiplier `cosOscStep ω a n`. -/
lemma cosOscStep_ne_zero (ω a : ℝ) (n : ℤ) : cosOscStep ω a n ≠ 0 :=
  (cosOscStep_pos ω a n).ne'

/-- Natural logarithm of the one-step multiplier `cosOscStep ω a n`. -/
@[simp, grind =]
lemma log_cosOscStep (ω a : ℝ) (n : ℤ) :
    Real.log (cosOscStep ω a n) = cosOscExponent ω a (n + 1) - cosOscExponent ω a n :=
  Real.log_exp _

/-- Explicit formula for the one-step multiplier `cosOscStep ω a n` of the discrete
cosine-oscillation difference equation. -/
theorem cosOscStep_eq (ω a : ℝ) (n : ℤ) :
    cosOscStep ω a n = Real.exp (-ω + a * ((n : ℝ) + 1) * Real.cos ((n : ℝ) + 1) -
      a * (n : ℝ) * Real.cos (n : ℝ) - a * Real.sin ((n : ℝ) + 1) + a * Real.sin (n : ℝ)) := by
  rw [cosOscStep_def, cosOscExponent_def, cosOscExponent_def]
  congr 1
  push_cast
  ring

/-- Intertwining identity `exp (-a * (n + 1)) * cosOscStep (ω - a) a n =
cosOscStep ω a n * exp (-a * n)` relating parameters `ω` and `ω - a` via `S(n) = exp (-a * n)`. -/
theorem cosOscStep_intertwine_shift (ω a : ℝ) (n : ℤ) :
    Real.exp (-a * ((n + 1 : ℤ) : ℝ)) * cosOscStep (ω - a) a n =
      cosOscStep ω a n * Real.exp (-a * (n : ℝ)) := by
  rw [cosOscStep_def, cosOscStep_def, ← Real.exp_add, ← Real.exp_add,
    cosOscExponent_def, cosOscExponent_def, cosOscExponent_def, cosOscExponent_def]
  congr 1
  push_cast
  ring

/-- Two-sided scalar transition operator `Φ(k, n)` of the discrete cosine-oscillation system
on `ℤ`. -/
noncomputable def cosOscEvol (ω a : ℝ) (k n : ℤ) : ℝ :=
  Real.exp (cosOscExponent ω a k - cosOscExponent ω a n)

/-- Definitional expansion of `cosOscEvol ω a k n`. -/
lemma cosOscEvol_def (ω a : ℝ) (k n : ℤ) :
    cosOscEvol ω a k n = Real.exp (cosOscExponent ω a k - cosOscExponent ω a n) := by rfl

/-- Positivity of the evolution operator `cosOscEvol ω a k n`. -/
lemma cosOscEvol_pos (ω a : ℝ) (k n : ℤ) : 0 < cosOscEvol ω a k n :=
  Real.exp_pos _

/-- Nonvanishing of the evolution operator `cosOscEvol ω a k n`. -/
lemma cosOscEvol_ne_zero (ω a : ℝ) (k n : ℤ) : cosOscEvol ω a k n ≠ 0 :=
  (cosOscEvol_pos ω a k n).ne'

/-- Diagonal evaluation `cosOscEvol ω a n n = 1`. -/
@[simp, grind =]
lemma cosOscEvol_self (ω a : ℝ) (n : ℤ) : cosOscEvol ω a n n = 1 := by
  simp only [cosOscEvol_def, sub_self, Real.exp_zero]

/-- One-step evaluation `cosOscEvol ω a (n + 1) n = cosOscStep ω a n`. -/
@[simp, grind =]
lemma cosOscEvol_add_one (ω a : ℝ) (n : ℤ) :
    cosOscEvol ω a (n + 1) n = cosOscStep ω a n := by rfl

/-- Natural logarithm of `cosOscEvol ω a k n`. -/
@[simp, grind =]
lemma log_cosOscEvol (ω a : ℝ) (k n : ℤ) :
    Real.log (cosOscEvol ω a k n) = cosOscExponent ω a k - cosOscExponent ω a n :=
  Real.log_exp _

/-- Cocycle identity `Φ(k, m) * Φ(m, n) = Φ(k, n)` for `cosOscEvol`. -/
theorem cosOscEvol_comp (ω a : ℝ) (k m n : ℤ) :
    cosOscEvol ω a k m * cosOscEvol ω a m n = cosOscEvol ω a k n := by
  simp only [cosOscEvol_def, ← Real.exp_add]
  congr 1
  ring

/-- Inverse identity `(cosOscEvol ω a k n)⁻¹ = cosOscEvol ω a n k`. -/
@[simp, grind =]
lemma cosOscEvol_inv (ω a : ℝ) (k n : ℤ) :
    (cosOscEvol ω a k n)⁻¹ = cosOscEvol ω a n k := by
  simp only [cosOscEvol_def, ← Real.exp_neg, neg_sub]

/-- Left-step recurrence `cosOscEvol ω a (k + 1) n = cosOscStep ω a k * cosOscEvol ω a k n`. -/
lemma cosOscEvol_add_one_left (ω a : ℝ) (k n : ℤ) :
    cosOscEvol ω a (k + 1) n = cosOscStep ω a k * cosOscEvol ω a k n := by
  rw [← cosOscEvol_add_one ω a k, cosOscEvol_comp]

/-- Right-step recurrence `cosOscEvol ω a k (n + 1) * cosOscStep ω a n = cosOscEvol ω a k n`. -/
lemma cosOscEvol_add_one_right (ω a : ℝ) (k n : ℤ) :
    cosOscEvol ω a k (n + 1) * cosOscStep ω a n = cosOscEvol ω a k n := by
  rw [← cosOscEvol_add_one ω a n, cosOscEvol_comp]

/-- Telescoping product representation of `cosOscEvol ω a (n + m) n` for `m : ℕ`. -/
theorem cosOscEvol_add_nat (ω a : ℝ) (n : ℤ) : ∀ m : ℕ,
    cosOscEvol ω a (n + m) n = ∏ i ∈ Finset.range m, cosOscStep ω a (n + i)
  | 0 => by simp only [Int.ofNat_zero, add_zero, cosOscEvol_self, Finset.prod_range_zero]
  | m + 1 => by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, cosOscEvol_add_one_left,
        cosOscEvol_add_nat ω a n m, Finset.prod_range_succ, mul_comm]

/-- Telescoping product representation of `cosOscEvol ω a k n` over `Finset.Ico n k`
for `n ≤ k`. -/
theorem cosOscEvol_eq_prod_Ico (ω a : ℝ) {n k : ℤ} (hnk : n ≤ k) :
    cosOscEvol ω a k n = ∏ i ∈ Finset.Ico n k, cosOscStep ω a i := by
  obtain ⟨m, rfl⟩ := Int.exists_add_of_le hnk
  rw [cosOscEvol_add_nat]
  refine Finset.prod_bij (fun i _ => n + (i : ℤ)) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico]
    exact ⟨Int.le_add_of_nonneg_right (Int.natCast_nonneg i), by omega⟩
  · intro i₁ _ i₂ _ h
    exact Int.ofNat.inj (add_left_cancel h)
  · intro b hb
    rw [Finset.mem_Ico] at hb
    obtain ⟨i, rfl⟩ := Int.exists_add_of_le hb.1
    exact ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  · intro _ _
    rfl

/-- Any two-sided solution `x : ℤ → ℝ` to `x (i + 1) = cosOscStep ω a i * x i` satisfies
`x k = cosOscEvol ω a k n * x n` for all `k, n : ℤ`. -/
theorem eq_cosOscEvol_mul_of_step {ω a : ℝ} {x : ℤ → ℝ}
    (hx : ∀ i : ℤ, x (i + 1) = cosOscStep ω a i * x i) (k n : ℤ) :
    x k = cosOscEvol ω a k n * x n := by
  have hratio : ∀ j : ℤ, x j / cosOscEvol ω a j 0 = x 0 := by
    intro j
    refine Int.induction_on j ?_ ?_ ?_
    · simp only [cosOscEvol_self, div_one]
    · intro i ih
      rw [hx i, cosOscEvol_add_one_left, mul_div_mul_left _ _ (cosOscStep_ne_zero ω a i), ih]
    · intro i ih
      have hi : x (-(i : ℤ)) = cosOscStep ω a (-(i : ℤ) - 1) * x (-(i : ℤ) - 1) := by
        simpa only [sub_add_cancel] using hx (-(i : ℤ) - 1)
      have hstep : cosOscEvol ω a (-(i : ℤ)) 0 =
          cosOscStep ω a (-(i : ℤ) - 1) * cosOscEvol ω a (-(i : ℤ) - 1) 0 := by
        simpa only [sub_add_cancel] using cosOscEvol_add_one_left ω a (-(i : ℤ) - 1) 0
      rw [hi, hstep, mul_div_mul_left _ _ (cosOscStep_ne_zero ω a (-(i : ℤ) - 1))] at ih
      exact ih
  have hk0 : x k = cosOscEvol ω a k 0 * x 0 := by
    rw [← hratio k, mul_div_cancel₀ _ (cosOscEvol_ne_zero ω a k 0)]
  have hn0 : x n = cosOscEvol ω a n 0 * x 0 := by
    rw [← hratio n, mul_div_cancel₀ _ (cosOscEvol_ne_zero ω a n 0)]
  rw [hk0, hn0, ← mul_assoc, cosOscEvol_comp]

/-- Explicit closed-form formula for the evolution operator `cosOscEvol ω a k n`. -/
theorem cosOscEvol_eq (ω a : ℝ) (k n : ℤ) :
    cosOscEvol ω a k n = Real.exp (-ω * ((k : ℝ) - (n : ℝ)) +
      a * (k : ℝ) * Real.cos (k : ℝ) - a * (n : ℝ) * Real.cos (n : ℝ) -
      a * Real.sin (k : ℝ) + a * Real.sin (n : ℝ)) := by
  rw [cosOscEvol_def, cosOscExponent_def, cosOscExponent_def]
  congr 1
  ring

private lemma sin_diff_le_two {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    -a * Real.sin x + a * Real.sin y ≤ 2 * a := by
  have hx : -Real.sin x ≤ 1 := neg_le.mp (Real.neg_one_le_sin x)
  have hy : Real.sin y ≤ 1 := Real.sin_le_one y
  nlinarith

/-- Forward exponential upper bound on `cosOscEvol ω a k n` for `0 ≤ a` and `n ≤ k`. -/
theorem cosOscEvol_le_of_le {ω a : ℝ} (ha : 0 ≤ a) {k n : ℤ} (hnk : n ≤ k) :
    cosOscEvol ω a k n ≤
      Real.exp (2 * a) * Real.exp ((-ω + a) * ((k : ℝ) - (n : ℝ))) *
        Real.exp (2 * a * |(n : ℝ)|) := by
  have hnk_r : (n : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hnk
  have hcos_k_le : Real.cos (k : ℝ) - 1 ≤ 0 := sub_nonpos.mpr (Real.cos_le_one _)
  have hcos_k_ge : -2 ≤ Real.cos (k : ℝ) - 1 := by linarith [Real.neg_one_le_cos (k : ℝ)]
  have hcos_n_le : Real.cos (n : ℝ) - 1 ≤ 0 := sub_nonpos.mpr (Real.cos_le_one _)
  have hcos_n_ge : -2 ≤ Real.cos (n : ℝ) - 1 := by linarith [Real.neg_one_le_cos (n : ℝ)]
  have hmain :
      a * (k : ℝ) * (Real.cos (k : ℝ) - 1) - a * (n : ℝ) * (Real.cos (n : ℝ) - 1) ≤
        2 * a * |(n : ℝ)| := by
    rcases le_total 0 (n : ℝ) with hn0 | hn0
    · have hk0 : 0 ≤ (k : ℝ) := le_trans hn0 hnk_r
      have h1 : a * (k : ℝ) * (Real.cos (k : ℝ) - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hk0) hcos_k_le
      have h2 : -a * (n : ℝ) * (Real.cos (n : ℝ) - 1) ≤ 2 * a * (n : ℝ) := by
        nlinarith [mul_nonneg ha hn0]
      rw [abs_of_nonneg hn0]
      linarith
    · rcases le_total 0 (k : ℝ) with hk0 | hk0
      · have h1 : a * (k : ℝ) * (Real.cos (k : ℝ) - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hk0) hcos_k_le
        have h2 : 0 ≤ a * (n : ℝ) * (Real.cos (n : ℝ) - 1) :=
          mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hn0) hcos_n_le
        have h3 : 0 ≤ 2 * a * |(n : ℝ)| :=
          mul_nonneg (mul_nonneg two_pos.le ha) (abs_nonneg _)
        linarith
      · have h2 : 0 ≤ a * (n : ℝ) * (Real.cos (n : ℝ) - 1) :=
          mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hn0) hcos_n_le
        have h1 : a * (k : ℝ) * (Real.cos (k : ℝ) - 1) ≤ -2 * a * (k : ℝ) := by
          have hka : a * (k : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hk0
          nlinarith
        rw [abs_of_nonpos hn0]
        nlinarith
  have hsin := sin_diff_le_two ha (k : ℝ) (n : ℝ)
  have hexp_le : cosOscExponent ω a k - cosOscExponent ω a n ≤
      2 * a + (-ω + a) * ((k : ℝ) - (n : ℝ)) + 2 * a * |(n : ℝ)| := by
    rw [cosOscExponent_def, cosOscExponent_def]
    linarith
  rw [cosOscEvol_def, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr hexp_le

/-- Backward exponential upper bound on `cosOscEvol ω a k n` for `0 ≤ a` and `k ≤ n`. -/
theorem cosOscEvol_le_of_ge {ω a : ℝ} (ha : 0 ≤ a) {k n : ℤ} (hkn : k ≤ n) :
    cosOscEvol ω a k n ≤
      Real.exp (2 * a) * Real.exp ((-ω - a) * ((k : ℝ) - (n : ℝ))) *
        Real.exp (2 * a * |(n : ℝ)|) := by
  have hkn_r : (k : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr hkn
  have hcos_k_nn : 0 ≤ Real.cos (k : ℝ) + 1 := by linarith [Real.neg_one_le_cos (k : ℝ)]
  have hcos_k_le : Real.cos (k : ℝ) + 1 ≤ 2 := by linarith [Real.cos_le_one (k : ℝ)]
  have hcos_n_nn : 0 ≤ Real.cos (n : ℝ) + 1 := by linarith [Real.neg_one_le_cos (n : ℝ)]
  have hcos_n_le : Real.cos (n : ℝ) + 1 ≤ 2 := by linarith [Real.cos_le_one (n : ℝ)]
  have hmain :
      a * (k : ℝ) * (Real.cos (k : ℝ) + 1) - a * (n : ℝ) * (Real.cos (n : ℝ) + 1) ≤
        2 * a * |(n : ℝ)| := by
    rcases le_total 0 (k : ℝ) with hk0 | hk0
    · have hn0 : 0 ≤ (n : ℝ) := le_trans hk0 hkn_r
      have h1 : a * (k : ℝ) * (Real.cos (k : ℝ) + 1) ≤ 2 * a * (k : ℝ) := by
        nlinarith [mul_nonneg ha hk0]
      have h2 : 0 ≤ a * (n : ℝ) * (Real.cos (n : ℝ) + 1) :=
        mul_nonneg (mul_nonneg ha hn0) hcos_n_nn
      rw [abs_of_nonneg hn0]
      nlinarith
    · have h1 : a * (k : ℝ) * (Real.cos (k : ℝ) + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha hk0) hcos_k_nn
      rcases le_total 0 (n : ℝ) with hn0 | hn0
      · have h2 : 0 ≤ a * (n : ℝ) * (Real.cos (n : ℝ) + 1) :=
          mul_nonneg (mul_nonneg ha hn0) hcos_n_nn
        have h3 : 0 ≤ 2 * a * |(n : ℝ)| :=
          mul_nonneg (mul_nonneg two_pos.le ha) (abs_nonneg _)
        linarith
      · have h2 : -a * (n : ℝ) * (Real.cos (n : ℝ) + 1) ≤ -2 * a * (n : ℝ) := by
          have hna : a * (n : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hn0
          nlinarith
        rw [abs_of_nonpos hn0]
        linarith
  have hsin := sin_diff_le_two ha (k : ℝ) (n : ℝ)
  have hexp_le : cosOscExponent ω a k - cosOscExponent ω a n ≤
      2 * a + (-ω - a) * ((k : ℝ) - (n : ℝ)) + 2 * a * |(n : ℝ)| := by
    rw [cosOscExponent_def, cosOscExponent_def]
    linarith
  rw [cosOscEvol_def, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr hexp_le

/-- Two-sided nonuniform exponential bounded growth estimate for `cosOscEvol ω a k n`
when `0 ≤ a`. -/
theorem cosOscEvol_le_growth {ω a : ℝ} (ha : 0 ≤ a) (k n : ℤ) :
    cosOscEvol ω a k n ≤
      Real.exp (2 * a) * Real.exp ((|ω| + a) * |(k - n : ℝ)|) *
        Real.exp (2 * a * |(n : ℝ)|) := by
  rcases le_total n k with hnk | hkn
  · refine le_trans (cosOscEvol_le_of_le ha hnk) ?_
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
      (Real.exp_pos _).le
    have hdiff : 0 ≤ (k : ℝ) - (n : ℝ) := sub_nonneg.mpr (Int.cast_le.mpr hnk)
    rw [abs_of_nonneg hdiff]
    exact mul_le_mul_of_nonneg_right (by linarith [neg_le_abs ω]) hdiff
  · refine le_trans (cosOscEvol_le_of_ge ha hkn) ?_
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
      (Real.exp_pos _).le
    have hdiff : (k : ℝ) - (n : ℝ) ≤ 0 := sub_nonpos.mpr (Int.cast_le.mpr hkn)
    rw [abs_of_nonpos hdiff]
    have h1 : (-ω - a) * ((k : ℝ) - (n : ℝ)) = (ω + a) * -((k : ℝ) - (n : ℝ)) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self ω]) (neg_nonneg.mpr hdiff)

/-- Nonnegative-`ω` specialization of `cosOscEvol_le_growth` yielding rate `ω + a`. -/
theorem cosOscEvol_le_growth_of_nonneg {ω a : ℝ} (hω : 0 ≤ ω) (ha : 0 ≤ a) (k n : ℤ) :
    cosOscEvol ω a k n ≤
      Real.exp (2 * a) * Real.exp ((ω + a) * |(k - n : ℝ)|) *
        Real.exp (2 * a * |(n : ℝ)|) := by
  simpa only [abs_of_nonneg hω] using cosOscEvol_le_growth (ω := ω) ha k n

private lemma exists_nat_linear_add_cos_gt_of_nonneg {r b : ℝ} (hb : 0 ≤ b)
    (hrb : 0 < r + b) (C : ℝ) :
    ∃ m : ℕ, C < r * (m : ℝ) + b * (m : ℝ) * Real.cos (m : ℝ) := by
  set η : ℝ := r + b
  set ε : ℝ := η / (2 * (b + 1))
  have hε : 0 < ε := div_pos hrb (mul_pos two_pos (by linarith))
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 / (η / 2))
  have hN_mul : max C 0 < (η / 2) * (N : ℝ) := by
    linarith [(div_lt_iff₀ (half_pos hrb)).mp hN]
  obtain ⟨m, hmN, hcos⟩ := exists_nat_ge_cos_gt N hε
  refine ⟨m, ?_⟩
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hmN_r : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmN
  have hcos_mul : b * (m : ℝ) * (1 - ε) ≤ b * (m : ℝ) * Real.cos (m : ℝ) :=
    mul_le_mul_of_nonneg_left hcos.le (mul_nonneg hb hm_nn)
  have hε_mul : ε * (2 * (b + 1)) = η := div_mul_cancel₀ _ (by linarith)
  have hbε : b * ε ≤ η / 2 := by nlinarith
  have hN_le_m : (η / 2) * (N : ℝ) ≤ (η - b * ε) * (m : ℝ) := by nlinarith
  have hid : (η - b * ε) * (m : ℝ) = r * (m : ℝ) + b * (m : ℝ) * (1 - ε) := by
    simp only [η]
    ring
  linarith [le_max_left C 0]

private lemma exists_nat_linear_add_cos_gt {r b : ℝ} (hrb : 0 < r + |b|) (C : ℝ) :
    ∃ m : ℕ, C < r * (m : ℝ) + b * (m : ℝ) * Real.cos (m : ℝ) := by
  rcases le_total 0 b with hb | hb
  · exact exists_nat_linear_add_cos_gt_of_nonneg hb
      (by simpa only [abs_of_nonneg hb] using hrb) C
  · set η : ℝ := r - b
    have hη : 0 < η := by linarith [abs_of_nonpos hb]
    set ε : ℝ := η / (2 * (-b + 1))
    have hε : 0 < ε := div_pos hη (mul_pos two_pos (by linarith))
    obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 / (η / 2))
    have hN_mul : max C 0 < (η / 2) * (N : ℝ) := by
      linarith [(div_lt_iff₀ (half_pos hη)).mp hN]
    obtain ⟨m, hmN, hcos⟩ := exists_nat_ge_cos_lt N hε
    refine ⟨m, ?_⟩
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hmN_r : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmN
    have hcos_mul : b * (m : ℝ) * (-1 + ε) ≤ b * (m : ℝ) * Real.cos (m : ℝ) :=
      mul_le_mul_of_nonpos_left hcos.le (mul_nonpos_of_nonpos_of_nonneg hb hm_nn)
    have hε_mul : ε * (2 * (-b + 1)) = η := div_mul_cancel₀ _ (by linarith)
    have hbε : (-b) * ε ≤ η / 2 := by nlinarith
    have hN_le_m : (η / 2) * (N : ℝ) ≤ (η - (-b) * ε) * (m : ℝ) := by nlinarith
    have hid : (η - (-b) * ε) * (m : ℝ) = r * (m : ℝ) + b * (m : ℝ) * (-1 + ε) := by
      simp only [η]
      ring
    linarith [le_max_left C 0]

/-- If `0 ≤ a` and `-ω + a < γ`, the `γ`-weighted backward trajectory
`m ↦ exp (-γ * (-m)) * cosOscEvol ω a (-m) 0` is unbounded above on `ℕ`. -/
theorem cosOscEvol_unbounded_atBot_of_gt {ω a γ : ℝ} (ha : 0 ≤ a) (hγ : -ω + a < γ)
    (C : ℝ) :
    ∃ m : ℕ, C < Real.exp (-γ * (-(m : ℝ))) * cosOscEvol ω a (-(m : ℤ)) 0 := by
  set B : ℝ := max C 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hpos : 0 < (ω + γ) + |-a| := by
    rw [abs_neg, abs_of_nonneg ha]
    linarith
  obtain ⟨m, hm⟩ := exists_nat_linear_add_cos_gt hpos (Real.log B + a)
  refine ⟨m, ?_⟩
  have hsin : -a ≤ a * Real.sin (m : ℝ) := by nlinarith [Real.neg_one_le_sin (m : ℝ)]
  have hexp_gt : Real.log B <
      (ω + γ) * (m : ℝ) - a * (m : ℝ) * Real.cos (m : ℝ) + a * Real.sin (m : ℝ) := by
    linarith
  have hval : Real.exp (-γ * (-(m : ℝ))) * cosOscEvol ω a (-(m : ℤ)) 0 =
      Real.exp ((ω + γ) * (m : ℝ) - a * (m : ℝ) * Real.cos (m : ℝ) +
        a * Real.sin (m : ℝ)) := by
    rw [cosOscEvol_eq, ← Real.exp_add]
    congr 1
    simp only [Int.cast_neg, Int.cast_natCast, Int.cast_zero, sub_zero, mul_zero,
      Real.cos_zero, Real.sin_zero, add_zero, Real.cos_neg, Real.sin_neg]
    ring
  rw [hval]
  calc C ≤ B := le_max_left C 1
    _ = Real.exp (Real.log B) := (Real.exp_log hB_pos).symm
    _ < Real.exp ((ω + γ) * (m : ℝ) - a * (m : ℝ) * Real.cos (m : ℝ) +
          a * Real.sin (m : ℝ)) := Real.exp_lt_exp.mpr hexp_gt

/-- If `0 ≤ a` and `γ < -ω - a`, the `γ`-weighted forward trajectory
`m ↦ exp (-γ * m) * cosOscEvol ω a m 0` is unbounded above on `ℕ`. -/
theorem cosOscEvol_unbounded_atTop_of_lt {ω a γ : ℝ} (ha : 0 ≤ a) (hγ : γ < -ω - a)
    (C : ℝ) :
    ∃ m : ℕ, C < Real.exp (-γ * (m : ℝ)) * cosOscEvol ω a (m : ℤ) 0 := by
  set B : ℝ := max C 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hpos : 0 < (-ω - γ) + |a| := by
    rw [abs_of_nonneg ha]
    linarith
  obtain ⟨m, hm⟩ := exists_nat_linear_add_cos_gt hpos (Real.log B + a)
  refine ⟨m, ?_⟩
  have hsin : -a ≤ -a * Real.sin (m : ℝ) := by nlinarith [Real.sin_le_one (m : ℝ)]
  have hexp_gt : Real.log B <
      (-ω - γ) * (m : ℝ) + a * (m : ℝ) * Real.cos (m : ℝ) - a * Real.sin (m : ℝ) := by
    linarith
  have hval : Real.exp (-γ * (m : ℝ)) * cosOscEvol ω a (m : ℤ) 0 =
      Real.exp ((-ω - γ) * (m : ℝ) + a * (m : ℝ) * Real.cos (m : ℝ) -
        a * Real.sin (m : ℝ)) := by
    rw [cosOscEvol_eq, ← Real.exp_add]
    congr 1
    simp only [Int.cast_natCast, Int.cast_zero, sub_zero, mul_zero, Real.cos_zero,
      Real.sin_zero, add_zero]
    ring
  rw [hval]
  calc C ≤ B := le_max_left C 1
    _ = Real.exp (Real.log B) := (Real.exp_log hB_pos).symm
    _ < Real.exp ((-ω - γ) * (m : ℝ) + a * (m : ℝ) * Real.cos (m : ℝ) -
          a * Real.sin (m : ℝ)) := Real.exp_lt_exp.mpr hexp_gt

private lemma nonneg_of_one_le_mul_exp {K r : ℝ} (hK : 0 < K)
    (h : ∀ m : ℕ, 1 ≤ K * Real.exp (r * (m : ℝ))) : 0 ≤ r := by
  by_contra hr
  push Not at hr
  have hr_pos : 0 < -r := neg_pos.mpr hr
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.log K / (-r))
  have hm1 : Real.log K < (-r) * (m : ℝ) := by linarith [(div_lt_iff₀ hr_pos).mp hm]
  have hlog : 0 ≤ Real.log K + r * (m : ℝ) := by
    have hmul : 1 ≤ Real.exp (Real.log K + r * (m : ℝ)) := by
      simpa only [Real.exp_add, Real.exp_log hK] using h m
    exact Real.exp_le_exp.mp (by simpa only [Real.exp_zero] using hmul)
  linarith

private lemma two_mul_le_of_cosOsc_diff {ω a γ K c r s : ℝ} (hs : s = 1 ∨ s = -1)
    (hK : 0 < K) (hbound : ∀ (n M : ℕ), 0 < M →
      Real.exp ((-ω - γ) * (s * (M : ℝ)) +
        a * ((n : ℝ) + s * (M : ℝ)) * Real.cos ((n : ℝ) + s * (M : ℝ)) -
        a * (n : ℝ) * Real.cos (n : ℝ) -
        a * Real.sin ((n : ℝ) + s * (M : ℝ)) + a * Real.sin (n : ℝ)) ≤
      K * Real.exp (c * (s * (M : ℝ))) * Real.exp (r * (n : ℝ)))
    (hr_nn : 0 ≤ r) : 2 * a ≤ r := by
  by_cases ha : a ≤ 0
  · linarith
  push Not at ha
  by_contra hlt
  push Not at hlt
  set η : ℝ := 2 * a - r
  have hη : 0 < η := sub_pos.mpr hlt
  set δ : ℝ := η / (6 * a)
  have hδ : 0 < δ := div_pos hη (mul_pos (by norm_num) ha)
  obtain ⟨M, hM_pos, m₂, hm₂⟩ := exists_nat_pos_mod_pi_near hδ
  set C : ℝ := Real.log K + (c - (-ω - γ)) * (s * (M : ℝ)) + a * (M : ℝ) + 2 * a
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (η / 2))
  have hN_mul : C < (η / 2) * (N : ℝ) := by linarith [(div_lt_iff₀ (half_pos hη)).mp hN]
  obtain ⟨n, hnN, m₁, hm₁⟩ := exists_nat_ge_mod_two_pi_near Real.pi hδ N
  have hcos_n : Real.cos (n : ℝ) < -1 + δ := cos_lt_of_near_pi_add_mul_two_pi hm₁
  have hcos_shift : 1 - 2 * δ < Real.cos ((n : ℝ) + s * (M : ℝ)) := by
    rcases hs with rfl | rfl
    · refine cos_gt_of_near_mul_two_pi (m := m₁ + m₂ + 1) ?_
      have heq : ((n : ℝ) + 1 * (M : ℝ)) - ((m₁ + m₂ + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          ((n : ℝ) - Real.pi - (m₁ : ℝ) * (2 * Real.pi)) +
            ((M : ℝ) - Real.pi - (m₂ : ℝ) * (2 * Real.pi)) := by
        push_cast
        ring
      rw [heq]
      exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
    · refine cos_gt_of_near_mul_two_pi (m := m₁ - m₂) ?_
      have heq : ((n : ℝ) + -1 * (M : ℝ)) - ((m₁ - m₂ : ℤ) : ℝ) * (2 * Real.pi) =
          ((n : ℝ) - Real.pi - (m₁ : ℝ) * (2 * Real.pi)) -
            ((M : ℝ) - Real.pi - (m₂ : ℝ) * (2 * Real.pi)) := by
        push_cast
        ring
      rw [heq]
      exact lt_of_le_of_lt (abs_sub _ _) (by linarith)
  have hcos_diff : 2 - 3 * δ < Real.cos ((n : ℝ) + s * (M : ℝ)) - Real.cos (n : ℝ) := by
    linarith
  have hlog_le : (-ω - γ) * (s * (M : ℝ)) +
      a * ((n : ℝ) + s * (M : ℝ)) * Real.cos ((n : ℝ) + s * (M : ℝ)) -
      a * (n : ℝ) * Real.cos (n : ℝ) -
      a * Real.sin ((n : ℝ) + s * (M : ℝ)) + a * Real.sin (n : ℝ) ≤
      Real.log K + c * (s * (M : ℝ)) + r * (n : ℝ) := by
    have hexp : Real.exp ((-ω - γ) * (s * (M : ℝ)) +
        a * ((n : ℝ) + s * (M : ℝ)) * Real.cos ((n : ℝ) + s * (M : ℝ)) -
        a * (n : ℝ) * Real.cos (n : ℝ) -
        a * Real.sin ((n : ℝ) + s * (M : ℝ)) + a * Real.sin (n : ℝ)) ≤
        Real.exp (Real.log K + c * (s * (M : ℝ)) + r * (n : ℝ)) := by
      simpa only [Real.exp_add, Real.exp_log hK] using hbound n M hM_pos
    exact Real.exp_le_exp.mp hexp
  have hsin_bd :
      -2 * a ≤ -a * Real.sin ((n : ℝ) + s * (M : ℝ)) + a * Real.sin (n : ℝ) := by
    have h1 : Real.sin ((n : ℝ) + s * (M : ℝ)) ≤ 1 := Real.sin_le_one _
    have h2 : -1 ≤ Real.sin (n : ℝ) := Real.neg_one_le_sin _
    nlinarith
  have hM_cos :
      -(a * (M : ℝ)) ≤ a * (s * (M : ℝ)) * Real.cos ((n : ℝ) + s * (M : ℝ)) := by
    have hc1 : -1 ≤ Real.cos ((n : ℝ) + s * (M : ℝ)) := Real.neg_one_le_cos _
    have hc2 : Real.cos ((n : ℝ) + s * (M : ℝ)) ≤ 1 := Real.cos_le_one _
    rcases hs with rfl | rfl
    · nlinarith [mul_nonneg ha.le (Nat.cast_nonneg M)]
    · nlinarith [mul_nonneg ha.le (Nat.cast_nonneg M)]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have ha_diff : a * (2 - 3 * δ) * (n : ℝ) ≤
      a * (n : ℝ) * (Real.cos ((n : ℝ) + s * (M : ℝ)) - Real.cos (n : ℝ)) := by
    have hle : (2 - 3 * δ) ≤ Real.cos ((n : ℝ) + s * (M : ℝ)) - Real.cos (n : ℝ) :=
      hcos_diff.le
    calc a * (2 - 3 * δ) * (n : ℝ) = a * (n : ℝ) * (2 - 3 * δ) := by ring
      _ ≤ a * (n : ℝ) * (Real.cos ((n : ℝ) + s * (M : ℝ)) - Real.cos (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg ha.le hn_nn)
  have hstep : (a * (2 - 3 * δ) - r) * (n : ℝ) ≤ C := by
    have hid : a * ((n : ℝ) + s * (M : ℝ)) * Real.cos ((n : ℝ) + s * (M : ℝ)) -
        a * (n : ℝ) * Real.cos (n : ℝ) =
        a * (n : ℝ) * (Real.cos ((n : ℝ) + s * (M : ℝ)) - Real.cos (n : ℝ)) +
          a * (s * (M : ℝ)) * Real.cos ((n : ℝ) + s * (M : ℝ)) := by ring
    linarith
  have hcoef : a * (2 - 3 * δ) - r = η / 2 := by
    have ha_ne : a ≠ 0 := ha.ne'
    simp only [δ, η]
    field_simp [ha_ne]
    ring
  rw [hcoef] at hstep
  have hN_le : (N : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr (Int.ofNat_le.mpr hnN)
  have hcontra : (η / 2) * (N : ℝ) ≤ (η / 2) * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hN_le (half_pos hη).le
  linarith

/-- Sharp forward exponential rate lower bound: a `γ`-weighted forward estimate on
`cosOscEvol ω a` forces `-ω - γ + a ≤ α`. -/
theorem le_alpha_of_cosOsc_fwd {ω a γ K α θ : ℝ} (hK : 0 < K)
    (h : ∀ k n : ℤ, n ≤ k →
      Real.exp (-γ * ((k : ℝ) - (n : ℝ))) * cosOscEvol ω a k n ≤
        K * Real.exp (α * ((k : ℝ) - (n : ℝ))) * Real.exp (θ * |(n : ℝ)|)) :
    -ω - γ + a ≤ α := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < (-ω - γ - α) + |a| := by linarith [le_abs_self a]
  obtain ⟨m, hm_gt⟩ := exists_nat_linear_add_cos_gt hpos (Real.log K + |a|)
  have hm := h m 0 (Int.natCast_nonneg m)
  have hlhs : Real.exp ((-ω - γ) * (m : ℝ) + a * (m : ℝ) * Real.cos (m : ℝ) -
      a * Real.sin (m : ℝ)) =
      Real.exp (-γ * (((m : ℤ) : ℝ) - ((0 : ℤ) : ℝ))) * cosOscEvol ω a m 0 := by
    rw [cosOscEvol_eq, ← Real.exp_add]
    congr 1
    simp only [Int.cast_natCast, Int.cast_zero, sub_zero, mul_zero, Real.cos_zero,
      Real.sin_zero, add_zero]
    ring
  have hrhs : K * Real.exp (α * (((m : ℤ) : ℝ) - ((0 : ℤ) : ℝ))) *
      Real.exp (θ * |((0 : ℤ) : ℝ)|) = Real.exp (Real.log K + α * (m : ℝ)) := by
    rw [Real.exp_add, Real.exp_log hK]
    simp only [Int.cast_natCast, Int.cast_zero, sub_zero, abs_zero, mul_zero,
      Real.exp_zero, mul_one]
  have hlog := Real.exp_le_exp.mp (by simpa only [← hlhs, hrhs] using hm)
  have hsin : -|a| ≤ -a * Real.sin (m : ℝ) := by
    have h1 : |a * Real.sin (m : ℝ)| ≤ |a| := by
      simpa only [abs_mul, mul_one] using
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (m : ℝ)) (abs_nonneg a)
    linarith [(abs_le.mp h1).2]
  linarith

/-- Sharp forward nonuniform error lower bound: a `γ`-weighted forward estimate on
`cosOscEvol ω a` forces `2 * a ≤ θ`. -/
theorem two_mul_le_theta_of_cosOsc_fwd {ω a γ K α θ : ℝ} (hK : 0 < K)
    (h : ∀ k n : ℤ, n ≤ k →
      Real.exp (-γ * ((k : ℝ) - (n : ℝ))) * cosOscEvol ω a k n ≤
        K * Real.exp (α * ((k : ℝ) - (n : ℝ))) * Real.exp (θ * |(n : ℝ)|)) :
    2 * a ≤ θ := by
  have hθ_nn : 0 ≤ θ := by
    refine nonneg_of_one_le_mul_exp hK fun m => ?_
    have hm := h m m le_rfl
    simpa only [sub_self, mul_zero, Real.exp_zero, cosOscEvol_self, mul_one,
      Int.cast_natCast, Nat.abs_cast] using hm
  refine two_mul_le_of_cosOsc_diff (ω := ω) (a := a) (γ := γ) (K := K) (c := α) (r := θ)
    (s := 1) (Or.inl rfl) hK ?_ hθ_nn
  intro n M _
  have hnm := h ((n : ℤ) + (M : ℤ)) (n : ℤ) (Int.le_add_of_nonneg_right (Int.natCast_nonneg M))
  have hlhs : Real.exp ((-ω - γ) * (1 * (M : ℝ)) +
      a * ((n : ℝ) + 1 * (M : ℝ)) * Real.cos ((n : ℝ) + 1 * (M : ℝ)) -
      a * (n : ℝ) * Real.cos (n : ℝ) -
      a * Real.sin ((n : ℝ) + 1 * (M : ℝ)) + a * Real.sin (n : ℝ)) =
      Real.exp (-γ * ((((n : ℤ) + (M : ℤ) : ℤ) : ℝ) - ((n : ℤ) : ℝ))) *
        cosOscEvol ω a ((n : ℤ) + (M : ℤ)) (n : ℤ) := by
    rw [cosOscEvol_eq, ← Real.exp_add]
    congr 1
    simp only [one_mul, Int.cast_add, Int.cast_natCast]
    ring
  have hrhs : K * Real.exp (α * (1 * (M : ℝ))) * Real.exp (θ * (n : ℝ)) =
      K * Real.exp (α * ((((n : ℤ) + (M : ℤ) : ℤ) : ℝ) - ((n : ℤ) : ℝ))) *
        Real.exp (θ * |((n : ℤ) : ℝ)|) := by
    simp only [one_mul, Int.cast_add, Int.cast_natCast, add_sub_cancel_left, Nat.abs_cast]
  simpa only [hlhs, hrhs] using hnm

/-- Sharp backward exponential rate upper bound: a `γ`-weighted backward estimate on
`cosOscEvol ω a` forces `β ≤ -ω - γ - a`. -/
theorem beta_le_of_cosOsc_bwd {ω a γ K β ν : ℝ} (hK : 0 < K)
    (h : ∀ k n : ℤ, k ≤ n →
      Real.exp (-γ * ((k : ℝ) - (n : ℝ))) * cosOscEvol ω a k n ≤
        K * Real.exp (β * ((k : ℝ) - (n : ℝ))) * Real.exp (ν * |(n : ℝ)|)) :
    β ≤ -ω - γ - a := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < (β - (-ω - γ)) + |-a| := by
    rw [abs_neg]
    linarith [le_abs_self a]
  obtain ⟨m, hm_gt⟩ := exists_nat_linear_add_cos_gt hpos (Real.log K + |a|)
  have hm := h (-(m : ℤ)) 0 (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg m))
  have hlhs : Real.exp ((-ω - γ) * (-(m : ℝ)) + a * (-(m : ℝ)) * Real.cos (-(m : ℝ)) -
      a * Real.sin (-(m : ℝ))) =
      Real.exp (-γ * (((-(m : ℤ) : ℤ) : ℝ) - ((0 : ℤ) : ℝ))) *
        cosOscEvol ω a (-(m : ℤ)) 0 := by
    rw [cosOscEvol_eq, ← Real.exp_add]
    congr 1
    simp only [Int.cast_neg, Int.cast_natCast, Int.cast_zero, sub_zero, mul_zero,
      Real.cos_zero, Real.sin_zero, add_zero]
    ring
  have hrhs : K * Real.exp (β * (((-(m : ℤ) : ℤ) : ℝ) - ((0 : ℤ) : ℝ))) *
      Real.exp (ν * |((0 : ℤ) : ℝ)|) = Real.exp (Real.log K + β * (-(m : ℝ))) := by
    rw [Real.exp_add, Real.exp_log hK]
    simp only [Int.cast_neg, Int.cast_natCast, Int.cast_zero, sub_zero, abs_zero, mul_zero,
      Real.exp_zero, mul_one]
  have hlog := Real.exp_le_exp.mp (by simpa only [← hlhs, hrhs] using hm)
  rw [Real.cos_neg] at hlog
  have hsin : -|a| ≤ -a * Real.sin (-(m : ℝ)) := by
    have h1 : |a * Real.sin (-(m : ℝ))| ≤ |a| := by
      simpa only [abs_mul, mul_one] using
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (-(m : ℝ))) (abs_nonneg a)
    linarith [(abs_le.mp h1).2]
  linarith

/-- Sharp backward nonuniform error lower bound: a `γ`-weighted backward estimate on
`cosOscEvol ω a` forces `2 * a ≤ ν`. -/
theorem two_mul_le_nu_of_cosOsc_bwd {ω a γ K β ν : ℝ} (hK : 0 < K)
    (h : ∀ k n : ℤ, k ≤ n →
      Real.exp (-γ * ((k : ℝ) - (n : ℝ))) * cosOscEvol ω a k n ≤
        K * Real.exp (β * ((k : ℝ) - (n : ℝ))) * Real.exp (ν * |(n : ℝ)|)) :
    2 * a ≤ ν := by
  have hν_nn : 0 ≤ ν := by
    refine nonneg_of_one_le_mul_exp hK fun m => ?_
    have hm := h m m le_rfl
    simpa only [sub_self, mul_zero, Real.exp_zero, cosOscEvol_self, mul_one,
      Int.cast_natCast, Nat.abs_cast] using hm
  refine two_mul_le_of_cosOsc_diff (ω := ω) (a := a) (γ := γ) (K := K) (c := β) (r := ν)
    (s := -1) (Or.inr rfl) hK ?_ hν_nn
  intro n M _
  have hnm := h ((n : ℤ) - (M : ℤ)) (n : ℤ) (sub_le_self _ (Int.natCast_nonneg M))
  have hlhs : Real.exp ((-ω - γ) * (-1 * (M : ℝ)) +
      a * ((n : ℝ) + -1 * (M : ℝ)) * Real.cos ((n : ℝ) + -1 * (M : ℝ)) -
      a * (n : ℝ) * Real.cos (n : ℝ) -
      a * Real.sin ((n : ℝ) + -1 * (M : ℝ)) + a * Real.sin (n : ℝ)) =
      Real.exp (-γ * ((((n : ℤ) - (M : ℤ) : ℤ) : ℝ) - ((n : ℤ) : ℝ))) *
        cosOscEvol ω a ((n : ℤ) - (M : ℤ)) (n : ℤ) := by
    rw [cosOscEvol_eq, ← Real.exp_add]
    congr 1
    simp only [neg_one_mul, ← sub_eq_add_neg, Int.cast_sub, Int.cast_natCast]
    ring
  have hrhs : K * Real.exp (β * (-1 * (M : ℝ))) * Real.exp (ν * (n : ℝ)) =
      K * Real.exp (β * ((((n : ℤ) - (M : ℤ) : ℤ) : ℝ) - ((n : ℤ) : ℝ))) *
        Real.exp (ν * |((n : ℤ) : ℝ)|) := by
    simp only [neg_one_mul, Int.cast_sub, Int.cast_natCast, sub_sub_cancel_left, Nat.abs_cast]
  simpa only [hlhs, hrhs] using hnm

end Papers.arxiv_2501_04676
