module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Inês Aniceto,
   Panayotis G. Kevrekidis, "Borel-Padé exponential asymptotics for the discrete nonlinear
   Schrödinger model with next-to-nearest neighbour interactions", arXiv:2506.21120 (v1),
   https://arxiv.org/abs/2506.21120v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21120.PrefactorAsymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted Hyperbolic Identities and Taylor Error Bounds Near `z_s`

This module formalizes exact shifted hyperbolic representations of `U₁(z_s + Δ)` and
`(U₂ - 6π i U₁)(z_s + Δ)` around the upper singularity `z_s = i β π / 2`, along with Taylor
remainder and lower bounds for `sinh` and `cosh` used in local Laurent asymptotics.

## Main declarations

- `prefactorU1C_at_singularity_add`, `prefactorCombo_at_singularity_add`: exact shifted
  hyperbolic representations of `U₁(z_s + Δ)` and `(U₂ - 6π i U₁)(z_s + Δ)`.
- `norm_sinh_sub_self_le`, `norm_cosh_sub_quad_le`, `norm_cosh_sub_quartic_le`,
  `norm_sinh_sub_quintic_le`, `sinh_lower_of_norm_le_half`, `eventually_norm_div_le_half`,
  `norm_sinh_le_two_mul`: quantitative Taylor remainder bounds and lower bounds near `0`.

## Source correspondence

- `Main_ArXiv.tex`, Section 3.1 (`\eqref{e:Uasymp}`–line 331,
  lines 311–331).
-/

namespace Papers.arxiv_2506_21120

open Filter Topology

public section

private lemma cosh_I_mul_pi_div_two_add (δ : ℂ) :
    Complex.cosh ((Real.pi : ℂ) * Complex.I / 2 + δ) = Complex.I * Complex.sinh δ := by
  have harg : (Real.pi : ℂ) * Complex.I / 2 + δ = δ + Complex.I * (Real.pi : ℂ) / 2 := by ring
  rw [harg, Complex.cosh_add_I_mul_pi_div_two]

private lemma sinh_I_mul_pi_div_two_add (δ : ℂ) :
    Complex.sinh ((Real.pi : ℂ) * Complex.I / 2 + δ) = Complex.I * Complex.cosh δ := by
  have hch : Complex.cosh ((Real.pi : ℂ) * Complex.I / 2) = 0 := by
    rw [show (Real.pi : ℂ) * Complex.I / 2 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hsh : Complex.sinh ((Real.pi : ℂ) * Complex.I / 2) = Complex.I := by
    rw [show (Real.pi : ℂ) * Complex.I / 2 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one, one_mul]
  rw [Complex.sinh_add, hch, hsh]
  ring

private lemma cosh_I_mul_pi_add (w : ℂ) :
    Complex.cosh ((Real.pi : ℂ) * Complex.I + w) = -Complex.cosh w := by
  have hch : Complex.cosh ((Real.pi : ℂ) * Complex.I) = -1 := by
    rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi, Complex.ofReal_neg,
      Complex.ofReal_one]
  have hsh : Complex.sinh ((Real.pi : ℂ) * Complex.I) = 0 := by
    rw [Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi, Complex.ofReal_zero, zero_mul]
  rw [Complex.cosh_add, hch, hsh]
  ring

theorem prefactorU1C_at_singularity_add {μ : ℝ} (hμ : -1 / 4 < μ) (Δ : ℂ) :
    prefactorU1C μ (singularityPoint μ 0 true 0 + Δ) =
      -(Complex.I * Complex.cosh (Δ / (beta μ : ℂ))) /
        (2 * (Complex.sinh (Δ / (beta μ : ℂ))) ^ 2) := by
  have hb : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  have harg : (singularityPoint μ 0 true 0 + Δ) / (beta μ : ℂ) =
      (Real.pi : ℂ) * Complex.I / 2 + Δ / (beta μ : ℂ) := by
    simp only [singularityPoint_def, Complex.ofReal_zero, zero_add, ↓reduceIte, one_mul,
      Int.cast_zero, zero_mul, add_zero]
    field_simp
  rw [prefactorU1C_def, harg, Complex.tanh_eq_sinh_div_cosh, Complex.sech_def,
    cosh_I_mul_pi_div_two_add, sinh_I_mul_pi_div_two_add]
  by_cases hs : Complex.sinh (Δ / (beta μ : ℂ)) = 0
  · simp [hs]
  · have hI_sh : Complex.I * Complex.sinh (Δ / (beta μ : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero hs
    field_simp
    rw [Complex.I_sq]
    ring

theorem prefactorCombo_at_singularity_add {μ : ℝ} (hμ : -1 / 4 < μ) (Δ : ℂ) :
    let δ := Δ / (beta μ : ℂ)
    prefactorU2C μ (singularityPoint μ 0 true 0 + Δ) -
        6 * (Real.pi : ℂ) * Complex.I * prefactorU1C μ (singularityPoint μ 0 true 0 + Δ) =
      -Complex.I * (6 * δ * Complex.cosh δ - (Complex.cosh (2 * δ) + 5) * Complex.sinh δ) /
        (Complex.sinh δ) ^ 2 := by
  intro δ
  have hb : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  have harg : (singularityPoint μ 0 true 0 + Δ) / (beta μ : ℂ) =
      (Real.pi : ℂ) * Complex.I / 2 + δ := by
    simp only [singularityPoint_def, Complex.ofReal_zero, zero_add, ↓reduceIte, one_mul,
      Int.cast_zero, zero_mul, add_zero, δ]
    field_simp
  have h2arg : 2 * ((Real.pi : ℂ) * Complex.I / 2 + δ) = (Real.pi : ℂ) * Complex.I + 2 * δ := by
    ring
  rw [prefactorU1C_at_singularity_add hμ]
  change prefactorU2C μ (singularityPoint μ 0 true 0 + Δ) -
      6 * (Real.pi : ℂ) * Complex.I * (-(Complex.I * Complex.cosh δ) / (2 * (Complex.sinh δ) ^ 2)) =
    -Complex.I * (6 * δ * Complex.cosh δ - (Complex.cosh (2 * δ) + 5) * Complex.sinh δ) /
      (Complex.sinh δ) ^ 2
  rw [prefactorU2C_def]
  rw [harg, h2arg, Complex.tanh_eq_sinh_div_cosh, Complex.sech_def, cosh_I_mul_pi_div_two_add,
    sinh_I_mul_pi_div_two_add, cosh_I_mul_pi_add]
  by_cases hs : Complex.sinh δ = 0
  · simp [hs]
  · have hI_sh : Complex.I * Complex.sinh δ ≠ 0 := mul_ne_zero Complex.I_ne_zero hs
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
    field_simp
    rw [hI3, Complex.I_sq]
    ring

private lemma norm_exp_pair_bound (n : ℕ) (hn : 0 < n) {δ : ℂ} (hδ : ‖δ‖ ≤ 1) :
    (1 / 2 : ℝ) * ‖(Complex.exp δ - ∑ m ∈ Finset.range n, δ ^ m / (m.factorial : ℂ)) +
        (Complex.exp (-δ) - ∑ m ∈ Finset.range n, (-δ) ^ m / (m.factorial : ℂ))‖ ≤
      ‖δ‖ ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) ∧
    (1 / 2 : ℝ) * ‖(Complex.exp δ - ∑ m ∈ Finset.range n, δ ^ m / (m.factorial : ℂ)) -
        (Complex.exp (-δ) - ∑ m ∈ Finset.range n, (-δ) ^ m / (m.factorial : ℂ))‖ ≤
      ‖δ‖ ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) := by
  have hb1 := Complex.exp_bound hδ (n := n) hn
  have hb2 := Complex.exp_bound (x := -δ) (by simpa using hδ) (n := n) hn
  have hb2' : ‖Complex.exp (-δ) - ∑ m ∈ Finset.range n, (-δ) ^ m / (m.factorial : ℂ)‖ ≤
      ‖δ‖ ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) := by
    simpa [div_eq_mul_inv, Nat.cast_succ] using hb2
  have hb1' : ‖Complex.exp δ - ∑ m ∈ Finset.range n, δ ^ m / (m.factorial : ℂ)‖ ≤
      ‖δ‖ ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) := by
    simpa [div_eq_mul_inv, Nat.cast_succ] using hb1
  refine ⟨?_, ?_⟩
  · have htri := norm_add_le
      (Complex.exp δ - ∑ m ∈ Finset.range n, δ ^ m / (m.factorial : ℂ))
      (Complex.exp (-δ) - ∑ m ∈ Finset.range n, (-δ) ^ m / (m.factorial : ℂ))
    linarith
  · have htri := norm_sub_le
      (Complex.exp δ - ∑ m ∈ Finset.range n, δ ^ m / (m.factorial : ℂ))
      (Complex.exp (-δ) - ∑ m ∈ Finset.range n, (-δ) ^ m / (m.factorial : ℂ))
    linarith

private lemma sum_range_three (f : ℕ → ℂ) :
    ∑ m ∈ Finset.range 3, f m = f 0 + f 1 + f 2 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

private lemma sum_range_four (f : ℕ → ℂ) :
    ∑ m ∈ Finset.range 4, f m = f 0 + f 1 + f 2 + f 3 := by
  rw [Finset.sum_range_succ, sum_range_three]

private lemma sum_range_six (f : ℕ → ℂ) :
    ∑ m ∈ Finset.range 6, f m = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, sum_range_four]

private lemma sum_range_seven (f : ℕ → ℂ) :
    ∑ m ∈ Finset.range 7, f m = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [Finset.sum_range_succ, sum_range_six]

theorem norm_sinh_sub_self_le {δ : ℂ} (hδ : ‖δ‖ ≤ 1) :
    ‖Complex.sinh δ - δ‖ ≤ (2 / 9 : ℝ) * ‖δ‖ ^ 3 := by
  have hsplit : Complex.sinh δ - δ =
      (1 / 2 : ℂ) * ((Complex.exp δ - ∑ m ∈ Finset.range 3, δ ^ m / (m.factorial : ℂ)) -
        (Complex.exp (-δ) - ∑ m ∈ Finset.range 3, (-δ) ^ m / (m.factorial : ℂ))) := by
    rw [Complex.sinh, sum_range_three, sum_range_three]
    norm_num [Nat.factorial]
    ring
  rw [hsplit, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hb := (norm_exp_pair_bound 3 (by norm_num) hδ).2
  norm_num [Nat.factorial] at hb
  have hpow : 0 ≤ ‖δ‖ ^ 3 := by positivity
  linarith

theorem norm_cosh_sub_quad_le {δ : ℂ} (hδ : ‖δ‖ ≤ 1) :
    ‖Complex.cosh δ - (1 + δ ^ 2 / 2)‖ ≤ (1 / 16 : ℝ) * ‖δ‖ ^ 4 := by
  have hsplit : Complex.cosh δ - (1 + δ ^ 2 / 2) =
      (1 / 2 : ℂ) * ((Complex.exp δ - ∑ m ∈ Finset.range 4, δ ^ m / (m.factorial : ℂ)) +
        (Complex.exp (-δ) - ∑ m ∈ Finset.range 4, (-δ) ^ m / (m.factorial : ℂ))) := by
    rw [Complex.cosh, sum_range_four, sum_range_four]
    norm_num [Nat.factorial]
    ring
  rw [hsplit, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hb := (norm_exp_pair_bound 4 (by norm_num) hδ).1
  norm_num [Nat.factorial] at hb
  have hpow : 0 ≤ ‖δ‖ ^ 4 := by positivity
  linarith

theorem norm_cosh_sub_quartic_le {δ : ℂ} (hδ : ‖δ‖ ≤ 1) :
    ‖Complex.cosh δ - (1 + δ ^ 2 / 2 + δ ^ 4 / 24)‖ ≤ (1 / 500 : ℝ) * ‖δ‖ ^ 6 := by
  have hsplit : Complex.cosh δ - (1 + δ ^ 2 / 2 + δ ^ 4 / 24) =
      (1 / 2 : ℂ) * ((Complex.exp δ - ∑ m ∈ Finset.range 6, δ ^ m / (m.factorial : ℂ)) +
        (Complex.exp (-δ) - ∑ m ∈ Finset.range 6, (-δ) ^ m / (m.factorial : ℂ))) := by
    rw [Complex.cosh, sum_range_six, sum_range_six]
    norm_num [Nat.factorial]
    ring
  rw [hsplit, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hb := (norm_exp_pair_bound 6 (by norm_num) hδ).1
  norm_num [Nat.factorial] at hb
  have hpow : 0 ≤ ‖δ‖ ^ 6 := by positivity
  linarith

theorem norm_sinh_sub_quintic_le {δ : ℂ} (hδ : ‖δ‖ ≤ 1) :
    ‖Complex.sinh δ - (δ + δ ^ 3 / 6 + δ ^ 5 / 120)‖ ≤ (1 / 4000 : ℝ) * ‖δ‖ ^ 7 := by
  have hsplit : Complex.sinh δ - (δ + δ ^ 3 / 6 + δ ^ 5 / 120) =
      (1 / 2 : ℂ) * ((Complex.exp δ - ∑ m ∈ Finset.range 7, δ ^ m / (m.factorial : ℂ)) -
        (Complex.exp (-δ) - ∑ m ∈ Finset.range 7, (-δ) ^ m / (m.factorial : ℂ))) := by
    rw [Complex.sinh, sum_range_seven, sum_range_seven]
    norm_num [Nat.factorial]
    ring
  rw [hsplit, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hb := (norm_exp_pair_bound 7 (by norm_num) hδ).2
  norm_num [Nat.factorial] at hb
  have hpow : 0 ≤ ‖δ‖ ^ 7 := by positivity
  linarith

theorem sinh_lower_of_norm_le_half {δ : ℂ} (hδ : ‖δ‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) * ‖δ‖ ≤ ‖Complex.sinh δ‖ := by
  have hδ1 : ‖δ‖ ≤ 1 := by linarith
  have herr := norm_sinh_sub_self_le hδ1
  have htri : ‖δ‖ - ‖Complex.sinh δ‖ ≤ ‖Complex.sinh δ - δ‖ := by
    have := norm_sub_norm_le δ (Complex.sinh δ)
    rwa [norm_sub_rev] at this
  have hsq2 : ‖δ‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg δ]
  have hsq3 : ‖δ‖ ^ 3 ≤ (1 / 4 : ℝ) * ‖δ‖ := by nlinarith [norm_nonneg δ]
  have h29 : (2 / 9 : ℝ) * ‖δ‖ ^ 3 ≤ (1 / 18 : ℝ) * ‖δ‖ := by linarith
  have hnn : 0 ≤ ‖δ‖ := norm_nonneg δ
  linarith

theorem norm_sinh_le_two_mul {δ : ℂ} (hδ : ‖δ‖ ≤ 1) :
    ‖Complex.sinh δ‖ ≤ 2 * ‖δ‖ := by
  have htri : ‖Complex.sinh δ‖ ≤ ‖Complex.sinh δ - δ‖ + ‖δ‖ := by
    convert norm_add_le (Complex.sinh δ - δ) δ using 2
    ring
  have herr := norm_sinh_sub_self_le hδ
  have h31 : ‖δ‖ ^ 3 ≤ ‖δ‖ := pow_le_of_le_one (norm_nonneg δ) hδ (by decide)
  linarith [norm_nonneg δ]

theorem eventually_norm_div_le_half (b : ℂ) :
    ∀ᶠ Δ in nhds (0 : ℂ), ‖Δ / b‖ ≤ 1 / 2 := by
  have hcont : Continuous (fun Δ : ℂ ↦ ‖Δ / b‖) := (continuous_id.div_const b).norm
  have h0 : ‖(0 : ℂ) / b‖ < 1 / 2 := by simp
  filter_upwards [(hcont.tendsto 0).eventually (gt_mem_nhds h0)] with Δ hΔ
  exact hΔ.le

end

end Papers.arxiv_2506_21120
