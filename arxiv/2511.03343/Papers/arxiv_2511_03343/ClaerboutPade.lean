module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Walsken, Matthias Ehrhardt, Pavel
   Petrov, "A Spectral Split-Step Padé Method for Guided Wave Propagation", arXiv:2511.03343
   (v1), https://arxiv.org/abs/2511.03343. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2511_03343.HelmholtzPade

/-!
# Claerbout `[1/1]` Wide-Angle Padé Rational Approximant

Formalization of the Claerbout `[1/1]` wide-angle Padé rational approximant in partial-fraction
and sum forms (`paper.tex`, Section `\label{S2}`), establishing
pole-freeness, unitarity on the real axis, and $O(x^3)$ accuracy relative to
$\exp(\mathrm{i}\sigma(\sqrt{1+x}-1))$ as $x \to 0$.

## Main declarations

* **Coefficients and rational approximant**:
  - `Papers.«arxiv-2511.03343».pade11B` (`Papers.«arxiv-2511.03343».pade11B_def`),
    `Papers.«arxiv-2511.03343».pade11C` (`Papers.«arxiv-2511.03343».pade11C_def`),
    `Papers.«arxiv-2511.03343».pade11D0` (`Papers.«arxiv-2511.03343».pade11D0_def`),
    `Papers.«arxiv-2511.03343».pade11D1` (`Papers.«arxiv-2511.03343».pade11D1_def`):
    Claerbout `[1/1]` sum-form and partial-fraction coefficients parameterized by
    $\sigma \in \mathbb{R}$.
  - `Papers.«arxiv-2511.03343».pade11Rational` (`Papers.«arxiv-2511.03343».pade11Rational_def`,
    `Papers.«arxiv-2511.03343».pade11Rational_zero`): Claerbout `[1/1]` rational function in
    partial-fraction form.
* **Pole-freeness, algebraic representations, and unitarity**:
  - `Papers.«arxiv-2511.03343».pade11B_ne_zero`,
    `Papers.«arxiv-2511.03343».one_add_pade11B_mul_real_ne_zero_of_or`,
    `Papers.«arxiv-2511.03343».one_add_pade11B_mul_real_ne_zero`: nonvanishing of the denominator
    $1 + b_1(\sigma) x$ for real $x$ when $\sigma \ne 0$ or $x \ne -4$.
  - `Papers.«arxiv-2511.03343».pade11Rational_eq_sumForm`,
    `Papers.«arxiv-2511.03343».pade11Rational_eq_div`: equivalence with the rational sum form and
    quotient $(1 + \frac{1 + \mathrm{i}\sigma}{4} x) / (1 + \frac{1 - \mathrm{i}\sigma}{4} x)$.
  - `Papers.«arxiv-2511.03343».norm_pade11Rational_real_eq_one`,
    `Papers.«arxiv-2511.03343».norm_pade11Rational_real_eq_one_of_ne_zero`,
    `Papers.«arxiv-2511.03343».norm_pade11Rational_zero_real_eq_one`: unit-modulus property
    $\|R_{1,1}(x)\| = 1$ for real $x$.
* **Order-2 asymptotic accuracy**:
  - `Papers.«arxiv-2511.03343».exp_sqrt_sub_pade11Rational_isBigO`:
    $\exp(\mathrm{i}\sigma(\sqrt{1+x}-1)) - R_{1,1}(x) = O(x^3)$ as $x \to 0$.

## Source correspondence (`paper.tex`, `arXiv:2511.03343v1`)

* Section `\label{S2}` ("The Split-Step Padé Method"), Claerbout `[1/1]` wide-angle Padé
  approximant:
  - `Papers.«arxiv-2511.03343».pade11B`, `Papers.«arxiv-2511.03343».pade11C`,
    `Papers.«arxiv-2511.03343».pade11D0`, `Papers.«arxiv-2511.03343».pade11D1`,
    `Papers.«arxiv-2511.03343».pade11Rational`,
    `Papers.«arxiv-2511.03343».pade11Rational_eq_sumForm`,
    `Papers.«arxiv-2511.03343».pade11Rational_eq_div`,
    `Papers.«arxiv-2511.03343».norm_pade11Rational_real_eq_one`,
    `Papers.«arxiv-2511.03343».exp_sqrt_sub_pade11Rational_isBigO`.
-/

public section

namespace Papers.arxiv_2511_03343

open scoped Topology

/-! ### Claerbout `[1/1]` Wide-Angle Padé Approximant -/

/-- Denominator coefficient $b_1(\sigma) = (1 - \mathrm{i}\sigma) / 4$ of the Claerbout `[1/1]`
wide-angle Padé approximant. -/
noncomputable def pade11B (σ : ℝ) : ℂ :=
  (1 - Complex.I * σ) / 4

/-- Definitional equation for `pade11B`. -/
theorem pade11B_def (σ : ℝ) : pade11B σ = (1 - Complex.I * σ) / 4 := by
  rfl

/-- Numerator coefficient $c_1(\sigma) = \mathrm{i}\sigma / 2$ of the Claerbout `[1/1]`
wide-angle Padé sum form. -/
noncomputable def pade11C (σ : ℝ) : ℂ :=
  Complex.I * σ / 2

/-- Definitional equation for `pade11C`. -/
theorem pade11C_def (σ : ℝ) : pade11C σ = Complex.I * σ / 2 := by
  rfl

/-- Leading constant $d_0(\sigma) = 1 + c_1(\sigma) / b_1(\sigma)$ of the Claerbout `[1/1]`
partial-fraction expansion. -/
noncomputable def pade11D0 (σ : ℝ) : ℂ :=
  1 + pade11C σ / pade11B σ

/-- Definitional equation for `pade11D0`. -/
theorem pade11D0_def (σ : ℝ) : pade11D0 σ = 1 + pade11C σ / pade11B σ := by
  rfl

/-- Partial-fraction weight $d_1(\sigma) = -c_1(\sigma) / b_1(\sigma)$ of the Claerbout `[1/1]`
approximant. -/
noncomputable def pade11D1 (σ : ℝ) : ℂ :=
  -(pade11C σ / pade11B σ)

/-- Definitional equation for `pade11D1`. -/
theorem pade11D1_def (σ : ℝ) : pade11D1 σ = -(pade11C σ / pade11B σ) := by
  rfl

/-- Claerbout `[1/1]` wide-angle Padé rational approximant in partial-fraction form. -/
noncomputable def pade11Rational (σ : ℝ) (x : ℂ) : ℂ :=
  padePartialFracRational (pade11D0 σ) ![pade11B σ] ![pade11D1 σ] x

/-- Definitional equation for `pade11Rational`. -/
theorem pade11Rational_def (σ : ℝ) (x : ℂ) :
    pade11Rational σ x = padePartialFracRational (pade11D0 σ) ![pade11B σ] ![pade11D1 σ] x := by
  rfl

/-- Evaluation of `pade11Rational` at $x = 0$. -/
@[simp, grind =]
theorem pade11Rational_zero (σ : ℝ) : pade11Rational σ 0 = 1 := by
  simp [pade11Rational_def, pade11D0_def, pade11D1_def]

/-- Nonvanishing of the denominator coefficient `pade11B σ` for every real $\sigma$. -/
theorem pade11B_ne_zero (σ : ℝ) : pade11B σ ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [pade11B_def] at hre

/-- Nonvanishing of $1 + b_1(\sigma) x$ for real $x$ whenever $\sigma \ne 0$ or $x \ne -4$. -/
theorem one_add_pade11B_mul_real_ne_zero_of_or {σ x : ℝ} (h : σ ≠ 0 ∨ x ≠ -4) :
    1 + pade11B σ * (x : ℂ) ≠ 0 := by
  intro hzero
  have hre := congrArg Complex.re hzero
  have him := congrArg Complex.im hzero
  simp only [pade11B_def, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.div_ofNat_re,
    Complex.sub_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.div_ofNat_im,
    Complex.sub_im, Complex.zero_im, zero_mul, sub_zero, mul_zero] at hre him
  have hx : x = -4 := by linarith
  rcases h with hσ | hne
  · apply hσ
    nlinarith
  · exact hne hx

/-- Nonvanishing of $1 + b_1(\sigma) x$ for all real $x$ when $\sigma \ne 0$. -/
theorem one_add_pade11B_mul_real_ne_zero {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    1 + pade11B σ * (x : ℂ) ≠ 0 :=
  one_add_pade11B_mul_real_ne_zero_of_or (Or.inl hσ)

/-- Sum-form expression for `pade11Rational` away from the pole $1 + b_1(\sigma) x = 0$. -/
theorem pade11Rational_eq_sumForm (σ : ℝ) {x : ℂ} (hx : 1 + pade11B σ * x ≠ 0) :
    pade11Rational σ x = padeSumFormRational ![pade11C σ] ![pade11B σ] x := by
  have hsum := padeSumFormRational_eq_padePartialFracRational ![pade11C σ] ![pade11B σ] x
    (Fin.forall_fin_one.mpr (pade11B_ne_zero σ)) (Fin.forall_fin_one.mpr hx)
  rw [hsum, pade11Rational_def, pade11D0_def, pade11D1_def]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
  congr 1
  funext j
  fin_cases j
  rfl

/-- Quotient representation
$\bigl(1 + \frac{1 + \mathrm{i}\sigma}{4} x\bigr) /
\bigl(1 + \frac{1 - \mathrm{i}\sigma}{4} x\bigr)$
of the Claerbout `[1/1]` rational approximant away from its pole. -/
theorem pade11Rational_eq_div (σ : ℝ) {x : ℂ} (hx : 1 + pade11B σ * x ≠ 0) :
    pade11Rational σ x =
      (1 + ((1 + Complex.I * σ) / 4) * x) / (1 + ((1 - Complex.I * σ) / 4) * x) := by
  rw [pade11Rational_eq_sumForm σ hx, padeSumFormRational_def, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, pade11C_def, pade11B_def]
  rw [pade11B_def] at hx
  refine eq_div_of_mul_eq hx ?_
  rw [add_mul, one_mul, div_mul_cancel₀ _ hx]
  ring

/-- Unitarity of the Claerbout `[1/1]` approximant for real arguments $x \in \mathbb{R}$ whenever
$\sigma \ne 0$ or $x \ne -4$. -/
theorem norm_pade11Rational_real_eq_one {σ x : ℝ} (h : σ ≠ 0 ∨ x ≠ -4) :
    ‖pade11Rational σ (x : ℂ)‖ = 1 := by
  have hden : 1 + pade11B σ * (x : ℂ) ≠ 0 := one_add_pade11B_mul_real_ne_zero_of_or h
  rw [pade11Rational_eq_div σ hden]
  let w : ℂ := 1 + ((1 + Complex.I * σ) / 4) * (x : ℂ)
  have hden_eq : 1 + ((1 - Complex.I * σ) / 4) * (x : ℂ) = star w := by
    dsimp [w]
    simp only [map_add, map_one, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal,
      map_ofNat]
    ring
  rw [show 1 + ((1 + Complex.I * σ) / 4) * (x : ℂ) = w from rfl, hden_eq]
  have hstar_ne : star w ≠ 0 := by
    rw [← hden_eq]
    exact hden
  have hnorm_ne : ‖w‖ ≠ 0 := by
    rw [← norm_star]
    exact norm_ne_zero_iff.mpr hstar_ne
  rw [norm_div, norm_star, div_self hnorm_ne]

/-- Unitarity of `pade11Rational σ x` for all $x \in \mathbb{R}$ when $\sigma \ne 0$. -/
theorem norm_pade11Rational_real_eq_one_of_ne_zero {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    ‖pade11Rational σ (x : ℂ)‖ = 1 :=
  norm_pade11Rational_real_eq_one (Or.inl hσ)

/-- Unitarity of `pade11Rational 0 x` for all real $x \ne -4$. -/
theorem norm_pade11Rational_zero_real_eq_one {x : ℝ} (hx : x ≠ -4) :
    ‖pade11Rational 0 (x : ℂ)‖ = 1 :=
  norm_pade11Rational_real_eq_one (Or.inr hx)

private lemma sqrt_one_add_sub_poly_bound {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8)| ≤ 2 * |x| ^ 3 := by
  have h1x : 0 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have hpoly_pos : 23 / 32 ≤ 1 + x / 2 - x ^ 2 / 8 := by
    have hlow : -(1 / 2 : ℝ) ≤ x := (abs_le.mp hx).1
    have hsq : x ^ 2 ≤ 1 / 4 := by
      calc
        x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        _ ≤ (1 / 2) ^ 2 := by gcongr
        _ = 1 / 4 := by norm_num
    linarith
  have hden_pos : 23 / 32 ≤ Real.sqrt (1 + x) + (1 + x / 2 - x ^ 2 / 8) := by
    linarith [Real.sqrt_nonneg (1 + x)]
  have hprod :
      (Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8)) *
        (Real.sqrt (1 + x) + (1 + x / 2 - x ^ 2 / 8)) = x ^ 3 / 8 - x ^ 4 / 64 := by
    calc
      (Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8)) *
          (Real.sqrt (1 + x) + (1 + x / 2 - x ^ 2 / 8))
          = (Real.sqrt (1 + x)) ^ 2 - (1 + x / 2 - x ^ 2 / 8) ^ 2 := by ring
      _ = (1 + x) - (1 + x / 2 - x ^ 2 / 8) ^ 2 := by rw [Real.sq_sqrt h1x]
      _ = x ^ 3 / 8 - x ^ 4 / 64 := by ring
  have hnum : |x ^ 3 / 8 - x ^ 4 / 64| ≤ |x| ^ 3 := by
    calc
      |x ^ 3 / 8 - x ^ 4 / 64| ≤ |x ^ 3 / 8| + |x ^ 4 / 64| := abs_sub _ _
      _ = |x| ^ 3 / 8 + |x| ^ 4 / 64 := by simp [abs_div, abs_pow]
      _ ≤ |x| ^ 3 / 8 + (1 / 2 * |x| ^ 3) / 64 := by
        gcongr
        calc
          |x| ^ 4 = |x| * |x| ^ 3 := by ring
          _ ≤ 1 / 2 * |x| ^ 3 := by gcongr
      _ ≤ |x| ^ 3 := by linarith [pow_nonneg (abs_nonneg x) 3]
  have hden_ne : Real.sqrt (1 + x) + (1 + x / 2 - x ^ 2 / 8) ≠ 0 := by linarith
  have hr_eq : Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8) =
      (x ^ 3 / 8 - x ^ 4 / 64) / (Real.sqrt (1 + x) + (1 + x / 2 - x ^ 2 / 8)) :=
    eq_div_of_mul_eq hden_ne hprod
  have hden_pos' : 0 < Real.sqrt (1 + x) + (1 + x / 2 - x ^ 2 / 8) := by linarith
  rw [hr_eq, abs_div, abs_of_pos hden_pos']
  calc
    |x ^ 3 / 8 - x ^ 4 / 64| / (Real.sqrt (1 + x) + (1 + x / 2 - x ^ 2 / 8))
        ≤ |x| ^ 3 / (23 / 32) := div_le_div₀ (by positivity) hnum (by norm_num) hden_pos
    _ ≤ 2 * |x| ^ 3 := by linarith [pow_nonneg (abs_nonneg x) 3]

private lemma sqrt_one_add_sub_one_bound {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.sqrt (1 + x) - 1| ≤ |x| := by
  have h1x : 0 ≤ 1 + x := by linarith [(abs_le.mp hx).1]
  have hden_ge : (1 : ℝ) ≤ Real.sqrt (1 + x) + 1 := by linarith [Real.sqrt_nonneg (1 + x)]
  have hprod : (Real.sqrt (1 + x) - 1) * (Real.sqrt (1 + x) + 1) = x := by
    calc
      (Real.sqrt (1 + x) - 1) * (Real.sqrt (1 + x) + 1)
          = (Real.sqrt (1 + x)) ^ 2 - 1 := by ring
      _ = (1 + x) - 1 := by rw [Real.sq_sqrt h1x]
      _ = x := by ring
  have hden_ne : Real.sqrt (1 + x) + 1 ≠ 0 := by linarith
  have hs_eq : Real.sqrt (1 + x) - 1 = x / (Real.sqrt (1 + x) + 1) :=
    eq_div_of_mul_eq hden_ne hprod
  have hden_pos' : 0 < Real.sqrt (1 + x) + 1 := by linarith
  rw [hs_eq, abs_div, abs_of_pos hden_pos']
  exact div_le_self (abs_nonneg x) hden_ge

private lemma pade11_exp_sub_quad_bound {σ x : ℝ}
    (hz_norm : ‖Complex.I * σ * ((Real.sqrt (1 + x) - 1 : ℝ) : ℂ)‖ ≤ |σ| * |x|)
    (hz_le_one : ‖Complex.I * σ * ((Real.sqrt (1 + x) - 1 : ℝ) : ℂ)‖ ≤ 1) :
    let z : ℂ := Complex.I * σ * ((Real.sqrt (1 + x) - 1 : ℝ) : ℂ)
    ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ |σ| ^ 3 * |x| ^ 3 := by
  intro z
  have hb := Complex.exp_bound hz_le_one (n := 3) (by decide)
  have hsum : (∑ m ∈ Finset.range 3, z ^ m / m.factorial) = 1 + z + z ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  have hconst : ((Nat.succ 3 : ℝ) * (Nat.factorial 3 * (3 : ℕ) : ℝ)⁻¹) ≤ 1 := by
    norm_num [Nat.factorial]
  calc
    ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖
        ≤ ‖z‖ ^ 3 * ((Nat.succ 3 : ℝ) * (Nat.factorial 3 * (3 : ℕ) : ℝ)⁻¹) := hb
    _ ≤ ‖z‖ ^ 3 * 1 := by gcongr
    _ = ‖z‖ ^ 3 := mul_one _
    _ ≤ (|σ| * |x|) ^ 3 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 3
    _ = |σ| ^ 3 * |x| ^ 3 := by ring

private lemma pade11_quad_sub_approx_bound {σ x : ℝ} (hx_half : |x| ≤ 1 / 2)
    (hz_le_one : ‖Complex.I * σ * ((Real.sqrt (1 + x) - 1 : ℝ) : ℂ)‖ ≤ 1)
    (hz₀_le_one : ‖Complex.I * σ * ((x / 2 - x ^ 2 / 8 : ℝ) : ℂ)‖ ≤ 1) :
    let z : ℂ := Complex.I * σ * ((Real.sqrt (1 + x) - 1 : ℝ) : ℂ)
    let z₀ : ℂ := Complex.I * σ * ((x / 2 - x ^ 2 / 8 : ℝ) : ℂ)
    ‖(1 + z + z ^ 2 / 2) - (1 + z₀ + z₀ ^ 2 / 2)‖ ≤ 4 * |σ| * |x| ^ 3 := by
  intro z z₀
  let r : ℝ := (Real.sqrt (1 + x) - 1) - (x / 2 - x ^ 2 / 8)
  have hr_le : |r| ≤ 2 * |x| ^ 3 := by
    rw [show r = Real.sqrt (1 + x) - (1 + x / 2 - x ^ 2 / 8) by dsimp [r]; ring]
    exact sqrt_one_add_sub_poly_bound hx_half
  have hfac : (1 + z + z ^ 2 / 2) - (1 + z₀ + z₀ ^ 2 / 2) =
      (Complex.I * σ * (r : ℂ)) * (1 + (z + z₀) / 2) := by
    have hsub : z - z₀ = Complex.I * σ * (r : ℂ) := by
      dsimp [z, z₀, r]
      push_cast
      ring
    calc
      (1 + z + z ^ 2 / 2) - (1 + z₀ + z₀ ^ 2 / 2) = (z - z₀) * (1 + (z + z₀) / 2) := by ring
      _ = (Complex.I * σ * (r : ℂ)) * (1 + (z + z₀) / 2) := by rw [hsub]
  have hmid : ‖1 + (z + z₀) / 2‖ ≤ 2 := by
    calc
      ‖1 + (z + z₀) / 2‖ ≤ ‖(1 : ℂ)‖ + ‖(z + z₀) / 2‖ := norm_add_le _ _
      _ ≤ 1 + (‖z‖ + ‖z₀‖) / 2 := by
        simp only [norm_one, norm_div, Complex.norm_ofNat]
        gcongr
        exact norm_add_le z z₀
      _ ≤ 1 + (1 + 1) / 2 := by gcongr
      _ = 2 := by norm_num
  rw [hfac, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    |σ| * |r| * ‖1 + (z + z₀) / 2‖ ≤ |σ| * (2 * |x| ^ 3) * 2 := by gcongr
    _ = 4 * |σ| * |x| ^ 3 := by ring

private lemma pade11_approx_sub_q_bound {σ x : ℝ} (hx_half : |x| ≤ 1 / 2) :
    let z₀ : ℂ := Complex.I * σ * ((x / 2 - x ^ 2 / 8 : ℝ) : ℂ)
    let q : ℂ := 1 + pade11C σ * (x : ℂ) - pade11B σ * pade11C σ * (x : ℂ) ^ 2
    ‖(1 + z₀ + z₀ ^ 2 / 2) - q‖ ≤ σ ^ 2 * |x| ^ 3 := by
  intro z₀ q
  have halg : (1 + z₀ + z₀ ^ 2 / 2) - q =
      ((σ : ℂ) ^ 2 / 16) * (x : ℂ) ^ 3 - ((σ : ℂ) ^ 2 / 128) * (x : ℂ) ^ 4 := by
    dsimp [z₀, q, pade11B, pade11C]
    push_cast
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      1 + Complex.I * σ * ((x : ℂ) / 2 - (x : ℂ) ^ 2 / 8) +
          (Complex.I * σ * ((x : ℂ) / 2 - (x : ℂ) ^ 2 / 8)) ^ 2 / 2 -
          (1 + Complex.I * σ / 2 * (x : ℂ) -
            (1 - Complex.I * σ) / 4 * (Complex.I * σ / 2) * (x : ℂ) ^ 2)
          = Complex.I ^ 2 * (σ : ℂ) ^ 2 *
              ((x : ℂ) ^ 2 / 8 - (x : ℂ) ^ 3 / 16 + (x : ℂ) ^ 4 / 128) +
              (σ : ℂ) ^ 2 * (Complex.I ^ 2) * (-(x : ℂ) ^ 2 / 8) := by
        ring
      _ = ((σ : ℂ) ^ 2 / 16) * (x : ℂ) ^ 3 - ((σ : ℂ) ^ 2 / 128) * (x : ℂ) ^ 4 := by
        rw [hI]; ring
  rw [halg]
  calc
    ‖((σ : ℂ) ^ 2 / 16) * (x : ℂ) ^ 3 - ((σ : ℂ) ^ 2 / 128) * (x : ℂ) ^ 4‖
        ≤ ‖((σ : ℂ) ^ 2 / 16) * (x : ℂ) ^ 3‖ + ‖((σ : ℂ) ^ 2 / 128) * (x : ℂ) ^ 4‖ :=
          norm_sub_le _ _
    _ = σ ^ 2 / 16 * |x| ^ 3 + σ ^ 2 / 128 * |x| ^ 4 := by
      simp [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ σ ^ 2 / 16 * |x| ^ 3 + σ ^ 2 / 128 * (1 / 2 * |x| ^ 3) := by
      gcongr
      calc
        |x| ^ 4 = |x| * |x| ^ 3 := by ring
        _ ≤ 1 / 2 * |x| ^ 3 := by gcongr
    _ = (1 / 16 + 1 / 256) * (σ ^ 2 * |x| ^ 3) := by ring
    _ ≤ 1 * (σ ^ 2 * |x| ^ 3) := by gcongr; norm_num
    _ = σ ^ 2 * |x| ^ 3 := one_mul _

private lemma pade11_q_sub_rational_bound {σ x : ℝ} (hx_half : |x| ≤ 1 / 2) :
    let q : ℂ := 1 + pade11C σ * (x : ℂ) - pade11B σ * pade11C σ * (x : ℂ) ^ 2
    ‖q - pade11Rational σ (x : ℂ)‖ ≤ 2 * ‖pade11C σ‖ * ‖pade11B σ‖ ^ 2 * |x| ^ 3 := by
  intro q
  have hden_norm : (1 / 2 : ℝ) ≤ ‖1 + pade11B σ * (x : ℂ)‖ := by
    have hre : (1 / 2 : ℝ) ≤ (1 + pade11B σ * (x : ℂ)).re := by
      simp only [pade11B_def, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.div_ofNat_re,
        Complex.sub_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, mul_zero, Complex.div_ofNat_im, Complex.sub_im]
      linarith [(abs_le.mp hx_half).1]
    exact hre.trans (Complex.re_le_norm _)
  have hden_ne : 1 + pade11B σ * (x : ℂ) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hden_norm)
  have hmul : (q - pade11Rational σ (x : ℂ)) * (1 + pade11B σ * (x : ℂ)) =
      -(pade11C σ * (pade11B σ) ^ 2 * (x : ℂ) ^ 3) := by
    rw [sub_mul, pade11Rational_eq_sumForm σ hden_ne, padeSumFormRational_def]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hden_ne]
    dsimp [q]
    ring
  have halg : q - pade11Rational σ (x : ℂ) =
      -(pade11C σ * (pade11B σ) ^ 2 * (x : ℂ) ^ 3) / (1 + pade11B σ * (x : ℂ)) :=
    eq_div_of_mul_eq hden_ne hmul
  rw [halg, norm_div, norm_neg, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_eq_abs]
  calc
    ‖pade11C σ‖ * ‖pade11B σ‖ ^ 2 * |x| ^ 3 / ‖1 + pade11B σ * (x : ℂ)‖
        ≤ ‖pade11C σ‖ * ‖pade11B σ‖ ^ 2 * |x| ^ 3 / (1 / 2) := by
      gcongr
    _ = 2 * ‖pade11C σ‖ * ‖pade11B σ‖ ^ 2 * |x| ^ 3 := by ring

/-- Order-2 Padé accuracy of the Claerbout `[1/1]` rational approximant:
$\exp\bigl(\mathrm{i}\sigma(\sqrt{1+x} - 1)\bigr) - R_{1,1}(x) = O(x^3)$ as $x \to 0$. -/
theorem exp_sqrt_sub_pade11Rational_isBigO (σ : ℝ) :
    (fun x : ℝ ↦
      Complex.exp (Complex.I * σ * (Real.sqrt (1 + x) - 1)) - pade11Rational σ x) =O[nhds 0]
      (fun x : ℝ ↦ x ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  let C : ℝ := |σ| ^ 3 + 4 * |σ| + σ ^ 2 + 2 * ‖pade11C σ‖ * ‖pade11B σ‖ ^ 2
  refine ⟨C, ?_⟩
  let δ : ℝ := min (1 / 2) (1 / (|σ| + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with x hx_ball
  have hx_lt : |x| < δ := by
    simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hx_ball
  have hx_half : |x| ≤ 1 / 2 := (hx_lt.le).trans (min_le_left _ _)
  have hx_sig : |x| * (|σ| + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp ((hx_lt.le).trans (min_le_right _ _))
  let s : ℝ := Real.sqrt (1 + x) - 1
  let u : ℝ := x / 2 - x ^ 2 / 8
  let z : ℂ := Complex.I * σ * (s : ℂ)
  let z₀ : ℂ := Complex.I * σ * (u : ℂ)
  let q : ℂ := 1 + pade11C σ * (x : ℂ) - pade11B σ * pade11C σ * (x : ℂ) ^ 2
  have hu_le : |u| ≤ |x| := by
    calc
      |x / 2 - x ^ 2 / 8| ≤ |x / 2| + |x ^ 2 / 8| := abs_sub _ _
      _ = |x| / 2 + |x| * |x| / 8 := by simp [abs_div, sq]
      _ ≤ |x| / 2 + (1 / 2) * |x| / 8 := by gcongr
      _ ≤ |x| := by linarith [abs_nonneg x]
  have hz_norm : ‖z‖ ≤ |σ| * |x| := by
    dsimp [z]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (sqrt_one_add_sub_one_bound hx_half) (abs_nonneg σ)
  have hz₀_norm : ‖z₀‖ ≤ |σ| * |x| := by
    dsimp [z₀]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hu_le (abs_nonneg σ)
  have hσ_le : |σ| ≤ |σ| + 1 := by linarith
  have hz_le_one : ‖z‖ ≤ 1 :=
    hz_norm.trans ((mul_le_mul_of_nonneg_right hσ_le (abs_nonneg x)).trans
      (by rw [mul_comm]; exact hx_sig))
  have hz₀_le_one : ‖z₀‖ ≤ 1 :=
    hz₀_norm.trans ((mul_le_mul_of_nonneg_right hσ_le (abs_nonneg x)).trans
      (by rw [mul_comm]; exact hx_sig))
  have h1 := pade11_exp_sub_quad_bound hz_norm hz_le_one
  have h2 := pade11_quad_sub_approx_bound hx_half hz_le_one hz₀_le_one
  have h3 := pade11_approx_sub_q_bound (σ := σ) hx_half
  have h4 := pade11_q_sub_rational_bound (σ := σ) hx_half
  have hnorm_x3 : ‖x ^ 3‖ = |x| ^ 3 := by rw [Real.norm_eq_abs, abs_pow]
  have hz_eq : Complex.I * (σ : ℂ) * ((Real.sqrt (1 + x) : ℂ) - 1) = z := by
    dsimp [z, s]; push_cast; rfl
  rw [hnorm_x3, hz_eq]
  calc
    ‖Complex.exp z - pade11Rational σ (x : ℂ)‖
        = ‖(Complex.exp z - (1 + z + z ^ 2 / 2)) + ((1 + z + z ^ 2 / 2) - (1 + z₀ + z₀ ^ 2 / 2)) +
            ((1 + z₀ + z₀ ^ 2 / 2) - q) + (q - pade11Rational σ (x : ℂ))‖ := by
          congr 1; ring
    _ ≤ ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ + ‖(1 + z + z ^ 2 / 2) - (1 + z₀ + z₀ ^ 2 / 2)‖ +
          ‖(1 + z₀ + z₀ ^ 2 / 2) - q‖ + ‖q - pade11Rational σ (x : ℂ)‖ := by
          grw [norm_add_le, norm_add_le, norm_add_le]
    _ ≤ |σ| ^ 3 * |x| ^ 3 + 4 * |σ| * |x| ^ 3 + σ ^ 2 * |x| ^ 3 +
          2 * ‖pade11C σ‖ * ‖pade11B σ‖ ^ 2 * |x| ^ 3 := by gcongr
    _ = C * |x| ^ 3 := by dsimp [C]; ring

end Papers.arxiv_2511_03343
