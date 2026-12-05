module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Golovaty, Rostyslav Hryniv, Stanislav
   Lavrynenko, "Transmission resonances in scattering by $\delta'$-like combs", arXiv:2503.23837
   (v1), https://arxiv.org/abs/2503.23837, DOI: https://doi.org/10.1088/1751-8121/ade7da.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23837.Defs
public import Papers.arxiv_2503_23837.SmallComb
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chebyshev Representation and Complete Classification of Transmission Resonances

Formalization of Theorems 3 and 4 in Subsection 4.2 (`main.tex:567-683`) of `arXiv:2503.23837`
under standard Lean axioms:
- Theorem 3 (`\label{thm:Chebyshev}`, eqs. `(4.6)`–`(4.7)`): explicit Chebyshev-polynomial
  formulas for $1 / t_n(\theta, k)$, $r_n(\theta, k) / t_n(\theta, k)$, and $T_n(\theta, k)$.
- Theorem 4 (`\label{CosK}`, eq. `(4.11)`): complete classification of the $n - 1$ transmission
  resonances $k_j(\theta) \in (0, \pi)$ for $n \ge 2$ and $\theta \in (0, 1)$, proving global
  maximality ($T_n(\theta, k_j(\theta)) = 1$), strict monotonicity in $j$, and absence of other
  local maxima on $(0, \pi)$ (`resonanceSet_eq_image`), plus reflection symmetry
  $k_{n-j}(\theta) = \pi - k_j(\theta)$ (`resonanceFreq_pi_sub`) and limit
  $k_j(\theta) \to \pi / 2$ as $\theta \to 0^+$ (`resonanceFreq_tendsto_pi_div_two`).

## Source correspondence

- `main.tex`, Section 4 (`main.tex:467`, Subsection 4.2,
  `main.tex:567-683`).
-/

public section

namespace Papers.arxiv_2503_23837

open Complex Filter Topology Polynomial Polynomial.Chebyshev

/-! ### Theorem 3: Chebyshev polynomial representation of amplitudes and $T_n(\theta, k)$ -/

private lemma exp_add_sub_two_cos (n : ℕ) (k : ℝ) :
    Complex.exp (Complex.I * ((n : ℝ) + 1) * k) +
      Complex.exp (Complex.I * ((n : ℝ) - 1) * k) =
    2 * (Real.cos k : ℂ) * Complex.exp (Complex.I * (n : ℝ) * k) := by
  have h1 : Complex.I * ((n : ℝ) + 1) * k =
      Complex.I * (n : ℝ) * k + (k : ℂ) * Complex.I := by ring
  have h2 : Complex.I * ((n : ℝ) - 1) * k =
      Complex.I * (n : ℝ) * k + (-(k : ℂ)) * Complex.I := by ring
  have hexp_neg : Complex.exp ((-(k : ℂ)) * Complex.I) =
      Complex.cos k - Complex.sin k * Complex.I := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_add, Complex.exp_mul_I, hexp_neg]
  push_cast; ring

/-- Theorem 3 (`\label{thm:Chebyshev}`, eq. `(4.6)`): explicit formulas for $1 / t_n(\theta, k)$
and $r_n(\theta, k) / t_n(\theta, k)$ in terms of Chebyshev polynomials $U_{n-1}$ and $U_{n-2}$
of the second kind for all $n \ge 1$, $\theta \ne 0$, and $k \in \mathbb{R}$. -/
theorem thm3_chebyshev_amplitudes
    {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    invTransmissionAmp θ k n =
      (((1 + θ ^ 2) / (2 * θ) : ℝ) : ℂ) *
        (((U ℝ ((n : ℤ) - 1)).eval ((1 + θ ^ 2) / (2 * θ) * Real.cos k) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((n : ℝ) - 1) * k) -
      (((U ℝ ((n : ℤ) - 2)).eval ((1 + θ ^ 2) / (2 * θ) * Real.cos k) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (n : ℝ) * k) ∧
    reflOverTransAmp θ k n =
      (((1 - θ ^ 2) / (2 * θ) : ℝ) : ℂ) *
        (((U ℝ ((n : ℤ) - 1)).eval ((1 + θ ^ 2) / (2 * θ) * Real.cos k) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((n : ℝ) - 1) * k) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, sub_self, U_zero, Polynomial.eval_one, Complex.ofReal_one, mul_one,
      mul_zero, zero_mul, Complex.exp_zero]
    have hneg2 : ((1 : ℤ) - 2) = -1 := by norm_num
    rw [hneg2, U_neg_one, Polynomial.eval_zero, Complex.ofReal_zero, zero_mul, sub_zero]
    refine ⟨?_, ?_⟩
    · rw [invTransmissionAmp_def, combTransferMatrix_one, singleTransferMatrix_apply_11]
      push_cast; ring
    · rw [reflOverTransAmp_def, combTransferMatrix_one, singleTransferMatrix_apply_10]
      push_cast; simp [Complex.exp_zero]; ring
  | succ m hm ih =>
    rcases ih with ⟨iha, ihb⟩
    set c : ℝ := (1 + θ ^ 2) / (2 * θ)
    set s : ℝ := (1 - θ ^ 2) / (2 * θ)
    set α : ℝ := c * Real.cos k
    set u0 : ℂ := (((U ℝ (m : ℤ)).eval α : ℝ) : ℂ)
    set u1 : ℂ := (((U ℝ ((m : ℤ) - 1)).eval α : ℝ) : ℂ)
    set u2 : ℂ := (((U ℝ ((m : ℤ) - 2)).eval α : ℝ) : ℂ)
    have hcs : s ^ 2 = c ^ 2 - 1 := by dsimp [c, s]; field_simp [hθ]; ring
    have hcsC : (s : ℂ) ^ 2 = (c : ℂ) ^ 2 - 1 := by exact_mod_cast hcs
    have hrepr := combTransferMatrix_eq_scattering_repr hθ k m
    have hm00 : combTransferMatrix θ k m 0 0 = star (invTransmissionAmp θ k m) := by
      rw [hrepr, Matrix.of_apply, ← inv_transmissionAmp_eq θ k m, star_inv₀]
    have hm01 : combTransferMatrix θ k m 0 1 = -star (reflOverTransAmp θ k m) := by
      rw [hrepr, Matrix.of_apply, ← reflectionAmp_div_transmissionAmp hθ k m, star_div₀, neg_div]
    have hm10 : combTransferMatrix θ k m 1 0 = -reflOverTransAmp θ k m := by
      rw [reflOverTransAmp_def, neg_neg]
    have hm11 : combTransferMatrix θ k m 1 1 = invTransmissionAmp θ k m := rfl
    have hM11 : singleTransferMatrix θ ((m : ℝ) * k) 1 1 = (c : ℂ) := by
      rw [singleTransferMatrix_apply_11]; dsimp [c]; push_cast; ring
    have hM10 : singleTransferMatrix θ ((m : ℝ) * k) 1 0 =
        -(s : ℂ) * Complex.exp (2 * Complex.I * (m : ℝ) * k) := by
      rw [singleTransferMatrix_apply_10]; dsimp [s]; push_cast; ring
    have hstar_a : star (invTransmissionAmp θ k m) =
        (c : ℂ) * u1 * Complex.exp (-Complex.I * ((m : ℝ) - 1) * k) -
        u2 * Complex.exp (-Complex.I * (m : ℝ) * k) := by
      rw [iha]
      simp only [u1, u2, Complex.star_def, map_sub, map_mul, map_one, Complex.conj_ofReal,
        ← Complex.exp_conj, Complex.conj_I]
    have hstar_b : star (reflOverTransAmp θ k m) =
        (s : ℂ) * u1 * Complex.exp (-Complex.I * ((m : ℝ) - 1) * k) := by
      rw [ihb]
      simp only [u1, Complex.star_def, map_mul, map_sub, map_one, Complex.conj_ofReal,
        ← Complex.exp_conj, Complex.conj_I]
    have hrec : (U ℝ (m : ℤ)).eval α =
        2 * α * (U ℝ ((m : ℤ) - 1)).eval α - (U ℝ ((m : ℤ) - 2)).eval α := by
      rw [U_eq ℝ (m : ℤ)]; simp [α]
    have hrecC : u0 = 2 * (c : ℂ) * (Real.cos k : ℂ) * u1 - u2 := by
      have h1 : (U ℝ (m : ℤ)).eval α =
          2 * c * Real.cos k * (U ℝ ((m : ℤ) - 1)).eval α - (U ℝ ((m : ℤ) - 2)).eval α := by
        simpa [α, mul_assoc] using hrec
      have h1C := congr_arg (fun r : ℝ => (r : ℂ)) h1
      simpa [u0, u1, u2, mul_assoc] using h1C
    have hexp_p : Complex.exp (2 * Complex.I * (m : ℝ) * k) *
        Complex.exp (-Complex.I * ((m : ℝ) - 1) * k) =
        Complex.exp (Complex.I * ((m : ℝ) + 1) * k) := by rw [← Complex.exp_add]; congr 1; ring
    have hexp_0 : Complex.exp (2 * Complex.I * (m : ℝ) * k) *
        Complex.exp (-Complex.I * (m : ℝ) * k) =
        Complex.exp (Complex.I * (m : ℝ) * k) := by rw [← Complex.exp_add]; congr 1; ring
    have hexp_sum := exp_add_sub_two_cos m k
    have hcast1 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    have hcast2 : (((m + 1 : ℕ) : ℤ) - 2) = (m : ℤ) - 1 := by omega
    have hm1RC : (((m + 1 : ℕ) : ℝ) : ℂ) - 1 = ((m : ℝ) : ℂ) := by push_cast; ring
    have hm1C : (((m + 1 : ℕ) : ℝ) : ℂ) = (m : ℝ) + 1 := by push_cast; ring
    change invTransmissionAmp θ k m = (c : ℂ) * u1 * Complex.exp (Complex.I * ((m : ℝ) - 1) * k) -
      u2 * Complex.exp (Complex.I * (m : ℝ) * k) at iha
    change reflOverTransAmp θ k m =
      (s : ℂ) * u1 * Complex.exp (Complex.I * ((m : ℝ) - 1) * k) at ihb
    refine ⟨?_, ?_⟩
    · rw [hcast1, hcast2, hm1RC]
      change _ = (c : ℂ) * u0 * Complex.exp (Complex.I * (m : ℝ) * k) -
        u1 * Complex.exp (Complex.I * ((m + 1 : ℕ) : ℝ) * k)
      rw [invTransmissionAmp_def, combTransferMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two,
        hM10, hM11, hm01, hm11, hstar_b, iha, hrecC]
      have hLHS :
          -(s : ℂ) * Complex.exp (2 * Complex.I * (m : ℝ) * k) *
              -((s : ℂ) * u1 * Complex.exp (-Complex.I * ((m : ℝ) - 1) * k)) +
            (c : ℂ) * ((c : ℂ) * u1 * Complex.exp (Complex.I * ((m : ℝ) - 1) * k) -
              u2 * Complex.exp (Complex.I * (m : ℝ) * k)) =
          (s : ℂ) ^ 2 * u1 *
              (Complex.exp (2 * Complex.I * (m : ℝ) * k) *
                Complex.exp (-Complex.I * ((m : ℝ) - 1) * k)) +
            (c : ℂ) ^ 2 * u1 * Complex.exp (Complex.I * ((m : ℝ) - 1) * k) -
            (c : ℂ) * u2 * Complex.exp (Complex.I * (m : ℝ) * k) := by ring
      rw [hLHS, hexp_p, hcsC]
      have hRHS_exp : Complex.I * ((m + 1 : ℕ) : ℝ) * k = Complex.I * ((m : ℝ) + 1) * k := by
        rw [hm1C]
      rw [hRHS_exp]
      calc
        ((c : ℂ) ^ 2 - 1) * u1 * Complex.exp (Complex.I * ((m : ℝ) + 1) * k) +
            (c : ℂ) ^ 2 * u1 * Complex.exp (Complex.I * ((m : ℝ) - 1) * k) -
            (c : ℂ) * u2 * Complex.exp (Complex.I * (m : ℝ) * k)
          = (c : ℂ) ^ 2 * u1 *
              (Complex.exp (Complex.I * ((m : ℝ) + 1) * k) +
                Complex.exp (Complex.I * ((m : ℝ) - 1) * k)) -
            (c : ℂ) * u2 * Complex.exp (Complex.I * (m : ℝ) * k) -
            u1 * Complex.exp (Complex.I * ((m : ℝ) + 1) * k) := by ring
        _ = (c : ℂ) * (2 * (c : ℂ) * (Real.cos k : ℂ) * u1 - u2) *
              Complex.exp (Complex.I * (m : ℝ) * k) -
            u1 * Complex.exp (Complex.I * ((m : ℝ) + 1) * k) := by rw [hexp_sum]; ring
    · rw [hcast1, hm1RC]
      change _ = (s : ℂ) * u0 * Complex.exp (Complex.I * (m : ℝ) * k)
      rw [reflOverTransAmp_def, combTransferMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two,
        hM10, hM11, hm00, hm10, hstar_a, ihb, hrecC]
      calc
        -(-(s : ℂ) * Complex.exp (2 * Complex.I * (m : ℝ) * k) *
            ((c : ℂ) * u1 * Complex.exp (-Complex.I * ((m : ℝ) - 1) * k) -
              u2 * Complex.exp (-Complex.I * (m : ℝ) * k)) +
          (c : ℂ) * -((s : ℂ) * u1 * Complex.exp (Complex.I * ((m : ℝ) - 1) * k)))
          = (s : ℂ) * (c : ℂ) * u1 *
              (Complex.exp (2 * Complex.I * (m : ℝ) * k) *
                  Complex.exp (-Complex.I * ((m : ℝ) - 1) * k) +
                Complex.exp (Complex.I * ((m : ℝ) - 1) * k)) -
            (s : ℂ) * u2 *
              (Complex.exp (2 * Complex.I * (m : ℝ) * k) *
                Complex.exp (-Complex.I * (m : ℝ) * k)) := by
            ring
        _ = (s : ℂ) * (2 * (c : ℂ) * (Real.cos k : ℂ) * u1 - u2) *
              Complex.exp (Complex.I * (m : ℝ) * k) := by
            rw [hexp_p, hexp_0, hexp_sum]; ring

/-- Theorem 3 (`\label{thm:Chebyshev}`, eq. `(4.7)`): explicit formula for the transmission
probability $T_n(\theta, k)$ in terms of $U_{n-1}\bigl(\frac{1+\theta^2}{2\theta}\cos k\bigr)$. -/
theorem thm3_chebyshev_transmissionProb
    {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    transmissionProb θ k n =
      (1 + ((1 - θ ^ 2) ^ 2 / (4 * θ ^ 2)) *
        ((U ℝ ((n : ℤ) - 1)).eval ((1 + θ ^ 2) / (2 * θ) * Real.cos k)) ^ 2)⁻¹ := by
  rw [transmissionProb_eq_inv_one_add_normSq hθ k n, (thm3_chebyshev_amplitudes hθ k hn).2]
  simp only [Complex.normSq_mul, Complex.normSq_ofReal]
  have hexp : Complex.normSq (Complex.exp (Complex.I * ((n : ℝ) - 1) * k)) = 1 := by
    have : Complex.I * ((n : ℝ) - 1) * k = ((((n : ℝ) - 1) * k : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [hexp, mul_one]; congr 1; field_simp [hθ]; ring

/-! ### Theorem 4: Complete classification of transmission resonances -/

/-- The $j$-th transmission resonance frequency $k_j(\theta) \in (0, \pi)$ for an $n$-site
$\delta'_\theta$-comb (`main.tex`, eq. `(4.11)`):
$$\cos k_j(\theta) = \frac{2\theta}{\theta^2 + 1} \cos\frac{\pi j}{n}.$$ -/
@[expose] noncomputable def resonanceFreq (θ : ℝ) (n j : ℕ) : ℝ :=
  Real.arccos ((2 * θ / (θ ^ 2 + 1)) * Real.cos (Real.pi * (j : ℝ) / (n : ℝ)))

theorem resonanceFreq_def (θ : ℝ) (n j : ℕ) :
    resonanceFreq θ n j =
      Real.arccos ((2 * θ / (θ ^ 2 + 1)) * Real.cos (Real.pi * (j : ℝ) / (n : ℝ))) :=
  rfl

private lemma two_mul_div_sq_add_one_pos {θ : ℝ} (hθ0 : 0 < θ) :
    0 < 2 * θ / (θ ^ 2 + 1) := by positivity

private lemma two_mul_div_sq_add_one_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    2 * θ / (θ ^ 2 + 1) < 1 := by
  rw [div_lt_one (by positivity)]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hθ1))]

private lemma eval_U_cos_pi_mul_div_eq_zero {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) :
    (U ℝ ((n : ℤ) - 1)).eval (Real.cos (Real.pi * (j : ℝ) / (n : ℝ))) = 0 := by
  have hn2 : 2 ≤ n := by omega
  have hcast : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  rw [hcast]
  have hsin_pos : 0 < Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have hjlt : (j : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : j < n)
    nlinarith [Real.pi_pos]
  have hU := U_real_cos (n := ((n - 1 : ℕ) : ℤ)) (θ := Real.pi * (j : ℝ) / (n : ℝ))
  have harg : ((((n - 1 : ℕ) : ℤ) : ℝ) + 1) * (Real.pi * (j : ℝ) / (n : ℝ)) =
      (j : ℝ) * Real.pi := by
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hsub : (((n - 1 : ℕ) : ℤ) : ℝ) = (n : ℝ) - 1 := by
      exact_mod_cast (Nat.cast_sub (by omega : 1 ≤ n))
    rw [hsub]; field_simp [hn_ne]; ring
  have hprod : (U ℝ ((n - 1 : ℕ) : ℤ)).eval (Real.cos (Real.pi * (j : ℝ) / (n : ℝ))) *
      Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) = 0 := by
    rw [hU, harg, Real.sin_nat_mul_pi]
  exact (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hsin_pos)

private lemma second_deriv_neg_not_isLocalMin {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {k d : ℝ} (hmin : IsLocalMin g k) (hd1 : HasDerivAt g 0 k)
    (hd2 : HasDerivAt (deriv g) d k) (hdneg : d < 0) : False := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd2
  have hev1 : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      t⁻¹ • (deriv g (k + t) - deriv g k) < 0 :=
    Filter.Tendsto.eventually_lt hd2 tendsto_const_nhds hdneg
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1
  obtain ⟨δ₁, hδ₁, h1⟩ := hev1
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
  obtain ⟨δ₂, hδ₂, h2⟩ := hmin
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set h := δ / 2
  have hh0 : 0 < h := by positivity
  have hh_lt1 : h < δ₁ := by have : δ ≤ δ₁ := min_le_left δ₁ δ₂; dsimp [h]; linarith
  have hh_lt2 : h < δ₂ := by have : δ ≤ δ₂ := min_le_right δ₁ δ₂; dsimp [h]; linarith
  have hderiv_neg : ∀ x ∈ Set.Ioo k (k + h), deriv g x < 0 := by
    intro x hx
    set t := x - k
    have ht0 : 0 < t := sub_pos.mpr hx.1
    have ht_lt : t < δ₁ := by
      have hth : t < h := by dsimp [t]; linarith [hx.2]
      linarith
    have ht_dist : dist t 0 < δ₁ := by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact ht_lt
    have hslope := h1 ht_dist (ne_of_gt ht0)
    rw [hd1.deriv, sub_zero, smul_eq_mul, add_sub_cancel] at hslope
    have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht0
    nlinarith
  obtain ⟨c, hc, hslope_c⟩ := exists_hasDerivAt_eq_slope g (deriv g) (by linarith : k < k + h)
    hg.continuous.continuousOn (fun x _ => (hg x).hasDerivAt)
  have hdc : deriv g c < 0 := hderiv_neg c hc
  have hgh_lt : g (k + h) < g k := by
    rw [add_sub_cancel_left] at hslope_c
    have hdiv : (g (k + h) - g k) / h < 0 := hslope_c ▸ hdc
    have hsub : g (k + h) - g k < 0 :=
      (div_neg_iff.mp hdiv).resolve_left (fun hbad => by linarith [hbad.2]) |>.1
    linarith
  have hdist_h : dist (k + h) k < δ₂ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh0]; exact hh_lt2
  linarith [h2 hdist_h]

private lemma chebyshev_U_ode (m : ℕ) (y : ℝ) :
    (1 - y ^ 2) * (U ℝ m).derivative.derivative.eval y -
      3 * y * (U ℝ m).derivative.eval y +
      (((m : ℝ) + 1) ^ 2 - 1) * (U ℝ m).eval y = 0 := by
  let P : ℝ[X] := U ℝ m
  let Q : ℝ[X] := (1 - X ^ 2) * P.derivative.derivative - 3 * X * P.derivative +
    Polynomial.C (((m : ℝ) + 1) ^ 2 - 1) * P
  suffices hQ : Q = 0 by
    have hev := congr_arg (fun p : ℝ[X] => p.eval y) hQ
    simpa [Q, P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat] using hev
  have hIoo : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, Q.eval x = 0 := by
    intro x hx
    set φ := Real.arccos x
    have hφ_pos : 0 < φ := Real.arccos_pos.mpr hx.2
    have hφ_lt : φ < Real.pi := Real.arccos_lt_pi.mpr hx.1
    have hcosφ : Real.cos φ = x := Real.cos_arccos (le_of_lt hx.1) (le_of_lt hx.2)
    have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt
    have hf_eq : (fun t : ℝ => P.eval (Real.cos t) * Real.sin t) =
        (fun t : ℝ => Real.sin (((m : ℝ) + 1) * t)) := by
      ext t; simp [P]
    have hd1_lhs : ∀ t : ℝ, HasDerivAt (fun s : ℝ => P.eval (Real.cos s) * Real.sin s)
        (-(P.derivative.eval (Real.cos t) * (Real.sin t) ^ 2) +
          P.eval (Real.cos t) * Real.cos t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => P.eval (Real.cos s))
          (P.derivative.eval (Real.cos t) * (-Real.sin t)) t :=
        HasDerivAt.comp t (P.hasDerivAt (Real.cos t)) (Real.hasDerivAt_cos t)
      convert h1.mul (Real.hasDerivAt_sin t) using 1; ring
    have hd1_rhs : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.sin (((m : ℝ) + 1) * s))
        (((m : ℝ) + 1) * Real.cos (((m : ℝ) + 1) * t)) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ => ((m : ℝ) + 1) * s) ((m : ℝ) + 1) t := by
        simpa using (hasDerivAt_id t).const_mul ((m : ℝ) + 1)
      have hsin' : HasDerivAt (fun s : ℝ => Real.sin (((m : ℝ) + 1) * s))
          (Real.cos (((m : ℝ) + 1) * t) * ((m : ℝ) + 1)) t :=
        (Real.hasDerivAt_sin (((m : ℝ) + 1) * t)).comp t hlin
      convert hsin' using 1; ring
    have hderiv1_eq : (fun t : ℝ => -(P.derivative.eval (Real.cos t) * (Real.sin t) ^ 2) +
          P.eval (Real.cos t) * Real.cos t) =
        (fun t : ℝ => ((m : ℝ) + 1) * Real.cos (((m : ℝ) + 1) * t)) := by
      ext t; rw [← (hd1_lhs t).deriv, hf_eq, (hd1_rhs t).deriv]
    have hd2_lhs : HasDerivAt
        (fun t : ℝ => -(P.derivative.eval (Real.cos t) * (Real.sin t) ^ 2) +
          P.eval (Real.cos t) * Real.cos t)
        (P.derivative.derivative.eval (Real.cos φ) * (Real.sin φ) ^ 3 -
          3 * Real.cos φ * Real.sin φ * P.derivative.eval (Real.cos φ) -
          P.eval (Real.cos φ) * Real.sin φ) φ := by
      have hp1 : HasDerivAt (fun t : ℝ => P.derivative.eval (Real.cos t))
          (P.derivative.derivative.eval (Real.cos φ) * (-Real.sin φ)) φ :=
        HasDerivAt.comp φ (P.derivative.hasDerivAt (Real.cos φ)) (Real.hasDerivAt_cos φ)
      have hs2 : HasDerivAt (fun t : ℝ => (Real.sin t) ^ 2) (2 * Real.sin φ * Real.cos φ) φ := by
        convert (Real.hasDerivAt_sin φ).pow 2 using 1; ring
      have hp0 : HasDerivAt (fun t : ℝ => P.eval (Real.cos t))
          (P.derivative.eval (Real.cos φ) * (-Real.sin φ)) φ :=
        HasDerivAt.comp φ (P.hasDerivAt (Real.cos φ)) (Real.hasDerivAt_cos φ)
      convert ((hp1.mul hs2).neg).add (hp0.mul (Real.hasDerivAt_cos φ)) using 1; ring
    have hd2_rhs : HasDerivAt (fun t : ℝ => ((m : ℝ) + 1) * Real.cos (((m : ℝ) + 1) * t))
        (-((m : ℝ) + 1) ^ 2 * Real.sin (((m : ℝ) + 1) * φ)) φ := by
      have hlin : HasDerivAt (fun t : ℝ => ((m : ℝ) + 1) * t) ((m : ℝ) + 1) φ := by
        simpa using (hasDerivAt_id φ).const_mul ((m : ℝ) + 1)
      have hcos' : HasDerivAt (fun t : ℝ => Real.cos (((m : ℝ) + 1) * t))
          (-Real.sin (((m : ℝ) + 1) * φ) * ((m : ℝ) + 1)) φ :=
        (Real.hasDerivAt_cos (((m : ℝ) + 1) * φ)).comp φ hlin
      convert hcos'.const_mul ((m : ℝ) + 1) using 1; ring
    have h2eq : P.derivative.derivative.eval (Real.cos φ) * (Real.sin φ) ^ 3 -
          3 * Real.cos φ * Real.sin φ * P.derivative.eval (Real.cos φ) -
          P.eval (Real.cos φ) * Real.sin φ =
        -((m : ℝ) + 1) ^ 2 * Real.sin (((m : ℝ) + 1) * φ) := by
      rw [← hd2_lhs.deriv, hderiv1_eq, hd2_rhs.deriv]
    have hsin_sq : (Real.sin φ) ^ 2 = 1 - x ^ 2 := by
      rw [← hcosφ]; linarith [Real.sin_sq_add_cos_sq φ]
    have hsin_prod : Real.sin (((m : ℝ) + 1) * φ) = P.eval x * Real.sin φ := by
      rw [← hcosφ]; exact (congr_fun hf_eq φ).symm
    rw [hsin_prod] at h2eq
    have hfactor : Real.sin φ *
        ((1 - x ^ 2) * P.derivative.derivative.eval x - 3 * x * P.derivative.eval x +
          (((m : ℝ) + 1) ^ 2 - 1) * P.eval x) = 0 := by
      calc
        Real.sin φ * ((1 - x ^ 2) * P.derivative.derivative.eval x -
            3 * x * P.derivative.eval x + (((m : ℝ) + 1) ^ 2 - 1) * P.eval x)
          = P.derivative.derivative.eval (Real.cos φ) * ((Real.sin φ) ^ 2 * Real.sin φ) -
              3 * Real.cos φ * Real.sin φ * P.derivative.eval (Real.cos φ) -
              P.eval (Real.cos φ) * Real.sin φ +
              ((m : ℝ) + 1) ^ 2 * (P.eval x * Real.sin φ) := by rw [hsin_sq, hcosφ]; ring
        _ = (P.derivative.derivative.eval (Real.cos φ) * (Real.sin φ) ^ 3 -
              3 * Real.cos φ * Real.sin φ * P.derivative.eval (Real.cos φ) -
              P.eval (Real.cos φ) * Real.sin φ) +
              ((m : ℝ) + 1) ^ 2 * (P.eval x * Real.sin φ) := by ring
        _ = 0 := by linarith
    have hzero := (mul_eq_zero.mp hfactor).resolve_left (ne_of_gt hsin_pos)
    simpa [Q, P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
      using hzero
  by_contra hQne
  obtain ⟨x, hx, hxnot⟩ := (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).exists_notMem_finset
    Q.roots.toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot] at hxnot
  exact hxnot (hIoo x hx)

private lemma deriv_U_root_mem_Ioo {m : ℕ} (hm : 1 ≤ m) {y₀ : ℝ}
    (hy₀ : (U ℝ m).derivative.eval y₀ = 0) :
    y₀ ∈ Set.Ioo (-1 : ℝ) 1 := by
  by_cases hm1 : m = 1
  · subst hm1
    rw [show ((1 : ℕ) : ℤ) = 1 from rfl, U_one] at hy₀
    have hder : ((2 : ℝ[X]) * X).derivative = 2 := by simp [Polynomial.derivative_mul]
    rw [hder, Polynomial.eval_ofNat] at hy₀; norm_num at hy₀
  have hm2 : 2 ≤ m := by omega
  let r : ℕ → ℝ := fun i => -Real.cos (((i + 1 : ℕ) : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ))
  have hr_mem : ∀ i < m, r i ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro i hi
    have hpos : 0 < ((i + 1 : ℕ) : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ) := by positivity
    have hlt : ((i + 1 : ℕ) : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      have hilt : ((i + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : i + 1 < m + 1)
      nlinarith [Real.pi_pos]
    have hcos_lt1 : Real.cos (((i + 1 : ℕ) : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ)) < 1 := by
      rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (le_of_lt hlt) hpos
    have hcos_gt : -1 < Real.cos (((i + 1 : ℕ) : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt hpos) le_rfl hlt
    exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hr_mono : ∀ i j, i < j → j < m → r i < r j := by
    intro i j hij hjm; dsimp [r]; apply neg_lt_neg
    apply Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ (by positivity)]
      have hjle : ((j + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j + 1 ≤ m + 1)
      nlinarith [Real.pi_pos]
    · apply div_lt_div_of_pos_right _ (by positivity)
      have hilt : ((i + 1 : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : i + 1 < j + 1)
      nlinarith [Real.pi_pos]
  have hr_root : ∀ i < m, (U ℝ m).eval (r i) = 0 := by
    intro i hi
    have hcos_eq : r i = Real.cos (Real.pi * ((m - i : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      have harg : Real.pi * ((m - i : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) =
          Real.pi - ((i + 1 : ℕ) : ℝ) * Real.pi / ((m + 1 : ℕ) : ℝ) := by
        have hne : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        have hsub : ((m - i : ℕ) : ℝ) = (m : ℝ) - (i : ℝ) := by
          exact_mod_cast (Nat.cast_sub (by omega : i ≤ m))
        push_cast [hsub]; field_simp [hne]; ring
      rw [harg, Real.cos_pi_sub]
    have hsub_z : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    rw [hcos_eq, ← hsub_z]
    exact eval_U_cos_pi_mul_div_eq_zero (n := m + 1) (j := m - i) (by omega) (by omega)
  have hex_c : ∀ i ∈ Finset.range (m - 1),
      ∃ c ∈ Set.Ioo (r i) (r (i + 1)), (U ℝ m).derivative.eval c = 0 := by
    intro i hi; rw [Finset.mem_range] at hi
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => (U ℝ m).eval x)
      (fun x => (U ℝ m).derivative.eval x) (hr_mono i (i + 1) (by omega) (by omega))
      (U ℝ m).differentiable.continuous.continuousOn (fun x _ => (U ℝ m).hasDerivAt x)
    rw [hr_root i (by omega), hr_root (i + 1) (by omega), sub_self, zero_div] at hslope
    exact ⟨c, hc, hslope⟩
  choose c hc_mem hc_root using hex_c
  have hc_inj : Set.InjOn (fun i => if hi : i ∈ Finset.range (m - 1) then c i hi else 0)
      (Finset.range (m - 1)) := by
    intro i hi j hj hij; by_contra hne
    have hi' : i ∈ Finset.range (m - 1) := Finset.mem_coe.mp hi
    have hj' : j ∈ Finset.range (m - 1) := Finset.mem_coe.mp hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hi1 : i + 1 ≤ j := by omega
      have hle : r (i + 1) ≤ r j := by
        by_cases heq : i + 1 = j
        · subst heq; rfl
        · exact le_of_lt (hr_mono (i + 1) j (by omega) (by have := Finset.mem_range.mp hj'; omega))
      dsimp only at hij; rw [dite_eq_left hi', dite_eq_left hj'] at hij
      linarith [(hc_mem i hi').2, (hc_mem j hj').1]
    · exact hne rfl
    · have hj1 : j + 1 ≤ i := by omega
      have hle : r (j + 1) ≤ r i := by
        by_cases heq : j + 1 = i
        · subst heq; rfl
        · exact le_of_lt (hr_mono (j + 1) i (by omega) (by have := Finset.mem_range.mp hi'; omega))
      dsimp only at hij; rw [dite_eq_left hi', dite_eq_left hj'] at hij
      linarith [(hc_mem j hj').2, (hc_mem i hi').1]
  have hder_ne : (U ℝ m).derivative ≠ 0 := by
    intro h0
    have hc := congr_arg (fun p : ℝ[X] => p.coeff (m - 1)) h0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have hm_eq : m - 1 + 1 = m := by omega
    rw [hm_eq] at hc
    have hcoeff : (U ℝ m).coeff m = (2 : ℝ) ^ m := by
      have hdeg : (U ℝ (m : ℤ)).natDegree = m := natDegree_U_natCast ℝ m
      calc
        (U ℝ (m : ℤ)).coeff m = (U ℝ (m : ℤ)).coeff (U ℝ (m : ℤ)).natDegree := by rw [hdeg]
        _ = (U ℝ (m : ℤ)).leadingCoeff := Polynomial.coeff_natDegree
        _ = (2 : ℝ) ^ m := leadingCoeff_U_natCast ℝ m
    rw [hcoeff] at hc
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m * ((m - 1 : ℕ) + 1 : ℝ) := by positivity
    linarith
  let S : Finset ℝ := (Finset.range (m - 1)).image
    (fun i => if hi : i ∈ Finset.range (m - 1) then c i hi else 0)
  have hS_sub : S ⊆ (U ℝ m).derivative.roots.toFinset := by
    intro x hx; rw [Finset.mem_image] at hx; obtain ⟨i, hi, rfl⟩ := hx
    simp only [dite_eq_left hi, Multiset.mem_toFinset, Polynomial.mem_roots hder_ne,
      Polynomial.IsRoot]
    exact hc_root i hi
  have hS_card : S.card = (U ℝ m).derivative.roots.toFinset.card := by
    apply le_antisymm (Finset.card_le_card hS_sub)
    calc
      (U ℝ m).derivative.roots.toFinset.card ≤ (U ℝ m).derivative.roots.card :=
        Multiset.toFinset_card_le _
      _ ≤ (U ℝ m).derivative.natDegree := Polynomial.card_roots' _
      _ ≤ (U ℝ m).natDegree - 1 := Polynomial.natDegree_derivative_le (U ℝ m)
      _ = m - 1 := by rw [natDegree_U_natCast]
      _ = S.card := by rw [Finset.card_image_of_injOn hc_inj, Finset.card_range]
  have hS_eq : S = (U ℝ m).derivative.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub (by omega)
  have hy_mem : y₀ ∈ S := by
    rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hder_ne, Polynomial.IsRoot]; exact hy₀
  rw [Finset.mem_image] at hy_mem; obtain ⟨i, hi, heq⟩ := hy_mem
  rw [← heq]; simp only [dite_eq_left hi]
  have hci := hc_mem i hi
  have hri := hr_mem i (by have := Finset.mem_range.mp hi; omega)
  have hri1 := hr_mem (i + 1) (by have := Finset.mem_range.mp hi; omega)
  exact ⟨by linarith [hci.1, hri.1], by linarith [hci.2, hri1.2]⟩

/-- Theorem 4 (`\label{CosK}`, eq. `(4.11)`): for $n \ge 2$ and $\theta \in (0, 1)$, the resonance
set in $(0, \pi)$ consists of precisely the $n - 1$ distinct frequencies
$k_j(\theta) = \arccos\bigl(\frac{2\theta}{\theta^2 + 1}\cos\frac{\pi j}{n}\bigr)$
($j = 1, \dots, n - 1$), which are strictly increasing in $j$, attain $T_n(\theta, k_j(\theta)) = 1$
(global maxima on $\mathbb{R}$), and exhaust all points in $(0, \pi)$ where $T_n(\theta, k) = 1$
or where $k \mapsto T_n(\theta, k)$ has a local maximum. -/
theorem thm4_resonance_points
    {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∀ j ∈ Set.Icc 1 (n - 1), resonanceFreq θ n j ∈ Set.Ioo 0 Real.pi) ∧
    (∀ j ∈ Set.Icc 1 (n - 1),
      Real.cos (resonanceFreq θ n j) =
        (2 * θ / (θ ^ 2 + 1)) * Real.cos (Real.pi * (j : ℝ) / (n : ℝ))) ∧
    (∀ j ∈ Set.Icc 1 (n - 1), transmissionProb θ (resonanceFreq θ n j) n = 1) ∧
    (∀ j ∈ Set.Icc 1 (n - 1),
      IsMaxOn (fun x => transmissionProb θ x n) Set.univ (resonanceFreq θ n j)) ∧
    StrictMonoOn (fun j : ℕ => resonanceFreq θ n j) (Set.Icc 1 (n - 1)) ∧
    (∀ k ∈ Set.Ioo 0 Real.pi,
      (transmissionProb θ k n = 1 ∨ IsLocalMax (fun x => transmissionProb θ x n) k) →
      ∃ j ∈ Set.Icc 1 (n - 1), k = resonanceFreq θ n j) := by
  have hθ : θ ≠ 0 := ne_of_gt hθ0
  have hr_pos : 0 < 2 * θ / (θ ^ 2 + 1) := two_mul_div_sq_add_one_pos hθ0
  have hr_lt : 2 * θ / (θ ^ 2 + 1) < 1 := two_mul_div_sq_add_one_lt_one hθ0 hθ1
  have harg_Ioo : ∀ j ∈ Set.Icc 1 (n - 1),
      (2 * θ / (θ ^ 2 + 1)) * Real.cos (Real.pi * (j : ℝ) / (n : ℝ)) ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro j _; have hcos_le := abs_le.mp (Real.abs_cos_le_one (Real.pi * (j : ℝ) / (n : ℝ)))
    exact ⟨by nlinarith, by nlinarith⟩
  have hcos_val : ∀ j ∈ Set.Icc 1 (n - 1),
      Real.cos (resonanceFreq θ n j) =
        (2 * θ / (θ ^ 2 + 1)) * Real.cos (Real.pi * (j : ℝ) / (n : ℝ)) := by
    intro j hj; exact Real.cos_arccos (le_of_lt (harg_Ioo j hj).1) (le_of_lt (harg_Ioo j hj).2)
  have hfreq_Ioo : ∀ j ∈ Set.Icc 1 (n - 1), resonanceFreq θ n j ∈ Set.Ioo 0 Real.pi := by
    intro j hj
    exact ⟨Real.arccos_pos.mpr (harg_Ioo j hj).2, Real.arccos_lt_pi.mpr (harg_Ioo j hj).1⟩
  have hprob_one : ∀ j ∈ Set.Icc 1 (n - 1),
      transmissionProb θ (resonanceFreq θ n j) n = 1 := by
    intro j hj
    rw [thm3_chebyshev_transmissionProb hθ _ (by omega : 1 ≤ n), hcos_val j hj]
    have harg : (1 + θ ^ 2) / (2 * θ) *
        ((2 * θ / (θ ^ 2 + 1)) * Real.cos (Real.pi * (j : ℝ) / (n : ℝ))) =
        Real.cos (Real.pi * (j : ℝ) / (n : ℝ)) := by
      have hden : θ ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hθ, hden]; ring
    rw [harg, eval_U_cos_pi_mul_div_eq_zero hj.1 hj.2]; norm_num
  have hmax_on : ∀ j ∈ Set.Icc 1 (n - 1),
      IsMaxOn (fun x => transmissionProb θ x n) Set.univ (resonanceFreq θ n j) := by
    intro j hj x _; dsimp only; rw [hprob_one j hj]; exact transmissionProb_le_one hθ x n
  have hmono : StrictMonoOn (fun j : ℕ => resonanceFreq θ n j) (Set.Icc 1 (n - 1)) := by
    intro j₁ hj₁ j₂ hj₂ hlt; dsimp only [resonanceFreq]
    apply Real.arccos_lt_arccos (le_of_lt (harg_Ioo j₂ hj₂).1) _ (le_of_lt (harg_Ioo j₁ hj₁).2)
    apply mul_lt_mul_of_pos_left _ hr_pos
    apply Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ (by positivity)]
      have hj2le : (j₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by have := hj₂.2; omega : j₂ ≤ n)
      nlinarith [Real.pi_pos]
    · apply div_lt_div_of_pos_right _ (by positivity)
      have hjlt : (j₁ : ℝ) < (j₂ : ℝ) := by exact_mod_cast hlt
      nlinarith [Real.pi_pos]
  refine ⟨hfreq_Ioo, hcos_val, hprob_one, hmax_on, hmono, ?_⟩
  intro k hk hcond
  have hloc : IsLocalMax (fun x => transmissionProb θ x n) k := by
    rcases hcond with h1 | hl
    · exact Filter.Eventually.of_forall fun x => by
        dsimp only; rw [h1]; exact transmissionProb_le_one hθ x n
    · exact hl
  set m : ℕ := n - 1
  have hm1 : 1 ≤ m := by omega
  have hcast : ((n : ℤ) - 1) = (m : ℤ) := by omega
  set c : ℝ := (1 + θ ^ 2) / (2 * θ)
  set s2 : ℝ := (1 - θ ^ 2) ^ 2 / (4 * θ ^ 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hs2_pos : 0 < s2 := by
    dsimp [s2]; have : (1 - θ ^ 2) ^ 2 > 0 := sq_pos_of_ne_zero (by nlinarith); positivity
  let g : ℝ → ℝ := fun x => ((U ℝ m).eval (c * Real.cos x)) ^ 2
  have hg_min : IsLocalMin g k := by
    refine hloc.mono ?_; intro x hx; dsimp only at hx
    rw [thm3_chebyshev_transmissionProb hθ k (by omega),
      thm3_chebyshev_transmissionProb hθ x (by omega), hcast] at hx
    have hden1 : 0 < 1 + s2 * g x := by have : 0 ≤ g x := sq_nonneg _; nlinarith
    have hden2 : 0 < 1 + s2 * g k := by have : 0 ≤ g k := sq_nonneg _; nlinarith
    have hle : 1 + s2 * g k ≤ 1 + s2 * g x := by rwa [inv_le_inv₀ hden1 hden2] at hx
    nlinarith
  have hg_diff : Differentiable ℝ g := fun x =>
    (((U ℝ m).differentiable.comp ((Real.differentiable_cos).const_mul c)) x).pow 2
  have hg_deriv : ∀ x : ℝ, HasDerivAt g
      (2 * (U ℝ m).eval (c * Real.cos x) *
        (U ℝ m).derivative.eval (c * Real.cos x) * (-c * Real.sin x)) x := by
    intro x
    have hcos : HasDerivAt (fun t : ℝ => c * Real.cos t) (-c * Real.sin x) x := by
      simpa using (Real.hasDerivAt_cos x).const_mul c
    have hU : HasDerivAt (fun t : ℝ => (U ℝ m).eval (c * Real.cos t))
        ((U ℝ m).derivative.eval (c * Real.cos x) * (-c * Real.sin x)) x := by
      change HasDerivAt ((fun s : ℝ => (U ℝ m).eval s) ∘ fun t : ℝ => c * Real.cos t) _ x
      exact HasDerivAt.comp x ((U ℝ m).hasDerivAt (c * Real.cos x)) hcos
    convert hU.pow 2 using 1; ring
  have hd0 := hg_min.hasDerivAt_eq_zero (hg_deriv k)
  have hsin_pos : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2
  have hprod0 : (U ℝ m).eval (c * Real.cos k) *
      (U ℝ m).derivative.eval (c * Real.cos k) = 0 := by
    have hfactor : (-2 * c * Real.sin k) *
        ((U ℝ m).eval (c * Real.cos k) * (U ℝ m).derivative.eval (c * Real.cos k)) = 0 := by
      linarith
    exact (mul_eq_zero.mp hfactor).resolve_left (by nlinarith)
  rcases mul_eq_zero.mp hprod0 with hU0 | hU'0
  · have hU_ne : U ℝ (m : ℤ) ≠ 0 := U_ne_zero ℝ (m : ℤ) (by omega)
    have hmem_roots : c * Real.cos k ∈ (U ℝ m).roots := (Polynomial.mem_roots hU_ne).mpr hU0
    rw [roots_U_real m, Finset.mem_val, Finset.mem_image] at hmem_roots
    obtain ⟨i, hi, heq⟩ := hmem_roots; rw [Finset.mem_range] at hi
    refine ⟨i + 1, ⟨by omega, by omega⟩, ?_⟩
    have hsub : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (by omega : m + 1 = n)
    have hcos_eq : Real.cos (Real.pi * ((i + 1 : ℕ) : ℝ) / (n : ℝ)) = c * Real.cos k := by
      convert heq using 2; push_cast; rw [hsub]; ring
    have hcos_k : Real.cos k = Real.cos (resonanceFreq θ n (i + 1)) := by
      rw [hcos_val (i + 1) ⟨by omega, by omega⟩, hcos_eq]
      have hden : θ ^ 2 + 1 ≠ 0 := by positivity
      dsimp [c]; field_simp [hθ, hden]; ring
    have hres_mem := hfreq_Ioo (i + 1) ⟨by omega, by omega⟩
    exact Real.injOn_cos ⟨le_of_lt hk.1, le_of_lt hk.2⟩
      ⟨le_of_lt hres_mem.1, le_of_lt hres_mem.2⟩ hcos_k
  · exfalso
    set y₀ := c * Real.cos k
    have hy₀_Ioo : y₀ ∈ Set.Ioo (-1 : ℝ) 1 := deriv_U_root_mem_Ioo hm1 hU'0
    have hy₀_ne : (U ℝ m).eval y₀ ≠ 0 := by
      intro hU0
      have hU_ne : U ℝ (m : ℤ) ≠ 0 := U_ne_zero ℝ (m : ℤ) (by omega)
      have hmult2 : 2 ≤ (U ℝ m).rootMultiplicity y₀ := by
        rw [Polynomial.le_rootMultiplicity_iff hU_ne]
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hU0
        have hder_q : (U ℝ m).derivative = q + (X - Polynomial.C y₀) * q.derivative := by
          rw [hq, Polynomial.derivative_mul]; simp
        have hq0 : q.eval y₀ = 0 := by
          have := congr_arg (fun p : ℝ[X] => p.eval y₀) hder_q
          simp [y₀, hU'0] at this; exact this.symm
        obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
        exact ⟨q₂, by rw [hq, hq₂, sq]; ring⟩
      have hmem_roots : y₀ ∈ (U ℝ m).roots := (Polynomial.mem_roots hU_ne).mpr hU0
      rw [roots_U_real m, Finset.mem_val, Finset.mem_image] at hmem_roots
      obtain ⟨i, hi, heq⟩ := hmem_roots; rw [Finset.mem_range] at hi; rw [← heq] at hmult2
      have hmult1 := rootMultiplicity_U_real (n := m) (k := i) hi; omega
    have hode := chebyshev_U_ode m y₀; rw [hU'0] at hode
    have hy₀_sq : 0 < 1 - y₀ ^ 2 := by nlinarith [hy₀_Ioo.1, hy₀_Ioo.2]
    have hm_sq : 0 < ((m : ℝ) + 1) ^ 2 - 1 := by
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith
    have hU_U''_neg : (U ℝ m).eval y₀ * (U ℝ m).derivative.derivative.eval y₀ < 0 := by
      have h1 : (1 - y₀ ^ 2) * ((U ℝ m).eval y₀ * (U ℝ m).derivative.derivative.eval y₀) =
          -((((m : ℝ) + 1) ^ 2 - 1) * ((U ℝ m).eval y₀) ^ 2) := by
        linear_combination (U ℝ m).eval y₀ * hode
      have hpos_sq : 0 < ((U ℝ m).eval y₀) ^ 2 := sq_pos_of_ne_zero hy₀_ne
      nlinarith
    have hderiv_eq : deriv g = fun x : ℝ =>
        2 * (U ℝ m).eval (c * Real.cos x) *
          (U ℝ m).derivative.eval (c * Real.cos x) * (-c * Real.sin x) := by
      ext x; exact (hg_deriv x).deriv
    have hd2 : HasDerivAt (deriv g)
        (2 * (U ℝ m).eval y₀ * (U ℝ m).derivative.derivative.eval y₀ * (-c * Real.sin k) ^ 2)
        k := by
      rw [hderiv_eq]
      have hcos : HasDerivAt (fun x : ℝ => c * Real.cos x) (-c * Real.sin k) k := by
        simpa using (Real.hasDerivAt_cos k).const_mul c
      have hU0 : HasDerivAt (fun x : ℝ => (U ℝ m).eval (c * Real.cos x))
          ((U ℝ m).derivative.eval y₀ * (-c * Real.sin k)) k := by
        change HasDerivAt ((fun t : ℝ => (U ℝ m).eval t) ∘ fun x : ℝ => c * Real.cos x) _ k
        exact HasDerivAt.comp k ((U ℝ m).hasDerivAt y₀) hcos
      have hU1 : HasDerivAt (fun x : ℝ => (U ℝ m).derivative.eval (c * Real.cos x))
          ((U ℝ m).derivative.derivative.eval y₀ * (-c * Real.sin k)) k := by
        change HasDerivAt
          ((fun t : ℝ => (U ℝ m).derivative.eval t) ∘ fun x : ℝ => c * Real.cos x) _ k
        exact HasDerivAt.comp k ((U ℝ m).derivative.hasDerivAt y₀) hcos
      have hsin : HasDerivAt (fun x : ℝ => -c * Real.sin x) (-c * Real.cos k) k := by
        simpa using (Real.hasDerivAt_sin k).const_mul (-c)
      convert ((hU0.const_mul 2).mul hU1).mul hsin using 1
      dsimp [y₀]; rw [hU'0]; ring
    have hd2_neg : 2 * (U ℝ m).eval y₀ * (U ℝ m).derivative.derivative.eval y₀ *
        (-c * Real.sin k) ^ 2 < 0 := by
      have hsq : 0 < (-c * Real.sin k) ^ 2 := sq_pos_of_ne_zero (by nlinarith)
      nlinarith
    exact second_deriv_neg_not_isLocalMin hg_diff hg_min
      (by simpa [y₀, hU'0] using hg_deriv k) hd2 hd2_neg

/-- Exact identification $\mathcal{R}_n^\theta = \{k_j(\theta) : 1 \le j \le n - 1\}$ for
$n \ge 2$ and $\theta \in (0, 1)$ (`main.tex`, Theorem 4, eq. `(4.11)`). -/
theorem resonanceSet_eq_image
    {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    resonanceSet θ n = (fun j : ℕ => resonanceFreq θ n j) '' Set.Icc 1 (n - 1) := by
  obtain ⟨hmem, _, _, hmax, _, hexh⟩ := thm4_resonance_points hn hθ0 hθ1
  ext k
  simp only [mem_resonanceSet_iff]
  constructor
  · rintro ⟨hk_ioo, hk_loc⟩
    obtain ⟨j, hj, rfl⟩ := hexh k hk_ioo (Or.inr hk_loc)
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨hmem j hj, Filter.Eventually.of_forall fun x => ?_⟩
    exact hmax j hj (Set.mem_univ x)

/-- Reflection symmetry of resonance frequencies about $\pi / 2$ (`main.tex:467`):
$k_{n - j}(\theta) = \pi - k_j(\theta)$ for $1 \le n$ and $j \le n$. -/
theorem resonanceFreq_pi_sub (θ : ℝ) {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    resonanceFreq θ n (n - j) = Real.pi - resonanceFreq θ n j := by
  rw [resonanceFreq_def, resonanceFreq_def, Nat.cast_sub hj]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : Real.pi * ((n : ℝ) - (j : ℝ)) / (n : ℝ) =
      Real.pi - Real.pi * (j : ℝ) / (n : ℝ) := by
    field_simp [hn_ne]
  rw [harg, Real.cos_pi_sub, mul_neg, Real.arccos_neg]

/-- Small-$\theta$ limit of the resonance frequencies (`main.tex:467`):
$k_j(\theta) \to \pi / 2$ as $\theta \to 0^+$. -/
theorem resonanceFreq_tendsto_pi_div_two (n j : ℕ) :
    Tendsto (fun θ : ℝ => resonanceFreq θ n j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := by
  have hcont_inner : Continuous (fun θ : ℝ =>
      (2 * θ / (θ ^ 2 + 1)) * Real.cos (Real.pi * (j : ℝ) / (n : ℝ))) :=
    ((continuous_const.mul continuous_id).div ((continuous_id.pow 2).add continuous_const)
      (fun θ => by dsimp; positivity)).mul continuous_const
  have hcont : Continuous (fun θ : ℝ => resonanceFreq θ n j) :=
    Real.continuous_arccos.comp hcont_inner
  have h0 : resonanceFreq 0 n j = Real.pi / 2 := by
    simp [resonanceFreq_def]
  rw [← h0]
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end Papers.arxiv_2503_23837
