module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narumi Fujii, Keisuke Taga, Riccardo Muolo,
   Bob Rink, Hiroya Nakao, "Emergence of higher-order interactions in systems of coupled
   Kuramoto oscillators with time delay", arXiv:2512.16193 (v1),
   https://arxiv.org/abs/2512.16193, DOI: https://doi.org/10.1103/s2n5-4ps2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2512_16193.Models

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Second-Order Perturbative Expansion for Time-Delayed Kuramoto Oscillators

Rigorous derivation of the second-order effective higher-order Kuramoto model from the
time-delayed pairwise Kuramoto delay-differential equations, together with the Taylor series
resummation of the interaction kernels $f_1, f_2$ and the identical-oscillator reduction.

## Main declarations

- `hasSum_freqKernelSin`, `hasSum_freqKernelCos`: exact power-series expansions of the
  interaction kernels $f_1(\omega_l, \omega_k)$ and $f_2(\omega_l, \omega_k)$ for all
  $\omega_l, \omega_k \in \mathbb{R}$ (both off-diagonal and on-diagonal).
- `appendixA1_series_identity`, `appendixA1_partial_sum_bound`: complex-exponential Taylor
  series summation and $M$-th partial sum remainder bound for the delayed sine expansion.
- `delay_phase_firstOrder_bound`, `delay_phase_secondDeriv_bound`: a priori first- and
  second-derivative bounds along solutions of the time-delayed Kuramoto system.
- `delayKuramoto_secondOrder_approx`: quantitative
  $O(\epsilon^3 + \epsilon^2 \tau^3 \Omega_{\max}^2)$ error bound between the time-delayed
  Kuramoto right-hand side and `secondOrderKuramotoRHS`.
- `delayKuramoto_analytic_jet_coeff`: exact matching of the $\epsilon^0$, $\epsilon^1$, and
  $\epsilon^2$ Taylor coefficients along perturbative families of solutions.
- `secondOrderKuramotoRHS_const_freq`: exact reduction of `secondOrderKuramotoRHS` to
  `identicalHigherOrderRHS` when all natural frequencies equal $\omega_0$.

## Source correspondence

- `hasSum_freqKernelSin`, `hasSum_freqKernelCos`, `appendixA1_series_identity`,
  `appendixA1_partial_sum_bound`: `main.tex` Appendix A.1, lines 686--708.
- `delay_phase_firstOrder_bound`, `delay_phase_secondDeriv_bound`,
  `delayKuramoto_secondOrder_approx`, `delayKuramoto_analytic_jet_coeff`:
  `main.tex` Eqs. `(1)`--`(5)` (lines 86--157) and Appendix A.1 (lines 631--685).
- `secondOrderKuramotoRHS_const_freq`: `main.tex` Eq. `(6)` (`\label{eq:dynamics_second_identical}`,
  lines 162--176).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2512_16193

open scoped BigOperators Topology
open Complex Real Set Filter

public section

/-! ### Power Series Identities for $f_1$ and $f_2$ -/

/-- Power-series expansion of the sine interaction kernel `freqKernelSin τ ωl ωk`
(`main.tex` Appendix A.1, lines 691--692 and 704--705), valid for both `ωl ≠ ωk` and
`ωl = ωk`. -/
theorem hasSum_freqKernelSin (τ ωl ωk : ℝ) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * (ωl - ωk) ^ (2 * m) * τ ^ (2 * m + 1) /
      ((2 * m + 1).factorial : ℝ)) (freqKernelSin τ ωl ωk) := by
  by_cases h : ωl = ωk
  · subst h; rw [freqKernelSin_self]
    have h0 : (fun m : ℕ ↦ (-1 : ℝ) ^ m * (ωl - ωl) ^ (2 * m) * τ ^ (2 * m + 1) /
        ((2 * m + 1).factorial : ℝ)) = Pi.single 0 τ := by
      ext m; rcases m with _ | m
      · simp
      · have hne : 2 * (m + 1) ≠ 0 := by omega
        simp [zero_pow hne]
    rw [h0]; exact hasSum_single 0 (fun m hm ↦ by simp [hm])
  · rw [freqKernelSin_of_ne τ h]
    have hd : ωl - ωk ≠ 0 := sub_ne_zero.mpr h
    refine ((Real.hasSum_sin ((ωl - ωk) * τ)).div_const (ωl - ωk)).congr_fun fun m ↦ ?_
    have hpow : ((ωl - ωk) * τ) ^ (2 * m + 1) =
        (ωl - ωk) ^ (2 * m) * τ ^ (2 * m + 1) * (ωl - ωk) := by rw [mul_pow, pow_succ]; ring
    rw [hpow]; field_simp [hd]

/-- Power-series expansion of the cosine interaction kernel `freqKernelCos τ ωl ωk`
(`main.tex` Appendix A.1, lines 693--694 and 706--707), valid for both `ωl ≠ ωk` and
`ωl = ωk`. -/
theorem hasSum_freqKernelCos (τ ωl ωk : ℝ) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * (ωl - ωk) ^ (2 * m + 1) * τ ^ (2 * m + 2) /
      ((2 * m + 2).factorial : ℝ)) (freqKernelCos τ ωl ωk) := by
  by_cases h : ωl = ωk
  · subst h; rw [freqKernelCos_self]
    have h0 : (fun m : ℕ ↦ (-1 : ℝ) ^ m * (ωl - ωl) ^ (2 * m + 1) * τ ^ (2 * m + 2) /
        ((2 * m + 2).factorial : ℝ)) = fun _ ↦ 0 := by
      ext m
      have hne : 2 * m + 1 ≠ 0 := by omega
      simp [zero_pow hne]
    rw [h0]; exact hasSum_zero
  · rw [freqKernelCos_of_ne τ h]
    have hd : ωl - ωk ≠ 0 := sub_ne_zero.mpr h
    have hc_base := Real.hasSum_cos ((ωl - ωk) * τ)
    have hsub : Real.cos ((ωl - ωk) * τ) = (Real.cos ((ωl - ωk) * τ) - 1) +
        ∑ i ∈ Finset.range 1, (-1 : ℝ) ^ i * ((ωl - ωk) * τ) ^ (2 * i) /
          ((2 * i).factorial : ℝ) := by simp
    rw [hsub] at hc_base
    have hc0 := (hasSum_nat_add_iff 1 (f := fun n : ℕ ↦
      (-1 : ℝ) ^ n * ((ωl - ωk) * τ) ^ (2 * n) / ((2 * n).factorial : ℝ))).mpr hc_base
    have hneg := hc0.neg.div_const (ωl - ωk)
    have hlim : -(Real.cos ((ωl - ωk) * τ) - 1) / (ωl - ωk) =
        (1 - Real.cos ((ωl - ωk) * τ)) / (ωl - ωk) := by ring
    rw [hlim] at hneg
    refine hneg.congr_fun fun m ↦ ?_
    have hfac : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [hfac]
    let D : ℝ := ((2 * m + 2).factorial : ℝ)
    have hpow : ((ωl - ωk) * τ) ^ (2 * m + 2) =
        (ωl - ωk) ^ (2 * m + 1) * τ ^ (2 * m + 2) * (ωl - ωk) := by
      rw [mul_pow, pow_succ (ωl - ωk)]; ring
    have hneg1 : -((-1 : ℝ) ^ (m + 1)) = (-1 : ℝ) ^ m := by rw [pow_succ]; ring
    have hterm_eq : -((-1 : ℝ) ^ (m + 1) * ((ωl - ωk) * τ) ^ (2 * m + 2) / D) / (ωl - ωk) =
        (-1 : ℝ) ^ m * (ωl - ωk) ^ (2 * m + 1) * τ ^ (2 * m + 2) / D := by
      rw [hpow, ← hneg1]
      calc
        -((-1 : ℝ) ^ (m + 1) * ((ωl - ωk) ^ (2 * m + 1) * τ ^ (2 * m + 2) * (ωl - ωk)) / D) /
            (ωl - ωk)
          = (-((-1 : ℝ) ^ (m + 1)) * (ωl - ωk) ^ (2 * m + 1) * τ ^ (2 * m + 2) / D) *
              ((ωl - ωk) / (ωl - ωk)) := by ring
        _ = -((-1 : ℝ) ^ (m + 1)) * (ωl - ωk) ^ (2 * m + 1) * τ ^ (2 * m + 2) / D := by
            rw [div_self hd, mul_one]
    exact hterm_eq.symm

/-- Complex-exponential Taylor series identity underlying Appendix A.1 (`main.tex` lines
686--708): summing `(-τ)^m / m! * Im(i^{m-1} (ωl - ωk)^{m-1} e^{i φ})` over `m ≥ 1` yields
`-sin φ * f₁(ωl, ωk) + cos φ * f₂(ωl, ωk)`. -/
theorem appendixA1_series_identity (τ ωl ωk φ : ℝ) :
    HasSum (fun n : ℕ ↦
      (-τ) ^ (n + 1) / ((n + 1).factorial : ℝ) *
        (Complex.I ^ n * ((ωl - ωk : ℝ) : ℂ) ^ n *
          Complex.exp (Complex.I * (φ : ℂ))).im)
      (-Real.sin φ * freqKernelSin τ ωl ωk + Real.cos φ * freqKernelCos τ ωl ωk) := by
  by_cases h : ωl = ωk
  · subst h; rw [freqKernelSin_self, freqKernelCos_self, mul_zero, add_zero]
    have h0 : (fun n : ℕ ↦ (-τ) ^ (n + 1) / ((n + 1).factorial : ℝ) *
        (Complex.I ^ n * ((ωl - ωl : ℝ) : ℂ) ^ n *
          Complex.exp (Complex.I * (φ : ℂ))).im) =
        Pi.single 0 (-Real.sin φ * τ) := by
      ext n; rcases n with _ | n
      · simp [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]; ring
      · simp
    rw [h0]; exact hasSum_single 0 (fun n hn ↦ by simp [hn])
  · rw [freqKernelSin_of_ne τ h, freqKernelCos_of_ne τ h]
    have hd : ωl - ωk ≠ 0 := sub_ne_zero.mpr h
    have hdc : ((ωl - ωk : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
    let z : ℂ := -Complex.I * ((ωl - ωk : ℝ) : ℂ) * (τ : ℂ)
    have hexp1 : HasSum (fun n : ℕ ↦ z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℂ))
        (NormedSpace.exp z - 1) :=
      (hasSum_nat_add_iff 1 (f := fun n : ℕ ↦ z ^ n / ((n.factorial : ℕ) : ℂ))).mpr
        (by simpa using NormedSpace.expSeries_div_hasSum_exp z)
    let c : ℂ := Complex.exp (Complex.I * (φ : ℂ)) / (Complex.I * ((ωl - ωk : ℝ) : ℂ))
    have him := Complex.imCLM.hasSum (hexp1.mul_left c)
    have hlim : (c * (NormedSpace.exp z - 1)).im =
        -Real.sin φ * (Real.sin ((ωl - ωk) * τ) / (ωl - ωk)) +
          Real.cos φ * ((1 - Real.cos ((ωl - ωk) * τ)) / (ωl - ωk)) := by
      have hz : z = (((-(ωl - ωk) * τ : ℝ) : ℂ) * Complex.I) := by
        simp only [z, Complex.ofReal_neg, Complex.ofReal_mul]; ring
      have hexp_z : NormedSpace.exp z - 1 =
          ((Real.cos ((ωl - ωk) * τ) - 1 : ℝ) : ℂ) +
            ((-Real.sin ((ωl - ωk) * τ) : ℝ) : ℂ) * Complex.I := by
        rw [← Complex.exp_eq_exp_ℂ, hz, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin, neg_mul, Real.cos_neg, Real.sin_neg]
        simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg]; ring
      have hc_eq : c =
          (((Real.sin φ : ℝ) : ℂ) + ((-Real.cos φ : ℝ) : ℂ) * Complex.I) *
            (((ωl - ωk)⁻¹ : ℝ) : ℂ) := by
        simp only [c, div_eq_mul_inv, mul_inv, Complex.inv_I, ← Complex.ofReal_inv,
          Complex.ofReal_neg]
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        apply Complex.ext
        · simp
        · simp
      rw [hc_eq, hexp_z, mul_right_comm, mul_comm _ (((ωl - ωk)⁻¹ : ℝ) : ℂ),
        Complex.im_ofReal_mul]
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    simp only [Complex.imCLM_apply] at him
    rw [hlim] at him
    refine him.congr_fun fun n ↦ ?_
    have hterm : c * (z ^ (n + 1) / (((n + 1).factorial : ℕ) : ℂ)) =
        (((-τ) ^ (n + 1) / ((n + 1).factorial : ℝ) : ℝ) : ℂ) *
          (Complex.I ^ n * ((ωl - ωk : ℝ) : ℂ) ^ n *
            Complex.exp (Complex.I * (φ : ℂ))) := by
      have hzpow : z ^ (n + 1) =
          ((-τ : ℝ) : ℂ) ^ (n + 1) * (Complex.I * ((ωl - ωk : ℝ) : ℂ)) *
            (Complex.I ^ n * ((ωl - ωk : ℝ) : ℂ) ^ n) := by
        have hz2 : z = ((-τ : ℝ) : ℂ) * (Complex.I * ((ωl - ωk : ℝ) : ℂ)) := by
          simp only [z, Complex.ofReal_neg]; ring
        rw [hz2, mul_pow, pow_succ' (Complex.I * ((ωl - ωk : ℝ) : ℂ)), mul_pow]; ring
      simp only [c, hzpow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
        Complex.ofReal_natCast]
      have hi : Complex.I * ((ωl - ωk : ℝ) : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hdc
      field_simp [hi]
    rw [hterm, Complex.im_ofReal_mul]

private lemma factorial_mul_le_factorial_add (m r : ℕ) :
    m.factorial * r.factorial ≤ (r + m).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : m.factorial * (r + 1).factorial = (m.factorial * r.factorial) * (r + 1) := by
      rw [Nat.factorial_succ]; ring
    have h2 : (r + 1 + m).factorial = (r + m).factorial * (r + 1 + m) := by
      have he : r + 1 + m = (r + m) + 1 := by omega
      rw [he, Nat.factorial_succ]; ring
    rw [h1, h2]; exact Nat.mul_le_mul ih (by omega)

/-- Explicit $M$-th partial sum remainder bound for the Appendix A.1 complex-exponential
Taylor series, valid for all `τ, ωl, ωk, φ : ℝ` and all `M : ℕ`. -/
theorem appendixA1_partial_sum_bound (τ ωl ωk φ : ℝ) (M : ℕ) :
    |(-Real.sin φ * freqKernelSin τ ωl ωk + Real.cos φ * freqKernelCos τ ωl ωk) -
      ∑ n ∈ Finset.range M, (-τ) ^ (n + 1) / ((n + 1).factorial : ℝ) *
        (Complex.I ^ n * ((ωl - ωk : ℝ) : ℂ) ^ n *
          Complex.exp (Complex.I * (φ : ℂ))).im| ≤
      |τ| ^ (M + 1) * |ωl - ωk| ^ M / ((M + 1).factorial : ℝ) *
        Real.exp (|τ| * |ωl - ωk|) := by
  let a : ℕ → ℝ := fun n ↦ (-τ) ^ (n + 1) / ((n + 1).factorial : ℝ) *
    (Complex.I ^ n * ((ωl - ωk : ℝ) : ℂ) ^ n * Complex.exp (Complex.I * (φ : ℂ))).im
  let b : ℕ → ℝ := fun r ↦
    (|τ| ^ (M + 1) * |ωl - ωk| ^ M / ((M + 1).factorial : ℝ)) *
      ((|τ| * |ωl - ωk|) ^ r / (r.factorial : ℝ))
  have ha := appendixA1_series_identity τ ωl ωk φ
  have hshift : HasSum (fun r ↦ a (r + M))
      ((-Real.sin φ * freqKernelSin τ ωl ωk + Real.cos φ * freqKernelCos τ ωl ωk) -
        ∑ n ∈ Finset.range M, a n) := by
    rw [hasSum_nat_add_iff M]; convert ha using 1; exact sub_add_cancel _ _
  change |(-Real.sin φ * freqKernelSin τ ωl ωk + Real.cos φ * freqKernelCos τ ωl ωk) -
      ∑ n ∈ Finset.range M, a n| ≤ _
  rw [← hshift.tsum_eq]
  have hb : HasSum b (|τ| ^ (M + 1) * |ωl - ωk| ^ M / ((M + 1).factorial : ℝ) *
      Real.exp (|τ| * |ωl - ωk|)) := by
    have he := (NormedSpace.expSeries_div_hasSum_exp (|τ| * |ωl - ωk|)).mul_left
      (|τ| ^ (M + 1) * |ωl - ωk| ^ M / ((M + 1).factorial : ℝ))
    rwa [Real.exp_eq_exp_ℝ]
  have hterm : ∀ r : ℕ, ‖a (r + M)‖ ≤ b r := by
    intro r; rw [Real.norm_eq_abs]
    have him_le : |(Complex.I ^ (r + M) * ((ωl - ωk : ℝ) : ℂ) ^ (r + M) *
        Complex.exp (Complex.I * (φ : ℂ))).im| ≤ |ωl - ωk| ^ (r + M) := by
      calc
        |(Complex.I ^ (r + M) * ((ωl - ωk : ℝ) : ℂ) ^ (r + M) *
            Complex.exp (Complex.I * (φ : ℂ))).im|
          ≤ ‖Complex.I ^ (r + M) * ((ωl - ωk : ℝ) : ℂ) ^ (r + M) *
              Complex.exp (Complex.I * (φ : ℂ))‖ := Complex.abs_im_le_norm _
        _ = |ωl - ωk| ^ (r + M) := by
            have hexp1 : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
              rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_I, one_pow, one_mul, hexp1,
              mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hfac : ((M + 1).factorial : ℝ) * (r.factorial : ℝ) ≤
        ((r + M + 1).factorial : ℝ) := by
      have hnat : (M + 1).factorial * r.factorial ≤ (r + M + 1).factorial := by
        simpa [Nat.add_assoc] using factorial_mul_le_factorial_add (M + 1) r
      exact_mod_cast hnat
    have hnum_nonneg : 0 ≤ |τ| ^ (r + M + 1) * |ωl - ωk| ^ (r + M) := by positivity
    calc
      |a (r + M)| = |τ| ^ (r + M + 1) / ((r + M + 1).factorial : ℝ) *
          |(Complex.I ^ (r + M) * ((ωl - ωk : ℝ) : ℂ) ^ (r + M) *
            Complex.exp (Complex.I * (φ : ℂ))).im| := by
          simp only [a, abs_mul, abs_div, abs_pow, abs_neg, Nat.abs_cast]
      _ ≤ |τ| ^ (r + M + 1) * |ωl - ωk| ^ (r + M) / ((r + M + 1).factorial : ℝ) := by
          rw [div_mul_eq_mul_div]; gcongr
      _ ≤ |τ| ^ (r + M + 1) * |ωl - ωk| ^ (r + M) /
            (((M + 1).factorial : ℝ) * (r.factorial : ℝ)) := by gcongr
      _ = b r := by simp only [b, mul_pow, pow_add]; ring
  simpa only [Real.norm_eq_abs] using tsum_of_norm_bounded hb hterm

/-! ### Quantitative Taylor Expansion of the Time-Delayed Kuramoto System -/

private lemma hd_sub {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y - g y) (f' - g') x := hf.sub hg

private lemma hd_add {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y + g y) (f' + g') x := hf.add hg

private lemma hd_mul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y * g y) (f' * g x + f x * g') x := hf.mul hg

private lemma hd_cmul {f : ℝ → ℝ} {c f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ c * f y) (c * f') x := hf.const_mul c

private lemma abs_avg_erase_le {N : ℕ} (hN : 1 ≤ N) (k : Fin N) {c B : ℝ}
    (hc : 0 ≤ c) (hB : 0 ≤ B) {f : Fin N → ℝ}
    (hf : ∀ l ∈ Finset.univ.erase k, |f l| ≤ B) :
    |(c / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k, f l| ≤ c * B := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [abs_mul, abs_div, abs_of_nonneg hc, Nat.abs_cast]
  have hsum : |∑ l ∈ Finset.univ.erase k, f l| ≤ (N : ℝ) * B := by
    calc
      |∑ l ∈ Finset.univ.erase k, f l|
        ≤ ∑ l ∈ Finset.univ.erase k, |f l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ Finset.univ.erase k, B := Finset.sum_le_sum hf
      _ = ((Finset.univ.erase k).card : ℝ) * B := by simp
      _ ≤ (N : ℝ) * B := by
          gcongr; exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  calc
    c / (N : ℝ) * |∑ l ∈ Finset.univ.erase k, f l| ≤ c / (N : ℝ) * ((N : ℝ) * B) := by gcongr
    _ = c * B := by field_simp [ne_of_gt hNpos]

private lemma abs_delayKuramotoRHS_sub_omega_le {N : ℕ} (hN : 1 ≤ N) (ω : Fin N → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (τ : ℝ) (θ : ℝ → Fin N → ℝ) (s : ℝ) (k : Fin N) :
    |delayKuramotoRHS N ω ε τ θ s k - ω k| ≤ ε := by
  rw [delayKuramotoRHS_def, add_sub_cancel_left]
  simpa using abs_avg_erase_le hN k hε zero_le_one fun m _ ↦ Real.abs_sin_le_one _

private lemma abs_d1_sub_d1_le {N : ℕ} (hN : 1 ≤ N) (ω : Fin N → ℝ)
    {ε Ωmax : ℝ} (hε : 0 ≤ ε) (hΩ : ∀ l k : Fin N, |ω l - ω k| ≤ Ωmax)
    (τ : ℝ) (θ : ℝ → Fin N → ℝ) (u v : ℝ) (l k : Fin N) :
    |delayKuramotoRHS N ω ε τ θ u l - delayKuramotoRHS N ω ε τ θ v k| ≤ Ωmax + 2 * ε := by
  have h1 := abs_delayKuramotoRHS_sub_omega_le hN ω hε τ θ u l
  have h2 := abs_delayKuramotoRHS_sub_omega_le hN ω hε τ θ v k
  have h3 := hΩ l k
  have hid : delayKuramotoRHS N ω ε τ θ u l - delayKuramotoRHS N ω ε τ θ v k =
      (delayKuramotoRHS N ω ε τ θ u l - ω l) + (ω l - ω k) -
        (delayKuramotoRHS N ω ε τ θ v k - ω k) := by ring
  rw [hid]
  exact (abs_sub _ _).trans
    (by linarith [abs_add_le (delayKuramotoRHS N ω ε τ θ u l - ω l) (ω l - ω k)])

private lemma hd_shift {f : ℝ → ℝ} {f' s τ : ℝ}
    (hf : HasDerivAt f f' (s - τ)) :
    HasDerivAt (fun u ↦ f (u - τ)) f' s := by
  have hsub : HasDerivAt (fun x : ℝ ↦ x - τ) 1 s := (hasDerivAt_id s).sub_const τ
  convert hf.comp s hsub using 1
  · ext x; simp
  · ring

private lemma mvt_bound_Icc {g : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hg : ∀ s ∈ Set.Icc a b, ∃ g', HasDerivAt g g' s ∧ |g'| ≤ M) :
    |g b - g a| ≤ M * (b - a) := by
  have hcont : ContinuousOn g (Set.Icc a b) := fun s hs ↦
    let ⟨_, hgs, _⟩ := hg s hs; hgs.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Icc a b)) := fun s hs ↦
    let ⟨_, hgs, _⟩ := hg s (interior_subset hs); hgs.differentiableAt.differentiableWithinAt
  have hanti1 : AntitoneOn (fun s ↦ g s - M * s) (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (hcont.sub (continuous_const.mul continuous_id).continuousOn)
      (hdiff.sub ((differentiable_id.const_mul M).differentiableOn)) fun s hs ↦ ?_
    obtain ⟨g', hgs, hle⟩ := hg s (interior_subset hs)
    have hd : HasDerivAt (fun x ↦ g x - M * x) (g' - M) s := by
      simpa using hd_sub hgs (hd_cmul (hasDerivAt_id s))
    rw [hd.deriv, sub_nonpos]; exact (le_abs_self g').trans hle
  have hanti2 : AntitoneOn (fun s ↦ -g s - M * s) (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (hcont.neg.sub (continuous_const.mul continuous_id).continuousOn)
      (hdiff.neg.sub ((differentiable_id.const_mul M).differentiableOn)) fun s hs ↦ ?_
    obtain ⟨g', hgs, hle⟩ := hg s (interior_subset hs)
    have hd : HasDerivAt (fun x ↦ -g x - M * x) (-g' - M) s := by
      simpa using hd_sub hgs.neg (hd_cmul (hasDerivAt_id s))
    rw [hd.deriv, sub_nonpos]; exact (neg_le_abs g').trans hle
  have h1 := hanti1 (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have h2 := hanti2 (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  rw [abs_le]; constructor <;> linarith

private lemma taylor2_bound_left {f f' : ℝ → ℝ} {t τ M : ℝ} (hτ : 0 ≤ τ)
    (hf : ∀ s ∈ Set.Icc (t - τ) t, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Set.Icc (t - τ) t, ∃ f'', HasDerivAt f' f'' s ∧ |f''| ≤ M) :
    |f (t - τ) - (f t - τ * f' t)| ≤ M * τ ^ 2 / 2 := by
  let h : ℝ → ℝ := fun s ↦ f s - f t - (s - t) * f' t
  have hh_deriv : ∀ s ∈ Set.Icc (t - τ) t, HasDerivAt h (f' s - f' t) s := fun s hs ↦ by
    simpa [h] using hd_sub ((hf s hs).sub_const (f t))
      (((hasDerivAt_id s).sub_const t).mul_const (f' t))
  have hh_cont : ContinuousOn h (Set.Icc (t - τ) t) :=
    fun s hs ↦ (hh_deriv s hs).continuousAt.continuousWithinAt
  have hbound1 : ∀ s ∈ Set.Icc (t - τ) t, |f' s - f' t| ≤ M * (t - s) := fun s hs ↦ by
    rw [abs_sub_comm]; exact mvt_bound_Icc hs.2 (fun u hu ↦ hf' u ⟨hs.1.trans hu.1, hu.2⟩)
  have hsq_deriv : ∀ s : ℝ, HasDerivAt (fun x ↦ (x - t) ^ 2) (2 * (s - t)) s := fun s ↦ by
    simpa [sq, two_mul] using hd_mul ((hasDerivAt_id s).sub_const t) ((hasDerivAt_id s).sub_const t)
  have hanti1 : AntitoneOn (fun s ↦ M / 2 * (s - t) ^ 2 + h s) (Set.Icc (t - τ) t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (t - τ) t)
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn.add hh_cont)
      (fun s hs ↦ (hd_add (hd_cmul (hsq_deriv s))
        (hh_deriv s (interior_subset hs))).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    have hsIcc := interior_subset hs
    have hd : HasDerivAt (fun x ↦ M / 2 * (x - t) ^ 2 + h x) (M * (s - t) + (f' s - f' t)) s := by
      convert hd_add (hd_cmul (hsq_deriv s)) (hh_deriv s hsIcc) using 1; ring
    rw [hd.deriv]; linarith [(le_abs_self (f' s - f' t)).trans (hbound1 s hsIcc)]
  have hanti2 : AntitoneOn (fun s ↦ M / 2 * (s - t) ^ 2 - h s) (Set.Icc (t - τ) t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (t - τ) t)
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn.sub hh_cont)
      (fun s hs ↦ (hd_sub (hd_cmul (hsq_deriv s))
        (hh_deriv s (interior_subset hs))).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    have hsIcc := interior_subset hs
    have hd : HasDerivAt (fun x ↦ M / 2 * (x - t) ^ 2 - h x) (M * (s - t) - (f' s - f' t)) s := by
      convert hd_sub (hd_cmul (hsq_deriv s)) (hh_deriv s hsIcc) using 1; ring
    rw [hd.deriv]; linarith [(neg_le_abs (f' s - f' t)).trans (hbound1 s hsIcc)]
  have hab : t - τ ≤ t := by linarith
  have hi1 := hanti1 (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have hi2 := hanti2 (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  simp only [h, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_mul, add_zero] at hi1 hi2
  rw [abs_le]; constructor <;> linarith

private lemma taylor3_bound_left {f f' f'' : ℝ → ℝ} {t τ M : ℝ} (hτ : 0 ≤ τ)
    (hf : ∀ s ∈ Set.Icc (t - τ) t, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Set.Icc (t - τ) t, HasDerivAt f' (f'' s) s)
    (hf'' : ∀ s ∈ Set.Icc (t - τ) t, ∃ f''', HasDerivAt f'' f''' s ∧ |f'''| ≤ M) :
    |f (t - τ) - (f t - τ * f' t + τ ^ 2 / 2 * f'' t)| ≤ M * τ ^ 3 / 6 := by
  let h : ℝ → ℝ := fun s ↦ f s - f t - (s - t) * f' t - (s - t) ^ 2 / 2 * f'' t
  let h' : ℝ → ℝ := fun s ↦ f' s - f' t - (s - t) * f'' t
  have hsq_deriv : ∀ s : ℝ, HasDerivAt (fun x ↦ (x - t) ^ 2) (2 * (s - t)) s := fun s ↦ by
    simpa [sq, two_mul] using hd_mul ((hasDerivAt_id s).sub_const t) ((hasDerivAt_id s).sub_const t)
  have hh_deriv : ∀ s ∈ Set.Icc (t - τ) t, HasDerivAt h (h' s) s := fun s hs ↦ by
    have hd := hd_sub (hd_sub ((hf s hs).sub_const (f t))
      (((hasDerivAt_id s).sub_const t).mul_const (f' t)))
      (((hsq_deriv s).div_const 2).mul_const (f'' t))
    have hd' : HasDerivAt (fun y ↦ f y - f t - (id y - t) * f' t - (y - t) ^ 2 / 2 * f'' t)
        (f' s - 1 * f' t - 2 * (s - t) / 2 * f'' t) s := hd
    convert hd' using 1
    · ext y; dsimp only [h, id_eq]
    · dsimp only [h']; ring
  have hh_cont : ContinuousOn h (Set.Icc (t - τ) t) :=
    fun s hs ↦ (hh_deriv s hs).continuousAt.continuousWithinAt
  have hbound1 : ∀ s ∈ Set.Icc (t - τ) t, |h' s| ≤ M / 2 * (t - s) ^ 2 := fun s hs ↦ by
    have hsub := taylor2_bound_left (t := t) (τ := t - s) (by linarith [hs.2])
      (fun u hu ↦ hf' u ⟨by linarith [hs.1, hu.1], hu.2⟩)
      (fun u hu ↦ hf'' u ⟨by linarith [hs.1, hu.1], hu.2⟩)
    rw [sub_sub_cancel] at hsub
    have heq : h' s = f' s - (f' t - (t - s) * f'' t) := by simp only [h']; ring
    rw [heq]; linarith
  have hcu_deriv : ∀ s : ℝ, HasDerivAt (fun x ↦ (x - t) ^ 3) (3 * (s - t) ^ 2) s := fun s ↦ by
    have hd := hd_mul ((hasDerivAt_id s).sub_const t) (hsq_deriv s)
    have hfun : (fun x : ℝ ↦ (x - t) ^ 3) = (fun y : ℝ ↦ (id y - t) * (y - t) ^ 2) := by
      ext y; dsimp only [id_eq]; ring
    rw [hfun]; convert hd using 1; dsimp only [id_eq]; ring
  have hanti1 : AntitoneOn (fun s ↦ -(M / 6) * (s - t) ^ 3 + h s) (Set.Icc (t - τ) t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (t - τ) t)
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 3)).continuousOn.add hh_cont)
      (fun s hs ↦ (hd_add (hd_cmul (hcu_deriv s))
        (hh_deriv s (interior_subset hs))).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    have hsIcc := interior_subset hs
    have hd : HasDerivAt (fun x ↦ -(M / 6) * (x - t) ^ 3 + h x)
        (-(M / 2) * (t - s) ^ 2 + h' s) s := by
      convert hd_add (hd_cmul (hcu_deriv s)) (hh_deriv s hsIcc) using 1; ring
    rw [hd.deriv]; linarith [(le_abs_self (h' s)).trans (hbound1 s hsIcc)]
  have hanti2 : AntitoneOn (fun s ↦ -(M / 6) * (s - t) ^ 3 - h s) (Set.Icc (t - τ) t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (t - τ) t)
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 3)).continuousOn.sub hh_cont)
      (fun s hs ↦ (hd_sub (hd_cmul (hcu_deriv s))
        (hh_deriv s (interior_subset hs))).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    have hsIcc := interior_subset hs
    have hd : HasDerivAt (fun x ↦ -(M / 6) * (x - t) ^ 3 - h x)
        (-(M / 2) * (t - s) ^ 2 - h' s) s := by
      convert hd_sub (hd_cmul (hcu_deriv s)) (hh_deriv s hsIcc) using 1; ring
    rw [hd.deriv]; linarith [(neg_le_abs (h' s)).trans (hbound1 s hsIcc)]
  have hab : t - τ ≤ t := by linarith
  have hi1 := hanti1 (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have hi2 := hanti2 (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  simp only [h, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_mul, zero_div, add_zero] at hi1 hi2
  rw [abs_le]; constructor <;> linarith

private lemma sin_taylor2_bound (α δ : ℝ) :
    |Real.sin (α + δ) - (Real.sin α + Real.cos α * δ)| ≤ δ ^ 2 / 2 := by
  have hsub_d : ∀ c u : ℝ, HasDerivAt (fun x ↦ c - x) (-1) u := fun c u ↦ by
    simpa using hd_sub (hasDerivAt_const u c) (hasDerivAt_id u)
  rcases le_total 0 δ with hpos | hneg
  · have ht := taylor2_bound_left (f := fun u ↦ Real.sin (α + δ - u))
      (f' := fun u ↦ -Real.cos (α + δ - u)) (t := δ) (τ := δ) hpos
      (fun u _ ↦ by convert (hsub_d (α + δ) u).sin using 1; ring)
      (fun u _ ↦ ⟨-Real.sin (α + δ - u),
        by convert (hsub_d (α + δ) u).cos.neg using 1; ring,
        by rw [abs_neg]; exact Real.abs_sin_le_one _⟩)
    have h0 : Real.sin (α + δ - (δ - δ)) -
        (Real.sin (α + δ - δ) - δ * -Real.cos (α + δ - δ)) =
        Real.sin (α + δ) - (Real.sin α + Real.cos α * δ) := by ring_nf
    rw [h0] at ht; linarith
  · have ht := taylor2_bound_left (f := fun u ↦ Real.sin (α + u))
      (f' := fun u ↦ Real.cos (α + u)) (t := 0) (τ := -δ) (by linarith)
      (fun u _ ↦ by simpa using ((hasDerivAt_const u α).add (hasDerivAt_id u)).sin)
      (fun u _ ↦ ⟨-Real.sin (α + u),
        by simpa using ((hasDerivAt_const u α).add (hasDerivAt_id u)).cos,
        by rw [abs_neg]; exact Real.abs_sin_le_one _⟩)
    have h0 : Real.sin (α + (0 - -δ)) - (Real.sin (α + 0) - -δ * Real.cos (α + 0)) =
        Real.sin (α + δ) - (Real.sin α + Real.cos α * δ) := by ring_nf
    have hsq : 1 * (-δ) ^ 2 / 2 = δ ^ 2 / 2 := by ring
    rwa [h0, hsq] at ht

/-- First-order delay-lag estimate along any solution of the time-delayed Kuramoto system
(`main.tex` Appendix A.1, lines 650--655): `|θₖ(t - τ) - (θₖ(t) - ωₖ τ)| ≤ ε τ` and
`|sin(θₖ(t - τ) - θⱼ(t)) - sin(θₖ(t) - θⱼ(t) - ωₖ τ)| ≤ ε τ`. -/
theorem delay_phase_firstOrder_bound {N : ℕ} (hN : 1 ≤ N) (ω : Fin N → ℝ)
    {ε τ t : ℝ} (hε : 0 ≤ ε) (hτ : 0 ≤ τ) {θ : ℝ → Fin N → ℝ}
    (hsol : ∀ s ∈ Set.Icc (t - τ) t, ∀ j : Fin N,
      HasDerivAt (fun u ↦ θ u j) (delayKuramotoRHS N ω ε τ θ s j) s)
    (j k : Fin N) :
    |θ (t - τ) k - (θ t k - ω k * τ)| ≤ ε * τ ∧
      |Real.sin (θ (t - τ) k - θ t j) - Real.sin (θ t k - θ t j - ω k * τ)| ≤ ε * τ := by
  have hmvt := mvt_bound_Icc (g := fun s ↦ θ s k - ω k * s) (a := t - τ) (b := t)
    (by linarith) fun s hs ↦ by
      refine ⟨delayKuramotoRHS N ω ε τ θ s k - ω k, ?_,
        abs_delayKuramotoRHS_sub_omega_le hN ω hε τ θ s k⟩
      simpa using hd_sub (hsol s hs k) (hd_cmul (hasDerivAt_id s))
  have hlag : |θ (t - τ) k - (θ t k - ω k * τ)| ≤ ε * τ := by
    have heq : θ (t - τ) k - (θ t k - ω k * τ) =
        -((θ t k - ω k * t) - (θ (t - τ) k - ω k * (t - τ))) := by ring
    rw [heq, abs_neg]; linarith
  refine ⟨hlag, (Real.abs_sin_sub_sin_le _ _).trans ?_⟩
  have hdiff : (θ (t - τ) k - θ t j) - (θ t k - θ t j - ω k * τ) =
      θ (t - τ) k - (θ t k - ω k * τ) := by ring
  rwa [hdiff]

/-- Second-derivative identity and bound along any solution of the time-delayed Kuramoto
system (`main.tex` Eq. 1 and Appendix A.1, lines 641--642):
`|\ddot{θ}_k(s)| ≤ ε (Ω_max + 2 ε)`. -/
theorem delay_phase_secondDeriv_bound {N : ℕ} (hN : 1 ≤ N) (ω : Fin N → ℝ)
    {ε τ t Ωmax : ℝ} (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hΩ : ∀ l k : Fin N, |ω l - ω k| ≤ Ωmax) {θ : ℝ → Fin N → ℝ}
    (hsol : ∀ s ∈ Set.Icc (t - 2 * τ) t, ∀ j : Fin N,
      HasDerivAt (fun u ↦ θ u j) (delayKuramotoRHS N ω ε τ θ s j) s)
    {s : ℝ} (hs : s ∈ Set.Icc (t - τ) t) (k : Fin N) :
    HasDerivAt (fun u ↦ delayKuramotoRHS N ω ε τ θ u k)
      ((ε / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
        Real.cos (θ (s - τ) l - θ s k) *
          (delayKuramotoRHS N ω ε τ θ (s - τ) l - delayKuramotoRHS N ω ε τ θ s k)) s ∧
    |(ε / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
        Real.cos (θ (s - τ) l - θ s k) *
          (delayKuramotoRHS N ω ε τ θ (s - τ) l - delayKuramotoRHS N ω ε τ θ s k)| ≤
      ε * (Ωmax + 2 * ε) := by
  have hs0 : s ∈ Set.Icc (t - 2 * τ) t := ⟨by linarith [hs.1], hs.2⟩
  have hs1 : s - τ ∈ Set.Icc (t - 2 * τ) t := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨?_, ?_⟩
  · have hsum : HasDerivAt
        (fun u ↦ ∑ l ∈ Finset.univ.erase k, Real.sin (θ (u - τ) l - θ u k))
        (∑ l ∈ Finset.univ.erase k, Real.cos (θ (s - τ) l - θ s k) *
          (delayKuramotoRHS N ω ε τ θ (s - τ) l - delayKuramotoRHS N ω ε τ θ s k)) s := by
      refine HasDerivAt.fun_sum fun l _ ↦ ?_
      exact (hd_sub (hd_shift (hsol (s - τ) hs1 l)) (hsol s hs0 k)).sin
    simpa [delayKuramotoRHS_def] using hd_add (hasDerivAt_const s (ω k)) (hd_cmul hsum)
  · have hΩnn : 0 ≤ Ωmax + 2 * ε := by linarith [abs_nonneg (ω k - ω k), hΩ k k]
    refine abs_avg_erase_le hN k hε hΩnn fun l _ ↦ ?_
    rw [abs_mul]
    calc
      |Real.cos (θ (s - τ) l - θ s k)| *
          |delayKuramotoRHS N ω ε τ θ (s - τ) l - delayKuramotoRHS N ω ε τ θ s k|
        ≤ 1 * (Ωmax + 2 * ε) := mul_le_mul (Real.abs_cos_le_one _)
            (abs_d1_sub_d1_le hN ω hε hΩ τ θ (s - τ) s l k) (abs_nonneg _) zero_le_one
      _ = Ωmax + 2 * ε := one_mul _

private lemma delay_phase_thirdDeriv_bound {N : ℕ} (hN : 1 ≤ N) (ω : Fin N → ℝ)
    {ε τ t Ωmax : ℝ} (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hΩ : ∀ l k : Fin N, |ω l - ω k| ≤ Ωmax) {θ : ℝ → Fin N → ℝ}
    (hsol : ∀ s ∈ Set.Icc (t - 3 * τ) t, ∀ j : Fin N,
      HasDerivAt (fun u ↦ θ u j) (delayKuramotoRHS N ω ε τ θ s j) s)
    {s : ℝ} (hs : s ∈ Set.Icc (t - τ) t) (k : Fin N) :
    ∃ d3 : ℝ, HasDerivAt
      (fun u ↦ (ε / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
        Real.cos (θ (u - τ) l - θ u k) *
          (delayKuramotoRHS N ω ε τ θ (u - τ) l - delayKuramotoRHS N ω ε τ θ u k))
      d3 s ∧ |d3| ≤ ε * (Ωmax + 2 * ε) * (Ωmax + 4 * ε) := by
  let d1 : Fin N → ℝ → ℝ := fun m u ↦ delayKuramotoRHS N ω ε τ θ u m
  let d2 : Fin N → ℝ → ℝ := fun m u ↦ (ε / (N : ℝ)) * ∑ p ∈ Finset.univ.erase m,
    Real.cos (θ (u - τ) p - θ u m) * (d1 p (u - τ) - d1 m u)
  have hsol0 : ∀ u ∈ Set.Icc (t - 2 * τ) t, ∀ m : Fin N,
      HasDerivAt (fun x ↦ θ x m) (d1 m u) u := fun u hu m ↦ hsol u ⟨by linarith [hu.1], hu.2⟩ m
  have hsol1 : ∀ u ∈ Set.Icc ((t - τ) - 2 * τ) (t - τ), ∀ m : Fin N,
      HasDerivAt (fun x ↦ θ x m) (d1 m u) u :=
    fun u hu m ↦ hsol u ⟨by linarith [hu.1], by linarith [hu.2]⟩ m
  have hd2_s := delay_phase_secondDeriv_bound hN ω hε hτ hΩ hsol0 hs k
  have hd2_sτ := fun l ↦ delay_phase_secondDeriv_bound hN ω hε hτ hΩ hsol1 (s := s - τ)
    ⟨by linarith [hs.1], by linarith [hs.2]⟩ l
  have hs0 : s ∈ Set.Icc (t - 3 * τ) t := ⟨by linarith [hs.1], hs.2⟩
  have hs1 : s - τ ∈ Set.Icc (t - 3 * τ) t := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨(ε / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
    (-Real.sin (θ (s - τ) l - θ s k) * (d1 l (s - τ) - d1 k s) ^ 2 +
      Real.cos (θ (s - τ) l - θ s k) * (d2 l (s - τ) - d2 k s)), ?_, ?_⟩
  · have hsum : HasDerivAt
        (fun u ↦ ∑ l ∈ Finset.univ.erase k,
          Real.cos (θ (u - τ) l - θ u k) * (d1 l (u - τ) - d1 k u))
        (∑ l ∈ Finset.univ.erase k,
          (-Real.sin (θ (s - τ) l - θ s k) * (d1 l (s - τ) - d1 k s) ^ 2 +
            Real.cos (θ (s - τ) l - θ s k) * (d2 l (s - τ) - d2 k s))) s := by
      refine HasDerivAt.fun_sum fun l _ ↦ ?_
      have hθl : HasDerivAt (fun u ↦ θ (u - τ) l) (d1 l (s - τ)) s :=
        hd_shift (hsol (s - τ) hs1 l)
      have hd1l : HasDerivAt (fun u ↦ d1 l (u - τ)) (d2 l (s - τ)) s :=
        hd_shift (hd2_sτ l).1
      convert hd_mul ((hd_sub hθl (hsol s hs0 k)).cos) (hd_sub hd1l hd2_s.1) using 1; ring
    exact hd_cmul hsum
  · have hΩnn : 0 ≤ Ωmax := le_trans (abs_nonneg (ω k - ω k)) (hΩ k k)
    rw [mul_assoc]
    refine abs_avg_erase_le hN k hε (by positivity) fun l _ ↦ ?_
    have hd1_diff := abs_d1_sub_d1_le hN ω hε hΩ τ θ (s - τ) s l k
    have hd2_diff : |d2 l (s - τ) - d2 k s| ≤ 2 * (ε * (Ωmax + 2 * ε)) :=
      (abs_sub _ _).trans (by linarith [(hd2_sτ l).2, hd2_s.2])
    have htri := abs_add_le
      (-Real.sin (θ (s - τ) l - θ s k) * (d1 l (s - τ) - d1 k s) ^ 2)
      (Real.cos (θ (s - τ) l - θ s k) * (d2 l (s - τ) - d2 k s))
    simp only [abs_mul, abs_neg, abs_pow] at htri
    calc
      |-Real.sin (θ (s - τ) l - θ s k) * (d1 l (s - τ) - d1 k s) ^ 2 +
          Real.cos (θ (s - τ) l - θ s k) * (d2 l (s - τ) - d2 k s)|
        ≤ |Real.sin (θ (s - τ) l - θ s k)| * |d1 l (s - τ) - d1 k s| ^ 2 +
            |Real.cos (θ (s - τ) l - θ s k)| * |d2 l (s - τ) - d2 k s| := htri
      _ ≤ 1 * (Ωmax + 2 * ε) ^ 2 + 1 * (2 * (ε * (Ωmax + 2 * ε))) := by
          gcongr; exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
      _ = (Ωmax + 2 * ε) * (Ωmax + 4 * ε) := by ring

/-- Quantitative `O(ε³ + ε² τ³ Ω_max²)` approximation of the time-delayed Kuramoto right-hand
side (`main.tex` Eq. 1) by the second-order higher-order Kuramoto right-hand side
(`main.tex` Eq. 3). -/
theorem delayKuramoto_secondOrder_approx {N : ℕ} (hN : 1 ≤ N) (ω : Fin N → ℝ)
    {ε τ t Ωmax : ℝ} (hε : 0 ≤ ε) (hτ : 0 ≤ τ)
    (hΩ : ∀ l k : Fin N, |ω l - ω k| ≤ Ωmax) {θ : ℝ → Fin N → ℝ}
    (hsol : ∀ s ∈ Set.Icc (t - 3 * τ) t, ∀ j : Fin N,
      HasDerivAt (fun u ↦ θ u j) (delayKuramotoRHS N ω ε τ θ s j) s)
    (j : Fin N) :
    |delayKuramotoRHS N ω ε τ θ t j - secondOrderKuramotoRHS N ω ε τ (θ t) j| ≤
      ε ^ 3 * τ ^ 2 * (5 / 2 + 3 / 2 * τ * Ωmax + 7 / 3 * ε * τ) +
        1 / 6 * ε ^ 2 * τ ^ 3 * Ωmax ^ 2 * (1 + Real.exp (τ * Ωmax)) := by
  have hΩnn : 0 ≤ Ωmax := le_trans (abs_nonneg (ω j - ω j)) (hΩ j j)
  have hsol2 : ∀ s ∈ Set.Icc (t - 2 * τ) t, ∀ m : Fin N,
      HasDerivAt (fun u ↦ θ u m) (delayKuramotoRHS N ω ε τ θ s m) s :=
    fun s hs m ↦ hsol s ⟨by linarith [hs.1], hs.2⟩ m
  have hsol1 : ∀ s ∈ Set.Icc (t - τ) t, ∀ m : Fin N,
      HasDerivAt (fun u ↦ θ u m) (delayKuramotoRHS N ω ε τ θ s m) s :=
    fun s hs m ↦ hsol s ⟨by linarith [hs.1], hs.2⟩ m
  let α : Fin N → Fin N → ℝ := fun a b ↦ θ t a - θ t b - ω a * τ
  let δ : Fin N → ℝ := fun k ↦ θ (t - τ) k - (θ t k - ω k * τ)
  let δlin : Fin N → ℝ := fun k ↦
    -(ε * τ / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k, Real.sin (α l k) +
      (ε * τ ^ 2 / (2 * (N : ℝ))) * ∑ l ∈ Finset.univ.erase k,
        Real.cos (α l k) * (ω l - ω k)
  let K : Fin N → Fin N → ℝ := fun l k ↦
    -Real.sin (α l k) * freqKernelSin τ (ω l) (ω k) +
      Real.cos (α l k) * freqKernelCos τ (ω l) (ω k)
  let Klin : Fin N → Fin N → ℝ := fun l k ↦
    -τ * Real.sin (α l k) + τ ^ 2 / 2 * (ω l - ω k) * Real.cos (α l k)
  have hδ_le : ∀ k : Fin N, |δ k| ≤ ε * τ :=
    fun k ↦ (delay_phase_firstOrder_bound hN ω hε hτ hsol1 j k).1
  have hδ_diff : ∀ k : Fin N, |δ k - δlin k| ≤
      ε ^ 2 * τ ^ 2 * (2 + 1 / 2 * τ * Ωmax + ε * τ) +
        1 / 6 * ε * τ ^ 3 * (Ωmax + 2 * ε) * (Ωmax + 4 * ε) := by
    intro k
    let d1 : ℝ → ℝ := fun s ↦ delayKuramotoRHS N ω ε τ θ s k
    let d2 : ℝ → ℝ := fun s ↦ (ε / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
      Real.cos (θ (s - τ) l - θ s k) *
        (delayKuramotoRHS N ω ε τ θ (s - τ) l - delayKuramotoRHS N ω ε τ θ s k)
    have htay := taylor3_bound_left (f := fun s ↦ θ s k) (f' := d1) (f'' := d2)
      hτ (fun s hs ↦ hsol1 s hs k)
      (fun s hs ↦ (delay_phase_secondDeriv_bound hN ω hε hτ hΩ hsol2 hs k).1)
      (fun s hs ↦ delay_phase_thirdDeriv_bound hN ω hε hτ hΩ hsol hs k)
    have hb_s1 : |(ε * τ / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
        (Real.sin (θ (t - τ) l - θ t k) - Real.sin (α l k))| ≤ (ε * τ) * (ε * τ) :=
      abs_avg_erase_le hN k (by positivity) (by positivity) fun l _ ↦
        (delay_phase_firstOrder_bound hN ω hε hτ hsol1 k l).2
    have hb_s2 : |(ε * τ ^ 2 / 2 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
        (Real.cos (θ (t - τ) l - θ t k) *
          (delayKuramotoRHS N ω ε τ θ (t - τ) l - delayKuramotoRHS N ω ε τ θ t k) -
          Real.cos (α l k) * (ω l - ω k))| ≤
        (ε * τ ^ 2 / 2) * (ε * τ * (Ωmax + 2 * ε) + 2 * ε) := by
      refine abs_avg_erase_le hN k (by positivity) (by positivity) fun l _ ↦ ?_
      have hcos_le : |Real.cos (θ (t - τ) l - θ t k) - Real.cos (α l k)| ≤ ε * τ := by
        refine (Real.abs_cos_sub_cos_le _ _).trans ?_
        have hsub : (θ (t - τ) l - θ t k) - α l k = δ l := by simp only [α, δ]; ring
        rw [hsub]; exact hδ_le l
      have hd_diff : |(delayKuramotoRHS N ω ε τ θ (t - τ) l -
          delayKuramotoRHS N ω ε τ θ t k) - (ω l - ω k)| ≤ 2 * ε := by
        have hid : (delayKuramotoRHS N ω ε τ θ (t - τ) l -
            delayKuramotoRHS N ω ε τ θ t k) - (ω l - ω k) =
            (delayKuramotoRHS N ω ε τ θ (t - τ) l - ω l) -
              (delayKuramotoRHS N ω ε τ θ t k - ω k) := by ring
        rw [hid]
        exact (abs_sub _ _).trans (by
          linarith [abs_delayKuramotoRHS_sub_omega_le hN ω hε τ θ (t - τ) l,
            abs_delayKuramotoRHS_sub_omega_le hN ω hε τ θ t k])
      have hd_bound := abs_d1_sub_d1_le hN ω hε hΩ τ θ (t - τ) t l k
      have hid2 : Real.cos (θ (t - τ) l - θ t k) *
          (delayKuramotoRHS N ω ε τ θ (t - τ) l - delayKuramotoRHS N ω ε τ θ t k) -
          Real.cos (α l k) * (ω l - ω k) =
          (Real.cos (θ (t - τ) l - θ t k) - Real.cos (α l k)) *
            (delayKuramotoRHS N ω ε τ θ (t - τ) l - delayKuramotoRHS N ω ε τ θ t k) +
          Real.cos (α l k) *
            ((delayKuramotoRHS N ω ε τ θ (t - τ) l -
              delayKuramotoRHS N ω ε τ θ t k) - (ω l - ω k)) := by ring
      rw [hid2]
      have htri2 := abs_add_le
        ((Real.cos (θ (t - τ) l - θ t k) - Real.cos (α l k)) *
          (delayKuramotoRHS N ω ε τ θ (t - τ) l - delayKuramotoRHS N ω ε τ θ t k))
        (Real.cos (α l k) *
          ((delayKuramotoRHS N ω ε τ θ (t - τ) l -
            delayKuramotoRHS N ω ε τ θ t k) - (ω l - ω k)))
      simp only [abs_mul] at htri2
      calc
        |(Real.cos (θ (t - τ) l - θ t k) - Real.cos (α l k)) *
            (delayKuramotoRHS N ω ε τ θ (t - τ) l - delayKuramotoRHS N ω ε τ θ t k) +
          Real.cos (α l k) *
            ((delayKuramotoRHS N ω ε τ θ (t - τ) l -
              delayKuramotoRHS N ω ε τ θ t k) - (ω l - ω k))|
          ≤ |Real.cos (θ (t - τ) l - θ t k) - Real.cos (α l k)| *
              |delayKuramotoRHS N ω ε τ θ (t - τ) l - delayKuramotoRHS N ω ε τ θ t k| +
            |Real.cos (α l k)| *
              |(delayKuramotoRHS N ω ε τ θ (t - τ) l -
                delayKuramotoRHS N ω ε τ θ t k) - (ω l - ω k)| := htri2
        _ ≤ (ε * τ) * (Ωmax + 2 * ε) + 1 * (2 * ε) := by
            gcongr; exact Real.abs_cos_le_one _
        _ = ε * τ * (Ωmax + 2 * ε) + 2 * ε := by ring
    have hd1t : d1 t = ω k + (ε / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
        Real.sin (θ (t - τ) l - θ t k) := delayKuramotoRHS_def N ω ε τ θ t k
    have hsplit : δ k - δlin k =
        (θ (t - τ) k - (θ t k - τ * d1 t + τ ^ 2 / 2 * d2 t)) -
        (ε * τ / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
          (Real.sin (θ (t - τ) l - θ t k) - Real.sin (α l k)) +
        (ε * τ ^ 2 / 2 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
          (Real.cos (θ (t - τ) l - θ t k) *
            (delayKuramotoRHS N ω ε τ θ (t - τ) l - delayKuramotoRHS N ω ε τ θ t k) -
            Real.cos (α l k) * (ω l - ω k)) := by
      simp only [δ, δlin, hd1t, d2, Finset.sum_sub_distrib]; ring
    rw [hsplit]
    have htri3 :
        |(θ (t - τ) k - (θ t k - τ * d1 t + τ ^ 2 / 2 * d2 t)) -
            (ε * τ / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
              (Real.sin (θ (t - τ) l - θ t k) - Real.sin (α l k)) +
            (ε * τ ^ 2 / 2 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
              (Real.cos (θ (t - τ) l - θ t k) *
                (delayKuramotoRHS N ω ε τ θ (t - τ) l - delayKuramotoRHS N ω ε τ θ t k) -
                Real.cos (α l k) * (ω l - ω k))| ≤
          |θ (t - τ) k - (θ t k - τ * d1 t + τ ^ 2 / 2 * d2 t)| +
              |(ε * τ / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
                (Real.sin (θ (t - τ) l - θ t k) - Real.sin (α l k))| +
              |(ε * τ ^ 2 / 2 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
                (Real.cos (θ (t - τ) l - θ t k) *
                  (delayKuramotoRHS N ω ε τ θ (t - τ) l - delayKuramotoRHS N ω ε τ θ t k) -
                  Real.cos (α l k) * (ω l - ω k))| := by
      have h_a1 := abs_add_le
        ((θ (t - τ) k - (θ t k - τ * d1 t + τ ^ 2 / 2 * d2 t)) -
          (ε * τ / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
            (Real.sin (θ (t - τ) l - θ t k) - Real.sin (α l k)))
        ((ε * τ ^ 2 / 2 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
          (Real.cos (θ (t - τ) l - θ t k) *
            (delayKuramotoRHS N ω ε τ θ (t - τ) l - delayKuramotoRHS N ω ε τ θ t k) -
            Real.cos (α l k) * (ω l - ω k)))
      have h_a2 := abs_sub
        (θ (t - τ) k - (θ t k - τ * d1 t + τ ^ 2 / 2 * d2 t))
        ((ε * τ / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
          (Real.sin (θ (t - τ) l - θ t k) - Real.sin (α l k)))
      linarith
    calc
      |(θ (t - τ) k - (θ t k - τ * d1 t + τ ^ 2 / 2 * d2 t)) -
          (ε * τ / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
            (Real.sin (θ (t - τ) l - θ t k) - Real.sin (α l k)) +
          (ε * τ ^ 2 / 2 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
            (Real.cos (θ (t - τ) l - θ t k) *
              (delayKuramotoRHS N ω ε τ θ (t - τ) l - delayKuramotoRHS N ω ε τ θ t k) -
              Real.cos (α l k) * (ω l - ω k))|
        ≤ |θ (t - τ) k - (θ t k - τ * d1 t + τ ^ 2 / 2 * d2 t)| +
            |(ε * τ / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
              (Real.sin (θ (t - τ) l - θ t k) - Real.sin (α l k))| +
            |(ε * τ ^ 2 / 2 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
              (Real.cos (θ (t - τ) l - θ t k) *
                (delayKuramotoRHS N ω ε τ θ (t - τ) l - delayKuramotoRHS N ω ε τ θ t k) -
                Real.cos (α l k) * (ω l - ω k))| := htri3
      _ ≤ ε * (Ωmax + 2 * ε) * (Ωmax + 4 * ε) * τ ^ 3 / 6 +
            (ε * τ) * (ε * τ) + (ε * τ ^ 2 / 2) * (ε * τ * (Ωmax + 2 * ε) + 2 * ε) :=
          add_le_add (add_le_add htay hb_s1) hb_s2
      _ = ε ^ 2 * τ ^ 2 * (2 + 1 / 2 * τ * Ωmax + ε * τ) +
            1 / 6 * ε * τ ^ 3 * (Ωmax + 2 * ε) * (Ωmax + 4 * ε) := by ring
  have hK_diff : ∀ l k : Fin N, |K l k - Klin l k| ≤
      1 / 6 * τ ^ 3 * Ωmax ^ 2 * Real.exp (τ * Ωmax) := by
    intro l k
    have hp := appendixA1_partial_sum_bound τ (ω l) (ω k) (α l k) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, pow_one, mul_one, one_mul, div_one, zero_add] at hp
    have him0 : (Complex.exp (Complex.I * (α l k : ℂ))).im = Real.sin (α l k) := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_im]
    have him1 : (Complex.I * ((ω l - ω k : ℝ) : ℂ) *
        Complex.exp (Complex.I * (α l k : ℂ))).im = (ω l - ω k) * Real.cos (α l k) := by
      have hz1 : Complex.I * ((ω l - ω k : ℝ) : ℂ) * Complex.exp (Complex.I * (α l k : ℂ)) =
          ((ω l - ω k : ℝ) : ℂ) * (Complex.exp ((α l k : ℂ) * Complex.I) * Complex.I) := by ring
      rw [hz1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [him0, him1, abs_of_nonneg hτ] at hp
    norm_num at hp
    have heq : -(Real.sin (α l k) * freqKernelSin τ (ω l) (ω k)) +
        Real.cos (α l k) * freqKernelCos τ (ω l) (ω k) -
        (-(τ * Real.sin (α l k)) + τ ^ 2 / 2 * ((ω l - ω k) * Real.cos (α l k))) =
        K l k - Klin l k := by simp only [K, Klin]; ring
    rw [heq] at hp
    rw [← sq_abs (ω l - ω k)] at hp
    have hΩlk := hΩ l k
    calc
      |K l k - Klin l k| ≤ τ ^ 3 * |ω l - ω k| ^ 2 / 6 * Real.exp (τ * |ω l - ω k|) := hp
      _ ≤ τ ^ 3 * Ωmax ^ 2 / 6 * Real.exp (τ * Ωmax) := by gcongr
      _ = 1 / 6 * τ ^ 3 * Ωmax ^ 2 * Real.exp (τ * Ωmax) := by ring
  have hmain : delayKuramotoRHS N ω ε τ θ t j - secondOrderKuramotoRHS N ω ε τ (θ t) j =
      (ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j,
        (Real.sin (θ (t - τ) k - θ t j) - (Real.sin (α k j) + Real.cos (α k j) * δ k)) +
      (ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.cos (α k j) * (δ k - δlin k) +
      (ε ^ 2 / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, (1 / (N : ℝ)) *
        ∑ l ∈ Finset.univ.erase k, Real.cos (α k j) * (Klin l k - K l k) := by
    rw [delayKuramotoRHS_def, secondOrderKuramotoRHS_def]
    have hω_cancel : ∀ a b : ℝ, ω j + a - (ω j + b) = a - b := fun _ _ ↦ by ring
    rw [sub_add_eq_sub_sub, hω_cancel]
    have hS1 : (ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.sin (θ (t - τ) k - θ t j) -
        (ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.sin (α k j) -
        (ε ^ 2 / (N : ℝ) ^ 2) * ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k,
          Real.cos (α k j) * K l k =
        ∑ k ∈ Finset.univ.erase j, (ε / (N : ℝ) * Real.sin (θ (t - τ) k - θ t j) -
          ε / (N : ℝ) * Real.sin (α k j) -
          ∑ l ∈ Finset.univ.erase k, ε ^ 2 / (N : ℝ) ^ 2 * (Real.cos (α k j) * K l k)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hS2 : (ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j,
          (Real.sin (θ (t - τ) k - θ t j) - (Real.sin (α k j) + Real.cos (α k j) * δ k)) +
        (ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.cos (α k j) * (δ k - δlin k) +
        (ε ^ 2 / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, (1 / (N : ℝ)) *
          ∑ l ∈ Finset.univ.erase k, Real.cos (α k j) * (Klin l k - K l k) =
        ∑ k ∈ Finset.univ.erase j,
          (ε / (N : ℝ) * (Real.sin (θ (t - τ) k - θ t j) -
            (Real.sin (α k j) + Real.cos (α k j) * δ k)) +
          ε / (N : ℝ) * (Real.cos (α k j) * (δ k - δlin k)) +
          ∑ l ∈ Finset.univ.erase k,
            ε ^ 2 / (N : ℝ) * (1 / (N : ℝ) * (Real.cos (α k j) * (Klin l k - K l k)))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    change (ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.sin (θ (t - τ) k - θ t j) -
        (ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.sin (α k j) -
        (ε ^ 2 / (N : ℝ) ^ 2) * ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k,
          Real.cos (α k j) * K l k = _
    rw [hS1, hS2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hδlin : δlin k =
        ∑ l ∈ Finset.univ.erase k,
          (-(ε * τ / (N : ℝ)) * Real.sin (α l k) +
            ε * τ ^ 2 / (2 * (N : ℝ)) * (Real.cos (α l k) * (ω l - ω k))) := by
      simp only [δlin, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsub_K : ∑ l ∈ Finset.univ.erase k,
          ε ^ 2 / (N : ℝ) * (1 / (N : ℝ) * (Real.cos (α k j) * (Klin l k - K l k))) +
        ∑ l ∈ Finset.univ.erase k,
          ε ^ 2 / (N : ℝ) ^ 2 * (Real.cos (α k j) * K l k) =
        ∑ l ∈ Finset.univ.erase k,
          ε ^ 2 / (N : ℝ) ^ 2 * (Real.cos (α k j) * Klin l k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
    have hδlin2 : ε / (N : ℝ) * (Real.cos (α k j) * δlin k) =
        ∑ l ∈ Finset.univ.erase k,
          ε ^ 2 / (N : ℝ) ^ 2 * (Real.cos (α k j) * Klin l k) := by
      rw [hδlin, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Klin]; ring
    linarith [hsub_K, hδlin2]
  have hb1 : |(ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j,
      (Real.sin (θ (t - τ) k - θ t j) - (Real.sin (α k j) + Real.cos (α k j) * δ k))| ≤
      ε * ((ε * τ) ^ 2 / 2) := by
    refine abs_avg_erase_le hN j hε (by positivity) fun k _ ↦ ?_
    have harg : θ (t - τ) k - θ t j = α k j + δ k := by simp only [α, δ]; ring
    rw [harg]
    refine (sin_taylor2_bound (α k j) (δ k)).trans ?_
    have hδsq : (δ k) ^ 2 ≤ (ε * τ) ^ 2 := by
      rw [← sq_abs (δ k), sq_le_sq, abs_abs, abs_of_nonneg (mul_nonneg hε hτ)]
      exact hδ_le k
    gcongr
  have hb2 : |(ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.cos (α k j) * (δ k - δlin k)| ≤
      ε * (ε ^ 2 * τ ^ 2 * (2 + 1 / 2 * τ * Ωmax + ε * τ) +
        1 / 6 * ε * τ ^ 3 * (Ωmax + 2 * ε) * (Ωmax + 4 * ε)) := by
    refine abs_avg_erase_le hN j hε (by positivity) fun k _ ↦ ?_
    rw [abs_mul]
    calc
      |Real.cos (α k j)| * |δ k - δlin k|
        ≤ 1 * (ε ^ 2 * τ ^ 2 * (2 + 1 / 2 * τ * Ωmax + ε * τ) +
            1 / 6 * ε * τ ^ 3 * (Ωmax + 2 * ε) * (Ωmax + 4 * ε)) :=
          mul_le_mul (Real.abs_cos_le_one _) (hδ_diff k) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hb3 : |(ε ^ 2 / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, (1 / (N : ℝ)) *
      ∑ l ∈ Finset.univ.erase k, Real.cos (α k j) * (Klin l k - K l k)| ≤
      ε ^ 2 * (1 / 6 * τ ^ 3 * Ωmax ^ 2 * Real.exp (τ * Ωmax)) := by
    refine abs_avg_erase_le hN j (sq_nonneg ε) (by positivity) fun k _ ↦ ?_
    have hsub := abs_avg_erase_le hN k zero_le_one
      (B := 1 / 6 * τ ^ 3 * Ωmax ^ 2 * Real.exp (τ * Ωmax)) (by positivity)
      (f := fun l ↦ Real.cos (α k j) * (Klin l k - K l k)) fun l _ ↦ by
        rw [abs_mul, abs_sub_comm]
        calc
          |Real.cos (α k j)| * |K l k - Klin l k|
            ≤ 1 * (1 / 6 * τ ^ 3 * Ωmax ^ 2 * Real.exp (τ * Ωmax)) :=
              mul_le_mul (Real.abs_cos_le_one _) (hK_diff l k) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
    simpa [one_div, one_mul] using hsub
  have hsum_le :
      |delayKuramotoRHS N ω ε τ θ t j - secondOrderKuramotoRHS N ω ε τ (θ t) j| ≤
        ε * ((ε * τ) ^ 2 / 2) +
          ε * (ε ^ 2 * τ ^ 2 * (2 + 1 / 2 * τ * Ωmax + ε * τ) +
            1 / 6 * ε * τ ^ 3 * (Ωmax + 2 * ε) * (Ωmax + 4 * ε)) +
          ε ^ 2 * (1 / 6 * τ ^ 3 * Ωmax ^ 2 * Real.exp (τ * Ωmax)) := by
    rw [hmain]
    have htri1 := abs_add_le
      ((ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j,
          (Real.sin (θ (t - τ) k - θ t j) - (Real.sin (α k j) + Real.cos (α k j) * δ k)) +
        (ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.cos (α k j) * (δ k - δlin k))
      ((ε ^ 2 / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, (1 / (N : ℝ)) *
        ∑ l ∈ Finset.univ.erase k, Real.cos (α k j) * (Klin l k - K l k))
    have htri2 := abs_add_le
      ((ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j,
        (Real.sin (θ (t - τ) k - θ t j) - (Real.sin (α k j) + Real.cos (α k j) * δ k)))
      ((ε / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.cos (α k j) * (δ k - δlin k))
    linarith
  have hpoly :
      (ε ^ 3 * τ ^ 2 * (5 / 2 + 3 / 2 * τ * Ωmax + 7 / 3 * ε * τ) +
        1 / 6 * ε ^ 2 * τ ^ 3 * Ωmax ^ 2 * (1 + Real.exp (τ * Ωmax))) -
      (ε * ((ε * τ) ^ 2 / 2) +
        ε * (ε ^ 2 * τ ^ 2 * (2 + 1 / 2 * τ * Ωmax + ε * τ) +
          1 / 6 * ε * τ ^ 3 * (Ωmax + 2 * ε) * (Ωmax + 4 * ε)) +
        ε ^ 2 * (1 / 6 * τ ^ 3 * Ωmax ^ 2 * Real.exp (τ * Ωmax))) = 0 := by ring
  linarith

/-! ### Exact Analytic Taylor-Jet Coefficient Matching -/

private lemma integral_sin_linear (τ ωl ωk φ t : ℝ) :
    ∃ F : ℝ → ℝ, (∀ s : ℝ, HasDerivAt F (Real.sin (φ + (ωl - ωk) * s)) s) ∧
      F t - F (t - τ) =
        Real.sin (φ + (ωl - ωk) * t) * freqKernelSin τ ωl ωk -
          Real.cos (φ + (ωl - ωk) * t) * freqKernelCos τ ωl ωk := by
  by_cases h : ωl = ωk
  · subst h
    refine ⟨fun s ↦ Real.sin φ * s, fun s ↦ ?_, ?_⟩
    · simpa using hd_cmul (hasDerivAt_id s)
    · simp only [sub_self, zero_mul, add_zero, freqKernelSin_self, freqKernelCos_self,
        mul_zero, sub_zero]; ring
  · have hd : ωl - ωk ≠ 0 := sub_ne_zero.mpr h
    refine ⟨fun s ↦ -Real.cos (φ + (ωl - ωk) * s) / (ωl - ωk), fun s ↦ ?_, ?_⟩
    · have harg : HasDerivAt (fun x ↦ φ + (ωl - ωk) * x) (ωl - ωk) s := by
        simpa using hd_add (hasDerivAt_const s φ) (hd_cmul (hasDerivAt_id s))
      convert harg.cos.neg.div_const (ωl - ωk) using 1; field_simp [hd]
    · change -Real.cos (φ + (ωl - ωk) * t) / (ωl - ωk) -
          -Real.cos (φ + (ωl - ωk) * (t - τ)) / (ωl - ωk) =
        Real.sin (φ + (ωl - ωk) * t) * freqKernelSin τ ωl ωk -
          Real.cos (φ + (ωl - ωk) * t) * freqKernelCos τ ωl ωk
      rw [freqKernelSin_of_ne τ h, freqKernelCos_of_ne τ h]
      have harg : φ + (ωl - ωk) * (t - τ) = (φ + (ωl - ωk) * t) - (ωl - ωk) * τ := by ring
      rw [harg, Real.cos_sub]; field_simp [hd]; ring

private lemma second_deriv_eq_of_littleO_sq_pos {Δ : ℝ → ℝ} {d2 : ℝ} (hd2 : 0 < d2)
    (hΔ0 : Δ 0 = 0) (hΔ1 : HasDerivAt Δ 0 0) (hΔ2 : HasDerivAt (deriv Δ) d2 0)
    (hlim : Tendsto (fun ε ↦ Δ ε / ε ^ 2) (nhdsWithin 0 {0}ᶜ) (𝓝 0)) : False := by
  have hd0 : deriv Δ 0 = 0 := hΔ1.deriv
  have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hΔ2
  rw [Metric.tendsto_nhdsWithin_nhds] at hsl
  obtain ⟨δ, hδ, hball⟩ := hsl (d2 / 2) (half_pos hd2)
  have hpos_half : ∀ ε ∈ Set.Ioo 0 δ, d2 / 2 * ε ≤ deriv Δ ε := by
    intro ε hε
    have hb := hball (ne_of_gt hε.1) (by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2)
    rw [Real.dist_eq, zero_add, hd0, sub_zero, smul_eq_mul, abs_lt] at hb
    have hmul := mul_lt_mul_of_pos_left (by linarith [hb.1] : d2 / 2 < ε⁻¹ * deriv Δ ε) hε.1
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hε.1), one_mul] at hmul; linarith
  have hdiff_Ioo : ∀ ε ∈ Set.Ioo 0 δ, DifferentiableAt ℝ Δ ε := by
    intro ε hε; by_contra hnd
    have := hpos_half ε hε; rw [deriv_zero_of_not_differentiableAt hnd] at this; nlinarith [hε.1]
  have hdiff_Icc : ∀ r ∈ Set.Ioo 0 δ, DifferentiableOn ℝ Δ (Set.Icc 0 r) := by
    intro r hr x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · exact hΔ1.differentiableAt.differentiableWithinAt
    · exact (hdiff_Ioo x ⟨hxpos, hx.2.trans_lt hr.2⟩).differentiableWithinAt
  have hquot : ∀ r ∈ Set.Ioo 0 δ, d2 / 4 ≤ |Δ r / r ^ 2| := by
    intro r hr
    have hsq_d : ∀ x : ℝ, HasDerivAt (fun y ↦ y ^ 2) (2 * x) x := fun x ↦ by
      simpa [sq, two_mul] using hd_mul (hasDerivAt_id x) (hasDerivAt_id x)
    have hanti : AntitoneOn (fun x ↦ d2 / 4 * x ^ 2 - Δ x) (Set.Icc 0 r) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
        ((continuous_const.mul (continuous_id.pow 2)).continuousOn.sub
          (hdiff_Icc r hr).continuousOn)
        (DifferentiableOn.sub
          (fun x _ ↦ (hd_cmul (hsq_d x)).differentiableAt.differentiableWithinAt)
          ((hdiff_Icc r hr).mono interior_subset)) fun x hx ↦ ?_
      have hx' : x ∈ Set.Ioo 0 r := by simpa [interior_Icc] using hx
      have hxIoo : x ∈ Set.Ioo 0 δ := ⟨hx'.1, hx'.2.trans hr.2⟩
      have hd : HasDerivAt (fun y ↦ d2 / 4 * y ^ 2 - Δ y) (d2 / 2 * x - deriv Δ x) x := by
        convert hd_sub (hd_cmul (hsq_d x)) (hdiff_Ioo x hxIoo).hasDerivAt using 1; ring
      rw [hd.deriv]; linarith [hpos_half x hxIoo]
    have hle := hanti (Set.left_mem_Icc.mpr (le_of_lt hr.1))
      (Set.right_mem_Icc.mpr (le_of_lt hr.1)) (le_of_lt hr.1)
    simp only [hΔ0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hle
    rw [abs_div, abs_of_pos (sq_pos_of_pos hr.1), le_div_iff₀ (sq_pos_of_pos hr.1)]
    linarith [le_abs_self (Δ r)]
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨δ₂, hδ₂, hball₂⟩ := hlim (d2 / 4) (by positivity)
  let r := min (δ / 2) (δ₂ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ) (half_pos hδ₂)
  have hb₂ := hball₂ (ne_of_gt hr_pos)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂))
  rw [Real.dist_eq, sub_zero] at hb₂
  linarith [hquot r ⟨hr_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)⟩]

/-- Exact Taylor-jet matching (`main.tex` Eqs. 1--3 and Appendix A.1): along any family of
solutions `θ ε s` with unperturbed trajectory `θ 0 s j = θ₀ j + ω j * s` and first-order
perturbation `θ₁` solving the linearized DDE, the difference between `delayKuramotoRHS` and
`secondOrderKuramotoRHS` is `o(ε²)` as `ε → 0`, and their `ε⁰`, `ε¹`, and `ε²` Taylor
coefficients at `ε = 0` agree identically. -/
theorem delayKuramoto_analytic_jet_coeff (N : ℕ) (ω : Fin N → ℝ) (τ t : ℝ)
    (θ₀ : Fin N → ℝ) (θ : ℝ → ℝ → Fin N → ℝ) (θ₁ : ℝ → Fin N → ℝ)
    (hθ₀ : ∀ s j, θ 0 s j = θ₀ j + ω j * s)
    (hθ₁ : ∀ s j, HasDerivAt (fun ε ↦ θ ε s j) (θ₁ s j) 0)
    (hlin : ∀ s k, HasDerivAt (fun u ↦ θ₁ u k)
      ((1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
        Real.sin (θ₀ l + ω l * (s - τ) - (θ₀ k + ω k * s))) s)
    (j : Fin N) :
    Tendsto (fun ε ↦
      (delayKuramotoRHS N ω ε τ (θ ε) t j - secondOrderKuramotoRHS N ω ε τ (θ ε t) j) /
        ε ^ 2) (nhdsWithin 0 {0}ᶜ) (𝓝 0) ∧
    (∀ d1F d2F d1S d2S : ℝ,
      (∀ᶠ ε in 𝓝 0, ∀ s k, DifferentiableAt ℝ (fun u ↦ θ u s k) ε) →
      HasDerivAt (fun ε ↦ delayKuramotoRHS N ω ε τ (θ ε) t j) d1F 0 →
      HasDerivAt (deriv (fun ε ↦ delayKuramotoRHS N ω ε τ (θ ε) t j)) d2F 0 →
      HasDerivAt (fun ε ↦ secondOrderKuramotoRHS N ω ε τ (θ ε t) j) d1S 0 →
      HasDerivAt (deriv (fun ε ↦ secondOrderKuramotoRHS N ω ε τ (θ ε t) j)) d2S 0 →
      delayKuramotoRHS N ω 0 τ (θ 0) t j = secondOrderKuramotoRHS N ω 0 τ (θ 0 t) j ∧
        d1F = d1S ∧ d2F = d2S) := by
  let α0 : Fin N → Fin N → ℝ := fun a b ↦ θ 0 t a - θ 0 t b - ω a * τ
  have hθ₁_lag : ∀ k : Fin N, θ₁ t k - θ₁ (t - τ) k =
      (1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
        (Real.sin (α0 l k) * freqKernelSin τ (ω l) (ω k) -
          Real.cos (α0 l k) * freqKernelCos τ (ω l) (ω k)) := by
    intro k
    choose F hF_deriv hF_diff using fun l ↦
      integral_sin_linear τ (ω l) (ω k) (θ₀ l - θ₀ k - ω l * τ) t
    let G : ℝ → ℝ := fun s ↦ θ₁ s k - (1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k, F l s
    have hG_zero : ∀ s : ℝ, HasDerivAt G 0 s := fun s ↦ by
      have hsum : HasDerivAt (fun u ↦ ∑ l ∈ Finset.univ.erase k, F l u)
          (∑ l ∈ Finset.univ.erase k,
            Real.sin (θ₀ l + ω l * (s - τ) - (θ₀ k + ω k * s))) s := by
        refine HasDerivAt.fun_sum fun l _ ↦ ?_
        have harg : θ₀ l + ω l * (s - τ) - (θ₀ k + ω k * s) =
            (θ₀ l - θ₀ k - ω l * τ) + (ω l - ω k) * s := by ring
        rw [harg]; exact hF_deriv l s
      convert hd_sub (hlin s k) (hd_cmul hsum) using 1; simp
    have hG_const : G t = G (t - τ) := by
      have hanti1 : AntitoneOn G Set.univ := antitoneOn_of_deriv_nonpos convex_univ
        (fun s _ ↦ (hG_zero s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hG_zero s).differentiableAt.differentiableWithinAt)
        (fun s _ ↦ by rw [(hG_zero s).deriv])
      have hanti2 : AntitoneOn (-G) Set.univ := antitoneOn_of_deriv_nonpos convex_univ
        (fun s _ ↦ (hG_zero s).neg.continuousAt.continuousWithinAt)
        (fun s _ ↦ (hG_zero s).neg.differentiableAt.differentiableWithinAt)
        (fun s _ ↦ by rw [(hG_zero s).neg.deriv, neg_zero])
      rcases le_total (t - τ) t with hle | hge
      · have h1 := hanti1 trivial trivial hle
        have h2 := hanti2 trivial trivial hle; simp only [Pi.neg_apply] at h2; linarith
      · have h1 := hanti1 trivial trivial hge
        have h2 := hanti2 trivial trivial hge; simp only [Pi.neg_apply] at h2; linarith
    have hG_eq : θ₁ t k - θ₁ (t - τ) k =
        (1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k, (F l t - F l (t - τ)) := by
      dsimp only [G] at hG_const; rw [Finset.sum_sub_distrib, mul_sub]; linarith
    rw [hG_eq]; congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hF_diff l]
    have hα : (θ₀ l - θ₀ k - ω l * τ) + (ω l - ω k) * t = α0 l k := by simp only [α0, hθ₀]; ring
    rw [hα]
  let G : ℝ → ℝ := fun ε ↦ (1 / (N : ℝ)) *
    ∑ k ∈ Finset.univ.erase j, Real.sin (θ ε (t - τ) k - θ ε t j)
  let A : ℝ → ℝ := fun ε ↦ (1 / (N : ℝ)) *
    ∑ k ∈ Finset.univ.erase j, Real.sin (θ ε t k - θ ε t j - ω k * τ)
  let B : ℝ → ℝ := fun ε ↦ (1 / ((N : ℝ) ^ 2)) *
    ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k,
      Real.cos (θ ε t k - θ ε t j - ω k * τ) *
        (-Real.sin (θ ε t l - θ ε t k - ω l * τ) * freqKernelSin τ (ω l) (ω k) +
          Real.cos (θ ε t l - θ ε t k - ω l * τ) * freqKernelCos τ (ω l) (ω k))
  let H : ℝ → ℝ := fun ε ↦ G ε - A ε - ε * B ε
  have hG0 : G 0 = A 0 := by
    simp only [G, A]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have harg : θ 0 (t - τ) k - θ 0 t j = θ 0 t k - θ 0 t j - ω k * τ := by simp only [hθ₀]; ring
    rw [harg]
  have hB_diff : DifferentiableAt ℝ B 0 := by
    simp only [B]
    refine (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun k _ ↦
      DifferentiableAt.fun_sum fun l _ ↦ ?_)
    have d1 := (hθ₁ t k).differentiableAt
    have d2 := (hθ₁ t j).differentiableAt
    have d3 := (hθ₁ t l).differentiableAt
    exact (((d1.sub d2).sub (differentiableAt_const _)).cos).mul
      ((((((d3.sub d1).sub (differentiableAt_const _)).sin.neg).mul (differentiableAt_const _))).add
        (((((d3.sub d1).sub (differentiableAt_const _)).cos).mul (differentiableAt_const _))))
  have hH_deriv : HasDerivAt H 0 0 := by
    have hG_d : HasDerivAt G ((1 / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j,
        Real.cos (α0 k j) * (θ₁ (t - τ) k - θ₁ t j)) 0 := by
      have hs : HasDerivAt (fun ε ↦ ∑ k ∈ Finset.univ.erase j,
          Real.sin (θ ε (t - τ) k - θ ε t j))
          (∑ k ∈ Finset.univ.erase j, Real.cos (α0 k j) * (θ₁ (t - τ) k - θ₁ t j)) 0 := by
        refine HasDerivAt.fun_sum fun k _ ↦ ?_
        have hd := (hd_sub (hθ₁ (t - τ) k) (hθ₁ t j)).sin
        have harg : θ 0 (t - τ) k - θ 0 t j = α0 k j := by simp only [α0, hθ₀]; ring
        rwa [harg] at hd
      exact hd_cmul hs
    have hA_d : HasDerivAt A ((1 / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j,
        Real.cos (α0 k j) * (θ₁ t k - θ₁ t j)) 0 := by
      have hs : HasDerivAt (fun ε ↦ ∑ k ∈ Finset.univ.erase j,
          Real.sin (θ ε t k - θ ε t j - ω k * τ))
          (∑ k ∈ Finset.univ.erase j, Real.cos (α0 k j) * (θ₁ t k - θ₁ t j)) 0 := by
        refine HasDerivAt.fun_sum fun k _ ↦ ?_
        have hd := ((hd_sub (hθ₁ t k) (hθ₁ t j)).sub_const (ω k * τ)).sin
        change HasDerivAt (fun ε ↦ Real.sin (θ ε t k - θ ε t j - ω k * τ))
          (Real.cos (α0 k j) * (θ₁ t k - θ₁ t j)) 0
        exact hd
      exact hd_cmul hs
    have hεB_d : HasDerivAt (fun ε ↦ ε * B ε) (B 0) 0 := by
      simpa using hd_mul (hasDerivAt_id (0 : ℝ)) hB_diff.hasDerivAt
    have hcomb := hd_sub (hd_sub hG_d hA_d) hεB_d
    have hzero : (1 / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j,
        Real.cos (α0 k j) * (θ₁ (t - τ) k - θ₁ t j) -
        (1 / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j,
          Real.cos (α0 k j) * (θ₁ t k - θ₁ t j) - B 0 = 0 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hterm : ∀ k ∈ Finset.univ.erase j,
          Real.cos (α0 k j) * (θ₁ (t - τ) k - θ₁ t j) -
            Real.cos (α0 k j) * (θ₁ t k - θ₁ t j) =
          (1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
            Real.cos (α0 k j) *
              (-Real.sin (α0 l k) * freqKernelSin τ (ω l) (ω k) +
                Real.cos (α0 l k) * freqKernelCos τ (ω l) (ω k)) := by
        intro k _
        have hdiff : (θ₁ (t - τ) k - θ₁ t j) - (θ₁ t k - θ₁ t j) = -(θ₁ t k - θ₁ (t - τ) k) := by
          ring
        rw [← mul_sub, hdiff, hθ₁_lag k]
        simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
      rw [Finset.sum_congr rfl hterm]
      have hB0 : B 0 = (1 / ((N : ℝ) ^ 2)) * ∑ k ∈ Finset.univ.erase j, ∑ l ∈ Finset.univ.erase k,
          Real.cos (α0 k j) * (-Real.sin (α0 l k) * freqKernelSin τ (ω l) (ω k) +
            Real.cos (α0 l k) * freqKernelCos τ (ω l) (ω k)) := rfl
      rw [hB0]; simp only [Finset.mul_sum]; ring
    rwa [hzero] at hcomb
  have hH0 : H 0 = 0 := by simp [H, hG0]
  have hΔ_eq : ∀ ε : ℝ,
      delayKuramotoRHS N ω ε τ (θ ε) t j - secondOrderKuramotoRHS N ω ε τ (θ ε t) j =
        ε * H ε := by
    intro ε; rw [delayKuramotoRHS_def, secondOrderKuramotoRHS_def]; simp only [H, G, A, B]; ring
  have hlim : Tendsto (fun ε ↦
      (delayKuramotoRHS N ω ε τ (θ ε) t j - secondOrderKuramotoRHS N ω ε τ (θ ε t) j) /
        ε ^ 2) (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
    have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hH_deriv
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hΔ_eq ε, zero_add, hH0, sub_zero, smul_eq_mul]
    field_simp [hε]
  refine ⟨hlim, fun d1F d2F d1S d2S hθ_diff hd1F hd2F hd1S hd2S ↦ ?_⟩
  have h0_eq : delayKuramotoRHS N ω 0 τ (θ 0) t j = secondOrderKuramotoRHS N ω 0 τ (θ 0 t) j := by
    rw [delayKuramotoRHS_def, secondOrderKuramotoRHS_def]; simp
  have hΔ_d1 : HasDerivAt
      (fun ε ↦ delayKuramotoRHS N ω ε τ (θ ε) t j - secondOrderKuramotoRHS N ω ε τ (θ ε t) j)
      0 0 := by
    have hprod : HasDerivAt (fun ε ↦ ε * H ε) 0 0 := by
      simpa [hH0] using hd_mul (hasDerivAt_id (0 : ℝ)) hH_deriv
    exact hprod.congr_of_eventuallyEq (Eventually.of_forall hΔ_eq)
  have hd1_eq : d1F = d1S := by linarith [(hd1F.sub hd1S).unique hΔ_d1]
  have hd2_eq : d2F = d2S := by
    have hderiv_ev : deriv (fun ε ↦ delayKuramotoRHS N ω ε τ (θ ε) t j -
        secondOrderKuramotoRHS N ω ε τ (θ ε t) j) =ᶠ[𝓝 0]
        fun ε ↦ deriv (fun u ↦ delayKuramotoRHS N ω u τ (θ u) t j) ε -
          deriv (fun u ↦ secondOrderKuramotoRHS N ω u τ (θ u t) j) ε := by
      filter_upwards [hθ_diff] with ε hε
      have hf : DifferentiableAt ℝ (fun u ↦ delayKuramotoRHS N ω u τ (θ u) t j) ε := by
        simp only [delayKuramotoRHS_def]
        exact (differentiableAt_const _).add ((differentiableAt_id.div_const _).mul
          (DifferentiableAt.fun_sum fun k _ ↦ ((hε (t - τ) k).sub (hε t j)).sin))
      have hs : DifferentiableAt ℝ (fun u ↦ secondOrderKuramotoRHS N ω u τ (θ u t) j) ε := by
        simp only [secondOrderKuramotoRHS_def]
        have hsq : DifferentiableAt ℝ (fun u : ℝ ↦ u ^ 2) ε := by simp [sq]
        refine ((differentiableAt_const _).add ((differentiableAt_id.div_const _).mul
          (DifferentiableAt.fun_sum fun k _ ↦
            (((hε t k).sub (hε t j)).sub (differentiableAt_const _)).sin))).add
          ((hsq.div_const _).mul
            (DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦
              (((hε t k).sub (hε t j)).sub (differentiableAt_const _)).cos.mul
                ((((((hε t l).sub (hε t k)).sub (differentiableAt_const _)).sin.neg).mul
                  (differentiableAt_const _)).add
                  (((((hε t l).sub (hε t k)).sub (differentiableAt_const _)).cos).mul
                    (differentiableAt_const _)))))
      exact deriv_sub hf hs
    have hΔ_d2 : HasDerivAt (deriv (fun ε ↦ delayKuramotoRHS N ω ε τ (θ ε) t j -
        secondOrderKuramotoRHS N ω ε τ (θ ε t) j)) (d2F - d2S) 0 :=
      (hd2F.sub hd2S).congr_of_eventuallyEq hderiv_ev
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hneg_ev : deriv (fun ε ↦ -(delayKuramotoRHS N ω ε τ (θ ε) t j -
          secondOrderKuramotoRHS N ω ε τ (θ ε t) j)) =ᶠ[𝓝 0]
          fun ε ↦ -deriv (fun u ↦ delayKuramotoRHS N ω u τ (θ u) t j -
            secondOrderKuramotoRHS N ω u τ (θ u t) j) ε :=
        Eventually.of_forall fun _ ↦ deriv.neg
      have hΔ_d1_neg : HasDerivAt
          (fun ε ↦ -(delayKuramotoRHS N ω ε τ (θ ε) t j -
            secondOrderKuramotoRHS N ω ε τ (θ ε t) j)) 0 0 := by
        simpa [Pi.neg_def] using hΔ_d1.neg
      have hlim_neg : Tendsto (fun ε ↦
          -(delayKuramotoRHS N ω ε τ (θ ε) t j - secondOrderKuramotoRHS N ω ε τ (θ ε t) j) /
            ε ^ 2) (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
        have h1 : Tendsto (fun ε ↦
            -((delayKuramotoRHS N ω ε τ (θ ε) t j -
              secondOrderKuramotoRHS N ω ε τ (θ ε t) j) / ε ^ 2))
            (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
          simpa using hlim.neg
        exact h1.congr fun ε ↦ (neg_div _ _).symm
      exact second_deriv_eq_of_littleO_sq_pos (neg_pos.mpr (sub_neg.mpr hneg)) (by simp [h0_eq])
        hΔ_d1_neg (hΔ_d2.neg.congr_of_eventuallyEq hneg_ev) hlim_neg
    · exact second_deriv_eq_of_littleO_sq_pos (sub_pos.mpr hpos) (by simp [h0_eq]) hΔ_d1 hΔ_d2 hlim
  exact ⟨h0_eq, hd1_eq, hd2_eq⟩

/-! ### Identical-Oscillator Reduction (`main.tex` Eq. 6) -/

/-- Exact reduction of `secondOrderKuramotoRHS` to `identicalHigherOrderRHS` when all
oscillators share the same natural frequency `ω₀` (`main.tex` Eq. 6). -/
theorem secondOrderKuramotoRHS_const_freq (N : ℕ) (ω₀ ε τ : ℝ) (θ : Fin N → ℝ) (j : Fin N) :
    secondOrderKuramotoRHS N (fun _ ↦ ω₀) ε τ θ j =
      identicalHigherOrderRHS N ω₀ ε τ θ j := by
  rw [secondOrderKuramotoRHS_def, identicalHigherOrderRHS_def]
  simp only [freqKernelSin_self, freqKernelCos_self, mul_zero, add_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have htrig : Real.cos (θ k - θ j - ω₀ * τ) * (-Real.sin (θ l - θ k - ω₀ * τ) * τ) =
      (τ / 2) * (-Real.sin (θ l - θ j - 2 * ω₀ * τ) + Real.sin (2 * θ k - θ l - θ j)) := by
    have h1 : θ l - θ j - 2 * ω₀ * τ =
        (θ k - θ j - ω₀ * τ) + (θ l - θ k - ω₀ * τ) := by ring
    have h2 : 2 * θ k - θ l - θ j =
        (θ k - θ j - ω₀ * τ) - (θ l - θ k - ω₀ * τ) := by ring
    have hadd := Real.sin_add (θ k - θ j - ω₀ * τ) (θ l - θ k - ω₀ * τ)
    have hsub := Real.sin_sub (θ k - θ j - ω₀ * τ) (θ l - θ k - ω₀ * τ)
    rw [← h1] at hadd
    rw [← h2] at hsub
    rw [hadd, hsub]
    ring
  have hterm : ε ^ 2 / (N : ℝ) ^ 2 *
      (Real.cos (θ k - θ j - ω₀ * τ) * (-Real.sin (θ l - θ k - ω₀ * τ) * τ)) =
      ε ^ 2 * τ / (2 * (N : ℝ) ^ 2) *
        (-Real.sin (θ l - θ j - 2 * ω₀ * τ) + Real.sin (2 * θ k - θ l - θ j)) := by
    rw [htrig]; ring
  exact hterm

end

end Papers.arxiv_2512_16193
