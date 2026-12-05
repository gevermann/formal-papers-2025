module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Stefano Favaro, "A new look
   on large deviations and concentration inequalities for the Ewens-Pitman model",
   arXiv:2503.06783, https://arxiv.org/abs/2503.06783. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06783.SharpExpansion

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Generating Function Closed Form and First-Order Linear PDE

Formalizes the reduced generating function series (`\eqref{DEFCF}`, `\eqref{MNCALFT}`), the
closed-form solution (`\eqref{SOLF}` in Lemma `\label{L-GF}`), and the first-order linear
partial differential equation (`\eqref{DIFEQF}`) for $F(t, z) = \sum_{n=1}^\infty m_n(t) z^{n-1}$
on the full open disk of convergence $\|z\| < \mathrm{epMGFRadius}(\alpha, t)$ in
`arXiv:2503.06783` (Section 2.1, lines 388–511).

## Main declarations

- `epReducedGF_eq_tsum`: power-series expansion $\mathcal{F}(t, z) =
  \sum_{n=0}^\infty m_n^{\mathcal{F}}(t) z^n$ on $\|z\| < \mathrm{epMGFRadius}(\alpha, t)$ for
  $t > 0$ (`\eqref{DEFCF}`, `\eqref{MNCALFT}`).
- `epMGFGeneratingFunction_eq_closedForm`: closed-form formula $F(t, z) =
  \frac{1}{1-z}\bigl(1 - \frac{e^t - 1}{(e^t - 1) - e^t(1-z)^\alpha}\bigr)$ on the full open disk
  $\|z\| < \mathrm{epMGFRadius}(\alpha, t)$ (`\eqref{SOLF}`).
- `epMGFGeneratingFunction_pde`: first-order linear PDE
  $(1 - z)\partial_z F(t, z) + \alpha(1 - e^t)\partial_t F(t, z) = F(t, z)$ on the full open disk
  $\|z\| < \mathrm{epMGFRadius}(\alpha, t)$ (`\eqref{DIFEQF}`).

## Source correspondence

Corresponds to `main.tex` (arXiv:2503.06783, Section 2.1):
- Lemma `\label{L-GF}`, `\eqref{SOLF}` (line 395): `epMGFGeneratingFunction_eq_closedForm`.
- Equation `\eqref{DIFEQF}` (line 423): `epMGFGeneratingFunction_pde`.
- Equations `\eqref{DEFCF}` and `\eqref{MNCALFT}` (lines 490, 510): `epReducedGF_eq_tsum`.

## Formalization Notes

- Display `\eqref{RF}` in Lemma `\label{L-GF}` (`main.tex`, line 391) is repaired to the exact
  piecewise radius $\mathrm{epMGFRadius}(\alpha, t)$ ($d(t) = 1 - ((e^t - 1)/e^t)^{1/\alpha}$ for
  $t > 0$ and $1$ for $t \le 0$); see `GeneratingFunction.lean`, `SharpExpansion.lean`, and
  `README.md#formalization-notes` §1.
-/

@[expose] public section

namespace Papers.arxiv_2503_06783

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal Nat Real Papers.arxiv_2503_06783

private lemma epMGF_one_eq_exp' (α θ t : ℝ) : epMGF α θ 1 t = Real.exp t := by
  have hfn : (fun ω : EPΩ ↦ (numBlocks 1 ω : ℝ)) = fun _ ↦ 1 := by
    ext ω; simp [numBlocks_one ω]
  rw [epMGF_def, hfn, ProbabilityTheory.mgf_const]
  simp

private lemma one_sub_exp_neg_eq' (t : ℝ) :
    1 - Real.exp (-t) = (Real.exp t - 1) / Real.exp t := by
  rw [Real.exp_neg]
  have hexp_ne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  field_simp [hexp_ne]

private lemma pochhammer_gamma_ratio_eq' {α : ℝ} (hα0 : 0 < α) (l : ℕ) :
    ∀ {n : ℕ}, 1 ≤ n →
      Real.Gamma ((n : ℝ) + α * (l : ℝ)) / Real.Gamma (α * (l : ℝ) + 1) =
        (ascPochhammer ℝ (n - 1)).eval (α * (l : ℝ) + 1)
  | 1, _ => by
    have hpos : 0 < α * (l : ℝ) + 1 := by positivity
    simp only [Nat.cast_one, Nat.sub_self, ascPochhammer_zero, Polynomial.eval_one]
    rw [add_comm 1 (α * (l : ℝ)), div_self (Real.Gamma_pos_of_pos hpos).ne']
  | n + 2, _ => by
    have ih := pochhammer_gamma_ratio_eq' hα0 l (Nat.le_add_left 1 n)
    have hpos : 0 < (n + 1 : ℝ) + α * (l : ℝ) := by positivity
    have hG : Real.Gamma (((n + 2 : ℕ) : ℝ) + α * (l : ℝ)) =
        ((n + 1 : ℝ) + α * (l : ℝ)) * Real.Gamma ((n + 1 : ℝ) + α * (l : ℝ)) := by
      rw [show ((n + 2 : ℕ) : ℝ) + α * (l : ℝ) = ((n + 1 : ℝ) + α * (l : ℝ)) + 1 by
        push_cast; ring]
      exact Real.Gamma_add_one hpos.ne'
    have hcast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; ring
    rw [show n + 2 - 1 = n + 1 from rfl, hG, mul_div_assoc, hcast.symm, ih, Nat.add_sub_cancel,
      ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, hcast]
    ring

private lemma epMGF_theta_zero_eq_pochhammer_tsum {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ)
    {t : ℝ} (ht : 0 < t) :
    epMGF α 0 (n + 1) t =
      (1 / (n.factorial : ℝ)) *
        ∑' k : ℕ, ((Real.exp t - 1) / Real.exp t) ^ k *
          (ascPochhammer ℝ n).eval (α * (k : ℝ) + 1) := by
  have h := epMGF_theta_zero_series hα0 hα1 (Nat.le_add_left 1 n) ht
  simp only [Nat.add_sub_cancel] at h
  rw [h]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hr := pochhammer_gamma_ratio_eq' hα0 k (Nat.le_add_left 1 n)
  simp only [Nat.add_sub_cancel] at hr
  rw [hr]

private lemma summable_q_pow_mul_pochhammer {α : ℝ} (hα0 : 0 < α) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ ↦ ((Real.exp t - 1) / Real.exp t) ^ k *
      (ascPochhammer ℝ m).eval (α * (k : ℝ) + 1)) := by
  let q : ℝ := (Real.exp t - 1) / Real.exp t
  have hq0 : 0 < q := by
    dsimp only [q]; rw [← one_sub_exp_neg_eq']
    linarith [Real.exp_lt_one_iff.mpr (show -t < 0 by linarith)]
  have hq1 : q < 1 := by
    dsimp only [q]; rw [← one_sub_exp_neg_eq']; linarith [Real.exp_pos (-t)]
  let q' : ℝ := (1 + q) / 2
  have hq'0 : 0 ≤ q' := by dsimp only [q']; linarith
  have hq'1 : q' < 1 := by dsimp only [q']; linarith
  have hlim : Tendsto (fun k : ℕ ↦
      (1 + α / (α * (k : ℝ) + 1)) ^ m * q) atTop (𝓝 (1 ^ m * q)) := by
    refine (Tendsto.pow ?_ m).mul_const q
    have hden : Tendsto (fun k : ℕ ↦ α * (k : ℝ) + 1) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop' hα0)
    have h0 : Tendsto (fun k : ℕ ↦ α / (α * (k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa only [add_zero] using tendsto_const_nhds.add h0
  rw [one_pow, one_mul] at hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually_le_const (show q < q' by dsimp only [q']; linarith))
  rw [← summable_nat_add_iff N]
  let a : ℕ → ℝ := fun k ↦ q ^ k * (ascPochhammer ℝ m).eval (α * (k : ℝ) + 1)
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k ↦
    mul_nonneg (pow_nonneg hq0.le k) (ascPochhammer_pos m _ (by positivity)).le
  refine Summable.of_nonneg_of_le (fun j ↦ ha_nn (j + N)) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one hq'0 hq'1).mul_left (a N))
  induction j with
  | zero => simp [a, q]
  | succ j ih =>
    have hstep : a (j + 1 + N) ≤ q' * a (j + N) := by
      let k : ℕ := j + N
      have hkN : N ≤ k := Nat.le_add_left N j
      have hpoch_shift : ∀ r : ℕ,
          (ascPochhammer ℝ r).eval (α * ((k + 1 : ℕ) : ℝ) + 1) ≤
            (1 + α / (α * (k : ℝ) + 1)) ^ r *
              (ascPochhammer ℝ r).eval (α * (k : ℝ) + 1) := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr =>
          have hden_pos : 0 < α * (k : ℝ) + 1 := by positivity
          have hden1_pos : 0 < α * ((k + 1 : ℕ) : ℝ) + 1 := by positivity
          have hlin : α * ((k + 1 : ℕ) : ℝ) + 1 + (r : ℝ) ≤
              (1 + α / (α * (k : ℝ) + 1)) * (α * (k : ℝ) + 1 + (r : ℝ)) := by
            have hdiv : α / (α * (k : ℝ) + 1) * (α * (k : ℝ) + 1) = α :=
              div_mul_cancel₀ α hden_pos.ne'
            have hmul : 0 ≤ α / (α * (k : ℝ) + 1) * (r : ℝ) := by positivity
            push_cast
            nlinarith
          rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_natCast, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_natCast, pow_succ]
          calc (ascPochhammer ℝ r).eval (α * ((k + 1 : ℕ) : ℝ) + 1) *
                (α * ((k + 1 : ℕ) : ℝ) + 1 + (r : ℝ))
              ≤ ((1 + α / (α * (k : ℝ) + 1)) ^ r *
                  (ascPochhammer ℝ r).eval (α * (k : ℝ) + 1)) *
                  ((1 + α / (α * (k : ℝ) + 1)) * (α * (k : ℝ) + 1 + (r : ℝ))) :=
                mul_le_mul ihr hlin (by positivity)
                  (mul_nonneg (by positivity) (ascPochhammer_pos r _ hden_pos).le)
            _ = (1 + α / (α * (k : ℝ) + 1)) ^ (r + 1) *
                  ((ascPochhammer ℝ r).eval (α * (k : ℝ) + 1) * (α * (k : ℝ) + 1 + (r : ℝ))) := by
                ring
      have hrew : j + 1 + N = k + 1 := by dsimp only [k]; omega
      rw [hrew]
      dsimp only [a]
      rw [pow_succ]
      calc q ^ k * q * (ascPochhammer ℝ m).eval (α * ((k + 1 : ℕ) : ℝ) + 1)
          ≤ q ^ k * q * ((1 + α / (α * (k : ℝ) + 1)) ^ m *
              (ascPochhammer ℝ m).eval (α * (k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (hpoch_shift m) (mul_nonneg (pow_nonneg hq0.le k) hq0.le)
        _ = ((1 + α / (α * (k : ℝ) + 1)) ^ m * q) *
              (q ^ k * (ascPochhammer ℝ m).eval (α * (k : ℝ) + 1)) := by ring
        _ ≤ q' * (q ^ k * (ascPochhammer ℝ m).eval (α * (k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (hN k hkN)
              (mul_nonneg (pow_nonneg hq0.le k) (ascPochhammer_pos m _ (by positivity)).le)
    calc a (j + 1 + N)
        ≤ q' * a (j + N) := hstep
      _ ≤ q' * (a N * q' ^ j) := mul_le_mul_of_nonneg_left ih hq'0
      _ = a N * q' ^ (j + 1) := by rw [pow_succ']; ring

private lemma epReducedGFCoeff_zero {α t : ℝ} (ht : 0 < t) :
    epReducedGFCoeff α 0 t = Real.exp t := by
  rw [epReducedGFCoeff_def]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, one_mul, ascPochhammer_zero,
    Polynomial.eval_one, mul_one]
  have hq0 : 0 ≤ (Real.exp t - 1) / Real.exp t := by
    rw [← one_sub_exp_neg_eq']
    linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)]
  have hq1 : (Real.exp t - 1) / Real.exp t < 1 := by
    rw [← one_sub_exp_neg_eq']; linarith [Real.exp_pos (-t)]
  rw [(hasSum_geometric_of_lt_one hq0 hq1).tsum_eq, ← one_sub_exp_neg_eq', sub_sub_cancel,
    Real.exp_neg, inv_inv]

private lemma epReducedGFCoeff_succ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) {t : ℝ}
    (ht : 0 < t) :
    epReducedGFCoeff α (n + 1) t = epMGF α 0 (n + 2) t - epMGF α 0 (n + 1) t := by
  rw [epMGF_theta_zero_eq_pochhammer_tsum hα0 hα1 (n + 1) ht,
    epMGF_theta_zero_eq_pochhammer_tsum hα0 hα1 n ht, epReducedGFCoeff_def]
  have hs1 := summable_q_pow_mul_pochhammer hα0 (n + 1) ht
  have hs0 := summable_q_pow_mul_pochhammer hα0 n ht
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac_rew : (1 / (n.factorial : ℝ)) =
      (1 / ((n + 1).factorial : ℝ)) * ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp [hfac_ne, hn1_ne]
  rw [hfac_rew, mul_assoc, ← mul_sub,
    show ((n + 1 : ℕ) : ℝ) * ∑' k : ℕ, ((Real.exp t - 1) / Real.exp t) ^ k *
      (ascPochhammer ℝ n).eval (α * (k : ℝ) + 1) =
      ∑' k : ℕ, ((n + 1 : ℕ) : ℝ) * (((Real.exp t - 1) / Real.exp t) ^ k *
        (ascPochhammer ℝ n).eval (α * (k : ℝ) + 1)) from tsum_mul_left.symm,
    ← hs1.tsum_sub (hs0.mul_left ((n + 1 : ℕ) : ℝ))]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [show (ascPochhammer ℝ (n + 1)).eval (α * (k : ℝ)) =
    (α * (k : ℝ)) * (ascPochhammer ℝ n).eval (α * (k : ℝ) + 1) by
      simp [ascPochhammer_succ_left]]
  simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast, Nat.cast_add, Nat.cast_one]
  ring

/-- Power-series expansion of the reduced generating function $\mathcal{F}(t, z) =
\sum_{n=0}^\infty m_n^{\mathcal{F}}(t) z^n$ for $\alpha \in (0, 1)$, $t > 0$, and
$\|z\| < \mathrm{epMGFRadius}(\alpha, t)$ (`\eqref{DEFCF}`, `\eqref{MNCALFT}`). -/
theorem epReducedGF_eq_tsum {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : ‖z‖ < epMGFRadius α t) :
    epReducedGF α t z = ∑' n : ℕ, (epReducedGFCoeff α n t : ℂ) * z ^ n := by
  have hsumF := epMGFGeneratingFunction_summable hα0 hα1 t hz
  have hsumF_shift : Summable (fun n : ℕ ↦ (epMGF α 0 (n + 2) t : ℂ) * z ^ n) := by
    by_cases hz0 : z = 0
    · subst hz0
      refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      simp [zero_pow (Finset.notMem_singleton.mp hn)]
    · refine (((summable_nat_add_iff 1).mpr hsumF).mul_right z⁻¹).congr fun n ↦ ?_
      rw [show n + 1 + 1 = n + 2 by omega, pow_succ, mul_assoc, mul_assoc,
        mul_inv_cancel₀ hz0, mul_one]
  have hsumR : Summable (fun n : ℕ ↦ (epReducedGFCoeff α n t : ℂ) * z ^ n) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦
        ‖(epMGF α 0 (n + 2) t : ℂ) * z ^ n‖ * ‖z‖ + ‖(epMGF α 0 (n + 1) t : ℂ) * z ^ n‖ * ‖z‖)
      ((hsumF_shift.norm.mul_right ‖z‖).add (hsumF.norm.mul_right ‖z‖)) fun n ↦ ?_
    rw [epReducedGFCoeff_succ hα0 hα1 n ht, Complex.ofReal_sub, sub_mul, pow_succ, ← mul_assoc,
      ← mul_assoc]
    calc ‖(epMGF α 0 (n + 2) t : ℂ) * z ^ n * z - (epMGF α 0 (n + 1) t : ℂ) * z ^ n * z‖
        ≤ ‖(epMGF α 0 (n + 2) t : ℂ) * z ^ n * z‖ + ‖(epMGF α 0 (n + 1) t : ℂ) * z ^ n * z‖ :=
          norm_sub_le _ _
      _ = ‖(epMGF α 0 (n + 2) t : ℂ) * z ^ n‖ * ‖z‖ +
            ‖(epMGF α 0 (n + 1) t : ℂ) * z ^ n‖ * ‖z‖ := by
          rw [norm_mul ((epMGF α 0 (n + 2) t : ℂ) * z ^ n) z,
            norm_mul ((epMGF α 0 (n + 1) t : ℂ) * z ^ n) z]
  rw [epReducedGF_def, epMGFGeneratingFunction_def, sub_mul, one_mul, ← tsum_mul_left,
    hsumF.tsum_eq_zero_add, hsumR.tsum_eq_zero_add]
  simp only [zero_add, pow_zero, mul_one, epMGF_one_eq_exp', epReducedGFCoeff_zero ht,
    add_sub_assoc]
  congr 1
  have hrhs : (∑' b : ℕ, (epReducedGFCoeff α (b + 1) t : ℂ) * z ^ (b + 1)) =
      ∑' b : ℕ, ((epMGF α 0 (b + 2) t : ℂ) * z ^ b -
        (epMGF α 0 (b + 1) t : ℂ) * z ^ b) * z := by
    refine tsum_congr fun b ↦ ?_
    rw [epReducedGFCoeff_succ hα0 hα1 b ht, Complex.ofReal_sub, pow_succ]
    ring
  have hlhs : (∑' b : ℕ, (epMGF α 0 (b + 1 + 1) t : ℂ) * z ^ (b + 1)) -
      ∑' n : ℕ, z * ((epMGF α 0 (n + 1) t : ℂ) * z ^ n) =
      ∑' b : ℕ, ((epMGF α 0 (b + 2) t : ℂ) * z ^ b -
        (epMGF α 0 (b + 1) t : ℂ) * z ^ b) * z := by
    have h1 : (∑' b : ℕ, (epMGF α 0 (b + 1 + 1) t : ℂ) * z ^ (b + 1)) =
        (∑' b : ℕ, (epMGF α 0 (b + 2) t : ℂ) * z ^ b) * z := by
      rw [← hsumF_shift.tsum_mul_right]
      refine tsum_congr fun b ↦ ?_
      rw [show b + 1 + 1 = b + 2 by omega, pow_succ]; ring
    have h2 : (∑' n : ℕ, z * ((epMGF α 0 (n + 1) t : ℂ) * z ^ n)) =
        (∑' n : ℕ, (epMGF α 0 (n + 1) t : ℂ) * z ^ n) * z := by
      rw [← hsumF.tsum_mul_right]
      refine tsum_congr fun n ↦ by ring
    rw [h1, h2, ← sub_mul, ← hsumF_shift.tsum_sub hsumF,
      ← (hsumF_shift.sub hsumF).tsum_mul_right]
  exact hlhs.trans hrhs.symm

private lemma multichoose_eq_ascPochhammer_div_factorial (r : ℝ) (n : ℕ) :
    Ring.multichoose r n = (ascPochhammer ℝ n).eval r / (n.factorial : ℝ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  exact eq_div_of_mul_eq hfac_ne ((mul_comm (n.factorial : ℝ) _).symm.trans h)

private lemma ofReal_ascPochhammer_div_factorial_eq_multichoose (r : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval r / (n.factorial : ℝ) : ℝ) : ℂ) =
      Ring.multichoose (r : ℂ) n := by
  rw [← multichoose_eq_ascPochhammer_div_factorial]
  exact Ring.map_multichoose (algebraMap ℝ ℂ) r n

private lemma multichoose_neg_nonpos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) :
    Ring.multichoose (-α) (n + 1) ≤ 0 := by
  rw [multichoose_eq_ascPochhammer_div_factorial, ascPochhammer_succ_left,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  have hp_pos : 0 < (ascPochhammer ℝ n).eval (-α + 1) :=
    ascPochhammer_pos n (-α + 1) (by linarith)
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hp_pos.le)
    (Nat.cast_nonneg _)

private lemma norm_one_sub_one_sub_cpow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖1 - (1 - z) ^ (α : ℂ)‖ ≤ ‖z‖ := by
  have hcpow_eq : (1 - z) ^ (α : ℂ) = 1 / (1 - z) ^ ((-α : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, Complex.cpow_neg, one_div, inv_inv]
  have hsumC : HasSum (fun n : ℕ ↦ Ring.multichoose ((-α : ℝ) : ℂ) (n + 1) * z ^ (n + 1))
      ((1 - z) ^ (α : ℂ) - 1) := by
    have hs := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := (-α : ℝ)) hz
    rw [← hcpow_eq] at hs
    have hs0 : HasSum (fun n : ℕ ↦ Ring.multichoose ((-α : ℝ) : ℂ) n * z ^ n)
        (((1 - z) ^ (α : ℂ) - 1) +
          ∑ i ∈ Finset.range 1, Ring.multichoose ((-α : ℝ) : ℂ) i * z ^ i) := by
      simpa using hs
    exact (hasSum_nat_add_iff (f := fun n ↦ Ring.multichoose ((-α : ℝ) : ℂ) n * z ^ n) 1).mpr hs0
  have hsumR : HasSum (fun n : ℕ ↦ (-Ring.multichoose (-α) (n + 1)) * ‖z‖ ^ (n + 1))
      (1 - (1 - ‖z‖) ^ α) := by
    have hnorm_lt : |‖z‖| < 1 := by simpa [abs_of_nonneg (norm_nonneg z)] using hz
    have hs := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := -α) hnorm_lt
    have hreal : (1 : ℝ) / (1 - ‖z‖) ^ (-α) = (1 - ‖z‖) ^ α := by
      rw [Real.rpow_neg (by linarith [norm_nonneg z]), one_div, inv_inv]
    rw [hreal] at hs
    have hs0 : HasSum (fun n : ℕ ↦ Ring.multichoose (-α) n * ‖z‖ ^ n)
        (((1 - ‖z‖) ^ α - 1) +
          ∑ i ∈ Finset.range 1, Ring.multichoose (-α) i * ‖z‖ ^ i) := by
      simpa using hs
    have hs1 := (hasSum_nat_add_iff (f := fun n ↦ Ring.multichoose (-α) n * ‖z‖ ^ n) 1).mpr hs0
    have hneg := hs1.neg
    have hrew : (fun n : ℕ ↦ -(Ring.multichoose (-α) (n + 1) * ‖z‖ ^ (n + 1))) =
        fun n : ℕ ↦ (-Ring.multichoose (-α) (n + 1)) * ‖z‖ ^ (n + 1) := by
      ext n; ring
    rw [hrew] at hneg
    convert hneg using 1
    ring
  have hle1 : 1 - (1 - ‖z‖) ^ α ≤ ‖z‖ := by
    have h1 : 1 - ‖z‖ ≤ (1 - ‖z‖) ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by linarith [norm_nonneg z] : 0 < 1 - ‖z‖)
        (by linarith [norm_nonneg z] : 1 - ‖z‖ ≤ 1) hα1.le
    linarith
  rw [← norm_neg, neg_sub]
  calc ‖(1 - z) ^ (α : ℂ) - 1‖
      = ‖∑' n : ℕ, Ring.multichoose ((-α : ℝ) : ℂ) (n + 1) * z ^ (n + 1)‖ := by rw [hsumC.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖Ring.multichoose ((-α : ℝ) : ℂ) (n + 1) * z ^ (n + 1)‖ :=
        norm_tsum_le_tsum_norm hsumC.summable.norm
    _ = ∑' n : ℕ, (-Ring.multichoose (-α) (n + 1)) * ‖z‖ ^ (n + 1) := by
        refine tsum_congr fun n ↦ ?_
        have hm_cast : Ring.multichoose ((-α : ℝ) : ℂ) (n + 1) =
            ((Ring.multichoose (-α) (n + 1) : ℝ) : ℂ) :=
          (Ring.map_multichoose (algebraMap ℝ ℂ) (-α) (n + 1)).symm
        rw [hm_cast, norm_mul, Complex.norm_real (Ring.multichoose (-α) (n + 1)),
          Real.norm_of_nonpos (multichoose_neg_nonpos hα0 hα1 n), norm_pow]
    _ = 1 - (1 - ‖z‖) ^ α := hsumR.tsum_eq
    _ ≤ ‖z‖ := hle1

private lemma cpow_ofReal_mul_natCast_eq_pow {w : ℂ} (hw : 0 < w.re) (α : ℝ) (k : ℕ) :
    w ^ ((α * (k : ℝ) : ℝ) : ℂ) = (w ^ (α : ℂ)) ^ k := by
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw
  rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.cpow_def_of_ne_zero hw_ne,
    ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private noncomputable def gfGridTerm (α q : ℝ) (z : ℂ) (p : ℕ × ℕ) : ℂ :=
  (((1 / (p.1.factorial : ℝ)) * q ^ p.2 *
    (ascPochhammer ℝ p.1).eval (α * (p.2 : ℝ)) : ℝ) : ℂ) * z ^ p.1

private lemma hasSum_gfGridTerm_row {α q : ℝ} {z : ℂ} (hz1 : ‖z‖ < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦ gfGridTerm α q z (n, k)) ((q : ℂ) ^ k * ((1 - z) ^ (α : ℂ))⁻¹ ^ k) := by
  have h1z_re : 0 < (1 - z).re := by
    have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hs := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one
    (r := α * (k : ℝ)) hz1
  have hmul := hs.mul_left ((q : ℂ) ^ k)
  have hrew : (fun n : ℕ ↦
      (q : ℂ) ^ k * (Ring.multichoose ((α * (k : ℝ) : ℝ) : ℂ) n * z ^ n)) =
      fun n : ℕ ↦ gfGridTerm α q z (n, k) := by
    ext n
    dsimp only [gfGridTerm]
    rw [← ofReal_ascPochhammer_div_factorial_eq_multichoose]
    push_cast
    ring
  have hs_rew : HasSum (fun n : ℕ ↦
      (q : ℂ) ^ k * (Ring.multichoose ((α * (k : ℝ) : ℝ) : ℂ) n * z ^ n))
      ((q : ℂ) ^ k * (1 / (1 - z) ^ ((α * (k : ℝ) : ℝ) : ℂ))) := by
    simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using hmul
  rw [hrew] at hs_rew
  convert hs_rew using 1
  rw [cpow_ofReal_mul_natCast_eq_pow h1z_re α k, one_div, inv_pow]

private lemma hasSum_norm_gfGridTerm_row {α q : ℝ} (hα0 : 0 < α) (hq0 : 0 ≤ q)
    {z : ℂ} (hz1 : ‖z‖ < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦ ‖gfGridTerm α q z (n, k)‖)
      ((q * (1 - ‖z‖) ^ (-α)) ^ k) := by
  have hnorm_lt : |‖z‖| < 1 := by simpa [abs_of_nonneg (norm_nonneg z)] using hz1
  have hs := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := α * (k : ℝ)) hnorm_lt
  have hmul := hs.mul_left (q ^ k)
  have hrew : (fun n : ℕ ↦ q ^ k * (Ring.multichoose (α * (k : ℝ)) n * ‖z‖ ^ n)) =
      fun n : ℕ ↦ ‖gfGridTerm α q z (n, k)‖ := by
    ext n
    dsimp only [gfGridTerm]
    have hpoch_nn : 0 ≤ (ascPochhammer ℝ n).eval (α * (k : ℝ)) := by
      cases k with
      | zero =>
        cases n with
        | zero => simp
        | succ m => simp [ascPochhammer_succ_left]
      | succ m =>
        exact (ascPochhammer_pos n _ (by positivity)).le
    have hterm_nn : 0 ≤ (1 / (n.factorial : ℝ)) * q ^ k *
        (ascPochhammer ℝ n).eval (α * (k : ℝ)) :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hq0 k)) hpoch_nn
    rw [multichoose_eq_ascPochhammer_div_factorial, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hterm_nn, norm_pow]
    ring
  rw [hrew] at hmul
  convert hmul using 1
  rw [mul_pow, ← Real.rpow_natCast ((1 - ‖z‖) ^ (-α)),
    ← Real.rpow_mul (by linarith [norm_nonneg z]),
    show -α * (k : ℝ) = -(α * (k : ℝ)) by ring,
    Real.rpow_neg (by linarith [norm_nonneg z]), one_div]

private lemma summable_gfGridTerm {α q : ℝ} (hα0 : 0 < α) (hq0 : 0 ≤ q)
    {z : ℂ} (hz1 : ‖z‖ < 1) (hu1 : q * (1 - ‖z‖) ^ (-α) < 1) :
    Summable (gfGridTerm α q z) := by
  have hu0 : 0 ≤ q * (1 - ‖z‖) ^ (-α) :=
    mul_nonneg hq0 (Real.rpow_nonneg (by linarith [norm_nonneg z]) _)
  have hprod_swap : Summable (fun p : ℕ × ℕ ↦ ‖gfGridTerm α q z p.swap‖) :=
    (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ ‖gfGridTerm α q z p.swap‖)
      (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun k ↦ (hasSum_norm_gfGridTerm_row hα0 hq0 hz1 k).summable,
        (summable_geometric_of_lt_one hu0 hu1).congr fun k ↦
          (hasSum_norm_gfGridTerm_row hα0 hq0 hz1 k).tsum_eq.symm⟩
  exact hprod_swap.prod_symm.of_norm

private lemma ascPochhammer_eval_mono_one {x : ℝ} (hx : 0 ≤ x) :
    ∀ r : ℕ, (ascPochhammer ℝ r).eval x ≤ (ascPochhammer ℝ r).eval (x + 1)
  | 0 => by simp
  | r + 1 => by
    have ih := ascPochhammer_eval_mono_one hx r
    have h0 : 0 ≤ (ascPochhammer ℝ r).eval x := by
      rcases eq_or_lt_of_le hx with rfl | hpos
      · cases r with
        | zero => simp
        | succ m => simp [ascPochhammer_succ_left]
      · exact (ascPochhammer_pos r x hpos).le
    simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
    exact mul_le_mul ih (by linarith) (by positivity) (h0.trans ih)

private lemma hasSum_gfGridTerm_col {α : ℝ} (hα0 : 0 < α) {t : ℝ} (ht : 0 < t)
    (z : ℂ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ gfGridTerm α ((Real.exp t - 1) / Real.exp t) z (n, k))
      ((epReducedGFCoeff α n t : ℂ) * z ^ n) := by
  let q : ℝ := (Real.exp t - 1) / Real.exp t
  have hq0 : 0 < q := by
    dsimp only [q]; rw [← one_sub_exp_neg_eq']
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
  have hq1 : q < 1 := by
    dsimp only [q]; rw [← one_sub_exp_neg_eq']; linarith [Real.exp_pos (-t)]
  have hs_real : Summable (fun k : ℕ ↦ q ^ k * (ascPochhammer ℝ n).eval (α * (k : ℝ))) := by
    cases n with
    | zero =>
      simpa using summable_geometric_of_lt_one hq0.le hq1
    | succ m =>
      refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
        (summable_q_pow_mul_pochhammer hα0 (m + 1) ht)
      · cases k with
        | zero => simp [ascPochhammer_succ_left]
        | succ j =>
          exact mul_nonneg (pow_nonneg hq0.le _) (ascPochhammer_pos _ _ (by positivity)).le
      · refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0.le k)
        exact ascPochhammer_eval_mono_one (by positivity) (m + 1)
  have hs_c : HasSum (fun k : ℕ ↦
      (((1 / (n.factorial : ℝ)) * (q ^ k * (ascPochhammer ℝ n).eval (α * (k : ℝ))) : ℝ) : ℂ))
      ((((1 / (n.factorial : ℝ)) *
        (∑' k : ℕ, q ^ k * (ascPochhammer ℝ n).eval (α * (k : ℝ))) : ℝ) : ℂ)) := by
    simpa [HasSum, Function.comp_def, Complex.ofReal_sum] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hs_real.hasSum.mul_left (1 / (n.factorial : ℝ)))
  have hmul : HasSum (fun k : ℕ ↦
      (((1 / (n.factorial : ℝ)) * (q ^ k * (ascPochhammer ℝ n).eval (α * (k : ℝ))) : ℝ) : ℂ) *
        z ^ n)
      ((((1 / (n.factorial : ℝ)) *
        (∑' k : ℕ, q ^ k * (ascPochhammer ℝ n).eval (α * (k : ℝ))) : ℝ) : ℂ) * z ^ n) :=
    hs_c.mul_right (z ^ n)
  have hrew : (fun k : ℕ ↦
      (((1 / (n.factorial : ℝ)) * (q ^ k * (ascPochhammer ℝ n).eval (α * (k : ℝ))) : ℝ) : ℂ) *
        z ^ n) = fun k : ℕ ↦ gfGridTerm α q z (n, k) := by
    ext k
    dsimp only [gfGridTerm]
    push_cast
    ring
  rw [hrew] at hmul
  convert hmul using 1
  rw [epReducedGFCoeff_def]

private lemma epMGFGeneratingFunction_eq_closedForm_of_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : ‖z‖ < epMGFRadius α t) :
    epMGFGeneratingFunction α t z = epMGFClosedForm α t z := by
  have hzd : ‖z‖ < contractionFactor α t := by rwa [epMGFRadius_of_pos α ht] at hz
  have hz1 : ‖z‖ < 1 := hzd.trans (contractionFactor_lt_one hα0 ht)
  have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hz1; exact lt_irrefl 1 hz1
  let q : ℝ := (Real.exp t - 1) / Real.exp t
  have hq0 : 0 < q := by
    dsimp only [q]; rw [← one_sub_exp_neg_eq']
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
  have hu1 : q * (1 - ‖z‖) ^ (-α) < 1 := by
    have hq_rpow_lt : q ^ (1 / α) < 1 - ‖z‖ := by
      rw [contractionFactor_def] at hzd
      dsimp only [q]; linarith
    have hq_lt : q < (1 - ‖z‖) ^ α := by
      calc q = (q ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul hq0.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
        _ < (1 - ‖z‖) ^ α := Real.rpow_lt_rpow (Real.rpow_nonneg hq0.le _) hq_rpow_lt hα0
    have h1z_pos : 0 < 1 - ‖z‖ := by linarith
    calc q * (1 - ‖z‖) ^ (-α)
        < (1 - ‖z‖) ^ α * (1 - ‖z‖) ^ (-α) :=
          mul_lt_mul_of_pos_right hq_lt (Real.rpow_pos_of_pos h1z_pos (-α))
      _ = (1 - ‖z‖) ^ (α + -α) := (Real.rpow_add h1z_pos α (-α)).symm
      _ = 1 := by simp
  have hnorm_q_lt : ‖(q : ℂ) * ((1 - z) ^ (α : ℂ))⁻¹‖ < 1 := by
    have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr h1z_ne
    have h1z_sub : 1 - ‖z‖ ≤ ‖1 - z‖ := by simpa using norm_sub_norm_le (1 : ℂ) z
    have hnorm_cpow : ‖(1 - z) ^ (α : ℂ)‖ = ‖1 - z‖ ^ α := by
      rw [Complex.cpow_def_of_ne_zero h1z_ne, Complex.norm_exp, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
        Real.rpow_def_of_pos h1z_pos, mul_comm]
    rw [norm_mul, Complex.norm_real q, Real.norm_of_nonneg hq0.le, norm_inv, hnorm_cpow]
    calc q * (‖1 - z‖ ^ α)⁻¹
        ≤ q * (1 - ‖z‖) ^ (-α) := by
          refine mul_le_mul_of_nonneg_left ?_ hq0.le
          rw [Real.rpow_neg (by linarith [norm_nonneg z])]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith [norm_nonneg z]) α)
            (Real.rpow_le_rpow (by linarith [norm_nonneg z]) h1z_sub hα0.le)
      _ < 1 := hu1
  have hrow : HasSum (fun k : ℕ ↦ (q : ℂ) ^ k * ((1 - z) ^ (α : ℂ))⁻¹ ^ k)
      (1 - (q : ℂ) * ((1 - z) ^ (α : ℂ))⁻¹)⁻¹ := by
    have hs := hasSum_geometric_of_norm_lt_one hnorm_q_lt
    have hrew : (fun k : ℕ ↦ ((q : ℂ) * ((1 - z) ^ (α : ℂ))⁻¹) ^ k) =
        fun k : ℕ ↦ (q : ℂ) ^ k * ((1 - z) ^ (α : ℂ))⁻¹ ^ k := by
      ext k; rw [mul_pow]
    rwa [hrew] at hs
  have hg_sum := summable_gfGridTerm hα0 hq0.le hz1 hu1
  have heq_red : epReducedGF α t z = (1 - (q : ℂ) * ((1 - z) ^ (α : ℂ))⁻¹)⁻¹ := by
    rw [epReducedGF_eq_tsum hα0 hα1 ht hz, ← hrow.tsum_eq]
    have h1 : (∑' n : ℕ, (epReducedGFCoeff α n t : ℂ) * z ^ n) =
        ∑' n : ℕ, ∑' k : ℕ, gfGridTerm α q z (n, k) :=
      tsum_congr fun n ↦ (hasSum_gfGridTerm_col hα0 ht z n).tsum_eq.symm
    have h2 : (∑' k : ℕ, (q : ℂ) ^ k * ((1 - z) ^ (α : ℂ))⁻¹ ^ k) =
        ∑' k : ℕ, ∑' n : ℕ, gfGridTerm α q z (n, k) :=
      tsum_congr fun k ↦ (hasSum_gfGridTerm_row hz1 k).tsum_eq.symm
    rw [h1, h2, Summable.tsum_comm (f := fun k n ↦ gfGridTerm α q z (n, k))
      (hg_sum.comp_injective Prod.swap_injective)]
  have hcpow_ne : (1 - z) ^ (α : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h1z_ne]
    exact Complex.exp_ne_zero _
  have hexp_ne : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
  have hden_ne : ((Real.exp t - 1 : ℝ) : ℂ) - (Real.exp t : ℂ) * (1 - z) ^ (α : ℂ) ≠ 0 := by
    intro h0
    have h1 : (q : ℂ) * ((1 - z) ^ (α : ℂ))⁻¹ = 1 := by
      dsimp only [q]
      rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
      rw [Complex.ofReal_sub, Complex.ofReal_one] at h0
      field_simp [hexp_ne, hcpow_ne]
      linear_combination h0
    have hnorm1 : ‖(q : ℂ) * ((1 - z) ^ (α : ℂ))⁻¹‖ = 1 := by rw [h1, norm_one]
    linarith
  have h1_sub_q_ne : 1 - (q : ℂ) * ((1 - z) ^ (α : ℂ))⁻¹ ≠ 0 := by
    intro h0
    have h1 : (q : ℂ) * ((1 - z) ^ (α : ℂ))⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    have hnorm1 : ‖(q : ℂ) * ((1 - z) ^ (α : ℂ))⁻¹‖ = 1 := by rw [h1, norm_one]
    linarith
  rw [epReducedGF_def] at heq_red
  have hF_eq : epMGFGeneratingFunction α t z =
      (1 / (1 - z)) * (1 - (q : ℂ) * ((1 - z) ^ (α : ℂ))⁻¹)⁻¹ := by
    have hm := congrArg (fun w : ℂ ↦ (1 / (1 - z)) * w) heq_red
    rw [one_div, ← mul_assoc, inv_mul_cancel₀ h1z_ne, one_mul, ← one_div] at hm
    exact hm
  rw [hF_eq, epMGFClosedForm_def]
  congr 1
  dsimp only [q]
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
  rw [Complex.ofReal_sub, Complex.ofReal_one] at hden_ne
  generalize hE_eq : (Real.exp t : ℂ) = E at hexp_ne hden_ne h1_sub_q_ne ⊢
  generalize hP_eq : (1 - z) ^ (α : ℂ) = P at hcpow_ne hden_ne h1_sub_q_ne ⊢
  have hden_ne' : E * P - (E - 1) ≠ 0 := by
    intro h0; apply hden_ne; linear_combination -h0
  field_simp [hexp_ne, hcpow_ne, hden_ne, hden_ne', h1_sub_q_ne]
  ring

private lemma measurable_numBlocks' (n : ℕ) : Measurable (fun ω : EPΩ ↦ (numBlocks n ω : ℝ)) := by
  cases n with
  | zero =>
    have hconst : (fun ω : EPΩ ↦ (numBlocks 0 ω : ℝ)) = fun _ ↦ 0 := by
      ext ω
      simp [Nat.eq_zero_of_le_zero (numBlocks_le 0 ω)]
    rw [hconst]; exact measurable_const
  | succ m =>
    exact (Measurable.of_discrete (f := fun Q : PartitionN m ↦ (Q.parts.card : ℝ))).comp
      (measurable_pi_apply m)

private noncomputable def complexEpMGF (α : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  ∫ ω, Complex.exp (w * (numBlocks n ω : ℂ)) ∂epMeasure α 0

private lemma complexEpMGF_ofReal (α : ℝ) (n : ℕ) (t : ℝ) :
    complexEpMGF α n (t : ℂ) = (epMGF α 0 n t : ℂ) := by
  dsimp only [complexEpMGF]
  rw [epMGF_def, ProbabilityTheory.mgf]
  have hrew : (fun ω : EPΩ ↦ Complex.exp ((t : ℂ) * (numBlocks n ω : ℂ))) =
      fun ω : EPΩ ↦ (Real.exp (t * (numBlocks n ω : ℝ)) : ℂ) := by
    ext ω
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_exp]
  rw [hrew]
  exact integral_ofReal

private lemma integrable_complexEpMGF_integrand (α : ℝ) (n : ℕ) (w : ℂ) :
    Integrable (fun ω : EPΩ ↦ Complex.exp (w * (numBlocks n ω : ℂ))) (epMeasure α 0) := by
  have hrew : (fun ω : EPΩ ↦ Complex.exp (w * (numBlocks n ω : ℂ))) =
      fun ω : EPΩ ↦ Complex.exp (w * ((numBlocks n ω : ℝ) : ℂ)) := by
    ext ω; rw [Complex.ofReal_natCast]
  rw [hrew]
  have hmeas : AEStronglyMeasurable
      (fun ω : EPΩ ↦ Complex.exp (w * ((numBlocks n ω : ℝ) : ℂ))) (epMeasure α 0) :=
    (Complex.measurable_exp.comp
      (measurable_const.mul
        (Complex.measurable_ofReal.comp (measurable_numBlocks' n)))).aestronglyMeasurable
  refine Integrable.of_bound hmeas (Real.exp ((n : ℝ) * max w.re 0)) (ae_of_all _ fun ω ↦ ?_)
  rw [Complex.norm_exp, Complex.ofReal_natCast]
  refine Real.exp_le_exp.mpr ?_
  have hre : (w * (numBlocks n ω : ℂ)).re = w.re * (numBlocks n ω : ℝ) := by simp
  rw [hre]
  have hk_nn : (0 : ℝ) ≤ (numBlocks n ω : ℝ) := Nat.cast_nonneg _
  have hk_le : (numBlocks n ω : ℝ) ≤ (n : ℝ) := by exact_mod_cast numBlocks_le n ω
  calc w.re * (numBlocks n ω : ℝ)
      ≤ max w.re 0 * (numBlocks n ω : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ 0) hk_nn
    _ ≤ max w.re 0 * (n : ℝ) := mul_le_mul_of_nonneg_left hk_le (le_max_right _ 0)
    _ = (n : ℝ) * max w.re 0 := mul_comm _ _

private lemma differentiable_complexEpMGF (α : ℝ) : ∀ n : ℕ, 1 ≤ n →
    Differentiable ℂ (complexEpMGF α n)
  | 1, _ => by
    have heq : complexEpMGF α 1 = fun w : ℂ ↦ Complex.exp w := by
      ext w
      dsimp only [complexEpMGF]
      have hfn : (fun ω : EPΩ ↦ Complex.exp (w * (numBlocks 1 ω : ℂ))) =
          fun _ ↦ Complex.exp w := by
        ext ω; simp [numBlocks_one ω]
      rw [hfn, integral_const]
      simp [Measure.real]
    rw [heq]
    exact Complex.differentiable_exp
  | m + 2, _ => by
    have heq : complexEpMGF α (m + 2) = fun w : ℂ ↦
        ∑ Q : PartitionN (m + 1),
          ((epMeasure α 0).real {ω | ω (m + 1) = Q} : ℂ) *
            Complex.exp (w * (Q.parts.card : ℂ)) := by
      ext w
      have hint := integrable_complexEpMGF_integrand α (m + 2) w
      have hnum : ∀ ω : EPΩ, numBlocks (m + 2) ω = (ω (m + 1)).parts.card := fun _ ↦ rfl
      apply Complex.ext
      · dsimp only [complexEpMGF]
        rw [← RCLike.re_to_complex, ← integral_re hint]
        simp only [Complex.re_sum, RCLike.re_to_complex, Complex.re_ofReal_mul, hnum]
        exact integral_comp_eval_eq_sum α 0 (m + 1)
          (fun Q : PartitionN (m + 1) ↦ (Complex.exp (w * (Q.parts.card : ℂ))).re)
      · dsimp only [complexEpMGF]
        rw [← RCLike.im_to_complex, ← integral_im hint]
        simp only [Complex.im_sum, RCLike.im_to_complex, Complex.im_ofReal_mul, hnum]
        exact integral_comp_eval_eq_sum α 0 (m + 1)
          (fun Q : PartitionN (m + 1) ↦ (Complex.exp (w * (Q.parts.card : ℂ))).im)
    rw [heq]
    refine Differentiable.fun_sum fun Q _ ↦ ?_
    exact ((Complex.differentiable_exp.comp
      (differentiable_id.mul_const (Q.parts.card : ℂ))).const_mul _)

private lemma norm_complexEpMGF_le (α : ℝ) (n : ℕ) (w : ℂ) :
    ‖complexEpMGF α n w‖ ≤ Real.exp ((n : ℝ) * max w.re 0) := by
  dsimp only [complexEpMGF]
  have h1 : ‖∫ ω, Complex.exp (w * (numBlocks n ω : ℂ)) ∂epMeasure α 0‖ ≤
      ∫ _ : EPΩ, Real.exp ((n : ℝ) * max w.re 0) ∂epMeasure α 0 := by
    refine norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun ω ↦ ?_)
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (w * (numBlocks n ω : ℂ)).re = w.re * (numBlocks n ω : ℝ) := by simp
    rw [hre]
    have hk_nonneg : (0 : ℝ) ≤ (numBlocks n ω : ℝ) := Nat.cast_nonneg _
    have hk_le : (numBlocks n ω : ℝ) ≤ (n : ℝ) := by exact_mod_cast numBlocks_le n ω
    calc w.re * (numBlocks n ω : ℝ)
        ≤ max w.re 0 * (numBlocks n ω : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ 0) hk_nonneg
      _ ≤ max w.re 0 * (n : ℝ) := mul_le_mul_of_nonneg_left hk_le (le_max_right _ 0)
      _ = (n : ℝ) * max w.re 0 := mul_comm _ _
  simpa [Measure.real] using h1

/-- Closed-form formula for the generating function $F(t, z)$ (`\eqref{SOLF}` in Lemma
`\label{L-GF}`): for $\alpha \in (0, 1)$, $t \in \mathbb{R}$, and
$\|z\| < \mathrm{epMGFRadius}(\alpha, t)$,
$$F(t, z) = \frac{1}{1 - z}\left(1 - \frac{e^t - 1}{(e^t - 1) - e^t (1 - z)^\alpha}\right).$$ -/
theorem epMGFGeneratingFunction_eq_closedForm {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ)
    {z : ℂ} (hz : ‖z‖ < epMGFRadius α t) :
    epMGFGeneratingFunction α t z = epMGFClosedForm α t z := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [epMGFGeneratingFunction_zero_arg, epMGFClosedForm_def]
    simp only [sub_zero, ne_eq, one_ne_zero, not_false_eq_true, div_self, Complex.one_cpow,
      mul_one, one_mul]
    have hexp_ne : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
    have hden_ne : ((Real.exp t - 1 : ℝ) : ℂ) - (Real.exp t : ℂ) ≠ 0 := by
      rw [Complex.ofReal_sub, Complex.ofReal_one]; simp
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [hexp_ne, hden_ne]
    ring
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hz1 : ‖z‖ < 1 := by rwa [epMGFRadius_of_nonpos α ht_neg.le] at hz
    let R : ℝ := -Real.log ‖z‖
    have hR_pos : 0 < R := neg_pos.mpr (Real.log_neg hz_pos hz1)
    let U : Set ℂ := {w : ℂ | w.re < R}
    have hU_open : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
    have hU_conn : IsPreconnected U := (convex_halfSpace_re_lt R).isPreconnected
    let Fℂ : ℂ → ℂ := fun w ↦ ∑' n : ℕ, complexEpMGF α (n + 1) w * z ^ n
    let Gℂ : ℂ → ℂ := fun w ↦
      (1 / (1 - z)) *
        (1 - (Complex.exp w - 1) / ((Complex.exp w - 1) - Complex.exp w * (1 - z) ^ (α : ℂ)))
    have hFℂ_diff : DifferentiableOn ℂ Fℂ U := by
      intro w hw
      have hw_lt : w.re < R := hw
      let M : ℝ := max ((w.re + R) / 2) 0
      let V : Set ℂ := {ζ : ℂ | ζ.re < (w.re + R) / 2}
      have hV_open : IsOpen V := isOpen_lt Complex.continuous_re continuous_const
      have hwV : w ∈ V := by
        change w.re < (w.re + R) / 2
        linarith
      have hM_lt_R : M < R := by
        dsimp only [M]
        exact max_lt (by linarith) hR_pos
      let qM : ℝ := Real.exp M * ‖z‖
      have hqM0 : 0 ≤ qM := by positivity
      have hqM1 : qM < 1 := by
        dsimp only [qM]
        have hz_eq : ‖z‖ = Real.exp (-R) := by
          dsimp only [R]; rw [neg_neg, Real.exp_log hz_pos]
        rw [hz_eq, ← Real.exp_add, Real.exp_lt_one_iff]
        linarith
      have hdiffV : DifferentiableOn ℂ Fℂ V := by
        refine Complex.differentiableOn_tsum_of_summable_norm
          (u := fun n : ℕ ↦ Real.exp M * qM ^ n)
          ((summable_geometric_of_lt_one hqM0 hqM1).mul_left _)
          (fun n ↦ ((differentiable_complexEpMGF α (n + 1) (Nat.le_add_left 1 n)).mul_const
            (z ^ n)).differentiableOn)
          hV_open (fun n ζ hζ ↦ ?_)
        have hζ_lt : ζ.re ≤ M := by
          have : ζ.re < (w.re + R) / 2 := hζ
          exact le_trans this.le (le_max_left _ 0)
        rw [norm_mul, norm_pow]
        have hnorm := norm_complexEpMGF_le α (n + 1) ζ
        have hmon : Real.exp (((n + 1 : ℕ) : ℝ) * max ζ.re 0) ≤
            Real.exp (((n + 1 : ℕ) : ℝ) * M) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          exact max_le hζ_lt (le_max_right _ 0)
        have hpow : Real.exp (((n + 1 : ℕ) : ℝ) * M) = Real.exp M * Real.exp M ^ n := by
          rw [show (((n + 1 : ℕ) : ℝ) * M) = M + (n : ℝ) * M by push_cast; ring,
            Real.exp_add, Real.exp_nat_mul]
        calc ‖complexEpMGF α (n + 1) ζ‖ * ‖z‖ ^ n
            ≤ Real.exp (((n + 1 : ℕ) : ℝ) * max ζ.re 0) * ‖z‖ ^ n :=
              mul_le_mul_of_nonneg_right hnorm (pow_nonneg (norm_nonneg z) n)
          _ ≤ (Real.exp M * Real.exp M ^ n) * ‖z‖ ^ n :=
              mul_le_mul_of_nonneg_right (hmon.trans_eq hpow) (pow_nonneg (norm_nonneg z) n)
          _ = Real.exp M * qM ^ n := by dsimp only [qM]; rw [mul_pow]; ring
      exact (hdiffV.differentiableAt (hV_open.mem_nhds hwV)).differentiableWithinAt
    have hGℂ_diff : DifferentiableOn ℂ Gℂ U := by
      intro w hw
      have hw_lt : w.re < R := hw
      have hden_ne : (Complex.exp w - 1) - Complex.exp w * (1 - z) ^ (α : ℂ) ≠ 0 := by
        intro h0
        have h1 : Complex.exp w * (1 - (1 - z) ^ (α : ℂ)) = 1 := by linear_combination h0
        have hnorm1 : ‖Complex.exp w * (1 - (1 - z) ^ (α : ℂ))‖ = 1 := by rw [h1, norm_one]
        have hz_eq : ‖z‖ = Real.exp (-R) := by
          dsimp only [R]; rw [neg_neg, Real.exp_log hz_pos]
        have hle : ‖Complex.exp w * (1 - (1 - z) ^ (α : ℂ))‖ < 1 := by
          rw [norm_mul, Complex.norm_exp]
          calc Real.exp w.re * ‖1 - (1 - z) ^ (α : ℂ)‖
              ≤ Real.exp w.re * ‖z‖ := mul_le_mul_of_nonneg_left
                (norm_one_sub_one_sub_cpow_le hα0 hα1 hz1) (Real.exp_pos _).le
            _ = Real.exp (w.re - R) := by rw [hz_eq, ← Real.exp_add, ← sub_eq_add_neg]
            _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      have hd : DifferentiableAt ℂ Gℂ w := by
        dsimp only [Gℂ]
        refine (differentiableAt_const _).mul ((differentiableAt_const _).sub
          ((Complex.differentiable_exp.differentiableAt.sub (differentiableAt_const _)).div
            ((Complex.differentiable_exp.differentiableAt.sub (differentiableAt_const _)).sub
              (Complex.differentiable_exp.differentiableAt.mul (differentiableAt_const _)))
            hden_ne))
      exact hd.differentiableWithinAt
    have hFℂ_real : ∀ s : ℝ, Fℂ (s : ℂ) = epMGFGeneratingFunction α s z := by
      intro s
      dsimp only [Fℂ]
      rw [epMGFGeneratingFunction_def]
      refine tsum_congr fun n ↦ ?_
      rw [complexEpMGF_ofReal]
    have hGℂ_real : ∀ s : ℝ, Gℂ (s : ℂ) = epMGFClosedForm α s z := by
      intro s
      dsimp only [Gℂ]
      rw [epMGFClosedForm_def]
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]
    have hz₀_mem : ((R / 2 : ℝ) : ℂ) ∈ U := by
      change ((R / 2 : ℝ) : ℂ).re < R
      simp only [Complex.ofReal_re]
      linarith
    have hfreq : ∃ᶠ w in 𝓝[≠] ((R / 2 : ℝ) : ℂ), Fℂ w = Gℂ w := by
      have hsub : Set.Ioo (0 : ℝ) R ∈ 𝓝 (R / 2 : ℝ) :=
        Ioo_mem_nhds (by linarith) (by linarith)
      have hmap : Filter.Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[≠] (R / 2 : ℝ))
          (𝓝[≠] ((R / 2 : ℝ) : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun _ hs ↦ Complex.ofReal_inj.ne.mpr hs)
      have hev : ∀ᶠ s : ℝ in 𝓝[≠] (R / 2 : ℝ), Fℂ (s : ℂ) = Gℂ (s : ℂ) := by
        filter_upwards [nhdsWithin_le_nhds hsub] with s hs
        rw [hFℂ_real s, hGℂ_real s]
        have hzs : ‖z‖ < Real.exp (-s) := by
          have hz_eq : ‖z‖ = Real.exp (-R) := by
            dsimp only [R]; rw [neg_neg, Real.exp_log hz_pos]
          rw [hz_eq]
          exact Real.exp_lt_exp.mpr (by linarith [hs.2])
        exact epMGFGeneratingFunction_eq_closedForm_of_pos hα0 hα1 hs.1
          (hzs.trans (exp_neg_lt_epMGFRadius_of_pos hα0 hα1 hs.1))
      exact hmap.frequently hev.frequently
    have ht_mem : (t : ℂ) ∈ U := by
      change (t : ℂ).re < R
      simp only [Complex.ofReal_re]
      linarith
    have heq := (hFℂ_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
      (hGℂ_diff.analyticOnNhd hU_open) hU_conn hz₀_mem hfreq ht_mem
    rwa [hFℂ_real t, hGℂ_real t] at heq
  · have hz1 : ‖z‖ < 1 := by simpa using hz
    rw [epMGFGeneratingFunction_zero_param α hz1, epMGFClosedForm_def]
    simp
  · exact epMGFGeneratingFunction_eq_closedForm_of_pos hα0 hα1 ht_pos hz

private lemma epMGFClosedForm_eq_neg_div {α t : ℝ} {z : ℂ}
    (hD : ((Real.exp t - 1 : ℝ) : ℂ) - (Real.exp t : ℂ) * (1 - z) ^ (α : ℂ) ≠ 0) :
    epMGFClosedForm α t z =
      -((Real.exp t : ℂ) * (1 - z) ^ (α : ℂ)) /
        ((1 - z) * (((Real.exp t - 1 : ℝ) : ℂ) - (Real.exp t : ℂ) * (1 - z) ^ (α : ℂ))) := by
  rw [epMGFClosedForm_def]
  by_cases h1 : 1 - z = 0
  · simp [h1]
  field_simp [h1, hD]
  ring

private lemma hasDerivAt_one_sub_cpow {α : ℝ} {z : ℂ} (hz1 : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ ↦ (1 - w) ^ (α : ℂ))
      (-((α : ℂ) * (1 - z) ^ (α : ℂ)) / (1 - z)) z := by
  have h1z_re : 0 < (1 - z).re := by
    have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have h1z_ne : 1 - z ≠ 0 := fun h ↦ by simp [h] at h1z_re
  have h1z_slit : 1 - z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl h1z_re)
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  have hd := hsub.cpow_const (c := (α : ℂ)) h1z_slit
  refine hd.congr_deriv ?_
  have hcpow_sub : (1 - z) ^ ((α : ℂ) - 1) = (1 - z) ^ (α : ℂ) / (1 - z) := by
    rw [Complex.cpow_sub _ _ h1z_ne, Complex.cpow_one]
  rw [hcpow_sub]
  ring

private lemma epMGFClosedForm_denom_ne_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ)
    {z : ℂ} (hz : ‖z‖ < epMGFRadius α t) :
    ((Real.exp t - 1 : ℝ) : ℂ) - (Real.exp t : ℂ) * (1 - z) ^ (α : ℂ) ≠ 0 := by
  rcases le_or_gt t 0 with ht | ht
  · have hz1 : ‖z‖ < 1 := by rwa [epMGFRadius_of_nonpos α ht] at hz
    intro h0
    have h1 : (Real.exp t : ℂ) * (1 - (1 - z) ^ (α : ℂ)) = 1 := by
      rw [Complex.ofReal_sub, Complex.ofReal_one] at h0
      linear_combination h0
    have hnorm1 : ‖(Real.exp t : ℂ) * (1 - (1 - z) ^ (α : ℂ))‖ = 1 := by rw [h1, norm_one]
    have hle : ‖(Real.exp t : ℂ) * (1 - (1 - z) ^ (α : ℂ))‖ < 1 := by
      rw [norm_mul, Complex.norm_real (Real.exp t), Real.norm_of_nonneg (Real.exp_pos t).le]
      calc Real.exp t * ‖1 - (1 - z) ^ (α : ℂ)‖
          ≤ Real.exp t * ‖z‖ := mul_le_mul_of_nonneg_left
            (norm_one_sub_one_sub_cpow_le hα0 hα1 hz1) (Real.exp_pos t).le
        _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr ht) (norm_nonneg z)
        _ = ‖z‖ := one_mul _
        _ < 1 := hz1
    linarith
  · have hzd : ‖z‖ < contractionFactor α t := by rwa [epMGFRadius_of_pos α ht] at hz
    have hz1 : ‖z‖ < 1 := hzd.trans (contractionFactor_lt_one hα0 ht)
    have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, norm_one] at hz1; exact lt_irrefl 1 hz1
    let q : ℝ := (Real.exp t - 1) / Real.exp t
    have hq0 : 0 < q := by
      dsimp only [q]; rw [← one_sub_exp_neg_eq']
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
    have hu1 : q * (1 - ‖z‖) ^ (-α) < 1 := by
      have hq_rpow_lt : q ^ (1 / α) < 1 - ‖z‖ := by
        rw [contractionFactor_def] at hzd
        dsimp only [q]; linarith
      have hq_lt : q < (1 - ‖z‖) ^ α := by
        calc q = (q ^ (1 / α)) ^ α := by
              rw [← Real.rpow_mul hq0.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
          _ < (1 - ‖z‖) ^ α := Real.rpow_lt_rpow (Real.rpow_nonneg hq0.le _) hq_rpow_lt hα0
      have h1z_pos : 0 < 1 - ‖z‖ := by linarith
      calc q * (1 - ‖z‖) ^ (-α)
          < (1 - ‖z‖) ^ α * (1 - ‖z‖) ^ (-α) :=
            mul_lt_mul_of_pos_right hq_lt (Real.rpow_pos_of_pos h1z_pos (-α))
        _ = (1 - ‖z‖) ^ (α + -α) := (Real.rpow_add h1z_pos α (-α)).symm
        _ = 1 := by simp
    have hnorm_q_lt : ‖(q : ℂ) * ((1 - z) ^ (α : ℂ))⁻¹‖ < 1 := by
      have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr h1z_ne
      have h1z_sub : 1 - ‖z‖ ≤ ‖1 - z‖ := by simpa using norm_sub_norm_le (1 : ℂ) z
      have hnorm_cpow : ‖(1 - z) ^ (α : ℂ)‖ = ‖1 - z‖ ^ α := by
        rw [Complex.cpow_def_of_ne_zero h1z_ne, Complex.norm_exp, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
          Real.rpow_def_of_pos h1z_pos, mul_comm]
      rw [norm_mul, Complex.norm_real q, Real.norm_of_nonneg hq0.le, norm_inv, hnorm_cpow]
      calc q * (‖1 - z‖ ^ α)⁻¹
          ≤ q * (1 - ‖z‖) ^ (-α) := by
            refine mul_le_mul_of_nonneg_left ?_ hq0.le
            rw [Real.rpow_neg (by linarith [norm_nonneg z])]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith [norm_nonneg z]) α)
              (Real.rpow_le_rpow (by linarith [norm_nonneg z]) h1z_sub hα0.le)
        _ < 1 := hu1
    have hcpow_ne : (1 - z) ^ (α : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h1z_ne]
      exact Complex.exp_ne_zero _
    have hexp_ne : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
    intro h0
    have h1 : (q : ℂ) * ((1 - z) ^ (α : ℂ))⁻¹ = 1 := by
      dsimp only [q]
      rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
      rw [Complex.ofReal_sub, Complex.ofReal_one] at h0
      field_simp [hexp_ne, hcpow_ne]
      linear_combination h0
    have hnorm1 : ‖(q : ℂ) * ((1 - z) ^ (α : ℂ))⁻¹‖ = 1 := by rw [h1, norm_one]
    linarith

/-- First-order linear partial differential equation (`\eqref{DIFEQF}`): for $\alpha \in (0, 1)$,
$t \in \mathbb{R}$, and $\|z\| < \mathrm{epMGFRadius}(\alpha, t)$,
$$(1 - z) \frac{\partial F}{\partial z}(t, z) +
  \alpha (1 - e^t) \frac{\partial F}{\partial t}(t, z) = F(t, z).$$ -/
theorem epMGFGeneratingFunction_pde {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ)
    {z : ℂ} (hz : ‖z‖ < epMGFRadius α t) :
    (1 - z) * deriv (epMGFGeneratingFunction α t) z +
      (α : ℂ) * (1 - (Real.exp t : ℂ)) * deriv (fun s : ℝ ↦ epMGFGeneratingFunction α s z) t =
        epMGFGeneratingFunction α t z := by
  have hz1 : ‖z‖ < 1 := lt_of_lt_of_le hz (epMGFRadius_le_one hα0 t)
  have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hz1; exact lt_irrefl 1 hz1
  have hD_ne : ((Real.exp t - 1 : ℝ) : ℂ) - (Real.exp t : ℂ) * (1 - z) ^ (α : ℂ) ≠ 0 :=
    epMGFClosedForm_denom_ne_zero hα0 hα1 t hz
  set E : ℂ := (Real.exp t : ℂ)
  set P : ℂ := (1 - z) ^ (α : ℂ)
  have hP_deriv : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ (α : ℂ)) (-((α : ℂ) * P) / (1 - z)) z :=
    hasDerivAt_one_sub_cpow hz1
  have hE_deriv : HasDerivAt (fun s : ℝ ↦ (Real.exp s : ℂ)) E t :=
    (Real.hasDerivAt_exp t).ofReal_comp
  have heq_z : epMGFGeneratingFunction α t =ᶠ[𝓝 z] epMGFClosedForm α t := by
    have hopen : IsOpen {w : ℂ | ‖w‖ < epMGFRadius α t} :=
      isOpen_lt continuous_norm continuous_const
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact epMGFGeneratingFunction_eq_closedForm hα0 hα1 t hw
  have heq_t : (fun s : ℝ ↦ epMGFGeneratingFunction α s z) =ᶠ[𝓝 t]
      fun s : ℝ ↦ epMGFClosedForm α s z := by
    have hopen : IsOpen {s : ℝ | ‖z‖ < epMGFRadius α s} :=
      isOpen_lt continuous_const (continuous_epMGFRadius hα0)
    filter_upwards [hopen.mem_nhds hz] with s hs
    exact epMGFGeneratingFunction_eq_closedForm hα0 hα1 s hs
  rw [heq_z.deriv_eq, heq_t.deriv_eq, epMGFGeneratingFunction_eq_closedForm hα0 hα1 t hz]
  have hFz_closed : HasDerivAt (epMGFClosedForm α t)
      ((E * P * ((α : ℂ) * (E - 1) - (((Real.exp t - 1 : ℝ) : ℂ) - E * P))) /
        ((1 - z) ^ 2 * (((Real.exp t - 1 : ℝ) : ℂ) - E * P) ^ 2)) z := by
    have hnum : HasDerivAt (fun w : ℂ ↦ -(E * (1 - w) ^ (α : ℂ)))
        (-(E * (-((α : ℂ) * P) / (1 - z)))) z :=
      (hP_deriv.const_mul E).neg
    have h2 : HasDerivAt (fun w : ℂ ↦ ((Real.exp t - 1 : ℝ) : ℂ) - E * (1 - w) ^ (α : ℂ))
        (-(E * (-((α : ℂ) * P) / (1 - z)))) z :=
      (hP_deriv.const_mul E).const_sub _
    have hden : HasDerivAt (fun w : ℂ ↦
        (1 - w) * (((Real.exp t - 1 : ℝ) : ℂ) - E * (1 - w) ^ (α : ℂ)))
        ((-1) * (((Real.exp t - 1 : ℝ) : ℂ) - E * P) +
          (1 - z) * (-(E * (-((α : ℂ) * P) / (1 - z))))) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
      exact h1.mul h2
    have hfun : epMGFClosedForm α t =ᶠ[𝓝 z] fun w : ℂ ↦
        -(E * (1 - w) ^ (α : ℂ)) /
          ((1 - w) * (((Real.exp t - 1 : ℝ) : ℂ) - E * (1 - w) ^ (α : ℂ))) := by
      filter_upwards [h2.continuousAt.eventually_ne hD_ne] with w hw
      exact epMGFClosedForm_eq_neg_div hw
    have hdiv := (hnum.div hden (mul_ne_zero h1z_ne hD_ne)).congr_of_eventuallyEq hfun
    refine hdiv.congr_deriv ?_
    generalize hD_eq : ((Real.exp t - 1 : ℝ) : ℂ) - E * P = D at hD_ne ⊢
    have hD_rel : D + E * P = E - 1 := by
      rw [← hD_eq, Complex.ofReal_sub, Complex.ofReal_one]; ring
    field_simp [h1z_ne, hD_ne]
    linear_combination (α : ℂ) * E * P * hD_rel
  have hFt_closed : HasDerivAt (fun s : ℝ ↦ epMGFClosedForm α s z)
      ((E * P) / ((1 - z) * (((Real.exp t - 1 : ℝ) : ℂ) - E * P) ^ 2)) t := by
    have hnum : HasDerivAt (fun s : ℝ ↦ -((Real.exp s : ℂ) * P)) (-(E * P)) t :=
      (hE_deriv.mul_const P).neg
    have h1 : HasDerivAt (fun s : ℝ ↦ ((Real.exp s - 1 : ℝ) : ℂ) - (Real.exp s : ℂ) * P)
        (E - E * P) t := by
      have hrew : (fun s : ℝ ↦ ((Real.exp s - 1 : ℝ) : ℂ) - (Real.exp s : ℂ) * P) =
          fun s : ℝ ↦ ((Real.exp s : ℂ) - 1) - (Real.exp s : ℂ) * P := by
        ext s; rw [Complex.ofReal_sub, Complex.ofReal_one]
      rw [hrew]
      exact (hE_deriv.sub_const 1).sub (hE_deriv.mul_const P)
    have hden : HasDerivAt (fun s : ℝ ↦
        (1 - z) * (((Real.exp s - 1 : ℝ) : ℂ) - (Real.exp s : ℂ) * P))
        ((1 - z) * (E - E * P)) t :=
      h1.const_mul (1 - z)
    have hfun : (fun s : ℝ ↦ epMGFClosedForm α s z) =ᶠ[𝓝 t] fun s : ℝ ↦
        -((Real.exp s : ℂ) * P) /
          ((1 - z) * (((Real.exp s - 1 : ℝ) : ℂ) - (Real.exp s : ℂ) * P)) := by
      filter_upwards [h1.continuousAt.eventually_ne hD_ne] with s hs
      exact epMGFClosedForm_eq_neg_div hs
    have hdiv := (hnum.div hden (mul_ne_zero h1z_ne hD_ne)).congr_of_eventuallyEq hfun
    refine hdiv.congr_deriv ?_
    generalize hD_eq : ((Real.exp t - 1 : ℝ) : ℂ) - E * P = D at hD_ne ⊢
    have hD_rel : D - (E - E * P) = -1 := by
      rw [← hD_eq, Complex.ofReal_sub, Complex.ofReal_one]; ring
    field_simp [h1z_ne, hD_ne]
    linear_combination -(E * P * hD_rel)
  rw [hFz_closed.deriv, hFt_closed.deriv, epMGFClosedForm_eq_neg_div hD_ne]
  change (1 - z) * ((E * P * ((α : ℂ) * (E - 1) - (((Real.exp t - 1 : ℝ) : ℂ) - E * P))) /
        ((1 - z) ^ 2 * (((Real.exp t - 1 : ℝ) : ℂ) - E * P) ^ 2)) +
      (α : ℂ) * (1 - E) *
        ((E * P) / ((1 - z) * (((Real.exp t - 1 : ℝ) : ℂ) - E * P) ^ 2)) =
    -(E * P) / ((1 - z) * (((Real.exp t - 1 : ℝ) : ℂ) - E * P))
  generalize hD_eq : ((Real.exp t - 1 : ℝ) : ℂ) - E * P = D at hD_ne ⊢
  field_simp [h1z_ne, hD_ne]
  ring

end Papers.arxiv_2503_06783
