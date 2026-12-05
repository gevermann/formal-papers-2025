module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finn Rudolph, "Choosing iteration maps for
   the parallel Pollard rho method", arXiv:2506.12844, https://arxiv.org/abs/2506.12844, DOI:
   https://doi.org/10.1007/s10623-026-01865-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12844.RandomMaps

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2506_12844.RayleighApprox

/-!
# Pointwise and Series Approximation of Step-Count Laws by the Rayleigh Density

This module proves Section 4, Lemma 3 (`\label{lemma:pq-diff}`) of Finn Rudolph,
*Choosing iteration maps for the parallel Pollard rho method* (`arXiv:2506.12844v1`), together with
the resulting $\ell^1$ and first-moment approximation bounds needed to replace the Rayleigh density
$Q_{q_i}(s)$ by the exact step-count law $P(S_i = s)$ in the parallel expectation multi-sum.

Both the Brent–Pollard collision-probability kernel `brentPollardProb` (equation `(2.2)`) and the
genuine step-count law `exactStepProb` / `(probMeasure M n d).real {ω | stepCount i ω = s}` on
$\Omega$ are treated:

* For `brentPollardProb`, both Lemma `3(a)` (`abs_rayleighDensity_sub_brentPollardProb_le`) and
  Lemma `3(b)` (`abs_rayleighDensity_sub_brentPollardProb_le_exp`) hold literally.
* For the genuine law `exactStepProb` on $\Omega$, Lemma `3(a)` holds uniformly with explicit
  constant $6$ for all $q = n / (d - 1) \ge 8$ (`abs_rayleighDensity_sub_exactStepProb_le`,
  `isBigO_rayleighDensity_sub_probMeasure_stepCount`), while Lemma `3(b)` holds in the sharp
  repaired form
  $\lvert Q_q(s) - P(S_i = s) \rvert \le \frac{2 s}{q} e^{-(s - 1)(s - 2) / (2 q)}$ for all
  $n \ge 1$, $d \ge 2$ with $d \mid n$, and $s \in \mathbb{N}$
  (`abs_rayleighDensity_sub_exactStepProb_le_exp`,
  `abs_rayleighDensity_sub_probMeasure_stepCount_le_exp`), accounting for the $(s - 1)$-factor
  product in `exactStepProb`.

## Main declarations

* `Papers.«arxiv-2506.12844».abs_rayleighDensity_sub_brentPollardProb_le`,
  `Papers.«arxiv-2506.12844».isBigO_rayleighDensity_sub_brentPollardProb`,
  `Papers.«arxiv-2506.12844».abs_rayleighDensity_sub_brentPollardProb_le_exp`:
  Lemma `3(a)` and Lemma `3(b)` for the Brent–Pollard kernel `brentPollardProb`.
* `Papers.«arxiv-2506.12844».abs_rayleighDensity_sub_exactStepProb_le`,
  `Papers.«arxiv-2506.12844».abs_rayleighDensity_sub_probMeasure_stepCount_le`,
  `Papers.«arxiv-2506.12844».isBigO_rayleighDensity_sub_probMeasure_stepCount`:
  Lemma `3(a)` for the exact law `exactStepProb` and `(probMeasure M n d).real`.
* `Papers.«arxiv-2506.12844».abs_rayleighDensity_sub_exactStepProb_le_exp`,
  `Papers.«arxiv-2506.12844».abs_rayleighDensity_sub_probMeasure_stepCount_le_exp`:
  repaired Lemma `3(b)` for the exact law on $\Omega$.
* `Papers.«arxiv-2506.12844».summable_abs_rayleighDensity_sub_exactStepProb`,
  `Papers.«arxiv-2506.12844».summable_mul_abs_rayleighDensity_sub_exactStepProb`,
  `Papers.«arxiv-2506.12844».tsum_mul_abs_rayleighDensity_sub_exactStepProb_tail_le`,
  `Papers.«arxiv-2506.12844».tsum_abs_rayleighDensity_sub_exactStepProb_le`,
  `Papers.«arxiv-2506.12844».tsum_mul_abs_rayleighDensity_sub_exactStepProb_le`,
  `Papers.«arxiv-2506.12844».tendsto_tsum_abs_rayleighDensity_sub_exactStepProb_zero`,
  `Papers.«arxiv-2506.12844».isLittleO_tsum_mul_abs_rayleighDensity_sub_exactStepProb_sqrt`:
  summability, tail bounds, total variation ($\ell^1$) convergence to $0$, and $o(\sqrt{n})$
  first-moment error bounds.

## Source correspondence

* `rho-k-formula.tex` (`arXiv:2506.12844v1`):
  * Section 4, `\label{lemma:pq-diff}`, part `(a)` (`\label{eq:P-Q-diff-bound-small}`):
    `abs_rayleighDensity_sub_brentPollardProb_le`,
    `isBigO_rayleighDensity_sub_brentPollardProb`,
    `abs_rayleighDensity_sub_exactStepProb_le`,
    `abs_rayleighDensity_sub_probMeasure_stepCount_le`,
    `isBigO_rayleighDensity_sub_probMeasure_stepCount`.
  * Section 4, `\label{lemma:pq-diff}`, part `(b)` (`\label{eq:P-Q-diff-bound-triv}`):
    `abs_rayleighDensity_sub_brentPollardProb_le_exp`,
    `abs_rayleighDensity_sub_exactStepProb_le_exp`,
    `abs_rayleighDensity_sub_probMeasure_stepCount_le_exp`.

## Formalization notes

* **Lemma `3(b)` (`\label{eq:P-Q-diff-bound-triv}`, `arXiv:2506.12844v1`)**: the bound
  $\lvert Q_{q_i}(s) - P(S_i = s) \rvert \le \frac{s}{q_i} e^{-(s - 1) s / (2 q_i)}$ holds for
  `brentPollardProb` (`abs_rayleighDensity_sub_brentPollardProb_le_exp`) but fails for the exact
  step-count law on $\Omega$ at $n = 2000, d_0 = 1000, s = 3$ (see `RandomMaps`). For the exact law,
  the sharp repaired bound $\frac{2 s}{q_i} e^{-(s - 1)(s - 2) / (2 q_i)}$ holds unconditionally for
  all $n \ge 1$, $d_i \ge 2$ with $d_i \mid n$, and $s \in \mathbb{N}$
  (`abs_rayleighDensity_sub_exactStepProb_le_exp`).
-/

@[expose] public section

namespace Papers.arxiv_2506_12844

open Asymptotics Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Nat Topology

/-! ### 1. Elementary Exponential and Product Estimates -/

private lemma exp_neg_sub_one_sub_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - (1 - x) ∧ Real.exp (-x) - (1 - x) ≤ x ^ 2 / 2 := by
  refine ⟨by linarith [Real.add_one_le_exp (-x)], ?_⟩
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt f (-1 + t + Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      refine ((hasDerivAt_pow 2 t).div_const 2).congr_deriv ?_; ring
    have h3 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      have hneg : HasDerivAt (fun u : ℝ ↦ -u) (-1) t := (hasDerivAt_id' t).neg
      simpa using hneg.exp
    refine ((h1.add h2).sub h3).congr_deriv ?_; ring
  have hmono : Monotone f := monotone_of_deriv_nonneg
    (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ by rw [(hderiv t).deriv]; linarith [Real.add_one_le_exp (-t)])
  have h0 : f 0 ≤ f x := hmono hx
  simp only [f, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, neg_zero, Real.exp_zero, sub_self] at h0
  linarith

private lemma half_mul_le_one_sub_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h := (exp_neg_sub_one_sub_bounds hx0).2
  nlinarith

private lemma mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have hle : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)]
  exact hle

private lemma abs_sub_le_of_nonneg_of_le {a b M : ℝ}
    (ha0 : 0 ≤ a) (haM : a ≤ M) (hb0 : 0 ≤ b) (hbM : b ≤ M) :
    |a - b| ≤ M :=
  abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma abs_prod_range_sub_le {m : ℕ} {a b : ℕ → ℝ}
    (ha : ∀ j < m, 0 ≤ a j ∧ a j ≤ 1) (hb : ∀ j < m, 0 ≤ b j ∧ b j ≤ 1) :
    |∏ j ∈ Finset.range m, a j - ∏ j ∈ Finset.range m, b j| ≤
      ∑ j ∈ Finset.range m, |a j - b j| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    have ha_lt : ∀ j < m, 0 ≤ a j ∧ a j ≤ 1 := fun j hj ↦ ha j (Nat.lt_succ_of_lt hj)
    have hb_lt : ∀ j < m, 0 ≤ b j ∧ b j ≤ 1 := fun j hj ↦ hb j (Nat.lt_succ_of_lt hj)
    have ham := ha m (Nat.lt_succ_self m)
    have hpb0 : 0 ≤ ∏ j ∈ Finset.range m, b j :=
      Finset.prod_nonneg fun j hj ↦ (hb_lt j (Finset.mem_range.mp hj)).1
    have hpb1 : ∏ j ∈ Finset.range m, b j ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj ↦ (hb_lt j (Finset.mem_range.mp hj)).1)
        (fun j hj ↦ (hb_lt j (Finset.mem_range.mp hj)).2)
    have hsplit : (∏ j ∈ Finset.range m, a j) * a m - (∏ j ∈ Finset.range m, b j) * b m =
        (∏ j ∈ Finset.range m, a j - ∏ j ∈ Finset.range m, b j) * a m +
          (∏ j ∈ Finset.range m, b j) * (a m - b m) := by ring
    rw [hsplit]
    calc |(∏ j ∈ Finset.range m, a j - ∏ j ∈ Finset.range m, b j) * a m +
            (∏ j ∈ Finset.range m, b j) * (a m - b m)|
        ≤ |(∏ j ∈ Finset.range m, a j - ∏ j ∈ Finset.range m, b j) * a m| +
            |(∏ j ∈ Finset.range m, b j) * (a m - b m)| := abs_add_le _ _
      _ = |∏ j ∈ Finset.range m, a j - ∏ j ∈ Finset.range m, b j| * a m +
            (∏ j ∈ Finset.range m, b j) * |a m - b m| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ham.1, abs_of_nonneg hpb0]
      _ ≤ |∏ j ∈ Finset.range m, a j - ∏ j ∈ Finset.range m, b j| * 1 + 1 * |a m - b m| := by
            gcongr; exact ham.2
      _ ≤ (∑ j ∈ Finset.range m, |a j - b j|) + |a m - b m| := by linarith [ih ha_lt hb_lt]

private lemma prod_range_exp_neg_div (m : ℕ) (q : ℝ) :
    ∏ j ∈ Finset.range m, Real.exp (-(j : ℝ) / q) =
      Real.exp (-((m : ℝ) * ((m : ℝ) - 1)) / (2 * q)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, ← Real.exp_add]
    congr 1
    simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv]
    ring

private lemma sum_range_sq_le (m : ℕ) :
    ∑ j ∈ Finset.range m, (j : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
  calc ∑ j ∈ Finset.range m, (j : ℝ) ^ 2
      ≤ ∑ _j ∈ Finset.range m, (m : ℝ) ^ 2 := Finset.sum_le_sum fun j hj ↦
        pow_le_pow_left₀ (Nat.cast_nonneg j) (by exact_mod_cast (Finset.mem_range.mp hj).le) 2
    _ = (m : ℝ) ^ 3 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma exp_neg_sub_exp_neg_abs_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    |Real.exp (-y) - Real.exp (-x)| ≤ y - x := by
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 0 ≤ 1 - Real.exp (-(y - x)) := by
    have : Real.exp (-(y - x)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have h3 : 1 - Real.exp (-(y - x)) ≤ y - x := by
    linarith [Real.add_one_le_exp (-(y - x))]
  have hfac : Real.exp (-y) - Real.exp (-x) = -(Real.exp (-x) * (1 - Real.exp (-(y - x)))) := by
    have : Real.exp (-x) * Real.exp (-(y - x)) = Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  rw [hfac, abs_neg, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h2)]
  calc Real.exp (-x) * (1 - Real.exp (-(y - x))) ≤ 1 * (y - x) :=
        mul_le_mul h1 h3 h2 zero_le_one
    _ = y - x := one_mul _

private lemma pow_div_pow_le_rpow {s q α : ℝ} (hq : 0 < q) (hs0 : 0 ≤ s) (hs : s ≤ q ^ α)
    (k m : ℕ) :
    s ^ k / q ^ m ≤ q ^ ((k : ℝ) * α - (m : ℝ)) := by
  have hsk : s ^ k ≤ q ^ ((k : ℝ) * α) := by
    calc s ^ k ≤ (q ^ α) ^ k := pow_le_pow_left₀ hs0 hs k
      _ = q ^ ((k : ℝ) * α) := by
        rw [← Real.rpow_natCast (q ^ α) k, ← Real.rpow_mul hq.le, mul_comm]
  calc s ^ k / q ^ m ≤ q ^ ((k : ℝ) * α) / q ^ m := by gcongr
    _ = q ^ ((k : ℝ) * α - (m : ℝ)) := by rw [← Real.rpow_natCast q m, ← Real.rpow_sub hq]

/-! ### 2. Lemma 3 for the Brent–Pollard Kernel (`brentPollardProb`) -/

/-- Uniform small-$s$ comparison between the Rayleigh density $Q_q$ and the Brent–Pollard
collision-probability kernel `brentPollardProb`: for $q \ge 1$, $1/2 \le \alpha < 2/3$, and
$s \le q^\alpha$, $\lvert Q_q(s) - \mathrm{brentPollardProb}(q, s) \rvert \le q^{4 \alpha - 3}$. -/
theorem abs_rayleighDensity_sub_brentPollardProb_le {q α : ℝ} (hq : 1 ≤ q)
    (hα1 : 1 / 2 ≤ α) (hα2 : α < 2 / 3) {s : ℕ} (hs : (s : ℝ) ≤ q ^ α) :
    |rayleighDensity q s - brentPollardProb q s| ≤ q ^ (4 * α - 3) := by
  have hq0 : 0 < q := by linarith
  rcases eq_or_ne s 0 with rfl | hs_ne
  · simp [brentPollardProb_def, Real.rpow_nonneg hq0.le]
  have hs_real1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs_ne
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hs_le_q : (s : ℝ) ≤ q := hs.trans <| by
    calc q ^ α ≤ q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq (by linarith)
      _ = q := Real.rpow_one q
  rw [rayleighDensity_apply, brentPollardProb_def, ite_eq_left hs_le_q]
  let P_exp : ℝ := ∏ j ∈ Finset.range s, Real.exp (-(j : ℝ) / q)
  let P_bp : ℝ := ∏ j ∈ Finset.range s, (1 - (j : ℝ) / q)
  have hsplit : ((s : ℝ) / q) * Real.exp (-(s : ℝ) ^ 2 / (2 * q)) - ((s : ℝ) / q) * P_bp =
      ((s : ℝ) / q) * (Real.exp (-(s : ℝ) ^ 2 / (2 * q)) - P_exp) +
        ((s : ℝ) / q) * (P_exp - P_bp) := by ring
  rw [hsplit]
  have hterm1 : |((s : ℝ) / q) * (Real.exp (-(s : ℝ) ^ 2 / (2 * q)) - P_exp)| ≤
      (1 / 2) * q ^ (4 * α - 3) := by
    have habs : |Real.exp (-(s : ℝ) ^ 2 / (2 * q)) - P_exp| ≤ (s : ℝ) / (2 * q) := by
      have hx : 0 ≤ (s : ℝ) * ((s : ℝ) - 1) / (2 * q) :=
        div_nonneg (by nlinarith) (by positivity)
      have hxy : (s : ℝ) * ((s : ℝ) - 1) / (2 * q) ≤ (s : ℝ) ^ 2 / (2 * q) :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      have h1 := exp_neg_sub_exp_neg_abs_le hx hxy
      have hP : P_exp = Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * q))) := by
        dsimp only [P_exp]; rw [prod_range_exp_neg_div, neg_div]
      rw [hP, show -(s : ℝ) ^ 2 / (2 * q) = -((s : ℝ) ^ 2 / (2 * q)) by ring]
      exact h1.trans (by rw [← sub_div]; exact le_of_eq (by ring))
    rw [abs_mul, abs_of_nonneg (div_nonneg hs_nn hq0.le)]
    have hp := pow_div_pow_le_rpow hq0 hs_nn hs 2 2
    norm_num at hp
    calc ((s : ℝ) / q) * |Real.exp (-(s : ℝ) ^ 2 / (2 * q)) - P_exp|
        ≤ ((s : ℝ) / q) * ((s : ℝ) / (2 * q)) := by gcongr
      _ = (1 / 2) * ((s : ℝ) ^ 2 / q ^ 2) := by ring
      _ ≤ (1 / 2) * q ^ (2 * α - 2) := by gcongr
      _ ≤ (1 / 2) * q ^ (4 * α - 3) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hq (by linarith)) (by norm_num)
  have hterm2 : |((s : ℝ) / q) * (P_exp - P_bp)| ≤ (1 / 2) * q ^ (4 * α - 3) := by
    have ha : ∀ j < s, 0 ≤ Real.exp (-(j : ℝ) / q) ∧ Real.exp (-(j : ℝ) / q) ≤ 1 := fun j _ ↦
      ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg j))
          hq0.le)⟩
    have hb : ∀ j < s, 0 ≤ 1 - (j : ℝ) / q ∧ 1 - (j : ℝ) / q ≤ 1 := fun j hj ↦ by
      have hj_le : (j : ℝ) ≤ q := (by exact_mod_cast hj.le : (j : ℝ) ≤ (s : ℝ)).trans hs_le_q
      exact ⟨sub_nonneg.mpr ((div_le_one hq0).mpr hj_le),
        sub_le_self 1 (div_nonneg (Nat.cast_nonneg j) hq0.le)⟩
    have hprod_diff : |P_exp - P_bp| ≤ (s : ℝ) ^ 3 / (2 * q ^ 2) := by
      calc |P_exp - P_bp|
          ≤ ∑ j ∈ Finset.range s, |Real.exp (-(j : ℝ) / q) - (1 - (j : ℝ) / q)| :=
            abs_prod_range_sub_le ha hb
        _ ≤ ∑ j ∈ Finset.range s, ((j : ℝ) / q) ^ 2 / 2 := Finset.sum_le_sum fun j _ ↦ by
            have hju := exp_neg_sub_one_sub_bounds (div_nonneg (Nat.cast_nonneg j) hq0.le)
            rw [show -(j : ℝ) / q = -((j : ℝ) / q) by ring, abs_of_nonneg hju.1]; exact hju.2
        _ = (∑ j ∈ Finset.range s, (j : ℝ) ^ 2) / (2 * q ^ 2) := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ (s : ℝ) ^ 3 / (2 * q ^ 2) := by gcongr; exact sum_range_sq_le s
    rw [abs_mul, abs_of_nonneg (div_nonneg hs_nn hq0.le)]
    have hp := pow_div_pow_le_rpow hq0 hs_nn hs 4 3
    norm_num at hp
    calc ((s : ℝ) / q) * |P_exp - P_bp|
        ≤ ((s : ℝ) / q) * ((s : ℝ) ^ 3 / (2 * q ^ 2)) := by gcongr
      _ = (1 / 2) * ((s : ℝ) ^ 4 / q ^ 3) := by ring
      _ ≤ (1 / 2) * q ^ (4 * α - 3) := by gcongr
  calc |((s : ℝ) / q) * (Real.exp (-(s : ℝ) ^ 2 / (2 * q)) - P_exp) +
          ((s : ℝ) / q) * (P_exp - P_bp)|
      ≤ |((s : ℝ) / q) * (Real.exp (-(s : ℝ) ^ 2 / (2 * q)) - P_exp)| +
          |((s : ℝ) / q) * (P_exp - P_bp)| := abs_add_le _ _
    _ ≤ (1 / 2) * q ^ (4 * α - 3) + (1 / 2) * q ^ (4 * α - 3) := add_le_add hterm1 hterm2
    _ = q ^ (4 * α - 3) := by ring

/-- Asymptotic $O(q^{4 \alpha - 3})$ comparison between $Q_q$ and `brentPollardProb`, uniform in
$s \le q^\alpha$ as $q \to \infty$ for $1/2 \le \alpha < 2/3$. -/
theorem isBigO_rayleighDensity_sub_brentPollardProb {α : ℝ} (hα1 : 1 / 2 ≤ α) (hα2 : α < 2 / 3) :
    ∃ C : ℝ, ∀ᶠ q : ℝ in atTop, ∀ s : ℕ, (s : ℝ) ≤ q ^ α →
      |rayleighDensity q s - brentPollardProb q s| ≤ C * q ^ (4 * α - 3) :=
  ⟨1, (eventually_ge_atTop (1 : ℝ)).mono fun _ hq _ hs ↦ by
    simpa only [one_mul] using abs_rayleighDensity_sub_brentPollardProb_le hq hα1 hα2 hs⟩

/-- Pointwise exponential upper bound on the discrepancy between $Q_q$ and the Brent–Pollard
collision-probability kernel `brentPollardProb`: for all $q > 0$ and all $s \in \mathbb{N}$,
$\lvert Q_q(s) - \mathrm{brentPollardProb}(q, s) \rvert \le \frac{s}{q} e^{-(s - 1) s / (2 q)}$.
-/
theorem abs_rayleighDensity_sub_brentPollardProb_le_exp {q : ℝ} (hq : 0 < q) (s : ℕ) :
    |rayleighDensity q s - brentPollardProb q s| ≤
      ((s : ℝ) / q) * Real.exp (-((s : ℝ) - 1) * (s : ℝ) / (2 * q)) := by
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hQ_le : rayleighDensity q s ≤
      ((s : ℝ) / q) * Real.exp (-((s : ℝ) - 1) * (s : ℝ) / (2 * q)) := by
    rw [rayleighDensity_apply]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_nonneg hs_nn hq.le)
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hbp_nn : 0 ≤ brentPollardProb q s := by
    rw [brentPollardProb_def]
    split_ifs with hle
    · refine mul_nonneg (div_nonneg hs_nn hq.le) (Finset.prod_nonneg fun j hj ↦ ?_)
      have hj_le : (j : ℝ) ≤ q :=
        (by exact_mod_cast (Finset.mem_range.mp hj).le : (j : ℝ) ≤ (s : ℝ)).trans hle
      exact sub_nonneg.mpr ((div_le_one hq).mpr hj_le)
    · exact le_rfl
  have hbp_le : brentPollardProb q s ≤
      ((s : ℝ) / q) * Real.exp (-((s : ℝ) - 1) * (s : ℝ) / (2 * q)) := by
    rw [brentPollardProb_def]
    split_ifs with hle
    · refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hs_nn hq.le)
      have hprod : ∏ j ∈ Finset.range s, (1 - (j : ℝ) / q) ≤
          ∏ j ∈ Finset.range s, Real.exp (-(j : ℝ) / q) :=
        Finset.prod_le_prod₀ (fun j hj ↦ by
          have hj_le : (j : ℝ) ≤ q :=
            (by exact_mod_cast (Finset.mem_range.mp hj).le : (j : ℝ) ≤ (s : ℝ)).trans hle
          exact sub_nonneg.mpr ((div_le_one hq).mpr hj_le))
          (fun j _ ↦ by
            have := Real.add_one_le_exp (-(j : ℝ) / q)
            rw [neg_div] at this ⊢; linarith)
      exact hprod.trans <| by
        rw [prod_range_exp_neg_div]; exact le_of_eq (congrArg Real.exp (by ring))
    · positivity
  exact abs_sub_le_of_nonneg_of_le (rayleighDensity_nonneg hq hs_nn) hQ_le hbp_nn hbp_le

/-! ### 3. Lemma 3 for the Exact Step-Count Law on $\Omega$ -/

private lemma rpow_le_half_of_eight_le {q α : ℝ} (hq8 : 8 ≤ q) (hα2 : α < 2 / 3) :
    q ^ α ≤ q / 2 := by
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have h2_le : (2 : ℝ) ≤ q ^ (1 / 3 : ℝ) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ = (8 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
      _ ≤ q ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) hq8 (by norm_num)
  have hmul : q ^ α * 2 ≤ q := by
    calc q ^ α * 2 ≤ q ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hq1 hα2.le) h2_le
            (by norm_num) (Real.rpow_nonneg hq0.le _)
      _ = q ^ ((2 / 3 : ℝ) + 1 / 3) := (Real.rpow_add hq0 _ _).symm
      _ = q := by norm_num
  linarith

private lemma exactStepProb_factor_mem_Icc {n d s j : ℕ} (hd : 2 ≤ d) (hdn : d ∣ n)
    (hs : s ≤ n / d + 1) (hj : j < s - 1) :
    0 < (n : ℝ) - (j : ℝ) ∧
      0 ≤ 1 - ((j : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - (j : ℝ)) ∧
        1 - ((j : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - (j : ℝ)) ≤ 1 := by
  have hmd : (n / d) * d = n := Nat.div_mul_cancel hdn
  have hjd : j * d ≤ n := (Nat.mul_le_mul_right d (by omega)).trans hmd.le
  have hj_lt_n : j < n := by
    have := Nat.le_mul_of_pos_right (n / d) (by omega : 0 < d); omega
  have hnj_pos : 0 < (n : ℝ) - (j : ℝ) := by
    have : (j : ℝ) < (n : ℝ) := by exact_mod_cast hj_lt_n
    linarith
  have hjd_real : (j : ℝ) * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjd
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact ⟨hnj_pos, sub_nonneg.mpr ((div_le_one hnj_pos).mpr (by linarith)),
    sub_le_self 1 (div_nonneg (mul_nonneg (Nat.cast_nonneg j) (by linarith)) hnj_pos.le)⟩

/-- Uniform pointwise error bound comparing the Rayleigh density $Q_q(s)$ with the exact step-count
probability `exactStepProb n d s`: for $n \ge 1$, $d \ge 2$ with $d \mid n$, effective parameter
$q = n / (d - 1) \ge 8$, $1/2 \le \alpha < 2/3$, and $s \le q^\alpha$,
$\lvert Q_q(s) - \mathrm{exactStepProb}(n, d, s) \rvert \le 6 q^{4 \alpha - 3}$. -/
theorem abs_rayleighDensity_sub_exactStepProb_le {n d : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hd : 2 ≤ d) (hdn : d ∣ n)
    (hq8 : 8 ≤ effParam n d) (hα1 : 1 / 2 ≤ α) (hα2 : α < 2 / 3)
    {s : ℕ} (hs : (s : ℝ) ≤ (effParam n d) ^ α) :
    |rayleighDensity (effParam n d) s - exactStepProb n d s| ≤
      6 * (effParam n d) ^ (4 * α - 3) := by
  set q : ℝ := effParam n d
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_eq : (n : ℝ) = ((d : ℝ) - 1) * q := by
    dsimp only [q]; rw [effParam_apply]; field_simp [hd1_pos.ne']
  have hq_le_n : q ≤ (n : ℝ) := by nlinarith
  rcases eq_or_ne s 0 with rfl | hs_ne
  · simp only [Nat.cast_zero, rayleighDensity_zero, exactStepProb_zero, sub_self, abs_zero]
    positivity
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs_ne
  have hs_real1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hs_le_half_q : (s : ℝ) ≤ q / 2 := hs.trans (rpow_le_half_of_eight_le hq8 hα2)
  have h2s_le_n : 2 * (s : ℝ) ≤ (n : ℝ) := by linarith
  have hsd_le_n : (s : ℝ) * (d : ℝ) ≤ (n : ℝ) := by nlinarith
  have hs_le_div : s ≤ n / d := by
    have hmd : ((n / d : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdn
    exact_mod_cast (by nlinarith : (s : ℝ) ≤ ((n / d : ℕ) : ℝ))
  rw [rayleighDensity_apply, exactStepProb_def, ite_eq_left ⟨hs1, by omega⟩]
  let A : ℝ := ((s : ℝ) - 1) * ((d : ℝ) - 1) / (n : ℝ) +
    ((n : ℝ) - ((s : ℝ) - 1) * (d : ℝ)) / ((n : ℝ) * ((n : ℝ) - (s : ℝ) + 1))
  let P_ex : ℝ := ∏ j ∈ Finset.range (s - 1),
    (1 - ((j : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - (j : ℝ)))
  let P_exp : ℝ := ∏ j ∈ Finset.range (s - 1), Real.exp (-(j : ℝ) / q)
  change |((s : ℝ) / q) * Real.exp (-(s : ℝ) ^ 2 / (2 * q)) - A * P_ex| ≤ _
  have hP_exp_eq : P_exp = Real.exp (-((((s : ℝ) - 1) * ((s : ℝ) - 2)) / (2 * q))) := by
    have h := prod_range_exp_neg_div (s - 1) q
    rw [Nat.cast_sub hs1, Nat.cast_one] at h
    exact h.trans (congrArg Real.exp (by ring))
  have hs12_nn : 0 ≤ ((s : ℝ) - 1) * ((s : ℝ) - 2) := by
    rcases eq_or_lt_of_le hs1 with rfl | hs2
    · simp
    · have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
      nlinarith
  have hsplit : ((s : ℝ) / q) * Real.exp (-(s : ℝ) ^ 2 / (2 * q)) - A * P_ex =
      ((s : ℝ) / q) * (Real.exp (-(s : ℝ) ^ 2 / (2 * q)) - P_exp) +
        ((s : ℝ) / q) * (P_exp - P_ex) +
        ((s : ℝ) / q - A) * P_ex := by ring
  rw [hsplit]
  have hterm1 : |((s : ℝ) / q) * (Real.exp (-(s : ℝ) ^ 2 / (2 * q)) - P_exp)| ≤
      (3 / 2) * q ^ (4 * α - 3) := by
    have habs : |Real.exp (-(s : ℝ) ^ 2 / (2 * q)) - P_exp| ≤ 3 * (s : ℝ) / (2 * q) := by
      have hx : 0 ≤ ((s : ℝ) - 1) * ((s : ℝ) - 2) / (2 * q) := div_nonneg hs12_nn (by positivity)
      have hxy : ((s : ℝ) - 1) * ((s : ℝ) - 2) / (2 * q) ≤ (s : ℝ) ^ 2 / (2 * q) :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      rw [hP_exp_eq, show -(s : ℝ) ^ 2 / (2 * q) = -((s : ℝ) ^ 2 / (2 * q)) by ring]
      refine (exp_neg_sub_exp_neg_abs_le hx hxy).trans ?_
      rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    rw [abs_mul, abs_of_nonneg (div_nonneg hs_nn hq0.le)]
    have hp := pow_div_pow_le_rpow hq0 hs_nn hs 2 2
    norm_num at hp
    calc ((s : ℝ) / q) * |Real.exp (-(s : ℝ) ^ 2 / (2 * q)) - P_exp|
        ≤ ((s : ℝ) / q) * (3 * (s : ℝ) / (2 * q)) := by gcongr
      _ = (3 / 2) * ((s : ℝ) ^ 2 / q ^ 2) := by ring
      _ ≤ (3 / 2) * q ^ (2 * α - 2) := by gcongr
      _ ≤ (3 / 2) * q ^ (4 * α - 3) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
            (by norm_num)
  have hP_ex_mem : ∀ j < s - 1,
      0 ≤ 1 - ((j : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - (j : ℝ)) ∧
        1 - ((j : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - (j : ℝ)) ≤ 1 := fun j hj ↦
    let h := exactStepProb_factor_mem_Icc hd hdn (by omega) hj; ⟨h.2.1, h.2.2⟩
  have hterm2 : |((s : ℝ) / q) * (P_exp - P_ex)| ≤ (5 / 2) * q ^ (4 * α - 3) := by
    have ha : ∀ j < s - 1, 0 ≤ Real.exp (-(j : ℝ) / q) ∧ Real.exp (-(j : ℝ) / q) ≤ 1 := fun j _ ↦
      ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg j))
          hq0.le)⟩
    have hprod_diff : |P_exp - P_ex| ≤ (5 / 2) * ((s : ℝ) ^ 3 / q ^ 2) := by
      calc |P_exp - P_ex|
          ≤ ∑ j ∈ Finset.range (s - 1),
              |Real.exp (-(j : ℝ) / q) -
                (1 - ((j : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - (j : ℝ)))| :=
            abs_prod_range_sub_le ha hP_ex_mem
        _ ≤ ∑ j ∈ Finset.range (s - 1), (5 / 2) * ((j : ℝ) ^ 2 / q ^ 2) :=
            Finset.sum_le_sum fun j hj ↦ by
              have hj_lt : (j : ℝ) < (s : ℝ) := by
                exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j < s)
              have hnj_ge : q / 2 ≤ (n : ℝ) - (j : ℝ) := by linarith
              have hnj_pos : 0 < (n : ℝ) - (j : ℝ) := by linarith
              have hju := exp_neg_sub_one_sub_bounds (div_nonneg (Nat.cast_nonneg j) hq0.le)
              have hvu_eq : ((j : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - (j : ℝ)) - (j : ℝ) / q =
                  (j : ℝ) ^ 2 / (q * ((n : ℝ) - (j : ℝ))) := by
                field_simp [hq0.ne', hnj_pos.ne']
                rw [hn_eq]; ring
              have hvu_nn : 0 ≤ (j : ℝ) ^ 2 / (q * ((n : ℝ) - (j : ℝ))) := by positivity
              have hvu_le : (j : ℝ) ^ 2 / (q * ((n : ℝ) - (j : ℝ))) ≤
                  2 * ((j : ℝ) ^ 2 / q ^ 2) := by
                have hden : q ^ 2 / 2 ≤ q * ((n : ℝ) - (j : ℝ)) := by nlinarith
                calc (j : ℝ) ^ 2 / (q * ((n : ℝ) - (j : ℝ)))
                    ≤ (j : ℝ) ^ 2 / (q ^ 2 / 2) := by gcongr
                  _ = 2 * ((j : ℝ) ^ 2 / q ^ 2) := by ring
              have hdecomp : Real.exp (-(j : ℝ) / q) -
                  (1 - ((j : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - (j : ℝ))) =
                  (Real.exp (-((j : ℝ) / q)) - (1 - (j : ℝ) / q)) +
                    (j : ℝ) ^ 2 / (q * ((n : ℝ) - (j : ℝ))) := by
                rw [← hvu_eq, show -(j : ℝ) / q = -((j : ℝ) / q) by ring]; ring
              rw [hdecomp, abs_of_nonneg (add_nonneg hju.1 hvu_nn)]
              have hju2 : Real.exp (-((j : ℝ) / q)) - (1 - (j : ℝ) / q) ≤
                  (1 / 2) * ((j : ℝ) ^ 2 / q ^ 2) :=
                hju.2.trans (le_of_eq (by ring))
              linarith
        _ = (5 / 2) * ((∑ j ∈ Finset.range (s - 1), (j : ℝ) ^ 2) / q ^ 2) := by
            rw [Finset.sum_div, Finset.mul_sum]
        _ ≤ (5 / 2) * ((s : ℝ) ^ 3 / q ^ 2) := by
            have hs_sub : ((s - 1 : ℕ) : ℝ) ^ 3 ≤ (s : ℝ) ^ 3 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le s 1) 3
            gcongr; exact (sum_range_sq_le (s - 1)).trans hs_sub
    rw [abs_mul, abs_of_nonneg (div_nonneg hs_nn hq0.le)]
    have hp := pow_div_pow_le_rpow hq0 hs_nn hs 4 3
    norm_num at hp
    calc ((s : ℝ) / q) * |P_exp - P_ex|
        ≤ ((s : ℝ) / q) * ((5 / 2) * ((s : ℝ) ^ 3 / q ^ 2)) := by gcongr
      _ = (5 / 2) * ((s : ℝ) ^ 4 / q ^ 3) := by ring
      _ ≤ (5 / 2) * q ^ (4 * α - 3) := by gcongr
  have hterm3 : |((s : ℝ) / q - A) * P_ex| ≤ 2 * q ^ (4 * α - 3) := by
    have hP_nn : 0 ≤ P_ex :=
      Finset.prod_nonneg fun j hj ↦ (hP_ex_mem j (Finset.mem_range.mp hj)).1
    have hP_le1 : P_ex ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj ↦ (hP_ex_mem j (Finset.mem_range.mp hj)).1)
        (fun j hj ↦ (hP_ex_mem j (Finset.mem_range.mp hj)).2)
    let B : ℝ := ((n : ℝ) - ((s : ℝ) - 1) * (d : ℝ)) / ((n : ℝ) * ((n : ℝ) - (s : ℝ) + 1))
    have hdiff_eq : (s : ℝ) / q - A = 1 / q - B := by
      dsimp only [A, B]; rw [hn_eq]; field_simp [hd1_pos.ne', hq0.ne']; ring
    have hB_nn : 0 ≤ B := div_nonneg (by nlinarith) (mul_nonneg hn_pos.le (by linarith))
    have hB_le : B ≤ 2 / q := by
      calc B ≤ (n : ℝ) / ((n : ℝ) * ((n : ℝ) / 2)) :=
            div_le_div₀ hn_pos.le (by nlinarith) (by positivity)
              (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le)
        _ = 2 / (n : ℝ) := by field_simp [hn_pos.ne']
        _ ≤ 2 / q := by gcongr
    have habs_diff : |(s : ℝ) / q - A| ≤ 2 / q := by
      rw [hdiff_eq]
      exact abs_sub_le_of_nonneg_of_le (by positivity) (by gcongr; norm_num) hB_nn hB_le
    have hq_inv : 2 / q ≤ 2 * q ^ (4 * α - 3) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one q]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)) (by norm_num)
    rw [abs_mul, abs_of_nonneg hP_nn]
    calc |(s : ℝ) / q - A| * P_ex ≤ (2 / q) * 1 := mul_le_mul habs_diff hP_le1 hP_nn (by positivity)
      _ = 2 / q := mul_one _
      _ ≤ 2 * q ^ (4 * α - 3) := hq_inv
  calc |((s : ℝ) / q) * (Real.exp (-(s : ℝ) ^ 2 / (2 * q)) - P_exp) +
          ((s : ℝ) / q) * (P_exp - P_ex) + ((s : ℝ) / q - A) * P_ex|
      ≤ |((s : ℝ) / q) * (Real.exp (-(s : ℝ) ^ 2 / (2 * q)) - P_exp) +
          ((s : ℝ) / q) * (P_exp - P_ex)| + |((s : ℝ) / q - A) * P_ex| := abs_add_le _ _
    _ ≤ (|((s : ℝ) / q) * (Real.exp (-(s : ℝ) ^ 2 / (2 * q)) - P_exp)| +
          |((s : ℝ) / q) * (P_exp - P_ex)|) + |((s : ℝ) / q - A) * P_ex| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (3 / 2) * q ^ (4 * α - 3) + (5 / 2) * q ^ (4 * α - 3) + 2 * q ^ (4 * α - 3) := by linarith
    _ = 6 * q ^ (4 * α - 3) := by ring

/-- Uniform pointwise error bound comparing the Rayleigh density $Q_{q_i}(s)$ with the step-count
probability $(P(S_i = s))$ under `probMeasure M n d` on $\Omega$ for $q_i \ge 8$ and
$s \le q_i^\alpha$. -/
theorem abs_rayleighDensity_sub_probMeasure_stepCount_le {M n : ℕ} {d : Fin M → ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hd : ∀ j, 1 ≤ d j ∧ d j ∣ n) (i : Fin M) (hdi : 2 ≤ d i)
    (hq8 : 8 ≤ effParam n (d i)) (hα1 : 1 / 2 ≤ α) (hα2 : α < 2 / 3)
    {s : ℕ} (hs : (s : ℝ) ≤ (effParam n (d i)) ^ α) :
    |rayleighDensity (effParam n (d i)) s -
      (probMeasure M n d).real {ω | stepCount i ω = s}| ≤
      6 * (effParam n (d i)) ^ (4 * α - 3) := by
  rw [probMeasure_stepCount_eq hn hd i s]
  exact abs_rayleighDensity_sub_exactStepProb_le hn hdi (hd i).2 hq8 hα1 hα2 hs

private lemma eventually_effParam_ge {M : ℕ} {d : Fin M → ℕ} (hd : ∀ j, 2 ≤ d j) (i : Fin M)
    (B : ℝ) :
    ∀ᶠ n in divisibleAtTop d, B ≤ effParam n (d i) := by
  rw [divisibleAtTop_def]
  have hd1_pos : (0 : ℝ) < (d i : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hd i
    linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (B * ((d i : ℝ) - 1))
  refine Filter.eventually_inf_principal.mpr ?_
  filter_upwards [eventually_ge_atTop N] with n hn _
  rw [effParam_apply, le_div_iff₀ hd1_pos]
  exact hN.trans (by exact_mod_cast hn)

/-- Uniform $O(q_i^{4 \alpha - 3})$ pointwise comparison between the Rayleigh density $Q_{q_i}(s)$
and the exact step-count law $P(S_i = s)$ on $\Omega$ for $s \le q_i^\alpha$ along
`divisibleAtTop d`. -/
theorem isBigO_rayleighDensity_sub_probMeasure_stepCount {M : ℕ} {d : Fin M → ℕ} {α : ℝ}
    (hd : ∀ j, 2 ≤ d j) (i : Fin M) (hα1 : 1 / 2 ≤ α) (hα2 : α < 2 / 3) :
    ∃ C : ℝ, ∀ᶠ n in divisibleAtTop d, ∀ s : ℕ, (s : ℝ) ≤ (effParam n (d i)) ^ α →
      |rayleighDensity (effParam n (d i)) s -
        (probMeasure M n d).real {ω | stepCount i ω = s}| ≤
        C * (effParam n (d i)) ^ (4 * α - 3) := by
  refine ⟨6, ?_⟩
  have hmem : ∀ᶠ n in divisibleAtTop d, 1 ≤ n ∧ ∀ j, d j ∣ n :=
    Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h)
  filter_upwards [hmem, eventually_effParam_ge hd i 8] with n ⟨hn, hdvd⟩ hq8 s hs
  exact abs_rayleighDensity_sub_probMeasure_stepCount_le hn
    (fun j ↦ ⟨by have := hd j; omega, hdvd j⟩) i (hd i) hq8 hα1 hα2 hs

/-- Universal Gaussian-tail comparison between the Rayleigh density $Q_q(s)$ and the exact
step-count law `exactStepProb n d s`: for all $n \ge 1$, $d \ge 2$ with $d \mid n$, and all
$s \in \mathbb{N}$,
$\lvert Q_q(s) - \mathrm{exactStepProb}(n, d, s) \rvert \le
\frac{2 s}{q} e^{-(s - 1)(s - 2) / (2 q)}$. -/
theorem abs_rayleighDensity_sub_exactStepProb_le_exp {n d : ℕ}
    (hn : 1 ≤ n) (hd : 2 ≤ d) (hdn : d ∣ n) (s : ℕ) :
    |rayleighDensity (effParam n d) s - exactStepProb n d s| ≤
      (2 * (s : ℝ) / effParam n d) *
        Real.exp (-((s : ℝ) - 1) * ((s : ℝ) - 2) / (2 * effParam n d)) := by
  set q : ℝ := effParam n d
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hq0 : 0 < q := div_pos hn_pos hd1_pos
  have hn_eq : (n : ℝ) = ((d : ℝ) - 1) * q := by
    dsimp only [q]; rw [effParam_apply]; field_simp [hd1_pos.ne']
  have hq_le_n : q ≤ (n : ℝ) := by nlinarith
  rcases eq_or_ne s 0 with rfl | hs_ne
  · simp
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs_ne
  have hs_real1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  let M : ℝ := (2 * (s : ℝ) / q) * Real.exp (-((s : ℝ) - 1) * ((s : ℝ) - 2) / (2 * q))
  have hQ_le : rayleighDensity q s ≤ M := by
    rw [rayleighDensity_apply]
    refine mul_le_mul (div_le_div_of_nonneg_right (by linarith) hq0.le)
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) (by positivity)))
      (Real.exp_pos _).le (by positivity)
  have hP_le : exactStepProb n d s ≤ M := by
    rw [exactStepProb_def]
    split_ifs with hrange
    · have hmd : (n / d) * d = n := Nat.div_mul_cancel hdn
      have hs1_d_real : ((s : ℝ) - 1) * (d : ℝ) ≤ (n : ℝ) := by
        have hcast : ((s - 1 : ℕ) : ℝ) * (d : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Nat.mul_le_mul_right d (by omega : s - 1 ≤ n / d)).trans hmd.le
        rwa [Nat.cast_sub hs1, Nat.cast_one] at hcast
      have hA_le : (((s : ℝ) - 1) * ((d : ℝ) - 1) / (n : ℝ) +
          ((n : ℝ) - ((s : ℝ) - 1) * (d : ℝ)) / ((n : ℝ) * ((n : ℝ) - (s : ℝ) + 1))) ≤
          2 * (s : ℝ) / q := by
        have h1 : ((s : ℝ) - 1) * ((d : ℝ) - 1) / (n : ℝ) = ((s : ℝ) - 1) / q := by
          rw [hn_eq]; field_simp [hd1_pos.ne', hq0.ne']
        have h2 : ((n : ℝ) - ((s : ℝ) - 1) * (d : ℝ)) / ((n : ℝ) * ((n : ℝ) - (s : ℝ) + 1)) ≤
            2 / q := by
          calc ((n : ℝ) - ((s : ℝ) - 1) * (d : ℝ)) / ((n : ℝ) * ((n : ℝ) - (s : ℝ) + 1))
              ≤ (n : ℝ) / ((n : ℝ) * ((n : ℝ) / 2)) :=
                div_le_div₀ hn_pos.le (by nlinarith) (by positivity)
                  (mul_le_mul_of_nonneg_left (by nlinarith) hn_pos.le)
            _ = 2 / (n : ℝ) := by field_simp [hn_pos.ne']
            _ ≤ 2 / q := by gcongr
        have h3 : ((s : ℝ) - 1) / q + 2 / q ≤ 2 * (s : ℝ) / q := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hq0.le
        linarith
      have hprod_le :
          ∏ j ∈ Finset.range (s - 1), (1 - ((j : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - (j : ℝ))) ≤
            Real.exp (-((s : ℝ) - 1) * ((s : ℝ) - 2) / (2 * q)) := by
        have hstep : ∏ j ∈ Finset.range (s - 1),
              (1 - ((j : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - (j : ℝ))) ≤
            ∏ j ∈ Finset.range (s - 1), Real.exp (-(j : ℝ) / q) :=
          Finset.prod_le_prod₀
            (fun j hj ↦ (exactStepProb_factor_mem_Icc hd hdn hrange.2 (Finset.mem_range.mp hj)).2.1)
            (fun j hj ↦ by
              have hnj_pos :=
                (exactStepProb_factor_mem_Icc hd hdn hrange.2 (Finset.mem_range.mp hj)).1
              have hfrac : (j : ℝ) / q ≤ ((j : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - (j : ℝ)) := by
                have hjq : (j : ℝ) / q = ((j : ℝ) * ((d : ℝ) - 1)) / (n : ℝ) := by
                  rw [hn_eq]; field_simp [hd1_pos.ne', hq0.ne']
                rw [hjq]
                exact div_le_div_of_nonneg_left
                  (mul_nonneg (Nat.cast_nonneg j) hd1_pos.le) hnj_pos
                  (by linarith [Nat.cast_nonneg (α := ℝ) j])
              have := Real.add_one_le_exp (-(j : ℝ) / q)
              rw [neg_div] at this ⊢; linarith)
        refine hstep.trans ?_
        have h := prod_range_exp_neg_div (s - 1) q
        rw [Nat.cast_sub hs1, Nat.cast_one] at h
        rw [h]; exact le_of_eq (congrArg Real.exp (by ring))
      have hprod_nn : 0 ≤ ∏ j ∈ Finset.range (s - 1),
          (1 - ((j : ℝ) * ((d : ℝ) - 1)) / ((n : ℝ) - (j : ℝ))) :=
        Finset.prod_nonneg fun j hj ↦
          (exactStepProb_factor_mem_Icc hd hdn hrange.2 (Finset.mem_range.mp hj)).2.1
      exact mul_le_mul hA_le hprod_le hprod_nn (by positivity)
    · positivity
  exact abs_sub_le_of_nonneg_of_le (rayleighDensity_nonneg hq0 hs_nn) hQ_le
    (exactStepProb_nonneg hn (by omega) hdn) hP_le

/-- Universal Gaussian-tail comparison between the Rayleigh density $Q_{q_i}(s)$ and the exact
step-count law under `probMeasure M n d` on $\Omega$:
$\lvert Q_{q_i}(s) - P(S_i = s) \rvert \le \frac{2 s}{q_i} e^{-(s - 1)(s - 2) / (2 q_i)}$. -/
theorem abs_rayleighDensity_sub_probMeasure_stepCount_le_exp {M n : ℕ} {d : Fin M → ℕ}
    (hn : 1 ≤ n) (hd : ∀ j, 1 ≤ d j ∧ d j ∣ n) (i : Fin M) (hdi : 2 ≤ d i) (s : ℕ) :
    |rayleighDensity (effParam n (d i)) s -
      (probMeasure M n d).real {ω | stepCount i ω = s}| ≤
      (2 * (s : ℝ) / effParam n (d i)) *
        Real.exp (-((s : ℝ) - 1) * ((s : ℝ) - 2) / (2 * effParam n (d i))) := by
  rw [probMeasure_stepCount_eq hn hd i s]
  exact abs_rayleighDensity_sub_exactStepProb_le_exp hn hdi (hd i).2 s

/-! ### 4. Summability, Tail Bounds, and Total $\ell^1$ / First-Moment Error -/

/-- Summability of the pointwise discrepancy
$s \mapsto \lvert Q_q(s) - \mathrm{exactStepProb}(n, d, s) \rvert$ over $\mathbb{N}$. -/
theorem summable_abs_rayleighDensity_sub_exactStepProb {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) :
    Summable (fun s : ℕ ↦ |rayleighDensity (effParam n d) s - exactStepProb n d s|) := by
  have hq : 0 < effParam n d := by
    rw [effParam_apply]
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact div_pos (by positivity) (by linarith)
  have h1 : Summable (fun s : ℕ ↦ |rayleighDensity (effParam n d) s|) :=
    (summable_rayleighDensity hq).congr fun s ↦
      (abs_of_nonneg (rayleighDensity_nonneg hq (Nat.cast_nonneg s))).symm
  have h2 : Summable (fun s : ℕ ↦ |exactStepProb n d s|) :=
    summable_of_ne_finset_zero (s := Finset.range (n + 2)) fun s hs ↦ by
      rw [Finset.mem_range] at hs; have := Nat.div_le_self n d
      rw [exactStepProb_of_gt (by omega), abs_zero]
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun s ↦ abs_sub _ _) (h1.add h2)

/-- Summability of the first-moment discrepancy
$s \mapsto s \lvert Q_q(s) - \mathrm{exactStepProb}(n, d, s) \rvert$ over $\mathbb{N}$. -/
theorem summable_mul_abs_rayleighDensity_sub_exactStepProb {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) :
    Summable (fun s : ℕ ↦ (s : ℝ) * |rayleighDensity (effParam n d) s - exactStepProb n d s|) := by
  have hq : 0 < effParam n d := by
    rw [effParam_apply]
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact div_pos (by positivity) (by linarith)
  have h1 : Summable (fun s : ℕ ↦ (s : ℝ) * |rayleighDensity (effParam n d) s|) :=
    (summable_mul_rayleighDensity hq).congr fun s ↦ by
      rw [abs_of_nonneg (rayleighDensity_nonneg hq (Nat.cast_nonneg s))]
  have h2 : Summable (fun s : ℕ ↦ (s : ℝ) * |exactStepProb n d s|) :=
    summable_of_ne_finset_zero (s := Finset.range (n + 2)) fun s hs ↦ by
      rw [Finset.mem_range] at hs; have := Nat.div_le_self n d
      rw [exactStepProb_of_gt (by omega), abs_zero, mul_zero]
  refine Summable.of_nonneg_of_le (fun s ↦ mul_nonneg (Nat.cast_nonneg s) (abs_nonneg _))
    (fun s ↦ ?_) (h1.add h2)
  calc (s : ℝ) * |rayleighDensity (effParam n d) s - exactStepProb n d s|
      ≤ (s : ℝ) * (|rayleighDensity (effParam n d) s| + |exactStepProb n d s|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg s)
    _ = (s : ℝ) * |rayleighDensity (effParam n d) s| + (s : ℝ) * |exactStepProb n d s| := by ring

private lemma twenty_two_le_rpow_nine_sixteenths {q : ℝ} (hq : 256 ≤ q) :
    (22 : ℝ) ≤ q ^ (9 / 16 : ℝ) := by
  have h22 : (22 : ℝ) ≤ (256 : ℝ) ^ (9 / 16 : ℝ) := by
    have h256 : ((256 : ℝ) ^ (9 / 16 : ℝ)) ^ 2 = (512 : ℝ) := by
      rw [← Real.rpow_natCast ((256 : ℝ) ^ (9 / 16 : ℝ)) 2, ← Real.rpow_mul (by norm_num),
        show (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 256) (9 / 16 : ℝ)]
  exact h22.trans (Real.rpow_le_rpow (by norm_num) hq (by norm_num))

private noncomputable def tailConst : ℝ :=
  512 * (16 : ℝ) ^ 8 * ((8 : ℕ)! : ℝ)

private lemma tailConst_nonneg : 0 ≤ tailConst := by dsimp only [tailConst]; positivity

/-- Explicit tail bound on the first-moment discrepancy beyond $a = \lfloor q^{9/16} \rfloor$:
for $q = \mathrm{effParam}(n, d) \ge 256$, the tail sum decays as $O(q^{-9/16})$. -/
theorem tsum_mul_abs_rayleighDensity_sub_exactStepProb_tail_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n d : ℕ}, 1 ≤ n → 2 ≤ d → d ∣ n → 256 ≤ effParam n d →
      let q := effParam n d
      let a := ⌊q ^ (9 / 16 : ℝ)⌋₊
      ∑' k : ℕ, ((a + 1 + k : ℕ) : ℝ) *
        |rayleighDensity q ((a + 1 + k : ℕ) : ℝ) - exactStepProb n d (a + 1 + k)| ≤
          C * q ^ (-(9 / 16 : ℝ)) := by
  refine ⟨tailConst, tailConst_nonneg, fun {n d} hn hd hdn hq256 ↦ ?_⟩
  dsimp only
  set q : ℝ := effParam n d
  set a : ℕ := ⌊q ^ (9 / 16 : ℝ)⌋₊
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have h22 : (22 : ℝ) ≤ q ^ (9 / 16 : ℝ) := twenty_two_le_rpow_nine_sixteenths hq256
  have ha22 : 22 ≤ a := Nat.le_floor h22
  have ha_le : (a : ℝ) ≤ q ^ (9 / 16 : ℝ) := Nat.floor_le (by positivity)
  have ha_gt : q ^ (9 / 16 : ℝ) - 1 < (a : ℝ) := by
    linarith [Nat.lt_floor_add_one (q ^ (9 / 16 : ℝ))]
  set m : ℕ := a - 1
  have hm21 : 21 ≤ m := by omega
  have hm_cast : (m : ℝ) = (a : ℝ) - 1 := by
    dsimp only [m]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hm_ge_half : q ^ (9 / 16 : ℝ) / 2 ≤ (m : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (21 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm21
    linarith
  have hm_le_q : (m : ℝ) ≤ q := by
    have hpow_le : q ^ (9 / 16 : ℝ) ≤ q :=
      (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num : (9 / 16 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one])
    linarith
  let r : ℝ := Real.exp (-(m : ℝ) / (4 * q))
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt1 : r < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) (by positivity))
  have hsum_geom : Summable (fun k : ℕ ↦ 32 * Real.exp (-(m : ℝ) ^ 2 / (4 * q)) * r ^ k) :=
    (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _
  have hsum_lhs : Summable (fun k : ℕ ↦ ((a + 1 + k : ℕ) : ℝ) *
      |rayleighDensity q ((a + 1 + k : ℕ) : ℝ) - exactStepProb n d (a + 1 + k)|) :=
    (summable_mul_abs_rayleighDensity_sub_exactStepProb hn hd).comp_injective
      (add_right_injective (a + 1))
  have hterm : ∀ k : ℕ, ((a + 1 + k : ℕ) : ℝ) *
      |rayleighDensity q ((a + 1 + k : ℕ) : ℝ) - exactStepProb n d (a + 1 + k)| ≤
      32 * Real.exp (-(m : ℝ) ^ 2 / (4 * q)) * r ^ k := fun k ↦ by
    set s : ℕ := a + 1 + k
    have hs_cast : (s : ℝ) = (m : ℝ) + (k : ℝ) + 2 := by dsimp only [s]; push_cast; linarith
    have hmk_nn : 0 ≤ (m : ℝ) + (k : ℝ) := by positivity
    have hs_le_2mk : (s : ℝ) ≤ 2 * ((m : ℝ) + (k : ℝ)) := by
      have : (21 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm21
      linarith
    have hs_prod_ge : ((m : ℝ) + (k : ℝ)) ^ 2 ≤ ((s : ℝ) - 1) * ((s : ℝ) - 2) := by
      rw [hs_cast]; nlinarith
    have hstep1 : (s : ℝ) * |rayleighDensity q (s : ℝ) - exactStepProb n d s| ≤
        (8 * ((m : ℝ) + (k : ℝ)) ^ 2 / q) * Real.exp (-((m : ℝ) + (k : ℝ)) ^ 2 / (2 * q)) := by
      calc (s : ℝ) * |rayleighDensity q (s : ℝ) - exactStepProb n d s|
          ≤ (s : ℝ) * ((2 * (s : ℝ) / q) *
              Real.exp (-((s : ℝ) - 1) * ((s : ℝ) - 2) / (2 * q))) :=
            mul_le_mul_of_nonneg_left (abs_rayleighDensity_sub_exactStepProb_le_exp hn hd hdn s)
              (Nat.cast_nonneg s)
        _ = (2 * (s : ℝ) ^ 2 / q) * Real.exp (-((s : ℝ) - 1) * ((s : ℝ) - 2) / (2 * q)) := by ring
        _ ≤ (8 * ((m : ℝ) + (k : ℝ)) ^ 2 / q) *
              Real.exp (-((m : ℝ) + (k : ℝ)) ^ 2 / (2 * q)) :=
            mul_le_mul (div_le_div_of_nonneg_right (by nlinarith) hq0.le)
              (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity)))
              (Real.exp_pos _).le (by positivity)
    have hstep2 : (8 * ((m : ℝ) + (k : ℝ)) ^ 2 / q) *
          Real.exp (-((m : ℝ) + (k : ℝ)) ^ 2 / (2 * q)) ≤
        32 * Real.exp (-((m : ℝ) + (k : ℝ)) ^ 2 / (4 * q)) := by
      have hsplit_exp : Real.exp (-((m : ℝ) + (k : ℝ)) ^ 2 / (2 * q)) =
          Real.exp (-(((m : ℝ) + (k : ℝ)) ^ 2 / (4 * q))) *
            Real.exp (-((m : ℝ) + (k : ℝ)) ^ 2 / (4 * q)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hx_le := mul_exp_neg_le_one (((m : ℝ) + (k : ℝ)) ^ 2 / (4 * q))
      rw [hsplit_exp]
      calc (8 * ((m : ℝ) + (k : ℝ)) ^ 2 / q) *
            (Real.exp (-(((m : ℝ) + (k : ℝ)) ^ 2 / (4 * q))) *
              Real.exp (-((m : ℝ) + (k : ℝ)) ^ 2 / (4 * q)))
          = 32 * (((m : ℝ) + (k : ℝ)) ^ 2 / (4 * q) *
              Real.exp (-(((m : ℝ) + (k : ℝ)) ^ 2 / (4 * q)))) *
              Real.exp (-((m : ℝ) + (k : ℝ)) ^ 2 / (4 * q)) := by ring
        _ ≤ 32 * 1 * Real.exp (-((m : ℝ) + (k : ℝ)) ^ 2 / (4 * q)) := by gcongr
        _ = 32 * Real.exp (-((m : ℝ) + (k : ℝ)) ^ 2 / (4 * q)) := by ring
    have hstep3 : Real.exp (-((m : ℝ) + (k : ℝ)) ^ 2 / (4 * q)) ≤
        Real.exp (-(m : ℝ) ^ 2 / (4 * q)) * r ^ k := by
      dsimp only [r]; rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hdiv : -((m : ℝ) + (k : ℝ)) ^ 2 / (4 * q) ≤
          -((m : ℝ) ^ 2 + (k : ℝ) * (m : ℝ)) / (4 * q) :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      exact hdiv.trans (le_of_eq (by ring))
    exact hstep1.trans (hstep2.trans (by
      calc 32 * Real.exp (-((m : ℝ) + (k : ℝ)) ^ 2 / (4 * q))
          ≤ 32 * (Real.exp (-(m : ℝ) ^ 2 / (4 * q)) * r ^ k) := by gcongr
        _ = 32 * Real.exp (-(m : ℝ) ^ 2 / (4 * q)) * r ^ k := by ring))
  have htsum_le : ∑' k : ℕ, ((a + 1 + k : ℕ) : ℝ) *
      |rayleighDensity q ((a + 1 + k : ℕ) : ℝ) - exactStepProb n d (a + 1 + k)| ≤
      32 * Real.exp (-(m : ℝ) ^ 2 / (4 * q)) * (1 - r)⁻¹ := by
    calc ∑' k : ℕ, ((a + 1 + k : ℕ) : ℝ) *
            |rayleighDensity q ((a + 1 + k : ℕ) : ℝ) - exactStepProb n d (a + 1 + k)|
        ≤ ∑' k : ℕ, 32 * Real.exp (-(m : ℝ) ^ 2 / (4 * q)) * r ^ k :=
          hsum_lhs.tsum_le_tsum hterm hsum_geom
      _ = 32 * Real.exp (-(m : ℝ) ^ 2 / (4 * q)) * ∑' k : ℕ, r ^ k := tsum_mul_left
      _ = 32 * Real.exp (-(m : ℝ) ^ 2 / (4 * q)) * (1 - r)⁻¹ := by
          rw [tsum_geometric_of_lt_one hr_nn hr_lt1]
  have h1r_ge : (m : ℝ) / (8 * q) ≤ 1 - r := by
    have h := half_mul_le_one_sub_exp_neg (x := (m : ℝ) / (4 * q)) (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith))
    have heq : Real.exp (-((m : ℝ) / (4 * q))) = r := by dsimp only [r]; congr 1; ring
    have hdiv : (m : ℝ) / (4 * q) / 2 = (m : ℝ) / (8 * q) := by ring
    rw [heq, hdiv] at h; exact h
  have hinv_le : (1 - r)⁻¹ ≤ 8 * q / (m : ℝ) := by
    calc (1 - r)⁻¹ ≤ ((m : ℝ) / (8 * q))⁻¹ := inv_anti₀ (by positivity) h1r_ge
      _ = 8 * q / (m : ℝ) := inv_div _ _
  have hqm_le : q / (m : ℝ) ≤ 2 * q ^ (7 / 16 : ℝ) := by
    calc q / (m : ℝ) ≤ q / (q ^ (9 / 16 : ℝ) / 2) := by gcongr
      _ = 2 * (q ^ (1 : ℝ) / q ^ (9 / 16 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 2 * q ^ (7 / 16 : ℝ) := by rw [← Real.rpow_sub hq0]; norm_num
  have hexp_le : Real.exp (-(m : ℝ) ^ 2 / (4 * q)) ≤
      (16 : ℝ) ^ 8 * ((8 : ℕ)! : ℝ) * q ^ (-1 : ℝ) := by
    have hm2_ge : q ^ (1 / 8 : ℝ) / 16 ≤ (m : ℝ) ^ 2 / (4 * q) := by
      have hsq : q ^ (9 / 8 : ℝ) / 4 ≤ (m : ℝ) ^ 2 := by
        calc q ^ (9 / 8 : ℝ) / 4 = (q ^ (9 / 16 : ℝ) / 2) ^ 2 := by
              rw [div_pow, ← Real.rpow_natCast (q ^ (9 / 16 : ℝ)) 2,
                ← Real.rpow_mul hq0.le]; norm_num
          _ ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hm_ge_half 2
      have hq98 : q ^ (9 / 8 : ℝ) / q = q ^ (1 / 8 : ℝ) := by
        calc q ^ (9 / 8 : ℝ) / q = q ^ (9 / 8 : ℝ) / q ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = q ^ (1 / 8 : ℝ) := by rw [← Real.rpow_sub hq0]; norm_num
      calc q ^ (1 / 8 : ℝ) / 16 = (q ^ (9 / 8 : ℝ) / 4) / (4 * q) := by rw [← hq98]; ring
        _ ≤ (m : ℝ) ^ 2 / (4 * q) := by gcongr
    have hfac := Real.pow_div_factorial_le_exp (q ^ (1 / 8 : ℝ) / 16) (by positivity) 8
    have hpow8 : (q ^ (1 / 8 : ℝ) / 16) ^ 8 = q / (16 : ℝ) ^ 8 := by
      rw [div_pow, ← Real.rpow_natCast (q ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul hq0.le]; norm_num
    rw [hpow8] at hfac
    have hinv_exp : Real.exp (-(q ^ (1 / 8 : ℝ) / 16)) ≤
        (16 : ℝ) ^ 8 * ((8 : ℕ)! : ℝ) * q ^ (-1 : ℝ) := by
      rw [Real.exp_neg, Real.rpow_neg_one]
      calc (Real.exp (q ^ (1 / 8 : ℝ) / 16))⁻¹
          ≤ (q / (16 : ℝ) ^ 8 / ((8 : ℕ)! : ℝ))⁻¹ := inv_anti₀ (by positivity) hfac
        _ = (16 : ℝ) ^ 8 * ((8 : ℕ)! : ℝ) * q⁻¹ := by field_simp [hq0.ne']
    exact (Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hm2_ge)).trans hinv_exp
  calc ∑' k : ℕ, ((a + 1 + k : ℕ) : ℝ) *
          |rayleighDensity q ((a + 1 + k : ℕ) : ℝ) - exactStepProb n d (a + 1 + k)|
      ≤ 32 * Real.exp (-(m : ℝ) ^ 2 / (4 * q)) * (1 - r)⁻¹ := htsum_le
    _ ≤ 32 * ((16 : ℝ) ^ 8 * ((8 : ℕ)! : ℝ) * q ^ (-1 : ℝ)) * (8 * q / (m : ℝ)) := by gcongr
    _ = 256 * (16 : ℝ) ^ 8 * ((8 : ℕ)! : ℝ) * (q / (m : ℝ)) * q ^ (-1 : ℝ) := by ring
    _ ≤ 256 * (16 : ℝ) ^ 8 * ((8 : ℕ)! : ℝ) * (2 * q ^ (7 / 16 : ℝ)) * q ^ (-1 : ℝ) := by gcongr
    _ = tailConst * (q ^ (7 / 16 : ℝ) * q ^ (-1 : ℝ)) := by dsimp only [tailConst]; ring
    _ = tailConst * q ^ (-(9 / 16 : ℝ)) := by rw [← Real.rpow_add hq0]; norm_num

/-- Total $\ell^1$ (total-variation) error bound between the Rayleigh density $Q_q$ and the exact
step-count law `exactStepProb n d`: $O(q^{-3/16})$ uniformly for $q \ge 256$. -/
theorem tsum_abs_rayleighDensity_sub_exactStepProb_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n d : ℕ}, 1 ≤ n → 2 ≤ d → d ∣ n → 256 ≤ effParam n d →
      ∑' s : ℕ, |rayleighDensity (effParam n d) s - exactStepProb n d s| ≤
        C * (effParam n d) ^ (-(3 / 16 : ℝ)) := by
  obtain ⟨C_tail, hC_tail_nn, htail⟩ := tsum_mul_abs_rayleighDensity_sub_exactStepProb_tail_le
  refine ⟨12 + C_tail, by positivity, fun {n d} hn hd hdn hq256 ↦ ?_⟩
  set q : ℝ := effParam n d
  set a : ℕ := ⌊q ^ (9 / 16 : ℝ)⌋₊
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have ha_le : (a : ℝ) ≤ q ^ (9 / 16 : ℝ) := Nat.floor_le (by positivity)
  have h1_le_pow : (1 : ℝ) ≤ q ^ (9 / 16 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
  have hsplit := (summable_abs_rayleighDensity_sub_exactStepProb hn hd).sum_add_tsum_nat_add (a + 1)
  rw [← hsplit]
  have hhead : ∑ s ∈ Finset.range (a + 1), |rayleighDensity q s - exactStepProb n d s| ≤
      12 * q ^ (-(3 / 16 : ℝ)) := by
    calc ∑ s ∈ Finset.range (a + 1), |rayleighDensity q s - exactStepProb n d s|
        ≤ ∑ _s ∈ Finset.range (a + 1), 6 * q ^ (4 * (9 / 16 : ℝ) - 3) :=
          Finset.sum_le_sum fun s hs ↦
            abs_rayleighDensity_sub_exactStepProb_le hn hd hdn (by linarith)
              (by norm_num) (by norm_num)
              ((by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) :
                (s : ℝ) ≤ (a : ℝ)).trans ha_le)
      _ = ((a + 1 : ℕ) : ℝ) * (6 * q ^ (-(3 / 4 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
      _ ≤ (2 * q ^ (9 / 16 : ℝ)) * (6 * q ^ (-(3 / 4 : ℝ))) := by gcongr; push_cast; linarith
      _ = 12 * (q ^ (9 / 16 : ℝ) * q ^ (-(3 / 4 : ℝ))) := by ring
      _ = 12 * q ^ (-(3 / 16 : ℝ)) := by rw [← Real.rpow_add hq0]; norm_num
  have htail_unw : ∑' k : ℕ,
      |rayleighDensity q ((k + (a + 1) : ℕ) : ℝ) - exactStepProb n d (k + (a + 1))| ≤
      C_tail * q ^ (-(3 / 16 : ℝ)) := by
    have hsum1 : Summable (fun k : ℕ ↦
        |rayleighDensity q ((k + (a + 1) : ℕ) : ℝ) - exactStepProb n d (k + (a + 1))|) :=
      (summable_abs_rayleighDensity_sub_exactStepProb hn hd).comp_injective
        (add_left_injective (a + 1))
    have hsum2 : Summable (fun k : ℕ ↦ ((a + 1 + k : ℕ) : ℝ) *
        |rayleighDensity q ((a + 1 + k : ℕ) : ℝ) - exactStepProb n d (a + 1 + k)|) :=
      (summable_mul_abs_rayleighDensity_sub_exactStepProb hn hd).comp_injective
        (add_right_injective (a + 1))
    have hle_wt : ∑' k : ℕ,
          |rayleighDensity q ((k + (a + 1) : ℕ) : ℝ) - exactStepProb n d (k + (a + 1))| ≤
        ∑' k : ℕ, ((a + 1 + k : ℕ) : ℝ) *
          |rayleighDensity q ((a + 1 + k : ℕ) : ℝ) - exactStepProb n d (a + 1 + k)| :=
      hsum1.tsum_le_tsum (fun k ↦ by
        rw [add_comm k (a + 1)]
        exact le_mul_of_one_le_left (abs_nonneg _)
          (by exact_mod_cast (by omega : 1 ≤ a + 1 + k))) hsum2
    exact (hle_wt.trans (htail hn hd hdn hq256)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)) hC_tail_nn)
  linarith

/-- First-moment error bound between the Rayleigh density $Q_q$ and the exact step-count law
`exactStepProb n d`: $\sum_{s=0}^\infty s \lvert Q_q(s) - \mathrm{exactStepProb}(n, d, s) \rvert =
O(q^{3/8})$ uniformly for $q \ge 256$. -/
theorem tsum_mul_abs_rayleighDensity_sub_exactStepProb_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n d : ℕ}, 1 ≤ n → 2 ≤ d → d ∣ n → 256 ≤ effParam n d →
      ∑' s : ℕ, (s : ℝ) * |rayleighDensity (effParam n d) s - exactStepProb n d s| ≤
        C * (effParam n d) ^ (3 / 8 : ℝ) := by
  obtain ⟨C_tail, hC_tail_nn, htail⟩ := tsum_mul_abs_rayleighDensity_sub_exactStepProb_tail_le
  refine ⟨12 + C_tail, by positivity, fun {n d} hn hd hdn hq256 ↦ ?_⟩
  set q : ℝ := effParam n d
  set a : ℕ := ⌊q ^ (9 / 16 : ℝ)⌋₊
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have ha_le : (a : ℝ) ≤ q ^ (9 / 16 : ℝ) := Nat.floor_le (by positivity)
  have h1_le_pow : (1 : ℝ) ≤ q ^ (9 / 16 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
  have hsplit :=
    (summable_mul_abs_rayleighDensity_sub_exactStepProb hn hd).sum_add_tsum_nat_add (a + 1)
  rw [← hsplit]
  have hhead : ∑ s ∈ Finset.range (a + 1), (s : ℝ) * |rayleighDensity q s - exactStepProb n d s| ≤
      12 * q ^ (3 / 8 : ℝ) := by
    calc ∑ s ∈ Finset.range (a + 1), (s : ℝ) * |rayleighDensity q s - exactStepProb n d s|
        ≤ ∑ _s ∈ Finset.range (a + 1), q ^ (9 / 16 : ℝ) * (6 * q ^ (4 * (9 / 16 : ℝ) - 3)) :=
          Finset.sum_le_sum fun s hs ↦ by
            have hs_le : (s : ℝ) ≤ q ^ (9 / 16 : ℝ) :=
              (by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) :
                (s : ℝ) ≤ (a : ℝ)).trans ha_le
            exact mul_le_mul hs_le
              (abs_rayleighDensity_sub_exactStepProb_le hn hd hdn (by linarith)
                (by norm_num) (by norm_num) hs_le)
              (abs_nonneg _) (by positivity)
      _ = ((a + 1 : ℕ) : ℝ) * (q ^ (9 / 16 : ℝ) * (6 * q ^ (-(3 / 4 : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
      _ ≤ (2 * q ^ (9 / 16 : ℝ)) * (q ^ (9 / 16 : ℝ) * (6 * q ^ (-(3 / 4 : ℝ)))) := by
          gcongr; push_cast; linarith
      _ = 12 * ((q ^ (9 / 16 : ℝ) * q ^ (9 / 16 : ℝ)) * q ^ (-(3 / 4 : ℝ))) := by ring
      _ = 12 * q ^ (3 / 8 : ℝ) := by rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]; norm_num
  have htail_bd : ∑' k : ℕ, ((k + (a + 1) : ℕ) : ℝ) *
      |rayleighDensity q ((k + (a + 1) : ℕ) : ℝ) - exactStepProb n d (k + (a + 1))| ≤
      C_tail * q ^ (3 / 8 : ℝ) := by
    have hcomm : (∑' k : ℕ, ((k + (a + 1) : ℕ) : ℝ) *
        |rayleighDensity q ((k + (a + 1) : ℕ) : ℝ) - exactStepProb n d (k + (a + 1))|) =
        ∑' k : ℕ, ((a + 1 + k : ℕ) : ℝ) *
          |rayleighDensity q ((a + 1 + k : ℕ) : ℝ) - exactStepProb n d (a + 1 + k)| :=
      tsum_congr fun k ↦ by rw [add_comm k (a + 1)]
    rw [hcomm]
    exact (htail hn hd hdn hq256).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)) hC_tail_nn)
  linarith

/-- The total $\ell^1$ distance $\sum_{s=0}^\infty \lvert Q_{q_i}(s) -
\mathrm{exactStepProb}(n, d_i, s) \rvert$ tends to $0$ as $n \to \infty$ along
`divisibleAtTop d`. -/
theorem tendsto_tsum_abs_rayleighDensity_sub_exactStepProb_zero {M : ℕ} {d : Fin M → ℕ}
    (hd : ∀ j, 2 ≤ d j) (i : Fin M) :
    Tendsto
      (fun n : ℕ ↦ ∑' s : ℕ, |rayleighDensity (effParam n (d i)) s - exactStepProb n (d i) s|)
      (divisibleAtTop d) (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := tsum_abs_rayleighDensity_sub_exactStepProb_le
  have heff_atTop : Tendsto (fun n : ℕ ↦ effParam n (d i)) (divisibleAtTop d) atTop :=
    tendsto_atTop.mpr fun B ↦ eventually_effParam_ge hd i B
  have hupper : Tendsto (fun n : ℕ ↦ C * (effParam n (d i)) ^ (-(3 / 16 : ℝ)))
      (divisibleAtTop d) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x ^ (-(3 / 16 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    simpa only [Function.comp_apply, mul_zero] using (h0.comp heff_atTop).const_mul C
  have hmem : ∀ᶠ n in divisibleAtTop d, 1 ≤ n ∧ ∀ j, d j ∣ n :=
    Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) ?_
  filter_upwards [hmem, eventually_effParam_ge hd i 256] with n ⟨hn, hdvd⟩ hq256
  exact hbd hn (hd i) (hdvd i) hq256

/-- The first-moment error $\sum_{s=0}^\infty s \lvert Q_{q_i}(s) -
\mathrm{exactStepProb}(n, d_i, s) \rvert$ is $o(\sqrt{n})$ along `divisibleAtTop d`. -/
theorem isLittleO_tsum_mul_abs_rayleighDensity_sub_exactStepProb_sqrt {M : ℕ} {d : Fin M → ℕ}
    (hd : ∀ j, 2 ≤ d j) (i : Fin M) :
    (fun n : ℕ ↦ ∑' s : ℕ, (s : ℝ) *
      |rayleighDensity (effParam n (d i)) s - exactStepProb n (d i) s|)
      =o[divisibleAtTop d] fun n : ℕ ↦ Real.sqrt (n : ℝ) := by
  obtain ⟨C, hC_nn, hbd⟩ := tsum_mul_abs_rayleighDensity_sub_exactStepProb_le
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hd1_ge1 : (1 : ℝ) ≤ (d i : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hd i
    linarith
  have hmem : ∀ᶠ n in divisibleAtTop d, 1 ≤ n ∧ ∀ j, d j ∣ n :=
    Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h)
  have hsmall : ∀ᶠ n : ℕ in divisibleAtTop d, C * (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ c := by
    have h0 : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-(1 / 8 : ℝ))) (divisibleAtTop d) (𝓝 0) := by
      have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) (divisibleAtTop d) atTop :=
        tendsto_natCast_atTop_atTop.mono_left inf_le_left
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hcast).const_mul C
    exact h0.eventually (Iic_mem_nhds hc)
  filter_upwards [hmem, eventually_effParam_ge hd i 256, hsmall] with n ⟨hn, hdvd⟩ hq256 hCn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have htsum_nn : 0 ≤ ∑' s : ℕ, (s : ℝ) *
      |rayleighDensity (effParam n (d i)) s - exactStepProb n (d i) s| :=
    tsum_nonneg fun s ↦ mul_nonneg (Nat.cast_nonneg s) (abs_nonneg _)
  rw [Real.norm_of_nonneg htsum_nn, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hq_le_n : effParam n (d i) ≤ (n : ℝ) := by
    rw [effParam_apply]; exact div_le_self hn_pos.le hd1_ge1
  have hpow_le : (effParam n (d i)) ^ (3 / 8 : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hq_le_n (by norm_num)
  calc ∑' s : ℕ, (s : ℝ) *
          |rayleighDensity (effParam n (d i)) s - exactStepProb n (d i) s|
      ≤ C * (effParam n (d i)) ^ (3 / 8 : ℝ) := hbd hn (hd i) (hdvd i) hq256
    _ ≤ C * (n : ℝ) ^ (3 / 8 : ℝ) := by gcongr
    _ = C * (n : ℝ) ^ (-(1 / 8 : ℝ)) * Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hn_pos]; norm_num
    _ ≤ c * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hCn (Real.sqrt_nonneg _)

end Papers.arxiv_2506_12844
