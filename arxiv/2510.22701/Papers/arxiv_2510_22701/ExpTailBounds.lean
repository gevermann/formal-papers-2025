module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22701.Defs
public import Papers.arxiv_2510_22701.ExpConcentration
public import Papers.arxiv_2510_22701.IncompleteBeta

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Exponential Concentration Tail Bounds for Greedy Matched Costs

Moment-generating functions, exponential upper- and lower-tail bounds, two-sided concentration
estimates for the cumulative exponential greedy costs $Y_k = \sum_{i=1}^k X_i$, high-probability
bounds for $\mathcal{A}_{n,k}$, and a sharpness theorem confirming necessity of the bounded
range $a \le (n - k + 1)^{1/6}$ in Lemma 3.2, proved under standard Lean axioms
(`arXiv:2510.22701v2`).

## Main declarations

* `Papers.arxiv_2510_22701.integrable_exp_mul_expStep`,
  `Papers.arxiv_2510_22701.integral_exp_mul_expStep`: exponential integrability and exact
  moment-generating function $\mathbb{E}[e^{t X_k}] = (1 - t / (n - k + 1)^2)^{-1}$ of the greedy
  step $X_k$ for $1 \le k \le n$ and $t < (n - k + 1)^2$.
* `Papers.arxiv_2510_22701.integrable_exp_mul_expMatchedCost`,
  `Papers.arxiv_2510_22701.integral_exp_mul_expMatchedCost`: exponential integrability and
  product moment-generating function
  $\mathbb{E}[e^{t Y_k}] = \prod_{i=1}^k (1 - t / (n - i + 1)^2)^{-1}$ for $k \le n$ and
  $t < (n - k + 1)^2$.
* `Papers.arxiv_2510_22701.measureReal_expMatchedCost_sub_ge_le`,
  `Papers.arxiv_2510_22701.measureReal_expMatchedCost_sub_le_le`,
  `Papers.arxiv_2510_22701.measureReal_abs_expMatchedCost_sub_ge_le`: one-sided and two-sided
  sub-Gaussian tail bounds for $Y_k - \mathbb{E} Y_k$ under $0 \le a \le (n - k + 1)^{1/6}$.
* `Papers.arxiv_2510_22701.measureReal_compl_concEvent_le`: stretched-exponential bound
  $\mathbb{P}(\mathcal{A}_{n,k}^c) \le C \exp(-\frac{3}{2} \kappa^{2/7})$ for $1 \le k \le m_n$.
* `Papers.arxiv_2510_22701.not_exists_const_unreverted_lemma_3_2`: sharpness theorem showing
  that replacing the hypothesis $a \le (n - k + 1)^{1/6}$ in Lemma 3.2 by
  $a \le k^{1/6}$ fails at $k = n$ and $a = n^{1/6}$.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`):
* Section 3: concentration event $\mathcal{A}_{n,k}$ and
  Lemma 3.2 (`\label{Lcon}`, equation `\label{C1}`).
* Section 7: technical proof of Lemma 3.2 (equations `\label{LB}`, and `\label{UB}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Section 1: Moment-Generating Functions of $X_k$ and $Y_k$ -/

private theorem prod_Icc_reflect {M : Type*} [CommMonoid M] (f : ℕ → M) {a b m : ℕ}
    (ham : a ≤ m) (hbm : b ≤ m) :
    ∏ i ∈ Finset.Icc a b, f (m - i) = ∏ j ∈ Finset.Icc (m - b) (m - a), f j := by
  refine Finset.prod_bij (fun i _ ↦ m - i) (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
    (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega)
    (fun j hj ↦ ⟨m - j, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hj; omega,
      by rw [Finset.mem_Icc] at hj; omega⟩, by rw [Finset.mem_Icc] at hj; omega⟩)
    (fun _ _ ↦ rfl)

private theorem sum_Icc_sub {G : Type*} [AddCommGroup G] (f : ℕ → G) {a b : ℕ}
    (hab : a ≤ b + 1) :
    ∑ j ∈ Finset.Icc a b, (f j - f (j + 1)) = f a - f (b + 1) := by
  rw [show Finset.Icc a b = Finset.Ico a (b + 1) by ext x; simp]
  set m := b + 1; clear_value m
  induction m with
  | zero => rw [Nat.le_zero.mp hab]; simp
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega), sub_add_sub_cancel]

private lemma expMatchedCost_eq_sum_filter {n k : ℕ} (hkn : k ≤ n) (ω : ExpResampleSample n) :
    expMatchedCost (n := n) k ω =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k), expStep (n := n) (j.1 + 1) ω := by
  rw [expMatchedCost_def]
  symm
  refine Finset.sum_bij (fun j _ ↦ j.1 + 1)
    (fun j hj ↦ by
      have := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega)) ?_ (fun _ _ ↦ rfl)
  intro i hi
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
  exact ⟨⟨i - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩,
    by simp; omega⟩

private lemma lt_rate_sq_of_lt {n k i : ℕ} {t : ℝ} (hik : i ≤ k) (hkn : k ≤ n)
    (ht : t < (((n - k + 1 : ℕ) : ℝ) ^ 2)) :
    t < (((n - i + 1 : ℕ) : ℝ) ^ 2) := by
  have hle : ((n - k + 1 : ℕ) : ℝ) ≤ ((n - i + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (by omega)
  exact lt_of_lt_of_le ht (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2)

/-- Exponential integrability of the $k$-th exponential greedy step $X_k$ under
`expResampleMeasure n` for $1 \le k \le n$ and $t < (n - k + 1)^2$. -/
theorem integrable_exp_mul_expStep {n k : ℕ} {t : ℝ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ht : t < (((n - k + 1 : ℕ) : ℝ) ^ 2)) :
    Integrable (fun ω ↦ Real.exp (t * expStep k ω)) (expResampleMeasure n) := by
  have hr : (0 : ℝ) < (((n - k + 1 : ℕ) : ℝ) ^ 2) := by
    have : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  exact (hasLaw_expStep hk1 hkn).integrable_comp
    ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr).mpr ht)

/-- Moment-generating function of the $k$-th exponential greedy step $X_k$ under
`expResampleMeasure n` for $1 \le k \le n$ and $t < (n - k + 1)^2$:
$\mathbb{E}[e^{t X_k}] = (1 - t / (n - k + 1)^2)^{-1}$. -/
theorem integral_exp_mul_expStep {n k : ℕ} {t : ℝ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ht : t < (((n - k + 1 : ℕ) : ℝ) ^ 2)) :
    ∫ ω, Real.exp (t * expStep k ω) ∂expResampleMeasure n =
      (1 - t / (((n - k + 1 : ℕ) : ℝ) ^ 2))⁻¹ := by
  set r : ℝ := (((n - k + 1 : ℕ) : ℝ) ^ 2)
  have hr : 0 < r := by
    have : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hcomp := (hasLaw_expStep hk1 hkn).integral_comp
    (f := fun x : ℝ ↦ Real.exp (t * x)) (by fun_prop)
  change ∫ ω, Real.exp (t * expStep k ω) ∂expResampleMeasure n =
    mgf id (expMeasure r) t at hcomp
  rw [hcomp, TauCeti.Probability.mgf_id_expMeasure hr ht, one_sub_div hr.ne', inv_div]

/-- Exponential integrability of the cumulative greedy cost $Y_k = \sum_{i=1}^k X_i$ under
`expResampleMeasure n` for $k \le n$ and $t < (n - k + 1)^2$. -/
theorem integrable_exp_mul_expMatchedCost {n k : ℕ} {t : ℝ} (hkn : k ≤ n)
    (ht : t < (((n - k + 1 : ℕ) : ℝ) ^ 2)) :
    Integrable (fun ω ↦ Real.exp (t * expMatchedCost k ω)) (expResampleMeasure n) := by
  let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < k
  have hint : ∀ j ∈ s,
      Integrable (fun ω ↦ Real.exp (t * expStep (n := n) (j.1 + 1) ω))
        (expResampleMeasure n) := fun j hj ↦ by
    have hjk : j.1 < k := (Finset.mem_filter.mp hj).2
    exact integrable_exp_mul_expStep (by omega) (by omega) (lt_rate_sq_of_lt (by omega) hkn ht)
  have hsum := (iIndepFun_expStep n).integrable_exp_mul_sum
    (fun j ↦ measurable_expStep (j.1 + 1)) hint
  refine hsum.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Finset.sum_apply, s]
  rw [← expMatchedCost_eq_sum_filter hkn ω]

/-- Exact moment-generating function of the cumulative greedy cost $Y_k$ under
`expResampleMeasure n` for $k \le n$ and $t < (n - k + 1)^2$:
$\mathbb{E}[e^{t Y_k}] = \prod_{i=1}^k (1 - t / (n - i + 1)^2)^{-1}$. -/
theorem integral_exp_mul_expMatchedCost {n k : ℕ} {t : ℝ} (hkn : k ≤ n)
    (ht : t < (((n - k + 1 : ℕ) : ℝ) ^ 2)) :
    ∫ ω, Real.exp (t * expMatchedCost k ω) ∂expResampleMeasure n =
      ∏ i ∈ Finset.Icc 1 k, (1 - t / (((n - i + 1 : ℕ) : ℝ) ^ 2))⁻¹ := by
  let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < k
  have hfn : expMatchedCost (n := n) k = ∑ j ∈ s, fun ω ↦ expStep (n := n) (j.1 + 1) ω := by
    funext ω; rw [Finset.sum_apply]; exact expMatchedCost_eq_sum_filter hkn ω
  change mgf (expMatchedCost (n := n) k) (expResampleMeasure n) t = _
  rw [hfn, (iIndepFun_expStep n).mgf_sum (fun j ↦ measurable_expStep (j.1 + 1)) s]
  refine Finset.prod_bij (fun j _ ↦ j.1 + 1)
    (fun j hj ↦ by
      have := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega)) ?_ ?_
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
    exact ⟨⟨i - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩,
      by simp; omega⟩
  · intro j hj
    have hjk : j.1 < k := (Finset.mem_filter.mp hj).2
    exact integral_exp_mul_expStep (by omega) (by omega) (lt_rate_sq_of_lt (by omega) hkn ht)

/-! ### Section 2: Elementary Exponential Inequalities and Rational Telescoping Sums -/

private lemma inv_one_sub_le_exp_cubic {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) :
    (1 - u)⁻¹ ≤ Real.exp (u + u ^ 2 / 2 + u ^ 3 / 2) := by
  let p : ℝ → ℝ := fun x ↦ x + (1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * x ^ 3
  let g : ℝ → ℝ := fun x ↦ (1 - x) * Real.exp (p x)
  have hg_deriv : ∀ x : ℝ,
      HasDerivAt g (x ^ 2 * (1 / 2 - (3 / 2 : ℝ) * x) * Real.exp (p x)) x := fun x ↦ by
    have hp : HasDerivAt p (1 + x + (3 / 2 : ℝ) * x ^ 2) x :=
      (((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ))).add
        ((hasDerivAt_pow 3 x).const_mul (1 / 2 : ℝ))).congr_deriv (by push_cast; ring)
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    exact (hsub.mul hp.exp).congr_deriv (by ring)
  have hmono : MonotoneOn g (Icc 0 (1 / 3)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hg_deriv x).deriv]
    have hlin : 0 ≤ 1 / 2 - (3 / 2 : ℝ) * x := by linarith [(interior_subset hx).2]
    positivity
  have h1le : 1 ≤ g u := by
    simpa [g, p] using hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  rw [← show p u = u + u ^ 2 / 2 + u ^ 3 / 2 by simp [p]; ring]
  exact (inv_le_iff_one_le_mul₀' (by linarith)).mpr h1le

private lemma inv_one_add_le_exp_quad {u : ℝ} (hu : 0 ≤ u) :
    (1 + u)⁻¹ ≤ Real.exp (-u + u ^ 2 / 2) := by
  let q : ℝ → ℝ := fun x ↦ -x + (1 / 2 : ℝ) * x ^ 2
  let h : ℝ → ℝ := fun x ↦ (1 + x) * Real.exp (q x)
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (x ^ 2 * Real.exp (q x)) x := fun x ↦ by
    have hq : HasDerivAt q (-1 + x) x :=
      (((hasDerivAt_id x).neg).add
        ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ))).congr_deriv (by push_cast; ring)
    have hadd : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x :=
      ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).congr_deriv (by ring)
    exact (hadd.mul hq.exp).congr_deriv (by ring)
  have hmono : Monotone h :=
    monotone_of_deriv_nonneg (fun x ↦ (hh_deriv x).differentiableAt) fun x ↦ by
      rw [(hh_deriv x).deriv]; positivity
  have h1le : 1 ≤ h u := by simpa [h, q] using hmono hu
  rw [← show q u = -u + u ^ 2 / 2 by simp [q]; ring]
  exact (inv_le_iff_one_le_mul₀' (by linarith)).mpr h1le

private lemma sum_inv_pow_four_le (m n : ℕ) :
    ∑ j ∈ Finset.Icc (m + 1) n, ((j : ℝ) ^ 4)⁻¹ ≤ (3 * ((m : ℝ) + 1 / 2) ^ 3)⁻¹ := by
  by_cases hmn : m + 1 ≤ n
  · let F : ℕ → ℝ := fun j ↦ (((j : ℝ) - 1 / 2) ^ 3)⁻¹
    have hterm : ∀ j ∈ Finset.Icc (m + 1) n,
        ((j : ℝ) ^ 4)⁻¹ ≤ (1 / 3 : ℝ) * (F j - F (j + 1)) := fun j hj ↦ by
      have hj1 : 1 ≤ j := le_trans (by omega : 1 ≤ m + 1) (Finset.mem_Icc.mp hj).1
      let x : ℝ := (j : ℝ)
      have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hj1
      have hxm : 0 < x - 1 / 2 := by linarith
      have hxp : 0 < x + 1 / 2 := by linarith
      have hFp : F (j + 1) = ((x + 1 / 2) ^ 3)⁻¹ := by
        simp only [F, x, Nat.cast_add, Nat.cast_one]; congr 2; ring
      change (x ^ 4)⁻¹ ≤ (1 / 3 : ℝ) * (((x - 1 / 2) ^ 3)⁻¹ - F (j + 1))
      rw [hFp, inv_sub_inv (pow_ne_zero 3 hxm.ne') (pow_ne_zero 3 hxp.ne'),
        div_mul_div_comm, one_mul, show (x ^ 4)⁻¹ = 1 / x ^ 4 from (one_div _).symm,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 2 - 1)]
    have hFn : 0 ≤ F (n + 1) := by
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - 1 / 2 := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        push_cast; linarith
      exact inv_nonneg.mpr (pow_nonneg this.le 3)
    calc ∑ j ∈ Finset.Icc (m + 1) n, ((j : ℝ) ^ 4)⁻¹
        ≤ ∑ j ∈ Finset.Icc (m + 1) n, (1 / 3 : ℝ) * (F j - F (j + 1)) := Finset.sum_le_sum hterm
      _ = (1 / 3 : ℝ) * (F (m + 1) - F (n + 1)) := by
          rw [← Finset.mul_sum, sum_Icc_sub F (by omega)]
      _ ≤ (1 / 3 : ℝ) * F (m + 1) := by linarith
      _ = (3 * ((m : ℝ) + 1 / 2) ^ 3)⁻¹ := by
          simp only [F, Nat.cast_add, Nat.cast_one]
          rw [show (m : ℝ) + 1 - 1 / 2 = (m : ℝ) + 1 / 2 by ring, one_div, ← mul_inv]
  · rw [Finset.Icc_eq_empty hmn, Finset.sum_empty]; positivity

private lemma sum_inv_pow_six_le (m n : ℕ) :
    ∑ j ∈ Finset.Icc (m + 1) n, ((j : ℝ) ^ 6)⁻¹ ≤ (5 * ((m : ℝ) + 1 / 2) ^ 5)⁻¹ := by
  by_cases hmn : m + 1 ≤ n
  · let G : ℕ → ℝ := fun j ↦ (((j : ℝ) - 1 / 2) ^ 5)⁻¹
    have hterm : ∀ j ∈ Finset.Icc (m + 1) n,
        ((j : ℝ) ^ 6)⁻¹ ≤ (1 / 5 : ℝ) * (G j - G (j + 1)) := fun j hj ↦ by
      have hj1 : 1 ≤ j := le_trans (by omega : 1 ≤ m + 1) (Finset.mem_Icc.mp hj).1
      let x : ℝ := (j : ℝ)
      have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hj1
      have hxm : 0 < x - 1 / 2 := by linarith
      have hxp : 0 < x + 1 / 2 := by linarith
      have hGp : G (j + 1) = ((x + 1 / 2) ^ 5)⁻¹ := by
        simp only [G, x, Nat.cast_add, Nat.cast_one]; congr 2; ring
      change (x ^ 6)⁻¹ ≤ (1 / 5 : ℝ) * (((x - 1 / 2) ^ 5)⁻¹ - G (j + 1))
      rw [hGp, inv_sub_inv (pow_ne_zero 5 hxm.ne') (pow_ne_zero 5 hxp.ne'),
        div_mul_div_comm, one_mul, show (x ^ 6)⁻¹ = 1 / x ^ 6 from (one_div _).symm,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod : (x - 1 / 2) ^ 5 * (x + 1 / 2) ^ 5 ≤ x ^ 10 := by
        calc (x - 1 / 2) ^ 5 * (x + 1 / 2) ^ 5
            = (x ^ 2 - 1 / 4) ^ 5 := by rw [← mul_pow]; ring
          _ ≤ (x ^ 2) ^ 5 := pow_le_pow_left₀ (by nlinarith) (by linarith) 5
          _ = x ^ 10 := by ring
      have hdiff : 5 * x ^ 4 ≤ (x + 1 / 2) ^ 5 - (x - 1 / 2) ^ 5 := by
        rw [show (x + 1 / 2) ^ 5 - (x - 1 / 2) ^ 5 =
          5 * x ^ 4 + (5 / 2 : ℝ) * x ^ 2 + 1 / 16 by ring]
        nlinarith [sq_nonneg x]
      have hmul : 5 * x ^ 10 ≤ ((x + 1 / 2) ^ 5 - (x - 1 / 2) ^ 5) * x ^ 6 := by
        calc 5 * x ^ 10 = (5 * x ^ 4) * x ^ 6 := by ring
          _ ≤ ((x + 1 / 2) ^ 5 - (x - 1 / 2) ^ 5) * x ^ 6 :=
              mul_le_mul_of_nonneg_right hdiff (by positivity)
      linarith
    have hGn : 0 ≤ G (n + 1) := by
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - 1 / 2 := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        push_cast; linarith
      exact inv_nonneg.mpr (pow_nonneg this.le 5)
    calc ∑ j ∈ Finset.Icc (m + 1) n, ((j : ℝ) ^ 6)⁻¹
        ≤ ∑ j ∈ Finset.Icc (m + 1) n, (1 / 5 : ℝ) * (G j - G (j + 1)) := Finset.sum_le_sum hterm
      _ = (1 / 5 : ℝ) * (G (m + 1) - G (n + 1)) := by
          rw [← Finset.mul_sum, sum_Icc_sub G (by omega)]
      _ ≤ (1 / 5 : ℝ) * G (m + 1) := by linarith
      _ = (5 * ((m : ℝ) + 1 / 2) ^ 5)⁻¹ := by
          simp only [G, Nat.cast_add, Nat.cast_one]
          rw [show (m : ℝ) + 1 - 1 / 2 = (m : ℝ) + 1 / 2 by ring, one_div, ← mul_inv]
  · rw [Finset.Icc_eq_empty hmn, Finset.sum_empty]; positivity

private lemma pow_six_le_of_le_rpow_one_sixth {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hle : a ≤ M ^ ((1 : ℝ) / 6)) : a ^ 6 ≤ M := by
  calc a ^ 6 ≤ (M ^ ((1 : ℝ) / 6)) ^ 6 := pow_le_pow_left₀ ha hle 6
    _ = (M ^ ((1 : ℝ) / 6)) ^ (6 : ℝ) := (Real.rpow_natCast _ 6).symm
    _ = M ^ (((1 : ℝ) / 6) * 6) := (Real.rpow_mul hM _ _).symm
    _ = M := by norm_num

private lemma quad_mgf_exponent {a b : ℝ} (hb : 0 < b) :
    -(3 * a * b ^ ((3 : ℝ) / 2)) * (a * b ^ (-(3 / 2 : ℝ))) +
      (3 * a * b ^ ((3 : ℝ) / 2)) ^ 2 / (6 * b ^ 3) = -(3 / 2 : ℝ) * a ^ 2 := by
  have hmul_b : b ^ ((3 : ℝ) / 2) * b ^ (-(3 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hb, show (3 : ℝ) / 2 + -(3 / 2 : ℝ) = 0 by ring, Real.rpow_zero]
  have hb_pow2 : (b ^ ((3 : ℝ) / 2)) ^ 2 = b ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hb.le,
      show ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have h1 : -(3 * a * b ^ ((3 : ℝ) / 2)) * (a * b ^ (-(3 / 2 : ℝ))) = -3 * a ^ 2 := by
    calc -(3 * a * b ^ ((3 : ℝ) / 2)) * (a * b ^ (-(3 / 2 : ℝ)))
        = -3 * a ^ 2 * (b ^ ((3 : ℝ) / 2) * b ^ (-(3 / 2 : ℝ))) := by ring
      _ = -3 * a ^ 2 := by rw [hmul_b, mul_one]
  have h2 : (3 * a * b ^ ((3 : ℝ) / 2)) ^ 2 / (6 * b ^ 3) = (3 / 2 : ℝ) * a ^ 2 := by
    rw [show (3 * a * b ^ ((3 : ℝ) / 2)) ^ 2 = 9 * a ^ 2 * (b ^ ((3 : ℝ) / 2)) ^ 2 by ring,
      hb_pow2]
    field_simp [hb.ne']; ring
  linarith

/-! ### Section 3: One-Sided and Two-Sided Tail Bounds for $Y_k - \mathbb{E} Y_k$ -/

private lemma mgf_expMatchedCost_eq_prod_Icc {n k : ℕ} {t : ℝ} (hkn : k ≤ n)
    (ht : t < (((n - k + 1 : ℕ) : ℝ) ^ 2)) :
    mgf (expMatchedCost (n := n) k) (expResampleMeasure n) t =
      ∏ j ∈ Finset.Icc (n - k + 1) n, (1 - t / (j : ℝ) ^ 2)⁻¹ := by
  change ∫ ω, Real.exp (t * expMatchedCost k ω) ∂expResampleMeasure n = _
  rw [integral_exp_mul_expMatchedCost hkn ht]
  have hcongr : ∏ i ∈ Finset.Icc 1 k, (1 - t / (((n - i + 1 : ℕ) : ℝ) ^ 2))⁻¹ =
      ∏ i ∈ Finset.Icc 1 k, (1 - t / (((n + 1 - i : ℕ) : ℝ) ^ 2))⁻¹ :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; rw [show n - i + 1 = n + 1 - i by omega]
  rw [hcongr, prod_Icc_reflect (fun j ↦ (1 - t / (j : ℝ) ^ 2)⁻¹) (by omega) (by omega),
    show n + 1 - k = n - k + 1 by omega, show n + 1 - 1 = n by omega]

/-- Upper-tail sub-Gaussian concentration bound for $Y_k - \mathbb{E} Y_k$ when $1 \le k \le n$
and $0 \le a \le (n - k + 1)^{1/6}$. -/
theorem measureReal_expMatchedCost_sub_ge_le :
    ∃ C > 0, ∀ (n k : ℕ) (a : ℝ), 1 ≤ k → k ≤ n → 0 ≤ a →
      a ≤ ((n - k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) →
      (expResampleMeasure n).real
        {ω | expMean n k + a * (((n - k : ℕ) : ℝ) + 1 / 2) ^ (-(3 / 2 : ℝ)) ≤
          expMatchedCost k ω} ≤
        C * Real.exp (-(3 / 2 : ℝ) * a ^ 2) := by
  refine ⟨Real.exp 14, Real.exp_pos 14, ?_⟩
  intro n k a hk1 hkn ha ha_le
  let m : ℕ := n - k
  let M : ℝ := ((m + 1 : ℕ) : ℝ)
  have hM_eq : M = (m : ℝ) + 1 := by simp [M]
  have hM_nonneg : 0 ≤ M := Nat.cast_nonneg _
  have ha6 : a ^ 6 ≤ M := pow_six_le_of_le_rpow_one_sixth ha hM_nonneg ha_le
  by_cases hm : m < 729
  · have hM_le : M ≤ 729 := by
      have : (m : ℝ) ≤ 728 := Nat.cast_le.mpr (Nat.le_of_lt_succ hm)
      linarith
    have ha3 : a ≤ 3 := by
      have ha6_le : a ^ 6 ≤ 729 := le_trans ha6 hM_le
      by_contra! hgt
      have h2 : 9 < a ^ 2 := by nlinarith
      have h4 : 81 < a ^ 4 := by nlinarith
      nlinarith
    calc (expResampleMeasure n).real
          {ω | expMean n k + a * (((n - k : ℕ) : ℝ) + 1 / 2) ^ (-(3 / 2 : ℝ)) ≤
            expMatchedCost k ω}
        ≤ (expResampleMeasure n).real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
      _ ≤ Real.exp 14 * Real.exp (-(3 / 2 : ℝ) * a ^ 2) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
  · have hm729 : 729 ≤ m := le_of_not_gt hm
    let b : ℝ := (m : ℝ) + 1 / 2
    have hb_pos : 0 < b := by positivity
    have hb_le_M : b ≤ M := by linarith [show b = (m : ℝ) + 1 / 2 from rfl]
    have hM729 : 729 ≤ M := by
      have : (729 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm729
      linarith
    let t : ℝ := 3 * a * b ^ ((3 : ℝ) / 2)
    have ht_nonneg : 0 ≤ t := by positivity
    have hb_pow6 : (b ^ ((3 : ℝ) / 2)) ^ 6 = b ^ 9 := by
      rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hb_pos.le,
        show ((3 : ℝ) / 2) * (6 : ℕ) = (9 : ℕ) by norm_num, Real.rpow_natCast]
    have h3t_le : 3 * t ≤ M ^ 2 := by
      have hpow6 : (3 * t) ^ 6 ≤ (M ^ 2) ^ 6 := by
        calc (3 * t) ^ 6
            = 729 ^ 2 * a ^ 6 * b ^ 9 := by
              rw [show (3 * t) ^ 6 = 729 ^ 2 * a ^ 6 * (b ^ ((3 : ℝ) / 2)) ^ 6 by
                dsimp [t]; ring, hb_pow6]
          _ ≤ M ^ 2 * M * M ^ 9 := by
              have h1 : (729 : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by norm_num) hM729 2
              have h2 : b ^ 9 ≤ M ^ 9 := pow_le_pow_left₀ hb_pos.le hb_le_M 9
              exact mul_le_mul (mul_le_mul h1 ha6 (by positivity) (by positivity)) h2
                (by positivity) (by positivity)
          _ = (M ^ 2) ^ 6 := by ring
      by_contra! hlt
      linarith [pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 6 ≠ 0)]
    have ht_lt : t < (((n - k + 1 : ℕ) : ℝ) ^ 2) := by
      change t < M ^ 2
      have : 0 < M ^ 2 := by positivity
      linarith
    have hu_le : ∀ j ∈ Finset.Icc (m + 1) n, t / (j : ℝ) ^ 2 ≤ 1 / 3 := fun j hj ↦ by
      have hjM : M ≤ (j : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hj).1
      have hjsq : M ^ 2 ≤ (j : ℝ) ^ 2 := pow_le_pow_left₀ hM_nonneg hjM 2
      have hjpos : 0 < (j : ℝ) ^ 2 := lt_of_lt_of_le (by positivity : 0 < M ^ 2) hjsq
      rw [div_le_div_iff₀ hjpos (by norm_num)]
      linarith
    have hmgf_le : mgf (expMatchedCost (n := n) k) (expResampleMeasure n) t ≤
        Real.exp (t * expMean n k + t ^ 2 / (6 * b ^ 3) + t ^ 3 / (10 * b ^ 5)) := by
      rw [mgf_expMatchedCost_eq_prod_Icc hkn ht_lt]
      have hprod : ∏ j ∈ Finset.Icc (m + 1) n, (1 - t / (j : ℝ) ^ 2)⁻¹ ≤
          ∏ j ∈ Finset.Icc (m + 1) n,
            Real.exp (t / (j : ℝ) ^ 2 + (t / (j : ℝ) ^ 2) ^ 2 / 2 +
              (t / (j : ℝ) ^ 2) ^ 3 / 2) :=
        Finset.prod_le_prod₀
          (fun j hj ↦ inv_nonneg.mpr (by linarith [hu_le j hj]))
          (fun j hj ↦ inv_one_sub_le_exp_cubic (div_nonneg ht_nonneg (sq_nonneg _)) (hu_le j hj))
      refine le_trans hprod ?_
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      have hsum_split : ∑ j ∈ Finset.Icc (m + 1) n,
            (t / (j : ℝ) ^ 2 + (t / (j : ℝ) ^ 2) ^ 2 / 2 + (t / (j : ℝ) ^ 2) ^ 3 / 2) =
          t * (∑ j ∈ Finset.Icc (m + 1) n, ((j : ℝ) ^ 2)⁻¹) +
            (t ^ 2 / 2) * (∑ j ∈ Finset.Icc (m + 1) n, ((j : ℝ) ^ 4)⁻¹) +
            (t ^ 3 / 2) * (∑ j ∈ Finset.Icc (m + 1) n, ((j : ℝ) ^ 6)⁻¹) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_split, ← expMean_eq_sum_Icc hkn]
      have h4 := mul_le_mul_of_nonneg_left (sum_inv_pow_four_le m n)
        (by positivity : 0 ≤ t ^ 2 / 2)
      have h6 := mul_le_mul_of_nonneg_left (sum_inv_pow_six_le m n)
        (by positivity : 0 ≤ t ^ 3 / 2)
      have h4_eq : (t ^ 2 / 2) * (3 * b ^ 3)⁻¹ = t ^ 2 / (6 * b ^ 3) := by
        rw [← div_eq_mul_inv, div_div]; congr 1; ring
      have h6_eq : (t ^ 3 / 2) * (5 * b ^ 5)⁻¹ = t ^ 3 / (10 * b ^ 5) := by
        rw [← div_eq_mul_inv, div_div]; congr 1; ring
      linarith
    let ε : ℝ := expMean n k + a * b ^ (-(3 / 2 : ℝ))
    have hmarkov := measure_ge_le_exp_mul_mgf (μ := expResampleMeasure n)
      (X := expMatchedCost (n := n) k) ε ht_nonneg (integrable_exp_mul_expMatchedCost hkn ht_lt)
    have hcubic_le : t ^ 3 / (10 * b ^ 5) ≤ 14 := by
      rw [div_le_iff₀ (by positivity)]
      have ha2b : a ^ 6 ≤ 2 * b := by
        have : M ≤ 2 * b := by
          linarith [show b = (m : ℝ) + 1 / 2 from rfl, Nat.cast_nonneg (α := ℝ) m]
        exact le_trans ha6 this
      have hsq : (t ^ 3) ^ 2 ≤ (14 * (10 * b ^ 5)) ^ 2 := by
        calc (t ^ 3) ^ 2
            = 729 * a ^ 6 * b ^ 9 := by
              rw [show (t ^ 3) ^ 2 = 729 * a ^ 6 * (b ^ ((3 : ℝ) / 2)) ^ 6 by
                dsimp [t]; ring, hb_pow6]
          _ ≤ 729 * (2 * b) * b ^ 9 := by nlinarith [pow_nonneg hb_pos.le 9]
          _ ≤ (14 * (10 * b ^ 5)) ^ 2 := by nlinarith [pow_nonneg hb_pos.le 10]
      nlinarith [pow_nonneg ht_nonneg 3, pow_nonneg hb_pos.le 5]
    have hquad := quad_mgf_exponent (a := a) hb_pos
    calc (expResampleMeasure n).real {ω | ε ≤ expMatchedCost k ω}
        ≤ Real.exp (-t * ε) * mgf (expMatchedCost (n := n) k) (expResampleMeasure n) t := hmarkov
      _ ≤ Real.exp (-t * ε) *
            Real.exp (t * expMean n k + t ^ 2 / (6 * b ^ 3) + t ^ 3 / (10 * b ^ 5)) :=
          mul_le_mul_of_nonneg_left hmgf_le (Real.exp_nonneg _)
      _ = Real.exp ((-t * (a * b ^ (-(3 / 2 : ℝ))) + t ^ 2 / (6 * b ^ 3)) +
            t ^ 3 / (10 * b ^ 5)) := by
          rw [← Real.exp_add]; congr 1; dsimp [ε]; ring
      _ ≤ Real.exp (14 + (-(3 / 2 : ℝ) * a ^ 2)) :=
          Real.exp_le_exp.mpr (by dsimp [t]; linarith)
      _ = Real.exp 14 * Real.exp (-(3 / 2 : ℝ) * a ^ 2) := Real.exp_add _ _

/-- Lower-tail sub-Gaussian concentration bound for $Y_k - \mathbb{E} Y_k$ when $1 \le k \le n$
and $0 \le a \le (n - k + 1)^{1/6}$. -/
theorem measureReal_expMatchedCost_sub_le_le :
    ∃ C > 0, ∀ (n k : ℕ) (a : ℝ), 1 ≤ k → k ≤ n → 0 ≤ a →
      a ≤ ((n - k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) →
      (expResampleMeasure n).real
        {ω | expMatchedCost k ω ≤
          expMean n k - a * (((n - k : ℕ) : ℝ) + 1 / 2) ^ (-(3 / 2 : ℝ))} ≤
        C * Real.exp (-(3 / 2 : ℝ) * a ^ 2) := by
  refine ⟨1, one_pos, ?_⟩
  rintro n k a - hkn ha -
  let m : ℕ := n - k
  let b : ℝ := (m : ℝ) + 1 / 2
  have hb_pos : 0 < b := by positivity
  let t : ℝ := 3 * a * b ^ ((3 : ℝ) / 2)
  have ht_nonneg : 0 ≤ t := by positivity
  have hnt_lt : -t < (((n - k + 1 : ℕ) : ℝ) ^ 2) := by
    have : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : (0 : ℝ) < (((n - k + 1 : ℕ) : ℝ) ^ 2) := by positivity
    linarith
  have hmgf_le : mgf (expMatchedCost (n := n) k) (expResampleMeasure n) (-t) ≤
      Real.exp (-t * expMean n k + t ^ 2 / (6 * b ^ 3)) := by
    rw [mgf_expMatchedCost_eq_prod_Icc hkn hnt_lt]
    have hprod : ∏ j ∈ Finset.Icc (m + 1) n, (1 - (-t) / (j : ℝ) ^ 2)⁻¹ ≤
        ∏ j ∈ Finset.Icc (m + 1) n,
          Real.exp (-(t / (j : ℝ) ^ 2) + (t / (j : ℝ) ^ 2) ^ 2 / 2) :=
      Finset.prod_le_prod₀
        (fun j _ ↦ by
          have hu : 0 ≤ t / (j : ℝ) ^ 2 := div_nonneg ht_nonneg (sq_nonneg _)
          rw [show 1 - (-t) / (j : ℝ) ^ 2 = 1 + t / (j : ℝ) ^ 2 by ring]
          exact inv_nonneg.mpr (by linarith))
        (fun j _ ↦ by
          have hu : 0 ≤ t / (j : ℝ) ^ 2 := div_nonneg ht_nonneg (sq_nonneg _)
          rw [show 1 - (-t) / (j : ℝ) ^ 2 = 1 + t / (j : ℝ) ^ 2 by ring]
          exact inv_one_add_le_exp_quad hu)
    refine le_trans hprod ?_
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hsum_split : ∑ j ∈ Finset.Icc (m + 1) n,
          (-(t / (j : ℝ) ^ 2) + (t / (j : ℝ) ^ 2) ^ 2 / 2) =
        -t * (∑ j ∈ Finset.Icc (m + 1) n, ((j : ℝ) ^ 2)⁻¹) +
          (t ^ 2 / 2) * (∑ j ∈ Finset.Icc (m + 1) n, ((j : ℝ) ^ 4)⁻¹) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_split, ← expMean_eq_sum_Icc hkn]
    have h4 := mul_le_mul_of_nonneg_left (sum_inv_pow_four_le m n)
      (by positivity : 0 ≤ t ^ 2 / 2)
    have h4_eq : (t ^ 2 / 2) * (3 * b ^ 3)⁻¹ = t ^ 2 / (6 * b ^ 3) := by
      rw [← div_eq_mul_inv, div_div]; congr 1; ring
    linarith
  let ε : ℝ := expMean n k - a * b ^ (-(3 / 2 : ℝ))
  have hmarkov := measure_le_le_exp_mul_mgf (μ := expResampleMeasure n)
    (X := expMatchedCost (n := n) k) ε (by linarith : -t ≤ 0)
    (integrable_exp_mul_expMatchedCost hkn hnt_lt)
  calc (expResampleMeasure n).real {ω | expMatchedCost k ω ≤ ε}
      ≤ Real.exp (-(-t) * ε) *
          mgf (expMatchedCost (n := n) k) (expResampleMeasure n) (-t) := hmarkov
    _ ≤ Real.exp (-(-t) * ε) * Real.exp (-t * expMean n k + t ^ 2 / (6 * b ^ 3)) :=
        mul_le_mul_of_nonneg_left hmgf_le (Real.exp_nonneg _)
    _ = Real.exp (-t * (a * b ^ (-(3 / 2 : ℝ))) + t ^ 2 / (6 * b ^ 3)) := by
        rw [← Real.exp_add]; congr 1; dsimp [ε]; ring
    _ = 1 * Real.exp (-(3 / 2 : ℝ) * a ^ 2) := by
        dsimp [t]; rw [quad_mgf_exponent hb_pos, one_mul]

/-- Two-sided sub-Gaussian concentration bound for $|Y_k - \mathbb{E} Y_k|$ when $1 \le k \le n$
and $0 \le a \le (n - k + 1)^{1/6}$:
$\mathbb{P}(|Y_k - \mathbb{E} Y_k| \ge 2^{3/2} a (n - k + 1)^{-3/2}) \le C e^{-\frac{3}{2} a^2}$. -/
theorem measureReal_abs_expMatchedCost_sub_ge_le :
    ∃ C > 0, ∀ (n k : ℕ) (a : ℝ), 1 ≤ k → k ≤ n → 0 ≤ a →
      a ≤ ((n - k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) →
      (expResampleMeasure n).real
        {ω | (2 : ℝ) ^ ((3 : ℝ) / 2) * a * ((n - k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) ≤
          |expMatchedCost k ω - expMean n k|} ≤
        C * Real.exp (-(3 / 2 : ℝ) * a ^ 2) := by
  obtain ⟨C₁, hC₁_pos, h_upper⟩ := measureReal_expMatchedCost_sub_ge_le
  obtain ⟨C₂, hC₂_pos, h_lower⟩ := measureReal_expMatchedCost_sub_le_le
  refine ⟨C₁ + C₂, add_pos hC₁_pos hC₂_pos, ?_⟩
  intro n k a hk1 hkn ha ha_le
  let b : ℝ := ((n - k : ℕ) : ℝ) + 1 / 2
  let M : ℝ := ((n - k + 1 : ℕ) : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr (by omega)
  have hhalf_le : (2⁻¹ : ℝ) * M ≤ b := by
    have hM_eq : M = ((n - k : ℕ) : ℝ) + 1 := by simp [M]
    have hnk_nonneg : 0 ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
    dsimp [b]; linarith
  have hb_rpow_le : b ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * M ^ (-(3 : ℝ) / 2) := by
    have h1 : b ^ (-(3 / 2 : ℝ)) ≤ ((2⁻¹ : ℝ) * M) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hhalf_le (by norm_num)
    have h2 : ((2⁻¹ : ℝ) * M) ^ (-(3 / 2 : ℝ)) =
        (2 : ℝ) ^ ((3 : ℝ) / 2) * M ^ (-(3 : ℝ) / 2) := by
      rw [Real.mul_rpow (by norm_num) hM_pos.le, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
      congr 2 <;> ring
    exact h1.trans_eq h2
  have ha_rpow_le : a * b ^ (-(3 / 2 : ℝ)) ≤
      (2 : ℝ) ^ ((3 : ℝ) / 2) * a * M ^ (-(3 : ℝ) / 2) := by
    calc a * b ^ (-(3 / 2 : ℝ))
        ≤ a * ((2 : ℝ) ^ ((3 : ℝ) / 2) * M ^ (-(3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hb_rpow_le ha
      _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * a * M ^ (-(3 : ℝ) / 2) := by ring
  have hsub : {ω : ExpResampleSample n | (2 : ℝ) ^ ((3 : ℝ) / 2) * a * M ^ (-(3 : ℝ) / 2) ≤
        |expMatchedCost k ω - expMean n k|} ⊆
      {ω : ExpResampleSample n | expMean n k + a * b ^ (-(3 / 2 : ℝ)) ≤ expMatchedCost k ω} ∪
        {ω : ExpResampleSample n | expMatchedCost k ω ≤ expMean n k - a * b ^ (-(3 / 2 : ℝ))} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    have habs : a * b ^ (-(3 / 2 : ℝ)) ≤ |expMatchedCost k ω - expMean n k| :=
      le_trans ha_rpow_le hω
    rcases le_abs.mp habs with hpos | hneg
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  calc (expResampleMeasure n).real
        {ω | (2 : ℝ) ^ ((3 : ℝ) / 2) * a * M ^ (-(3 : ℝ) / 2) ≤
          |expMatchedCost k ω - expMean n k|}
      ≤ (expResampleMeasure n).real
          ({ω | expMean n k + a * b ^ (-(3 / 2 : ℝ)) ≤ expMatchedCost k ω} ∪
            {ω | expMatchedCost k ω ≤ expMean n k - a * b ^ (-(3 / 2 : ℝ))}) :=
        measureReal_mono hsub
    _ ≤ (expResampleMeasure n).real
          {ω | expMean n k + a * b ^ (-(3 / 2 : ℝ)) ≤ expMatchedCost k ω} +
        (expResampleMeasure n).real
          {ω | expMatchedCost k ω ≤ expMean n k - a * b ^ (-(3 / 2 : ℝ))} :=
        measureReal_union_le _ _
    _ ≤ C₁ * Real.exp (-(3 / 2 : ℝ) * a ^ 2) + C₂ * Real.exp (-(3 / 2 : ℝ) * a ^ 2) :=
        add_le_add (h_upper n k a hk1 hkn ha ha_le) (h_lower n k a hk1 hkn ha ha_le)
    _ = (C₁ + C₂) * Real.exp (-(3 / 2 : ℝ) * a ^ 2) := by ring

/-! ### Section 4: High-Probability Bound on $\mathcal{A}_{n,k}^c$ and Counterexample -/

/-- Stretched-exponential tail bound for the complement of the concentration event
$\mathcal{A}_{n,k}$ when $1 \le \kappa$ and $1 \le k \le n - \kappa$:
$\mathbb{P}(\mathcal{A}_{n,k}^c) \le C \exp(-\frac{3}{2} \kappa^{2/7})$. -/
theorem measureReal_compl_concEvent_le :
    ∃ C > 0, ∀ (n κ k : ℕ), 1 ≤ κ → 1 ≤ k → k ≤ bulkCutoff n κ →
      (expResampleMeasure n).real (concEvent n κ k)ᶜ ≤
        C * Real.exp (-(3 / 2 : ℝ) * (κ : ℝ) ^ ((2 : ℝ) / 7)) := by
  obtain ⟨C₀, hC₀_pos, h_abs⟩ := measureReal_abs_expMatchedCost_sub_ge_le
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro n κ k hκ1 hk1 hk_bulk
  rw [bulkCutoff_def] at hk_bulk
  have hkn : k ≤ n := by omega
  let a : ℝ := (κ : ℝ) ^ ((1 : ℝ) / 7)
  have ha_nonneg : 0 ≤ a := by positivity
  have ha_sq : a ^ 2 = (κ : ℝ) ^ ((2 : ℝ) / 7) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg κ)]
    congr 1; norm_num
  have hrad_eq : ∀ j : ℕ, j ≤ n →
      concRadius n κ j =
        (2 : ℝ) ^ ((3 : ℝ) / 2) * a * ((n - j + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := fun j hjn ↦ by
    rw [concRadius_def, show (n : ℝ) - (j : ℝ) + 1 = ((n - j + 1 : ℕ) : ℝ) by
      rw [Nat.cast_add, Nat.cast_sub hjn, Nat.cast_one]]
    dsimp [a]; ring
  have ha_bound : ∀ j : ℕ, j ≤ k → a ≤ ((n - j + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6) := fun j hjk ↦ by
    have h1 : (κ : ℝ) ^ ((1 : ℝ) / 7) ≤ (κ : ℝ) ^ ((1 : ℝ) / 6) :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hκ1) (by norm_num)
    have hκ_le : (κ : ℝ) ≤ ((n - j + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    exact le_trans h1 (Real.rpow_le_rpow (Nat.cast_nonneg κ) hκ_le (by norm_num))
  by_cases hk2 : k = 1
  · subst hk2
    have hrad0_nonneg : 0 ≤ concRadius n κ 0 := by
      rw [concRadius_def]
      have : (0 : ℝ) ≤ (n : ℝ) - (0 : ℕ) + 1 := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        push_cast; linarith
      positivity
    have hsub : (concEvent n κ 1)ᶜ ⊆
        {ω | concRadius n κ 1 ≤ |expMatchedCost 1 ω - expMean n 1|} := fun ω hω ↦ by
      rw [Set.mem_compl_iff, mem_concEvent_iff] at hω
      push Not at hω
      by_cases h1 : |expMatchedCost 1 ω - expMean n 1| ≤ concRadius n κ 1
      · exfalso
        have h0 := hω h1
        simp only [Nat.sub_self, expMatchedCost_zero, expMean_zero, sub_self, abs_zero] at h0
        linarith
      · exact le_of_not_ge h1
    have h1 := h_abs n 1 a le_rfl hkn ha_nonneg (ha_bound 1 le_rfl)
    rw [← hrad_eq 1 hkn, ha_sq] at h1
    have hnonneg : 0 ≤ C₀ * Real.exp (-(3 / 2 : ℝ) * (κ : ℝ) ^ ((2 : ℝ) / 7)) := by positivity
    calc (expResampleMeasure n).real (concEvent n κ 1)ᶜ
        ≤ (expResampleMeasure n).real
            {ω | concRadius n κ 1 ≤ |expMatchedCost 1 ω - expMean n 1|} := measureReal_mono hsub
      _ ≤ C₀ * Real.exp (-(3 / 2 : ℝ) * (κ : ℝ) ^ ((2 : ℝ) / 7)) := h1
      _ ≤ 2 * C₀ * Real.exp (-(3 / 2 : ℝ) * (κ : ℝ) ^ ((2 : ℝ) / 7)) := by linarith
  · have hsub : (concEvent n κ k)ᶜ ⊆
        {ω | concRadius n κ k ≤ |expMatchedCost k ω - expMean n k|} ∪
          {ω | concRadius n κ (k - 1) ≤ |expMatchedCost (k - 1) ω - expMean n (k - 1)|} :=
      fun ω hω ↦ by
        rw [Set.mem_compl_iff, mem_concEvent_iff] at hω
        push Not at hω
        by_cases h1 : |expMatchedCost k ω - expMean n k| ≤ concRadius n κ k
        · exact Or.inr (hω h1).le
        · exact Or.inl (le_of_not_ge h1)
    have h1 := h_abs n k a hk1 hkn ha_nonneg (ha_bound k le_rfl)
    have h2 := h_abs n (k - 1) a (by omega) (by omega) ha_nonneg (ha_bound (k - 1) (by omega))
    rw [← hrad_eq k hkn, ha_sq] at h1
    rw [← hrad_eq (k - 1) (by omega), ha_sq] at h2
    calc (expResampleMeasure n).real (concEvent n κ k)ᶜ
        ≤ (expResampleMeasure n).real
            ({ω | concRadius n κ k ≤ |expMatchedCost k ω - expMean n k|} ∪
              {ω | concRadius n κ (k - 1) ≤
                |expMatchedCost (k - 1) ω - expMean n (k - 1)|}) := measureReal_mono hsub
      _ ≤ (expResampleMeasure n).real
            {ω | concRadius n κ k ≤ |expMatchedCost k ω - expMean n k|} +
          (expResampleMeasure n).real
            {ω | concRadius n κ (k - 1) ≤
              |expMatchedCost (k - 1) ω - expMean n (k - 1)|} := measureReal_union_le _ _
      _ ≤ C₀ * Real.exp (-(3 / 2 : ℝ) * (κ : ℝ) ^ ((2 : ℝ) / 7)) +
            C₀ * Real.exp (-(3 / 2 : ℝ) * (κ : ℝ) ^ ((2 : ℝ) / 7)) := add_le_add h1 h2
      _ = 2 * C₀ * Real.exp (-(3 / 2 : ℝ) * (κ : ℝ) ^ ((2 : ℝ) / 7)) := by ring

/-- Sharpness theorem showing that no universal constant $C > 0$ satisfies the two-sided
sub-Gaussian tail bound on $Y_k - \mathbb{E} Y_k$ when $a \le (n - k + 1)^{1/6}$ is replaced
by $0 \le a \le k^{1/6}$ (disproved at $k = n$ and $a = n^{1/6}$). -/
theorem not_exists_const_unreverted_lemma_3_2 :
    ¬ ∃ C > 0, ∀ (n k : ℕ) (a : ℝ), 1 ≤ k → k ≤ n → 0 ≤ a →
      a ≤ (k : ℝ) ^ ((1 : ℝ) / 6) →
      (expResampleMeasure n).real
        {ω | (2 : ℝ) ^ ((3 : ℝ) / 2) * a * ((n - k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) ≤
          |expMatchedCost k ω - expMean n k|} ≤
        C * Real.exp (-(3 / 2 : ℝ) * a ^ 2) := by
  rintro ⟨C, hC_pos, hC⟩
  let m : ℕ := Nat.ceil C + 6
  have hm1 : 1 ≤ m := by omega
  let n : ℕ := m ^ 6
  have hn1 : 1 ≤ n := one_le_pow₀ hm1
  have hm_ge_C : C + 6 ≤ (m : ℝ) := by
    calc C + 6 ≤ (Nat.ceil C : ℝ) + 6 := by linarith [Nat.le_ceil C]
      _ = (m : ℝ) := by simp [m]
  have hm_le_rpow : (m : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by
    have hn_cast : (n : ℝ) = (m : ℝ) ^ (6 : ℝ) := by
      rw [show (n : ℝ) = (m : ℝ) ^ (6 : ℕ) by simp [n], ← Real.rpow_natCast]
      norm_num
    rw [hn_cast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    norm_num
  have hub := hC n n (m : ℝ) hn1 le_rfl (Nat.cast_nonneg m) hm_le_rpow
  rw [Nat.sub_self, zero_add, Nat.cast_one, Real.one_rpow, mul_one] at hub
  let r : ℝ := Real.pi ^ 2 / 6 + (2 : ℝ) ^ ((3 : ℝ) / 2) * (m : ℝ)
  have hr_def : r = Real.pi ^ 2 / 6 + (2 : ℝ) ^ ((3 : ℝ) / 2) * (m : ℝ) := rfl
  have hr_nonneg : 0 ≤ r := by positivity
  have hlaw : HasLaw (expStep (n := n) n) (expMeasure 1) (expResampleMeasure n) := by
    simpa using hasLaw_expStep (n := n) (k := n) hn1 le_rfl
  have htail : (expResampleMeasure n).real {ω | r < expStep (n := n) n ω} = Real.exp (-r) := by
    have hmap : (expResampleMeasure n).real (expStep (n := n) n ⁻¹' Ioi r) =
        (expMeasure 1).real (Ioi r) := by
      rw [← map_measureReal_apply (measurable_expStep n) measurableSet_Ioi, hlaw.map_eq]
    simpa [Set.preimage, hr_nonneg] using
      hmap.trans (TauCeti.Probability.measureReal_Ioi_expMeasure one_pos r)
  have hae_sub :
      ({ω | r < expStep (n := n) n ω} : Set (ExpResampleSample n)) ≤ᵐ[expResampleMeasure n]
        {ω | (2 : ℝ) ^ ((3 : ℝ) / 2) * (m : ℝ) ≤ |expMatchedCost n ω - expMean n n|} := by
    have hall : ∀ᵐ ω ∂expResampleMeasure n, ∀ i ∈ Finset.Icc 1 n, 0 ≤ expStep (n := n) i ω :=
      (ae_all_iff.mpr fun i ↦ ae_nonneg_expStep (n := n) i).mono fun ω hω i _ ↦ hω i
    filter_upwards [hall] with ω hω hr_lt
    have hstep_le : expStep (n := n) n ω ≤ expMatchedCost n ω := by
      rw [expMatchedCost_def]
      exact Finset.single_le_sum hω (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩)
    have hmean_le : expMean n n ≤ Real.pi ^ 2 / 6 := expMean_le_pi_sq_div_six n n
    have hdiff : (2 : ℝ) ^ ((3 : ℝ) / 2) * (m : ℝ) ≤ expMatchedCost n ω - expMean n n := by
      linarith [hr_def]
    exact le_trans hdiff (le_abs_self _)
  have hle_meas : Real.exp (-r) ≤
      (expResampleMeasure n).real
        {ω | (2 : ℝ) ^ ((3 : ℝ) / 2) * (m : ℝ) ≤ |expMatchedCost n ω - expMean n n|} := by
    rw [← htail]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
  have hexp_le_C : Real.exp ((3 / 2 : ℝ) * (m : ℝ) ^ 2 - r) ≤ C := by
    have hmul := mul_le_mul_of_nonneg_right (le_trans hle_meas hub)
      (Real.exp_nonneg ((3 / 2 : ℝ) * (m : ℝ) ^ 2))
    have hlhs : Real.exp (-r) * Real.exp ((3 / 2 : ℝ) * (m : ℝ) ^ 2) =
        Real.exp ((3 / 2 : ℝ) * (m : ℝ) ^ 2 - r) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrhs : C * Real.exp (-(3 / 2 : ℝ) * (m : ℝ) ^ 2) *
        Real.exp ((3 / 2 : ℝ) * (m : ℝ) ^ 2) = C := by
      rw [mul_assoc, ← Real.exp_add,
        show -(3 / 2 : ℝ) * (m : ℝ) ^ 2 + (3 / 2 : ℝ) * (m : ℝ) ^ 2 = 0 by ring,
        Real.exp_zero, mul_one]
    linarith
  have h2_le_3 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
    have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((3 : ℝ) / 2)]
  have hpi_le : Real.pi ^ 2 / 6 ≤ 3 := by
    nlinarith [Real.pi_le_four, Real.pi_pos.le]
  have hr_le : r ≤ 3 + 3 * (m : ℝ) := by
    nlinarith [hr_def, Nat.cast_nonneg (α := ℝ) m]
  have harg_gt : C < (3 / 2 : ℝ) * (m : ℝ) ^ 2 - r := by nlinarith
  linarith [Real.add_one_le_exp ((3 / 2 : ℝ) * (m : ℝ) ^ 2 - r)]

end Papers.arxiv_2510_22701
