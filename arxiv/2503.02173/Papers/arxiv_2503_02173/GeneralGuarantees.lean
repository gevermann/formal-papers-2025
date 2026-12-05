module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Benjamin Boucher, "From
   Data to Uncertainty Sets: a Machine Learning Approach", arXiv:2503.02173 (v1),
   https://arxiv.org/abs/2503.02173. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Quantile
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# General Out-of-Sample Probabilistic Guarantees via Order Statistics

This module formalizes Section 3.1 (`\label{general_guarantees}`, Theorem 3.1) of Dimitris Bertsimas
and Benjamin Boucher, *From Data to Uncertainty Sets: a Machine Learning Approach*.

## Main Results

- `Papers.arxiv_2503_02173.binomialSurvivalTail`: the lower binomial tail
  $\sum_{j=0}^{k} \binom{N}{j} p^j (1 - p)^{N - j}$, giving the probability that a
  $\mathrm{Bin}(N, p)$ random variable takes at most $k$ successes.
- `Papers.arxiv_2503_02173.antitoneOn_binomialSurvivalTail`: antitonicity of
  `binomialSurvivalTail N k` on $[0, 1]$ for $k < N$, established via its nonpositive derivative.
- `Papers.arxiv_2503_02173.integral_choose_mul_pow_mul_one_sub_pow` and
  `Papers.arxiv_2503_02173.integral_binomialSurvivalTail`: Beta-binomial identities
  $\int_0^1 \binom{N}{j} t^j (1 - t)^{N - j}\,dt = \frac{1}{N + 1}$ and
  $\int_0^1 \sum_{j=0}^k \binom{N}{j} t^j (1 - t)^{N - j}\,dt = \frac{k + 1}{N + 1}$.
- `Papers.arxiv_2503_02173.prob_le_orderStatistic_eq_binomialSurvivalTail`: exact order-statistic
  tail identity $\mathbb{P}(a \le Z_{(i)}) = \sum_{j=0}^{i-1} \binom{N}{j} p^j (1 - p)^{N - j}$
  for i.i.d. real-valued samples with $p = \mathbb{P}(Z < a)$.
- `general_violation_guarantee`: Theorem 3.1, showing $\mathbb{P}(Z > Z_{(i)}) \le 1 -
  \frac{i}{N + 1}$ for any
  independent test loss $Z$ with the same distribution as the i.i.d. calibration losses
  $Z_1, \dots, Z_N$.
- `Papers.arxiv_2503_02173.calibrated_uncertaintySet_violation_guarantee`: the calibrated robust
  optimization corollary for loss-based uncertainty sets $\mathcal{U}(X) = \{y \mid \ell(y, f(X))
  \le Z_{(i)}\}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2503_02173

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Interval

/-- The lower binomial tail $\sum_{j=0}^k \binom{N}{j} p^j (1 - p)^{N - j}$, equal to the
probability that a $\mathrm{Bin}(N, p)$ random variable has at most $k$ successes. -/
@[expose] def binomialSurvivalTail (N k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j)

/-- Unapplied definitional equation for `binomialSurvivalTail`. -/
theorem binomialSurvivalTail_def (N k : ℕ) :
    binomialSurvivalTail N k = fun p ↦
      ∑ j ∈ Finset.range (k + 1), (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j) :=
  rfl

/-- Applied definitional equation for `binomialSurvivalTail`. -/
@[simp]
theorem binomialSurvivalTail_apply (N k : ℕ) (p : ℝ) :
    binomialSurvivalTail N k p =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j) :=
  rfl

/-- `binomialSurvivalTail N k` is continuous everywhere on `ℝ`. -/
theorem continuous_binomialSurvivalTail (N k : ℕ) : Continuous (binomialSurvivalTail N k) := by
  rw [binomialSurvivalTail_def]
  fun_prop

private theorem hasDerivAt_binomial_term (N j : ℕ) (p : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (Nat.choose N j : ℝ) * x ^ j * (1 - x) ^ (N - j))
      ((Nat.choose N j : ℝ) *
        ((j : ℝ) * p ^ (j - 1) * (1 - p) ^ (N - j) -
          (N - j : ℕ) * p ^ j * (1 - p) ^ (N - j - 1))) p := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (Nat.choose N j : ℝ) * x ^ j)
      ((Nat.choose N j : ℝ) * ((j : ℝ) * p ^ (j - 1))) p := by
    simpa [mul_assoc] using (hasDerivAt_pow j p).const_mul (Nat.choose N j : ℝ)
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p := by
    simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (N - j))
      (((N - j : ℕ) : ℝ) * (1 - p) ^ (N - j - 1) * (-1)) p :=
    (hasDerivAt_pow (N - j) (1 - p)).comp p hsub
  convert h1.mul h2 using 1
  ring

private lemma choose_mul_self_eq (N j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    (j * Nat.choose N j : ℝ) = (N : ℝ) * (Nat.choose (N - 1) (j - 1) : ℝ) := by
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hnat : (j' + 1) * Nat.choose (N' + 1) (j' + 1) = (N' + 1) * Nat.choose N' j' := by
    linarith [Nat.add_one_mul_choose_eq N' j']
  exact_mod_cast hnat

private lemma choose_mul_sub_eq (N j : ℕ) (hjN : j < N) :
    ((N - j : ℕ) : ℝ) * (Nat.choose N j : ℝ) = (N : ℝ) * (Nat.choose (N - 1) j : ℝ) := by
  obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hnat : (N' + 1 - j) * Nat.choose (N' + 1) j = (N' + 1) * Nat.choose N' j := by
    have h1 := Nat.add_one_mul_choose_eq N' (N' - j)
    have hsub : N' + 1 - j = N' - j + 1 := by omega
    have hsym1 : Nat.choose (N' + 1) (N' - j + 1) = Nat.choose (N' + 1) j := by
      rw [← Nat.choose_symm (by omega : j ≤ N' + 1)]
      congr 1
      omega
    have hsym2 : Nat.choose N' (N' - j) = Nat.choose N' j :=
      Nat.choose_symm (by omega : j ≤ N')
    rw [hsym1, hsym2] at h1
    rw [hsub]
    linarith
  exact_mod_cast hnat

private lemma sum_telescoping_sub (a : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), ((if j = 0 then 0 else a (j - 1)) - a j) = -a m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring

private theorem hasDerivAt_binomialSurvivalTail {N k : ℕ} (hk : k < N) (p : ℝ) :
    HasDerivAt (binomialSurvivalTail N k)
      (-(N : ℝ) * (Nat.choose (N - 1) k : ℝ) * p ^ k * (1 - p) ^ (N - 1 - k)) p := by
  let a : ℕ → ℝ := fun m ↦
    (N : ℝ) * (Nat.choose (N - 1) m : ℝ) * p ^ m * (1 - p) ^ (N - 1 - m)
  have hsum : HasDerivAt (binomialSurvivalTail N k)
      (∑ j ∈ Finset.range (k + 1),
        (Nat.choose N j : ℝ) *
          ((j : ℝ) * p ^ (j - 1) * (1 - p) ^ (N - j) -
            (N - j : ℕ) * p ^ j * (1 - p) ^ (N - j - 1))) p := by
    rw [binomialSurvivalTail_def]
    exact HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_binomial_term N j p
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (Nat.choose N j : ℝ) *
        ((j : ℝ) * p ^ (j - 1) * (1 - p) ^ (N - j) -
          (N - j : ℕ) * p ^ j * (1 - p) ^ (N - j - 1)) =
      (if j = 0 then 0 else a (j - 1)) - a j := by
    intro j hj
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjN : j < N := lt_of_le_of_lt hj_le hk
    have hright : (Nat.choose N j : ℝ) * ((N - j : ℕ) * p ^ j * (1 - p) ^ (N - j - 1)) = a j := by
      have hch := choose_mul_sub_eq N j hjN
      have hexp : N - j - 1 = N - 1 - j := by omega
      dsimp [a]
      rw [hexp]
      calc
        (Nat.choose N j : ℝ) * ((N - j : ℕ) * p ^ j * (1 - p) ^ (N - 1 - j))
            = (((N - j : ℕ) : ℝ) * (Nat.choose N j : ℝ)) * p ^ j * (1 - p) ^ (N - 1 - j) := by
              ring
        _ = (N : ℝ) * (Nat.choose (N - 1) j : ℝ) * p ^ j * (1 - p) ^ (N - 1 - j) := by
              rw [hch]
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simp only [Nat.cast_zero, zero_mul, ↓reduceIte]
      linarith [hright]
    · have hleft :
          (Nat.choose N j : ℝ) * ((j : ℝ) * p ^ (j - 1) * (1 - p) ^ (N - j)) = a (j - 1) := by
        have hch := choose_mul_self_eq N j hj_pos (le_of_lt hjN)
        have hexp : N - j = N - 1 - (j - 1) := by omega
        dsimp [a]
        rw [hexp]
        calc
          (Nat.choose N j : ℝ) * ((j : ℝ) * p ^ (j - 1) * (1 - p) ^ (N - 1 - (j - 1)))
              = ((j : ℝ) * (Nat.choose N j : ℝ)) * p ^ (j - 1) *
                  (1 - p) ^ (N - 1 - (j - 1)) := by ring
          _ = (N : ℝ) * (Nat.choose (N - 1) (j - 1) : ℝ) * p ^ (j - 1) *
                (1 - p) ^ (N - 1 - (j - 1)) := by rw [hch]
      simp only [Nat.ne_of_gt hj_pos, ↓reduceIte]
      linarith [hleft, hright]
  convert hsum using 1
  rw [Finset.sum_congr rfl hterm, sum_telescoping_sub]
  dsimp [a]
  ring

/-- For $k < N$, `binomialSurvivalTail N k` is antitone on $[0, 1]$. -/
theorem antitoneOn_binomialSurvivalTail {N k : ℕ} (hk : k < N) :
    AntitoneOn (binomialSurvivalTail N k) (Set.Icc 0 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (continuous_binomialSurvivalTail N k).continuousOn
    (fun p _ ↦ (hasDerivAt_binomialSurvivalTail hk p).differentiableAt.differentiableWithinAt) ?_
  intro p hp
  rw [interior_Icc] at hp
  rw [(hasDerivAt_binomialSurvivalTail hk p).deriv]
  have hp0 : 0 ≤ p := le_of_lt hp.1
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr (le_of_lt hp.2)
  have hprod : 0 ≤ (N : ℝ) * (Nat.choose (N - 1) k : ℝ) * p ^ k * (1 - p) ^ (N - 1 - k) := by
    positivity
  linarith

private lemma integral_pow_mul_one_sub_pow (m : ℕ) :
    ∀ j : ℕ, ∫ t in (0 : ℝ)..1, t ^ j * (1 - t) ^ m =
      ((j.factorial * m.factorial : ℕ) : ℝ) / (((j + m + 1).factorial : ℕ) : ℝ) := by
  induction m with
  | zero =>
    intro j
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, add_zero]
    rw [one_pow, zero_pow (Nat.succ_ne_zero j), sub_zero, Nat.factorial_succ]
    push_cast
    have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hj1_ne : ((j : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  | succ m ih =>
    intro j
    let u : ℝ → ℝ := fun t ↦ (1 - t) ^ (m + 1)
    let u' : ℝ → ℝ := fun t ↦ -(((m + 1 : ℕ) : ℝ) * (1 - t) ^ m)
    let v : ℝ → ℝ := fun t ↦ t ^ (j + 1) / ((j + 1 : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun t ↦ t ^ j
    have hu : ∀ t ∈ ([[(0 : ℝ), 1]]), HasDerivAt u (u' t) t := by
      intro t _
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hc : HasDerivAt u (((m + 1 : ℕ) : ℝ) * (1 - t) ^ (m + 1 - 1) * (-1)) t :=
        HasDerivAt.comp (h₂ := fun x : ℝ ↦ x ^ (m + 1)) (h := fun x : ℝ ↦ 1 - x) t
          (hasDerivAt_pow (m + 1) (1 - t)) hsub
      refine hc.congr_deriv ?_
      dsimp [u']
      ring
    have hv : ∀ t ∈ ([[(0 : ℝ), 1]]), HasDerivAt v (v' t) t := by
      intro t _
      have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      convert (hasDerivAt_pow (j + 1) t).div_const ((j + 1 : ℕ) : ℝ) using 1
      change t ^ j = _
      rw [Nat.add_sub_cancel]
      field_simp
    have hu'_int : IntervalIntegrable u' volume 0 1 := by
      have hcont : Continuous u' := by dsimp [u']; fun_prop
      exact hcont.intervalIntegrable 0 1
    have hv'_int : IntervalIntegrable v' volume 0 1 := by
      have hcont : Continuous v' := by dsimp [v']; fun_prop
      exact hcont.intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hcomm :
        (∫ t in (0 : ℝ)..1, t ^ j * (1 - t) ^ (m + 1)) =
          ∫ t in (0 : ℝ)..1, u t * v' t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [u, v']
      ring
    rw [hcomm, hibp]
    have hbnd : u 1 * v 1 - u 0 * v 0 = 0 := by
      dsimp [u, v]
      simp
    rw [hbnd, zero_sub]
    have hrhs :
        (∫ t in (0 : ℝ)..1, u' t * v t) =
          -((((m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) *
            ∫ t in (0 : ℝ)..1, t ^ (j + 1) * (1 - t) ^ m) := by
      rw [← neg_eq_iff_eq_neg, ← intervalIntegral.integral_neg,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      change -(-(((m + 1 : ℕ) : ℝ) * (1 - t) ^ m) * (t ^ (j + 1) / ((j + 1 : ℕ) : ℝ))) =
        (((m + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) * (t ^ (j + 1) * (1 - t) ^ m)
      ring
    rw [hrhs, neg_neg, ih (j + 1)]
    have hfac1 : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac2 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hidx : j + 1 + m + 1 = j + (m + 1) + 1 := by omega
    rw [hidx]
    push_cast
    rw [hfac1, hfac2]
    push_cast
    have hj1_ne : ((j : ℝ) + 1) ≠ 0 := by positivity
    have hden_ne : (((j + (m + 1) + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp

/-- Beta-binomial integral identity: for every $j \le N$,
$$\int_0^1 \binom{N}{j} t^j (1 - t)^{N - j}\,dt = \frac{1}{N + 1}.$$ -/
theorem integral_choose_mul_pow_mul_one_sub_pow {N j : ℕ} (hj : j ≤ N) :
    ∫ t in (0 : ℝ)..1, (Nat.choose N j : ℝ) * t ^ j * (1 - t) ^ (N - j) =
      1 / ((N : ℝ) + 1) := by
  have hmul :
      (∫ t in (0 : ℝ)..1, (Nat.choose N j : ℝ) * t ^ j * (1 - t) ^ (N - j)) =
        (Nat.choose N j : ℝ) * ∫ t in (0 : ℝ)..1, t ^ j * (1 - t) ^ (N - j) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [hmul, integral_pow_mul_one_sub_pow (N - j) j]
  have hsum : j + (N - j) + 1 = N + 1 := by omega
  rw [hsum]
  have hchoose :
      (Nat.choose N j : ℝ) * ((j.factorial * (N - j).factorial : ℕ) : ℝ) =
        (N.factorial : ℝ) := by
    have hnat : Nat.choose N j * (j.factorial * (N - j).factorial) = N.factorial := by
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hj
    exact_mod_cast hnat
  have hfacN : ((N + 1).factorial : ℝ) = ((N : ℝ) + 1) * (N.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [← mul_div_assoc, hchoose, hfacN]
  have hN_fac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hN1_ne : ((N : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private lemma intervalIntegral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ t in (0 : ℝ)..1, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_int : IntervalIntegrable (f a) volume 0 1 :=
      (hf a (Finset.mem_insert_self a s)).intervalIntegrable 0 1
    have hs_cont : Continuous (fun t : ℝ ↦ ∑ i ∈ s, f i t) := by
      have := fun i (hi : i ∈ s) ↦ hf i (Finset.mem_insert_of_mem hi)
      fun_prop
    rw [intervalIntegral.integral_add ha_int (hs_cont.intervalIntegrable 0 1),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Integrating the lower binomial tail over $[0, 1]$ yields $\frac{k + 1}{N + 1}$ for $k < N$. -/
theorem integral_binomialSurvivalTail {N k : ℕ} (hk : k < N) :
    ∫ t in (0 : ℝ)..1, binomialSurvivalTail N k t = ((k : ℝ) + 1) / ((N : ℝ) + 1) := by
  rw [binomialSurvivalTail_def]
  rw [intervalIntegral_finset_sum_real (Finset.range (k + 1))
    (fun j t ↦ (Nat.choose N j : ℝ) * t ^ j * (1 - t) ^ (N - j))
    (fun j _ ↦ by fun_prop)]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (∫ t in (0 : ℝ)..1, (Nat.choose N j : ℝ) * t ^ j * (1 - t) ^ (N - j)) =
        1 / ((N : ℝ) + 1) := by
    intro j hj
    have hjN : j ≤ N := by
      have := Finset.mem_range.mp hj
      omega
    exact integral_choose_mul_pow_mul_one_sub_pow hjN
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- Order-statistic tail formula for i.i.d. real-valued random variables: for
$k \in \mathrm{Fin}\,N$ (representing the $(k + 1)$-th order statistic $Z_{(k+1)}$) and
$a \in \mathbb{R}$,
$$\mathbb{P}(a \le Z_{(k+1)}) = \sum_{j=0}^{k} \binom{N}{j} p^j (1 - p)^{N - j},
\qquad p = \mathbb{P}(Z < a).$$ -/
theorem prob_le_orderStatistic_eq_binomialSurvivalTail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {Z : Fin N → Ω → ℝ}
    (hZ_indep : iIndepFun Z P) (hZ_meas : ∀ i, Measurable (Z i))
    {μ : Measure ℝ} (hZ_map : ∀ i, P.map (Z i) = μ)
    (k : Fin N) (a : ℝ) :
    P.real {ω | a ≤ TauCeti.orderStatistic k (fun i ↦ Z i ω)} =
      binomialSurvivalTail N k.val (μ.real (Set.Iio a)) := by
  classical
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [← hZ_map k]
    exact (Measure.isProbabilityMeasure_map_iff (hZ_meas k).aemeasurable).mpr inferInstance
  let S : Ω → Finset (Fin N) := fun ω ↦ Finset.univ.filter fun i ↦ Z i ω < a
  let E : Finset (Fin N) → Set Ω := fun s ↦ {ω | S ω = s}
  let K : Finset (Finset (Fin N)) := Finset.univ.filter fun s : Finset (Fin N) ↦ s.card ≤ k.val
  have hset :
      {ω | a ≤ TauCeti.orderStatistic k (fun i ↦ Z i ω)} = ⋃ s ∈ K, E s := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, K, E, S, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rw [← not_lt, TauCeti.orderStatistic_lt_iff, not_lt]
    exact ⟨fun h ↦ ⟨S ω, h, rfl⟩, fun ⟨s, hs, hEq⟩ ↦ hEq ▸ hs⟩
  have hE_eq : ∀ s : Finset (Fin N),
      E s = ⋂ i : Fin N, Z i ⁻¹' (if i ∈ s then Set.Iio a else Set.Ici a) := by
    intro s
    ext ω
    simp only [E, S, Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro h i
      by_cases hi : i ∈ s
      · simp [hi, (h i).mpr hi]
      · simp [hi, not_lt.mp fun hlt ↦ hi ((h i).mp hlt)]
    · intro h i
      constructor
      · intro hlt
        by_contra hi
        have hmem := h i
        simp only [hi, ↓reduceIte, Set.mem_Ici] at hmem
        exact not_le_of_gt hlt hmem
      · intro hi
        have hmem := h i
        simp only [hi, ↓reduceIte, Set.mem_Iio] at hmem
        exact hmem
  have hE_meas : ∀ s : Finset (Fin N), MeasurableSet (E s) := by
    intro s
    rw [hE_eq s]
    refine MeasurableSet.iInter fun i ↦ hZ_meas i ?_
    split_ifs <;> [exact measurableSet_Iio; exact measurableSet_Ici]
  have hE_disj : Set.PairwiseDisjoint (↑K : Set (Finset (Fin N))) E := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  have hE_prob : ∀ s : Finset (Fin N),
      P.real (E s) =
        (μ.real (Set.Iio a)) ^ s.card * (1 - μ.real (Set.Iio a)) ^ (N - s.card) := by
    intro s
    let A : Fin N → Set ℝ := fun i ↦ if i ∈ s then Set.Iio a else Set.Ici a
    have hA_meas : ∀ i, MeasurableSet (A i) := by
      intro i
      dsimp [A]
      split_ifs <;> [exact measurableSet_Iio; exact measurableSet_Ici]
    have hprod_meas : P (E s) = ∏ i : Fin N, P (Z i ⁻¹' A i) := by
      rw [hE_eq s]
      have hi := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hZ_indep Finset.univ
        (fun i _ ↦ hA_meas i)
      simpa only [Finset.mem_univ, Set.iInter_true] using hi
    have hprod_real : P.real (E s) = ∏ i : Fin N, P.real (Z i ⁻¹' A i) := by
      rw [Measure.real, hprod_meas, ENNReal.toReal_prod]
      rfl
    have hfactor : ∀ i : Fin N,
        P.real (Z i ⁻¹' A i) =
          if i ∈ s then μ.real (Set.Iio a) else 1 - μ.real (Set.Iio a) := by
      intro i
      rw [Measure.real, ← Measure.map_apply (hZ_meas i) (hA_meas i), hZ_map i]
      dsimp [A]
      split_ifs with hi
      · rfl
      · have hcompl : Set.Ici a = (Set.Iio a)ᶜ := Set.compl_Iio.symm
        rw [hcompl, ← Measure.real, probReal_compl_eq_one_sub measurableSet_Iio]
    rw [hprod_real]
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hcard1 : (Finset.univ.filter fun i : Fin N ↦ i ∈ s).card = s.card := by
      congr 1
      ext i
      simp
    have hcard2 : (Finset.univ.filter fun i : Fin N ↦ i ∉ s).card = N - s.card := by
      have hcompl : (Finset.univ.filter fun i : Fin N ↦ i ∉ s) = Finset.univ \ s := by
        ext i
        simp
      rw [hcompl, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
      simp
    rw [hcard1, hcard2]
  rw [hset, measureReal_biUnion_finset hE_disj (fun s _ ↦ hE_meas s)]
  simp_rw [hE_prob]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := K) (t := Finset.range (k.val + 1)) (g := Finset.card)
    (fun s hs ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2))
    (fun s ↦ (μ.real (Set.Iio a)) ^ s.card * (1 - μ.real (Set.Iio a)) ^ (N - s.card))
  rw [← hfib, binomialSurvivalTail_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfilter :
      (K.filter fun s : Finset (Fin N) ↦ s.card = j) =
        (Finset.univ : Finset (Fin N)).powersetCard j := by
    ext s
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun ⟨_, hcard⟩ ↦ hcard, fun hcard ↦ ⟨hcard ▸ hj_le, hcard⟩⟩
  rw [hfilter]
  have hconst :
      (∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
        (μ.real (Set.Iio a)) ^ s.card * (1 - μ.real (Set.Iio a)) ^ (N - s.card)) =
      ∑ _s ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
        (μ.real (Set.Iio a)) ^ j * (1 - μ.real (Set.Iio a)) ^ (N - j) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [(Finset.mem_powersetCard.mp hs).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc]

private lemma indepFun_head_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {Z_new : Ω → ℝ} {Z : Fin N → Ω → ℝ}
    (h_indep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Z_new Z) P)
    (hZ_meas : ∀ i, Measurable (Z i)) :
    IndepFun Z_new (fun ω (i : Fin N) ↦ Z i ω) P := by
  let Z_vec : Ω → Fin N → ℝ := fun ω i ↦ Z i ω
  have hZ_vec_meas : Measurable Z_vec := Measurable.of_eval fun i ↦ hZ_meas i
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  by_cases hp : P (Z_new ⁻¹' s) = 0
  · have hzero : P (Z_new ⁻¹' s ∩ Z_vec ⁻¹' t) = 0 :=
      measure_mono_null Set.inter_subset_left hp
    rw [hzero, hp, zero_mul]
  · let μ₀ : Measure (Fin N → ℝ) := (P (Z_new ⁻¹' s))⁻¹ • (P.restrict (Z_new ⁻¹' s)).map Z_vec
    have hμ₀_prob : IsProbabilityMeasure μ₀ := by
      refine ⟨?_⟩
      dsimp [μ₀]
      rw [smul_apply, smul_eq_mul, Measure.map_apply hZ_vec_meas MeasurableSet.univ,
        Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact ENNReal.inv_mul_cancel hp (measure_ne_top P _)
    have hZ_sub : iIndepFun Z P := by
      simpa [Function.comp_def] using h_indep.precomp (Fin.succ_injective N)
    have hpi_eq : Measure.pi (fun i ↦ P.map (Z i)) = μ₀ := by
      refine Measure.pi_eq fun B hB ↦ ?_
      have hleft : μ₀ (Set.univ.pi B) =
          (P (Z_new ⁻¹' s))⁻¹ *
            P (⋂ j : Fin (N + 1),
              (Fin.cons (α := fun _ ↦ Ω → ℝ) Z_new Z) j ⁻¹'
                (Fin.cons (α := fun _ ↦ Set ℝ) s B j)) := by
        dsimp [μ₀, Z_vec]
        rw [smul_apply, smul_eq_mul,
          Measure.map_apply hZ_vec_meas (MeasurableSet.univ_pi hB),
          Measure.restrict_apply (hZ_vec_meas (MeasurableSet.univ_pi hB))]
        congr 2
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
          forall_true_left, Set.mem_iInter]
        refine ⟨fun ⟨h2, h1⟩ j ↦ Fin.cases h1 h2 j, fun h ↦ ⟨fun i ↦ h i.succ, h 0⟩⟩
      have hind := iIndepFun_iff_measure_inter_preimage_eq_mul.mp h_indep Finset.univ
        (sets := Fin.cons (α := fun _ ↦ Set ℝ) s B) (fun j _ ↦ Fin.cases hs hB j)
      simp only [Finset.mem_univ, Set.iInter_true, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ] at hind
      rw [hleft, hind, ← mul_assoc, ENNReal.inv_mul_cancel hp (measure_ne_top P _), one_mul]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Measure.map_apply (hZ_meas i) (hB i)]
    have hmap_eq : μ₀ = P.map Z_vec :=
      hpi_eq.symm.trans (hZ_sub.map_fun_eq_pi_map fun i ↦ (hZ_meas i).aemeasurable).symm
    have h_apply := congrArg (fun m : Measure (Fin N → ℝ) ↦ P (Z_new ⁻¹' s) * m t) hmap_eq
    dsimp [μ₀] at h_apply
    rw [smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hp (measure_ne_top P _), one_mul,
      Measure.map_apply hZ_vec_meas ht, Measure.restrict_apply (hZ_vec_meas ht),
      Measure.map_apply hZ_vec_meas ht, Set.inter_comm] at h_apply
    exact h_apply

private lemma probReal_le_eq_integral_cdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z_new T : Ω → ℝ} (h_indep : IndepFun Z_new T P)
    (hZ_new_meas : Measurable Z_new) (hT_meas : Measurable T)
    {μ : Measure ℝ} (hZ_new_map : P.map Z_new = μ) :
    P.real {ω | Z_new ω ≤ T ω} = ∫ ω, cdf μ (T ω) ∂P := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  have hjoint : P.map (fun ω ↦ (Z_new ω, T ω)) = μ.prod (P.map T) := by
    rw [← hZ_new_map]
    exact (indepFun_iff_map_prod_eq_prod_map_map hZ_new_meas.aemeasurable
      hT_meas.aemeasurable).mp h_indep
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [← hZ_new_map]
    exact (Measure.isProbabilityMeasure_map_iff hZ_new_meas.aemeasurable).mpr inferInstance
  have hT_prob : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).mpr inferInstance
  have hpre : {ω | Z_new ω ≤ T ω} = (fun ω ↦ (Z_new ω, T ω)) ⁻¹' S := rfl
  have h1 : P {ω | Z_new ω ≤ T ω} = ∫⁻ y, ENNReal.ofReal (cdf μ y) ∂(P.map T) := by
    rw [hpre, ← Measure.map_apply (hZ_new_meas.prodMk hT_meas) hS_meas, hjoint,
      Measure.prod_apply_symm hS_meas]
    refine lintegral_congr fun y ↦ ?_
    have hmk : (fun x : ℝ ↦ (x, y)) ⁻¹' S = Set.Iic y := by
      ext x
      simp [S]
    rw [hmk, ofReal_cdf]
  have hint_cdf : Integrable (fun y : ℝ ↦ cdf μ y) (P.map T) :=
    Integrable.of_bound (monotone_cdf μ).measurable.aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg μ y)]
        exact cdf_le_one μ y)
  have h2 : ∫⁻ y, ENNReal.ofReal (cdf μ y) ∂(P.map T) =
      ENNReal.ofReal (∫ y, cdf μ y ∂(P.map T)) :=
    (ofReal_integral_eq_lintegral_ofReal hint_cdf
      (Eventually.of_forall fun y ↦ cdf_nonneg μ y)).symm
  rw [Measure.real, h1, h2, ENNReal.toReal_ofReal
    (integral_nonneg fun y ↦ cdf_nonneg μ y),
    integral_map hT_meas.aemeasurable (monotone_cdf μ).measurable.aestronglyMeasurable]

private lemma integral_eq_setIntegral_Ioo_probReal_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf_meas : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1) :
    ∫ ω, f ω ∂P = ∫ t in Set.Ioo (0 : ℝ) 1, P.real {ω | t < f ω} := by
  have h1 : ∫ ω, f ω ∂P = (∫⁻ ω, ENNReal.ofReal (f ω) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hf_meas.aestronglyMeasurable
  have h2 : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P = ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < f ω} :=
    lintegral_eq_lintegral_meas_lt P (Eventually.of_forall hf0) hf_meas.aemeasurable
  have h3 : ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < f ω} =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, P {ω | t < f ω} := by
    rw [← lintegral_indicator measurableSet_Ioi,
      ← lintegral_add_compl _ (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))]
    have hcompl :
        ∫⁻ t in (Set.Ioo (0 : ℝ) 1)ᶜ,
          (Set.Ioi (0 : ℝ)).indicator (fun t ↦ P {ω | t < f ω}) t = 0 := by
      refine setLIntegral_eq_zero measurableSet_Ioo.compl fun t ht ↦ ?_
      by_cases ht0 : 0 < t
      · have ht1 : 1 ≤ t := by
          simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt] at ht
          exact ht ht0
        have hemp : {ω | t < f ω} = ∅ := by
          ext ω
          simp [not_lt.mpr ((hf1 ω).trans ht1)]
        simp [ht0, hemp]
      · simp [ht0]
    rw [hcompl, add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp [ht.1]
  have hmeas_g : Measurable (fun t : ℝ ↦ P.real {ω | t < f ω}) := by
    have hanti : Antitone (fun t : ℝ ↦ P.real {ω | t < f ω}) := by
      intro s t hst
      exact measureReal_mono (fun ω hω ↦ lt_of_le_of_lt hst hω)
    exact hanti.measurable
  have hint_g : IntegrableOn (fun t : ℝ ↦ P.real {ω | t < f ω}) (Set.Ioo 0 1) := by
    refine Integrable.of_bound hmeas_g.aestronglyMeasurable 1 (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have h4 : ∫⁻ t in Set.Ioo (0 : ℝ) 1, P {ω | t < f ω} =
      ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1, P.real {ω | t < f ω}) := by
    have hcongr : ∫⁻ t in Set.Ioo (0 : ℝ) 1, P {ω | t < f ω} =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (P.real {ω | t < f ω}) :=
      setLIntegral_congr_fun measurableSet_Ioo
        fun t _ ↦ (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_g
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)]
  rw [h1, h2, h3, h4, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ measureReal_nonneg)]

/-- **Theorem 3.1** (`\label{general_guarantees}`, Bertsimas & Boucher):
Let $Z_1, \dots, Z_N$ be independent, identically distributed real-valued random variables and let
$Z_{\mathrm{new}}$ be an independent copy with the same distribution. For any
$k \in \mathrm{Fin}\,N$ (indexing the $(k + 1)$-th order statistic $Z_{(k+1)}$),
$$\mathbb{P}\!\left(Z_{\mathrm{new}} > Z_{(k+1)}\right) \le 1 - \frac{k + 1}{N + 1}.$$ -/
theorem general_violation_guarantee
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {Z : Fin N → Ω → ℝ} {Z_new : Ω → ℝ}
    (h_indep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Z_new Z) P)
    (hZ_new_meas : Measurable Z_new) (hZ_meas : ∀ i, Measurable (Z i))
    {μ : Measure ℝ} (hZ_new_map : P.map Z_new = μ) (hZ_map : ∀ i, P.map (Z i) = μ)
    (k : Fin N) :
    P.real {ω | TauCeti.orderStatistic k (fun i ↦ Z i ω) < Z_new ω} ≤
      1 - ((k.val : ℝ) + 1) / ((N : ℝ) + 1) := by
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [← hZ_new_map]
    exact (Measure.isProbabilityMeasure_map_iff hZ_new_meas.aemeasurable).mpr inferInstance
  have hZ_sub_indep : iIndepFun Z P := by
    simpa [Function.comp_def] using h_indep.precomp (Fin.succ_injective N)
  let T : Ω → ℝ := fun ω ↦ TauCeti.orderStatistic k (fun i ↦ Z i ω)
  have hT_meas : Measurable T :=
    (TauCeti.measurable_orderStatistic k).comp (Measurable.of_eval fun i ↦ hZ_meas i)
  have hZT_indep : IndepFun Z_new T P :=
    (indepFun_head_tail h_indep hZ_meas).comp
      measurable_id (TauCeti.measurable_orderStatistic k)
  have hcdf_meas : Measurable (fun ω ↦ cdf μ (T ω)) :=
    (monotone_cdf μ).measurable.comp hT_meas
  have h_eq1 : P.real {ω | Z_new ω ≤ T ω} =
      ∫ t in Set.Ioo (0 : ℝ) 1, P.real {ω | t < cdf μ (T ω)} := by
    rw [probReal_le_eq_integral_cdf hZT_indep hZ_new_meas hT_meas hZ_new_map]
    exact integral_eq_setIntegral_Ioo_probReal_lt hcdf_meas
      (fun ω ↦ cdf_nonneg μ (T ω)) (fun ω ↦ cdf_le_one μ (T ω))
  have h_pointwise : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      binomialSurvivalTail N k.val t ≤ P.real {ω | t < cdf μ (T ω)} := by
    intro t ht
    have h_upper : ∀ u ∈ Set.Ioo t 1,
        binomialSurvivalTail N k.val u ≤ P.real {ω | t < cdf μ (T ω)} := by
      intro u hu
      have hu0 : 0 < u := lt_trans ht.1 hu.1
      have hu1 : u < 1 := hu.2
      have hsub : {ω | μ.quantile u ≤ T ω} ⊆ {ω | t < cdf μ (T ω)} := by
        intro ω hω
        have hucdf : u ≤ cdf μ (T ω) := (Measure.quantile_le_iff μ hu0 hu1).mp hω
        exact lt_of_lt_of_le hu.1 hucdf
      have hmono_prob :
          P.real {ω | μ.quantile u ≤ T ω} ≤ P.real {ω | t < cdf μ (T ω)} :=
        measureReal_mono hsub
      rw [prob_le_orderStatistic_eq_binomialSurvivalTail hZ_sub_indep hZ_meas hZ_map k]
        at hmono_prob
      have hq_le : μ.real (Set.Iio (μ.quantile u)) ≤ u :=
        Measure.measureReal_Iio_quantile_le μ hu0
      have hq_mem : μ.real (Set.Iio (μ.quantile u)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨measureReal_nonneg, hq_le.trans (le_of_lt hu1)⟩
      have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu0, le_of_lt hu1⟩
      exact (antitoneOn_binomialSurvivalTail k.isLt hq_mem hu_mem hq_le).trans hmono_prob
    have htend : Tendsto (binomialSurvivalTail N k.val) (𝓝[>] t)
        (𝓝 (binomialSurvivalTail N k.val t)) :=
      (continuous_binomialSurvivalTail N k.val).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT ht.2] with u hu
    exact h_upper u hu
  have hint_tail : IntegrableOn (binomialSurvivalTail N k.val) (Set.Ioo 0 1) :=
    (continuous_binomialSurvivalTail N k.val).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint_prob : IntegrableOn (fun t : ℝ ↦ P.real {ω | t < cdf μ (T ω)}) (Set.Ioo 0 1) := by
    have hanti : Antitone (fun t : ℝ ↦ P.real {ω | t < cdf μ (T ω)}) :=
      fun s t hst ↦ measureReal_mono fun _ hω ↦ lt_of_le_of_lt hst hω
    refine Integrable.of_bound hanti.measurable.aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have h_int_mono :
      ∫ t in Set.Ioo (0 : ℝ) 1, binomialSurvivalTail N k.val t ≤
        ∫ t in Set.Ioo (0 : ℝ) 1, P.real {ω | t < cdf μ (T ω)} :=
    setIntegral_mono_on hint_tail hint_prob measurableSet_Ioo h_pointwise
  have h_int_eq :
      ∫ t in Set.Ioo (0 : ℝ) 1, binomialSurvivalTail N k.val t =
        ((k.val : ℝ) + 1) / ((N : ℝ) + 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact integral_binomialSurvivalTail k.isLt
  have h_le_prob : ((k.val : ℝ) + 1) / ((N : ℝ) + 1) ≤ P.real {ω | Z_new ω ≤ T ω} := by
    linarith [h_eq1, h_int_mono, h_int_eq]
  have hcompl : {ω | T ω < Z_new ω} = {ω | Z_new ω ≤ T ω}ᶜ := by
    ext ω
    simp [not_le]
  have hmeas_le : MeasurableSet {ω | Z_new ω ≤ T ω} :=
    measurableSet_le hZ_new_meas hT_meas
  rw [hcompl, probReal_compl_eq_one_sub hmeas_le]
  linarith

/-- Finite-sample constraint-violation guarantee for loss-calibrated uncertainty sets: when a
(possibly covariate- and calibration-dependent) decision $x(\omega)$ satisfies the robust
constraint $g(y, x(\omega)) \le 0$ for every $y$ with $\ell(y, f(X_{\mathrm{new}}(\omega))) \le
Z_{(k+1)}(\omega)$, the out-of-sample violation probability
$\mathbb{P}(g(Y_{\mathrm{new}}, x) > 0)$ is bounded above by $1 - \frac{k + 1}{N + 1}$. -/
theorem calibrated_uncertaintySet_violation_guarantee
    {Ω 𝒳 𝒴 𝒟 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {X : Fin N → Ω → 𝒳} {Y : Fin N → Ω → 𝒴}
    {X_new : Ω → 𝒳} {Y_new : Ω → 𝒴}
    (h_indep : iIndepFun
      (Fin.cons (α := fun _ ↦ Ω → 𝒳 × 𝒴)
        (fun ω ↦ (X_new ω, Y_new ω)) (fun i ω ↦ (X i ω, Y i ω))) P)
    (hX_new_meas : Measurable X_new) (hY_new_meas : Measurable Y_new)
    (hX_meas : ∀ i, Measurable (X i)) (hY_meas : ∀ i, Measurable (Y i))
    (h_map : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X_new ω, Y_new ω)))
    {f : 𝒳 → 𝒴} (hf_meas : Measurable f)
    {ℓ : 𝒴 → 𝒴 → ℝ} (hℓ_meas : Measurable (Function.uncurry ℓ))
    (g : 𝒴 → 𝒟 → ℝ) (x : Ω → 𝒟) (k : Fin N)
    (h_robust : ∀ ω,
      (∀ y, ℓ y (f (X_new ω)) ≤
        TauCeti.orderStatistic k (fun i ↦ ℓ (Y i ω) (f (X i ω))) → g y (x ω) ≤ 0)) :
    P.real {ω | 0 < g (Y_new ω) (x ω)} ≤ 1 - ((k.val : ℝ) + 1) / ((N : ℝ) + 1) := by
  let lossFn : 𝒳 × 𝒴 → ℝ := fun p ↦ ℓ p.2 (f p.1)
  have hlossFn_meas : Measurable lossFn :=
    hℓ_meas.comp (measurable_snd.prodMk (hf_meas.comp measurable_fst))
  let Z : Fin N → Ω → ℝ := fun i ω ↦ ℓ (Y i ω) (f (X i ω))
  let Z_new : Ω → ℝ := fun ω ↦ ℓ (Y_new ω) (f (X_new ω))
  have hZ_new_meas : Measurable Z_new :=
    hlossFn_meas.comp (hX_new_meas.prodMk hY_new_meas)
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
    hlossFn_meas.comp ((hX_meas i).prodMk (hY_meas i))
  have hZ_indep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Z_new Z) P := by
    have hcomp := h_indep.comp (fun _ ↦ lossFn) (fun _ ↦ hlossFn_meas)
    convert hcomp using 1
    ext j ω
    refine Fin.cases rfl (fun i ↦ rfl) j
  have hZ_map : ∀ i, P.map (Z i) = P.map Z_new := by
    intro i
    have h1 : Z i = lossFn ∘ (fun ω ↦ (X i ω, Y i ω)) := rfl
    have h2 : Z_new = lossFn ∘ (fun ω ↦ (X_new ω, Y_new ω)) := rfl
    rw [h1, h2, ← Measure.map_map hlossFn_meas ((hX_meas i).prodMk (hY_meas i)),
      ← Measure.map_map hlossFn_meas (hX_new_meas.prodMk hY_new_meas), h_map i]
  have hsub :
      {ω | 0 < g (Y_new ω) (x ω)} ⊆
        {ω | TauCeti.orderStatistic k (fun i ↦ Z i ω) < Z_new ω} := by
    intro ω hω
    by_contra hle
    exact not_le_of_gt hω (h_robust ω (Y_new ω) (not_lt.mp hle))
  exact (measureReal_mono hsub).trans
    (general_violation_guarantee hZ_indep hZ_new_meas hZ_meas rfl hZ_map k)

end Papers.arxiv_2503_02173

end
