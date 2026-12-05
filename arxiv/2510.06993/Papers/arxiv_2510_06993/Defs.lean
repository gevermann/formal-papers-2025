module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Mirjanić, Daattavya Aggarwal,
   Challenger Mishra, "A remark on weighted average multiplicities in prime factorisation",
   arXiv:2510.06993, https://arxiv.org/abs/2510.06993. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.FLT.MasonStothers
public import Mathlib.RingTheory.Radical.NatInt
public import TauCeti.NumberTheory.AbcConjecture
public import TauCeti.RingTheory.Polynomial.Factors

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Weighted Average Multiplicities: Definitions, Basic Identities, and ABC Bounds

This module formalizes the foundational definitions and Section 1 results of
Viktor Mirjanić, Daattavya Aggarwal, and Challenger Mishra,
*A remark on weighted average multiplicities in prime factorisation* (`arXiv:2510.06993`,
submitted October 2025):

1. **Integer and natural-number weighted average multiplicity (WAM)**:
   For a nonzero integer $n = \pm \prod_{k=1}^m p_k^{e_k}$ and $s \in \mathbb{C}$,
   $$\mathfrak{W}(n, s) = \frac{\sum_{k=1}^m e_k (\log p_k)^s}{\sum_{k=1}^m (\log p_k)^s},
   \qquad \mathfrak{W}(n) = \mathfrak{W}(n, 1) = \frac{\log |n|}{\log \mathrm{rad}|n|}.$$
2. **Special values and asymptotic limits**:
   Evaluation at $s = 0$ giving $\Omega(|n|)/\omega(|n|)$, limit $\lim_{\Re(s) \to +\infty}
   \mathfrak{W}(n, s) = e_{\max}$ (the multiplicity of the largest prime factor of $|n|$), and
   the bound $e_{\max} \le \mathfrak{W}(n, 1)\,\omega(|n|)$ (strict when $\omega(|n|) \ge 2$).
3. **Integer ABC triples and the WAM ABC conjecture**:
   Implication from the standard `abc` conjecture (`TauCeti.AbcConjecture`) to finiteness of
   integer ABC triples $(a, b, c)$ with $\mathfrak{W}(abc) > 3 + \varepsilon$.
4. **Polynomial WAM and the Mason–Stothers bound**:
   Weighted average multiplicity $\mathfrak{W}(f, s)$ for polynomials $f \in K[X]$ over a field,
   polynomial ABC triples $(a, b, c)$ with $a + b = c$, $\gcd(a, b) = 1$, and not all formal
   derivatives vanishing, and the Mason–Stothers bound $\mathfrak{W}(abc, 1) \le 3$.

## Main declarations

* `Papers.arxiv_2510_06993.natWamNum`, `Papers.arxiv_2510_06993.natWamDenom`,
  `Papers.arxiv_2510_06993.natWam`, `Papers.arxiv_2510_06993.intWamNum`,
  `Papers.arxiv_2510_06993.intWamDenom`, `Papers.arxiv_2510_06993.intWam`,
  `Papers.arxiv_2510_06993.intWamOne`: complex and real weighted average multiplicities.
* `Papers.arxiv_2510_06993.intWamOne_eq_log_div_log_radical`,
  `Papers.arxiv_2510_06993.natWam_one_eq_log_div_log_radical`:
  identity $\mathfrak{W}(n, 1) = \log |n| / \log \mathrm{rad}|n|$.
* `Papers.arxiv_2510_06993.natWam_zero_eq_omega_div`:
  value $\mathfrak{W}(n, 0) = \Omega(n)/\omega(n)$.
* `Papers.arxiv_2510_06993.maxPrimeFactor`, `Papers.arxiv_2510_06993.maxPrimeMult`,
  `Papers.arxiv_2510_06993.tendsto_natWam_re_atTop`,
  `Papers.arxiv_2510_06993.maxPrimeMult_le_natWamOne_mul_card_primeFactors`:
  large-$\Re(s)$ limit $e_{\max}$ and crude multiplicity bound.
* `Papers.arxiv_2510_06993.IsIntABCTriple`, `Papers.arxiv_2510_06993.WamABCConjecture`,
  `Papers.arxiv_2510_06993.wamABCConjecture_of_abcConjecture`:
  WAM ABC conjecture and its deduction from `TauCeti.AbcConjecture`.
* `Papers.arxiv_2510_06993.polyWamNum`, `Papers.arxiv_2510_06993.polyWamDenom`,
  `Papers.arxiv_2510_06993.polyWam`, `Papers.arxiv_2510_06993.IsPolyABCTriple`,
  `Papers.arxiv_2510_06993.polyWamOne_le_three_of_isPolyABCTriple`:
  polynomial WAM, polynomial ABC triples, and the Mason–Stothers bound $\mathfrak{W}(abc, 1) \le 3$.

## Source correspondence

* `1_Introduction.tex`:
  * `\label{eq:original_wam_definition}`: `intWamOne`, `natWamOne`.
  * `\label{eq:original_wam_via_log_rad}`: `intWamOne_eq_log_div_log_radical`,
    `natWam_one_eq_log_div_log_radical`.
  * `\label{eq:wam_abc_conjectura}`: `IsIntABCTriple`, `WamABCConjecture`,
    `wamABCConjecture_of_abcConjecture`.
  * `\label{eq:wam_def}`: `natWam`, `intWam`.
  * Unlabelled identities in `1_Introduction.tex`: `natWam_zero_eq_omega_div` (value at $s = 0$),
    `tendsto_natWam_re_atTop` ($\lim_{\Re(s) \to +\infty} \mathfrak{W}(n, s) = e_m$),
    `maxPrimeMult_le_natWamOne_mul_card_primeFactors` ($e_m \le \mathfrak{W}(n, 1)\omega(n)$),
    `polyWam` (polynomial WAM), `IsPolyABCTriple` (polynomial ABC triple), and
    `polyWamOne_le_three_of_isPolyABCTriple` (Mason–Stothers bound $\mathfrak{W}(abc, 1) \le 3$).

## Formalization Notes

None in `1_Introduction.tex`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Polynomial Topology UniqueFactorizationMonoid
open scoped Polynomial

namespace Papers.arxiv_2510_06993

/-! ### 1. Integer and Natural-Number Weighted Average Multiplicity -/

/-- Numerator $\sum_{p \mid n} v_p(n) (\log p)^s$ of the WAM for `n : ℕ`. -/
def natWamNum (n : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ n.primeFactors, (n.factorization p : ℂ) * ((Real.log (p : ℝ) : ℂ) ^ s)

/-- Denominator $\sum_{p \mid n} (\log p)^s$ of the weighted average multiplicity for `n : ℕ`. -/
def natWamDenom (n : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ n.primeFactors, ((Real.log (p : ℝ) : ℂ) ^ s)

/-- Complex weighted average multiplicity $\mathfrak{W}(n, s)$ for `n : ℕ` and `s : ℂ`. -/
def natWam (n : ℕ) (s : ℂ) : ℂ :=
  natWamNum n s / natWamDenom n s

/-- Numerator of the weighted average multiplicity for `n : ℤ`. -/
def intWamNum (n : ℤ) (s : ℂ) : ℂ :=
  natWamNum n.natAbs s

/-- Denominator of the weighted average multiplicity for `n : ℤ`. -/
def intWamDenom (n : ℤ) (s : ℂ) : ℂ :=
  natWamDenom n.natAbs s

/-- Complex weighted average multiplicity $\mathfrak{W}(n, s)$ for `n : ℤ` and `s : ℂ`. -/
def intWam (n : ℤ) (s : ℂ) : ℂ :=
  natWam n.natAbs s

/-- Real-valued weighted average multiplicity $\mathfrak{W}(n) = \mathfrak{W}(n, 1)$ for `n : ℤ`. -/
def intWamOne (n : ℤ) : ℝ :=
  (∑ p ∈ n.natAbs.primeFactors, (n.natAbs.factorization p : ℝ) * Real.log (p : ℝ)) /
    (∑ p ∈ n.natAbs.primeFactors, Real.log (p : ℝ))

/-- Real-valued weighted average multiplicity $\mathfrak{W}(n) = \mathfrak{W}(n, 1)$ for `n : ℕ`. -/
def natWamOne (n : ℕ) : ℝ :=
  intWamOne (n : ℤ)

theorem natWamNum_def (n : ℕ) (s : ℂ) :
    natWamNum n s = ∑ p ∈ n.primeFactors, (n.factorization p : ℂ) * ((Real.log (p : ℝ) : ℂ) ^ s) :=
  rfl

theorem natWamDenom_def (n : ℕ) (s : ℂ) :
    natWamDenom n s = ∑ p ∈ n.primeFactors, ((Real.log (p : ℝ) : ℂ) ^ s) :=
  rfl

theorem natWam_def (n : ℕ) (s : ℂ) :
    natWam n s = natWamNum n s / natWamDenom n s :=
  rfl

@[simp, grind =]
theorem intWamNum_natCast (n : ℕ) (s : ℂ) : intWamNum (n : ℤ) s = natWamNum n s := by
  simp [intWamNum]

@[simp, grind =]
theorem intWamDenom_natCast (n : ℕ) (s : ℂ) : intWamDenom (n : ℤ) s = natWamDenom n s := by
  simp [intWamDenom]

@[simp, grind =]
theorem intWam_natCast (n : ℕ) (s : ℂ) : intWam (n : ℤ) s = natWam n s := by
  simp [intWam]

theorem natWamOne_def (n : ℕ) :
    natWamOne n =
      (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ)) /
        (∑ p ∈ n.primeFactors, Real.log (p : ℝ)) := by
  simp [natWamOne, intWamOne]

/-- Evaluating `natWam n` at `s = 1` recovers the real WAM `natWamOne n`. -/
theorem natWam_one_eq_ofReal (n : ℕ) : natWam n 1 = (natWamOne n : ℂ) := by
  simp [natWam, natWamNum, natWamDenom, natWamOne_def]

/-- Evaluating `intWam n` at `s = 1` recovers the real WAM `intWamOne n`. -/
theorem intWam_one_eq_ofReal (n : ℤ) : intWam n 1 = (intWamOne n : ℂ) := by
  rw [intWam, natWam_one_eq_ofReal]
  rfl

private lemma log_prime_pos {p : ℕ} (hp : p.Prime) : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

private lemma sum_factorization_mul_log_eq_log {n : ℕ} (hn : n ≠ 0) :
    (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ)) = Real.log (n : ℝ) := by
  have hprod : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  conv_rhs => rw [← hprod]
  rw [Real.log_prod (fun p hp ↦
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Real.log_pow]

private lemma sum_log_primeFactors_eq_log_radical (n : ℕ) :
    (∑ p ∈ n.primeFactors, Real.log (p : ℝ)) =
      Real.log ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod,
    Real.log_prod (fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]

private lemma one_lt_radical_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    1 < UniqueFactorizationMonoid.radical n := by
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
  have hpdvd : p ∣ UniqueFactorizationMonoid.radical n := by
    rw [Nat.radical_eq_prod_primeFactors]
    exact Finset.dvd_prod_of_mem id hmem
  exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.radical_pos n) hpdvd)

/-- For `2 ≤ n`, $\mathfrak{W}(n, 1) = \log n / \log \mathrm{rad}(n)$ in $\mathbb{R}$. -/
theorem natWamOne_eq_log_div_log_radical {n : ℕ} (hn : 2 ≤ n) :
    natWamOne n =
      Real.log (n : ℝ) / Real.log ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) := by
  rw [natWamOne_def, sum_factorization_mul_log_eq_log (by omega),
    sum_log_primeFactors_eq_log_radical]

/-- For `2 ≤ n`, $\mathfrak{W}(n, 1) = \log n / \log \mathrm{rad}(n)$ in $\mathbb{C}$. -/
theorem natWam_one_eq_log_div_log_radical {n : ℕ} (hn : 2 ≤ n) :
    natWam n 1 =
      ((Real.log (n : ℝ) / Real.log ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) : ℝ) : ℂ) := by
  rw [natWam_one_eq_ofReal, natWamOne_eq_log_div_log_radical hn]

/-- For `n : ℤ` with `2 ≤ n.natAbs`, $\mathfrak{W}(n) = \log |n| / \log \mathrm{rad}|n|$. -/
theorem intWamOne_eq_log_div_log_radical {n : ℤ} (hn : 2 ≤ n.natAbs) :
    intWamOne n =
      Real.log (n.natAbs : ℝ) /
        Real.log ((UniqueFactorizationMonoid.radical n.natAbs : ℕ) : ℝ) :=
  natWamOne_eq_log_div_log_radical hn

/-- At `s = 0`, $\mathfrak{W}(n, 0)$ equals the unweighted average $\Omega(n)/\omega(n)$. -/
theorem natWam_zero_eq_omega_div (n : ℕ) :
    natWam n 0 =
      (∑ p ∈ n.primeFactors, (n.factorization p : ℂ)) / (n.primeFactors.card : ℂ) := by
  simp [natWam, natWamNum, natWamDenom]

/-! ### 2. Largest Prime Factor Multiplicity and Asymptotics as $\Re(s) \to +\infty$ -/

/-- The largest prime factor of `n : ℕ`, or `0` if `n ≤ 1`. -/
def maxPrimeFactor (n : ℕ) : ℕ :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else 0

/-- The multiplicity $e_m = v_{p_m}(n)$ of the largest prime factor of `n : ℕ`. -/
def maxPrimeMult (n : ℕ) : ℕ :=
  n.factorization (maxPrimeFactor n)

theorem maxPrimeFactor_mem_primeFactors {n : ℕ} (hn : 2 ≤ n) :
    maxPrimeFactor n ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty := by
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩
  unfold maxPrimeFactor
  split_ifs
  exact Finset.max'_mem n.primeFactors ‹_›

theorem maxPrimeFactor_prime {n : ℕ} (hn : 2 ≤ n) : (maxPrimeFactor n).Prime :=
  Nat.prime_of_mem_primeFactors (maxPrimeFactor_mem_primeFactors hn)

theorem le_maxPrimeFactor_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) :
    p ≤ maxPrimeFactor n := by
  have hne : n.primeFactors.Nonempty := ⟨p, hp⟩
  unfold maxPrimeFactor
  split_ifs
  exact Finset.le_max' n.primeFactors p hp

theorem one_le_maxPrimeMult {n : ℕ} (hn : 2 ≤ n) : 1 ≤ maxPrimeMult n := by
  obtain ⟨hp, hdvd, hn0⟩ := Nat.mem_primeFactors.mp (maxPrimeFactor_mem_primeFactors hn)
  exact (hp.dvd_iff_one_le_factorization hn0).mp hdvd

private lemma sum_log_primeFactors_le_card_mul (n : ℕ) :
    ∑ p ∈ n.primeFactors, Real.log (p : ℝ) ≤
      (n.primeFactors.card : ℝ) * Real.log (maxPrimeFactor n : ℝ) := by
  calc ∑ p ∈ n.primeFactors, Real.log (p : ℝ)
      ≤ ∑ _p ∈ n.primeFactors, Real.log (maxPrimeFactor n : ℝ) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
        exact Real.log_le_log hp_pos (by exact_mod_cast le_maxPrimeFactor_of_mem_primeFactors hp)
    _ = (n.primeFactors.card : ℝ) * Real.log (maxPrimeFactor n : ℝ) := by simp

/-- Crude bound $e_m \le \mathfrak{W}(n, 1) \cdot \omega(n)$ for `2 ≤ n`. -/
theorem maxPrimeMult_le_natWamOne_mul_card_primeFactors {n : ℕ} (hn : 2 ≤ n) :
    (maxPrimeMult n : ℝ) ≤ natWamOne n * (n.primeFactors.card : ℝ) := by
  have hpm := maxPrimeFactor_mem_primeFactors hn
  have hsum_pos : 0 < ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
    rw [sum_log_primeFactors_eq_log_radical]
    exact Real.log_pos (by exact_mod_cast one_lt_radical_of_two_le hn)
  have hnum_ge : (maxPrimeMult n : ℝ) * Real.log (maxPrimeFactor n : ℝ) ≤
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) :=
    Finset.single_le_sum (f := fun p ↦ (n.factorization p : ℝ) * Real.log (p : ℝ))
      (fun p hp ↦ mul_nonneg (Nat.cast_nonneg _)
        (log_prime_pos (Nat.prime_of_mem_primeFactors hp)).le) hpm
  rw [natWamOne_def, div_mul_eq_mul_div, le_div_iff₀ hsum_pos]
  calc (maxPrimeMult n : ℝ) * ∑ p ∈ n.primeFactors, Real.log (p : ℝ)
      ≤ (maxPrimeMult n : ℝ) * ((n.primeFactors.card : ℝ) * Real.log (maxPrimeFactor n : ℝ)) := by
        gcongr
        exact sum_log_primeFactors_le_card_mul n
    _ = ((maxPrimeMult n : ℝ) * Real.log (maxPrimeFactor n : ℝ)) * (n.primeFactors.card : ℝ) := by
        ring
    _ ≤ (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ)) *
          (n.primeFactors.card : ℝ) := by
        gcongr

/-- Strict bound $e_m < \mathfrak{W}(n, 1) \cdot \omega(n)$ whenever `2 ≤ ω(n)`. -/
theorem maxPrimeMult_lt_natWamOne_mul_card_primeFactors {n : ℕ}
    (hcard : 2 ≤ n.primeFactors.card) :
    (maxPrimeMult n : ℝ) < natWamOne n * (n.primeFactors.card : ℝ) := by
  have hn : 2 ≤ n := by
    rcases n with _ | _ | n <;> simp at hcard ⊢
  have hpm := maxPrimeFactor_mem_primeFactors hn
  have hsum_pos : 0 < ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
    rw [sum_log_primeFactors_eq_log_radical]
    exact Real.log_pos (by exact_mod_cast one_lt_radical_of_two_le hn)
  obtain ⟨q, hq, hq_ne⟩ := Finset.exists_mem_ne hcard (maxPrimeFactor n)
  have hq_mult_pos : 0 < (n.factorization q : ℝ) := by
    obtain ⟨hq_p, hq_dvd, hn0⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one
      ((hq_p.dvd_iff_one_le_factorization hn0).mp hq_dvd))
  have hq_term_pos : 0 < (n.factorization q : ℝ) * Real.log (q : ℝ) :=
    mul_pos hq_mult_pos (log_prime_pos (Nat.prime_of_mem_primeFactors hq))
  have hnum_gt : (maxPrimeMult n : ℝ) * Real.log (maxPrimeFactor n : ℝ) <
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    rw [← Finset.add_sum_erase n.primeFactors
      (fun p ↦ (n.factorization p : ℝ) * Real.log (p : ℝ)) hpm]
    have hq_erase : q ∈ n.primeFactors.erase (maxPrimeFactor n) :=
      Finset.mem_erase.mpr ⟨hq_ne, hq⟩
    have herase_pos : 0 < ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
        (n.factorization p : ℝ) * Real.log (p : ℝ) :=
      lt_of_lt_of_le hq_term_pos
        (Finset.single_le_sum (f := fun p ↦ (n.factorization p : ℝ) * Real.log (p : ℝ))
          (fun p hp ↦ mul_nonneg (Nat.cast_nonneg _)
            (log_prime_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))).le)
          hq_erase)
    change (maxPrimeMult n : ℝ) * Real.log (maxPrimeFactor n : ℝ) <
      (maxPrimeMult n : ℝ) * Real.log (maxPrimeFactor n : ℝ) + _
    linarith
  rw [natWamOne_def, div_mul_eq_mul_div, lt_div_iff₀ hsum_pos]
  calc (maxPrimeMult n : ℝ) * ∑ p ∈ n.primeFactors, Real.log (p : ℝ)
      ≤ (maxPrimeMult n : ℝ) * ((n.primeFactors.card : ℝ) * Real.log (maxPrimeFactor n : ℝ)) := by
        gcongr
        exact sum_log_primeFactors_le_card_mul n
    _ = ((maxPrimeMult n : ℝ) * Real.log (maxPrimeFactor n : ℝ)) * (n.primeFactors.card : ℝ) := by
        ring
    _ < (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ)) *
          (n.primeFactors.card : ℝ) := by
        exact mul_lt_mul_of_pos_right hnum_gt (by positivity)

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι)
    {α : Type*} {l : Filter α} (f : ι → α → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

private lemma sum_div_complex {ι : Type*} (s : Finset ι) (f : ι → ℂ) (c : ℂ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp_rw [div_eq_mul_inv, Finset.sum_mul]

/-- As $\Re(s) \to +\infty$, $\mathfrak{W}(n, s) \to e_{\max}$ for any `2 ≤ n`. -/
theorem tendsto_natWam_re_atTop {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (natWam n) (comap Complex.re atTop) (𝓝 (maxPrimeMult n : ℂ)) := by
  have hpm := maxPrimeFactor_mem_primeFactors hn
  have hpm_prime := maxPrimeFactor_prime hn
  have hlog_pm : 0 < Real.log (maxPrimeFactor n : ℝ) := log_prime_pos hpm_prime
  have hlog_pm_C : ((Real.log (maxPrimeFactor n : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hlog_pm.ne'
  have hratio_tendsto : ∀ p ∈ n.primeFactors.erase (maxPrimeFactor n),
      Tendsto (fun s : ℂ ↦
          ((Real.log (p : ℝ) : ℂ) ^ s) / ((Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s))
        (comap Complex.re atTop) (𝓝 0) := by
    intro p hp
    have hp_mem := Finset.mem_of_mem_erase hp
    have hp_ne := (Finset.mem_erase.mp hp).1
    have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
    have hlog_p : 0 < Real.log (p : ℝ) := log_prime_pos hp_prime
    have hlt_nat : p < maxPrimeFactor n :=
      lt_of_le_of_ne (le_maxPrimeFactor_of_mem_primeFactors hp_mem) hp_ne
    have hlt_log : Real.log (p : ℝ) < Real.log (maxPrimeFactor n : ℝ) :=
      Real.log_lt_log (Nat.cast_pos.mpr hp_prime.pos) (by exact_mod_cast hlt_nat)
    have hq_nonneg : 0 ≤ Real.log (p : ℝ) / Real.log (maxPrimeFactor n : ℝ) := by positivity
    have hq_lt_one : Real.log (p : ℝ) / Real.log (maxPrimeFactor n : ℝ) < 1 :=
      (div_lt_one hlog_pm).mpr hlt_log
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : (fun s : ℂ ↦
        ‖((Real.log (p : ℝ) : ℂ) ^ s) / ((Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s)‖) =
        fun s : ℂ ↦ (Real.log (p : ℝ) / Real.log (maxPrimeFactor n : ℝ)) ^ s.re := by
      ext s
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hlog_p,
        Complex.norm_cpow_eq_rpow_re_of_pos hlog_pm, Real.div_rpow hlog_p.le hlog_pm.le]
    rw [hnorm_eq]
    exact (tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hq_lt_one).comp tendsto_comap
  have hnum_tendsto : Tendsto
      (fun s : ℂ ↦ natWamNum n s / ((Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s))
      (comap Complex.re atTop) (𝓝 (maxPrimeMult n : ℂ)) := by
    have heq : (fun s : ℂ ↦ natWamNum n s / ((Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s)) =
        fun s : ℂ ↦ (maxPrimeMult n : ℂ) +
          ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
            (n.factorization p : ℂ) *
              (((Real.log (p : ℝ) : ℂ) ^ s) / ((Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s)) := by
      ext s
      have hcpow_ne : ((Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl hlog_pm_C)
      rw [natWamNum_def, ← Finset.add_sum_erase _ _ hpm, add_div, sum_div_complex]
      congr 1
      · change (maxPrimeMult n : ℂ) * ((Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s) / _ = _
        rw [mul_div_cancel_right₀ _ hcpow_ne]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [mul_div_assoc]
    rw [heq]
    have hsum0 := tendsto_sum_zero (n.primeFactors.erase (maxPrimeFactor n))
      (fun p (s : ℂ) ↦ (n.factorization p : ℂ) *
        (((Real.log (p : ℝ) : ℂ) ^ s) / ((Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s)))
      (fun p hp ↦ by
        have hm := Filter.Tendsto.const_mul (n.factorization p : ℂ) (hratio_tendsto p hp)
        rwa [mul_zero] at hm)
    simpa using tendsto_const_nhds.add hsum0
  have hden_tendsto : Tendsto
      (fun s : ℂ ↦ natWamDenom n s / ((Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s))
      (comap Complex.re atTop) (𝓝 1) := by
    have heq : (fun s : ℂ ↦ natWamDenom n s / ((Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s)) =
        fun s : ℂ ↦ (1 : ℂ) +
          ∑ p ∈ n.primeFactors.erase (maxPrimeFactor n),
            (((Real.log (p : ℝ) : ℂ) ^ s) / ((Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s)) := by
      ext s
      have hcpow_ne : ((Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl hlog_pm_C)
      rw [natWamDenom_def, ← Finset.add_sum_erase _ _ hpm, add_div, div_self hcpow_ne,
        sum_div_complex]
    rw [heq]
    have hsum0 := tendsto_sum_zero (n.primeFactors.erase (maxPrimeFactor n)) _ hratio_tendsto
    simpa using tendsto_const_nhds.add hsum0
  have hquot : (fun s : ℂ ↦
      (natWamNum n s / ((Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s)) /
        (natWamDenom n s / ((Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s))) = natWam n := by
    ext s
    have hcpow_ne : ((Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hlog_pm_C)
    exact div_div_div_cancel_right₀ hcpow_ne _ _
  rw [← hquot]
  have hdiv : Tendsto
      (fun s : ℂ ↦
        (natWamNum n s / ((Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s)) /
          (natWamDenom n s / ((Real.log (maxPrimeFactor n : ℝ) : ℂ) ^ s)))
      (comap Complex.re atTop) (𝓝 ((maxPrimeMult n : ℂ) / 1)) :=
    hnum_tendsto.div hden_tendsto one_ne_zero
  simpa only [div_one] using hdiv

/-! ### 3. Integer ABC Triples and the WAM ABC Conjecture -/

/-- A triple `(a, b, c)` of coprime positive integers with `a + b = c`. -/
def IsIntABCTriple (a b c : ℤ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ IsCoprime a b ∧ a + b = c

/-- A triple `(a, b, c)` of coprime nonzero integers with `a + b = c`. -/
def IsSignedIntABCTriple (a b c : ℤ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ IsCoprime a b ∧ a + b = c

theorem IsIntABCTriple.isSigned {a b c : ℤ} (h : IsIntABCTriple a b c) :
    IsSignedIntABCTriple a b c :=
  ⟨h.1.ne', h.2.1.ne', h.2.2.1.ne', h.2.2.2.1, h.2.2.2.2⟩

/-- The WAM form of the ABC conjecture: for every $\varepsilon > 0$, only finitely many integer
ABC triples `(a, b, c)` satisfy $\mathfrak{W}(abc) > 3 + \varepsilon$. -/
def WamABCConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {t : ℤ × ℤ × ℤ |
      IsIntABCTriple t.1 t.2.1 t.2.2 ∧ 3 + ε < intWamOne (t.1 * t.2.1 * t.2.2)}.Finite

/-- Signed variant of `WamABCConjecture` allowing arbitrary signs on nonzero coprime integers. -/
def SignedWamABCConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {t : ℤ × ℤ × ℤ |
      IsSignedIntABCTriple t.1 t.2.1 t.2.2 ∧ 3 + ε < intWamOne (t.1 * t.2.1 * t.2.2)}.Finite

private lemma two_le_natAbs_mul_of_isSigned {a b c : ℤ} (h : IsSignedIntABCTriple a b c) :
    2 ≤ (a * b * c).natAbs := by
  rcases h with ⟨ha, hb, hc, hab, habc⟩
  by_contra hlt
  have h1 : (a * b * c).natAbs = 1 := by
    have hpos : 0 < (a * b * c).natAbs := Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero ha hb) hc)
    omega
  rw [Int.natAbs_mul, Int.natAbs_mul] at h1
  have hc1 : c.natAbs = 1 := Nat.eq_one_of_mul_eq_one_left h1
  have hab1 : a.natAbs * b.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right h1
  have hb1 : b.natAbs = 1 := Nat.eq_one_of_mul_eq_one_left hab1
  have ha1 : a.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right hab1
  rcases Int.natAbs_eq_iff.mp ha1 with rfl | rfl <;>
    rcases Int.natAbs_eq_iff.mp hb1 with rfl | rfl <;>
    rcases Int.natAbs_eq_iff.mp hc1 with rfl | rfl <;>
    omega

/-- The standard `abc` conjecture (`TauCeti.AbcConjecture`) implies `SignedWamABCConjecture`. -/
theorem signedWamABCConjecture_of_abcConjecture (habc : TauCeti.AbcConjecture) :
    SignedWamABCConjecture := by
  rw [TauCeti.abcConjecture_iff] at habc
  intro ε hε
  obtain ⟨C, hC⟩ := habc (ε / 6) (by positivity)
  set C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hC'_ge_one : 1 ≤ C' := le_max_right C 1
  let B : ℝ := (C' ^ (3 : ℝ)) ^ (6 / ε)
  let BM : ℝ := C' * B ^ (1 + ε / 6)
  refine ((Set.finite_Icc (-⌈BM⌉) ⌈BM⌉).prod ((Set.finite_Icc (-⌈BM⌉) ⌈BM⌉).prod
    (Set.finite_Icc (-⌈BM⌉) ⌈BM⌉))).subset ?_
  rintro ⟨a, b, c⟩ ⟨hsig, hgt⟩
  have h2 : 2 ≤ (a * b * c).natAbs := two_le_natAbs_mul_of_isSigned hsig
  set n : ℕ := (a * b * c).natAbs
  set r : ℕ := UniqueFactorizationMonoid.radical n
  have hr2 : 2 ≤ r := one_lt_radical_of_two_le h2
  have hr_gt_one : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr2
  have hlogr_pos : 0 < Real.log (r : ℝ) := Real.log_pos hr_gt_one
  set M : ℕ := max (max a.natAbs b.natAbs) c.natAbs
  have hM_pos : 0 < M := lt_of_lt_of_le (Int.natAbs_pos.mpr hsig.1)
    ((le_max_left _ _).trans (le_max_left _ _))
  have hn_le_M3 : (n : ℝ) ≤ (M : ℝ) ^ 3 := by
    have hnat : n ≤ M ^ 3 := by
      have haM : a.natAbs ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      have hbM : b.natAbs ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      have hcM : c.natAbs ≤ M := le_max_right _ _
      calc n = a.natAbs * b.natAbs * c.natAbs := by simp [n, Int.natAbs_mul]
        _ ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul haM hbM) hcM
        _ = M ^ 3 := by ring
    exact_mod_cast hnat
  have hM_le_C : (M : ℝ) ≤ C' * (r : ℝ) ^ (1 + ε / 6) :=
    (hC a b c hsig.2.2.2.1 hsig.2.2.2.2).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg (Nat.cast_nonneg r) _))
  have hn_le_C3 : (n : ℝ) ≤ C' ^ (3 : ℝ) * (r : ℝ) ^ (3 + ε / 2) := by
    calc (n : ℝ) ≤ (M : ℝ) ^ 3 := hn_le_M3
      _ ≤ (C' * (r : ℝ) ^ (1 + ε / 6)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_C 3
      _ = C' ^ (3 : ℕ) * ((r : ℝ) ^ (1 + ε / 6)) ^ (3 : ℕ) := mul_pow _ _ 3
      _ = C' ^ (3 : ℝ) * ((r : ℝ) ^ (1 + ε / 6)) ^ (3 : ℝ) := by
          rw [← Real.rpow_natCast C' 3, ← Real.rpow_natCast ((r : ℝ) ^ (1 + ε / 6)) 3]
          norm_num
      _ = C' ^ (3 : ℝ) * (r : ℝ) ^ ((1 + ε / 6) * 3) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg r)]
      _ = C' ^ (3 : ℝ) * (r : ℝ) ^ (3 + ε / 2) := by
          congr 2; ring
  have hlog_n : Real.log (n : ℝ) ≤ 3 * Real.log C' + (3 + ε / 2) * Real.log (r : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc Real.log (n : ℝ) ≤ Real.log (C' ^ (3 : ℝ) * (r : ℝ) ^ (3 + ε / 2)) :=
          Real.log_le_log hn_pos hn_le_C3
      _ = Real.log (C' ^ (3 : ℝ)) + Real.log ((r : ℝ) ^ (3 + ε / 2)) :=
          Real.log_mul (Real.rpow_pos_of_pos hC'_pos _).ne'
            (Real.rpow_pos_of_pos (by positivity) _).ne'
      _ = 3 * Real.log C' + (3 + ε / 2) * Real.log (r : ℝ) := by
          rw [Real.log_rpow hC'_pos, Real.log_rpow (by positivity)]
  have hwam_eq : intWamOne (a * b * c) = Real.log (n : ℝ) / Real.log (r : ℝ) :=
    intWamOne_eq_log_div_log_radical h2
  rw [hwam_eq, lt_div_iff₀ hlogr_pos] at hgt
  have hlogr_lt : Real.log (r : ℝ) < (6 / ε) * Real.log C' := by
    have hexp1 : (3 + ε) * Real.log (r : ℝ) = 3 * Real.log (r : ℝ) + ε * Real.log (r : ℝ) := by
      ring
    have hexp2 : (3 + ε / 2) * Real.log (r : ℝ) =
        3 * Real.log (r : ℝ) + (ε / 2) * Real.log (r : ℝ) := by ring
    rw [hexp1] at hgt
    rw [hexp2] at hlog_n
    have h1 : (ε / 2) * Real.log (r : ℝ) < 3 * Real.log C' := by linarith
    rw [div_mul_eq_mul_div, lt_div_iff₀' (by positivity : 0 < ε)]
    linarith
  have hr_le_B : (r : ℝ) ≤ B := by
    have hB_pos : 0 < B := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hC'_pos _) _
    have hlogB : Real.log B = (6 / ε) * (3 * Real.log C') := by
      dsimp [B]
      rw [Real.log_rpow (Real.rpow_pos_of_pos hC'_pos _), Real.log_rpow hC'_pos]
    have hlog_le : Real.log (r : ℝ) ≤ Real.log B := by
      rw [hlogB]
      have hnonneg : 0 ≤ (6 / ε) * Real.log C' :=
        mul_nonneg (by positivity) (Real.log_nonneg hC'_ge_one)
      linarith
    exact (Real.log_le_log_iff (by positivity) hB_pos).mp hlog_le
  have hM_le_BM : (M : ℝ) ≤ BM := by
    calc (M : ℝ) ≤ C' * (r : ℝ) ^ (1 + ε / 6) := hM_le_C
      _ ≤ C' * B ^ (1 + ε / 6) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg r) hr_le_B (by positivity)) hC'_pos.le
  have hceil_real : ((M : ℤ) : ℝ) ≤ (⌈BM⌉ : ℝ) :=
    (by exact_mod_cast hM_le_BM : (M : ℝ) ≤ BM).trans (Int.le_ceil BM)
  have hceil : (M : ℤ) ≤ ⌈BM⌉ := by exact_mod_cast hceil_real
  have haM : a.natAbs ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hbM : b.natAbs ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hcM : c.natAbs ≤ M := le_max_right _ _
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-- The standard `abc` conjecture (`TauCeti.AbcConjecture`) implies `WamABCConjecture`. -/
theorem wamABCConjecture_of_abcConjecture (habc : TauCeti.AbcConjecture) :
    WamABCConjecture := by
  intro ε hε
  exact (signedWamABCConjecture_of_abcConjecture habc ε hε).subset
    fun _ ⟨h, hgt⟩ ↦ ⟨h.isSigned, hgt⟩

/-! ### 4. Polynomial Weighted Average Multiplicity and Mason–Stothers Bound -/

section PolynomialWam

variable {K : Type*} [Field K]

/-- The finite set of distinct monic irreducible factors of `f : K[X]`. -/
def monicIrreducibleFactors (f : K[X]) : Finset K[X] :=
  let _ : DecidableEq K := Classical.decEq K
  UniqueFactorizationMonoid.primeFactors f

/-- The multiplicity of a monic irreducible polynomial `p` in `f : K[X]`. -/
def polyMult (p f : K[X]) : ℕ :=
  let _ : DecidableEq K := Classical.decEq K
  Multiset.count p (UniqueFactorizationMonoid.normalizedFactors f)

@[simp]
theorem monicIrreducibleFactors_zero : monicIrreducibleFactors (0 : K[X]) = ∅ := by
  let _ : DecidableEq K := Classical.decEq K
  change UniqueFactorizationMonoid.primeFactors (0 : K[X]) = ∅
  simp

theorem mem_monicIrreducibleFactors {f : K[X]} (hf : f ≠ 0) {p : K[X]} :
    p ∈ monicIrreducibleFactors f ↔ p.Monic ∧ Irreducible p ∧ p ∣ f := by
  let _ : DecidableEq K := Classical.decEq K
  change p ∈ UniqueFactorizationMonoid.primeFactors f ↔ _
  rw [UniqueFactorizationMonoid.mem_primeFactors, Polynomial.mem_normalizedFactors_iff hf]
  tauto

theorem mem_monicIrreducibleFactors_iff [DecidableEq K] (f p : K[X]) :
    p ∈ monicIrreducibleFactors f ↔ p ∈ UniqueFactorizationMonoid.normalizedFactors f := by
  by_cases hf : f = 0
  · subst hf; simp [monicIrreducibleFactors_zero]
  · rw [mem_monicIrreducibleFactors hf, Polynomial.mem_normalizedFactors_iff hf]; tauto

theorem monicIrreducibleFactors_eq_toFinset [DecidableEq K] (f : K[X]) :
    monicIrreducibleFactors f = (UniqueFactorizationMonoid.normalizedFactors f).toFinset := by
  ext p
  rw [mem_monicIrreducibleFactors_iff, Multiset.mem_toFinset]

private lemma count_normalizedFactors_poly_indep (d₁ d₂ : DecidableEq K)
    (p f : K[X]) :
    (let _ := d₁; Multiset.count p (UniqueFactorizationMonoid.normalizedFactors f)) =
    (let _ := d₂; Multiset.count p (UniqueFactorizationMonoid.normalizedFactors f)) := by
  have h : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst h
  rfl

theorem polyMult_def [inst : DecidableEq K] (p f : K[X]) :
    polyMult p f = Multiset.count p (UniqueFactorizationMonoid.normalizedFactors f) :=
  count_normalizedFactors_poly_indep (Classical.decEq K) inst p f

theorem one_le_polyMult_of_mem {f p : K[X]} (hp : p ∈ monicIrreducibleFactors f) :
    1 ≤ polyMult p f := by
  classical
  rw [mem_monicIrreducibleFactors_iff] at hp
  rw [polyMult_def]
  exact Nat.succ_le_iff.mpr (Multiset.count_pos.mpr hp)

theorem polyMult_eq_zero_of_notMem {f p : K[X]} (hp : p ∉ monicIrreducibleFactors f) :
    polyMult p f = 0 := by
  classical
  rw [mem_monicIrreducibleFactors_iff] at hp
  rw [polyMult_def]
  exact Multiset.count_eq_zero.mpr hp

/-- Numerator $\sum_{k=1}^m e_k (\deg p_k)^s$ of the polynomial WAM for `f : K[X]`. -/
def polyWamNum (f : K[X]) (s : ℂ) : ℂ :=
  ∑ p ∈ monicIrreducibleFactors f, (polyMult p f : ℂ) * ((p.natDegree : ℝ) : ℂ) ^ s

/-- Denominator $\sum_{k=1}^m (\deg p_k)^s$ of the polynomial WAM for `f : K[X]`. -/
def polyWamDenom (f : K[X]) (s : ℂ) : ℂ :=
  ∑ p ∈ monicIrreducibleFactors f, ((p.natDegree : ℝ) : ℂ) ^ s

/-- Complex weighted average multiplicity $\mathfrak{W}(f, s)$ for `f : K[X]`. -/
def polyWam (f : K[X]) (s : ℂ) : ℂ :=
  polyWamNum f s / polyWamDenom f s

/-- Real-valued polynomial weighted average multiplicity $\mathfrak{W}(f) = \mathfrak{W}(f, 1)$. -/
def polyWamOne (f : K[X]) : ℝ :=
  (∑ p ∈ monicIrreducibleFactors f, (polyMult p f : ℝ) * (p.natDegree : ℝ)) /
    (∑ p ∈ monicIrreducibleFactors f, (p.natDegree : ℝ))

theorem polyWamNum_def (f : K[X]) (s : ℂ) :
    polyWamNum f s =
      ∑ p ∈ monicIrreducibleFactors f, (polyMult p f : ℂ) * ((p.natDegree : ℝ) : ℂ) ^ s :=
  rfl

theorem polyWamDenom_def (f : K[X]) (s : ℂ) :
    polyWamDenom f s = ∑ p ∈ monicIrreducibleFactors f, ((p.natDegree : ℝ) : ℂ) ^ s :=
  rfl

theorem polyWam_def (f : K[X]) (s : ℂ) :
    polyWam f s = polyWamNum f s / polyWamDenom f s :=
  rfl

theorem polyWam_one_eq_ofReal (f : K[X]) : polyWam f 1 = (polyWamOne f : ℂ) := by
  simp [polyWam, polyWamNum, polyWamDenom, polyWamOne]

/-- Sum of multiplicities weighted by degree equals `f.natDegree`. -/
theorem sum_polyMult_mul_natDegree_eq_natDegree (f : K[X]) :
    (∑ p ∈ monicIrreducibleFactors f, polyMult p f * p.natDegree) = f.natDegree := by
  classical
  have hsum := Polynomial.sum_natDegree_normalizedFactors f
  rw [Finset.sum_multiset_map_count] at hsum
  simp_rw [smul_eq_mul] at hsum
  rw [monicIrreducibleFactors_eq_toFinset]
  simpa only [← polyMult_def] using hsum

/-- Product of monic irreducible factors raised to their multiplicities is associated to `f`. -/
theorem associated_prod_monicIrreducibleFactors {f : K[X]} (hf : f ≠ 0) :
    Associated (∏ p ∈ monicIrreducibleFactors f, p ^ polyMult p f) f := by
  classical
  have hprod : (UniqueFactorizationMonoid.normalizedFactors f).prod =
      ∏ p ∈ monicIrreducibleFactors f, p ^ polyMult p f := by
    rw [Finset.prod_multiset_count, monicIrreducibleFactors_eq_toFinset]
    exact Finset.prod_congr rfl fun p _ ↦ by rw [polyMult_def]
  exact hprod ▸ UniqueFactorizationMonoid.prod_normalizedFactors hf

private lemma sum_natDegree_monicIrreducibleFactors_eq_radical [DecidableEq K] {f : K[X]}
    (hf : f ≠ 0) :
    (∑ p ∈ monicIrreducibleFactors f, p.natDegree) =
      (UniqueFactorizationMonoid.radical f).natDegree := by
  have hfin : monicIrreducibleFactors f = UniqueFactorizationMonoid.primeFactors f := by
    ext p
    rw [mem_monicIrreducibleFactors_iff, UniqueFactorizationMonoid.mem_primeFactors]
  rw [hfin]
  have hrad : UniqueFactorizationMonoid.radical f =
      ∏ p ∈ UniqueFactorizationMonoid.primeFactors f, p := rfl
  rw [hrad, Polynomial.natDegree_prod _ _ fun p hp ↦ ?_]
  rw [UniqueFactorizationMonoid.mem_primeFactors, Polynomial.mem_normalizedFactors_iff hf] at hp
  exact hp.1.ne_zero

/-- For `1 ≤ f.natDegree`, $\mathfrak{W}(f, 1) = \deg f / \deg \mathrm{rad}(f)$. -/
theorem polyWamOne_eq_natDegree_div_natDegree_radical [DecidableEq K] {f : K[X]}
    (hf : 1 ≤ f.natDegree) :
    polyWamOne f =
      (f.natDegree : ℝ) / ((UniqueFactorizationMonoid.radical f).natDegree : ℝ) := by
  have hf0 : f ≠ 0 := by
    intro h0; subst h0; simp at hf
  rw [polyWamOne]
  have hnum : (∑ p ∈ monicIrreducibleFactors f, (polyMult p f : ℝ) * (p.natDegree : ℝ)) =
      (f.natDegree : ℝ) := by
    exact_mod_cast sum_polyMult_mul_natDegree_eq_natDegree f
  have hden : (∑ p ∈ monicIrreducibleFactors f, (p.natDegree : ℝ)) =
      ((UniqueFactorizationMonoid.radical f).natDegree : ℝ) := by
    exact_mod_cast sum_natDegree_monicIrreducibleFactors_eq_radical hf0
  rw [hnum, hden]

private lemma multiset_count_sum {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (g : ι → Multiset α) (p : α) :
    Multiset.count p (∑ i ∈ I, g i) = ∑ i ∈ I, Multiset.count p (g i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Multiset.count_add, Finset.sum_insert hi, ih]

private lemma multiset_prod_sum_replicate {ι M : Type*} [CommMonoid M]
    (I : Finset ι) (e : ι → ℕ) (q : ι → M) :
    (∑ i ∈ I, Multiset.replicate (e i) (q i)).prod = ∏ i ∈ I, q i ^ e i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Multiset.prod_add, Multiset.prod_replicate,
      Finset.prod_insert hi, ih]

private lemma normalizedFactors_eq_of_monic_factors [DecidableEq K] {f : K[X]} (hf : f ≠ 0)
    (s : Multiset K[X]) (hs : ∀ a ∈ s, Irreducible a ∧ a.Monic) (hprod : Associated s.prod f) :
    UniqueFactorizationMonoid.normalizedFactors f = s := by
  have hrel := UniqueFactorizationMonoid.factors_unique
    (fun a ha ↦ UniqueFactorizationMonoid.irreducible_of_normalized_factor a ha)
    (fun a ha ↦ (hs a ha).1)
    ((UniqueFactorizationMonoid.prod_normalizedFactors hf).trans hprod.symm)
  exact Multiset.rel_eq.mp (Multiset.Rel.mono hrel fun a ha b hb hab ↦
    Polynomial.eq_of_monic_of_associated
      ((Polynomial.mem_normalizedFactors_iff hf).mp ha).2.1 (hs b hb).2 hab)

/-- Explicit computation of `monicIrreducibleFactors` and `polyMult` from a factorization into
distinct monic irreducibles. -/
theorem monicIrreducibleFactors_eq_image_of_factorization {ι : Type*} [DecidableEq K]
    (I : Finset ι) (q : ι → K[X]) (e : ι → ℕ) (u : Kˣ)
    (hq : ∀ i ∈ I, (q i).Monic ∧ Irreducible (q i))
    (hinj : Set.InjOn q I) (he : ∀ i ∈ I, 1 ≤ e i) :
    let f : K[X] := Polynomial.C (u : K) * ∏ i ∈ I, q i ^ e i
    monicIrreducibleFactors f = I.image q ∧ ∀ i ∈ I, polyMult (q i) f = e i := by
  intro f
  have hprod_ne : (∏ i ∈ I, q i ^ e i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦ pow_ne_zero _ (hq i hi).2.ne_zero
  have hu_isUnit : IsUnit (Polynomial.C (u : K)) := Polynomial.isUnit_C.mpr u.isUnit
  have hu_ne : Polynomial.C (u : K) ≠ 0 := hu_isUnit.ne_zero
  have hf0 : f ≠ 0 := mul_ne_zero hu_ne hprod_ne
  let s : Multiset K[X] := ∑ i ∈ I, Multiset.replicate (e i) (q i)
  have hs_prod : s.prod = ∏ i ∈ I, q i ^ e i := multiset_prod_sum_replicate I e q
  have hs_irr_mon : ∀ a ∈ s, Irreducible a ∧ a.Monic := by
    intro a ha
    dsimp [s] at ha
    rw [Multiset.mem_sum] at ha
    obtain ⟨i, hi, hai⟩ := ha
    rw [Multiset.mem_replicate] at hai
    exact hai.2 ▸ ⟨(hq i hi).2, (hq i hi).1⟩
  have hnf_f := normalizedFactors_eq_of_monic_factors hf0 s hs_irr_mon
    (by rw [hs_prod]; dsimp [f]; exact (associated_unit_mul_left _ _ hu_isUnit).symm)
  have heval : ∀ p : K[X], polyMult p f = ∑ i ∈ I, if q i = p then e i else 0 := by
    intro p
    rw [polyMult_def, hnf_f]
    dsimp [s]
    rw [multiset_count_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Multiset.count_replicate]
  have hmult : ∀ i ∈ I, polyMult (q i) f = e i := by
    intro i hi
    rw [heval (q i), Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      split_ifs with h
      · exact (hji (hinj hj hi h)).elim
      · rfl
    · intro hnot; exact (hnot hi).elim
  refine ⟨?_, hmult⟩
  ext p
  rw [Finset.mem_image]
  constructor
  · intro hp
    have hp_pos : 0 < polyMult p f := one_le_polyMult_of_mem hp
    rw [heval p] at hp_pos
    by_contra hnone
    push Not at hnone
    have h0 : (∑ i ∈ I, if q i = p then e i else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ ite_eq_right (fun h ↦ (hnone i hi h).elim)
    omega
  · rintro ⟨i, hi, rfl⟩
    rw [mem_monicIrreducibleFactors hf0]
    refine ⟨(hq i hi).1, (hq i hi).2, ?_⟩
    dsimp [f]
    exact dvd_mul_of_dvd_right
      (dvd_trans (dvd_pow_self (q i) (Nat.ne_of_gt (he i hi)))
        (Finset.dvd_prod_of_mem (fun i ↦ q i ^ e i) hi)) _

/-- Explicit formulas for `polyWamNum` and `polyWamDenom` from a factorization into distinct
monic irreducibles. -/
theorem polyWam_eq_of_factorization {ι : Type*}
    (I : Finset ι) (q : ι → K[X]) (e : ι → ℕ) (u : Kˣ)
    (hq : ∀ i ∈ I, (q i).Monic ∧ Irreducible (q i))
    (hinj : Set.InjOn q I) (he : ∀ i ∈ I, 1 ≤ e i) (s : ℂ) :
    let f : K[X] := Polynomial.C (u : K) * ∏ i ∈ I, q i ^ e i
    polyWamNum f s = ∑ i ∈ I, (e i : ℂ) * (((q i).natDegree : ℝ) : ℂ) ^ s ∧
      polyWamDenom f s = ∑ i ∈ I, (((q i).natDegree : ℝ) : ℂ) ^ s := by
  classical
  intro f
  obtain ⟨hsupp, hmult⟩ := monicIrreducibleFactors_eq_image_of_factorization I q e u hq hinj he
  refine ⟨?_, ?_⟩
  · rw [polyWamNum_def, hsupp,
      Finset.sum_image (f := fun p : K[X] ↦ (polyMult p f : ℂ) * ((p.natDegree : ℝ) : ℂ) ^ s) hinj]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hmult i hi]
  · rw [polyWamDenom_def, hsupp,
      Finset.sum_image (f := fun p : K[X] ↦ ((p.natDegree : ℝ) : ℂ) ^ s) hinj]

/-- A polynomial ABC triple over a field `K`: coprime polynomials `a, b, c` with `a + b = c`
such that at least one of `a, b, c` has nonzero formal derivative. -/
def IsPolyABCTriple (a b c : K[X]) : Prop :=
  IsCoprime a b ∧ a + b = c ∧
    (Polynomial.derivative a ≠ 0 ∨ Polynomial.derivative b ≠ 0 ∨ Polynomial.derivative c ≠ 0)

theorem IsPolyABCTriple.ne_zero {a b c : K[X]} (h : IsPolyABCTriple a b c) :
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  rcases h with ⟨hab, habc, hderiv⟩
  have hunit_false : ∀ {x : K[X]}, IsUnit x → Polynomial.derivative x = 0 := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := Polynomial.isUnit_iff.mp hx
    simp
  have ha0 : a ≠ 0 := by
    intro ha
    subst ha
    rw [zero_add] at habc
    subst habc
    have hub : IsUnit b := isCoprime_zero_left.mp hab
    rcases hderiv with h1 | h2 | h3
    · simp at h1
    · exact h2 (hunit_false hub)
    · exact h3 (hunit_false hub)
  have hb0 : b ≠ 0 := by
    intro hb
    subst hb
    rw [add_zero] at habc
    subst habc
    have hua : IsUnit a := isCoprime_zero_right.mp hab
    rcases hderiv with h1 | h2 | h3
    · exact h1 (hunit_false hua)
    · simp at h2
    · exact h3 (hunit_false hua)
  have hc0 : c ≠ 0 := by
    intro hc
    subst hc
    have hba : b = -a := eq_neg_of_add_eq_zero_right habc
    subst hba
    rw [IsCoprime.neg_right_iff] at hab
    have hua : IsUnit a := isCoprime_self.mp hab
    rcases hderiv with h1 | h2 | h3
    · exact h1 (hunit_false hua)
    · rw [Polynomial.derivative_neg, hunit_false hua, neg_zero] at h2; exact h2 rfl
    · simp at h3
  exact ⟨ha0, hb0, hc0⟩

private lemma one_le_natDegree_of_derivative_ne_zero {p : K[X]}
    (hp : Polynomial.derivative p ≠ 0) : 1 ≤ p.natDegree := by
  by_contra hlt
  have hd0 : p.natDegree = 0 := by omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.derivative_C] at hp
  exact hp rfl

theorem IsPolyABCTriple.one_le_natDegree_mul {a b c : K[X]} (h : IsPolyABCTriple a b c) :
    1 ≤ (a * b * c).natDegree := by
  obtain ⟨ha0, hb0, hc0⟩ := h.ne_zero
  rw [Polynomial.natDegree_mul (mul_ne_zero ha0 hb0) hc0, Polynomial.natDegree_mul ha0 hb0]
  rcases h.2.2 with hda | hdb | hdc
  · have := one_le_natDegree_of_derivative_ne_zero hda; omega
  · have := one_le_natDegree_of_derivative_ne_zero hdb; omega
  · have := one_le_natDegree_of_derivative_ne_zero hdc; omega

/-- **Mason–Stothers WAM bound**: for every polynomial ABC triple `(a, b, c)` over a field `K`,
$\mathfrak{W}(abc, 1) \le 3$ (and in fact $< 3$). -/
theorem polyWamOne_lt_three_of_isPolyABCTriple {a b c : K[X]} (h : IsPolyABCTriple a b c) :
    polyWamOne (a * b * c) < 3 := by
  classical
  obtain ⟨ha0, hb0, hc0⟩ := h.ne_zero
  have hnc0 : -c ≠ 0 := neg_ne_zero.mpr hc0
  have hsum : a + b + (-c) = 0 := by linear_combination h.2.1
  have habc_ms := Polynomial.abc ha0 hb0 hnc0 h.1 hsum
  have hdeg_pos : 1 ≤ (a * b * c).natDegree := h.one_le_natDegree_mul
  have hrad_eq : UniqueFactorizationMonoid.radical (a * b * (-c)) =
      UniqueFactorizationMonoid.radical (a * b * c) := by
    have hmul : a * b * (-c) = (a * b * c) * (-1) := by ring
    rw [hmul, UniqueFactorizationMonoid.radical_mul_of_isUnit_right isUnit_one.neg]
  rcases habc_ms with ⟨hdega, hdegb, hdegc⟩ | ⟨hda, hdb, hdc⟩
  · rw [hrad_eq] at hdega hdegb hdegc
    rw [Polynomial.natDegree_neg] at hdegc
    have habc_deg : (a * b * c).natDegree = a.natDegree + b.natDegree + c.natDegree := by
      rw [Polynomial.natDegree_mul (mul_ne_zero ha0 hb0) hc0, Polynomial.natDegree_mul ha0 hb0]
    have hlt_nat : (a * b * c).natDegree <
        3 * (UniqueFactorizationMonoid.radical (a * b * c)).natDegree := by
      omega
    have hrad_pos : 0 < (UniqueFactorizationMonoid.radical (a * b * c)).natDegree := by omega
    rw [polyWamOne_eq_natDegree_div_natDegree_radical hdeg_pos,
      div_lt_iff₀ (by exact_mod_cast hrad_pos)]
    exact_mod_cast hlt_nat
  · exfalso
    rcases h.2.2 with h1 | h2 | h3
    · exact h1 hda
    · exact h2 hdb
    · rw [Polynomial.derivative_neg, neg_eq_zero] at hdc
      exact h3 hdc

/-- For every polynomial ABC triple `(a, b, c)` over a field `K`, $\mathfrak{W}(abc, 1) \le 3$. -/
theorem polyWamOne_le_three_of_isPolyABCTriple {a b c : K[X]} (h : IsPolyABCTriple a b c) :
    polyWamOne (a * b * c) ≤ 3 :=
  (polyWamOne_lt_three_of_isPolyABCTriple h).le

end PolynomialWam

end Papers.arxiv_2510_06993

end
