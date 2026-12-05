module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "Primes in LCM
   recurrences", arXiv:2510.18891 (v3), https://arxiv.org/abs/2510.18891v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Prime.GoldbachTwin
public import PaperLib.NumberTheory.Sieve.ProgressionTwinSieve
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Papers.arxiv_2510_18891.TwinVariant

import PaperLib.NumberTheory.RomanoffSumset.Basic
import PaperLib.NumberTheory.Sieve.LogIntegralEquidistribution
import PaperLib.NumberTheory.Sieve.TypeIIPerron
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2510_18891.Basic

/-!
# Conditional Density-1 Theorem for the $K = 2$ LCM Recurrence

Formalization of the conditional density-1 theorem for the $K = 2$ LCM recurrence $x_1 = 1$,
$x_n = 2 x_{n-1} + \mathrm{lcm}(n, x_{n-1})$, and $c_n = n / \gcd(n, x_{n-1})$ from Benoît Cloitre,
*Primes in LCM recurrences* (`arXiv:2510.18891v3`), Section 6.6 (`subsec:k2density`) and
Section 1.3 (`thm:k2-intro`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_18891.PrimeDetectionHypothesis`: the prime-index detection hypothesis
  for $c_q$ at primes $q \ge 5$, together with its implication from `ConjectureC1`.
- `Papers.arxiv_2510_18891.k2GuaranteedStock`,
  `Papers.arxiv_2510_18891.k2GuaranteedStock_dvd_k2Seq`: the $K = 2$ guaranteed prime-step
  stock $\tilde C_N = \prod_{3 \le q \le N,\, q \in \mathbb{P},\, q - 2 \notin \mathbb{P}} (q + 2)$
  and its divisibility into $x_N$.
- `Papers.arxiv_2510_18891.k2OneHitStock`, `Papers.arxiv_2510_18891.k2OneHitDeficit`,
  `Papers.arxiv_2510_18891.k2OneHitCompanion`,
  `Papers.arxiv_2510_18891.ordCompl_two_k2Inc_dvd_k2OneHitCompanion`,
  `Papers.arxiv_2510_18891.k2OddTotalDeficit`,
  `Papers.arxiv_2510_18891.k2Inc_eq_one_or_prime_of_k2OddTotalDeficit_le_one`: the $K = 2$
  $1$-hit stock $\tilde S_p(N)$, deficit $\tilde\delta_p(n)$, companion $\tilde B_n$, odd-part
  divisibility chain, and deficit criterion.
- `Papers.arxiv_2510_18891.exists_twinPrimesModCount_odd_prime_neg_two_le`: uniform
  Selberg-sieve upper bound for $\Pi_2(x; p, -2)$ at odd primes $p$.
- `Papers.arxiv_2510_18891.hasAsymptoticDensity_k2Inc_one_or_prime`: the conditional
  density-1 theorem under `PrimeDetectionHypothesis`.

## Source correspondence

- `Primes_LCM_V3.tex` (`arXiv:2510.18891v3`, Sections 1.3 and 6.6):
  - `\label{hyp:detect}`: `PrimeDetectionHypothesis`, `primeDetectionHypothesis_of_conjectureC1`,
    `k2Inc_eq_self_of_primeDetectionHypothesis`.
  - `\label{def:stock-k2}`: `k2GuaranteedStock`, `k2GuaranteedStock_dvd_k2Seq`.
  - `\label{lem:chain-k2}`: `k2OneHitStock`, `k2OneHitDeficit`, `k2OneHitCompanion`,
    `ordCompl_two_k2Inc_dvd_k2OneHitCompanion`.
  - `\label{cor:odd-deficit-k2}`: `k2OddTotalDeficit`,
    `ordCompl_two_k2Inc_eq_one_or_prime_of_k2OddTotalDeficit_le_one`,
    `k2Inc_eq_one_or_prime_of_k2OddTotalDeficit_le_one`.
  - `\label{thm:twin-selberg}`: `twinPrimesModCount_neg_two_eq`,
    `exists_twinPrimesModCount_odd_prime_neg_two_le`.
  - `\label{thm:density-k2}`, `\label{thm:k2-intro}`:
    `hasAsymptoticDensity_k2Inc_one_or_prime`, `k2_intro`.
  - `\label{rem:twin-finite}`: `eventually_k2Inc_prime_eq_self_of_finite_twinPrimes`,
    `infinite_prime_k2Inc_eq_one_of_twinPrimeConjecture`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_18891

open Finset

/-! ### Prime-Index Detection Hypothesis -/

/-- Prime-index detection hypothesis for the $K = 2$ recurrence: for every prime $q \ge 5$,
$c_q \in \{1, q\}$ and $c_q = 1 \iff q - 2 \in \mathbb{P}$ and $q \ne 7$. -/
@[expose] def PrimeDetectionHypothesis : Prop :=
  ∀ q : ℕ, 5 ≤ q → q.Prime →
    (k2Inc q = 1 ∨ k2Inc q = q) ∧ (k2Inc q = 1 ↔ (q - 2).Prime ∧ q ≠ 7)

/-- Definitional unfolding of `PrimeDetectionHypothesis`. -/
theorem primeDetectionHypothesis_def :
    PrimeDetectionHypothesis =
      (∀ q : ℕ, 5 ≤ q → q.Prime →
        (k2Inc q = 1 ∨ k2Inc q = q) ∧ (k2Inc q = 1 ↔ (q - 2).Prime ∧ q ≠ 7)) := rfl

/-- Characterization of `PrimeDetectionHypothesis`. -/
@[simp, grind =]
theorem primeDetectionHypothesis_iff :
    PrimeDetectionHypothesis ↔
      ∀ q : ℕ, 5 ≤ q → q.Prime →
        (k2Inc q = 1 ∨ k2Inc q = q) ∧ (k2Inc q = 1 ↔ (q - 2).Prime ∧ q ≠ 7) := Iff.rfl

/-- `ConjectureC1` implies `PrimeDetectionHypothesis`. -/
theorem primeDetectionHypothesis_of_conjectureC1 (hC1 : ConjectureC1) :
    PrimeDetectionHypothesis := fun _ hq5 hq ↦
  ⟨k2Inc_prime_eq_one_or_self hq, k2Inc_prime_eq_one_iff hC1 hq5 hq⟩

/-- Value of the $K = 2$ multiplicative increment at $3$: $c_3 = 3$. -/
theorem k2Inc_three : k2Inc 3 = 3 := by decide

/-- Under `PrimeDetectionHypothesis`, every prime $q \ge 3$ such that $q - 2$ is not prime
satisfies $c_q = q$. -/
theorem k2Inc_eq_self_of_primeDetectionHypothesis (hdet : PrimeDetectionHypothesis) {q : ℕ}
    (hq3 : 3 ≤ q) (hq : q.Prime) (hnot : ¬ (q - 2).Prime) : k2Inc q = q := by
  rcases eq_or_lt_of_le hq3 with rfl | hgt3
  · exact k2Inc_three
  · have hq5 : 5 ≤ q := by
      have hne4 : q ≠ 4 := by
        rintro rfl
        exact (by decide : ¬ Nat.Prime 4) hq
      omega
    obtain ⟨hor, hiff⟩ := hdet q hq5 hq
    refine hor.resolve_left fun h1 ↦ hnot (hiff.mp h1).1

/-- If there are only finitely many twin primes, then under `PrimeDetectionHypothesis` one has
$c_q = q$ for all sufficiently large primes $q$. -/
theorem eventually_k2Inc_prime_eq_self_of_finite_twinPrimes (hdet : PrimeDetectionHypothesis)
    (hfin : {p : ℕ | p.Prime ∧ (p + 2).Prime}.Finite) :
    ∃ P₀ : ℕ, ∀ q : ℕ, P₀ ≤ q → q.Prime → k2Inc q = q := by
  classical
  let F : Finset ℕ := hfin.toFinset
  refine ⟨F.sup id + 5, fun q hqP hq ↦ ?_⟩
  refine k2Inc_eq_self_of_primeDetectionHypothesis hdet (by omega) hq fun hq2 ↦ ?_
  have hmem : q - 2 ∈ F := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hq2, by rwa [show q - 2 + 2 = q by omega]⟩
  have hle : q - 2 ≤ F.sup id := Finset.le_sup (f := id) hmem
  omega

/-- Conversely, if there are infinitely many twin primes, then under `PrimeDetectionHypothesis`
there are infinitely many primes $q$ with $c_q = 1$. -/
theorem infinite_prime_k2Inc_eq_one_of_twinPrimeConjecture (hdet : PrimeDetectionHypothesis)
    (htwin : PaperLib.Nat.TwinPrimeConjecture) : {q : ℕ | q.Prime ∧ k2Inc q = 1}.Infinite := by
  classical
  rw [← Set.not_finite]
  intro hfin
  let F : Finset ℕ := hfin.toFinset
  obtain ⟨p, hp_ge, hp, hp2⟩ :=
    PaperLib.Nat.twinPrimeConjecture_iff_forall.mp htwin (F.sup id + 6)
  have hq1 : k2Inc (p + 2) = 1 := by
    have hsub : (p + 2 - 2).Prime := by
      rw [Nat.add_sub_cancel]
      exact hp
    exact (hdet (p + 2) (by omega) hp2).2.mpr ⟨hsub, by omega⟩
  have hmem : p + 2 ∈ F := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hp2, hq1⟩
  have hle : p + 2 ≤ F.sup id := Finset.le_sup (f := id) hmem
  omega

/-! ### The $K = 2$ Guaranteed Stock and Companion–Sieve Chain -/

/-- The guaranteed $K = 2$ prime-step stock
$\tilde C_N = \prod_{3 \le q \le N,\, q \in \mathbb{P},\, q - 2 \notin \mathbb{P}} (q + 2)$. -/
@[expose] def k2GuaranteedStock (N : ℕ) : ℕ :=
  ∏ q ∈ (Finset.Icc 3 N).filter (fun q : ℕ ↦ q.Prime ∧ ¬ (q - 2).Prime), (q + 2)

/-- Definitional unfolding of `k2GuaranteedStock`. -/
lemma k2GuaranteedStock_def (N : ℕ) :
    k2GuaranteedStock N =
      ∏ q ∈ (Finset.Icc 3 N).filter (fun q : ℕ ↦ q.Prime ∧ ¬ (q - 2).Prime), (q + 2) := rfl

/-- Value of `k2GuaranteedStock` at $0$. -/
@[simp, grind =]
lemma k2GuaranteedStock_zero : k2GuaranteedStock 0 = 1 := by decide

/-- Value of `k2GuaranteedStock` at $1$. -/
@[simp, grind =]
lemma k2GuaranteedStock_one : k2GuaranteedStock 1 = 1 := by decide

/-- Value of `k2GuaranteedStock` at $2$. -/
@[simp, grind =]
lemma k2GuaranteedStock_two : k2GuaranteedStock 2 = 1 := by decide

/-- Positivity of `k2GuaranteedStock N` for all $N$. -/
lemma k2GuaranteedStock_pos (N : ℕ) : 0 < k2GuaranteedStock N := by
  rw [k2GuaranteedStock_def]
  exact Finset.prod_pos fun _ _ ↦ Nat.succ_pos _

/-- Divisibility of the $K = 2$ LCM sequence by the guaranteed stock: $\tilde C_N \mid x_N$ for
every $N \ge 3$ under `PrimeDetectionHypothesis`. -/
theorem k2GuaranteedStock_dvd_k2Seq (hdet : PrimeDetectionHypothesis) {N : ℕ} (hN : 3 ≤ N) :
    k2GuaranteedStock N ∣ k2Seq N := by
  rw [k2GuaranteedStock_def, k2Seq_eq_prod_Icc (by omega)]
  let S := (Finset.Icc 3 N).filter (fun q : ℕ ↦ q.Prime ∧ ¬ (q - 2).Prime)
  have hsub : S ⊆ Finset.Icc 2 N := fun q hq ↦ by
    have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    exact Finset.mem_Icc.mpr ⟨by omega, hIcc.2⟩
  have hprod : (∏ q ∈ S, (q + 2)) = ∏ q ∈ S, (2 + k2Inc q) := by
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rcases Finset.mem_filter.mp hq with ⟨hqIcc, hqp, hq2⟩
    have hq3 : 3 ≤ q := (Finset.mem_Icc.mp hqIcc).1
    rw [k2Inc_eq_self_of_primeDetectionHypothesis hdet hq3 hqp hq2, add_comm]
  rw [hprod]
  exact Finset.prod_dvd_prod_of_subset S (Finset.Icc 2 N) (fun k ↦ 2 + k2Inc k) hsub

/-- The $K = 2$ $1$-hit stock
$\tilde S_p(N) = \#\{q \le N : q \in \mathbb{P},\, q \equiv -2 \pmod p,\,
q - 2 \notin \mathbb{P}\}$. -/
@[expose] def k2OneHitStock (p N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter
    (fun q : ℕ ↦ q.Prime ∧ (q : ℤ) ≡ -2 [ZMOD (p : ℤ)] ∧ ¬ (q - 2).Prime)).card

/-- Definitional unfolding of `k2OneHitStock`. -/
lemma k2OneHitStock_def (p N : ℕ) :
    k2OneHitStock p N =
      ((Finset.Icc 1 N).filter
        (fun q : ℕ ↦ q.Prime ∧ (q : ℤ) ≡ -2 [ZMOD (p : ℤ)] ∧ ¬ (q - 2).Prime)).card := rfl

/-- Divisibility characterization of `k2OneHitStock` using $p \mid q + 2$. -/
lemma k2OneHitStock_eq_card_filter_dvd (p N : ℕ) :
    k2OneHitStock p N =
      ((Finset.Icc 1 N).filter (fun q : ℕ ↦ q.Prime ∧ p ∣ q + 2 ∧ ¬ (q - 2).Prime)).card := by
  rw [k2OneHitStock_def]
  congr 1
  ext q
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [Int.modEq_iff_dvd]
  have hsub : (-2 : ℤ) - (q : ℤ) = -((q + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [hsub, dvd_neg, Int.natCast_dvd_natCast]

/-- Monotonicity of `k2OneHitStock` in $N$. -/
lemma k2OneHitStock_mono (p : ℕ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    k2OneHitStock p N₁ ≤ k2OneHitStock p N₂ := by
  rw [k2OneHitStock_def, k2OneHitStock_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hN))

/-- Exact partition identity $\tilde S_p(N) + \Pi_2(N; p, -2) = \pi(N; p, -2)$. -/
lemma k2OneHitStock_add_twinPrimesModCount (p N : ℕ) :
    k2OneHitStock p N + Nat.twinPrimesModCount (N : ℝ) p (-2) =
      Nat.primeCountingMod (N : ℝ) p (-2) := by
  rw [k2OneHitStock_def, Nat.twinPrimesModCount_def, Nat.primeCountingMod_def,
    Nat.floor_natCast]
  have hIoc : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext q; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hIoc]
  let A := (Finset.Icc 1 N).filter (fun q : ℕ ↦ q.Prime ∧ (q : ℤ) ≡ -2 [ZMOD (p : ℤ)])
  have h1 : (Finset.Icc 1 N).filter
      (fun q : ℕ ↦ q.Prime ∧ (q : ℤ) ≡ -2 [ZMOD (p : ℤ)] ∧ ¬ (q - 2).Prime) =
      A.filter (fun q : ℕ ↦ ¬ (q - 2).Prime) := by
    ext q; simp only [A, Finset.mem_filter]; tauto
  have h2 : (Finset.Icc 1 N).filter
      (fun q : ℕ ↦ Nat.IsTwinPrimeLarger q ∧ (q : ℤ) ≡ -2 [ZMOD (p : ℤ)]) =
      A.filter (fun q : ℕ ↦ (q - 2).Prime) := by
    ext q; simp only [A, Finset.mem_filter, Nat.isTwinPrimeLarger_iff]; tauto
  rw [h1, h2, add_comm]
  exact Finset.card_filter_add_card_filter_not (s := A) (p := fun q : ℕ ↦ (q - 2).Prime)

/-- Exact subtraction identity $\tilde S_p(N) = \pi(N; p, -2) - \Pi_2(N; p, -2)$. -/
lemma k2OneHitStock_eq_primeCountingMod_sub_twinPrimesModCount (p N : ℕ) :
    k2OneHitStock p N =
      Nat.primeCountingMod (N : ℝ) p (-2) - Nat.twinPrimesModCount (N : ℝ) p (-2) := by
  have h := k2OneHitStock_add_twinPrimesModCount p N
  omega

/-- The $K = 2$ $1$-hit deficit $\tilde\delta_p(n) = \max\{0, v_p(n) - \tilde S_p(n - 1)\}$. -/
@[expose] def k2OneHitDeficit (p n : ℕ) : ℕ :=
  n.factorization p - k2OneHitStock p (n - 1)

/-- Definitional unfolding of `k2OneHitDeficit`. -/
lemma k2OneHitDeficit_def (p n : ℕ) :
    k2OneHitDeficit p n = n.factorization p - k2OneHitStock p (n - 1) := rfl

/-- Integer-cast identity showing `k2OneHitDeficit p n = \max(0, v_p(n) - \tilde S_p(n - 1))`. -/
lemma k2OneHitDeficit_coe_int (p n : ℕ) :
    (k2OneHitDeficit p n : ℤ) =
      max 0 ((n.factorization p : ℤ) - (k2OneHitStock p (n - 1) : ℤ)) := by
  rw [k2OneHitDeficit_def]
  omega

/-- Vanishing of `k2OneHitDeficit p n` outside `n.primeFactors`. -/
lemma k2OneHitDeficit_eq_zero_of_not_mem_primeFactors {p n : ℕ} (hp : p ∉ n.primeFactors) :
    k2OneHitDeficit p n = 0 := by
  have hfac : n.factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ hp)
  rw [k2OneHitDeficit_def, hfac, Nat.zero_sub]

/-- Upper bound `k2OneHitDeficit p n ≤ n.factorization p`. -/
lemma k2OneHitDeficit_le_factorization (p n : ℕ) :
    k2OneHitDeficit p n ≤ n.factorization p := by
  rw [k2OneHitDeficit_def]
  exact Nat.sub_le _ _

/-- The $K = 2$ $1$-hit companion $\tilde B_n = \prod_{p \text{ odd}} p^{\tilde\delta_p(n)}$. -/
@[expose] def k2OneHitCompanion (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ p ≠ 2), p ^ k2OneHitDeficit p n

/-- Definitional unfolding of `k2OneHitCompanion`. -/
lemma k2OneHitCompanion_def (n : ℕ) :
    k2OneHitCompanion n =
      ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ p ≠ 2), p ^ k2OneHitDeficit p n := rfl

/-- Positivity of `k2OneHitCompanion n`. -/
lemma k2OneHitCompanion_pos (n : ℕ) : 0 < k2OneHitCompanion n := by
  rw [k2OneHitCompanion_def]
  exact Finset.prod_pos fun p hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

/-- Divisibility $\tilde B_n \mid n$. -/
lemma k2OneHitCompanion_dvd (n : ℕ) : k2OneHitCompanion n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  rw [k2OneHitCompanion_def]
  calc (∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ p ≠ 2), p ^ k2OneHitDeficit p n)
      ∣ ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ p ≠ 2), p ^ n.factorization p :=
        Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦
          Nat.pow_dvd_pow p (k2OneHitDeficit_le_factorization p n)
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    _ = n := by
        have hprod := Nat.prod_factorization_pow_eq_self hn
        rwa [Finsupp.prod, Nat.support_factorization] at hprod

/-- Exact prime-power factorization of `k2OneHitCompanion n` at every prime $p$. -/
lemma factorization_k2OneHitCompanion (n p : ℕ) :
    (k2OneHitCompanion n).factorization p = if p ≠ 2 then k2OneHitDeficit p n else 0 := by
  rw [k2OneHitCompanion_def, Nat.factorization_prod (fun q hq ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero)]
  rw [Finsupp.finsetSum_apply]
  have hterm : ∀ q ∈ n.primeFactors.filter (fun p : ℕ ↦ p ≠ 2),
      (q ^ k2OneHitDeficit q n).factorization p =
        if q = p then k2OneHitDeficit q n else 0 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    rw [Nat.factorization_pow, hqp.factorization]
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    split_ifs with hqp_eq <;> simp [hqp_eq]
  rw [Finset.sum_congr rfl hterm]
  by_cases hp2 : p ≠ 2
  · rw [ite_eq_left hp2]
    by_cases hp : p ∈ n.primeFactors
    · have hpmem : p ∈ n.primeFactors.filter (fun q : ℕ ↦ q ≠ 2) :=
        Finset.mem_filter.mpr ⟨hp, hp2⟩
      simp [hpmem]
    · have hpnot : p ∉ n.primeFactors.filter (fun q : ℕ ↦ q ≠ 2) := fun h ↦
        hp (Finset.mem_filter.mp h).1
      simp [hpnot, k2OneHitDeficit_eq_zero_of_not_mem_primeFactors hp]
  · rw [ite_eq_right hp2]
    have hpnot : p ∉ n.primeFactors.filter (fun q : ℕ ↦ q ≠ 2) := fun h ↦
      hp2 (Finset.mem_filter.mp h).2
    simp [hpnot]

private lemma k2OneHitStock_le_factorization_k2GuaranteedStock {p m : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : k2OneHitStock p m ≤ (k2GuaranteedStock m).factorization p := by
  rw [k2OneHitStock_def, k2GuaranteedStock_def,
    Nat.factorization_prod (fun q _ ↦ by omega)]
  rw [Finsupp.finsetSum_apply]
  let S := (Finset.Icc 3 m).filter (fun q : ℕ ↦ q.Prime ∧ ¬ (q - 2).Prime)
  let T := (Finset.Icc 1 m).filter
    (fun q : ℕ ↦ q.Prime ∧ (q : ℤ) ≡ -2 [ZMOD (p : ℤ)] ∧ ¬ (q - 2).Prime)
  have hTS : T ⊆ S := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hqI, hqp, hmod, hnot⟩
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      have hpdvd : (p : ℤ) ∣ (4 : ℤ) := by
        have hd := Int.ModEq.dvd hmod.symm
        simpa [show ((2 : ℕ) : ℤ) - (-2 : ℤ) = 4 by norm_num] using hd
      have hpdvd_nat : p ∣ 4 := Int.natCast_dvd_natCast.mp hpdvd
      have h2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hpdvd_nat)
      exact hp2 (((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hp.ne_one)
    have hq2 := hqp.two_le
    have hq1 := (Finset.mem_Icc.mp hqI).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hq1⟩, hqp, hnot⟩
  have hpt : ∀ q ∈ T, 1 ≤ (q + 2).factorization p := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨_, _, hmod, _⟩
    have hp_dvd_int : (p : ℤ) ∣ ((q + 2 : ℕ) : ℤ) := by
      have hd := Int.ModEq.dvd hmod.symm
      have : ((q : ℤ) - (-2 : ℤ)) = ((q + 2 : ℕ) : ℤ) := by push_cast; ring
      rwa [this] at hd
    have hp_dvd : p ∣ q + 2 := Int.natCast_dvd_natCast.mp hp_dvd_int
    exact hp.factorization_pos_of_dvd (by omega) hp_dvd
  calc T.card
      = ∑ _q ∈ T, 1 := by simp
    _ ≤ ∑ q ∈ T, (q + 2).factorization p := Finset.sum_le_sum hpt
    _ ≤ ∑ q ∈ S, (q + 2).factorization p :=
        Finset.sum_le_sum_of_subset_of_nonneg hTS fun _ _ _ ↦ Nat.zero_le _

/-- The odd part `ordCompl[2] (k2Inc n)` of $c_n$ is odd for every $n \ge 2$. -/
theorem odd_ordCompl_two_k2Inc {n : ℕ} (hn : 2 ≤ n) : Odd (ordCompl[2] (k2Inc n)) := by
  have hc_ne : k2Inc n ≠ 0 := by have := one_le_k2Inc hn; omega
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact Nat.not_dvd_ordCompl Nat.prime_two hc_ne

/-- Odd-part divisibility chain: under `PrimeDetectionHypothesis`, for every $n \ge 2$, the odd
part of $c_n$ divides $\tilde B_n$. -/
theorem ordCompl_two_k2Inc_dvd_k2OneHitCompanion (hdet : PrimeDetectionHypothesis) {n : ℕ}
    (hn : 2 ≤ n) : ordCompl[2] (k2Inc n) ∣ k2OneHitCompanion n := by
  have hc_ne : k2Inc n ≠ 0 := by have := one_le_k2Inc hn; omega
  have hodd_ne : ordCompl[2] (k2Inc n) ≠ 0 := (Nat.ordCompl_pos 2 hc_ne).ne'
  have hcomp_ne : k2OneHitCompanion n ≠ 0 := (k2OneHitCompanion_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hodd_ne hcomp_ne]
  intro p
  by_cases hp : p.Prime
  · by_cases hp2 : p = 2
    · subst hp2
      have hndvd : ¬ 2 ∣ ordCompl[2] (k2Inc n) := Nat.not_dvd_ordCompl Nat.prime_two hc_ne
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
      exact Nat.zero_le _
    · have hfac_odd : (ordCompl[2] (k2Inc n)).factorization p = (k2Inc n).factorization p := by
        have hmul : 2 ^ (k2Inc n).factorization 2 * ordCompl[2] (k2Inc n) = k2Inc n :=
          Nat.ordProj_mul_ordCompl_eq_self (k2Inc n) 2
        have hadd := congrArg (fun m ↦ Nat.factorization m p) hmul
        rw [Nat.factorization_mul (by positivity) hodd_ne, Finsupp.coe_add, Pi.add_apply,
          Nat.factorization_pow, Nat.prime_two.factorization, Finsupp.coe_smul, Pi.smul_apply]
          at hadd
        simpa [hp2] using hadd
      rw [hfac_odd, factorization_k2OneHitCompanion, ite_eq_left hp2, k2OneHitDeficit_def]
      have hcn_le : (k2Inc n).factorization p ≤
          n.factorization p - (k2Seq (n - 1)).factorization p := by
        let g := Nat.gcd n (k2Seq (n - 1))
        have hn_eq : g * k2Inc n = n := by
          rw [k2Inc_def]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        have hg_ne : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
        have hx_ne : k2Seq (n - 1) ≠ 0 := (k2Seq_pos (by omega)).ne'
        have hadd := congrArg (fun m ↦ Nat.factorization m p) hn_eq
        rw [Nat.factorization_mul hg_ne hc_ne, Finsupp.coe_add, Pi.add_apply] at hadd
        have hgcd_fac : g.factorization p =
            min (n.factorization p) ((k2Seq (n - 1)).factorization p) := by
          dsimp [g]; rw [Nat.factorization_gcd (by omega) hx_ne]; rfl
        omega
      have hstock_le : (k2GuaranteedStock (n - 1)).factorization p ≤
          (k2Seq (n - 1)).factorization p := by
        by_cases hn4 : 4 ≤ n
        · exact (Nat.factorization_le_iff_dvd (k2GuaranteedStock_pos _).ne'
            (k2Seq_pos (by omega)).ne').mpr (k2GuaranteedStock_dvd_k2Seq hdet (by omega)) p
        · have hn_le3 : n - 1 ≤ 2 := by omega
          have hC1 : k2GuaranteedStock (n - 1) = 1 := by
            interval_cases (n - 1) <;> simp
          rw [hC1, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
          exact Nat.zero_le _
      have h1hit_le : k2OneHitStock p (n - 1) ≤ (k2Seq (n - 1)).factorization p :=
        (k2OneHitStock_le_factorization_k2GuaranteedStock hp hp2).trans hstock_le
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

/-- Total odd $1$-hit deficit $\sum_{p \text{ odd}} \tilde\delta_p(n)$. -/
@[expose] def k2OddTotalDeficit (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ p ≠ 2), k2OneHitDeficit p n

/-- Definitional unfolding of `k2OddTotalDeficit`. -/
lemma k2OddTotalDeficit_def (n : ℕ) :
    k2OddTotalDeficit n =
      ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ p ≠ 2), k2OneHitDeficit p n := rfl

/-- Summation of `k2OneHitDeficit p n` over any finite superset of odd prime factors of $n$
equals `k2OddTotalDeficit n`. -/
lemma sum_k2OneHitDeficit_eq_k2OddTotalDeficit {n : ℕ} {S : Finset ℕ}
    (hS : n.primeFactors.filter (fun p : ℕ ↦ p ≠ 2) ⊆ S)
    (hS2 : ∀ p ∈ S, p ≠ 2) :
    ∑ p ∈ S, k2OneHitDeficit p n = k2OddTotalDeficit n := by
  rw [k2OddTotalDeficit_def, ← Finset.sum_subset hS]
  intro p hpS hp_not
  have hp_not_pf : p ∉ n.primeFactors := fun hpf ↦
    hp_not (Finset.mem_filter.mpr ⟨hpf, hS2 p hpS⟩)
  exact k2OneHitDeficit_eq_zero_of_not_mem_primeFactors hp_not_pf

private lemma exists_unique_eq_one_of_sum_eq_one {α : Type*}
    {S : Finset α} {f : α → ℕ} (h : ∑ a ∈ S, f a = 1) :
    ∃ a ∈ S, f a = 1 ∧ ∀ b ∈ S, b ≠ a → f b = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at h
  | insert a T haT ih =>
    rw [Finset.sum_insert haT] at h
    rcases Nat.eq_zero_or_pos (f a) with ha0 | ha_pos
    · rw [ha0, zero_add] at h
      obtain ⟨c, hcT, hc1, hother⟩ := ih h
      refine ⟨c, Finset.mem_insert_of_mem hcT, hc1, fun b hb hbc ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbT
      · exact ha0
      · exact hother b hbT hbc
    · have hsum0 : ∑ b ∈ T, f b = 0 := by omega
      have ha1 : f a = 1 := by omega
      rw [Finset.sum_eq_zero_iff] at hsum0
      refine ⟨a, Finset.mem_insert_self a T, ha1, fun b hb hba ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbT
      · exact absurd rfl hba
      · exact hsum0 b hbT

/-- Odd-part deficit criterion: under `PrimeDetectionHypothesis`, if $n \ge 2$ and
$\sum_{p \text{ odd}} \tilde\delta_p(n) \le 1$, then the odd part of $c_n$ lies in $\{1\} \cup
\mathbb{P}$. -/
theorem ordCompl_two_k2Inc_eq_one_or_prime_of_k2OddTotalDeficit_le_one
    (hdet : PrimeDetectionHypothesis) {n : ℕ} (hn : 2 ≤ n) (h : k2OddTotalDeficit n ≤ 1) :
    ordCompl[2] (k2Inc n) = 1 ∨ (ordCompl[2] (k2Inc n)).Prime := by
  have hdvd := ordCompl_two_k2Inc_dvd_k2OneHitCompanion hdet hn
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · rw [k2OddTotalDeficit_def, Finset.sum_eq_zero_iff] at h0
    have hcomp1 : k2OneHitCompanion n = 1 := by
      rw [k2OneHitCompanion_def]
      exact Finset.prod_eq_one fun p hp ↦ by rw [h0 p hp, pow_zero]
    rw [hcomp1, Nat.dvd_one] at hdvd
    exact Or.inl hdvd
  · rw [k2OddTotalDeficit_def] at h1
    obtain ⟨p, hp_mem, hp_eq, hother⟩ := exists_unique_eq_one_of_sum_eq_one h1
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp_mem).1
    have hcomp_p : k2OneHitCompanion n = p := by
      rw [k2OneHitCompanion_def, Finset.prod_eq_single p]
      · rw [hp_eq, pow_one]
      · intro q hq_mem hqp
        rw [hother q hq_mem hqp, pow_zero]
      · intro hp_not
        exact absurd hp_mem hp_not
    rw [hcomp_p] at hdvd
    rcases (Nat.dvd_prime hp_pr).mp hdvd with h_one | h_p
    · exact Or.inl h_one
    · exact Or.inr (h_p ▸ hp_pr)

/-- Full $K = 2$ deficit criterion combining the odd-part criterion with the $2$-adic staircase:
under `PrimeDetectionHypothesis`, if $n \ge 2$ and $\sum_{p \text{ odd}} \tilde\delta_p(n) \le 1$,
then $c_n \in \{1\} \cup \mathbb{P}$. -/
theorem k2Inc_eq_one_or_prime_of_k2OddTotalDeficit_le_one
    (hdet : PrimeDetectionHypothesis) {n : ℕ} (hn : 2 ≤ n) (h : k2OddTotalDeficit n ≤ 1) :
    k2Inc n = 1 ∨ (k2Inc n).Prime := by
  rcases Nat.even_or_odd (k2Inc n) with heven | hodd
  · rw [k2Inc_eq_two_of_even hn heven]
    exact Or.inr Nat.prime_two
  · have hndvd : ¬ 2 ∣ k2Inc n := fun hd ↦ (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)
    have hfac2 : (k2Inc n).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
    have hord : ordCompl[2] (k2Inc n) = k2Inc n := by
      rw [hfac2, pow_zero, Nat.div_one]
    have hres := ordCompl_two_k2Inc_eq_one_or_prime_of_k2OddTotalDeficit_le_one hdet hn h
    rwa [hord] at hres

/-! ### Selberg-Sieve Bound for Twin Primes in Progressions -/

/-- Explicit characterization of `Nat.twinPrimesModCount x p (-2)` matching
$\Pi_2(x; p, -2) = \#\{q \le x : q \in \mathbb{P},\, q - 2 \in \mathbb{P},\,
q \equiv -2 \pmod p\}$. -/
theorem twinPrimesModCount_neg_two_eq (x : ℝ) (p : ℕ) :
    Nat.twinPrimesModCount x p (-2) =
      ((Finset.Icc 1 ⌊x⌋₊).filter
        (fun q : ℕ ↦ q.Prime ∧ (q - 2).Prime ∧ (q : ℤ) ≡ -2 [ZMOD (p : ℤ)])).card := by
  rw [Nat.twinPrimesModCount_def]
  have hIoc : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext q; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hIoc]
  congr 1
  ext q
  simp only [Finset.mem_filter, Nat.isTwinPrimeLarger_iff, and_assoc]

/-- Selberg-sieve upper bound for twin primes in arithmetic progressions $-2 \pmod p$: there
exists an absolute constant $C_0 > 0$ such that for every fixed $B_{\mathrm{tw}} > 0$, uniformly for
sufficiently large $x$ and odd primes $p \le \sqrt{x} / (\log x)^{B_{\mathrm{tw}}}$,
$\Pi_2(x; p, -2) \le \frac{C_0 x}{(p - 1)(\log x)^2}$. -/
theorem exists_twinPrimesModCount_odd_prime_neg_two_le :
    ∃ C₀ > (0 : ℝ), ∀ (B_tw : ℝ), 0 < B_tw → ∃ X₀ : ℝ, 9 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∀ p : ℕ, p.Prime → Odd p → (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B_tw →
        (Nat.twinPrimesModCount x p (-2) : ℝ) ≤
          C₀ * x / (((p - 1 : ℕ) : ℝ) * (Real.log x) ^ 2) := by
  obtain ⟨C₀, hC₀, hbound⟩ := Nat.exists_twinPrimesModCount_prime_le
  exact ⟨C₀, hC₀, fun B_tw hB ↦ ⟨9, le_rfl, fun x hx p hp _ hp_le ↦
    hbound B_tw hB.le x hx p hp hp_le (-2)⟩⟩

/-! ### Conditional Density-1 Theorem for $K = 2$ -/

private lemma isCoprime_neg_two_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsCoprime (-2 : ℤ) (p : ℤ) :=
  ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).isCoprime.neg_left

private lemma factorization_le_two_mul_log {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) {x : ℝ}
    (hnx : (n : ℝ) ≤ x) : (n.factorization p : ℝ) ≤ 2 * Real.log x := by
  have hpow2 : 2 ^ n.factorization p ≤ n :=
    (Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd hn (Nat.ordProj_dvd n p))
  have hcast : ((2 : ℝ) ^ (n.factorization p)) ≤ x :=
    (by exact_mod_cast hpow2 : ((2 : ℝ) ^ (n.factorization p)) ≤ (n : ℝ)).trans hnx
  have hlog := Real.log_le_log (by positivity) hcast
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := Real.half_le_log_two
  nlinarith

private lemma exists_rpow_log_mul_exp_neg_sqrt_le (K c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ X₀ : ℝ, Real.exp 1 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      (Real.log x) ^ K * Real.exp (-c * Real.sqrt (Real.log x)) ≤ δ := by
  let k : ℕ := Nat.ceil (max K 0)
  let m : ℕ := 2 * k
  let M : ℝ := (m.factorial : ℝ) / (c / 2) ^ m
  have hM_pos : 0 < M := by positivity
  let L₀ : ℝ := (2 / c * max (Real.log (M / δ)) 0) ^ 2
  refine ⟨max (Real.exp 1) (Real.exp L₀), le_max_left _ _, fun x hx ↦ ?_⟩
  have hexp1 : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
  have hexpL : Real.exp L₀ ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hexp1
  have hlog1 : 1 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp1
  have hL_le : L₀ ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos L₀) hexpL
  let s : ℝ := Real.sqrt (Real.log x)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hpow_le : (Real.log x) ^ K ≤ s ^ m := by
    have hk_le : K ≤ (k : ℝ) := (le_max_left K 0).trans (Nat.le_ceil _)
    have h1 : (Real.log x) ^ K ≤ (Real.log x) ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 hk_le
    rw [Real.rpow_natCast] at h1
    have hs2 : s ^ 2 = Real.log x := Real.sq_sqrt (by linarith)
    have hsm : s ^ m = (Real.log x) ^ k := by
      dsimp [m]
      rw [pow_mul, hs2]
    rwa [hsm]
  have hfact : ((c / 2) * s) ^ m / (m.factorial : ℝ) ≤ Real.exp ((c / 2) * s) :=
    Real.pow_div_factorial_le_exp ((c / 2) * s) (by positivity) m
  have hM_bound : s ^ m * Real.exp (-(c / 2) * s) ≤ M := by
    have hexp_pos : 0 < Real.exp ((c / 2) * s) := Real.exp_pos _
    have h1 : s ^ m ≤ M * Real.exp ((c / 2) * s) := by
      rw [mul_pow] at hfact
      have hmul := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hfact
      dsimp [M]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith [show (c / 2) ^ m * s ^ m = s ^ m * (c / 2) ^ m by ring,
        show Real.exp ((c / 2) * s) * (m.factorial : ℝ) =
          (m.factorial : ℝ) * Real.exp ((c / 2) * s) by ring]
    rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ hexp_pos]
    exact h1
  have hs_ge : 2 / c * max (Real.log (M / δ)) 0 ≤ s := by
    have hnn : 0 ≤ 2 / c * max (Real.log (M / δ)) 0 := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hL_le
  have hexp_tail : Real.exp (-(c / 2) * s) ≤ δ / M := by
    have harg : -(c / 2) * s ≤ Real.log (δ / M) := by
      have h1 : Real.log (M / δ) ≤ (c / 2) * s := by
        have hmul := mul_le_mul_of_nonneg_left hs_ge (by positivity : 0 ≤ c / 2)
        have hc2 : (c / 2) * (2 / c) = 1 := by field_simp [hc.ne']
        calc Real.log (M / δ) ≤ max (Real.log (M / δ)) 0 := le_max_left _ _
          _ = (c / 2) * (2 / c * max (Real.log (M / δ)) 0) := by
              rw [← mul_assoc, hc2, one_mul]
          _ ≤ (c / 2) * s := hmul
      have hlog_inv : Real.log (δ / M) = -Real.log (M / δ) := by
        rw [Real.log_div hδ.ne' hM_pos.ne', Real.log_div hM_pos.ne' hδ.ne']
        ring
      linarith
    exact (Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log (div_pos hδ hM_pos))
  have hexp_split : Real.exp (-c * s) = Real.exp (-(c / 2) * s) * Real.exp (-(c / 2) * s) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (Real.log x) ^ K * Real.exp (-c * s)
      ≤ (s ^ m * Real.exp (-(c / 2) * s)) * Real.exp (-(c / 2) * s) := by
        rw [hexp_split, mul_assoc]
        gcongr
    _ ≤ M * (δ / M) := mul_le_mul hM_bound hexp_tail (Real.exp_pos _).le hM_pos.le
    _ = δ := mul_div_cancel₀ δ hM_pos.ne'

private lemma small_odd_prime_k2OneHitDeficit_eq_zero {B : ℝ} (hB : 0 < B) :
    ∃ X₁ : ℝ, Real.exp (Real.exp 1) ≤ X₁ ∧ ∀ x : ℝ, X₁ ≤ x →
      ∀ n : ℕ, Real.sqrt x ≤ (n : ℝ) → (n : ℝ) ≤ x →
        ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℝ) ≤ (Real.log x) ^ (2 * B + 10) →
          k2OneHitDeficit p n = 0 := by
  obtain ⟨c_sw, hc_sw, hSW_all⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  obtain ⟨C_sw, hC_sw, hSW⟩ := hSW_all (2 * B + 11) (by positivity)
  obtain ⟨C₀, hC₀, hTW⟩ := Nat.exists_twinPrimesModCount_prime_le
  let E : ℝ := 2 * B + 10
  have hE_pos : 0 < E := by positivity
  obtain ⟨X_sw, hX_sw, hthr_sw⟩ := exists_rpow_log_mul_exp_neg_sqrt_le (E + 1) c_sw
    (1 / (8 * C_sw * (4 : ℝ) ^ E)) hc_sw (by positivity)
  obtain ⟨X_tw1, _, hthr_tw1⟩ := Real.exists_threshold_rpow_log_le E (1 / 8) (by norm_num)
  obtain ⟨X_log, _, hthr_log⟩ := Real.exists_threshold_rpow_log_le (E + 2) (1 / 4) (by norm_num)
  let Y₀ : ℝ := max (max 16 (Real.exp (Real.exp 1)))
    (max X_sw (max (Real.exp (8 * C₀)) (Real.exp ((4 : ℝ) ^ E))))
  let X₁ : ℝ := max (max (Y₀ ^ 2 * 4) (max X_tw1 (max X_log ((16 : ℝ) ^ 4))))
    (Real.exp (Real.exp 1))
  refine ⟨X₁, le_max_right _ _, fun x hx n hn_lo hn_hi p hp hp2 hp_le ↦ ?_⟩
  have hX1_Y : Y₀ ^ 2 * 4 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hX1_tw : X_tw1 ≤ x :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx
  have hX1_log : X_log ≤ x :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_left _ _)).trans hx
  have hX1_16 : (16 : ℝ) ^ 4 ≤ x :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_left _ _)).trans hx
  have hY0_16 : 16 ≤ Y₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hY0_ee : Real.exp (Real.exp 1) ≤ Y₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hY0_sw : X_sw ≤ Y₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hY0_tw : Real.exp (8 * C₀) ≤ Y₀ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hY0_E : Real.exp ((4 : ℝ) ^ E) ≤ Y₀ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hx_pos : 0 < x := by linarith
  have hsqrt_ge : 2 * Y₀ ≤ Real.sqrt x := by
    have hsq : (2 * Y₀) ^ 2 ≤ x := by linarith
    exact Real.le_sqrt_of_sq_le hsq
  have hn_ge2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  let N : ℝ := ((n - 1 : ℕ) : ℝ)
  have hN_eq : N = (n : ℝ) - 1 := by
    dsimp [N]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hN_ge_half : Real.sqrt x / 2 ≤ N := by linarith
  have hN_ge_Y0 : Y₀ ≤ N := by linarith
  have hN_16 : 16 ≤ N := hY0_16.trans hN_ge_Y0
  have hN_pos : 0 < N := by linarith
  have hN_ee : Real.exp (Real.exp 1) ≤ N := hY0_ee.trans hN_ge_Y0
  have hlogN_ge1 : 1 ≤ Real.log N := by
    have hee : Real.exp 1 ≤ Real.exp (Real.exp 1) :=
      Real.exp_le_exp.mpr (Real.one_le_exp zero_le_one)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (hee.trans hN_ee)
  have hlogN_pos : 0 < Real.log N := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_le_4logN : Real.log x ≤ 4 * Real.log N := by
    have hlog2_4 : 4 * Real.log 2 ≤ Real.log x := by
      have h16_4 : (2 : ℝ) ^ 16 ≤ x := by norm_num at hX1_16 ⊢; linarith
      have hl := Real.log_le_log (by positivity) h16_4
      rw [Real.log_pow] at hl
      norm_num at hl
      have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      linarith
    have hN_log : Real.log (Real.sqrt x / 2) ≤ Real.log N :=
      Real.log_le_log (by positivity) hN_ge_half
    rw [Real.log_div (Real.sqrt_pos.mpr hx_pos).ne' two_ne_zero,
      Real.log_sqrt hx_pos.le] at hN_log
    linarith
  have hp_rpow_N : (p : ℝ) ≤ (Real.log N) ^ (2 * B + 11) := by
    have hlogN_4E : (4 : ℝ) ^ E ≤ Real.log N := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hY0_E.trans hN_ge_Y0)
    have hp_4N : (p : ℝ) ≤ (4 * Real.log N) ^ E :=
      hp_le.trans (Real.rpow_le_rpow hlogx_pos.le hlogx_le_4logN hE_pos.le)
    rw [Real.mul_rpow (by norm_num) hlogN_pos.le] at hp_4N
    have hpow : (Real.log N) ^ (E + 1) = (Real.log N) ^ E * Real.log N := by
      rw [Real.rpow_add hlogN_pos, Real.rpow_one]
    have hE1 : E + 1 = 2 * B + 11 := by dsimp [E]; ring
    rw [← hE1, hpow]
    calc (p : ℝ) ≤ (4 : ℝ) ^ E * (Real.log N) ^ E := hp_4N
      _ ≤ Real.log N * (Real.log N) ^ E :=
          mul_le_mul_of_nonneg_right hlogN_4E (by positivity)
      _ = (Real.log N) ^ E * Real.log N := mul_comm _ _
  have hx_q14 : 16 ≤ x ^ (1 / 4 : ℝ) := by
    have h1 : ((16 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hX1_16 (by positivity)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have hp_sqrtN : (p : ℝ) ≤ Real.sqrt N / (Real.log N) ^ (0 : ℝ) := by
    rw [Real.rpow_zero, div_one]
    have hx18_le : x ^ (1 / 8 : ℝ) ≤ Real.sqrt N := by
      have hsq_half : x ^ (1 / 4 : ℝ) ≤ N := by
        have hx12 : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = Real.sqrt x := by
          rw [← Real.rpow_add hx_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
            Real.sqrt_eq_rpow]
        have h1 : 2 * x ^ (1 / 4 : ℝ) ≤ Real.sqrt x := by
          rw [← hx12]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      have h := Real.rpow_le_rpow (by positivity) hsq_half (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul hx_pos.le, show (1 / 4 : ℝ) * (1 / 2 : ℝ) = 1 / 8 by norm_num,
        ← Real.sqrt_eq_rpow] at h
      exact h
    exact (hp_le.trans (hthr_tw1 x hX1_tw)).trans hx18_le
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    have := hp.two_le; exact_mod_cast (by omega : 0 < p - 1)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_tot : (p.totient : ℝ) = ((p - 1 : ℕ) : ℝ) := by rw [Nat.totient_prime hp]
  have hli_lb : N / (2 * Real.log N) ≤ TauCeti.Real.logIntegral N := by
    have h1 : N / 2 ≤ N - 2 := by linarith
    calc N / (2 * Real.log N) = (N / 2) / Real.log N := by ring
      _ ≤ (N - 2) / Real.log N := div_le_div_of_nonneg_right h1 hlogN_pos.le
      _ ≤ TauCeti.Real.logIntegral N := TauCeti.Real.le_logIntegral (by linarith)
  have hsw_N :=
    hSW N (by linarith) p hp.one_le hp_rpow_N (-2) (isCoprime_neg_two_of_odd_prime hp hp2)
  rw [hp_tot] at hsw_N
  have hsw_err : C_sw * N * Real.exp (-c_sw * Real.sqrt (Real.log N)) ≤
      (1 / 4) * (TauCeti.Real.logIntegral N / ((p - 1 : ℕ) : ℝ)) := by
    have hmul_p1 : ((p - 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ E * (Real.log N) ^ E := by
      have h1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      exact h1.trans (hp_le.trans (by
        rw [← Real.mul_rpow (by norm_num) hlogN_pos.le]
        exact Real.rpow_le_rpow hlogx_pos.le hlogx_le_4logN hE_pos.le))
    have hthrN := hthr_sw N (hY0_sw.trans hN_ge_Y0)
    have hexp_pos : 0 < Real.exp (-c_sw * Real.sqrt (Real.log N)) := Real.exp_pos _
    have hpowE1 : (Real.log N) ^ (E + 1) = (Real.log N) ^ E * Real.log N := by
      rw [Real.rpow_add hlogN_pos, Real.rpow_one]
    have hbd1 : C_sw * N * Real.exp (-c_sw * Real.sqrt (Real.log N)) * ((p - 1 : ℕ) : ℝ) ≤
        N / (8 * Real.log N) := by
      calc C_sw * N * Real.exp (-c_sw * Real.sqrt (Real.log N)) * ((p - 1 : ℕ) : ℝ)
          ≤ C_sw * N * Real.exp (-c_sw * Real.sqrt (Real.log N)) *
              ((4 : ℝ) ^ E * (Real.log N) ^ E) := by gcongr
        _ = C_sw * (4 : ℝ) ^ E * N / Real.log N *
              ((Real.log N) ^ (E + 1) * Real.exp (-c_sw * Real.sqrt (Real.log N))) := by
            rw [hpowE1]; field_simp [hlogN_pos.ne']
        _ ≤ C_sw * (4 : ℝ) ^ E * N / Real.log N * (1 / (8 * C_sw * (4 : ℝ) ^ E)) := by
            gcongr
        _ = N / (8 * Real.log N) := by field_simp [hC_sw.ne']
    rw [show (1 / 4 : ℝ) * (TauCeti.Real.logIntegral N / ((p - 1 : ℕ) : ℝ)) =
      ((1 / 4 : ℝ) * TauCeti.Real.logIntegral N) / ((p - 1 : ℕ) : ℝ) by ring,
      le_div_iff₀ hp1_pos]
    calc C_sw * N * Real.exp (-c_sw * Real.sqrt (Real.log N)) * ((p - 1 : ℕ) : ℝ)
        ≤ N / (8 * Real.log N) := hbd1
      _ = (1 / 4) * (N / (2 * Real.log N)) := by ring
      _ ≤ (1 / 4) * TauCeti.Real.logIntegral N := by gcongr
  have htw_N := hTW 0 le_rfl N (by linarith) p hp hp_sqrtN (-2)
  have htw_err : C₀ * N / (((p - 1 : ℕ) : ℝ) * (Real.log N) ^ 2) ≤
      (1 / 4) * (TauCeti.Real.logIntegral N / ((p - 1 : ℕ) : ℝ)) := by
    have hlogN_tw : 8 * C₀ ≤ Real.log N := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hY0_tw.trans hN_ge_Y0)
    have hC0_le : C₀ / Real.log N ≤ 1 / 8 := by
      rw [div_le_iff₀ hlogN_pos]; linarith
    calc C₀ * N / (((p - 1 : ℕ) : ℝ) * (Real.log N) ^ 2)
        = (C₀ / Real.log N) * (N / Real.log N) / ((p - 1 : ℕ) : ℝ) := by
          field_simp [hp1_pos.ne', hlogN_pos.ne']
      _ ≤ (1 / 8) * (N / Real.log N) / ((p - 1 : ℕ) : ℝ) := by gcongr
      _ = (1 / 4) * (N / (2 * Real.log N)) / ((p - 1 : ℕ) : ℝ) := by ring
      _ ≤ (1 / 4) * TauCeti.Real.logIntegral N / ((p - 1 : ℕ) : ℝ) := by gcongr
      _ = (1 / 4) * (TauCeti.Real.logIntegral N / ((p - 1 : ℕ) : ℝ)) := by ring
  have hstock_lb : N / (4 * (p : ℝ) * Real.log N) ≤ (k2OneHitStock p (n - 1) : ℝ) := by
    have hpart : (k2OneHitStock p (n - 1) : ℝ) =
        (Nat.primeCountingMod N p (-2) : ℝ) - (Nat.twinPrimesModCount N p (-2) : ℝ) := by
      have heq := k2OneHitStock_add_twinPrimesModCount p (n - 1)
      have hcast : (k2OneHitStock p (n - 1) : ℝ) +
          (Nat.twinPrimesModCount N p (-2) : ℝ) = (Nat.primeCountingMod N p (-2) : ℝ) := by
        dsimp [N]; exact_mod_cast heq
      linarith
    have hsw_lo := (abs_le.mp hsw_N).1
    have hp1_le_p : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
    calc N / (4 * (p : ℝ) * Real.log N)
        = (1 / 2) * ((N / (2 * Real.log N)) / (p : ℝ)) := by ring
      _ ≤ (1 / 2) * (TauCeti.Real.logIntegral N / ((p - 1 : ℕ) : ℝ)) := by
          gcongr
          have hli_nn : 0 ≤ TauCeti.Real.logIntegral N :=
            (div_nonneg hN_pos.le (by positivity : 0 ≤ 2 * Real.log N)).trans hli_lb
          exact hli_nn
      _ ≤ (Nat.primeCountingMod N p (-2) : ℝ) - (Nat.twinPrimesModCount N p (-2) : ℝ) := by
          linarith [hsw_lo, hsw_err, htw_N, htw_err]
      _ = (k2OneHitStock p (n - 1) : ℝ) := hpart.symm
  have hfac_le : (n.factorization p : ℝ) ≤ (k2OneHitStock p (n - 1) : ℝ) := by
    have hlogN_le_logx : Real.log N ≤ Real.log x :=
      Real.log_le_log hN_pos (by linarith)
    have h1 : (n.factorization p : ℝ) * (4 * (p : ℝ) * Real.log N) ≤ N := by
      have hfac := factorization_le_two_mul_log (by omega : 1 ≤ n) hp hn_hi
      have hlogx_E2 : 8 * (Real.log x) ^ (E + 2) ≤ 8 * x ^ (1 / 4 : ℝ) := by
        gcongr; exact hthr_log x hX1_log
      have h8_le_half : 8 * x ^ (1 / 4 : ℝ) ≤ Real.sqrt x / 2 := by
        have hx12 : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = Real.sqrt x := by
          rw [← Real.rpow_add hx_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
            Real.sqrt_eq_rpow]
        have hmul := mul_le_mul_of_nonneg_right hx_q14 (by positivity : 0 ≤ x ^ (1 / 4 : ℝ))
        linarith
      have hpowE2 : (Real.log x) ^ (E + 2) = (Real.log x) ^ E * (Real.log x) ^ 2 := by
        rw [Real.rpow_add hlogx_pos, Real.rpow_two]
      calc (n.factorization p : ℝ) * (4 * (p : ℝ) * Real.log N)
          ≤ (2 * Real.log x) * (4 * (Real.log x) ^ E * Real.log x) := by gcongr
        _ = 8 * (Real.log x) ^ (E + 2) := by rw [hpowE2]; ring
        _ ≤ 8 * x ^ (1 / 4 : ℝ) := hlogx_E2
        _ ≤ Real.sqrt x / 2 := h8_le_half
        _ ≤ N := hN_ge_half
    exact ((le_div_iff₀ (by positivity)).mpr h1).trans hstock_lb
  have hnat : n.factorization p ≤ k2OneHitStock p (n - 1) := by exact_mod_cast hfac_le
  rw [k2OneHitDeficit_def]
  omega

private noncomputable def badMedPrimes (B x : ℝ) : Finset ℕ :=
  let P_small := (Real.log x) ^ (2 * B + 10)
  let Q := Real.sqrt x / (Real.log x) ^ B
  let ε := 1 / (Real.log x) ^ 5
  (Finset.Icc 1 ⌊Q⌋₊).filter (fun p : ℕ ↦
    p.Prime ∧ p ≠ 2 ∧ P_small < (p : ℝ) ∧
      ε * TauCeti.Real.logIntegral x / ((p - 1 : ℕ) : ℝ) <
        Nat.maxPrimeCountingLiModErrorInterval x p)

private noncomputable def badMedSet (B x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ ∃ p ∈ badMedPrimes B x, p ∣ n)

private lemma card_badMedSet_le {B_BV C_BV B x : ℝ} (hB_le : B_BV ≤ B) (hC_BV : 0 < C_BV)
    (hx : 4 ≤ x) (hQ_BV : ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ, Q ≤ Real.sqrt x / (Real.log x) ^ B_BV →
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, Nat.maxPrimeCountingLiModErrorInterval x q ≤
        C_BV * x / (Real.log x) ^ (10 : ℝ)) :
    ((badMedSet B x).card : ℝ) ≤ 2 * C_BV * x / (Real.log x) ^ 4 := by
  let Q := Real.sqrt x / (Real.log x) ^ B
  let ε := 1 / (Real.log x) ^ 5
  have hx_pos : 0 < x := by linarith
  have hlog_ge1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := Real.exp_one_lt_three.le.trans (by linarith)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hlog_pos : 0 < Real.log x := by linarith
  have hQ_le_BV : Q ≤ Real.sqrt x / (Real.log x) ^ B_BV :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg x) (Real.rpow_pos_of_pos hlog_pos B_BV)
      (Real.rpow_le_rpow_of_exponent_le hlog_ge1 hB_le)
  have hBV_x := hQ_BV x (by linarith) Q hQ_le_BV
  have hli_lb : x / (2 * Real.log x) ≤ TauCeti.Real.logIntegral x := by
    calc x / (2 * Real.log x) = (x / 2) / Real.log x := by ring
      _ ≤ (x - 2) / Real.log x := div_le_div_of_nonneg_right (by linarith) hlog_pos.le
      _ ≤ TauCeti.Real.logIntegral x := TauCeti.Real.le_logIntegral (by linarith)
  have heps_li_lb : x / (2 * (Real.log x) ^ 6) ≤ ε * TauCeti.Real.logIntegral x := by
    have h1 : x / (2 * (Real.log x) ^ 6) = ε * (x / (2 * Real.log x)) := by
      dsimp [ε]; field_simp [hlog_pos.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_left hli_lb (by positivity)
  have hpt : ∀ p ∈ badMedPrimes B x,
      ε * TauCeti.Real.logIntegral x * (1 / (p : ℝ)) ≤
        Nat.maxPrimeCountingLiModErrorInterval x p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hpr, _, _, hlt⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
      have := hpr.two_le; exact_mod_cast (by omega : 0 < p - 1)
    have hli_nn : 0 ≤ ε * TauCeti.Real.logIntegral x :=
      mul_nonneg (by positivity) (TauCeti.Real.logIntegral_nonneg (by linarith))
    have hp1_le_p : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
    calc ε * TauCeti.Real.logIntegral x * (1 / (p : ℝ))
        = ε * TauCeti.Real.logIntegral x / (p : ℝ) := by ring
      _ ≤ ε * TauCeti.Real.logIntegral x / ((p - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left hli_nn hp1_pos hp1_le_p
      _ ≤ Nat.maxPrimeCountingLiModErrorInterval x p := hlt.le
  have hsum_inv : ∑ p ∈ badMedPrimes B x, (1 / (p : ℝ)) ≤ 2 * C_BV / (Real.log x) ^ 4 := by
    have hmul_sum : ε * TauCeti.Real.logIntegral x * ∑ p ∈ badMedPrimes B x, (1 / (p : ℝ)) ≤
        C_BV * x / (Real.log x) ^ (10 : ℝ) := by
      calc ε * TauCeti.Real.logIntegral x * ∑ p ∈ badMedPrimes B x, (1 / (p : ℝ))
          = ∑ p ∈ badMedPrimes B x, (ε * TauCeti.Real.logIntegral x * (1 / (p : ℝ))) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ p ∈ badMedPrimes B x, Nat.maxPrimeCountingLiModErrorInterval x p :=
            Finset.sum_le_sum hpt
        _ ≤ ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, Nat.maxPrimeCountingLiModErrorInterval x q :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ Nat.maxPrimeCountingLiModErrorInterval_nonneg x _
        _ ≤ C_BV * x / (Real.log x) ^ (10 : ℝ) := hBV_x
    have h1 : (x / (2 * (Real.log x) ^ 6)) * ∑ p ∈ badMedPrimes B x, (1 / (p : ℝ)) ≤
        C_BV * x / (Real.log x) ^ 10 := by
      have hsum_nn : 0 ≤ ∑ p ∈ badMedPrimes B x, (1 / (p : ℝ)) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      calc (x / (2 * (Real.log x) ^ 6)) * ∑ p ∈ badMedPrimes B x, (1 / (p : ℝ))
          ≤ ε * TauCeti.Real.logIntegral x * ∑ p ∈ badMedPrimes B x, (1 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right heps_li_lb hsum_nn
        _ ≤ C_BV * x / (Real.log x) ^ (10 : ℝ) := hmul_sum
        _ = C_BV * x / (Real.log x) ^ 10 := by rw [← Real.rpow_natCast]; norm_num
    have hden_pos : 0 < x / (2 * (Real.log x) ^ 6) := by positivity
    rw [← le_div_iff₀' hden_pos] at h1
    refine h1.trans_eq ?_
    field_simp [hx_pos.ne', hlog_pos.ne']
  have hsub : badMedSet B x ⊆
      (badMedPrimes B x).biUnion (fun p ↦ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ p ∣ n)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, p, hp, hpn⟩
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hnI, hpn⟩⟩
  calc ((badMedSet B x).card : ℝ)
      ≤ ((badMedPrimes B x).biUnion
          (fun p ↦ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ p ∣ n))).card := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ p ∈ badMedPrimes B x,
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ p ∣ n)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ p ∈ badMedPrimes B x, x / (p : ℝ) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hpr : p.Prime := (Finset.mem_filter.mp hp).2.1
        exact Nat.card_filter_dvd_Icc_le hpr.one_le hx_pos.le
    _ = x * ∑ p ∈ badMedPrimes B x, (1 / (p : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
    _ ≤ x * (2 * C_BV / (Real.log x) ^ 4) :=
        mul_le_mul_of_nonneg_left hsum_inv hx_pos.le
    _ = 2 * C_BV * x / (Real.log x) ^ 4 := by ring

private lemma tendsto_badMedSet_div_zero {B_BV C_BV B : ℝ} (hB_le : B_BV ≤ B) (hC_BV : 0 < C_BV)
    (hQ_BV : ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ, Q ≤ Real.sqrt x / (Real.log x) ^ B_BV →
      ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, Nat.maxPrimeCountingLiModErrorInterval x q ≤
        C_BV * x / (Real.log x) ^ (10 : ℝ)) :
    Filter.Tendsto (fun x : ℝ ↦ ((badMedSet B x).card : ℝ) / x) Filter.atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := 2 * C_BV)).div_atTop
    ((Filter.tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp Real.tendsto_log_atTop))
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx; positivity
  · filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    calc ((badMedSet B x).card : ℝ) / x
        ≤ (2 * C_BV * x / (Real.log x) ^ 4) / x :=
          div_le_div_of_nonneg_right (card_badMedSet_le hB_le hC_BV hx hQ_BV) hx_pos.le
      _ = 2 * C_BV / (Real.log x) ^ 4 := by field_simp [hx_pos.ne']

private lemma logIntegral_eventually_le_two_mul_div_log_k2 :
    ∃ X : ℝ, 4 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      TauCeti.Real.logIntegral x ≤ 2 * x / Real.log x := by
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (TauCeti.Real.tendsto_logIntegral_mul_log_div_atTop.eventually
      (eventually_le_nhds (by norm_num : (1 : ℝ) < 2)))
  refine ⟨max 4 X₀, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith [(le_max_left _ _).trans hx]
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith [(le_max_left _ _).trans hx])
  calc TauCeti.Real.logIntegral x
      = (TauCeti.Real.logIntegral x * Real.log x / x) * (x / Real.log x) := by
        field_simp [hx0.ne', hlogx.ne']
    _ ≤ 2 * (x / Real.log x) :=
        mul_le_mul_of_nonneg_right (hX₀ x ((le_max_right _ _).trans hx)) (by positivity)
    _ = 2 * x / Real.log x := by ring

private lemma good_med_prime_k2OneHitDeficit_eq_zero {B : ℝ} (hB7 : 7 ≤ B) :
    ∃ X₂ : ℝ, 256 ≤ X₂ ∧ ∀ x : ℝ, X₂ ≤ x →
      ∀ n : ℕ, 12 * x / (Real.log x) ^ 5 < (n : ℝ) → (n : ℝ) ≤ x → n ∉ badMedSet B x →
        ∀ p ∈ n.primeFactors, p ≠ 2 → (Real.log x) ^ (2 * B + 10) < (p : ℝ) →
          (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B →
          k2OneHitDeficit p n = 0 := by
  obtain ⟨X_li, _, hli_ub⟩ := logIntegral_eventually_le_two_mul_div_log_k2
  obtain ⟨X_r2, _, hr2⟩ := Real.exists_threshold_rpow_log_le 5 (1 / 2) (by norm_num)
  let C_tw : ℝ := 36 * (2 : ℝ) ^ 20
  let X₂ : ℝ := max (max 256 X_li) (max X_r2 (Real.exp (max (4 * C_tw) 24)))
  refine ⟨X₂, (le_max_left _ _).trans (le_max_left _ _),
    fun x hx n hn_lo hn_hi hnot_bad p hp_pf hp2 hp_lo hp_hi ↦ ?_⟩
  have hx256 : 256 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx_li : X_li ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx_r2 : X_r2 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_exp : Real.exp (max (4 * C_tw) 24) ≤ x :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : max (4 * C_tw) 24 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_exp
  have hlogx_24 : 24 ≤ Real.log x := (le_max_right _ _).trans hlogx_ge
  have hlogx_tw : 4 * C_tw ≤ Real.log x := (le_max_left _ _).trans hlogx_ge
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogx_1 : 1 ≤ Real.log x := by linarith
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_pf
  have hn_ge_sqrt : Real.sqrt x ≤ (n : ℝ) := by
    have hlog5_le : (Real.log x) ^ (5 : ℕ) ≤ x ^ (1 / 2 : ℝ) := by
      simpa [Real.rpow_natCast] using hr2 x hx_r2
    have hsqrt_eq : x ^ (1 / 2 : ℝ) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
    rw [hsqrt_eq] at hlog5_le
    have h1 : Real.sqrt x ≤ 12 * x / (Real.log x) ^ 5 := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.sqrt x * (Real.log x) ^ 5
          ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left hlog5_le (Real.sqrt_nonneg x)
        _ = x := Real.mul_self_sqrt hx_pos.le
        _ ≤ 12 * x := by linarith
    exact h1.trans hn_lo.le
  have h16_sqrt : (16 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hn16 : 16 ≤ n := by exact_mod_cast h16_sqrt.trans hn_ge_sqrt
  let N : ℝ := ((n - 1 : ℕ) : ℝ)
  have hN_eq : N = (n : ℝ) - 1 := by
    dsimp [N]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hN_ge_half_n : (n : ℝ) / 2 ≤ N := by
    have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    linarith
  have hN_ge2 : 2 ≤ N := by
    have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    linarith
  have hN_le_x : N ≤ x := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    have := hp.two_le; exact_mod_cast (by omega : 0 < p - 1)
  have hp_le_Q7 : (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ (7 : ℕ) := by
    rw [← Real.rpow_natCast (Real.log x) 7]
    exact hp_hi.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg x) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hlogx_1 (by simpa using hB7)))
  have hNp_lb : 6 * Real.sqrt x * (Real.log x) ^ 2 ≤ N / (p : ℝ) := by
    have hN_lb : 6 * x / (Real.log x) ^ 5 ≤ N := by
      have h612 : 6 * x / (Real.log x) ^ 5 = (12 * x / (Real.log x) ^ 5) / 2 := by ring
      linarith
    rw [le_div_iff₀ hp_pos]
    calc 6 * Real.sqrt x * (Real.log x) ^ 2 * (p : ℝ)
        ≤ 6 * Real.sqrt x * (Real.log x) ^ 2 * (Real.sqrt x / (Real.log x) ^ (7 : ℕ)) :=
          mul_le_mul_of_nonneg_left hp_le_Q7 (by positivity)
      _ = 6 * (Real.sqrt x * Real.sqrt x) / (Real.log x) ^ 5 := by
          field_simp [hlogx_pos.ne']
      _ = 6 * x / (Real.log x) ^ 5 := by rw [Real.mul_self_sqrt hx_pos.le]
      _ ≤ N := hN_lb
  have h3p_le_N : 3 * (p : ℝ) ≤ N := by
    have h3_le : (3 : ℝ) ≤ 6 * Real.sqrt x * (Real.log x) ^ 2 := by nlinarith
    exact (le_div_iff₀ hp_pos).mp (h3_le.trans hNp_lb)
  have hlog_Np_lb : Real.log x / 3 ≤ Real.log (N / (p : ℝ)) := by
    have h1_6log : (1 : ℝ) ≤ 6 * (Real.log x) ^ 2 := by nlinarith
    have hsqrt_le : Real.sqrt x ≤ 6 * Real.sqrt x * (Real.log x) ^ 2 := by
      calc Real.sqrt x = Real.sqrt x * 1 := (mul_one _).symm
        _ ≤ Real.sqrt x * (6 * (Real.log x) ^ 2) :=
            mul_le_mul_of_nonneg_left h1_6log (Real.sqrt_nonneg x)
        _ = 6 * Real.sqrt x * (Real.log x) ^ 2 := by ring
    have hlog_sqrt : Real.log (Real.sqrt x) = Real.log x / 2 := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos]; ring
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hx_pos) (hsqrt_le.trans hNp_lb)
    linarith
  have htw_bd : (Nat.twinPrimesModCount N p (-2) : ℝ) * ((p - 1 : ℕ) : ℝ) ≤
      TauCeti.Real.logIntegral N / 2 := by
    have htw := Nat.twinPrimesModCount_prime_le_div_sub_one_mul_log_div_sq hp (-2) h3p_le_N
    have hlog_sq : (Real.log x / 3) ^ 2 ≤ (Real.log (N / (p : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlog_Np_lb 2
    have hden_pos : 0 < ((p - 1 : ℕ) : ℝ) * (Real.log x / 3) ^ 2 := by positivity
    have htw2 : (Nat.twinPrimesModCount N p (-2) : ℝ) ≤
        9 * (2 : ℝ) ^ 20 * N / (((p - 1 : ℕ) : ℝ) * (Real.log x) ^ 2) := by
      refine htw.trans ((div_le_div_of_nonneg_left (by positivity) hden_pos
        (mul_le_mul_of_nonneg_left hlog_sq hp1_pos.le)).trans_eq ?_)
      field_simp [hp1_pos.ne', hlogx_pos.ne']; ring
    have hmul_tw := mul_le_mul_of_nonneg_right htw2 hp1_pos.le
    have hsimp_tw : 9 * (2 : ℝ) ^ 20 * N / (((p - 1 : ℕ) : ℝ) * (Real.log x) ^ 2) *
        ((p - 1 : ℕ) : ℝ) = (9 * (2 : ℝ) ^ 20) * N / (Real.log x) ^ 2 := by
      field_simp [hp1_pos.ne', hlogx_pos.ne']
    rw [hsimp_tw] at hmul_tw
    have hli_N_lb : N / (4 * Real.log x) ≤ TauCeti.Real.logIntegral N / 2 := by
      have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
      have hN_div2 : N / 2 ≤ N - 2 := by
        have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
        linarith
      have hli1 : N / (2 * Real.log x) ≤ TauCeti.Real.logIntegral N := by
        calc N / (2 * Real.log x) = (N / 2) / Real.log x := by ring
          _ ≤ (N - 2) / Real.log N :=
              div_le_div₀ (by linarith) hN_div2 hlogN_pos (Real.log_le_log (by linarith) hN_le_x)
          _ ≤ TauCeti.Real.logIntegral N := TauCeti.Real.le_logIntegral hN_ge2
      calc N / (4 * Real.log x) = (N / (2 * Real.log x)) / 2 := by ring
        _ ≤ TauCeti.Real.logIntegral N / 2 := by gcongr
    refine hmul_tw.trans (le_trans ?_ hli_N_lb)
    dsimp [C_tw] at hlogx_tw
    calc (9 * (2 : ℝ) ^ 20) * N / (Real.log x) ^ 2
        = ((36 * (2 : ℝ) ^ 20) / Real.log x) * (N / (4 * Real.log x)) := by
          field_simp [hlogx_pos.ne']; ring
      _ ≤ 1 * (N / (4 * Real.log x)) := by
          gcongr
          rw [div_le_one hlogx_pos]; linarith
      _ = N / (4 * Real.log x) := one_mul _
  have hgood_err : Nat.maxPrimeCountingLiModErrorInterval x p ≤
      (1 / (Real.log x) ^ 5) * TauCeti.Real.logIntegral x / ((p - 1 : ℕ) : ℝ) := by
    by_contra! hbad
    exact hnot_bad (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hn_hi⟩,
      p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, Nat.le_floor hp_hi⟩,
        hp, hp2, hp_lo, hbad⟩, hpdvd⟩)
  by_contra hdef_ne
  have hdef_pos : 0 < k2OneHitDeficit p n := Nat.pos_of_ne_zero hdef_ne
  have hstock_lt : k2OneHitStock p (n - 1) < n.factorization p := by
    rw [k2OneHitDeficit_def] at hdef_pos; omega
  have hstock_le_k : (k2OneHitStock p (n - 1) : ℝ) ≤ (n.factorization p : ℝ) := by
    exact_mod_cast hstock_lt.le
  have hpart : (Nat.primeCountingMod N p (-2) : ℝ) =
      (k2OneHitStock p (n - 1) : ℝ) + (Nat.twinPrimesModCount N p (-2) : ℝ) := by
    dsimp [N]; exact_mod_cast (k2OneHitStock_add_twinPrimesModCount p (n - 1)).symm
  have herr_N := Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval
    hN_ge2 hN_le_x hp.one_le (isCoprime_neg_two_of_odd_prime hp hp2)
  rw [Nat.totient_prime hp] at herr_N
  have hli_sub : TauCeti.Real.logIntegral N / ((p - 1 : ℕ) : ℝ) -
      (Nat.primeCountingMod N p (-2) : ℝ) ≤
      (1 / (Real.log x) ^ 5) * TauCeti.Real.logIntegral x / ((p - 1 : ℕ) : ℝ) := by
    have h1 : TauCeti.Real.logIntegral N / ((p - 1 : ℕ) : ℝ) -
        (Nat.primeCountingMod N p (-2) : ℝ) ≤
        |(Nat.primeCountingMod N p (-2) : ℝ) -
          TauCeti.Real.logIntegral N / ((p - 1 : ℕ) : ℝ)| :=
      by linarith [neg_le_abs ((Nat.primeCountingMod N p (-2) : ℝ) -
        TauCeti.Real.logIntegral N / ((p - 1 : ℕ) : ℝ))]
    exact (h1.trans herr_N).trans hgood_err
  have hmul_li := mul_le_mul_of_nonneg_right hli_sub hp1_pos.le
  rw [sub_mul, div_mul_cancel₀ _ hp1_pos.ne', div_mul_cancel₀ _ hp1_pos.ne'] at hmul_li
  have hhalf_li_le : TauCeti.Real.logIntegral N / 2 ≤
      (n.factorization p : ℝ) * ((p - 1 : ℕ) : ℝ) +
        (1 / (Real.log x) ^ 5) * TauCeti.Real.logIntegral x := by
    have hpi_mul : (Nat.primeCountingMod N p (-2) : ℝ) * ((p - 1 : ℕ) : ℝ) ≤
        (n.factorization p : ℝ) * ((p - 1 : ℕ) : ℝ) + TauCeti.Real.logIntegral N / 2 := by
      rw [hpart, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hstock_le_k hp1_pos.le) htw_bd
    linarith
  have hterm1 : (n.factorization p : ℝ) * ((p - 1 : ℕ) : ℝ) ≤ x / (Real.log x) ^ 6 := by
    have hk_le := factorization_le_two_mul_log (by omega : 1 ≤ n) hp hn_hi
    have hp1_Q7 : ((p - 1 : ℕ) : ℝ) ≤ Real.sqrt x / (Real.log x) ^ (7 : ℕ) :=
      (by exact_mod_cast Nat.sub_le p 1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ)).trans hp_le_Q7
    have h2_sqrt : (2 : ℝ) ≤ Real.sqrt x := by linarith
    have h2_le_x : 2 * Real.sqrt x ≤ x := by
      calc 2 * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
            mul_le_mul_of_nonneg_right h2_sqrt (Real.sqrt_nonneg x)
        _ = x := Real.mul_self_sqrt hx_pos.le
    calc (n.factorization p : ℝ) * ((p - 1 : ℕ) : ℝ)
        ≤ (2 * Real.log x) * (Real.sqrt x / (Real.log x) ^ (7 : ℕ)) :=
          mul_le_mul hk_le hp1_Q7 hp1_pos.le (by positivity)
      _ = (2 * Real.sqrt x) / (Real.log x) ^ 6 := by field_simp [hlogx_pos.ne']
      _ ≤ x / (Real.log x) ^ 6 := by gcongr
  have hterm2 : (1 / (Real.log x) ^ 5) * TauCeti.Real.logIntegral x ≤
      2 * x / (Real.log x) ^ 6 := by
    calc (1 / (Real.log x) ^ 5) * TauCeti.Real.logIntegral x
        ≤ (1 / (Real.log x) ^ 5) * (2 * x / Real.log x) :=
          mul_le_mul_of_nonneg_left (hli_ub x hx_li) (by positivity)
      _ = 2 * x / (Real.log x) ^ 6 := by ring
  have hli_lb_n : (n : ℝ) / (4 * Real.log x) ≤ TauCeti.Real.logIntegral N / 2 := by
    have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
    have hnum_le : (n : ℝ) / 2 ≤ N - 2 := by
      have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      linarith
    have h1 : (n : ℝ) / (2 * Real.log x) ≤ TauCeti.Real.logIntegral N := by
      calc (n : ℝ) / (2 * Real.log x) = ((n : ℝ) / 2) / Real.log x := by ring
        _ ≤ (N - 2) / Real.log N :=
            div_le_div₀ (by positivity) hnum_le hlogN_pos (Real.log_le_log (by linarith) hN_le_x)
        _ ≤ TauCeti.Real.logIntegral N := TauCeti.Real.le_logIntegral hN_ge2
    calc (n : ℝ) / (4 * Real.log x) = ((n : ℝ) / (2 * Real.log x)) / 2 := by ring
      _ ≤ TauCeti.Real.logIntegral N / 2 := by gcongr
  have hn_ub : (n : ℝ) ≤ 12 * x / (Real.log x) ^ 5 := by
    have hdiv : (n : ℝ) / (4 * Real.log x) ≤ 3 * x / (Real.log x) ^ 6 := by
      calc (n : ℝ) / (4 * Real.log x)
          ≤ TauCeti.Real.logIntegral N / 2 := hli_lb_n
        _ ≤ x / (Real.log x) ^ 6 + 2 * x / (Real.log x) ^ 6 :=
            hhalf_li_le.trans (add_le_add hterm1 hterm2)
        _ = 3 * x / (Real.log x) ^ 6 := by ring
    have hmul := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ 4 * Real.log x)
    calc (n : ℝ) = (n : ℝ) / (4 * Real.log x) * (4 * Real.log x) := by
          field_simp [hlogx_pos.ne']
      _ ≤ (3 * x / (Real.log x) ^ 6) * (4 * Real.log x) := hmul
      _ = 12 * x / (Real.log x) ^ 5 := by field_simp [hlogx_pos.ne']; ring
  linarith

private lemma tendsto_rpow_log_div_sqrt_zero_k2 (B : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ B / Real.sqrt x) Filter.atTop (nhds 0) := by
  obtain ⟨X_thr, _, hthr⟩ := Real.exists_threshold_rpow_log_le B (1 / 4) (by norm_num)
  refine squeeze_zero' ?_ ?_
    (tendsto_inv_atTop_zero.comp
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)))
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) B) (Real.sqrt_nonneg x)
  · filter_upwards [Filter.eventually_ge_atTop (max 1 X_thr)] with x hx
    have hx_pos : 0 < x := by linarith [(le_max_left _ _).trans hx]
    have hbd := hthr x ((le_max_right _ _).trans hx)
    have hsq : Real.sqrt x = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
    calc (Real.log x) ^ B / Real.sqrt x
        ≤ x ^ (1 / 4 : ℝ) / (x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) := by rw [hsq]; gcongr
      _ = (x ^ (1 / 4 : ℝ))⁻¹ := by
          have hp : x ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
          field_simp [hp]

private lemma tendsto_one_lt_k2OddTotalDeficit_card_div_zero :
    Filter.Tendsto (fun x : ℝ ↦
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ 1 < k2OddTotalDeficit n)).card : ℝ) / x)
      Filter.atTop (nhds 0) := by
  obtain ⟨B_BV, hB_BV, C_BV, hC_BV, hQ_BV⟩ :=
    Nat.exists_bombieri_vinogradov_primeCountingMod 10 (by norm_num)
  let B : ℝ := max B_BV 7
  have hB_pos : 0 < B := lt_max_of_lt_left hB_BV
  have hB7 : 7 ≤ B := le_max_right B_BV 7
  obtain ⟨X₁, _, hSmall⟩ := small_odd_prime_k2OneHitDeficit_eq_zero hB_pos
  obtain ⟨X₂, _, hGood⟩ := good_med_prime_k2OneHitDeficit_eq_zero hB7
  obtain ⟨C_two, _, hTwo⟩ := exists_card_filter_two_large_primes_dvd_le hB_pos
  obtain ⟨X_q, _, hQ_thr⟩ := Real.exists_threshold_rpow_log_le B (1 / 4) (by norm_num)
  obtain ⟨X_5, _, hr5⟩ := Real.exists_threshold_rpow_log_le 5 (1 / 2) (by norm_num)
  let X_thresh : ℝ := max (max (max X₁ X₂) (Real.exp (Real.exp 1))) (max (max X_q X_5) 256)
  refine squeeze_zero'
    (g := fun x : ℝ ↦ 12 / (Real.log x) ^ 5 + ((badMedSet B x).card : ℝ) / x +
      (Real.log x) ^ B / Real.sqrt x +
      C_two * (Real.log (Real.log x) / Real.log x) ^ 2) ?_ ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx; positivity
  · filter_upwards [Filter.eventually_ge_atTop X_thresh] with x hx
    classical
    have hx1 : X₁ ≤ x :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx
    have hx2 : X₂ ≤ x :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hx
    have hx_ee : Real.exp (Real.exp 1) ≤ x :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hx
    have hx_q : X_q ≤ x :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hx
    have hx_5 : X_5 ≤ x :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hx
    have hx256 : 256 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
    have hx_pos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := by
      have := Real.log_le_log (Real.exp_pos (Real.exp 1)) hx_ee
      rw [Real.log_exp] at this; exact (Real.exp_pos 1).trans_le this
    let Q := Real.sqrt x / (Real.log x) ^ B
    let E_short := Finset.Icc 1 ⌊12 * x / (Real.log x) ^ 5⌋₊
    let E_sq := (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ ↦ ∃ p : ℕ, p.Prime ∧ Q < (p : ℝ) ∧ p ^ 2 ∣ n)
    let E_two := (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ ↦ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
        Q < (p₁ : ℝ) ∧ Q < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n)
    have hsqrt_le_12 : Real.sqrt x ≤ 12 * x / (Real.log x) ^ 5 := by
      have hlog5 : (Real.log x) ^ (5 : ℕ) ≤ Real.sqrt x := by
        rw [Real.sqrt_eq_rpow]; simpa [Real.rpow_natCast] using hr5 x hx_5
      rw [le_div_iff₀ (by positivity)]
      calc Real.sqrt x * (Real.log x) ^ 5
          ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_left hlog5 (Real.sqrt_nonneg x)
        _ = x := Real.mul_self_sqrt hx_pos.le
        _ ≤ 12 * x := by linarith
    have hcov : (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ 1 < k2OddTotalDeficit n) ⊆
        E_short ∪ badMedSet B x ∪ E_sq ∪ E_two := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hdef⟩
      rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hn_fl⟩
      have hn_hi : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn_fl).trans (Nat.floor_le hx_pos.le)
      by_cases hshort : (n : ℝ) ≤ 12 * x / (Real.log x) ^ 5
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor hshort⟩)))
      push Not at hshort
      by_cases hbad : n ∈ badMedSet B x
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hbad))
      have hn_sqrt : Real.sqrt x ≤ (n : ℝ) := hsqrt_le_12.trans hshort.le
      let F_odd := n.primeFactors.filter (fun p : ℕ ↦ p ≠ 2)
      have hnonlarge : ∀ p ∈ F_odd, (p : ℝ) ≤ Q → k2OneHitDeficit p n = 0 := by
        intro p hpF hpQ
        rcases Finset.mem_filter.mp hpF with ⟨hp_pf, hp2⟩
        have hpr := Nat.prime_of_mem_primeFactors hp_pf
        by_cases hp_sm : (p : ℝ) ≤ (Real.log x) ^ (2 * B + 10)
        · exact hSmall x hx1 n hn_sqrt hn_hi p hpr hp2 hp_sm
        · exact hGood x hx2 n hshort hn_hi hbad p hp_pf hp2 (not_le.mp hp_sm) hpQ
      let L := F_odd.filter (fun p : ℕ ↦ Q < (p : ℝ))
      let Lpos := L.filter (fun p : ℕ ↦ 0 < k2OneHitDeficit p n)
      have htot_eq : k2OddTotalDeficit n = ∑ p ∈ L, k2OneHitDeficit p n := by
        rw [k2OddTotalDeficit_def,
          ← Finset.sum_filter_add_sum_filter_not F_odd (fun p : ℕ ↦ Q < (p : ℝ))]
        have hz : ∑ p ∈ F_odd.filter (fun p : ℕ ↦ ¬ Q < (p : ℝ)), k2OneHitDeficit p n = 0 :=
          Finset.sum_eq_zero fun p hp ↦
            hnonlarge p (Finset.mem_filter.mp hp).1 (not_lt.mp (Finset.mem_filter.mp hp).2)
        rw [hz, add_zero]
      have hsum_pos : 1 < ∑ p ∈ Lpos, k2OneHitDeficit p n := by
        rw [htot_eq] at hdef
        rw [← Finset.sum_filter_add_sum_filter_not L (fun p ↦ 0 < k2OneHitDeficit p n)] at hdef
        have hz : ∑ p ∈ L.filter (fun p ↦ ¬ 0 < k2OneHitDeficit p n), k2OneHitDeficit p n = 0 :=
          Finset.sum_eq_zero fun p hp ↦ by have := (Finset.mem_filter.mp hp).2; omega
        rw [hz, add_zero] at hdef
        exact hdef
      by_cases hcard1 : Lpos.card ≤ 1
      · have hne : Lpos.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hsum_pos
        obtain ⟨p, hp_u⟩ := Finset.card_eq_one.mp (le_antisymm hcard1 (Finset.card_pos.mpr hne))
        have hge2 : 2 ≤ k2OneHitDeficit p n := by
          rw [hp_u, Finset.sum_singleton] at hsum_pos; omega
        have hpL := (Finset.mem_filter.mp (hp_u ▸ Finset.mem_singleton_self p)).1
        have hpF := (Finset.mem_filter.mp hpL).1
        have hp_pf := (Finset.mem_filter.mp hpF).1
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hnIcc, p, Nat.prime_of_mem_primeFactors hp_pf, (Finset.mem_filter.mp hpL).2,
            (Nat.pow_dvd_pow p (hge2.trans (k2OneHitDeficit_le_factorization p n))).trans
              (Nat.ordProj_dvd n p)⟩))
      · obtain ⟨p₁, hp1, p₂, hp2, hne⟩ := Finset.one_lt_card.mp (not_le.mp hcard1)
        have hp1L := (Finset.mem_filter.mp hp1).1
        have hp2L := (Finset.mem_filter.mp hp2).1
        have hp1_pf := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1L).1).1
        have hp2_pf := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2L).1).1
        have hpr1 := Nat.prime_of_mem_primeFactors hp1_pf
        have hpr2 := Nat.prime_of_mem_primeFactors hp2_pf
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnIcc, p₁, p₂, hpr1, hpr2, hne,
          (Finset.mem_filter.mp hp1L).2, (Finset.mem_filter.mp hp2L).2,
          ((Nat.coprime_primes hpr1 hpr2).mpr hne).mul_dvd_of_dvd_of_dvd
            (Nat.dvd_of_mem_primeFactors hp1_pf) (Nat.dvd_of_mem_primeFactors hp2_pf)⟩)
    have hcard_u : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 1 < k2OddTotalDeficit n)).card : ℝ) ≤
        (E_short.card : ℝ) + ((badMedSet B x).card : ℝ) + (E_sq.card : ℝ) + (E_two.card : ℝ) := by
      have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have h2 := h1.trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      exact_mod_cast h2.trans
        (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _)
    have hshort_bd : (E_short.card : ℝ) ≤ 12 * x / (Real.log x) ^ 5 := by
      have hc : E_short.card ≤ ⌊12 * x / (Real.log x) ^ 5⌋₊ := by
        dsimp [E_short]; rw [Nat.card_Icc]; omega
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
    have hQ2 : 2 ≤ Q := by
      have h4_rpow : (4 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
        rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx_pos.le]
        norm_num; exact hx256
      have hsqrt_eq : Real.sqrt x = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
      dsimp [Q]; rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos B)]
      calc 2 * (Real.log x) ^ B ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
            mul_le_mul (by linarith) (hQ_thr x hx_q) (by positivity) (by positivity)
        _ = Real.sqrt x := hsqrt_eq.symm
    have hsq_bd : (E_sq.card : ℝ) ≤ x / Q := card_filter_large_prime_sq_dvd_le hx_pos.le hQ2
    have htwo_bd := hTwo hx_ee
    rw [div_le_iff₀ hx_pos]
    have hmul_eq : (12 / (Real.log x) ^ 5 + ((badMedSet B x).card : ℝ) / x +
        (Real.log x) ^ B / Real.sqrt x +
        C_two * (Real.log (Real.log x) / Real.log x) ^ 2) * x =
        12 * x / (Real.log x) ^ 5 + ((badMedSet B x).card : ℝ) +
          (x / Q) + C_two * x * (Real.log (Real.log x) / Real.log x) ^ 2 := by
      dsimp [Q]; field_simp [hx_pos.ne', hlogx_pos.ne']
    linarith
  · have h1 : Filter.Tendsto (fun x : ℝ ↦ 12 / (Real.log x) ^ 5) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((Filter.tendsto_pow_atTop (by norm_num : 5 ≠ 0)).comp Real.tendsto_log_atTop)
    have h2 := tendsto_badMedSet_div_zero (le_max_left B_BV 7) hC_BV hQ_BV
    have h3 := tendsto_rpow_log_div_sqrt_zero_k2 B
    have h4 : Filter.Tendsto (fun x : ℝ ↦ C_two * (Real.log (Real.log x) / Real.log x) ^ 2)
        Filter.atTop (nhds 0) := by
      simpa using ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        Real.tendsto_log_atTop).pow 2).const_mul C_two
    simpa using ((h1.add h2).add h3).add h4

/-- Conditional asymptotic density-$1$ theorem for the $K = 2$ LCM recurrence: under
`PrimeDetectionHypothesis`, the set $\{n \ge 2 : c_n \in \{1\} \cup \mathbb{P}\}$ has asymptotic
natural density $1$. -/
theorem hasAsymptoticDensity_k2Inc_one_or_prime (hdet : PrimeDetectionHypothesis) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 2 ≤ n ∧ (k2Inc n = 1 ∨ (k2Inc n).Prime)} 1 := by
  classical
  rw [ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc_div]
  let S : Set ℕ := {n : ℕ | 2 ≤ n ∧ (k2Inc n = 1 ∨ (k2Inc n).Prime)}
  have hE_zero : Filter.Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∉ S)).card : ℝ) / x) Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun x : ℝ ↦
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 1 < k2OddTotalDeficit n)).card : ℝ) / x +
          1 / x) Filter.atTop (nhds (0 + 0)) :=
      tendsto_one_lt_k2OddTotalDeficit_card_div_zero.add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop Filter.tendsto_id)
    rw [add_zero] at hlim
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx; positivity
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∉ S) ⊆
          insert 1 ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 1 < k2OddTotalDeficit n)) := fun n hn ↦ by
        rcases Finset.mem_filter.mp hn with ⟨hnIcc, hnS⟩
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hnIcc).1 with rfl | hn2
        · exact Finset.mem_insert_self 1 _
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hnIcc, ?_⟩)
          by_contra! hle
          exact hnS ⟨hn2, k2Inc_eq_one_or_prime_of_k2OddTotalDeficit_le_one hdet hn2 hle⟩
      have hcard : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∉ S)).card : ℝ) ≤
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 1 < k2OddTotalDeficit n)).card : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      calc (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∉ S)).card : ℝ) / x
          ≤ ((((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 1 < k2OddTotalDeficit n)).card : ℝ) + 1) / x :=
            div_le_div_of_nonneg_right hcard hx_pos.le
        _ = (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 1 < k2OddTotalDeficit n)).card : ℝ) / x + 1 / x :=
            by rw [add_div]
  have hlo : Filter.Tendsto (fun x : ℝ ↦ 1 - 1 / x) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop Filter.tendsto_id)
  have hfloor_one : Filter.Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      calc 1 - 1 / x = (x - 1) / x := by field_simp [hx_pos.ne']
        _ ≤ (⌊x⌋₊ : ℝ) / x :=
            div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one x]) hx_pos.le
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      exact (div_le_one (by linarith)).mpr (Nat.floor_le (by linarith))
  have hdiff : Filter.Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x -
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∉ S)).card : ℝ) / x) Filter.atTop (nhds 1) := by
    simpa using hfloor_one.sub hE_zero
  refine hdiff.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x _
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 ⌊x⌋₊)
    (p := fun n ↦ n ∈ S)
  rw [Nat.card_Icc] at hpart
  have hnat : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ S)).card =
      ⌊x⌋₊ - ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∉ S)).card := by omega
  have hle : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∉ S)).card ≤ ⌊x⌋₊ := by omega
  rw [Dynamics.prefixCardIcc_eq_card_filter, hnat, Nat.cast_sub hle, sub_div]

/-- Introductory conditional density-$1$ theorem for the $K = 2$ LCM recurrence: under
`PrimeDetectionHypothesis`, the set $\{n \in \mathbb{N} : c_n \in \{1\} \cup \mathbb{P}\}$ has
asymptotic natural density $1$. -/
theorem k2_intro (hdet : PrimeDetectionHypothesis) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | k2Inc n = 1 ∨ (k2Inc n).Prime} 1 := by
  open scoped symmDiff in
  let S : Set ℕ := {n : ℕ | 2 ≤ n ∧ (k2Inc n = 1 ∨ (k2Inc n).Prime)}
  let T : Set ℕ := {n : ℕ | k2Inc n = 1 ∨ (k2Inc n).Prime}
  have hfin : (S ∆ T).Finite := by
    refine ((Set.finite_singleton 0).insert 1).subset fun n hn ↦ ?_
    rcases hn with ⟨hnS, hnT⟩ | ⟨hnT, hnS⟩
    · exact absurd hnS.2 hnT
    · have : ¬ 2 ≤ n := fun h2 ↦ hnS ⟨h2, hnT⟩
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
  exact (hasAsymptoticDensity_k2Inc_one_or_prime hdet).congr_symmDiff hfin

end Papers.arxiv_2510_18891
