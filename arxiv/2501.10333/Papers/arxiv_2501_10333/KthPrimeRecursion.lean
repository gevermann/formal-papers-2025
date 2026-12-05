module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Resolution of Erd\H{o}s'
   problems about unimodularity", arXiv:2501.10333, https://arxiv.org/abs/2501.10333. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10333.DivisorDensity
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Prime-Support Recursion, Eventual Decrease, and Unimodality for $k \in \{1, 2, 3\}$

This module formalizes the prime-support densities $\delta_r(i)$, $k$-th prime factor densities
$d_k(p)$, Claim 2's recursion, monotonicity propagation, eventual strict decrease of every
sequence $d_k(p)$ (`main.tex:227`), Theorem 3 Part 1 ($k \in \{1, 2, 3\}$ unimodality), and
Appendix A exact rational tables from Stijn Cambie's *Resolution of Erdős' problems about
unimodularity* (`arXiv:2501.10333`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_10333.primeDivisorSupportCount`,
  `Papers.arxiv_2501_10333.primeDivisorSupportSet`,
  `Papers.arxiv_2501_10333.primeDivisorSupportDensity`: $\delta_r(i)$, the density of positive
  integers with exactly $r$ prime divisors in $\{p_0, \dots, p_i\}$.
- `Papers.arxiv_2501_10333.kthPrimeFactorSet`,
  `Papers.arxiv_2501_10333.kthPrimeFactorDensity`,
  `Papers.arxiv_2501_10333.mem_kthPrimeFactorSet_iff_orderEmb`: $d_k(p)$, the density of
  positive integers whose $k$-th distinct prime factor is $p$.
- `Papers.arxiv_2501_10333.primeDivisorSupportDensity_zero_succ`,
  `Papers.arxiv_2501_10333.primeDivisorSupportDensity_succ_succ`,
  `Papers.arxiv_2501_10333.kthPrimeFactorDensity_succ_prime_succ`: Claim 2 recursions and
  $d_{k+1}(p_{i+1}) = \delta_k(i) / p_{i+1}$.
- `Papers.arxiv_2501_10333.primeDivisorSupportDensity_strictAntiOn_of_step`,
  `Papers.arxiv_2501_10333.tendsto_primeDivisorSupportDensity_zero`,
  `Papers.arxiv_2501_10333.eventually_strictAnti_primeDivisorSupportDensity`,
  `Papers.arxiv_2501_10333.eventually_strictAnti_kthPrimeFactorDensity`: monotonicity
  propagation and eventual strict decrease of every sequence $(d_k(p_i))_i$ ($k \ge 1$).
- `Papers.arxiv_2501_10333.delta_two_lt_and_kthPrimeFactorDensity_three_gt`,
  `Papers.arxiv_2501_10333.not_kthPrimeFactorDensity_lt_of_delta_lt`,
  `Papers.arxiv_2501_10333.kthPrimeFactorDensity_prime_succ_lt_of_delta_le`: counterexample
  to the reversed inequality at `main.tex:268` and sharp valid tail step.
- `Papers.arxiv_2501_10333.isSeqUnimodal_kthPrimeFactorDensity_one_two_three`,
  `Papers.arxiv_2501_10333.isSeqUnimodal_kthPrimeFactorDensity_succ_one_two_three`,
  `Papers.arxiv_2501_10333.appendixA_primeDivisorSupportDensity_eq`,
  `Papers.arxiv_2501_10333.appendixA_kthPrimeFactorDensity_eq`: Theorem 3 ($k \in \{1, 2, 3\}$)
  and Appendix A exact rational tables.

## Source correspondence

Corresponds to `main.tex`:
- Section 3 (`\label{sec:main690}`, lines 226–269): Claim `\label{clm:recursion}`, monotonicity
  propagation, eventual decrease remark, and unimodality of $d_k(p)$ for $k \in \{1, 2, 3\}$.
- Appendix A (`\label{sec:app1}`, lines 330–350): exact rational tables for $(\delta_r(i))$
  ($0 \le r \le 4, 0 \le i \le 9$) and $(d_k(p_i))$ ($1 \le k \le 5, 0 \le i \le 10$).

## Formalization Notes

- Section 3 (`main.tex:268`) writes $\delta_{k-1}(i - 1) < \delta_{k-1}(i) \implies
  \delta_{k-1}(i - 1) / p_i < \delta_{k-1}(i) / p_{i+1}$, reversing the inequality needed for
  tail monotonicity; `not_kthPrimeFactorDensity_lt_of_delta_lt` refutes the literal implication
  at $k = 3, i = 3$, and `kthPrimeFactorDensity_prime_succ_lt_of_delta_le` proves the sharp
  valid step $\delta_k(i + 1) \le \delta_k(i) \implies d_{k+1}(p_{i+2}) < d_{k+1}(p_{i+1})$
  (see `README.md#formalization-notes`). In Claim 2 (`main.tex:245`), $\frac{1}{p}$ is a
  minor typographical omission of the subscript $i$ for $\frac{1}{p_i}$.
-/

public section

namespace Papers.arxiv_2501_10333

open ProbabilityTheory

private lemma prime_nth (i : ℕ) : Nat.Prime (Nat.nth Nat.Prime i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
private lemma strictMono_nth_prime : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime
private lemma dvd_iff_dvd_mod_of_dvd {d L x : ℕ} (hd : d ∣ L) : d ∣ x ↔ d ∣ x % L := by
  conv_lhs => rw [← Nat.div_add_mod x L]
  exact Nat.dvd_add_right (dvd_mul_of_dvd_left hd (x / L))

/-- Number of primes among $\{p_0, \dots, p_i\}$ dividing $x \in \mathbb{N}$. -/
noncomputable def primeDivisorSupportCount (i x : ℕ) : ℕ :=
  ((Finset.range (i + 1)).filter (fun j ↦ Nat.nth Nat.Prime j ∣ x)).card

/-- Definitional unfolding for `primeDivisorSupportCount`. -/
lemma primeDivisorSupportCount_def (i x : ℕ) : primeDivisorSupportCount i x =
    ((Finset.range (i + 1)).filter (fun j ↦ Nat.nth Nat.Prime j ∣ x)).card := by rfl

/-- At $i = 0$, `primeDivisorSupportCount 0 x` is $1$ if $2 \mid x$ and $0$ otherwise. -/
lemma primeDivisorSupportCount_zero (x : ℕ) :
    primeDivisorSupportCount 0 x = if 2 ∣ x then 1 else 0 := by
  rw [primeDivisorSupportCount_def, show Finset.range 1 = {0} from rfl, Finset.filter_singleton,
    Nat.nth_prime_zero_eq_two]; split_ifs <;> simp

/-- Step recurrence extending $\{p_0, \dots, p_i\}$ by $p_{i+1}$. -/
theorem primeDivisorSupportCount_succ (i x : ℕ) : primeDivisorSupportCount (i + 1) x =
    primeDivisorSupportCount i x + if Nat.nth Nat.Prime (i + 1) ∣ x then 1 else 0 := by
  rw [primeDivisorSupportCount_def, primeDivisorSupportCount_def, Finset.range_add_one,
    Finset.filter_insert]
  have hnot : i + 1 ∉ (Finset.range (i + 1)).filter (fun j ↦ Nat.nth Nat.Prime j ∣ x) := by simp
  split_ifs <;> simp [Finset.card_insert_of_notMem hnot]

/-- Upper bound `primeDivisorSupportCount i x ≤ i + 1`. -/
lemma primeDivisorSupportCount_le (i x : ℕ) : primeDivisorSupportCount i x ≤ i + 1 :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])

/-- `primeDivisorSupportCount i x` depends only on $x \bmod L$ when every $p_j$ ($j \le i$)
divides $L$. -/
theorem primeDivisorSupportCount_eq_of_mod_eq {i L x y : ℕ}
    (hdvd : ∀ j ∈ Finset.range (i + 1), Nat.nth Nat.Prime j ∣ L) (hmod : x % L = y % L) :
    primeDivisorSupportCount i x = primeDivisorSupportCount i y := by
  refine congrArg Finset.card (Finset.filter_congr fun j hj ↦ ?_)
  rw [dvd_iff_dvd_mod_of_dvd (hdvd j hj), hmod, ← dvd_iff_dvd_mod_of_dvd (hdvd j hj)]

/-- For $x > 0$, `primeDivisorSupportCount i x` counts prime factors of $x$ below $p_{i+1}$. -/
theorem primeDivisorSupportCount_eq_card_primeFactors_lt {i x : ℕ} (hx : 0 < x) :
    primeDivisorSupportCount i x =
      (x.primeFactors.filter (· < Nat.nth Nat.Prime (i + 1))).card := by
  have himg : ((Finset.range (i + 1)).filter (fun j ↦ Nat.nth Nat.Prime j ∣ x)).image
      (Nat.nth Nat.Prime) = x.primeFactors.filter (· < Nat.nth Nat.Prime (i + 1)) := by
    ext q; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors,
      ne_eq, hx.ne', not_false_eq_true, and_true]
    exact ⟨fun ⟨j, ⟨hj, hd⟩, hq⟩ ↦ hq ▸ ⟨⟨prime_nth j, hd⟩, strictMono_nth_prime hj⟩,
      fun ⟨⟨hq, hd⟩, hlt⟩ ↦ ⟨Nat.count Nat.Prime q,
        ⟨strictMono_nth_prime.lt_iff_lt.mp ((Nat.nth_count hq).symm ▸ hlt),
          by rwa [Nat.nth_count hq]⟩, Nat.nth_count hq⟩⟩
  rw [primeDivisorSupportCount_def, ← himg,
    Finset.card_image_of_injective _ strictMono_nth_prime.injective]

/-- Positive integers with exactly $r$ prime divisors among $\{p_0, \dots, p_i\}$. -/
def primeDivisorSupportSet (r i : ℕ) : Set ℕ := {x | 0 < x ∧ primeDivisorSupportCount i x = r}

/-- Definitional unfolding for `primeDivisorSupportSet`. -/
lemma primeDivisorSupportSet_def (r i : ℕ) :
    primeDivisorSupportSet r i = {x : ℕ | 0 < x ∧ primeDivisorSupportCount i x = r} := by rfl

/-- Membership characterization for `primeDivisorSupportSet`. -/
@[simp, grind =] lemma mem_primeDivisorSupportSet_iff {r i x : ℕ} :
    x ∈ primeDivisorSupportSet r i ↔ 0 < x ∧ primeDivisorSupportCount i x = r := by rfl

/-- Asymptotic density $\delta_r(i)$ of `primeDivisorSupportSet r i`. -/
noncomputable def primeDivisorSupportDensity (r i : ℕ) : ℝ :=
  setAsymptoticDensity (primeDivisorSupportSet r i)

/-- Definitional unfolding for `primeDivisorSupportDensity`. -/
lemma primeDivisorSupportDensity_def (r i : ℕ) :
    primeDivisorSupportDensity r i = setAsymptoticDensity (primeDivisorSupportSet r i) := by rfl

/-- Nonnegativity: $0 \le \delta_r(i)$. -/
theorem primeDivisorSupportDensity_nonneg (r i : ℕ) : 0 ≤ primeDivisorSupportDensity r i :=
  setAsymptoticDensity_nonneg _

/-- Upper bound: $\delta_r(i) \le 1$. -/
theorem primeDivisorSupportDensity_le_one (r i : ℕ) : primeDivisorSupportDensity r i ≤ 1 :=
  setAsymptoticDensity_le_one _

/-- Positive integers whose $k$-th smallest prime factor ($1$-indexed) is $p$. -/
def kthPrimeFactorSet (k p : ℕ) : Set ℕ :=
  {x : ℕ | 0 < x ∧ 1 ≤ k ∧ Nat.Prime p ∧ p ∣ x ∧ (x.primeFactors.filter (· < p)).card = k - 1}

/-- Definitional unfolding for `kthPrimeFactorSet`. -/
lemma kthPrimeFactorSet_def (k p : ℕ) : kthPrimeFactorSet k p = {x : ℕ | 0 < x ∧ 1 ≤ k ∧
    Nat.Prime p ∧ p ∣ x ∧ (x.primeFactors.filter (· < p)).card = k - 1} := by rfl

/-- Membership characterization for `kthPrimeFactorSet`. -/
@[simp, grind =] lemma mem_kthPrimeFactorSet_iff {k p x : ℕ} : x ∈ kthPrimeFactorSet k p ↔
    0 < x ∧ 1 ≤ k ∧ Nat.Prime p ∧ p ∣ x ∧ (x.primeFactors.filter (· < p)).card = k - 1 := by rfl

/-- For $k = 0$, `kthPrimeFactorSet 0 p` is empty. -/
@[simp, grind =] lemma kthPrimeFactorSet_zero (p : ℕ) : kthPrimeFactorSet 0 p = ∅ := by ext; simp

/-- For non-prime $p$, `kthPrimeFactorSet k p` is empty. -/
@[simp, grind =] lemma kthPrimeFactorSet_of_not_prime (k : ℕ) {p : ℕ} (hp : ¬ Nat.Prime p) :
    kthPrimeFactorSet k p = ∅ := by ext; simp [hp]

/-- Equivalence of `kthPrimeFactorSet` at $p_0 = 2$ with divisibility by $2$ ($k = 1$). -/
theorem mem_kthPrimeFactorSet_prime_zero_iff {k x : ℕ} :
    x ∈ kthPrimeFactorSet k (Nat.nth Nat.Prime 0) ↔ 0 < x ∧ k = 1 ∧ 2 ∣ x := by
  have hlt2 : x.primeFactors.filter (· < 2) = ∅ := Finset.filter_eq_empty_iff.mpr fun q hq ↦ by
    have := (Nat.prime_of_mem_primeFactors hq).two_le; omega
  rw [Nat.nth_prime_zero_eq_two, mem_kthPrimeFactorSet_iff, hlt2]
  simp only [Finset.card_empty, Nat.prime_two, true_and]
  exact ⟨fun ⟨hx, _, hd, _⟩ ↦ ⟨hx, by omega, hd⟩, fun ⟨hx, _, hd⟩ ↦ ⟨hx, by omega, hd, by omega⟩⟩

/-- Equivalence of `kthPrimeFactorSet` at $p_{i+1}$ with `primeDivisorSupportCount i`. -/
theorem mem_kthPrimeFactorSet_prime_succ_iff {k i x : ℕ} :
    x ∈ kthPrimeFactorSet k (Nat.nth Nat.Prime (i + 1)) ↔
      0 < x ∧ 1 ≤ k ∧ primeDivisorSupportCount i x = k - 1 ∧ Nat.nth Nat.Prime (i + 1) ∣ x := by
  rw [mem_kthPrimeFactorSet_iff]
  exact ⟨fun ⟨hx, hk, _, hd, hc⟩ ↦
      ⟨hx, hk, (primeDivisorSupportCount_eq_card_primeFactors_lt hx).trans hc, hd⟩,
    fun ⟨hx, hk, hc, hd⟩ ↦ ⟨hx, hk, prime_nth (i + 1), hd,
      (primeDivisorSupportCount_eq_card_primeFactors_lt hx).symm.trans hc⟩⟩

/-- Order-embedding characterization of `kthPrimeFactorSet` via `Finset.orderEmbOfFin`. -/
theorem mem_kthPrimeFactorSet_iff_orderEmb {k p x : ℕ} :
    x ∈ kthPrimeFactorSet k p ↔ 1 ≤ k ∧ ∃ h : k - 1 < x.primeFactors.card,
      x.primeFactors.orderEmbOfFin rfl ⟨k - 1, h⟩ = p := by
  let e := x.primeFactors.orderEmbOfFin rfl
  have hlt : ∀ j : Fin x.primeFactors.card, (x.primeFactors.filter (· < e j)).card = j.1 :=
    fun j ↦ by
      have himg : (Finset.Iio j).image e = x.primeFactors.filter (· < e j) := by
        ext a; simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_filter]
        refine ⟨fun ⟨t, htj, h⟩ ↦ h ▸ ⟨Finset.orderEmbOfFin_mem _ rfl t, e.strictMono htj⟩,
          fun ⟨has, halt⟩ ↦ ?_⟩
        obtain ⟨t, rfl⟩ : a ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact has
        exact ⟨t, e.strictMono.lt_iff_lt.mp halt, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ e.injective, Fin.card_Iio]
  rw [mem_kthPrimeFactorSet_iff]
  refine ⟨fun ⟨hx, hk, hp, hd, hc⟩ ↦ ?_, fun ⟨hk, h, heq⟩ ↦ ?_⟩
  · obtain ⟨j, hj⟩ : p ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact Nat.mem_primeFactors.mpr ⟨hp, hd, hx.ne'⟩
    have hjv : j.1 = k - 1 := by rw [← hlt j, hj, hc]
    exact ⟨hk, hjv ▸ j.2, (congrArg e (Fin.ext hjv.symm)).trans hj⟩
  · obtain ⟨hp, hd, hx0⟩ := Nat.mem_primeFactors.mp
      (heq ▸ Finset.orderEmbOfFin_mem x.primeFactors rfl ⟨k - 1, h⟩)
    exact ⟨Nat.pos_of_ne_zero hx0, hk, hp, hd, by rw [← heq, hlt]⟩

/-- Asymptotic density $d_k(p)$ of `kthPrimeFactorSet k p`. -/
noncomputable def kthPrimeFactorDensity (k p : ℕ) : ℝ :=
  setAsymptoticDensity (kthPrimeFactorSet k p)

/-- Definitional unfolding for `kthPrimeFactorDensity`. -/
lemma kthPrimeFactorDensity_def (k p : ℕ) :
    kthPrimeFactorDensity k p = setAsymptoticDensity (kthPrimeFactorSet k p) := by rfl

/-- Nonnegativity: $0 \le d_k(p)$. -/
theorem kthPrimeFactorDensity_nonneg (k p : ℕ) : 0 ≤ kthPrimeFactorDensity k p :=
  setAsymptoticDensity_nonneg _

/-- Upper bound: $d_k(p) \le 1$. -/
theorem kthPrimeFactorDensity_le_one (k p : ℕ) : kthPrimeFactorDensity k p ≤ 1 :=
  setAsymptoticDensity_le_one _

/-- For $k = 0$, $d_0(p) = 0$. -/
@[simp, grind =] lemma kthPrimeFactorDensity_zero (p : ℕ) : kthPrimeFactorDensity 0 p = 0 := by
  rw [kthPrimeFactorDensity_def, kthPrimeFactorSet_zero, setAsymptoticDensity_empty]

/-- For non-prime $p$, $d_k(p) = 0$. -/
@[simp, grind =] lemma kthPrimeFactorDensity_of_not_prime (k : ℕ) {p : ℕ} (hp : ¬ Nat.Prime p) :
    kthPrimeFactorDensity k p = 0 := by
  rw [kthPrimeFactorDensity_def, kthPrimeFactorSet_of_not_prime k hp, setAsymptoticDensity_empty]

private noncomputable def primorial (i : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (i + 1), Nat.nth Nat.Prime j
private lemma primorial_pos (i : ℕ) : 0 < primorial i :=
  Finset.prod_pos fun j _ ↦ (prime_nth j).pos
private lemma primorial_coprime_nth_prime_succ (i : ℕ) :
    Nat.Coprime (primorial i) (Nat.nth Nat.Prime (i + 1)) :=
  Nat.Coprime.prod_left fun j hj ↦ (Nat.coprime_primes (prime_nth j) (prime_nth (i + 1))).mpr
    (strictMono_nth_prime (Finset.mem_range.mp hj)).ne
private lemma periodic_supportCount_mod (i t : ℕ) : ∀ x₁ x₂ : ℕ,
    x₁ % primorial i = x₂ % primorial i →
      (primeDivisorSupportCount i x₁ = t ↔ primeDivisorSupportCount i x₂ = t) := fun _ _ hm ↦ by
  rw [primeDivisorSupportCount_eq_of_mod_eq (fun _ hj ↦ Finset.dvd_prod_of_mem _ hj) hm]
private lemma periodic_primeDivisorSupportSet {i L : ℕ}
    (hdvd : ∀ j ∈ Finset.range (i + 1), Nat.nth Nat.Prime j ∣ L) (r : ℕ) :
    ∀ ⦃x y : ℕ⦄, 0 < x → 0 < y → x % L = y % L →
      (x ∈ primeDivisorSupportSet r i ↔ y ∈ primeDivisorSupportSet r i) := fun _ _ hx hy hm ↦ by
  simp only [mem_primeDivisorSupportSet_iff, primeDivisorSupportCount_eq_of_mod_eq hdvd hm,
    hx, hy]

/-- Every `primeDivisorSupportSet r i` has asymptotic density `primeDivisorSupportDensity r i`. -/
theorem hasAsymptoticDensity_primeDivisorSupportSet (r i : ℕ) :
    HasAsymptoticDensity (primeDivisorSupportSet r i) (primeDivisorSupportDensity r i) := by
  have h := hasAsymptoticDensity_of_periodic_pos (primorial_pos i)
    (periodic_primeDivisorSupportSet (fun _ hj ↦ Finset.dvd_prod_of_mem _ hj) r)
  rwa [← h.setAsymptoticDensity_eq, ← primeDivisorSupportDensity_def] at h

/-- Evaluation of $\delta_r(i)$ over $\{1, \dots, L\}$ for any positive common multiple $L$ of
$\{p_0, \dots, p_i\}$. -/
theorem primeDivisorSupportDensity_eq_card_div_of_dvd_all {i L : ℕ} (hL : 0 < L)
    (hdvd : ∀ j ∈ Finset.range (i + 1), Nat.nth Nat.Prime j ∣ L) (r : ℕ) :
    primeDivisorSupportDensity r i =
      (((Finset.Icc 1 L).filter (fun x ↦ primeDivisorSupportCount i x = r)).card : ℝ) / L := by
  classical
  have hcard : ((Finset.Icc 1 L).filter (· ∈ primeDivisorSupportSet r i)).card =
      ((Finset.Icc 1 L).filter (fun x ↦ primeDivisorSupportCount i x = r)).card :=
    congrArg Finset.card (Finset.filter_congr fun x hx ↦ by
      have hx0 : 0 < x := (Finset.mem_Icc.mp hx).1; simp [mem_primeDivisorSupportSet_iff, hx0])
  rw [primeDivisorSupportDensity_def, ← hcard]
  exact setAsymptoticDensity_of_periodic_pos_filter hL (periodic_primeDivisorSupportSet hdvd r)

private lemma primeDivisorSupportDensity_primorial_eq (r i : ℕ) :
    primeDivisorSupportDensity r i = (((Finset.Icc 1 (primorial i)).filter
      (fun x ↦ primeDivisorSupportCount i x = r)).card : ℝ) / (primorial i : ℝ) :=
  primeDivisorSupportDensity_eq_card_div_of_dvd_all (primorial_pos i)
    (fun _ hj ↦ Finset.dvd_prod_of_mem _ hj) r

private lemma primeDivisorSupportDensity_zero_aux (r : ℕ) : primeDivisorSupportDensity r 0 =
    (((Finset.Icc 1 2).filter (fun x ↦ (if 2 ∣ x then 1 else 0) = r)).card : ℝ) / 2 := by
  rw [primeDivisorSupportDensity_eq_card_div_of_dvd_all (by decide : 0 < 2) (fun j hj ↦ by
    rw [Nat.lt_one_iff.mp (Finset.mem_range.mp hj), Nat.nth_prime_zero_eq_two]) r]
  simp [primeDivisorSupportCount_zero]

/-- Base value $\delta_0(0) = 1 / 2$. -/
theorem primeDivisorSupportDensity_zero_zero : primeDivisorSupportDensity 0 0 = 1 / 2 := by
  rw [primeDivisorSupportDensity_zero_aux, show ((Finset.Icc 1 2).filter
    (fun x ↦ (if 2 ∣ x then 1 else 0) = 0)).card = 1 by decide]; norm_num

/-- Base value $\delta_1(0) = 1 / 2$. -/
theorem primeDivisorSupportDensity_one_zero : primeDivisorSupportDensity 1 0 = 1 / 2 := by
  rw [primeDivisorSupportDensity_zero_aux, show ((Finset.Icc 1 2).filter
    (fun x ↦ (if 2 ∣ x then 1 else 0) = 1)).card = 1 by decide]; norm_num

/-- Vanishing above the prime-support size: if $i + 1 < r$, then $\delta_r(i) = 0$. -/
theorem primeDivisorSupportDensity_eq_zero_of_lt {r i : ℕ} (h : i + 1 < r) :
    primeDivisorSupportDensity r i = 0 := by
  have he : primeDivisorSupportSet r i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have := primeDivisorSupportCount_le i x; rw [mem_primeDivisorSupportSet_iff] at hx; omega
  rw [primeDivisorSupportDensity_def, he, setAsymptoticDensity_empty]

/-- Base vanishing $\delta_{r+2}(0) = 0$. -/
@[simp, grind =] theorem primeDivisorSupportDensity_add_two_zero (r : ℕ) :
    primeDivisorSupportDensity (r + 2) 0 = 0 :=
  primeDivisorSupportDensity_eq_zero_of_lt (by omega)

/-- Recursion for $r = 0$: $\delta_0(i + 1) = \frac{p_{i+1} - 1}{p_{i+1}} \delta_0(i)$. -/
theorem primeDivisorSupportDensity_zero_succ (i : ℕ) :
    primeDivisorSupportDensity 0 (i + 1) =
      (((Nat.nth Nat.Prime (i + 1) : ℝ) - 1) / (Nat.nth Nat.Prime (i + 1) : ℝ)) *
        primeDivisorSupportDensity 0 i := by
  have hL := primorial_pos i; have hp := prime_nth (i + 1)
  let S := Finset.Icc 1 (primorial i * Nat.nth Nat.Prime (i + 1))
  have hfilt : S.filter (fun x ↦ primeDivisorSupportCount (i + 1) x = 0) =
      S.filter (fun x ↦ primeDivisorSupportCount i x = 0 ∧ ¬ Nat.nth Nat.Prime (i + 1) ∣ x) :=
    Finset.filter_congr fun x _ ↦ by
      rw [primeDivisorSupportCount_succ]; by_cases h : Nat.nth Nat.Prime (i + 1) ∣ x <;> simp [h]
  rw [primeDivisorSupportDensity_primorial_eq 0 (i + 1),
    show primorial (i + 1) = primorial i * Nat.nth Nat.Prime (i + 1) from
      Finset.prod_range_succ _ _, hfilt, primeDivisorSupportDensity_primorial_eq 0 i,
    card_filter_Icc_mul_periodic_not_dvd hL hp.pos (primorial_coprime_nth_prime_succ i)
      (periodic_supportCount_mod i 0)]
  have := Nat.cast_ne_zero (R := ℝ).mpr hp.ne_zero; have := Nat.cast_ne_zero (R := ℝ).mpr hL.ne'
  push_cast [hp.pos]; field_simp

/-- Prime-extension recursion for $\delta_{r+1}(i + 1)$. -/
theorem primeDivisorSupportDensity_succ_succ (r i : ℕ) :
    primeDivisorSupportDensity (r + 1) (i + 1) =
      (((Nat.nth Nat.Prime (i + 1) : ℝ) - 1) / (Nat.nth Nat.Prime (i + 1) : ℝ)) *
          primeDivisorSupportDensity (r + 1) i +
        (1 / (Nat.nth Nat.Prime (i + 1) : ℝ)) * primeDivisorSupportDensity r i := by
  have hL := primorial_pos i; have hp := prime_nth (i + 1)
  have hcop := primorial_coprime_nth_prime_succ i
  let S := Finset.Icc 1 (primorial i * Nat.nth Nat.Prime (i + 1))
  let A := S.filter fun x ↦ primeDivisorSupportCount i x = r + 1 ∧ ¬ Nat.nth Nat.Prime (i + 1) ∣ x
  let B := S.filter fun x ↦ primeDivisorSupportCount i x = r ∧ Nat.nth Nat.Prime (i + 1) ∣ x
  have hfilt : S.filter (fun x ↦ primeDivisorSupportCount (i + 1) x = r + 1) = A ∪ B := by
    ext x; simp only [A, B, Finset.mem_filter, Finset.mem_union]
    rw [primeDivisorSupportCount_succ]; by_cases h : Nat.nth Nat.Prime (i + 1) ∣ x <;> simp [h]
  rw [primeDivisorSupportDensity_primorial_eq (r + 1) (i + 1),
    show primorial (i + 1) = primorial i * Nat.nth Nat.Prime (i + 1) from
      Finset.prod_range_succ _ _, hfilt, Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun _ hA hB ↦ (Finset.mem_filter.mp hA).2.2
        (Finset.mem_filter.mp hB).2.2), primeDivisorSupportDensity_primorial_eq (r + 1) i,
    primeDivisorSupportDensity_primorial_eq r i,
    card_filter_Icc_mul_periodic_not_dvd hL hp.pos hcop (periodic_supportCount_mod i (r + 1)),
    card_filter_Icc_mul_periodic_dvd hL hp.pos hcop (periodic_supportCount_mod i r)]
  have := Nat.cast_ne_zero (R := ℝ).mpr hp.ne_zero; have := Nat.cast_ne_zero (R := ℝ).mpr hL.ne'
  push_cast [hp.pos]; field_simp

/-- Positivity of $\delta_r(i)$ whenever $r \le i + 1$. -/
theorem primeDivisorSupportDensity_pos_of_le {r i : ℕ} (h : r ≤ i + 1) :
    0 < primeDivisorSupportDensity r i := by
  induction i generalizing r with
  | zero =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [primeDivisorSupportDensity_one_zero]; norm_num
    · rw [Nat.lt_one_iff.mp hlt, primeDivisorSupportDensity_zero_zero]; norm_num
  | succ i ih =>
    have hp : (2 : ℝ) ≤ (Nat.nth Nat.Prime (i + 1) : ℝ) := by
      exact_mod_cast (prime_nth (i + 1)).two_le
    have hc : (0 : ℝ) < ((Nat.nth Nat.Prime (i + 1) : ℝ) - 1) / (Nat.nth Nat.Prime (i + 1) : ℝ) :=
      div_pos (by linarith) (by linarith)
    rcases r with _ | r
    · rw [primeDivisorSupportDensity_zero_succ]; exact mul_pos hc (ih (Nat.zero_le _))
    · rw [primeDivisorSupportDensity_succ_succ]
      linarith [mul_nonneg hc.le (primeDivisorSupportDensity_nonneg (r + 1) i),
        mul_pos (div_pos one_pos (by linarith : (0 : ℝ) < (Nat.nth Nat.Prime (i + 1) : ℝ)))
          (ih (r := r) (by omega))]

/-- Positivity characterization: $0 < \delta_r(i) \iff r \le i + 1$. -/
theorem primeDivisorSupportDensity_pos_iff {r i : ℕ} :
    0 < primeDivisorSupportDensity r i ↔ r ≤ i + 1 :=
  ⟨fun hpos ↦ by_contra fun hlt ↦ by
    rw [primeDivisorSupportDensity_eq_zero_of_lt (Nat.lt_of_not_ge hlt)] at hpos
    exact lt_irrefl 0 hpos, primeDivisorSupportDensity_pos_of_le⟩

private lemma kthPrimeFactorSet_one_two_eq :
    kthPrimeFactorSet 1 2 = primeDivisorSupportSet 1 0 := by
  ext x; have h := mem_kthPrimeFactorSet_prime_zero_iff (k := 1) (x := x)
  rw [Nat.nth_prime_zero_eq_two] at h
  simp only [h, mem_primeDivisorSupportSet_iff, primeDivisorSupportCount_zero, true_and]
  by_cases hd : 2 ∣ x <;> simp [hd]
private lemma kthPrimeFactorSet_add_two_two (k : ℕ) : kthPrimeFactorSet (k + 2) 2 = ∅ := by
  ext x; have h := mem_kthPrimeFactorSet_prime_zero_iff (k := k + 2) (x := x)
  rw [Nat.nth_prime_zero_eq_two] at h; simp only [h, Set.mem_empty_iff_false, iff_false]; omega

/-- For $k = 1$ and $p = 2$, $d_1(2) = 1 / 2$. -/
theorem kthPrimeFactorDensity_one_two : kthPrimeFactorDensity 1 2 = 1 / 2 := by
  rw [kthPrimeFactorDensity_def, kthPrimeFactorSet_one_two_eq, ← primeDivisorSupportDensity_def,
    primeDivisorSupportDensity_one_zero]

/-- For $k \ge 2$, $d_{k+2}(2) = 0$. -/
@[simp, grind =] theorem kthPrimeFactorDensity_add_two_two (k : ℕ) :
    kthPrimeFactorDensity (k + 2) 2 = 0 := by
  rw [kthPrimeFactorDensity_def, kthPrimeFactorSet_add_two_two, setAsymptoticDensity_empty]

private lemma hasAsymptoticDensity_kthPrimeFactorSet_succ_prime_succ (k i : ℕ) :
    HasAsymptoticDensity (kthPrimeFactorSet (k + 1) (Nat.nth Nat.Prime (i + 1)))
      (primeDivisorSupportDensity k i / (Nat.nth Nat.Prime (i + 1) : ℝ)) := by
  have hL := primorial_pos i; have hp := prime_nth (i + 1)
  let L := primorial i * Nat.nth Nat.Prime (i + 1)
  have hper : ∀ ⦃x y : ℕ⦄, 0 < x → 0 < y → x % L = y % L →
      (x ∈ kthPrimeFactorSet (k + 1) (Nat.nth Nat.Prime (i + 1)) ↔
        y ∈ kthPrimeFactorSet (k + 1) (Nat.nth Nat.Prime (i + 1))) := fun x y hx hy hm ↦ by
    rw [mem_kthPrimeFactorSet_prime_succ_iff, mem_kthPrimeFactorSet_prime_succ_iff,
      primeDivisorSupportCount_eq_of_mod_eq
        (fun _ hj ↦ dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hj) _) hm,
      dvd_iff_dvd_mod_of_dvd (dvd_mul_left _ (primorial i)), hm,
      ← dvd_iff_dvd_mod_of_dvd (dvd_mul_left _ (primorial i))]; simp [hx, hy]
  classical
  have hfilt : (Finset.Icc 1 L).filter
      (· ∈ kthPrimeFactorSet (k + 1) (Nat.nth Nat.Prime (i + 1))) =
      (Finset.Icc 1 L).filter (fun x ↦ primeDivisorSupportCount i x = k ∧
        Nat.nth Nat.Prime (i + 1) ∣ x) :=
    Finset.filter_congr fun x hx ↦ by
      have hx0 : 0 < x := (Finset.mem_Icc.mp hx).1
      rw [mem_kthPrimeFactorSet_prime_succ_iff]; simp [hx0]
  have h := hasAsymptoticDensity_of_periodic_pos_filter (Nat.mul_pos hL hp.pos) hper
  rw [hfilt, card_filter_Icc_mul_periodic_dvd hL hp.pos (primorial_coprime_nth_prime_succ i)
    (periodic_supportCount_mod i k)] at h
  rw [primeDivisorSupportDensity_primorial_eq k i, div_div]; simpa [L, Nat.cast_mul] using h

/-- Exact identity $d_{k+1}(p_{i+1}) = \delta_k(i) / p_{i+1}$. -/
theorem kthPrimeFactorDensity_succ_prime_succ (k i : ℕ) :
    kthPrimeFactorDensity (k + 1) (Nat.nth Nat.Prime (i + 1)) =
      primeDivisorSupportDensity k i / (Nat.nth Nat.Prime (i + 1) : ℝ) := by
  rw [kthPrimeFactorDensity_def]
  exact (hasAsymptoticDensity_kthPrimeFactorSet_succ_prime_succ k i).setAsymptoticDensity_eq

/-- Every `kthPrimeFactorSet k p` has asymptotic density `kthPrimeFactorDensity k p`. -/
theorem hasAsymptoticDensity_kthPrimeFactorSet (k p : ℕ) :
    HasAsymptoticDensity (kthPrimeFactorSet k p) (kthPrimeFactorDensity k p) := by
  rcases k with _ | k'; · simpa using hasAsymptoticDensity_empty
  by_cases hp : Nat.Prime p
  · have hidx := Nat.nth_count hp
    rcases hcnt : Nat.count Nat.Prime p with _ | i
    · obtain rfl : p = 2 := by rw [← hidx, hcnt, Nat.nth_prime_zero_eq_two]
      rcases k' with _ | k''
      · rw [kthPrimeFactorSet_one_two_eq, kthPrimeFactorDensity_one_two,
          ← primeDivisorSupportDensity_one_zero]
        exact hasAsymptoticDensity_primeDivisorSupportSet 1 0
      · rw [show k'' + 1 + 1 = k'' + 2 from rfl, kthPrimeFactorSet_add_two_two,
          kthPrimeFactorDensity_add_two_two]; exact hasAsymptoticDensity_empty
    · rw [hcnt] at hidx; rw [← hidx, kthPrimeFactorDensity_succ_prime_succ]
      exact hasAsymptoticDensity_kthPrimeFactorSet_succ_prime_succ k' i
  · simpa [hp] using hasAsymptoticDensity_empty

-- Monotonicity propagation and tail implication for d_k

/-- Difference identity $\delta_{r+1}(i+1) - \delta_{r+1}(i) =
(\delta_r(i) - \delta_{r+1}(i)) / p_{i+1}$. -/
theorem primeDivisorSupportDensity_succ_sub (r i : ℕ) :
    primeDivisorSupportDensity (r + 1) (i + 1) - primeDivisorSupportDensity (r + 1) i =
      (primeDivisorSupportDensity r i - primeDivisorSupportDensity (r + 1) i) /
        (Nat.nth Nat.Prime (i + 1) : ℝ) := by
  rw [primeDivisorSupportDensity_succ_succ]
  have : (Nat.nth Nat.Prime (i + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (prime_nth (i + 1)).ne_zero
  field_simp; ring

/-- Strict monotonicity propagation: if $\delta_r$ is antitone on $[i_0, \infty)$, $i_0 < i'$, and
$\delta_{r+1}(i') < \delta_{r+1}(i' - 1)$, then $\delta_{r+1}$ is strictly decreasing on
$[i' - 1, \infty)$. -/
theorem primeDivisorSupportDensity_strictAntiOn_of_step {r i₀ i' : ℕ}
    (hanti : AntitoneOn (primeDivisorSupportDensity r) (Set.Ici i₀)) (hi : i₀ < i')
    (hstep : primeDivisorSupportDensity (r + 1) i' <
      primeDivisorSupportDensity (r + 1) (i' - 1)) :
    StrictAntiOn (primeDivisorSupportDensity (r + 1)) (Set.Ici (i' - 1)) := by
  have hshift : StrictAnti (fun k ↦ primeDivisorSupportDensity (r + 1) (i' - 1 + k)) :=
    strictAnti_nat_of_succ_lt fun k ↦ by
      induction k with
      | zero => simpa [show i' - 1 + 1 = i' by omega] using hstep
      | succ k ih =>
        set j := i' - 1 + k
        change primeDivisorSupportDensity (r + 1) (j + 1) < primeDivisorSupportDensity (r + 1) j
          at ih
        change primeDivisorSupportDensity (r + 1) (j + 2) <
          primeDivisorSupportDensity (r + 1) (j + 1)
        have hp1 : (2 : ℝ) ≤ (Nat.nth Nat.Prime (j + 1) : ℝ) := by
          exact_mod_cast (prime_nth (j + 1)).two_le
        have hp2 : (0 : ℝ) < (Nat.nth Nat.Prime (j + 2) : ℝ) :=
          Nat.cast_pos.mpr (prime_nth (j + 2)).pos
        nlinarith [(eq_div_iff (by linarith : (Nat.nth Nat.Prime (j + 1) : ℝ) ≠ 0)).mp
            (primeDivisorSupportDensity_succ_sub r j),
          (eq_div_iff hp2.ne').mp (primeDivisorSupportDensity_succ_sub r (j + 1)),
          hanti (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (Nat.le_succ j)]
  intro a ha b hb hab; rw [Set.mem_Ici] at ha hb
  rw [← show i' - 1 + (a - (i' - 1)) = a by omega, ← show i' - 1 + (b - (i' - 1)) = b by omega]
  exact hshift (by omega)

/-- Weak monotonicity propagation on $[i' - 1, \infty)$. -/
theorem primeDivisorSupportDensity_antitoneOn_of_step {r i₀ i' : ℕ}
    (hanti : AntitoneOn (primeDivisorSupportDensity r) (Set.Ici i₀)) (hi : i₀ < i')
    (hstep : primeDivisorSupportDensity (r + 1) i' <
      primeDivisorSupportDensity (r + 1) (i' - 1)) :
    AntitoneOn (primeDivisorSupportDensity (r + 1)) (Set.Ici (i' - 1)) :=
  (primeDivisorSupportDensity_strictAntiOn_of_step hanti hi hstep).antitoneOn

/-- Weak monotonicity propagation on $[i', \infty)$. -/
theorem primeDivisorSupportDensity_antitoneOn_Ici_of_step {r i₀ i' : ℕ}
    (hanti : AntitoneOn (primeDivisorSupportDensity r) (Set.Ici i₀)) (hi : i₀ < i')
    (hstep : primeDivisorSupportDensity (r + 1) i' <
      primeDivisorSupportDensity (r + 1) (i' - 1)) :
    AntitoneOn (primeDivisorSupportDensity (r + 1)) (Set.Ici i') :=
  (primeDivisorSupportDensity_antitoneOn_of_step hanti hi hstep).mono
    (Set.Ici_subset_Ici.mpr (Nat.sub_le i' 1))

/-- $\delta_0$ is strictly decreasing on $\mathbb{N}$. -/
theorem strictAnti_primeDivisorSupportDensity_zero : StrictAnti (primeDivisorSupportDensity 0) :=
  strictAnti_nat_of_succ_lt fun i ↦ by
    rw [primeDivisorSupportDensity_zero_succ]
    have hp : (0 : ℝ) < (Nat.nth Nat.Prime (i + 1) : ℝ) :=
      Nat.cast_pos.mpr (prime_nth (i + 1)).pos
    have hlt1 : ((Nat.nth Nat.Prime (i + 1) : ℝ) - 1) / (Nat.nth Nat.Prime (i + 1) : ℝ) < 1 :=
      (div_lt_one hp).mpr (by linarith)
    nlinarith [primeDivisorSupportDensity_pos_of_le (r := 0) (i := i) (Nat.zero_le _)]

/-- $\delta_0$ is antitone on $\mathbb{N}$. -/
theorem antitone_primeDivisorSupportDensity_zero : Antitone (primeDivisorSupportDensity 0) :=
  strictAnti_primeDivisorSupportDensity_zero.antitone

/-- Tail step: $\delta_k(i + 1) \le \delta_k(i)$ and $0 < \delta_k(i)$ imply
$d_{k+1}(p_{i+2}) < d_{k+1}(p_{i+1})$. -/
theorem kthPrimeFactorDensity_prime_succ_lt_of_delta_le {k i : ℕ}
    (hmono : primeDivisorSupportDensity k (i + 1) ≤ primeDivisorSupportDensity k i)
    (hpos : 0 < primeDivisorSupportDensity k i) :
    kthPrimeFactorDensity (k + 1) (Nat.nth Nat.Prime (i + 2)) <
      kthPrimeFactorDensity (k + 1) (Nat.nth Nat.Prime (i + 1)) := by
  rw [kthPrimeFactorDensity_succ_prime_succ, kthPrimeFactorDensity_succ_prime_succ]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hmono (Nat.cast_nonneg _))
    (div_lt_div_of_pos_left hpos (Nat.cast_pos.mpr (prime_nth (i + 1)).pos)
      (by exact_mod_cast strictMono_nth_prime (Nat.lt_succ_self (i + 1))))

private lemma not_summable_one_div_nth_prime :
    ¬ Summable (fun i : ℕ ↦ (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) := by
  let e : ℕ ≃ Nat.Primes :=
    { toFun := fun i ↦ ⟨Nat.nth Nat.Prime i, prime_nth i⟩
      invFun := fun p ↦ Nat.count Nat.Prime p.1
      left_inv := fun i ↦ Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
      right_inv := fun p ↦ Subtype.ext (Nat.nth_count p.2) }
  have hcomp : (fun i : ℕ ↦ (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) =
      (fun p : Nat.Primes ↦ (1 / p : ℝ)) ∘ e := rfl
  rw [hcomp, e.summable_iff]
  exact Nat.Primes.not_summable_one_div

private lemma tendsto_zero_of_strictAnti_sub_eq {a b : ℕ → ℝ} {i₀ : ℕ}
    (ha0 : ∀ i, 0 ≤ a i) (hanti : StrictAntiOn a (Set.Ici i₀))
    (hb : Filter.Tendsto b Filter.atTop (nhds 0))
    (hrec : ∀ i, a (i + 1) - a i = (b i - a i) / (Nat.nth Nat.Prime (i + 1) : ℝ)) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  have hsh : Antitone (fun k : ℕ ↦ a (i₀ + k)) := fun m n hmn ↦
    hanti.antitoneOn (Set.mem_Ici.mpr (Nat.le_add_right i₀ m))
      (Set.mem_Ici.mpr (Nat.le_add_right i₀ n)) (Nat.add_le_add_left hmn i₀)
  have hbdd : BddBelow (Set.range (fun k : ℕ ↦ a (i₀ + k))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact ha0 _⟩
  set c : ℝ := ⨅ k : ℕ, a (i₀ + k)
  have hc_lim : Filter.Tendsto (fun k : ℕ ↦ a (i₀ + k)) Filter.atTop (nhds c) :=
    tendsto_atTop_ciInf hsh hbdd
  have hc_nonneg : 0 ≤ c := le_ciInf fun k ↦ ha0 (i₀ + k)
  have hc_eq : c = 0 := by
    by_contra hne
    have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hne)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      (hb.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < c / 2)))
    let m : ℕ := max i₀ M
    have hnsum : ¬ Summable (fun j : ℕ ↦ (1 : ℝ) / (Nat.nth Nat.Prime (j + (m + 1)) : ℝ)) :=
      (summable_nat_add_iff
        (f := fun i : ℕ ↦ (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) (m + 1)).not.mpr
        not_summable_one_div_nth_prime
    have htend_sum : Filter.Tendsto
        (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (1 : ℝ) / (Nat.nth Nat.Prime (j + (m + 1)) : ℝ))
        Filter.atTop Filter.atTop :=
      not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j ↦ by positivity) |>.mp hnsum
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp htend_sum (2 * a m / c + 1)).exists
    have hstep : ∀ j : ℕ, a (m + (j + 1)) - a (m + j) ≤
        -(c / 2) * ((1 : ℝ) / (Nat.nth Nat.Prime (j + (m + 1)) : ℝ)) := fun j ↦ by
      have hbm : b (m + j) < c / 2 :=
        hM (m + j) (le_trans (le_max_right i₀ M) (Nat.le_add_right _ _))
      have ham : c ≤ a (m + j) := by
        have hidx : i₀ + (m - i₀ + j) = m + j := by omega
        rw [← hidx]
        exact ciInf_le hbdd (m - i₀ + j)
      have hp : (0 : ℝ) < (Nat.nth Nat.Prime (m + j + 1) : ℝ) :=
        Nat.cast_pos.mpr (prime_nth (m + j + 1)).pos
      have hcomm : j + (m + 1) = m + j + 1 := by omega
      rw [hcomm, ← Nat.add_assoc, hrec (m + j), neg_mul, mul_one_div, ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hp.le
    have htele : a (m + N) - a m ≤ -(c / 2) *
        ∑ j ∈ Finset.range N, (1 : ℝ) / (Nat.nth Nat.Prime (j + (m + 1)) : ℝ) := by
      have hsub_eq : a (m + N) - a m =
          ∑ j ∈ Finset.range N, (a (m + (j + 1)) - a (m + j)) := by
        simpa [Nat.add_zero] using (Finset.sum_range_sub (fun j ↦ a (m + j)) N).symm
      rw [hsub_eq, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hstep j
    have hneg : a (m + N) < 0 := by
      have hprod : a m + c / 2 ≤ (c / 2) *
          ∑ j ∈ Finset.range N, (1 : ℝ) / (Nat.nth Nat.Prime (j + (m + 1)) : ℝ) := by
        have := mul_le_mul_of_nonneg_left hN (by linarith : (0 : ℝ) ≤ c / 2)
        have hsimp : c / 2 * (2 * a m / c + 1) = a m + c / 2 := by field_simp
        linarith
      linarith
    exact not_lt_of_ge (ha0 (m + N)) hneg
  rw [hc_eq] at hc_lim
  exact (Filter.tendsto_add_atTop_iff_nat i₀).mp (by simpa only [Nat.add_comm] using hc_lim)

private lemma eventually_strictAnti_and_tendsto_zero (r : ℕ) :
    (∃ i₀ : ℕ, StrictAntiOn (primeDivisorSupportDensity r) (Set.Ici i₀)) ∧
      Filter.Tendsto (primeDivisorSupportDensity r) Filter.atTop (nhds 0) := by
  induction r with
  | zero =>
    have hanti : StrictAntiOn (primeDivisorSupportDensity 0) (Set.Ici 0) :=
      strictAnti_primeDivisorSupportDensity_zero.strictAntiOn _
    refine ⟨⟨0, hanti⟩, tendsto_zero_of_strictAnti_sub_eq
      (primeDivisorSupportDensity_nonneg 0) hanti tendsto_const_nhds fun i ↦ ?_⟩
    rw [primeDivisorSupportDensity_zero_succ]
    have hp : (Nat.nth Nat.Prime (i + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (prime_nth (i + 1)).ne_zero
    field_simp; ring
  | succ r ih =>
    obtain ⟨⟨i₀, hanti_r⟩, htend_r⟩ := ih
    let m : ℕ := max i₀ (r + 1)
    have hpos_m : 0 < primeDivisorSupportDensity (r + 1) m :=
      primeDivisorSupportDensity_pos_of_le (by omega)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend_r.eventually (Iio_mem_nhds hpos_m))
    let N : ℕ := max m N₀
    have hdrop : ∃ i' : ℕ, i₀ < i' ∧
        primeDivisorSupportDensity (r + 1) i' < primeDivisorSupportDensity (r + 1) (i' - 1) := by
      by_cases hex : ∃ j : ℕ, m ≤ j ∧ j < N ∧
          primeDivisorSupportDensity (r + 1) (j + 1) < primeDivisorSupportDensity (r + 1) j
      · obtain ⟨j, hmj, _, hlt⟩ := hex
        exact ⟨j + 1, by omega, by simpa using hlt⟩
      · have hinc : ∀ k : ℕ, k ≤ N - m →
            primeDivisorSupportDensity (r + 1) m ≤ primeDivisorSupportDensity (r + 1) (m + k) := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ihk =>
            have hle : primeDivisorSupportDensity (r + 1) (m + k) ≤
                primeDivisorSupportDensity (r + 1) (m + k + 1) := by
              by_contra hlt
              exact hex ⟨m + k, Nat.le_add_right m k, by omega, not_le.mp hlt⟩
            exact le_trans (ihk (by omega)) hle
        have hmN : primeDivisorSupportDensity (r + 1) m ≤ primeDivisorSupportDensity (r + 1) N := by
          rw [← show m + (N - m) = N by omega]
          exact hinc (N - m) le_rfl
        have hlt_r : primeDivisorSupportDensity r N < primeDivisorSupportDensity (r + 1) N :=
          lt_of_lt_of_le (hN₀ N (le_max_right m N₀)) hmN
        have hp : (0 : ℝ) < (Nat.nth Nat.Prime (N + 1) : ℝ) :=
          Nat.cast_pos.mpr (prime_nth (N + 1)).pos
        have hsub : primeDivisorSupportDensity (r + 1) (N + 1) -
            primeDivisorSupportDensity (r + 1) N < 0 := by
          rw [primeDivisorSupportDensity_succ_sub]
          exact div_neg_of_neg_of_pos (sub_neg.mpr hlt_r) hp
        exact ⟨N + 1, by omega, by simpa using sub_neg.mp hsub⟩
    obtain ⟨i', hi', hstep⟩ := hdrop
    have hanti_succ : StrictAntiOn (primeDivisorSupportDensity (r + 1)) (Set.Ici (i' - 1)) :=
      primeDivisorSupportDensity_strictAntiOn_of_step hanti_r.antitoneOn hi' hstep
    exact ⟨⟨i' - 1, hanti_succ⟩, tendsto_zero_of_strictAnti_sub_eq
      (primeDivisorSupportDensity_nonneg (r + 1)) hanti_succ htend_r
      (primeDivisorSupportDensity_succ_sub r)⟩

/-- For every $r \in \mathbb{N}$, the prime-support density $\delta_r(i) \to 0$ as
$i \to \infty$. -/
theorem tendsto_primeDivisorSupportDensity_zero (r : ℕ) :
    Filter.Tendsto (primeDivisorSupportDensity r) Filter.atTop (nhds 0) :=
  (eventually_strictAnti_and_tendsto_zero r).2

/-- For every $r \in \mathbb{N}$, the sequence $i \mapsto \delta_r(i)$ is eventually strictly
decreasing. -/
theorem eventually_strictAnti_primeDivisorSupportDensity (r : ℕ) :
    ∃ i₀ : ℕ, StrictAntiOn (primeDivisorSupportDensity r) (Set.Ici i₀) :=
  (eventually_strictAnti_and_tendsto_zero r).1

/-- For every $k \ge 1$, the sequence $i \mapsto d_k(p_i)$ is eventually strictly decreasing
(Section 3 remark, `main.tex:227`). -/
theorem eventually_strictAnti_kthPrimeFactorDensity {k : ℕ} (hk : 1 ≤ k) :
    ∃ i₀ : ℕ, StrictAntiOn (fun i : ℕ ↦ kthPrimeFactorDensity k (Nat.nth Nat.Prime i))
      (Set.Ici i₀) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨i₀, hanti⟩ := eventually_strictAnti_primeDivisorSupportDensity r
  let M : ℕ := max i₀ r + 1
  refine ⟨M, ?_⟩
  have hsh : StrictAnti (fun t : ℕ ↦ kthPrimeFactorDensity (r + 1) (Nat.nth Nat.Prime (M + t))) :=
    strictAnti_nat_of_succ_lt fun t ↦ by
      set i : ℕ := max i₀ r + t
      have hM : M + t = i + 1 := by omega
      have hM1 : M + (t + 1) = i + 2 := by omega
      rw [hM, hM1]
      exact kthPrimeFactorDensity_prime_succ_lt_of_delta_le
        (hanti.antitoneOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (Nat.le_succ i))
        (primeDivisorSupportDensity_pos_of_le (by omega))
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  rw [← show M + (a - M) = a by omega, ← show M + (b - M) = b by omega]
  exact hsh (by omega)

-- Verified computable rational table for i < 24

/-- Explicit list of the first $24$ primes $p_0 = 2, \dots, p_{23} = 89$. -/
def primes24 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

/-- Definitional unfolding for `primes24`. -/
lemma primes24_def : primes24 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89] := by rfl

/-- Length of `primes24`. -/
@[simp] lemma primes24_length : primes24.length = 24 := by rfl

private lemma prime_iff_lt_121 {n : ℕ} (hn : n < 121) :
    Nat.Prime n ↔ 2 ≤ n ∧ ∀ d ∈ List.range 9, d + 2 < n → ¬ (d + 2) ∣ n := by
  refine ⟨fun hp ↦ ⟨hp.two_le, fun d _ hdn hd ↦ ?_⟩, fun ⟨h2, hall⟩ ↦ by_contra fun hnp ↦ ?_⟩
  · rcases hp.eq_one_or_self_of_dvd _ hd with h | h <;> omega
  · have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hmp := Nat.minFac_prime (by omega : n ≠ 1)
    have h2m := hmp.two_le; have hle10 : n.minFac ≤ 10 := by nlinarith
    have hlt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h ↦ hnp (h ▸ hmp))
    exact hall (n.minFac - 2) (List.mem_range.mpr (by omega)) (by omega)
      (by rw [Nat.sub_add_cancel h2m]; exact Nat.minFac_dvd n)

/-- For every $i < 24$, entry $i$ of `primes24` equals `Nat.nth Nat.Prime i`. -/
theorem primes24_getD_eq_nth_prime {i : ℕ} (hi : i < 24) :
    primes24.getD i 1 = Nat.nth Nat.Prime i := by
  have heqf : primes24 = (List.range 90).filter
      (fun n ↦ decide (2 ≤ n ∧ ∀ d ∈ List.range 9, d + 2 < n → ¬ (d + 2) ∣ n)) := by decide
  have hpw : primes24.Pairwise (· < ·) := by decide
  have hmem : ∀ q, q ∈ primes24 ↔ q < 90 ∧ Nat.Prime q := fun q ↦ by
    rw [heqf, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact and_congr_right fun hq ↦ (prime_iff_lt_121 (by omega)).symm
  let g : Fin 24 → ℕ := fun j ↦ primes24[j.1]
  have hg : StrictMono g := fun a b h ↦ List.pairwise_iff_getElem.mp hpw a.1 b.1 a.2 b.2 h
  have hi' : i < primes24.length := hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  obtain ⟨hlt90, hp⟩ := (hmem _).mp (List.getElem_mem hi')
  have hcount : Nat.count Nat.Prime (g ⟨i, hi⟩) = i := by
    rw [Nat.count_eq_card_filter_range]
    have himg : (Finset.Iio (⟨i, hi⟩ : Fin 24)).image g =
        (Finset.range (g ⟨i, hi⟩)).filter Nat.Prime := by
      ext q; simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_filter, Finset.mem_range]
      refine ⟨fun ⟨j, hj, hq⟩ ↦ hq ▸ ⟨hg hj, ((hmem _).mp (List.getElem_mem j.2)).2⟩,
        fun ⟨hqlt, hqp⟩ ↦ ?_⟩
      obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.mp ((hmem _).mpr ⟨lt_trans hqlt hlt90, hqp⟩)
      exact ⟨⟨j, hj'⟩, hg.lt_iff_lt.mp hqlt, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hg.injective, Fin.card_Iio]
  exact (hcount ▸ Nat.nth_count hp).symm

private def fracReduce (a b : ℕ) : ℕ × ℕ := let g := Nat.gcd a b; (a / g, b / g)
private lemma fracReduce_spec (a : ℕ) {b : ℕ} (hb : 0 < b) :
    0 < (fracReduce a b).2 ∧
      ((fracReduce a b).1 : ℝ) / ((fracReduce a b).2 : ℝ) = (a : ℝ) / (b : ℝ) := by
  dsimp only [fracReduce]; set g := Nat.gcd a b; have hg := Nat.gcd_pos_of_pos_right a hb
  refine ⟨Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg, ?_⟩
  rw [← mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hg.ne')]; norm_cast
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left a b), Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]

private def fracStep (p : ℕ) (cur prev : ℕ × ℕ) : ℕ × ℕ :=
  fracReduce ((p - 1) * cur.1 * prev.2 + prev.1 * cur.2) (p * cur.2 * prev.2)
private lemma fracStep_spec {p : ℕ} (hp : 0 < p) {cur prev : ℕ × ℕ}
    (hc : 0 < cur.2) (hv : 0 < prev.2) :
    0 < (fracStep p cur prev).2 ∧
      ((fracStep p cur prev).1 : ℝ) / ((fracStep p cur prev).2 : ℝ) =
        (((p : ℝ) - 1) / (p : ℝ)) * ((cur.1 : ℝ) / (cur.2 : ℝ)) +
          (1 / (p : ℝ)) * ((prev.1 : ℝ) / (prev.2 : ℝ)) := by
  obtain ⟨hpos, heq⟩ := fracReduce_spec ((p - 1) * cur.1 * prev.2 + prev.1 * cur.2)
    (Nat.mul_pos (Nat.mul_pos hp hc) hv)
  refine ⟨hpos, ?_⟩; rw [fracStep, heq]
  have := Nat.cast_ne_zero (R := ℝ).mpr hp.ne'; have := Nat.cast_ne_zero (R := ℝ).mpr hc.ne'
  have := Nat.cast_ne_zero (R := ℝ).mpr hv.ne'; push_cast [hp]; field_simp

private def deltaRow (R : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => (1, 2) :: (1, 2) :: List.replicate R (0, 1)
  | i + 1 => let row := deltaRow R i
    List.zipWith (fracStep (primes24.getD (i + 1) 1)) row ((0, 1) :: row)
private def deltaPair (r i : ℕ) : ℕ × ℕ := (deltaRow r i).getD r (0, 1)
private def dkPair : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 1)
  | k + 1, 0 => if k = 0 then (1, 2) else (0, 1)
  | k + 1, i + 1 => let q := deltaPair k i; fracReduce q.1 (q.2 * primes24.getD (i + 1) 1)

private lemma deltaRow_spec (R : ℕ) {i : ℕ} (hi : i < 24) :
    (deltaRow R i).length = R + 2 ∧
      ∀ r (hr : r < (deltaRow R i).length), 0 < (deltaRow R i)[r].2 ∧
        ((deltaRow R i)[r].1 : ℝ) / ((deltaRow R i)[r].2 : ℝ) =
          primeDivisorSupportDensity r i := by
  induction i with
  | zero =>
    refine ⟨by simp [deltaRow], fun r hr ↦ ?_⟩
    rcases r with _ | _ | r'
    · exact ⟨by simp [deltaRow], by simp [deltaRow, primeDivisorSupportDensity_zero_zero]⟩
    · exact ⟨by simp [deltaRow], by simp [deltaRow, primeDivisorSupportDensity_one_zero]⟩
    · simp only [deltaRow, List.getElem_cons_succ, List.getElem_replicate,
        primeDivisorSupportDensity_add_two_zero]; exact ⟨by decide, by norm_num⟩
  | succ i ih =>
    obtain ⟨hli, hspec⟩ := ih (Nat.lt_of_succ_lt hi)
    have hlen : (deltaRow R (i + 1)).length = (deltaRow R i).length := by simp [deltaRow]
    refine ⟨hlen.trans hli, fun r hr ↦ ?_⟩
    have hr' : r < (deltaRow R i).length := hlen ▸ hr
    have hp_eq := primes24_getD_eq_nth_prime hi; have hp_pos := (prime_nth (i + 1)).pos
    rcases r with _ | r
    · obtain ⟨h0, he0⟩ := hspec 0 hr'
      obtain ⟨hp', he'⟩ := fracStep_spec hp_pos h0 (by decide : 0 < (0, 1).2)
      simp only [deltaRow, List.getElem_zipWith, List.getElem_cons_zero, hp_eq]
      exact ⟨hp', by simpa [he0, primeDivisorSupportDensity_zero_succ] using he'⟩
    · obtain ⟨h1, he1⟩ := hspec (r + 1) hr'; obtain ⟨h0, he0⟩ := hspec r (Nat.lt_of_succ_lt hr')
      obtain ⟨hp', he'⟩ := fracStep_spec hp_pos h1 h0
      simp only [deltaRow, List.getElem_zipWith, List.getElem_cons_succ, hp_eq]
      exact ⟨hp', by rw [he', he1, he0, primeDivisorSupportDensity_succ_succ]⟩
private lemma deltaPair_spec {r i : ℕ} (hi : i < 24) :
    0 < (deltaPair r i).2 ∧
      ((deltaPair r i).1 : ℝ) / ((deltaPair r i).2 : ℝ) = primeDivisorSupportDensity r i := by
  obtain ⟨hlen, hspec⟩ := deltaRow_spec r hi; have hr : r < (deltaRow r i).length := by omega
  simpa only [deltaPair, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr,
    Option.getD_some] using hspec r hr
private lemma dkPair_spec {k i : ℕ} (hi : i < 24) :
    0 < (dkPair k i).2 ∧
      ((dkPair k i).1 : ℝ) / ((dkPair k i).2 : ℝ) =
        kthPrimeFactorDensity k (Nat.nth Nat.Prime i) := by
  rcases k with _ | k; · exact ⟨by simp [dkPair], by simp [dkPair]⟩
  rcases i with _ | i
  · rw [Nat.nth_prime_zero_eq_two]; rcases k with _ | k'
    · exact ⟨by simp [dkPair], by simp [dkPair, kthPrimeFactorDensity_one_two]⟩
    · simp [dkPair, show k' + 1 + 1 = k' + 2 from rfl]
  · obtain ⟨hd_pos, hd_eq⟩ := deltaPair_spec (r := k) (Nat.lt_of_succ_lt hi)
    dsimp only [dkPair]; rw [primes24_getD_eq_nth_prime hi]
    obtain ⟨hpos, heq⟩ := fracReduce_spec (deltaPair k i).1
      (Nat.mul_pos hd_pos (prime_nth (i + 1)).pos)
    exact ⟨hpos, by
      rw [heq, kthPrimeFactorDensity_succ_prime_succ, ← hd_eq]; push_cast; rw [div_div]⟩

/-- Computable exact rational value of $\delta_r(i)$ for $i < 24$. -/
def deltaRat (r i : ℕ) : ℚ := ((deltaPair r i).1 : ℚ) / ((deltaPair r i).2 : ℚ)

/-- For all $i < 24$ and $r \in \mathbb{N}$, `deltaRat r i` equals $\delta_r(i)$. -/
theorem deltaRat_eq_primeDivisorSupportDensity {r i : ℕ} (hi : i < 24) :
    (deltaRat r i : ℝ) = primeDivisorSupportDensity r i := by
  dsimp only [deltaRat]; simpa using (deltaPair_spec hi).2

/-- Computable exact rational value of $d_k(p_i)$ for $i < 24$. -/
def dkRat (k i : ℕ) : ℚ := ((dkPair k i).1 : ℚ) / ((dkPair k i).2 : ℚ)

/-- For all $i < 24$ and $k \in \mathbb{N}$, `dkRat k i` equals $d_k(p_i)$. -/
theorem dkRat_eq_kthPrimeFactorDensity {k i : ℕ} (hi : i < 24) :
    (dkRat k i : ℝ) = kthPrimeFactorDensity k (Nat.nth Nat.Prime i) := by
  dsimp only [dkRat]; simpa using (dkPair_spec hi).2

private lemma pair_lt {a b : ℕ × ℕ} {x y : ℝ}
    (ha : 0 < a.2 ∧ (a.1 : ℝ) / a.2 = x) (hb : 0 < b.2 ∧ (b.1 : ℝ) / b.2 = y)
    (h : a.1 * b.2 < b.1 * a.2) : x < y := by
  rw [← ha.2, ← hb.2, div_lt_div_iff₀ (Nat.cast_pos.mpr ha.1) (Nat.cast_pos.mpr hb.1)]
  exact_mod_cast h
private lemma pair_le {a b : ℕ × ℕ} {x y : ℝ}
    (ha : 0 < a.2 ∧ (a.1 : ℝ) / a.2 = x) (hb : 0 < b.2 ∧ (b.1 : ℝ) / b.2 = y)
    (h : a.1 * b.2 ≤ b.1 * a.2) : x ≤ y := by
  rw [← ha.2, ← hb.2, div_le_div_iff₀ (Nat.cast_pos.mpr ha.1) (Nat.cast_pos.mpr hb.1)]
  exact_mod_cast h

-- Monotonicity of delta_1, delta_2, and main.tex:268 erratum

/-- $\delta_1$ is antitone on $\mathbb{N}$. -/
theorem antitone_primeDivisorSupportDensity_one : Antitone (primeDivisorSupportDensity 1) := by
  have hanti1 := primeDivisorSupportDensity_antitoneOn_of_step
    (antitone_primeDivisorSupportDensity_zero.antitoneOn (Set.Ici 0)) (by decide : 0 < 2)
    (pair_lt (deltaPair_spec (r := 1) (by decide)) (deltaPair_spec (r := 1) (by decide))
      (by decide))
  refine antitone_nat_of_succ_le fun i ↦ ?_
  rcases i with _ | i
  · exact pair_le (deltaPair_spec (by decide)) (deltaPair_spec (by decide)) (by decide)
  · exact hanti1 (Set.mem_Ici.mpr (Nat.succ_pos i)) (Set.mem_Ici.mpr (Nat.succ_pos _))
      (Nat.le_succ _)

/-- Exact drop $\delta_2(23) < \delta_2(22)$. -/
theorem primeDivisorSupportDensity_two_23_lt_22 :
    primeDivisorSupportDensity 2 23 < primeDivisorSupportDensity 2 22 :=
  pair_lt (deltaPair_spec (by decide)) (deltaPair_spec (by decide)) (by decide)

/-- $\delta_2$ is strictly decreasing on $[22, \infty)$. -/
theorem strictAntiOn_primeDivisorSupportDensity_two_22 :
    StrictAntiOn (primeDivisorSupportDensity 2) (Set.Ici 22) :=
  primeDivisorSupportDensity_strictAntiOn_of_step
    (antitone_primeDivisorSupportDensity_one.antitoneOn (Set.Ici 0))
    (by decide : 0 < 23) primeDivisorSupportDensity_two_23_lt_22

/-- $\delta_2$ is antitone on $[22, \infty)$. -/
theorem antitoneOn_primeDivisorSupportDensity_two_22 :
    AntitoneOn (primeDivisorSupportDensity 2) (Set.Ici 22) :=
  strictAntiOn_primeDivisorSupportDensity_two_22.antitoneOn

/-- Witness at $k = 3, i = 3$: $\delta_2(2) < \delta_2(3)$ while $d_3(p_4) < d_3(p_3)$. -/
theorem delta_two_lt_and_kthPrimeFactorDensity_three_gt :
    primeDivisorSupportDensity 2 2 < primeDivisorSupportDensity 2 3 ∧
      kthPrimeFactorDensity 3 (Nat.nth Nat.Prime 4) <
        kthPrimeFactorDensity 3 (Nat.nth Nat.Prime 3) :=
  ⟨pair_lt (deltaPair_spec (by decide)) (deltaPair_spec (by decide)) (by decide),
   pair_lt (dkPair_spec (by decide)) (dkPair_spec (by decide)) (by decide)⟩

/-- Refutation of $\delta_{k-1}(i - 1) < \delta_{k-1}(i) \implies d_k(p_i) < d_k(p_{i+1})$ at
$k = 3, i = 3$. -/
theorem not_kthPrimeFactorDensity_lt_of_delta_lt :
    ¬ (∀ k i : ℕ, 1 ≤ k → 1 ≤ i →
      primeDivisorSupportDensity (k - 1) (i - 1) < primeDivisorSupportDensity (k - 1) i →
      kthPrimeFactorDensity k (Nat.nth Nat.Prime i) <
        kthPrimeFactorDensity k (Nat.nth Nat.Prime (i + 1))) := fun h ↦
  lt_asymm delta_two_lt_and_kthPrimeFactorDensity_three_gt.2
    (h 3 3 (by decide) (by decide) delta_two_lt_and_kthPrimeFactorDensity_three_gt.1)

-- Theorem 3 Part 1: unimodality of d_k(p) for k ∈ {1, 2, 3}

private lemma isSeqUnimodal_shift_one {a : ℕ → ℝ} (h : IsSeqUnimodal a) :
    IsSeqUnimodal (fun i ↦ a (i + 1)) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m - 1, fun i j hij hjm ↦ ?_, fun i j hmi hij ↦ hm.anti_right (by omega) (by omega)⟩
  rcases m with _ | m
  · obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjm
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij; exact le_rfl
  · exact hm.mono_left (Nat.add_le_add_right hij 1) (Nat.add_le_add_right hjm 1)

/-- For $k = 1$, $i \mapsto d_1(p_i)$ is antitone and hence unimodal (mode $0$). -/
theorem isSeqUnimodal_kthPrimeFactorDensity_one :
    IsSeqUnimodal (fun i ↦ kthPrimeFactorDensity 1 (Nat.nth Nat.Prime i)) :=
  IsSeqUnimodal.of_antitone (antitone_nat_of_succ_le fun i ↦ by
    rcases i with _ | i
    · exact pair_le (dkPair_spec (by decide)) (dkPair_spec (by decide)) (by decide)
    · exact (kthPrimeFactorDensity_prime_succ_lt_of_delta_le
        (antitone_primeDivisorSupportDensity_zero (Nat.le_succ i))
        (primeDivisorSupportDensity_pos_of_le (Nat.zero_le _))).le)

/-- For $k = 2$, $i \mapsto d_2(p_i)$ is unimodal with mode $1$. -/
theorem isSeqUnimodal_kthPrimeFactorDensity_two :
    IsSeqUnimodal (fun i ↦ kthPrimeFactorDensity 2 (Nat.nth Nat.Prime i)) := by
  refine ⟨1, IsSeqMode.of_adjacent (fun i hi ↦ ?_) (fun j hj ↦ ?_)⟩
  · rw [Nat.lt_one_iff.mp hi]
    exact pair_le (dkPair_spec (by decide)) (dkPair_spec (by decide)) (by decide)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact (kthPrimeFactorDensity_prime_succ_lt_of_delta_le
      (antitone_primeDivisorSupportDensity_one (Nat.le_succ i))
      (primeDivisorSupportDensity_pos_of_le (by omega))).le

/-- For $k = 2$ and primes $p \ge 3$, $i \mapsto d_2(p_{i+1})$ is unimodal (mode $0$). -/
theorem isSeqUnimodal_kthPrimeFactorDensity_two_succ :
    IsSeqUnimodal (fun i ↦ kthPrimeFactorDensity 2 (Nat.nth Nat.Prime (i + 1))) :=
  isSeqUnimodal_shift_one isSeqUnimodal_kthPrimeFactorDensity_two

/-- For $k = 3$, $i \mapsto d_3(p_i)$ is unimodal with mode $2$ (and $3$). -/
theorem isSeqUnimodal_kthPrimeFactorDensity_three :
    IsSeqUnimodal (fun i ↦ kthPrimeFactorDensity 3 (Nat.nth Nat.Prime i)) := by
  have hpre : ∀ j ∈ Finset.Icc 2 22,
      (dkPair 3 (j + 1)).1 * (dkPair 3 j).2 ≤ (dkPair 3 j).1 * (dkPair 3 (j + 1)).2 := by decide
  refine ⟨2, IsSeqMode.of_adjacent (fun i hi ↦ ?_) (fun j hj ↦ ?_)⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      exact pair_le (dkPair_spec (by decide)) (dkPair_spec (by decide)) (by decide)
  · by_cases hlt : j ≤ 22
    · exact pair_le (dkPair_spec (by omega)) (dkPair_spec (by omega))
        (hpre j (Finset.mem_Icc.mpr ⟨hj, hlt⟩))
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact (kthPrimeFactorDensity_prime_succ_lt_of_delta_le
        (antitoneOn_primeDivisorSupportDensity_two_22 (Set.mem_Ici.mpr (by omega))
          (Set.mem_Ici.mpr (by omega)) (Nat.le_succ i))
        (primeDivisorSupportDensity_pos_of_le (by omega))).le

/-- For $k = 3$ and primes $p \ge 3$, $i \mapsto d_3(p_{i+1})$ is unimodal. -/
theorem isSeqUnimodal_kthPrimeFactorDensity_three_succ :
    IsSeqUnimodal (fun i ↦ kthPrimeFactorDensity 3 (Nat.nth Nat.Prime (i + 1))) :=
  isSeqUnimodal_shift_one isSeqUnimodal_kthPrimeFactorDensity_three

/-- For every $k \in \{1, 2, 3\}$, $i \mapsto d_k(p_i)$ is unimodal. -/
theorem isSeqUnimodal_kthPrimeFactorDensity_one_two_three :
    ∀ k ∈ ({1, 2, 3} : Finset ℕ),
      IsSeqUnimodal (fun i ↦ kthPrimeFactorDensity k (Nat.nth Nat.Prime i)) := fun k hk ↦ by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  exacts [isSeqUnimodal_kthPrimeFactorDensity_one, isSeqUnimodal_kthPrimeFactorDensity_two,
    isSeqUnimodal_kthPrimeFactorDensity_three]

/-- For every $k \in \{1, 2, 3\}$, $i \mapsto d_k(p_{i+1})$ ($p \ge 3$) is unimodal. -/
theorem isSeqUnimodal_kthPrimeFactorDensity_succ_one_two_three :
    ∀ k ∈ ({1, 2, 3} : Finset ℕ),
      IsSeqUnimodal (fun i ↦ kthPrimeFactorDensity k (Nat.nth Nat.Prime (i + 1))) :=
  fun k hk ↦ isSeqUnimodal_shift_one (isSeqUnimodal_kthPrimeFactorDensity_one_two_three k hk)

-- Appendix A: exact rational tables

/-- Exact reduced table of $(\delta_r(i))_{0 \le r \le 4,\, 0 \le i \le 9}$. -/
def appendixDeltaPairs : List (List (ℕ × ℕ)) :=
  [ [(1, 2), (1, 3), (4, 15), (8, 35), (16, 77), (192, 1001), (3072, 17017),
      (55296, 323323), (110592, 676039), (442368, 2800733)],
    [(1, 2), (1, 2), (7, 15), (46, 105), (44, 105), (288, 715), (33216, 85085),
      (613248, 1616615), (151296, 408595), (391584768, 1078282205)],
    [(0, 1), (1, 6), (7, 30), (4, 15), (326, 1155), (628, 2145), (992, 3315),
      (98304, 323323), (125568, 408595), (733440, 2369851)],
    [(0, 1), (0, 1), (1, 30), (13, 210), (31, 385), (206, 2145), (1308, 12155),
      (81544, 692835), (738544, 5870865), (61026496, 462120945)],
    [(0, 1), (0, 1), (0, 1), (1, 210), (23, 2310), (1, 65), (734, 36465),
      (336, 13585), (35272, 1225785), (103905392, 3234846615)] ]

/-- Exact reduced table of $(d_k(p_i))_{1 \le k \le 5,\, 0 \le i \le 10}$ (row $k - 1$). -/
def appendixKthPrimePairs : List (List (ℕ × ℕ)) :=
  [ [(1, 2), (1, 6), (1, 15), (4, 105), (8, 385), (16, 1001), (192, 17017), (3072, 323323),
      (55296, 7436429), (110592, 19605131), (442368, 86822723)],
    [(0, 1), (1, 6), (1, 10), (1, 15), (46, 1155), (44, 1365), (288, 12155), (33216, 1616615),
      (613248, 37182145), (151296, 11849255), (391584768, 33426748355)],
    [(0, 1), (0, 1), (1, 30), (1, 30), (4, 165), (326, 15015), (628, 36465), (992, 62985),
      (98304, 7436429), (125568, 11849255), (733440, 73465381)],
    [(0, 1), (0, 1), (0, 1), (1, 210), (13, 2310), (31, 5005), (206, 36465), (1308, 230945),
      (81544, 15935205), (738544, 170255085), (61026496, 14325749295)],
    [(0, 1), (0, 1), (0, 1), (0, 1), (1, 2310), (23, 30030), (1, 1105), (734, 692835),
      (336, 312455), (35272, 35547765), (103905392, 100280245065)] ]

/-- Verification of every rational value of $(\delta_r(i))_{0 \le r \le 4,\, 0 \le i \le 9}$. -/
theorem appendixA_primeDivisorSupportDensity_eq :
    ∀ r < 5, ∀ i < 10,
      primeDivisorSupportDensity r i =
        (((appendixDeltaPairs.getD r []).getD i (0, 1)).1 : ℝ) /
          (((appendixDeltaPairs.getD r []).getD i (0, 1)).2 : ℝ) := fun r hr i hi ↦ by
  have heq : ∀ r ∈ Finset.range 5, ∀ i ∈ Finset.range 10,
      deltaPair r i = (appendixDeltaPairs.getD r []).getD i (0, 1) := by decide
  rw [← (deltaPair_spec (by omega : i < 24)).2,
    heq r (Finset.mem_range.mpr hr) i (Finset.mem_range.mpr hi)]

/-- Verification of every rational value of $(d_k(p_i))_{1 \le k \le 5,\, 0 \le i \le 10}$. -/
theorem appendixA_kthPrimeFactorDensity_eq :
    ∀ k ∈ Finset.Icc 1 5, ∀ i < 11,
      kthPrimeFactorDensity k (Nat.nth Nat.Prime i) =
        (((appendixKthPrimePairs.getD (k - 1) []).getD i (0, 1)).1 : ℝ) /
          (((appendixKthPrimePairs.getD (k - 1) []).getD i (0, 1)).2 : ℝ) := fun k hk i hi ↦ by
  have heq : ∀ k ∈ Finset.Icc 1 5, ∀ i ∈ Finset.range 11,
      dkPair k i = (appendixKthPrimePairs.getD (k - 1) []).getD i (0, 1) := by decide
  rw [← (dkPair_spec (by omega : i < 24)).2, heq k hk i (Finset.mem_range.mpr hi)]

end Papers.arxiv_2501_10333
