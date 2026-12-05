module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "On Erdős problem #648",
   arXiv:2503.22691, https://arxiv.org/abs/2503.22691. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2503_22691.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Rev
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound for Erdős Problem #648

This module formalizes the lower bound $g(n) \gg (n / \log n)^{1/2}$ for Erdős problem #648
from Stijn Cambie, "On Erdős problem #648" (`arXiv:2503.22691`). Given a set $S$ of primes
exceeding $\sqrt{n}$ whose sum is at most $n$, ordering $S$ in decreasing order
$p_0 > p_1 > \dots > p_{t-1}$ and setting $a_0 = p_0$ and
$a_{k+1} = (\lfloor a_k / p_{k+1} \rfloor + 1) p_{k+1}$ produces an admissible sequence of length
$|S|$ bounded by $n$. Applying this to the primes in $(\sqrt{n}, \sqrt{n \log n / 8}]$ yields the
asymptotic lower bound $\sqrt{n / \log n} = O(g(n))$.

## Main declarations

- `greedySeq`: Cambie's inductive sequence construction $a_0 = p_0$ and
  $a_{k+1} = (\lfloor a_k / p_{k+1} \rfloor + 1) p_{k+1}$, together with `greedySeq_zero`,
  `greedySeq_succ`, `greedySeq_pos`, `greedySeq_lt_succ`, `greedySeq_succ_le_add`,
  `greedySeq_le_sum`, `dvd_greedySeq`, and `greatestPrimeFactor_greedySeq`.
- `card_primes_le_erdos648G_of_sum_le`: any finite set $S$ of primes with $n < p^2$ for all
  $p \in S$ and $\sum_{p \in S} p \le n$ satisfies $|S| \le g(n)$.
- `isBigO_erdos648G`: the asymptotic lower bound $\sqrt{n / \log n} = O(g(n))$ along
  `Filter.atTop`.

## Source correspondence

- `main.tex` (`arXiv:2503.22691`), lower bound proof of the main
  theorem: `greedySeq`, `card_primes_le_erdos648G_of_sum_le`, and `isBigO_erdos648G`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_22691

section GreedySequence

/-- Cambie's greedy inductive sequence construction from a sequence of integers `p`:
$a_0 = p_0$ and $a_{k+1} = (\lfloor a_k / p_{k+1} \rfloor + 1) p_{k+1}$, the smallest multiple of
$p_{k+1}$ strictly exceeding $a_k$ when $p_{k+1} > 0$. -/
def greedySeq (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => p 0
  | k + 1 => (greedySeq p k / p (k + 1) + 1) * p (k + 1)

/-- Base case of `greedySeq`: `greedySeq p 0 = p 0`. -/
@[simp, grind =]
theorem greedySeq_zero (p : ℕ → ℕ) : greedySeq p 0 = p 0 :=
  rfl

/-- Recursive step of `greedySeq`:
`greedySeq p (k + 1) = (greedySeq p k / p (k + 1) + 1) * p (k + 1)`. -/
@[simp, grind =]
theorem greedySeq_succ (p : ℕ → ℕ) (k : ℕ) :
    greedySeq p (k + 1) = (greedySeq p k / p (k + 1) + 1) * p (k + 1) :=
  rfl

/-- If `p j > 0` for all `j ≤ k`, then `0 < greedySeq p k`. -/
theorem greedySeq_pos {p : ℕ → ℕ} {k : ℕ} (hp : ∀ j ≤ k, 0 < p j) : 0 < greedySeq p k := by
  induction k with
  | zero => exact hp 0 le_rfl
  | succ k _ =>
    rw [greedySeq_succ]
    exact Nat.mul_pos (Nat.succ_pos _) (hp (k + 1) le_rfl)

/-- If `0 < p (k + 1)`, then `greedySeq p k < greedySeq p (k + 1)`. -/
theorem greedySeq_lt_succ {p : ℕ → ℕ} {k : ℕ} (hp : 0 < p (k + 1)) :
    greedySeq p k < greedySeq p (k + 1) := by
  rw [greedySeq_succ, Nat.succ_mul]
  have hdiv := Nat.div_add_mod (greedySeq p k) (p (k + 1))
  have hmod := Nat.mod_lt (greedySeq p k) hp
  rw [mul_comm (p (k + 1))] at hdiv
  omega

/-- Each step of `greedySeq` increases by at most `p (k + 1)`. -/
theorem greedySeq_succ_le_add (p : ℕ → ℕ) (k : ℕ) :
    greedySeq p (k + 1) ≤ greedySeq p k + p (k + 1) := by
  rw [greedySeq_succ, Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

/-- By induction, `greedySeq p k` is bounded above by the partial sum $\sum_{j=0}^{k} p_j$. -/
theorem greedySeq_le_sum (p : ℕ → ℕ) (k : ℕ) :
    greedySeq p k ≤ ∑ j ∈ Finset.range (k + 1), p j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact (greedySeq_succ_le_add p k).trans (Nat.add_le_add_right ih _)

/-- For every `k`, `p k` divides `greedySeq p k`. -/
theorem dvd_greedySeq (p : ℕ → ℕ) (k : ℕ) : p k ∣ greedySeq p k := by
  cases k with
  | zero => exact dvd_rfl
  | succ k => exact dvd_mul_left _ _

/-- If `p k` is prime, `0 < greedySeq p k`, and `greedySeq p k < (p k) ^ 2`, then the greatest
prime factor of `greedySeq p k` equals `p k`. -/
theorem greatestPrimeFactor_greedySeq {p : ℕ → ℕ} {k : ℕ} (hp : (p k).Prime)
    (hpos : 0 < greedySeq p k) (hlt : greedySeq p k < p k ^ 2) :
    (greedySeq p k).greatestPrimeFactor = p k := by
  have h2 : 2 ≤ greedySeq p k := hp.two_le.trans (Nat.le_of_dvd hpos (dvd_greedySeq p k))
  rw [Nat.greatestPrimeFactor_eq_iff h2]
  refine ⟨Nat.mem_primeFactors.mpr ⟨hp, dvd_greedySeq p k, hpos.ne'⟩, fun q hq ↦ ?_⟩
  obtain ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨m, hm⟩ := dvd_greedySeq p k
  have hm_pos : 0 < m := by
    by_contra! hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_le_zero hm0
    rw [hm_eq, mul_zero] at hm
    omega
  have hm_lt : m < p k := by
    have hmul : p k * m < p k * p k := by simpa [hm, sq] using hlt
    exact Nat.lt_of_mul_lt_mul_left hmul
  rcases hq_prime.dvd_mul.mp (hm ▸ hq_dvd) with hqp | hqm
  · exact Nat.le_of_dvd hp.pos hqp
  · exact (Nat.le_of_dvd hm_pos hqm).trans hm_lt.le

private lemma greedySeq_lt_of_lt {p : ℕ → ℕ} {t : ℕ} (hp : ∀ k < t, 0 < p k)
    {i j : ℕ} (hij : i < j) (hj : j < t) : greedySeq p i < greedySeq p j := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hk_succ : greedySeq p k < greedySeq p (k + 1) := greedySeq_lt_succ (hp (k + 1) hj)
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hik | rfl
    · exact (ih hik (Nat.lt_of_succ_lt hj)).trans hk_succ
    · exact hk_succ

end GreedySequence

section LowerBound

/-- Given a finite set `S` of primes such that $n < p^2$ for every $p \in S$ and
$\sum_{p \in S} p \le n$, ordering $S$ in decreasing order and applying `greedySeq` produces an
admissible sequence of length `S.card` bounded by `n`. Hence `S.card ≤ erdos648G n`. -/
theorem card_primes_le_erdos648G_of_sum_le {n : ℕ} (S : Finset ℕ)
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_sq : ∀ p ∈ S, n < p ^ 2)
    (hS_sum : ∑ p ∈ S, p ≤ n) :
    S.card ≤ erdos648G n := by
  by_cases h0 : S.card = 0
  · simp [h0]
  set t := S.card
  let p : Fin t → ℕ := fun i ↦ S.orderEmbOfFin rfl i.rev
  have hp_mem : ∀ i : Fin t, p i ∈ S := fun i ↦ Finset.orderEmbOfFin_mem S rfl i.rev
  have hp_prime : ∀ i : Fin t, (p i).Prime := fun i ↦ hS_prime (p i) (hp_mem i)
  have hp_anti : StrictAnti p := fun i j hij ↦
    (S.orderEmbOfFin rfl).strictMono (Fin.rev_lt_rev.mpr hij)
  have hp_sum : ∑ i : Fin t, p i ≤ n := by
    have hrev : ∑ i : Fin t, p i = ∑ i : Fin t, S.orderEmbOfFin rfl i :=
      Fintype.sum_equiv Fin.revPerm p (S.orderEmbOfFin rfl) fun _ ↦ rfl
    have himg : ∑ i : Fin t, S.orderEmbOfFin rfl i = ∑ x ∈ S, x := by
      have hinj : Function.Injective (S.orderEmbOfFin rfl) := (S.orderEmbOfFin rfl).injective
      calc ∑ i : Fin t, S.orderEmbOfFin rfl i
          = ∑ x ∈ Finset.image (S.orderEmbOfFin rfl) Finset.univ, x :=
            (Finset.sum_image (f := fun x ↦ x) fun _ _ _ _ h ↦ hinj h).symm
        _ = ∑ x ∈ S, x := by rw [Finset.image_orderEmbOfFin_univ]
    exact (hrev.trans himg).symm ▸ hS_sum
  let p' : ℕ → ℕ := fun k ↦ if h : k < t then p ⟨k, h⟩ else 0
  have hp'_eq : ∀ i : Fin t, p' i.1 = p i := fun i ↦ dite_eq_left i.isLt
  have hp'_pos : ∀ k < t, 0 < p' k := fun k hk ↦ by
    simpa [p', hk] using (hp_prime ⟨k, hk⟩).pos
  let a : Fin t → ℕ := fun i ↦ greedySeq p' i.1
  have ha_pos : ∀ i : Fin t, 0 < a i := fun i ↦
    greedySeq_pos fun j hj ↦ hp'_pos j (Nat.lt_of_le_of_lt hj i.isLt)
  have ha_mono : StrictMono a := fun i j hij ↦
    greedySeq_lt_of_lt hp'_pos hij j.isLt
  have ha_le : ∀ i : Fin t, a i ≤ n := fun i ↦ by
    calc a i
        ≤ ∑ j ∈ Finset.range (i.1 + 1), p' j := greedySeq_le_sum p' i.1
      _ ≤ ∑ j ∈ Finset.range t, p' j :=
          Finset.sum_le_sum_of_subset (Finset.range_mono i.isLt)
      _ = ∑ j : Fin t, p' j.1 := Finset.sum_range p'
      _ = ∑ j : Fin t, p j := Finset.sum_congr rfl fun j _ ↦ hp'_eq j
      _ ≤ n := hp_sum
  have ha_gpf : ∀ i : Fin t, (a i).greatestPrimeFactor = p i := fun i ↦ by
    have hpr : (p' i.1).Prime := by simpa [hp'_eq i] using hp_prime i
    have hlt : greedySeq p' i.1 < p' i.1 ^ 2 := by
      rw [hp'_eq i]
      exact (ha_le i).trans_lt (hS_sq (p i) (hp_mem i))
    rw [← hp'_eq i]
    exact greatestPrimeFactor_greedySeq hpr (ha_pos i) hlt
  have ha_adm : IsAdmissibleSeq n t a := by
    refine isAdmissibleSeq_iff.mpr ⟨ha_pos, ha_mono, ha_le, fun i hi ↦ ?_⟩
    rw [ha_gpf ⟨i + 1, hi⟩, ha_gpf ⟨i, Nat.lt_of_succ_lt hi⟩]
    exact hp_anti (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
  exact le_erdos648G_of_isAdmissibleSeq ha_adm

private lemma eventually_log_rpow_le (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n : ℝ)) ^ k ≤ c * (n : ℝ) := by
  have ho : (fun x : ℝ ↦ Real.log x ^ (k : ℝ)) =o[Filter.atTop] fun x : ℝ ↦ x ^ (1 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop k one_pos
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop 1)
  have h2 : ∀ᶠ n : ℕ in Filter.atTop,
      ‖Real.log (n : ℝ) ^ (k : ℝ)‖ ≤ c * ‖(n : ℝ) ^ (1 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually (ho.bound hc)
  filter_upwards [h1, h2] with n hn1 hn2
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hn_nn : 0 ≤ (n : ℝ) := by linarith
  rwa [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg (pow_nonneg hlog_nn k),
    Real.norm_of_nonneg hn_nn] at hn2

private lemma eventually_sum_primes_Ioc_le :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∑ p ∈ (Finset.Ioc ⌊Real.sqrt n⌋₊ ⌊Real.sqrt ((n : ℝ) * Real.log n / 8)⌋₊).filter
        Nat.Prime, p ≤ n := by
  have hlog8 : ∀ᶠ n : ℕ in Filter.atTop, 8 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 8)
  have hn512 : ∀ᶠ n : ℕ in Filter.atTop, (512 : ℝ) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop 512)
  have hlog3 := eventually_log_rpow_le 3 (show (0 : ℝ) < 1 / 10 by norm_num)
  filter_upwards [hlog8, hn512, hlog3] with n hlog h512 hpow3
  set yn : ℝ := Real.sqrt ((n : ℝ) * Real.log n / 8)
  set S : Finset ℕ := (Finset.Ioc ⌊Real.sqrt n⌋₊ ⌊yn⌋₊).filter Nat.Prime
  have hyn_ge8 : 8 ≤ yn := by
    have hsq : (8 : ℝ) ^ 2 ≤ (n : ℝ) * Real.log n / 8 := by nlinarith
    calc (8 : ℝ) = Real.sqrt (8 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ yn := Real.sqrt_le_sqrt hsq
  have hyn_gt1 : 1 < yn := by linarith
  have hyn_nn : 0 ≤ yn := by linarith
  have hlog_sqrt_yn : Real.log n / 4 ≤ Real.log (Real.sqrt yn) := by
    have hlog_div : 0 ≤ Real.log (Real.log n / 8) := Real.log_nonneg (by linarith)
    have hmul : Real.log ((n : ℝ) * (Real.log n / 8)) =
        Real.log n + Real.log (Real.log n / 8) :=
      Real.log_mul (by linarith) (by linarith)
    rw [Real.log_sqrt hyn_nn, Real.log_sqrt (by positivity), mul_div_assoc, hmul]
    linarith
  have hS_sub : S ⊆ Nat.primesLE ⌊yn⌋₊ := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact Nat.mem_primesLE.mpr ⟨hp.1.2, hp.2⟩
  have hcard_le : (S.card : ℝ) ≤ Nat.primeCounting ⌊yn⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast Finset.card_le_card hS_sub
  have hsum_real : (∑ p ∈ S, (p : ℝ)) ≤ (Nat.primeCounting ⌊yn⌋₊ : ℝ) * yn := by
    calc ∑ p ∈ S, (p : ℝ)
        ≤ ∑ _p ∈ S, yn := Finset.sum_le_sum fun p hp ↦ by
          have hp_le : p ≤ ⌊yn⌋₊ := ((Finset.mem_filter.mp hp).1 |> Finset.mem_Ioc.mp).2
          exact (Nat.cast_le.mpr hp_le).trans (Nat.floor_le hyn_nn)
      _ = (S.card : ℝ) * yn := by simp [nsmul_eq_mul]
      _ ≤ (Nat.primeCounting ⌊yn⌋₊ : ℝ) * yn := by gcongr
  have hpi_bound :
      (Nat.primeCounting ⌊yn⌋₊ : ℝ) * yn ≤
        Real.log 4 * yn ^ 2 / Real.log (Real.sqrt yn) + Real.sqrt yn * yn := by
    have hpi := Chebyshev.pi_le_log4_mul_div hyn_gt1
    calc (Nat.primeCounting ⌊yn⌋₊ : ℝ) * yn
        ≤ (Real.log 4 * yn / Real.log (Real.sqrt yn) + Real.sqrt yn) * yn := by gcongr
      _ = Real.log 4 * yn ^ 2 / Real.log (Real.sqrt yn) + Real.sqrt yn * yn := by ring
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hterm1 : Real.log 4 * yn ^ 2 / Real.log (Real.sqrt yn) ≤ (7 / 10 : ℝ) * (n : ℝ) := by
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hyn_sq : yn ^ 2 = (n : ℝ) * Real.log n / 8 := Real.sq_sqrt (by positivity)
    have h1 : Real.log 4 * yn ^ 2 / Real.log (Real.sqrt yn) ≤
        Real.log 4 * yn ^ 2 / (Real.log n / 4) := by
      gcongr
    have h2 : Real.log 4 * yn ^ 2 / (Real.log n / 4) = Real.log 2 * (n : ℝ) := by
      rw [hyn_sq, hlog4_eq]
      have hlog_ne : Real.log (n : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    have hlog2 : Real.log 2 ≤ 7 / 10 := le_of_lt (by linarith [Real.log_two_lt_d9])
    calc Real.log 4 * yn ^ 2 / Real.log (Real.sqrt yn)
        ≤ Real.log 2 * (n : ℝ) := h1.trans_eq h2
      _ ≤ (7 / 10 : ℝ) * (n : ℝ) := by gcongr
  have hterm2 : Real.sqrt yn * yn ≤ (3 / 10 : ℝ) * (n : ℝ) := by
    have hpow4 : (Real.sqrt yn * yn) ^ 4 ≤ ((3 / 10 : ℝ) * (n : ℝ)) ^ 4 := by
      have hyn_sq : yn ^ 2 = (n : ℝ) * Real.log n / 8 := Real.sq_sqrt (by positivity)
      calc (Real.sqrt yn * yn) ^ 4
          = (Real.sqrt yn ^ 2) ^ 2 * (yn ^ 2) ^ 2 := by ring
        _ = yn ^ 2 * (yn ^ 2) ^ 2 := by rw [Real.sq_sqrt hyn_nn]
        _ = (yn ^ 2) ^ 3 := by ring
        _ = (n : ℝ) ^ 3 * (Real.log n) ^ 3 / 512 := by rw [hyn_sq]; ring
        _ ≤ (n : ℝ) ^ 3 * ((1 / 10 : ℝ) * (n : ℝ)) / 512 := by gcongr
        _ ≤ ((3 / 10 : ℝ) * (n : ℝ)) ^ 4 := by
          have hn4_nn : 0 ≤ (n : ℝ) ^ 4 := by positivity
          nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp hpow4
  have hle_real : ((∑ p ∈ S, p : ℕ) : ℝ) ≤ (n : ℝ) := by
    rw [Nat.cast_sum]
    linarith
  exact_mod_cast hle_real

private lemma eventually_card_primes_Ioc_ge :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      c * Real.sqrt ((n : ℝ) / Real.log n) ≤
        (((Finset.Ioc ⌊Real.sqrt n⌋₊ ⌊Real.sqrt ((n : ℝ) * Real.log n / 8)⌋₊).filter
          Nat.Prime).card : ℝ) := by
  let c₁ : ℝ := Real.log 2 / (2 * Real.sqrt 8)
  have hc₁_pos : 0 < c₁ := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨c₁ / 2, by positivity, ?_⟩
  have hlog_ge : ∀ᶠ n : ℕ in Filter.atTop,
      max 8 ((16 * Real.log 4 / c₁) ^ 2) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop _)
  have hn512 : ∀ᶠ n : ℕ in Filter.atTop, (512 : ℝ) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop 512)
  have hlog2 := eventually_log_rpow_le 2 (show (0 : ℝ) < (c₁ / 4) ^ 4 by positivity)
  filter_upwards [hlog_ge, hn512, hlog2] with n hlog h512 hpow2
  have hlog8 : 8 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlog
  have hlog_bound : (16 * Real.log 4 / c₁) ^ 2 ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hlog
  set yn : ℝ := Real.sqrt ((n : ℝ) * Real.log n / 8)
  set S : Finset ℕ := (Finset.Ioc ⌊Real.sqrt n⌋₊ ⌊yn⌋₊).filter Nat.Prime
  have hyn_ge8 : 8 ≤ yn := by
    have hsq : (8 : ℝ) ^ 2 ≤ (n : ℝ) * Real.log n / 8 := by nlinarith
    calc (8 : ℝ) = Real.sqrt (8 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ yn := Real.sqrt_le_sqrt hsq
  have hyn_nn : 0 ≤ yn := by linarith
  have hsqrt_le_yn : Real.sqrt n ≤ yn :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hsub : Nat.primesLE ⌊Real.sqrt n⌋₊ ⊆ Nat.primesLE ⌊yn⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono hsqrt_le_yn)
  have hS_eq : S = Nat.primesLE ⌊yn⌋₊ \ Nat.primesLE ⌊Real.sqrt n⌋₊ := by
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_Ioc]
    by_cases hp : p.Prime
    · simp only [hp, and_true]
      omega
    · simp [hp]
  have hcard_eq : (S.card : ℝ) =
      (Nat.primeCounting ⌊yn⌋₊ : ℝ) - (Nat.primeCounting ⌊Real.sqrt n⌋₊ : ℝ) := by
    rw [hS_eq, Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting, Nat.cast_sub]
    exact Nat.monotone_primeCounting (Nat.floor_mono hsqrt_le_yn)
  have hpi_yn : c₁ * Real.sqrt ((n : ℝ) / Real.log n) ≤ (Nat.primeCounting ⌊yn⌋₊ : ℝ) := by
    have hfloor_ge4 : 4 ≤ ⌊yn⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hpi := Chebyshev.pi_ge_of_four_le hfloor_ge4
    have hfloor_ge_half : yn / 2 ≤ (⌊yn⌋₊ : ℝ) := by
      have hlt := Nat.sub_one_lt_floor yn
      linarith
    have hfloor_ge4_real : (4 : ℝ) ≤ (⌊yn⌋₊ : ℝ) := by exact_mod_cast hfloor_ge4
    have hyn_le_n : yn ≤ (n : ℝ) := by
      have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      have hsq : (n : ℝ) * Real.log n / 8 ≤ (n : ℝ) ^ 2 := by nlinarith
      calc yn ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (n : ℝ) := Real.sqrt_sq (by linarith)
    have hfloor_le_n : (⌊yn⌋₊ : ℝ) ≤ (n : ℝ) := (Nat.floor_le hyn_nn).trans hyn_le_n
    have hlog_floor_pos : 0 < Real.log (⌊yn⌋₊ : ℝ) := Real.log_pos (by linarith)
    have hlog_floor_le : Real.log (⌊yn⌋₊ : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by linarith) hfloor_le_n
    have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hratio : (yn / 2) * Real.log 2 / Real.log n ≤
        (⌊yn⌋₊ : ℝ) * Real.log 2 / Real.log (⌊yn⌋₊ : ℝ) := by
      gcongr
    have hyn_div : yn / Real.log n = Real.sqrt ((n : ℝ) / Real.log n) / Real.sqrt 8 := by
      have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
      have hlog_sq : Real.log (n : ℝ) = Real.sqrt (Real.log n ^ 2) :=
        (Real.sqrt_sq hlog_pos.le).symm
      calc yn / Real.log n
          = Real.sqrt ((n : ℝ) * Real.log n / 8) / Real.sqrt (Real.log n ^ 2) := by
              conv_lhs => rw [hlog_sq]
        _ = Real.sqrt (((n : ℝ) * Real.log n / 8) / Real.log n ^ 2) :=
              (Real.sqrt_div (by positivity) _).symm
        _ = Real.sqrt (((n : ℝ) / Real.log n) / 8) := by
              congr 1; field_simp
        _ = Real.sqrt ((n : ℝ) / Real.log n) / Real.sqrt 8 :=
              Real.sqrt_div (by positivity) _
    have heq_c1 : (yn / 2) * Real.log 2 / Real.log n =
        c₁ * Real.sqrt ((n : ℝ) / Real.log n) := by
      calc (yn / 2) * Real.log 2 / Real.log n
          = (Real.log 2 / 2) * (yn / Real.log n) := by ring
        _ = (Real.log 2 / 2) * (Real.sqrt ((n : ℝ) / Real.log n) / Real.sqrt 8) := by
            rw [hyn_div]
        _ = c₁ * Real.sqrt ((n : ℝ) / Real.log n) := by dsimp only [c₁]; ring
    exact heq_c1 ▸ hratio.trans hpi
  have hpi_sqrt : (Nat.primeCounting ⌊Real.sqrt n⌋₊ : ℝ) ≤
      (c₁ / 2) * Real.sqrt ((n : ℝ) / Real.log n) := by
    have hsqrt_gt1 : 1 < Real.sqrt n := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hpi := Chebyshev.pi_le_log4_mul_div hsqrt_gt1
    have hlog_sqrt2 : Real.log (Real.sqrt (Real.sqrt n)) = Real.log n / 4 := by
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (Nat.cast_nonneg _)]
      ring
    have hterm1 : Real.log 4 * Real.sqrt n / Real.log (Real.sqrt (Real.sqrt n)) ≤
        (c₁ / 4) * Real.sqrt ((n : ℝ) / Real.log n) := by
      have hsqrt_log_ge : 16 * Real.log 4 / c₁ ≤ Real.sqrt (Real.log n) := by
        have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        calc 16 * Real.log 4 / c₁
            = Real.sqrt ((16 * Real.log 4 / c₁) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (Real.log n) := Real.sqrt_le_sqrt hlog_bound
      have hsqrt_log_pos : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr (by linarith)
      have hcoeff : 4 * Real.log 4 / Real.sqrt (Real.log n) ≤ c₁ / 4 := by
        rw [div_le_iff₀ hsqrt_log_pos]
        have := (div_le_iff₀ hc₁_pos).mp hsqrt_log_ge
        linarith
      have hsq_eq : Real.log 4 * Real.sqrt n / (Real.log n / 4) =
          (4 * Real.log 4 / Real.sqrt (Real.log n)) * Real.sqrt ((n : ℝ) / Real.log n) := by
        rw [Real.sqrt_div (Nat.cast_nonneg n)]
        have hlog_ne : Real.log (n : ℝ) ≠ 0 := by linarith
        have hsqrt_ne : Real.sqrt (Real.log n) ≠ 0 := hsqrt_log_pos.ne'
        field_simp
        exact Real.sq_sqrt (by linarith)
      rw [hlog_sqrt2, hsq_eq]
      exact mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
    have hterm2 : Real.sqrt (Real.sqrt n) ≤ (c₁ / 4) * Real.sqrt ((n : ℝ) / Real.log n) := by
      have hpow4 : (Real.sqrt (Real.sqrt n)) ^ 4 ≤
          ((c₁ / 4) * Real.sqrt ((n : ℝ) / Real.log n)) ^ 4 := by
        have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
        have hsq1 : Real.sqrt (Real.sqrt n) ^ 4 = (n : ℝ) := by
          calc Real.sqrt (Real.sqrt n) ^ 4
              = (Real.sqrt (Real.sqrt n) ^ 2) ^ 2 := by ring
            _ = (Real.sqrt n) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
            _ = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
        have hsq2 : ((c₁ / 4) * Real.sqrt ((n : ℝ) / Real.log n)) ^ 4 =
            (c₁ / 4) ^ 4 * (n : ℝ) ^ 2 / (Real.log n) ^ 2 := by
          have hdiv_sq : Real.sqrt ((n : ℝ) / Real.log n) ^ 2 = (n : ℝ) / Real.log n :=
            Real.sq_sqrt (by positivity)
          calc ((c₁ / 4) * Real.sqrt ((n : ℝ) / Real.log n)) ^ 4
              = (c₁ / 4) ^ 4 * (Real.sqrt ((n : ℝ) / Real.log n) ^ 2) ^ 2 := by ring
            _ = (c₁ / 4) ^ 4 * ((n : ℝ) / Real.log n) ^ 2 := by rw [hdiv_sq]
            _ = (c₁ / 4) ^ 4 * (n : ℝ) ^ 2 / (Real.log n) ^ 2 := by ring
        rw [hsq1, hsq2, le_div_iff₀ (by positivity)]
        nlinarith
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp hpow4
    linarith
  linarith

/-- Cambie's lower bound for Erdős problem #648:
$\sqrt{n / \log n} = O(g(n))$ as $n \to \infty$. -/
theorem isBigO_erdos648G :
    (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) =O[Filter.atTop]
      fun n ↦ (erdos648G n : ℝ) := by
  obtain ⟨c, hc_pos, hcard⟩ := eventually_card_primes_Ioc_ge
  refine Asymptotics.IsBigO.of_bound c⁻¹ ?_
  filter_upwards [eventually_sum_primes_Ioc_le, hcard] with n hsum hc_card
  set S : Finset ℕ := (Finset.Ioc ⌊Real.sqrt n⌋₊ ⌊Real.sqrt ((n : ℝ) * Real.log n / 8)⌋₊).filter
    Nat.Prime
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hS_sq : ∀ p ∈ S, n < p ^ 2 := fun p hp ↦ by
    have hlt_floor : ⌊Real.sqrt n⌋₊ < p := ((Finset.mem_filter.mp hp).1 |> Finset.mem_Ioc.mp).1
    have hlt_real : Real.sqrt n < (p : ℝ) := Nat.lt_of_floor_lt hlt_floor
    have hsq_real : (n : ℝ) < (p : ℝ) ^ 2 := by
      have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      nlinarith [Real.sqrt_nonneg n]
    exact_mod_cast hsq_real
  have hcard_le : S.card ≤ erdos648G n :=
    card_primes_le_erdos648G_of_sum_le S hS_prime hS_sq hsum
  have hc_le : c * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ (erdos648G n : ℝ) :=
    hc_card.trans (Nat.cast_le.mpr hcard_le)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (le_inv_mul_iff₀ hc_pos).mpr hc_le

end LowerBound

end Papers.arxiv_2503_22691
