module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ramesh Prasad Panda, "On finite groups whose power graphs satisfy certain connectivity
conditions", arXiv:2504.00571 (v1), https://arxiv.org/abs/2504.00571v1. Original paper copyright
(c) 2025 Ramesh Prasad Panda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See Papers/arxiv_2504_00571/README.md.
-/

public import Papers.arxiv_2504_00571.CyclicNeighborhoods

import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimal and Minimum Cutsets in Power Graphs of Finite Cyclic Groups

This module formalizes the prime-indexed minimal cutsets $Y_p$, the vertex connectivity upper bound
$\alpha(n)$, the exact minimum cutset and vertex connectivity for two-prime-factor orders
$n = p^{\alpha_1} q^{\alpha_2}$, and the sharp characterization of prime-power external-neighborhood
minimum cutsets in $\mathcal{P}(C_n)$, from Sections 1 and 2.1 of Ramesh Prasad Panda,
*"On finite groups whose power graphs satisfy certain connectivity conditions"*
(`arXiv:2504.00571v1`).

## Main declarations

- **Definitions**:
  `cyclicPrimeCutset`, `cyclicPrimeCutset_def`, `mem_cyclicPrimeCutset_iff`,
  `cyclicPrimeCutset_eq_biUnion_cyclicOrderSubgroup`, `cyclicPrimeCutsetSize`,
  `cyclicPrimeCutsetSize_def`, `le_div_prime_totient_compl`, `cyclicAlpha`, `cyclicAlpha_def`,
  `cyclicAlpha_eq_of_nonempty`.
- **Minimal prime cutsets and $\alpha(n)$**:
  `isMinimalVertexCutset_cyclicPrimeCutset`, `ncard_cyclicPrimeCutset`,
  `encard_cyclicPrimeCutset`, `vertexConnectivity_powerGraph_le_cyclicAlpha`,
  `vertexConnectivity_powerGraph_zmod_le_cyclicAlpha`.
- **Two-prime-factor minimum cutsets**:
  `cyclicPrimeCutset_eq_of_two_primes`,
  `cyclicPrimeCutset_eq_union_cyclicOrderSubgroup_of_two_primes`,
  `ncard_cyclicPrimeCutset_of_two_primes`,
  `isMinimumVertexCutset_cyclicPrimeCutset_of_two_primes`,
  `vertexConnectivity_powerGraph_of_two_primes`,
  `vertexConnectivity_powerGraph_zmod_of_two_primes`.
- **Prime-power external-neighborhood minimum cutsets and counterexamples**:
  `cyclicPrimeCutsetSize_le_ncard_externalNeighborSet_prime_pow`,
  `ncard_externalNeighborSet_prime_pow_eq_cyclicPrimeCutsetSize_iff`,
  `cyclicAlpha_lt_ncard_externalNeighborSet_two_pow_of_three_le`,
  `isMinimumVertexCutset_externalNeighborSet_prime_pow_iff`,
  `not_isMinimumVertexCutset_externalNeighborSet_zmod_sixty`,
  `isMinimumVertexCutset_externalNeighborSet_zmod_twentyFour`,
  `not_isMinimumVertexCutset_externalNeighborSet_zmod_twelve`.

## Source correspondence

- `main.tex` (`arXiv:2504.00571v1`):
  - Section 1, Lemma 1.2 (`\label{lem_minimal_cutset}`, lines 114–118):
    `cyclicPrimeCutset`, `cyclicPrimeCutsetSize`, `le_div_prime_totient_compl`,
    `isMinimalVertexCutset_cyclicPrimeCutset`, `ncard_cyclicPrimeCutset`,
    `encard_cyclicPrimeCutset`.
  - Section 1, Lemma 1.3 (`\label{lem_alpha}`, lines 122–124):
    `cyclicAlpha`, `vertexConnectivity_powerGraph_le_cyclicAlpha`,
    `vertexConnectivity_powerGraph_zmod_le_cyclicAlpha`.
  - Section 1, Lemma 1.4 (`\label{lem2}`, lines 128–132):
    `cyclicPrimeCutset_eq_of_two_primes`,
    `cyclicPrimeCutset_eq_union_cyclicOrderSubgroup_of_two_primes`,
    `ncard_cyclicPrimeCutset_of_two_primes`,
    `isMinimumVertexCutset_cyclicPrimeCutset_of_two_primes`,
    `vertexConnectivity_powerGraph_of_two_primes`,
    `vertexConnectivity_powerGraph_zmod_of_two_primes`.
  - Section 2.1, Proposition 2.8 (lines 297–342):
    `cyclicPrimeCutsetSize_le_ncard_externalNeighborSet_prime_pow`,
    `ncard_externalNeighborSet_prime_pow_eq_cyclicPrimeCutsetSize_iff`,
    `cyclicAlpha_lt_ncard_externalNeighborSet_two_pow_of_three_le`,
    `isMinimumVertexCutset_externalNeighborSet_prime_pow_iff`,
    `not_isMinimumVertexCutset_externalNeighborSet_zmod_sixty`,
    `isMinimumVertexCutset_externalNeighborSet_zmod_twentyFour`,
    `not_isMinimumVertexCutset_externalNeighborSet_zmod_twelve`.

## Formalization notes

- In `arXiv:2504.00571v1`, Section 2.1, Proposition 2.8 (`main.tex`, lines 297–342) states that for
  $x \in C_n$ of prime-power order $p_k^\beta$ ($1 \le k \le r$), $N([x])$ is a minimum cutset of
  $\mathcal{P}(C_n)$ if and only if $\beta = \alpha_k$ and either $\alpha_k = 2$ or $n$ is a
  product of two distinct primes. Both directions fail as stated:
  (i) $\alpha_k = 2$ is a misprint for $p_k = 2$ and still fails when $r \ge 3$, as shown by
  $C_{60}$ with $\mathrm{o}(x) = 4 = 2^2$, where $|N([x])| = 30 > 24 = \alpha(60) \ge
  \kappa(\mathcal{P}(C_{60}))$ (`not_isMinimumVertexCutset_externalNeighborSet_zmod_sixty`);
  (ii) when $p_k = 2$ and $r = 2$, $N([x])$ is a minimum cutset for every $\alpha_k \ge 1$, as shown
  by $C_{24}$ with $\mathrm{o}(x) = 8 = 2^3$
  (`isMinimumVertexCutset_externalNeighborSet_zmod_twentyFour`); and
  (iii) in lines 330–331 of the proof, $\prod_{i \neq k} p_i^{\alpha_i - 1}$ is factored out of the
  term $-p_k^{\beta - 1}(p_k - 2)$ where it does not appear, omitting the requirement that
  $n / p_k^{\alpha_k}$ be prime when $p_k > 2$: on $C_{12}$ with $\mathrm{o}(x) = 3 = 3^1$, one has
  $\beta = \alpha_3 = 1$ and $r = 2$, yet $|N([x])| = 7 > 6 = \kappa(\mathcal{P}(C_{12}))$
  (`not_isMinimumVertexCutset_externalNeighborSet_zmod_twelve`).
  The sharp repaired equivalence (`isMinimumVertexCutset_externalNeighborSet_prime_pow_iff`) is
  that for $\omega(|G|) \ge 2$, $N([x])$ is a minimum vertex cutset if and only if
  $\beta = \alpha_p$, $\omega(|G|) = 2$, and either $p = 2$ or $|G| / p^{\alpha_p}$ is prime.
-/

public section

namespace Papers.arxiv_2504_00571

open Group

/-! ### 1. Definitions: `cyclicPrimeCutset`, `cyclicPrimeCutsetSize`, and `cyclicAlpha` -/

section Definitions

/-- For a group `G` and prime `p`, the subset
`O_{|G|} ∪ ⋃_{q ∈ (Nat.card G).primeFactors.erase p} {x | orderOf x ∣ Nat.card G / (q * p)}`,
which coincides with `O_n ∪ ⋃_{q ≠ p} H_{n / (q * p)}` in a finite cyclic group of order `n`. -/
noncomputable def cyclicPrimeCutset (G : Type*) [Group G] (p : ℕ) : Set G :=
  orderSet G (Nat.card G) ∪
    ⋃ q ∈ (Nat.card G).primeFactors.erase p, {x : G | orderOf x ∣ Nat.card G / (q * p)}

/-- Definitional expansion of `cyclicPrimeCutset`. -/
lemma cyclicPrimeCutset_def (G : Type*) [Group G] (p : ℕ) :
    cyclicPrimeCutset G p =
      orderSet G (Nat.card G) ∪
        ⋃ q ∈ (Nat.card G).primeFactors.erase p, {x : G | orderOf x ∣ Nat.card G / (q * p)} := by
  rfl

/-- Membership characterization for `cyclicPrimeCutset`. -/
@[simp, grind =]
theorem mem_cyclicPrimeCutset_iff {G : Type*} [Group G] {p : ℕ} {x : G} :
    x ∈ cyclicPrimeCutset G p ↔
      orderOf x = Nat.card G ∨
        ∃ q ∈ (Nat.card G).primeFactors.erase p, orderOf x ∣ Nat.card G / (q * p) := by
  simp [cyclicPrimeCutset_def]

/-- In a cyclic group `G`, `cyclicPrimeCutset G p` equals
`orderSet G (Nat.card G) ∪ ⋃ q ∈ (Nat.card G).primeFactors.erase p,
  (cyclicOrderSubgroup G (Nat.card G / (q * p)) : Set G)`. -/
theorem cyclicPrimeCutset_eq_biUnion_cyclicOrderSubgroup (G : Type*) [Group G] [IsCyclic G]
    (p : ℕ) :
    cyclicPrimeCutset G p =
      orderSet G (Nat.card G) ∪
        ⋃ q ∈ (Nat.card G).primeFactors.erase p,
          (cyclicOrderSubgroup G (Nat.card G / (q * p)) : Set G) := by
  simp only [cyclicPrimeCutset_def, cyclicOrderSubgroup_def]

/-- The closed-form cardinality
`n.totient + n / p - p ^ (n.factorization p - 1) * (n / p ^ (n.factorization p)).totient`
of the prime-indexed minimal cutset `Y_p` in a cyclic group of order `n`. -/
def cyclicPrimeCutsetSize (n p : ℕ) : ℕ :=
  n.totient + n / p - p ^ (n.factorization p - 1) * (n / p ^ (n.factorization p)).totient

/-- Definitional expansion of `cyclicPrimeCutsetSize`. -/
lemma cyclicPrimeCutsetSize_def (n p : ℕ) :
    cyclicPrimeCutsetSize n p =
      n.totient + n / p - p ^ (n.factorization p - 1) * (n / p ^ (n.factorization p)).totient := by
  rfl

/-- For any `p ∈ n.primeFactors`, the subtracted term in `cyclicPrimeCutsetSize n p` satisfies
`p ^ (n.factorization p - 1) * (n / p ^ (n.factorization p)).totient ≤ n / p`. -/
theorem le_div_prime_totient_compl {n p : ℕ} (hp : p ∈ n.primeFactors) :
    p ^ (n.factorization p - 1) * (n / p ^ (n.factorization p)).totient ≤ n / p := by
  obtain ⟨hp_prime, hp_dvd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hα : 1 ≤ n.factorization p := hp_prime.factorization_pos_of_dvd hn0 hp_dvd
  have hmul : p ^ (n.factorization p - 1) * (n / p ^ (n.factorization p)) = n / p := by
    have hpow : p ^ (n.factorization p) = p * p ^ (n.factorization p - 1) := by
      conv_lhs => rw [show n.factorization p = (n.factorization p - 1) + 1 by omega, pow_succ']
    have hn_eq : p * (p ^ (n.factorization p - 1) * (n / p ^ (n.factorization p))) = n := by
      rw [← mul_assoc, ← hpow, Nat.mul_div_cancel' (Nat.ordProj_dvd n p)]
    exact Nat.eq_of_mul_eq_mul_left hp_prime.pos (hn_eq.trans (Nat.mul_div_cancel' hp_dvd).symm)
  exact hmul ▸ Nat.mul_le_mul_left _ (Nat.totient_le _)

/-- The upper bound `α(n)` on the vertex connectivity of `Group.powerGraph C_n`, defined as
`cyclicPrimeCutsetSize n p_r` where `p_r` is the largest prime factor of `n` (and `0` if `n` has
no prime factors). -/
def cyclicAlpha (n : ℕ) : ℕ :=
  if h : n.primeFactors.Nonempty then
    cyclicPrimeCutsetSize n (n.primeFactors.max' h)
  else 0

/-- Definitional expansion of `cyclicAlpha`. -/
lemma cyclicAlpha_def (n : ℕ) :
    cyclicAlpha n =
      if h : n.primeFactors.Nonempty then
        cyclicPrimeCutsetSize n (n.primeFactors.max' h)
      else 0 := by
  rfl

/-- Evaluation of `cyclicAlpha n` when `n.primeFactors` is nonempty. -/
theorem cyclicAlpha_eq_of_nonempty {n : ℕ} (h : n.primeFactors.Nonempty) :
    cyclicAlpha n = cyclicPrimeCutsetSize n (n.primeFactors.max' h) := by
  rw [cyclicAlpha_def]
  split_ifs
  rfl

end Definitions

/-! ### 2. Arithmetic, Counting, and `ZMod` Helpers -/

section ArithmeticHelpers

private lemma ncard_biUnion_finset {ι α : Type*} [Finite α] (s : Finset ι) (f : ι → Set α)
    (hdisj : (s : Set ι).PairwiseDisjoint f) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hunion : (⋃ i ∈ insert a t, f i) = f a ∪ ⋃ i ∈ t, f i := by ext x; simp
    have hdisj_at : Disjoint (f a) (⋃ i ∈ t, f i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hit ↦
        hdisj (by simp) (by simp [hit]) (fun h ↦ hat (h ▸ hit))
    rw [hunion, Set.ncard_union_eq hdisj_at, Finset.sum_insert hat,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t)))]

private lemma prime_factorization_ne {p r : ℕ} (hp : p.Prime) (hrp : r ≠ p) :
    p.factorization r = 0 := by
  rw [← Finsupp.notMem_support_iff, Nat.support_factorization, hp.primeFactors,
    Finset.mem_singleton]
  exact hrp

private lemma sum_range_totient_prime_pow {p k : ℕ} (hp : p.Prime) :
    ∑ j ∈ Finset.range (k + 1), (p ^ j).totient = p ^ k := by
  rw [← Nat.sum_divisors_prime_pow hp, Nat.sum_totient]

private lemma sum_range_totient_prime_pow_of_pos {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) :
    ∑ j ∈ Finset.range α, (p ^ j).totient = p ^ (α - 1) := by
  conv_lhs => rw [show α = (α - 1) + 1 by omega]
  exact sum_range_totient_prime_pow hp

private lemma sum_Ioo_totient_prime_pow {p j₀ α : ℕ} (hp : p.Prime) (hj₀ : j₀ < α) :
    ∑ j ∈ Finset.Ioo j₀ α, (p ^ j).totient = p ^ (α - 1) - p ^ j₀ := by
  have hdisj : Disjoint (Finset.range (j₀ + 1)) (Finset.Ioo j₀ α) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [Finset.mem_range] at hx₁; rw [Finset.mem_Ioo] at hx₂; omega
  have hunion : Finset.range (j₀ + 1) ∪ Finset.Ioo j₀ α = Finset.range α := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioo]; omega
  have hsum : (∑ j ∈ Finset.range (j₀ + 1), (p ^ j).totient) +
      ∑ j ∈ Finset.Ioo j₀ α, (p ^ j).totient = ∑ j ∈ Finset.range α, (p ^ j).totient := by
    rw [← Finset.sum_union hdisj, hunion]
  rw [sum_range_totient_prime_pow hp, sum_range_totient_prime_pow_of_pos hp (by omega)] at hsum
  omega

private lemma coprime_ordProj_ordCompl {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    (p ^ (n.factorization p)).Coprime (n / p ^ (n.factorization p)) :=
  ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_ordCompl hp hn)).pow_left _

private lemma div_prime_eq_pow_pred_mul_ordCompl {n p : ℕ} (hp : p ∈ n.primeFactors) :
    n / p = p ^ (n.factorization p - 1) * (n / p ^ (n.factorization p)) := by
  obtain ⟨hp_prime, hp_dvd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hα : 1 ≤ n.factorization p := hp_prime.factorization_pos_of_dvd hn0 hp_dvd
  have hpow : p ^ n.factorization p = p * p ^ (n.factorization p - 1) := by
    conv_lhs => rw [show n.factorization p = (n.factorization p - 1) + 1 by omega, pow_succ']
  have h1 : p * (p ^ (n.factorization p - 1) * (n / p ^ n.factorization p)) = n := by
    rw [← mul_assoc, ← hpow, Nat.mul_div_cancel' (Nat.ordProj_dvd n p)]
  exact (Nat.eq_of_mul_eq_mul_left hp_prime.pos (h1.trans (Nat.mul_div_cancel' hp_dvd).symm)).symm

private lemma ordCompl_ge_two {n p : ℕ} (h2 : 2 ≤ n.primeFactors.card) (hp : p ∈ n.primeFactors) :
    2 ≤ n / p ^ (n.factorization p) := by
  obtain ⟨hp_prime, -, hn0⟩ := Nat.mem_primeFactors.mp hp
  have herase : (n.primeFactors.erase p).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hp]; omega
  obtain ⟨q, hq⟩ := herase
  obtain ⟨hq_prime, hq_dvd, -⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hq)
  have hcop : q.Coprime (p ^ n.factorization p) :=
    ((Nat.coprime_primes hq_prime hp_prime).mpr (Finset.ne_of_mem_erase hq)).pow_right _
  have hq_m : q ∣ n / p ^ n.factorization p :=
    hcop.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm ▸ hq_dvd)
  exact le_trans hq_prime.two_le (Nat.le_of_dvd
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd n p))
      (pow_pos hp_prime.pos _)) hq_m)

private lemma dvd_div_prime_iff_not_ordProj_dvd {n p d : ℕ} (hp : p ∈ n.primeFactors)
    (hd : d ∣ n) :
    d ∣ n / p ↔ ¬ p ^ (n.factorization p) ∣ d := by
  obtain ⟨hp_prime, hp_dvd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hd0 : d ≠ 0 := fun h ↦ hn0 (zero_dvd_iff.mp (h ▸ hd))
  have hα : 1 ≤ n.factorization p := hp_prime.factorization_pos_of_dvd hn0 hp_dvd
  have hle : d.factorization p ≤ n.factorization p :=
    (Nat.factorization_le_iff_dvd hd0 hn0).mpr hd p
  have hp_div : d ∣ n / p ↔ p * d ∣ n := by
    refine ⟨fun h ↦ ?_, fun h ↦ Nat.dvd_div_of_mul_dvd h⟩
    have := Nat.mul_dvd_mul_left p h
    rwa [Nat.mul_div_cancel' hp_dvd] at this
  rw [hp_div, hp_prime.pow_dvd_iff_le_factorization hd0]
  constructor
  · intro hpd hge
    have h1 := (Nat.factorization_le_iff_dvd (mul_ne_zero hp_prime.ne_zero hd0) hn0).mpr hpd p
    rw [Nat.factorization_mul hp_prime.ne_zero hd0, Finsupp.add_apply,
      hp_prime.factorization_self] at h1
    omega
  · intro hlt
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hp_prime.ne_zero hd0) hn0]
    intro r
    rw [Nat.factorization_mul hp_prime.ne_zero hd0, Finsupp.add_apply]
    by_cases hrp : r = p
    · subst hrp; rw [hp_prime.factorization_self]; omega
    · rw [prime_factorization_ne hp_prime hrp, zero_add]
      exact (Nat.factorization_le_iff_dvd hd0 hn0).mpr hd r

private lemma dvd_div_mul_primes_iff {n p q d : ℕ} (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors.erase p) (hd : d ∣ n) :
    d ∣ n / (q * p) ↔ ¬ p ^ (n.factorization p) ∣ d ∧ ¬ q ^ (n.factorization q) ∣ d := by
  have hq_mem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  obtain ⟨hp_prime, hp_dvd, -⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hq_prime, hq_dvd, -⟩ := Nat.mem_primeFactors.mp hq_mem
  have hcop : q.Coprime p := (Nat.coprime_primes hq_prime hp_prime).mpr (Finset.ne_of_mem_erase hq)
  have hqp_dvd : q * p ∣ n := hcop.mul_dvd_of_dvd_of_dvd hq_dvd hp_dvd
  have hdiv_swap : ∀ {a b : ℕ}, a ∣ n → b ∣ n → (a ∣ n / b ↔ b ∣ n / a) := fun {a b} ha hb ↦ by
    constructor <;> intro h
    · exact Nat.dvd_div_of_mul_dvd (by
        have := Nat.mul_dvd_mul_left b h; rwa [Nat.mul_div_cancel' hb, mul_comm] at this)
    · exact Nat.dvd_div_of_mul_dvd (by
        have := Nat.mul_dvd_mul_left a h; rwa [Nat.mul_div_cancel' ha, mul_comm] at this)
  have h2 : q * p ∣ n / d ↔ p ∣ n / d ∧ q ∣ n / d := by
    rw [and_comm]
    exact ⟨fun h ↦ ⟨(dvd_mul_right q p).trans h, (dvd_mul_left p q).trans h⟩,
      fun ⟨hq', hp'⟩ ↦ hcop.mul_dvd_of_dvd_of_dvd hq' hp'⟩
  rw [hdiv_swap hd hqp_dvd, h2, ← hdiv_swap hd hp_dvd, ← hdiv_swap hd hq_dvd,
    dvd_div_prime_iff_not_ordProj_dvd hp hd, dvd_div_prime_iff_not_ordProj_dvd hq_mem hd]

private lemma ordCompl_dvd_iff_forall_ordProj_dvd {n p d : ℕ} (hp : p ∈ n.primeFactors)
    (hd : d ∣ n) :
    n / p ^ (n.factorization p) ∣ d ↔
      ∀ q ∈ n.primeFactors.erase p, q ^ (n.factorization q) ∣ d := by
  obtain ⟨hp_prime, -, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hd0 : d ≠ 0 := fun h ↦ hn0 (zero_dvd_iff.mp (h ▸ hd))
  have hm_dvd : n / p ^ n.factorization p ∣ n := Nat.div_dvd_of_dvd (Nat.ordProj_dvd n p)
  have hm0 : n / p ^ n.factorization p ≠ 0 := (Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd n p)) (pow_pos hp_prime.pos _)).ne'
  constructor
  · intro hmd q hq
    have hq_prime : q.Prime := (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hq)).1
    have hcop : (q ^ n.factorization q).Coprime (p ^ n.factorization p) :=
      ((Nat.coprime_primes hq_prime hp_prime).mpr (Finset.ne_of_mem_erase hq)).pow _ _
    have hq_m : q ^ n.factorization q ∣ n / p ^ n.factorization p :=
      hcop.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm ▸
        Nat.ordProj_dvd n q)
    exact hq_m.trans hmd
  · intro hall
    rw [← Nat.factorization_le_iff_dvd hm0 hd0]
    intro r
    have h1 : (n / p ^ n.factorization p).factorization r ≤ n.factorization r :=
      (Nat.factorization_le_iff_dvd hm0 hn0).mpr hm_dvd r
    by_cases hr : r ∈ n.primeFactors.erase p
    · have hr_prime : r.Prime := (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hr)).1
      exact h1.trans ((hr_prime.pow_dvd_iff_le_factorization hd0).mp (hall r hr))
    · by_cases hrp : r = p
      · subst hrp
        rw [Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_ordCompl hp_prime hn0)]
        exact Nat.zero_le _
      · have hnz : n.factorization r = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact fun h ↦ hr (Finset.mem_erase.mpr ⟨hrp, h⟩)
        omega

private lemma cyclicPrimeCutsetSize_eq_mul_add {n p : ℕ} (hp : p ∈ n.primeFactors) :
    cyclicPrimeCutsetSize n p =
      p ^ (n.factorization p - 1) *
        (n / p ^ (n.factorization p) + (p - 2) * (n / p ^ (n.factorization p)).totient) := by
  obtain ⟨hp_prime, hp_dvd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hα : 1 ≤ n.factorization p := hp_prime.factorization_pos_of_dvd hn0 hp_dvd
  have htot : n.totient =
      p ^ (n.factorization p - 1) * (p - 1) * (n / p ^ n.factorization p).totient := by
    conv_lhs => rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd n p)]
    rw [Nat.totient_mul (coprime_ordProj_ordCompl hp_prime hn0), Nat.totient_prime_pow hp_prime hα]
  have hsub : p ^ (n.factorization p - 1) * (n / p ^ n.factorization p).totient ≤
      n.totient + n / p := (le_div_prime_totient_compl hp).trans (Nat.le_add_left _ _)
  rw [cyclicPrimeCutsetSize_def, ← Nat.cast_inj (R := ℤ), Nat.cast_sub hsub, htot,
    div_prime_eq_pow_pred_mul_ordCompl hp]
  push_cast [Nat.cast_sub (show 1 ≤ p from hp_prime.pos), Nat.cast_sub hp_prime.two_le]
  ring

private lemma totient_eq_sub_one_iff_prime {m : ℕ} (hm : 2 ≤ m) :
    m.totient = m - 1 ↔ m.Prime := by
  refine ⟨fun htot ↦ by_contra fun hnp ↦ ?_, fun h ↦ Nat.totient_prime h⟩
  set d := m.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ m := Nat.minFac_dvd m
  have hd_lt : d < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) fun h ↦ hnp (h ▸ hd_prime)
  have hsub : (Finset.range m).filter m.Coprime ⊆ ((Finset.range m).erase 0).erase d := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range]
    refine ⟨?_, ?_, hx.1⟩
    · rintro rfl
      exact hd_prime.ne_one (Nat.dvd_one.mp (hx.2 ▸ Nat.dvd_gcd hd_dvd dvd_rfl))
    · rintro rfl
      have hm1 : m = 1 := by simpa [Nat.Coprime] using hx.2
      omega
  have hcard_le := Finset.card_le_card hsub
  have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hd_mem : d ∈ (Finset.range m).erase 0 :=
    Finset.mem_erase.mpr ⟨hd_prime.ne_zero, Finset.mem_range.mpr hd_lt⟩
  rw [← Nat.totient_eq_card_coprime, Finset.card_erase_of_mem hd_mem,
    Finset.card_erase_of_mem h0_mem, Finset.card_range] at hcard_le
  omega

private lemma natCard_multiplicative_zmod {n : ℕ} [NeZero n] :
    Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]

private lemma finite_multiplicative_zmod (n : ℕ) [NeZero n] :
    Finite (Multiplicative (ZMod n)) :=
  Finite.of_equiv (ZMod n) Multiplicative.ofAdd

private lemma isCyclic_multiplicative_zmod (n : ℕ) [NeZero n] :
    IsCyclic (Multiplicative (ZMod n)) := by
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨Multiplicative.ofAdd (1 : ZMod n), (Subgroup.eq_top_iff' _).mpr fun x ↦ ?_⟩
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨(Multiplicative.toAdd x).val, ?_⟩
  change Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℤ) • (1 : ZMod n)) = x
  simp

private lemma orderOf_multiplicative_zmod_coe {n : ℕ} [NeZero n] (a : ℕ) :
    orderOf (Multiplicative.ofAdd (a : ZMod n)) = n / Nat.gcd n a := by
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe a (NeZero.ne n)]

private lemma reachable_induce_of_orderOf_dvd {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {S : Set G} {a b : (Sᶜ : Set G)} (hdvd : orderOf a.1 ∣ orderOf b.1) :
    ((powerGraph G).induce Sᶜ).Reachable a b := by
  rcases eq_or_ne a b with rfl | hne
  · exact .rfl
  · exact SimpleGraph.Adj.reachable (powerGraph_adj.mpr ⟨Subtype.coe_ne_coe.mpr hne,
      Or.inl (mem_zpowers_iff_orderOf_dvd.mpr hdvd)⟩)

end ArithmeticHelpers

/-! ### 3. Minimal Prime Cutsets and the Upper Bound `cyclicAlpha` -/

section MinimalPrimeCutset

private lemma notMem_cyclicPrimeCutset_iff {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p ∈ (Nat.card G).primeFactors) {x : G} :
    x ∉ cyclicPrimeCutset G p ↔
      (p ^ ((Nat.card G).factorization p) ∣ orderOf x ∧ orderOf x < Nat.card G) ∨
        (¬ p ^ ((Nat.card G).factorization p) ∣ orderOf x ∧
          Nat.card G / p ^ ((Nat.card G).factorization p) ∣ orderOf x) := by
  have hxn : orderOf x ∣ Nat.card G := orderOf_dvd_natCard x
  have hle : orderOf x ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos hxn
  rw [mem_cyclicPrimeCutset_iff, not_or, not_exists]
  constructor
  · rintro ⟨hne, hno⟩
    by_cases hpα : p ^ ((Nat.card G).factorization p) ∣ orderOf x
    · exact Or.inl ⟨hpα, lt_of_le_of_ne hle hne⟩
    · refine Or.inr ⟨hpα, (ordCompl_dvd_iff_forall_ordProj_dvd hp hxn).mpr fun q hq ↦ ?_⟩
      exact by_contra fun hnq ↦ hno q ⟨hq, (dvd_div_mul_primes_iff hp hq hxn).mpr ⟨hpα, hnq⟩⟩
  · rintro (⟨hpα, hlt⟩ | ⟨hnpα, hm⟩)
    · exact ⟨hlt.ne, fun q ⟨hq, hdvd⟩ ↦ ((dvd_div_mul_primes_iff hp hq hxn).mp hdvd).1 hpα⟩
    · exact ⟨fun h ↦ hnpα (h ▸ Nat.ordProj_dvd _ _), fun q ⟨hq, hdvd⟩ ↦
        ((dvd_div_mul_primes_iff hp hq hxn).mp hdvd).2
          ((ordCompl_dvd_iff_forall_ordProj_dvd hp hxn).mp hm q hq)⟩

variable {G : Type*} [Group G] [Finite G] [IsCyclic G]

/-- In a finite cyclic group `G` whose order has at least two distinct prime factors, the
prime-indexed set `cyclicPrimeCutset G p` (for `p ∈ (Nat.card G).primeFactors`) is a minimal
vertex cutset of `Group.powerGraph G`. -/
theorem isMinimalVertexCutset_cyclicPrimeCutset (h2 : 2 ≤ (Nat.card G).primeFactors.card) {p : ℕ}
    (hp : p ∈ (Nat.card G).primeFactors) :
    (powerGraph G).IsMinimalVertexCutset (cyclicPrimeCutset G p) := by
  obtain ⟨hp_prime, hp_dvd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hn_pos : 0 < Nat.card G := Nat.card_pos
  have hpα_dvd : p ^ (Nat.card G).factorization p ∣ Nat.card G := Nat.ordProj_dvd _ p
  have hcop := coprime_ordProj_ordCompl hp_prime hn0
  have hn_eq : p ^ (Nat.card G).factorization p * (Nat.card G / p ^ (Nat.card G).factorization p) =
      Nat.card G := Nat.mul_div_cancel' hpα_dvd
  have hm_ge2 := ordCompl_ge_two h2 hp
  have hpα_lt : p ^ (Nat.card G).factorization p < Nat.card G := by
    calc p ^ (Nat.card G).factorization p
        = p ^ (Nat.card G).factorization p * 1 := (mul_one _).symm
      _ < p ^ (Nat.card G).factorization p * (Nat.card G / p ^ (Nat.card G).factorization p) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hp_prime.pos _)
      _ = Nat.card G := hn_eq
  obtain ⟨u₀, hu₀⟩ := orderSet_nonempty_of_dvd (G := G) hpα_dvd
  have hu₀_ord : orderOf u₀ = p ^ (Nat.card G).factorization p := mem_orderSet_iff.mp hu₀
  have hu₀_notMem : u₀ ∉ cyclicPrimeCutset G p :=
    (notMem_cyclicPrimeCutset_iff hp).mpr (Or.inl ⟨hu₀_ord ▸ dvd_rfl, hu₀_ord ▸ hpα_lt⟩)
  have hnp_dvd : Nat.card G / p ∣ Nat.card G := Nat.div_dvd_of_dvd hp_dvd
  obtain ⟨v₀, hv₀⟩ := orderSet_nonempty_of_dvd (G := G) hnp_dvd
  have hv₀_ord : orderOf v₀ = Nat.card G / p := mem_orderSet_iff.mp hv₀
  have hv₀_not_pα : ¬ p ^ (Nat.card G).factorization p ∣ orderOf v₀ :=
    hv₀_ord ▸ (dvd_div_prime_iff_not_ordProj_dvd hp hnp_dvd).mp dvd_rfl
  have hv₀_notMem : v₀ ∉ cyclicPrimeCutset G p :=
    (notMem_cyclicPrimeCutset_iff hp).mpr (Or.inr ⟨hv₀_not_pα, by
      rw [hv₀_ord, div_prime_eq_pow_pred_mul_ordCompl hp]; exact dvd_mul_left _ _⟩)
  have hcut : (powerGraph G).IsVertexCutset (cyclicPrimeCutset G p) := by
    rw [SimpleGraph.isVertexCutset_iff_exists_not_reachable]
    refine ⟨⟨u₀, hu₀_notMem⟩, ⟨v₀, hv₀_notMem⟩, fun ⟨w⟩ ↦ ?_⟩
    have hstay : ∀ {a b : ((cyclicPrimeCutset G p)ᶜ : Set G)},
        ((powerGraph G).induce (cyclicPrimeCutset G p)ᶜ).Walk a b →
          p ^ (Nat.card G).factorization p ∣ orderOf a.1 →
            p ^ (Nat.card G).factorization p ∣ orderOf b.1 := by
      intro a b walk
      induction walk with
      | nil => exact id
      | @cons x y z hxy walk' ih =>
        intro hx_pα
        refine ih (by_contra fun hy_npα ↦ ?_)
        have hy_m : Nat.card G / p ^ (Nat.card G).factorization p ∣ orderOf y.1 :=
          (((notMem_cyclicPrimeCutset_iff hp).mp y.2).resolve_left fun h ↦ hy_npα h.1).2
        have hx_lt : orderOf x.1 < Nat.card G :=
          (((notMem_cyclicPrimeCutset_iff hp).mp x.2).resolve_right fun h ↦ h.1 hx_pα).2
        have hadj : (powerGraph G).Adj x.1 y.1 := hxy
        rw [powerGraph_adj, mem_zpowers_iff_orderOf_dvd, mem_zpowers_iff_orderOf_dvd] at hadj
        rcases hadj.2 with hxy_dvd | hyx_dvd
        · exact hy_npα (hx_pα.trans hxy_dvd)
        · have hnx : Nat.card G ∣ orderOf x.1 :=
            hn_eq ▸ hcop.mul_dvd_of_dvd_of_dvd hx_pα (hy_m.trans hyx_dvd)
          exact not_le_of_gt hx_lt (Nat.le_of_dvd (orderOf_pos x.1) hnx)
    exact hv₀_not_pα (hstay w (hu₀_ord ▸ dvd_rfl))
  rw [SimpleGraph.isMinimalVertexCutset_iff]
  refine ⟨hcut, fun T hTY hT ↦ Set.Subset.antisymm hTY fun y hyY ↦ by_contra fun hyT ↦ ?_⟩
  have hOn_T : orderSet G (Nat.card G) ⊆ T :=
    Set.subset_union_left.trans (orderSet_card_union_one_subset_of_isVertexCutset hT)
  have hy_ne_n : orderOf y ≠ Nat.card G := fun h ↦ hyT (hOn_T (mem_orderSet_iff.mpr h))
  obtain ⟨q, hq_erase, hy_dvd_qp⟩ := (mem_cyclicPrimeCutset_iff.mp hyY).resolve_left hy_ne_n
  have hqp : q ≠ p := Finset.ne_of_mem_erase hq_erase
  obtain ⟨hq_prime, hq_dvd, -⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hq_erase)
  obtain ⟨wq, hwq⟩ := orderSet_nonempty_of_dvd (G := G) (Nat.div_dvd_of_dvd hq_dvd)
  have hwq_ord : orderOf wq = Nat.card G / q := mem_orderSet_iff.mp hwq
  have hpα_nq : p ^ (Nat.card G).factorization p ∣ Nat.card G / q := by
    have hcop_q : (p ^ (Nat.card G).factorization p).Coprime q :=
      ((Nat.coprime_primes hp_prime hq_prime).mpr hqp.symm).pow_left _
    exact hcop_q.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' hq_dvd).symm ▸ hpα_dvd)
  have hwq_notY : wq ∉ cyclicPrimeCutset G p :=
    (notMem_cyclicPrimeCutset_iff hp).mpr
      (Or.inl ⟨hwq_ord ▸ hpα_nq, hwq_ord ▸ Nat.div_lt_self hn_pos hq_prime.one_lt⟩)
  have hu₀T : u₀ ∉ T := fun h ↦ hu₀_notMem (hTY h)
  have hv₀T : v₀ ∉ T := fun h ↦ hv₀_notMem (hTY h)
  have hwqT : wq ∉ T := fun h ↦ hwq_notY (hTY h)
  have hqp_dvd : q * p ∣ Nat.card G :=
    ((Nat.coprime_primes hq_prime hp_prime).mpr hqp).mul_dvd_of_dvd_of_dvd hq_dvd hp_dvd
  have hy_nq : orderOf y ∣ Nat.card G / q := hy_dvd_qp.trans <| by
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_dvd_of_dvd (Nat.dvd_div_of_mul_dvd hqp_dvd)
  have hy_np : orderOf y ∣ Nat.card G / p := hy_dvd_qp.trans <| by
    rw [mul_comm, ← Nat.div_div_eq_div_mul]
    exact Nat.div_dvd_of_dvd (Nat.dvd_div_of_mul_dvd (mul_comm q p ▸ hqp_dvd))
  have hu₀_v₀ : ((powerGraph G).induce Tᶜ).Reachable ⟨u₀, hu₀T⟩ ⟨v₀, hv₀T⟩ :=
    (reachable_induce_of_orderOf_dvd (a := ⟨u₀, hu₀T⟩) (b := ⟨wq, hwqT⟩)
      (by rw [hu₀_ord, hwq_ord]; exact hpα_nq)).trans
      ((reachable_induce_of_orderOf_dvd (a := ⟨y, hyT⟩) (b := ⟨wq, hwqT⟩)
        (by rw [hwq_ord]; exact hy_nq)).symm.trans
        (reachable_induce_of_orderOf_dvd (a := ⟨y, hyT⟩) (b := ⟨v₀, hv₀T⟩)
          (by rw [hv₀_ord]; exact hy_np)))
  have hall_v₀ : ∀ z : (Tᶜ : Set G), ((powerGraph G).induce Tᶜ).Reachable z ⟨v₀, hv₀T⟩ := fun z ↦ by
    by_cases hz_pα : p ^ (Nat.card G).factorization p ∣ orderOf z.1
    · exact (reachable_induce_of_orderOf_dvd (a := ⟨u₀, hu₀T⟩) (b := z)
        (by rw [hu₀_ord]; exact hz_pα)).symm.trans hu₀_v₀
    · exact reachable_induce_of_orderOf_dvd (a := z) (b := ⟨v₀, hv₀T⟩)
        (hv₀_ord ▸ (dvd_div_prime_iff_not_ordProj_dvd hp (orderOf_dvd_natCard z.1)).mpr hz_pα)
  exact (SimpleGraph.isVertexCutset_iff _ _).mp hT fun a b ↦ (hall_v₀ a).trans (hall_v₀ b).symm

/-- In a finite cyclic group `G`, for every `p ∈ (Nat.card G).primeFactors`, the cardinality of
`cyclicPrimeCutset G p` equals `cyclicPrimeCutsetSize (Nat.card G) p`. -/
theorem ncard_cyclicPrimeCutset {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors) :
    (cyclicPrimeCutset G p).ncard = cyclicPrimeCutsetSize (Nat.card G) p := by
  obtain ⟨hp_prime, hp_dvd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hn_pos : 0 < Nat.card G := Nat.card_pos
  have hα : 1 ≤ (Nat.card G).factorization p := hp_prime.factorization_pos_of_dvd hn0 hp_dvd
  have hpα_dvd : p ^ (Nat.card G).factorization p ∣ Nat.card G := Nat.ordProj_dvd _ p
  have hn_eq : p ^ (Nat.card G).factorization p * (Nat.card G / p ^ (Nat.card G).factorization p) =
      Nat.card G := Nat.mul_div_cancel' hpα_dvd
  have hcop := coprime_ordProj_ordCompl hp_prime hn0
  have hm_pos : 0 < Nat.card G / p ^ (Nat.card G).factorization p :=
    Nat.div_pos (Nat.le_of_dvd hn_pos hpα_dvd) (pow_pos hp_prime.pos _)
  let H : Set G := (cyclicOrderSubgroup G (Nat.card G / p) : Set G)
  let B₂ : Set G := {x : G | ¬ p ^ (Nat.card G).factorization p ∣ orderOf x ∧
    Nat.card G / p ^ (Nat.card G).factorization p ∣ orderOf x}
  have hH_iff : ∀ x : G, x ∈ H ↔ ¬ p ^ (Nat.card G).factorization p ∣ orderOf x := fun x ↦ by
    simpa [H] using dvd_div_prime_iff_not_ordProj_dvd hp (orderOf_dvd_natCard x)
  have hB₂_sub : B₂ ⊆ H := fun x hx ↦ (hH_iff x).mpr hx.1
  have hY_eq : cyclicPrimeCutset G p = orderSet G (Nat.card G) ∪ (H \ B₂) := by
    ext x
    rw [← not_iff_not, notMem_cyclicPrimeCutset_iff hp]
    have hle : orderOf x ≤ Nat.card G := Nat.le_of_dvd hn_pos (orderOf_dvd_natCard x)
    simp only [Set.mem_union, Set.mem_sdiff, mem_orderSet_iff, hH_iff, B₂, Set.mem_ofPred_eq]
    by_cases hpα : p ^ (Nat.card G).factorization p ∣ orderOf x
    · simp only [hpα, not_true_eq_false, false_and, or_false, true_and]
      exact ⟨fun h ↦ h.ne, fun hne ↦ lt_of_le_of_ne hle hne⟩
    · have hne : orderOf x ≠ Nat.card G := fun h ↦ hpα (h ▸ hpα_dvd)
      simp [hpα, hne]
  have hdisj_OH : Disjoint (orderSet G (Nat.card G)) (H \ B₂) :=
    Set.disjoint_left.mpr fun x hxO hxH ↦ ((hH_iff x).mp hxH.1) (mem_orderSet_iff.mp hxO ▸ hpα_dvd)
  have hB₂_eq : B₂ = ⋃ j ∈ Finset.range ((Nat.card G).factorization p),
      orderSet G (p ^ j * (Nat.card G / p ^ (Nat.card G).factorization p)) := by
    ext x
    simp only [B₂, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, mem_orderSet_iff]
    constructor
    · rintro ⟨hnpα, ⟨k, hk⟩⟩
      have hk_dvd : k ∣ p ^ (Nat.card G).factorization p := by
        refine Nat.dvd_of_mul_dvd_mul_left hm_pos ?_
        rw [mul_comm _ (p ^ _), hn_eq, ← hk]
        exact orderOf_dvd_natCard x
      obtain ⟨j, hj_le, rfl⟩ := (Nat.dvd_prime_pow hp_prime).mp hk_dvd
      refine ⟨j, lt_of_le_of_ne hj_le fun hj ↦ hnpα (by rw [hk, hj]; exact dvd_mul_left _ _),
        by rw [hk, mul_comm]⟩
    · rintro ⟨j, hj, hxord⟩
      refine ⟨fun hdiv ↦ not_le_of_gt hj ((Nat.pow_dvd_pow_iff_le_right hp_prime.one_lt).mp
        (hcop.dvd_of_dvd_mul_right (hxord ▸ hdiv))), hxord ▸ dvd_mul_left _ _⟩
  have hB₂_ncard : B₂.ncard =
      p ^ ((Nat.card G).factorization p - 1) *
        (Nat.card G / p ^ (Nat.card G).factorization p).totient := by
    rw [hB₂_eq, ncard_biUnion_finset]
    · have hcongr :
          ∑ j ∈ Finset.range ((Nat.card G).factorization p),
              (orderSet G (p ^ j * (Nat.card G / p ^ (Nat.card G).factorization p))).ncard =
            ∑ j ∈ Finset.range ((Nat.card G).factorization p),
              (p ^ j).totient * (Nat.card G / p ^ (Nat.card G).factorization p).totient :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj_le : j ≤ (Nat.card G).factorization p := le_of_lt (Finset.mem_range.mp hj)
          have hdvd_n : p ^ j * (Nat.card G / p ^ (Nat.card G).factorization p) ∣ Nat.card G := by
            conv_rhs => rw [← hn_eq]
            exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p hj_le) _
          rw [ncard_orderSet_eq_totient hdvd_n,
            Nat.totient_mul (hcop.coprime_dvd_left (Nat.pow_dvd_pow p hj_le))]
      rw [hcongr, ← Finset.sum_mul, sum_range_totient_prime_pow_of_pos hp_prime hα]
    · intro j₁ _ j₂ _ hne
      exact disjoint_orderSet_of_ne fun heq ↦
        hne (Nat.pow_right_injective hp_prime.two_le (Nat.eq_of_mul_eq_mul_right hm_pos heq))
  rw [hY_eq, Set.ncard_union_eq hdisj_OH, ncard_orderSet_eq_totient dvd_rfl,
    Set.ncard_sdiff hB₂_sub, ncard_coe_cyclicOrderSubgroup (Nat.div_dvd_of_dvd hp_dvd),
    hB₂_ncard, cyclicPrimeCutsetSize_def]
  have hle_sub := le_div_prime_totient_compl hp
  omega

/-- In a finite cyclic group `G`, for every `p ∈ (Nat.card G).primeFactors`, the extended
cardinality of `cyclicPrimeCutset G p` equals `(cyclicPrimeCutsetSize (Nat.card G) p : ℕ∞)`. -/
theorem encard_cyclicPrimeCutset {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors) :
    (cyclicPrimeCutset G p).encard = cyclicPrimeCutsetSize (Nat.card G) p := by
  rw [← Set.Finite.cast_ncard_eq (Set.toFinite _), ncard_cyclicPrimeCutset hp]

/-- In a finite cyclic group `G` whose order has at least two distinct prime factors, the vertex
connectivity of `Group.powerGraph G` is bounded above by `cyclicAlpha (Nat.card G)`. -/
theorem vertexConnectivity_powerGraph_le_cyclicAlpha
    (h2 : 2 ≤ (Nat.card G).primeFactors.card) :
    (powerGraph G).vertexConnectivity ≤ cyclicAlpha (Nat.card G) := by
  have hne : (Nat.card G).primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  have hp : (Nat.card G).primeFactors.max' hne ∈ (Nat.card G).primeFactors := Finset.max'_mem _ hne
  rw [cyclicAlpha_eq_of_nonempty hne, ← encard_cyclicPrimeCutset (G := G) hp]
  exact SimpleGraph.vertexConnectivity_le_encard_of_isVertexCutset
    (isMinimalVertexCutset_cyclicPrimeCutset h2 hp).isVertexCutset

/-- For every natural number `n` with at least two distinct prime factors, the vertex connectivity
of `Group.powerGraph (Multiplicative (ZMod n))` is at most `cyclicAlpha n`. -/
theorem vertexConnectivity_powerGraph_zmod_le_cyclicAlpha {n : ℕ}
    (h2 : 2 ≤ n.primeFactors.card) :
    (powerGraph (Multiplicative (ZMod n))).vertexConnectivity ≤ cyclicAlpha n := by
  have hn0 : n ≠ 0 := fun h0 ↦ by simp [h0] at h2
  have : NeZero n := ⟨hn0⟩
  have := finite_multiplicative_zmod n
  have := isCyclic_multiplicative_zmod n
  simpa [natCard_multiplicative_zmod] using
    vertexConnectivity_powerGraph_le_cyclicAlpha (G := Multiplicative (ZMod n))
      (by simpa [natCard_multiplicative_zmod] using h2)

end MinimalPrimeCutset

/-! ### 4. Two-Prime-Factor Minimum Cutsets and Exact Vertex Connectivity -/

section TwoPrimeCutset

private lemma primeFactors_mul_prime_pow {p q α₁ α₂ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) :
    (p ^ α₁ * q ^ α₂).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    Nat.primeFactors_pow _ (by omega), Nat.primeFactors_pow _ (by omega),
    hp.primeFactors, hq.primeFactors]
  ext r; simp

private lemma div_mul_primes_of_two_primes {p q α₁ α₂ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) :
    (p ^ α₁ * q ^ α₂) / (q * p) = p ^ (α₁ - 1) * q ^ (α₂ - 1) := by
  have h1 : p ^ α₁ = p * p ^ (α₁ - 1) := by
    conv_lhs => rw [show α₁ = (α₁ - 1) + 1 by omega, pow_succ']
  have h2 : q ^ α₂ = q * q ^ (α₂ - 1) := by
    conv_lhs => rw [show α₂ = (α₂ - 1) + 1 by omega, pow_succ']
  have heq : p ^ α₁ * q ^ α₂ = (q * p) * (p ^ (α₁ - 1) * q ^ (α₂ - 1)) := by rw [h1, h2]; ring
  rw [heq, Nat.mul_div_cancel_left _ (mul_pos hq.pos hp.pos)]

private lemma factorization_mul_prime_pow_left {p q α₁ α₂ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    (p ^ α₁ * q ^ α₂).factorization p = α₁ := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    hp.factorization_self, mul_one, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    prime_factorization_ne hq hpq, mul_zero, add_zero]

private lemma factorization_mul_prime_pow_right {p q α₁ α₂ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    (p ^ α₁ * q ^ α₂).factorization q = α₂ := by
  rw [mul_comm]
  exact factorization_mul_prime_pow_left hq hp hpq.symm

variable {G : Type*} [Group G] [Finite G] [IsCyclic G]

private lemma exists_max_uncovered_orderSet {p q α₁ α₂ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) (hcard : Nat.card G = p ^ α₁ * q ^ α₂)
    {X' : Set G} (hX' : X'.ncard < p ^ (α₁ - 1) * q ^ (α₂ - 1)) :
    ∃ j₀ < α₂, (¬ orderSet G (p ^ α₁ * q ^ j₀) ⊆ X') ∧
      (⋃ j ∈ Finset.Ioo j₀ α₂, orderSet G (p ^ α₁ * q ^ j)) ⊆ X' ∧
      (⋃ j ∈ Finset.Ioo j₀ α₂, orderSet G (p ^ α₁ * q ^ j)).ncard =
        (p ^ α₁).totient * (q ^ (α₂ - 1) - q ^ j₀) := by
  classical
  have hcop : ∀ j : ℕ, (p ^ α₁).Coprime (q ^ j) := fun j ↦
    ((Nat.coprime_primes hp hq).mpr hpq).pow _ _
  have hdisj : ∀ s : Finset ℕ, (s : Set ℕ).PairwiseDisjoint (fun j ↦ orderSet G (p ^ α₁ * q ^ j)) :=
    fun s j₁ _ j₂ _ hne ↦ disjoint_orderSet_of_ne fun heq ↦
      hne (Nat.pow_right_injective hq.two_le (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) heq))
  have hncard : ∀ j < α₂, (orderSet G (p ^ α₁ * q ^ j)).ncard =
      (p ^ α₁).totient * (q ^ j).totient := fun j hj ↦ by
    rw [ncard_orderSet_eq_totient
        (hcard ▸ Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow q (le_of_lt hj))),
      Nat.totient_mul (hcop j)]
  have hne : ((Finset.range α₂).filter fun j ↦ ¬ orderSet G (p ^ α₁ * q ^ j) ⊆ X').Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ⋃ j ∈ Finset.range α₂, orderSet G (p ^ α₁ * q ^ j) ⊆ X' :=
      Set.iUnion₂_subset fun j hj ↦ by_contra fun hnot ↦
        Finset.notMem_empty j (hemp ▸ Finset.mem_filter.mpr ⟨hj, hnot⟩)
    have hle := Set.ncard_le_ncard hall
    rw [ncard_biUnion_finset _ _ (hdisj _),
      Finset.sum_congr rfl fun j hj ↦ hncard j (Finset.mem_range.mp hj), ← Finset.mul_sum,
      sum_range_totient_prime_pow_of_pos hq hα₂, Nat.totient_prime_pow hp hα₁] at hle
    have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    have hge : p ^ (α₁ - 1) * q ^ (α₂ - 1) ≤ p ^ (α₁ - 1) * (p - 1) * q ^ (α₂ - 1) := by
      simpa using Nat.mul_le_mul_right (q ^ (α₂ - 1)) (Nat.mul_le_mul_left (p ^ (α₁ - 1)) hp1)
    omega
  set S := (Finset.range α₂).filter fun j ↦ ¬ orderSet G (p ^ α₁ * q ^ j) ⊆ X'
  set j₀ := S.max' hne
  have hj₀_mem := Finset.mem_filter.mp (Finset.max'_mem S hne)
  have hj₀_lt : j₀ < α₂ := Finset.mem_range.mp hj₀_mem.1
  refine ⟨j₀, hj₀_lt, hj₀_mem.2, ?_, ?_⟩
  · refine Set.iUnion₂_subset fun j hj ↦ by_contra fun hnot ↦ ?_
    have hle := Finset.le_max' S j
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ioo.mp hj).2, hnot⟩)
    have hgt := (Finset.mem_Ioo.mp hj).1
    omega
  · rw [ncard_biUnion_finset _ _ (hdisj _),
      Finset.sum_congr rfl fun j hj ↦ hncard j (Finset.mem_Ioo.mp hj).2, ← Finset.mul_sum,
      sum_Ioo_totient_prime_pow hq hj₀_lt]

omit [Finite G] in
/-- When a cyclic group `G` has order `p ^ α₁ * q ^ α₂` for distinct primes `p, q` with
`1 ≤ α₁` and `1 ≤ α₂`, `cyclicPrimeCutset G p` equals
`orderSet G (Nat.card G) ∪ (cyclicOrderSubgroup G (p ^ (α₁ - 1) * q ^ (α₂ - 1)) : Set G)`. -/
theorem cyclicPrimeCutset_eq_union_cyclicOrderSubgroup_of_two_primes {p q α₁ α₂ : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂)
    (hcard : Nat.card G = p ^ α₁ * q ^ α₂) :
    cyclicPrimeCutset G p =
      orderSet G (Nat.card G) ∪
        (cyclicOrderSubgroup G (p ^ (α₁ - 1) * q ^ (α₂ - 1)) : Set G) := by
  have herase : (Nat.card G).primeFactors.erase p = {q} := by
    rw [hcard, primeFactors_mul_prime_pow hp hq hα₁ hα₂]
    ext r
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hrp, h⟩ ↦ h.resolve_left hrp, fun h ↦ ⟨h ▸ hpq.symm, Or.inr h⟩⟩
  rw [cyclicPrimeCutset_eq_biUnion_cyclicOrderSubgroup, herase]
  simp [hcard, div_mul_primes_of_two_primes hp hq hα₁ hα₂]

omit [Finite G] in
/-- When a cyclic group `G` has order `p ^ α₁ * q ^ α₂` for distinct primes `p, q` with
`1 ≤ α₁` and `1 ≤ α₂`, the two prime-indexed cutsets `cyclicPrimeCutset G p` and
`cyclicPrimeCutset G q` coincide. -/
theorem cyclicPrimeCutset_eq_of_two_primes {p q α₁ α₂ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) (hcard : Nat.card G = p ^ α₁ * q ^ α₂) :
    cyclicPrimeCutset G p = cyclicPrimeCutset G q := by
  rw [cyclicPrimeCutset_eq_union_cyclicOrderSubgroup_of_two_primes hp hq hpq hα₁ hα₂ hcard,
    cyclicPrimeCutset_eq_union_cyclicOrderSubgroup_of_two_primes hq hp hpq.symm hα₂ hα₁
      (by rwa [mul_comm]), mul_comm (q ^ (α₂ - 1))]

/-- When a finite cyclic group `G` has order `p ^ α₁ * q ^ α₂` for distinct primes `p, q` with
`1 ≤ α₁` and `1 ≤ α₂`, the cardinality of `cyclicPrimeCutset G p` equals
`(Nat.card G).totient + p ^ (α₁ - 1) * q ^ (α₂ - 1)`. -/
theorem ncard_cyclicPrimeCutset_of_two_primes {p q α₁ α₂ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) (hcard : Nat.card G = p ^ α₁ * q ^ α₂) :
    (cyclicPrimeCutset G p).ncard =
      (Nat.card G).totient + p ^ (α₁ - 1) * q ^ (α₂ - 1) := by
  rw [cyclicPrimeCutset_eq_union_cyclicOrderSubgroup_of_two_primes hp hq hpq hα₁ hα₂ hcard]
  have hdvd : p ^ (α₁ - 1) * q ^ (α₂ - 1) ∣ Nat.card G :=
    hcard ▸ mul_dvd_mul (Nat.pow_dvd_pow p (Nat.sub_le _ _)) (Nat.pow_dvd_pow q (Nat.sub_le _ _))
  have hlt : p ^ (α₁ - 1) * q ^ (α₂ - 1) < Nat.card G :=
    hcard ▸ lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (by omega)) (pow_pos hq.pos _))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq.pos (Nat.sub_le _ _)))
  have hdisj : Disjoint (orderSet G (Nat.card G))
      (cyclicOrderSubgroup G (p ^ (α₁ - 1) * q ^ (α₂ - 1)) : Set G) :=
    Set.disjoint_left.mpr fun x hxO hxH ↦ by
      rw [SetLike.mem_coe, mem_cyclicOrderSubgroup_iff, mem_orderSet_iff.mp hxO] at hxH
      exact not_le_of_gt hlt (Nat.le_of_dvd (mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hxH)
  rw [Set.ncard_union_eq hdisj, ncard_orderSet_eq_totient dvd_rfl,
    ncard_coe_cyclicOrderSubgroup hdvd]

/-- When a finite cyclic group `G` has order `p ^ α₁ * q ^ α₂` for distinct primes `p, q` with
`1 ≤ α₁` and `1 ≤ α₂`, `cyclicPrimeCutset G p` is a minimum vertex cutset of
`Group.powerGraph G`. -/
theorem isMinimumVertexCutset_cyclicPrimeCutset_of_two_primes {p q α₁ α₂ : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂)
    (hcard : Nat.card G = p ^ α₁ * q ^ α₂) :
    (powerGraph G).IsMinimumVertexCutset (cyclicPrimeCutset G p) := by
  have hpf : (Nat.card G).primeFactors = {p, q} :=
    hcard ▸ primeFactors_mul_prime_pow hp hq hα₁ hα₂
  have hY_cut : (powerGraph G).IsVertexCutset (cyclicPrimeCutset G p) :=
    (isMinimalVertexCutset_cyclicPrimeCutset (by rw [hpf, Finset.card_pair hpq])
      (by rw [hpf]; simp)).isVertexCutset
  rw [SimpleGraph.isMinimumVertexCutset_iff]
  refine ⟨hY_cut, fun X hX ↦ ?_⟩
  rw [← Set.Finite.cast_ncard_eq (Set.toFinite _), ← Set.Finite.cast_ncard_eq (Set.toFinite _),
    Nat.cast_le, ncard_cyclicPrimeCutset_of_two_primes hp hq hpq hα₁ hα₂ hcard]
  by_contra hlt
  push Not at hlt
  have hOn_X : orderSet G (Nat.card G) ⊆ X :=
    Set.subset_union_left.trans (orderSet_card_union_one_subset_of_isVertexCutset hX)
  set X' : Set G := X \ orderSet G (Nat.card G)
  have hX'_ncard : X'.ncard < p ^ (α₁ - 1) * q ^ (α₂ - 1) := by
    have hdiff : X'.ncard = X.ncard - (Nat.card G).totient := by
      rw [Set.ncard_sdiff hOn_X, ncard_orderSet_eq_totient dvd_rfl]
    have hle : (Nat.card G).totient ≤ X.ncard := by
      rw [← ncard_orderSet_eq_totient (G := G) dvd_rfl]
      exact Set.ncard_le_ncard hOn_X
    omega
  obtain ⟨j₀, hj₀_lt, hj₀_not, hSA_sub, hSA_ncard⟩ :=
    exists_max_uncovered_orderSet hp hq hpq hα₁ hα₂ hcard hX'_ncard
  obtain ⟨i₀, hi₀_lt, hi₀_not, hSB_sub, hSB_ncard⟩ :=
    exists_max_uncovered_orderSet hq hp hpq.symm hα₂ hα₁
      (by rwa [mul_comm]) (by rwa [mul_comm])
  let SA : Set G := ⋃ j ∈ Finset.Ioo j₀ α₂, orderSet G (p ^ α₁ * q ^ j)
  let SB : Set G := ⋃ i ∈ Finset.Ioo i₀ α₁, orderSet G (q ^ α₂ * p ^ i)
  let Hle : Set G := (cyclicOrderSubgroup G (p ^ i₀ * q ^ j₀) : Set G)
  have hcop_pq : ∀ a b : ℕ, (p ^ a).Coprime (q ^ b) := fun a b ↦
    ((Nat.coprime_primes hp hq).mpr hpq).pow a b
  have hdisj_AB : Disjoint SA SB := Set.disjoint_left.mpr fun w hwA hwB ↦ by
    simp only [SA, SB, Set.mem_iUnion, Finset.mem_Ioo, mem_orderSet_iff] at hwA hwB
    obtain ⟨j, -, hwj⟩ := hwA
    obtain ⟨i, ⟨-, hi⟩, hwi⟩ := hwB
    have h1 := congrArg (fun k ↦ k.factorization p) (hwj.symm.trans (hwi.trans (mul_comm _ _)))
    rw [factorization_mul_prime_pow_left hp hq hpq,
      factorization_mul_prime_pow_left hp hq hpq] at h1
    omega
  have hdisj_AH : Disjoint SA Hle := Set.disjoint_left.mpr fun w hwA hwH ↦ by
    simp only [SA, Set.mem_iUnion, Finset.mem_Ioo, mem_orderSet_iff] at hwA
    obtain ⟨j, -, hwj⟩ := hwA
    rw [SetLike.mem_coe, mem_cyclicOrderSubgroup_iff, hwj] at hwH
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      ((hcop_pq α₁ j₀).dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hwH))
    omega
  have hdisj_BH : Disjoint SB Hle := Set.disjoint_left.mpr fun w hwB hwH ↦ by
    simp only [SB, Set.mem_iUnion, Finset.mem_Ioo, mem_orderSet_iff] at hwB
    obtain ⟨i, -, hwi⟩ := hwB
    rw [SetLike.mem_coe, mem_cyclicOrderSubgroup_iff, hwi] at hwH
    have hle := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp
      ((hcop_pq i₀ α₂).symm.dvd_of_dvd_mul_left ((dvd_mul_right _ _).trans hwH))
    omega
  have hnot_Hle_sub : ¬ Hle ⊆ X' := by
    intro hHle_sub
    have hle := Set.ncard_le_ncard (Set.union_subset (Set.union_subset hSA_sub hSB_sub) hHle_sub)
    have hHle_ncard : Hle.ncard = p ^ i₀ * q ^ j₀ := ncard_coe_cyclicOrderSubgroup <|
      hcard ▸ mul_dvd_mul
        (Nat.pow_dvd_pow p (le_of_lt hi₀_lt)) (Nat.pow_dvd_pow q (le_of_lt hj₀_lt))
    rw [Set.ncard_union_eq (Disjoint.union_left hdisj_AH hdisj_BH), Set.ncard_union_eq hdisj_AB,
      hSA_ncard, hSB_ncard, hHle_ncard,
      Nat.totient_prime_pow hp hα₁, Nat.totient_prime_pow hq hα₂] at hle
    have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    have hq1 : 1 ≤ q - 1 := by have := hq.two_le; omega
    have hP : p ^ i₀ ≤ p ^ (α₁ - 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have hQ : q ^ j₀ ≤ q ^ (α₂ - 1) := Nat.pow_le_pow_right hq.pos (by omega)
    have h1 : p ^ (α₁ - 1) * (q ^ (α₂ - 1) - q ^ j₀) ≤
        p ^ (α₁ - 1) * (p - 1) * (q ^ (α₂ - 1) - q ^ j₀) :=
      Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_left (p ^ (α₁ - 1)) hp1)
    have h2 : q ^ (α₂ - 1) * (p ^ (α₁ - 1) - p ^ i₀) ≤
        q ^ (α₂ - 1) * (q - 1) * (p ^ (α₁ - 1) - p ^ i₀) :=
      Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_left (q ^ (α₂ - 1)) hq1)
    have halg : p ^ (α₁ - 1) * q ^ (α₂ - 1) ≤
        p ^ (α₁ - 1) * (q ^ (α₂ - 1) - q ^ j₀) +
          q ^ (α₂ - 1) * (p ^ (α₁ - 1) - p ^ i₀) + p ^ i₀ * q ^ j₀ := by
      rw [← Int.ofNat_le]
      push_cast [Nat.cast_sub hP, Nat.cast_sub hQ]
      nlinarith [show (p ^ i₀ : ℤ) ≤ (p ^ (α₁ - 1) : ℤ) by exact_mod_cast hP,
        show (q ^ j₀ : ℤ) ≤ (q ^ (α₂ - 1) : ℤ) by exact_mod_cast hQ]
    omega
  obtain ⟨x, hxH, hxX'⟩ := Set.not_subset.mp hnot_Hle_sub
  obtain ⟨u₀, hu₀A, hu₀X'⟩ := Set.not_subset.mp hj₀_not
  obtain ⟨v₀, hv₀B, hv₀X'⟩ := Set.not_subset.mp hi₀_not
  have hx_notX : x ∉ X := fun hxX ↦ hxX' ⟨hxX, fun hxO ↦ by
    rw [SetLike.mem_coe, mem_cyclicOrderSubgroup_iff, mem_orderSet_iff.mp hxO, hcard] at hxH
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      ((hcop_pq α₁ j₀).dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hxH))
    omega⟩
  have hu₀_notX : u₀ ∉ X := fun hu₀X ↦ hu₀X' ⟨hu₀X, fun hu₀O ↦ by
    have := Nat.pow_right_injective hq.two_le (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _)
      ((mem_orderSet_iff.mp hu₀A).symm.trans ((mem_orderSet_iff.mp hu₀O).trans hcard)))
    omega⟩
  have hv₀_notX : v₀ ∉ X := fun hv₀X ↦ hv₀X' ⟨hv₀X, fun hv₀O ↦ by
    have := Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos _)
      ((mem_orderSet_iff.mp hv₀B).symm.trans ((mem_orderSet_iff.mp hv₀O).trans
        (hcard.trans (mul_comm _ _)))))
    omega⟩
  have hx_ord : orderOf x ∣ p ^ i₀ * q ^ j₀ := mem_cyclicOrderSubgroup_iff.mp hxH
  have hu₀_ord : orderOf u₀ = p ^ α₁ * q ^ j₀ := mem_orderSet_iff.mp hu₀A
  have hv₀_ord : orderOf v₀ = p ^ i₀ * q ^ α₂ := (mem_orderSet_iff.mp hv₀B).trans (mul_comm _ _)
  have hxu : ((powerGraph G).induce Xᶜ).Reachable ⟨x, hx_notX⟩ ⟨u₀, hu₀_notX⟩ :=
    reachable_induce_of_orderOf_dvd
      (hx_ord.trans (hu₀_ord ▸ Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (le_of_lt hi₀_lt)) _))
  have hxv : ((powerGraph G).induce Xᶜ).Reachable ⟨x, hx_notX⟩ ⟨v₀, hv₀_notX⟩ :=
    reachable_induce_of_orderOf_dvd
      (hx_ord.trans (hv₀_ord ▸ Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow q (le_of_lt hj₀_lt))))
  have hall : ∀ w : (Xᶜ : Set G), ((powerGraph G).induce Xᶜ).Reachable ⟨x, hx_notX⟩ w := fun w ↦ by
    have hwdvd : orderOf w.1 ∣ p ^ α₁ * q ^ α₂ := hcard ▸ orderOf_dvd_natCard w.1
    have hw0 : orderOf w.1 ≠ 0 := (orderOf_pos w.1).ne'
    have hprod_ne0 : p ^ α₁ * q ^ α₂ ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)
    have hw_eq :
        orderOf w.1 =
          p ^ (orderOf w.1).factorization p * q ^ (orderOf w.1).factorization q := by
      have hsub : (orderOf w.1).primeFactors ⊆ {p, q} :=
        primeFactors_mul_prime_pow hp hq hα₁ hα₂ ▸ Nat.primeFactors_mono hwdvd hprod_ne0
      have hprod : ∏ r ∈ (orderOf w.1).primeFactors, r ^ (orderOf w.1).factorization r =
          orderOf w.1 := by
        simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hw0
      conv_lhs =>
        rw [← hprod, Finset.prod_subset hsub fun r _ hr ↦ by
          have h0 : (orderOf w.1).factorization r = 0 := by
            rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hr
          rw [h0, pow_zero], Finset.prod_pair hpq]
    have ha_le : (orderOf w.1).factorization p ≤ α₁ := by
      have := (Nat.factorization_le_iff_dvd hw0 hprod_ne0).mpr hwdvd p
      rwa [factorization_mul_prime_pow_left hp hq hpq] at this
    have hb_le : (orderOf w.1).factorization q ≤ α₂ := by
      have := (Nat.factorization_le_iff_dvd hw0 hprod_ne0).mpr hwdvd q
      rwa [factorization_mul_prime_pow_right hp hq hpq] at this
    by_cases hbj : (orderOf w.1).factorization q ≤ j₀
    · exact hxu.trans (reachable_induce_of_orderOf_dvd (a := w) (b := ⟨u₀, hu₀_notX⟩) <| by
        rw [hw_eq, hu₀_ord]
        exact mul_dvd_mul (Nat.pow_dvd_pow p ha_le) (Nat.pow_dvd_pow q hbj)).symm
    · by_cases hai : (orderOf w.1).factorization p ≤ i₀
      · exact hxv.trans (reachable_induce_of_orderOf_dvd (a := w) (b := ⟨v₀, hv₀_notX⟩) <| by
          rw [hw_eq, hv₀_ord]
          exact mul_dvd_mul (Nat.pow_dvd_pow p hai) (Nat.pow_dvd_pow q hb_le)).symm
      · exact reachable_induce_of_orderOf_dvd (a := ⟨x, hx_notX⟩) (b := w) <| hx_ord.trans <| by
          rw [hw_eq]
          exact mul_dvd_mul (Nat.pow_dvd_pow p (by omega)) (Nat.pow_dvd_pow q (by omega))
  exact (SimpleGraph.isVertexCutset_iff _ _).mp hX fun a b ↦ (hall a).symm.trans (hall b)

/-- When a finite cyclic group `G` has order `p ^ α₁ * q ^ α₂` for distinct primes `p, q` with
`1 ≤ α₁` and `1 ≤ α₂`, the vertex connectivity of `Group.powerGraph G` equals
`(Nat.card G).totient + p ^ (α₁ - 1) * q ^ (α₂ - 1)`. -/
theorem vertexConnectivity_powerGraph_of_two_primes {p q α₁ α₂ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) (hcard : Nat.card G = p ^ α₁ * q ^ α₂) :
    (powerGraph G).vertexConnectivity =
      ((Nat.card G).totient + p ^ (α₁ - 1) * q ^ (α₂ - 1) : ℕ) := by
  have hmin :=
    isMinimumVertexCutset_cyclicPrimeCutset_of_two_primes (G := G) hp hq hpq hα₁ hα₂ hcard
  rw [← hmin.encard_eq_vertexConnectivity, ← Set.Finite.cast_ncard_eq (Set.toFinite _),
    ncard_cyclicPrimeCutset_of_two_primes hp hq hpq hα₁ hα₂ hcard]

/-- For distinct primes `p, q` and exponents `1 ≤ α₁`, `1 ≤ α₂`, the vertex connectivity of
`Group.powerGraph (Multiplicative (ZMod (p ^ α₁ * q ^ α₂)))` equals
`(p ^ α₁ * q ^ α₂).totient + p ^ (α₁ - 1) * q ^ (α₂ - 1)`. -/
theorem vertexConnectivity_powerGraph_zmod_of_two_primes {p q α₁ α₂ : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) :
    (powerGraph (Multiplicative (ZMod (p ^ α₁ * q ^ α₂)))).vertexConnectivity =
      ((p ^ α₁ * q ^ α₂).totient + p ^ (α₁ - 1) * q ^ (α₂ - 1) : ℕ) := by
  have : NeZero (p ^ α₁ * q ^ α₂) :=
    ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  have := finite_multiplicative_zmod (p ^ α₁ * q ^ α₂)
  have := isCyclic_multiplicative_zmod (p ^ α₁ * q ^ α₂)
  simpa [natCard_multiplicative_zmod] using
    vertexConnectivity_powerGraph_of_two_primes (G := Multiplicative (ZMod (p ^ α₁ * q ^ α₂)))
      hp hq hpq hα₁ hα₂ natCard_multiplicative_zmod

end TwoPrimeCutset

/-! ### 5. Prime-Power External Neighborhoods as Minimum Cutsets and Counterexamples -/

section PrimePowMinimumCutset

variable {G : Type*} [Group G] [Finite G] [IsCyclic G]

private lemma ncard_externalNeighborSet_sub_cyclicPrimeCutsetSize
    (h2 : 2 ≤ (Nat.card G).primeFactors.card) {p β : ℕ} (hp : p ∈ (Nat.card G).primeFactors)
    (hβ : 0 < β) {x : G} (hx : orderOf x = p ^ β) :
    ((powerGraph G).externalNeighborSet (generatorSet x)).ncard =
      cyclicPrimeCutsetSize (Nat.card G) p +
        (p ^ ((Nat.card G).factorization p - 1) - p ^ (β - 1)) *
          (Nat.card G / p ^ ((Nat.card G).factorization p)) +
        (p - 2) *
          (p ^ ((Nat.card G).factorization p - 1) *
            (Nat.card G / p ^ ((Nat.card G).factorization p) -
              (Nat.card G / p ^ ((Nat.card G).factorization p)).totient) -
            p ^ (β - 1)) := by
  obtain ⟨hp_prime, hp_dvd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hα : 1 ≤ (Nat.card G).factorization p := hp_prime.factorization_pos_of_dvd hn0 hp_dvd
  have hβα : β ≤ (Nat.card G).factorization p :=
    (hp_prime.pow_dvd_iff_le_factorization hn0).mp (hx ▸ orderOf_dvd_natCard x)
  have hm_ge2 : 2 ≤ Nat.card G / p ^ (Nat.card G).factorization p := ordCompl_ge_two h2 hp
  have hmtot_lt : (Nat.card G / p ^ (Nat.card G).factorization p).totient <
      Nat.card G / p ^ (Nat.card G).factorization p := Nat.totient_lt _ (by omega)
  have hpow_le : p ^ (β - 1) ≤ p ^ ((Nat.card G).factorization p - 1) :=
    Nat.pow_le_pow_right hp_prime.pos (by omega)
  have hpow_le_α : p ^ (β - 1) ≤ p ^ (Nat.card G).factorization p :=
    Nat.pow_le_pow_right hp_prime.pos (by omega)
  have hterm_le : p ^ (β - 1) ≤ p ^ ((Nat.card G).factorization p - 1) *
      (Nat.card G / p ^ (Nat.card G).factorization p -
        (Nat.card G / p ^ (Nat.card G).factorization p).totient) := by
    calc p ^ (β - 1) ≤ p ^ ((Nat.card G).factorization p - 1) * 1 := by simpa using hpow_le
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hpα_eq : p ^ (Nat.card G).factorization p = p * p ^ ((Nat.card G).factorization p - 1) := by
    conv_lhs => rw [show (Nat.card G).factorization p =
      ((Nat.card G).factorization p - 1) + 1 by omega, pow_succ']
  have hsub_nbd : p ^ (β - 1) * (p - 2) ≤
      (p ^ (Nat.card G).factorization p - p ^ (β - 1)) *
        (Nat.card G / p ^ (Nat.card G).factorization p) := by
    calc p ^ (β - 1) * (p - 2)
        ≤ p ^ ((Nat.card G).factorization p - 1) * (p - 1) := Nat.mul_le_mul hpow_le (by omega)
      _ = p ^ (Nat.card G).factorization p - p ^ ((Nat.card G).factorization p - 1) := by
        rw [hpα_eq, Nat.mul_sub_left_distrib, mul_one, mul_comm p]
      _ ≤ p ^ (Nat.card G).factorization p - p ^ (β - 1) := Nat.sub_le_sub_left hpow_le _
      _ ≤ _ := by
        simpa using Nat.mul_le_mul_left (p ^ (Nat.card G).factorization p - p ^ (β - 1))
          (show 1 ≤ Nat.card G / p ^ (Nat.card G).factorization p by omega)
  rw [ncard_externalNeighborSet_prime_pow hp_prime hβ hx, cyclicPrimeCutsetSize_eq_mul_add hp,
    ← Nat.cast_inj (R := ℤ), Nat.cast_sub hsub_nbd]
  push_cast [Nat.cast_sub hpow_le, Nat.cast_sub hpow_le_α, Nat.cast_sub hp_prime.two_le,
    Nat.cast_sub (le_of_lt hmtot_lt), Nat.cast_sub hterm_le]
  have hpα_cast : ((p ^ (Nat.card G).factorization p : ℕ) : ℤ) =
      (p : ℤ) * ((p ^ ((Nat.card G).factorization p - 1) : ℕ) : ℤ) := by exact_mod_cast hpα_eq
  push_cast at hpα_cast
  rw [hpα_cast]
  ring

/-- In a finite cyclic group `G` with at least two distinct prime factors in `Nat.card G`, for any
`p ∈ (Nat.card G).primeFactors` and `x : G` of order `p ^ β` (`0 < β`), the prime-indexed cutset
size `cyclicPrimeCutsetSize (Nat.card G) p` is at most the cardinality of the external neighborhood
of `generatorSet x` in `Group.powerGraph G`. -/
theorem cyclicPrimeCutsetSize_le_ncard_externalNeighborSet_prime_pow
    (h2 : 2 ≤ (Nat.card G).primeFactors.card) {p β : ℕ} (hp : p ∈ (Nat.card G).primeFactors)
    (hβ : 0 < β) {x : G} (hx : orderOf x = p ^ β) :
    cyclicPrimeCutsetSize (Nat.card G) p ≤
      ((powerGraph G).externalNeighborSet (generatorSet x)).ncard := by
  rw [ncard_externalNeighborSet_sub_cyclicPrimeCutsetSize h2 hp hβ hx]
  omega

/-- In a finite cyclic group `G` with at least two distinct prime factors in `Nat.card G`, for
`p ∈ (Nat.card G).primeFactors` and `x : G` of order `p ^ β` (`0 < β`), the external neighborhood
cardinality of `generatorSet x` equals `cyclicPrimeCutsetSize (Nat.card G) p` if and only if
`β = (Nat.card G).factorization p` and either `p = 2` or
`(Nat.card G / p ^ ((Nat.card G).factorization p)).Prime`. -/
theorem ncard_externalNeighborSet_prime_pow_eq_cyclicPrimeCutsetSize_iff
    (h2 : 2 ≤ (Nat.card G).primeFactors.card) {p β : ℕ} (hp : p ∈ (Nat.card G).primeFactors)
    (hβ : 0 < β) {x : G} (hx : orderOf x = p ^ β) :
    ((powerGraph G).externalNeighborSet (generatorSet x)).ncard =
      cyclicPrimeCutsetSize (Nat.card G) p ↔
        β = (Nat.card G).factorization p ∧
          (p = 2 ∨ (Nat.card G / p ^ ((Nat.card G).factorization p)).Prime) := by
  obtain ⟨hp_prime, hp_dvd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hα : 1 ≤ (Nat.card G).factorization p := hp_prime.factorization_pos_of_dvd hn0 hp_dvd
  have hβα : β ≤ (Nat.card G).factorization p :=
    (hp_prime.pow_dvd_iff_le_factorization hn0).mp (hx ▸ orderOf_dvd_natCard x)
  have hm_ge2 : 2 ≤ Nat.card G / p ^ (Nat.card G).factorization p := ordCompl_ge_two h2 hp
  have hpow_le : p ^ (β - 1) ≤ p ^ ((Nat.card G).factorization p - 1) :=
    Nat.pow_le_pow_right hp_prime.pos (by omega)
  have hmtot_lt : (Nat.card G / p ^ (Nat.card G).factorization p).totient <
      Nat.card G / p ^ (Nat.card G).factorization p := Nat.totient_lt _ (by omega)
  rw [ncard_externalNeighborSet_sub_cyclicPrimeCutsetSize h2 hp hβ hx]
  constructor
  · intro heq
    have hz1 : (p ^ ((Nat.card G).factorization p - 1) - p ^ (β - 1)) *
        (Nat.card G / p ^ (Nat.card G).factorization p) = 0 := by omega
    have hz2 : (p - 2) * (p ^ ((Nat.card G).factorization p - 1) *
        (Nat.card G / p ^ (Nat.card G).factorization p -
          (Nat.card G / p ^ (Nat.card G).factorization p).totient) - p ^ (β - 1)) = 0 := by omega
    have hpow_eq : p ^ ((Nat.card G).factorization p - 1) = p ^ (β - 1) := by
      rcases mul_eq_zero.mp hz1 with h | h <;> omega
    have hβα_eq : β = (Nat.card G).factorization p := by
      have := Nat.pow_right_injective hp_prime.two_le hpow_eq; omega
    refine ⟨hβα_eq, ?_⟩
    rw [hβα_eq] at hz2
    rcases mul_eq_zero.mp hz2 with hp2 | hfac
    · exact Or.inl (by have := hp_prime.two_le; omega)
    · right
      have hsub1 : p ^ ((Nat.card G).factorization p - 1) *
          (Nat.card G / p ^ (Nat.card G).factorization p -
            (Nat.card G / p ^ (Nat.card G).factorization p).totient - 1) = 0 := by
        rw [Nat.mul_sub_left_distrib, mul_one]; exact hfac
      have hdiff1 := (mul_eq_zero.mp hsub1).resolve_left (pow_ne_zero _ hp_prime.ne_zero)
      exact (totient_eq_sub_one_iff_prime hm_ge2).mp (by omega)
  · rintro ⟨rfl, hp2 | hm_prime⟩
    · simp [hp2]
    · rw [Nat.totient_prime hm_prime,
        show Nat.card G / p ^ (Nat.card G).factorization p -
          (Nat.card G / p ^ (Nat.card G).factorization p - 1) = 1 by omega]
      simp

/-- In a finite cyclic group `G` whose order is even and has at least three distinct prime factors,
for any `x : G` of order `2 ^ ((Nat.card G).factorization 2)`, the upper bound
`cyclicAlpha (Nat.card G)` is strictly smaller than the external neighborhood cardinality of
`generatorSet x`. -/
theorem cyclicAlpha_lt_ncard_externalNeighborSet_two_pow_of_three_le
    (h3 : 3 ≤ (Nat.card G).primeFactors.card) (h2dvd : 2 ∣ Nat.card G) {x : G}
    (hx : orderOf x = 2 ^ ((Nat.card G).factorization 2)) :
    cyclicAlpha (Nat.card G) <
      ((powerGraph G).externalNeighborSet (generatorSet x)).ncard := by
  have hn_pos : 0 < Nat.card G := Nat.card_pos
  have hn0 : Nat.card G ≠ 0 := hn_pos.ne'
  have h2_mem : 2 ∈ (Nat.card G).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hα₂ : 1 ≤ (Nat.card G).factorization 2 := Nat.prime_two.factorization_pos_of_dvd hn0 h2dvd
  have hne : (Nat.card G).primeFactors.Nonempty := ⟨2, h2_mem⟩
  set q := (Nat.card G).primeFactors.max' hne
  have hq_mem : q ∈ (Nat.card G).primeFactors := Finset.max'_mem _ hne
  obtain ⟨hq_prime, hq_dvd, -⟩ := Nat.mem_primeFactors.mp hq_mem
  have hαq : 1 ≤ (Nat.card G).factorization q := hq_prime.factorization_pos_of_dvd hn0 hq_dvd
  have hq_ne2 : q ≠ 2 := fun hq2 ↦ by
    have hsub : (Nat.card G).primeFactors ⊆ {2} := fun r hr ↦ by
      have hr_ge : 2 ≤ r := (Nat.mem_primeFactors.mp hr).1.two_le
      have hr_le : r ≤ 2 := hq2 ▸ Finset.le_max' _ r hr
      simp [show r = 2 by omega]
    have := Finset.card_le_card hsub
    simp at this
    omega
  have hq_ge3 : 3 ≤ q := by have := hq_prime.two_le; omega
  have hnbd_eq : ((powerGraph G).externalNeighborSet (generatorSet x)).ncard = Nat.card G / 2 := by
    rw [ncard_externalNeighborSet_two_pow hα₂ hx, div_prime_eq_pow_pred_mul_ordCompl h2_mem]
    have hpow : 2 ^ (Nat.card G).factorization 2 = 2 * 2 ^ ((Nat.card G).factorization 2 - 1) := by
      conv_lhs => rw [show (Nat.card G).factorization 2 =
        ((Nat.card G).factorization 2 - 1) + 1 by omega, pow_succ']
    rw [show 2 ^ (Nat.card G).factorization 2 - 2 ^ ((Nat.card G).factorization 2 - 1) =
      2 ^ ((Nat.card G).factorization 2 - 1) by omega]
  set m := Nat.card G / q ^ ((Nat.card G).factorization q)
  have hm_eq : q ^ ((Nat.card G).factorization q) * m = Nat.card G :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd _ q)
  have hm0 : m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn_pos (Nat.ordProj_dvd _ q))
    (pow_pos hq_prime.pos _)).ne'
  have h2_dvd_m : 2 ∣ m :=
    (((Nat.coprime_primes Nat.prime_two hq_prime).mpr hq_ne2.symm).pow_right _).dvd_of_dvd_mul_left
      (hm_eq.symm ▸ h2dvd)
  have herase2 : (((Nat.card G).primeFactors.erase q).erase 2).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq_ne2.symm, h2_mem⟩),
      Finset.card_erase_of_mem hq_mem]
    omega
  obtain ⟨r, hr⟩ := herase2
  have hr_ne2 : r ≠ 2 := Finset.ne_of_mem_erase hr
  have hr_neq : r ≠ q := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
  obtain ⟨hr_prime, hr_dvd, -⟩ :=
    Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
  have hr_dvd_m : r ∣ m :=
    (((Nat.coprime_primes hr_prime hq_prime).mpr hr_neq).pow_right _).dvd_of_dvd_mul_left
      (hm_eq.symm ▸ hr_dvd)
  have h2tot_lt_m : 2 * m.totient < m := by
    set a := m.factorization 2
    have ha : 1 ≤ a := Nat.prime_two.factorization_pos_of_dvd hm0 h2_dvd_m
    have hsplit : 2 ^ a * (m / 2 ^ a) = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m 2)
    have hr_u : r ∣ m / 2 ^ a :=
      (((Nat.coprime_primes hr_prime Nat.prime_two).mpr hr_ne2).pow_right a).dvd_of_dvd_mul_left
        (hsplit.symm ▸ hr_dvd_m)
    have hu_gt1 : 1 < m / 2 ^ a := lt_of_lt_of_le hr_prime.one_lt (Nat.le_of_dvd
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.ordProj_dvd m 2))
        (pow_pos (by omega) _)) hr_u)
    have h2a : 2 * 2 ^ (a - 1) = 2 ^ a := by
      conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
    calc 2 * m.totient
        = 2 * ((2 ^ a).totient * (m / 2 ^ a).totient) := by
          conv_lhs => rw [← hsplit]
          rw [Nat.totient_mul (coprime_ordProj_ordCompl Nat.prime_two hm0)]
      _ = 2 ^ a * (m / 2 ^ a).totient := by
          rw [Nat.totient_prime_pow Nat.prime_two ha, show 2 - 1 = 1 by decide, mul_one,
            ← mul_assoc, h2a]
      _ < 2 ^ a * (m / 2 ^ a) :=
          Nat.mul_lt_mul_of_pos_left (Nat.totient_lt _ hu_gt1) (pow_pos (by omega) _)
      _ = m := hsplit
  rw [cyclicAlpha_eq_of_nonempty hne, cyclicPrimeCutsetSize_eq_mul_add hq_mem, hnbd_eq]
  have hqα_eq : q ^ ((Nat.card G).factorization q) =
      q * q ^ ((Nat.card G).factorization q - 1) := by
    conv_lhs => rw [show (Nat.card G).factorization q =
      ((Nat.card G).factorization q - 1) + 1 by omega, pow_succ']
  have hinner : 2 * (m + (q - 2) * m.totient) < q * m := by
    have hmul_lt := Nat.mul_lt_mul_of_pos_left h2tot_lt_m (show 0 < q - 2 by omega)
    have hq_eq : q * m = 2 * m + (q - 2) * m := by
      rw [← add_mul, show 2 + (q - 2) = q by omega]
    linarith
  have h2_lt : 2 * (q ^ ((Nat.card G).factorization q - 1) * (m + (q - 2) * m.totient)) <
      2 * (Nat.card G / 2) := by
    calc 2 * (q ^ ((Nat.card G).factorization q - 1) * (m + (q - 2) * m.totient))
        = q ^ ((Nat.card G).factorization q - 1) * (2 * (m + (q - 2) * m.totient)) := by ring
      _ < q ^ ((Nat.card G).factorization q - 1) * (q * m) :=
        Nat.mul_lt_mul_of_pos_left hinner (pow_pos hq_prime.pos _)
      _ = q ^ ((Nat.card G).factorization q) * m := by rw [hqα_eq]; ring
      _ = Nat.card G := hm_eq
      _ = 2 * (Nat.card G / 2) := (Nat.mul_div_cancel' h2dvd).symm
  change q ^ ((Nat.card G).factorization q - 1) * (m + (q - 2) * m.totient) < Nat.card G / 2
  omega

/-- Sharp characterization of prime-power external-neighborhood minimum cutsets: in a finite cyclic
group `G` with at least two distinct prime factors in `Nat.card G`, for
`p ∈ (Nat.card G).primeFactors` and `x : G` of order `p ^ β` (`0 < β`),
`(powerGraph G).externalNeighborSet (generatorSet x)` is a minimum vertex cutset of
`Group.powerGraph G` if and only if `β = (Nat.card G).factorization p`,
`(Nat.card G).primeFactors.card = 2`, and either `p = 2` or
`(Nat.card G / p ^ ((Nat.card G).factorization p)).Prime`. -/
theorem isMinimumVertexCutset_externalNeighborSet_prime_pow_iff
    (h2 : 2 ≤ (Nat.card G).primeFactors.card) {p β : ℕ} (hp : p ∈ (Nat.card G).primeFactors)
    (hβ : 0 < β) {x : G} (hx : orderOf x = p ^ β) :
    (powerGraph G).IsMinimumVertexCutset ((powerGraph G).externalNeighborSet (generatorSet x)) ↔
      β = (Nat.card G).factorization p ∧ (Nat.card G).primeFactors.card = 2 ∧
        (p = 2 ∨ (Nat.card G / p ^ ((Nat.card G).factorization p)).Prime) := by
  obtain ⟨hp_prime, hp_dvd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hcut : (powerGraph G).IsVertexCutset ((powerGraph G).externalNeighborSet (generatorSet x)) :=
    isVertexCutset_externalNeighborSet_prime_pow h2 hp_prime hβ hx
  constructor
  · intro hmin
    have hle_Y : ((powerGraph G).externalNeighborSet (generatorSet x)).ncard ≤
        cyclicPrimeCutsetSize (Nat.card G) p := by
      have h1 := ((SimpleGraph.isMinimumVertexCutset_iff _ _).mp hmin).2 _
        (isMinimalVertexCutset_cyclicPrimeCutset h2 hp).isVertexCutset
      rw [← Set.Finite.cast_ncard_eq (Set.toFinite _), encard_cyclicPrimeCutset hp,
        Nat.cast_le] at h1
      exact h1
    have heq_Y : ((powerGraph G).externalNeighborSet (generatorSet x)).ncard =
        cyclicPrimeCutsetSize (Nat.card G) p :=
      le_antisymm hle_Y (cyclicPrimeCutsetSize_le_ncard_externalNeighborSet_prime_pow h2 hp hβ hx)
    obtain ⟨hβα, hp_or⟩ :=
      (ncard_externalNeighborSet_prime_pow_eq_cyclicPrimeCutsetSize_iff h2 hp hβ hx).mp heq_Y
    refine ⟨hβα, ?_, hp_or⟩
    by_contra hne2
    rcases hp_or with rfl | hm_prime
    · have hlt := cyclicAlpha_lt_ncard_externalNeighborSet_two_pow_of_three_le (by omega) hp_dvd
        (hβα ▸ hx)
      have hle_alpha : ((powerGraph G).externalNeighborSet (generatorSet x)).encard ≤
          cyclicAlpha (Nat.card G) :=
        hmin.encard_eq_vertexConnectivity ▸ vertexConnectivity_powerGraph_le_cyclicAlpha h2
      rw [← Set.Finite.cast_ncard_eq (Set.toFinite _), Nat.cast_le] at hle_alpha
      omega
    · have hα : 1 ≤ (Nat.card G).factorization p := hp_prime.factorization_pos_of_dvd hn0 hp_dvd
      have hpf_eq : (Nat.card G).primeFactors =
          {p, Nat.card G / p ^ ((Nat.card G).factorization p)} := by
        conv_lhs =>
          rw [show Nat.card G = p ^ ((Nat.card G).factorization p) *
            (Nat.card G / p ^ ((Nat.card G).factorization p)) ^ 1 by
              simpa using (Nat.mul_div_cancel' (Nat.ordProj_dvd _ p)).symm]
        exact primeFactors_mul_prime_pow hp_prime hm_prime hα le_rfl
      have hcard_le : (Nat.card G).primeFactors.card ≤ 2 := hpf_eq ▸ Finset.card_le_two
      omega
  · rintro ⟨hβα, hcard2, hp_or⟩
    have herase_card : ((Nat.card G).primeFactors.erase p).card = 1 := by
      rw [Finset.card_erase_of_mem hp, hcard2]
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp herase_card
    have hq_erase : q ∈ (Nat.card G).primeFactors.erase p := by rw [hq_eq]; simp
    have hqp : q ≠ p := Finset.ne_of_mem_erase hq_erase
    obtain ⟨hq_prime, hq_dvd, -⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hq_erase)
    have hpf_pair : (Nat.card G).primeFactors = {p, q} := by
      ext r
      by_cases hrp : r = p
      · subst hrp; simp [hp]
      · have : r ∈ (Nat.card G).primeFactors ↔ r ∈ (Nat.card G).primeFactors.erase p := by
          simp [hrp]
        rw [this, hq_eq]; simp [hrp]
    have hcard_eq : Nat.card G =
        p ^ ((Nat.card G).factorization p) * q ^ ((Nat.card G).factorization q) := by
      have hprod : ∏ r ∈ (Nat.card G).primeFactors, r ^ (Nat.card G).factorization r =
          Nat.card G := by
        simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
      rw [hpf_pair, Finset.prod_pair hqp.symm] at hprod
      exact hprod.symm
    have hY_min := isMinimumVertexCutset_cyclicPrimeCutset_of_two_primes (G := G) hp_prime hq_prime
      hqp.symm (hp_prime.factorization_pos_of_dvd hn0 hp_dvd)
      (hq_prime.factorization_pos_of_dvd hn0 hq_dvd) hcard_eq
    have heq_ncard :=
      (ncard_externalNeighborSet_prime_pow_eq_cyclicPrimeCutsetSize_iff h2 hp hβ hx).mpr
        ⟨hβα, hp_or⟩
    rw [SimpleGraph.isMinimumVertexCutset_iff_encard_eq_vertexConnectivity]
    refine ⟨hcut, ?_⟩
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite _), heq_ncard, ← encard_cyclicPrimeCutset hp,
      hY_min.encard_eq_vertexConnectivity]

/-- Counterexample on `C_60`: the element `x = Multiplicative.ofAdd (15 : ZMod 60)` has order
`2 ^ 2` with `60.factorization 2 = 2`, yet the external neighborhood of `generatorSet x` is not a
minimum vertex cutset of `Group.powerGraph (Multiplicative (ZMod 60))` (its cardinality is
`30 > 24 = cyclicAlpha 60`). -/
theorem not_isMinimumVertexCutset_externalNeighborSet_zmod_sixty :
    let x : Multiplicative (ZMod 60) := Multiplicative.ofAdd (15 : ZMod 60)
    orderOf x = 2 ^ 2 ∧ (60 : ℕ).factorization 2 = 2 ∧
      ¬ (powerGraph (Multiplicative (ZMod 60))).IsMinimumVertexCutset
        ((powerGraph (Multiplicative (ZMod 60))).externalNeighborSet (generatorSet x)) := by
  have := finite_multiplicative_zmod 60
  have := isCyclic_multiplicative_zmod 60
  let x : Multiplicative (ZMod 60) := Multiplicative.ofAdd (15 : ZMod 60)
  have hx_ord : orderOf x = 2 ^ 2 := by
    change orderOf (Multiplicative.ofAdd ((15 : ℕ) : ZMod 60)) = 2 ^ 2
    rw [orderOf_multiplicative_zmod_coe]; decide
  have hfac : (60 : ℕ).factorization 2 = 2 := by
    rw [show (60 : ℕ) = 2 ^ 2 * 15 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.prime_two.factorization_self, mul_one,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 15), add_zero]
  have hpf60 : (60 : ℕ).primeFactors = {2, 3, 5} := by
    rw [show (60 : ℕ) = (2 ^ 2 * 3 ^ 1) * 5 ^ 1 by decide,
      Nat.primeFactors_mul (by decide) (by decide),
      primeFactors_mul_prime_pow Nat.prime_two Nat.prime_three (by omega) le_rfl,
      Nat.primeFactors_pow _ (by decide), (by decide : Nat.Prime 5).primeFactors]
    ext r; simp
  refine ⟨hx_ord, hfac, fun hmin ↦ ?_⟩
  have hcard : Nat.card (Multiplicative (ZMod 60)) = 60 := natCard_multiplicative_zmod
  have hiff := (isMinimumVertexCutset_externalNeighborSet_prime_pow_iff
    (by rw [hcard, hpf60]; decide) (by rw [hcard, hpf60]; simp) (by omega) hx_ord).mp hmin
  have hcard3 : (Nat.card (Multiplicative (ZMod 60))).primeFactors.card = 3 := by
    rw [hcard, hpf60]; decide
  omega

/-- Counterexample on `C_24`: the element `x = Multiplicative.ofAdd (3 : ZMod 24)` has order
`2 ^ 3`, and the external neighborhood of `generatorSet x` is a minimum vertex cutset of
`Group.powerGraph (Multiplicative (ZMod 24))`, even though `24.factorization 2 ≠ 2` and `24` is
not a product of two distinct primes. -/
theorem isMinimumVertexCutset_externalNeighborSet_zmod_twentyFour :
    let x : Multiplicative (ZMod 24) := Multiplicative.ofAdd (3 : ZMod 24)
    orderOf x = 2 ^ 3 ∧
      (powerGraph (Multiplicative (ZMod 24))).IsMinimumVertexCutset
        ((powerGraph (Multiplicative (ZMod 24))).externalNeighborSet (generatorSet x)) ∧
      (24 : ℕ).factorization 2 ≠ 2 ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → 24 ≠ p * q := by
  have := finite_multiplicative_zmod 24
  have := isCyclic_multiplicative_zmod 24
  let x : Multiplicative (ZMod 24) := Multiplicative.ofAdd (3 : ZMod 24)
  have hx_ord : orderOf x = 2 ^ 3 := by
    change orderOf (Multiplicative.ofAdd ((3 : ℕ) : ZMod 24)) = 2 ^ 3
    rw [orderOf_multiplicative_zmod_coe]; decide
  have hfac : (24 : ℕ).factorization 2 = 3 := by
    rw [show (24 : ℕ) = 2 ^ 3 * 3 ^ 1 by decide]
    exact factorization_mul_prime_pow_left Nat.prime_two Nat.prime_three (by decide)
  have hpf24 : (24 : ℕ).primeFactors = {2, 3} := by
    rw [show (24 : ℕ) = 2 ^ 3 * 3 ^ 1 by decide]
    exact primeFactors_mul_prime_pow Nat.prime_two Nat.prime_three (by omega) le_rfl
  have hcard : Nat.card (Multiplicative (ZMod 24)) = 24 := natCard_multiplicative_zmod
  have hmin : (powerGraph (Multiplicative (ZMod 24))).IsMinimumVertexCutset
      ((powerGraph (Multiplicative (ZMod 24))).externalNeighborSet (generatorSet x)) :=
    (isMinimumVertexCutset_externalNeighborSet_prime_pow_iff
      (by rw [hcard, hpf24]; decide) (by rw [hcard, hpf24]; simp) (by omega) hx_ord).mpr
      ⟨by rw [hcard, hfac], by rw [hcard, hpf24]; decide, Or.inl rfl⟩
  refine ⟨hx_ord, hmin, by omega, fun p q hp hq hpq h24 ↦ ?_⟩
  have hfac2 : (24 : ℕ).factorization 2 ≤ 1 := by
    rw [h24, Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply]
    by_cases hp2 : p = 2
    · subst hp2; rw [Nat.prime_two.factorization_self, prime_factorization_ne hq hpq]
    · by_cases hq2 : q = 2
      · subst hq2; rw [prime_factorization_ne hp hpq.symm, Nat.prime_two.factorization_self]
      · rw [prime_factorization_ne hp (Ne.symm hp2), prime_factorization_ne hq (Ne.symm hq2)]
        decide
  omega

/-- Counterexample on `C_12`: the element `x = Multiplicative.ofAdd (4 : ZMod 12)` has order
`3 ^ 1` with `12.factorization 3 = 1` and `12.primeFactors.card = 2`, yet the external neighborhood
of `generatorSet x` is not a minimum vertex cutset of `Group.powerGraph (Multiplicative (ZMod 12))`
(its cardinality is `7 > 6 = cyclicPrimeCutsetSize 12 3`), showing that the condition
`p = 2 ∨ (Nat.card G / p ^ ((Nat.card G).factorization p)).Prime` is also necessary. -/
theorem not_isMinimumVertexCutset_externalNeighborSet_zmod_twelve :
    let x : Multiplicative (ZMod 12) := Multiplicative.ofAdd (4 : ZMod 12)
    orderOf x = 3 ^ 1 ∧ (12 : ℕ).factorization 3 = 1 ∧ (12 : ℕ).primeFactors.card = 2 ∧
      ¬ (powerGraph (Multiplicative (ZMod 12))).IsMinimumVertexCutset
        ((powerGraph (Multiplicative (ZMod 12))).externalNeighborSet (generatorSet x)) := by
  have := finite_multiplicative_zmod 12
  have := isCyclic_multiplicative_zmod 12
  let x : Multiplicative (ZMod 12) := Multiplicative.ofAdd (4 : ZMod 12)
  have hx_ord : orderOf x = 3 ^ 1 := by
    change orderOf (Multiplicative.ofAdd ((4 : ℕ) : ZMod 12)) = 3 ^ 1
    rw [orderOf_multiplicative_zmod_coe]; decide
  have hfac : (12 : ℕ).factorization 3 = 1 := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by decide]
    exact factorization_mul_prime_pow_right Nat.prime_two Nat.prime_three (by decide)
  have hpf12 : (12 : ℕ).primeFactors = {2, 3} := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by decide]
    exact primeFactors_mul_prime_pow Nat.prime_two Nat.prime_three (by omega) le_rfl
  have hcard_pf : (12 : ℕ).primeFactors.card = 2 := by rw [hpf12]; decide
  refine ⟨hx_ord, hfac, hcard_pf, fun hmin ↦ ?_⟩
  have hcard : Nat.card (Multiplicative (ZMod 12)) = 12 := natCard_multiplicative_zmod
  have hiff := (isMinimumVertexCutset_externalNeighborSet_prime_pow_iff
    (by rw [hcard, hcard_pf]) (by rw [hcard, hpf12]; simp) (by omega) hx_ord).mp hmin
  rw [hcard, hfac] at hiff
  rcases hiff.2.2 with h32 | h4p
  · omega
  · exact (by decide : ¬ Nat.Prime 4) h4p

end PrimePowMinimumCutset

end Papers.arxiv_2504_00571
