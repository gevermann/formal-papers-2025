module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ravi Ranjan and Shubh N. Singh,
"On prime coprime graphs of certain finite groups", arXiv:2507.15993 (v1),
https://arxiv.org/abs/2507.15993v1 (DOI: 10.22049/cco.2026.30921.2661).
Original paper copyright (c) 2025 Ravi Ranjan and Shubh N. Singh, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2507_15993/README.md.
-/

public import Papers.arxiv_2507_15993.Preliminaries

/-!
# `(k, 1)`-Partitions of Prime Coprime Graphs of Dicyclic Groups

This module formalizes Subsection 3.3 (*Dicyclic Groups*) and Figures 4–6 of Ravi Ranjan and
Shubh N. Singh, *"On prime coprime graphs of certain finite groups"*, `arXiv:2507.15993v1`,
establishing `H`-substitution and complete-join structural isomorphisms and `(k, 1)`-partition
memberships for `Group.primeCoprimeGraph (QuaternionGroup n)` across all parameters
$n \in \{p, 2p, pq, 2^m, p^m\}$ ($p \ne q$ odd primes, $m \ge 2$, and all $m \in \mathbb{N}$ for
$n = 2^m$).

## Main declarations

- `QuaternionGroup.dicyclicTwoPrimeBaseGraph`, `QuaternionGroup.dicyclicTwoPrimeBaseGraph_def`,
  `QuaternionGroup.dicyclicTwoPrimeBaseGraph_adj`,
  `QuaternionGroup.instDecidableRelDicyclicTwoPrimeBaseGraphAdj`:
  4-vertex base graph `H` for `QuaternionGroup (2 * p)`.
- `QuaternionGroup.dicyclicMulPrimesBaseGraph`, `QuaternionGroup.dicyclicMulPrimesBaseGraph_def`,
  `QuaternionGroup.dicyclicMulPrimesBaseGraph_adj`,
  `QuaternionGroup.instDecidableRelDicyclicMulPrimesBaseGraphAdj`:
  6-vertex base graph `H` for `QuaternionGroup (p * q)`.
- `QuaternionGroup.dicyclicPrimePowBaseGraph`, `QuaternionGroup.dicyclicPrimePowBaseGraph_def`,
  `QuaternionGroup.dicyclicPrimePowBaseGraph_adj`,
  `QuaternionGroup.instDecidableRelDicyclicPrimePowBaseGraphAdj`:
  5-vertex base graph `H` for `QuaternionGroup (p ^ m)`.
- `QuaternionGroup.primeCoprimeGraph_odd_prime_iso`,
  `QuaternionGroup.isKLGraph_primeCoprimeGraph_odd_prime`:
  `C₃[K_{p+1}, E_{p-1}, E_{2p}]` isomorphism and `(2, 1)`-graph status for `QuaternionGroup p`.
- `QuaternionGroup.primeCoprimeGraph_two_mul_odd_prime_iso`,
  `QuaternionGroup.isKLGraph_primeCoprimeGraph_two_mul_odd_prime`:
  `H`-substitution isomorphism and `(3, 1)`-graph status for `QuaternionGroup (2 * p)`.
- `QuaternionGroup.primeCoprimeGraph_mul_odd_primes_iso`,
  `QuaternionGroup.isKLGraph_primeCoprimeGraph_mul_odd_primes`:
  `H`-substitution isomorphism and `(5, 1)`-graph status for `QuaternionGroup (p * q)`.
- `QuaternionGroup.primeCoprimeGraph_two_pow_iso`,
  `QuaternionGroup.isSplit_primeCoprimeGraph_two_pow`,
  `QuaternionGroup.isKLGraph_primeCoprimeGraph_two_pow`:
  complete-join `K₂ ∨ E_{2^(m+2)-2}` isomorphism, split-graph, and `(1, 1)`-graph status for
  `QuaternionGroup (2 ^ m)` (`m : ℕ`).
- `QuaternionGroup.primeCoprimeGraph_odd_prime_pow_iso`,
  `QuaternionGroup.isKLGraph_primeCoprimeGraph_odd_prime_pow`:
  `H`-substitution isomorphism and `(4, 1)`-graph status for `QuaternionGroup (p ^ m)` (`2 ≤ m`).

## Source correspondence

Corresponds to `arxiv-version-21july2025.tex` (`arXiv:2507.15993v1`),
Subsection 3.3 (`Dicyclic Groups`, lines 578–753):
- `QuaternionGroup p` (odd prime `p`): `QuaternionGroup.primeCoprimeGraph_odd_prime_iso`,
  `QuaternionGroup.isKLGraph_primeCoprimeGraph_odd_prime`.
- `\label{pr_graph-H-of-Dic-2p}`, `\label{graph-H-of-Dic-2p}`:
  `QuaternionGroup.dicyclicTwoPrimeBaseGraph`,
  `QuaternionGroup.primeCoprimeGraph_two_mul_odd_prime_iso`,
  `QuaternionGroup.isKLGraph_primeCoprimeGraph_two_mul_odd_prime`.
- `\label{graph-H-of-Dic-pq}` and `QuaternionGroup (p * q)`:
  `QuaternionGroup.dicyclicMulPrimesBaseGraph`,
  `QuaternionGroup.primeCoprimeGraph_mul_odd_primes_iso`,
  `QuaternionGroup.isKLGraph_primeCoprimeGraph_mul_odd_primes`.
- `\label{pr_H-join-of-generalized-quaternion-grp}`:
  `QuaternionGroup.primeCoprimeGraph_two_pow_iso`,
  `QuaternionGroup.isSplit_primeCoprimeGraph_two_pow`,
  `QuaternionGroup.isKLGraph_primeCoprimeGraph_two_pow`.
- `\label{pr_prime-coprime-graph-of-Qpk}`, `\label{graph-H-of-Dic-pk}`:
  `QuaternionGroup.dicyclicPrimePowBaseGraph`,
  `QuaternionGroup.primeCoprimeGraph_odd_prime_pow_iso`,
  `QuaternionGroup.isKLGraph_primeCoprimeGraph_odd_prime_pow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_15993

namespace QuaternionGroup
open _root_.QuaternionGroup

/-! ### 1. Base Graphs for Dicyclic `H`-Substitutions -/

/-- Base graph on `Fin 4` for the `H`-substitution decomposition of `QuaternionGroup (2 * p)`,
with 0-indexed edges `{0, 1}`, `{0, 2}`, `{0, 3}`, and `{1, 3}`. -/
def dicyclicTwoPrimeBaseGraph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `QuaternionGroup.dicyclicTwoPrimeBaseGraph`. -/
theorem dicyclicTwoPrimeBaseGraph_def :
    dicyclicTwoPrimeBaseGraph =
      { Adj := fun i j : Fin 4 ↦ i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Adjacency characterization of `QuaternionGroup.dicyclicTwoPrimeBaseGraph`. -/
@[simp, grind =]
theorem dicyclicTwoPrimeBaseGraph_adj {i j : Fin 4} :
    dicyclicTwoPrimeBaseGraph.Adj i j ↔
      i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) :=
  Iff.rfl

/-- Decidable adjacency instance for `QuaternionGroup.dicyclicTwoPrimeBaseGraph`. -/
instance instDecidableRelDicyclicTwoPrimeBaseGraphAdj :
    DecidableRel dicyclicTwoPrimeBaseGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))))

/-- Base graph on `Fin 6` for the `H`-substitution decomposition of `QuaternionGroup (p * q)`,
containing all pairs `{i, j}` (`i ≠ j`) except `{1, 4}`, `{2, 4}`, and `{3, 4}`. -/
def dicyclicMulPrimesBaseGraph : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0 ∨ i = 5 ∨ j = 5 ∨ (i ≠ 4 ∧ j ≠ 4))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `QuaternionGroup.dicyclicMulPrimesBaseGraph`. -/
theorem dicyclicMulPrimesBaseGraph_def :
    dicyclicMulPrimesBaseGraph =
      { Adj := fun i j : Fin 6 ↦
          i ≠ j ∧ (i = 0 ∨ j = 0 ∨ i = 5 ∨ j = 5 ∨ (i ≠ 4 ∧ j ≠ 4))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Adjacency characterization of `QuaternionGroup.dicyclicMulPrimesBaseGraph`. -/
@[simp, grind =]
theorem dicyclicMulPrimesBaseGraph_adj {i j : Fin 6} :
    dicyclicMulPrimesBaseGraph.Adj i j ↔
      i ≠ j ∧ (i = 0 ∨ j = 0 ∨ i = 5 ∨ j = 5 ∨ (i ≠ 4 ∧ j ≠ 4)) :=
  Iff.rfl

/-- Decidable adjacency instance for `QuaternionGroup.dicyclicMulPrimesBaseGraph`. -/
instance instDecidableRelDicyclicMulPrimesBaseGraphAdj :
    DecidableRel dicyclicMulPrimesBaseGraph.Adj := fun i j ↦
  inferInstanceAs
    (Decidable (i ≠ j ∧ (i = 0 ∨ j = 0 ∨ i = 5 ∨ j = 5 ∨ (i ≠ 4 ∧ j ≠ 4))))

/-- Base graph on `Fin 5` for the `H`-substitution decomposition of `QuaternionGroup (p ^ m)`,
containing all pairs `{i, j}` (`i ≠ j`) except `{1, 3}` and `{2, 3}`. -/
def dicyclicPrimePowBaseGraph : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0 ∨ i = 4 ∨ j = 4 ∨ (i ≠ 3 ∧ j ≠ 3))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `QuaternionGroup.dicyclicPrimePowBaseGraph`. -/
theorem dicyclicPrimePowBaseGraph_def :
    dicyclicPrimePowBaseGraph =
      { Adj := fun i j : Fin 5 ↦
          i ≠ j ∧ (i = 0 ∨ j = 0 ∨ i = 4 ∨ j = 4 ∨ (i ≠ 3 ∧ j ≠ 3))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Adjacency characterization of `QuaternionGroup.dicyclicPrimePowBaseGraph`. -/
@[simp, grind =]
theorem dicyclicPrimePowBaseGraph_adj {i j : Fin 5} :
    dicyclicPrimePowBaseGraph.Adj i j ↔
      i ≠ j ∧ (i = 0 ∨ j = 0 ∨ i = 4 ∨ j = 4 ∨ (i ≠ 3 ∧ j ≠ 3)) :=
  Iff.rfl

/-- Decidable adjacency instance for `QuaternionGroup.dicyclicPrimePowBaseGraph`. -/
instance instDecidableRelDicyclicPrimePowBaseGraphAdj :
    DecidableRel dicyclicPrimePowBaseGraph.Adj := fun i j ↦
  inferInstanceAs
    (Decidable (i ≠ j ∧ (i = 0 ∨ j = 0 ∨ i = 4 ∨ j = 4 ∨ (i ≠ 3 ∧ j ≠ 3))))

/-! ### 2. Shared Number-Theoretic and Partition-Recognition Helpers -/

private lemma odd_prime_ne_two {p : ℕ} (hp_odd : Odd p) : p ≠ 2 := by
  intro h
  subst h
  exact hp_odd.not_two_dvd_nat dvd_rfl

private lemma three_le_of_prime_odd {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) : 3 ≤ p := by
  have hp2 := hp.two_le
  have hne := odd_prime_ne_two hp_odd
  omega

private lemma not_one_or_prime_of_dvd {a d : ℕ} (ha1 : 1 < a) (ha : ¬ a.Prime) (hd : a ∣ d) :
    ¬ (d = 1 ∨ d.Prime) := by
  rintro (rfl | hdp)
  · exact absurd (Nat.le_of_dvd Nat.one_pos hd) (by omega)
  · rcases (Nat.dvd_prime hdp).mp hd with rfl | rfl
    · exact absurd ha1 (by omega)
    · exact ha hdp

private lemma isIndepSet_primeCoprimeGraph_of_dvd {G : Type*} [Group G] {a : ℕ}
    (ha1 : 1 < a) (ha : ¬ a.Prime) {S : Set G} (hS : ∀ g ∈ S, a ∣ orderOf g) :
    (Group.primeCoprimeGraph G).IsIndepSet S := by
  intro u hu v hv _ hadj
  rw [Group.primeCoprimeGraph_adj] at hadj
  exact not_one_or_prime_of_dvd ha1 ha (Nat.dvd_gcd (hS u hu) (hS v hv)) hadj.2

private lemma not_adj_primeCoprimeGraph_of_dvd {G : Type*} [Group G] {a : ℕ}
    (ha1 : 1 < a) (ha : ¬ a.Prime) {u v : G} (hu : a ∣ orderOf u) (hv : a ∣ orderOf v) :
    ¬ (Group.primeCoprimeGraph G).Adj u v := by
  rw [Group.primeCoprimeGraph_adj]
  rintro ⟨_, h⟩
  exact not_one_or_prime_of_dvd ha1 ha (Nat.dvd_gcd hu hv) h

private lemma adj_primeCoprimeGraph_of_gcd_eq {G : Type*} [Group G] {u v : G}
    (huv : u ≠ v) {d : ℕ} (hgcd : Nat.gcd (orderOf u) (orderOf v) = d)
    (hd : d = 1 ∨ d.Prime) :
    (Group.primeCoprimeGraph G).Adj u v := by
  rw [Group.primeCoprimeGraph_adj, hgcd]
  exact ⟨huv, hd⟩

private lemma not_mem_primeCoprimeDomSet_of_dvd {G : Type*} [Group G] {a : ℕ}
    (ha1 : 1 < a) (ha : ¬ a.Prime) {g : G} (hg : a ∣ orderOf g) :
    g ∉ Group.primeCoprimeDomSet G := by
  rw [Group.mem_primeCoprimeDomSet_iff]
  exact not_one_or_prime_of_dvd ha1 ha hg

private lemma ncard_sum_domSet_two_mul_odd_prime {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    1 + ∑ r ∈ (2 * p).primeFactors, (r - 1) = p + 1 := by
  have hp2 : p ≠ 2 := odd_prime_ne_two hp_odd
  rw [Nat.primeFactors_mul two_ne_zero hp.ne_zero, Nat.Prime.primeFactors Nat.prime_two,
    Nat.Prime.primeFactors hp, Finset.sum_union (by simp [hp2.symm]), Finset.sum_singleton,
    Finset.sum_singleton]
  have hp1 := hp.one_lt
  omega

private lemma ncard_sum_domSet_four_mul_odd_prime {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    1 + ∑ r ∈ (2 * (2 * p)).primeFactors, (r - 1) = p + 1 := by
  have hp2 : p ≠ 2 := odd_prime_ne_two hp_odd
  have h2p : 2 * (2 * p) = 2 ^ 2 * p := by ring
  rw [h2p, Nat.primeFactors_mul (by decide) hp.ne_zero, Nat.primeFactors_prime_pow (by decide)
    Nat.prime_two, Nat.Prime.primeFactors hp, Finset.sum_union (by simp [hp2.symm]),
    Finset.sum_singleton, Finset.sum_singleton]
  have hp1 := hp.one_lt
  omega

private lemma ncard_sum_domSet_two_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp_odd : Odd p) (hq_odd : Odd q) (hpq : p ≠ q) :
    1 + ∑ r ∈ (2 * (p * q)).primeFactors, (r - 1) = p + q := by
  have hp2 : p ≠ 2 := odd_prime_ne_two hp_odd
  have hq2 : q ≠ 2 := odd_prime_ne_two hq_odd
  rw [Nat.primeFactors_mul two_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero),
    Nat.primeFactors_mul hp.ne_zero hq.ne_zero, Nat.Prime.primeFactors Nat.prime_two,
    Nat.Prime.primeFactors hp, Nat.Prime.primeFactors hq,
    Finset.sum_union (by simp [hp2.symm, hq2.symm]),
    Finset.sum_union (by simp [hpq]), Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_singleton]
  have hp1 := hp.one_lt
  have hq1 := hq.one_lt
  omega

private lemma ncard_sum_domSet_two_mul_prime_pow {p m : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hm : 0 < m) :
    1 + ∑ r ∈ (2 * p ^ m).primeFactors, (r - 1) = p + 1 := by
  have hp2 : p ≠ 2 := odd_prime_ne_two hp_odd
  rw [Nat.primeFactors_mul two_ne_zero (pow_ne_zero m hp.ne_zero),
    Nat.Prime.primeFactors Nat.prime_two, Nat.primeFactors_prime_pow hm.ne' hp,
    Finset.sum_union (by simp [hp2.symm]), Finset.sum_singleton, Finset.sum_singleton]
  have hp1 := hp.one_lt
  omega

private noncomputable def induceIsoTopOfIsClique {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} {k : ℕ} (hcli : G.IsClique S) (hcard : S.ncard = k) :
    G.induce S ≃g (⊤ : SimpleGraph (Fin k)) := by
  have htop : G.induce S = ⊤ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
    exact ⟨fun hadj ↦ hadj.ne, fun hne ↦ hcli hu hv hne⟩
  rw [htop]
  have hcard' : Nat.card S = k := by simpa [Set.ncard_eq_toFinset_card'] using hcard
  exact SimpleGraph.Iso.completeGraph (Finite.equivFinOfCardEq hcard')

private noncomputable def induceIsoBotOfIsIndep {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} {k : ℕ} (hind : G.IsIndepSet S) (hcard : S.ncard = k) :
    G.induce S ≃g (⊥ : SimpleGraph (Fin k)) := by
  have hbot : G.induce S = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
    intro hadj
    exact hind hu hv hadj.ne hadj
  rw [hbot]
  have hcard' : Nat.card S = k := by simpa [Set.ncard_eq_toFinset_card'] using hcard
  exact ⟨Finite.equivFinOfCardEq hcard', by simp⟩

private noncomputable def substIsoOfDomIndepPartition {G : Type*} [Group G] [Finite G]
    {r : ℕ} (H : SimpleGraph (Fin (r + 1))) (h0 : H.IsUniversal 0)
    (ns : Fin (r + 1) → ℕ) (S : Fin (r + 1) → Set G)
    (hS0 : S 0 = Group.primeCoprimeDomSet G)
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hcov : (⋃ i, S i) = Set.univ)
    (hcard : ∀ i, (S i).ncard = ns i)
    (hind : ∀ i ≠ 0, (Group.primeCoprimeGraph G).IsIndepSet (S i))
    (hadj : ∀ ⦃i j : Fin (r + 1)⦄, i ≠ 0 → j ≠ 0 → i ≠ j →
      ∀ ⦃u⦄, u ∈ S i → ∀ ⦃v⦄, v ∈ S j →
        ((Group.primeCoprimeGraph G).Adj u v ↔ H.Adj i j)) :
    Group.primeCoprimeGraph G ≃g H.subst (fun i : Fin (r + 1) ↦
      if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
      else (⊥ : SimpleGraph (Fin (ns i)))) := by
  refine SimpleGraph.substIsoOfPartition (Group.primeCoprimeGraph G) H _ S hdisj hcov
    (fun i ↦ ?_) (fun i j hij u hu v hv ↦ ?_)
  · by_cases hi : i = 0
    · subst hi
      rw [ite_eq_left rfl]
      exact induceIsoTopOfIsClique
        (hS0 ▸ Group.isClique_primeCoprimeGraph_primeCoprimeDomSet G) (hcard 0)
    · rw [ite_eq_right hi]
      exact induceIsoBotOfIsIndep (hind i hi) (hcard i)
  · by_cases hi : i = 0
    · subst hi
      have hne : u ≠ v := fun huv ↦ Set.disjoint_left.mp (hdisj hij) hu (huv ▸ hv)
      have hu_dom : u ∈ Group.primeCoprimeDomSet G := hS0 ▸ hu
      exact iff_of_true ((Group.isUniversal_primeCoprimeGraph_iff u).mpr hu_dom hne) (h0 hij)
    · by_cases hj : j = 0
      · subst hj
        have hne : v ≠ u := fun huv ↦ Set.disjoint_left.mp (hdisj hij.symm) hv (huv ▸ hu)
        have hv_dom : v ∈ Group.primeCoprimeDomSet G := hS0 ▸ hv
        exact iff_of_true ((Group.isUniversal_primeCoprimeGraph_iff v).mpr hv_dom hne).symm
          (h0 hij.symm).symm
      · exact hadj hi hj hij hu hv

private lemma pairwise_disjoint_domSet_orderSlices {G : Type*} [Group G] {r : ℕ}
    (S : Fin (r + 1) → Set G) (hS0 : S 0 = Group.primeCoprimeDomSet G)
    (hnot : ∀ i ≠ 0, ∀ g ∈ S i, g ∉ Group.primeCoprimeDomSet G)
    (hother : ∀ ⦃i j : Fin (r + 1)⦄, i ≠ 0 → j ≠ 0 → i ≠ j → Disjoint (S i) (S j)) :
    Pairwise (fun i j ↦ Disjoint (S i) (S j)) := by
  intro i j hij
  by_cases hi : i = 0
  · subst hi
    refine Set.disjoint_left.mpr fun g hgi hgj ↦ hnot j hij.symm g hgj (hS0 ▸ hgi)
  · by_cases hj : j = 0
    · subst hj
      refine Set.disjoint_left.mpr fun g hgi hgj ↦ hnot i hi g hgi (hS0 ▸ hgj)
    · exact hother hi hj hij

private noncomputable def joinOddSubstTopZeroBotIso {n r : ℕ} (hn : Odd n)
    (H : SimpleGraph (Fin (r + 1))) (H' : SimpleGraph (Fin (r + 2)))
    (hadj : ∀ i j : Fin (r + 1), H'.Adj i.castSucc j.castSucc ↔ H.Adj i j)
    (hlast : H'.IsUniversal (Fin.last (r + 1)))
    {ns : Fin (r + 1) → ℕ} {ns' : Fin (r + 2) → ℕ}
    (hcast : ∀ i : Fin (r + 1), ns' i.castSucc = ns i)
    (hlast_ns : ns' (Fin.last (r + 1)) = 2 * n)
    (hcyc : Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n))) ≃g
      H.subst (fun i : Fin (r + 1) ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
        else (⊥ : SimpleGraph (Fin (ns i))))) :
    Group.primeCoprimeGraph (QuaternionGroup n) ≃g
      H'.subst (fun i : Fin (r + 2) ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns' i)))
        else (⊥ : SimpleGraph (Fin (ns' i)))) :=
  ((primeCoprimeGraphJoinIsoOfOdd hn).trans
    (SimpleGraph.Iso.joinCongr hcyc SimpleGraph.Iso.refl)).trans
    (SimpleGraph.substTopZeroJoinBotIso H H' hadj hlast hcast hlast_ns)

/-! ### 3. Dicyclic Groups of Order `4p` (`QuaternionGroup p`) -/

/-- For an odd prime `p`, the prime coprime graph of `QuaternionGroup p` is isomorphic to the
`cycleGraph 3`-substitution of `K_{p+1}`, `E_{p-1}`, and `E_{2p}`. -/
theorem primeCoprimeGraph_odd_prime_iso {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    let ns : Fin 3 → ℕ := ![p + 1, p - 1, 2 * p]
    Nonempty (Group.primeCoprimeGraph (QuaternionGroup p) ≃g
      (SimpleGraph.cycleGraph 3).subst (fun i : Fin 3 ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
        else (⊥ : SimpleGraph (Fin (ns i))))) := by
  intro ns
  have : NeZero (2 * p) := ⟨mul_ne_zero two_ne_zero hp.ne_zero⟩
  have hp3 : 3 ≤ p := three_le_of_prime_odd hp hp_odd
  let G := Multiplicative (ZMod (2 * p))
  let S : Fin 2 → Set G
    | 0 => Group.primeCoprimeDomSet G
    | 1 => {g : G | orderOf g = 2 * p}
  have hS1_eq : S 1 = Group.primeCoprimeNonDomSet G := by
    ext g
    simp only [S, Set.mem_ofPred_eq, Group.mem_primeCoprimeNonDomSet_iff]
    constructor
    · intro h
      rw [h]
      exact ⟨by omega, Nat.not_prime_mul (by decide) hp.ne_one⟩
    · rintro ⟨h1, hnot⟩
      have hdvd : orderOf g ∣ 2 * p := Group.orderOf_multiplicative_zmod_dvd g
      obtain ⟨d₁, d₂, hd₁, hd₂, heq⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
      rcases (Nat.dvd_prime Nat.prime_two).mp hd₁ with rfl | rfl <;>
        rcases (Nat.dvd_prime hp).mp hd₂ with rfl | rfl
      · exact absurd (by simpa using heq) h1
      · exact absurd (by simpa [heq] using hp) hnot
      · exact absurd (by simpa [heq] using Nat.prime_two) hnot
      · exact heq
  have hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [hS1_eq, Group.primeCoprimeNonDomSet_def]; exact disjoint_compl_right
    · rw [hS1_eq, Group.primeCoprimeNonDomSet_def]; exact disjoint_compl_left
    · exact absurd rfl hij
  have hcov : (⋃ i, S i) = Set.univ := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hg : g ∈ Group.primeCoprimeDomSet G
    · exact ⟨0, hg⟩
    · exact ⟨1, hS1_eq.symm ▸ hg⟩
  let ns0 : Fin 2 → ℕ := ![p + 1, p - 1]
  have hcard : ∀ i, (S i).ncard = ns0 i := by
    intro i
    fin_cases i
    · change (Group.primeCoprimeDomSet G).ncard = p + 1
      rw [Group.ncard_primeCoprimeDomSet_multiplicative_zmod,
        ncard_sum_domSet_two_mul_odd_prime hp hp_odd]
    · change {g : G | orderOf g = 2 * p}.ncard = p - 1
      rw [Group.ncard_orderSlice_multiplicative_zmod (mul_pos two_pos hp.pos) dvd_rfl,
        Nat.totient_two_mul_of_odd hp_odd, Nat.totient_prime hp]
  have hind : ∀ i ≠ 0, (Group.primeCoprimeGraph G).IsIndepSet (S i) := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact Group.isIndepSet_primeCoprimeGraph_orderSlice
        (not_one_or_prime_of_dvd (by omega)
          (Nat.not_prime_mul (by decide) hp.ne_one) dvd_rfl)
  have hadj : ∀ ⦃i j : Fin 2⦄, i ≠ 0 → j ≠ 0 → i ≠ j →
      ∀ ⦃u⦄, u ∈ S i → ∀ ⦃v⦄, v ∈ S j →
        ((Group.primeCoprimeGraph G).Adj u v ↔ (⊤ : SimpleGraph (Fin 2)).Adj i j) := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hcyc : Group.primeCoprimeGraph G ≃g
      (⊤ : SimpleGraph (Fin 2)).subst (fun i : Fin 2 ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns0 i)))
        else (⊥ : SimpleGraph (Fin (ns0 i)))) :=
    substIsoOfDomIndepPartition ⊤ (fun _ h ↦ h) ns0 S rfl hdisj hcov hcard hind hadj
  have htop3 : SimpleGraph.cycleGraph 3 = ⊤ := SimpleGraph.cycleGraph_three_eq_top
  refine ⟨joinOddSubstTopZeroBotIso hp_odd (⊤ : SimpleGraph (Fin 2)) (SimpleGraph.cycleGraph 3)
    (fun i j ↦ by simp [htop3, Fin.castSucc_inj])
    (fun j hj ↦ by simp only [htop3, SimpleGraph.top_adj]; exact hj)
    (fun i ↦ by fin_cases i <;> rfl) rfl hcyc⟩

/-- For an odd prime `p`, the prime coprime graph of `QuaternionGroup p` is a `(2, 1)`-graph. -/
theorem isKLGraph_primeCoprimeGraph_odd_prime {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    (Group.primeCoprimeGraph (QuaternionGroup p)).IsKLGraph 2 1 := by
  obtain ⟨e⟩ := primeCoprimeGraph_odd_prime_iso hp hp_odd
  have hp3 := three_le_of_prime_odd hp hp_odd
  refine (SimpleGraph.Iso.isKLGraph_iff e).mpr
    (SimpleGraph.isKLGraph_subst_top_zero_bot _ fun i ↦ ?_)
  fin_cases i <;> simp <;> omega

/-! ### 4. Dicyclic Groups of Order `8p` (`QuaternionGroup (2 * p)`) -/

/-- For an odd prime `p`, the prime coprime graph of `QuaternionGroup (2 * p)` is isomorphic to
the `dicyclicTwoPrimeBaseGraph`-substitution of `K_{p+1}`, `E_{p-1}`, `E_{2p-2}`, and
`E_{4p+2}`. -/
theorem primeCoprimeGraph_two_mul_odd_prime_iso {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    let ns : Fin 4 → ℕ := ![p + 1, p - 1, 2 * p - 2, 4 * p + 2]
    Nonempty (Group.primeCoprimeGraph (QuaternionGroup (2 * p)) ≃g
      dicyclicTwoPrimeBaseGraph.subst (fun i : Fin 4 ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
        else (⊥ : SimpleGraph (Fin (ns i))))) := by
  intro ns
  have : NeZero (2 * p) := ⟨mul_ne_zero two_ne_zero hp.ne_zero⟩
  have : NeZero (2 * (2 * p)) := ⟨mul_ne_zero two_ne_zero (NeZero.ne (2 * p))⟩
  have hp3 : 3 ≤ p := three_le_of_prime_odd hp hp_odd
  let G := QuaternionGroup (2 * p)
  let Z := Multiplicative (ZMod (2 * (2 * p)))
  let S : Fin 4 → Set G
    | 0 => Group.primeCoprimeDomSet G
    | 1 => {g : G | orderOf g = 2 * p}
    | 2 => {g : G | orderOf g = 4 * p}
    | 3 => {g : G | orderOf g = 4}
  have hnot_1p : ∀ d, d ∈ ({2 * p, 4 * p, 4} : Finset ℕ) → ¬ (d = 1 ∨ d.Prime) := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact not_one_or_prime_of_dvd (by omega) (Nat.not_prime_mul (by decide) hp.ne_one) dvd_rfl
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact not_one_or_prime_of_dvd (by omega) (Nat.not_prime_mul (by decide) hp.ne_one) dvd_rfl
      · rw [Finset.mem_singleton.mp hd]
        decide
  have hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := by
    refine pairwise_disjoint_domSet_orderSlices S rfl (fun i hi g hg ↦ ?_) (fun i j hi hj hij ↦ ?_)
    · fin_cases i
      · exact absurd rfl hi
      · exact Group.mem_primeCoprimeDomSet_iff.not.mpr (by
          change orderOf g = 2 * p at hg; rw [hg]; exact hnot_1p (2 * p) (by simp))
      · exact Group.mem_primeCoprimeDomSet_iff.not.mpr (by
          change orderOf g = 4 * p at hg; rw [hg]; exact hnot_1p (4 * p) (by simp))
      · exact Group.mem_primeCoprimeDomSet_iff.not.mpr (by
          change orderOf g = 4 at hg; rw [hg]; exact hnot_1p 4 (by simp))
    · refine Set.disjoint_left.mpr fun g hgi hgj ↦ ?_
      fin_cases i <;> fin_cases j <;>
        (try exact absurd rfl hi) <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hij)
      · change orderOf g = 2 * p at hgi; change orderOf g = 4 * p at hgj; omega
      · change orderOf g = 2 * p at hgi; change orderOf g = 4 at hgj; omega
      · change orderOf g = 4 * p at hgi; change orderOf g = 2 * p at hgj; omega
      · change orderOf g = 4 * p at hgi; change orderOf g = 4 at hgj; omega
      · change orderOf g = 4 at hgi; change orderOf g = 2 * p at hgj; omega
      · change orderOf g = 4 at hgi; change orderOf g = 4 * p at hgj; omega
  have hcov : (⋃ i, S i) = Set.univ := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases g with x | x
    · have hdvd : orderOf (a x : G) ∣ 4 * p := by
        have h : orderOf (Multiplicative.ofAdd x) ∣ 2 * (2 * p) :=
          Group.orderOf_multiplicative_zmod_dvd (Multiplicative.ofAdd x)
        rw [orderOf_a_eq]
        simpa [show 2 * (2 * p) = 4 * p by ring] using h
      obtain ⟨d₁, d₂, hd₁, hd₂, heq⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
      have hd₁_cases : d₁ = 1 ∨ d₁ = 2 ∨ d₁ = 4 := by
        have hle : d₁ ≤ 4 := Nat.le_of_dvd (by decide) hd₁
        interval_cases d₁ <;> simp_all
      rcases (Nat.dvd_prime hp).mp hd₂ with hd₂1 | hd₂p
      · rcases hd₁_cases with rfl | rfl | rfl
        · exact ⟨0, Group.mem_primeCoprimeDomSet_iff.mpr (Or.inl (by omega))⟩
        · exact ⟨0, Group.mem_primeCoprimeDomSet_iff.mpr
            (Or.inr (by rw [heq, hd₂1]; exact Nat.prime_two))⟩
        · exact ⟨3, by change orderOf (a x : G) = 4; omega⟩
      · rcases hd₁_cases with rfl | rfl | rfl
        · exact ⟨0, Group.mem_primeCoprimeDomSet_iff.mpr
            (Or.inr (by rw [heq, hd₂p, one_mul]; exact hp))⟩
        · exact ⟨1, by change orderOf (a x : G) = 2 * p; rw [heq, hd₂p]⟩
        · exact ⟨2, by change orderOf (a x : G) = 4 * p; rw [heq, hd₂p]⟩
    · exact ⟨3, orderOf_xa x⟩
  have himg_slice : ∀ d : ℕ, d ≠ 4 →
      {g : G | orderOf g = d} = rotHom (2 * p) '' {y : Z | orderOf y = d} := by
    intro d hd4
    ext g
    rcases g with x | x
    · simp only [Set.mem_ofPred_eq, Set.mem_image]
      refine ⟨fun hx ↦ ⟨Multiplicative.ofAdd x, ?_, rfl⟩, ?_⟩
      · change orderOf (Multiplicative.ofAdd x) = d
        rwa [← orderOf_a_eq]
      · rintro ⟨y, hy, heq⟩
        obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective y
        have heq' : a z = a x := heq
        have hzx : z = x := a.inj heq'
        subst hzx
        change orderOf (Multiplicative.ofAdd z) = d at hy
        rwa [orderOf_a_eq]
    · simp only [Set.mem_ofPred_eq, Set.mem_image]
      refine ⟨fun h ↦ absurd (by rw [← h, orderOf_xa]) hd4, ?_⟩
      rintro ⟨y, _, heq⟩
      obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective y
      have heq' : a z = xa x := heq
      cases heq'
  have hcard : ∀ i, (S i).ncard = ns i := by
    intro i
    fin_cases i
    · change (Group.primeCoprimeDomSet G).ncard = p + 1
      rw [ncard_primeCoprimeDomSet, ncard_sum_domSet_four_mul_odd_prime hp hp_odd]
    · change {g : G | orderOf g = 2 * p}.ncard = p - 1
      rw [himg_slice (2 * p) (by omega),
        Set.ncard_image_of_injective _ (rotHom_injective (2 * p)),
        Group.ncard_orderSlice_multiplicative_zmod (mul_pos two_pos hp.pos) ⟨2, by ring⟩,
        Nat.totient_two_mul_of_odd hp_odd, Nat.totient_prime hp]
    · change {g : G | orderOf g = 4 * p}.ncard = 2 * p - 2
      have hcop4p : Nat.Coprime 4 p := hp_odd.coprime_two_left.pow_left 2
      rw [himg_slice (4 * p) (by omega),
        Set.ncard_image_of_injective _ (rotHom_injective (2 * p)),
        Group.ncard_orderSlice_multiplicative_zmod (by omega) ⟨1, by ring⟩,
        Nat.totient_mul hcop4p,
        show Nat.totient 4 = 2 from by decide,
        Nat.totient_prime hp]
      omega
    · change {g : G | orderOf g = 4}.ncard = 4 * p + 2
      have hdecomp : {g : G | orderOf g = 4} =
          Set.range (xa (n := 2 * p)) ∪ rotHom (2 * p) '' {y : Z | orderOf y = 4} := by
        ext g
        rcases g with x | x
        · simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range, reduceCtorEq, exists_false,
            false_or, Set.mem_image]
          refine ⟨fun h ↦ ⟨Multiplicative.ofAdd x, ?_, rfl⟩, ?_⟩
          · change orderOf (Multiplicative.ofAdd x) = 4
            rwa [← orderOf_a_eq]
          · rintro ⟨y, hy, heq⟩
            obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective y
            have heq' : a z = a x := heq
            have hzx : z = x := a.inj heq'
            subst hzx
            change orderOf (Multiplicative.ofAdd z) = 4 at hy
            rwa [orderOf_a_eq]
        · simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range, Set.mem_image]
          exact iff_of_true (orderOf_xa x) (Or.inl ⟨x, rfl⟩)
      have hdisj4 : Disjoint (Set.range (xa (n := 2 * p)))
          (rotHom (2 * p) '' {y : Z | orderOf y = 4}) := by
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨x, rfl⟩ ⟨y, _, heq⟩
        obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective y
        have heq' : a z = xa x := heq
        cases heq'
      have hxa_card : (Set.range (xa (n := 2 * p))).ncard = 4 * p := by
        rw [Set.ncard_range_of_injective (fun _ _ h ↦ xa.inj h), Nat.card_zmod]
        ring
      have h4_card : (rotHom (2 * p) '' {y : Z | orderOf y = 4}).ncard = 2 := by
        rw [Set.ncard_image_of_injective _ (rotHom_injective (2 * p)),
          Group.ncard_orderSlice_multiplicative_zmod (by decide) ⟨p, by ring⟩,
          show Nat.totient 4 = 2 from by decide]
      rw [hdecomp, Set.ncard_union_eq hdisj4, hxa_card, h4_card]
  have hind : ∀ i ≠ 0, (Group.primeCoprimeGraph G).IsIndepSet (S i) := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact Group.isIndepSet_primeCoprimeGraph_orderSlice (hnot_1p (2 * p) (by simp))
    · exact Group.isIndepSet_primeCoprimeGraph_orderSlice (hnot_1p (4 * p) (by simp))
    · exact Group.isIndepSet_primeCoprimeGraph_orderSlice (hnot_1p 4 (by simp))
  have hadj : ∀ ⦃i j : Fin 4⦄, i ≠ 0 → j ≠ 0 → i ≠ j →
      ∀ ⦃u⦄, u ∈ S i → ∀ ⦃v⦄, v ∈ S j →
        ((Group.primeCoprimeGraph G).Adj u v ↔ dicyclicTwoPrimeBaseGraph.Adj i j) := by
    intro i j hi hj hij u hu v hv
    have huv : u ≠ v := fun h ↦ Set.disjoint_left.mp (hdisj hij) hu (h ▸ hv)
    fin_cases i <;> fin_cases j <;>
      (try exact absurd rfl hi) <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hij)
    · have hu' : orderOf u = 2 * p := hu
      have hv' : orderOf v = 4 * p := hv
      have hgcd : Nat.gcd (orderOf u) (orderOf v) = 2 * p := by
        rw [hu', hv', show 4 * p = (2 * p) * 2 by ring]
        exact Nat.gcd_eq_left (dvd_mul_right (2 * p) 2)
      rw [Group.primeCoprimeGraph_adj, hgcd]
      exact iff_of_false (fun ⟨_, h⟩ ↦ hnot_1p (2 * p) (by simp) h) (by decide)
    · have hu' : orderOf u = 2 * p := hu
      have hv' : orderOf v = 4 := hv
      have hgcd : Nat.gcd (orderOf u) (orderOf v) = 2 := by
        rw [hu', hv', show (4 : ℕ) = 2 * 2 by ring, Nat.gcd_mul_left,
          hp_odd.coprime_two_right.gcd_eq_one, mul_one]
      exact iff_of_true (adj_primeCoprimeGraph_of_gcd_eq huv hgcd (Or.inr Nat.prime_two))
        (by decide)
    · have hu' : orderOf u = 4 * p := hu
      have hv' : orderOf v = 2 * p := hv
      have hgcd : Nat.gcd (orderOf u) (orderOf v) = 2 * p := by
        rw [hu', hv', show 4 * p = (2 * p) * 2 by ring]
        exact Nat.gcd_eq_right (dvd_mul_right (2 * p) 2)
      rw [Group.primeCoprimeGraph_adj, hgcd]
      exact iff_of_false (fun ⟨_, h⟩ ↦ hnot_1p (2 * p) (by simp) h) (by decide)
    · have hu' : orderOf u = 4 * p := hu
      have hv' : orderOf v = 4 := hv
      have hgcd : Nat.gcd (orderOf u) (orderOf v) = 4 := by
        rw [hu', hv', mul_comm 4 p]; exact Nat.gcd_eq_right (dvd_mul_left 4 p)
      rw [Group.primeCoprimeGraph_adj, hgcd]
      exact iff_of_false (fun ⟨_, h⟩ ↦ hnot_1p 4 (by simp) h) (by decide)
    · have hu' : orderOf u = 4 := hu
      have hv' : orderOf v = 2 * p := hv
      have hgcd : Nat.gcd (orderOf u) (orderOf v) = 2 := by
        rw [hu', hv', show (4 : ℕ) = 2 * 2 by ring, Nat.gcd_mul_left,
          hp_odd.coprime_two_left.gcd_eq_one, mul_one]
      exact iff_of_true (adj_primeCoprimeGraph_of_gcd_eq huv hgcd (Or.inr Nat.prime_two))
        (by decide)
    · have hu' : orderOf u = 4 := hu
      have hv' : orderOf v = 4 * p := hv
      have hgcd : Nat.gcd (orderOf u) (orderOf v) = 4 := by
        rw [hu', hv', mul_comm 4 p]; exact Nat.gcd_eq_left (dvd_mul_left 4 p)
      rw [Group.primeCoprimeGraph_adj, hgcd]
      exact iff_of_false (fun ⟨_, h⟩ ↦ hnot_1p 4 (by simp) h) (by decide)
  exact ⟨substIsoOfDomIndepPartition dicyclicTwoPrimeBaseGraph
    (fun j hj ↦ dicyclicTwoPrimeBaseGraph_adj.mpr ⟨hj, Or.inl rfl⟩)
    ns S rfl hdisj hcov hcard hind hadj⟩

/-- For an odd prime `p`, the prime coprime graph of `QuaternionGroup (2 * p)` is a
`(3, 1)`-graph. -/
theorem isKLGraph_primeCoprimeGraph_two_mul_odd_prime {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    (Group.primeCoprimeGraph (QuaternionGroup (2 * p))).IsKLGraph 3 1 := by
  obtain ⟨e⟩ := primeCoprimeGraph_two_mul_odd_prime_iso hp hp_odd
  have hp3 := three_le_of_prime_odd hp hp_odd
  refine (SimpleGraph.Iso.isKLGraph_iff e).mpr
    (SimpleGraph.isKLGraph_subst_top_zero_bot _ fun i ↦ ?_)
  fin_cases i <;> simp <;> omega

/-! ### 5. Dicyclic Groups of Order `4pq` (`QuaternionGroup (p * q)`) -/

/-- For distinct odd primes `p` and `q`, the prime coprime graph of `QuaternionGroup (p * q)` is
isomorphic to the `dicyclicMulPrimesBaseGraph`-substitution of `K_{p+q}`, `E_{p-1}`, `E_{q-1}`,
`E_{(p-1)(q-1)}`, `E_{(p-1)(q-1)}`, and `E_{2pq}`. -/
theorem primeCoprimeGraph_mul_odd_primes_iso {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp_odd : Odd p) (hq_odd : Odd q) (hpq : p ≠ q) :
    let ns : Fin 6 → ℕ := ![p + q, p - 1, q - 1, (p - 1) * (q - 1), (p - 1) * (q - 1), 2 * (p * q)]
    Nonempty (Group.primeCoprimeGraph (QuaternionGroup (p * q)) ≃g
      dicyclicMulPrimesBaseGraph.subst (fun i : Fin 6 ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
        else (⊥ : SimpleGraph (Fin (ns i))))) := by
  intro ns
  have hp2 : p ≠ 2 := odd_prime_ne_two hp_odd
  have hq2 : q ≠ 2 := odd_prime_ne_two hq_odd
  have hp3 : 3 ≤ p := three_le_of_prime_odd hp hp_odd
  have hq3 : 3 ≤ q := three_le_of_prime_odd hq hq_odd
  have hcop_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_2p : (2 : ℕ).Coprime p := hp_odd.coprime_two_left
  have hcop_2q : (2 : ℕ).Coprime q := hq_odd.coprime_two_left
  have : NeZero (2 * (p * q)) := ⟨mul_ne_zero two_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero)⟩
  let G := Multiplicative (ZMod (2 * (p * q)))
  let S : Fin 5 → Set G
    | 0 => Group.primeCoprimeDomSet G
    | 1 => {g : G | orderOf g = 2 * p}
    | 2 => {g : G | orderOf g = 2 * q}
    | 3 => {g : G | orderOf g = p * q}
    | 4 => {g : G | orderOf g = 2 * (p * q)}
  have hnot_1p : ∀ d, d ∈ ({2 * p, 2 * q, p * q, 2 * (p * q)} : Finset ℕ) →
      ¬ (d = 1 ∨ d.Prime) := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact not_one_or_prime_of_dvd (by omega) (Nat.not_prime_mul (by decide) hp.ne_one) dvd_rfl
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact not_one_or_prime_of_dvd (by omega) (Nat.not_prime_mul (by decide) hq.ne_one) dvd_rfl
      · rcases Finset.mem_insert.mp hd with rfl | hd
        · exact not_one_or_prime_of_dvd (by nlinarith)
            (Nat.not_prime_mul hp.ne_one hq.ne_one) dvd_rfl
        · rw [Finset.mem_singleton.mp hd]
          exact not_one_or_prime_of_dvd (by nlinarith)
            (Nat.not_prime_mul (by decide) (by nlinarith)) dvd_rfl
  have hval_ne : (2 * p ≠ 2 * q) ∧ (2 * p ≠ p * q) ∧ (2 * p ≠ 2 * (p * q)) ∧
      (2 * q ≠ p * q) ∧ (2 * q ≠ 2 * (p * q)) ∧ (p * q ≠ 2 * (p * q)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun h ↦ hpq (by omega)
    · intro h
      have h' : 2 * p = q * p := by rw [h, mul_comm]
      exact hq2 (Nat.mul_right_cancel hp.pos h').symm
    · intro h
      have h' : 2 * p * 1 = 2 * p * q := by calc 2 * p * 1 = 2 * p := mul_one _
        _ = 2 * (p * q) := h
        _ = 2 * p * q := by ring
      exact hq.ne_one (Nat.mul_left_cancel (by omega) h').symm
    · intro h
      have h' : 2 * q = p * q := h
      exact hp2 (Nat.mul_right_cancel hq.pos h').symm
    · intro h
      have h' : 2 * q * 1 = 2 * q * p := by calc 2 * q * 1 = 2 * q := mul_one _
        _ = 2 * (p * q) := h
        _ = 2 * q * p := by ring
      exact hp.ne_one (Nat.mul_left_cancel (by omega) h').symm
    · intro h
      have : 1 * (p * q) = 2 * (p * q) := by simpa using h
      have h12 := Nat.mul_right_cancel (mul_pos hp.pos hq.pos) this
      omega
  have hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := by
    refine pairwise_disjoint_domSet_orderSlices S rfl (fun i hi g hg ↦ ?_) (fun i j hi hj hij ↦ ?_)
    · fin_cases i
      · exact absurd rfl hi
      · exact Group.mem_primeCoprimeDomSet_iff.not.mpr (by
          change orderOf g = 2 * p at hg; rw [hg]; exact hnot_1p (2 * p) (by simp))
      · exact Group.mem_primeCoprimeDomSet_iff.not.mpr (by
          change orderOf g = 2 * q at hg; rw [hg]; exact hnot_1p (2 * q) (by simp))
      · exact Group.mem_primeCoprimeDomSet_iff.not.mpr (by
          change orderOf g = p * q at hg; rw [hg]; exact hnot_1p (p * q) (by simp))
      · exact Group.mem_primeCoprimeDomSet_iff.not.mpr (by
          change orderOf g = 2 * (p * q) at hg; rw [hg]
          exact hnot_1p (2 * (p * q)) (by simp))
    · refine Set.disjoint_left.mpr fun g hgi hgj ↦ ?_
      fin_cases i <;> fin_cases j <;>
        (try exact absurd rfl hi) <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hij)
      · exact hval_ne.1 (hgi.symm.trans hgj)
      · exact hval_ne.2.1 (hgi.symm.trans hgj)
      · exact hval_ne.2.2.1 (hgi.symm.trans hgj)
      · exact hval_ne.1 (hgj.symm.trans hgi)
      · exact hval_ne.2.2.2.1 (hgi.symm.trans hgj)
      · exact hval_ne.2.2.2.2.1 (hgi.symm.trans hgj)
      · exact hval_ne.2.1 (hgj.symm.trans hgi)
      · exact hval_ne.2.2.2.1 (hgj.symm.trans hgi)
      · exact hval_ne.2.2.2.2.2 (hgi.symm.trans hgj)
      · exact hval_ne.2.2.1 (hgj.symm.trans hgi)
      · exact hval_ne.2.2.2.2.1 (hgj.symm.trans hgi)
      · exact hval_ne.2.2.2.2.2 (hgj.symm.trans hgi)
  have hcov : (⋃ i, S i) = Set.univ := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hdvd : orderOf g ∣ 2 * (p * q) := Group.orderOf_multiplicative_zmod_dvd g
    obtain ⟨d₁, d₂₃, hd₁, hd₂₃, heq1⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
    obtain ⟨d₂, d₃, hd₂, hd₃, heq2⟩ := exists_dvd_and_dvd_of_dvd_mul hd₂₃
    rcases (Nat.dvd_prime Nat.prime_two).mp hd₁ with hd₁_eq | hd₁_eq <;>
      rcases (Nat.dvd_prime hp).mp hd₂ with hd₂_eq | hd₂_eq <;>
      rcases (Nat.dvd_prime hq).mp hd₃ with hd₃_eq | hd₃_eq
    · exact ⟨0, Group.mem_primeCoprimeDomSet_iff.mpr
        (Or.inl (by rw [heq1, heq2, hd₁_eq, hd₂_eq, hd₃_eq]; norm_num))⟩
    · exact ⟨0, Group.mem_primeCoprimeDomSet_iff.mpr
        (Or.inr (by rw [heq1, heq2, hd₁_eq, hd₂_eq, hd₃_eq]; simpa using hq))⟩
    · exact ⟨0, Group.mem_primeCoprimeDomSet_iff.mpr
        (Or.inr (by rw [heq1, heq2, hd₁_eq, hd₂_eq, hd₃_eq]; simpa using hp))⟩
    · exact ⟨3, by change orderOf g = p * q; rw [heq1, heq2, hd₁_eq, hd₂_eq, hd₃_eq, one_mul]⟩
    · exact ⟨0, Group.mem_primeCoprimeDomSet_iff.mpr
        (Or.inr (by rw [heq1, heq2, hd₁_eq, hd₂_eq, hd₃_eq]; simpa using Nat.prime_two))⟩
    · exact ⟨2, by change orderOf g = 2 * q; rw [heq1, heq2, hd₁_eq, hd₂_eq, hd₃_eq, one_mul]⟩
    · exact ⟨1, by change orderOf g = 2 * p; rw [heq1, heq2, hd₁_eq, hd₂_eq, hd₃_eq, mul_one]⟩
    · exact ⟨4, by change orderOf g = 2 * (p * q); rw [heq1, heq2, hd₁_eq, hd₂_eq, hd₃_eq]⟩
  let ns0 : Fin 5 → ℕ := ![p + q, p - 1, q - 1, (p - 1) * (q - 1), (p - 1) * (q - 1)]
  have hcard : ∀ i, (S i).ncard = ns0 i := by
    intro i
    fin_cases i
    · change (Group.primeCoprimeDomSet G).ncard = p + q
      rw [Group.ncard_primeCoprimeDomSet_multiplicative_zmod,
        ncard_sum_domSet_two_mul_primes hp hq hp_odd hq_odd hpq]
    · change {g : G | orderOf g = 2 * p}.ncard = p - 1
      rw [Group.ncard_orderSlice_multiplicative_zmod (mul_pos two_pos hp.pos)
          ⟨q, by ring⟩,
        Nat.totient_two_mul_of_odd hp_odd, Nat.totient_prime hp]
    · change {g : G | orderOf g = 2 * q}.ncard = q - 1
      rw [Group.ncard_orderSlice_multiplicative_zmod (mul_pos two_pos hq.pos)
          ⟨p, by ring⟩,
        Nat.totient_two_mul_of_odd hq_odd, Nat.totient_prime hq]
    · change {g : G | orderOf g = p * q}.ncard = (p - 1) * (q - 1)
      rw [Group.ncard_orderSlice_multiplicative_zmod (mul_pos hp.pos hq.pos) ⟨2, by ring⟩,
        Nat.totient_mul hcop_pq, Nat.totient_prime hp, Nat.totient_prime hq]
    · change {g : G | orderOf g = 2 * (p * q)}.ncard = (p - 1) * (q - 1)
      rw [Group.ncard_orderSlice_multiplicative_zmod (by positivity) dvd_rfl,
        Nat.totient_two_mul_of_odd (hp_odd.mul hq_odd),
        Nat.totient_mul hcop_pq, Nat.totient_prime hp, Nat.totient_prime hq]
  let H0 : SimpleGraph (Fin 5) := dicyclicMulPrimesBaseGraph.comap Fin.castSucc
  have hH0_adj : ∀ i j : Fin 5, H0.Adj i j ↔
      i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i ≠ 4 ∧ j ≠ 4)) := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hind : ∀ i ≠ 0, (Group.primeCoprimeGraph G).IsIndepSet (S i) := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact Group.isIndepSet_primeCoprimeGraph_orderSlice (hnot_1p (2 * p) (by simp))
    · exact Group.isIndepSet_primeCoprimeGraph_orderSlice (hnot_1p (2 * q) (by simp))
    · exact Group.isIndepSet_primeCoprimeGraph_orderSlice (hnot_1p (p * q) (by simp))
    · exact Group.isIndepSet_primeCoprimeGraph_orderSlice (hnot_1p (2 * (p * q)) (by simp))
  have hadj : ∀ ⦃i j : Fin 5⦄, i ≠ 0 → j ≠ 0 → i ≠ j →
      ∀ ⦃u⦄, u ∈ S i → ∀ ⦃v⦄, v ∈ S j →
        ((Group.primeCoprimeGraph G).Adj u v ↔ H0.Adj i j) := by
    intro i j hi hj hij u hu v hv
    have huv : u ≠ v := fun h ↦ Set.disjoint_left.mp (hdisj hij) hu (h ▸ hv)
    fin_cases i <;> fin_cases j <;>
      (try exact absurd rfl hi) <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hij)
    · have hu' : orderOf u = 2 * p := hu; have hv' : orderOf v = 2 * q := hv
      have hgcd : Nat.gcd (orderOf u) (orderOf v) = 2 := by
        rw [hu', hv', Nat.gcd_mul_left, hcop_pq.gcd_eq_one, mul_one]
      exact iff_of_true (adj_primeCoprimeGraph_of_gcd_eq huv hgcd (Or.inr Nat.prime_two))
        ((hH0_adj 1 2).mpr (by decide))
    · have hu' : orderOf u = 2 * p := hu; have hv' : orderOf v = p * q := hv
      have hgcd : Nat.gcd (orderOf u) (orderOf v) = p := by
        rw [hu', hv', mul_comm p q, Nat.gcd_mul_right, hcop_2q.gcd_eq_one, one_mul]
      exact iff_of_true (adj_primeCoprimeGraph_of_gcd_eq huv hgcd (Or.inr hp))
        ((hH0_adj 1 3).mpr (by decide))
    · have hu' : orderOf u = 2 * p := hu; have hv' : orderOf v = 2 * (p * q) := hv
      have hgcd : Nat.gcd (orderOf u) (orderOf v) = 2 * p := by
        rw [hu', hv', show 2 * (p * q) = (2 * p) * q by ring]
        exact Nat.gcd_eq_left (dvd_mul_right (2 * p) q)
      rw [Group.primeCoprimeGraph_adj, hgcd, hH0_adj]
      exact iff_of_false (fun ⟨_, h⟩ ↦ hnot_1p (2 * p) (by simp) h) (by decide)
    · have hu' : orderOf u = 2 * q := hu; have hv' : orderOf v = 2 * p := hv
      have hgcd : Nat.gcd (orderOf u) (orderOf v) = 2 := by
        rw [hu', hv', Nat.gcd_mul_left, hcop_pq.symm.gcd_eq_one, mul_one]
      exact iff_of_true (adj_primeCoprimeGraph_of_gcd_eq huv hgcd (Or.inr Nat.prime_two))
        ((hH0_adj 2 1).mpr (by decide))
    · have hu' : orderOf u = 2 * q := hu; have hv' : orderOf v = p * q := hv
      have hgcd : Nat.gcd (orderOf u) (orderOf v) = q := by
        rw [hu', hv', Nat.gcd_mul_right, hcop_2p.gcd_eq_one, one_mul]
      exact iff_of_true (adj_primeCoprimeGraph_of_gcd_eq huv hgcd (Or.inr hq))
        ((hH0_adj 2 3).mpr (by decide))
    · have hu' : orderOf u = 2 * q := hu; have hv' : orderOf v = 2 * (p * q) := hv
      have hgcd : Nat.gcd (orderOf u) (orderOf v) = 2 * q := by
        rw [hu', hv', show 2 * (p * q) = (2 * q) * p by ring]
        exact Nat.gcd_eq_left (dvd_mul_right (2 * q) p)
      rw [Group.primeCoprimeGraph_adj, hgcd, hH0_adj]
      exact iff_of_false (fun ⟨_, h⟩ ↦ hnot_1p (2 * q) (by simp) h) (by decide)
    · have hu' : orderOf u = p * q := hu; have hv' : orderOf v = 2 * p := hv
      have hgcd : Nat.gcd (orderOf u) (orderOf v) = p := by
        rw [hu', hv', mul_comm p q, Nat.gcd_mul_right, hcop_2q.symm.gcd_eq_one, one_mul]
      exact iff_of_true (adj_primeCoprimeGraph_of_gcd_eq huv hgcd (Or.inr hp))
        ((hH0_adj 3 1).mpr (by decide))
    · have hu' : orderOf u = p * q := hu; have hv' : orderOf v = 2 * q := hv
      have hgcd : Nat.gcd (orderOf u) (orderOf v) = q := by
        rw [hu', hv', Nat.gcd_mul_right, hcop_2p.symm.gcd_eq_one, one_mul]
      exact iff_of_true (adj_primeCoprimeGraph_of_gcd_eq huv hgcd (Or.inr hq))
        ((hH0_adj 3 2).mpr (by decide))
    · have hu' : orderOf u = p * q := hu; have hv' : orderOf v = 2 * (p * q) := hv
      have hgcd : Nat.gcd (orderOf u) (orderOf v) = p * q := by
        rw [hu', hv']; exact Nat.gcd_eq_left (dvd_mul_left (p * q) 2)
      rw [Group.primeCoprimeGraph_adj, hgcd, hH0_adj]
      exact iff_of_false (fun ⟨_, h⟩ ↦ hnot_1p (p * q) (by simp) h) (by decide)
    · have hu' : orderOf u = 2 * (p * q) := hu; have hv' : orderOf v = 2 * p := hv
      have hgcd : Nat.gcd (orderOf u) (orderOf v) = 2 * p := by
        rw [hu', hv', show 2 * (p * q) = (2 * p) * q by ring]
        exact Nat.gcd_eq_right (dvd_mul_right (2 * p) q)
      rw [Group.primeCoprimeGraph_adj, hgcd, hH0_adj]
      exact iff_of_false (fun ⟨_, h⟩ ↦ hnot_1p (2 * p) (by simp) h) (by decide)
    · have hu' : orderOf u = 2 * (p * q) := hu; have hv' : orderOf v = 2 * q := hv
      have hgcd : Nat.gcd (orderOf u) (orderOf v) = 2 * q := by
        rw [hu', hv', show 2 * (p * q) = (2 * q) * p by ring]
        exact Nat.gcd_eq_right (dvd_mul_right (2 * q) p)
      rw [Group.primeCoprimeGraph_adj, hgcd, hH0_adj]
      exact iff_of_false (fun ⟨_, h⟩ ↦ hnot_1p (2 * q) (by simp) h) (by decide)
    · have hu' : orderOf u = 2 * (p * q) := hu; have hv' : orderOf v = p * q := hv
      have hgcd : Nat.gcd (orderOf u) (orderOf v) = p * q := by
        rw [hu', hv']; exact Nat.gcd_eq_right (dvd_mul_left (p * q) 2)
      rw [Group.primeCoprimeGraph_adj, hgcd, hH0_adj]
      exact iff_of_false (fun ⟨_, h⟩ ↦ hnot_1p (p * q) (by simp) h) (by decide)
  have hcyc : Group.primeCoprimeGraph G ≃g
      H0.subst (fun i : Fin 5 ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns0 i)))
        else (⊥ : SimpleGraph (Fin (ns0 i)))) :=
    substIsoOfDomIndepPartition H0 (fun j hj ↦ (hH0_adj 0 j).mpr ⟨hj, Or.inl rfl⟩)
      ns0 S rfl hdisj hcov hcard hind hadj
  exact ⟨joinOddSubstTopZeroBotIso (hp_odd.mul hq_odd) H0 dicyclicMulPrimesBaseGraph
    (fun i j ↦ Iff.rfl)
    (fun j hj ↦ dicyclicMulPrimesBaseGraph_adj.mpr ⟨hj, Or.inr (Or.inr (Or.inl rfl))⟩)
    (fun i ↦ by fin_cases i <;> rfl) rfl hcyc⟩

/-- For distinct odd primes `p` and `q`, the prime coprime graph of `QuaternionGroup (p * q)` is a
`(5, 1)`-graph. -/
theorem isKLGraph_primeCoprimeGraph_mul_odd_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp_odd : Odd p) (hq_odd : Odd q) (hpq : p ≠ q) :
    (Group.primeCoprimeGraph (QuaternionGroup (p * q))).IsKLGraph 5 1 := by
  obtain ⟨e⟩ := primeCoprimeGraph_mul_odd_primes_iso hp hq hp_odd hq_odd hpq
  have hp3 := three_le_of_prime_odd hp hp_odd
  have hq3 := three_le_of_prime_odd hq hq_odd
  refine (SimpleGraph.Iso.isKLGraph_iff e).mpr
    (SimpleGraph.isKLGraph_subst_top_zero_bot _ fun i ↦ ?_)
  fin_cases i <;> dsimp
  · omega
  · omega
  · omega
  · exact mul_pos (by omega) (by omega)
  · exact mul_pos (by omega) (by omega)
  · exact mul_pos two_pos (mul_pos hp.pos hq.pos)

/-! ### 6. Generalized Quaternion Groups (`QuaternionGroup (2 ^ m)`) -/

/-- For every `m : ℕ`, the prime coprime graph of `QuaternionGroup (2 ^ m)` is isomorphic to the
complete join `K₂ ∨ E_{2^(m+2)-2}`. -/
theorem primeCoprimeGraph_two_pow_iso (m : ℕ) :
    Nonempty (Group.primeCoprimeGraph (QuaternionGroup (2 ^ m)) ≃g
      (⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin (2 ^ (m + 2) - 2)))) := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  let G := QuaternionGroup (2 ^ m)
  have hdom_card : (Group.primeCoprimeDomSet G).ncard = 2 := by
    rw [ncard_primeCoprimeDomSet, show 2 * 2 ^ m = 2 ^ (m + 1) by ring,
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero m) Nat.prime_two, Finset.sum_singleton]
  have hG_card : Nat.card G = 2 ^ (m + 2) := by
    rw [Nat.card_eq_fintype_card, card]
    ring
  have hnon_card : (Group.primeCoprimeNonDomSet G).ncard = 2 ^ (m + 2) - 2 := by
    rw [Group.primeCoprimeNonDomSet_def, Set.ncard_compl, hG_card, hdom_card]
  have hdvd4 : ∀ g ∈ Group.primeCoprimeNonDomSet G, 4 ∣ orderOf g := by
    intro g hg
    rw [Group.mem_primeCoprimeNonDomSet_iff] at hg
    rcases g with i | i
    · have : NeZero (2 * 2 ^ m) := ⟨mul_ne_zero two_ne_zero (pow_ne_zero m two_ne_zero)⟩
      have hdvd : orderOf (a i : G) ∣ 2 ^ (m + 1) := by
        have h : orderOf (Multiplicative.ofAdd i) ∣ 2 * 2 ^ m :=
          Group.orderOf_multiplicative_zmod_dvd (Multiplicative.ofAdd i)
        rw [orderOf_a_eq]
        simpa [show 2 * 2 ^ m = 2 ^ (m + 1) by ring] using h
      obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      rcases k with _ | _ | k
      · exact absurd (by simpa using hk) hg.1
      · exact absurd (by rw [hk, pow_one]; exact Nat.prime_two) hg.2
      · rw [hk]
        exact ⟨2 ^ k, by ring⟩
    · rw [orderOf_xa]
  have hnon_ind : (Group.primeCoprimeGraph G).IsIndepSet (Group.primeCoprimeNonDomSet G) :=
    isIndepSet_primeCoprimeGraph_of_dvd (by decide : 1 < 4) (by decide : ¬ Nat.Prime 4) hdvd4
  have hdom_iso : (Group.primeCoprimeGraph G).induce (Group.primeCoprimeDomSet G) ≃g
      (⊤ : SimpleGraph (Fin 2)) :=
    induceIsoTopOfIsClique (Group.isClique_primeCoprimeGraph_primeCoprimeDomSet G) hdom_card
  have hnon_iso : (Group.primeCoprimeGraph G).induce (Group.primeCoprimeNonDomSet G) ≃g
      (⊥ : SimpleGraph (Fin (2 ^ (m + 2) - 2))) :=
    induceIsoBotOfIsIndep hnon_ind hnon_card
  exact ⟨(Group.primeCoprimeGraphJoinDomSetIso G).trans
    (SimpleGraph.Iso.joinCongr (by
      have heq : (Group.primeCoprimeGraph G).induce (Group.primeCoprimeDomSet G) = ⊤ := by
        ext ⟨u, hu⟩ ⟨v, hv⟩
        simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
        exact ⟨fun h ↦ h.ne,
          fun hne ↦ Group.isClique_primeCoprimeGraph_primeCoprimeDomSet G hu hv hne⟩
      exact heq ▸ hdom_iso) hnon_iso)⟩

/-- For every `m : ℕ`, the prime coprime graph of `QuaternionGroup (2 ^ m)` is a `(1, 1)`-graph. -/
theorem isKLGraph_primeCoprimeGraph_two_pow (m : ℕ) :
    (Group.primeCoprimeGraph (QuaternionGroup (2 ^ m))).IsKLGraph 1 1 := by
  obtain ⟨e⟩ := primeCoprimeGraph_two_pow_iso m
  have hpow : 4 ≤ 2 ^ (m + 2) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have : Nonempty (Fin (2 ^ (m + 2) - 2)) := Fin.pos_iff_nonempty.mp (by omega)
  exact (SimpleGraph.Iso.isKLGraph_iff e).mpr SimpleGraph.isKLGraph_one_one_join_top_bot

/-- For every `m : ℕ`, the prime coprime graph of `QuaternionGroup (2 ^ m)` is a split graph. -/
theorem isSplit_primeCoprimeGraph_two_pow (m : ℕ) :
    (Group.primeCoprimeGraph (QuaternionGroup (2 ^ m))).IsSplit :=
  (isKLGraph_primeCoprimeGraph_two_pow m).isSplit_of_one_one

/-! ### 7. Dicyclic Groups of Order `4p^m` (`QuaternionGroup (p ^ m)`) -/

/-- For an odd prime `p` and `2 ≤ m`, the prime coprime graph of `QuaternionGroup (p ^ m)` is
isomorphic to the `dicyclicPrimePowBaseGraph`-substitution of `K_{p+1}`, `E_{p-1}`,
`E_{p^m - p}`, `E_{p^m - p}`, and `E_{2p^m}`. -/
theorem primeCoprimeGraph_odd_prime_pow_iso {p m : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hm : 2 ≤ m) :
    let ns : Fin 5 → ℕ := ![p + 1, p - 1, p ^ m - p, p ^ m - p, 2 * p ^ m]
    Nonempty (Group.primeCoprimeGraph (QuaternionGroup (p ^ m)) ≃g
      dicyclicPrimePowBaseGraph.subst (fun i : Fin 5 ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
        else (⊥ : SimpleGraph (Fin (ns i))))) := by
  intro ns
  have hp2 : p ≠ 2 := odd_prime_ne_two hp_odd
  have hp3 : 3 ≤ p := three_le_of_prime_odd hp hp_odd
  have hpm_gt : p < p ^ m := by
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ m := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hp2_gt : 1 < p ^ 2 := by nlinarith
  have hp2_not_prime : ¬ (p ^ 2).Prime := Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)
  have hp2_not_dvd_2p : ¬ p ^ 2 ∣ 2 * p := by
    intro h
    have hmul : p * p ∣ p * 2 := by simpa [sq, mul_comm] using h
    have hp_dvd_2 : p ∣ 2 := (Nat.mul_dvd_mul_iff_left hp.pos).mp hmul
    exact hp_odd.not_two_dvd_nat (by
      rcases (Nat.dvd_prime Nat.prime_two).mp hp_dvd_2 with h1 | h2
      · exact absurd h1 hp.ne_one
      · exact h2 ▸ dvd_rfl)
  have : NeZero (2 * p ^ m) := ⟨mul_ne_zero two_ne_zero (pow_ne_zero m hp.ne_zero)⟩
  let G := Multiplicative (ZMod (2 * p ^ m))
  let S : Fin 4 → Set G
    | 0 => Group.primeCoprimeDomSet G
    | 1 => {g : G | orderOf g = 2 * p}
    | 2 => {g : G | p ^ 2 ∣ orderOf g ∧ ¬ 2 ∣ orderOf g}
    | 3 => {g : G | p ^ 2 ∣ orderOf g ∧ 2 ∣ orderOf g}
  have hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := by
    refine pairwise_disjoint_domSet_orderSlices S rfl (fun i hi g hg ↦ ?_) (fun i j hi hj hij ↦ ?_)
    · fin_cases i
      · exact absurd rfl hi
      · exact Group.mem_primeCoprimeDomSet_iff.not.mpr (by
          change orderOf g = 2 * p at hg; rw [hg]
          exact not_one_or_prime_of_dvd (by omega)
            (Nat.not_prime_mul (by decide) hp.ne_one) dvd_rfl)
      · exact not_mem_primeCoprimeDomSet_of_dvd hp2_gt hp2_not_prime hg.1
      · exact not_mem_primeCoprimeDomSet_of_dvd hp2_gt hp2_not_prime hg.1
    · refine Set.disjoint_left.mpr fun g hgi hgj ↦ ?_
      fin_cases i <;> fin_cases j <;>
        (try exact absurd rfl hi) <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hij)
      · change orderOf g = 2 * p at hgi
        exact hp2_not_dvd_2p (hgi ▸ hgj.1)
      · change orderOf g = 2 * p at hgi
        exact hp2_not_dvd_2p (hgi ▸ hgj.1)
      · change orderOf g = 2 * p at hgj
        exact hp2_not_dvd_2p (hgj ▸ hgi.1)
      · exact hgi.2 hgj.2
      · change orderOf g = 2 * p at hgj
        exact hp2_not_dvd_2p (hgj ▸ hgi.1)
      · exact hgj.2 hgi.2
  have hcov : (⋃ i, S i) = Set.univ := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hdvd : orderOf g ∣ 2 * p ^ m := Group.orderOf_multiplicative_zmod_dvd g
    obtain ⟨d₁, d₂, hd₁, hd₂, heq⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hd₂
    rcases (Nat.dvd_prime Nat.prime_two).mp hd₁ with hd₁_eq | hd₁_eq
    · rcases k with _ | _ | k
      · exact ⟨0, Group.mem_primeCoprimeDomSet_iff.mpr
          (Or.inl (by rw [heq, hd₁_eq, hk]; norm_num))⟩
      · exact ⟨0, Group.mem_primeCoprimeDomSet_iff.mpr
          (Or.inr (by rw [heq, hd₁_eq, one_mul, hk, pow_one]; exact hp))⟩
      · refine ⟨2, ⟨⟨p ^ k, by rw [heq, hd₁_eq, one_mul, hk]; ring⟩, ?_⟩⟩
        rw [heq, hd₁_eq, one_mul, hk]
        exact (hp_odd.pow).not_two_dvd_nat
    · rcases k with _ | _ | k
      · exact ⟨0, Group.mem_primeCoprimeDomSet_iff.mpr
          (Or.inr (by rw [heq, hd₁_eq, hk, pow_zero, mul_one]; exact Nat.prime_two))⟩
      · exact ⟨1, by change orderOf g = 2 * p; rw [heq, hd₁_eq, hk, pow_one]⟩
      · refine ⟨3, ⟨⟨2 * p ^ k, by rw [heq, hd₁_eq, hk]; ring⟩,
          ⟨p ^ (k + 2), by rw [heq, hd₁_eq, hk]⟩⟩⟩
  let z : G := Multiplicative.ofAdd ((p ^ m : ℕ) : ZMod (2 * p ^ m))
  have hz_ord : orderOf z = 2 := by
    rw [Group.orderOf_multiplicative_ofAdd_zmod, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by have : 0 < p ^ m := pow_pos hp.pos m; omega : p ^ m < 2 * p ^ m),
      Nat.gcd_eq_right (dvd_mul_left (p ^ m) 2),
      Nat.mul_div_cancel (2 : ℕ) (pow_pos hp.pos m)]
  have hz_sq : z ^ 2 = 1 :=
    (congrArg (z ^ ·) hz_ord.symm).trans (pow_orderOf_eq_one z)
  have hz_unique : ∀ w : G, orderOf w = 2 → w = z := by
    intro w hw
    have hcard2 : ({u : G | orderOf u = 2}).ncard = 1 := by
      rw [Group.ncard_orderSlice_multiplicative_zmod two_pos ⟨p ^ m, rfl⟩, Nat.totient_two]
    have hsub : ({w, z} : Set G) ⊆ {u : G | orderOf u = 2} := by
      rintro u (rfl | rfl) <;> assumption
    by_contra hwz
    have hle := Set.ncard_le_ncard hsub ({u : G | orderOf u = 2}).toFinite
    rw [Set.ncard_pair hwz, hcard2] at hle
    omega
  have hbij23 : Set.BijOn (fun u : G ↦ z * u) (S 2) (S 3) := by
    refine ⟨fun u hu ↦ ?_, fun u₁ _ u₂ _ heq ↦ mul_left_cancel heq, fun v hv ↦ ?_⟩
    · have hcop_zu : (orderOf z).Coprime (orderOf u) := by
        rw [hz_ord]
        exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by
          by_contra h
          exact hu.2 ⟨orderOf u / 2, by omega⟩))
      have hord_zu : orderOf (z * u) = 2 * orderOf u := by
        rw [(Commute.all z u).orderOf_mul_eq_mul_orderOf_of_coprime hcop_zu, hz_ord]
      refine ⟨?_, ?_⟩
      · change p ^ 2 ∣ orderOf (z * u)
        rw [hord_zu]
        exact dvd_mul_of_dvd_right hu.1 2
      · change 2 ∣ orderOf (z * u)
        rw [hord_zu]
        exact dvd_mul_right 2 _
    · obtain ⟨d', hd'⟩ := hv.2
      have hd'_dvd : d' ∣ p ^ m := by
        have h := Group.orderOf_multiplicative_zmod_dvd v
        rw [hd'] at h
        exact (Nat.mul_dvd_mul_iff_left two_pos).mp h
      have hd'_odd : Odd d' := Odd.of_dvd_nat (hp_odd.pow) hd'_dvd
      have hp2_d' : p ^ 2 ∣ d' := by
        have hp2_2d' : p ^ 2 ∣ 2 * d' := hd' ▸ hv.1
        have hcop_p2 : (p ^ 2).Coprime 2 :=
          (hp_odd.coprime_two_right).pow_left 2
        exact hcop_p2.dvd_of_dvd_mul_left hp2_2d'
      have hord_vd' : orderOf (v ^ d') = 2 := by
        rw [orderOf_pow, hd', Nat.gcd_eq_right (dvd_mul_left d' 2),
          Nat.mul_div_cancel (2 : ℕ) (Nat.pos_of_dvd_of_pos hd'_dvd (pow_pos hp.pos m))]
      have hvd'_eq_z : v ^ d' = z := hz_unique (v ^ d') hord_vd'
      have hz_d' : z ^ d' = z := by
        obtain ⟨k, rfl⟩ := hd'_odd
        rw [pow_add, pow_mul, hz_sq, one_pow, one_mul, pow_one]
      have hzu_pow : (z * v) ^ d' = 1 := by
        rw [mul_pow, hz_d', hvd'_eq_z, ← sq, hz_sq]
      have hord_dvd_d' : orderOf (z * v) ∣ d' := orderOf_dvd_of_pow_eq_one hzu_pow
      have hnot2 : ¬ 2 ∣ orderOf (z * v) := fun h2 ↦
        hd'_odd.not_two_dvd_nat (h2.trans hord_dvd_d')
      have hcop_zzv : (orderOf z).Coprime (orderOf (z * v)) := by
        rw [hz_ord]
        exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by
          by_contra h
          exact hnot2 ⟨orderOf (z * v) / 2, by omega⟩))
      have hord_zzv : orderOf (z * (z * v)) = 2 * orderOf (z * v) := by
        rw [(Commute.all z (z * v)).orderOf_mul_eq_mul_orderOf_of_coprime hcop_zzv, hz_ord]
      have hzzv : z * (z * v) = v := by
        rw [← mul_assoc, ← sq, hz_sq, one_mul]
      rw [hzzv, hd'] at hord_zzv
      have hord_zv : orderOf (z * v) = d' := (Nat.mul_left_cancel two_pos hord_zzv).symm
      refine ⟨z * v, ⟨hord_zv ▸ hp2_d', hnot2⟩, hzzv⟩
  have hcard23 : (S 2).ncard = (S 3).ncard := hbij23.ncard_eq
  let ns0 : Fin 4 → ℕ := ![p + 1, p - 1, p ^ m - p, p ^ m - p]
  have hcard0 : (S 0).ncard = p + 1 := by
    change (Group.primeCoprimeDomSet G).ncard = p + 1
    rw [Group.ncard_primeCoprimeDomSet_multiplicative_zmod,
      ncard_sum_domSet_two_mul_prime_pow hp hp_odd (by omega)]
  have hcard1 : (S 1).ncard = p - 1 := by
    change {g : G | orderOf g = 2 * p}.ncard = p - 1
    have hp_dvd_pm : p ∣ p ^ m := dvd_pow_self p (by omega)
    rw [Group.ncard_orderSlice_multiplicative_zmod (mul_pos two_pos hp.pos)
        (Nat.mul_dvd_mul_left 2 hp_dvd_pm),
      Nat.totient_two_mul_of_odd hp_odd, Nat.totient_prime hp]
  have hcard2_and_3 : (S 2).ncard = p ^ m - p ∧ (S 3).ncard = p ^ m - p := by
    have hunion : S 2 ∪ S 3 = (S 0 ∪ S 1)ᶜ := by
      ext g
      have hmem := hcov ▸ Set.mem_univ g
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_compl_iff, not_or] at hmem ⊢
      constructor
      · rintro (hg2 | hg3)
        · exact ⟨fun hg0 ↦ Set.disjoint_left.mp (hdisj (by decide : (2 : Fin 4) ≠ 0)) hg2 hg0,
            fun hg1 ↦ Set.disjoint_left.mp (hdisj (by decide : (2 : Fin 4) ≠ 1)) hg2 hg1⟩
        · exact ⟨fun hg0 ↦ Set.disjoint_left.mp (hdisj (by decide : (3 : Fin 4) ≠ 0)) hg3 hg0,
            fun hg1 ↦ Set.disjoint_left.mp (hdisj (by decide : (3 : Fin 4) ≠ 1)) hg3 hg1⟩
      · rintro ⟨hn0, hn1⟩
        rcases hmem with ⟨i, hi⟩
        fin_cases i
        · exact absurd hi hn0
        · exact absurd hi hn1
        · exact Or.inl hi
        · exact Or.inr hi
    have hG_card : Nat.card G = 2 * p ^ m := by
      rw [Nat.card_congr (Multiplicative.toAdd : G ≃ ZMod (2 * p ^ m)), Nat.card_zmod]
    have hsum : (S 2).ncard + (S 3).ncard = 2 * p ^ m - 2 * p := by
      rw [← Set.ncard_union_eq (hdisj (by decide : (2 : Fin 4) ≠ 3)), hunion,
        Set.ncard_compl, hG_card, Set.ncard_union_eq (hdisj (by decide : (0 : Fin 4) ≠ 1)),
        hcard0, hcard1]
      omega
    rw [← hcard23] at hsum
    omega
  have hcard : ∀ i, (S i).ncard = ns0 i := by
    intro i
    fin_cases i
    · exact hcard0
    · exact hcard1
    · exact hcard2_and_3.1
    · exact hcard2_and_3.2
  let H0 : SimpleGraph (Fin 4) := dicyclicPrimePowBaseGraph.comap Fin.castSucc
  have hH0_adj : ∀ i j : Fin 4, H0.Adj i j ↔
      i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i ≠ 3 ∧ j ≠ 3)) := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hind : ∀ i ≠ 0, (Group.primeCoprimeGraph G).IsIndepSet (S i) := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact Group.isIndepSet_primeCoprimeGraph_orderSlice
        (not_one_or_prime_of_dvd (by omega) (Nat.not_prime_mul (by decide) hp.ne_one) dvd_rfl)
    · exact isIndepSet_primeCoprimeGraph_of_dvd hp2_gt hp2_not_prime fun _ h ↦ h.1
    · exact isIndepSet_primeCoprimeGraph_of_dvd hp2_gt hp2_not_prime fun _ h ↦ h.1
  have h12_gcd : ∀ u ∈ S 1, ∀ v ∈ S 2, Nat.gcd (orderOf u) (orderOf v) = p := by
    intro u hu v hv
    change orderOf u = 2 * p at hu
    have hp_v : p ∣ orderOf v := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hv.1
    have hgcd_dvd : Nat.gcd (orderOf u) (orderOf v) ∣ p := by
      have hdvd_2p : Nat.gcd (orderOf u) (orderOf v) ∣ 2 * p :=
        hu ▸ Nat.gcd_dvd_left (orderOf u) (orderOf v)
      have hnot2 : ¬ 2 ∣ Nat.gcd (orderOf u) (orderOf v) := fun h2 ↦
        hv.2 (h2.trans (Nat.gcd_dvd_right (orderOf u) (orderOf v)))
      obtain ⟨d₁, d₂, hd₁, hd₂, heq⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd_2p
      rcases (Nat.dvd_prime Nat.prime_two).mp hd₁ with rfl | rfl
      · simpa [heq] using hd₂
      · exact absurd (heq ▸ dvd_mul_right 2 d₂) hnot2
    exact Nat.dvd_antisymm hgcd_dvd (Nat.dvd_gcd (hu ▸ dvd_mul_left p 2) hp_v)
  have h13_dvd : ∀ u ∈ S 1, ∀ v ∈ S 3, 2 * p ∣ Nat.gcd (orderOf u) (orderOf v) := by
    intro u hu v hv
    change orderOf u = 2 * p at hu
    have hp_v : p ∣ orderOf v := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hv.1
    have h2p_v : 2 * p ∣ orderOf v :=
      hp_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd hv.2 hp_v
    exact Nat.dvd_gcd (hu ▸ dvd_rfl) h2p_v
  have hadj : ∀ ⦃i j : Fin 4⦄, i ≠ 0 → j ≠ 0 → i ≠ j →
      ∀ ⦃u⦄, u ∈ S i → ∀ ⦃v⦄, v ∈ S j →
        ((Group.primeCoprimeGraph G).Adj u v ↔ H0.Adj i j) := by
    intro i j hi hj hij u hu v hv
    have huv : u ≠ v := fun h ↦ Set.disjoint_left.mp (hdisj hij) hu (h ▸ hv)
    fin_cases i <;> fin_cases j <;>
      (try exact absurd rfl hi) <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hij)
    · exact iff_of_true (adj_primeCoprimeGraph_of_gcd_eq huv (h12_gcd u hu v hv) (Or.inr hp))
        ((hH0_adj 1 2).mpr (by decide))
    · have hu' : orderOf u = 2 * p := hu
      have hv' : p ^ 2 ∣ orderOf v ∧ 2 ∣ orderOf v := hv
      have hdvd := h13_dvd u hu' v hv'
      exact iff_of_false
        (not_adj_primeCoprimeGraph_of_dvd (by omega) (Nat.not_prime_mul (by decide) hp.ne_one)
          (Nat.dvd_trans hdvd (Nat.gcd_dvd_left _ _))
          (Nat.dvd_trans hdvd (Nat.gcd_dvd_right _ _)))
        (by rw [hH0_adj]; decide)
    · exact iff_of_true
        (adj_primeCoprimeGraph_of_gcd_eq huv (Nat.gcd_comm _ _ ▸ h12_gcd v hv u hu) (Or.inr hp))
        ((hH0_adj 2 1).mpr (by decide))
    · have hu' : p ^ 2 ∣ orderOf u ∧ ¬ 2 ∣ orderOf u := hu
      have hv' : p ^ 2 ∣ orderOf v ∧ 2 ∣ orderOf v := hv
      exact iff_of_false (not_adj_primeCoprimeGraph_of_dvd hp2_gt hp2_not_prime hu'.1 hv'.1)
        (by rw [hH0_adj]; decide)
    · have hu' : p ^ 2 ∣ orderOf u ∧ 2 ∣ orderOf u := hu
      have hv' : orderOf v = 2 * p := hv
      have hdvd := h13_dvd v hv' u hu'
      exact iff_of_false
        (not_adj_primeCoprimeGraph_of_dvd (by omega) (Nat.not_prime_mul (by decide) hp.ne_one)
          (Nat.dvd_trans hdvd (Nat.gcd_dvd_right _ _))
          (Nat.dvd_trans hdvd (Nat.gcd_dvd_left _ _)))
        (by rw [hH0_adj]; decide)
    · have hu' : p ^ 2 ∣ orderOf u ∧ 2 ∣ orderOf u := hu
      have hv' : p ^ 2 ∣ orderOf v ∧ ¬ 2 ∣ orderOf v := hv
      exact iff_of_false (not_adj_primeCoprimeGraph_of_dvd hp2_gt hp2_not_prime hu'.1 hv'.1)
        (by rw [hH0_adj]; decide)
  have hcyc : Group.primeCoprimeGraph G ≃g
      H0.subst (fun i : Fin 4 ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns0 i)))
        else (⊥ : SimpleGraph (Fin (ns0 i)))) :=
    substIsoOfDomIndepPartition H0 (fun j hj ↦ (hH0_adj 0 j).mpr ⟨hj, Or.inl rfl⟩)
      ns0 S rfl hdisj hcov hcard hind hadj
  exact ⟨joinOddSubstTopZeroBotIso (hp_odd.pow) H0 dicyclicPrimePowBaseGraph
    (fun i j ↦ Iff.rfl)
    (fun j hj ↦ dicyclicPrimePowBaseGraph_adj.mpr ⟨hj, Or.inr (Or.inr (Or.inl rfl))⟩)
    (fun i ↦ by fin_cases i <;> rfl) rfl hcyc⟩

/-- For an odd prime `p` and `2 ≤ m`, the prime coprime graph of `QuaternionGroup (p ^ m)` is a
`(4, 1)`-graph. -/
theorem isKLGraph_primeCoprimeGraph_odd_prime_pow {p m : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hm : 2 ≤ m) :
    (Group.primeCoprimeGraph (QuaternionGroup (p ^ m))).IsKLGraph 4 1 := by
  obtain ⟨e⟩ := primeCoprimeGraph_odd_prime_pow_iso hp hp_odd hm
  have hp3 := three_le_of_prime_odd hp hp_odd
  have hpm_gt : p < p ^ m := by
    calc p = p ^ 1 := (pow_one p).symm
      _ < p ^ m := Nat.pow_lt_pow_right hp.one_lt (by omega)
  refine (SimpleGraph.Iso.isKLGraph_iff e).mpr
    (SimpleGraph.isKLGraph_subst_top_zero_bot _ fun i ↦ ?_)
  fin_cases i <;> dsimp
  · omega
  · omega
  · omega
  · omega
  · exact mul_pos two_pos (pow_pos hp.pos m)

end QuaternionGroup

end Papers.arxiv_2507_15993
