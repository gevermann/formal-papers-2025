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
# `(k, 1)`-Partitions of Prime Coprime Graphs of Prime-Order, Semiprime, Cyclic, and Dihedral Groups

This module formalizes Section 3 (opening, Subsection 3.1 *Cyclic Groups*, and Subsection 3.2
*Dihedral Groups*, together with Figures 1–3) of Ravi Ranjan and Shubh N. Singh, *"On prime coprime
graphs of certain finite groups"*, `arXiv:2507.15993v1`, establishing `H`-substitution and
complete-join structural isomorphisms, `(k, 1)`-partition memberships, and split-graph properties
for `Group.primeCoprimeGraph G` across prime-order groups, groups of order `p * q`, cyclic groups
`Multiplicative (ZMod n)` for $n \in \{p^m, p q^m, p^\ell q^m, p q r\}$, and dihedral groups
`DihedralGroup n` for $n \in \{p, p q, p^m, p q^m, p^\ell q^m, p q r\}$ (with distinct primes
$p, q, r$ and $\ell, m \ge 2$).

## Main declarations

- **Prime-order and semiprime groups**:
  - `isKLGraph_primeCoprimeGraph_of_prime_card`,
    `isEPOGroup_of_card_mul_primes_of_not_isCyclic`,
    `primeCoprimeGraph_card_mul_primes_cyclic_iso`,
    `isKLGraph_primeCoprimeGraph_card_mul_primes_cyclic`,
    `isSplit_primeCoprimeGraph_card_mul_primes_cyclic`,
    `primeCoprimeGraph_card_mul_primes_noncyclic_iso`,
    `isKLGraph_primeCoprimeGraph_card_mul_primes_noncyclic`,
    `primeCoprimeGraph_card_mul_primes_iso`, `isKLGraph_primeCoprimeGraph_card_mul_primes`.
- **Base graphs for cyclic and dihedral `H`-substitutions**:
  - `cyclicPrimePrimePowBaseGraph`, `cyclicPrimePrimePowBaseGraph_def`,
    `cyclicPrimePrimePowBaseGraph_adj`, `instDecidableRelCyclicPrimePrimePowBaseGraphAdj`.
  - `cyclicPrimePowPrimePowBaseGraph`, `cyclicPrimePowPrimePowBaseGraph_def`,
    `cyclicPrimePowPrimePowBaseGraph_adj`, `instDecidableRelCyclicPrimePowPrimePowBaseGraphAdj`.
  - `cyclicThreePrimesBaseGraph`, `cyclicThreePrimesBaseGraph_def`,
    `cyclicThreePrimesBaseGraph_adj`, `instDecidableRelCyclicThreePrimesBaseGraphAdj`.
- **Cyclic groups `Multiplicative (ZMod n)`**:
  - `primeCoprimeGraph_cyclic_prime_pow_iso`, `isKLGraph_primeCoprimeGraph_cyclic_prime_pow`,
    `isSplit_primeCoprimeGraph_cyclic_prime_pow`,
    `primeCoprimeGraph_cyclic_prime_mul_prime_pow_iso`,
    `isKLGraph_primeCoprimeGraph_cyclic_prime_mul_prime_pow`,
    `primeCoprimeGraph_cyclic_prime_pow_mul_prime_pow_iso`,
    `isKLGraph_primeCoprimeGraph_cyclic_prime_pow_mul_prime_pow`,
    `primeCoprimeGraph_cyclic_three_primes_iso`,
    `isKLGraph_primeCoprimeGraph_cyclic_three_primes`.
- **Dihedral groups `DihedralGroup n`**:
  - `dihedral_primeCoprimeGraph_prime_iso`, `dihedral_isKLGraph_primeCoprimeGraph_prime`,
    `dihedral_primeCoprimeGraph_mul_primes_iso`,
    `dihedral_isKLGraph_primeCoprimeGraph_mul_primes`,
    `dihedral_isSplit_primeCoprimeGraph_mul_primes`,
    `dihedral_primeCoprimeGraph_prime_pow_iso`,
    `dihedral_isKLGraph_primeCoprimeGraph_prime_pow`,
    `dihedral_isSplit_primeCoprimeGraph_prime_pow`,
    `dihedral_primeCoprimeGraph_prime_mul_prime_pow_iso`,
    `dihedral_isKLGraph_primeCoprimeGraph_prime_mul_prime_pow`,
    `dihedral_primeCoprimeGraph_prime_pow_mul_prime_pow_iso`,
    `dihedral_isKLGraph_primeCoprimeGraph_prime_pow_mul_prime_pow`,
    `dihedral_primeCoprimeGraph_three_primes_iso`,
    `dihedral_isKLGraph_primeCoprimeGraph_three_primes`.

## Source correspondence

Corresponds to `arxiv-version-21july2025.tex` (`arXiv:2507.15993v1`),
Section 3 (lines 259–573):
- Prime-order remark (line 284): `isKLGraph_primeCoprimeGraph_of_prime_card`.
- `\label{pr_group-of-2-distnct-prime}` (lines 292–307):
  `isEPOGroup_of_card_mul_primes_of_not_isCyclic`,
  `primeCoprimeGraph_card_mul_primes_cyclic_iso`,
  `isKLGraph_primeCoprimeGraph_card_mul_primes_cyclic`,
  `isSplit_primeCoprimeGraph_card_mul_primes_cyclic`,
  `primeCoprimeGraph_card_mul_primes_noncyclic_iso`,
  `isKLGraph_primeCoprimeGraph_card_mul_primes_noncyclic`,
  `primeCoprimeGraph_card_mul_primes_iso`, `isKLGraph_primeCoprimeGraph_card_mul_primes`.
- Subsection 3.1 (`Cyclic Groups`, lines 312–465):
  - `\label{pr_H-join-cyclic-pm}`: `primeCoprimeGraph_cyclic_prime_pow_iso`,
    `isKLGraph_primeCoprimeGraph_cyclic_prime_pow`, `isSplit_primeCoprimeGraph_cyclic_prime_pow`.
  - `\label{pr_H-join-cyclic-pqm}`, `\label{graph-H-of-cyclic-pqm}`:
    `cyclicPrimePrimePowBaseGraph`, `primeCoprimeGraph_cyclic_prime_mul_prime_pow_iso`,
    `isKLGraph_primeCoprimeGraph_cyclic_prime_mul_prime_pow`.
  - `\label{pr_H-join-cyclic-pmqn}`, `\label{graph-H-of-cyclic-pmqn}`:
    `cyclicPrimePowPrimePowBaseGraph`, `primeCoprimeGraph_cyclic_prime_pow_mul_prime_pow_iso`,
    `isKLGraph_primeCoprimeGraph_cyclic_prime_pow_mul_prime_pow`.
  - `\label{pr_H-join-cyclic-pqr}`, `\label{graph-H-of-cyclic-pqr}`:
    `cyclicThreePrimesBaseGraph`, `primeCoprimeGraph_cyclic_three_primes_iso`,
    `isKLGraph_primeCoprimeGraph_cyclic_three_primes`.
- Subsection 3.2 (`Dihedral Groups`, lines 469–573):
  - `D_p`: `dihedral_primeCoprimeGraph_prime_iso`, `dihedral_isKLGraph_primeCoprimeGraph_prime`.
  - `D_{pq}`: `dihedral_primeCoprimeGraph_mul_primes_iso`,
    `dihedral_isKLGraph_primeCoprimeGraph_mul_primes`,
    `dihedral_isSplit_primeCoprimeGraph_mul_primes`.
  - `D_{p^m}`: `dihedral_primeCoprimeGraph_prime_pow_iso`,
    `dihedral_isKLGraph_primeCoprimeGraph_prime_pow`,
    `dihedral_isSplit_primeCoprimeGraph_prime_pow`.
  - `D_{pq^m}`: `dihedral_primeCoprimeGraph_prime_mul_prime_pow_iso`,
    `dihedral_isKLGraph_primeCoprimeGraph_prime_mul_prime_pow`.
  - `D_{p^\ell q^m}`: `dihedral_primeCoprimeGraph_prime_pow_mul_prime_pow_iso`,
    `dihedral_isKLGraph_primeCoprimeGraph_prime_pow_mul_prime_pow`.
  - `D_{pqr}`: `dihedral_primeCoprimeGraph_three_primes_iso`,
    `dihedral_isKLGraph_primeCoprimeGraph_three_primes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_15993

open Papers.arxiv_2507_15993.Group _root_.DihedralGroup _root_.SimpleGraph
open Papers.arxiv_2507_15993.Group Papers.arxiv_2507_15993.DihedralGroup
  Papers.arxiv_2507_15993.SimpleGraph

/-! ### 1. Base Graphs for Cyclic and Dihedral `H`-Substitutions -/

/-- Four-vertex base graph `H` on `Fin 4` for the `H`-substitution decompositions of
`Multiplicative (ZMod (p * q ^ m))` and `DihedralGroup (p * q ^ m)`, with 0-indexed edges
`{0, 1}`, `{0, 2}`, `{0, 3}`, and `{1, 2}`. -/
def cyclicPrimePrimePowBaseGraph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `cyclicPrimePrimePowBaseGraph`. -/
theorem cyclicPrimePrimePowBaseGraph_def :
    cyclicPrimePrimePowBaseGraph =
      { Adj := fun i j : Fin 4 ↦ i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

/-- Adjacency characterization of `cyclicPrimePrimePowBaseGraph`. -/
@[simp, grind =]
theorem cyclicPrimePrimePowBaseGraph_adj {i j : Fin 4} :
    cyclicPrimePrimePowBaseGraph.Adj i j ↔
      i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) := by
  rfl

/-- Decidable adjacency instance for `cyclicPrimePrimePowBaseGraph`. -/
instance instDecidableRelCyclicPrimePrimePowBaseGraphAdj :
    DecidableRel cyclicPrimePrimePowBaseGraph.Adj := fun _ _ ↦
  decidable_of_iff' _ cyclicPrimePrimePowBaseGraph_adj

/-- Seven-vertex base graph `H` on `Fin 7` for the `H`-substitution decompositions of
`Multiplicative (ZMod (p ^ ℓ * q ^ m))` and `DihedralGroup (p ^ ℓ * q ^ m)`, in which vertex `0`
is universal and the remaining 0-indexed edges are `{1, 2}`, `{1, 3}`, `{1, 5}`, `{2, 3}`, and
`{2, 4}`. -/
def cyclicPrimePowPrimePowBaseGraph : SimpleGraph (Fin 7) where
  Adj i j := i ≠ j ∧
    (i = 0 ∨ j = 0 ∨
      (i = 1 ∧ (j = 2 ∨ j = 3 ∨ j = 5)) ∨ (j = 1 ∧ (i = 2 ∨ i = 3 ∨ i = 5)) ∨
      (i = 2 ∧ (j = 3 ∨ j = 4)) ∨ (j = 2 ∧ (i = 3 ∨ i = 4)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `cyclicPrimePowPrimePowBaseGraph`. -/
theorem cyclicPrimePowPrimePowBaseGraph_def :
    cyclicPrimePowPrimePowBaseGraph =
      { Adj := fun i j : Fin 7 ↦ i ≠ j ∧
          (i = 0 ∨ j = 0 ∨
            (i = 1 ∧ (j = 2 ∨ j = 3 ∨ j = 5)) ∨ (j = 1 ∧ (i = 2 ∨ i = 3 ∨ i = 5)) ∨
            (i = 2 ∧ (j = 3 ∨ j = 4)) ∨ (j = 2 ∧ (i = 3 ∨ i = 4)))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

/-- Adjacency characterization of `cyclicPrimePowPrimePowBaseGraph`. -/
@[simp, grind =]
theorem cyclicPrimePowPrimePowBaseGraph_adj {i j : Fin 7} :
    cyclicPrimePowPrimePowBaseGraph.Adj i j ↔
      i ≠ j ∧
        (i = 0 ∨ j = 0 ∨
          (i = 1 ∧ (j = 2 ∨ j = 3 ∨ j = 5)) ∨ (j = 1 ∧ (i = 2 ∨ i = 3 ∨ i = 5)) ∨
          (i = 2 ∧ (j = 3 ∨ j = 4)) ∨ (j = 2 ∧ (i = 3 ∨ i = 4))) := by
  rfl

/-- Decidable adjacency instance for `cyclicPrimePowPrimePowBaseGraph`. -/
instance instDecidableRelCyclicPrimePowPrimePowBaseGraphAdj :
    DecidableRel cyclicPrimePowPrimePowBaseGraph.Adj := fun _ _ ↦
  decidable_of_iff' _ cyclicPrimePowPrimePowBaseGraph_adj

/-- Five-vertex base graph `H` on `Fin 5` for the `H`-substitution decompositions of
`Multiplicative (ZMod (p * q * r))` and `DihedralGroup (p * q * r)`, in which `{0, 1, 2, 3}`
induces `K₄` and vertex `4` is pendant to `0`. -/
def cyclicThreePrimesBaseGraph : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i ≠ 4 ∧ j ≠ 4))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `cyclicThreePrimesBaseGraph`. -/
theorem cyclicThreePrimesBaseGraph_def :
    cyclicThreePrimesBaseGraph =
      { Adj := fun i j : Fin 5 ↦ i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i ≠ 4 ∧ j ≠ 4))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

/-- Adjacency characterization of `cyclicThreePrimesBaseGraph`. -/
@[simp, grind =]
theorem cyclicThreePrimesBaseGraph_adj {i j : Fin 5} :
    cyclicThreePrimesBaseGraph.Adj i j ↔ i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i ≠ 4 ∧ j ≠ 4)) := by
  rfl

/-- Decidable adjacency instance for `cyclicThreePrimesBaseGraph`. -/
instance instDecidableRelCyclicThreePrimesBaseGraphAdj :
    DecidableRel cyclicThreePrimesBaseGraph.Adj := fun _ _ ↦
  decidable_of_iff' _ cyclicThreePrimesBaseGraph_adj

/-! ### 2. Private Number-Theoretic, Partition-Recognition, and Join Helpers -/

private lemma not_one_or_prime_of_dvd {a d : ℕ} (ha1 : 1 < a) (ha : ¬ a.Prime) (hd : a ∣ d) :
    ¬ (d = 1 ∨ d.Prime) := by
  rintro (rfl | hdp)
  · exact absurd (Nat.le_of_dvd Nat.one_pos hd) (by omega)
  · rcases (Nat.dvd_prime hdp).mp hd with rfl | rfl
    · exact absurd ha1 (by omega)
    · exact ha hdp

private lemma not_prime_of_prime_pow {p j : ℕ} (hp : p.Prime) (hj : 2 ≤ j) : ¬ (p ^ j).Prime := by
  have hpow : p ^ j = p * p ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hle : p ≤ p ^ (j - 1) := by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ j - 1)
  rw [hpow]
  exact Nat.not_prime_mul hp.ne_one (lt_of_lt_of_le hp.one_lt hle).ne'

private lemma one_lt_prime_pow {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) : 1 < p ^ j :=
  lt_of_lt_of_le hp.one_lt (by simpa using Nat.pow_le_pow_right hp.pos hj)

private lemma prime_lt_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) : p < p ^ m := by
  simpa using Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < m)

private lemma sub_pos_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) : 0 < p ^ m - p :=
  Nat.sub_pos_of_lt (prime_lt_prime_pow hp hm)

private lemma isIndepSet_primeCoprimeGraph_of_dvd {G : Type*} [Group G] {a : ℕ}
    (ha1 : 1 < a) (ha : ¬ a.Prime) {S : Set G} (hS : ∀ g ∈ S, a ∣ orderOf g) :
    (primeCoprimeGraph G).IsIndepSet S := fun u hu v hv _ hadj ↦
  not_one_or_prime_of_dvd ha1 ha (Nat.dvd_gcd (hS u hu) (hS v hv))
    (primeCoprimeGraph_adj.mp hadj).2

private lemma not_adj_primeCoprimeGraph_of_dvd {G : Type*} [Group G] {a : ℕ}
    (ha1 : 1 < a) (ha : ¬ a.Prime) {u v : G} (hu : a ∣ orderOf u) (hv : a ∣ orderOf v) :
    ¬ (primeCoprimeGraph G).Adj u v := fun hadj ↦
  not_one_or_prime_of_dvd ha1 ha (Nat.dvd_gcd hu hv) (primeCoprimeGraph_adj.mp hadj).2

private lemma adj_primeCoprimeGraph_of_gcd_eq {G : Type*} [Group G] {u v : G}
    (huv : u ≠ v) {d : ℕ} (hgcd : Nat.gcd (orderOf u) (orderOf v) = d) (hd : d = 1 ∨ d.Prime) :
    (primeCoprimeGraph G).Adj u v :=
  primeCoprimeGraph_adj.mpr ⟨huv, hgcd ▸ hd⟩

private lemma not_mem_primeCoprimeDomSet_of_dvd {G : Type*} [Group G] {a : ℕ}
    (ha1 : 1 < a) (ha : ¬ a.Prime) {g : G} (hg : a ∣ orderOf g) :
    g ∉ primeCoprimeDomSet G :=
  mem_primeCoprimeDomSet_iff.not.mpr (not_one_or_prime_of_dvd ha1 ha hg)

private noncomputable def induceIsoTopOfIsClique {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} {k : ℕ} (hcli : G.IsClique S) (hcard : S.ncard = k) :
    G.induce S ≃g (⊤ : SimpleGraph (Fin k)) := by
  have htop : G.induce S = ⊤ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
    exact ⟨fun hadj ↦ hadj.ne, fun hne ↦ hcli hu hv hne⟩
  rw [htop]
  exact SimpleGraph.Iso.completeGraph
    (Finite.equivFinOfCardEq (by simpa [Set.ncard_eq_toFinset_card'] using hcard))

private noncomputable def induceIsoBotOfIsIndep {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} {k : ℕ} (hind : G.IsIndepSet S) (hcard : S.ncard = k) :
    G.induce S ≃g (⊥ : SimpleGraph (Fin k)) := by
  have hbot : G.induce S = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
    exact fun hadj ↦ hind hu hv hadj.ne hadj
  rw [hbot]
  exact ⟨Finite.equivFinOfCardEq (by simpa [Set.ncard_eq_toFinset_card'] using hcard), by simp⟩

private noncomputable def joinTopBotIsoOfDomIndep {G : Type*} [Group G] [Finite G]
    {a b : ℕ} (hdom : (primeCoprimeDomSet G).ncard = a)
    (hnon : (primeCoprimeNonDomSet G).ncard = b)
    (hind : (primeCoprimeGraph G).IsIndepSet (primeCoprimeNonDomSet G)) :
    primeCoprimeGraph G ≃g (⊤ : SimpleGraph (Fin a)).join (⊥ : SimpleGraph (Fin b)) :=
  joinIsoOfPartition (primeCoprimeGraph G) ⊤ ⊥ (primeCoprimeDomSet G) (primeCoprimeNonDomSet G)
    (by rw [primeCoprimeNonDomSet_def]; exact disjoint_compl_right)
    (by rw [primeCoprimeNonDomSet_def]; exact Set.union_compl_self _)
    (induceIsoTopOfIsClique (isClique_primeCoprimeGraph_primeCoprimeDomSet G) hdom)
    (induceIsoBotOfIsIndep hind hnon)
    (isCompleteBetween_primeCoprimeDomSet G)

private noncomputable def substIsoOfDomIndepPartition {G : Type*} [Group G] [Finite G]
    {r : ℕ} (H : SimpleGraph (Fin (r + 1))) (h0 : H.IsUniversal 0)
    (ns : Fin (r + 1) → ℕ) (S : Fin (r + 1) → Set G)
    (hS0 : S 0 = primeCoprimeDomSet G)
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hcov : (⋃ i, S i) = Set.univ)
    (hcard : ∀ i, (S i).ncard = ns i)
    (hind : ∀ i ≠ 0, (primeCoprimeGraph G).IsIndepSet (S i))
    (hadj : ∀ ⦃i j : Fin (r + 1)⦄, i ≠ 0 → j ≠ 0 → i < j →
      ∀ ⦃u⦄, u ∈ S i → ∀ ⦃v⦄, v ∈ S j → u ≠ v →
        ((primeCoprimeGraph G).Adj u v ↔ H.Adj i j)) :
    primeCoprimeGraph G ≃g H.subst (fun i : Fin (r + 1) ↦
      if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
      else (⊥ : SimpleGraph (Fin (ns i)))) := by
  refine substIsoOfPartition (primeCoprimeGraph G) H _ S hdisj hcov (fun i ↦ ?_)
    (fun i j hij u hu v hv ↦ ?_)
  · by_cases hi : i = 0
    · subst hi; rw [ite_eq_left rfl]
      exact induceIsoTopOfIsClique
        (hS0 ▸ isClique_primeCoprimeGraph_primeCoprimeDomSet G) (hcard 0)
    · rw [ite_eq_right hi]; exact induceIsoBotOfIsIndep (hind i hi) (hcard i)
  · by_cases hi : i = 0
    · subst hi
      have hne : u ≠ v := fun huv ↦ Set.disjoint_left.mp (hdisj hij) hu (huv ▸ hv)
      exact iff_of_true ((isUniversal_primeCoprimeGraph_iff u).mpr (hS0 ▸ hu) hne) (h0 hij)
    · by_cases hj : j = 0
      · subst hj
        have hne : v ≠ u := fun huv ↦ Set.disjoint_left.mp (hdisj hij.symm) hv (huv ▸ hu)
        exact iff_of_true ((isUniversal_primeCoprimeGraph_iff v).mpr (hS0 ▸ hv) hne).symm
          (h0 hij.symm).symm
      · rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hadj hi hj hlt hu hv (fun huv ↦ Set.disjoint_left.mp (hdisj hij) hu (huv ▸ hv))
        · rw [(primeCoprimeGraph G).adj_comm, H.adj_comm]
          exact hadj hj hi hgt hv hu
            (fun huv ↦ Set.disjoint_left.mp (hdisj hij.symm) hv (huv ▸ hu))

private lemma pairwise_disjoint_domSet_parts {G : Type*} [Group G] {r : ℕ}
    (S : Fin (r + 1) → Set G) (hS0 : S 0 = primeCoprimeDomSet G)
    (hnot : ∀ i ≠ 0, ∀ g ∈ S i, g ∉ primeCoprimeDomSet G)
    (hother : ∀ ⦃i j : Fin (r + 1)⦄, i ≠ 0 → j ≠ 0 → i ≠ j → Disjoint (S i) (S j)) :
    Pairwise (fun i j ↦ Disjoint (S i) (S j)) := by
  intro i j hij
  by_cases hi : i = 0
  · subst hi; exact Set.disjoint_left.mpr fun g hgi hgj ↦ hnot j hij.symm g hgj (hS0 ▸ hgi)
  · by_cases hj : j = 0
    · subst hj; exact Set.disjoint_left.mpr fun g hgi hgj ↦ hnot i hi g hgi (hS0 ▸ hgj)
    · exact hother hi hj hij

private lemma sum_totient_prime_pow_Icc {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) :
    ∑ j ∈ Finset.Icc 2 m, (p ^ j).totient = p ^ m - p := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.totient_prime_pow hp (by decide)]
    simp [Nat.mul_sub, sq]
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.totient_prime_pow hp (by omega)]
    have hle : p ≤ p ^ k := le_of_lt (prime_lt_prime_pow hp hk)
    have hstep : p ^ k * (p - 1) = p ^ (k + 1) - p ^ k := by
      rw [Nat.mul_sub, mul_one, ← pow_succ]
    have hpow : p ^ k ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.pos (Nat.le_succ k)
    rw [Nat.add_sub_cancel, hstep]
    omega

private lemma ncard_orderSlice_biUnion_Icc {n : ℕ} [NeZero n] (f : ℕ → ℕ)
    (a b : ℕ) (hf_inj : Set.InjOn f (Finset.Icc a b : Set ℕ))
    (hf_pos : ∀ j ∈ Finset.Icc a b, 0 < f j) (hf_dvd : ∀ j ∈ Finset.Icc a b, f j ∣ n) :
    {g : Multiplicative (ZMod n) | ∃ j ∈ Finset.Icc a b, orderOf g = f j}.ncard =
      ∑ j ∈ Finset.Icc a b, (f j).totient := by
  let _ := Fintype.ofFinite (Multiplicative (ZMod n))
  classical
  have hfin : {g : Multiplicative (ZMod n) | ∃ j ∈ Finset.Icc a b, orderOf g = f j}.toFinset =
      (Finset.Icc a b).biUnion (fun j ↦ {g : Multiplicative (ZMod n) | orderOf g = f j}.toFinset) :=
    by ext g; simp
  have hdisj : ((Finset.Icc a b : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j ↦ {g : Multiplicative (ZMod n) | orderOf g = f j}.toFinset) := by
    intro j₁ hj₁ j₂ hj₂ hne
    refine Finset.disjoint_left.mpr fun g hg₁ hg₂ ↦ hne (hf_inj hj₁ hj₂ ?_)
    rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hg₁ hg₂
    exact hg₁.symm.trans hg₂
  rw [Set.ncard_eq_toFinset_card', hfin, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← Set.ncard_eq_toFinset_card',
    ncard_orderSlice_multiplicative_zmod (hf_pos j hj) (hf_dvd j hj)]

private lemma ncard_orderSlice_prime_pow_Icc {n p m : ℕ} [NeZero n] (hp : p.Prime) (hm : 2 ≤ m)
    (hdvd : p ^ m ∣ n) :
    {g : Multiplicative (ZMod n) | ∃ j ∈ Finset.Icc 2 m, orderOf g = p ^ j}.ncard =
      p ^ m - p := by
  rw [ncard_orderSlice_biUnion_Icc (fun j ↦ p ^ j) 2 m
    (fun _ _ _ _ h ↦ Nat.pow_right_injective hp.two_le h)
    (fun j _ ↦ pow_pos hp.pos j)
    (fun j hj ↦ (Nat.pow_dvd_pow p (Finset.mem_Icc.mp hj).2).trans hdvd)]
  exact sum_totient_prime_pow_Icc hp hm

private lemma ncard_orderSlice_mul_prime_pow_Icc {n p q m : ℕ} [NeZero n] (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hm : 2 ≤ m) (hdvd : p * q ^ m ∣ n) :
    {g : Multiplicative (ZMod n) | ∃ j ∈ Finset.Icc 2 m, orderOf g = p * q ^ j}.ncard =
      (p - 1) * (q ^ m - q) := by
  have hcop : ∀ j, p.Coprime (q ^ j) := fun j ↦ ((Nat.coprime_primes hp hq).mpr hpq).pow_right j
  rw [ncard_orderSlice_biUnion_Icc (fun j ↦ p * q ^ j) 2 m
    (fun _ _ _ _ h ↦ Nat.pow_right_injective hq.two_le (Nat.mul_left_cancel hp.pos h))
    (fun j _ ↦ mul_pos hp.pos (pow_pos hq.pos j))
    (fun j hj ↦ (mul_dvd_mul_left p (Nat.pow_dvd_pow q (Finset.mem_Icc.mp hj).2)).trans hdvd)]
  calc
    ∑ j ∈ Finset.Icc 2 m, (p * q ^ j).totient
      = ∑ j ∈ Finset.Icc 2 m, (p - 1) * (q ^ j).totient :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Nat.totient_mul (hcop j), Nat.totient_prime hp]
    _ = (p - 1) * ∑ j ∈ Finset.Icc 2 m, (q ^ j).totient := (Finset.mul_sum _ _ _).symm
    _ = (p - 1) * (q ^ m - q) := by rw [sum_totient_prime_pow_Icc hq hm]

private lemma factorization_prime_pow_mul {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    (p ^ a * q ^ b).factorization p = a ∧ (p ^ a * q ^ b).factorization q = b := by
  rw [Nat.factorization_mul (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero),
    Finsupp.add_apply, Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow,
    Finsupp.single_eq_same, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hpq, Finsupp.single_eq_of_ne hpq.symm, add_zero, zero_add]
  exact ⟨rfl, rfl⟩

private lemma ncard_orderSlice_prime_pow_mul_prime_pow_Icc {n p q ℓ m : ℕ} [NeZero n]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m)
    (hdvd : p ^ ℓ * q ^ m ∣ n) :
    {g : Multiplicative (ZMod n) |
      ∃ j ∈ Finset.Icc 2 ℓ, ∃ k ∈ Finset.Icc 2 m, orderOf g = p ^ j * q ^ k}.ncard =
      (p ^ ℓ - p) * (q ^ m - q) := by
  let _ := Fintype.ofFinite (Multiplicative (ZMod n))
  classical
  have hcop : ∀ j k, (p ^ j).Coprime (q ^ k) :=
    fun j k ↦ ((Nat.coprime_primes hp hq).mpr hpq).pow j k
  let idx := Finset.Icc 2 ℓ ×ˢ Finset.Icc 2 m
  let T : Set (Multiplicative (ZMod n)) :=
    {g | ∃ j ∈ Finset.Icc 2 ℓ, ∃ k ∈ Finset.Icc 2 m, orderOf g = p ^ j * q ^ k}
  have hfin : T.toFinset = idx.biUnion
      (fun jk ↦ {g : Multiplicative (ZMod n) | orderOf g = p ^ jk.1 * q ^ jk.2}.toFinset) := by
    ext g; simp [T, idx]
  have hdisj : (idx : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun jk ↦ {g : Multiplicative (ZMod n) | orderOf g = p ^ jk.1 * q ^ jk.2}.toFinset) := by
    intro a _ b _ hne
    refine Finset.disjoint_left.mpr fun g hga hgb ↦ hne ?_
    rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hga hgb
    have heq : p ^ a.1 * q ^ a.2 = p ^ b.1 * q ^ b.2 := hga.symm.trans hgb
    have ha := factorization_prime_pow_mul (a := a.1) (b := a.2) hp hq hpq
    have hb := factorization_prime_pow_mul (a := b.1) (b := b.2) hp hq hpq
    exact Prod.ext (by rw [← ha.1, heq, hb.1]) (by rw [← ha.2, heq, hb.2])
  change T.ncard = (p ^ ℓ - p) * (q ^ m - q)
  rw [Set.ncard_eq_toFinset_card', hfin, Finset.card_biUnion hdisj]
  have hterm : ∀ jk ∈ idx,
      ({g : Multiplicative (ZMod n) | orderOf g = p ^ jk.1 * q ^ jk.2}.toFinset).card =
        (p ^ jk.1).totient * (q ^ jk.2).totient := by
    rintro ⟨j, k⟩ hjk
    have hj := (Finset.mem_product.mp hjk).1
    have hk := (Finset.mem_product.mp hjk).2
    rw [← Set.ncard_eq_toFinset_card',
      ncard_orderSlice_multiplicative_zmod (mul_pos (pow_pos hp.pos j) (pow_pos hq.pos k))
        ((mul_dvd_mul (Nat.pow_dvd_pow p (Finset.mem_Icc.mp hj).2)
          (Nat.pow_dvd_pow q (Finset.mem_Icc.mp hk).2)).trans hdvd),
      Nat.totient_mul (hcop j k)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum, sum_totient_prime_pow_Icc hp hℓ, sum_totient_prime_pow_Icc hq hm]

private lemma sum_domSet_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    1 + ∑ t ∈ (p * q).primeFactors, (t - 1) = p + q - 1 := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, Nat.Prime.primeFactors hp,
    Nat.Prime.primeFactors hq, Finset.sum_union (by simp [hpq]), Finset.sum_singleton,
    Finset.sum_singleton]
  have := hp.one_lt; have := hq.one_lt; omega

private lemma sum_domSet_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    1 + ∑ t ∈ (p ^ m).primeFactors, (t - 1) = p := by
  rw [Nat.primeFactors_prime_pow hm.ne' hp, Finset.sum_singleton]
  have := hp.one_lt; omega

private lemma sum_domSet_prime_mul_prime_pow {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hm : 0 < m) :
    1 + ∑ t ∈ (p * q ^ m).primeFactors, (t - 1) = p + q - 1 := by
  rw [Nat.primeFactors_mul hp.ne_zero (pow_ne_zero m hq.ne_zero), Nat.Prime.primeFactors hp,
    Nat.primeFactors_prime_pow hm.ne' hq, Finset.sum_union (by simp [hpq]),
    Finset.sum_singleton, Finset.sum_singleton]
  have := hp.one_lt; have := hq.one_lt; omega

private lemma sum_domSet_prime_pow_mul_prime_pow {p q ℓ m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hℓ : 0 < ℓ) (hm : 0 < m) :
    1 + ∑ t ∈ (p ^ ℓ * q ^ m).primeFactors, (t - 1) = p + q - 1 := by
  rw [Nat.primeFactors_mul (pow_ne_zero ℓ hp.ne_zero) (pow_ne_zero m hq.ne_zero),
    Nat.primeFactors_prime_pow hℓ.ne' hp, Nat.primeFactors_prime_pow hm.ne' hq,
    Finset.sum_union (by simp [hpq]), Finset.sum_singleton, Finset.sum_singleton]
  have := hp.one_lt; have := hq.one_lt; omega

private lemma sum_domSet_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) :
    1 + ∑ t ∈ (p * q * r).primeFactors, (t - 1) = p + q + r - 2 := by
  rw [Nat.primeFactors_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
    Nat.primeFactors_mul hp.ne_zero hq.ne_zero, Nat.Prime.primeFactors hp,
    Nat.Prime.primeFactors hq, Nat.Prime.primeFactors hr,
    Finset.sum_union (by simp [hpr.symm, hqr.symm]), Finset.sum_union (by simp [hpq]),
    Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
  have := hp.one_lt; have := hq.one_lt; have := hr.one_lt; omega

private lemma gcd_prime_pow_prime_pow_eq_one {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    Nat.gcd (p ^ a) (q ^ b) = 1 :=
  (((Nat.coprime_primes hp hq).mpr hpq).pow a b).gcd_eq_one

private lemma gcd_prime_pow_mul_prime_eq_prime {p q j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hj : 1 ≤ j) :
    Nat.gcd (p * q) (q ^ j) = q := by
  have hcop : p.Coprime (q ^ (j - 1)) := ((Nat.coprime_primes hp hq).mpr hpq).pow_right (j - 1)
  have hpow : q ^ j = q * q ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel hj]
  rw [hpow, mul_comm p q, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]

private lemma gcd_prime_pow_mul_prime_pow_eq {p q j k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hj : 1 ≤ j) :
    Nat.gcd (p ^ j) (p * q ^ k) = p := by
  have hcop : (p ^ (j - 1)).Coprime (q ^ k) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow (j - 1) k
  have hpow : p ^ j = p * p ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel hj]
  rw [hpow, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]

private def joinTopBotJoinTopIso {a b n a' : ℕ} (ha' : a' = n + a) :
    ((⊤ : SimpleGraph (Fin a)).join (⊥ : SimpleGraph (Fin b))).join (⊤ : SimpleGraph (Fin n)) ≃g
      (⊤ : SimpleGraph (Fin a')).join (⊥ : SimpleGraph (Fin b)) :=
  let e1 : (Fin a ⊕ Fin b) ⊕ Fin n ≃ (Fin n ⊕ Fin a) ⊕ Fin b :=
    { toFun
        | Sum.inl (Sum.inl x) => Sum.inl (Sum.inr x)
        | Sum.inl (Sum.inr y) => Sum.inr y
        | Sum.inr z => Sum.inl (Sum.inl z)
      invFun
        | Sum.inl (Sum.inl z) => Sum.inr z
        | Sum.inl (Sum.inr x) => Sum.inl (Sum.inl x)
        | Sum.inr y => Sum.inl (Sum.inr y)
      left_inv := by rintro ((x | y) | z) <;> rfl
      right_inv := by rintro ((z | x) | y) <;> rfl }
  let eqv : (Fin a ⊕ Fin b) ⊕ Fin n ≃ Fin a' ⊕ Fin b :=
    e1.trans (Equiv.sumCongr (finSumFinEquiv.trans (finCongr ha'.symm)) (Equiv.refl (Fin b)))
  { toEquiv := eqv
    map_rel_iff' {u v} := by
      rcases u with (x₁ | y₁) | z₁ <;> rcases v with (x₂ | y₂) | z₂ <;> simp [eqv, e1]
      · exact fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      · exact fun h ↦ by have := congrArg Fin.val h; simp at this; omega }

private noncomputable def dihedralSubstTopZeroIso {n r : ℕ} [NeZero n]
    (H : SimpleGraph (Fin (r + 1))) (h0_univ : H.IsUniversal 0)
    {ns ns' : Fin (r + 1) → ℕ} (h0 : ns' 0 = n + ns 0)
    (hsucc : ∀ j : Fin r, ns' j.succ = ns j.succ)
    (hcyc : primeCoprimeGraph (Multiplicative (ZMod n)) ≃g
      H.subst (fun i : Fin (r + 1) ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
        else (⊥ : SimpleGraph (Fin (ns i))))) :
    primeCoprimeGraph (DihedralGroup n) ≃g
      H.subst (fun i : Fin (r + 1) ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns' i)))
        else (⊥ : SimpleGraph (Fin (ns' i)))) :=
  ((primeCoprimeGraphJoinIso n).trans
    (SimpleGraph.Iso.joinCongr hcyc SimpleGraph.Iso.refl)).trans
    (substTopZeroJoinTopIso H h0_univ h0 hsucc)

/-! ### 3. Prime-Order Groups and Groups of Order `p * q` -/

/-- For every finite group `G` of prime order `p`, the prime coprime graph
`Group.primeCoprimeGraph G` is a `(0, 1)`-graph. -/
theorem isKLGraph_primeCoprimeGraph_of_prime_card {G : Type*} [Group G]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p) :
    (primeCoprimeGraph G).IsKLGraph 0 1 :=
  isKLGraph_zero_one_of_eq_top
    (primeCoprimeGraph_eq_top_iff_isEPOGroup.mpr (IsEPOGroup.of_prime_card hcard hp))

/-- Every noncyclic finite group `G` of order `p * q` (with distinct primes `p` and `q`) is an
EPO-group. -/
theorem isEPOGroup_of_card_mul_primes_of_not_isCyclic {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card G = p * q)
    (hnocyc : ¬ IsCyclic G) :
    IsEPOGroup G := by
  intro g hg
  obtain ⟨d₁, d₂, hd₁, hd₂, heq⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (hcard ▸ orderOf_dvd_natCard g)
  rcases (Nat.dvd_prime hp).mp hd₁ with hd₁_eq | hd₁_eq <;>
    rcases (Nat.dvd_prime hq).mp hd₂ with hd₂_eq | hd₂_eq
  · exact absurd (orderOf_eq_one_iff.mp (by rw [heq, hd₁_eq, hd₂_eq]; rfl)) hg
  · rw [heq, hd₁_eq, hd₂_eq, one_mul]; exact hq
  · rw [heq, hd₁_eq, hd₂_eq, mul_one]; exact hp
  · exfalso; apply hnocyc
    have hsub_card : Nat.card (Subgroup.zpowers g) = Nat.card G := by
      rw [Nat.card_zpowers, heq, hd₁_eq, hd₂_eq, hcard]
    have htop : Subgroup.zpowers g = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by simpa [Nat.card_eq_fintype_card] using hsub_card)
    exact ⟨g, fun x ↦ Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top x)⟩

/-- For a finite cyclic group `G` of order `p * q` (with distinct primes `p ≠ q`), the prime
coprime graph `Group.primeCoprimeGraph G` is isomorphic to `K_{p + q - 1} ∨ E_{(p - 1)(q - 1)}`. -/
theorem primeCoprimeGraph_card_mul_primes_cyclic_iso {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcard : Nat.card G = p * q) :
    Nonempty (primeCoprimeGraph G ≃g
      (⊤ : SimpleGraph (Fin (p + q - 1))).join (⊥ : SimpleGraph (Fin ((p - 1) * (q - 1))))) := by
  have hp1 := hp.one_lt; have hq1 := hq.one_lt
  have hdom : (primeCoprimeDomSet G).ncard = p + q - 1 := by
    rw [ncard_primeCoprimeDomSet_of_isCyclic, hcard, sum_domSet_mul_primes hp hq hpq]
  have hnon_eq : primeCoprimeNonDomSet G = {g : G | orderOf g = p * q} := by
    ext g; simp only [mem_primeCoprimeNonDomSet_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, hnot⟩
      obtain ⟨d₁, d₂, hd₁, hd₂, heq⟩ :=
        exists_dvd_and_dvd_of_dvd_mul (hcard ▸ orderOf_dvd_natCard g)
      rcases (Nat.dvd_prime hp).mp hd₁ with h₁ | h₁ <;>
        rcases (Nat.dvd_prime hq).mp hd₂ with h₂ | h₂
      · exact absurd (by rw [heq, h₁, h₂]; rfl) h1
      · exact absurd (by rw [heq, h₁, h₂, one_mul]; exact hq) hnot
      · exact absurd (by rw [heq, h₁, h₂, mul_one]; exact hp) hnot
      · rw [heq, h₁, h₂]
    · intro h; rw [h]; exact ⟨by nlinarith, Nat.not_prime_mul hp.ne_one hq.ne_one⟩
  have hnon : (primeCoprimeNonDomSet G).ncard = (p - 1) * (q - 1) := by
    rw [hnon_eq, IsCyclic.ncard_orderSlice_eq_totient (mul_pos hp.pos hq.pos) (hcard ▸ dvd_rfl),
      Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq), Nat.totient_prime hp,
      Nat.totient_prime hq]
  have hind : (primeCoprimeGraph G).IsIndepSet (primeCoprimeNonDomSet G) := by
    rw [hnon_eq]
    exact isIndepSet_primeCoprimeGraph_orderSlice
      (not_one_or_prime_of_dvd (by nlinarith) (Nat.not_prime_mul hp.ne_one hq.ne_one) dvd_rfl)
  exact ⟨joinTopBotIsoOfDomIndep hdom hnon hind⟩

/-- For a finite cyclic group `G` of order `p * q` (with distinct primes `p ≠ q`), the prime
coprime graph `Group.primeCoprimeGraph G` is a `(1, 1)`-graph. -/
theorem isKLGraph_primeCoprimeGraph_card_mul_primes_cyclic {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcard : Nat.card G = p * q) :
    (primeCoprimeGraph G).IsKLGraph 1 1 := by
  obtain ⟨e⟩ := primeCoprimeGraph_card_mul_primes_cyclic_iso hp hq hpq hcard
  have hp1 := hp.one_lt; have hq1 := hq.one_lt
  have : Nonempty (Fin (p + q - 1)) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nonempty (Fin ((p - 1) * (q - 1))) :=
    Fin.pos_iff_nonempty.mp (mul_pos (Nat.sub_pos_of_lt hp1) (Nat.sub_pos_of_lt hq1))
  exact (SimpleGraph.Iso.isKLGraph_iff e).mpr isKLGraph_one_one_join_top_bot

/-- For a finite cyclic group `G` of order `p * q` (with distinct primes `p ≠ q`), the prime
coprime graph `Group.primeCoprimeGraph G` is a split graph. -/
theorem isSplit_primeCoprimeGraph_card_mul_primes_cyclic {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcard : Nat.card G = p * q) :
    (primeCoprimeGraph G).IsSplit :=
  (isKLGraph_primeCoprimeGraph_card_mul_primes_cyclic hp hq hpq hcard).isSplit_of_one_one

/-- For a noncyclic finite group `G` of order `p * q` (with distinct primes `p` and `q`), the
prime coprime graph `Group.primeCoprimeGraph G` is isomorphic to `K_{pq}`. -/
theorem primeCoprimeGraph_card_mul_primes_noncyclic_iso {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card G = p * q)
    (hnocyc : ¬ IsCyclic G) :
    Nonempty (primeCoprimeGraph G ≃g (⊤ : SimpleGraph (Fin (p * q)))) :=
  (nonempty_primeCoprimeGraph_iso_top_iff_isEPOGroup hcard).mpr
    (isEPOGroup_of_card_mul_primes_of_not_isCyclic hp hq hcard hnocyc)

/-- For a noncyclic finite group `G` of order `p * q` (with distinct primes `p` and `q`), the
prime coprime graph `Group.primeCoprimeGraph G` is a `(0, 1)`-graph. -/
theorem isKLGraph_primeCoprimeGraph_card_mul_primes_noncyclic {G : Type*} [Group G]
    [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card G = p * q)
    (hnocyc : ¬ IsCyclic G) :
    (primeCoprimeGraph G).IsKLGraph 0 1 :=
  isKLGraph_zero_one_of_eq_top (primeCoprimeGraph_eq_top_iff_isEPOGroup.mpr
    (isEPOGroup_of_card_mul_primes_of_not_isCyclic hp hq hcard hnocyc))

/-- Combined structural dichotomy for the prime coprime graph of a finite group `G` of order
`p * q` (with distinct primes `p ≠ q`): `K_{p+q-1} ∨ E_{(p-1)(q-1)}` when `G` is cyclic, and
`K_{pq}` when `G` is noncyclic. -/
theorem primeCoprimeGraph_card_mul_primes_iso {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hcard : Nat.card G = p * q) :
    (IsCyclic G → Nonempty (primeCoprimeGraph G ≃g
      (⊤ : SimpleGraph (Fin (p + q - 1))).join (⊥ : SimpleGraph (Fin ((p - 1) * (q - 1)))))) ∧
    (¬ IsCyclic G → Nonempty (primeCoprimeGraph G ≃g (⊤ : SimpleGraph (Fin (p * q))))) :=
  ⟨fun hcyc ↦ @primeCoprimeGraph_card_mul_primes_cyclic_iso G _ _ hcyc p q hp hq hpq hcard,
    fun hnocyc ↦ primeCoprimeGraph_card_mul_primes_noncyclic_iso hp hq hcard hnocyc⟩

/-- Combined `(k, 1)`-partition dichotomy for a finite group `G` of order `p * q` (with distinct
primes `p ≠ q`): `Group.primeCoprimeGraph G` is a `(1, 1)`-graph if `G` is cyclic and a
`(0, 1)`-graph if `G` is noncyclic. -/
theorem isKLGraph_primeCoprimeGraph_card_mul_primes {G : Type*} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hcard : Nat.card G = p * q) :
    (IsCyclic G → (primeCoprimeGraph G).IsKLGraph 1 1) ∧
    (¬ IsCyclic G → (primeCoprimeGraph G).IsKLGraph 0 1) :=
  ⟨fun hcyc ↦ @isKLGraph_primeCoprimeGraph_card_mul_primes_cyclic G _ _ hcyc p q hp hq hpq hcard,
    fun hnocyc ↦ isKLGraph_primeCoprimeGraph_card_mul_primes_noncyclic hp hq hcard hnocyc⟩

/-! ### 4. Cyclic Groups `Multiplicative (ZMod n)` -/

/-- For a prime `p` and `2 ≤ m`, the prime coprime graph of `Multiplicative (ZMod (p ^ m))` is
isomorphic to `K_p ∨ E_{p ^ m - p}`. -/
theorem primeCoprimeGraph_cyclic_prime_pow_iso {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) :
    Nonempty (primeCoprimeGraph (Multiplicative (ZMod (p ^ m))) ≃g
      (⊤ : SimpleGraph (Fin p)).join (⊥ : SimpleGraph (Fin (p ^ m - p)))) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  let G := Multiplicative (ZMod (p ^ m))
  have hdom : (primeCoprimeDomSet G).ncard = p := by
    rw [ncard_primeCoprimeDomSet_multiplicative_zmod, sum_domSet_prime_pow hp (by omega)]
  have hnon : (primeCoprimeNonDomSet G).ncard = p ^ m - p := by
    rw [ncard_primeCoprimeNonDomSet_multiplicative_zmod, sum_domSet_prime_pow hp (by omega)]
  have hind : (primeCoprimeGraph G).IsIndepSet (primeCoprimeNonDomSet G) := by
    refine isIndepSet_primeCoprimeGraph_of_dvd (a := p ^ 2) (one_lt_prime_pow hp (by decide))
      (not_prime_of_prime_pow hp le_rfl) fun g hg ↦ ?_
    rw [mem_primeCoprimeNonDomSet_iff] at hg
    obtain ⟨j, _, hord⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_multiplicative_zmod_dvd g)
    have hj2 : 2 ≤ j := by
      by_contra hlt
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact hg.1 (by simpa using hord)
      · exact hg.2 (by simpa [hord] using hp)
    exact hord ▸ Nat.pow_dvd_pow p hj2
  exact ⟨joinTopBotIsoOfDomIndep hdom hnon hind⟩

/-- For a prime `p` and `2 ≤ m`, the prime coprime graph of `Multiplicative (ZMod (p ^ m))` is a
`(1, 1)`-graph. -/
theorem isKLGraph_primeCoprimeGraph_cyclic_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) :
    (primeCoprimeGraph (Multiplicative (ZMod (p ^ m)))).IsKLGraph 1 1 := by
  obtain ⟨e⟩ := primeCoprimeGraph_cyclic_prime_pow_iso hp hm
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp.pos
  have : Nonempty (Fin (p ^ m - p)) := Fin.pos_iff_nonempty.mp (sub_pos_prime_pow hp hm)
  exact (SimpleGraph.Iso.isKLGraph_iff e).mpr isKLGraph_one_one_join_top_bot

/-- For a prime `p` and `2 ≤ m`, the prime coprime graph of `Multiplicative (ZMod (p ^ m))` is a
split graph. -/
theorem isSplit_primeCoprimeGraph_cyclic_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) :
    (primeCoprimeGraph (Multiplicative (ZMod (p ^ m)))).IsSplit :=
  (isKLGraph_primeCoprimeGraph_cyclic_prime_pow hp hm).isSplit_of_one_one

/-- For distinct primes `p ≠ q` and `2 ≤ m`, the prime coprime graph of
`Multiplicative (ZMod (p * q ^ m))` is isomorphic to the `cyclicPrimePrimePowBaseGraph`-substitution
of `K_{p+q-1}`, `E_{q^m - q}`, `E_{(p-1)(q-1)}`, and `E_{(p-1)(q^m - q)}`. -/
theorem primeCoprimeGraph_cyclic_prime_mul_prime_pow_iso {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hm : 2 ≤ m) :
    let ns : Fin 4 → ℕ := ![p + q - 1, q ^ m - q, (p - 1) * (q - 1), (p - 1) * (q ^ m - q)]
    Nonempty (primeCoprimeGraph (Multiplicative (ZMod (p * q ^ m))) ≃g
      cyclicPrimePrimePowBaseGraph.subst (fun i : Fin 4 ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
        else (⊥ : SimpleGraph (Fin (ns i))))) := by
  intro ns
  have : NeZero (p * q ^ m) := ⟨mul_ne_zero hp.ne_zero (pow_ne_zero m hq.ne_zero)⟩
  have hp1 := hp.one_lt; have hq1 := hq.one_lt
  have hq2_gt : 1 < q ^ 2 := one_lt_prime_pow hq (by decide)
  have hq2_np : ¬ (q ^ 2).Prime := not_prime_of_prime_pow hq le_rfl
  have hpq_gt : 1 < p * q := by nlinarith
  have hpq_np : ¬ (p * q).Prime := Nat.not_prime_mul hp.ne_one hq.ne_one
  let G := Multiplicative (ZMod (p * q ^ m))
  let S : Fin 4 → Set G
    | 0 => primeCoprimeDomSet G
    | 1 => {g : G | ∃ j ∈ Finset.Icc 2 m, orderOf g = q ^ j}
    | 2 => {g : G | orderOf g = p * q}
    | 3 => {g : G | ∃ j ∈ Finset.Icc 2 m, orderOf g = p * q ^ j}
  have hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := by
    refine pairwise_disjoint_domSet_parts S rfl (fun i hi g hg ↦ ?_) (fun i j hi hj hij ↦ ?_)
    · fin_cases i
      · exact absurd rfl hi
      · rcases hg with ⟨k, hk, hord⟩
        exact not_mem_primeCoprimeDomSet_of_dvd hq2_gt hq2_np
          (hord ▸ Nat.pow_dvd_pow q (Finset.mem_Icc.mp hk).1)
      · have hord : orderOf g = p * q := hg
        exact not_mem_primeCoprimeDomSet_of_dvd hpq_gt hpq_np (by rw [hord])
      · rcases hg with ⟨k, hk, hord⟩
        exact not_mem_primeCoprimeDomSet_of_dvd hq2_gt hq2_np
          (hord ▸ (Nat.pow_dvd_pow q (Finset.mem_Icc.mp hk).1).trans (dvd_mul_left _ _))
    · refine Set.disjoint_left.mpr fun g hgi hgj ↦ ?_
      have hnp_qpow : ∀ k, ¬ p ∣ q ^ k := fun k h ↦
        hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
      have hnq2_pq : ¬ q ^ 2 ∣ p * q := by
        intro h
        have h' : q * q ∣ q * p := by simpa [sq, mul_comm] using h
        exact hpq.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp
          ((Nat.mul_dvd_mul_iff_left hq.pos).mp h'))
      fin_cases i <;> fin_cases j <;>
        (try exact absurd rfl hi) <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hij)
      · rcases hgi with ⟨k, _, hk⟩; have hgj' : orderOf g = p * q := hgj
        exact hnp_qpow k (hk ▸ hgj' ▸ dvd_mul_right p q)
      · rcases hgi with ⟨k₁, _, hk₁⟩; rcases hgj with ⟨k₂, _, hk₂⟩
        exact hnp_qpow k₁ (hk₁ ▸ hk₂ ▸ dvd_mul_right p (q ^ k₂))
      · rcases hgj with ⟨k, _, hk⟩; have hgi' : orderOf g = p * q := hgi
        exact hnp_qpow k (hk ▸ hgi' ▸ dvd_mul_right p q)
      · rcases hgj with ⟨k, hk, hord⟩; have hgi' : orderOf g = p * q := hgi
        exact hnq2_pq (hgi' ▸ hord ▸
          (Nat.pow_dvd_pow q (Finset.mem_Icc.mp hk).1).trans (dvd_mul_left _ _))
      · rcases hgi with ⟨k₁, _, hk₁⟩; rcases hgj with ⟨k₂, _, hk₂⟩
        exact hnp_qpow k₂ (hk₂ ▸ hk₁ ▸ dvd_mul_right p (q ^ k₁))
      · rcases hgi with ⟨k, hk, hord⟩; have hgj' : orderOf g = p * q := hgj
        exact hnq2_pq (hgj' ▸ hord ▸
          (Nat.pow_dvd_pow q (Finset.mem_Icc.mp hk).1).trans (dvd_mul_left _ _))
  have hcov : (⋃ i, S i) = Set.univ := by
    ext g; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨d₁, d₂, hd₁, hd₂, heq⟩ :=
      exists_dvd_and_dvd_of_dvd_mul (orderOf_multiplicative_zmod_dvd g)
    obtain ⟨k, hkm, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd₂
    rcases (Nat.dvd_prime hp).mp hd₁ with hd₁_eq | hd₁_eq
    · by_cases hk : 2 ≤ k
      · exact ⟨1, k, Finset.mem_Icc.mpr ⟨hk, hkm⟩, by rw [heq, hd₁_eq, one_mul]⟩
      · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · exact ⟨0, mem_primeCoprimeDomSet_iff.mpr (Or.inl (by rw [heq, hd₁_eq]; rfl))⟩
        · exact ⟨0, mem_primeCoprimeDomSet_iff.mpr (Or.inr (by rw [heq, hd₁_eq]; simpa using hq))⟩
    · by_cases hk : 2 ≤ k
      · exact ⟨3, k, Finset.mem_Icc.mpr ⟨hk, hkm⟩, by rw [heq, hd₁_eq]⟩
      · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · exact ⟨0, mem_primeCoprimeDomSet_iff.mpr (Or.inr (by rw [heq, hd₁_eq]; simpa using hp))⟩
        · exact ⟨2, by change orderOf g = p * q; rw [heq, hd₁_eq, pow_one]⟩
  have hcard : ∀ i, (S i).ncard = ns i := by
    intro i; fin_cases i
    · change (primeCoprimeDomSet G).ncard = p + q - 1
      rw [ncard_primeCoprimeDomSet_multiplicative_zmod,
        sum_domSet_prime_mul_prime_pow hp hq hpq (by omega)]
    · exact ncard_orderSlice_prime_pow_Icc hq hm (dvd_mul_left _ _)
    · change {g : G | orderOf g = p * q}.ncard = (p - 1) * (q - 1)
      rw [ncard_orderSlice_multiplicative_zmod (mul_pos hp.pos hq.pos)
          (mul_dvd_mul_left p (dvd_pow_self q (by omega))),
        Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq), Nat.totient_prime hp,
        Nat.totient_prime hq]
    · exact ncard_orderSlice_mul_prime_pow_Icc hp hq hpq hm dvd_rfl
  have hind : ∀ i ≠ 0, (primeCoprimeGraph G).IsIndepSet (S i) := by
    intro i hi; fin_cases i
    · exact absurd rfl hi
    · exact isIndepSet_primeCoprimeGraph_of_dvd hq2_gt hq2_np fun g ⟨k, hk, hord⟩ ↦
        hord ▸ Nat.pow_dvd_pow q (Finset.mem_Icc.mp hk).1
    · exact isIndepSet_primeCoprimeGraph_orderSlice
        (not_one_or_prime_of_dvd hpq_gt hpq_np dvd_rfl)
    · exact isIndepSet_primeCoprimeGraph_of_dvd hq2_gt hq2_np fun g ⟨k, hk, hord⟩ ↦
        hord ▸ (Nat.pow_dvd_pow q (Finset.mem_Icc.mp hk).1).trans (dvd_mul_left _ _)
  refine ⟨substIsoOfDomIndepPartition cyclicPrimePrimePowBaseGraph
    (fun j hj ↦ cyclicPrimePrimePowBaseGraph_adj.mpr ⟨hj, Or.inl rfl⟩)
    ns S rfl hdisj hcov hcard hind fun i j hi hj hij u hu v hv huv ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> (try exact absurd rfl hi) <;>
    (try exact absurd rfl hj) <;> (try exact absurd hij (by decide))
  · rcases hu with ⟨k, hk, hku⟩; have hv' : orderOf v = p * q := hv
    have hgcd : Nat.gcd (orderOf u) (orderOf v) = q := by
      rw [hku, hv', Nat.gcd_comm]
      exact gcd_prime_pow_mul_prime_eq_prime hp hq hpq
        (by have := (Finset.mem_Icc.mp hk).1; omega)
    exact iff_of_true (adj_primeCoprimeGraph_of_gcd_eq huv hgcd (Or.inr hq)) (by decide)
  · rcases hu with ⟨k₁, hk₁, hku⟩; rcases hv with ⟨k₂, hk₂, hkv⟩
    exact iff_of_false (not_adj_primeCoprimeGraph_of_dvd hq2_gt hq2_np
      (hku ▸ Nat.pow_dvd_pow q (Finset.mem_Icc.mp hk₁).1)
      (hkv ▸ (Nat.pow_dvd_pow q (Finset.mem_Icc.mp hk₂).1).trans (dvd_mul_left _ _)))
      (by decide)
  · rcases hv with ⟨k, hk, hkv⟩; have hu' : orderOf u = p * q := hu
    have hdvd_v : p * q ∣ orderOf v := by
      rw [hkv]
      exact mul_dvd_mul_left p (dvd_pow_self q (by have := (Finset.mem_Icc.mp hk).1; omega))
    exact iff_of_false (not_adj_primeCoprimeGraph_of_dvd hpq_gt hpq_np (by rw [hu']) hdvd_v)
      (by decide)

/-- For distinct primes `p ≠ q` and `2 ≤ m`, the prime coprime graph of
`Multiplicative (ZMod (p * q ^ m))` is a `(3, 1)`-graph. -/
theorem isKLGraph_primeCoprimeGraph_cyclic_prime_mul_prime_pow {p q m : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hm : 2 ≤ m) :
    (primeCoprimeGraph (Multiplicative (ZMod (p * q ^ m)))).IsKLGraph 3 1 := by
  obtain ⟨e⟩ := primeCoprimeGraph_cyclic_prime_mul_prime_pow_iso hp hq hpq hm
  have hp1 := Nat.sub_pos_of_lt hp.one_lt; have hq1 := Nat.sub_pos_of_lt hq.one_lt
  have hqsub := sub_pos_prime_pow hq hm
  refine (SimpleGraph.Iso.isKLGraph_iff e).mpr (isKLGraph_subst_top_zero_bot _ fun i ↦ ?_)
  fin_cases i
  · dsimp; have := hp.one_lt; have := hq.one_lt; omega
  · exact hqsub
  · exact mul_pos hp1 hq1
  · exact mul_pos hp1 hqsub

/-- For distinct primes `p ≠ q` and `2 ≤ ℓ`, `2 ≤ m`, the prime coprime graph of
`Multiplicative (ZMod (p ^ ℓ * q ^ m))` is isomorphic to the
`cyclicPrimePowPrimePowBaseGraph`-substitution of `K_{p+q-1}`, `E_{p^ℓ - p}`, `E_{q^m - q}`,
`E_{(p-1)(q-1)}`, `E_{(p^ℓ - p)(q - 1)}`, `E_{(q^m - q)(p - 1)}`, and
`E_{(p^ℓ - p)(q^m - q)}`. -/
theorem primeCoprimeGraph_cyclic_prime_pow_mul_prime_pow_iso {p q ℓ m : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) :
    let ns : Fin 7 → ℕ :=
      ![p + q - 1, p ^ ℓ - p, q ^ m - q, (p - 1) * (q - 1),
        (p ^ ℓ - p) * (q - 1), (q ^ m - q) * (p - 1), (p ^ ℓ - p) * (q ^ m - q)]
    Nonempty (primeCoprimeGraph (Multiplicative (ZMod (p ^ ℓ * q ^ m))) ≃g
      cyclicPrimePowPrimePowBaseGraph.subst (fun i : Fin 7 ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
        else (⊥ : SimpleGraph (Fin (ns i))))) := by
  intro ns
  have : NeZero (p ^ ℓ * q ^ m) :=
    ⟨mul_ne_zero (pow_ne_zero ℓ hp.ne_zero) (pow_ne_zero m hq.ne_zero)⟩
  have hp1 := hp.one_lt; have hq1 := hq.one_lt
  have hp2_gt : 1 < p ^ 2 := one_lt_prime_pow hp (by decide)
  have hp2_np : ¬ (p ^ 2).Prime := not_prime_of_prime_pow hp le_rfl
  have hq2_gt : 1 < q ^ 2 := one_lt_prime_pow hq (by decide)
  have hq2_np : ¬ (q ^ 2).Prime := not_prime_of_prime_pow hq le_rfl
  have hpq_gt : 1 < p * q := by nlinarith
  have hpq_np : ¬ (p * q).Prime := Nat.not_prime_mul hp.ne_one hq.ne_one
  let G := Multiplicative (ZMod (p ^ ℓ * q ^ m))
  let S : Fin 7 → Set G
    | 0 => primeCoprimeDomSet G
    | 1 => {g : G | ∃ j ∈ Finset.Icc 2 ℓ, orderOf g = p ^ j}
    | 2 => {g : G | ∃ k ∈ Finset.Icc 2 m, orderOf g = q ^ k}
    | 3 => {g : G | orderOf g = p * q}
    | 4 => {g : G | ∃ j ∈ Finset.Icc 2 ℓ, orderOf g = p ^ j * q}
    | 5 => {g : G | ∃ k ∈ Finset.Icc 2 m, orderOf g = p * q ^ k}
    | 6 => {g : G | ∃ j ∈ Finset.Icc 2 ℓ, ∃ k ∈ Finset.Icc 2 m, orderOf g = p ^ j * q ^ k}
  have hmem_fact : ∀ i : Fin 7, ∀ g ∈ S i,
      match i with
      | 0 => True
      | 1 => 2 ≤ (orderOf g).factorization p ∧ (orderOf g).factorization q = 0
      | 2 => (orderOf g).factorization p = 0 ∧ 2 ≤ (orderOf g).factorization q
      | 3 => (orderOf g).factorization p = 1 ∧ (orderOf g).factorization q = 1
      | 4 => 2 ≤ (orderOf g).factorization p ∧ (orderOf g).factorization q = 1
      | 5 => (orderOf g).factorization p = 1 ∧ 2 ≤ (orderOf g).factorization q
      | 6 => 2 ≤ (orderOf g).factorization p ∧ 2 ≤ (orderOf g).factorization q := by
    intro i g hg; fin_cases i
    · trivial
    · rcases hg with ⟨j, hj, hord⟩
      have h := factorization_prime_pow_mul (a := j) (b := 0) hp hq hpq
      simp only [pow_zero, mul_one] at h
      exact ⟨by rw [hord, h.1]; exact (Finset.mem_Icc.mp hj).1, by rw [hord, h.2]⟩
    · rcases hg with ⟨k, hk, hord⟩
      have h := factorization_prime_pow_mul (a := 0) (b := k) hp hq hpq
      simp only [pow_zero, one_mul] at h
      exact ⟨by rw [hord, h.1], by rw [hord, h.2]; exact (Finset.mem_Icc.mp hk).1⟩
    · have hord : orderOf g = p * q := hg
      have h := factorization_prime_pow_mul (a := 1) (b := 1) hp hq hpq
      simp only [pow_one] at h
      exact ⟨by rw [hord, h.1], by rw [hord, h.2]⟩
    · rcases hg with ⟨j, hj, hord⟩
      have h := factorization_prime_pow_mul (a := j) (b := 1) hp hq hpq
      simp only [pow_one] at h
      exact ⟨by rw [hord, h.1]; exact (Finset.mem_Icc.mp hj).1, by rw [hord, h.2]⟩
    · rcases hg with ⟨k, hk, hord⟩
      have h := factorization_prime_pow_mul (a := 1) (b := k) hp hq hpq
      simp only [pow_one] at h
      exact ⟨by rw [hord, h.1], by rw [hord, h.2]; exact (Finset.mem_Icc.mp hk).1⟩
    · rcases hg with ⟨j, hj, k, hk, hord⟩
      have h := factorization_prime_pow_mul (a := j) (b := k) hp hq hpq
      exact ⟨by rw [hord, h.1]; exact (Finset.mem_Icc.mp hj).1,
        by rw [hord, h.2]; exact (Finset.mem_Icc.mp hk).1⟩
  have hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := by
    refine pairwise_disjoint_domSet_parts S rfl (fun i hi g hg ↦ ?_) (fun i j hi hj hij ↦ ?_)
    · fin_cases i
      · exact absurd rfl hi
      · rcases hg with ⟨j, hj, hord⟩
        exact not_mem_primeCoprimeDomSet_of_dvd hp2_gt hp2_np
          (hord ▸ Nat.pow_dvd_pow p (Finset.mem_Icc.mp hj).1)
      · rcases hg with ⟨k, hk, hord⟩
        exact not_mem_primeCoprimeDomSet_of_dvd hq2_gt hq2_np
          (hord ▸ Nat.pow_dvd_pow q (Finset.mem_Icc.mp hk).1)
      · have hord : orderOf g = p * q := hg
        exact not_mem_primeCoprimeDomSet_of_dvd hpq_gt hpq_np (by rw [hord])
      · rcases hg with ⟨j, hj, hord⟩
        exact not_mem_primeCoprimeDomSet_of_dvd hp2_gt hp2_np
          (hord ▸ (Nat.pow_dvd_pow p (Finset.mem_Icc.mp hj).1).trans (dvd_mul_right _ _))
      · rcases hg with ⟨k, hk, hord⟩
        exact not_mem_primeCoprimeDomSet_of_dvd hq2_gt hq2_np
          (hord ▸ (Nat.pow_dvd_pow q (Finset.mem_Icc.mp hk).1).trans (dvd_mul_left _ _))
      · rcases hg with ⟨j, hj, _, _, hord⟩
        exact not_mem_primeCoprimeDomSet_of_dvd hp2_gt hp2_np
          (hord ▸ (Nat.pow_dvd_pow p (Finset.mem_Icc.mp hj).1).trans (dvd_mul_right _ _))
    · refine Set.disjoint_left.mpr fun g hgi hgj ↦ ?_
      have := hmem_fact i g hgi; have := hmem_fact j g hgj
      fin_cases i <;> fin_cases j <;>
        (try exact absurd rfl hi) <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hij) <;>
        omega
  have hcov : (⋃ i, S i) = Set.univ := by
    ext g; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨d₁, d₂, hd₁, hd₂, heq⟩ :=
      exists_dvd_and_dvd_of_dvd_mul (orderOf_multiplicative_zmod_dvd g)
    obtain ⟨j, hjℓ, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd₁
    obtain ⟨k, hkm, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd₂
    by_cases hj2 : 2 ≤ j
    · by_cases hk2 : 2 ≤ k
      · exact ⟨6, j, Finset.mem_Icc.mpr ⟨hj2, hjℓ⟩, k, Finset.mem_Icc.mpr ⟨hk2, hkm⟩, heq⟩
      · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · exact ⟨1, j, Finset.mem_Icc.mpr ⟨hj2, hjℓ⟩, by simpa using heq⟩
        · exact ⟨4, j, Finset.mem_Icc.mpr ⟨hj2, hjℓ⟩, by simpa using heq⟩
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · by_cases hk2 : 2 ≤ k
        · exact ⟨2, k, Finset.mem_Icc.mpr ⟨hk2, hkm⟩, by simpa using heq⟩
        · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
          · exact ⟨0, mem_primeCoprimeDomSet_iff.mpr (Or.inl (by simpa using heq))⟩
          · exact ⟨0, mem_primeCoprimeDomSet_iff.mpr (Or.inr (by simpa [heq] using hq))⟩
      · by_cases hk2 : 2 ≤ k
        · exact ⟨5, k, Finset.mem_Icc.mpr ⟨hk2, hkm⟩, by simpa using heq⟩
        · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
          · exact ⟨0, mem_primeCoprimeDomSet_iff.mpr (Or.inr (by simpa [heq] using hp))⟩
          · exact ⟨3, by change orderOf g = p * q; simpa using heq⟩
  have hcard : ∀ i, (S i).ncard = ns i := by
    intro i; fin_cases i
    · change (primeCoprimeDomSet G).ncard = p + q - 1
      rw [ncard_primeCoprimeDomSet_multiplicative_zmod,
        sum_domSet_prime_pow_mul_prime_pow hp hq hpq (by omega) (by omega)]
    · exact ncard_orderSlice_prime_pow_Icc hp hℓ (dvd_mul_right _ _)
    · exact ncard_orderSlice_prime_pow_Icc hq hm (dvd_mul_left _ _)
    · change {g : G | orderOf g = p * q}.ncard = (p - 1) * (q - 1)
      rw [ncard_orderSlice_multiplicative_zmod (mul_pos hp.pos hq.pos)
          (mul_dvd_mul (dvd_pow_self p (by omega)) (dvd_pow_self q (by omega))),
        Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq), Nat.totient_prime hp,
        Nat.totient_prime hq]
    · have hS4 : S 4 = {g : G | ∃ j ∈ Finset.Icc 2 ℓ, orderOf g = q * p ^ j} := by
        ext g; simp only [S, Set.mem_ofPred_eq, mul_comm q]
      change (S 4).ncard = (p ^ ℓ - p) * (q - 1)
      rw [hS4, ncard_orderSlice_mul_prime_pow_Icc hq hp hpq.symm hℓ
        (by rw [mul_comm]; exact mul_dvd_mul_left _ (dvd_pow_self q (by omega))), mul_comm]
    · change (S 5).ncard = (q ^ m - q) * (p - 1)
      rw [ncard_orderSlice_mul_prime_pow_Icc hp hq hpq hm
        (mul_dvd_mul_right (dvd_pow_self p (by omega)) _), mul_comm]
    · exact ncard_orderSlice_prime_pow_mul_prime_pow_Icc hp hq hpq hℓ hm dvd_rfl
  have hind : ∀ i ≠ 0, (primeCoprimeGraph G).IsIndepSet (S i) := by
    intro i hi; fin_cases i
    · exact absurd rfl hi
    · exact isIndepSet_primeCoprimeGraph_of_dvd hp2_gt hp2_np fun g ⟨j, hj, hord⟩ ↦
        hord ▸ Nat.pow_dvd_pow p (Finset.mem_Icc.mp hj).1
    · exact isIndepSet_primeCoprimeGraph_of_dvd hq2_gt hq2_np fun g ⟨k, hk, hord⟩ ↦
        hord ▸ Nat.pow_dvd_pow q (Finset.mem_Icc.mp hk).1
    · exact isIndepSet_primeCoprimeGraph_orderSlice (not_one_or_prime_of_dvd hpq_gt hpq_np dvd_rfl)
    · exact isIndepSet_primeCoprimeGraph_of_dvd hp2_gt hp2_np fun g ⟨j, hj, hord⟩ ↦
        hord ▸ (Nat.pow_dvd_pow p (Finset.mem_Icc.mp hj).1).trans (dvd_mul_right _ _)
    · exact isIndepSet_primeCoprimeGraph_of_dvd hq2_gt hq2_np fun g ⟨k, hk, hord⟩ ↦
        hord ▸ (Nat.pow_dvd_pow q (Finset.mem_Icc.mp hk).1).trans (dvd_mul_left _ _)
    · exact isIndepSet_primeCoprimeGraph_of_dvd hp2_gt hp2_np fun g ⟨j, hj, _, _, hord⟩ ↦
        hord ▸ (Nat.pow_dvd_pow p (Finset.mem_Icc.mp hj).1).trans (dvd_mul_right _ _)
  refine ⟨substIsoOfDomIndepPartition cyclicPrimePowPrimePowBaseGraph
    (fun j hj ↦ cyclicPrimePowPrimePowBaseGraph_adj.mpr ⟨hj, Or.inl rfl⟩)
    ns S rfl hdisj hcov hcard hind fun i j hi hj hij u hu v hv huv ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> (try exact absurd rfl hi) <;>
    (try exact absurd rfl hj) <;> (try exact absurd hij (by decide))
  · rcases hu with ⟨a, _, hku⟩; rcases hv with ⟨b, _, hkv⟩
    exact iff_of_true (adj_primeCoprimeGraph_of_gcd_eq huv
      (by rw [hku, hkv]; exact gcd_prime_pow_prime_pow_eq_one hp hq hpq) (Or.inl rfl)) (by decide)
  · rcases hu with ⟨a, ha, hku⟩; have hkv : orderOf v = p * q := hv
    exact iff_of_true (adj_primeCoprimeGraph_of_gcd_eq huv (by
      rw [hku, hkv, Nat.gcd_comm, mul_comm p q]
      exact gcd_prime_pow_mul_prime_eq_prime hq hp hpq.symm
        (by have := (Finset.mem_Icc.mp ha).1; omega)) (Or.inr hp)) (by decide)
  · rcases hu with ⟨a, ha, hku⟩; rcases hv with ⟨b, hb, hkv⟩
    exact iff_of_false (not_adj_primeCoprimeGraph_of_dvd hp2_gt hp2_np
      (hku ▸ Nat.pow_dvd_pow p (Finset.mem_Icc.mp ha).1)
      (hkv ▸ (Nat.pow_dvd_pow p (Finset.mem_Icc.mp hb).1).trans (dvd_mul_right _ _))) (by decide)
  · rcases hu with ⟨a, ha, hku⟩; rcases hv with ⟨b, _, hkv⟩
    exact iff_of_true (adj_primeCoprimeGraph_of_gcd_eq huv (by
      rw [hku, hkv]
      exact gcd_prime_pow_mul_prime_pow_eq hp hq hpq
        (by have := (Finset.mem_Icc.mp ha).1; omega)) (Or.inr hp)) (by decide)
  · rcases hu with ⟨a, ha, hku⟩; rcases hv with ⟨b, hb, _, _, hkv⟩
    exact iff_of_false (not_adj_primeCoprimeGraph_of_dvd hp2_gt hp2_np
      (hku ▸ Nat.pow_dvd_pow p (Finset.mem_Icc.mp ha).1)
      (hkv ▸ (Nat.pow_dvd_pow p (Finset.mem_Icc.mp hb).1).trans (dvd_mul_right _ _))) (by decide)
  · rcases hu with ⟨a, ha, hku⟩; have hkv : orderOf v = p * q := hv
    exact iff_of_true (adj_primeCoprimeGraph_of_gcd_eq huv (by
      rw [hku, hkv, Nat.gcd_comm]
      exact gcd_prime_pow_mul_prime_eq_prime hp hq hpq
        (by have := (Finset.mem_Icc.mp ha).1; omega)) (Or.inr hq)) (by decide)
  · rcases hu with ⟨a, ha, hku⟩; rcases hv with ⟨b, _, hkv⟩
    exact iff_of_true (adj_primeCoprimeGraph_of_gcd_eq huv (by
      rw [hku, hkv, mul_comm (p ^ b) q]
      exact gcd_prime_pow_mul_prime_pow_eq hq hp hpq.symm
        (by have := (Finset.mem_Icc.mp ha).1; omega)) (Or.inr hq)) (by decide)
  · rcases hu with ⟨a, ha, hku⟩; rcases hv with ⟨b, hb, hkv⟩
    exact iff_of_false (not_adj_primeCoprimeGraph_of_dvd hq2_gt hq2_np
      (hku ▸ Nat.pow_dvd_pow q (Finset.mem_Icc.mp ha).1)
      (hkv ▸ (Nat.pow_dvd_pow q (Finset.mem_Icc.mp hb).1).trans (dvd_mul_left _ _))) (by decide)
  · rcases hu with ⟨a, ha, hku⟩; rcases hv with ⟨_, _, b, hb, hkv⟩
    exact iff_of_false (not_adj_primeCoprimeGraph_of_dvd hq2_gt hq2_np
      (hku ▸ Nat.pow_dvd_pow q (Finset.mem_Icc.mp ha).1)
      (hkv ▸ (Nat.pow_dvd_pow q (Finset.mem_Icc.mp hb).1).trans (dvd_mul_left _ _))) (by decide)
  · have hku : orderOf u = p * q := hu; rcases hv with ⟨a, ha, hkv⟩
    exact iff_of_false (not_adj_primeCoprimeGraph_of_dvd hpq_gt hpq_np (by rw [hku]) (by
      rw [hkv]; exact mul_dvd_mul_right
        (dvd_pow_self p (by have := (Finset.mem_Icc.mp ha).1; omega)) q)) (by decide)
  · have hku : orderOf u = p * q := hu; rcases hv with ⟨a, ha, hkv⟩
    exact iff_of_false (not_adj_primeCoprimeGraph_of_dvd hpq_gt hpq_np (by rw [hku]) (by
      rw [hkv]; exact mul_dvd_mul_left p
        (dvd_pow_self q (by have := (Finset.mem_Icc.mp ha).1; omega)))) (by decide)
  · have hku : orderOf u = p * q := hu; rcases hv with ⟨a, ha, b, hb, hkv⟩
    exact iff_of_false (not_adj_primeCoprimeGraph_of_dvd hpq_gt hpq_np (by rw [hku]) (by
      rw [hkv]; exact mul_dvd_mul (dvd_pow_self p (by have := (Finset.mem_Icc.mp ha).1; omega))
        (dvd_pow_self q (by have := (Finset.mem_Icc.mp hb).1; omega)))) (by decide)
  · rcases hu with ⟨a, ha, hku⟩; rcases hv with ⟨b, hb, hkv⟩
    exact iff_of_false (not_adj_primeCoprimeGraph_of_dvd hpq_gt hpq_np
      (hku ▸ mul_dvd_mul_right (dvd_pow_self p (by have := (Finset.mem_Icc.mp ha).1; omega)) q)
      (hkv ▸ mul_dvd_mul_left p (dvd_pow_self q (by have := (Finset.mem_Icc.mp hb).1; omega))))
      (by decide)
  · rcases hu with ⟨a, ha, hku⟩; rcases hv with ⟨b, hb, _, _, hkv⟩
    exact iff_of_false (not_adj_primeCoprimeGraph_of_dvd hp2_gt hp2_np
      (hku ▸ (Nat.pow_dvd_pow p (Finset.mem_Icc.mp ha).1).trans (dvd_mul_right _ _))
      (hkv ▸ (Nat.pow_dvd_pow p (Finset.mem_Icc.mp hb).1).trans (dvd_mul_right _ _))) (by decide)
  · rcases hu with ⟨a, ha, hku⟩; rcases hv with ⟨_, _, b, hb, hkv⟩
    exact iff_of_false (not_adj_primeCoprimeGraph_of_dvd hq2_gt hq2_np
      (hku ▸ (Nat.pow_dvd_pow q (Finset.mem_Icc.mp ha).1).trans (dvd_mul_left _ _))
      (hkv ▸ (Nat.pow_dvd_pow q (Finset.mem_Icc.mp hb).1).trans (dvd_mul_left _ _))) (by decide)

/-- For distinct primes `p ≠ q` and `2 ≤ ℓ`, `2 ≤ m`, the prime coprime graph of
`Multiplicative (ZMod (p ^ ℓ * q ^ m))` is a `(6, 1)`-graph. -/
theorem isKLGraph_primeCoprimeGraph_cyclic_prime_pow_mul_prime_pow {p q ℓ m : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) :
    (primeCoprimeGraph (Multiplicative (ZMod (p ^ ℓ * q ^ m)))).IsKLGraph 6 1 := by
  obtain ⟨e⟩ := primeCoprimeGraph_cyclic_prime_pow_mul_prime_pow_iso hp hq hpq hℓ hm
  have hp1 := Nat.sub_pos_of_lt hp.one_lt; have hq1 := Nat.sub_pos_of_lt hq.one_lt
  have hpsub := sub_pos_prime_pow hp hℓ; have hqsub := sub_pos_prime_pow hq hm
  refine (SimpleGraph.Iso.isKLGraph_iff e).mpr (isKLGraph_subst_top_zero_bot _ fun i ↦ ?_)
  fin_cases i
  · dsimp; have := hp.one_lt; have := hq.one_lt; omega
  · exact hpsub
  · exact hqsub
  · exact mul_pos hp1 hq1
  · exact mul_pos hpsub hq1
  · exact mul_pos hqsub hp1
  · exact mul_pos hpsub hqsub

/-- For pairwise distinct primes `p, q, r`, the prime coprime graph of
`Multiplicative (ZMod (p * q * r))` is isomorphic to the `cyclicThreePrimesBaseGraph`-substitution
of `K_{p+q+r-2}`, `E_{(p-1)(q-1)}`, `E_{(q-1)(r-1)}`, `E_{(p-1)(r-1)}`, and
`E_{(p-1)(q-1)(r-1)}`. -/
theorem primeCoprimeGraph_cyclic_three_primes_iso {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) :
    let ns : Fin 5 → ℕ :=
      ![p + q + r - 2, (p - 1) * (q - 1), (q - 1) * (r - 1),
        (p - 1) * (r - 1), (p - 1) * (q - 1) * (r - 1)]
    Nonempty (primeCoprimeGraph (Multiplicative (ZMod (p * q * r))) ≃g
      cyclicThreePrimesBaseGraph.subst (fun i : Fin 5 ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
        else (⊥ : SimpleGraph (Fin (ns i))))) := by
  intro ns
  have : NeZero (p * q * r) := ⟨mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
  have hp1 := hp.one_lt; have hq1 := hq.one_lt; have hr1 := hr.one_lt
  have hcop_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_qr : q.Coprime r := (Nat.coprime_primes hq hr).mpr hqr
  have hcop_pr : p.Coprime r := (Nat.coprime_primes hp hr).mpr hpr
  have hpq_gt : 1 < p * q := by nlinarith
  have hqr_gt : 1 < q * r := by nlinarith
  have hpr_gt : 1 < p * r := by nlinarith
  have hpqr_gt : 1 < p * q * r := by nlinarith
  have hpq_np : ¬ (p * q).Prime := Nat.not_prime_mul hp.ne_one hq.ne_one
  have hqr_np : ¬ (q * r).Prime := Nat.not_prime_mul hq.ne_one hr.ne_one
  have hpr_np : ¬ (p * r).Prime := Nat.not_prime_mul hp.ne_one hr.ne_one
  have hpqr_np : ¬ (p * q * r).Prime := Nat.not_prime_mul (by nlinarith) hr.ne_one
  let G := Multiplicative (ZMod (p * q * r))
  let S : Fin 5 → Set G
    | 0 => primeCoprimeDomSet G
    | 1 => {g : G | orderOf g = p * q}
    | 2 => {g : G | orderOf g = q * r}
    | 3 => {g : G | orderOf g = p * r}
    | 4 => {g : G | orderOf g = p * q * r}
  have hval_ne :
      (p * q ≠ q * r) ∧ (p * q ≠ p * r) ∧ (p * q ≠ p * q * r) ∧
      (q * r ≠ p * r) ∧ (q * r ≠ p * q * r) ∧ (p * r ≠ p * q * r) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hpr (Nat.mul_right_cancel hq.pos (by simpa [mul_comm] using h))
    · intro h; exact hqr (Nat.mul_left_cancel hp.pos h)
    · intro h
      exact hr.ne_one (Nat.mul_left_cancel (mul_pos hp.pos hq.pos) (by simpa using h)).symm
    · intro h; exact hpq.symm (Nat.mul_right_cancel hr.pos h)
    · intro h
      have h' : 1 * (q * r) = p * (q * r) := by calc
        1 * (q * r) = q * r := one_mul _
        _ = p * q * r := h
        _ = p * (q * r) := by ring
      exact hp.ne_one (Nat.mul_right_cancel (mul_pos hq.pos hr.pos) h').symm
    · intro h
      have h' : 1 * (p * r) = q * (p * r) := by calc
        1 * (p * r) = p * r := one_mul _
        _ = p * q * r := h
        _ = q * (p * r) := by ring
      exact hq.ne_one (Nat.mul_right_cancel (mul_pos hp.pos hr.pos) h').symm
  have hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := by
    refine pairwise_disjoint_domSet_parts S rfl (fun i hi g hg ↦ ?_) (fun i j hi hj hij ↦ ?_)
    · fin_cases i
      · exact absurd rfl hi
      · have hg' : orderOf g = p * q := hg
        exact not_mem_primeCoprimeDomSet_of_dvd hpq_gt hpq_np (by rw [hg'])
      · have hg' : orderOf g = q * r := hg
        exact not_mem_primeCoprimeDomSet_of_dvd hqr_gt hqr_np (by rw [hg'])
      · have hg' : orderOf g = p * r := hg
        exact not_mem_primeCoprimeDomSet_of_dvd hpr_gt hpr_np (by rw [hg'])
      · have hg' : orderOf g = p * q * r := hg
        exact not_mem_primeCoprimeDomSet_of_dvd hpqr_gt hpqr_np (by rw [hg'])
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
    ext g; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨d₁₂, d₃, hd₁₂, hd₃, heq1⟩ :=
      exists_dvd_and_dvd_of_dvd_mul (orderOf_multiplicative_zmod_dvd g)
    obtain ⟨d₁, d₂, hd₁, hd₂, heq2⟩ := exists_dvd_and_dvd_of_dvd_mul hd₁₂
    rcases (Nat.dvd_prime hp).mp hd₁ with hd₁_eq | hd₁_eq <;>
      rcases (Nat.dvd_prime hq).mp hd₂ with hd₂_eq | hd₂_eq <;>
      rcases (Nat.dvd_prime hr).mp hd₃ with hd₃_eq | hd₃_eq
    · exact ⟨0, mem_primeCoprimeDomSet_iff.mpr
        (Or.inl (by rw [heq1, heq2, hd₁_eq, hd₂_eq, hd₃_eq]; norm_num))⟩
    · exact ⟨0, mem_primeCoprimeDomSet_iff.mpr
        (Or.inr (by rw [heq1, heq2, hd₁_eq, hd₂_eq, hd₃_eq]; simpa using hr))⟩
    · exact ⟨0, mem_primeCoprimeDomSet_iff.mpr
        (Or.inr (by rw [heq1, heq2, hd₁_eq, hd₂_eq, hd₃_eq]; simpa using hq))⟩
    · exact ⟨2, by change orderOf g = q * r; rw [heq1, heq2, hd₁_eq, hd₂_eq, hd₃_eq, one_mul]⟩
    · exact ⟨0, mem_primeCoprimeDomSet_iff.mpr
        (Or.inr (by rw [heq1, heq2, hd₁_eq, hd₂_eq, hd₃_eq]; simpa using hp))⟩
    · exact ⟨3, by change orderOf g = p * r; rw [heq1, heq2, hd₁_eq, hd₂_eq, hd₃_eq, mul_one]⟩
    · exact ⟨1, by change orderOf g = p * q; rw [heq1, heq2, hd₁_eq, hd₂_eq, hd₃_eq, mul_one]⟩
    · exact ⟨4, by change orderOf g = p * q * r; rw [heq1, heq2, hd₁_eq, hd₂_eq, hd₃_eq]⟩
  have hcard : ∀ i, (S i).ncard = ns i := by
    intro i; fin_cases i
    · change (primeCoprimeDomSet G).ncard = p + q + r - 2
      rw [ncard_primeCoprimeDomSet_multiplicative_zmod,
        sum_domSet_three_primes hp hq hr hpq hqr hpr]
    · change {g : G | orderOf g = p * q}.ncard = (p - 1) * (q - 1)
      rw [ncard_orderSlice_multiplicative_zmod (mul_pos hp.pos hq.pos) ⟨r, by ring⟩,
        Nat.totient_mul hcop_pq, Nat.totient_prime hp, Nat.totient_prime hq]
    · change {g : G | orderOf g = q * r}.ncard = (q - 1) * (r - 1)
      rw [ncard_orderSlice_multiplicative_zmod (mul_pos hq.pos hr.pos) ⟨p, by ring⟩,
        Nat.totient_mul hcop_qr, Nat.totient_prime hq, Nat.totient_prime hr]
    · change {g : G | orderOf g = p * r}.ncard = (p - 1) * (r - 1)
      rw [ncard_orderSlice_multiplicative_zmod (mul_pos hp.pos hr.pos) ⟨q, by ring⟩,
        Nat.totient_mul hcop_pr, Nat.totient_prime hp, Nat.totient_prime hr]
    · change {g : G | orderOf g = p * q * r}.ncard = (p - 1) * (q - 1) * (r - 1)
      rw [ncard_orderSlice_multiplicative_zmod (mul_pos (mul_pos hp.pos hq.pos) hr.pos) dvd_rfl,
        Nat.totient_mul (hcop_pr.mul_left hcop_qr), Nat.totient_mul hcop_pq,
        Nat.totient_prime hp, Nat.totient_prime hq, Nat.totient_prime hr]
  have hind : ∀ i ≠ 0, (primeCoprimeGraph G).IsIndepSet (S i) := by
    intro i hi; fin_cases i
    · exact absurd rfl hi
    · exact isIndepSet_primeCoprimeGraph_orderSlice (not_one_or_prime_of_dvd hpq_gt hpq_np dvd_rfl)
    · exact isIndepSet_primeCoprimeGraph_orderSlice (not_one_or_prime_of_dvd hqr_gt hqr_np dvd_rfl)
    · exact isIndepSet_primeCoprimeGraph_orderSlice (not_one_or_prime_of_dvd hpr_gt hpr_np dvd_rfl)
    · exact isIndepSet_primeCoprimeGraph_orderSlice
        (not_one_or_prime_of_dvd hpqr_gt hpqr_np dvd_rfl)
  refine ⟨substIsoOfDomIndepPartition cyclicThreePrimesBaseGraph
    (fun j hj ↦ cyclicThreePrimesBaseGraph_adj.mpr ⟨hj, Or.inl rfl⟩)
    ns S rfl hdisj hcov hcard hind fun i j hi hj hij u hu v hv huv ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> (try exact absurd rfl hi) <;>
    (try exact absurd rfl hj) <;> (try exact absurd hij (by decide))
  · have hu' : orderOf u = p * q := hu; have hv' : orderOf v = q * r := hv
    exact iff_of_true (adj_primeCoprimeGraph_of_gcd_eq huv (by
      rw [hu', hv', mul_comm p q, Nat.gcd_mul_left, hcop_pr.gcd_eq_one, mul_one])
      (Or.inr hq)) (by decide)
  · have hu' : orderOf u = p * q := hu; have hv' : orderOf v = p * r := hv
    exact iff_of_true (adj_primeCoprimeGraph_of_gcd_eq huv (by
      rw [hu', hv', Nat.gcd_mul_left, hcop_qr.gcd_eq_one, mul_one]) (Or.inr hp)) (by decide)
  · have hu' : orderOf u = p * q := hu; have hv' : orderOf v = p * q * r := hv
    exact iff_of_false (not_adj_primeCoprimeGraph_of_dvd hpq_gt hpq_np
      (by rw [hu']) (by rw [hv']; exact dvd_mul_right (p * q) r)) (by decide)
  · have hu' : orderOf u = q * r := hu; have hv' : orderOf v = p * r := hv
    exact iff_of_true (adj_primeCoprimeGraph_of_gcd_eq huv (by
      rw [hu', hv', Nat.gcd_mul_right, hcop_pq.symm.gcd_eq_one, one_mul]) (Or.inr hr)) (by decide)
  · have hu' : orderOf u = q * r := hu; have hv' : orderOf v = p * q * r := hv
    exact iff_of_false (not_adj_primeCoprimeGraph_of_dvd hqr_gt hqr_np
      (by rw [hu']) (by rw [hv']; exact ⟨p, by ring⟩)) (by decide)
  · have hu' : orderOf u = p * r := hu; have hv' : orderOf v = p * q * r := hv
    exact iff_of_false (not_adj_primeCoprimeGraph_of_dvd hpr_gt hpr_np
      (by rw [hu']) (by rw [hv']; exact ⟨q, by ring⟩)) (by decide)

/-- For pairwise distinct primes `p, q, r`, the prime coprime graph of
`Multiplicative (ZMod (p * q * r))` is a `(4, 1)`-graph. -/
theorem isKLGraph_primeCoprimeGraph_cyclic_three_primes {p q r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) :
    (primeCoprimeGraph (Multiplicative (ZMod (p * q * r)))).IsKLGraph 4 1 := by
  obtain ⟨e⟩ := primeCoprimeGraph_cyclic_three_primes_iso hp hq hr hpq hqr hpr
  have hp1 := Nat.sub_pos_of_lt hp.one_lt; have hq1 := Nat.sub_pos_of_lt hq.one_lt
  have hr1 := Nat.sub_pos_of_lt hr.one_lt
  refine (SimpleGraph.Iso.isKLGraph_iff e).mpr (isKLGraph_subst_top_zero_bot _ fun i ↦ ?_)
  fin_cases i
  · dsimp; have := hp.one_lt; have := hq.one_lt; have := hr.one_lt; omega
  · exact mul_pos hp1 hq1
  · exact mul_pos hq1 hr1
  · exact mul_pos hp1 hr1
  · exact mul_pos (mul_pos hp1 hq1) hr1

/-! ### 5. Dihedral Groups `DihedralGroup n` -/

/-- For a prime `p`, the prime coprime graph of `DihedralGroup p` is isomorphic to `K_{2p}`. -/
theorem dihedral_primeCoprimeGraph_prime_iso {p : ℕ} (hp : p.Prime) :
    Nonempty (primeCoprimeGraph (DihedralGroup p) ≃g (⊤ : SimpleGraph (Fin (2 * p)))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact (nonempty_primeCoprimeGraph_iso_top_iff_isEPOGroup DihedralGroup.nat_card).mpr
    ((DihedralGroup.isEPOGroup_iff p).mpr (Or.inr hp))

/-- For a prime `p`, the prime coprime graph of `DihedralGroup p` is a `(0, 1)`-graph. -/
theorem dihedral_isKLGraph_primeCoprimeGraph_prime {p : ℕ} (hp : p.Prime) :
    (primeCoprimeGraph (DihedralGroup p)).IsKLGraph 0 1 :=
  isKLGraph_zero_one_of_eq_top
    (primeCoprimeGraph_eq_top_iff_isEPOGroup.mpr ((DihedralGroup.isEPOGroup_iff p).mpr (Or.inr hp)))

/-- For distinct primes `p ≠ q`, the prime coprime graph of `DihedralGroup (p * q)` is isomorphic
to `K_{pq + p + q - 1} ∨ E_{(p - 1)(q - 1)}`. -/
theorem dihedral_primeCoprimeGraph_mul_primes_iso {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    Nonempty (primeCoprimeGraph (DihedralGroup (p * q)) ≃g
      (⊤ : SimpleGraph (Fin (p * q + p + q - 1))).join
        (⊥ : SimpleGraph (Fin ((p - 1) * (q - 1))))) := by
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hcard : Nat.card (Multiplicative (ZMod (p * q))) = p * q := by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod (p * q)) ≃ ZMod (p * q)),
      Nat.card_zmod]
  obtain ⟨e⟩ := primeCoprimeGraph_card_mul_primes_cyclic_iso hp hq hpq hcard
  have := hp.one_lt; have := hq.one_lt
  exact ⟨((primeCoprimeGraphJoinIso (p * q)).trans
    (SimpleGraph.Iso.joinCongr e SimpleGraph.Iso.refl)).trans (joinTopBotJoinTopIso (by omega))⟩

/-- For distinct primes `p ≠ q`, the prime coprime graph of `DihedralGroup (p * q)` is a
`(1, 1)`-graph. -/
theorem dihedral_isKLGraph_primeCoprimeGraph_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    (primeCoprimeGraph (DihedralGroup (p * q))).IsKLGraph 1 1 := by
  obtain ⟨e⟩ := dihedral_primeCoprimeGraph_mul_primes_iso hp hq hpq
  have hp1 := hp.one_lt; have hq1 := hq.one_lt
  have : Nonempty (Fin (p * q + p + q - 1)) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nonempty (Fin ((p - 1) * (q - 1))) :=
    Fin.pos_iff_nonempty.mp (mul_pos (Nat.sub_pos_of_lt hp1) (Nat.sub_pos_of_lt hq1))
  exact (SimpleGraph.Iso.isKLGraph_iff e).mpr isKLGraph_one_one_join_top_bot

/-- For distinct primes `p ≠ q`, the prime coprime graph of `DihedralGroup (p * q)` is a split
graph. -/
theorem dihedral_isSplit_primeCoprimeGraph_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    (primeCoprimeGraph (DihedralGroup (p * q))).IsSplit :=
  (dihedral_isKLGraph_primeCoprimeGraph_mul_primes hp hq hpq).isSplit_of_one_one

/-- For a prime `p` and `2 ≤ m`, the prime coprime graph of `DihedralGroup (p ^ m)` is isomorphic
to `K_{p^m + p} ∨ E_{p^m - p}`. -/
theorem dihedral_primeCoprimeGraph_prime_pow_iso {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) :
    Nonempty (primeCoprimeGraph (DihedralGroup (p ^ m)) ≃g
      (⊤ : SimpleGraph (Fin (p ^ m + p))).join (⊥ : SimpleGraph (Fin (p ^ m - p)))) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  obtain ⟨e⟩ := primeCoprimeGraph_cyclic_prime_pow_iso hp hm
  exact ⟨((primeCoprimeGraphJoinIso (p ^ m)).trans
    (SimpleGraph.Iso.joinCongr e SimpleGraph.Iso.refl)).trans (joinTopBotJoinTopIso rfl)⟩

/-- For a prime `p` and `2 ≤ m`, the prime coprime graph of `DihedralGroup (p ^ m)` is a
`(1, 1)`-graph. -/
theorem dihedral_isKLGraph_primeCoprimeGraph_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) :
    (primeCoprimeGraph (DihedralGroup (p ^ m))).IsKLGraph 1 1 := by
  obtain ⟨e⟩ := dihedral_primeCoprimeGraph_prime_pow_iso hp hm
  have : Nonempty (Fin (p ^ m + p)) :=
    Fin.pos_iff_nonempty.mp (add_pos_of_nonneg_of_pos (Nat.zero_le _) hp.pos)
  have : Nonempty (Fin (p ^ m - p)) := Fin.pos_iff_nonempty.mp (sub_pos_prime_pow hp hm)
  exact (SimpleGraph.Iso.isKLGraph_iff e).mpr isKLGraph_one_one_join_top_bot

/-- For a prime `p` and `2 ≤ m`, the prime coprime graph of `DihedralGroup (p ^ m)` is a split
graph. -/
theorem dihedral_isSplit_primeCoprimeGraph_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) :
    (primeCoprimeGraph (DihedralGroup (p ^ m))).IsSplit :=
  (dihedral_isKLGraph_primeCoprimeGraph_prime_pow hp hm).isSplit_of_one_one

/-- For distinct primes `p ≠ q` and `2 ≤ m`, the prime coprime graph of
`DihedralGroup (p * q ^ m)` is isomorphic to the `cyclicPrimePrimePowBaseGraph`-substitution of
`K_{pq^m + p + q - 1}`, `E_{q^m - q}`, `E_{(p-1)(q-1)}`, and `E_{(p-1)(q^m - q)}`. -/
theorem dihedral_primeCoprimeGraph_prime_mul_prime_pow_iso {p q m : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hm : 2 ≤ m) :
    let ns : Fin 4 → ℕ :=
      ![p * q ^ m + p + q - 1, q ^ m - q, (p - 1) * (q - 1), (p - 1) * (q ^ m - q)]
    Nonempty (primeCoprimeGraph (DihedralGroup (p * q ^ m)) ≃g
      cyclicPrimePrimePowBaseGraph.subst (fun i : Fin 4 ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
        else (⊥ : SimpleGraph (Fin (ns i))))) := by
  intro ns
  have : NeZero (p * q ^ m) := ⟨mul_ne_zero hp.ne_zero (pow_ne_zero m hq.ne_zero)⟩
  obtain ⟨e⟩ := primeCoprimeGraph_cyclic_prime_mul_prime_pow_iso hp hq hpq hm
  have := hp.one_lt; have := hq.one_lt
  exact ⟨dihedralSubstTopZeroIso cyclicPrimePrimePowBaseGraph
    (fun j hj ↦ cyclicPrimePrimePowBaseGraph_adj.mpr ⟨hj, Or.inl rfl⟩)
    (by simp [ns]; omega) (fun j ↦ by fin_cases j <;> rfl) e⟩

/-- For distinct primes `p ≠ q` and `2 ≤ m`, the prime coprime graph of
`DihedralGroup (p * q ^ m)` is a `(3, 1)`-graph. -/
theorem dihedral_isKLGraph_primeCoprimeGraph_prime_mul_prime_pow {p q m : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hm : 2 ≤ m) :
    (primeCoprimeGraph (DihedralGroup (p * q ^ m))).IsKLGraph 3 1 := by
  obtain ⟨e⟩ := dihedral_primeCoprimeGraph_prime_mul_prime_pow_iso hp hq hpq hm
  have hp1 := Nat.sub_pos_of_lt hp.one_lt; have hq1 := Nat.sub_pos_of_lt hq.one_lt
  have hqsub := sub_pos_prime_pow hq hm
  refine (SimpleGraph.Iso.isKLGraph_iff e).mpr (isKLGraph_subst_top_zero_bot _ fun i ↦ ?_)
  fin_cases i
  · dsimp; have := hp.one_lt; have := hq.one_lt; omega
  · exact hqsub
  · exact mul_pos hp1 hq1
  · exact mul_pos hp1 hqsub

/-- For distinct primes `p ≠ q` and `2 ≤ ℓ`, `2 ≤ m`, the prime coprime graph of
`DihedralGroup (p ^ ℓ * q ^ m)` is isomorphic to the `cyclicPrimePowPrimePowBaseGraph`-substitution
of `K_{p^ℓ q^m + p + q - 1}`, `E_{p^ℓ - p}`, `E_{q^m - q}`, `E_{(p-1)(q-1)}`,
`E_{(q-1)(p^ℓ - p)}`, `E_{(p-1)(q^m - q)}`, and `E_{(p^ℓ - p)(q^m - q)}`. -/
theorem dihedral_primeCoprimeGraph_prime_pow_mul_prime_pow_iso {p q ℓ m : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) :
    let ns : Fin 7 → ℕ :=
      ![p ^ ℓ * q ^ m + p + q - 1, p ^ ℓ - p, q ^ m - q, (p - 1) * (q - 1),
        (q - 1) * (p ^ ℓ - p), (p - 1) * (q ^ m - q), (p ^ ℓ - p) * (q ^ m - q)]
    Nonempty (primeCoprimeGraph (DihedralGroup (p ^ ℓ * q ^ m)) ≃g
      cyclicPrimePowPrimePowBaseGraph.subst (fun i : Fin 7 ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
        else (⊥ : SimpleGraph (Fin (ns i))))) := by
  intro ns
  have : NeZero (p ^ ℓ * q ^ m) :=
    ⟨mul_ne_zero (pow_ne_zero ℓ hp.ne_zero) (pow_ne_zero m hq.ne_zero)⟩
  obtain ⟨e⟩ := primeCoprimeGraph_cyclic_prime_pow_mul_prime_pow_iso hp hq hpq hℓ hm
  have := hp.one_lt; have := hq.one_lt
  exact ⟨dihedralSubstTopZeroIso cyclicPrimePowPrimePowBaseGraph
    (fun j hj ↦ cyclicPrimePowPrimePowBaseGraph_adj.mpr ⟨hj, Or.inl rfl⟩)
    (by simp [ns]; omega) (fun j ↦ by fin_cases j <;> simp [ns, mul_comm]) e⟩

/-- For distinct primes `p ≠ q` and `2 ≤ ℓ`, `2 ≤ m`, the prime coprime graph of
`DihedralGroup (p ^ ℓ * q ^ m)` is a `(6, 1)`-graph. -/
theorem dihedral_isKLGraph_primeCoprimeGraph_prime_pow_mul_prime_pow {p q ℓ m : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hℓ : 2 ≤ ℓ) (hm : 2 ≤ m) :
    (primeCoprimeGraph (DihedralGroup (p ^ ℓ * q ^ m))).IsKLGraph 6 1 := by
  obtain ⟨e⟩ := dihedral_primeCoprimeGraph_prime_pow_mul_prime_pow_iso hp hq hpq hℓ hm
  have hp1 := Nat.sub_pos_of_lt hp.one_lt; have hq1 := Nat.sub_pos_of_lt hq.one_lt
  have hpsub := sub_pos_prime_pow hp hℓ; have hqsub := sub_pos_prime_pow hq hm
  refine (SimpleGraph.Iso.isKLGraph_iff e).mpr (isKLGraph_subst_top_zero_bot _ fun i ↦ ?_)
  fin_cases i
  · dsimp; have := hp.one_lt; have := hq.one_lt; omega
  · exact hpsub
  · exact hqsub
  · exact mul_pos hp1 hq1
  · exact mul_pos hq1 hpsub
  · exact mul_pos hp1 hqsub
  · exact mul_pos hpsub hqsub

/-- For pairwise distinct primes `p, q, r`, the prime coprime graph of `DihedralGroup (p * q * r)`
is isomorphic to the `cyclicThreePrimesBaseGraph`-substitution of `K_{pqr + p + q + r - 2}`,
`E_{(p-1)(q-1)}`, `E_{(q-1)(r-1)}`, `E_{(p-1)(r-1)}`, and `E_{(p-1)(q-1)(r-1)}`. -/
theorem dihedral_primeCoprimeGraph_three_primes_iso {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) :
    let ns : Fin 5 → ℕ :=
      ![p * q * r + p + q + r - 2, (p - 1) * (q - 1), (q - 1) * (r - 1),
        (p - 1) * (r - 1), (p - 1) * (q - 1) * (r - 1)]
    Nonempty (primeCoprimeGraph (DihedralGroup (p * q * r)) ≃g
      cyclicThreePrimesBaseGraph.subst (fun i : Fin 5 ↦
        if i = 0 then (⊤ : SimpleGraph (Fin (ns i)))
        else (⊥ : SimpleGraph (Fin (ns i))))) := by
  intro ns
  have : NeZero (p * q * r) := ⟨mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
  obtain ⟨e⟩ := primeCoprimeGraph_cyclic_three_primes_iso hp hq hr hpq hqr hpr
  have := hp.one_lt; have := hq.one_lt; have := hr.one_lt
  exact ⟨dihedralSubstTopZeroIso cyclicThreePrimesBaseGraph
    (fun j hj ↦ cyclicThreePrimesBaseGraph_adj.mpr ⟨hj, Or.inl rfl⟩)
    (by simp [ns]; omega) (fun j ↦ by fin_cases j <;> rfl) e⟩

/-- For pairwise distinct primes `p, q, r`, the prime coprime graph of `DihedralGroup (p * q * r)`
is a `(4, 1)`-graph. -/
theorem dihedral_isKLGraph_primeCoprimeGraph_three_primes {p q r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) :
    (primeCoprimeGraph (DihedralGroup (p * q * r))).IsKLGraph 4 1 := by
  obtain ⟨e⟩ := dihedral_primeCoprimeGraph_three_primes_iso hp hq hr hpq hqr hpr
  have hp1 := Nat.sub_pos_of_lt hp.one_lt; have hq1 := Nat.sub_pos_of_lt hq.one_lt
  have hr1 := Nat.sub_pos_of_lt hr.one_lt
  refine (SimpleGraph.Iso.isKLGraph_iff e).mpr (isKLGraph_subst_top_zero_bot _ fun i ↦ ?_)
  fin_cases i
  · dsimp; have := hp.one_lt; have := hq.one_lt; have := hr.one_lt; omega
  · exact mul_pos hp1 hq1
  · exact mul_pos hq1 hr1
  · exact mul_pos hp1 hr1
  · exact mul_pos (mul_pos hp1 hq1) hr1

end Papers.arxiv_2507_15993
