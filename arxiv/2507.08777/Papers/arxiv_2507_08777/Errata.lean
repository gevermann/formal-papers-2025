module

/- Source paper attribution (adapted work):
   Adapted from: Ha Thi Thu Hien and Thanh Vu,
   "Associated primes of the second power of closed neighborhood ideals of graphs",
   arXiv:2507.08777 (v1), https://arxiv.org/abs/2507.08777v1
   (DOI: 10.1142/S0219498827501878, J. Algebra Appl.).
   Copyright (c) 2025 Ha Thi Thu Hien and Thanh Vu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source paper; no endorsement by the original authors or licensors is implied. -/

public import PaperLib.Combinatorics.SimpleGraph.VertexDiamCritical
public import PaperLib.RingTheory.StanleyReisner.ClosedNeighborhood

import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes

/-!
# Boundary Counterexamples for Associated Primes of Squared Closed Neighborhood Ideals

This module formalizes concrete boundary counterexamples over an arbitrary field `k` for
three statement discrepancies in Ha Thi Thu Hien and Thanh Vu, *Associated primes of the
second power of closed neighborhood ideals of graphs* (`arXiv:2507.08777v1`), on canonical
finite nonempty `SimpleGraph` carriers satisfying the standing assumptions of the paper:

1. **Disconnected graphs with isolated vertices**: every nonempty finite edgeless graph
   `⊥ : SimpleGraph W` satisfies `idealOfVars W k ∈ Ass(S / NI(⊥)^2)` via a singleton
   monomial colon witness `{w₀}`. On `Fin 2` (`\overline{K_2}`) and on `Fin 6` for the
   disconnected graph `cycleFiveDisjointSingle` (`C_5 ⊔ K_1`, which has five edges and one
   isolated vertex), `idealOfVars` belongs to `Ass(S / NI(G)^2)` while `G` is disconnected
   with `G.ediam = ⊤`.
2. **Disconnected Kneser graphs in the range `1 ≤ m < n < 2m`**: for all integers
   `1 ≤ m < n < 2 * m`, the Kneser graph `kneserGraph (Fin n) m` is nonempty, nontrivial,
   edgeless (`= ⊥`), and disconnected, yet satisfies
   `idealOfVars _ k ∈ Ass(S / NI(K(n, m))^2)`. Specializing to `n = 3, m = 2` gives
   `K(3, 2) ≅ \overline{K_3}`, which satisfies `0 < m < n` and
   `idealOfVars _ k ∈ Ass(S / NI(K(3, 2))^2)` while `3 ≠ 3 * 2 - 1`.
3. **Single-vertex complete graph (`n = 1`)**: `(⊤ : SimpleGraph (Fin 1))` (`K_1`) is
   connected of diameter `0 ≤ 2` and satisfies `idealOfVars (Fin 1) k ∈ Ass(S / NI(K_1)^2)`
   with unique squarefree colon support `U = W = V(K_1)`, yet `K_1` is neither
   vertex-diameter-`2`-critical nor cycle-containing.

## Main declarations

- `Papers.arxiv_2507_08777.closedNeighborhoodIdeal_bot_sq_colon_singleton`,
  `Papers.arxiv_2507_08777.mem_associatedPrimes_closedNeighborhoodIdeal_bot_sq`: singleton
  monomial colon identity and maximal-ideal associated-prime membership for arbitrary nonempty
  finite edgeless graphs.
- `Papers.arxiv_2507_08777.bot_fin_two_not_connected_and_mem_associatedPrimes_sq`: disconnected
  two-vertex edgeless witness (`\overline{K_2}`) with infinite extended diameter.
- `Papers.arxiv_2507_08777.cycleFiveDisjointSingle`,
  `Papers.arxiv_2507_08777.cycleFiveDisjointSingle_def`,
  `Papers.arxiv_2507_08777.cycleFiveDisjointSingle_adj`,
  `Papers.arxiv_2507_08777.cycleFiveDisjointSingle_closedNeighborhoodIdeal_sq_colon`,
  `Papers.arxiv_2507_08777.cycleFiveDisjointSingle_not_connected_and_mem_associatedPrimes_sq`:
  six-vertex disconnected witness `C_5 ⊔ K_1` with nontrivial edge set and explicit five-variable
  colon witness.
- `Papers.arxiv_2507_08777.kneserGraph_eq_bot_of_lt_two_mul`,
  `Papers.arxiv_2507_08777.nontrivial_finset_card_eq_of_lt`,
  `Papers.arxiv_2507_08777.nonempty_finset_card_eq_of_lt`,
  `Papers.arxiv_2507_08777.kneserGraph_not_connected_and_mem_associatedPrimes_sq_of_lt_two_mul`,
  `Papers.arxiv_2507_08777.kneserGraph_fin_three_two_mem_associatedPrimes_sq`: disconnected
  Kneser regime `1 ≤ m < n < 2 * m` and concrete specialization at `K(3, 2)`.
- `Papers.arxiv_2507_08777.top_fin_one_mem_associatedPrimes_sq_and_not_isVertexDiamCritical_two`:
  single-vertex boundary witness `K_1` (`Fin 1`).

## Source correspondence

Corresponds to `associatedPrimes_closedNeighborhood.tex`
(`arXiv:2507.08777v1`):
- Section 1 (line 290), Proof of Proposition 2.9 (line 469), and Corollary 2.7
  (`\label{cor_diam_bound}`, line 444):
  `Papers.arxiv_2507_08777.mem_associatedPrimes_closedNeighborhoodIdeal_bot_sq`,
  `Papers.arxiv_2507_08777.bot_fin_two_not_connected_and_mem_associatedPrimes_sq`,
  `Papers.arxiv_2507_08777.cycleFiveDisjointSingle_not_connected_and_mem_associatedPrimes_sq`.
- Definition 2.12 (line 539) and Conjecture 2.14 (lines 560–562):
  `Papers.arxiv_2507_08777.kneserGraph_not_connected_and_mem_associatedPrimes_sq_of_lt_two_mul`,
  `Papers.arxiv_2507_08777.kneserGraph_fin_three_two_mem_associatedPrimes_sq`.
- Theorem 1.3 (`\label{thm_diam_2}`, line 298) and Lemma 2.6(iii) (`\label{lem_directed_cycle}`,
  line 418):
  `Papers.arxiv_2507_08777.top_fin_one_mem_associatedPrimes_sq_and_not_isVertexDiamCritical_two`.

## Formalization Notes

Documents three boundary statement discrepancies in `arXiv:2507.08777v1`:
1. Section 1 (line 290) and the proof of Proposition 2.9 (line 469) state that any simple graph
   `G` with `\mathfrak{m} ∈ \mathrm{Ass}(S / NI(G)^2)` must be connected (citing Nguyen–Vu,
   Theorem 1.1), and Corollary 2.7 (`\label{cor_diam_bound}`, line 444) states
   `\mathrm{diam}(G) ≤ 6` without assuming connectedness or absence of isolated vertices.
   Isolated vertices contribute linear variable generators to `NI(G)`, allowing disconnected
   graphs such as `\overline{K_2}` and `C_5 ⊔ K_1` to satisfy
   `\mathfrak{m} ∈ \mathrm{Ass}(S / NI(G)^2)` with infinite extended diameter (connectedness holds
   once `G` has no isolated vertices, or when `G` is assumed connected).
2. Conjecture 2.14 (lines 560–562) omits the connectivity range `n ≥ 2k + 1` noted in the
   preceding paragraph (line 558); in the disconnected range `1 ≤ k < n < 2k` permitted by
   Definition 2.12 (line 539), `K(n, k)` is edgeless on `\binom{n}{k} ≥ 2` vertices and satisfies
   `\mathfrak{m} ∈ \mathrm{Ass}(S / NI(K(n, k))^2)` (for example at `K(3, 2)`).
3. Theorem 1.3 (`\label{thm_diam_2}`, line 298) and Lemma 2.6(iii) (`\label{lem_directed_cycle}`,
   line 418) require `|V(G)| ≥ 2` (nontrivial vertex set): on `K_1` (`n = 1`), `NI(K_1) = (x_1)`
   gives `(NI(K_1)^2 : x_1) = \mathfrak{m}` with `\mathrm{diam}(K_1) = 0 ≤ 2`, while `K_1` is
   neither vertex-diameter-`2`-critical nor cycle-containing.
-/

public section

namespace Papers.arxiv_2507_08777

open SimpleGraph

/-! ### 1. Edgeless Graphs and Disconnected Counterexamples -/

section DisconnectedCounterexamples

private lemma not_connected_bot_of_nontrivial {W : Type*} [Nontrivial W] :
    ¬ (⊥ : SimpleGraph W).Connected := by
  intro hconn
  obtain ⟨u, v, huv⟩ := exists_pair_ne W
  obtain ⟨p⟩ := hconn.preconnected u v
  cases p with
  | nil => exact huv rfl
  | cons hadj _ => exact hadj

private lemma not_ediam_le_of_eq_top {W : Type*} {G : SimpleGraph W}
    (htop : G.ediam = ⊤) (d : ℕ) : ¬ G.ediam ≤ d := by
  rw [htop, top_le_iff]
  exact ENat.natCast_ne_top d

/-- Over any nontrivial commutative semiring `R` and finite type `W`, the colon of
`(⊥ : SimpleGraph W).closedNeighborhoodIdeal R ^ 2` by the singleton variable monomial at any
vertex `w₀ : W` equals `MvPolynomial.idealOfVars W R`. -/
theorem closedNeighborhoodIdeal_bot_sq_colon_singleton
    (R : Type*) [CommSemiring R] [Nontrivial R] {W : Type*} [Finite W] (w₀ : W) :
    ((⊥ : SimpleGraph W).closedNeighborhoodIdeal R ^ 2).colon
        ({MvPolynomial.squarefreeMonomial R ({w₀} : Finset W)} :
          Set (MvPolynomial W R)) =
      MvPolynomial.idealOfVars W R := by
  rw [colon_singleton_squarefreeMonomial_eq_idealOfVars_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro u v hdisj hsub
    rw [closedNeighborSet_bot, closedNeighborSet_bot] at hdisj hsub
    rw [Finset.coe_singleton] at hsub
    have hu : u = w₀ := Set.mem_singleton_iff.mp (hsub (Or.inl rfl))
    have hv : v = w₀ := Set.mem_singleton_iff.mp (hsub (Or.inr rfl))
    subst hu hv
    exact Set.disjoint_left.mp hdisj rfl rfl
  · intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    refine ⟨i, i, ?_, ?_⟩
    · rw [closedNeighborSet_bot, Set.inter_self]
    · rw [closedNeighborSet_bot, Set.union_self, Finset.coe_singleton]
  · intro j hj
    rw [Finset.mem_singleton] at hj
    refine ⟨j, w₀, ?_, ?_⟩
    · rw [closedNeighborSet_bot, closedNeighborSet_bot]
      exact Set.disjoint_singleton.mpr hj
    · rw [closedNeighborSet_bot, closedNeighborSet_bot, Finset.coe_singleton]
      intro x hx
      rcases hx with rfl | rfl <;> simp

/-- Over any field `k` and nonempty finite vertex type `W`, the homogeneous maximal ideal
`MvPolynomial.idealOfVars W k` is an associated prime of
`MvPolynomial W k ⧸ (⊥ : SimpleGraph W).closedNeighborhoodIdeal k ^ 2`. -/
theorem mem_associatedPrimes_closedNeighborhoodIdeal_bot_sq
    (k : Type*) [Field k] {W : Type*} [Finite W] [Nonempty W] :
    MvPolynomial.idealOfVars W k ∈
      associatedPrimes (MvPolynomial W k)
        (MvPolynomial W k ⧸ (⊥ : SimpleGraph W).closedNeighborhoodIdeal k ^ 2) := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  rw [((⊥ : SimpleGraph W).isSquarefreeMonomialIdeal_closedNeighborhoodIdeal
    k).isAssociatedPrime_idealOfVars_sq_iff]
  exact ⟨{w₀}, closedNeighborhoodIdeal_bot_sq_colon_singleton k w₀⟩

/-- On two vertices (`Fin 2`), the edgeless graph `⊥ : SimpleGraph (Fin 2)` (`\overline{K_2}`) is
disconnected with `ediam = ⊤` (in particular `¬ ediam ≤ 6`), while over every field `k` its
squared closed neighborhood ideal has `MvPolynomial.idealOfVars (Fin 2) k` as an associated
prime. -/
theorem bot_fin_two_not_connected_and_mem_associatedPrimes_sq (k : Type*) [Field k] :
    ¬ (⊥ : SimpleGraph (Fin 2)).Connected ∧
      (⊥ : SimpleGraph (Fin 2)).ediam = ⊤ ∧
      ¬ (⊥ : SimpleGraph (Fin 2)).ediam ≤ 6 ∧
      MvPolynomial.idealOfVars (Fin 2) k ∈
        associatedPrimes (MvPolynomial (Fin 2) k)
          (MvPolynomial (Fin 2) k ⧸
            (⊥ : SimpleGraph (Fin 2)).closedNeighborhoodIdeal k ^ 2) := by
  have hnc : ¬ (⊥ : SimpleGraph (Fin 2)).Connected := not_connected_bot_of_nontrivial
  have htop : (⊥ : SimpleGraph (Fin 2)).ediam = ⊤ := ediam_eq_top_of_not_connected hnc
  exact ⟨hnc, htop, not_ediam_le_of_eq_top htop 6,
    mem_associatedPrimes_closedNeighborhoodIdeal_bot_sq k⟩

/-- The six-vertex simple graph `C_5 ⊔ K_1` on `Fin 6` in which vertices `0, 1, 2, 3, 4` form a
`5`-cycle and vertex `5` is isolated. -/
def cycleFiveDisjointSingle : SimpleGraph (Fin 6) where
  Adj u v := u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)
  symm.symm _ _ h := ⟨h.2.1, h.1, h.2.2.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Definitional unfolding of adjacency in `Papers.arxiv_2507_08777.cycleFiveDisjointSingle`. -/
theorem cycleFiveDisjointSingle_def :
    cycleFiveDisjointSingle.Adj = fun u v : Fin 6 ↦
      u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val) := by
  rfl

/-- Adjacency characterization in `Papers.arxiv_2507_08777.cycleFiveDisjointSingle`. -/
@[scoped simp] theorem cycleFiveDisjointSingle_adj (u v : Fin 6) :
    cycleFiveDisjointSingle.Adj u v ↔
      u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val) :=
  Iff.rfl

/-- Decidable adjacency instance for `Papers.arxiv_2507_08777.cycleFiveDisjointSingle`. -/
local instance instDecidableRelCycleFiveDisjointSingleAdj :
    DecidableRel cycleFiveDisjointSingle.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)))

/-- Over any nontrivial commutative semiring `R`, the colon of
`cycleFiveDisjointSingle.closedNeighborhoodIdeal R ^ 2` by the product of the five `5`-cycle
variables `Finset.univ.erase 5` equals `MvPolynomial.idealOfVars (Fin 6) R`. -/
theorem cycleFiveDisjointSingle_closedNeighborhoodIdeal_sq_colon
    (R : Type*) [CommSemiring R] [Nontrivial R] :
    (cycleFiveDisjointSingle.closedNeighborhoodIdeal R ^ 2).colon
        ({MvPolynomial.squarefreeMonomial R (Finset.univ.erase (5 : Fin 6))} :
          Set (MvPolynomial (Fin 6) R)) =
      MvPolynomial.idealOfVars (Fin 6) R := by
  rw [colon_singleton_squarefreeMonomial_eq_idealOfVars_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro u v hdisj hsub
    by_cases hu5 : u = 5
    · subst hu5
      have hmem : (5 : Fin 6) ∈ (Finset.univ.erase 5 : Finset (Fin 6)) :=
        Finset.mem_coe.mp (hsub (Or.inl (cycleFiveDisjointSingle.self_mem_closedNeighborSet 5)))
      exact Finset.notMem_erase 5 Finset.univ hmem
    · by_cases hv5 : v = 5
      · subst hv5
        have hmem : (5 : Fin 6) ∈ (Finset.univ.erase 5 : Finset (Fin 6)) :=
          Finset.mem_coe.mp (hsub (Or.inr (cycleFiveDisjointSingle.self_mem_closedNeighborSet 5)))
        exact Finset.notMem_erase 5 Finset.univ hmem
      · have hex : ∃ w : Fin 6,
            (w = u ∨ cycleFiveDisjointSingle.Adj u w) ∧
              (w = v ∨ cycleFiveDisjointSingle.Adj v w) := by
          clear hdisj hsub
          revert u v hu5 hv5
          decide
        obtain ⟨w, hwu, hwv⟩ := hex
        exact Set.disjoint_left.mp hdisj
          ((cycleFiveDisjointSingle.mem_closedNeighborSet u w).mpr hwu)
          ((cycleFiveDisjointSingle.mem_closedNeighborSet v w).mpr hwv)
  · intro i hi
    have hi_lt : i.val < 5 := by
      have hi_ne : i ≠ 5 := (Finset.mem_erase.mp hi).1
      omega
    refine ⟨⟨(i.val + 4) % 5, by omega⟩, ⟨(i.val + 1) % 5, by omega⟩, ?_, ?_⟩
    · rw [Set.ext_iff]
      simp only [Set.mem_inter_iff, mem_closedNeighborSet, Set.mem_singleton_iff]
      revert i hi hi_lt
      decide
    · rw [Set.subset_def]
      simp only [Set.mem_union, mem_closedNeighborSet, Finset.mem_coe]
      revert i hi hi_lt
      decide
  · intro j hj
    have hj5 : j = 5 := by fin_cases j <;> simp_all
    subst hj5
    refine ⟨0, 5, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro w hwu hwv
      rw [mem_closedNeighborSet] at hwu hwv
      revert w hwu hwv
      decide
    · intro w _
      by_cases hw5 : w = 5
      · subst hw5
        exact Set.mem_insert 5 _
      · exact Set.mem_insert_of_mem 5 (Finset.mem_coe.mpr
          (Finset.mem_erase.mpr ⟨hw5, Finset.mem_univ w⟩))

/-- Over every field `k`, the disconnected six-vertex graph `cycleFiveDisjointSingle` (`C_5 ⊔ K_1`)
has `ediam = ⊤` (in particular `¬ ediam ≤ 6`), satisfies
`(NI(G)^2 : x_{V \setminus \{5\}}) = \mathfrak{m}`, and has `MvPolynomial.idealOfVars (Fin 6) k`
as an associated prime of
`MvPolynomial (Fin 6) k ⧸ cycleFiveDisjointSingle.closedNeighborhoodIdeal k ^ 2`. -/
theorem cycleFiveDisjointSingle_not_connected_and_mem_associatedPrimes_sq
    (k : Type*) [Field k] :
    ¬ cycleFiveDisjointSingle.Connected ∧
      cycleFiveDisjointSingle.ediam = ⊤ ∧
      ¬ cycleFiveDisjointSingle.ediam ≤ 6 ∧
      (cycleFiveDisjointSingle.closedNeighborhoodIdeal k ^ 2).colon
          ({MvPolynomial.squarefreeMonomial k (Finset.univ.erase (5 : Fin 6))} :
            Set (MvPolynomial (Fin 6) k)) =
        MvPolynomial.idealOfVars (Fin 6) k ∧
      MvPolynomial.idealOfVars (Fin 6) k ∈
        associatedPrimes (MvPolynomial (Fin 6) k)
          (MvPolynomial (Fin 6) k ⧸
            cycleFiveDisjointSingle.closedNeighborhoodIdeal k ^ 2) := by
  have hnc : ¬ cycleFiveDisjointSingle.Connected := by
    intro hconn
    obtain ⟨p⟩ := hconn.preconnected 5 0
    cases p with
    | cons hadj _ =>
      rw [cycleFiveDisjointSingle_adj] at hadj
      omega
  have htop : cycleFiveDisjointSingle.ediam = ⊤ := ediam_eq_top_of_not_connected hnc
  have hcol := cycleFiveDisjointSingle_closedNeighborhoodIdeal_sq_colon k
  have hassoc :
      MvPolynomial.idealOfVars (Fin 6) k ∈
        associatedPrimes (MvPolynomial (Fin 6) k)
          (MvPolynomial (Fin 6) k ⧸
            cycleFiveDisjointSingle.closedNeighborhoodIdeal k ^ 2) := by
    rw [(cycleFiveDisjointSingle.isSquarefreeMonomialIdeal_closedNeighborhoodIdeal
      k).isAssociatedPrime_idealOfVars_sq_iff]
    exact ⟨Finset.univ.erase 5, hcol⟩
  exact ⟨hnc, htop, not_ediam_le_of_eq_top htop 6, hcol, hassoc⟩

end DisconnectedCounterexamples

/-! ### 2. Disconnected Kneser Graphs in the Range `1 ≤ m < n < 2 * m` -/

section DisconnectedKneser

/-- Whenever `n < 2 * m`, the Kneser graph `kneserGraph (Fin n) m` is edgeless (`= ⊥`). -/
theorem kneserGraph_eq_bot_of_lt_two_mul {n m : ℕ} (h : n < 2 * m) :
    kneserGraph (Fin n) m = ⊥ :=
  kneserGraph_eq_bot_of_card_lt_two_mul (by simpa using h)

/-- Whenever `1 ≤ m` and `m < n`, the vertex type `{s : Finset (Fin n) // s.card = m}` of
`kneserGraph (Fin n) m` has at least two distinct elements. -/
theorem nontrivial_finset_card_eq_of_lt {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    Nontrivial {s : Finset (Fin n) // s.card = m} := by
  rw [← Fintype.one_lt_card_iff_nontrivial, card_finset_card_eq, Fintype.card_fin]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
  have h1 : 0 < n'.choose m' := Nat.choose_pos (by omega)
  have h2 : 0 < n'.choose (m' + 1) := Nat.choose_pos (by omega)
  omega

/-- Whenever `1 ≤ m` and `m < n`, the vertex type `{s : Finset (Fin n) // s.card = m}` of
`kneserGraph (Fin n) m` is nonempty. -/
theorem nonempty_finset_card_eq_of_lt {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    Nonempty {s : Finset (Fin n) // s.card = m} := by
  have : Nontrivial {s : Finset (Fin n) // s.card = m} :=
    nontrivial_finset_card_eq_of_lt hm hmn
  infer_instance

/-- Over every field `k`, for all integers `n, m` satisfying `1 ≤ m`, `m < n`, and `n < 2 * m`,
the Kneser graph `kneserGraph (Fin n) m` has `MvPolynomial.idealOfVars _ k` as an associated prime
of `MvPolynomial _ k ⧸ (kneserGraph (Fin n) m).closedNeighborhoodIdeal k ^ 2` and is
disconnected. -/
theorem kneserGraph_not_connected_and_mem_associatedPrimes_sq_of_lt_two_mul
    (k : Type*) [Field k] {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hn : n < 2 * m) :
    MvPolynomial.idealOfVars {s : Finset (Fin n) // s.card = m} k ∈
        associatedPrimes (MvPolynomial {s : Finset (Fin n) // s.card = m} k)
          (MvPolynomial {s : Finset (Fin n) // s.card = m} k ⧸
            (kneserGraph (Fin n) m).closedNeighborhoodIdeal k ^ 2) ∧
      ¬ (kneserGraph (Fin n) m).Connected := by
  have : Nontrivial {s : Finset (Fin n) // s.card = m} :=
    nontrivial_finset_card_eq_of_lt hm hmn
  rw [kneserGraph_eq_bot_of_lt_two_mul hn]
  exact ⟨mem_associatedPrimes_closedNeighborhoodIdeal_bot_sq k,
    not_connected_bot_of_nontrivial⟩

/-- Concrete Kneser counterexample at `n = 3, m = 2` (`K(3, 2) ≅ \overline{K_3}`): over every
field `k`, `MvPolynomial.idealOfVars _ k` is an associated prime of
`MvPolynomial _ k ⧸ (kneserGraph (Fin 3) 2).closedNeighborhoodIdeal k ^ 2`, whereas
`¬ (2 ≤ 2 ∧ 3 = 3 * 2 - 1)`. -/
theorem kneserGraph_fin_three_two_mem_associatedPrimes_sq (k : Type*) [Field k] :
    MvPolynomial.idealOfVars {s : Finset (Fin 3) // s.card = 2} k ∈
        associatedPrimes (MvPolynomial {s : Finset (Fin 3) // s.card = 2} k)
          (MvPolynomial {s : Finset (Fin 3) // s.card = 2} k ⧸
            (kneserGraph (Fin 3) 2).closedNeighborhoodIdeal k ^ 2) ∧
      ¬ (2 ≤ 2 ∧ 3 = 3 * 2 - 1) :=
  ⟨(kneserGraph_not_connected_and_mem_associatedPrimes_sq_of_lt_two_mul k
      (by omega) (by omega) (by omega)).1,
    by omega⟩

end DisconnectedKneser

/-! ### 3. Single-Vertex Boundary Counterexample (`⊤ : SimpleGraph (Fin 1)`) -/

section SingleVertexCounterexample

/-- On one vertex (`Fin 1`), the complete graph `(⊤ : SimpleGraph (Fin 1))` (`K_1`) is connected
with extended diameter `0` (so `ediam ≤ 2` and `diam ≤ 2`) and over every field `k` has
`MvPolynomial.idealOfVars (Fin 1) k` as an associated prime of
`MvPolynomial (Fin 1) k ⧸ (⊤ : SimpleGraph (Fin 1)).closedNeighborhoodIdeal k ^ 2`, yet `K_1` is
not vertex-diameter-`2`-critical and admits no cycle walk. -/
theorem top_fin_one_mem_associatedPrimes_sq_and_not_isVertexDiamCritical_two
    (k : Type*) [Field k] :
    (⊤ : SimpleGraph (Fin 1)).Connected ∧
      (⊤ : SimpleGraph (Fin 1)).ediam = 0 ∧
      (⊤ : SimpleGraph (Fin 1)).ediam ≤ 2 ∧
      (⊤ : SimpleGraph (Fin 1)).diam ≤ 2 ∧
      MvPolynomial.idealOfVars (Fin 1) k ∈
        associatedPrimes (MvPolynomial (Fin 1) k)
          (MvPolynomial (Fin 1) k ⧸
            (⊤ : SimpleGraph (Fin 1)).closedNeighborhoodIdeal k ^ 2) ∧
      ¬ (⊤ : SimpleGraph (Fin 1)).IsVertexDiamCritical 2 ∧
      ∀ (v : Fin 1) (p : (⊤ : SimpleGraph (Fin 1)).Walk v v), ¬ p.IsCycle := by
  have hconn : (⊤ : SimpleGraph (Fin 1)).Connected :=
    ⟨fun u v ↦ ⟨Subsingleton.elim u v ▸ Walk.nil⟩⟩
  have hediam : (⊤ : SimpleGraph (Fin 1)).ediam = 0 := ediam_eq_zero_of_subsingleton
  have hdiam : (⊤ : SimpleGraph (Fin 1)).diam ≤ 2 := by
    rw [diam, hediam]
    decide
  have htop_eq_bot : (⊤ : SimpleGraph (Fin 1)) = ⊥ := by
    ext u v
    simp [Subsingleton.elim u v]
  have hassoc :
      MvPolynomial.idealOfVars (Fin 1) k ∈
        associatedPrimes (MvPolynomial (Fin 1) k)
          (MvPolynomial (Fin 1) k ⧸
            (⊤ : SimpleGraph (Fin 1)).closedNeighborhoodIdeal k ^ 2) := by
    rw [htop_eq_bot]
    exact mem_associatedPrimes_closedNeighborhoodIdeal_bot_sq k
  refine ⟨hconn, hediam, hediam ▸ zero_le, hdiam, hassoc,
    not_isVertexDiamCritical_two_top_fin_one, fun v p hp ↦ ?_⟩
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons hadj _ => exact hadj (Subsingleton.elim _ _)

end SingleVertexCounterexample

end Papers.arxiv_2507_08777
