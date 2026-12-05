module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Katz, Xiaopan Lian, Alexandru
   Malekshahian, Andrey Shapiro, "A linear upper bound for zero-sum Ramsey numbers of bounded
   degree graphs", arXiv:2512.17790 (v2), https://arxiv.org/abs/2512.17790. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2512_17790.Blueprints

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_17790.BlueprintGreedy

/-!
# Blueprint Vertex Partition and Source Discrepancies (Section 4)

Formalization of `Proposition \ref{K_partition}` (`exists_blueprint_pool_and_partition`),
the decomposition of `P0.parts` (`parts_eq_nonBlueprintParts_union`), and explicit
counterexamples for the missing hypotheses in the source (`arXiv:2512.17790`, Section 4). All
results are proved under standard Lean axioms.

## Source correspondence

- `\label{K_partition}`: `exists_blueprint_pool_and_partition`,
  `parts_eq_nonBlueprintParts_union`.

## Formalization notes

1. `\label{K_partition}` is stated in the source without lower bounds on `Δ` or `e(G)`.
   - At `Δ = 1`, `G = ⊤ : SimpleGraph (Fin 2)` has `maxDegree = 1`, yet every partition of
     `Fin 2` has a part of size at least `1 = Δ^2`, refuting `|π| < Δ^2`
     (`erratum_delta_one_counterexample`).
   - Even with `Δ = 3`, the 6-vertex graph `triangleWithPendants` (triangle `{0, 1, 2}` with
     pendant edges `0-5`, `1-4`, `2-3`, `e(G) = 6`, `κ' = κ = 3`) admits no valid `(K, P0)`
     satisfying (i)–(iv) (`erratum_small_graph_counterexample`).
2. In the source proof of `\label{K_partition}`, `(n / (2Δ^4) - 2Δ^3) / (2Δ^2)` equals
   `(n - 4Δ^7) / (4Δ^6)` rather than `(n - 2Δ^7) / (4Δ^6)`, which is at least `n / (5Δ^6)` for
   `n ≥ 20Δ^7`. Accordingly, `exists_blueprint_pool_and_partition` includes `2 ≤ Δ` and
   `20 * Δ ^ 7 ≤ Fintype.card G.edgeSet`.
-/

public section

namespace Papers.arxiv_2512_17790

open SimpleGraph Finset

/-! ### 1. Repaired Pool and Partition Construction (`Proposition \ref{K_partition}`) -/

private noncomputable def splitIntoKappaBlocks {V : Type*} [DecidableEq V] (κ : ℕ) (hκ : 0 < κ)
    (A : Finset V) : Finset (Finset V) × Finset V :=
  if h : κ ≤ #A then
    let B := (Finset.exists_subset_card_eq h).choose
    let recRes := splitIntoKappaBlocks κ hκ (A \ B)
    (insert B recRes.1, recRes.2)
  else (∅, A)
termination_by A.card
decreasing_by
  have hs := (Finset.exists_subset_card_eq h).choose_spec
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hs.1, hs.2]; omega

private lemma splitIntoKappaBlocks_spec {V : Type*} [DecidableEq V] (κ : ℕ) (hκ : 0 < κ)
    (A : Finset V) :
    let res := splitIntoKappaBlocks κ hκ A
    (∀ B ∈ res.1, B ⊆ A ∧ #B = κ ∧ B.Nonempty) ∧
      res.2 ⊆ A ∧ #res.2 < κ ∧ (res.1 : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ B ∈ res.1, Disjoint B res.2) ∧ res.1.biUnion id ∪ res.2 = A := by
  unfold splitIntoKappaBlocks
  split_ifs with h
  · set B := (Finset.exists_subset_card_eq h).choose
    have hBs := (Finset.exists_subset_card_eq h).choose_spec
    have ih := splitIntoKappaBlocks_spec κ hκ (A \ B)
    dsimp only at ih ⊢
    rcases ih with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun C hC ↦ ?_, h2.trans Finset.sdiff_subset, h3, ?_, fun C hC ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hC with rfl | hC
      exacts [⟨hBs.1, hBs.2, Finset.card_pos.mp (hBs.2 ▸ hκ)⟩,
        ⟨(h1 C hC).1.trans Finset.sdiff_subset, (h1 C hC).2⟩]
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      refine ⟨h4, fun C hC _ ↦ ?_⟩
      dsimp only [id_eq]
      exact disjoint_sdiff_self_right.mono_right (h1 C hC).1
    · rcases Finset.mem_insert.mp hC with rfl | hC
      exacts [disjoint_sdiff_self_right.mono_right h2, h5 C hC]
    · rw [Finset.biUnion_insert, Finset.union_assoc, h6, id_eq,
        Finset.union_sdiff_of_subset hBs.1]
  · exact ⟨fun _ hB ↦ by simp at hB, Subset.rfl, Nat.lt_of_not_le h, by simp,
      fun _ hB ↦ by simp at hB, by simp⟩
termination_by A.card
decreasing_by
  have hs := (Finset.exists_subset_card_eq h).choose_spec
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hs.1, hs.2]; omega

private lemma pairwiseDisjoint_union_of_subset {V : Type*} [DecidableEq V]
    {C₁ C₂ : Finset (Finset V)} {A₁ A₂ : Finset V}
    (h₁ : (C₁ : Set (Finset V)).PairwiseDisjoint id)
    (h₂ : (C₂ : Set (Finset V)).PairwiseDisjoint id)
    (hs₁ : ∀ π ∈ C₁, π ⊆ A₁) (hs₂ : ∀ π ∈ C₂, π ⊆ A₂) (hd : Disjoint A₁ A₂) :
    ((C₁ ∪ C₂ : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
  rw [Finset.coe_union]
  exact h₁.union h₂ fun π₁ hπ₁ π₂ hπ₂ _ ↦ hd.mono (hs₁ π₁ hπ₁) (hs₂ π₂ hπ₂)

/-- Repaired `Proposition \ref{K_partition}`: for any finite graph `G` with `G.maxDegree ≤ Δ`,
`2 ≤ Δ`, and `20 * Δ ^ 7 ≤ Fintype.card G.edgeSet`, there exist a most common edge degree-gcd
`κ'`, a pairwise non-overlapping blueprint-pair pool `K`, and a vertex partition `P0` satisfying
conditions (i)–(vi) with `u ≠ v` in (iv)/(v). -/
theorem exists_blueprint_pool_and_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hdeg : G.maxDegree ≤ Δ) (hn : 20 * Δ ^ 7 ≤ Fintype.card G.edgeSet) :
    ∃ (κ' : ℕ) (K : Finset (BlueprintPair G)) (P0 : Finpartition (Finset.univ : Finset V)),
      let κ := Nat.gcd κ' (Fintype.card G.edgeSet)
      1 ≤ κ' ∧ κ' ≤ Δ ∧ 1 ≤ κ ∧ κ ≤ Δ ∧ κ ∣ κ' ∧ κ ∣ Fintype.card G.edgeSet ∧
      (∀ c : ℕ, #(G.edgeFinset.filter fun e ↦ edgeDegreeGcd G e = c) ≤
        #(G.edgeFinset.filter fun e ↦ edgeDegreeGcd G e = κ')) ∧
      Fintype.card G.edgeSet ≤ Δ * #(G.edgeFinset.filter fun e ↦ edgeDegreeGcd G e = κ') ∧
      Fintype.card G.edgeSet ≤ 5 * Δ ^ 6 * #K ∧
      (∀ p ∈ K, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ ∧ Nat.gcd p.type₁ p.type₂ = κ' ∧
        Nat.gcd (Nat.gcd p.type₁ p.type₂) (Fintype.card G.edgeSet) = κ) ∧
      (K : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping ∧
      (∀ π ∈ P0.parts, κ ∣ ∑ u ∈ π, G.degree u) ∧
      (∀ p ∈ K, ∀ q ∈ K, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
        Disjoint (P0.part u) (P0.part v)) ∧
      (∀ p ∈ K, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ ∧
        ∀ q ∈ K, Disjoint (P0.part u \ {u}) q.vertices) ∧
      (∀ p ∈ K, ∀ u ∈ p.iota, P0.part u = {u}) ∧
      (∀ π ∈ P0.parts, #π < Δ ^ 2) := by
  obtain ⟨κ', hκ'_pos, hκ'_le, hκ'_max, hκ'_avg⟩ :=
    exists_most_common_edgeDegreeGcd G (by omega) hdeg
  set n := Fintype.card G.edgeSet
  set κ := Nat.gcd κ' n
  have hκ_pos : 1 ≤ κ := Nat.gcd_pos_of_pos_left _ hκ'_pos
  have hκ_le : κ ≤ Δ := (Nat.gcd_le_left _ hκ'_pos).trans hκ'_le
  have hκ_dvd_κ' : κ ∣ κ' := Nat.gcd_dvd_left _ _
  have hκ_dvd_n : κ ∣ n := Nat.gcd_dvd_right _ _
  obtain ⟨K'', hK''_pw, hK''_gcd, hK''_card⟩ :=
    exists_maximal_nonOverlapping_pool G hdeg (κ' := κ')
  obtain ⟨K, used, parts, partMap, hK_sub, hK''_bound, hused_eq, hparts_pw, hparts_empty,
      hparts_prop, hparts_deg_or_singleton, hzeta_prop⟩ :=
    exists_greedy_blueprint_pool G hΔ hdeg hκ_pos hκ_le hκ_dvd_κ' K'' hK''_pw hK''_gcd
  have hK_dvd : ∀ p ∈ K, κ ∣ p.type₁ ∧ κ ∣ p.type₂ := fun p hp ↦
    ⟨hκ_dvd_κ'.trans (hK''_gcd p (hK_sub hp) ▸ Nat.gcd_dvd_left _ _),
      hκ_dvd_κ'.trans (hK''_gcd p (hK_sub hp) ▸ Nat.gcd_dvd_right _ _)⟩
  have hK_card : n ≤ 5 * Δ ^ 6 * #K := by
    have h1 : n ≤ 2 * Δ ^ 4 * #K'' :=
      (hκ'_avg.trans (Nat.mul_le_mul_left Δ hK''_card)).trans_eq (by ring)
    have h3 : n ≤ 2 * Δ ^ 4 * (2 * Δ ^ 3 + 2 * Δ ^ 2 * #K) :=
      h1.trans (Nat.mul_le_mul_left (2 * Δ ^ 4) hK''_bound)
    have h4 : 5 * n ≤ 20 * Δ ^ 7 + 20 * Δ ^ 6 * #K := by
      calc
        5 * n ≤ 5 * (2 * Δ ^ 4 * (2 * Δ ^ 3 + 2 * Δ ^ 2 * #K)) := Nat.mul_le_mul_left 5 h3
        _ = 20 * Δ ^ 7 + 20 * Δ ^ 6 * #K := by ring
    linarith
  let freeVerts : Finset V := K.biUnion BlueprintPair.iota
  have hfree_dvd : ∀ u ∈ freeVerts, κ ∣ G.degree u := fun u hu ↦ by
    obtain ⟨p, hp, hup⟩ := Finset.mem_biUnion.mp hu
    rcases (BlueprintPair.mem_iota p u).mp hup with rfl | rfl
    · exact BlueprintPair.type₁_def p ▸ (hK_dvd p hp).1
    · exact BlueprintPair.type₂_def p ▸ (hK_dvd p hp).2
  have hfree_disj_used : Disjoint freeVerts used := by
    rw [Finset.disjoint_left]; intro u hu hsu
    rw [← hused_eq, Finset.mem_biUnion] at hsu
    obtain ⟨π, hπ, huπ⟩ := hsu
    rcases hparts_deg_or_singleton π hπ with ⟨v, hv, rfl, _⟩ | hndvd
    · dsimp only [id_eq] at huπ; rw [Finset.mem_singleton] at huπ; subst huπ
      obtain ⟨p, hp, hup⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨q, hq, hvp⟩ := Finset.mem_biUnion.mp hv
      by_cases hpq : p = q
      · exact Finset.disjoint_left.mp p.disjoint_iota_zeta hup (hpq ▸ hvp)
      · exact Finset.disjoint_left.mp
          ((BlueprintPair.nonOverlapping_iff _ _).mp (hK''_pw (hK_sub hp) (hK_sub hq) hpq))
          (p.iota_subset_vertices hup) (q.zeta_subset_vertices hvp)
    · exact hndvd u huπ (hfree_dvd u hu)
  let remVerts : Finset V := Finset.univ \ (freeVerts ∪ used)
  let isoVerts : Finset V := remVerts.filter fun v ↦ G.degree v = 0
  let posVerts : Finset V := remVerts.filter fun v ↦ 0 < G.degree v
  let R (d : ℕ) : Finset V := posVerts.filter fun v ↦ G.degree v = d
  let blocks (d : ℕ) : Finset (Finset V) := (splitIntoKappaBlocks κ hκ_pos (R d)).1
  let rem (d : ℕ) : Finset V := (splitIntoKappaBlocks κ hκ_pos (R d)).2
  have hR_disj : ∀ d₁ d₂, d₁ ≠ d₂ → Disjoint (R d₁) (R d₂) := fun d₁ d₂ hne ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  have hpos_cover : posVerts = (Finset.Icc 1 Δ).biUnion R := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_Icc, R, Finset.mem_filter]
    refine ⟨fun hv ↦ ⟨G.degree v, ⟨?_, (G.degree_le_maxDegree v).trans hdeg⟩, hv, rfl⟩,
      fun ⟨_, _, hv, _⟩ ↦ hv⟩
    exact (Finset.mem_filter.mp hv).2
  let blockVerts : Finset V := (Finset.Icc 1 Δ).biUnion fun d ↦ (blocks d).biUnion id
  let piPrime : Finset V := (Finset.Icc 1 Δ).biUnion rem
  have hblocks_sub : ∀ d, ∀ B ∈ blocks d, B ⊆ R d :=
    fun d B hB ↦ (splitIntoKappaBlocks_spec κ hκ_pos (R d)).1 B hB |>.1
  have hrem_sub : ∀ d, rem d ⊆ R d := fun d ↦ (splitIntoKappaBlocks_spec κ hκ_pos (R d)).2.1
  have hpiPrime_card : #piPrime < Δ ^ 2 := calc
    #piPrime ≤ ∑ d ∈ Finset.Icc 1 Δ, #(rem d) := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ Finset.Icc 1 Δ, (κ - 1) := Finset.sum_le_sum fun d _ ↦ by
      have : #(rem d) < κ := (splitIntoKappaBlocks_spec κ hκ_pos (R d)).2.2.1
      omega
    _ = Δ * (κ - 1) := by simp [Finset.sum_const, Nat.card_Icc]
    _ ≤ Δ * (Δ - 1) := Nat.mul_le_mul_left Δ (Nat.sub_le_sub_right hκ_le 1)
    _ < Δ ^ 2 := by
      have hsq : Δ * (Δ - 1) + Δ = Δ ^ 2 := by zify [show 1 ≤ Δ by omega]; ring
      omega
  have hblockVerts_sub : blockVerts ⊆ posVerts := by
    rw [hpos_cover]; intro v hv
    obtain ⟨d, hd, hvd⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨B, hBd, hvB⟩ := Finset.mem_biUnion.mp hvd
    exact Finset.mem_biUnion.mpr ⟨d, hd, hblocks_sub d B hBd hvB⟩
  have hpiPrime_sub : piPrime ⊆ posVerts := by
    rw [hpos_cover]; intro v hv
    obtain ⟨d, hd, hvd⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨d, hd, hrem_sub d hvd⟩
  have hblockVerts_disj_piPrime : Disjoint blockVerts piPrime := by
    rw [Finset.disjoint_left]; intro v hvb hvp
    obtain ⟨d₁, _, hvd₁⟩ := Finset.mem_biUnion.mp hvb
    obtain ⟨B, hBd₁, hvB⟩ := Finset.mem_biUnion.mp hvd₁
    obtain ⟨d₂, _, hvd₂⟩ := Finset.mem_biUnion.mp hvp
    by_cases hd : d₁ = d₂
    · subst hd
      exact Finset.disjoint_left.mp
        ((splitIntoKappaBlocks_spec κ hκ_pos (R d₁)).2.2.2.2.1 B hBd₁) hvB hvd₂
    · exact Finset.disjoint_left.mp (hR_disj d₁ d₂ hd)
        (hblocks_sub d₁ B hBd₁ hvB) (hrem_sub d₂ hvd₂)
  have hiso_disj_pos : Disjoint isoVerts posVerts := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  let freeParts : Finset (Finset V) := freeVerts.image fun u ↦ ({u} : Finset V)
  let isoParts : Finset (Finset V) := isoVerts.image fun u ↦ ({u} : Finset V)
  let blockParts : Finset (Finset V) := (Finset.Icc 1 Δ).biUnion blocks
  let remParts : Finset (Finset V) := if piPrime.Nonempty then {piPrime} else ∅
  let allParts : Finset (Finset V) := freeParts ∪ parts ∪ isoParts ∪ blockParts ∪ remParts
  have hblockParts_pw : (blockParts : Set (Finset V)).PairwiseDisjoint id := by
    intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨d₁, _, hBd₁⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hB₁)
    obtain ⟨d₂, _, hBd₂⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hB₂)
    by_cases hd : d₁ = d₂
    · subst hd; exact (splitIntoKappaBlocks_spec κ hκ_pos (R d₁)).2.2.2.1 hBd₁ hBd₂ hne
    · exact (hR_disj d₁ d₂ hd).mono (hblocks_sub d₁ B₁ hBd₁) (hblocks_sub d₂ B₂ hBd₂)
  have hall_pw : (allParts : Set (Finset V)).PairwiseDisjoint id := by
    have hfree_pw : (freeParts : Set (Finset V)).PairwiseDisjoint id := by
      intro A hA B hB hne
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
      exact Finset.disjoint_singleton.mpr (fun h ↦ hne (congrArg singleton h))
    have hiso_pw : (isoParts : Set (Finset V)).PairwiseDisjoint id := by
      intro A hA B hB hne
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
      exact Finset.disjoint_singleton.mpr (fun h ↦ hne (congrArg singleton h))
    have hrem_pw : (remParts : Set (Finset V)).PairwiseDisjoint id := by
      intro A hA B hB hne; simp only [Finset.mem_coe, remParts] at hA hB
      split_ifs at hA hB <;> simp at hA hB; exact absurd (hA.trans hB.symm) hne
    have hs1 : ∀ π ∈ freeParts, π ⊆ freeVerts := fun π hπ ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hπ; exact Finset.singleton_subset_iff.mpr hu
    have hs2 : ∀ π ∈ parts, π ⊆ used := fun π hπ ↦
      hused_eq ▸ Finset.subset_biUnion_of_mem id hπ
    have hs12 : ∀ π ∈ freeParts ∪ parts, π ⊆ freeVerts ∪ used := fun π hπ ↦ by
      rcases Finset.mem_union.mp hπ with h | h
      exacts [(hs1 π h).trans Finset.subset_union_left, (hs2 π h).trans Finset.subset_union_right]
    have hs3 : ∀ π ∈ isoParts, π ⊆ isoVerts := fun π hπ ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hπ; exact Finset.singleton_subset_iff.mpr hu
    have hs123 : ∀ π ∈ freeParts ∪ parts ∪ isoParts, π ⊆ freeVerts ∪ used ∪ isoVerts :=
      fun π hπ ↦ by
        rcases Finset.mem_union.mp hπ with h | h
        · exact (hs12 π h).trans Finset.subset_union_left
        · exact (hs3 π h).trans Finset.subset_union_right
    have hs4 : ∀ π ∈ blockParts, π ⊆ blockVerts := fun π hπ ↦ by
      obtain ⟨d, hd, hBd⟩ := Finset.mem_biUnion.mp hπ
      exact (Finset.subset_biUnion_of_mem id hBd).trans
        (Finset.subset_biUnion_of_mem (fun d ↦ (blocks d).biUnion id) hd)
    have hs1234 : ∀ π ∈ freeParts ∪ parts ∪ isoParts ∪ blockParts,
        π ⊆ freeVerts ∪ used ∪ isoVerts ∪ blockVerts := fun π hπ ↦ by
      rcases Finset.mem_union.mp hπ with h | h
      · exact (hs123 π h).trans Finset.subset_union_left
      · exact (hs4 π h).trans Finset.subset_union_right
    have hs5 : ∀ π ∈ remParts, π ⊆ piPrime := fun π hπ ↦ by
      simp only [remParts] at hπ; split_ifs at hπ <;> simp at hπ; exact hπ.subset
    have hd12 : Disjoint (freeVerts ∪ used) isoVerts :=
      disjoint_sdiff_self_right.mono_right (Finset.filter_subset _ _)
    have hd123_4 : Disjoint (freeVerts ∪ used ∪ isoVerts) blockVerts :=
      Finset.disjoint_union_left.mpr
        ⟨disjoint_sdiff_self_right.mono_right (hblockVerts_sub.trans (Finset.filter_subset _ _)),
          hiso_disj_pos.mono_right hblockVerts_sub⟩
    have hd1234_5 : Disjoint (freeVerts ∪ used ∪ isoVerts ∪ blockVerts) piPrime :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨disjoint_sdiff_self_right.mono_right (hpiPrime_sub.trans (Finset.filter_subset _ _)),
          hiso_disj_pos.mono_right hpiPrime_sub⟩, hblockVerts_disj_piPrime⟩
    exact pairwiseDisjoint_union_of_subset
      (pairwiseDisjoint_union_of_subset
        (pairwiseDisjoint_union_of_subset
          (pairwiseDisjoint_union_of_subset hfree_pw hparts_pw hs1 hs2 hfree_disj_used)
          hiso_pw hs12 hs3 hd12)
        hblockParts_pw hs123 hs4 hd123_4)
      hrem_pw hs1234 hs5 hd1234_5
  have hall_sup : allParts.sup id = Finset.univ := by
    rw [Finset.sup_eq_biUnion]
    have hpos_split : blockVerts ∪ piPrime = posVerts := by
      rw [hpos_cover]; ext v
      simp only [Finset.mem_union, blockVerts, piPrime, Finset.mem_biUnion, id_eq]
      constructor
      · rintro (⟨d, hd, B, hB, hv⟩ | ⟨d, hd, hv⟩)
        · exact ⟨d, hd, hblocks_sub d B hB hv⟩
        · exact ⟨d, hd, hrem_sub d hv⟩
      · rintro ⟨d, hd, hv⟩
        have h6 := (splitIntoKappaBlocks_spec κ hκ_pos (R d)).2.2.2.2.2
        rw [← h6, Finset.mem_union, Finset.mem_biUnion] at hv
        rcases hv with ⟨B, hB, hvB⟩ | hv
        · exact Or.inl ⟨d, hd, B, hB, hvB⟩
        · exact Or.inr ⟨d, hd, hv⟩
    have hrem_split : isoVerts ∪ posVerts = remVerts := by
      ext v; simp only [Finset.mem_union, isoVerts, posVerts, Finset.mem_filter]
      exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [h, h], fun h ↦ by
        rcases Nat.eq_zero_or_pos (G.degree v) with hd | hd
        exacts [Or.inl ⟨h, hd⟩, Or.inr ⟨h, hd⟩]⟩
    ext v; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    by_cases hv1 : v ∈ freeVerts
    · exact ⟨{v}, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv1)))), Finset.mem_singleton_self v⟩
    · by_cases hv2 : v ∈ used
      · rw [← hused_eq, Finset.mem_biUnion] at hv2
        obtain ⟨π, hπ, hvπ⟩ := hv2
        exact ⟨π, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ hπ))), hvπ⟩
      · have hv_rem : v ∈ remVerts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [hv1, hv2]⟩
        rw [← hrem_split, Finset.mem_union] at hv_rem
        rcases hv_rem with hv3 | hv4
        · exact ⟨{v}, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ hv3))), Finset.mem_singleton_self v⟩
        · rw [← hpos_split, Finset.mem_union] at hv4
          rcases hv4 with hvB | hvP
          · obtain ⟨d, hd, hvd⟩ := Finset.mem_biUnion.mp hvB
            obtain ⟨B, hB, hvB⟩ := Finset.mem_biUnion.mp hvd
            exact ⟨B, Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨d, hd, hB⟩)), hvB⟩
          · refine ⟨piPrime, Finset.mem_union_right _ ?_, hvP⟩
            dsimp only [remParts]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨v, hvP⟩ h]
            exact Finset.mem_singleton_self _
  have hno_empty : ∅ ∉ allParts := by
    simp only [allParts, Finset.mem_union, not_or]
    refine ⟨⟨⟨⟨?_, hparts_empty⟩, ?_⟩, ?_⟩, ?_⟩
    · intro h; obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h; exact Finset.singleton_ne_empty u hu
    · intro h; obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h; exact Finset.singleton_ne_empty u hu
    · intro h; obtain ⟨d, _, hBd⟩ := Finset.mem_biUnion.mp h
      exact (splitIntoKappaBlocks_spec κ hκ_pos (R d)).1 ∅ hBd |>.2.2.ne_empty rfl
    · simp only [remParts]; split_ifs with hne
      · rw [Finset.mem_singleton]; exact hne.ne_empty.symm
      · simp
  let P0 : Finpartition (Finset.univ : Finset V) :=
    ⟨allParts, hall_pw.supIndep, hall_sup, hno_empty⟩
  have hpiPrime_dvd : κ ∣ ∑ v ∈ piPrime, G.degree v := by
    have htotal : κ ∣ ∑ v : V, G.degree v := by
      rw [G.sum_degrees_eq_twice_card_edges, G.edgeFinset_card]
      exact dvd_mul_of_dvd_right hκ_dvd_n 2
    have hfree_sum : κ ∣ ∑ v ∈ freeVerts, G.degree v := Finset.dvd_sum hfree_dvd
    have hs_sum : κ ∣ ∑ v ∈ used, G.degree v := by
      rw [← hused_eq, Finset.sum_biUnion hparts_pw]
      exact Finset.dvd_sum fun π hπ ↦ (hparts_prop π hπ).2
    have hiso_sum : ∑ v ∈ isoVerts, G.degree v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ (Finset.mem_filter.mp hv).2
    have hblock_sum : κ ∣ ∑ v ∈ blockVerts, G.degree v := by
      have hsub_part : (blockParts : Set (Finset V)).PairwiseDisjoint id := hblockParts_pw
      have hbi : blockVerts = blockParts.biUnion id := by
        ext v; simp only [blockVerts, blockParts, Finset.mem_biUnion, id_eq]
        exact ⟨fun ⟨d, hd, B, hB, hvB⟩ ↦ ⟨B, ⟨d, hd, hB⟩, hvB⟩,
          fun ⟨B, ⟨d, hd, hB⟩, hvB⟩ ↦ ⟨d, hd, B, hB, hvB⟩⟩
      rw [hbi, Finset.sum_biUnion hsub_part]
      refine Finset.dvd_sum fun B hB ↦ ?_
      obtain ⟨d, _, hBd⟩ := Finset.mem_biUnion.mp hB
      have hB_spec := (splitIntoKappaBlocks_spec κ hκ_pos (R d)).1 B hBd
      have hdegB : ∀ v ∈ B, G.degree v = d := fun v hv ↦ (Finset.mem_filter.mp (hB_spec.1 hv)).2
      dsimp only [id_eq]
      rw [Finset.sum_congr rfl hdegB, Finset.sum_const, smul_eq_mul, hB_spec.2.1]
      exact dvd_mul_right κ d
    have hparts_sum : ∑ v ∈ Finset.univ, G.degree v =
        ∑ v ∈ freeVerts, G.degree v + ∑ v ∈ used, G.degree v +
          ∑ v ∈ isoVerts, G.degree v + ∑ v ∈ blockVerts, G.degree v +
          ∑ v ∈ piPrime, G.degree v := by
      have h12 : Disjoint freeVerts used := hfree_disj_used
      have h123 : Disjoint (freeVerts ∪ used) isoVerts :=
        disjoint_sdiff_self_right.mono_right (Finset.filter_subset _ _)
      have h1234 : Disjoint (freeVerts ∪ used ∪ isoVerts) blockVerts :=
        Finset.disjoint_union_left.mpr
          ⟨disjoint_sdiff_self_right.mono_right
            (hblockVerts_sub.trans (Finset.filter_subset _ _)),
            hiso_disj_pos.mono_right hblockVerts_sub⟩
      have h12345 : Disjoint (freeVerts ∪ used ∪ isoVerts ∪ blockVerts) piPrime :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨disjoint_sdiff_self_right.mono_right (hpiPrime_sub.trans (Finset.filter_subset _ _)),
            hiso_disj_pos.mono_right hpiPrime_sub⟩, hblockVerts_disj_piPrime⟩
      have huniv : freeVerts ∪ used ∪ isoVerts ∪ blockVerts ∪ piPrime = Finset.univ := by
        have hsup := hall_sup
        rw [Finset.sup_eq_biUnion] at hsup
        ext v; simp only [Finset.mem_univ, iff_true]
        have hv := hsup ▸ Finset.mem_univ v
        obtain ⟨π, hπ, hvπ⟩ := Finset.mem_biUnion.mp hv
        simp only [allParts, Finset.mem_union] at hπ
        rcases hπ with (((h | h) | h) | h) | h
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_singleton.mp hvπ ▸ hu))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (hused_eq ▸ Finset.mem_biUnion.mpr ⟨π, h, hvπ⟩))))
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_singleton.mp hvπ ▸ hu)))
        · obtain ⟨d, hd, hBd⟩ := Finset.mem_biUnion.mp h
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_biUnion.mpr ⟨π, hBd, hvπ⟩⟩))
        · simp only [remParts] at h; split_ifs at h
          · rw [Finset.mem_singleton] at h; exact Finset.mem_union_right _ (h ▸ hvπ)
          · exact False.elim (Finset.notMem_empty _ h)
      rw [← huniv, Finset.sum_union h12345, Finset.sum_union h1234, Finset.sum_union h123,
        Finset.sum_union h12]
    rw [hparts_sum, hiso_sum, add_zero] at htotal
    exact (Nat.dvd_add_right (dvd_add (dvd_add hfree_sum hs_sum) hblock_sum)).mp htotal
  have hpart_iota : ∀ p ∈ K, ∀ u ∈ p.iota, P0.part u = {u} := fun p hp u hu ↦
    P0.part_eq_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_biUnion.mpr ⟨p, hp, hu⟩)))))) (Finset.mem_singleton_self u)
  have hpart_zeta : ∀ p ∈ K, ∀ u ∈ p.zeta, P0.part u = partMap u := fun p hp u hu ↦
    P0.part_eq_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (hzeta_prop p hp u hu).1)))) (hzeta_prop p hp u hu).2.1
  have hz_prop : ∀ p ∈ K, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ ∧
      ∀ q ∈ K, Disjoint (P0.part u \ {u}) q.vertices := fun p hp u hu ↦ by
    rw [hpart_zeta p hp u hu]; exact ⟨(hzeta_prop p hp u hu).2.2.1, (hzeta_prop p hp u hu).2.2.2⟩
  refine ⟨κ', K, P0, hκ'_pos, hκ'_le, hκ_pos, hκ_le, hκ_dvd_κ', hκ_dvd_n, hκ'_max, hκ'_avg,
    hK_card, fun p hp ↦ ?_, hK''_pw.mono hK_sub, fun π hπ ↦ ?_, fun p hp q hq u hu v hv huv ↦ ?_,
    hz_prop, hpart_iota, fun π hπ ↦ ?_⟩
  · have hgcd := hK''_gcd p (hK_sub hp)
    refine ⟨?_, ?_, hgcd, by rw [hgcd]⟩
    · rw [BlueprintPair.type₁_def]; exact (G.degree_le_maxDegree _).trans hdeg
    · rw [BlueprintPair.type₂_def]; exact (G.degree_le_maxDegree _).trans hdeg
  · simp only [P0, allParts, Finset.mem_union] at hπ
    rcases hπ with (((h | h) | h) | h) | h
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      rw [Finset.sum_singleton]; exact hfree_dvd u hu
    · exact (hparts_prop π h).2
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      rw [Finset.sum_singleton, (Finset.mem_filter.mp hu).2]; exact dvd_zero _
    · obtain ⟨d, _, hBd⟩ := Finset.mem_biUnion.mp h
      have hBs := (splitIntoKappaBlocks_spec κ hκ_pos (R d)).1 π hBd
      rw [Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp (hBs.1 hv)).2),
        Finset.sum_const, smul_eq_mul, hBs.2.1]
      exact dvd_mul_right κ d
    · simp only [remParts] at h; split_ifs at h
      · rw [Finset.mem_singleton] at h; exact h ▸ hpiPrime_dvd
      · exact False.elim (Finset.notMem_empty _ h)
  · refine P0.disjoint (P0.part_mem.mpr (Finset.mem_univ u)) (P0.part_mem.mpr (Finset.mem_univ v))
      fun heq ↦ ?_
    have hv_in : v ∈ P0.part u := heq ▸ P0.mem_part (Finset.mem_univ v)
    rcases (Finset.mem_union.mp (p.vertices_eq_iota_union_zeta ▸ hu)) with hui | huz
    · rw [hpart_iota p hp u hui, Finset.mem_singleton] at hv_in; exact huv hv_in.symm
    · have := Finset.disjoint_left.mp ((hz_prop p hp u huz).2 q hq)
      exact this
        (Finset.mem_sdiff.mpr ⟨hv_in, fun hvu ↦ huv (Finset.mem_singleton.mp hvu).symm⟩) hv
  · have h14 : 1 < Δ ^ 2 := by nlinarith
    simp only [P0, allParts, Finset.mem_union] at hπ
    rcases hπ with (((h | h) | h) | h) | h
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h; simpa using h14
    · exact (hparts_prop π h).1.trans_lt (lt_of_le_of_lt hκ_le (by nlinarith))
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h; simpa using h14
    · obtain ⟨d, _, hBd⟩ := Finset.mem_biUnion.mp h
      rw [(splitIntoKappaBlocks_spec κ hκ_pos (R d)).1 π hBd |>.2.1]
      exact lt_of_le_of_lt hκ_le (by nlinarith)
    · simp only [remParts] at h; split_ifs at h
      · rw [Finset.mem_singleton] at h; exact h ▸ hpiPrime_card
      · exact False.elim (Finset.notMem_empty _ h)

/-- Decomposition of `P0.parts` into `nonBlueprintParts K P0`,
`{P0.part v | v ∈ ⋃ p ∈ K, p.zeta}`, and `{{u} | u ∈ ⋃ p ∈ K, p.iota}`, with pairwise
disjointness and injectivity on `zeta`. -/
theorem parts_eq_nonBlueprintParts_union {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (K : Finset (BlueprintPair G)) (P0 : Finpartition (Finset.univ : Finset V))
    (hK_pw : (K : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping)
    (hdisj : ∀ p ∈ K, ∀ q ∈ K, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
      Disjoint (P0.part u) (P0.part v))
    (hiota : ∀ p ∈ K, ∀ u ∈ p.iota, P0.part u = {u}) :
    P0.parts = nonBlueprintParts K P0 ∪
        (K.biUnion BlueprintPair.zeta).image P0.part ∪
        (K.biUnion BlueprintPair.iota).image (fun u ↦ ({u} : Finset V)) ∧
      Disjoint (nonBlueprintParts K P0) ((K.biUnion BlueprintPair.zeta).image P0.part) ∧
      Disjoint (nonBlueprintParts K P0)
        ((K.biUnion BlueprintPair.iota).image (fun u ↦ ({u} : Finset V))) ∧
      Disjoint ((K.biUnion BlueprintPair.zeta).image P0.part)
        ((K.biUnion BlueprintPair.iota).image (fun u ↦ ({u} : Finset V))) ∧
      Set.InjOn P0.part (K.biUnion BlueprintPair.zeta) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext π
    simp only [Finset.mem_union, mem_nonBlueprintParts, Finset.mem_image, Finset.mem_biUnion]
    constructor
    · intro hπ
      by_cases hnb : ∀ p ∈ K, ∀ v ∈ p.vertices, v ∉ π
      · exact Or.inl (Or.inl ⟨hπ, hnb⟩)
      · push Not at hnb; obtain ⟨p, hp, v, hv, hvπ⟩ := hnb
        have hpeq : π = P0.part v := (P0.part_eq_of_mem hπ hvπ).symm
        rcases Finset.mem_union.mp (p.vertices_eq_iota_union_zeta ▸ hv) with hvi | hvz
        · exact Or.inr ⟨v, ⟨p, hp, hvi⟩, by rw [← hiota p hp v hvi, ← hpeq]⟩
        · exact Or.inl (Or.inr ⟨v, ⟨p, hp, hvz⟩, hpeq.symm⟩)
    · rintro ((⟨hπ, _⟩ | ⟨v, ⟨_, _, _⟩, rfl⟩) | ⟨u, ⟨p, hp, hui⟩, rfl⟩)
      · exact hπ
      · exact P0.part_mem.mpr (Finset.mem_univ v)
      · rw [← hiota p hp u hui]; exact P0.part_mem.mpr (Finset.mem_univ u)
  · rw [Finset.disjoint_left]; intro π hnb hzi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hzi
    obtain ⟨p, hp, hvz⟩ := Finset.mem_biUnion.mp hv
    exact (mem_nonBlueprintParts K P0 _).mp hnb |>.2 p hp v (p.zeta_subset_vertices hvz)
      (P0.mem_part (Finset.mem_univ v))
  · rw [Finset.disjoint_left]; intro π hnb hii
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hii
    obtain ⟨p, hp, hui⟩ := Finset.mem_biUnion.mp hu
    exact (mem_nonBlueprintParts K P0 _).mp hnb |>.2 p hp u (p.iota_subset_vertices hui)
      (Finset.mem_singleton_self u)
  · rw [Finset.disjoint_left]; intro π hzi hii
    obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp hzi
    obtain ⟨u, hu, hueq⟩ := Finset.mem_image.mp hii
    obtain ⟨p, hp, hvz⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨q, hq, hui⟩ := Finset.mem_biUnion.mp hu
    have huv : u ≠ v := by
      intro heq; subst heq
      by_cases hpq : p = q
      · subst hpq; exact Finset.disjoint_left.mp p.disjoint_iota_zeta hui hvz
      · exact Finset.disjoint_left.mp
          ((BlueprintPair.nonOverlapping_iff _ _).mp (hK_pw hq hp (Ne.symm hpq)))
          (q.iota_subset_vertices hui) (p.zeta_subset_vertices hvz)
    have hdisj :=
      hdisj q hq p hp u (q.iota_subset_vertices hui) v (p.zeta_subset_vertices hvz) huv
    rw [hiota q hq u hui, hveq, ← hueq, Finset.disjoint_singleton_left] at hdisj
    exact hdisj (Finset.mem_singleton_self u)
  · intro u hu v hv heq; by_contra huv
    obtain ⟨p, hp, huz⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hu)
    obtain ⟨q, hq, hvz⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hv)
    have hdisj :=
      hdisj p hp q hq u (p.zeta_subset_vertices huz) v (q.zeta_subset_vertices hvz) huv
    rw [heq, Finset.disjoint_self_iff_empty] at hdisj
    have hv_ne := P0.part_nonempty.mpr (Finset.mem_univ v)
    rw [hdisj] at hv_ne; exact Finset.not_nonempty_empty hv_ne

/-! ### 2. Explicit Counterexamples for Source Discrepancies -/

/-- Counterexample at `Δ = 1`: `G = ⊤ : SimpleGraph (Fin 2)` has `maxDegree = 1` and `e(G) = 1`,
yet every partition of `Fin 2` has a part of size at least `1 = 1^2`, refuting
`∀ π ∈ P0.parts, #π < Δ ^ 2`. -/
theorem erratum_delta_one_counterexample :
    (⊤ : SimpleGraph (Fin 2)).maxDegree = 1 ∧
      Fintype.card (⊤ : SimpleGraph (Fin 2)).edgeSet = 1 ∧
      ∀ P0 : Finpartition (Finset.univ : Finset (Fin 2)), ∃ π ∈ P0.parts, 1 ^ 2 ≤ #π := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  · intro P0
    obtain ⟨π, hπ⟩ := P0.parts_nonempty (by decide)
    exact ⟨π, hπ, by simpa using Finset.card_pos.mpr (P0.nonempty_of_mem_parts hπ)⟩

/-- Six-vertex counterexample graph: a triangle on `{0, 1, 2}` with three pendant edges `0-5`,
`1-4`, `2-3`. -/
def triangleWithPendants : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ ((i.val < 3 ∧ j.val < 3) ∨ i.val + j.val = 5)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp And.symm (fun hsum ↦ by omega)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelTriangleWithPendantsAdj : DecidableRel triangleWithPendants.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ ((i.val < 3 ∧ j.val < 3) ∨ i.val + j.val = 5)))

/-- The maximum degree of `triangleWithPendants` is `3`. -/
theorem triangleWithPendants_maxDegree : triangleWithPendants.maxDegree = 3 := by
  decide

/-- The number of edges of `triangleWithPendants` is `6`. -/
theorem triangleWithPendants_card_edgeSet : Fintype.card triangleWithPendants.edgeSet = 6 := by
  decide

/-- Edge degree-gcd color `3` maximizes the edge-color count in `triangleWithPendants`. -/
theorem triangleWithPendants_edgeDegreeGcd_count_le (c : ℕ) :
    #(triangleWithPendants.edgeFinset.filter fun e ↦
        edgeDegreeGcd triangleWithPendants e = c) ≤
      #(triangleWithPendants.edgeFinset.filter fun e ↦
        edgeDegreeGcd triangleWithPendants e = 3) := by
  set E := triangleWithPendants.edgeFinset
  set F3 := E.filter fun e ↦ edgeDegreeGcd triangleWithPendants e = 3
  set Fc := E.filter fun e ↦ edgeDegreeGcd triangleWithPendants e = c
  by_cases hc : c = 3
  · subst hc; exact le_rfl
  · have hmem3 : ∀ x y : Fin 6, triangleWithPendants.Adj x y →
        Nat.gcd (triangleWithPendants.degree x) (triangleWithPendants.degree y) = 3 →
        s(x, y) ∈ F3 := fun x y hadj hgcd ↦
      Finset.mem_filter.mpr
        ⟨triangleWithPendants.mem_edgeFinset.mpr hadj, (edgeDegreeGcd_mk _ x y).trans hgcd⟩
    have hsub3 : ({s((0 : Fin 6), 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 6))) ⊆ F3 := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact hmem3 0 1 (by decide) (by decide)
      · exact hmem3 0 2 (by decide) (by decide)
      · exact hmem3 1 2 (by decide) (by decide)
    have hcard3 : 3 ≤ #F3 :=
      (by decide : 3 ≤ #({s((0 : Fin 6), 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 6)))).trans
        (Finset.card_le_card hsub3)
    have hdisj : Disjoint Fc F3 := Finset.disjoint_left.mpr fun e hec he3 ↦
      hc ((Finset.mem_filter.mp hec).2.symm.trans (Finset.mem_filter.mp he3).2)
    have hE_card : #E = 6 := by
      rw [SimpleGraph.edgeFinset_card]; exact triangleWithPendants_card_edgeSet
    have hunion_le : #Fc + #F3 ≤ #E :=
      (Finset.card_union_of_disjoint hdisj).symm ▸
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
    omega

/-- Counterexample for small graphs: even with `Δ = 3` and `u ≠ v` in (iv),
`triangleWithPendants` (`maxDegree = 3`, `e(G) = 6`, most common `κ' = 3`, `κ = 3`) admits no
`(K, P0)` satisfying (i)–(iv) without a lower bound on `e(G)`. -/
theorem erratum_small_graph_counterexample :
    ¬ ∃ (K : Finset (BlueprintPair triangleWithPendants))
        (P0 : Finpartition (Finset.univ : Finset (Fin 6))),
      Fintype.card triangleWithPendants.edgeSet ≤ 5 * 3 ^ 6 * #K ∧
      (∀ p ∈ K,
        Nat.gcd (Nat.gcd p.type₁ p.type₂) (Fintype.card triangleWithPendants.edgeSet) = 3) ∧
      (∀ π ∈ P0.parts, 3 ∣ ∑ u ∈ π, triangleWithPendants.degree u) ∧
      (∀ p ∈ K, ∀ q ∈ K, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
        Disjoint (P0.part u) (P0.part v)) := by
  rintro ⟨K, P0, hK_card, hK_gcd, hP_dvd, hP_disj⟩
  have hK_ne : K.Nonempty := by
    rw [← Finset.card_pos]
    have hed : Fintype.card triangleWithPendants.edgeSet = 6 := triangleWithPendants_card_edgeSet
    omega
  obtain ⟨p, hp⟩ := hK_ne
  have hgcd := hK_gcd p hp
  have hgcd' : 3 ∣ Nat.gcd p.type₁ p.type₂ :=
    hgcd ▸ Nat.gcd_dvd_left (Nat.gcd p.type₁ p.type₂) (Fintype.card triangleWithPendants.edgeSet)
  have hdvd1 : 3 ∣ p.type₁ := hgcd'.trans (Nat.gcd_dvd_left _ _)
  have hdvd2 : 3 ∣ p.type₂ := hgcd'.trans (Nat.gcd_dvd_right _ _)
  have hle1 : p.type₁ ≤ 3 := by
    rw [BlueprintPair.type₁_def, ← triangleWithPendants_maxDegree]
    exact triangleWithPendants.degree_le_maxDegree p.fst.freeVertex
  have hle2 : p.type₂ ≤ 3 := by
    rw [BlueprintPair.type₂_def, ← triangleWithPendants_maxDegree]
    exact triangleWithPendants.degree_le_maxDegree p.snd.freeVertex
  have hpos1 : 1 ≤ p.type₁ := p.one_le_type₁
  have hpos2 : 1 ≤ p.type₂ := p.one_le_type₂
  have ht1 : triangleWithPendants.degree p.fst.freeVertex = 3 := by
    rw [← BlueprintPair.type₁_def]; omega
  have ht2 : triangleWithPendants.degree p.snd.freeVertex = 3 := by
    rw [← BlueprintPair.type₂_def]; omega
  have hdeg_mod : ∀ u : Fin 6,
      triangleWithPendants.degree u = if u.val < 3 then 3 else 1 := by
    intro u; fin_cases u <;> decide
  have hlt1 : p.fst.freeVertex.val < 3 := by
    have hm := hdeg_mod p.fst.freeVertex
    rw [ht1] at hm; split_ifs at hm <;> simp_all
  have hlt2 : p.snd.freeVertex.val < 3 := by
    have hm := hdeg_mod p.snd.freeVertex
    rw [ht2] at hm; split_ifs at hm <;> simp_all
  let a : Fin 6 := ⟨5 - p.fst.freeVertex.val, by omega⟩
  let b : Fin 6 := ⟨5 - p.snd.freeVertex.val, by omega⟩
  have hadj_a : triangleWithPendants.Adj p.fst.freeVertex a := by
    refine ⟨?_, Or.inr (by simp [a]; omega)⟩
    intro heq; have := congrArg Fin.val heq; simp [a] at this; omega
  have hadj_b : triangleWithPendants.Adj p.snd.freeVertex b := by
    refine ⟨?_, Or.inr (by simp [b]; omega)⟩
    intro heq; have := congrArg Fin.val heq; simp [b] at this; omega
  have ha_mem : a ∈ p.vertices := (BlueprintPair.mem_vertices p a).mpr (Or.inr (Or.inl hadj_a))
  have hb_mem : b ∈ p.vertices :=
    (BlueprintPair.mem_vertices p b).mpr (Or.inr (Or.inr (Or.inr hadj_b)))
  have hab_ne : a ≠ b := by
    intro heq; have hval := congrArg Fin.val heq; simp only [a, b] at hval
    exact p.freeVertex_ne (Fin.ext (by omega))
  have hdisj_ab := hP_disj p hp p hp a ha_mem b hb_mem hab_ne
  set π := P0.part a
  have hπ_mem : π ∈ P0.parts := P0.part_mem.mpr (Finset.mem_univ a)
  have hπ_dvd : 3 ∣ ∑ u ∈ π, triangleWithPendants.degree u := hP_dvd π hπ_mem
  let tail := π.filter fun u : Fin 6 ↦ 3 ≤ u.val
  have hsum_mod : 3 ∣ #tail := by
    have h1 : ∑ u ∈ π, triangleWithPendants.degree u =
        3 * #(π.filter fun u : Fin 6 ↦ u.val < 3) + #tail := by
      have hcongr : ∑ u ∈ π, triangleWithPendants.degree u =
          ∑ u ∈ π, ((if u.val < 3 then 3 else 0) + (if 3 ≤ u.val then 1 else 0)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [hdeg_mod u]; split_ifs <;> omega
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
      simp [tail, mul_comm]
    rw [h1] at hπ_dvd
    exact (Nat.dvd_add_right (dvd_mul_right 3 _)).mp hπ_dvd
  have ha_tail : a ∈ tail :=
    Finset.mem_filter.mpr ⟨P0.mem_part (Finset.mem_univ a), by simp [a]; omega⟩
  have htail_sub : tail ⊆ Finset.univ.filter fun u : Fin 6 ↦ 3 ≤ u.val :=
    Finset.filter_subset_filter _ (Finset.subset_univ _)
  have htail_le : #tail ≤ 3 :=
    (Finset.card_le_card htail_sub).trans_eq (by decide)
  have htail_pos : 0 < #tail := Finset.card_pos.mpr ⟨a, ha_tail⟩
  have htail_eq_card : #tail = 3 := by
    rcases hsum_mod with ⟨k, hk⟩
    omega
  have htail_eq : tail = Finset.univ.filter fun u : Fin 6 ↦ 3 ≤ u.val :=
    Finset.eq_of_subset_of_card_le htail_sub (by rw [htail_eq_card]; decide)
  have hb_tail : b ∈ tail := by
    rw [htail_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, by simp [b]; omega⟩
  have hb_in_π : b ∈ P0.part a := (Finset.mem_filter.mp hb_tail).1
  exact Finset.disjoint_left.mp hdisj_ab hb_in_π (P0.mem_part (Finset.mem_univ b))

end Papers.arxiv_2512_17790
