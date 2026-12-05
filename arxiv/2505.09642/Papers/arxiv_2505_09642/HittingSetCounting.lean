module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Mezzini, Fernando Cuartero Gomez,
   Jose Javier Paulet Gonzalez, Hernan Indibil de la Cruz Calvo, Vicente Pascual, Fernando L.
   Pelayo, "Experimental algorithms for the dualization problem", arXiv:2505.09642,
   https://arxiv.org/abs/2505.09642. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09642.Preliminaries

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Counting All Hitting Sets of a Hypergraph

This module formalizes Section 3.1 of *Experimental algorithms for the dualization problem*
(`arXiv:2505.09642`, `main.tex:182-292`) under standard Lean axioms:

- **Zero-set / hitting-set bijection (`main.tex:184-185`)**:
  `card_evalPosDNF_eq_false_eq_card_hittingSets` and `not_isSelfDual_iff_card_hittingSets_gt` —
  counting `{x | f(x) = 0}` equals `|hit_F|` when `V(F) = univ`, and under `eq:intersect`, `f` is
  not self-dual iff `|hit_F| > 2^{n-1}`.
- **Lemma 9 (`hit_subset`, `main.tex:190-196`)**: `lemma_hit_subset_disjoint`,
  `lemma_hit_subset_biUnion`, `lemma_hit_subset_card_sum`, and
  `lemma_hit_subset_nonempty_of_isAntichain` — `{hit_H(e, s) | ∅ ≠ s ⊆ e}` partitions `hit_H`.
- **Remark 10 (`deletion`, `main.tex:202-204`)**:
  - `counterexample_remark_deletion` (on `Fin 4`) and `counterexample_remark_deletion_selfDual`
    (on Lemma 5's own `majorityDNF 5` on `Fin 5`) refute the unqualified claim `|H - p| = |H|`
    for `p ⊂ e` when `|p| ≥ 2`.
  - Sharp repairs: `card_removeVertices_eq_of_card_le_one` (`|H - p| = |H|` holds whenever
    `|p| ≤ 1` in any PIDNF) and `empty_notMem_removeVertices_of_ssubset` (`∅ ∉ H - p` and
    `e \ p ∈ H - p` hold for all `p ⊂ e` in any PIDNF).
- **Algorithm 2 (`alg:hitting_sets_subset`, `main.tex:211-223`) & Lemma 11 (`algorithm_subset`,
  `main.tex:226-234`)**: `algHittingSetsSubset`, `lemma_algorithm_subset`, and
  `card_h2_lt_card` — exact bijection `hit_H(e, s) ≃ hit_{H₂} × 𝒫(V₁)` proving
  `|hit_H(e, s)| = 2^{n₁} · |hit_{H₂}|` unconditionally (without needing Remark `deletion`).
- **Connected-component factorization (`main.tex:241`)**: `hypergraphComponents`,
  `card_hittingSets_union_of_disjoint_vertexSet`, and `card_hittingSets_eq_prod_components` —
  `|hit_H| = ∏_{G ∈ components(H)} |hit_G|`.
- **Algorithm 3 (`alg:hitting_sets`, `main.tex:253-278`) & Lemma 13 (`main.tex:280-285`)**:
  `algCountHittingSets` (well-founded recursion on `H.card`) and
  `lemma_algCountHittingSets_correct` proving `algCountHittingSets H = |hit_H|`, plus
  `counterexample_alg3_line263_literal_subscript` documenting the `hit_H(e, s)` vs
  `hit_{G_i}(e, s)` subscript typo in `main.tex:263`.
- **Running Examples 8, 12, 14 (`main.tex:166-168,236-238,288-292`)**: full formal verification of
  `exampleHypergraph = {{0,3},{0,4},{1,3,4},{0,1,2},{2,3,4}}` and all intermediate quantities
  (`5`, `3`, `8`, total `16`, self-duality).
-/

public section

namespace Papers.arxiv_2505_09642

open Cslib Finset

section ZeroSetHittingSetBridge

/-- When all variables in `V` appear in `F` (`vertexSet F = univ`), the number of inputs
`x : V → Bool` with `evalPosDNF F x = false` equals `|hit_F|` (`main.tex:184-185`). -/
theorem card_evalPosDNF_eq_false_eq_card_hittingSets {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} (hV : vertexSet F = Finset.univ) :
    (Finset.univ.filter fun x : V → Bool ↦ evalPosDNF F x = false).card =
      (hittingSets F).card := by
  refine Finset.card_bij (fun x _ ↦ BitString.supportEquiv (complVec x)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [mem_hittingSets_iff_isTransversal, hV]
    exact ⟨Finset.subset_univ _, (evalPosDNF_eq_false_iff_isTransversal_compl F x).mp hx⟩
  · intro x₁ _ x₂ _ heq
    have h1 := BitString.supportEquiv.injective heq
    have h2 := congrArg complVec h1
    simpa using h2
  · intro t ht
    rw [mem_hittingSets_iff_isTransversal] at ht
    let x : V → Bool := complVec (BitString.supportEquiv.symm t)
    refine ⟨x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [evalPosDNF_eq_false_iff_isTransversal_compl]
      simpa [x] using ht.2
    · simp [x]

/-- Self-duality characterization via hitting-set count (`main.tex:184`): if `F` is a PIDNF on
`n ≥ 1` variables with `V(F) = univ` satisfying `eq:intersect`, then `f` is not self-dual iff
`|hit_F| > 2^{n-1}`, and `f` is self-dual iff `|hit_F| = 2^{n-1}`. -/
theorem not_isSelfDual_iff_card_hittingSets_gt {n : ℕ} {F : Finset (Finset (Fin n))}
    {f : BooleanFunction n} (hn : 1 ≤ n) (hF : IsPIDNF F f) (hV : vertexSet F = Finset.univ)
    (hinter : Finset.AreMutuallyIntersecting F F) :
    (¬ IsSelfDual f ↔ 2 ^ (n - 1) < (hittingSets F).card) ∧
      (IsSelfDual f ↔ (hittingSets F).card = 2 ^ (n - 1)) := by
  have hsum_le : 2 * ∑ x : Fin n → Bool, (evalPosDNF F x).toNat ≤ 2 ^ n := by
    rw [← sum_add_complVec]
    calc
      ∑ x : Fin n → Bool, ((evalPosDNF F x).toNat + (evalPosDNF F (complVec x)).toNat)
          ≤ ∑ _x : Fin n → Bool, (1 : ℕ) :=
        Finset.sum_le_sum fun x _ ↦ lemma_less_than_2 hinter x
      _ = 2 ^ n := by simp
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ']
  have htrue_le : (Finset.univ.filter fun x : Fin n → Bool ↦ evalPosDNF F x = true).card ≤
      2 ^ (n - 1) := by
    rw [← sum_toNat_eq_card_filter_true]
    omega
  have hpart : (Finset.univ.filter fun x : Fin n → Bool ↦ evalPosDNF F x = true).card +
      (Finset.univ.filter fun x : Fin n → Bool ↦ evalPosDNF F x = false).card = 2 ^ n := by
    have hdisj : Disjoint
        (Finset.univ.filter fun x : Fin n → Bool ↦ evalPosDNF F x = true)
        (Finset.univ.filter fun x : Fin n → Bool ↦ evalPosDNF F x = false) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      rw [hx1] at hx2
      simp at hx2
    have hunion :
        (Finset.univ.filter fun x : Fin n → Bool ↦ evalPosDNF F x = true) ∪
          (Finset.univ.filter fun x : Fin n → Bool ↦ evalPosDNF F x = false) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases evalPosDNF F x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_pi]
    simp
  rw [card_evalPosDNF_eq_false_eq_card_hittingSets hV] at hpart
  have hsd : IsSelfDual f ↔
      (Finset.univ.filter fun x : Fin n → Bool ↦ evalPosDNF F x = true).card = 2 ^ (n - 1) := by
    rw [← hF.eval_eq, lemma_self_dual_general hinter, Fintype.card_fin,
      sum_toNat_eq_card_filter_true]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  constructor
  · rw [hsd]
    omega
  · rw [hsd]
    omega

end ZeroSetHittingSetBridge

section PartitionAndRemarkDeletion

variable {V : Type*} [DecidableEq V]

/-- **Lemma 9 (`hit_subset`, disjointness, `main.tex:190-196`)**: for distinct `s, p ⊆ e`,
`hit_H(e, s)` and `hit_H(e, p)` are disjoint. -/
theorem lemma_hit_subset_disjoint (H : Finset (Finset V)) (e s p : Finset V) (hne : s ≠ p) :
    Disjoint (hittingSetsWithInter H e s) (hittingSetsWithInter H e p) := by
  rw [Finset.disjoint_left]
  intro t hts htp
  have hs := (mem_hittingSetsWithInter_iff.mp hts).2
  have hp := (mem_hittingSetsWithInter_iff.mp htp).2
  exact hne (hs.symm.trans hp)

/-- **Lemma 9 (`hit_subset`, covering, `main.tex:190-196`)**: for any hyperedge `e ∈ H`,
`⋃_{∅ ≠ s ⊆ e} hit_H(e, s) = hit_H`. -/
theorem lemma_hit_subset_biUnion {H : Finset (Finset V)} {e : Finset V} (he : e ∈ H) :
    (e.powerset.filter Finset.Nonempty).biUnion (hittingSetsWithInter H e) = hittingSets H := by
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
    mem_hittingSetsWithInter_iff]
  constructor
  · rintro ⟨_, _, ht, _⟩
    exact ht
  · intro ht
    have htr := (mem_hittingSets_iff_isTransversal.mp ht).2
    exact ⟨t ∩ e, ⟨Finset.inter_subset_right, htr e he⟩, ht, rfl⟩

/-- **Lemma 9 (`hit_subset`, cardinality sum, `main.tex:190-200`)**: for any hyperedge `e ∈ H`,
`|hit_H| = ∑_{∅ ≠ s ⊆ e} |hit_H(e, s)|`. -/
theorem lemma_hit_subset_card_sum {H : Finset (Finset V)} {e : Finset V} (he : e ∈ H) :
    (hittingSets H).card =
      ∑ s ∈ e.powerset.filter Finset.Nonempty, (hittingSetsWithInter H e s).card := by
  rw [← lemma_hit_subset_biUnion he]
  exact Finset.card_biUnion fun s₁ _ s₂ _ hne ↦ lemma_hit_subset_disjoint H e s₁ s₂ hne

/-- Nonemptiness of every partition block `hit_H(e, s)` (`∅ ≠ s ⊆ e`) when `H` is a Sperner
antichain (PIDNF): `t = (V(H) \ e) ∪ s` witnesses `hit_H(e, s).Nonempty`. -/
theorem lemma_hit_subset_nonempty_of_isAntichain {H : Finset (Finset V)}
    (hanti : IsAntichain (· ⊆ ·) (H : Set (Finset V))) {e s : Finset V} (he : e ∈ H)
    (hse : s ⊆ e) (hsne : s.Nonempty) :
    (hittingSetsWithInter H e s).Nonempty := by
  let t : Finset V := (vertexSet H \ e) ∪ s
  refine ⟨t, mem_hittingSetsWithInter_iff.mpr ⟨mem_hittingSets_iff_isTransversal.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · exact Finset.union_subset Finset.sdiff_subset (hse.trans (subset_vertexSet_of_mem he))
  · intro f hf
    by_cases hfe : f = e
    · subst hfe
      obtain ⟨v, hvs⟩ := hsne
      exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hvs, hse hvs⟩⟩
    · have hnsub : ¬ f ⊆ e := fun hsub ↦ hfe (hanti.eq hf he hsub)
      obtain ⟨v, hvf, hve⟩ := Finset.not_subset.mp hnsub
      exact ⟨v, Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨subset_vertexSet_of_mem hf hvf, hve⟩),
          hvf⟩⟩
  · ext v
    simp only [t, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨_, hvne⟩ | hvs, hve⟩
      · exact absurd hve hvne
      · exact hvs
    · intro hvs
      exact ⟨Or.inr hvs, hse hvs⟩

/-- **Counterexample to Remark 10 (`deletion`, `main.tex:202-204`)**: on `Fin 4`, the PIDNF
`H = {{0, 1, 2}, {0, 3}, {1, 3}}` has `V(H) = univ`, is irredundant, satisfies `eq:intersect`,
and for `e = {0, 1, 2} ∈ H` and `p = {0, 1} ⊂ e`, `|H - p| = 2 ≠ 3 = |H|` because `{0, 3} \ p`
and `{1, 3} \ p` collide at `{3}`. -/
theorem counterexample_remark_deletion :
    let H : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 3}, {1, 3}}
    let e : Finset (Fin 4) := {0, 1, 2}
    let p : Finset (Fin 4) := {0, 1}
    IsIrredundantPosDNF H ∧ Finset.AreMutuallyIntersecting H H ∧ vertexSet H = Finset.univ ∧
      e ∈ H ∧ p ⊂ e ∧ (removeVertices H p).card ≠ H.card := by
  dsimp only
  have hanti : IsAntichain (· ⊆ ·)
      (({{0, 1, 2}, {0, 3}, {1, 3}} : Finset (Finset (Fin 4))) : Set (Finset (Fin 4))) := by
    intro a ha b hb hne hsub
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact hne rfl
    · exact absurd (hsub (by decide : (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)))) (by decide)
    · exact absurd (hsub (by decide : (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)))) (by decide)
    · exact absurd (hsub (by decide : (3 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)))) (by decide)
    · exact hne rfl
    · exact absurd (hsub (by decide : (0 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)))) (by decide)
    · exact absurd (hsub (by decide : (3 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)))) (by decide)
    · exact absurd (hsub (by decide : (1 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)))) (by decide)
    · exact hne rfl
  refine ⟨(isIrredundantPosDNF_iff_isAntichain _).mpr hanti, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.areMutuallyIntersecting_iff]
    decide
  · decide
  · decide
  · decide
  · decide

/-- **Self-dual counterexample to Remark 10 (`deletion`, `main.tex:202-204`)**: even on Lemma 5's
own self-dual majority PIDNF `majorityDNF 5` on `Fin 5`, for `e = {0, 1, 2}` and `p = {0, 1} ⊂ e`,
`|H - p| < |H|` (specifically `7 < 10`). -/
theorem counterexample_remark_deletion_selfDual :
    let H : Finset (Finset (Fin 5)) := majorityDNF 5
    let e : Finset (Fin 5) := {0, 1, 2}
    let p : Finset (Fin 5) := {0, 1}
    IsSelfDual (evalPosDNF H) ∧ IsIrredundantPosDNF H ∧ Finset.AreMutuallyIntersecting H H ∧
      e ∈ H ∧ p ⊂ e ∧ (removeVertices H p).card < H.card := by
  have h5 : Odd 5 := ⟨2, rfl⟩
  obtain ⟨hsd, hpid, _⟩ := lemma_number_of_implicants h5
  refine ⟨hsd, hpid.isIrredundant, areMutuallyIntersecting_majorityDNF h5, by decide, by decide,
    by decide⟩

/-- **Sharp repair 1 of Remark 10 (`deletion`)**: when `|p| ≤ 1`, removing `p` from a Sperner
hypergraph (PIDNF) `H` is injective on hyperedges, so `|H - p| = |H|`. -/
theorem card_removeVertices_eq_of_card_le_one {H : Finset (Finset V)}
    (hirr : IsIrredundantPosDNF H) {p : Finset V} (hp : p.card ≤ 1) :
    (removeVertices H p).card = H.card := by
  have hanti := (isIrredundantPosDNF_iff_isAntichain H).mp hirr
  refine card_removeVertices_eq_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ ?_
  dsimp only at heq
  by_contra hne
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with hp0 | hp1
  · have hpe : p = ∅ := Finset.card_eq_zero.mp hp0
    subst hpe
    simp only [Finset.sdiff_empty] at heq
    exact hne heq
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hp1
    by_cases hv₁ : v ∈ e₁ <;> by_cases hv₂ : v ∈ e₂
    · apply hne
      ext x
      by_cases hxv : x = v
      · subst hxv; exact ⟨fun _ ↦ hv₂, fun _ ↦ hv₁⟩
      · have h1 : x ∈ e₁ \ {v} ↔ x ∈ e₁ := by simp [hxv]
        have h2 : x ∈ e₂ \ {v} ↔ x ∈ e₂ := by simp [hxv]
        rw [← h1, heq, h2]
    · have hsub : e₂ ⊆ e₁ := by
        intro x hx
        have hxv : x ≠ v := fun h ↦ hv₂ (h ▸ hx)
        have hx' : x ∈ e₂ \ {v} := Finset.mem_sdiff.mpr ⟨hx, by simp [hxv]⟩
        rw [← heq] at hx'
        exact (Finset.mem_sdiff.mp hx').1
      exact hanti he₂ he₁ (Ne.symm hne) hsub
    · have hsub : e₁ ⊆ e₂ := by
        intro x hx
        have hxv : x ≠ v := fun h ↦ hv₁ (h ▸ hx)
        have hx' : x ∈ e₁ \ {v} := Finset.mem_sdiff.mpr ⟨hx, by simp [hxv]⟩
        rw [heq] at hx'
        exact (Finset.mem_sdiff.mp hx').1
      exact hanti he₁ he₂ hne hsub
    · apply hne
      have h1 : e₁ \ {v} = e₁ :=
        Finset.sdiff_singleton_eq_erase v e₁ ▸ Finset.erase_eq_of_notMem hv₁
      have h2 : e₂ \ {v} = e₂ :=
        Finset.sdiff_singleton_eq_erase v e₂ ▸ Finset.erase_eq_of_notMem hv₂
      rw [← h1, heq, h2]

/-- **Sharp repair 2 of Remark 10 (`deletion`)**: for any PIDNF `H`, `e ∈ H`, and strict subset
`p ⊂ e`, no hyperedge collapses to `∅` in `H - p` (`∅ ∉ H - p`) and `e \ p ∈ H - p`. -/
theorem empty_notMem_removeVertices_of_ssubset {H : Finset (Finset V)}
    (hirr : IsIrredundantPosDNF H) {e p : Finset V} (he : e ∈ H) (hpe : p ⊂ e) :
    ∅ ∉ removeVertices H p ∧ e \ p ∈ removeVertices H p := by
  have hanti := (isIrredundantPosDNF_iff_isAntichain H).mp hirr
  refine ⟨?_, mem_removeVertices_iff.mpr ⟨e, he, rfl⟩⟩
  intro hemp
  obtain ⟨f, hfH, hfeq⟩ := mem_removeVertices_iff.mp hemp
  have hfsub : f ⊆ p := Finset.sdiff_eq_empty_iff_subset.mp hfeq
  have hfe : f ⊆ e := hfsub.trans hpe.subset
  have hEq : f = e := hanti.eq hfH he hfe
  exact hpe.not_subset (hEq ▸ hfsub)

end PartitionAndRemarkDeletion

section AlgorithmTwo

variable {V : Type*} [DecidableEq V]

/-- **Algorithm 2 (`alg:hitting_sets_subset`, `main.tex:211-223`)**: given `H`, `e ∈ H`, nonempty
`s ⊆ e`, and a recursive hitting-set counter `countSub`, removes `e \ s` to form `H₁`, removes
`N_{H₁}(s)` to form `H₂`, sets `n₁ = |V(H₁) \ (V(H₂) ∪ s)|`, and returns `2^{n₁} · countSub H₂`. -/
def algHittingSetsSubset (H : Finset (Finset V)) (e s : Finset V)
    (countSub : Finset (Finset V) → ℕ) : ℕ :=
  let H₁ := removeVertices H (e \ s)
  let H₂ := H₁ \ edgeNeighborhood H₁ s
  let n₁ := (vertexSet H₁ \ (vertexSet H₂ ∪ s)).card
  2 ^ n₁ * countSub H₂

/-- Strict hyperedge-count decrease for Algorithm 2's recursive subproblem `H₂`, ensuring
well-founded termination on `H.card`. -/
theorem card_h2_lt_card {H : Finset (Finset V)} {e s : Finset V} (he : e ∈ H)
    (hse : s ⊆ e) (hsne : s.Nonempty) :
    (removeVertices H (e \ s) \ edgeNeighborhood (removeVertices H (e \ s)) s).card < H.card := by
  let H₁ := removeVertices H (e \ s)
  have hsH₁ : s ∈ H₁ := by
    refine mem_removeVertices_iff.mpr ⟨e, he, ?_⟩
    exact Finset.sdiff_sdiff_eq_self hse
  have hsN : s ∈ edgeNeighborhood H₁ s :=
    mem_edgeNeighborhood_iff.mpr ⟨hsH₁, by simpa using hsne⟩
  have hssub : H₁ \ edgeNeighborhood H₁ s ⊂ H₁ := by
    refine Finset.sdiff_subset.ssubset_of_ne fun heq ↦ ?_
    have hmem : s ∈ H₁ \ edgeNeighborhood H₁ s := heq.symm ▸ hsH₁
    exact (Finset.mem_sdiff.mp hmem).2 hsN
  exact lt_of_lt_of_le (Finset.card_lt_card hssub) (card_removeVertices_le H (e \ s))

/-- **Lemma 11 (`algorithm_subset`, `main.tex:226-234`)**: Algorithm 2 computes `|hit_H(e, s)|`
exactly for every finite hypergraph `H`, `e ∈ H`, and `s ⊆ e` (unconditionally, without requiring
Remark `deletion` or even nonemptiness of `s`). -/
theorem lemma_algorithm_subset {H : Finset (Finset V)} {e s : Finset V} (he : e ∈ H)
    (hse : s ⊆ e) :
    algHittingSetsSubset H e s (fun K ↦ (hittingSets K).card) =
      (hittingSetsWithInter H e s).card := by
  let p := e \ s
  let H₁ := removeVertices H p
  let H₂ := H₁ \ edgeNeighborhood H₁ s
  let V₁ := vertexSet H₁ \ (vertexSet H₂ ∪ s)
  change 2 ^ V₁.card * (hittingSets H₂).card = (hittingSetsWithInter H e s).card
  have hVH₁ : vertexSet H₁ = vertexSet H \ p := vertexSet_removeVertices H p
  have hsH₁ : s ∈ H₁ := mem_removeVertices_iff.mpr ⟨e, he, Finset.sdiff_sdiff_eq_self hse⟩
  have hs_sub_VH₁ : s ⊆ vertexSet H₁ := subset_vertexSet_of_mem hsH₁
  have hVH₂_sub_VH₁ : vertexSet H₂ ⊆ vertexSet H₁ := vertexSet_mono Finset.sdiff_subset
  have hdisj_s_VH₂ : Disjoint s (vertexSet H₂) := by
    rw [Finset.disjoint_left]
    intro v hvs hv2
    obtain ⟨f, hf2, hvf⟩ := mem_vertexSet_iff.mp hv2
    obtain ⟨hf1, hfnotN⟩ := Finset.mem_sdiff.mp hf2
    apply hfnotN
    exact mem_edgeNeighborhood_iff.mpr ⟨hf1, ⟨v, Finset.mem_inter.mpr ⟨hvf, hvs⟩⟩⟩
  have hdisj_s_p : Disjoint s p := Finset.disjoint_sdiff
  have hsp_eq_e : s ∪ p = e := Finset.union_sdiff_of_subset hse
  have hcard_prod : 2 ^ V₁.card * (hittingSets H₂).card =
      (V₁.powerset ×ˢ hittingSets H₂).card := by
    rw [Finset.card_product, Finset.card_powerset]
  rw [hcard_prod]
  refine Finset.card_bij (fun (q : Finset V × Finset V) _ ↦ s ∪ q.2 ∪ q.1) ?_ ?_ ?_
  · rintro ⟨u, t₂⟩ hq
    obtain ⟨hu, ht₂⟩ := Finset.mem_product.mp hq
    have hu_sub : u ⊆ V₁ := Finset.mem_powerset.mp hu
    obtain ⟨ht₂_sub, ht₂_tr⟩ := mem_hittingSets_iff_isTransversal.mp ht₂
    let t := s ∪ t₂ ∪ u
    have ht_sub_VH₁ : t ⊆ vertexSet H₁ :=
      Finset.union_subset (Finset.union_subset hs_sub_VH₁ (ht₂_sub.trans hVH₂_sub_VH₁))
        (hu_sub.trans Finset.sdiff_subset)
    have ht_disj_p : Disjoint t p := by
      rw [hVH₁] at ht_sub_VH₁
      exact Finset.disjoint_of_subset_left ht_sub_VH₁ Finset.sdiff_disjoint
    have ht_inter_e : t ∩ e = s := by
      rw [← hsp_eq_e, Finset.inter_union_distrib_left,
        Finset.disjoint_iff_inter_eq_empty.mp ht_disj_p, Finset.union_empty]
      exact Finset.inter_eq_right.mpr
        (Finset.subset_union_left.trans Finset.subset_union_left)
    refine mem_hittingSetsWithInter_iff.mpr ⟨mem_hittingSets_iff_isTransversal.mpr ⟨?_, ?_⟩,
      ht_inter_e⟩
    · exact ht_sub_VH₁.trans (hVH₁ ▸ Finset.sdiff_subset)
    · intro f hf
      have hf1 : f \ p ∈ H₁ := mem_removeVertices_iff.mpr ⟨f, hf, rfl⟩
      by_cases hfN : f \ p ∈ edgeNeighborhood H₁ s
      · obtain ⟨v, hv⟩ := (mem_edgeNeighborhood_iff.mp hfN).2
        obtain ⟨hvf', hvs⟩ := Finset.mem_inter.mp hv
        have hvf : v ∈ f := (Finset.mem_sdiff.mp hvf').1
        exact ⟨v, Finset.mem_inter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hvs), hvf⟩⟩
      · have hf2 : f \ p ∈ H₂ := Finset.mem_sdiff.mpr ⟨hf1, hfN⟩
        obtain ⟨v, hv⟩ := ht₂_tr (f \ p) hf2
        obtain ⟨hvt₂, hvf'⟩ := Finset.mem_inter.mp hv
        have hvf : v ∈ f := (Finset.mem_sdiff.mp hvf').1
        exact ⟨v, Finset.mem_inter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hvt₂), hvf⟩⟩
  · rintro ⟨u₁, t₁⟩ hq₁ ⟨u₂, t₂⟩ hq₂ heq
    obtain ⟨hu₁, ht₁⟩ := Finset.mem_product.mp hq₁
    obtain ⟨hu₂, ht₂⟩ := Finset.mem_product.mp hq₂
    have hu₁_sub : u₁ ⊆ V₁ := Finset.mem_powerset.mp hu₁
    have hu₂_sub : u₂ ⊆ V₁ := Finset.mem_powerset.mp hu₂
    have ht₁_sub : t₁ ⊆ vertexSet H₂ := (mem_hittingSets_iff.mp ht₁).1
    have ht₂_sub : t₂ ⊆ vertexSet H₂ := (mem_hittingSets_iff.mp ht₂).1
    have hdisj_V₁_s : Disjoint V₁ s :=
      Finset.disjoint_of_subset_right Finset.subset_union_right Finset.sdiff_disjoint
    have hdisj_V₁_VH₂ : Disjoint V₁ (vertexSet H₂) :=
      Finset.disjoint_of_subset_right Finset.subset_union_left Finset.sdiff_disjoint
    have hu_eq : u₁ = u₂ := by
      have h1 : (s ∪ t₁ ∪ u₁) ∩ V₁ = u₁ := by
        ext v
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨(hvs | hvt) | hvu, hvV₁⟩
          · exact False.elim (Finset.disjoint_left.mp hdisj_V₁_s hvV₁ hvs)
          · exact False.elim (Finset.disjoint_left.mp hdisj_V₁_VH₂ hvV₁ (ht₁_sub hvt))
          · exact hvu
        · intro hvu; exact ⟨Or.inr hvu, hu₁_sub hvu⟩
      have h2 : (s ∪ t₂ ∪ u₂) ∩ V₁ = u₂ := by
        ext v
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨(hvs | hvt) | hvu, hvV₁⟩
          · exact False.elim (Finset.disjoint_left.mp hdisj_V₁_s hvV₁ hvs)
          · exact False.elim (Finset.disjoint_left.mp hdisj_V₁_VH₂ hvV₁ (ht₂_sub hvt))
          · exact hvu
        · intro hvu; exact ⟨Or.inr hvu, hu₂_sub hvu⟩
      rw [← h1, heq, h2]
    have ht_eq : t₁ = t₂ := by
      have h1 : (s ∪ t₁ ∪ u₁) ∩ vertexSet H₂ = t₁ := by
        ext v
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨(hvs | hvt) | hvu, hv2⟩
          · exact False.elim (Finset.disjoint_left.mp hdisj_s_VH₂ hvs hv2)
          · exact hvt
          · exact False.elim (Finset.disjoint_left.mp hdisj_V₁_VH₂ (hu₁_sub hvu) hv2)
        · intro hvt; exact ⟨Or.inl (Or.inr hvt), ht₁_sub hvt⟩
      have h2 : (s ∪ t₂ ∪ u₂) ∩ vertexSet H₂ = t₂ := by
        ext v
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨(hvs | hvt) | hvu, hv2⟩
          · exact False.elim (Finset.disjoint_left.mp hdisj_s_VH₂ hvs hv2)
          · exact hvt
          · exact False.elim (Finset.disjoint_left.mp hdisj_V₁_VH₂ (hu₂_sub hvu) hv2)
        · intro hvt; exact ⟨Or.inl (Or.inr hvt), ht₂_sub hvt⟩
      rw [← h1, heq, h2]
    exact Prod.ext hu_eq ht_eq
  · intro t ht
    obtain ⟨htH, hte⟩ := mem_hittingSetsWithInter_iff.mp ht
    obtain ⟨ht_sub_VH, ht_tr⟩ := mem_hittingSets_iff_isTransversal.mp htH
    have hs_sub_t : s ⊆ t := hte ▸ Finset.inter_subset_left
    have ht_disj_p : Disjoint t p := by
      rw [Finset.disjoint_left]
      intro v hvt hvp
      have hve : v ∈ e := (Finset.mem_sdiff.mp hvp).1
      have hvs : v ∈ s := hte ▸ Finset.mem_inter.mpr ⟨hvt, hve⟩
      exact (Finset.mem_sdiff.mp hvp).2 hvs
    have ht_sub_VH₁ : t ⊆ vertexSet H₁ := by
      rw [hVH₁]
      intro v hvt
      exact Finset.mem_sdiff.mpr ⟨ht_sub_VH hvt, Finset.disjoint_left.mp ht_disj_p hvt⟩
    let u := t ∩ V₁
    let t₂ := t ∩ vertexSet H₂
    refine ⟨(u, t₂), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      mem_hittingSets_iff_isTransversal.mpr ⟨Finset.inter_subset_right, ?_⟩⟩, ?_⟩
    · intro f₂ hf₂
      have hf₁ : f₂ ∈ H₁ := (Finset.mem_sdiff.mp hf₂).1
      obtain ⟨f, hfH, rfl⟩ := mem_removeVertices_iff.mp hf₁
      obtain ⟨v, hv⟩ := ht_tr f hfH
      obtain ⟨hvt, hvf⟩ := Finset.mem_inter.mp hv
      have hvnp : v ∉ p := Finset.disjoint_left.mp ht_disj_p hvt
      have hvf' : v ∈ f \ p := Finset.mem_sdiff.mpr ⟨hvf, hvnp⟩
      have hv2 : v ∈ vertexSet H₂ := subset_vertexSet_of_mem hf₂ hvf'
      exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvt, hv2⟩, hvf'⟩⟩
    · ext v
      simp only [u, t₂, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ((hvs | ⟨hvt, _⟩) | ⟨hvt, _⟩)
        · exact hs_sub_t hvs
        · exact hvt
        · exact hvt
      · intro hvt
        by_cases hvs : v ∈ s
        · exact Or.inl (Or.inl hvs)
        · by_cases hv2 : v ∈ vertexSet H₂
          · exact Or.inl (Or.inr ⟨hvt, hv2⟩)
          · exact Or.inr ⟨hvt, Finset.mem_sdiff.mpr
              ⟨ht_sub_VH₁ hvt, by simp [hv2, hvs]⟩⟩

end AlgorithmTwo

section ConnectedComponentsAndAlgorithmThree

variable {V : Type*} [DecidableEq V]

/-- Binary product formula for hitting sets of vertex-disjoint hypergraphs (`main.tex:241`). -/
theorem card_hittingSets_union_of_disjoint_vertexSet {H₁ H₂ : Finset (Finset V)}
    (hdisj : Disjoint (vertexSet H₁) (vertexSet H₂)) :
    (hittingSets (H₁ ∪ H₂)).card = (hittingSets H₁).card * (hittingSets H₂).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun t _ ↦ (t ∩ vertexSet H₁, t ∩ vertexSet H₂)) ?_ ?_ ?_
  · intro t ht
    obtain ⟨_, htr⟩ := mem_hittingSets_iff_isTransversal.mp ht
    refine Finset.mem_product.mpr
      ⟨mem_hittingSets_iff_isTransversal.mpr ⟨Finset.inter_subset_right, fun e he ↦ ?_⟩,
        mem_hittingSets_iff_isTransversal.mpr ⟨Finset.inter_subset_right, fun e he ↦ ?_⟩⟩
    · obtain ⟨v, hv⟩ := htr e (Finset.mem_union_left _ he)
      obtain ⟨hvt, hve⟩ := Finset.mem_inter.mp hv
      exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvt, subset_vertexSet_of_mem he hve⟩,
        hve⟩⟩
    · obtain ⟨v, hv⟩ := htr e (Finset.mem_union_right _ he)
      obtain ⟨hvt, hve⟩ := Finset.mem_inter.mp hv
      exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvt, subset_vertexSet_of_mem he hve⟩,
        hve⟩⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have ht₁_sub : t₁ ⊆ vertexSet H₁ ∪ vertexSet H₂ :=
      vertexSet_union H₁ H₂ ▸ (mem_hittingSets_iff.mp ht₁).1
    have ht₂_sub : t₂ ⊆ vertexSet H₁ ∪ vertexSet H₂ :=
      vertexSet_union H₁ H₂ ▸ (mem_hittingSets_iff.mp ht₂).1
    have h1 : t₁ ∩ vertexSet H₁ = t₂ ∩ vertexSet H₁ := congrArg Prod.fst heq
    have h2 : t₁ ∩ vertexSet H₂ = t₂ ∩ vertexSet H₂ := congrArg Prod.snd heq
    have hu₁ : t₁ = (t₁ ∩ vertexSet H₁) ∪ (t₁ ∩ vertexSet H₂) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr ht₁_sub]
    have hu₂ : t₂ = (t₂ ∩ vertexSet H₁) ∪ (t₂ ∩ vertexSet H₂) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr ht₂_sub]
    rw [hu₁, hu₂, h1, h2]
  · rintro ⟨t₁, t₂⟩ hq
    obtain ⟨ht₁, ht₂⟩ := Finset.mem_product.mp hq
    obtain ⟨ht₁_sub, ht₁_tr⟩ := mem_hittingSets_iff_isTransversal.mp ht₁
    obtain ⟨ht₂_sub, ht₂_tr⟩ := mem_hittingSets_iff_isTransversal.mp ht₂
    refine ⟨t₁ ∪ t₂, mem_hittingSets_iff_isTransversal.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [vertexSet_union]
      exact Finset.union_subset_union ht₁_sub ht₂_sub
    · intro e he
      rcases Finset.mem_union.mp he with he₁ | he₂
      · exact (ht₁_tr e he₁).mono (Finset.inter_subset_inter Finset.subset_union_left Subset.rfl)
      · exact (ht₂_tr e he₂).mono (Finset.inter_subset_inter Finset.subset_union_right Subset.rfl)
    · apply Prod.ext
      · dsimp only
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr ht₁_sub,
          Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left ht₂_sub hdisj.symm),
          Finset.union_empty]
      · dsimp only
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left ht₁_sub hdisj),
          Finset.empty_union, Finset.inter_eq_left.mpr ht₂_sub]

/-- Edge family of the connected component containing vertex `v` in `toActiveHypergraph H`. -/
noncomputable def edgeComponentOf (H : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  @Finset.filter (Finset V)
    (fun e ↦ ∀ u ∈ e, (toActiveHypergraph H).VertReachable v u)
    (Classical.decPred _) H

/-- Membership in `edgeComponentOf H v`. -/
theorem mem_edgeComponentOf_iff {H : Finset (Finset V)} {v : V} {e : Finset V} :
    e ∈ edgeComponentOf H v ↔ e ∈ H ∧ ∀ u ∈ e, (toActiveHypergraph H).VertReachable v u := by
  simp [edgeComponentOf]

/-- The set of connected-component subhypergraphs of `H` (`main.tex:241,257`). -/
noncomputable def hypergraphComponents (H : Finset (Finset V)) : Finset (Finset (Finset V)) :=
  (vertexSet H).image (edgeComponentOf H)

/-- Active vertex set of `edgeComponentOf H v` equals `(toActiveHypergraph H).componentOf v`
(for `v ∈ vertexSet H` and `∅ ∉ H`). -/
theorem vertexSet_edgeComponentOf {H : Finset (Finset V)} {v : V} :
    (vertexSet (edgeComponentOf H v) : Set V) = (toActiveHypergraph H).componentOf v := by
  ext w
  rw [Finset.mem_coe, mem_vertexSet_iff, Hypergraph.mem_componentOf_iff]
  constructor
  · rintro ⟨e, heComp, hwe⟩
    exact (mem_edgeComponentOf_iff.mp heComp).2 w hwe
  · intro hreach
    have hwV : w ∈ vertexSet H := by simpa using hreach.mem_right
    obtain ⟨e, heH, hwe⟩ := mem_vertexSet_iff.mp hwV
    refine ⟨e, mem_edgeComponentOf_iff.mpr ⟨heH, fun u hue ↦ ?_⟩, hwe⟩
    exact hreach.trans
      (Hypergraph.VertReachable.of_mem_edgeSet
        (coe_mem_toActiveHypergraph_edgeSet_iff.mpr heH) hwe hue)

/-- Every connected component `G ∈ hypergraphComponents H` is nonempty and contained in `H`. -/
theorem mem_hypergraphComponents_nonempty_and_subset {H : Finset (Finset V)}
    {G : Finset (Finset V)} (hG : G ∈ hypergraphComponents H) :
    G.Nonempty ∧ G ⊆ H := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hG
  obtain ⟨e, heH, hve⟩ := mem_vertexSet_iff.mp hv
  refine ⟨⟨e, mem_edgeComponentOf_iff.mpr ⟨heH, fun u hue ↦ ?_⟩⟩, fun f hf ↦
    (mem_edgeComponentOf_iff.mp hf).1⟩
  exact Hypergraph.VertReachable.of_mem_edgeSet
    (coe_mem_toActiveHypergraph_edgeSet_iff.mpr heH) hve hue

/-- Distinct connected components of `H` have disjoint active vertex sets. -/
theorem pairwiseDisjoint_vertexSet_hypergraphComponents (H : Finset (Finset V)) :
    (hypergraphComponents H : Set (Finset (Finset V))).PairwiseDisjoint vertexSet := by
  intro G₁ hG₁ G₂ hG₂ hne
  obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hG₁
  obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hG₂
  change Disjoint (vertexSet (edgeComponentOf H v₁)) (vertexSet (edgeComponentOf H v₂))
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  apply hne
  have hr₁ : (toActiveHypergraph H).VertReachable v₁ w := by
    have : w ∈ (toActiveHypergraph H).componentOf v₁ :=
      vertexSet_edgeComponentOf (H := H) (v := v₁) ▸ Finset.mem_coe.mpr hw₁
    exact Hypergraph.mem_componentOf_iff.mp this
  have hr₂ : (toActiveHypergraph H).VertReachable v₂ w := by
    have : w ∈ (toActiveHypergraph H).componentOf v₂ :=
      vertexSet_edgeComponentOf (H := H) (v := v₂) ▸ Finset.mem_coe.mpr hw₂
    exact Hypergraph.mem_componentOf_iff.mp this
  have hr₁₂ : (toActiveHypergraph H).VertReachable v₁ v₂ := hr₁.trans hr₂.symm
  ext e
  simp only [mem_edgeComponentOf_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h u hu ↦ hr₁₂.symm.trans (h u hu), fun h u hu ↦ hr₁₂.trans (h u hu)⟩

/-- For any hypergraph `H` with `∅ ∉ H`, the connected components cover `H`. -/
theorem biUnion_hypergraphComponents {H : Finset (Finset V)} (hne : ∅ ∉ H) :
    (hypergraphComponents H).biUnion id = H := by
  ext e
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨G, hG, heG⟩
    exact (mem_hypergraphComponents_nonempty_and_subset hG).2 heG
  · intro heH
    have hene : e.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hne (h0 ▸ heH)
    obtain ⟨v, hve⟩ := hene
    refine ⟨edgeComponentOf H v,
      Finset.mem_image.mpr ⟨v, subset_vertexSet_of_mem heH hve, rfl⟩,
      mem_edgeComponentOf_iff.mpr ⟨heH, fun u hue ↦ ?_⟩⟩
    exact Hypergraph.VertReachable.of_mem_edgeSet
      (coe_mem_toActiveHypergraph_edgeSet_iff.mpr heH) hve hue

/-- **Connected-component hitting-set product formula (`main.tex:241`)**: if `∅ ∉ H`, then
`|hit_H| = ∏_{G ∈ hypergraphComponents H} |hit_G|`. -/
theorem card_hittingSets_eq_prod_components {H : Finset (Finset V)} (hne : ∅ ∉ H) :
    (hittingSets H).card = ∏ G ∈ hypergraphComponents H, (hittingSets G).card := by
  have hgen : ∀ 𝒞 : Finset (Finset (Finset V)),
      (𝒞 : Set (Finset (Finset V))).PairwiseDisjoint vertexSet →
        (hittingSets (𝒞.biUnion id)).card = ∏ G ∈ 𝒞, (hittingSets G).card := by
    intro 𝒞
    induction 𝒞 using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert G 𝒞 hGnot ih =>
      intro hpw
      rw [Finset.biUnion_insert, id_eq, Finset.prod_insert hGnot]
      have hpw' : (𝒞 : Set (Finset (Finset V))).PairwiseDisjoint vertexSet :=
        hpw.subset (Finset.coe_subset.mpr (Finset.subset_insert G 𝒞))
      have hdisj : Disjoint (vertexSet G) (vertexSet (𝒞.biUnion id)) := by
        rw [Finset.disjoint_left]
        intro v hvG hv𝒞
        obtain ⟨e, he𝒞, hve⟩ := mem_vertexSet_iff.mp hv𝒞
        obtain ⟨G', hG'𝒞, heG'⟩ := Finset.mem_biUnion.mp he𝒞
        have hneG : G ≠ G' := fun h ↦ hGnot (h ▸ hG'𝒞)
        have hd := hpw (Finset.mem_coe.mpr (Finset.mem_insert_self G 𝒞))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hG'𝒞)) hneG
        exact Finset.disjoint_left.mp hd hvG (subset_vertexSet_of_mem heG' hve)
      rw [card_hittingSets_union_of_disjoint_vertexSet hdisj, ih hpw']
  have h := hgen (hypergraphComponents H) (pairwiseDisjoint_vertexSet_hypergraphComponents H)
  rwa [biUnion_hypergraphComponents hne] at h

/-- **Algorithm 3 (`alg:hitting_sets`, `main.tex:253-278`)**: recursively computes `|hit_H|` by
decomposing `H` into its connected components `G ∈ hypergraphComponents H`, picking a hyperedge
`e ∈ G` in each component, and summing Algorithm 2 (`algHittingSetsSubset`) over all nonempty
subsets `s ⊆ e`. -/
noncomputable def algCountHittingSets (H : Finset (Finset V)) : ℕ :=
  if _hemp : H = ∅ then
    1
  else if _h0 : ∅ ∈ H then
    0
  else
    ∏ G ∈ (hypergraphComponents H).attach,
      let hG := mem_hypergraphComponents_nonempty_and_subset G.2
      let e := Classical.choose hG.1
      have heG : e ∈ G.1 := Classical.choose_spec hG.1
      ∑ s ∈ (e.powerset.filter Finset.Nonempty).attach,
        let H₁ := removeVertices G.1 (e \ s.1)
        let H₂ := H₁ \ edgeNeighborhood H₁ s.1
        have hlt : H₂.card < H.card := by
          have hs := Finset.mem_filter.mp s.2
          exact lt_of_lt_of_le (card_h2_lt_card heG (Finset.mem_powerset.mp hs.1) hs.2)
            (Finset.card_le_card hG.2)
        2 ^ (vertexSet H₁ \ (vertexSet H₂ ∪ s.1)).card * algCountHittingSets H₂
termination_by H.card

/-- **Lemma 13 (`main.tex:280-285`)**: Algorithm 3 (`algCountHittingSets`) correctly computes
`|hit_H|` for every finite hypergraph `H`. -/
theorem lemma_algCountHittingSets_correct (H : Finset (Finset V)) :
    algCountHittingSets H = (hittingSets H).card := by
  induction hn : H.card using Nat.strong_induction_on generalizing H with
  | _ m ih =>
    subst hn
    rw [algCountHittingSets]
    split_ifs with hemp h0
    · subst hemp
      simp
    · rw [hittingSets_eq_empty_of_empty_mem h0, Finset.card_empty]
    · rw [card_hittingSets_eq_prod_components h0, ← Finset.prod_attach (hypergraphComponents H)]
      refine Finset.prod_congr rfl fun G _ ↦ ?_
      have hG := mem_hypergraphComponents_nonempty_and_subset G.2
      set e := Classical.choose hG.1
      have heG : e ∈ G.1 := Classical.choose_spec hG.1
      rw [lemma_hit_subset_card_sum heG,
        ← Finset.sum_attach (e.powerset.filter Finset.Nonempty)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs := Finset.mem_filter.mp s.2
      have hse : s.1 ⊆ e := Finset.mem_powerset.mp hs.1
      have hsne : s.1.Nonempty := hs.2
      let H₁ := removeVertices G.1 (e \ s.1)
      let H₂ := H₁ \ edgeNeighborhood H₁ s.1
      have hlt : H₂.card < H.card :=
        lt_of_lt_of_le (card_h2_lt_card heG hse hsne) (Finset.card_le_card hG.2)
      change 2 ^ (vertexSet H₁ \ (vertexSet H₂ ∪ s.1)).card * algCountHittingSets H₂ =
        (hittingSetsWithInter G.1 e s.1).card
      rw [ih H₂.card hlt H₂ rfl]
      exact lemma_algorithm_subset heG hse

/-- **Witness for the subscript typo in Algorithm 3 line 4 (`main.tex:263`)**: on Example 14's own
disconnected subhypergraph `H₂ = {{4}, {1, 2}}` (`main.tex:289`), `H₂` has two components of
hitting-set counts `1` and `3` (`|hit_{H₂}| = 3`), whereas evaluating
`∑_{∅ ≠ s ⊆ e} |hit_{H₂}(e, s)|` (using the global `H₂` instead of the component `G_i`) multiplies
`3 * 3 = 9 ≠ 3`. -/
theorem counterexample_alg3_line263_literal_subscript :
    let H₂ : Finset (Finset (Fin 5)) := {{4}, {1, 2}}
    let G₁ : Finset (Finset (Fin 5)) := {{4}}
    let G₂ : Finset (Finset (Fin 5)) := {{1, 2}}
    H₂ = G₁ ∪ G₂ ∧ Disjoint (vertexSet G₁) (vertexSet G₂) ∧
      (hittingSets G₁).card = 1 ∧ (hittingSets G₂).card = 3 ∧
      (hittingSets H₂).card = 3 ∧
      (∑ s ∈ ({4} : Finset (Fin 5)).powerset.filter Finset.Nonempty,
        (hittingSetsWithInter H₂ {4} s).card) *
      (∑ s ∈ ({1, 2} : Finset (Fin 5)).powerset.filter Finset.Nonempty,
        (hittingSetsWithInter H₂ {1, 2} s).card) = 9 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [← lemma_hit_subset_card_sum (by decide : ({4} : Finset (Fin 5)) ∈ _),
    ← lemma_hit_subset_card_sum (by decide : ({1, 2} : Finset (Fin 5)) ∈ _)]
  decide

end ConnectedComponentsAndAlgorithmThree

section RunningExamples

/-- The running example hypergraph `H = {{0,3},{0,4},{1,3,4},{0,1,2},{2,3,4}}` of Examples 8, 12,
and 14, and Figure 1 (`main.tex:166-168,236-238,247,288-292`). -/
@[expose] def exampleHypergraph : Finset (Finset (Fin 5)) :=
  {{0, 3}, {0, 4}, {1, 3, 4}, {0, 1, 2}, {2, 3, 4}}

/-- `exampleHypergraph` has all 5 vertices active, is a PIDNF, and satisfies `eq:intersect`. -/
theorem exampleHypergraph_props :
    vertexSet exampleHypergraph = Finset.univ ∧
      IsIrredundantPosDNF exampleHypergraph ∧
      Finset.AreMutuallyIntersecting exampleHypergraph exampleHypergraph := by
  have hanti : IsAntichain (· ⊆ ·) (exampleHypergraph : Set (Finset (Fin 5))) := by
    intro a ha b hb hne hsub
    simp only [exampleHypergraph, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact hne rfl
    · exact absurd (hsub (by decide : (3 : Fin 5) ∈ ({0, 3} : Finset (Fin 5)))) (by decide)
    · exact absurd (hsub (by decide : (0 : Fin 5) ∈ ({0, 3} : Finset (Fin 5)))) (by decide)
    · exact absurd (hsub (by decide : (3 : Fin 5) ∈ ({0, 3} : Finset (Fin 5)))) (by decide)
    · exact absurd (hsub (by decide : (0 : Fin 5) ∈ ({0, 3} : Finset (Fin 5)))) (by decide)
    · exact absurd (hsub (by decide : (4 : Fin 5) ∈ ({0, 4} : Finset (Fin 5)))) (by decide)
    · exact hne rfl
    · exact absurd (hsub (by decide : (0 : Fin 5) ∈ ({0, 4} : Finset (Fin 5)))) (by decide)
    · exact absurd (hsub (by decide : (4 : Fin 5) ∈ ({0, 4} : Finset (Fin 5)))) (by decide)
    · exact absurd (hsub (by decide : (0 : Fin 5) ∈ ({0, 4} : Finset (Fin 5)))) (by decide)
    · exact absurd (hsub (by decide : (1 : Fin 5) ∈ ({1, 3, 4} : Finset (Fin 5)))) (by decide)
    · exact absurd (hsub (by decide : (1 : Fin 5) ∈ ({1, 3, 4} : Finset (Fin 5)))) (by decide)
    · exact hne rfl
    · exact absurd (hsub (by decide : (3 : Fin 5) ∈ ({1, 3, 4} : Finset (Fin 5)))) (by decide)
    · exact absurd (hsub (by decide : (1 : Fin 5) ∈ ({1, 3, 4} : Finset (Fin 5)))) (by decide)
    · exact absurd (hsub (by decide : (1 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5)))) (by decide)
    · exact absurd (hsub (by decide : (1 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5)))) (by decide)
    · exact absurd (hsub (by decide : (0 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5)))) (by decide)
    · exact hne rfl
    · exact absurd (hsub (by decide : (0 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5)))) (by decide)
    · exact absurd (hsub (by decide : (2 : Fin 5) ∈ ({2, 3, 4} : Finset (Fin 5)))) (by decide)
    · exact absurd (hsub (by decide : (2 : Fin 5) ∈ ({2, 3, 4} : Finset (Fin 5)))) (by decide)
    · exact absurd (hsub (by decide : (2 : Fin 5) ∈ ({2, 3, 4} : Finset (Fin 5)))) (by decide)
    · exact absurd (hsub (by decide : (3 : Fin 5) ∈ ({2, 3, 4} : Finset (Fin 5)))) (by decide)
    · exact hne rfl
  refine ⟨by decide, (isIrredundantPosDNF_iff_isAntichain _).mpr hanti, ?_⟩
  rw [Finset.areMutuallyIntersecting_iff]
  decide

/-- **Example 8 (`main.tex:166-168`)**: `H - {3} = {{0}, {0, 4}, {1, 4}, {0, 1, 2}, {2, 4}}`. -/
theorem example_one_deletion :
    removeVertices exampleHypergraph {3} = {{0}, {0, 4}, {1, 4}, {0, 1, 2}, {2, 4}} := by
  decide

/-- **Example 12 (`ex:algorithm_hit`, `main.tex:236-238`)**: for `e = {0, 3}` and `s = {0}`,
`H₂ = {{1, 4}, {2, 4}}`, `hit_{H₂} = {{4}, {1, 4}, {2, 4}, {1, 2}, {1, 2, 4}}`, `n₁ = 0`, and
`hit_H({0, 3}, {0}) = {{0, 4}, {0, 1, 4}, {0, 2, 4}, {0, 1, 2}, {0, 1, 2, 4}}` (size `5`). -/
theorem example_two_subset_zero :
    let H₁ := removeVertices exampleHypergraph ({0, 3} \ {0})
    let H₂ := H₁ \ edgeNeighborhood H₁ {0}
    H₂ = {{1, 4}, {2, 4}} ∧
      hittingSets H₂ = {{4}, {1, 4}, {2, 4}, {1, 2}, {1, 2, 4}} ∧
      (vertexSet H₁ \ (vertexSet H₂ ∪ {0})).card = 0 ∧
      hittingSetsWithInter exampleHypergraph {0, 3} {0} =
        {{0, 4}, {0, 1, 4}, {0, 2, 4}, {0, 1, 2}, {0, 1, 2, 4}} ∧
      (hittingSetsWithInter exampleHypergraph {0, 3} {0}).card = 5 := by
  decide

/-- **Example 14 (`main.tex:288-292`)**: `|hit_H({0, 3}, {3})| = 3`,
`|hit_H({0, 3}, {0, 3})| = 8`, `|hit_H| = 16`, `algCountHittingSets H = 16`, and `H` is
self-dual. -/
theorem example_three_self_dual :
    (hittingSetsWithInter exampleHypergraph {0, 3} {3}).card = 3 ∧
      (hittingSetsWithInter exampleHypergraph {0, 3} {0, 3}).card = 8 ∧
      (hittingSets exampleHypergraph).card = 16 ∧
      algCountHittingSets exampleHypergraph = 16 ∧
      IsSelfDual (evalPosDNF exampleHypergraph) := by
  have hc3 : (hittingSetsWithInter exampleHypergraph {0, 3} {3}).card = 3 := by decide
  have hc03 : (hittingSetsWithInter exampleHypergraph {0, 3} {0, 3}).card = 8 := by decide
  have hc : (hittingSets exampleHypergraph).card = 16 := by decide
  have halg : algCountHittingSets exampleHypergraph = 16 := by
    rw [lemma_algCountHittingSets_correct, hc]
  have hsd : IsSelfDual (evalPosDNF exampleHypergraph) := by
    obtain ⟨hV, hirr, hinter⟩ := exampleHypergraph_props
    have hiff := (not_isSelfDual_iff_card_hittingSets_gt (n := 5) (by omega)
      ((isPIDNF_iff _ _).mpr ⟨rfl, hirr⟩) hV hinter).2
    exact hiff.mpr (by rw [hc]; norm_num)
  exact ⟨hc3, hc03, hc, halg, hsd⟩

end RunningExamples

end Papers.arxiv_2505_09642
