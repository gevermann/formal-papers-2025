module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Vojtěch Rödl, Marcelo
   Sales, Mathias Schacht, "Relative Tur\'an densities of ordered graphs", arXiv:2501.06853,
   https://arxiv.org/abs/2501.06853v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06853.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-!
# Blow-Up Invariance of Ordered Relative Turán Density

Complete formalization of Section 2 of `arXiv:2501.06853v1` (Christian Reiher, Vojtěch Rödl,
Marcelo Sales, and Mathias Schacht, *Relative Turán densities of ordered graphs*) under standard
Lean axioms, proving that `orderedRelativeTuranDensity` is invariant under taking `t`-blow-ups
(`orderedRelativeTuranDensity_orderedBlowup`) for every finite linearly ordered graph `F` and
every integer `t ≥ 1`:

1. **Edgeless and order-isomorphic reductions**: evaluation `orderedRelativeTuranDensity ⊥ = 0` on
   finite linearly ordered vertex sets (`orderedRelativeTuranDensity_bot`) and invariance of both
   `orderedRelativeTuranDensity` and `orderedBlowup` under order isomorphisms.
2. **Transversal subgraphs and double-counting**: pullback `transversalSubgraph H' τ` of a
   spanning subgraph `H' ≤ orderedBlowup G n` along a transversal `τ : Fin m → Fin n`, and exact
   transversal edge sum `∑ τ, (transversalSubgraph H' τ).edgeSet.ncard = n ^ (m - 2) *
   H'.edgeSet.ncard` (`sum_ncard_edgeSet_transversalSubgraph`).
3. **Rich transversals**: `richTransversals G H' threshold` and the lower bound
   `ε * n ^ m ≤ #(richTransversals G H' (c + ε))` whenever `H'` retains at least `(c + 2 * ε)` of
   the edges of `orderedBlowup G n` (`mul_pow_le_card_richTransversals`).
4. **Crossing copies and Erdős hypergraph supersaturation**: `IsCrossingCopy`, pigeonhole
   selection of `f` vertex classes hosting at least `(ε / m.choose f) * n ^ f` crossing copies of
   `F` (`exists_strictMono_le_card_crossingCopies`), application of Erdős's 1964 multipartite
   hypergraph Turán bound (`TauCeti.UniformHypergraph`), fiber alignment, and extraction of an
   ordered copy of `orderedBlowup F t` (`exists_blowup_host_not_orderedFree`).

## Main declarations

- **Boundary and order-isomorphism lemmas**: `orderedBlowup_bot`,
  `orderedRelativeTuranDensity_bot`, `orderedRelativeTuranDensity_congr_orderIso`,
  `orderedBlowup_congr_orderIso`.
- **Transversal subgraphs and double-counting**: `transversalSubgraph`, `transversalSubgraph_def`,
  `transversalSubgraph_adj`, `transversalSubgraph_le_of_le_orderedBlowup`,
  `sum_ncard_edgeSet_transversalSubgraph`.
- **Rich transversals**: `richTransversals`, `richTransversals_eq_filter`,
  `mem_richTransversals_iff`, `mul_pow_le_card_richTransversals`.
- **Crossing copies and supersaturation**: `IsCrossingCopy`, `isCrossingCopy_def`,
  `isCrossingCopy_iff`, `crossingCopyFinset`, `mem_crossingCopyFinset_iff`,
  `exists_strictMono_le_card_crossingCopies`, `exists_blowup_host_not_orderedFree`.
- **Blow-up invariance**: `orderedRelativeTuranDensity_orderedBlowup`.

## Source correspondence

Source file: `main.tex`:
- Proposition 1.3 (`\label{lem:1620}`, `main.tex` lines 397–399) and Section 2
  (`\label{sec:blow}`, `main.tex` lines 404–466):
  - Transversal double-counting (`main.tex` line 430): `transversalSubgraph`,
    `sum_ncard_edgeSet_transversalSubgraph`.
  - Rich transversals bound (`main.tex` lines 440–450): `richTransversals`,
    `mul_pow_le_card_richTransversals`.
  - Crossing copies and Erdős (1964) hypergraph supersaturation (`main.tex` lines 452–465):
    `IsCrossingCopy`, `exists_strictMono_le_card_crossingCopies`,
    `exists_blowup_host_not_orderedFree`.
  - Main blow-up invariance identity: `orderedRelativeTuranDensity_orderedBlowup`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2501_06853

/-! ### 1. Edgeless case and order-isomorphism reductions -/

private lemma ncard_edgeSet_eq_card_edgeFinset' {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] : G.edgeSet.ncard = #G.edgeFinset := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma two_mul_ncard_edgeSet_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard = #(Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2) := by
  rw [ncard_edgeSet_eq_card_edgeFinset', ← G.dart_card_eq_twice_card_edges,
    ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun (d : G.Dart) ↦ (⟨d.toProd, d.adj⟩ : { p : V × V // G.Adj p.1 p.2 })
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun d ↦ by cases d; rfl
      right_inv := fun p ↦ by cases p; rfl }

/-- The ordered blow-up of the edgeless graph `⊥` is `⊥`. -/
@[simp]
theorem orderedBlowup_bot {W : Type*} (t : ℕ) :
    orderedBlowup (⊥ : SimpleGraph W) t = ⊥ := by
  ext p q
  simp

/-- On any finite linearly ordered vertex type `W`, the edgeless graph `⊥` has relative Turán
density `0`. -/
@[simp]
theorem orderedRelativeTuranDensity_bot {W : Type*} [Finite W] [LinearOrder W] :
    orderedRelativeTuranDensity (⊥ : SimpleGraph W) = 0 := by
  have := Fintype.ofFinite W
  rw [orderedRelativeTuranDensity_def]
  have hempty :
      { varsigma : ℝ | IsRelativeTuranLowerBound (⊥ : SimpleGraph W) varsigma } = ∅ := by
    ext ς
    simp only [Set.mem_ofPred_eq, isRelativeTuranLowerBound_iff, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨_, hfin⟩
    obtain ⟨G', _, hfree, _⟩ := hfin (Fintype.card W) ⊥
    let e : W ≃o Fin (Fintype.card W) := (Fintype.orderIsoFinOfCardEq W rfl).symm
    exact hfree ⟨OrderedCopy.ofStrictMono e e.strictMono fun h ↦ False.elim h⟩
  rw [hempty, Real.sSup_empty]

/-- Order-isomorphic pattern graphs have equal `orderedRelativeTuranDensity`. -/
theorem orderedRelativeTuranDensity_congr_orderIso {W₁ W₂ : Type*} [Preorder W₁] [Preorder W₂]
    (e : W₁ ≃o W₂) (F : SimpleGraph W₁) :
    orderedRelativeTuranDensity (F.map e.toEquiv) = orderedRelativeTuranDensity F :=
  le_antisymm
    (orderedRelativeTuranDensity_mono ⟨OrderedCopy.mapOrderIsoSymm F e⟩)
    (orderedRelativeTuranDensity_mono ⟨OrderedCopy.mapOrderIso F e⟩)

private lemma orderedBlowup_isOrderedContained_of_orderIso {U₁ U₂ : Type*}
    [Preorder U₁] [Preorder U₂] (φ : U₁ ≃o U₂) (H₁ : SimpleGraph U₁) (H₂ : SimpleGraph U₂)
    (t : ℕ) (hadj : ∀ a b : U₁, H₁.Adj a b → H₂.Adj (φ a) (φ b)) :
    orderedBlowup H₁ t ⊑ₒ orderedBlowup H₂ t := by
  refine ⟨OrderedCopy.mk' (fun p ↦ toLex (φ (ofLex p).1, (ofLex p).2)) ?_ ?_ ?_⟩
  · intro p q hpq
    rcases Prod.Lex.toLex_lt_toLex.mp (show toLex (ofLex p) < toLex (ofLex q) from hpq) with
      hlt | ⟨hEq, hlt₂⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (φ.strictMono hlt))
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨congrArg φ hEq, hlt₂⟩)
  · intro p q hpq
    exact (orderedBlowup_adj H₂ t).mpr (hadj _ _ ((orderedBlowup_adj H₁ t).mp hpq))
  · intro p q hEq
    rcases Prod.ext_iff.mp (congrArg ofLex hEq) with ⟨h₁, h₂⟩
    exact ofLex.injective (Prod.ext (φ.injective h₁) h₂)

/-- Order-isomorphic pattern graphs have mutually ordered-contained `t`-blow-ups, hence equal
relative Turán densities of their `t`-blow-ups. -/
theorem orderedBlowup_congr_orderIso {W₁ W₂ : Type*} [Preorder W₁] [Preorder W₂]
    (e : W₁ ≃o W₂) (F : SimpleGraph W₁) (t : ℕ) :
    orderedRelativeTuranDensity (orderedBlowup (F.map e.toEquiv) t) =
      orderedRelativeTuranDensity (orderedBlowup F t) := by
  apply le_antisymm
  · refine orderedRelativeTuranDensity_mono
      (orderedBlowup_isOrderedContained_of_orderIso e.symm (F.map e.toEquiv) F t fun a b hab ↦ ?_)
    obtain ⟨_, u, v, huv, rfl, rfl⟩ := hab
    simpa using huv
  · refine orderedRelativeTuranDensity_mono
      (orderedBlowup_isOrderedContained_of_orderIso e F (F.map e.toEquiv) t fun a b hab ↦ ?_)
    exact ⟨e.injective.ne hab.ne, a, b, hab, rfl, rfl⟩

/-! ### 2. Transversal subgraphs and double-counting -/

/-- The **transversal subgraph** on `Fin m` induced by pulling back `H'` on `Fin m ×ₗ Fin n`
along a transversal `τ : Fin m → Fin n` (`i ↦ toLex (i, τ i)`). -/
def transversalSubgraph {m n : ℕ} (H' : SimpleGraph (Fin m ×ₗ Fin n))
    (τ : Fin m → Fin n) : SimpleGraph (Fin m) :=
  H'.comap (fun i ↦ toLex (i, τ i))

/-- Definitional expansion of `transversalSubgraph`. -/
theorem transversalSubgraph_def {m n : ℕ} (H' : SimpleGraph (Fin m ×ₗ Fin n))
    (τ : Fin m → Fin n) :
    transversalSubgraph H' τ = H'.comap (fun i ↦ toLex (i, τ i)) := by
  rfl

/-- Adjacency characterization for `transversalSubgraph`. -/
@[simp]
theorem transversalSubgraph_adj {m n : ℕ} (H' : SimpleGraph (Fin m ×ₗ Fin n))
    (τ : Fin m → Fin n) {i j : Fin m} :
    (transversalSubgraph H' τ).Adj i j ↔ H'.Adj (toLex (i, τ i)) (toLex (j, τ j)) := by
  rfl

/-- Whenever `H' ≤ orderedBlowup G n`, every transversal pullback `transversalSubgraph H' τ` is a
spanning subgraph of `G`. -/
theorem transversalSubgraph_le_of_le_orderedBlowup {m n : ℕ} {G : SimpleGraph (Fin m)}
    {H' : SimpleGraph (Fin m ×ₗ Fin n)} (hH' : H' ≤ orderedBlowup G n) (τ : Fin m → Fin n) :
    transversalSubgraph H' τ ≤ G :=
  fun _ _ hadj ↦ (orderedBlowup_adj G n).mp (hH' ((transversalSubgraph_adj H' τ).mp hadj))

private lemma card_transversals_fixing_two {m n : ℕ} {i j : Fin m} (hij : i ≠ j)
    (a b : Fin n) :
    #(Finset.univ.filter fun τ : Fin m → Fin n ↦ τ i = a ∧ τ j = b) = n ^ (m - 2) := by
  let R := { k : Fin m // k ≠ i ∧ k ≠ j }
  have hR_card : Fintype.card R = m - 2 := by
    have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hpair : #({i, j} : Finset (Fin m)) = 2 := Finset.card_pair hij
    have hsdiff : #(Finset.univ \ ({i, j} : Finset (Fin m))) = m - 2 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_fin, hpair]
    rw [← hsdiff, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x : R ↦ ⟨x.1, by simp [x.2.1, x.2.2]⟩
        invFun := fun y ↦ ⟨y.1, by
          have hy := Finset.mem_sdiff.mp y.2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          exact hy.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let bij : { τ : Fin m → Fin n // τ i = a ∧ τ j = b } ≃ (R → Fin n) :=
    { toFun := fun τ k ↦ τ.1 k.1
      invFun := fun r ↦
        ⟨fun k ↦ if hki : k = i then a else if hkj : k = j then b else r ⟨k, hki, hkj⟩,
          ⟨by simp, by simp [hij.symm]⟩⟩
      left_inv := fun τ ↦ by
        ext k
        dsimp only
        split_ifs with hki hkj
        · subst hki; rw [τ.2.1]
        · subst hkj; rw [τ.2.2]
        · rfl
      right_inv := fun r ↦ by
        funext k
        dsimp only
        split_ifs with hki hkj
        · exact (k.2.1 hki).elim
        · exact (k.2.2 hkj).elim
        · rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr bij, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, hR_card, Fintype.card_fin]

/-- **Transversal double-counting identity**: for any spanning subgraph
`H' ≤ orderedBlowup G n`, summing the edge counts of `transversalSubgraph H' τ` over all `n ^ m`
transversals `τ : Fin m → Fin n` equals `n ^ (m - 2) * H'.edgeSet.ncard`. -/
theorem sum_ncard_edgeSet_transversalSubgraph {m n : ℕ}
    {G : SimpleGraph (Fin m)} {H' : SimpleGraph (Fin m ×ₗ Fin n)}
    (hH' : H' ≤ orderedBlowup G n) :
    ∑ τ : Fin m → Fin n, (transversalSubgraph H' τ).edgeSet.ncard =
      n ^ (m - 2) * H'.edgeSet.ncard := by
  classical
  let instFintypeLex : Fintype (Fin m ×ₗ Fin n) := Fintype.ofEquiv (Fin m × Fin n) toLex
  have h2 :
      2 * ∑ τ : Fin m → Fin n, (transversalSubgraph H' τ).edgeSet.ncard =
        2 * (n ^ (m - 2) * H'.edgeSet.ncard) := by
    have hLHS :
        2 * ∑ τ : Fin m → Fin n, (transversalSubgraph H' τ).edgeSet.ncard =
          ∑ τ : Fin m → Fin n,
            #(Finset.univ.filter fun p : Fin m × Fin m ↦
              H'.Adj (toLex (p.1, τ p.1)) (toLex (p.2, τ p.2))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simpa [transversalSubgraph_adj] using
        two_mul_ncard_edgeSet_filter (transversalSubgraph H' τ)
    let HPairs : Finset ((Fin m ×ₗ Fin n) × (Fin m ×ₗ Fin n)) :=
      Finset.univ.filter fun q ↦ H'.Adj q.1 q.2
    have hper_tau (τ : Fin m → Fin n) :
        #(Finset.univ.filter fun p : Fin m × Fin m ↦
            H'.Adj (toLex (p.1, τ p.1)) (toLex (p.2, τ p.2))) =
          #(HPairs.filter fun q ↦
            τ (ofLex q.1).1 = (ofLex q.1).2 ∧ τ (ofLex q.2).1 = (ofLex q.2).2) := by
      refine Finset.card_bij (fun p _ ↦ (toLex (p.1, τ p.1), toLex (p.2, τ p.2))) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl, rfl⟩
      · intro p₁ _ p₂ _ hEq
        rcases Prod.ext_iff.mp hEq with ⟨h₁, h₂⟩
        exact Prod.ext (congrArg (fun z ↦ (ofLex z).1) h₁) (congrArg (fun z ↦ (ofLex z).1) h₂)
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqH, hτ₁, hτ₂⟩
        have hadj : H'.Adj q.1 q.2 := (Finset.mem_filter.mp hqH).2
        have hq₁ : toLex ((ofLex q.1).1, τ (ofLex q.1).1) = q.1 := by
          rw [hτ₁]; exact toLex_ofLex q.1
        have hq₂ : toLex ((ofLex q.2).1, τ (ofLex q.2).1) = q.2 := by
          rw [hτ₂]; exact toLex_ofLex q.2
        exact ⟨((ofLex q.1).1, (ofLex q.2).1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hq₁, hq₂]⟩,
          Prod.ext hq₁ hq₂⟩
    have hswap :
        (∑ τ : Fin m → Fin n,
            #(HPairs.filter fun q ↦
              τ (ofLex q.1).1 = (ofLex q.1).2 ∧ τ (ofLex q.2).1 = (ofLex q.2).2)) =
          ∑ q ∈ HPairs,
            #(Finset.univ.filter fun τ : Fin m → Fin n ↦
              τ (ofLex q.1).1 = (ofLex q.1).2 ∧ τ (ofLex q.2).1 = (ofLex q.2).2) := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hLHS, Finset.sum_congr rfl fun τ _ ↦ hper_tau τ, hswap]
    have heach :
        (∑ q ∈ HPairs,
            #(Finset.univ.filter fun τ : Fin m → Fin n ↦
              τ (ofLex q.1).1 = (ofLex q.1).2 ∧ τ (ofLex q.2).1 = (ofLex q.2).2)) =
          ∑ _q ∈ HPairs, n ^ (m - 2) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hadjG : G.Adj (ofLex q.1).1 (ofLex q.2).1 :=
        (orderedBlowup_adj G n).mp (hH' (Finset.mem_filter.mp hq).2)
      exact card_transversals_fixing_two hadjG.ne (ofLex q.1).2 (ofLex q.2).2
    have hHPairs_card : #HPairs = 2 * H'.edgeSet.ncard :=
      (two_mul_ncard_edgeSet_filter H').symm
    rw [heach, Finset.sum_const, smul_eq_mul, hHPairs_card]
    ring
  omega

/-! ### 3. Rich transversals bound -/

/-- The finset of **rich transversals** `τ : Fin m → Fin n` whose pullback subgraph
`transversalSubgraph H' τ` retains at least `threshold * G.edgeSet.ncard` edges. -/
noncomputable def richTransversals {m n : ℕ} (G : SimpleGraph (Fin m))
    (H' : SimpleGraph (Fin m ×ₗ Fin n)) (threshold : ℝ) : Finset (Fin m → Fin n) := by
  classical
  exact Finset.univ.filter fun τ : Fin m → Fin n ↦
    threshold * (G.edgeSet.ncard : ℝ) ≤ ((transversalSubgraph H' τ).edgeSet.ncard : ℝ)

/-- Filter characterization of `richTransversals`. -/
theorem richTransversals_eq_filter {m n : ℕ} (G : SimpleGraph (Fin m))
    (H' : SimpleGraph (Fin m ×ₗ Fin n)) (threshold : ℝ)
    [DecidablePred fun τ : Fin m → Fin n ↦
      threshold * (G.edgeSet.ncard : ℝ) ≤ ((transversalSubgraph H' τ).edgeSet.ncard : ℝ)] :
    richTransversals G H' threshold =
      Finset.univ.filter fun τ : Fin m → Fin n ↦
        threshold * (G.edgeSet.ncard : ℝ) ≤ ((transversalSubgraph H' τ).edgeSet.ncard : ℝ) := by
  rw [richTransversals]
  congr 1

/-- Membership characterization for `richTransversals`. -/
@[simp]
theorem mem_richTransversals_iff {m n : ℕ} {G : SimpleGraph (Fin m)}
    {H' : SimpleGraph (Fin m ×ₗ Fin n)} {threshold : ℝ} {τ : Fin m → Fin n} :
    τ ∈ richTransversals G H' threshold ↔
      threshold * (G.edgeSet.ncard : ℝ) ≤ ((transversalSubgraph H' τ).edgeSet.ncard : ℝ) := by
  classical
  simp [richTransversals_eq_filter]

/-- **Rich transversals lower bound**: if `m ≥ 2`, `G` has at least one edge, `0 ≤ c + ε`, and
`H' ≤ orderedBlowup G n` has at least `(c + 2 * ε) * (orderedBlowup G n).edgeSet.ncard` edges,
then at least `ε * n ^ m` transversals lie in `richTransversals G H' (c + ε)`. -/
theorem mul_pow_le_card_richTransversals {m n : ℕ} (hm : 2 ≤ m) {G : SimpleGraph (Fin m)}
    (hG : 0 < G.edgeSet.ncard) {H' : SimpleGraph (Fin m ×ₗ Fin n)}
    (hH' : H' ≤ orderedBlowup G n) {c ε : ℝ} (hcε : 0 ≤ c + ε)
    (hcard : (c + 2 * ε) * ((orderedBlowup G n).edgeSet.ncard : ℝ) ≤ (H'.edgeSet.ncard : ℝ)) :
    ε * (n : ℝ) ^ m ≤ (#(richTransversals G H' (c + ε)) : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hm0 : m ≠ 0 := by omega
    simp [zero_pow hm0]
  · set g : ℝ := (G.edgeSet.ncard : ℝ)
    have hg_pos : 0 < g := Nat.cast_pos.mpr hG
    have hblow : ((orderedBlowup G n).edgeSet.ncard : ℝ) = (n : ℝ) ^ 2 * g := by
      rw [ncard_edgeSet_orderedBlowup]
      push_cast
      rfl
    have hpow_split : (n : ℝ) ^ (m - 2) * (n : ℝ) ^ 2 = (n : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    have hsum_eq :
        ∑ τ : Fin m → Fin n, ((transversalSubgraph H' τ).edgeSet.ncard : ℝ) =
          (n : ℝ) ^ (m - 2) * (H'.edgeSet.ncard : ℝ) := by
      exact_mod_cast sum_ncard_edgeSet_transversalSubgraph hH'
    have hsum_lb :
        (c + 2 * ε) * g * (n : ℝ) ^ m ≤
          ∑ τ : Fin m → Fin n, ((transversalSubgraph H' τ).edgeSet.ncard : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hcard (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (m - 2))
      rw [hblow, ← hsum_eq] at hmul
      calc (c + 2 * ε) * g * (n : ℝ) ^ m
          = (c + 2 * ε) * g * ((n : ℝ) ^ (m - 2) * (n : ℝ) ^ 2) := by rw [hpow_split]
        _ = (n : ℝ) ^ (m - 2) * ((c + 2 * ε) * ((n : ℝ) ^ 2 * g)) := by ring
        _ ≤ ∑ τ : Fin m → Fin n, ((transversalSubgraph H' τ).edgeSet.ncard : ℝ) := hmul
    set Tstar := richTransversals G H' (c + ε)
    have hpointwise (τ : Fin m → Fin n) :
        ((transversalSubgraph H' τ).edgeSet.ncard : ℝ) ≤
          (c + ε) * g + (if τ ∈ Tstar then g else 0) := by
      by_cases hτ : τ ∈ Tstar
      · simp only [hτ, ↓reduceIte]
        have hle_G : (transversalSubgraph H' τ).edgeSet.ncard ≤ G.edgeSet.ncard := by
          rw [ncard_edgeSet_eq_card_edgeFinset', ncard_edgeSet_eq_card_edgeFinset']
          exact Finset.card_le_card
            (edgeFinset_subset_edgeFinset.mpr (transversalSubgraph_le_of_le_orderedBlowup hH' τ))
        have hle_real : ((transversalSubgraph H' τ).edgeSet.ncard : ℝ) ≤ g :=
          Nat.cast_le.mpr hle_G
        have hnonneg : 0 ≤ (c + ε) * g := mul_nonneg hcε hg_pos.le
        linarith
      · simp only [hτ, ↓reduceIte, add_zero]
        exact le_of_lt (not_le.mp ((mem_richTransversals_iff (τ := τ)).not.mp hτ))
    have hsum_ub :
        (∑ τ : Fin m → Fin n, ((transversalSubgraph H' τ).edgeSet.ncard : ℝ)) ≤
          (c + ε) * g * (n : ℝ) ^ m + g * (#Tstar : ℝ) := by
      calc (∑ τ : Fin m → Fin n, ((transversalSubgraph H' τ).edgeSet.ncard : ℝ))
          ≤ ∑ τ : Fin m → Fin n, ((c + ε) * g + (if τ ∈ Tstar then g else 0)) :=
            Finset.sum_le_sum fun τ _ ↦ hpointwise τ
        _ = (∑ _τ : Fin m → Fin n, (c + ε) * g) +
              ∑ τ : Fin m → Fin n, (if τ ∈ Tstar then g else 0) := Finset.sum_add_distrib
        _ = (c + ε) * g * (n : ℝ) ^ m + g * (#Tstar : ℝ) := by
            have hcard_all : ((Finset.univ : Finset (Fin m → Fin n)).card : ℝ) = (n : ℝ) ^ m := by
              simp [Fintype.card_pi]
            have hfilt : (Finset.univ.filter fun τ : Fin m → Fin n ↦ τ ∈ Tstar) = Tstar := by
              ext τ; simp
            rw [Finset.sum_const, nsmul_eq_mul, hcard_all, ← Finset.sum_filter, hfilt,
              Finset.sum_const, nsmul_eq_mul]
            ring
    have hprod : ε * (n : ℝ) ^ m * g ≤ (#Tstar : ℝ) * g := by linarith
    exact le_of_mul_le_mul_right hprod hg_pos

/-! ### 4. Crossing copies and Erdős hypergraph supersaturation -/

/-- A pair `(μ, ψ)` (`μ : Fin f → Fin m`, `ψ : Fin f → Fin n`) represents a **crossing ordered
copy** of `F` in `H'` if `μ` is strictly monotone and `a ↦ toLex (μ a, ψ a)` preserves all edges
of `F`. -/
def IsCrossingCopy {f m n : ℕ} (F : SimpleGraph (Fin f)) (H' : SimpleGraph (Fin m ×ₗ Fin n))
    (μ : Fin f → Fin m) (ψ : Fin f → Fin n) : Prop :=
  StrictMono μ ∧ ∀ ⦃a b : Fin f⦄, F.Adj a b → H'.Adj (toLex (μ a, ψ a)) (toLex (μ b, ψ b))

/-- Definitional expansion of `IsCrossingCopy`. -/
theorem isCrossingCopy_def {f m n : ℕ} (F : SimpleGraph (Fin f))
    (H' : SimpleGraph (Fin m ×ₗ Fin n)) (μ : Fin f → Fin m) (ψ : Fin f → Fin n) :
    IsCrossingCopy F H' μ ψ =
      (StrictMono μ ∧
        ∀ ⦃a b : Fin f⦄, F.Adj a b → H'.Adj (toLex (μ a, ψ a)) (toLex (μ b, ψ b))) := by
  rfl

/-- Unfolding equivalence for `IsCrossingCopy`. -/
@[simp]
theorem isCrossingCopy_iff {f m n : ℕ} {F : SimpleGraph (Fin f)}
    {H' : SimpleGraph (Fin m ×ₗ Fin n)} {μ : Fin f → Fin m} {ψ : Fin f → Fin n} :
    IsCrossingCopy F H' μ ψ ↔
      StrictMono μ ∧
        ∀ ⦃a b : Fin f⦄, F.Adj a b → H'.Adj (toLex (μ a, ψ a)) (toLex (μ b, ψ b)) := by
  rfl

/-- The finset of fiber-coordinate maps `ψ : Fin f → Fin n` forming crossing copies of `F` in `H'`
over a given vertex-class map `μ : Fin f → Fin m`. -/
noncomputable def crossingCopyFinset {f m n : ℕ} (F : SimpleGraph (Fin f))
    (H' : SimpleGraph (Fin m ×ₗ Fin n)) (μ : Fin f → Fin m) : Finset (Fin f → Fin n) := by
  classical
  exact Finset.univ.filter fun ψ : Fin f → Fin n ↦ IsCrossingCopy F H' μ ψ

/-- Membership characterization for `crossingCopyFinset`. -/
@[simp]
theorem mem_crossingCopyFinset_iff {f m n : ℕ} {F : SimpleGraph (Fin f)}
    {H' : SimpleGraph (Fin m ×ₗ Fin n)} {μ : Fin f → Fin m} {ψ : Fin f → Fin n} :
    ψ ∈ crossingCopyFinset F H' μ ↔ IsCrossingCopy F H' μ ψ := by
  rw [crossingCopyFinset]
  simp

private lemma card_strictMono_fin (f m : ℕ) :
    #(Finset.univ.filter fun μ : Fin f → Fin m ↦ StrictMono μ) = m.choose f := by
  have hpow : #((Finset.univ : Finset (Fin m)).powersetCard f) = m.choose f := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpow]
  refine Finset.card_bij (fun μ _ ↦ Finset.univ.image μ) ?_ ?_ ?_
  · intro μ hμ
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective _ (Finset.mem_filter.mp hμ).2.injective).trans
        (Finset.card_fin f)⟩
  · intro μ₁ hμ₁ μ₂ hμ₂ hEq
    have hm₁ : StrictMono μ₁ := (Finset.mem_filter.mp hμ₁).2
    have hm₂ : StrictMono μ₂ := (Finset.mem_filter.mp hμ₂).2
    have hrange : Set.range μ₁ = Set.range μ₂ := by
      simpa [Finset.coe_image] using congrArg (fun s : Finset (Fin m) ↦ (s : Set (Fin m))) hEq
    exact (StrictMono.range_inj_of_wellFoundedLT hm₁ hm₂).mp hrange
  · intro s hs
    have hcard : #s = f := (Finset.mem_powersetCard.mp hs).2
    let emb : Fin f ↪o Fin m := s.orderEmbOfFin hcard
    refine ⟨emb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, emb.strictMono⟩, ?_⟩
    ext x
    simp [emb]

private lemma card_transversals_extending_crossing {f m n : ℕ} {μ : Fin f → Fin m}
    (hμ : StrictMono μ) (ψ : Fin f → Fin n) :
    #(Finset.univ.filter fun τ : Fin m → Fin n ↦ ∀ a : Fin f, τ (μ a) = ψ a) =
      n ^ (m - f) := by
  let img : Finset (Fin m) := Finset.univ.image μ
  have himg_card : #img = f :=
    (Finset.card_image_of_injective _ hμ.injective).trans (Finset.card_fin f)
  let R := { k : Fin m // k ∉ img }
  have hR_card : Fintype.card R = m - f := by
    have hsdiff : #(Finset.univ \ img) = m - f := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, himg_card]
    rw [← hsdiff, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x : R ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun y ↦ ⟨y.1, (Finset.mem_sdiff.mp y.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let invMu (k : Fin m) (hk : k ∈ img) : Fin f :=
    Classical.choose (Finset.mem_image.mp hk)
  have hinvMu (k : Fin m) (hk : k ∈ img) : μ (invMu k hk) = k :=
    (Classical.choose_spec (Finset.mem_image.mp hk)).2
  let bij : { τ : Fin m → Fin n // ∀ a : Fin f, τ (μ a) = ψ a } ≃ (R → Fin n) :=
    { toFun := fun τ k ↦ τ.1 k.1
      invFun := fun r ↦
        ⟨fun k ↦ if hk : k ∈ img then ψ (invMu k hk) else r ⟨k, hk⟩, fun a ↦ by
          have hmem : μ a ∈ img := Finset.mem_image_of_mem μ (Finset.mem_univ a)
          have hEq : invMu (μ a) hmem = a := hμ.injective (hinvMu (μ a) hmem)
          simp [hmem, hEq]⟩
      left_inv := fun τ ↦ by
        ext k
        dsimp only
        split_ifs with hk
        · rw [← τ.2 (invMu k hk), hinvMu k hk]
        · rfl
      right_inv := fun r ↦ by
        funext k
        dsimp only
        split_ifs with hk
        · exact (k.2 hk).elim
        · rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr bij, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, hR_card, Fintype.card_fin]

/-- **Crossing-copy pigeonhole lemma**: if every `F`-free spanning subgraph of `G` has strictly
fewer than `(c + ε) * G.edgeSet.ncard` edges and at least `ε * n ^ m` transversals are
`(c + ε)`-rich in `H' ≤ orderedBlowup G n` (`n ≥ 1`, `f ≤ m`), then there exists a strictly
monotone `μ : Fin f → Fin m` hosting at least `(ε / m.choose f) * n ^ f` crossing copies of `F`
in `H'`. -/
theorem exists_strictMono_le_card_crossingCopies {f m n : ℕ} (hfm : f ≤ m) (hn : 1 ≤ n)
    {F : SimpleGraph (Fin f)} {G : SimpleGraph (Fin m)} {H' : SimpleGraph (Fin m ×ₗ Fin n)}
    (hH' : H' ≤ orderedBlowup G n) {c ε : ℝ}
    (hG_no_free : ∀ G' : SimpleGraph (Fin m), G' ≤ G → F.OrderedFree G' →
      (G'.edgeSet.ncard : ℝ) < (c + ε) * (G.edgeSet.ncard : ℝ))
    (hrich : ε * (n : ℝ) ^ m ≤ (#(richTransversals G H' (c + ε)) : ℝ)) :
    ∃ μ : Fin f → Fin m, StrictMono μ ∧
      (ε / (m.choose f : ℝ)) * (n : ℝ) ^ f ≤ (#(crossingCopyFinset F H' μ) : ℝ) := by
  classical
  let MSet : Finset (Fin f → Fin m) := Finset.univ.filter StrictMono
  let CSet (μ : Fin f → Fin m) : Finset (Fin f → Fin n) := crossingCopyFinset F H' μ
  let ExtSet (μ : Fin f → Fin m) (ψ : Fin f → Fin n) : Finset (Fin m → Fin n) :=
    Finset.univ.filter fun τ ↦ ∀ a : Fin f, τ (μ a) = ψ a
  have hsub : richTransversals G H' (c + ε) ⊆
      MSet.biUnion fun μ ↦ (CSet μ).biUnion fun ψ ↦ ExtSet μ ψ := by
    intro τ hτ
    have hge := (mem_richTransversals_iff.mp hτ)
    have hnot_free : ¬ F.OrderedFree (transversalSubgraph H' τ) := fun hfree ↦
      not_lt_of_ge hge
        (hG_no_free (transversalSubgraph H' τ) (transversalSubgraph_le_of_le_orderedBlowup hH' τ)
          hfree)
    rw [not_orderedFree] at hnot_free
    obtain ⟨φ⟩ := hnot_free
    refine Finset.mem_biUnion.mpr ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.strictMono⟩,
      Finset.mem_biUnion.mpr ⟨fun a ↦ τ (φ a), ?_, ?_⟩⟩
    · exact mem_crossingCopyFinset_iff.mpr
        ⟨φ.strictMono, fun _ _ hab ↦ (transversalSubgraph_adj H' τ).mp (φ.map_adj hab)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl⟩
  have hcard_le_nat :
      #(richTransversals G H' (c + ε)) ≤ ∑ μ ∈ MSet, #(CSet μ) * n ^ (m - f) := by
    calc #(richTransversals G H' (c + ε))
        ≤ #(MSet.biUnion fun μ ↦ (CSet μ).biUnion fun ψ ↦ ExtSet μ ψ) :=
          Finset.card_le_card hsub
      _ ≤ ∑ μ ∈ MSet, #((CSet μ).biUnion fun ψ ↦ ExtSet μ ψ) := Finset.card_biUnion_le
      _ ≤ ∑ μ ∈ MSet, ∑ ψ ∈ CSet μ, #(ExtSet μ ψ) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
      _ = ∑ μ ∈ MSet, #(CSet μ) * n ^ (m - f) := by
          refine Finset.sum_congr rfl fun μ hμ ↦ ?_
          have hμ_mono : StrictMono μ := (Finset.mem_filter.mp hμ).2
          rw [Finset.sum_congr rfl fun ψ _ ↦ card_transversals_extending_crossing hμ_mono ψ,
            Finset.sum_const, smul_eq_mul]
  have hcard_le_real :
      (#(richTransversals G H' (c + ε)) : ℝ) ≤
        (∑ μ ∈ MSet, (#(CSet μ) : ℝ)) * (n : ℝ) ^ (m - f) := by
    have hcast :
        (#(richTransversals G H' (c + ε)) : ℝ) ≤
          ∑ μ ∈ MSet, (#(CSet μ) : ℝ) * (n : ℝ) ^ (m - f) := by
      exact_mod_cast hcard_le_nat
    rwa [← Finset.sum_mul] at hcast
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow_mf_pos : (0 : ℝ) < (n : ℝ) ^ (m - f) := pow_pos hn_pos _
  have hpow_split : (n : ℝ) ^ m = (n : ℝ) ^ f * (n : ℝ) ^ (m - f) := by
    rw [← pow_add, Nat.add_sub_of_le hfm]
  have hsum_C : ε * (n : ℝ) ^ f ≤ ∑ μ ∈ MSet, (#(CSet μ) : ℝ) := by
    have hmul : ε * (n : ℝ) ^ f * (n : ℝ) ^ (m - f) ≤
        (∑ μ ∈ MSet, (#(CSet μ) : ℝ)) * (n : ℝ) ^ (m - f) := by
      calc ε * (n : ℝ) ^ f * (n : ℝ) ^ (m - f)
          = ε * (n : ℝ) ^ m := by rw [mul_assoc, ← hpow_split]
        _ ≤ (#(richTransversals G H' (c + ε)) : ℝ) := hrich
        _ ≤ (∑ μ ∈ MSet, (#(CSet μ) : ℝ)) * (n : ℝ) ^ (m - f) := hcard_le_real
    exact le_of_mul_le_mul_right hmul hpow_mf_pos
  have hMSet_card : #MSet = m.choose f := card_strictMono_fin f m
  have hMSet_ne : MSet.Nonempty :=
    ⟨Fin.castLE hfm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.strictMono_castLE hfm⟩⟩
  have hchoose_pos : (0 : ℝ) < (m.choose f : ℝ) := by
    exact_mod_cast Nat.choose_pos hfm
  have hpig :
      ∑ _μ ∈ MSet, (ε / (m.choose f : ℝ)) * (n : ℝ) ^ f ≤ ∑ μ ∈ MSet, (#(CSet μ) : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hMSet_card]
    have hcancel : (m.choose f : ℝ) * (ε / (m.choose f : ℝ) * (n : ℝ) ^ f) = ε * (n : ℝ) ^ f := by
      field_simp [hchoose_pos.ne']
    linarith
  obtain ⟨μ, hμ_mem, hμ_ge⟩ := Finset.exists_le_of_sum_le hMSet_ne hpig
  exact ⟨μ, (Finset.mem_filter.mp hμ_mem).2, hμ_ge⟩

private lemma orderedBlowup_contained_of_embeds_crossingHypergraph {f m n t : ℕ} (ht : 1 ≤ t)
    {F : SimpleGraph (Fin f)} {H' : SimpleGraph (Fin m ×ₗ Fin n)} {μ : Fin f → Fin m}
    (hμ : StrictMono μ)
    (ℋ : TauCeti.UniformHypergraph f (Fin f × Fin n))
    (hℋ : ∀ e ∈ ℋ.edges, ∃ ψ : Fin f → Fin n, IsCrossingCopy F H' μ ψ ∧
      Finset.univ.image (fun a : Fin f ↦ (a, ψ a)) = e)
    (hemb : (TauCeti.UniformHypergraph.completeMultipartite (fun _ : Fin f ↦ t)).Embeds ℋ) :
    orderedBlowup F t ⊑ₒ H' := by
  obtain ⟨emb, hemb_inj, hemb_edges⟩ :=
    (TauCeti.UniformHypergraph.embeds_completeMultipartite_iff _ ℋ).mp hemb
  have hproj_bij (g : Fin f → Fin t) : Function.Bijective (fun i : Fin f ↦ (emb ⟨i, g i⟩).1) := by
    refine Finite.surjective_iff_bijective.mp fun a ↦ ?_
    obtain ⟨ψ, _, hEq⟩ := hℋ _ (hemb_edges g)
    have hmem : (a, ψ a) ∈ Finset.univ.image (fun i : Fin f ↦ emb ⟨i, g i⟩) := by
      rw [← hEq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, congrArg Prod.fst hi⟩
  let g₀ : Fin f → Fin t := fun _ ↦ ⟨0, ht⟩
  let σ : Fin f ≃ Fin f := Equiv.ofBijective (fun i ↦ (emb ⟨i, g₀ i⟩).1) (hproj_bij g₀)
  have hfiber (i : Fin f) (k : Fin t) : (emb ⟨i, k⟩).1 = σ i := by
    classical
    let g : Fin f → Fin t := Function.update g₀ i k
    have hbij_g := hproj_bij g
    obtain ⟨j, hj⟩ := σ.surjective (emb ⟨i, k⟩).1
    by_cases hji : j = i
    · subst hji
      exact hj.symm
    · exfalso
      have hgj : (emb ⟨j, g j⟩).1 = σ j := by
        simp [g, Function.update_of_ne hji, σ]
      have hgi : (emb ⟨i, g i⟩).1 = (emb ⟨i, k⟩).1 := by simp [g]
      have hEq_ji : (emb ⟨j, g j⟩).1 = (emb ⟨i, g i⟩).1 := by rw [hgj, hj, hgi]
      exact hji (hbij_g.1 hEq_ji)
  let ν : Fin f ≃ Fin f := σ.symm
  have hν_fst (a : Fin f) (k : Fin t) : (emb ⟨ν a, k⟩).1 = a := by
    rw [hfiber (ν a) k]
    exact σ.apply_symm_apply a
  let y (a : Fin f) (k : Fin t) : Fin n := (emb ⟨ν a, k⟩).2
  have hy_inj (a : Fin f) : Function.Injective (y a) := by
    intro k₁ k₂ hEq
    have hemb_eq : emb ⟨ν a, k₁⟩ = emb ⟨ν a, k₂⟩ :=
      Prod.ext (by rw [hν_fst, hν_fst]) hEq
    have hsig := hemb_inj hemb_eq
    injection hsig
  have hall_cross (α : Fin f → Fin t) : IsCrossingCopy F H' μ (fun a ↦ y a (α a)) := by
    let g : Fin f → Fin t := fun i ↦ α (σ i)
    obtain ⟨ψ, hψ_cross, hEq⟩ := hℋ _ (hemb_edges g)
    have hψ_eq : ψ = fun a ↦ y a (α a) := by
      funext a
      have hmem : emb ⟨ν a, g (ν a)⟩ ∈ Finset.univ.image (fun b : Fin f ↦ (b, ψ b)) := by
        rw [hEq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ (ν a))
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmem
      have hba : b = a := (congrArg Prod.fst hb).trans (hν_fst a (g (ν a)))
      subst hba
      have hgb : g (ν b) = α b := by simp [g, ν]
      have h2 := congrArg Prod.snd hb
      simpa [y, hgb] using h2
    rwa [← hψ_eq]
  let S (a : Fin f) : Finset (Fin n) := Finset.univ.image (y a)
  have hS_card (a : Fin f) : #(S a) = t :=
    (Finset.card_image_of_injective _ (hy_inj a)).trans (Finset.card_fin t)
  let eS (a : Fin f) : Fin t ↪o Fin n := (S a).orderEmbOfFin (hS_card a)
  let Φ (p : Fin f ×ₗ Fin t) : Fin m ×ₗ Fin n :=
    toLex (μ (ofLex p).1, eS (ofLex p).1 (ofLex p).2)
  refine ⟨OrderedCopy.ofStrictMono Φ ?_ ?_⟩
  · intro p q hpq
    rcases Prod.Lex.toLex_lt_toLex.mp (show toLex (ofLex p) < toLex (ofLex q) from hpq) with
      hlt | ⟨hEq, hlt₂⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hμ hlt))
    · refine Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨congrArg μ hEq, ?_⟩)
      rcases p with ⟨a₁, l₁⟩
      rcases q with ⟨a₂, l₂⟩
      dsimp only [ofLex_toLex] at hEq hlt₂ ⊢
      subst hEq
      exact (eS a₁).strictMono hlt₂
  · intro p q hpq
    have hadjF : F.Adj (ofLex p).1 (ofLex q).1 := (orderedBlowup_adj F t).mp hpq
    have hmem₁ : eS (ofLex p).1 (ofLex p).2 ∈ S (ofLex p).1 :=
      Finset.orderEmbOfFin_mem (S (ofLex p).1) (hS_card _) _
    have hmem₂ : eS (ofLex q).1 (ofLex q).2 ∈ S (ofLex q).1 :=
      Finset.orderEmbOfFin_mem (S (ofLex q).1) (hS_card _) _
    obtain ⟨k₁, _, hk₁⟩ := Finset.mem_image.mp hmem₁
    obtain ⟨k₂, _, hk₂⟩ := Finset.mem_image.mp hmem₂
    let α : Fin f → Fin t := fun a ↦ if a = (ofLex p).1 then k₁ else k₂
    have hα₁ : α (ofLex p).1 = k₁ := by simp [α]
    have hα₂ : α (ofLex q).1 = k₂ := by simp [α, hadjF.ne.symm]
    have hcross := (hall_cross α).2 hadjF
    dsimp only [Φ]
    rw [← hk₁, ← hk₂, ← hα₁, ← hα₂]
    exact hcross

/-- **Blow-up supersaturation on `Fin m`**: if `F` on `Fin f` is non-edgeless, `t ≥ 1`, `c ≥ 0`,
`ε > 0`, and `G` on `Fin m` (`0 < G.edgeSet.ncard`) has no ordered `F`-free spanning subgraph with
at least `(c + ε) * G.edgeSet.ncard` edges, then for some `n ≥ 1` every spanning subgraph
`H' ≤ orderedBlowup G n` with at least `(c + 2 * ε) * (orderedBlowup G n).edgeSet.ncard` edges
contains an ordered copy of `orderedBlowup F t`. -/
theorem exists_blowup_host_not_orderedFree {f m t : ℕ} {F : SimpleGraph (Fin f)} (hF : F ≠ ⊥)
    (ht : 1 ≤ t) {G : SimpleGraph (Fin m)} (hG : 0 < G.edgeSet.ncard) {c ε : ℝ}
    (hc : 0 ≤ c) (hε : 0 < ε) (hcε1 : c + ε ≤ 1)
    (hG_no_free : ∀ G' : SimpleGraph (Fin m), G' ≤ G → F.OrderedFree G' →
      (G'.edgeSet.ncard : ℝ) < (c + ε) * (G.edgeSet.ncard : ℝ)) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ H' : SimpleGraph (Fin m ×ₗ Fin n), H' ≤ orderedBlowup G n →
      (c + 2 * ε) * ((orderedBlowup G n).edgeSet.ncard : ℝ) ≤ (H'.edgeSet.ncard : ℝ) →
      orderedBlowup F t ⊑ₒ H' := by
  classical
  have hf2 : 2 ≤ f := by
    have hex : ∃ u v : Fin f, F.Adj u v := by
      by_contra! hno
      exact hF (SimpleGraph.ext
        (funext₂ fun u v ↦ propext ⟨fun h ↦ (hno u v h).elim, False.elim⟩))
    obtain ⟨u, v, huv⟩ := hex
    have := huv.ne
    omega
  have hfm : f ≤ m := by
    by_contra! hlt
    have hfreeG : F.OrderedFree G := fun ⟨φ⟩ ↦ by
      have hcard := Fintype.card_le_of_injective φ φ.injective
      simp only [Fintype.card_fin] at hcard
      omega
    have hltG := hG_no_free G le_rfl hfreeG
    have hpos : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := by exact_mod_cast hG
    nlinarith
  have hm2 : 2 ≤ m := hf2.trans hfm
  obtain ⟨C, hC_nonneg, hErdos⟩ :=
    TauCeti.UniformHypergraph.exists_card_edges_le_of_not_embeds_completeMultipartite
      f hf2 (fun _ : Fin f ↦ t) (fun _ ↦ ht)
  let P_nat : ℕ := t ^ (f - 1)
  have hP_pos : 1 ≤ P_nat := Nat.one_le_pow _ _ ht
  have hP_eq : (∏ _i : Fin (f - 1), (t : ℝ)) = (P_nat : ℝ) := by
    simp [P_nat]
  let c₀ : ℝ := ε / (m.choose f : ℝ)
  have hchoose_pos : (0 : ℝ) < (m.choose f : ℝ) := by
    exact_mod_cast Nat.choose_pos hfm
  have hc₀_pos : 0 < c₀ := div_pos hε hchoose_pos
  let B : ℕ := ⌈C * (f : ℝ) ^ f / c₀⌉₊ + 1
  have hB_pos : 1 ≤ B := Nat.le_add_left 1 _
  let n : ℕ := B ^ P_nat
  have hn_pos : 1 ≤ n := Nat.one_le_pow _ _ hB_pos
  refine ⟨n, hn_pos, fun H' hH' hcard ↦ ?_⟩
  have hrich := mul_pow_le_card_richTransversals hm2 hG hH' (by linarith) hcard
  obtain ⟨μ, hμ_mono, hμ_cross⟩ :=
    exists_strictMono_le_card_crossingCopies hfm hn_pos hH' hG_no_free hrich
  let CSet : Finset (Fin f → Fin n) := crossingCopyFinset F H' μ
  let edgeOf (ψ : Fin f → Fin n) : Finset (Fin f × Fin n) :=
    Finset.univ.image fun a : Fin f ↦ (a, ψ a)
  have hedgeOf_inj : Function.Injective edgeOf := by
    intro ψ₁ ψ₂ hEq
    funext a
    have hmem : (a, ψ₁ a) ∈ edgeOf ψ₂ := by
      rw [← hEq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmem
    rcases Prod.ext_iff.mp hb with ⟨rfl, hval⟩
    exact hval.symm
  let ℋ : TauCeti.UniformHypergraph f (Fin f × Fin n) :=
    { edges := CSet.image edgeOf
      edge_card := by
        intro e he
        obtain ⟨ψ, _, rfl⟩ := Finset.mem_image.mp he
        exact (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).1).trans
          (Finset.card_fin f) }
  have hℋ_edges_lb : c₀ * (n : ℝ) ^ f ≤ (#ℋ.edges : ℝ) := by
    have hcard_eq : #ℋ.edges = #CSet := Finset.card_image_of_injective _ hedgeOf_inj
    rw [hcard_eq]
    exact hμ_cross
  have hemb : (TauCeti.UniformHypergraph.completeMultipartite (fun _ : Fin f ↦ t)).Embeds ℋ := by
    by_contra hnot_emb
    have hub := hErdos ℋ hnot_emb
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hP_eq] at hub
    set δ : ℝ := 1 / (P_nat : ℝ)
    have hP_real_pos : (0 : ℝ) < (P_nat : ℝ) := by exact_mod_cast hP_pos
    have hδ_pos : 0 < δ := by positivity
    set N_real : ℝ := ((f * n : ℕ) : ℝ)
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hf_real_ge_one : (1 : ℝ) ≤ (f : ℝ) := by
      have : 1 ≤ f := by omega
      exact_mod_cast this
    have hN_eq : N_real = (f : ℝ) * (n : ℝ) := by simp [N_real]
    have hN_pos : 0 < N_real := by rw [hN_eq]; positivity
    have hN_ge_n : (n : ℝ) ≤ N_real := by rw [hN_eq]; nlinarith
    have hn_rpow_δ : (n : ℝ) ^ δ = (B : ℝ) := by
      have hn_cast : (n : ℝ) = (B : ℝ) ^ P_nat := by simp [n]
      rw [hn_cast, ← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ (B : ℝ)),
        mul_one_div_cancel hP_real_pos.ne', Real.rpow_one]
    have hB_le_Nδ : (B : ℝ) ≤ N_real ^ δ := by
      rw [← hn_rpow_δ]
      exact Real.rpow_le_rpow hn_real_pos.le hN_ge_n hδ_pos.le
    have hrpow_prod : N_real ^ ((f : ℝ) - δ) * N_real ^ δ = (f : ℝ) ^ f * (n : ℝ) ^ f := by
      rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_natCast, hN_eq, mul_pow]
    have hmul_ineq :
        c₀ * (n : ℝ) ^ f * (B : ℝ) ≤ C * (f : ℝ) ^ f * (n : ℝ) ^ f := by
      calc c₀ * (n : ℝ) ^ f * (B : ℝ)
          ≤ (#ℋ.edges : ℝ) * N_real ^ δ :=
            mul_le_mul hℋ_edges_lb hB_le_Nδ (by positivity) (by positivity)
        _ ≤ C * N_real ^ ((f : ℝ) - δ) * N_real ^ δ :=
            mul_le_mul_of_nonneg_right hub (by positivity)
        _ = C * (N_real ^ ((f : ℝ) - δ) * N_real ^ δ) := by ring
        _ = C * (f : ℝ) ^ f * (n : ℝ) ^ f := by rw [hrpow_prod]; ring
    have hnf_pos : (0 : ℝ) < (n : ℝ) ^ f := pow_pos hn_real_pos _
    have hc₀B : c₀ * (B : ℝ) ≤ C * (f : ℝ) ^ f := by
      have h1 : (c₀ * (B : ℝ)) * (n : ℝ) ^ f ≤ (C * (f : ℝ) ^ f) * (n : ℝ) ^ f := by
        linarith
      exact le_of_mul_le_mul_right h1 hnf_pos
    have hB_le_div : (B : ℝ) ≤ C * (f : ℝ) ^ f / c₀ :=
      (le_div_iff₀ hc₀_pos).mpr (by linarith)
    have hB_gt : C * (f : ℝ) ^ f / c₀ < (B : ℝ) := by
      have hceil := Nat.le_ceil (C * (f : ℝ) ^ f / c₀)
      have hB_cast : (B : ℝ) = (⌈C * (f : ℝ) ^ f / c₀⌉₊ : ℝ) + 1 := by simp [B]
      linarith
    linarith
  exact orderedBlowup_contained_of_embeds_crossingHypergraph ht hμ_mono ℋ
    (fun e he ↦ by
      obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp he
      exact ⟨ψ, mem_crossingCopyFinset_iff.mp hψ, rfl⟩)
    hemb

/-! ### 5. Main blow-up invariance theorem -/

/-- **Blow-up invariance of ordered relative Turán density**: for every finite linearly ordered
graph `F` and every integer `t ≥ 1`, `orderedRelativeTuranDensity (orderedBlowup F t) =
orderedRelativeTuranDensity F`. -/
theorem orderedRelativeTuranDensity_orderedBlowup
    {W : Type*} [Finite W] [LinearOrder W] (F : SimpleGraph W) {t : ℕ} (ht : 1 ≤ t) :
    orderedRelativeTuranDensity (orderedBlowup F t) = orderedRelativeTuranDensity F := by
  by_cases hF : F = ⊥
  · subst hF
    have : Finite (W ×ₗ Fin t) := Finite.of_equiv (W × Fin t) toLex
    rw [orderedBlowup_bot, orderedRelativeTuranDensity_bot, orderedRelativeTuranDensity_bot]
  · have := Fintype.ofFinite W
    let f : ℕ := Fintype.card W
    let eW : W ≃o Fin f := (Fintype.orderIsoFinOfCardEq W rfl).symm
    let F₀ : SimpleGraph (Fin f) := F.map eW.toEquiv
    have hF₀_ne : F₀ ≠ ⊥ := fun hbot ↦ by
      have hex : ∃ u v : W, F.Adj u v := by
        by_contra! hno
        exact hF (SimpleGraph.ext
          (funext₂ fun u v ↦ propext ⟨fun h ↦ (hno u v h).elim, False.elim⟩))
      obtain ⟨u, v, huv⟩ := hex
      have hadj₀ : F₀.Adj (eW u) (eW v) := ⟨eW.injective.ne huv.ne, u, v, huv, rfl, rfl⟩
      rw [hbot] at hadj₀
      exact hadj₀
    rw [← orderedBlowup_congr_orderIso eW F t, ← orderedRelativeTuranDensity_congr_orderIso eW F]
    apply le_antisymm _
      (orderedRelativeTuranDensity_mono (isOrderedContained_orderedBlowup F₀ ht))
    set ρ : ℝ := orderedRelativeTuranDensity F₀
    by_contra! hgt
    set ε : ℝ := (orderedRelativeTuranDensity (orderedBlowup F₀ t) - ρ) / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    suffices hub : orderedRelativeTuranDensity (orderedBlowup F₀ t) ≤ ρ + 2 * ε by
      dsimp [ε] at hub
      linarith
    by_cases hρ1 : 1 < ρ + ε
    · exact (orderedRelativeTuranDensity_le_one _).trans (by linarith)
    · push Not at hρ1
      have hρ_nonneg : 0 ≤ ρ := orderedRelativeTuranDensity_nonneg F₀
      have hnot_lb : ¬ IsRelativeTuranLowerBound F₀ (ρ + ε) := fun hlb ↦ by
        have hle := (isGreatest_orderedRelativeTuranDensity hF₀_ne).2 hlb
        linarith
      rw [isRelativeTuranLowerBound_iff] at hnot_lb
      have hIcc : ρ + ε ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hρ1⟩
      have hnot_all : ¬ ∀ (m : ℕ) (G : SimpleGraph (Fin m)), ∃ G' : SimpleGraph (Fin m),
          G' ≤ G ∧ F₀.OrderedFree G' ∧
            (ρ + ε) * (G.edgeSet.ncard : ℝ) ≤ (G'.edgeSet.ncard : ℝ) :=
        fun hall ↦ hnot_lb ⟨hIcc, hall⟩
      push Not at hnot_all
      obtain ⟨m, G, hG_no⟩ := hnot_all
      have hG_pos : 0 < G.edgeSet.ncard := by
        have hbot := hG_no ⊥ bot_le (orderedFree_bot hF₀_ne)
        simp only [edgeSet_bot, Set.ncard_empty, Nat.cast_zero] at hbot
        by_contra! hzero
        have h0 : G.edgeSet.ncard = 0 := Nat.le_zero.mp hzero
        rw [h0] at hbot
        norm_num at hbot
      obtain ⟨n, hn_pos, hHn⟩ :=
        exists_blowup_host_not_orderedFree hF₀_ne ht hG_pos hρ_nonneg hε hρ1 hG_no
      have : Finite (Fin m ×ₗ Fin n) := Finite.of_equiv (Fin m × Fin n) toLex
      have hH_pos : 0 < (orderedBlowup G n).edgeSet.ncard := by
        rw [ncard_edgeSet_orderedBlowup]
        exact Nat.mul_pos (Nat.pow_pos hn_pos) hG_pos
      refine orderedRelativeTuranDensity_le_of_host (orderedBlowup F₀ t) (orderedBlowup G n)
        hH_pos (by positivity) fun H' hH'_le hH'_free ↦ ?_
      by_contra! hlt_H'
      exact hH'_free (hHn H' hH'_le hlt_H'.le)

end Papers.arxiv_2501_06853
