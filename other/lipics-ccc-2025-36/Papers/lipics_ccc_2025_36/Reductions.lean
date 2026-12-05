/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende and Marc Vinyals,
   "Lifting with Colourful Sunflowers", lipics-ccc-2025-36, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2025.36. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2025_36.Defs

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting with Colourful Sunflowers — Communication Reductions

Formalizes Section 3 (Lemma 19, Lemma 20, Observation 21, Lemma 22, Lemma 23, and Lemma 24) from
*Lifting with Colourful Sunflowers* by Susanna F. de Rezende and Marc Vinyals
(LIPIcs CCC 2025, `doi:10.4230/LIPIcs.CCC.2025.36`), strictly under standard Lean axioms.

## Main definitions

* `Papers.lipics_ccc_2025_36.gridEquiv`: canonical bijection `Fin m × Fin k ≃ Fin (m * k)`.
* `Papers.lipics_ccc_2025_36.restrictedEdgeA`, `restrictedEdgeB`, `restrictedHasCliqueSet`,
  `restrictedColorableSet`: restricted clique-colouring `clique_k - col_c(G̃_{a,m}, G̃_{b,m})`.

## Main results

* `Papers.lipics_ccc_2025_36.lemma_19_cphp_to_clique_col`: Lemma 19 — reduction from
  `Search(cPHP(G)) ∘ Ind_m^k` to `mKW_{(clique_k - col_c)_{mk}}`.
* `Papers.lipics_ccc_2025_36.card_restrictedEdgeA_le`: edge count bound
  `|Ẽ_a| ≤ m^2 * k * d^2` (for right-degree bound; note also general bound via common neighbours).
* `Papers.lipics_ccc_2025_36.lemma_20_cphp_to_restricted_clique_col`: Lemma 20 — reduction from
  `Search(cPHP(G)) ∘ Ind_m^k` to `mKW_{clique_k - col_c(G̃_{a,m}, G̃_{b,m})}`.
* `Papers.lipics_ccc_2025_36.observation_21_col_cocol_to_clique_col`: Observation 21 — reduction
  from `mKW_{(col_{c₁} - cocol_{c₂})_n}` to `mKW_{(clique_{⌈n/c₂⌉} - col_{c₁})_n}`.
* `Papers.lipics_ccc_2025_36.lemma_22_clique_col_to_col_cocol`: Lemma 22 — reduction from
  `mKW_{(clique_k - col_c)_n}` to `mKW_{(col_r - cocol_{n - k + r})_{n r}}`.
* `Papers.lipics_ccc_2025_36.lemma_23_col_cocol_scaling`: Lemma 23 — reduction from
  `mKW_{(col_{c₁} - cocol_{c₂})_n}` to `mKW_{(col_{ℓ₁ c₁} - cocol_{ℓ₂ c₂})_{ℓ₁ ℓ₂ n}}`.
* `Papers.lipics_ccc_2025_36.lemma_24_col_cocol_equiv_bitphp`: Lemma 24 — equivalence between
  `mKW_{(col_{2^{b₁}} - cocol_{2^{b₂}})_n}` and `Search^{X,Y}(bitPHP_{2^{b₁+b₂}}^n)`.
* `Papers.lipics_ccc_2025_36.col_cocol_to_bitphp_ineqs`: reduction from
  `mKW_{(col_{2^{b₁}} - cocol_{2^{b₂}})_n}` to `searchIneqs` of the CNF `bitPHPCNF`.
-/

public section

namespace Papers.lipics_ccc_2025_36

open Cslib.BitString.Graph Cslib.Communication Cslib.Logic.PL

/-! ### 1. Grid Vertex Indexing and Helper Lemmas -/

/-- Canonical bijection `Fin m × Fin k ≃ Fin (m * k)`. -/
@[expose] def gridEquiv (m k : ℕ) : Fin m × Fin k ≃ Fin (m * k) :=
  finProdFinEquiv

/-- The numeric index of `gridEquiv m k (s, p)` is `s.val * k + p.val`. -/
@[simp] theorem gridEquiv_val {m k : ℕ} (s : Fin m) (p : Fin k) :
    (gridEquiv m k (s, p)).val = s.val * k + p.val := by
  simp [gridEquiv, finProdFinEquiv, mul_comm, add_comm]

/-- Retrieve the two distinct endpoints of an `Edge n` from `edgeEquiv n`. -/
noncomputable def edgeEndpoints {n : ℕ} (i : Fin (edgeCount n)) : Fin n × Fin n :=
  let e := (edgeEquiv n).symm i
  let hex : ∃ u v : Fin n, s(u, v) = e.1 :=
    Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) e.1
  (hex.choose, hex.choose_spec.choose)

/-- The endpoints returned by `edgeEndpoints i` form the unordered edge `(edgeEquiv n).symm i` and
are distinct. -/
theorem edgeEndpoints_spec {n : ℕ} (i : Fin (edgeCount n)) :
    let p := edgeEndpoints i
    s(p.1, p.2) = ((edgeEquiv n).symm i).1 ∧ p.1 ≠ p.2 := by
  dsimp only [edgeEndpoints]
  set e := (edgeEquiv n).symm i
  have hex : ∃ u v : Fin n, s(u, v) = e.1 := Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) e.1
  have hEq : s(hex.choose, hex.choose_spec.choose) = e.1 := hex.choose_spec.choose_spec
  refine ⟨hEq, ?_⟩
  intro hsame
  exact e.property (hEq ▸ Sym2.mk_isDiag_iff.mpr hsame)

/-- Adjacency of the endpoints of edge index `i` in `graph x` equals `x i = true`. -/
theorem adj_iff_bit_of_edgeEndpoints {n : ℕ} (x : Fin (edgeCount n) → Bool)
    (i : Fin (edgeCount n)) :
    (graph x).Adj (edgeEndpoints i).1 (edgeEndpoints i).2 ↔ x i = true := by
  have ⟨hEq, hne⟩ := edgeEndpoints_spec i
  rw [graph_adj hne]
  have he : edge hne = (edgeEquiv n).symm i := Subtype.ext hEq
  rw [he, Equiv.apply_symm_apply]

/-! ### 2. Lemma 19: `Search(cPHP(G)) ∘ Ind_m^k` Reduces to `mKW_{(clique_k - col_c)_{mk}}` -/

/-- **Lemma 19**: For any bipartite graph `G` with `k` left vertices, `c` right vertices, and
adjacency list of degree `d`, and any `m`, `Search(cPHP(G)) ∘ Ind_m^k` reduces to
`mKW_{(clique_k - col_c)_{mk}}`. -/
noncomputable def lemma_19_cphp_to_clique_col {k c d m : ℕ} (G : BipartiteAdjGraph k c d) :
    CommReduction
      (composeInd (m := m) (cPHPSearch G)) Set.univ Set.univ
      ExceedsAt (hasCliqueSet (m * k) k) (colorableSet (m * k) c) := by
  classical
  let e := gridEquiv m k
  -- Alice maps `x : Fin k → Fin m` to the `k`-clique on `{(x p, p) | p ∈ Fin k}`.
  let aliceGraph : (Fin k → Fin m) → SimpleGraph (Fin (m * k)) := fun x ↦
    { Adj := fun u v ↦ u ≠ v ∧ (e.symm u).1 = x (e.symm u).2 ∧ (e.symm v).1 = x (e.symm v).2
      symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  -- Bob maps `y : Fin k → Fin m → Fin d` to the maximal graph admitting colouring
  -- `(s, p) ↦ G.nbr p (y p s)`.
  let bobColor : (Fin k → Fin m → Fin d) → Fin (m * k) → Fin c := fun y u ↦
    G.nbr (e.symm u).2 (y (e.symm u).2 (e.symm u).1)
  let bobGraph : (Fin k → Fin m → Fin d) → SimpleGraph (Fin (m * k)) := fun y ↦
    { Adj := fun u v ↦ bobColor y u ≠ bobColor y v
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h rfl⟩ }
  refine
    { mapAlice := fun x ↦ ofGraph (aliceGraph x)
      mapBob := fun y ↦ ofGraph (bobGraph y)
      mapOut := fun idx ↦
        let p := edgeEndpoints idx
        ((e.symm p.1).2, (e.symm p.2).2)
      alice_mem := fun x _ ↦ ?_
      bob_mem := fun y _ ↦ ?_
      correct := fun x _ y _ idx hEx ↦ ?_ }
  · -- Alice's graph has a `k`-clique on `S = {e (x p, p) | p : Fin k}`.
    rw [mem_hasCliqueSet, graph_ofGraph]
    let S : Finset (Fin (m * k)) := Finset.univ.image fun p : Fin k ↦ e (x p, p)
    refine ⟨S, ?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨p', _, rfl⟩ := Finset.mem_image.mp hv
      simp [aliceGraph, huv]
    · rw [Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by
        have := congrArg Prod.snd (e.injective h); exact this), Finset.card_fin]
  · -- Bob's graph is `c`-colourable via `bobColor y`.
    rw [mem_colorableSet, graph_ofGraph]
    exact ⟨SimpleGraph.Coloring.mk (bobColor y) fun h ↦ h⟩
  · -- Valid `ExceedsAt` edge gives a colliding pair `(p, p')` in `cPHPSearch G`.
    rcases hEx with ⟨hA, hB⟩
    have hA' : (aliceGraph x).Adj (edgeEndpoints idx).1 (edgeEndpoints idx).2 := by
      rw [← graph_ofGraph (aliceGraph x)]
      exact (adj_iff_bit_of_edgeEndpoints _ idx).mpr hA
    have hB' : ¬ (bobGraph y).Adj (edgeEndpoints idx).1 (edgeEndpoints idx).2 := by
      rw [← graph_ofGraph (bobGraph y)]
      intro hadj
      have := (adj_iff_bit_of_edgeEndpoints _ idx).mp hadj
      rw [hB] at this; cases this
    set u := (edgeEndpoints idx).1
    set v := (edgeEndpoints idx).2
    rcases hA' with ⟨huv, hu, hv⟩
    have hcol : bobColor y u = bobColor y v := not_ne_iff.mp hB'
    have hpne : (e.symm u).2 ≠ (e.symm v).2 := by
      intro hpeq
      apply huv
      apply e.symm.injective
      apply Prod.ext
      · rw [hu, hv, hpeq]
      · exact hpeq
    refine ⟨hpne, ?_⟩
    rw [indGadgetN_coord, indGadgetN_coord]
    dsimp only [bobColor] at hcol
    rwa [hu, hv] at hcol

/-! ### 3. Restricted Clique-Colouring and Lemma 20 -/

/-- An unordered pair of distinct vertices in `Fin (m * k)` belongs to `Ẽ_a` (Equation 19) iff the
endpoints lie in distinct parts `p ≠ p'` that share a common right neighbour in `G`. -/
@[expose] def inRestrictedEdgeA {k c d m : ℕ} (G : BipartiteAdjGraph k c d)
    (e : Edge (m * k)) : Prop :=
  ∃ u v : Fin (m * k), e.1 = s(u, v) ∧
    ((gridEquiv m k).symm u).2 ≠ ((gridEquiv m k).symm v).2 ∧
    ∃ (i j : Fin d), G.nbr ((gridEquiv m k).symm u).2 i = G.nbr ((gridEquiv m k).symm v).2 j

/-- An unordered pair of distinct vertices in `Fin (m * k)` belongs to `Ẽ_b` (Equation 20) iff the
endpoints lie in distinct parts `p ≠ p'` sharing no common right neighbour in `G`. -/
@[expose] def inRestrictedEdgeB {k c d m : ℕ} (G : BipartiteAdjGraph k c d)
    (e : Edge (m * k)) : Prop :=
  ∃ u v : Fin (m * k), e.1 = s(u, v) ∧
    ((gridEquiv m k).symm u).2 ≠ ((gridEquiv m k).symm v).2 ∧
    ∀ (i j : Fin d), G.nbr ((gridEquiv m k).symm u).2 i ≠ G.nbr ((gridEquiv m k).symm v).2 j

/-- The finite subtype of variable edges `Ẽ_a`. -/
noncomputable abbrev RestrictedEdgeA {k c d m : ℕ} (G : BipartiteAdjGraph k c d) : Type :=
  {e : Edge (m * k) // inRestrictedEdgeA G e}

/-- Expand an assignment on `Ẽ_a` to a full graph on `Fin (m * k)` by setting `Ẽ_b` to `true` and
all edges outside `Ẽ_a ∪ Ẽ_b` (within-part edges) to `false`. -/
@[expose] noncomputable def expandRestricted {k c d m : ℕ} (G : BipartiteAdjGraph k c d)
    (x : RestrictedEdgeA (m := m) G → Bool) : Fin (edgeCount (m * k)) → Bool := by
  classical
  exact fun idx ↦
    let e := (edgeEquiv (m * k)).symm idx
    if hA : inRestrictedEdgeA G e then x ⟨e, hA⟩
    else if inRestrictedEdgeB G e then true
    else false

/-- `expandRestricted G x` reads `x ⟨e, hA⟩` on any edge `e ∈ Ẽ_a`. -/
theorem expandRestricted_of_mem_A {k c d m : ℕ} (G : BipartiteAdjGraph k c d)
    (x : RestrictedEdgeA (m := m) G → Bool) {e : Edge (m * k)} (hA : inRestrictedEdgeA G e) :
    expandRestricted G x (edgeEquiv (m * k) e) = x ⟨e, hA⟩ := by
  classical
  simp [expandRestricted, hA]

/-- `expandRestricted G x` is `true` on any edge `e ∈ Ẽ_b` not in `Ẽ_a`. -/
theorem expandRestricted_of_mem_B {k c d m : ℕ} (G : BipartiteAdjGraph k c d)
    (x : RestrictedEdgeA (m := m) G → Bool) {e : Edge (m * k)}
    (hnotA : ¬ inRestrictedEdgeA G e) (hB : inRestrictedEdgeB G e) :
    expandRestricted G x (edgeEquiv (m * k) e) = true := by
  classical
  simp [expandRestricted, hnotA, hB]

/-- `expandRestricted G x` is `false` on any edge outside `Ẽ_a ∪ Ẽ_b`. -/
theorem expandRestricted_of_notMem {k c d m : ℕ} (G : BipartiteAdjGraph k c d)
    (x : RestrictedEdgeA (m := m) G → Bool) {e : Edge (m * k)}
    (hnotA : ¬ inRestrictedEdgeA G e) (hnotB : ¬ inRestrictedEdgeB G e) :
    expandRestricted G x (edgeEquiv (m * k) e) = false := by
  classical
  simp [expandRestricted, hnotA, hnotB]

/-- Positive inputs of `clique_k - col_c(G̃_{a,m}, G̃_{b,m})`: subsets of `Ẽ_a` whose expansion
contains a `k`-clique. -/
@[expose] def restrictedHasCliqueSet {k c d m : ℕ} (G : BipartiteAdjGraph k c d) :
    Set (RestrictedEdgeA (m := m) G → Bool) :=
  {x | expandRestricted G x ∈ hasCliqueSet (m * k) k}

/-- Negative inputs of `clique_k - col_c(G̃_{a,m}, G̃_{b,m})`: subsets of `Ẽ_a` whose expansion is
`c`-colourable. -/
@[expose] def restrictedColorableSet {k c d m : ℕ} (G : BipartiteAdjGraph k c d) :
    Set (RestrictedEdgeA (m := m) G → Bool) :=
  {x | expandRestricted G x ∈ colorableSet (m * k) c}

/-- Edge count bound on `Ẽ_a`: if every right vertex of `G` has right degree at most `d_R`, then
`|Ẽ_a| ≤ m^2 * k * d * d_R` (in particular, if both left and right degrees are at most `d`,
`|Ẽ_a| ≤ m^2 * k * d^2`). -/
theorem card_restrictedEdgeA_le {k c d dR m : ℕ} (G : BipartiteAdjGraph k c d)
    (hright : ∀ h : Fin c, (Finset.univ.filter fun p : Fin k ↦ ∃ i : Fin d, G.nbr p i =
      h).card ≤ dR) :
    Nat.card (RestrictedEdgeA (m := m) G) ≤ m ^ 2 * k * d * dR := by
  classical
  rw [Nat.card_eq_fintype_card]
  let gr := gridEquiv m k
  -- Map each edge `e ∈ Ẽ_a` injectively? Even simpler: surject from `Fin m × Fin m × Fin k × Fin d
  -- × Fin dR`
  -- or bound by ordered pairs `((s₁, p₁), (s₂, p₂))` where `p₁, p₂` share a neighbour!
  let Pairs : Finset ((Fin m × Fin k) × (Fin m × Fin k)) :=
    Finset.univ.filter fun q ↦
      q.1.2 ≠ q.2.2 ∧ ∃ (i j : Fin d), G.nbr q.1.2 i = G.nbr q.2.2 j
  have hcard_le : Fintype.card (RestrictedEdgeA (m := m) G) ≤ Pairs.card := by
    let toPair : RestrictedEdgeA (m := m) G → (Fin m × Fin k) × (Fin m × Fin k) := fun ⟨e, he⟩ ↦
      (gr.symm he.choose, gr.symm he.choose_spec.choose)
    have hmem : ∀ a : RestrictedEdgeA (m := m) G, toPair a ∈ Pairs := by
      intro ⟨e, he⟩
      have hs := he.choose_spec.choose_spec
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2⟩
    have hinj : Function.Injective toPair := by
      intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
      have h1 := he₁.choose_spec.choose_spec.1
      have h2 := he₂.choose_spec.choose_spec.1
      have hu : he₁.choose = he₂.choose := gr.symm.injective (congrArg Prod.fst hEq)
      have hv : he₁.choose_spec.choose = he₂.choose_spec.choose :=
        gr.symm.injective (congrArg Prod.snd hEq)
      exact Subtype.ext (Subtype.ext
        (h1.trans ((congrArg₂ (fun a b ↦ s(a, b)) hu hv).trans h2.symm)))
    have hsub : (Finset.univ.image toPair) ⊆ Pairs := by
      intro p hp
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
      exact hmem a
    calc Fintype.card (RestrictedEdgeA (m := m) G)
        = (Finset.univ.image toPair).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      _ ≤ Pairs.card := Finset.card_le_card hsub
  refine hcard_le.trans ?_
  -- Bound `Pairs.card` by summing over `p₁ : Fin k`, `i : Fin d`, `p₂` sharing `G.nbr p₁ i`, `s₁,
  -- s₂ : Fin m`.
  have hsubP : Pairs ⊆
      (Finset.univ : Finset (Fin k)).biUnion fun p₁ ↦
        (Finset.univ : Finset (Fin d)).biUnion fun i ↦
          (Finset.univ.filter fun p₂ : Fin k ↦ ∃ j : Fin d, G.nbr p₂ j =
            G.nbr p₁ i).biUnion fun p₂ ↦
            (Finset.univ : Finset (Fin m)).biUnion fun s₁ ↦
              (Finset.univ : Finset (Fin m)).image fun s₂ ↦ ((s₁, p₁), (s₂, p₂)) := by
    intro ⟨⟨s₁, p₁⟩, ⟨s₂, p₂⟩⟩ hq
    obtain ⟨_, _, i, j, hEq⟩ := Finset.mem_filter.mp hq
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_image]
    exact ⟨p₁, i, p₂, ⟨j, hEq.symm⟩, s₁, s₂, rfl⟩
  refine (Finset.card_le_card hsubP).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ p₁ : Fin k,
        ((Finset.univ : Finset (Fin d)).biUnion fun i ↦
          (Finset.univ.filter fun p₂ : Fin k ↦ ∃ j : Fin d, G.nbr p₂ j =
            G.nbr p₁ i).biUnion fun p₂ ↦
            (Finset.univ : Finset (Fin m)).biUnion fun s₁ ↦
              (Finset.univ : Finset (Fin m)).image fun s₂ ↦ ((s₁, p₁), (s₂, p₂))).card
      ≤ ∑ p₁ : Fin k, ∑ i : Fin d,
          ((Finset.univ.filter fun p₂ : Fin k ↦ ∃ j : Fin d, G.nbr p₂ j =
            G.nbr p₁ i).biUnion fun p₂ ↦
            (Finset.univ : Finset (Fin m)).biUnion fun s₁ ↦
              (Finset.univ : Finset (Fin m)).image fun s₂ ↦ ((s₁, p₁), (s₂, p₂))).card :=
        Finset.sum_le_sum fun p₁ _ ↦ Finset.card_biUnion_le
    _ ≤ ∑ p₁ : Fin k, ∑ i : Fin d,
          ∑ _p₂ ∈ (Finset.univ.filter fun p₂ : Fin k ↦ ∃ j : Fin d, G.nbr p₂ j = G.nbr p₁ i),
            (m * m) := by
        refine Finset.sum_le_sum fun p₁ _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p₂ _ ↦ ?_)
        refine Finset.card_biUnion_le.trans ?_
        calc ∑ s₁ : Fin m, ((Finset.univ : Finset (Fin m)).image fun s₂ ↦ ((s₁, p₁), (s₂, p₂))).card
            ≤ ∑ _s₁ : Fin m, m :=
              Finset.sum_le_sum fun s₁ _ ↦ Finset.card_image_le.trans (by simp)
          _ = m * m := by simp
    _ ≤ ∑ _p₁ : Fin k, ∑ _i : Fin d, dR * (m * m) := by
        refine Finset.sum_le_sum fun p₁ _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (hright (G.nbr p₁ i))
    _ = m ^ 2 * k * d * dR := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

/-- **Lemma 20**: For any bipartite graph `G` with `k` left vertices, `c` right vertices, and
degree `d`, and any `m`, `Search(cPHP(G)) ∘ Ind_m^k` reduces to
`mKW_{clique_k - col_c(G̃_{a,m}, G̃_{b,m})}`. -/
noncomputable def lemma_20_cphp_to_restricted_clique_col {k c d m : ℕ}
    (G : BipartiteAdjGraph k c d) :
    CommReduction
      (composeInd (m := m) (cPHPSearch G)) Set.univ Set.univ
      ExceedsAt (restrictedHasCliqueSet (m := m) G) (restrictedColorableSet (m := m) G) := by
  classical
  let R19 := lemma_19_cphp_to_clique_col (m := m) G
  let gr := gridEquiv m k
  refine
    { mapAlice := fun x eA ↦ R19.mapAlice x (edgeEquiv (m * k) eA.1)
      mapBob := fun y eA ↦ R19.mapBob y (edgeEquiv (m * k) eA.1)
      mapOut := fun eA ↦ R19.mapOut (edgeEquiv (m * k) eA.1)
      alice_mem := fun x _ ↦ ?_
      bob_mem := fun y _ ↦ ?_
      correct := fun x _ y _ eA hEx ↦ ?_ }
  · -- Adding `Ẽ_b` edges to Alice's graph only enlarges it (outside `Ẽ_a ∪ Ẽ_b`, no edges).
    rw [restrictedHasCliqueSet, Set.mem_ofPred_eq]
    have hle : graph (R19.mapAlice x) ≤ graph (expandRestricted G fun eA ↦
        R19.mapAlice x (edgeEquiv (m * k) eA.1)) := by
      apply graph_mono
      intro idx hidx
      have hAdj := (adj_iff_bit_of_edgeEndpoints (R19.mapAlice x) idx).mpr hidx
      -- In `R19.mapAlice x`, adjacent vertices always lie in distinct parts `p ≠ p'`.
      have hspec := edgeEndpoints_spec idx
      set u := (edgeEndpoints idx).1
      set v := (edgeEndpoints idx).2
      have hne_part : (gr.symm u).2 ≠ (gr.symm v).2 := by
        dsimp only [R19, lemma_19_cphp_to_clique_col] at hAdj
        rw [graph_ofGraph] at hAdj
        intro hpeq
        apply hAdj.1
        apply gr.symm.injective
        exact Prod.ext (hAdj.2.1.trans (hpeq ▸ hAdj.2.2.symm)) hpeq
      simp only [expandRestricted]
      set e := (edgeEquiv (m * k)).symm idx
      by_cases hA : inRestrictedEdgeA G e
      · simp [hA, e, hidx]
      · have hB : inRestrictedEdgeB G e := by
          refine ⟨u, v, hspec.1.symm, hne_part, fun i j hEq ↦ hA ⟨u, v, hspec.1.symm, hne_part, i,
            j, hEq⟩⟩
        simp [hA, hB]
    obtain ⟨S, hScliq, hScard⟩ := R19.alice_mem x (Set.mem_univ x)
    exact ⟨S, hScliq.mono hle, hScard⟩
  · -- Restricting Bob's graph to `Ẽ_a ∪ Ẽ_b` is a subgraph of Bob's `c`-colourable graph.
    rw [restrictedColorableSet, Set.mem_ofPred_eq]
    have hle : graph (expandRestricted G fun eA ↦
        R19.mapBob y (edgeEquiv (m * k) eA.1)) ≤ graph (R19.mapBob y) := by
      apply graph_mono
      intro idx hidx
      simp only [expandRestricted] at hidx
      set e := (edgeEquiv (m * k)).symm idx
      by_cases hA : inRestrictedEdgeA G e
      · simp only [hA, ↓reduceDIte] at hidx
        simpa only [e, Equiv.apply_symm_apply] using hidx
      · simp only [hA, ↓reduceDIte] at hidx
        by_cases hB : inRestrictedEdgeB G e
        · -- For `e ∈ Ẽ_b`, endpoints share no neighbour, so Bob's colours are distinct.
          obtain ⟨u, v, heq, hne_p, hno⟩ := hB
          have huv : u ≠ v := fun h ↦ hne_p (by rw [h])
          have hEdge : edge huv = e := Subtype.ext heq.symm
          have hidx_eq : edgeEquiv (m * k) (edge huv) = idx := by
            rw [hEdge]; exact Equiv.apply_symm_apply _ _
          rw [← hidx_eq, ← graph_adj huv]
          dsimp only [R19, lemma_19_cphp_to_clique_col]
          rw [graph_ofGraph]
          exact hno (y (gr.symm u).2 (gr.symm u).1) (y (gr.symm v).2 (gr.symm v).1)
        · simp [hB] at hidx
    obtain ⟨χ⟩ := R19.bob_mem y (Set.mem_univ y)
    exact ⟨SimpleGraph.Coloring.mk χ fun hadj ↦ χ.valid (hle hadj)⟩
  · exact R19.correct x (Set.mem_univ x) y (Set.mem_univ y) (edgeEquiv (m * k) eA.1) hEx

/-! ### 4. Observation 21: `mKW_{(col_{c₁} - cocol_{c₂})_n}` Reduces to `mKW_{(clique_{⌈n/c₂⌉} -
  col_{c₁})_n}` -/

/-- **Observation 21**: If `c₁ * c₂ < n` (and `1 ≤ c₂`), then every `c₂`-cocolourable graph on `n`
vertices contains a clique of size `⌈n / c₂⌉ = (n + c₂ - 1) / c₂`, so
`mKW_{(col_{c₁} - cocol_{c₂})_n}` reduces via the identity map to
`mKW_{(clique_{(n + c₂ - 1) / c₂} - col_{c₁})_n}`. -/
def observation_21_col_cocol_to_clique_col {c₁ c₂ n : ℕ} (hc₂ : 0 < c₂) :
    CommReduction
      ExceedsAt (cocolorableSet n c₂) (colorableSet n c₁)
      ExceedsAt (hasCliqueSet n ((n + c₂ - 1) / c₂)) (colorableSet n c₁) where
  mapAlice := id
  mapBob := id
  mapOut := id
  alice_mem x hx := by
    classical
    obtain ⟨col⟩ := hx
    -- Partition `Fin n` by colour classes `col ⁻¹' {j}` for `j : Fin c₂`; each class is a clique of
    -- `graph x`.
    let fiber : Fin c₂ → Finset (Fin n) := fun j ↦ Finset.univ.filter fun v ↦ col v = j
    have hsum : ∑ j : Fin c₂, (fiber j).card = n := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
        (t := (Finset.univ : Finset (Fin c₂))) (f := col) (fun _ _ ↦ Finset.mem_univ _)
      simpa [fiber] using this.symm
    -- By pigeonhole, some colour class has cardinality `≥ (n + c₂ - 1) / c₂`.
    have hex : ∃ j : Fin c₂, (n + c₂ - 1) / c₂ ≤ (fiber j).card := by
      by_contra hall
      push Not at hall
      have hle : ∀ j : Fin c₂, (fiber j).card + 1 ≤ (n + c₂ - 1) / c₂ := fun j ↦ hall j
      have htot : n + c₂ ≤ c₂ * ((n + c₂ - 1) / c₂) := by
        calc n + c₂ = (∑ j : Fin c₂, (fiber j).card) + ∑ _j : Fin c₂, 1 := by
              rw [hsum]; simp
          _ = ∑ j : Fin c₂, ((fiber j).card + 1) := by rw [Finset.sum_add_distrib]
          _ ≤ ∑ _j : Fin c₂, ((n + c₂ - 1) / c₂) := Finset.sum_le_sum fun j _ ↦ hle j
          _ = c₂ * ((n + c₂ - 1) / c₂) := by simp
      have hdiv := Nat.mul_div_le (n + c₂ - 1) c₂
      omega
    obtain ⟨j, hj⟩ := hex
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hj
    refine ⟨S, ?_, hScard⟩
    intro u hu v hv huv
    have hcu : col u = j := (Finset.mem_filter.mp (hSsub hu)).2
    have hcv : col v = j := (Finset.mem_filter.mp (hSsub hv)).2
    by_contra hnotadj
    exact col.valid (show (graph x)ᶜ.Adj u v from ⟨huv, hnotadj⟩) (hcu.trans hcv.symm)
  bob_mem _ hy := hy
  correct _ _ _ _ _ h := h

/-! ### 5. Lemma 22: `mKW_{(clique_k - col_c)_n}` Reduces to `mKW_{(col_r - cocol_{n - k +
  r})_{n r}}` -/

/-- **Lemma 22**: Let `c ≤ r < k ≤ n` with `1 ≤ r`. Then `mKW_{(clique_k - col_c)_n}` reduces to
`mKW_{(col_r - cocol_{n - k + r})_{n r}}`. -/
noncomputable def lemma_22_clique_col_to_col_cocol {c r k n : ℕ}
    (hcr : c ≤ r) (hrk : r < k) (hkn : k ≤ n) (hr : 0 < r) :
    CommReduction
      ExceedsAt (hasCliqueSet n k) (colorableSet n c)
      ExceedsAt (cocolorableSet (n * r) (n - k + r)) (colorableSet (n * r) r) := by
  classical
  let gr := finProdFinEquiv (m := n) (n := r)
  -- Given `x` with a `k`-clique `K`, build `G̃_A` as `n - k` vertical cliques `{v} × Fin r` (`v ∉
  -- K`)
  -- plus `r` horizontal cliques `K × {i}` (`i : Fin r`).
  let aliceGraph : (Fin (edgeCount n) → Bool) → SimpleGraph (Fin (n * r)) := fun x ↦
    if hx : x ∈ hasCliqueSet n k then
      let K := hx.choose
      { Adj := fun a b ↦ a ≠ b ∧
          (((gr.symm a).1 = (gr.symm b).1 ∧ (gr.symm a).1 ∉ K) ∨
           ((gr.symm a).2 = (gr.symm b).2 ∧ (gr.symm a).1 ∈ K ∧ (gr.symm b).1 ∈ K))
        symm := ⟨fun a b ⟨hne, h⟩ ↦ ⟨hne.symm, h.imp
          (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1 ▸ h2⟩)
          (fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩)⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    else ⊥
  -- Given `y` with a `c`-colouring `χ`, build `G̃_B` as the maximal graph admitting the
  -- `r`-colouring
  -- `(v, i) ↦ (χ v + i) % r`.
  let bobColor : (Fin (edgeCount n) → Bool) → Fin (n * r) → Fin r := fun y a ↦
    if hy : y ∈ colorableSet n c then
      let χ := hy.some
      ⟨((χ (gr.symm a).1).val + (gr.symm a).2.val) % r, Nat.mod_lt _ hr⟩
    else ⟨0, hr⟩
  let bobGraph : (Fin (edgeCount n) → Bool) → SimpleGraph (Fin (n * r)) := fun y ↦
    { Adj := fun a b ↦ bobColor y a ≠ bobColor y b
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h rfl⟩ }
  -- Map an edge `((v₁, i₁), (v₂, i₂))` back to `{v₁, v₂}` when `v₁ ≠ v₂`.
  have hne_n : 2 ≤ n := by omega
  have hec_pos : 0 < edgeCount n := by
    rw [edgeCount_eq_choose]
    exact Nat.choose_pos hne_n
  let mapOutFn : Fin (edgeCount (n * r)) → Fin (edgeCount n) := fun idx ↦
    let p := edgeEndpoints idx
    let v₁ := (gr.symm p.1).1
    let v₂ := (gr.symm p.2).1
    if h : v₁ ≠ v₂ then edgeEquiv n (edge h) else ⟨0, hec_pos⟩
  refine
    { mapAlice := fun x ↦ ofGraph (aliceGraph x)
      mapBob := fun y ↦ ofGraph (bobGraph y)
      mapOut := mapOutFn
      alice_mem := fun x hx ↦ ?_
      bob_mem := fun y _ ↦ ?_
      correct := fun x hx y hy idx hEx ↦ ?_ }
  · -- Complement of `aliceGraph x` is `(n - k + r)`-colourable.
    rw [mem_cocolorableSet, graph_ofGraph]
    set K := hx.choose
    have hKcard : K.card = k := hx.choose_spec.2
    have hKc_card : Kᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hKcard]
    let eKc : {v : Fin n // v ∉ K} ≃ Fin (n - k) :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hKcard]))
    let cocol : Fin (n * r) → Fin (n - k + r) := fun a ↦
      let p := gr.symm a
      if hp : p.1 ∈ K then
        ⟨(n - k) + p.2.val, by have := p.2.isLt; omega⟩
      else
        ⟨(eKc ⟨p.1, hp⟩).val, by have := (eKc ⟨p.1, hp⟩).isLt; omega⟩
    refine ⟨SimpleGraph.Coloring.mk cocol ?_⟩
    intro a b hab hceq
    have hne : a ≠ b := hab.1
    have hnotadj : ¬ (aliceGraph x).Adj a b := hab.2
    simp only [aliceGraph, hx, ↓reduceDIte] at hnotadj
    apply hnotadj
    refine ⟨hne, ?_⟩
    by_cases haK : (gr.symm a).1 ∈ K <;> by_cases hbK : (gr.symm b).1 ∈ K
    · right
      simp only [cocol, haK, hbK, ↓reduceDIte, Fin.mk.injEq] at hceq
      exact ⟨Fin.ext (by omega), haK, hbK⟩
    · exfalso
      simp only [cocol, haK, hbK, ↓reduceDIte, Fin.mk.injEq] at hceq
      have := (eKc ⟨(gr.symm b).1, hbK⟩).isLt
      omega
    · exfalso
      simp only [cocol, haK, hbK, ↓reduceDIte, Fin.mk.injEq] at hceq
      have := (eKc ⟨(gr.symm a).1, haK⟩).isLt
      omega
    · left
      simp only [cocol, haK, hbK, ↓reduceDIte, Fin.mk.injEq] at hceq
      have hv : (⟨(gr.symm a).1, haK⟩ : {v : Fin n // v ∉ K}) = ⟨(gr.symm b).1, hbK⟩ :=
        eKc.injective (Fin.ext hceq)
      exact ⟨congrArg Subtype.val hv, haK⟩
  · -- `bobGraph y` is `r`-colourable via `bobColor y`.
    rw [mem_colorableSet, graph_ofGraph]
    exact ⟨SimpleGraph.Coloring.mk (bobColor y) fun h ↦ h⟩
  · -- Correctness of `mapOutFn`.
    rcases hEx with ⟨hA, hB⟩
    set a := (edgeEndpoints idx).1
    set b := (edgeEndpoints idx).2
    have hA' : (aliceGraph x).Adj a b := by
      rw [← graph_ofGraph (aliceGraph x)]
      exact (adj_iff_bit_of_edgeEndpoints _ idx).mpr hA
    have hB' : ¬ (bobGraph y).Adj a b := by
      rw [← graph_ofGraph (bobGraph y)]
      intro hadj
      have := (adj_iff_bit_of_edgeEndpoints _ idx).mp hadj
      rw [hB] at this; cases this
    simp only [aliceGraph, hx, ↓reduceDIte] at hA'
    have hcol_eq : bobColor y a = bobColor y b := not_ne_iff.mp hB'
    simp only [bobColor, hy, ↓reduceDIte, Fin.mk.injEq] at hcol_eq
    set K := hx.choose
    set χ := hy.some
    -- Eliminate the first case `(v₁ = v₂ ∧ v₁ ∉ K)` using modular arithmetic.
    rcases hA' with ⟨hab, ⟨hv_eq, _⟩ | ⟨hi_eq, haK, hbK⟩⟩
    · exfalso
      rw [hv_eq] at hcol_eq
      have hmod : (gr.symm a).2.val % r = (gr.symm b).2.val % r := by
        have h1 : (χ (gr.symm b).1).val + (gr.symm a).2.val ≡
            (χ (gr.symm b).1).val + (gr.symm b).2.val [MOD r] := hcol_eq
        exact Nat.ModEq.add_left_cancel' _ h1
      rw [Nat.mod_eq_of_lt (gr.symm a).2.isLt, Nat.mod_eq_of_lt (gr.symm b).2.isLt] at hmod
      apply hab
      apply gr.symm.injective
      exact Prod.ext hv_eq (Fin.ext hmod)
    · -- Second case: `i₁ = i₂`, `v₁, v₂ ∈ K`, so `v₁ ≠ v₂` and `χ v₁ = χ v₂`.
      have hv_ne : (gr.symm a).1 ≠ (gr.symm b).1 := by
        intro hveq
        apply hab
        apply gr.symm.injective
        exact Prod.ext hveq hi_eq
      rw [hi_eq] at hcol_eq
      have hχ_mod : (χ (gr.symm a).1).val % r = (χ (gr.symm b).1).val % r :=
        Nat.ModEq.add_right_cancel' _ hcol_eq
      have ha_lt : (χ (gr.symm a).1).val < r := lt_of_lt_of_le (χ (gr.symm a).1).isLt hcr
      have hb_lt : (χ (gr.symm b).1).val < r := lt_of_lt_of_le (χ (gr.symm b).1).isLt hcr
      rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hχ_mod
      have hχ_eq : χ (gr.symm a).1 = χ (gr.symm b).1 := Fin.ext hχ_mod
      have hmap : mapOutFn idx = edgeEquiv n (edge hv_ne) := by
        dsimp only [mapOutFn, a, b] at hv_ne ⊢
        simp [hv_ne]
      rw [ExceedsAt, hmap]
      constructor
      · exact (graph_adj hv_ne).mp (hx.choose_spec.1 haK hbK hv_ne)
      · by_contra htrue
        have hy_true : y (edgeEquiv n (edge hv_ne)) = true := by
          cases hyb : y (edgeEquiv n (edge hv_ne)) <;> simp_all
        exact χ.valid ((graph_adj hv_ne).mpr hy_true) hχ_eq

/-! ### 6. Lemma 23: Scaling Reduction for `col - cocol` -/

/-- Single-sided scaling: `mKW_{(col_{c₁} - cocol_{c₂})_n}` reduces to
`mKW_{(col_{ℓ c₁} - cocol_{c₂})_{n ℓ}}`. -/
private noncomputable def col_cocol_scale_left {c₁ c₂ ℓ n : ℕ} (hℓ : 0 < ℓ) (hn : 2 ≤ n) :
    CommReduction
      ExceedsAt (cocolorableSet n c₂) (colorableSet n c₁)
      ExceedsAt (cocolorableSet (n * ℓ) c₂) (colorableSet (n * ℓ) (ℓ * c₁)) := by
  classical
  let gr := finProdFinEquiv (m := n) (n := ℓ)
  -- `G̃_A` (1-input, `c₂`-cocolourable): blow up each vertex into a clique of size `ℓ`.
  let aliceGraph : (Fin (edgeCount n) → Bool) → SimpleGraph (Fin (n * ℓ)) := fun x ↦
    { Adj := fun a b ↦ a ≠ b ∧
        ((gr.symm a).1 = (gr.symm b).1 ∨ (graph x).Adj (gr.symm a).1 (gr.symm b).1)
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  -- `G̃_B` (0-input, `ℓ * c₁`-colourable): add all edges between distinct copies `i₁ ≠ i₂`.
  let bobGraph : (Fin (edgeCount n) → Bool) → SimpleGraph (Fin (n * ℓ)) := fun y ↦
    { Adj := fun a b ↦
        (gr.symm a).2 ≠ (gr.symm b).2 ∨ (graph y).Adj (gr.symm a).1 (gr.symm b).1
      symm := ⟨fun _ _ h ↦ h.imp Ne.symm SimpleGraph.Adj.symm⟩
      loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1 rfl) (fun h2 ↦ (graph y).loopless.irrefl _ h2)⟩ }
  have hec_pos : 0 < edgeCount n := by rw [edgeCount_eq_choose]; exact Nat.choose_pos hn
  let mapOutFn : Fin (edgeCount (n * ℓ)) → Fin (edgeCount n) := fun idx ↦
    let p := edgeEndpoints idx
    let v₁ := (gr.symm p.1).1
    let v₂ := (gr.symm p.2).1
    if h : v₁ ≠ v₂ then edgeEquiv n (edge h) else ⟨0, hec_pos⟩
  refine
    { mapAlice := fun x ↦ ofGraph (aliceGraph x)
      mapBob := fun y ↦ ofGraph (bobGraph y)
      mapOut := mapOutFn
      alice_mem := fun x hx ↦ ?_
      bob_mem := fun y hy ↦ ?_
      correct := fun x _ y _ idx hEx ↦ ?_ }
  · -- Complement of `aliceGraph x` is `c₂`-colourable via `a ↦ χ (gr.symm a).1`.
    rw [mem_cocolorableSet, graph_ofGraph]
    obtain ⟨χ⟩ := hx
    refine ⟨SimpleGraph.Coloring.mk (fun a ↦ χ (gr.symm a).1) ?_⟩
    intro a b hab
    have hne : a ≠ b := hab.1
    have hnot : ¬ (aliceGraph x).Adj a b := hab.2
    have hvne : (gr.symm a).1 ≠ (gr.symm b).1 := fun h ↦ hnot ⟨hne, Or.inl h⟩
    have hnadj : ¬ (graph x).Adj (gr.symm a).1 (gr.symm b).1 := fun h ↦ hnot ⟨hne, Or.inr h⟩
    exact χ.valid ⟨hvne, hnadj⟩
  · -- `bobGraph y` is `ℓ * c₁`-colourable via `(v, i) ↦ (χ v) * ℓ + i`.
    rw [mem_colorableSet, graph_ofGraph]
    obtain ⟨χ⟩ := hy
    let col : Fin (n * ℓ) → Fin (ℓ * c₁) := fun a ↦
      let p := gr.symm a
      ⟨(χ p.1).val * ℓ + p.2.val, by
        have h1 := (χ p.1).isLt
        have h2 := p.2.isLt
        have hmul : (χ p.1).val * ℓ + ℓ ≤ c₁ * ℓ := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right ℓ h1
        rw [Nat.mul_comm ℓ c₁]
        omega⟩
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro a b hab hEq
    simp only [col, Fin.mk.injEq] at hEq
    have hdiv := congrArg (· / ℓ) hEq
    have hmod := congrArg (· % ℓ) hEq
    have hmod_a : ((χ (gr.symm a).1).val * ℓ + (gr.symm a).2.val) % ℓ = (gr.symm a).2.val := by
      rw [Nat.mul_add_mod_of_lt (gr.symm a).2.isLt]
    have hmod_b : ((χ (gr.symm b).1).val * ℓ + (gr.symm b).2.val) % ℓ = (gr.symm b).2.val := by
      rw [Nat.mul_add_mod_of_lt (gr.symm b).2.isLt]
    have hdiv_a : ((χ (gr.symm a).1).val * ℓ + (gr.symm a).2.val) / ℓ = (χ (gr.symm a).1).val := by
      rw [Nat.mul_comm _ ℓ, Nat.mul_add_div hℓ, Nat.div_eq_of_lt (gr.symm a).2.isLt, add_zero]
    have hdiv_b : ((χ (gr.symm b).1).val * ℓ + (gr.symm b).2.val) / ℓ = (χ (gr.symm b).1).val := by
      rw [Nat.mul_comm _ ℓ, Nat.mul_add_div hℓ, Nat.div_eq_of_lt (gr.symm b).2.isLt, add_zero]
    rw [hmod_a, hmod_b] at hmod
    rw [hdiv_a, hdiv_b] at hdiv
    rcases hab with hi_ne | hadj
    · exact hi_ne (Fin.ext hmod)
    · exact χ.valid hadj (Fin.ext hdiv)
  · -- Correctness of `mapOutFn`.
    rcases hEx with ⟨hA, hB⟩
    set a := (edgeEndpoints idx).1
    set b := (edgeEndpoints idx).2
    have hA' : (aliceGraph x).Adj a b := by
      rw [← graph_ofGraph (aliceGraph x)]
      exact (adj_iff_bit_of_edgeEndpoints _ idx).mpr hA
    have hB' : ¬ (bobGraph y).Adj a b := by
      rw [← graph_ofGraph (bobGraph y)]
      intro hadj
      have := (adj_iff_bit_of_edgeEndpoints _ idx).mp hadj
      rw [hB] at this; cases this
    have hi_eq : (gr.symm a).2 = (gr.symm b).2 := not_ne_iff.mp fun h ↦ hB' (Or.inl h)
    have hnadj_y : ¬ (graph y).Adj (gr.symm a).1 (gr.symm b).1 := fun h ↦ hB' (Or.inr h)
    have hv_ne : (gr.symm a).1 ≠ (gr.symm b).1 := by
      intro hveq
      apply hA'.1
      apply gr.symm.injective
      exact Prod.ext hveq hi_eq
    have hadj_x : (graph x).Adj (gr.symm a).1 (gr.symm b).1 := hA'.2.resolve_left hv_ne
    have hmap : mapOutFn idx = edgeEquiv n (edge hv_ne) := by
      dsimp only [mapOutFn, a, b] at hv_ne ⊢; simp [hv_ne]
    rw [ExceedsAt, hmap]
    refine ⟨(graph_adj hv_ne).mp hadj_x, ?_⟩
    cases hyb : y (edgeEquiv n (edge hv_ne)) with
    | false => rfl
    | true => exact absurd ((graph_adj hv_ne).mpr hyb) hnadj_y

/-- Complement symmetry of `col - cocol`: reduces `mKW_{(col_{c₁} - cocol_{c₂})_n}` to
`mKW_{(col_{c₂} - cocol_{c₁})_n}` (via swapping Alice/Bob — note for right scaling, we prove the
right-scaling reduction directly on `(c₁, ℓ c₂, n ℓ)` so Alice and Bob never swap!). -/
private noncomputable def col_cocol_scale_right {c₁ c₂ ℓ n : ℕ} (hℓ : 0 < ℓ) (hn : 2 ≤ n) :
    CommReduction
      ExceedsAt (cocolorableSet n c₂) (colorableSet n c₁)
      ExceedsAt (cocolorableSet (n * ℓ) (ℓ * c₂)) (colorableSet (n * ℓ) c₁) := by
  classical
  let gr := finProdFinEquiv (m := n) (n := ℓ)
  -- `G̃_A` (`ℓ * c₂`-cocolourable): `ℓ` disjoint copies of `G_A` (edges only when `i₁ = i₂` and
  -- `(v₁, v₂) ∈ E_A`).
  let aliceGraph : (Fin (edgeCount n) → Bool) → SimpleGraph (Fin (n * ℓ)) := fun x ↦
    { Adj := fun a b ↦ (gr.symm a).2 = (gr.symm b).2 ∧ (graph x).Adj (gr.symm a).1 (gr.symm b).1
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ ⟨_, h⟩ ↦ (graph x).loopless.irrefl _ h⟩ }
  -- `G̃_B` (`c₁`-colourable): edges whenever `(v₁, v₂) ∈ E_B` (for any `i₁, i₂`).
  let bobGraph : (Fin (edgeCount n) → Bool) → SimpleGraph (Fin (n * ℓ)) := fun y ↦
    { Adj := fun a b ↦ (graph y).Adj (gr.symm a).1 (gr.symm b).1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ (graph y).loopless.irrefl _ h⟩ }
  have hec_pos : 0 < edgeCount n := by rw [edgeCount_eq_choose]; exact Nat.choose_pos hn
  let mapOutFn : Fin (edgeCount (n * ℓ)) → Fin (edgeCount n) := fun idx ↦
    let p := edgeEndpoints idx
    let v₁ := (gr.symm p.1).1
    let v₂ := (gr.symm p.2).1
    if h : v₁ ≠ v₂ then edgeEquiv n (edge h) else ⟨0, hec_pos⟩
  refine
    { mapAlice := fun x ↦ ofGraph (aliceGraph x)
      mapBob := fun y ↦ ofGraph (bobGraph y)
      mapOut := mapOutFn
      alice_mem := fun x hx ↦ ?_
      bob_mem := fun y hy ↦ ?_
      correct := fun x _ y _ idx hEx ↦ ?_ }
  · -- Complement of `aliceGraph x` is `ℓ * c₂`-colourable via `(v, i) ↦ (χ v) * ℓ + i`.
    rw [mem_cocolorableSet, graph_ofGraph]
    obtain ⟨χ⟩ := hx
    let col : Fin (n * ℓ) → Fin (ℓ * c₂) := fun a ↦
      let p := gr.symm a
      ⟨(χ p.1).val * ℓ + p.2.val, by
        have h1 := (χ p.1).isLt
        have h2 := p.2.isLt
        have hmul : (χ p.1).val * ℓ + ℓ ≤ c₂ * ℓ := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right ℓ h1
        rw [Nat.mul_comm ℓ c₂]
        omega⟩
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro a b hab hEq
    simp only [col, Fin.mk.injEq] at hEq
    have hdiv := congrArg (· / ℓ) hEq
    have hmod := congrArg (· % ℓ) hEq
    rw [Nat.mul_add_mod_of_lt (gr.symm a).2.isLt, Nat.mul_add_mod_of_lt (gr.symm b).2.isLt] at hmod
    have hdiv_a : ((χ (gr.symm a).1).val * ℓ + (gr.symm a).2.val) / ℓ = (χ (gr.symm a).1).val := by
      rw [Nat.mul_comm _ ℓ, Nat.mul_add_div hℓ, Nat.div_eq_of_lt (gr.symm a).2.isLt, add_zero]
    have hdiv_b : ((χ (gr.symm b).1).val * ℓ + (gr.symm b).2.val) / ℓ = (χ (gr.symm b).1).val := by
      rw [Nat.mul_comm _ ℓ, Nat.mul_add_div hℓ, Nat.div_eq_of_lt (gr.symm b).2.isLt, add_zero]
    rw [hdiv_a, hdiv_b] at hdiv
    have hi_eq : (gr.symm a).2 = (gr.symm b).2 := Fin.ext hmod
    have hv_ne : (gr.symm a).1 ≠ (gr.symm b).1 :=
      fun h ↦ hab.1 (gr.symm.injective (Prod.ext h hi_eq))
    have hnadj : ¬ (graph x).Adj (gr.symm a).1 (gr.symm b).1 := fun h ↦ hab.2 ⟨hi_eq, h⟩
    exact χ.valid ⟨hv_ne, hnadj⟩ (Fin.ext hdiv)
  · -- `bobGraph y` is `c₁`-colourable via `a ↦ χ (gr.symm a).1`.
    rw [mem_colorableSet, graph_ofGraph]
    obtain ⟨χ⟩ := hy
    exact ⟨SimpleGraph.Coloring.mk (fun a ↦ χ (gr.symm a).1) fun h ↦ χ.valid h⟩
  · rcases hEx with ⟨hA, hB⟩
    set a := (edgeEndpoints idx).1
    set b := (edgeEndpoints idx).2
    have hA' : (aliceGraph x).Adj a b := by
      rw [← graph_ofGraph (aliceGraph x)]
      exact (adj_iff_bit_of_edgeEndpoints _ idx).mpr hA
    have hB' : ¬ (bobGraph y).Adj a b := by
      rw [← graph_ofGraph (bobGraph y)]
      intro hadj
      have := (adj_iff_bit_of_edgeEndpoints _ idx).mp hadj
      rw [hB] at this; cases this
    have hv_ne : (gr.symm a).1 ≠ (gr.symm b).1 := hA'.2.ne
    have hmap : mapOutFn idx = edgeEquiv n (edge hv_ne) := by
      dsimp only [mapOutFn, a, b] at hv_ne ⊢; simp [hv_ne]
    rw [ExceedsAt, hmap]
    refine ⟨(graph_adj hv_ne).mp hA'.2, ?_⟩
    cases hyb : y (edgeEquiv n (edge hv_ne)) with
    | false => rfl
    | true => exact absurd ((graph_adj hv_ne).mpr hyb) hB'

/-- **Lemma 23**: Let `c₁, c₂, ℓ₁, ℓ₂, n ∈ ℕ` with `c₁ * c₂ < n` and `ℓ₁, ℓ₂ ≥ 1` (and `2 ≤ n`).
Then `mKW_{(col_{c₁} - cocol_{c₂})_n}` reduces to
`mKW_{(col_{ℓ₁ c₁} - cocol_{ℓ₂ c₂})_{ℓ₁ ℓ₂ n}}`. -/
noncomputable def lemma_23_col_cocol_scaling {c₁ c₂ ℓ₁ ℓ₂ n : ℕ}
    (hℓ₁ : 1 ≤ ℓ₁) (hℓ₂ : 1 ≤ ℓ₂) (hn : 2 ≤ n) :
    CommReduction
      ExceedsAt (cocolorableSet n c₂) (colorableSet n c₁)
      ExceedsAt (cocolorableSet (ℓ₁ * ℓ₂ * n) (ℓ₂ * c₂)) (colorableSet (ℓ₁ * ℓ₂ * n) (ℓ₁ * c₁))
        := by
  have h1 := col_cocol_scale_left (c₁ := c₁) (c₂ := c₂) (ℓ := ℓ₁) (n := n) hℓ₁ hn
  have hn1 : 2 ≤ n * ℓ₁ := by nlinarith
  have h2 := col_cocol_scale_right (c₁ := ℓ₁ * c₁) (c₂ := c₂) (ℓ := ℓ₂) (n := n * ℓ₁) hℓ₂ hn1
  have hcomp := h1.trans h2
  have hEq : n * ℓ₁ * ℓ₂ = ℓ₁ * ℓ₂ * n := by ring
  exact hEq ▸ hcomp

/-! ### 7. Vertex-Count Restriction Reductions -/

/-- Induced-subgraph restriction: for `n₁ ≤ n₂`, `mKW_{(col_{c₁} - cocol_{c₂})_{n₂}}` reduces to
`mKW_{(col_{c₁} - cocol_{c₂})_{n₁}}` (ignoring vertices `≥ n₁`). -/
noncomputable def col_cocol_restrict_vertices {c₁ c₂ n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    CommReduction
      ExceedsAt (cocolorableSet n₂ c₂) (colorableSet n₂ c₁)
      ExceedsAt (cocolorableSet n₁ c₂) (colorableSet n₁ c₁) := by
  let emb : Fin n₁ ↪ Fin n₂ := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  let mapEdge : Edge n₁ → Edge n₂ := fun ⟨e, he⟩ ↦
    ⟨Sym2.map emb e, by
      induction e using Sym2.ind with
      | _ u v =>
        change ¬ (s(emb u, emb v)).IsDiag
        rw [Sym2.mk_isDiag_iff]
        intro h
        exact he (Sym2.mk_isDiag_iff.mpr (emb.injective h))⟩
  let restrictWord : (Fin (edgeCount n₂) → Bool) → (Fin (edgeCount n₁) → Bool) := fun x idx ↦
    x (edgeEquiv n₂ (mapEdge ((edgeEquiv n₁).symm idx)))
  have hgraph_eq : ∀ x : Fin (edgeCount n₂) → Bool,
      graph (restrictWord x) = (graph x).comap emb := by
    intro x
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · have huv' : emb u ≠ emb v := fun h ↦ huv (emb.injective h)
      rw [SimpleGraph.comap_adj, graph_adj huv, graph_adj huv']
      simp only [restrictWord, Equiv.symm_apply_apply]
      have hme : mapEdge (edge huv) = edge huv' := Subtype.ext rfl
      rw [hme]
  refine
    { mapAlice := restrictWord
      mapBob := restrictWord
      mapOut := fun idx ↦ edgeEquiv n₂ (mapEdge ((edgeEquiv n₁).symm idx))
      alice_mem := fun x hx ↦ ?_
      bob_mem := fun y hy ↦ ?_
      correct := fun x _ y _ idx hEx ↦ hEx }
  · rw [mem_cocolorableSet, hgraph_eq]
    obtain ⟨χ⟩ := hx
    refine ⟨SimpleGraph.Coloring.mk (fun u ↦ χ (emb u)) ?_⟩
    intro u v huv
    exact χ.valid ⟨fun h ↦ huv.1 (emb.injective h), huv.2⟩
  · rw [mem_colorableSet, hgraph_eq]
    obtain ⟨χ⟩ := hy
    exact ⟨SimpleGraph.Coloring.mk (fun u ↦ χ (emb u)) fun h ↦ χ.valid h⟩

/-- Monotonicity in colour parameters: if `c₁ ≤ c₁'` and `c₂ ≤ c₂'`, then
`mKW_{(col_{c₁} - cocol_{c₂})_n}` reduces via the identity to
`mKW_{(col_{c₁'} - cocol_{c₂'})_n}`. -/
def col_cocol_mono {c₁ c₁' c₂ c₂' n : ℕ} (h1 : c₁ ≤ c₁') (h2 : c₂ ≤ c₂') :
    CommReduction
      ExceedsAt (cocolorableSet n c₂) (colorableSet n c₁)
      ExceedsAt (cocolorableSet n c₂') (colorableSet n c₁') where
  mapAlice := id
  mapBob := id
  mapOut := id
  alice_mem _ hx := hx.mono h2
  bob_mem _ hy := hy.mono h1
  correct _ _ _ _ _ h := h

/-- Vertex embedding for clique-colouring: for `2 ≤ n₁ ≤ n₂` and `1 ≤ c`,
`mKW_{(clique_k - col_c)_{n₁}}` reduces to `mKW_{(clique_k - col_c)_{n₂}}` by padding with
`n₂ - n₁` isolated vertices. -/
noncomputable def clique_col_embed_vertices {k c n₁ n₂ : ℕ}
    (hn1 : 2 ≤ n₁) (hle : n₁ ≤ n₂) (hc : 1 ≤ c) :
    CommReduction
      ExceedsAt (hasCliqueSet n₁ k) (colorableSet n₁ c)
      ExceedsAt (hasCliqueSet n₂ k) (colorableSet n₂ c) := by
  classical
  let padGraph : (Fin (edgeCount n₁) → Bool) → SimpleGraph (Fin n₂) := fun x ↦
    { Adj := fun u v ↦ ∃ (hu : u.val < n₁) (hv : v.val < n₁),
        (graph x).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ ↦ (graph x).loopless.irrefl _ h⟩ }
  have hne : ∀ idx : Fin (edgeCount n₂), (edgeEndpoints idx).1 ≠ (edgeEndpoints idx).2 :=
    fun idx ↦ (edgeEndpoints_spec idx).2
  have hec_pos : 0 < edgeCount n₁ := by rw [edgeCount_eq_choose]; exact Nat.choose_pos hn1
  let mapOutFn : Fin (edgeCount n₂) → Fin (edgeCount n₁) := fun idx ↦
    let u := (edgeEndpoints idx).1
    let v := (edgeEndpoints idx).2
    if h : u.val < n₁ ∧ v.val < n₁ then
      edgeEquiv n₁ (edge (show (⟨u.val, h.1⟩ : Fin n₁) ≠ ⟨v.val, h.2⟩ from
        fun hEq ↦ hne idx (Fin.ext (Fin.mk.inj hEq))))
    else ⟨0, hec_pos⟩
  refine
    { mapAlice := fun x ↦ ofGraph (padGraph x)
      mapBob := fun y ↦ ofGraph (padGraph y)
      mapOut := mapOutFn
      alice_mem := fun x ⟨S, hScliq, hScard⟩ ↦ ?_
      bob_mem := fun y ⟨χ⟩ ↦ ?_
      correct := fun x _ y _ idx hEx ↦ ?_ }
  · rw [mem_hasCliqueSet, graph_ofGraph]
    let emb : Fin n₁ ↪ Fin n₂ := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
    refine ⟨S.map emb, ?_, by rw [Finset.card_map, hScard]⟩
    intro u hu v hv huv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    exact ⟨u'.isLt, v'.isLt, hScliq hu' hv' (fun h ↦ huv (congrArg emb h))⟩
  · rw [mem_colorableSet, graph_ofGraph]
    refine ⟨SimpleGraph.Coloring.mk
      (fun u ↦ if hu : u.val < n₁ then χ ⟨u.val, hu⟩ else ⟨0, hc⟩) ?_⟩
    intro u v ⟨hu, hv, hadj⟩
    simp only [hu, hv, ↓reduceDIte]
    exact χ.valid hadj
  · rcases hEx with ⟨hA, hB⟩
    have hA' : (padGraph x).Adj (edgeEndpoints idx).1 (edgeEndpoints idx).2 := by
      rw [← graph_ofGraph (padGraph x)]
      exact (adj_iff_bit_of_edgeEndpoints _ idx).mpr hA
    have hB' : ¬ (padGraph y).Adj (edgeEndpoints idx).1 (edgeEndpoints idx).2 := by
      rw [← graph_ofGraph (padGraph y)]
      intro hadj
      have := (adj_iff_bit_of_edgeEndpoints _ idx).mp hadj
      rw [hB] at this; cases this
    rcases hA' with ⟨hu, hv, hadj⟩
    have huv' : (⟨(edgeEndpoints idx).1.val, hu⟩ : Fin n₁) ≠ ⟨(edgeEndpoints idx).2.val, hv⟩ :=
      hadj.ne
    have hmap : mapOutFn idx = edgeEquiv n₁ (edge huv') := by
      simp [mapOutFn, hu, hv]
    rw [ExceedsAt, hmap]
    refine ⟨(graph_adj huv').mp hadj, ?_⟩
    cases hyb : y (edgeEquiv n₁ (edge huv')) with
    | false => rfl
    | true => exact absurd ⟨hu, hv, (graph_adj huv').mpr hyb⟩ hB'

/-! ### 8. Lemma 24: Equivalence of `col - cocol` and `bitPHP` -/

/-- Binary encoding of a natural number `< 2 ^ b` as a bit-vector `Fin b → Bool`. -/
@[expose] def finToBits {b : ℕ} (a : Fin (2 ^ b)) : Fin b → Bool :=
  fun j ↦ a.val.testBit j.val

/-- Binary decoding of a bit-vector `Fin b → Bool` to `Fin (2 ^ b)`. -/
@[expose] def bitsToFin {b : ℕ} (v : Fin b → Bool) : Fin (2 ^ b) :=
  ⟨∑ j : Fin b, if v j then 2 ^ j.val else 0, by
    have hle : ∑ j : Fin b, (if v j then 2 ^ j.val else 0) ≤ ∑ j : Fin b, 2 ^ j.val :=
      Finset.sum_le_sum fun j _ ↦ by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
    have hsum : ∑ j : Fin b, 2 ^ j.val = 2 ^ b - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i)]
      have hgeom : ∀ t : ℕ, ∑ i ∈ Finset.range t, 2 ^ i + 1 = 2 ^ t := by
        intro t; induction t with
        | zero => simp
        | succ t ih => rw [Finset.sum_range_succ, pow_succ]; omega
      have := hgeom b
      have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      omega
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    omega⟩

/-- `finToBits` is injective. -/
theorem finToBits_injective {b : ℕ} : Function.Injective (finToBits (b := b)) := by
  intro a₁ a₂ h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < b
  · exact congrFun h ⟨j, hj⟩
  · have h1 : a₁.val < 2 ^ j := lt_of_lt_of_le a₁.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : a₂.val < 2 ^ j := lt_of_lt_of_le a₂.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- `finToBits` and `bitsToFin` form an equivalence (bijectivity on equal finite cardinalities). -/
theorem bitsToFin_injective {b : ℕ} : Function.Injective (bitsToFin (b := b)) := by
  have hbij : Function.Bijective (finToBits (b := b)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨finToBits_injective, by simp⟩
  -- Direct testBit check on `bitsToFin`:
  have htest : ∀ (t : ℕ) (v : Fin t → Bool) (j : Fin t),
      (∑ i : Fin t, if v i then 2 ^ i.val else 0).testBit j.val = v j := by
    intro t
    induction t with
    | zero => intro _ j; exact j.elim0
    | succ t ih =>
      intro v j
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
      have hfactor : ∑ i : Fin t, (if v i.succ then 2 * 2 ^ i.val else 0) =
          2 * ∑ i : Fin t, (if v i.succ then 2 ^ i.val else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      rw [hfactor]
      refine Fin.cases ?_ ?_ j
      · cases hv0 : v 0 <;> simp [Nat.testBit_zero]
      · intro j'
        have hstep : ((if v 0 then 1 else 0) +
            2 * ∑ i : Fin t, (if v i.succ then 2 ^ i.val else 0)).testBit (j'.val + 1) =
            (∑ i : Fin t, (if v i.succ then 2 ^ i.val else 0)).testBit j'.val := by
          cases hv0 : v 0
          · simp [Nat.testBit_succ, Nat.mul_div_right _ (by omega : 0 < 2)]
          · simp only [↓reduceIte, Nat.testBit_succ]
            have : (1 + 2 * ∑ i : Fin t, if v i.succ then 2 ^ i.val else 0) / 2 =
                ∑ i : Fin t, if v i.succ then 2 ^ i.val else 0 := by omega
            rw [this]
        rw [Fin.val_succ, hstep]
        exact ih (fun i ↦ v i.succ) j'
  intro v₁ v₂ hEq
  funext j
  have hval := congrArg Fin.val hEq
  have := congrArg (fun n ↦ n.testBit j.val) hval
  simpa only [bitsToFin, htest b v₁ j, htest b v₂ j] using this

/-- **Lemma 24 (Direction 1)**: `mKW_{(col_{2^{b₂}} - cocol_{2^{b₁}})_n}` reduces to
`Search^{X, Y}(bitPHP_{2^{b₁ + b₂}}^n)`. -/
noncomputable def lemma_24_col_cocol_to_bitphp {n b₁ b₂ : ℕ} (hn : 2 ≤ n) :
    CommReduction
      ExceedsAt (cocolorableSet n (2 ^ b₁)) (colorableSet n (2 ^ b₂))
      (bitPHPSearch n b₁ b₂) Set.univ Set.univ := by
  classical
  have hec_pos : 0 < edgeCount n := by rw [edgeCount_eq_choose]; exact Nat.choose_pos hn
  let mapA : (Fin (edgeCount n) → Bool) → (Fin n × Fin b₁ → Bool) := fun x p ↦
    if hx : x ∈ cocolorableSet n (2 ^ b₁) then finToBits (hx.some p.1) p.2 else false
  let mapB : (Fin (edgeCount n) → Bool) → (Fin n × Fin b₂ → Bool) := fun y p ↦
    if hy : y ∈ colorableSet n (2 ^ b₂) then finToBits (hy.some p.1) p.2 else false
  let mapO : Fin n × Fin n → Fin (edgeCount n) := fun p ↦
    if h : p.1 ≠ p.2 then edgeEquiv n (edge h) else ⟨0, hec_pos⟩
  refine
    { mapAlice := mapA
      mapBob := mapB
      mapOut := mapO
      alice_mem := fun _ _ ↦ Set.mem_univ _
      bob_mem := fun _ _ ↦ Set.mem_univ _
      correct := fun x hx y hy ⟨i, i'⟩ ⟨hne, hAeq, hBeq⟩ ↦ ?_ }
  have hχ₁_eq : hx.some i = hx.some i' :=
    finToBits_injective (funext fun j ↦ by simpa [mapA, hx] using hAeq j)
  have hχ₂_eq : hy.some i = hy.some i' :=
    finToBits_injective (funext fun j ↦ by simpa [mapB, hy] using hBeq j)
  have hmap : mapO (i, i') = edgeEquiv n (edge hne) := by simp [mapO, hne]
  rw [ExceedsAt, hmap]
  constructor
  · cases hxb : x (edgeEquiv n (edge hne)) with
    | true => rfl
    | false =>
      exfalso
      have hnadj : ¬ (graph x).Adj i i' := by rw [graph_adj hne, hxb]; decide
      exact hx.some.valid ⟨hne, hnadj⟩ hχ₁_eq
  · cases hyb : y (edgeEquiv n (edge hne)) with
    | false => rfl
    | true => exact absurd hχ₂_eq (hy.some.valid ((graph_adj hne).mpr hyb))

/-- **Lemma 24 (Direction 2)**: `Search^{X, Y}(bitPHP_{2^{b₁ + b₂}}^n)` reduces to
`mKW_{(col_{2^{b₂}} - cocol_{2^{b₁}})_n}`. -/
noncomputable def lemma_24_bitphp_to_col_cocol {n b₁ b₂ : ℕ} :
    CommReduction
      (bitPHPSearch n b₁ b₂) Set.univ Set.univ
      ExceedsAt (cocolorableSet n (2 ^ b₁)) (colorableSet n (2 ^ b₂)) := by
  classical
  let colA : (Fin n × Fin b₁ → Bool) → Fin n → Fin (2 ^ b₁) := fun x i ↦
    bitsToFin (fun j ↦ x (i, j))
  let colB : (Fin n × Fin b₂ → Bool) → Fin n → Fin (2 ^ b₂) := fun y i ↦
    bitsToFin (fun j ↦ y (i, j))
  let aliceGraph : (Fin n × Fin b₁ → Bool) → SimpleGraph (Fin n) := fun x ↦
    { Adj := fun i i' ↦ i ≠ i' ∧ colA x i = colA x i'
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let bobGraph : (Fin n × Fin b₂ → Bool) → SimpleGraph (Fin n) := fun y ↦
    { Adj := fun i i' ↦ colB y i ≠ colB y i'
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h rfl⟩ }
  refine
    { mapAlice := fun x ↦ ofGraph (aliceGraph x)
      mapBob := fun y ↦ ofGraph (bobGraph y)
      mapOut := edgeEndpoints
      alice_mem := fun x _ ↦ ?_
      bob_mem := fun y _ ↦ ?_
      correct := fun x _ y _ idx ⟨hA, hB⟩ ↦ ?_ }
  · rw [mem_cocolorableSet, graph_ofGraph]
    exact ⟨SimpleGraph.Coloring.mk (colA x) fun h hEq ↦ h.2 ⟨h.1, hEq⟩⟩
  · rw [mem_colorableSet, graph_ofGraph]
    exact ⟨SimpleGraph.Coloring.mk (colB y) fun h ↦ h⟩
  · have hA' : (aliceGraph x).Adj (edgeEndpoints idx).1 (edgeEndpoints idx).2 := by
      rw [← graph_ofGraph (aliceGraph x)]
      exact (adj_iff_bit_of_edgeEndpoints _ idx).mpr hA
    have hB' : ¬ (bobGraph y).Adj (edgeEndpoints idx).1 (edgeEndpoints idx).2 := by
      rw [← graph_ofGraph (bobGraph y)]
      intro hadj
      have := (adj_iff_bit_of_edgeEndpoints _ idx).mp hadj
      rw [hB] at this; cases this
    have hcolA : colA x (edgeEndpoints idx).1 = colA x (edgeEndpoints idx).2 := hA'.2
    have hcolB : colB y (edgeEndpoints idx).1 = colB y (edgeEndpoints idx).2 := not_ne_iff.mp hB'
    refine ⟨hA'.1, fun j ↦ congrFun (bitsToFin_injective hcolA) j,
      fun j ↦ congrFun (bitsToFin_injective hcolB) j⟩

/-- **Lemma 24 (CNF Inequality Reduction for Theorem 8)**:
`mKW_{(col_{2^{b₂}} - cocol_{2^{b₁}})_n}` reduces to
`searchIneqs (Ineq.relabel (bitPHPVarEquiv n b₁ b₂) '' (bitPHPCNF n (b₁ + b₂)).toIneqs)`. -/
noncomputable def col_cocol_to_bitphp_ineqs {n b₁ b₂ : ℕ} (hn : 2 ≤ n) :
    CommReduction
      ExceedsAt (cocolorableSet n (2 ^ b₁)) (colorableSet n (2 ^ b₂))
      (searchIneqs (Ineq.relabel (bitPHPVarEquiv n b₁ b₂) ''
        (bitPHPCNF n (b₁ + b₂)).toIneqs)) Set.univ Set.univ := by
  classical
  have hec_pos : 0 < edgeCount n := by rw [edgeCount_eq_choose]; exact Nat.choose_pos hn
  -- Alice maps a `2^b₁`-cocolourable graph `x` to the binary encoding of its cocolouring `χ₁`.
  let mapA : (Fin (edgeCount n) → Bool) → (Fin n × Fin b₁ → Bool) := fun x p ↦
    if hx : x ∈ cocolorableSet n (2 ^ b₁) then
      finToBits (hx.some p.1) p.2
    else false
  -- Bob maps a `2^b₂`-colourable graph `y` to the binary encoding of its colouring `χ₂`.
  let mapB : (Fin (edgeCount n) → Bool) → (Fin n × Fin b₂ → Bool) := fun y p ↦
    if hy : y ∈ colorableSet n (2 ^ b₂) then
      finToBits (hy.some p.1) p.2
    else false
  -- Given a falsified inequality `I = (bitPHPClause i i' h).toIneq.relabel ...`, extract edge `{i,
  -- i'}`.
  let mapO : Ineq ((Fin n × Fin b₁) ⊕ (Fin n × Fin b₂)) → Fin (edgeCount n) := fun I ↦
    if hex : ∃ (i i' : Fin n) (h : Fin (b₁ + b₂) → Bool),
        i.val < i'.val ∧
        I = (bitPHPClause i i' h).toIneq.relabel (bitPHPVarEquiv n b₁ b₂) then
      let i := hex.choose
      let i' := hex.choose_spec.choose
      have hne : i ≠ i' := Fin.ne_of_lt hex.choose_spec.choose_spec.choose_spec.1
      edgeEquiv n (edge hne)
    else ⟨0, hec_pos⟩
  refine
    { mapAlice := mapA
      mapBob := mapB
      mapOut := mapO
      alice_mem := fun _ _ ↦ Set.mem_univ _
      bob_mem := fun _ _ ↦ Set.mem_univ _
      correct := fun x hx y hy I ⟨hImem, hInot⟩ ↦ ?_ }
  -- Unpack `I ∈ Ineq.relabel ... '' (bitPHPCNF n (b₁ + b₂)).toIneqs`.
  obtain ⟨I₀, hI₀mem, rfl⟩ := hImem
  obtain ⟨c, hcCNF, rfl⟩ := hI₀mem
  obtain ⟨i₀, i₀', h₀, hi₀lt, rfl⟩ := mem_bitPHPCNF_iff.mp hcCNF
  have hex : ∃ (i i' : Fin n) (h : Fin (b₁ + b₂) → Bool),
      i.val < i'.val ∧
      (bitPHPClause i₀ i₀' h₀).toIneq.relabel (bitPHPVarEquiv n b₁ b₂) =
        (bitPHPClause i i' h).toIneq.relabel (bitPHPVarEquiv n b₁ b₂) :=
    ⟨i₀, i₀', h₀, hi₀lt, rfl⟩
  set i := hex.choose
  set i' := hex.choose_spec.choose
  set h := hex.choose_spec.choose_spec.choose
  have hspec := hex.choose_spec.choose_spec.choose_spec
  have hne : i ≠ i' := Fin.ne_of_lt hspec.1
  have hmapO : mapO ((bitPHPClause i₀ i₀' h₀).toIneq.relabel (bitPHPVarEquiv n b₁ b₂)) =
      edgeEquiv n (edge hne) := by
    dsimp only [mapO]
    rw [dite_eq_left hex]
  rw [hmapO]
  rw [hspec.2] at hInot
  -- `¬ (c.toIneq.relabel e).Holds (Sum.elim a b)` ↔ `c.eval (Sum.elim a b ∘ e) = false`.
  have hnotHolds : ¬ (bitPHPClause i i' h).toIneq.Holds
      (Sum.elim (mapA x) (mapB y) ∘ bitPHPVarEquiv n b₁ b₂) := by
    intro hH
    exact hInot ((Ineq.holds_relabel _ _ _).mpr hH)
  have heval_false : (bitPHPClause i i' h).eval
      (Sum.elim (mapA x) (mapB y) ∘ bitPHPVarEquiv n b₁ b₂) = false := by
    cases he : (bitPHPClause i i' h).eval
        (Sum.elim (mapA x) (mapB y) ∘ bitPHPVarEquiv n b₁ b₂) with
    | false => rfl
    | true => exact absurd ((Clause.holds_toIneq_iff _ _).mpr he) hnotHolds
  obtain ⟨hrow1, hrow2⟩ := (eval_bitPHPClause_eq_false_iff _ i i' h).mp heval_false
  -- Row `i` equals row `i'` on both the `b₁` (Alice) bits and the `b₂` (Bob) bits.
  have hAeq : ∀ j : Fin b₁, mapA x (i, j) = mapA x (i', j) := by
    intro j
    have h1 := hrow1 (finSumFinEquiv (.inl j))
    have h2 := hrow2 (finSumFinEquiv (.inl j))
    simp only [Function.comp_apply, bitPHPVarEquiv_inl, Sum.elim_inl] at h1 h2
    exact h1.trans h2.symm
  have hBeq : ∀ j : Fin b₂, mapB y (i, j) = mapB y (i', j) := by
    intro j
    have h1 := hrow1 (finSumFinEquiv (.inr j))
    have h2 := hrow2 (finSumFinEquiv (.inr j))
    simp only [Function.comp_apply, bitPHPVarEquiv_inr, Sum.elim_inr] at h1 h2
    exact h1.trans h2.symm
  have hχ₁_eq : hx.some i = hx.some i' :=
    finToBits_injective (funext fun j ↦ by simpa [mapA, hx] using hAeq j)
  have hχ₂_eq : hy.some i = hy.some i' :=
    finToBits_injective (funext fun j ↦ by simpa [mapB, hy] using hBeq j)
  rw [ExceedsAt]
  constructor
  · by_contra hfalse
    have hx_false : x (edgeEquiv n (edge hne)) = false := by
      cases hxb : x (edgeEquiv n (edge hne)) with
      | false => rfl
      | true => exact absurd hxb hfalse
    have hnadj : ¬ (graph x).Adj i i' := by
      rw [graph_adj hne, hx_false]; decide
    exact hx.some.valid ⟨hne, hnadj⟩ hχ₁_eq
  · cases hyb : y (edgeEquiv n (edge hne)) with
    | false => rfl
    | true => exact absurd hχ₂_eq (hy.some.valid ((graph_adj hne).mpr hyb))

end Papers.lipics_ccc_2025_36
