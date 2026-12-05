module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Howard W.
   Levinson, "Coloring graphs as complete graph invariants", arXiv:2504.20978,
   https://arxiv.org/abs/2504.20978, DOI: https://doi.org/10.1016/j.disc.2026.115245. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.Recoloring
public import PaperLib.Combinatorics.SimpleGraph.RecoloringProduct
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2504_20978.ComponentPartition

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Sign

/-!
# Hypercube Connectivity, Unlabeled Link Graphs, and Length-4 Paths (Section 4.3)

This module formalizes the structural theory of equivalent link colorings and labeled link graphs
from Section 4.3 (`paper.tex:1192-1308`):

1. **Hypercube connectivity of equivalent link colorings**:
   - `reachable_componentPermAct_swap` (`lem:cube-adjacency`): applying a color transposition on
     a single connected component keeps a link `k`-coloring (`k > χ(G)`) in the same connected
     component of `G.recoloringGraph (Fin k)` via `0`, `1`, or `3` hypercube transitions.
   - `reachable_of_areEquivalentColorings` (`cor:equivalent-links-connected`): any two equivalent
     link `k`-colorings lie in the same connected component of `G.recoloringGraph (Fin k)`.
   - `embed_recoloringGraph_completeBipartite_of_isLinkColoring`
     (`cor:equivalent-links-connected-hypercubes`): any two distinct parts of sizes `r, s` in the
     same component induce `(completeBipartiteGraph (Fin r) (Fin s)).recoloringGraph (Fin 3) ↪g
     G.recoloringGraph (Fin k)`.
2. **Unlabeled structure of `linkGraph α`**:
   - `linkGraph_iso_piBoxProd` and `linkGraph_iso_recoloringGraph_disjointUnion`: `linkGraph α`
     is isomorphic to `piBoxProd` (and the recoloring graph of the disjoint union) of
     `completeGraph (compColorImage α c)`.
   - `linkGraph_connected`: when `G` is finite and `k > χ(G)`, `linkGraph α` is connected.
   - `partColor` and `HasLLGEdgeLabel` API lemmas including `update_partColor_in_linkOrbit`.
3. **Sharp repaired `lem:length-4-path`** (valid for all `k > χ(G)` and all `d ≥ 1`):
   - `IsClosedNeighborhoodAvoidingLength4Path`: intrinsic closed-neighborhood-avoiding length-`4`
     path condition around `α₀`.
   - `exists_length4Path_of_same_target`: canonical length-`4` path with exact edge labels.
   - `no_avoiding_length2_path` and `no_closedNeighborhood_avoiding_length3_path`: impossibility of
     shorter `α₀`-avoiding length-`2` or `N[α₀]`-avoiding length-`3` paths.
   - `unique_length4Path`: uniqueness of the `(β, γ, δ)` triple and its `HasLLGEdgeLabel` edge
     labels among all `N[α₀]`-avoiding length-`4` paths.

All results are formalised under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_20978

open SimpleGraph

section HypercubeConnectivity

private lemma compColorImage_card_lt {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (c : G.ConnectedComponent) :
    (compColorImage α c).card < k := by
  have hlink := (isLinkColoring_iff.mp hα) c
  have hle : c.toSimpleGraph.chromaticNumber ≤ G.chromaticNumber := by
    rw [chromaticNumber_eq_iSup_connectedComponent G]
    exact le_iSup (fun c' : G.ConnectedComponent ↦ c'.toSimpleGraph.chromaticNumber) c
  have hlt : ((compColorImage α c).card : ℕ∞) < (k : ℕ∞) :=
    hlink ▸ lt_of_le_of_lt hle hk
  exact Nat.cast_lt.mp hlt

private lemma exists_unused_color_of_isLinkColoring {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (c : G.ConnectedComponent) :
    ∃ a : Fin k, a ∉ compColorImage α c := by
  have hlt := compColorImage_card_lt hk hα c
  have hpos : 0 < ((compColorImage α c)ᶜ : Finset (Fin k)).card := by
    rw [Finset.card_compl, Fintype.card_fin]
    exact Nat.sub_pos_of_lt hlt
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  exact ⟨a, Finset.mem_compl.mp ha⟩

private def recolorFinset {V : Type*} {G : SimpleGraph V} {k : ℕ} [DecidableEq V]
    (α : G.Coloring (Fin k)) (c₀ : G.ConnectedComponent) (b : Fin k)
    (hb : b ∉ compColorImage α c₀) (S : Finset V)
    (hmono : ∀ u ∈ S, ∀ v ∈ S, α u = α v) (hmem : ∀ v ∈ S, v ∈ c₀) :
    G.Coloring (Fin k) :=
  Coloring.mk (fun v ↦ if v ∈ S then b else α v) fun {u v} hadj hcol ↦ by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact α.valid hadj (hmono u hu v hv)
    · simp only [hu, hv, ↓reduceIte] at hcol
      have hvc : v ∈ c₀ :=
        (ConnectedComponent.sound (Adj.reachable hadj)).symm.trans (hmem u hu)
      exact hb (mem_compColorImage.mpr ⟨v, hvc, hcol.symm⟩)
    · simp only [hu, hv, ↓reduceIte] at hcol
      have huc : u ∈ c₀ :=
        (ConnectedComponent.sound (Adj.reachable hadj)).trans (hmem v hv)
      exact hb (mem_compColorImage.mpr ⟨u, huc, hcol⟩)
    · simp only [hu, hv, ↓reduceIte] at hcol
      exact α.valid hadj hcol

private lemma reachable_recolorFinset {V : Type*} {G : SimpleGraph V} {k : ℕ} [DecidableEq V]
    (α : G.Coloring (Fin k)) (c₀ : G.ConnectedComponent) (a b : Fin k)
    (hb : b ∉ compColorImage α c₀) :
    ∀ S : Finset V, (hS : ∀ v ∈ S, v ∈ c₀ ∧ α v = a) →
      (G.recoloringGraph (Fin k)).Reachable α
        (recolorFinset α c₀ b hb S
          (fun u hu v hv ↦ (hS u hu).2.trans (hS v hv).2.symm) fun v hv ↦ (hS v hv).1) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    have heq :
        recolorFinset α c₀ b hb ∅
          (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h) = α :=
      DFunLike.ext _ _ fun v ↦ by
        change (if v ∈ (∅ : Finset V) then b else α v) = α v
        simp
    rw [heq]
  | insert x S hx ih =>
    intro hS
    have hS' : ∀ v ∈ S, v ∈ c₀ ∧ α v = a := fun v hv ↦ hS v (Finset.mem_insert_of_mem hv)
    refine (ih hS').trans (Adj.reachable (recoloringGraph_adj_of_ne x ?_ ?_))
    · change (if x ∈ S then b else α x) ≠ (if x ∈ insert x S then b else α x)
      simp only [hx, ↓reduceIte, Finset.mem_insert_self]
      intro hax
      exact hb (mem_compColorImage.mpr ⟨x, (hS x (Finset.mem_insert_self x S)).1, hax⟩)
    · intro w hw
      change (if w ∈ S then b else α w) = (if w ∈ insert x S then b else α w)
      simp [Finset.mem_insert, hw]

private lemma reachable_componentPermAct_swap_of_notMem {V : Type*} [Finite V]
    {G : SimpleGraph V} [DecidableEq G.ConnectedComponent] {k : ℕ}
    (α : G.Coloring (Fin k)) (c₀ : G.ConnectedComponent)
    {a b : Fin k} (hb : b ∉ compColorImage α c₀) :
    (G.recoloringGraph (Fin k)).Reachable α
      (componentPermAct (Function.update 1 c₀ (Equiv.swap a b)) α) := by
  classical
  let S : Finset V := (Set.toFinite (compColorClass α c₀ a)).toFinset
  have hS : ∀ v ∈ S, v ∈ c₀ ∧ α v = a := fun v hv ↦
    mem_compColorClass.mp ((Set.Finite.mem_toFinset _).mp hv)
  have hreach := reachable_recolorFinset α c₀ a b hb S hS
  have heq :
      recolorFinset α c₀ b hb S
        (fun u hu v hv ↦ (hS u hu).2.trans (hS v hv).2.symm) (fun v hv ↦ (hS v hv).1) =
        componentPermAct (Function.update 1 c₀ (Equiv.swap a b)) α := by
    refine DFunLike.ext _ _ fun v ↦ ?_
    rw [componentPermAct_apply]
    change (if v ∈ S then b else α v) =
      Function.update (1 : G.ConnectedComponent → Equiv.Perm (Fin k)) c₀ (Equiv.swap a b)
        (G.connectedComponentMk v) (α v)
    by_cases hvc : v ∈ c₀
    · have hmk : G.connectedComponentMk v = c₀ := hvc
      rw [hmk, Function.update_self]
      by_cases hva : α v = a
      · have hvS : v ∈ S := (Set.Finite.mem_toFinset _).mpr (mem_compColorClass.mpr ⟨hvc, hva⟩)
        simp [hvS, hva, Equiv.swap_apply_left]
      · have hvS : v ∉ S := fun hm ↦ hva (hS v hm).2
        have hvb : α v ≠ b := fun h ↦ hb (mem_compColorImage.mpr ⟨v, hvc, h⟩)
        simp [hvS, Equiv.swap_apply_of_ne_of_ne hva hvb]
    · have hmk : G.connectedComponentMk v ≠ c₀ := hvc
      have hvS : v ∉ S := fun hm ↦ hvc (hS v hm).1
      rw [Function.update_of_ne hmk]
      simp [hvS]
  rw [← heq]
  exact hreach

private lemma swap_triple_eq {α : Type*} [DecidableEq α] (c₁ c₂ c₃ : α)
    (h₁₃ : c₁ ≠ c₃) (h₂₃ : c₂ ≠ c₃) :
    Equiv.swap c₂ c₃ * (Equiv.swap c₁ c₂ * Equiv.swap c₁ c₃) = Equiv.swap c₁ c₂ := by
  have h₃₁ := h₁₃.symm
  have h₃₂ := h₂₃.symm
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma function_update_one_mul {ι G : Type*} [DecidableEq ι] [Group G]
    (i : ι) (g₁ g₂ : G) :
    Function.update (1 : ι → G) i (g₁ * g₂) =
      Function.update (1 : ι → G) i g₁ * Function.update (1 : ι → G) i g₂ := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Lemma `lem:cube-adjacency`: applying a single color transposition on connected component `c₀`
keeps a link `k`-coloring (`k > χ(G)`) in the same connected component of `G.recoloringGraph
(Fin k)`. -/
theorem reachable_componentPermAct_swap {V : Type*} [Finite V] {G : SimpleGraph V}
    [DecidableEq G.ConnectedComponent] {k : ℕ}
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (c₀ : G.ConnectedComponent) (c₁ c₂ : Fin k) :
    (G.recoloringGraph (Fin k)).Reachable α
      (componentPermAct (Function.update 1 c₀ (Equiv.swap c₁ c₂)) α) := by
  classical
  by_cases hc₁ : c₁ ∈ compColorImage α c₀
  · by_cases hc₂ : c₂ ∈ compColorImage α c₀
    · by_cases h12 : c₁ = c₂
      · subst h12
        have h1 : Function.update (1 : G.ConnectedComponent → Equiv.Perm (Fin k)) c₀
            (Equiv.swap c₁ c₁) = 1 := by
          ext c; by_cases h : c = c₀ <;> simp [h]
        rw [h1, componentPermAct_one]
      · obtain ⟨c₃, hc₃⟩ := exists_unused_color_of_isLinkColoring hk hα c₀
        have h₁₃ : c₁ ≠ c₃ := fun h ↦ hc₃ (h ▸ hc₁)
        have h₂₃ : c₂ ≠ c₃ := fun h ↦ hc₃ (h ▸ hc₂)
        let τ₁ : G.ConnectedComponent → Equiv.Perm (Fin k) :=
          Function.update 1 c₀ (Equiv.swap c₁ c₃)
        let τ₂ : G.ConnectedComponent → Equiv.Perm (Fin k) :=
          Function.update 1 c₀ (Equiv.swap c₁ c₂)
        let τ₃ : G.ConnectedComponent → Equiv.Perm (Fin k) :=
          Function.update 1 c₀ (Equiv.swap c₂ c₃)
        let α₁ := componentPermAct τ₁ α
        let α₂ := componentPermAct τ₂ α₁
        let α₃ := componentPermAct τ₃ α₂
        have hr1 : (G.recoloringGraph (Fin k)).Reachable α α₁ :=
          reachable_componentPermAct_swap_of_notMem α c₀ hc₃
        have hc₁' : c₁ ∉ compColorImage α₁ c₀ := by
          rw [compColorImage_componentPermAct]
          simp only [Finset.mem_image, τ₁, Function.update_self]
          rintro ⟨x, hx, hx1⟩
          have hx3 : x = c₃ :=
            (Equiv.swap c₁ c₃).injective (by simpa [Equiv.swap_apply_right] using hx1)
          exact hc₃ (hx3 ▸ hx)
        have hc₂' : c₂ ∉ compColorImage α₂ c₀ := by
          rw [show α₂ = componentPermAct (τ₂ * τ₁) α from (componentPermAct_mul τ₂ τ₁ α).symm,
            compColorImage_componentPermAct]
          simp only [Finset.mem_image, Pi.mul_apply, τ₂, τ₁, Function.update_self]
          rintro ⟨x, hx, hx2⟩
          rw [Equiv.Perm.mul_apply] at hx2
          have hsub : Equiv.swap c₁ c₂ (Equiv.swap c₁ c₃ x) =
              Equiv.swap c₁ c₂ (Equiv.swap c₁ c₃ c₃) := by
            rw [Equiv.swap_apply_right, Equiv.swap_apply_left, hx2]
          have hxc3 := (Equiv.swap c₁ c₃).injective ((Equiv.swap c₁ c₂).injective hsub)
          exact hc₃ (hxc3 ▸ hx)
        have hr2 : (G.recoloringGraph (Fin k)).Reachable α₁ α₂ := by
          have hsw : τ₂ = Function.update (1 : G.ConnectedComponent → Equiv.Perm (Fin k))
              c₀ (Equiv.swap c₂ c₁) := by
            simp [τ₂, Equiv.swap_comm]
          rw [show α₂ = componentPermAct τ₂ α₁ from rfl, hsw]
          exact reachable_componentPermAct_swap_of_notMem α₁ c₀ hc₁'
        have hr3 : (G.recoloringGraph (Fin k)).Reachable α₂ α₃ := by
          have hsw : τ₃ = Function.update (1 : G.ConnectedComponent → Equiv.Perm (Fin k))
              c₀ (Equiv.swap c₃ c₂) := by
            simp [τ₃, Equiv.swap_comm]
          rw [show α₃ = componentPermAct τ₃ α₂ from rfl, hsw]
          exact reachable_componentPermAct_swap_of_notMem α₂ c₀ hc₂'
        have hcomp : α₃ = componentPermAct (Function.update 1 c₀ (Equiv.swap c₁ c₂)) α := by
          change componentPermAct τ₃ (componentPermAct τ₂ (componentPermAct τ₁ α)) = _
          rw [← componentPermAct_mul, ← componentPermAct_mul]
          congr 1
          rw [← function_update_one_mul, ← function_update_one_mul, mul_assoc,
            swap_triple_eq c₁ c₂ c₃ h₁₃ h₂₃]
        exact hcomp ▸ (hr1.trans (hr2.trans hr3))
    · exact reachable_componentPermAct_swap_of_notMem α c₀ hc₂
  · by_cases hc₂ : c₂ ∈ compColorImage α c₀
    · rw [Equiv.swap_comm]
      exact reachable_componentPermAct_swap_of_notMem α c₀ hc₁
    · have heq : componentPermAct (Function.update 1 c₀ (Equiv.swap c₁ c₂)) α = α := by
        refine DFunLike.ext _ _ fun v ↦ ?_
        rw [componentPermAct_apply]
        by_cases hvc : v ∈ c₀
        · have hmk : G.connectedComponentMk v = c₀ := hvc
          rw [hmk, Function.update_self]
          have hv1 : α v ≠ c₁ := fun h ↦ hc₁ (mem_compColorImage.mpr ⟨v, hvc, h⟩)
          have hv2 : α v ≠ c₂ := fun h ↦ hc₂ (mem_compColorImage.mpr ⟨v, hvc, h⟩)
          exact Equiv.swap_apply_of_ne_of_ne hv1 hv2
        · have hmk : G.connectedComponentMk v ≠ c₀ := hvc
          rw [Function.update_of_ne hmk]
          rfl
      rw [heq]

private lemma reachable_componentPermAct_single {V : Type*} [Finite V] {G : SimpleGraph V}
    [DecidableEq G.ConnectedComponent] {k : ℕ}
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (c₀ : G.ConnectedComponent) (π : Equiv.Perm (Fin k)) :
    (G.recoloringGraph (Fin k)).Reachable α
      (componentPermAct (Function.update 1 c₀ π) α) := by
  classical
  induction π using Equiv.Perm.swap_induction_on generalizing α with
  | one =>
    have h1 : Function.update (1 : G.ConnectedComponent → Equiv.Perm (Fin k)) c₀ 1 = 1 := by
      ext c; by_cases h : c = c₀ <;> simp [h]
    rw [h1, componentPermAct_one]
  | swap_mul π x y _ ih =>
    have hlink : IsLinkColoring (componentPermAct (Function.update 1 c₀ π) α) :=
      (isLinkColoring_componentPermAct _ _).mpr hα
    have h1 := ih hα
    have h2 := reachable_componentPermAct_swap hk hlink c₀ x y
    rw [← componentPermAct_mul, ← function_update_one_mul] at h2
    exact h1.trans h2

/-- Corollary `cor:equivalent-links-connected`: equivalent link `k`-colorings (`k > χ(G)`) lie
in the same connected component of `G.recoloringGraph (Fin k)`. -/
theorem reachable_of_areEquivalentColorings {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hk : G.chromaticNumber < (k : ℕ∞)) {α β : G.Coloring (Fin k)}
    (hα : IsLinkColoring α) (h : AreEquivalentColorings α β) :
    (G.recoloringGraph (Fin k)).Reachable α β := by
  classical
  rw [areEquivalentColorings_iff] at h
  obtain ⟨σ, rfl⟩ := h
  have : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk fun c ↦ c.exists_rep
  have hfin : (Set.univ : Set G.ConnectedComponent).Finite := Set.finite_univ
  have hsupp : ∀ S : Finset G.ConnectedComponent,
      ∀ τ : G.ConnectedComponent → Equiv.Perm (Fin k),
      (∀ c ∉ S, τ c = 1) → ∀ γ : G.Coloring (Fin k), IsLinkColoring γ →
        (G.recoloringGraph (Fin k)).Reachable γ (componentPermAct τ γ) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro τ hτ γ _
      have h1 : τ = 1 := funext fun c ↦ hτ c (Finset.notMem_empty c)
      rw [h1, componentPermAct_one]
    | insert c₀ S hc₀ ih =>
      intro τ hτ γ hγ
      let τ' := Function.update τ c₀ 1
      have hτ' : ∀ c ∉ S, τ' c = 1 := by
        intro c hc
        by_cases hcc₀ : c = c₀
        · subst hcc₀; simp [τ']
        · simp [τ', hcc₀, hτ c (by simp [hc, hcc₀])]
      have h1 := ih τ' hτ' γ hγ
      have h2 := reachable_componentPermAct_single hk
        ((isLinkColoring_componentPermAct τ' γ).mpr hγ) c₀ (τ c₀)
      have hfact : Function.update (1 : G.ConnectedComponent → Equiv.Perm (Fin k)) c₀ (τ c₀) *
          τ' = τ := by
        ext c
        by_cases hcc₀ : c = c₀
        · subst hcc₀; simp [τ']
        · simp [τ', hcc₀]
      rw [← componentPermAct_mul, hfact] at h2
      exact h1.trans h2
  exact hsupp hfin.toFinset σ (fun c hc ↦ False.elim (hc (hfin.mem_toFinset.mpr trivial))) α hα

/-- Corollary `cor:equivalent-links-connected-hypercubes`: for a link `k`-coloring `α` with
`k > χ(G)`, any two distinct parts of sizes `r, s` in component `c` yield an induced subgraph
embedding `(completeBipartiteGraph (Fin r) (Fin s)).recoloringGraph (Fin 3) ↪g
G.recoloringGraph (Fin k)`. -/
theorem embed_recoloringGraph_completeBipartite_of_isLinkColoring
    {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)} (hα : IsLinkColoring α)
    (c : G.ConnectedComponent) {a₁ a₂ : Fin k}
    (ha₁ : a₁ ∈ compColorImage α c) (ha₂ : a₂ ∈ compColorImage α c) (hne : a₁ ≠ a₂) :
    Nonempty
      ((completeBipartiteGraph (Fin (compColorClass α c a₁).ncard)
        (Fin (compColorClass α c a₂).ncard)).recoloringGraph (Fin 3) ↪g
        G.recoloringGraph (Fin k)) := by
  classical
  obtain ⟨a₃, ha₃⟩ := exists_unused_color_of_isLinkColoring hk hα c
  have h₁₃ : a₁ ≠ a₃ := fun h ↦ ha₃ (h ▸ ha₁)
  have h₂₃ : a₂ ≠ a₃ := fun h ↦ ha₃ (h ▸ ha₂)
  let r := (compColorClass α c a₁).ncard
  let s := (compColorClass α c a₂).ncard
  let S₁ : Finset V := (Set.toFinite (compColorClass α c a₁)).toFinset
  let S₂ : Finset V := (Set.toFinite (compColorClass α c a₂)).toFinset
  have hcard₁ : S₁.card = r := (Set.ncard_eq_toFinset_card _ _).symm
  have hcard₂ : S₂.card = s := (Set.ncard_eq_toFinset_card _ _).symm
  let e₁ : ↥S₁ ≃ Fin r := S₁.equivFinOfCardEq hcard₁
  let e₂ : ↥S₂ ≃ Fin s := S₂.equivFinOfCardEq hcard₂
  have hS₁ : ∀ {v}, v ∈ S₁ ↔ v ∈ c ∧ α v = a₁ := fun {v} ↦ by
    simp [S₁, mem_compColorClass]
  have hS₂ : ∀ {v}, v ∈ S₂ ↔ v ∈ c ∧ α v = a₂ := fun {v} ↦ by
    simp [S₂, mem_compColorClass]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne ((hS₁.mp hv₁).2.symm.trans (hS₂.mp hv₂).2)
  let φ : Fin 3 → Fin k := ![a₁, a₂, a₃]
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [φ]
  have hφ_mem : ∀ i : Fin 3, φ i = a₁ ∨ φ i = a₂ ∨ φ i = a₃ := fun i ↦ by
    fin_cases i <;> simp [φ]
  have hnot_range : ∀ {v}, v ∈ c → v ∉ S₁ → v ∉ S₂ → ∀ i : Fin 3, φ i ≠ α v := by
    intro v hvc hv₁ hv₂ i h
    have hmem : α v ∈ compColorImage α c := mem_compColorImage.mpr ⟨v, hvc, rfl⟩
    rcases hφ_mem i with ha | ha | ha
    · exact hv₁ (hS₁.mpr ⟨hvc, h ▸ ha⟩)
    · exact hv₂ (hS₂.mpr ⟨hvc, h ▸ ha⟩)
    · exact ha₃ ((ha ▸ h) ▸ hmem)
  let fCol : (completeBipartiteGraph (Fin r) (Fin s)).Coloring (Fin 3) → G.Coloring (Fin k) :=
    fun γ ↦ Coloring.mk
      (fun v ↦ if hv₁ : v ∈ S₁ then φ (γ (.inl (e₁ ⟨v, hv₁⟩)))
        else if hv₂ : v ∈ S₂ then φ (γ (.inr (e₂ ⟨v, hv₂⟩)))
        else α v)
      fun {u v} hadj hcol ↦ by
        by_cases hu₁ : u ∈ S₁ <;> by_cases hv₁ : v ∈ S₁
        · exact α.valid hadj ((hS₁.mp hu₁).2.trans (hS₁.mp hv₁).2.symm)
        · by_cases hv₂ : v ∈ S₂
          · simp only [hu₁, hv₁, hv₂, ↓reduceDIte] at hcol
            exact γ.valid (by simp [completeBipartiteGraph]) (hφ_inj hcol)
          · simp only [hu₁, hv₁, hv₂, ↓reduceDIte] at hcol
            have hvc : v ∈ c :=
              (ConnectedComponent.sound (Adj.reachable hadj)).symm.trans (hS₁.mp hu₁).1
            exact hnot_range hvc hv₁ hv₂ _ hcol
        · by_cases hu₂ : u ∈ S₂
          · simp only [hu₁, hu₂, hv₁, ↓reduceDIte] at hcol
            exact γ.valid (by simp [completeBipartiteGraph]) (hφ_inj hcol)
          · simp only [hu₁, hu₂, hv₁, ↓reduceDIte] at hcol
            have huc : u ∈ c :=
              (ConnectedComponent.sound (Adj.reachable hadj)).trans (hS₁.mp hv₁).1
            exact hnot_range huc hu₁ hu₂ _ hcol.symm
        · by_cases hu₂ : u ∈ S₂ <;> by_cases hv₂ : v ∈ S₂
          · exact α.valid hadj ((hS₂.mp hu₂).2.trans (hS₂.mp hv₂).2.symm)
          · simp only [hu₁, hu₂, hv₁, hv₂, ↓reduceDIte] at hcol
            have hvc : v ∈ c :=
              (ConnectedComponent.sound (Adj.reachable hadj)).symm.trans (hS₂.mp hu₂).1
            exact hnot_range hvc hv₁ hv₂ _ hcol
          · simp only [hu₁, hu₂, hv₁, hv₂, ↓reduceDIte] at hcol
            have huc : u ∈ c :=
              (ConnectedComponent.sound (Adj.reachable hadj)).trans (hS₂.mp hv₂).1
            exact hnot_range huc hu₁ hu₂ _ hcol.symm
          · simp only [hu₁, hu₂, hv₁, hv₂, ↓reduceDIte] at hcol
            exact α.valid hadj hcol
  have hfCol_apply : ∀ γ v, fCol γ v =
      if hv₁ : v ∈ S₁ then φ (γ (.inl (e₁ ⟨v, hv₁⟩)))
      else if hv₂ : v ∈ S₂ then φ (γ (.inr (e₂ ⟨v, hv₂⟩)))
      else α v :=
    fun _ _ ↦ rfl
  have hfCol_inl : ∀ γ i, fCol γ (e₁.symm i).1 = φ (γ (.inl i)) := fun γ i ↦ by
    have hi1 : (e₁.symm i).1 ∈ S₁ := (e₁.symm i).2
    simp only [hfCol_apply, hi1, ↓reduceDIte]
    have he : e₁ ⟨(e₁.symm i).1, hi1⟩ = i := e₁.apply_symm_apply i
    rw [he]
  have hfCol_inr : ∀ γ j, fCol γ (e₂.symm j).1 = φ (γ (.inr j)) := fun γ j ↦ by
    have hj2 : (e₂.symm j).1 ∈ S₂ := (e₂.symm j).2
    have hj1 : (e₂.symm j).1 ∉ S₁ := Finset.disjoint_right.mp hdisj hj2
    simp only [hfCol_apply, hj1, hj2, ↓reduceDIte]
    have he : e₂ ⟨(e₂.symm j).1, hj2⟩ = j := e₂.apply_symm_apply j
    rw [he]
  have hfCol_diff : ∀ {γ₁ γ₂ v}, fCol γ₁ v ≠ fCol γ₂ v →
      (∃ i, v = (e₁.symm i).1 ∧ γ₁ (.inl i) ≠ γ₂ (.inl i)) ∨
      (∃ j, v = (e₂.symm j).1 ∧ γ₁ (.inr j) ≠ γ₂ (.inr j)) := by
    intro γ₁ γ₂ v hv
    by_cases hv₁ : v ∈ S₁
    · refine Or.inl ⟨e₁ ⟨v, hv₁⟩, by simp, fun h ↦ hv ?_⟩
      simp only [hfCol_apply, hv₁, ↓reduceDIte, h]
    · by_cases hv₂ : v ∈ S₂
      · refine Or.inr ⟨e₂ ⟨v, hv₂⟩, by simp, fun h ↦ hv ?_⟩
        simp only [hfCol_apply, hv₁, hv₂, ↓reduceDIte, h]
      · exact False.elim (hv (by simp only [hfCol_apply, hv₁, hv₂, ↓reduceDIte]))
  refine ⟨⟨⟨fCol, ?_⟩, ?_⟩⟩
  · intro γ₁ γ₂ heq
    refine DFunLike.ext _ _ fun x ↦ ?_
    rcases x with i | j
    · have hcongr := DFunLike.congr_fun heq (e₁.symm i).1
      rw [hfCol_inl, hfCol_inl] at hcongr
      exact hφ_inj hcongr
    · have hcongr := DFunLike.congr_fun heq (e₂.symm j).1
      rw [hfCol_inr, hfCol_inr] at hcongr
      exact hφ_inj hcongr
  · intro γ₁ γ₂
    rw [recoloringGraph_adj_iff_existsUnique, recoloringGraph_adj_iff_existsUnique]
    constructor
    · rintro ⟨v, hv, huniq⟩
      rcases hfCol_diff hv with ⟨i, rfl, hi⟩ | ⟨j, rfl, hj⟩
      · refine ⟨.inl i, hi, ?_⟩
        rintro (i' | j') hx
        · have hne' : fCol γ₁ (e₁.symm i').1 ≠ fCol γ₂ (e₁.symm i').1 := by
            rw [hfCol_inl, hfCol_inl]
            exact fun h ↦ hx (hφ_inj h)
          exact congrArg Sum.inl (e₁.symm.injective (Subtype.ext (huniq _ hne')))
        · have hj1 : (e₂.symm j').1 ∉ S₁ := Finset.disjoint_right.mp hdisj (e₂.symm j').2
          have hne' : fCol γ₁ (e₂.symm j').1 ≠ fCol γ₂ (e₂.symm j').1 := by
            rw [hfCol_inr, hfCol_inr]
            exact fun h ↦ hx (hφ_inj h)
          exact False.elim (hj1 ((huniq _ hne') ▸ (e₁.symm i).2))
      · refine ⟨.inr j, hj, ?_⟩
        rintro (i' | j') hx
        · have hi'1 : (e₁.symm i').1 ∈ S₁ := (e₁.symm i').2
          have hj1 : (e₂.symm j).1 ∉ S₁ := Finset.disjoint_right.mp hdisj (e₂.symm j).2
          have hne' : fCol γ₁ (e₁.symm i').1 ≠ fCol γ₂ (e₁.symm i').1 := by
            rw [hfCol_inl, hfCol_inl]
            exact fun h ↦ hx (hφ_inj h)
          exact False.elim (hj1 ((huniq _ hne') ▸ hi'1))
        · have hne' : fCol γ₁ (e₂.symm j').1 ≠ fCol γ₂ (e₂.symm j').1 := by
            rw [hfCol_inr, hfCol_inr]
            exact fun h ↦ hx (hφ_inj h)
          exact congrArg Sum.inr (e₂.symm.injective (Subtype.ext (huniq _ hne')))
    · rintro ⟨i | j, hx, huniq⟩
      · have hne1 : fCol γ₁ (e₁.symm i).1 ≠ fCol γ₂ (e₁.symm i).1 := by
          rw [hfCol_inl, hfCol_inl]
          exact fun h ↦ hx (hφ_inj h)
        refine ⟨(e₁.symm i).1, hne1, fun w hw ↦ ?_⟩
        rcases hfCol_diff hw with ⟨i', rfl, hi'⟩ | ⟨j', rfl, hj'⟩
        · exact congrArg (fun a ↦ (e₁.symm a).1) (Sum.inl.inj (huniq (.inl i') hi'))
        · have heq := huniq (.inr j') hj'
          cases heq
      · have hne2 : fCol γ₁ (e₂.symm j).1 ≠ fCol γ₂ (e₂.symm j).1 := by
          rw [hfCol_inr, hfCol_inr]
          exact fun h ↦ hx (hφ_inj h)
        refine ⟨(e₂.symm j).1, hne2, fun w hw ↦ ?_⟩
        rcases hfCol_diff hw with ⟨i', rfl, hi'⟩ | ⟨j', rfl, hj'⟩
        · have heq := huniq (.inl i') hi'
          cases heq
        · exact congrArg (fun a ↦ (e₂.symm a).1) (Sum.inr.inj (huniq (.inr j') hj'))

end HypercubeConnectivity

section LinkGraphStructure

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

private def actLinkOrbit {α : G.Coloring (Fin k)}
    (σ : G.ConnectedComponent → Equiv.Perm (Fin k)) (β : linkOrbit α) : linkOrbit α :=
  ⟨componentPermAct σ β.1,
    areEquivalentColorings_trans β.2 (areEquivalentColorings_iff.mpr ⟨σ, rfl⟩)⟩

private lemma partColor_actLinkOrbit {α : G.Coloring (Fin k)}
    (σ : G.ConnectedComponent → Equiv.Perm (Fin k)) (β : linkOrbit α)
    (c : G.ConnectedComponent) (a : compColorImage α c) :
    partColor α (actLinkOrbit σ β).1 c a = σ c (partColor α β.1 c a) := by
  obtain ⟨v, hv, hva⟩ := mem_compColorImage.mp a.2
  rw [partColor_eq_of_areEquivalent (actLinkOrbit σ β).2 hv hva,
    partColor_eq_of_areEquivalent β.2 hv hva]
  change componentPermAct σ β.1 v = σ c (β.1 v)
  have hmk : G.connectedComponentMk v = c := hv
  rw [componentPermAct_apply, hmk]

/-- On each connected component `c`, `partColor α β.1 c` is injective on `compColorImage α c`. -/
theorem partColor_injective (α : G.Coloring (Fin k)) (β : linkOrbit α)
    (c : G.ConnectedComponent) :
    Function.Injective (partColor α β.1 c) := by
  intro a₁ a₂ heq
  obtain ⟨v₁, hv₁, ha₁⟩ := mem_compColorImage.mp a₁.2
  obtain ⟨v₂, hv₂, ha₂⟩ := mem_compColorImage.mp a₂.2
  have hβ := β.2
  rw [areEquivalentColorings_iff] at hβ
  obtain ⟨σ, hσ⟩ := hβ
  have h1 : partColor α β.1 c a₁ = σ c a₁.1 := by
    rw [partColor_eq_of_areEquivalent β.2 hv₁ ha₁, ← hσ, componentPermAct_apply]
    have hmk : G.connectedComponentMk v₁ = c := hv₁
    rw [hmk, ha₁]
  have h2 : partColor α β.1 c a₂ = σ c a₂.1 := by
    rw [partColor_eq_of_areEquivalent β.2 hv₂ ha₂, ← hσ, componentPermAct_apply]
    have hmk : G.connectedComponentMk v₂ = c := hv₂
    rw [hmk, ha₂]
  rw [h1, h2] at heq
  exact Subtype.ext ((σ c).injective heq)

private lemma linkOrbit_ext {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    (h : ∀ c a, partColor α β.1 c a = partColor α γ.1 c a) : β = γ := by
  refine Subtype.ext (DFunLike.ext _ _ fun v ↦ ?_)
  let c := G.connectedComponentMk v
  let a : compColorImage α c := ⟨α v, mem_compColorImage.mpr ⟨v, rfl, rfl⟩⟩
  rw [← partColor_eq_of_areEquivalent β.2 (c := c) (a := a) rfl rfl,
    ← partColor_eq_of_areEquivalent γ.2 (c := c) (a := a) rfl rfl]
  exact h c a

private noncomputable def linkOrbitOfPartColoring (α : G.Coloring (Fin k))
    (f : ∀ c : G.ConnectedComponent, (completeGraph (compColorImage α c)).Coloring (Fin k)) :
    linkOrbit α := by
  classical
  have hinj : ∀ c (a₁ a₂ : compColorImage α c), f c a₁ = f c a₂ → a₁ = a₂ := by
    intro c a₁ a₂ heq
    by_contra hne
    exact (f c).valid hne heq
  have hcard : ∀ c : G.ConnectedComponent,
      ((compColorImage α c)ᶜ : Finset (Fin k)).card =
        ((Finset.univ.image (fun a : compColorImage α c ↦ f c a))ᶜ : Finset (Fin k)).card := by
    intro c
    rw [Finset.card_compl, Finset.card_compl, Finset.card_image_of_injective _ (hinj c),
      Finset.card_univ, Fintype.card_coe]
  let σFun : G.ConnectedComponent → Fin k → Fin k := fun c x ↦
    if hx : x ∈ compColorImage α c then f c ⟨x, hx⟩
    else (Finset.equivOfCardEq (hcard c) ⟨x, Finset.mem_compl.mpr hx⟩).1
  have hσ_inj : ∀ c, Function.Injective (σFun c) := by
    intro c x₁ x₂ heq
    dsimp only [σFun] at heq
    split_ifs at heq with hx₁ hx₂ hx₂
    · exact congrArg Subtype.val (hinj c _ _ heq)
    · exfalso
      have hmem1 : f c ⟨x₁, hx₁⟩ ∈ Finset.univ.image (fun a : compColorImage α c ↦ f c a) :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hnot2 := Finset.mem_compl.mp
        (Finset.equivOfCardEq (hcard c) ⟨x₂, Finset.mem_compl.mpr hx₂⟩).2
      exact hnot2 (heq ▸ hmem1)
    · exfalso
      have hmem2 : f c ⟨x₂, hx₂⟩ ∈ Finset.univ.image (fun a : compColorImage α c ↦ f c a) :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hnot1 := Finset.mem_compl.mp
        (Finset.equivOfCardEq (hcard c) ⟨x₁, Finset.mem_compl.mpr hx₁⟩).2
      exact hnot1 (heq.symm ▸ hmem2)
    · have hsub : (⟨x₁, Finset.mem_compl.mpr hx₁⟩ : ↥(compColorImage α c)ᶜ) =
          ⟨x₂, Finset.mem_compl.mpr hx₂⟩ :=
        (Finset.equivOfCardEq (hcard c)).injective (Subtype.ext heq)
      exact congrArg Subtype.val hsub
  let σ : G.ConnectedComponent → Equiv.Perm (Fin k) := fun c ↦
    Equiv.ofBijective (σFun c) (Finite.injective_iff_bijective.mp (hσ_inj c))
  exact ⟨componentPermAct σ α, areEquivalentColorings_iff.mpr ⟨σ, rfl⟩⟩

private lemma partColor_linkOrbitOfPartColoring (α : G.Coloring (Fin k))
    (f : ∀ c : G.ConnectedComponent, (completeGraph (compColorImage α c)).Coloring (Fin k))
    (c : G.ConnectedComponent) (a : compColorImage α c) :
    partColor α (linkOrbitOfPartColoring α f).1 c a = f c a := by
  classical
  obtain ⟨v, hv, hva⟩ := mem_compColorImage.mp a.2
  rw [partColor_eq_of_areEquivalent (linkOrbitOfPartColoring α f).2 hv hva]
  change componentPermAct _ α v = f c a
  rw [componentPermAct_apply]
  have hmk : G.connectedComponentMk v = c := hv
  rw [hmk]
  change (if hx : α v ∈ compColorImage α c then f c ⟨α v, hx⟩ else _) = f c a
  split_ifs with hx
  · congr 1
    exact Subtype.ext hva
  · exact absurd (hva ▸ a.2) hx

/-- `linkGraph α` is isomorphic to the Cartesian box product over components `c` of the
recoloring graph of `completeGraph (compColorImage α c)`. -/
noncomputable def linkGraph_iso_piBoxProd (α : G.Coloring (Fin k)) :
    linkGraph α ≃g
      piBoxProd fun c : G.ConnectedComponent ↦
        (completeGraph (compColorImage α c)).recoloringGraph (Fin k) where
  toFun β c := Coloring.mk (partColor α β.1 c) fun {a₁ a₂} hne h ↦ hne (partColor_injective α β c h)
  invFun := linkOrbitOfPartColoring α
  left_inv β := linkOrbit_ext fun c a ↦ partColor_linkOrbitOfPartColoring α _ c a
  right_inv f := funext fun c ↦ DFunLike.ext _ _ fun a ↦
    partColor_linkOrbitOfPartColoring α f c a
  map_rel_iff' {β₁ β₂} := by
    rw [piBoxProd_adj, linkGraph_adj]
    constructor
    · rintro ⟨c₀, hc₀, hother⟩
      rw [recoloringGraph_adj_iff_existsUnique] at hc₀
      obtain ⟨a₀, ha₀, huniq⟩ := hc₀
      refine ⟨⟨c₀, a₀⟩, ha₀, ?_⟩
      rintro ⟨c, a⟩ hne
      by_cases hcc₀ : c = c₀
      · subst hcc₀
        exact congrArg (Sigma.mk _) (huniq a hne)
      · exact False.elim (hne (DFunLike.congr_fun (hother c hcc₀) a))
    · rintro ⟨⟨c₀, a₀⟩, ha₀, huniq⟩
      refine ⟨c₀, ?_, ?_⟩
      · rw [recoloringGraph_adj_iff_existsUnique]
        refine ⟨a₀, ha₀, fun a ha ↦ ?_⟩
        exact eq_of_heq (Sigma.ext_iff.mp (huniq ⟨c₀, a⟩ ha)).2
      · intro c hcc₀
        refine DFunLike.ext _ _ fun a ↦ ?_
        by_contra hne
        exact hcc₀ (Sigma.ext_iff.mp (huniq ⟨c, a⟩ hne)).1

/-- `linkGraph α` is isomorphic to the `k`-coloring graph of the disjoint union of complete
graphs `completeGraph (compColorImage α c)`. -/
theorem linkGraph_iso_recoloringGraph_disjointUnion (α : G.Coloring (Fin k)) :
    Nonempty
      (linkGraph α ≃g
        (disjointUnion fun c : G.ConnectedComponent ↦
          completeGraph (compColorImage α c)).recoloringGraph (Fin k)) :=
  ⟨(linkGraph_iso_piBoxProd α).trans (recoloringGraphDisjointUnionIso _ (Fin k)).symm⟩

/-- Symmetry of labeled edges in `linkGraph α`. -/
theorem hasLLGEdgeLabel_symm {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {c : G.ConnectedComponent} {a : compColorImage α c} {c₁ c₂ : Fin k}
    (h : HasLLGEdgeLabel α β γ c a c₁ c₂) :
    HasLLGEdgeLabel α γ β c a c₂ c₁ := by
  rw [hasLLGEdgeLabel_def] at h ⊢
  exact ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.1.symm, fun p hp ↦ (h.2.2.2.2 p hp).symm⟩

/-- Every edge of `linkGraph α` carries a canonical `HasLLGEdgeLabel`. -/
theorem hasLLGEdgeLabel_exists_of_adj {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    (h : (linkGraph α).Adj β γ) :
    ∃ (c : G.ConnectedComponent) (a : compColorImage α c),
      HasLLGEdgeLabel α β γ c a (partColor α β.1 c a) (partColor α γ.1 c a) := by
  rw [linkGraph_adj] at h
  obtain ⟨⟨c, a⟩, hp, huniq⟩ := h
  refine ⟨c, a, ?_⟩
  rw [hasLLGEdgeLabel_def]
  refine ⟨linkGraph_adj.mpr ⟨⟨c, a⟩, hp, huniq⟩, rfl, rfl, hp, fun q hq ↦ ?_⟩
  by_contra hne
  exact hq (huniq q hne)

/-- Uniqueness of the part and endpoint colors on a `HasLLGEdgeLabel` edge. -/
theorem hasLLGEdgeLabel_unique_part {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {c c' : G.ConnectedComponent} {a : compColorImage α c} {a' : compColorImage α c'}
    {c₁ c₂ c'₁ c'₂ : Fin k}
    (h : HasLLGEdgeLabel α β γ c a c₁ c₂) (h' : HasLLGEdgeLabel α β γ c' a' c'₁ c'₂) :
    (⟨c, a⟩ : Σ x, compColorImage α x) = ⟨c', a'⟩ := by
  rw [hasLLGEdgeLabel_def] at h h'
  by_contra hne
  have heq := h.2.2.2.2 ⟨c', a'⟩ (Ne.symm hne)
  rw [h'.2.1, h'.2.2.1] at heq
  exact h'.2.2.2.1 heq

/-- Recoloring a single part `(c₀, a₀)` of `β ∈ linkOrbit α` to a color `c₂` unused in component
`c₀` produces a neighbor `γ ∈ linkOrbit α` with `HasLLGEdgeLabel α β γ c₀ a₀ (partColor ...) c₂`.
-/
theorem update_partColor_in_linkOrbit {α : G.Coloring (Fin k)} (β : linkOrbit α)
    (c₀ : G.ConnectedComponent) (a₀ : compColorImage α c₀) {c₂ : Fin k}
    (hc₂ : ∀ a : compColorImage α c₀, partColor α β.1 c₀ a ≠ c₂) :
    ∃ γ : linkOrbit α,
      HasLLGEdgeLabel α β γ c₀ a₀ (partColor α β.1 c₀ a₀) c₂ ∧
      partColor α γ.1 c₀ a₀ = c₂ ∧
      ∀ p : Σ c, compColorImage α c, p ≠ ⟨c₀, a₀⟩ →
        partColor α γ.1 p.1 p.2 = partColor α β.1 p.1 p.2 := by
  classical
  let c₁ := partColor α β.1 c₀ a₀
  let σ : G.ConnectedComponent → Equiv.Perm (Fin k) :=
    Function.update 1 c₀ (Equiv.swap c₁ c₂)
  let γ := actLinkOrbit σ β
  have hpart0 : partColor α γ.1 c₀ a₀ = c₂ := by
    simp [γ, partColor_actLinkOrbit, σ, c₁]
  have hother : ∀ p : Σ c, compColorImage α c, p ≠ ⟨c₀, a₀⟩ →
      partColor α γ.1 p.1 p.2 = partColor α β.1 p.1 p.2 := by
    rintro ⟨c, a⟩ hp
    rw [partColor_actLinkOrbit]
    by_cases hcc₀ : c = c₀
    · subst hcc₀
      have haa₀ : a ≠ a₀ := fun h ↦ hp (h ▸ rfl)
      have hne1 : partColor α β.1 c a ≠ c₁ := fun h ↦ haa₀ (partColor_injective α β c h)
      simp [σ, Equiv.swap_apply_of_ne_of_ne hne1 (hc₂ a)]
    · simp [σ, hcc₀]
  refine ⟨γ, ?_, hpart0, hother⟩
  rw [hasLLGEdgeLabel_def]
  refine ⟨linkGraph_adj.mpr ⟨⟨c₀, a₀⟩, ?_, fun q hq ↦ ?_⟩,
    rfl, hpart0, hc₂ a₀, fun p hp ↦ (hother p hp).symm⟩
  · change partColor α β.1 c₀ a₀ ≠ partColor α γ.1 c₀ a₀
    rw [hpart0]
    exact hc₂ a₀
  · by_contra hne
    exact hq (hother q hne).symm

private lemma completeGraph_recoloringGraph_connected {A : Type*} [Fintype A]
    {k : ℕ} (hlt : Fintype.card A < k) :
    ((completeGraph A).recoloringGraph (Fin k)).Connected := by
  classical
  have hnonempty : Nonempty ((completeGraph A).Coloring (Fin k)) :=
    ⟨Coloring.mk (fun a ↦ ⟨(Fintype.equivFin A a).1,
        lt_trans (Fintype.equivFin A a).2 hlt⟩)
      fun {u v} hne heq ↦ hne ((Fintype.equivFin A).injective (Fin.ext (Fin.mk.inj heq)))⟩
  refine ⟨fun f₁ f₂ ↦ ?_⟩
  suffices ∀ (n : ℕ) (f : (completeGraph A).Coloring (Fin k)),
      (Finset.univ.filter fun a ↦ f a ≠ f₂ a).card ≤ n →
      ((completeGraph A).recoloringGraph (Fin k)).Reachable f f₂ from
    this (Fintype.card A) f₁ (Finset.card_filter_le _ _)
  intro n
  induction n with
  | zero =>
    intro f hf
    have hempty : Finset.univ.filter (fun a ↦ f a ≠ f₂ a) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hf)
    have heq : f = f₂ := DFunLike.ext _ _ fun a ↦ by
      by_contra hne
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
        (hempty ▸ Finset.notMem_empty a)
    rw [heq]
  | succ n ih =>
    intro f hf
    by_cases hdone : (Finset.univ.filter fun a ↦ f a ≠ f₂ a) = ∅
    · have heq : f = f₂ := DFunLike.ext _ _ fun a ↦ by
        by_contra hne
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
          (hdone ▸ Finset.notMem_empty a)
      rw [heq]
    · obtain ⟨a₀, ha₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hdone
      have ha₀ : f a₀ ≠ f₂ a₀ := (Finset.mem_filter.mp ha₀_mem).2
      have finj : Function.Injective f := fun x y h ↦ by
        by_contra hne; exact f.valid hne h
      have f₂inj : Function.Injective f₂ := fun x y h ↦ by
        by_contra hne; exact f₂.valid hne h
      by_cases hused : ∃ a₁ : A, f a₁ = f₂ a₀
      · obtain ⟨a₁, ha₁⟩ := hused
        have h10 : a₁ ≠ a₀ := fun h ↦ ha₀ (h ▸ ha₁)
        have hpos : 0 < ((Finset.univ.image f)ᶜ : Finset (Fin k)).card := by
          rw [Finset.card_compl, Fintype.card_fin]
          exact Nat.sub_pos_of_lt (lt_of_le_of_lt Finset.card_image_le (by simpa using hlt))
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
        have hz' : ∀ u : A, f u ≠ z := fun u hu ↦
          Finset.mem_compl.mp hz (hu ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u))
        have ha₁_free : ∀ u, (completeGraph A).Adj a₁ u → f u ≠ z := fun u _ ↦ hz' u
        let g₁ := f.recolorVertex a₁ z ha₁_free
        have hstep1 : ((completeGraph A).recoloringGraph (Fin k)).Adj f g₁ :=
          f.recolorVertex_adj_of_ne a₁ ha₁_free (Ne.symm (hz' a₁))
        have hg₁_free : ∀ u, (completeGraph A).Adj a₀ u → g₁ u ≠ f₂ a₀ := by
          intro u _
          by_cases hua₁ : u = a₁
          · subst hua₁
            rw [Coloring.recolorVertex_self]
            exact fun h ↦ hz' u (ha₁.trans h.symm)
          · rw [Coloring.recolorVertex_of_ne _ _ _ _ hua₁]
            exact fun h ↦ hua₁ (finj (h.trans ha₁.symm))
        let g₂ := g₁.recolorVertex a₀ (f₂ a₀) hg₁_free
        have hg₁_a₀ : g₁ a₀ = f a₀ := Coloring.recolorVertex_of_ne _ _ _ _ h10.symm
        have hstep2 : ((completeGraph A).recoloringGraph (Fin k)).Adj g₁ g₂ :=
          g₁.recolorVertex_adj_of_ne a₀ hg₁_free (by rw [hg₁_a₀]; exact ha₀.symm)
        have hsub : Finset.univ.filter (fun a ↦ g₂ a ≠ f₂ a) ⊆
            (Finset.univ.filter fun a ↦ f a ≠ f₂ a).erase a₀ := by
          intro a ha
          have ha_ne : g₂ a ≠ f₂ a := (Finset.mem_filter.mp ha).2
          have ha_a₀ : a ≠ a₀ := by
            rintro rfl
            exact ha_ne (Coloring.recolorVertex_self _ _ _ _)
          refine Finset.mem_erase.mpr ⟨ha_a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩⟩
          by_cases ha_a₁ : a = a₁
          · subst ha_a₁
            rw [ha₁]
            exact fun h ↦ h10 (f₂inj h.symm)
          · rwa [Coloring.recolorVertex_of_ne _ _ _ _ ha_a₀,
              Coloring.recolorVertex_of_ne _ _ _ _ ha_a₁] at ha_ne
        have hcard_lt : (Finset.univ.filter fun a ↦ g₂ a ≠ f₂ a).card <
            (Finset.univ.filter fun a ↦ f a ≠ f₂ a).card :=
          lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem ha₀_mem)
        have hreach := ih g₂ (Nat.le_of_lt_succ (lt_of_lt_of_le hcard_lt hf))
        exact hstep1.reachable.trans (hstep2.reachable.trans hreach)
      · push Not at hused
        have hg_free : ∀ u, (completeGraph A).Adj a₀ u → f u ≠ f₂ a₀ := fun u _ ↦ hused u
        let g := f.recolorVertex a₀ (f₂ a₀) hg_free
        have hstep : ((completeGraph A).recoloringGraph (Fin k)).Adj f g :=
          f.recolorVertex_adj_of_ne a₀ hg_free ha₀.symm
        have hsub : Finset.univ.filter (fun a ↦ g a ≠ f₂ a) ⊆
            (Finset.univ.filter fun a ↦ f a ≠ f₂ a).erase a₀ := by
          intro a ha
          have ha_ne : g a ≠ f₂ a := (Finset.mem_filter.mp ha).2
          have ha_a₀ : a ≠ a₀ := by
            rintro rfl
            exact ha_ne (Coloring.recolorVertex_self _ _ _ _)
          refine Finset.mem_erase.mpr ⟨ha_a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩⟩
          rwa [Coloring.recolorVertex_of_ne _ _ _ _ ha_a₀] at ha_ne
        have hcard_lt : (Finset.univ.filter fun a ↦ g a ≠ f₂ a).card <
            (Finset.univ.filter fun a ↦ f a ≠ f₂ a).card :=
          lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem ha₀_mem)
        exact hstep.reachable.trans (ih g (Nat.le_of_lt_succ (lt_of_lt_of_le hcard_lt hf)))

/-- When `G` is finite and `k > χ(G)`, `linkGraph α` is connected for every link coloring `α`. -/
theorem linkGraph_connected {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.chromaticNumber < (k : ℕ∞)) {α : G.Coloring (Fin k)} (hα : IsLinkColoring α) :
    (linkGraph α).Connected := by
  classical
  have : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk fun c ↦ c.exists_rep
  have hcomp : ∀ c : G.ConnectedComponent,
      ((completeGraph (compColorImage α c)).recoloringGraph (Fin k)).Connected := fun c ↦
    completeGraph_recoloringGraph_connected (by
      rw [Fintype.card_coe]
      exact compColorImage_card_lt hk hα c)
  exact (linkGraph_iso_piBoxProd α).connected_iff.mpr (Connected.piBoxProd hcomp)

end LinkGraphStructure

section Length4Path

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Intrinsic closed-neighborhood-avoiding length-`4` path condition around `α₀` in `L`:
`α₁ - β - γ - δ - α₂` avoids `N[α₀]`, and both `β` and `δ` share a unique common neighbor with
`α₀` (namely `α₁` and `α₂`, respectively). -/
def IsClosedNeighborhoodAvoidingLength4Path {αType : Type*} (L : SimpleGraph αType)
    (α₀ α₁ α₂ β γ δ : αType) : Prop :=
  L.Adj α₁ β ∧ L.Adj β γ ∧ L.Adj γ δ ∧ L.Adj δ α₂ ∧
    β ≠ α₀ ∧ ¬ L.Adj α₀ β ∧
    γ ≠ α₀ ∧ ¬ L.Adj α₀ γ ∧
    δ ≠ α₀ ∧ ¬ L.Adj α₀ δ ∧
    (∀ ζ, L.Adj α₀ ζ → L.Adj ζ β → ζ = α₁) ∧
    (∀ ζ, L.Adj α₀ ζ → L.Adj ζ δ → ζ = α₂)

theorem isClosedNeighborhoodAvoidingLength4Path_def {αType : Type*} (L : SimpleGraph αType)
    (α₀ α₁ α₂ β γ δ : αType) :
    IsClosedNeighborhoodAvoidingLength4Path L α₀ α₁ α₂ β γ δ =
      (L.Adj α₁ β ∧ L.Adj β γ ∧ L.Adj γ δ ∧ L.Adj δ α₂ ∧
        β ≠ α₀ ∧ ¬ L.Adj α₀ β ∧
        γ ≠ α₀ ∧ ¬ L.Adj α₀ γ ∧
        δ ≠ α₀ ∧ ¬ L.Adj α₀ δ ∧
        (∀ ζ, L.Adj α₀ ζ → L.Adj ζ β → ζ = α₁) ∧
        (∀ ζ, L.Adj α₀ ζ → L.Adj ζ δ → ζ = α₂)) := by
  rfl

private lemma sigma_mk_ne_of_ne {α : G.Coloring (Fin k)} {c : G.ConnectedComponent}
    {p₁ p₂ : compColorImage α c} (h : p₁ ≠ p₂) :
    (⟨c, p₁⟩ : Σ x, compColorImage α x) ≠ ⟨c, p₂⟩ :=
  fun heq ↦ h (eq_of_heq (Sigma.ext_iff.mp heq).2)

private lemma linkOrbit_ext_one {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {c₀ : G.ConnectedComponent} {p₁ : compColorImage α c₀}
    (h1 : partColor α β.1 c₀ p₁ = partColor α γ.1 c₀ p₁)
    (ho : ∀ q : Σ x, compColorImage α x, q ≠ ⟨c₀, p₁⟩ →
      partColor α β.1 q.1 q.2 = partColor α γ.1 q.1 q.2) : β = γ := by
  refine linkOrbit_ext fun c a ↦ ?_
  by_cases hca : (⟨c, a⟩ : Σ x, compColorImage α x) = ⟨c₀, p₁⟩
  · obtain ⟨rfl, ha⟩ := Sigma.ext_iff.mp hca
    obtain rfl : a = p₁ := eq_of_heq ha
    exact h1
  · exact ho ⟨c, a⟩ hca

private lemma linkOrbit_ext_two {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {c₀ : G.ConnectedComponent} {p₁ p₂ : compColorImage α c₀}
    (h1 : partColor α β.1 c₀ p₁ = partColor α γ.1 c₀ p₁)
    (h2 : partColor α β.1 c₀ p₂ = partColor α γ.1 c₀ p₂)
    (ho : ∀ q : Σ x, compColorImage α x, q ≠ ⟨c₀, p₁⟩ → q ≠ ⟨c₀, p₂⟩ →
      partColor α β.1 q.1 q.2 = partColor α γ.1 q.1 q.2) : β = γ := by
  refine linkOrbit_ext fun c a ↦ ?_
  by_cases hca1 : (⟨c, a⟩ : Σ x, compColorImage α x) = ⟨c₀, p₁⟩
  · obtain ⟨rfl, ha⟩ := Sigma.ext_iff.mp hca1
    obtain rfl : a = p₁ := eq_of_heq ha
    exact h1
  · by_cases hca2 : (⟨c, a⟩ : Σ x, compColorImage α x) = ⟨c₀, p₂⟩
    · obtain ⟨rfl, ha⟩ := Sigma.ext_iff.mp hca2
      obtain rfl : a = p₂ := eq_of_heq ha
      exact h2
    · exact ho ⟨c, a⟩ hca1 hca2

private lemma partColor_eq_of_edge_other {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {c₀ : G.ConnectedComponent} {p : compColorImage α c₀} {c₁ c₂ : Fin k}
    (h : HasLLGEdgeLabel α β γ c₀ p c₁ c₂)
    {q : Σ x, compColorImage α x} (hq : q ≠ ⟨c₀, p⟩) :
    partColor α β.1 q.1 q.2 = partColor α γ.1 q.1 q.2 :=
  ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h).2.2.2.2 q hq

private lemma not_adj_of_two_diff_parts {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {q₁ q₂ : Σ x, compColorImage α x} (hq : q₁ ≠ q₂)
    (h₁ : partColor α β.1 q₁.1 q₁.2 ≠ partColor α γ.1 q₁.1 q₁.2)
    (h₂ : partColor α β.1 q₂.1 q₂.2 ≠ partColor α γ.1 q₂.1 q₂.2) :
    ¬ (linkGraph α).Adj β γ := by
  rw [linkGraph_adj]
  rintro ⟨q, _, huniq⟩
  exact hq ((huniq q₁ h₁).trans (huniq q₂ h₂).symm)

private lemma hasLLGEdgeLabel_of_partColor {α : G.Coloring (Fin k)} {β γ : linkOrbit α}
    {c₀ : G.ConnectedComponent} {p : compColorImage α c₀} {c₁ c₂ : Fin k}
    (hβ : partColor α β.1 c₀ p = c₁) (hγ : partColor α γ.1 c₀ p = c₂) (hne : c₁ ≠ c₂)
    (hother : ∀ q : Σ x, compColorImage α x, q ≠ ⟨c₀, p⟩ →
      partColor α β.1 q.1 q.2 = partColor α γ.1 q.1 q.2) :
    HasLLGEdgeLabel α β γ c₀ p c₁ c₂ := by
  rw [hasLLGEdgeLabel_def]
  refine ⟨linkGraph_adj.mpr ⟨⟨c₀, p⟩, ?_, fun q hq ↦ ?_⟩, hβ, hγ, hne, hother⟩
  · change partColor α β.1 c₀ p ≠ partColor α γ.1 c₀ p
    rw [hβ, hγ]
    exact hne
  · by_contra hnq
    exact hq (hother q hnq)

private lemma unique_common_neighbor_of_two_diff_parts {α : G.Coloring (Fin k)}
    {α₀ β : linkOrbit α} {c₀ : G.ConnectedComponent} {p₁ p₂ : compColorImage α c₀}
    {d₁ d₂ d'₁ d'₂ : Fin k} (hp : p₁ ≠ p₂)
    (hα₁ : partColor α α₀.1 c₀ p₁ = d₁) (hα₂ : partColor α α₀.1 c₀ p₂ = d₂)
    (hβ₁ : partColor α β.1 c₀ p₁ = d'₁) (hβ₂ : partColor α β.1 c₀ p₂ = d'₂)
    (hd₁ : d₁ ≠ d'₁) (hd₂ : d₂ ≠ d'₂)
    (hcrash : d₁ = d'₂) (hother : ∀ q : Σ x, compColorImage α x,
      q ≠ ⟨c₀, p₁⟩ → q ≠ ⟨c₀, p₂⟩ → partColor α α₀.1 q.1 q.2 = partColor α β.1 q.1 q.2) :
    ∀ ζ : linkOrbit α, (linkGraph α).Adj α₀ ζ → (linkGraph α).Adj ζ β →
      partColor α ζ.1 c₀ p₁ = d'₁ ∧ partColor α ζ.1 c₀ p₂ = d₂ ∧
      (∀ q : Σ x, compColorImage α x, q ≠ ⟨c₀, p₁⟩ → q ≠ ⟨c₀, p₂⟩ →
        partColor α ζ.1 q.1 q.2 = partColor α α₀.1 q.1 q.2) := by
  intro ζ h1 h2
  obtain ⟨c₁', q₁', hlab1⟩ := hasLLGEdgeLabel_exists_of_adj h1
  obtain ⟨c₂', q₂', hlab2⟩ := hasLLGEdgeLabel_exists_of_adj h2
  have h12 : (⟨c₁', q₁'⟩ : Σ x, compColorImage α x) ≠ ⟨c₂', q₂'⟩ := by
    intro heq
    have hq₁_ne : (⟨c₀, p₁⟩ : Σ x, compColorImage α x) ≠ ⟨c₁', q₁'⟩ ∨
        (⟨c₀, p₂⟩ : Σ x, compColorImage α x) ≠ ⟨c₁', q₁'⟩ := by
      by_contra hnot
      push Not at hnot
      exact hp (eq_of_heq (Sigma.ext_iff.mp (hnot.1.trans hnot.2.symm)).2)
    rcases hq₁_ne with hne | hne
    · exact hd₁ (hα₁ ▸ hβ₁ ▸ ((partColor_eq_of_edge_other hlab1 hne).trans
        (partColor_eq_of_edge_other hlab2 (heq ▸ hne))))
    · exact hd₂ (hα₂ ▸ hβ₂ ▸ ((partColor_eq_of_edge_other hlab1 hne).trans
        (partColor_eq_of_edge_other hlab2 (heq ▸ hne))))
  have hmem1 : (⟨c₁', q₁'⟩ : Σ x, compColorImage α x) = ⟨c₀, p₁⟩ ∨
      (⟨c₁', q₁'⟩ : Σ x, compColorImage α x) = ⟨c₀, p₂⟩ := by
    by_contra hnot
    push Not at hnot
    have hneq := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab1).2.2.2.1
    exact hneq ((hother ⟨c₁', q₁'⟩ hnot.1 hnot.2).trans (partColor_eq_of_edge_other hlab2 h12).symm)
  have hmem2 : (⟨c₂', q₂'⟩ : Σ x, compColorImage α x) = ⟨c₀, p₁⟩ ∨
      (⟨c₂', q₂'⟩ : Σ x, compColorImage α x) = ⟨c₀, p₂⟩ := by
    by_contra hnot
    push Not at hnot
    have hneq := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab2).2.2.2.1
    exact hneq ((partColor_eq_of_edge_other hlab1 h12.symm).symm.trans
      (hother ⟨c₂', q₂'⟩ hnot.1 hnot.2))
  rcases hmem1 with hm1 | hm1 <;> rcases hmem2 with hm2 | hm2
  · exact False.elim (h12 (hm1.trans hm2.symm))
  · have hq₁ : (⟨c₀, p₁⟩ : Σ x, compColorImage α x) ≠ ⟨c₂', q₂'⟩ :=
      hm2 ▸ sigma_mk_ne_of_ne hp
    have hq₂ : (⟨c₀, p₂⟩ : Σ x, compColorImage α x) ≠ ⟨c₁', q₁'⟩ :=
      hm1 ▸ sigma_mk_ne_of_ne hp.symm
    exact ⟨(partColor_eq_of_edge_other hlab2 hq₁).trans hβ₁,
      (partColor_eq_of_edge_other hlab1 hq₂).symm.trans hα₂,
      fun q hqp1 _ ↦ (partColor_eq_of_edge_other hlab1 (hm1 ▸ hqp1)).symm⟩
  · have hq₁ : (⟨c₀, p₁⟩ : Σ x, compColorImage α x) ≠ ⟨c₁', q₁'⟩ :=
      hm1 ▸ sigma_mk_ne_of_ne hp
    have hq₂ : (⟨c₀, p₂⟩ : Σ x, compColorImage α x) ≠ ⟨c₂', q₂'⟩ :=
      hm2 ▸ sigma_mk_ne_of_ne hp.symm
    have hz1 : partColor α ζ.1 c₀ p₁ = d₁ := (partColor_eq_of_edge_other hlab1 hq₁).symm.trans hα₁
    have hz2 : partColor α ζ.1 c₀ p₂ = d'₂ := (partColor_eq_of_edge_other hlab2 hq₂).trans hβ₂
    exact False.elim (hp (partColor_injective α ζ c₀ (hz1.trans (hcrash.trans hz2.symm))))
  · exact False.elim (h12 (hm1.trans hm2.symm))

/-- Sharp existence part of Lemma `lem:length-4-path`: given `α₁ ↔[c₃ p₁ c₁] α₀ ↔[c₂ p₂ c₃] α₂`
with `p₁ ≠ p₂`, there exist `β, γ, δ` forming a closed-neighborhood-avoiding length-`4` path with
the exact four `HasLLGEdgeLabel` edge labels. -/
theorem exists_length4Path_of_same_target {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {α : G.Coloring (Fin k)} {α₀ α₁ α₂ : linkOrbit α}
    {c₀ : G.ConnectedComponent} {p₁ p₂ : compColorImage α c₀} {c₁ c₂ c₃ : Fin k}
    (hp : p₁ ≠ p₂)
    (h₁ : HasLLGEdgeLabel α α₁ α₀ c₀ p₁ c₃ c₁)
    (h₂ : HasLLGEdgeLabel α α₀ α₂ c₀ p₂ c₂ c₃) :
    ∃ β γ δ : linkOrbit α,
      IsClosedNeighborhoodAvoidingLength4Path (linkGraph α) α₀ α₁ α₂ β γ δ ∧
      HasLLGEdgeLabel α α₁ β c₀ p₂ c₂ c₁ ∧
      HasLLGEdgeLabel α β γ c₀ p₁ c₃ c₂ ∧
      HasLLGEdgeLabel α γ δ c₀ p₂ c₁ c₃ ∧
      HasLLGEdgeLabel α δ α₂ c₀ p₁ c₂ c₁ := by
  have h1d := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h₁
  have h2d := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h₂
  have hα₀_1 : partColor α α₀.1 c₀ p₁ = c₁ := h1d.2.2.1
  have hα₀_2 : partColor α α₀.1 c₀ p₂ = c₂ := h2d.2.1
  have hα₁_1 : partColor α α₁.1 c₀ p₁ = c₃ := h1d.2.1
  have hα₁_2 : partColor α α₁.1 c₀ p₂ = c₂ :=
    (h1d.2.2.2.2 ⟨c₀, p₂⟩ (sigma_mk_ne_of_ne hp.symm)).trans hα₀_2
  have hα₂_1 : partColor α α₂.1 c₀ p₁ = c₁ :=
    (h2d.2.2.2.2 ⟨c₀, p₁⟩ (sigma_mk_ne_of_ne hp)).symm.trans hα₀_1
  have hα₂_2 : partColor α α₂.1 c₀ p₂ = c₃ := h2d.2.2.1
  have hc₁₃ : c₁ ≠ c₃ := h1d.2.2.2.1.symm
  have hc₂₃ : c₂ ≠ c₃ := h2d.2.2.2.1
  have hc₁₂ : c₁ ≠ c₂ := fun h ↦ hp (partColor_injective α α₀ c₀ (hα₀_1.trans (h.trans hα₀_2.symm)))
  have hβ_unused : ∀ a : compColorImage α c₀, partColor α α₁.1 c₀ a ≠ c₁ := by
    intro a ha
    by_cases hap1 : a = p₁
    · subst hap1; exact hc₁₃ (ha.symm.trans hα₁_1)
    · have heq := h1d.2.2.2.2 ⟨c₀, a⟩ (sigma_mk_ne_of_ne hap1)
      exact hap1 (partColor_injective α α₀ c₀ ((heq.symm.trans ha).trans hα₀_1.symm))
  obtain ⟨β, hβ_lab, hβ_2, hβ_other⟩ := update_partColor_in_linkOrbit α₁ c₀ p₂ hβ_unused
  rw [hα₁_2] at hβ_lab
  have hβ_1 : partColor α β.1 c₀ p₁ = c₃ :=
    (hβ_other ⟨c₀, p₁⟩ (sigma_mk_ne_of_ne hp)).trans hα₁_1
  have hγ_unused : ∀ a : compColorImage α c₀, partColor α β.1 c₀ a ≠ c₂ := by
    intro a ha
    by_cases hap2 : a = p₂
    · subst hap2; exact hc₁₂ (hβ_2.symm.trans ha)
    · have heq1 := hβ_other ⟨c₀, a⟩ (sigma_mk_ne_of_ne hap2)
      by_cases hap1 : a = p₁
      · subst hap1; exact hc₂₃.symm ((heq1.trans hα₁_1).symm.trans ha)
      · have heq2 := h1d.2.2.2.2 ⟨c₀, a⟩ (sigma_mk_ne_of_ne hap1)
        exact hap2 (partColor_injective α α₀ c₀
          (((heq1.trans heq2).symm.trans ha).trans hα₀_2.symm))
  obtain ⟨γ, hγ_lab, hγ_1, hγ_other⟩ := update_partColor_in_linkOrbit β c₀ p₁ hγ_unused
  rw [hβ_1] at hγ_lab
  have hγ_2 : partColor α γ.1 c₀ p₂ = c₁ :=
    (hγ_other ⟨c₀, p₂⟩ (sigma_mk_ne_of_ne hp.symm)).trans hβ_2
  have hδ_unused : ∀ a : compColorImage α c₀, partColor α γ.1 c₀ a ≠ c₃ := by
    intro a ha
    by_cases hap1 : a = p₁
    · subst hap1; exact hc₂₃ (hγ_1.symm.trans ha)
    · by_cases hap2 : a = p₂
      · subst hap2; exact hc₁₃ (hγ_2.symm.trans ha)
      · have heq1 := hγ_other ⟨c₀, a⟩ (sigma_mk_ne_of_ne hap1)
        have heq2 := hβ_other ⟨c₀, a⟩ (sigma_mk_ne_of_ne hap2)
        have heq3 := h1d.2.2.2.2 ⟨c₀, a⟩ (sigma_mk_ne_of_ne hap1)
        have hα0a : partColor α α₀.1 c₀ a = c₃ := (heq1.trans (heq2.trans heq3)).symm.trans ha
        exact absurd (partColor_injective α α₁ c₀
          (heq3.trans (hα0a.trans hα₁_1.symm))) hap1
  obtain ⟨δ, hδ_lab, hδ_2, hδ_other⟩ := update_partColor_in_linkOrbit γ c₀ p₂ hδ_unused
  rw [hγ_2] at hδ_lab
  have hδ_1 : partColor α δ.1 c₀ p₁ = c₂ :=
    (hδ_other ⟨c₀, p₁⟩ (sigma_mk_ne_of_ne hp)).trans hγ_1
  have hagree : ∀ (x : linkOrbit α) (q : Σ x, compColorImage α x),
      (x = β ∨ x = γ ∨ x = δ) → q ≠ ⟨c₀, p₁⟩ → q ≠ ⟨c₀, p₂⟩ →
      partColor α x.1 q.1 q.2 = partColor α α₀.1 q.1 q.2 := by
    intro x q hx hq1 hq2
    have hβ_q := (hβ_other q hq2).trans (h1d.2.2.2.2 q hq1)
    have hγ_q := (hγ_other q hq1).trans hβ_q
    rcases hx with rfl | rfl | rfl
    · exact hβ_q
    · exact hγ_q
    · exact (hδ_other q hq2).trans hγ_q
  have hδα₂ : HasLLGEdgeLabel α δ α₂ c₀ p₁ c₂ c₁ := by
    refine hasLLGEdgeLabel_of_partColor hδ_1 hα₂_1 hc₁₂.symm fun q hq1 ↦ ?_
    by_cases hq2 : q = ⟨c₀, p₂⟩
    · subst hq2; exact hδ_2.trans hα₂_2.symm
    · exact (hagree δ q (Or.inr (Or.inr rfl)) hq1 hq2).trans (h2d.2.2.2.2 q hq2)
  have hσα_hp := sigma_mk_ne_of_ne hp
  refine ⟨β, γ, δ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hβ_lab, hγ_lab, hδ_lab, hδα₂⟩
  · exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hβ_lab).1
  · exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hγ_lab).1
  · exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hδ_lab).1
  · exact ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hδα₂).1
  · intro h; rw [h, hα₀_1] at hβ_1; exact hc₁₃ hβ_1
  · exact not_adj_of_two_diff_parts hσα_hp
      (by rw [hα₀_1, hβ_1]; exact hc₁₃) (by rw [hα₀_2, hβ_2]; exact hc₁₂.symm)
  · intro h; rw [h, hα₀_1] at hγ_1; exact hc₁₂ hγ_1
  · exact not_adj_of_two_diff_parts hσα_hp
      (by rw [hα₀_1, hγ_1]; exact hc₁₂) (by rw [hα₀_2, hγ_2]; exact hc₁₂.symm)
  · intro h; rw [h, hα₀_1] at hδ_1; exact hc₁₂ hδ_1
  · exact not_adj_of_two_diff_parts hσα_hp
      (by rw [hα₀_1, hδ_1]; exact hc₁₂) (by rw [hα₀_2, hδ_2]; exact hc₂₃)
  · intro ζ h1 h2
    obtain ⟨hz1, hz2, hzother⟩ := unique_common_neighbor_of_two_diff_parts hp hα₀_1 hα₀_2
      hβ_1 hβ_2 hc₁₃ hc₁₂.symm rfl
      (fun q h1' h2' ↦ (hagree β q (Or.inl rfl) h1' h2').symm) ζ h1 h2
    exact linkOrbit_ext_two (hz1.trans hα₁_1.symm) (hz2.trans hα₁_2.symm)
      fun q h1' h2' ↦ (hzother q h1' h2').trans (h1d.2.2.2.2 q h1').symm
  · intro ζ h1 h2
    obtain ⟨hz1, hz2, hzother⟩ := unique_common_neighbor_of_two_diff_parts hp.symm hα₀_2 hα₀_1
      hδ_2 hδ_1 hc₂₃ hc₁₂ rfl
      (fun q h2' h1' ↦ (hagree δ q (Or.inr (Or.inr rfl)) h1' h2').symm) ζ h1 h2
    exact linkOrbit_ext_two (hz2.trans hα₂_1.symm) (hz1.trans hα₂_2.symm)
      fun q h1' h2' ↦ (hzother q h2' h1').trans (h2d.2.2.2.2 q h2')

/-- No `α₀`-avoiding walk of length `2` connects `α₁` and `α₂` in `linkGraph α`. -/
theorem no_avoiding_length2_path {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {α : G.Coloring (Fin k)} {α₀ α₁ α₂ : linkOrbit α}
    {c₀ : G.ConnectedComponent} {p₁ p₂ : compColorImage α c₀} {c₁ c₂ c₃ : Fin k}
    (hp : p₁ ≠ p₂)
    (h₁ : HasLLGEdgeLabel α α₁ α₀ c₀ p₁ c₃ c₁)
    (h₂ : HasLLGEdgeLabel α α₀ α₂ c₀ p₂ c₂ c₃) :
    ¬ ∃ ζ : linkOrbit α, ζ ≠ α₀ ∧ (linkGraph α).Adj α₁ ζ ∧ (linkGraph α).Adj ζ α₂ := by
  have h1d := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h₁
  have h2d := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h₂
  have hα₀_1 : partColor α α₀.1 c₀ p₁ = c₁ := h1d.2.2.1
  have hα₀_2 : partColor α α₀.1 c₀ p₂ = c₂ := h2d.2.1
  have hα₁_2 : partColor α α₁.1 c₀ p₂ = c₂ :=
    (h1d.2.2.2.2 ⟨c₀, p₂⟩ (sigma_mk_ne_of_ne hp.symm)).trans hα₀_2
  have hα₂_1 : partColor α α₂.1 c₀ p₁ = c₁ :=
    (h2d.2.2.2.2 ⟨c₀, p₁⟩ (sigma_mk_ne_of_ne hp)).symm.trans hα₀_1
  rintro ⟨ζ, hζ0, h1, h2⟩
  obtain ⟨hz1, hz2, hzother⟩ := unique_common_neighbor_of_two_diff_parts hp h1d.2.1 hα₁_2
    hα₂_1 h2d.2.2.1 h1d.2.2.2.1 h2d.2.2.2.1 rfl
    (fun q hq1 hq2 ↦ (h1d.2.2.2.2 q hq1).trans (h2d.2.2.2.2 q hq2)) ζ h1 h2
  exact hζ0 (linkOrbit_ext_two (hz1.trans hα₀_1.symm) (hz2.trans hα₀_2.symm)
    fun q hq1 _ ↦ (hzother q hq1 (by assumption)).trans (h1d.2.2.2.2 q hq1))

/-- No `N[α₀]`-avoiding walk of length `3` connects `α₁` and `α₂` in `linkGraph α`. -/
theorem no_closedNeighborhood_avoiding_length3_path {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {α : G.Coloring (Fin k)} {α₀ α₁ α₂ : linkOrbit α}
    {c₀ : G.ConnectedComponent} {p₁ p₂ : compColorImage α c₀} {c₁ c₂ c₃ : Fin k}
    (hp : p₁ ≠ p₂)
    (h₁ : HasLLGEdgeLabel α α₁ α₀ c₀ p₁ c₃ c₁)
    (h₂ : HasLLGEdgeLabel α α₀ α₂ c₀ p₂ c₂ c₃) :
    ¬ ∃ β δ : linkOrbit α,
      β ≠ α₀ ∧ ¬ (linkGraph α).Adj α₀ β ∧
      δ ≠ α₀ ∧ ¬ (linkGraph α).Adj α₀ δ ∧
      (linkGraph α).Adj α₁ β ∧ (linkGraph α).Adj β δ ∧ (linkGraph α).Adj δ α₂ := by
  have h1d := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h₁
  have h2d := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h₂
  rintro ⟨β, δ, hβ0, hβn, hδ0, hδn, h1, h2, h3⟩
  obtain ⟨cβ, qβ, hlabβ⟩ := hasLLGEdgeLabel_exists_of_adj h1
  obtain ⟨cδ, qδ, hlabδ⟩ := hasLLGEdgeLabel_exists_of_adj h3
  have hqβ : (⟨cβ, qβ⟩ : Σ x, compColorImage α x) ≠ ⟨c₀, p₁⟩ := by
    intro heq
    have hother : ∀ q : Σ x, compColorImage α x, q ≠ ⟨c₀, p₁⟩ →
        partColor α α₀.1 q.1 q.2 = partColor α β.1 q.1 q.2 :=
      fun q hq ↦ (h1d.2.2.2.2 q hq).symm.trans (partColor_eq_of_edge_other hlabβ (heq ▸ hq))
    by_cases h0 : partColor α α₀.1 c₀ p₁ = partColor α β.1 c₀ p₁
    · exact hβ0 (linkOrbit_ext_one h0.symm fun q hq ↦ (hother q hq).symm)
    · exact hβn ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp
        (hasLLGEdgeLabel_of_partColor rfl rfl h0 hother)).1
  have hqδ : (⟨cδ, qδ⟩ : Σ x, compColorImage α x) ≠ ⟨c₀, p₂⟩ := by
    intro heq
    have hother : ∀ q : Σ x, compColorImage α x, q ≠ ⟨c₀, p₂⟩ →
        partColor α α₀.1 q.1 q.2 = partColor α δ.1 q.1 q.2 := fun q hq ↦
      (h2d.2.2.2.2 q hq).trans (partColor_eq_of_edge_other (hasLLGEdgeLabel_symm hlabδ) (heq ▸ hq))
    by_cases h0 : partColor α α₀.1 c₀ p₂ = partColor α δ.1 c₀ p₂
    · exact hδ0 (linkOrbit_ext_one h0.symm fun q hq ↦ (hother q hq).symm)
    · exact hδn ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp
        (hasLLGEdgeLabel_of_partColor rfl rfl h0 hother)).1
  have hβ_p1 : partColor α β.1 c₀ p₁ = c₃ :=
    (partColor_eq_of_edge_other hlabβ hqβ.symm).symm.trans h1d.2.1
  have hδ_p2 : partColor α δ.1 c₀ p₂ = c₃ :=
    (partColor_eq_of_edge_other hlabδ hqδ.symm).trans h2d.2.2.1
  have hdif1 : partColor α β.1 c₀ p₁ ≠ partColor α δ.1 c₀ p₁ := by
    rw [hβ_p1, ← hδ_p2]
    exact fun h ↦ hp (partColor_injective α δ c₀ h).symm
  have hdif2 : partColor α β.1 c₀ p₂ ≠ partColor α δ.1 c₀ p₂ := by
    rw [hδ_p2, ← hβ_p1]
    exact fun h ↦ hp (partColor_injective α β c₀ h).symm
  exact not_adj_of_two_diff_parts (q₁ := ⟨c₀, p₁⟩) (q₂ := ⟨c₀, p₂⟩)
    (sigma_mk_ne_of_ne hp) hdif1 hdif2 h2

private lemma avoiding_neighbor_from_arm {α : G.Coloring (Fin k)}
    {α₀ α₁ β' : linkOrbit α} {c₀ : G.ConnectedComponent} {p₁ p₂ : compColorImage α c₀}
    {c₁ c₂ c₃ : Fin k} (hp : p₁ ≠ p₂)
    (h₁ : HasLLGEdgeLabel α α₁ α₀ c₀ p₁ c₃ c₁)
    (hadj : (linkGraph α).Adj α₁ β') (hne0 : β' ≠ α₀) (hnadj0 : ¬ (linkGraph α).Adj α₀ β')
    (huniq : ∀ ζ, (linkGraph α).Adj α₀ ζ → (linkGraph α).Adj ζ β' → ζ = α₁)
    (hα₀_2 : partColor α α₀.1 c₀ p₂ = c₂) :
    (partColor α β'.1 c₀ p₁ = c₃ ∧ partColor α β'.1 c₀ p₂ = c₁ ∧
      ∀ q : Σ x, compColorImage α x, q ≠ ⟨c₀, p₁⟩ → q ≠ ⟨c₀, p₂⟩ →
        partColor α β'.1 q.1 q.2 = partColor α α₀.1 q.1 q.2) ∨
    (∃ p' : compColorImage α c₀, p' ≠ p₁ ∧ p' ≠ p₂ ∧
      partColor α β'.1 c₀ p₁ = c₃ ∧ partColor α β'.1 c₀ p₂ = c₂ ∧
      partColor α β'.1 c₀ p' = c₁ ∧
      ∀ q : Σ x, compColorImage α x, q ≠ ⟨c₀, p₁⟩ → q ≠ ⟨c₀, p'⟩ →
        partColor α β'.1 q.1 q.2 = partColor α α₀.1 q.1 q.2) := by
  have h1d := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h₁
  have hα₀_1 : partColor α α₀.1 c₀ p₁ = c₁ := h1d.2.2.1
  obtain ⟨c', p', hlab⟩ := hasLLGEdgeLabel_exists_of_adj hadj
  have hq_ne : (⟨c', p'⟩ : Σ x, compColorImage α x) ≠ ⟨c₀, p₁⟩ := by
    intro heq
    have hother : ∀ q : Σ x, compColorImage α x, q ≠ ⟨c₀, p₁⟩ →
        partColor α α₀.1 q.1 q.2 = partColor α β'.1 q.1 q.2 :=
      fun q hq ↦ (h1d.2.2.2.2 q hq).symm.trans (partColor_eq_of_edge_other hlab (heq ▸ hq))
    by_cases h0 : partColor α α₀.1 c₀ p₁ = partColor α β'.1 c₀ p₁
    · exact hne0 (linkOrbit_ext_one h0.symm fun q hq ↦ (hother q hq).symm)
    · exact hnadj0 ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp
        (hasLLGEdgeLabel_of_partColor rfl rfl h0 hother)).1
  have hβ'_p1 : partColor α β'.1 c₀ p₁ = c₃ :=
    (partColor_eq_of_edge_other hlab hq_ne.symm).symm.trans h1d.2.1
  have hβ'_other : ∀ q : Σ x, compColorImage α x, q ≠ ⟨c₀, p₁⟩ → q ≠ ⟨c', p'⟩ →
      partColor α β'.1 q.1 q.2 = partColor α α₀.1 q.1 q.2 :=
    fun q hq1 hqp ↦ (partColor_eq_of_edge_other hlab hqp).symm.trans (h1d.2.2.2.2 q hq1)
  let d' := partColor α β'.1 c' p'
  have hc'_unused_or : (∀ a : compColorImage α c', partColor α α₀.1 c' a ≠ d') ∨
      (c' = c₀ ∧ d' = c₁) := by
    by_cases hcc₀ : c' = c₀
    · subst hcc₀
      by_cases hd1 : d' = c₁
      · exact Or.inr ⟨rfl, hd1⟩
      · left
        intro a ha
        by_cases hap' : a = p'
        · subst hap'
          have hne := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab).2.2.2.1
          exact hne ((h1d.2.2.2.2 ⟨c', a⟩ hq_ne).trans ha)
        · by_cases hap1 : a = p₁
          · subst hap1; exact hd1 (ha.symm.trans hα₀_1)
          · have hba := hβ'_other ⟨c', a⟩ (sigma_mk_ne_of_ne hap1) (sigma_mk_ne_of_ne hap')
            exact hap' (partColor_injective α β' c' (hba.trans ha))
    · left
      intro a ha
      by_cases hap' : a = p'
      · subst hap'
        have hne := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab).2.2.2.1
        exact hne ((h1d.2.2.2.2 ⟨c', a⟩ hq_ne).trans ha)
      · have hq1 : (⟨c', a⟩ : Σ x, compColorImage α x) ≠ ⟨c₀, p₁⟩ :=
          fun h ↦ hcc₀ (Sigma.ext_iff.mp h).1
        exact hap' (partColor_injective α β' c'
          ((hβ'_other ⟨c', a⟩ hq1 (sigma_mk_ne_of_ne hap')).trans ha))
  rcases hc'_unused_or with hunused | ⟨hc'0, hd1⟩
  · obtain ⟨ζ, hζ_lab, hζ_p', hζ_other⟩ := update_partColor_in_linkOrbit α₀ c' p' hunused
    have hζ_β' : (linkGraph α).Adj ζ β' := by
      have hne_p1 : partColor α ζ.1 c₀ p₁ ≠ partColor α β'.1 c₀ p₁ := by
        have hζ1 : partColor α ζ.1 c₀ p₁ = c₁ :=
          (hζ_other ⟨c₀, p₁⟩ hq_ne.symm).trans hα₀_1
        rw [hζ1, hβ'_p1]
        exact h1d.2.2.2.1.symm
      refine linkGraph_adj.mpr ⟨⟨c₀, p₁⟩, hne_p1, fun q hq ↦ ?_⟩
      by_contra hnq1
      by_cases hqp' : q = ⟨c', p'⟩
      · subst hqp'; exact hq hζ_p'
      · exact hq ((hζ_other q hqp').trans (hβ'_other q hnq1 hqp').symm)
    have hζ_eq := huniq ζ ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hζ_lab).1 hζ_β'
    have hd1 : partColor α ζ.1 c' p' = partColor α α₁.1 c' p' := by rw [hζ_eq]
    have hne := ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp hlab).2.2.2.1
    exact False.elim (hne (hd1.symm.trans hζ_p'))
  · subst hc'0
    by_cases hp'2 : p' = p₂
    · subst hp'2
      exact Or.inl ⟨hβ'_p1, hd1, hβ'_other⟩
    · right
      have hp'1 : p' ≠ p₁ := fun h ↦ hq_ne (congrArg (Sigma.mk c') h)
      have hβ'_2 : partColor α β'.1 c' p₂ = c₂ :=
        (hβ'_other ⟨c', p₂⟩ (sigma_mk_ne_of_ne hp.symm)
          (sigma_mk_ne_of_ne (Ne.symm hp'2))).trans hα₀_2
      exact ⟨p', hp'1, hp'2, hβ'_p1, hβ'_2, hd1, hβ'_other⟩

/-- Sharp uniqueness part of Lemma `lem:length-4-path`: any triple `(β', γ', δ')` satisfying
`IsClosedNeighborhoodAvoidingLength4Path (linkGraph α) α₀ α₁ α₂ β' γ' δ'` carries the exact
four edge labels from `lem:length-4-path` and equals the canonical triple `(β, γ, δ)`. -/
theorem unique_length4Path {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {α : G.Coloring (Fin k)} {α₀ α₁ α₂ β' γ' δ' : linkOrbit α}
    {c₀ : G.ConnectedComponent} {p₁ p₂ : compColorImage α c₀} {c₁ c₂ c₃ : Fin k}
    (hp : p₁ ≠ p₂)
    (h₁ : HasLLGEdgeLabel α α₁ α₀ c₀ p₁ c₃ c₁)
    (h₂ : HasLLGEdgeLabel α α₀ α₂ c₀ p₂ c₂ c₃)
    (hpath : IsClosedNeighborhoodAvoidingLength4Path (linkGraph α) α₀ α₁ α₂ β' γ' δ') :
    HasLLGEdgeLabel α α₁ β' c₀ p₂ c₂ c₁ ∧
      HasLLGEdgeLabel α β' γ' c₀ p₁ c₃ c₂ ∧
      HasLLGEdgeLabel α γ' δ' c₀ p₂ c₁ c₃ ∧
      HasLLGEdgeLabel α δ' α₂ c₀ p₁ c₂ c₁ ∧
      (∀ β₀ γ₀ δ₀ : linkOrbit α,
        IsClosedNeighborhoodAvoidingLength4Path (linkGraph α) α₀ α₁ α₂ β₀ γ₀ δ₀ →
          (β', γ', δ') = (β₀, γ₀, δ₀)) := by
  have h1d := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h₁
  have h2d := (hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp h₂
  have hα₀_1 : partColor α α₀.1 c₀ p₁ = c₁ := h1d.2.2.1
  have hα₀_2 : partColor α α₀.1 c₀ p₂ = c₂ := h2d.2.1
  have hα₁_1 : partColor α α₁.1 c₀ p₁ = c₃ := h1d.2.1
  have hα₁_2 : partColor α α₁.1 c₀ p₂ = c₂ :=
    (h1d.2.2.2.2 ⟨c₀, p₂⟩ (sigma_mk_ne_of_ne hp.symm)).trans hα₀_2
  have hα₂_1 : partColor α α₂.1 c₀ p₁ = c₁ :=
    (h2d.2.2.2.2 ⟨c₀, p₁⟩ (sigma_mk_ne_of_ne hp)).symm.trans hα₀_1
  have hα₂_2 : partColor α α₂.1 c₀ p₂ = c₃ := h2d.2.2.1
  have hc₁₃ : c₁ ≠ c₃ := h1d.2.2.2.1.symm
  have hc₂₃ : c₂ ≠ c₃ := h2d.2.2.2.1
  have hc₁₂ : c₁ ≠ c₂ := fun h ↦ hp (partColor_injective α α₀ c₀ (hα₀_1.trans (h.trans hα₀_2.symm)))
  have not_dist2 : ∀ {x y : linkOrbit α} {q₁ q₂ q₃ : Σ c, compColorImage α c},
      q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
      partColor α x.1 q₁.1 q₁.2 ≠ partColor α y.1 q₁.1 q₁.2 →
      partColor α x.1 q₂.1 q₂.2 ≠ partColor α y.1 q₂.1 q₂.2 →
      partColor α x.1 q₃.1 q₃.2 ≠ partColor α y.1 q₃.1 q₃.2 →
      ¬ ∃ z : linkOrbit α, (linkGraph α).Adj x z ∧ (linkGraph α).Adj z y := by
    intro x y q₁ q₂ q₃ h12 h13 h23 d₁ d₂ d₃ ⟨z, hxz, hzy⟩
    obtain ⟨cxz, pxz, lxz⟩ := hasLLGEdgeLabel_exists_of_adj hxz
    obtain ⟨czy, pzy, lzy⟩ := hasLLGEdgeLabel_exists_of_adj hzy
    have hmem : ∀ q : Σ c, compColorImage α c,
        partColor α x.1 q.1 q.2 ≠ partColor α y.1 q.1 q.2 →
        q = ⟨cxz, pxz⟩ ∨ q = ⟨czy, pzy⟩ := fun q dq ↦ by
      by_contra hnot
      push Not at hnot
      exact dq ((partColor_eq_of_edge_other lxz hnot.1).trans
        (partColor_eq_of_edge_other lzy hnot.2))
    rcases hmem q₁ d₁ with rfl | rfl <;> rcases hmem q₂ d₂ with h2a | h2b <;>
        rcases hmem q₃ d₃ with h3a | h3b
    · exact h12 h2a.symm
    · exact h12 h2a.symm
    · exact h13 h3a.symm
    · exact h23 (h2b.trans h3b.symm)
    · exact h23 (h2a.trans h3a.symm)
    · exact h13 h3b.symm
    · exact h12 h2b.symm
    · exact h12 h2b.symm
  have hcore : ∀ (β'' γ'' δ'' : linkOrbit α),
      IsClosedNeighborhoodAvoidingLength4Path (linkGraph α) α₀ α₁ α₂ β'' γ'' δ'' →
      HasLLGEdgeLabel α α₁ β'' c₀ p₂ c₂ c₁ ∧
      HasLLGEdgeLabel α β'' γ'' c₀ p₁ c₃ c₂ ∧
      HasLLGEdgeLabel α γ'' δ'' c₀ p₂ c₁ c₃ ∧
      HasLLGEdgeLabel α δ'' α₂ c₀ p₁ c₂ c₁ := by
    intro β'' γ'' δ'' hp''
    rcases hp'' with ⟨hadj1, hadj2, hadj3, hadj4, hβ0, hβn, _, _, hδ0, hδn, hβu, hδu⟩
    have hB := avoiding_neighbor_from_arm hp h₁ hadj1 hβ0 hβn hβu hα₀_2
    have hD := avoiding_neighbor_from_arm hp.symm (hasLLGEdgeLabel_symm h₂)
      hadj4.symm hδ0 hδn hδu hα₀_1
    have hsp12 := sigma_mk_ne_of_ne hp
    rcases hB with ⟨hB1, hB2, hBother⟩ | ⟨p', hp'1, hp'2, hB1, hB2, hBp', hBother⟩
    · rcases hD with ⟨hD2, hD1, hDother⟩ | ⟨p'', hp''2, hp''1, hD2, hD1, hDp'', hDother⟩
      · obtain ⟨hG1, hG2, hGother⟩ := unique_common_neighbor_of_two_diff_parts hp hB1 hB2
          hD1 hD2 hc₂₃.symm hc₁₃ rfl
          (fun q h1' h2' ↦ (hBother q h1' h2').trans (hDother q h2' h1').symm)
          γ'' hadj2 hadj3
        refine ⟨hasLLGEdgeLabel_of_partColor hα₁_2 hB2 hc₁₂.symm fun q hq2 ↦ ?_,
          hasLLGEdgeLabel_of_partColor hB1 hG1 hc₂₃.symm fun q hq1 ↦ ?_,
          hasLLGEdgeLabel_of_partColor hG2 hD2 hc₁₃ fun q hq2 ↦ ?_,
          hasLLGEdgeLabel_of_partColor hD1 hα₂_1 hc₁₂.symm fun q hq1 ↦ ?_⟩
        · by_cases hq1 : q = ⟨c₀, p₁⟩
          · subst hq1; exact hα₁_1.trans hB1.symm
          · exact (h1d.2.2.2.2 q hq1).trans (hBother q hq1 hq2).symm
        · by_cases hq2 : q = ⟨c₀, p₂⟩
          · subst hq2; exact hB2.trans hG2.symm
          · exact (hGother q hq1 hq2).symm
        · by_cases hq1 : q = ⟨c₀, p₁⟩
          · subst hq1; exact hG1.trans hD1.symm
          · exact (hGother q hq1 hq2).trans ((hBother q hq1 hq2).trans (hDother q hq2 hq1).symm)
        · by_cases hq2 : q = ⟨c₀, p₂⟩
          · subst hq2; exact hD2.trans hα₂_2.symm
          · exact (hDother q hq2 hq1).trans (h2d.2.2.2.2 q hq2)
      · exfalso
        have hsp''1 := sigma_mk_ne_of_ne hp''1.symm
        have hsp''2 := sigma_mk_ne_of_ne hp''2.symm
        have hBp'' := hBother ⟨c₀, p''⟩ hsp''1.symm hsp''2.symm
        have hd3 : partColor α β''.1 c₀ p'' ≠ partColor α δ''.1 c₀ p'' := by
          rw [hBp'', hDp'']
          exact fun h ↦ hp''2 (partColor_injective α α₀ c₀ (h.trans hα₀_2.symm))
        exact not_dist2 hsp12 hsp''1 hsp''2
          (by rw [hB1, hD1]; exact hc₁₃.symm)
          (by rw [hB2, hD2]; exact hc₁₃) hd3 ⟨γ'', hadj2, hadj3⟩
    · exfalso
      have hsp'1 := sigma_mk_ne_of_ne hp'1.symm
      have hsp'2 := sigma_mk_ne_of_ne hp'2.symm
      rcases hD with ⟨hD2, hD1, hDother⟩ | ⟨p'', hp''2, hp''1, hD2, hD1, hDp'', hDother⟩
      · have hDp' := hDother ⟨c₀, p'⟩ hsp'2.symm hsp'1.symm
        have hd3 : partColor α β''.1 c₀ p' ≠ partColor α δ''.1 c₀ p' := by
          rw [hBp', hDp']
          exact fun h ↦ hp'1 (partColor_injective α α₀ c₀ (hα₀_1.trans h)).symm
        exact not_dist2 hsp12 hsp'1 hsp'2
          (by rw [hB1, hD1]; exact hc₂₃.symm)
          (by rw [hB2, hD2]; exact hc₂₃) hd3 ⟨γ'', hadj2, hadj3⟩
      · by_cases hp'p'' : p' = p''
        · subst hp'p''
          exact not_dist2 hsp12 hsp'1 hsp'2
            (by rw [hB1, hD1]; exact hc₁₃.symm)
            (by rw [hB2, hD2]; exact hc₂₃)
            (by rw [hBp', hDp'']; exact hc₁₂) ⟨γ'', hadj2, hadj3⟩
        · have hsp''1 := sigma_mk_ne_of_ne hp''1.symm
          have hsp''2 := sigma_mk_ne_of_ne hp''2.symm
          have hBp'' := hBother ⟨c₀, p''⟩ hsp''1.symm (sigma_mk_ne_of_ne (Ne.symm hp'p''))
          have hd3 : partColor α β''.1 c₀ p'' ≠ partColor α δ''.1 c₀ p'' := by
            rw [hBp'', hDp'']
            exact fun h ↦ hp''2 (partColor_injective α α₀ c₀ (h.trans hα₀_2.symm))
          exact not_dist2 hsp12 hsp''1 hsp''2
            (by rw [hB1, hD1]; exact hc₁₃.symm)
            (by rw [hB2, hD2]; exact hc₂₃) hd3 ⟨γ'', hadj2, hadj3⟩
  obtain ⟨l1, l2, l3, l4⟩ := hcore β' γ' δ' hpath
  refine ⟨l1, l2, l3, l4, fun β₀ γ₀ δ₀ hpath0 ↦ ?_⟩
  obtain ⟨m1, m2, m3, m4⟩ := hcore β₀ γ₀ δ₀ hpath0
  have hβeq : β' = β₀ := linkOrbit_ext_one
    (((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp l1).2.2.1.trans
      ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp m1).2.2.1.symm)
    fun q hq ↦ (partColor_eq_of_edge_other l1 hq).symm.trans (partColor_eq_of_edge_other m1 hq)
  have hγeq : γ' = γ₀ := linkOrbit_ext_one
    (((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp l2).2.2.1.trans
      ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp m2).2.2.1.symm)
    fun q hq ↦ (partColor_eq_of_edge_other l2 hq).symm.trans
      ((congrArg (fun x : linkOrbit α ↦ partColor α x.1 q.1 q.2) hβeq).trans
        (partColor_eq_of_edge_other m2 hq))
  have hδeq : δ' = δ₀ := linkOrbit_ext_one
    (((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp l4).2.1.trans
      ((hasLLGEdgeLabel_def _ _ _ _ _ _ _).mp m4).2.1.symm)
    fun q hq ↦ (partColor_eq_of_edge_other l4 hq).trans (partColor_eq_of_edge_other m4 hq).symm
  exact Prod.ext hβeq (Prod.ext hγeq hδeq)

end Length4Path

end Papers.arxiv_2504_20978
