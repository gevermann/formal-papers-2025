module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, "Automorphisms and
   quotients of 2-colored quasi best match graphs", arXiv:2502.18944 (v1),
   https://arxiv.org/abs/2502.18944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18944.GammaQuotients

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic.FinCases

/-!
# General Automorphism Properties and Quotient Injectivity Boundaries

This module formalizes the general digraph-automorphism facts in Section 2.2 and the injectivity
boundaries on `Aut_I(D) / Γ` in Sections 1 and 2.2 of Annachiara Korchmaros, "Automorphisms and
quotients of 2-colored quasi best match graphs" (`arXiv:2502.18944v1`), placed in
`namespace Papers.arxiv_2502_18944`:

1. **Connected components, degrees on orbits, and underlying graphs (`connectedComponentsAutHom`,
   `orbit_outNeighborSet_ncard_eq`, `orbit_inNeighborSet_ncard_eq`, `autToUnderlyingAutHom`)**:
   embedding the product of component automorphism groups into `Aut(D)`, degree invariance on
   `H`-orbits with a bipartite non-converse witness, and the proper inclusion `Aut(D) ↪ Aut(G)`
   into automorphisms of the underlying undirected graph.
2. **Connected bipartite color-preserving dichotomy (`L148`,
   `aut_colorPreserving_or_colorSwitching_of_connected`,
   `colorPreservingAut_normal_and_index_of_connected`)**: every automorphism of a connected
   bipartite digraph is either color-preserving or color-switching, so `Aut_I(D) ⊴ Aut(D)` of
   index `1` or `2`; witnessed on `0 ↔ 1 ⊔ 2 ↔ 3` to fail without connectedness.
3. **Injectivity boundary on `Aut_I(D) / Γ` (`exists_k22_normal_no_inj_to_colorPreservingAut`,
   `exists_k33_normal_no_inj_to_aut`)**: on `K_{2,2}` and `K_{3,3}` with normal subgroups of
   `Aut_I(D)`, `Aut_I(D) / Γ` acts via `orbitQuotientActHom` but does not embed into
   `Aut_I(D / Γ)` or `Aut(D / Γ)`.

## Main declarations

- `Papers.arxiv_2502_18944.connectedComponentSet`,
  `Papers.arxiv_2502_18944.connectedComponentsAutHom`,
  `Papers.arxiv_2502_18944.injective_connectedComponentsAutHom`
- `Papers.arxiv_2502_18944.orbit_outNeighborSet_ncard_eq`,
  `Papers.arxiv_2502_18944.orbit_inNeighborSet_ncard_eq`,
  `Papers.arxiv_2502_18944.exists_bipartite_same_degree_not_orbit`
- `Papers.arxiv_2502_18944.autToUnderlyingAutHom`,
  `Papers.arxiv_2502_18944.injective_autToUnderlyingAutHom`,
  `Papers.arxiv_2502_18944.exists_not_surjective_autToUnderlyingAutHom`
- `Papers.arxiv_2502_18944.aut_colorPreserving_or_colorSwitching_of_connected`,
  `Papers.arxiv_2502_18944.colorPreservingAut_normal_and_index_of_connected`,
  `Papers.arxiv_2502_18944.disconnectedMatchingFinFour`,
  `Papers.arxiv_2502_18944.exists_disconnected_twoQBMG_index_two_lt`
- `Papers.arxiv_2502_18944.exists_k22_normal_no_inj_to_colorPreservingAut`,
  `Papers.arxiv_2502_18944.exists_k33_normal_no_inj_to_aut`

## Source correspondence (`main_arxiv.tex`)

- `L107-108`, `L155`: `exists_k22_normal_no_inj_to_colorPreservingAut`,
  `exists_k33_normal_no_inj_to_aut`.
- `L146`: `connectedComponentsAutHom`, `injective_connectedComponentsAutHom`.
- `L148`: `aut_colorPreserving_or_colorSwitching_of_connected`,
  `colorPreservingAut_normal_and_index_of_connected`, `disconnectedMatchingFinFour`,
  `exists_disconnected_twoQBMG_index_two_lt`.
- `L150`: `orbit_outNeighborSet_ncard_eq`, `orbit_inNeighborSet_ncard_eq`,
  `exists_bipartite_same_degree_not_orbit`.
- `L159`: `autToUnderlyingAutHom`, `injective_autToUnderlyingAutHom`,
  `exists_not_surjective_autToUnderlyingAutHom`.

## Formalization Notes

- Sections 1 & 2.2 (`L107-108`, `L155`, `arXiv:2502.18944v1`): for a normal subgroup `Γ ⊴ Aut_I(D)`,
  `Aut_I(D) / Γ` maps into `Aut_I(D / Γ)` via `orbitQuotientActHom`, but this homomorphism need
  not be injective, so `Aut_I(D) / Γ` need not embed into `Aut_I(D / Γ)` (witnessed on `K_{2,2}`)
  or even `Aut(D / Γ)` (witnessed on `K_{3,3}`).
-/

@[expose] public section

namespace Papers.arxiv_2502_18944

open Digraph Function

/-! ### 1. Connected Components, Orbit Degrees, and Underlying Graph Automorphisms -/

section DigraphAutomorphisms
variable {V : Type*}

/-- Vertex set of a weakly connected component `c` of `D.toSimpleGraphInclusive`. -/
def connectedComponentSet (D : Digraph V) (c : D.toSimpleGraphInclusive.ConnectedComponent) :
    Set V :=
  {v | D.toSimpleGraphInclusive.connectedComponentMk v = c}

lemma connectedComponentSet_def (D : Digraph V) (c : D.toSimpleGraphInclusive.ConnectedComponent) :
    connectedComponentSet D c = {v | D.toSimpleGraphInclusive.connectedComponentMk v = c} := rfl

@[simp, grind =] theorem mem_connectedComponentSet_iff {D : Digraph V}
    {c : D.toSimpleGraphInclusive.ConnectedComponent} {v : V} :
    v ∈ connectedComponentSet D c ↔ D.toSimpleGraphInclusive.connectedComponentMk v = c := .rfl

lemma pairwise_disjoint_connectedComponentSet (D : Digraph V) :
    Pairwise (Disjoint on connectedComponentSet D) := fun _ _ hne ↦
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

lemma iUnion_connectedComponentSet (D : Digraph V) :
    (⋃ c, connectedComponentSet D c) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun v ↦
    Set.mem_iUnion.mpr ⟨D.toSimpleGraphInclusive.connectedComponentMk v, rfl⟩

lemma no_adj_between_connectedComponents (D : Digraph V) :
    ∀ ⦃c₁ c₂ : D.toSimpleGraphInclusive.ConnectedComponent⦄, c₁ ≠ c₂ →
      ∀ ⦃u v : V⦄, u ∈ connectedComponentSet D c₁ → v ∈ connectedComponentSet D c₂ →
      ¬ D.Adj u v := by
  intro c₁ c₂ hne u v hu hv huv
  rcases eq_or_ne u v with rfl | huv_ne
  · exact hne (hu.symm.trans hv)
  · have hadj : D.toSimpleGraphInclusive.Adj u v := ⟨huv_ne, .inl huv⟩
    exact hne (hu.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hv))

/-- Gluing componentwise automorphisms across the weakly connected components of `D` embeds
`Π c, Aut(D[c])` injectively into `Aut(D)` (`L146`). -/
noncomputable def connectedComponentsAutHom (D : Digraph V) :
    ((c : D.toSimpleGraphInclusive.ConnectedComponent) →
      (D.induce (connectedComponentSet D c)).Iso (D.induce (connectedComponentSet D c))) →*
      D.Iso D :=
  D.disjointUnionAutHom (connectedComponentSet D) (pairwise_disjoint_connectedComponentSet D)
    (iUnion_connectedComponentSet D) (no_adj_between_connectedComponents D)

theorem injective_connectedComponentsAutHom (D : Digraph V) :
    Injective (connectedComponentsAutHom D) :=
  D.injective_disjointUnionAutHom (connectedComponentSet D)
    (pairwise_disjoint_connectedComponentSet D) (iUnion_connectedComponentSet D)
    (no_adj_between_connectedComponents D)

/-- Vertices in the same `H`-orbit have equal out-neighborhood cardinalities (`L150`). -/
theorem orbit_outNeighborSet_ncard_eq {D : Digraph V} (H : Subgroup (D.Iso D)) {x y : V}
    (hy : y ∈ MulAction.orbit H x) :
    (D.outNeighborSet x).ncard = (D.outNeighborSet y).ncard := by
  rcases hy with ⟨h, rfl⟩
  dsimp only
  rw [Subgroup.smul_def, RelIso.smul_def, ← h.1.image_outNeighborSet x]
  exact (Set.ncard_image_of_injective _ h.1.injective).symm

/-- Vertices in the same `H`-orbit have equal in-neighborhood cardinalities (`L150`). -/
theorem orbit_inNeighborSet_ncard_eq {D : Digraph V} (H : Subgroup (D.Iso D)) {x y : V}
    (hy : y ∈ MulAction.orbit H x) :
    (D.inNeighborSet x).ncard = (D.inNeighborSet y).ncard := by
  rcases hy with ⟨h, rfl⟩
  dsimp only
  rw [Subgroup.smul_def, RelIso.smul_def, ← h.1.image_inNeighborSet x]
  exact (Set.ncard_image_of_injective _ h.1.injective).symm

/-- Equal out- and in-degrees do not imply lying in the same automorphism orbit, even for
bipartite digraphs (`L150`): witnessed on `0 ↔ 1` disjoint union `2 → 3 → 4 → 5 → 2`. -/
theorem exists_bipartite_same_degree_not_orbit :
    ∃ (D : Digraph (Fin 6)) (U W : Set (Fin 6)) (x y : Fin 6),
      D.IsBipartiteWith U W ∧ D.outDegree x = D.outDegree y ∧ D.inDegree x = D.inDegree y ∧
        y ∉ MulAction.orbit (⊤ : Subgroup (D.Iso D)) x := by
  let D : Digraph (Fin 6) := ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 2)⟩
  have hbip : D.IsBipartiteWith {0, 2, 4} {1, 3, 5} :=
    { disjoint := Set.disjoint_left.mpr fun v h1 h2 ↦ by fin_cases v <;> simp_all
      union_eq := by ext v; fin_cases v <;> simp
      mem_of_adj := fun u v hadj ↦ by
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ <;> simp }
  have hout0 : D.outDegree 0 = 1 := by
    rw [outDegree_eq_ncard]; convert Set.ncard_singleton (1 : Fin 6)
    ext w; fin_cases w <;> simp [D]
  have hout2 : D.outDegree 2 = 1 := by
    rw [outDegree_eq_ncard]; convert Set.ncard_singleton (3 : Fin 6)
    ext w; fin_cases w <;> simp [D]
  have hin0 : D.inDegree 0 = 1 := by
    rw [inDegree_eq_ncard]; convert Set.ncard_singleton (1 : Fin 6)
    ext u; fin_cases u <;> simp [D]
  have hin2 : D.inDegree 2 = 1 := by
    rw [inDegree_eq_ncard]; convert Set.ncard_singleton (5 : Fin 6)
    ext u; fin_cases u <;> simp [D]
  refine ⟨D, {0, 2, 4}, {1, 3, 5}, 0, 2, hbip, hout0.trans hout2.symm, hin0.trans hin2.symm, ?_⟩
  rintro ⟨⟨g, _⟩, hg⟩
  have hg0 : g 0 = 2 := hg
  have h2g : D.Adj 2 (g 1) := hg0 ▸ g.map_rel_iff.mpr (.inl ⟨rfl, rfl⟩)
  have hg2 : D.Adj (g 1) 2 := hg0 ▸ g.map_rel_iff.mpr (.inr (.inl ⟨rfl, rfl⟩))
  rcases h2g with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hg1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · rw [hg1] at hg2
    rcases hg2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact absurd h2 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)

/-- Every digraph automorphism induces an automorphism of its inclusive underlying simple graph
`D.toSimpleGraphInclusive`, embedding `Aut(D) ↪ Aut(G)` (`L159`). -/
def autToUnderlyingAutHom (D : Digraph V) :
    (D.Iso D) →* D.toSimpleGraphInclusive.Iso D.toSimpleGraphInclusive where
  toFun σ := ⟨σ.toEquiv, fun {_ _} ↦ σ.toSimpleGraphInclusive_adj_iff⟩
  map_one' := RelIso.ext fun _ ↦ rfl
  map_mul' _ _ := RelIso.ext fun _ ↦ rfl

theorem injective_autToUnderlyingAutHom (D : Digraph V) :
    Injective (autToUnderlyingAutHom D) := fun _ _ h ↦
  RelIso.ext fun v ↦ by simpa [autToUnderlyingAutHom] using RelIso.ext_iff.mp h v

/-- On `dirEdgeFinTwo` (`0 → 1`), `autToUnderlyingAutHom` is not surjective: `Aut(D)` is trivial
while `Aut(K₂)` swaps `0` and `1` (`L159`). -/
theorem exists_not_surjective_autToUnderlyingAutHom :
    ¬ Surjective (autToUnderlyingAutHom dirEdgeFinTwo) := by
  intro hsurj
  let sw : dirEdgeFinTwo.toSimpleGraphInclusive.Iso dirEdgeFinTwo.toSimpleGraphInclusive :=
    { toEquiv := Equiv.swap 0 1
      map_rel_iff' := fun {a b} ↦ by
        fin_cases a <;> fin_cases b <;>
          simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, dirEdgeFinTwo_adj] }
  obtain ⟨σ, hσ⟩ := hsurj sw
  have h01 : dirEdgeFinTwo.Adj (σ 0) (σ 1) := σ.map_rel_iff.mpr ⟨rfl, rfl⟩
  have hσ0 : σ 0 = 1 := by simpa [autToUnderlyingAutHom, sw] using RelIso.ext_iff.mp hσ 0
  exact absurd (hσ0 ▸ h01.1) (by decide)

/-- **Connected bipartite dichotomy (`L148`, `[MSM, Lemma 3.1]`)**: every automorphism of a
connected bipartite digraph `(D, U, W)` is either color-preserving (`∈ D.colorPreservingAut U`) or
color-switching (`IsColorSwitching σ U W`). -/
theorem aut_colorPreserving_or_colorSwitching_of_connected {D : Digraph V} {U W : Set V}
    (hbip : D.IsBipartiteWith U W) (hconn : D.toSimpleGraphInclusive.Connected) (σ : D.Iso D) :
    σ ∈ D.colorPreservingAut U ∨ IsColorSwitching σ U W :=
  D.colorPreserving_or_colorSwitching_of_connected hbip hconn σ

/-- **Connected bipartite index theorem (`L148`)**: when `(D, U, W)` is bipartite and connected,
`D.colorPreservingAut U` is normal in `D.Iso D` of index `1` or `2`, with index `2` precisely when
some automorphism switches colors. -/
theorem colorPreservingAut_normal_and_index_of_connected {D : Digraph V} {U W : Set V}
    (hbip : D.IsBipartiteWith U W) (hconn : D.toSimpleGraphInclusive.Connected) :
    (D.colorPreservingAut U).Normal ∧
    ((D.colorPreservingAut U).index = 1 ∨ (D.colorPreservingAut U).index = 2) ∧
    ((D.colorPreservingAut U).index = 2 ↔ ∃ σ : D.Iso D, IsColorSwitching σ U W) :=
  ⟨hbip.normal_colorPreservingAut hconn, hbip.index_colorPreservingAut_eq_one_or_two hconn,
    hbip.index_colorPreservingAut_eq_two_iff hconn⟩

/-- Disconnected 4-vertex bipartite 2-qBMG (`0 ↔ 1 ⊔ 2 ↔ 3`) with parts `{0, 2}` and `{1, 3}`,
witnessing the necessity of connectedness in `L148`. -/
def disconnectedMatchingFinFour : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)

private instance : DecidableRel disconnectedMatchingFinFour.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

/-- **Disconnected necessity witness (`L148`)**: `disconnectedMatchingFinFour` is a 2-qBMG with
parts `{0, 2}` and `{1, 3}` where connectedness fails, `|Aut(D)| = 8`, `|Aut_I(D)| = 2`,
`index(Aut_I(D)) = 4 > 2`, `Aut_I(D)` is not normal in `Aut(D)`, and `(0 1)` is neither
color-preserving nor color-switching. -/
theorem exists_disconnected_twoQBMG_index_two_lt :
    IsTwoQBMG disconnectedMatchingFinFour {0, 2} {1, 3} ∧
    ¬ disconnectedMatchingFinFour.toSimpleGraphInclusive.Connected ∧
    Nat.card (disconnectedMatchingFinFour.Iso disconnectedMatchingFinFour) = 8 ∧
    Nat.card (disconnectedMatchingFinFour.colorPreservingAut {0, 2}) = 2 ∧
    (disconnectedMatchingFinFour.colorPreservingAut {0, 2}).index = 4 ∧
    2 < (disconnectedMatchingFinFour.colorPreservingAut {0, 2}).index ∧
    ¬ (disconnectedMatchingFinFour.colorPreservingAut {0, 2}).Normal ∧
    ∃ σ : disconnectedMatchingFinFour.Iso disconnectedMatchingFinFour,
      σ ∉ disconnectedMatchingFinFour.colorPreservingAut {0, 2} ∧
      ¬ IsColorSwitching σ {0, 2} {1, 3} := by
  let D := disconnectedMatchingFinFour
  have hbip : D.IsBipartiteWith {0, 2} {1, 3} :=
    ⟨Set.disjoint_left.mpr fun v h1 h2 ↦ by fin_cases v <;> simp_all,
      by ext v; fin_cases v <;> simp, fun u v hadj ↦ by
        fin_cases u <;> fin_cases v <;> revert hadj <;> decide⟩
  have hD : IsTwoQBMG D {0, 2} {1, 3} := by
    refine ⟨hbip, hbip.isLoopless, ?_, ?_, hasN3_iff_adj.mpr ?_⟩
    · intro u v w t hut hvw htw
      revert u v w t hut hvw htw; decide
    · intro u v w t huv hvw hwt
      revert u v w t huv hvw hwt; decide
    · intro u v w huw hvw
      fin_cases u <;> fin_cases v <;> fin_cases w <;>
        first | exact absurd huw (by decide) | exact absurd hvw (by decide) |
          exact .inl (fun _ h ↦ h)
  have hnotconn : ¬ D.toSimpleGraphInclusive.Connected := by
    intro hc
    obtain ⟨w⟩ := hc.preconnected 0 2
    have hcomp : ∀ a b : Fin 4, D.toSimpleGraphInclusive.Walk a b →
        (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        intro hx
        refine ih ?_
        have hxy' : D.Adj x y ∨ D.Adj y x := hxy.2
        fin_cases x <;> fin_cases y <;> simp_all [D, disconnectedMatchingFinFour]
    rcases hcomp 0 2 w (.inl rfl) with h | h <;> exact absurd h (by decide)
  let mkIso (p : Equiv.Perm (Fin 4)) (hp : ∀ u v : Fin 4, D.Adj (p u) (p v) ↔ D.Adj u v) :
      D.Iso D :=
    { toEquiv := p, map_rel_iff' := fun {u v} ↦ hp u v }
  let sw01 : D.Iso D := mkIso (Equiv.swap 0 1) (by decide)
  let sw23 : D.Iso D := mkIso (Equiv.swap 2 3) (by decide)
  let swPair : D.Iso D := mkIso (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide)
  let autList : Fin 8 → D.Iso D
    | 0 => 1
    | 1 => sw01
    | 2 => sw23
    | 3 => sw01 * sw23
    | 4 => swPair
    | 5 => swPair * sw01
    | 6 => swPair * sw23
    | 7 => swPair * sw01 * sw23
  let pairNbr : Fin 4 → Fin 4 := ![1, 0, 3, 2]
  have hnbr : ∀ x y : Fin 4, D.Adj x y ↔ y = pairNbr x := by decide
  have hall_aut : ∀ σ : D.Iso D, ∃ i : Fin 8, autList i = σ := fun σ ↦ by
    have h1 : σ 1 = pairNbr (σ 0) := (hnbr _ _).mp (σ.map_rel_iff.mpr (by decide : D.Adj 0 1))
    have h3 : σ 3 = pairNbr (σ 2) := (hnbr _ _).mp (σ.map_rel_iff.mpr (by decide : D.Adj 2 3))
    have hne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have hnadj02 : ¬ D.Adj (σ 0) (σ 2) := fun h ↦ absurd (σ.map_rel_iff.mp h) (by decide)
    generalize ha : σ 0 = a at h1 hne02 hnadj02
    generalize hc : σ 2 = c at h3 hne02 hnadj02
    fin_cases a <;> fin_cases c
    · exact absurd rfl hne02
    · exact absurd (by decide : D.Adj 0 1) hnadj02
    · exact ⟨0, RelIso.ext fun x ↦ by
        fin_cases x <;> simp [autList, ha, hc, h1, h3, pairNbr]⟩
    · exact ⟨2, RelIso.ext fun x ↦ by
        fin_cases x <;> simp [autList, sw23, mkIso, ha, hc, h1, h3, pairNbr, Equiv.swap_apply_def]⟩
    · exact absurd (by decide : D.Adj 1 0) hnadj02
    · exact absurd rfl hne02
    · exact ⟨1, RelIso.ext fun x ↦ by
        fin_cases x <;> simp [autList, sw01, mkIso, ha, hc, h1, h3, pairNbr, Equiv.swap_apply_def]⟩
    · exact ⟨3, RelIso.ext fun x ↦ by
        fin_cases x <;>
          simp [autList, sw01, sw23, mkIso, ha, hc, h1, h3, pairNbr, Equiv.swap_apply_def]⟩
    · exact ⟨4, RelIso.ext fun x ↦ by
        fin_cases x <;>
          simp [autList, swPair, mkIso, ha, hc, h1, h3, pairNbr, Equiv.swap_apply_def]⟩
    · exact ⟨6, RelIso.ext fun x ↦ by
        fin_cases x <;>
          simp [autList, swPair, sw23, mkIso, ha, hc, h1, h3, pairNbr, Equiv.swap_apply_def]⟩
    · exact absurd rfl hne02
    · exact absurd (by decide : D.Adj 2 3) hnadj02
    · exact ⟨5, RelIso.ext fun x ↦ by
        fin_cases x <;>
          simp [autList, swPair, sw01, mkIso, ha, hc, h1, h3, pairNbr, Equiv.swap_apply_def]⟩
    · exact ⟨7, RelIso.ext fun x ↦ by
        fin_cases x <;>
          simp [autList, swPair, sw01, sw23, mkIso, ha, hc, h1, h3, pairNbr, Equiv.swap_apply_def]⟩
    · exact absurd (by decide : D.Adj 3 2) hnadj02
    · exact absurd rfl hne02
  have hinj_aut : Injective autList := fun i j hij ↦ by
    have hvals : ∀ k : Fin 8, (autList k 0, autList k 2) =
        ![(0, 2), (1, 2), (0, 3), (1, 3), (2, 0), (3, 0), (2, 1), (3, 1)] k := fun k ↦ by
      fin_cases k <;> simp [autList, sw01, sw23, swPair, mkIso, Equiv.swap_apply_def]
    have h0 := congrArg (fun f : D.Iso D ↦ (f 0, f 2)) hij
    rw [hvals i, hvals j] at h0
    revert i j h0; decide
  have hcard_aut : Nat.card (D.Iso D) = 8 := by
    rw [Nat.card_congr (Equiv.ofBijective autList ⟨hinj_aut, hall_aut⟩).symm,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  let swPairCP : D.colorPreservingAut {0, 2} := ⟨swPair, fun v ↦ by fin_cases v <;> decide⟩
  let cpList : Bool → D.colorPreservingAut {0, 2} := fun b ↦ if b then swPairCP else 1
  have hinj_cp : Injective cpList := fun a b hab ↦ by
    have h0 := congrArg (fun g : D.colorPreservingAut {0, 2} ↦ g.1 0) hab
    cases a <;> cases b <;>
      simp [cpList, swPairCP, swPair, mkIso, Equiv.swap_apply_def] at h0 ⊢
  have hsurj_cp : Surjective cpList := fun g ↦ by
    obtain ⟨i, hi⟩ := hall_aut g.1
    have h0 : g.1 0 = 0 ∨ g.1 0 = 2 := by simpa using (g.2 0).mpr (by simp)
    have h2 : g.1 2 = 0 ∨ g.1 2 = 2 := by simpa using (g.2 2).mpr (by simp)
    have ha0 : (autList i) 0 = 0 ∨ (autList i) 0 = 2 := by rw [hi]; exact h0
    have ha2 : (autList i) 2 = 0 ∨ (autList i) 2 = 2 := by rw [hi]; exact h2
    fin_cases i
    · exact ⟨false, Subtype.ext hi⟩
    · simp [autList, sw01, mkIso] at ha0
    · simp [autList, sw23, mkIso] at ha2
    · simp [autList, sw01, sw23, mkIso, Equiv.swap_apply_def] at ha0
    · exact ⟨true, Subtype.ext hi⟩
    · simp [autList, swPair, sw01, mkIso, Equiv.swap_apply_def] at ha0
    · simp [autList, swPair, sw23, mkIso, Equiv.swap_apply_def] at ha2
    · simp [autList, swPair, sw01, sw23, mkIso, Equiv.swap_apply_def] at ha0
  have hcard_cp : Nat.card (D.colorPreservingAut {0, 2}) = 2 := by
    rw [Nat.card_congr (Equiv.ofBijective cpList ⟨hinj_cp, hsurj_cp⟩).symm,
      Nat.card_eq_fintype_card, Fintype.card_bool]
  have hindex : (D.colorPreservingAut {0, 2}).index = 4 := by
    have hmul := Subgroup.index_mul_card (D.colorPreservingAut {0, 2})
    rw [hcard_cp, hcard_aut] at hmul
    omega
  have hnotnorm : ¬ (D.colorPreservingAut {0, 2}).Normal := by
    intro hn
    have hc := hn.conj_mem swPair swPairCP.2 sw01
    have h0 : (sw01 * swPair * sw01⁻¹) 0 ∈ ({0, 2} : Set (Fin 4)) := (hc 0).mpr (by simp)
    have hval : (sw01 * swPair * sw01⁻¹) 0 = 3 := by decide
    rw [hval] at h0; revert h0; decide
  have hnot_cp : sw01 ∉ D.colorPreservingAut {0, 2} := fun h ↦ by
    have h0 : sw01 0 ∈ ({0, 2} : Set (Fin 4)) := (h 0).mpr (by simp)
    have hval : sw01 0 = 1 := by decide
    rw [hval] at h0; revert h0; decide
  have hnot_sw : ¬ IsColorSwitching sw01 {0, 2} {1, 3} := fun h ↦ by
    have h2 : sw01 2 ∈ ({1, 3} : Set (Fin 4)) := (h 2).1 (by simp)
    have hval : sw01 2 = 2 := by decide
    rw [hval] at h2; revert h2; decide
  exact ⟨hD, hnotconn, hcard_aut, hcard_cp, hindex, by rw [hindex]; omega, hnotnorm,
    ⟨sw01, hnot_cp, hnot_sw⟩⟩

end DigraphAutomorphisms

/-! ### 2. Errata Disproofs for Injectivity of `Aut_I(D) / Γ` -/

section InjectivityCounterexamples

/-- On `K_{2,2}`, the diagonal order-2 subgroup `Γ` is normal in `Aut_I(K_{2,2})`, yet
`Aut_I(K_{2,2}) ⧸ Γ` has order `2` while `Aut_I(K_{2,2} / Γ)` is a subsingleton, so no injective
homomorphism `(Aut_I(D) ⧸ Γ) →* Aut_I(D / Γ)` exists (`L107`, `L155`). -/
theorem exists_k22_normal_no_inj_to_colorPreservingAut :
    ∃ (V : Type) (D : Digraph V) (U W : Set V) (Γ : Subgroup (D.Iso D)),
      Γ ≤ D.colorPreservingAut U ∧
      ∃ (_hNorm : (Γ.subgroupOf (D.colorPreservingAut U)).Normal),
        IsTwoQBMG D U W ∧
        ¬ ∃ f : (D.colorPreservingAut U ⧸ Γ.subgroupOf (D.colorPreservingAut U)) →*
            (D.orbitQuotient Γ).colorPreservingAut (D.orbitQuotientHom Γ '' U),
          Injective f := by
  let D := Digraph.completeBipartiteGraph (Fin 2) (Fin 2)
  let U : Set (Fin 2 ⊕ Fin 2) := Set.range Sum.inl
  let W : Set (Fin 2 ⊕ Fin 2) := Set.range Sum.inr
  let G := D.colorPreservingAut U
  let e := colorPreservingAutCompleteBipartiteEquiv (Fin 2) (Fin 2)
  let σ₀ : G := e.symm (Equiv.swap 0 1, Equiv.swap 0 1)
  let Γ : Subgroup (D.Iso D) := Subgroup.zpowers (σ₀ : D.Iso D)
  have hΓ : Γ ≤ G := Subgroup.zpowers_le.mpr σ₀.2
  have hσ₀_sq : (σ₀ : D.Iso D) ^ 2 = 1 := RelIso.ext fun x ↦ by
    rw [pow_two, RelIso.mul_apply]
    change ((colorPreservingAutCompleteBipartiteEquiv (Fin 2) (Fin 2)).symm
      (Equiv.swap 0 1, Equiv.swap 0 1)).1
        (((colorPreservingAutCompleteBipartiteEquiv (Fin 2) (Fin 2)).symm
          (Equiv.swap 0 1, Equiv.swap 0 1)).1 x) = x
    rcases x with u | u <;> simp
  have hmemΓ : ∀ g : D.Iso D, g ∈ Γ ↔ g = 1 ∨ g = σ₀ := fun g ↦ by
    rw [Subgroup.mem_zpowers_iff]; constructor
    · rintro ⟨k, rfl⟩
      rcases (show k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 by omega) with hk | hk
      · left; rw [hk, zpow_mul, zpow_ofNat, hσ₀_sq, one_zpow]
      · right; rw [hk, zpow_add, zpow_mul, zpow_ofNat, hσ₀_sq, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact ⟨0, zpow_zero _⟩
      · exact ⟨1, zpow_one _⟩
  have hperm2_comm : ∀ p q : Equiv.Perm (Fin 2), p * q = q * p := by
    have h2 : ∀ r : Equiv.Perm (Fin 2), r = 1 ∨ r = Equiv.swap 0 1 := fun r ↦ by
      by_cases h0 : r 0 = 0
      · left; ext x
        have h1 : r 1 = 1 := Fin.ext (by
          have hne : (r 1).val ≠ (r 0).val := fun hv ↦
            (by decide : (1 : Fin 2) ≠ 0) (r.injective (Fin.ext hv))
          have hl := (r 1).isLt; have h0v : (r 0).val = 0 := congrArg Fin.val h0; omega)
        fin_cases x <;> simp [h0, h1]
      · right; ext x
        have h01 : r 0 = 1 := Fin.ext (by
          have hv : (r 0).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
          have hl := (r 0).isLt; omega)
        have h10 : r 1 = 0 := Fin.ext (by
          have hne : (r 1).val ≠ (r 0).val := fun hv ↦
            (by decide : (1 : Fin 2) ≠ 0) (r.injective (Fin.ext hv))
          have hl := (r 1).isLt; have h0v : (r 0).val = 1 := congrArg Fin.val h01; omega)
        fin_cases x <;> simp [h01, h10]
    intro p q; rcases h2 p with rfl | rfl <;> rcases h2 q with rfl | rfl <;> rfl
  have hG_comm : ∀ a b : G, a * b = b * a := fun a b ↦ e.injective <| by
    rw [map_mul, map_mul]
    exact Prod.ext (hperm2_comm _ _) (hperm2_comm _ _)
  have hnorm : (Γ.subgroupOf G).Normal := ⟨fun x hx g ↦ by
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    have hconj : g * x * g⁻¹ = x := by rw [hG_comm g x, mul_inv_cancel_right]
    rw [hconj]; exact hx⟩
  have horb_U : ∀ u : Fin 2,
      (⟦Sum.inl u⟧ : MulAction.orbitRel.Quotient Γ (Fin 2 ⊕ Fin 2)) = ⟦Sum.inl 0⟧ := by
    intro u; fin_cases u
    · rfl
    · exact Quotient.sound ⟨⟨σ₀, Subgroup.mem_zpowers _⟩, rfl⟩
  have horb_W : ∀ w : Fin 2,
      (⟦Sum.inr w⟧ : MulAction.orbitRel.Quotient Γ (Fin 2 ⊕ Fin 2)) = ⟦Sum.inr 0⟧ := by
    intro w; fin_cases w
    · rfl
    · exact Quotient.sound ⟨⟨σ₀, Subgroup.mem_zpowers _⟩, rfl⟩
  have hsub : Subsingleton ((D.orbitQuotient Γ).colorPreservingAut
      (D.orbitQuotientHom Γ '' U)) := by
    refine ⟨fun α β ↦ Subtype.ext (RelIso.ext fun q ↦ Quotient.inductionOn' q fun v ↦ ?_)⟩
    have hpres : ∀ (γ : (D.orbitQuotient Γ).colorPreservingAut (D.orbitQuotientHom Γ '' U))
        (x : Fin 2 ⊕ Fin 2), γ.1 ⟦x⟧ = ⟦x⟧ := by
      intro γ x; rcases x with u | w
      · have hmem : γ.1 ⟦Sum.inl u⟧ ∈ D.orbitQuotientHom Γ '' U :=
          (γ.2 ⟦Sum.inl u⟧).mpr ⟨Sum.inl u, ⟨u, rfl⟩, rfl⟩
        rcases hmem with ⟨_, ⟨u', rfl⟩, hEq⟩
        change (⟦Sum.inl u'⟧ : MulAction.orbitRel.Quotient Γ (Fin 2 ⊕ Fin 2)) =
          γ.1 ⟦Sum.inl u⟧ at hEq
        exact hEq.symm.trans ((horb_U u').trans (horb_U u).symm)
      · have hbipQ := isBipartiteWith_orbitQuotient (isBipartiteWith_completeBipartiteGraph _ _) hΓ
        have hmem : γ.1 ⟦Sum.inr w⟧ ∈ D.orbitQuotientHom Γ '' W :=
          (hbipQ.mem_colorPreservingAut_iff_right.mp γ.2 ⟦Sum.inr w⟧).mpr
            ⟨Sum.inr w, ⟨w, rfl⟩, rfl⟩
        rcases hmem with ⟨_, ⟨w', rfl⟩, hEq⟩
        change (⟦Sum.inr w'⟧ : MulAction.orbitRel.Quotient Γ (Fin 2 ⊕ Fin 2)) =
          γ.1 ⟦Sum.inr w⟧ at hEq
        exact hEq.symm.trans ((horb_W w').trans (horb_W w).symm)
    exact (hpres α v).trans (hpres β v).symm
  refine ⟨Fin 2 ⊕ Fin 2, D, U, W, Γ, hΓ, hnorm, isTwoQBMG_completeBipartiteGraph _ _, ?_⟩
  rintro ⟨f, hf⟩
  let τ : G := e.symm (Equiv.swap 0 1, 1)
  have hτ_ne : (τ : G ⧸ Γ.subgroupOf G) ≠ 1 := by
    intro h1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, hmemΓ] at h1
    rcases h1 with h1 | hσ
    · have h0 := RelIso.ext_iff.mp h1 (Sum.inl 0)
      have hval : τ.1 =
          ((colorPreservingAutCompleteBipartiteEquiv (Fin 2) (Fin 2)).symm
            (Equiv.swap 0 1, 1)).1 := rfl
      rw [hval, colorPreservingAutCompleteBipartiteEquiv_symm_apply_inl] at h0; simp at h0
    · have h0 := RelIso.ext_iff.mp hσ (Sum.inr 0)
      have hval1 : τ.1 =
          ((colorPreservingAutCompleteBipartiteEquiv (Fin 2) (Fin 2)).symm
            (Equiv.swap 0 1, 1)).1 := rfl
      have hval2 : σ₀.1 =
          ((colorPreservingAutCompleteBipartiteEquiv (Fin 2) (Fin 2)).symm
            (Equiv.swap 0 1, Equiv.swap 0 1)).1 := rfl
      rw [hval1, hval2, colorPreservingAutCompleteBipartiteEquiv_symm_apply_inr,
        colorPreservingAutCompleteBipartiteEquiv_symm_apply_inr] at h0; simp at h0
  exact hτ_ne (hf ((Subsingleton.elim (f τ) (f 1)).trans rfl))

/-- On `K_{3,3}`, taking `Γ ≃* alternatingGroup (Fin 3) × alternatingGroup (Fin 3)` gives a
normal subgroup of `Aut_I(K_{3,3})` with `4 ≤ Nat.card (Aut_I / Γ)`, whereas `K_{3,3} / Γ` has
at most `2` vertices so `Nat.card (Aut(K_{3,3} / Γ)) ≤ 2`, forbidding any injective homomorphism
even into the full automorphism group `Aut(D / Γ)` (`L155`). -/
theorem exists_k33_normal_no_inj_to_aut :
    ∃ (V : Type) (D : Digraph V) (U W : Set V) (Γ : Subgroup (D.Iso D))
      (_ : Γ ≤ D.colorPreservingAut U) (_ : (Γ.subgroupOf (D.colorPreservingAut U)).Normal),
      IsTwoQBMG D U W ∧
        ¬ ∃ f : (D.colorPreservingAut U ⧸ Γ.subgroupOf (D.colorPreservingAut U)) →*
            ((D.orbitQuotient Γ).Iso (D.orbitQuotient Γ)), Injective f := by
  let D := Digraph.completeBipartiteGraph (Fin 3) (Fin 3)
  let U : Set (Fin 3 ⊕ Fin 3) := Set.range Sum.inl
  let W : Set (Fin 3 ⊕ Fin 3) := Set.range Sum.inr
  let G := D.colorPreservingAut U
  let e := colorPreservingAutCompleteBipartiteEquiv (Fin 3) (Fin 3)
  let A := (alternatingGroup (Fin 3)).prod (alternatingGroup (Fin 3))
  let Γ₀ : Subgroup G := A.comap e.toMonoidHom
  let Γ : Subgroup (D.Iso D) := Γ₀.map G.subtype
  have hΓ : Γ ≤ G := Subgroup.map_subtype_le Γ₀
  have hA_norm : A.Normal :=
    Subgroup.prod_normal (alternatingGroup (Fin 3)) (alternatingGroup (Fin 3))
  have hsub_eq : Γ.subgroupOf G = Γ₀ := by
    ext g; simp [Γ, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  have hnorm : (Γ.subgroupOf G).Normal := by
    rw [hsub_eq]; exact hA_norm.comap e.toMonoidHom
  let signHom : G →* ℤˣ × ℤˣ :=
    (Equiv.Perm.sign.prodMap Equiv.Perm.sign).comp e.toMonoidHom
  have hker : Γ.subgroupOf G ≤ signHom.ker := by
    intro g hg; rw [hsub_eq] at hg
    change (e g).1 ∈ alternatingGroup (Fin 3) ∧ (e g).2 ∈ alternatingGroup (Fin 3) at hg
    exact Prod.ext hg.1 hg.2
  let cosetLift : (G ⧸ Γ.subgroupOf G) →* ℤˣ × ℤˣ :=
    QuotientGroup.lift (Γ.subgroupOf G) signHom hker
  let s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let reps : Fin 4 → G := fun i ↦ match i with
    | 0 => 1 | 1 => e.symm (s1, 1) | 2 => e.symm (1, s1) | 3 => e.symm (s1, s1)
  have hsig_val (a : Fin 4) : signHom (reps a) = match a with
      | 0 => (1, 1) | 1 => (-1, 1) | 2 => (1, -1) | 3 => (-1, -1) := by
    fin_cases a
    · simp only [reps, signHom, map_one]; rfl
    · simp [reps, signHom, s1, MulEquiv.apply_symm_apply]
    · simp [reps, signHom, s1, MulEquiv.apply_symm_apply]
    · simp [reps, signHom, s1, MulEquiv.apply_symm_apply]
  have hinj_dom : Injective (fun i : Fin 4 ↦ (reps i : G ⧸ Γ.subgroupOf G)) := by
    intro a b hab
    have hsig : signHom (reps a) = signHom (reps b) := congrArg cosetLift hab
    rw [hsig_val a, hsig_val b] at hsig
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hsig (by decide)
  have : Finite (D.Iso D) := Finite.of_injective _ (Iso.injective_toPermHom D)
  have hcard_dom : 4 ≤ Nat.card (G ⧸ Γ.subgroupOf G) := by
    simpa using Nat.card_le_card_of_injective _ hinj_dom
  let c12 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let c02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
  have hs12_mem : c12 ∈ alternatingGroup (Fin 3) := by
    simp [c12, alternatingGroup, Equiv.Perm.sign_mul]
  have hs02_mem : c02 ∈ alternatingGroup (Fin 3) := by
    simp [c02, alternatingGroup, Equiv.Perm.sign_mul]
  have hs12_0 : c12 0 = 1 := by simp [c12, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have hs02_0 : c02 0 = 2 := by simp [c02, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have hcyc3 : ∀ x : Fin 3, ∃ cyc ∈ alternatingGroup (Fin 3), cyc 0 = x := fun x ↦ by
    fin_cases x
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · exact ⟨c12, hs12_mem, hs12_0⟩
    · exact ⟨c02, hs02_mem, hs02_0⟩
  have h_even_trans : ∀ u : Fin 3,
      (⟦Sum.inl u⟧ : MulAction.orbitRel.Quotient Γ (Fin 3 ⊕ Fin 3)) = ⟦Sum.inl 0⟧ := fun u ↦ by
    obtain ⟨cyc, hmem, hc0⟩ := hcyc3 u
    let g : G := e.symm (cyc, 1)
    have hgΓ : (g : D.Iso D) ∈ Γ :=
      ⟨g, Subgroup.mem_prod.mpr ⟨by simpa [g, e] using hmem, Subgroup.one_mem _⟩, rfl⟩
    refine Quotient.sound ⟨⟨g, hgΓ⟩, ?_⟩
    change g.1 (Sum.inl 0 : Fin 3 ⊕ Fin 3) = (Sum.inl u : Fin 3 ⊕ Fin 3)
    rw [show g.1 = ((colorPreservingAutCompleteBipartiteEquiv (Fin 3) (Fin 3)).symm (cyc, 1)).1
      from rfl, colorPreservingAutCompleteBipartiteEquiv_symm_apply_inl, hc0]
  have h_even_trans_W : ∀ w : Fin 3,
      (⟦Sum.inr w⟧ : MulAction.orbitRel.Quotient Γ (Fin 3 ⊕ Fin 3)) = ⟦Sum.inr 0⟧ := fun w ↦ by
    obtain ⟨cyc, hmem, hc0⟩ := hcyc3 w
    let g : G := e.symm (1, cyc)
    have hgΓ : (g : D.Iso D) ∈ Γ :=
      ⟨g, Subgroup.mem_prod.mpr ⟨Subgroup.one_mem _, by simpa [g, e] using hmem⟩, rfl⟩
    refine Quotient.sound ⟨⟨g, hgΓ⟩, ?_⟩
    change g.1 (Sum.inr 0 : Fin 3 ⊕ Fin 3) = (Sum.inr w : Fin 3 ⊕ Fin 3)
    rw [show g.1 = ((colorPreservingAutCompleteBipartiteEquiv (Fin 3) (Fin 3)).symm (1, cyc)).1
      from rfl, colorPreservingAutCompleteBipartiteEquiv_symm_apply_inr, hc0]
  have hquot_le : Nat.card (MulAction.orbitRel.Quotient Γ (Fin 3 ⊕ Fin 3)) ≤ 2 := by
    let p : Bool → MulAction.orbitRel.Quotient Γ (Fin 3 ⊕ Fin 3) :=
      fun b ↦ if b then ⟦Sum.inl 0⟧ else ⟦Sum.inr 0⟧
    have hsurj : Surjective p := by
      intro q; obtain ⟨v, rfl⟩ := Quotient.exists_rep q
      rcases v with u | w
      · exact ⟨true, (h_even_trans u).symm⟩
      · exact ⟨false, (h_even_trans_W w).symm⟩
    calc
      Nat.card (MulAction.orbitRel.Quotient Γ (Fin 3 ⊕ Fin 3)) ≤ Nat.card Bool :=
        Nat.card_le_card_of_surjective p hsurj
      _ = 2 := by simp
  have : Finite ((D.orbitQuotient Γ).Iso (D.orbitQuotient Γ)) :=
    Finite.of_injective _ (Iso.injective_toPermHom _)
  have haut_le : Nat.card ((D.orbitQuotient Γ).Iso (D.orbitQuotient Γ)) ≤ 2 := by
    calc
      Nat.card ((D.orbitQuotient Γ).Iso (D.orbitQuotient Γ))
          ≤ Nat.card (Equiv.Perm (MulAction.orbitRel.Quotient Γ (Fin 3 ⊕ Fin 3))) :=
        Nat.card_le_card_of_injective _ (Iso.injective_toPermHom _)
      _ = (Nat.card (MulAction.orbitRel.Quotient Γ (Fin 3 ⊕ Fin 3))).factorial := Nat.card_perm
      _ ≤ 2 := by simpa using Nat.factorial_le hquot_le
  refine ⟨Fin 3 ⊕ Fin 3, D, U, W, Γ, hΓ, hnorm, isTwoQBMG_completeBipartiteGraph _ _, ?_⟩
  rintro ⟨f, hf⟩
  have hle := Nat.card_le_card_of_injective f hf
  dsimp only [G] at hcard_dom
  omega

end InjectivityCounterexamples

end Papers.arxiv_2502_18944
