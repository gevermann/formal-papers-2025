module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Lawqueen Kanesh, Madhumita
   Kundu, Daniel Lokshtanov, Saket Saurabh, "A Quadratic Vertex Kernel and a Subexponential
   Algorithm for Subset-FAST", arXiv:2503.07208 (v1), https://arxiv.org/abs/2503.07208v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.TournamentInversion
public import PaperLib.Combinatorics.Hall.BipartiteMatching
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2503_07208.SafePartition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part II): Auxiliary Bipartite Graph, Safe-Partition Construction, and `4k` Bound

This module formalizes the second half of Section 4.2 (*Linear Upper Bound on the Number of
Terminals*, `main.tex:831-925`) of Jana, Kanesh, Kundu, Lokshtanov, and Saurabh
(`arXiv:2503.07208v1`) under standard Lean axioms:

1. **Auxiliary bipartite graph `H = (X ⊎ Y, E)` and Observation 19** (`main.tex:835-854`):
   `auxBipartiteH`, `auxLeftX`, `auxRightY`, `isBipartiteWith_auxBipartiteH`,
   `isBipartite_auxBipartiteH`, and `obs_isolated`.
2. **Minimum vertex-cover matching property (Proposition 20) and matching-to-packing bound**
   (`main.tex:859-864`): `bipartite_min_vertexCover_match_into_sdiff`,
   `exists_isArcDisjointSPacking_of_cliqueUnion_auxBipartiteH`, and
   `matchingNumber_auxBipartiteH_le_of_yes`.
3. **Singleton-run ordered partition `P_σ`, `$S$-safe` Claim, repaired `obs:safe` / `lem:ter2`,
   and standalone Reduction Rule 6** (`main.tex:865-964`): `singletonRunPartition`,
   `isSafePartition_singletonRunPartition`, `obs_safe_of_yes`, `lem_ter2_of_yes`,
   `lem_ter2_repaired`, and `many_types_sound_of_isReducedRR1To5`.
4. **Paley `QR_11` and `paleyQR11.dijoin paleyQR11` counterexample**:
   `paleyQR11`, `paleyQR11_externalForwardArcs_lt_two_mul`, `paleyQR11_no_certified_partition`,
   and `qr11DijoinCounterexample`.

## Main declarations

- `Papers.arxiv_2503_07208.auxBipartiteH`, `Papers.arxiv_2503_07208.obs_isolated`,
  `Papers.arxiv_2503_07208.bipartite_min_vertexCover_match_into_sdiff`,
  `Papers.arxiv_2503_07208.matchingNumber_auxBipartiteH_le_of_yes`
- `Papers.arxiv_2503_07208.singletonRunPartition`,
  `Papers.arxiv_2503_07208.isSafePartition_singletonRunPartition`,
  `Papers.arxiv_2503_07208.obs_safe_of_packing_and_matching_le`,
  `Papers.arxiv_2503_07208.obs_safe_of_yes`, `Papers.arxiv_2503_07208.lem_ter2_of_yes`,
  `Papers.arxiv_2503_07208.lem_ter2_repaired`,
  `Papers.arxiv_2503_07208.many_types_sound_of_isReducedRR1To5`,
  `Papers.arxiv_2503_07208.not_isSubsetFASTRevYes_of_many_types_of_isReducedRR1To5`,
  `Papers.arxiv_2503_07208.qr11DijoinCounterexample`

## Source correspondence

- `main.tex` (`arXiv:2503.07208v1`, lines 831–964):
  `\label{obs:isolated}`, `$P_\sigma$` `$S$-safe` Claim (`main.tex:876-887`),
  `\label{redrule:many_types}`.

## Formalization Notes

In `arXiv:2503.07208v1`, the proof preceding Observation 22 (`\label{obs:safe}`, `main.tex:863,
894-896`) uses `|𝒞| ≤ k` and `ν(H) ≤ k` (which hold on Yes-instances and whenever the polynomial
conflict-packing and bipartite-matching checks do not reject), whereas Observation 22 states
inapplicability of RR1–RR4 and Lemma 24 (`\label{lem:ter2}`, `main.tex:919-921`) states
inapplicability of RR1–RR5 without that No-instance check. On the 22-vertex tournament
`paleyQR11.dijoin paleyQR11` with `S = Set.univ` and `k = 5` (`|S| = 22 > 20`), RR1–RR5 are all
inapplicable (`qr11DijoinCounterexample`). Both repaired forms — on Yes-instances
(`lem_ter2_of_yes`) and unconditionally once the conflict-packing/matching No-check is included
(`lem_ter2_repaired`) — are proved below.
-/

@[expose] public section

namespace Papers.arxiv_2503_07208

open Finset Function
open scoped SimpleGraph

/-! ### 1. Auxiliary Bipartite Graph `H = (X ⊎ Y, E)` and Observation 19 (`obs:isolated`) -/

section AuxBipartiteH
variable {V : Type*}

/-- Auxiliary bipartite graph `H = (X ⊎ Y, E)` (`main.tex:835-840`) on `(V × V) ⊕ V`, joining
`.inl e` (`e = (u, v) ∈ packingArcs T 𝒞`) to `.inr y` (`y ∈ S \ packingVerts 𝒞`) iff `{u, v, y}`
forms a directed cyclic triangle `u → v → y → u` in `T`. -/
def auxBipartiteH (T : Digraph V) (S : Set V) (𝒞 : Set (Set V)) : SimpleGraph ((V × V) ⊕ V) where
  Adj
    | .inl e, .inr y => e ∈ packingArcs T 𝒞 ∧ y ∈ S \ packingVerts 𝒞 ∧ T.Adj y e.1 ∧ T.Adj e.2 y
    | .inr y, .inl e => e ∈ packingArcs T 𝒞 ∧ y ∈ S \ packingVerts 𝒞 ∧ T.Adj y e.1 ∧ T.Adj e.2 y
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨by rintro (e₁ | y₁) (e₂ | y₂) h <;> exact h⟩
  loopless := ⟨by rintro (e | y) h <;> exact h⟩

@[simp, grind =] theorem auxBipartiteH_adj_inl_inr (T : Digraph V) (S : Set V) (𝒞 : Set (Set V))
    (e : V × V) (y : V) : (auxBipartiteH T S 𝒞).Adj (.inl e) (.inr y) ↔
      e ∈ packingArcs T 𝒞 ∧ y ∈ S \ packingVerts 𝒞 ∧ T.Adj y e.1 ∧ T.Adj e.2 y := .rfl

@[simp, grind =] theorem auxBipartiteH_adj_inr_inl (T : Digraph V) (S : Set V) (𝒞 : Set (Set V))
    (y : V) (e : V × V) : (auxBipartiteH T S 𝒞).Adj (.inr y) (.inl e) ↔
      e ∈ packingArcs T 𝒞 ∧ y ∈ S \ packingVerts 𝒞 ∧ T.Adj y e.1 ∧ T.Adj e.2 y := .rfl

@[simp, grind =] theorem auxBipartiteH_adj_inl_inl (T : Digraph V) (S : Set V) (𝒞 : Set (Set V))
    (e₁ e₂ : V × V) : (auxBipartiteH T S 𝒞).Adj (.inl e₁) (.inl e₂) ↔ False := .rfl

@[simp, grind =] theorem auxBipartiteH_adj_inr_inr (T : Digraph V) (S : Set V) (𝒞 : Set (Set V))
    (y₁ y₂ : V) : (auxBipartiteH T S 𝒞).Adj (.inr y₁) (.inr y₂) ↔ False := .rfl

/-- Left vertex part `X = Sum.inl '' packingArcs T 𝒞` of `auxBipartiteH` (`main.tex:837`). -/
def auxLeftX (T : Digraph V) (𝒞 : Set (Set V)) : Set ((V × V) ⊕ V) := Sum.inl '' packingArcs T 𝒞

/-- Right vertex part `Y = Sum.inr '' (S \ packingVerts 𝒞)` of `auxBipartiteH` (`main.tex:838`). -/
def auxRightY (S : Set V) (𝒞 : Set (Set V)) : Set ((V × V) ⊕ V) := Sum.inr '' (S \ packingVerts 𝒞)

/-- `auxBipartiteH T S 𝒞` is bipartite with parts `auxLeftX T 𝒞` and `auxRightY S 𝒞`. -/
theorem isBipartiteWith_auxBipartiteH (T : Digraph V) (S : Set V) (𝒞 : Set (Set V)) :
    (auxBipartiteH T S 𝒞).IsBipartiteWith (auxLeftX T 𝒞) (auxRightY S 𝒞) where
  disjoint := Set.disjoint_left.mpr <| by rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  mem_of_adj := by
    rintro (e | y) (e' | y') h
    exacts [False.elim h, .inl ⟨⟨e, h.1, rfl⟩, ⟨y', h.2.1, rfl⟩⟩,
      .inr ⟨⟨y, h.2.1, rfl⟩, ⟨e', h.1, rfl⟩⟩, False.elim h]

/-- `auxBipartiteH T S 𝒞` is a bipartite graph. -/
theorem isBipartite_auxBipartiteH (T : Digraph V) (S : Set V) (𝒞 : Set (Set V)) :
    (auxBipartiteH T S 𝒞).IsBipartite := by
  refine ⟨fun x ↦ match x with | .inl _ => 0 | .inr _ => 1, ?_⟩
  rintro (e₁ | y₁) (e₂ | y₂) h <;> simp at h ⊢

/-- **No Isolated Terminals in `auxBipartiteH`** (`\label{obs:isolated}`, `main.tex:846-854`):
under `EveryTerminalInTriangle T S`, no vertex `y ∈ S \ packingVerts 𝒞` is isolated in
`auxBipartiteH`. -/
theorem obs_isolated {T : Digraph V} (hT : T.IsOriented) {S : Set V} {𝒞 : Set (Set V)}
    (htri : EveryTerminalInTriangle T S) (h𝒞 : IsConflictSPacking T S 𝒞)
    {y : V} (hy : y ∈ S \ packingVerts 𝒞) :
    ∃ e ∈ packingArcs T 𝒞, (auxBipartiteH T S 𝒞).Adj (.inl e) (.inr y) := by
  obtain ⟨Δ, ⟨a, b, c, hab, hbc, hac, rfl, h1, h2, h3⟩, hyΔ⟩ := htri y hy.1
  have hex : ∃ u v : V, u ≠ v ∧ v ≠ y ∧ u ≠ y ∧ T.Adj u v ∧ T.Adj v y ∧ T.Adj y u := by
    rcases hyΔ with rfl | rfl | rfl
    exacts [⟨b, c, hbc, hac.symm, hab.symm, h2, h3, h1⟩,
      ⟨c, a, hac.symm, hab, hbc.symm, h3, h1, h2⟩, ⟨a, b, hab, hbc, hac, h1, h2, h3⟩]
  obtain ⟨u, v, huv, hvy, huy, huv_adj, hvy_adj, hyu_adj⟩ := hex
  have hS_tri : IsSTriangle T S {u, v, y} :=
    ⟨⟨u, v, y, huv, hvy, huy, rfl, huv_adj, hvy_adj, hyu_adj⟩, ⟨y, by simp, hy.1⟩⟩
  have hndisj := (isConflictSPacking_iff_forall_not_disjoint.mp h𝒞).2 {u, v, y} hS_tri
  rw [triangleArcs_eq_of_cyclic hT huv_adj hvy_adj hyu_adj, Set.not_disjoint_iff] at hndisj
  obtain ⟨e, rfl | rfl | he3, he_pack⟩ := hndisj
  exacts [⟨(u, v), he_pack, he_pack, hy, hyu_adj, hvy_adj⟩,
    (hy.2 (mem_packingVerts_of_mem_packingArcs he_pack).2).elim,
    (hy.2 (mem_packingVerts_of_mem_packingArcs (Set.mem_singleton_iff.mp he3 ▸ he_pack)).1).elim]

/-- Neighbor-set formulation of `\label{obs:isolated}`. -/
theorem obs_isolated_neighborSet_nonempty {T : Digraph V} (hT : T.IsOriented) {S : Set V}
    {𝒞 : Set (Set V)} (htri : EveryTerminalInTriangle T S) (h𝒞 : IsConflictSPacking T S 𝒞)
    {y : V} (hy : y ∈ S \ packingVerts 𝒞) :
    ((auxBipartiteH T S 𝒞).neighborSet (.inr y)).Nonempty :=
  let ⟨e, _, hadj⟩ := obs_isolated hT htri h𝒞 hy; ⟨.inl e, hadj.symm⟩

end AuxBipartiteH

/-! ### 2. Proposition 20 (`prop:vc`) and Matching-to-Packing Bound -/

section PropVCAndMatchingBound

/-- **Minimum Vertex-Cover Matching Property** (`\label{prop:vc}`, `main.tex:859-861`; Paul, Perez,
and Thomassé 2016, Lemma 2.1): in a bipartite graph `B` with finite parts `V₁, V₂` and minimum
vertex cover `M`, every subset `I ⊆ V₁ ∩ M` admits a `1`-to-`1` master map into `V₂ \ (V₂ ∩ M)`. -/
theorem bipartite_min_vertexCover_match_into_sdiff {W : Type*} [DecidableEq W]
    {B : SimpleGraph W} {V₁ V₂ M I : Finset W}
    (hbip : B.IsBipartiteWith (V₁ : Set W) (V₂ : Set W))
    (hcov : B.IsVertexCover (M : Set W))
    (hmin : ∀ M' : Finset W, B.IsVertexCover (M' : Set W) → #M ≤ #M')
    (hI : I ⊆ V₁ ∩ M) :
    ∃ m : W → W, B.IsOneToRMasterMap I (V₂ \ (V₂ ∩ M)) 1 m := by
  let R₂ : Finset W := V₂ \ (V₂ ∩ M)
  have hI_V₁ : I ⊆ V₁ := hI.trans Finset.inter_subset_left
  have hI_M : I ⊆ M := hI.trans Finset.inter_subset_right
  have hdisj_V : Disjoint V₁ V₂ := Finset.disjoint_coe.mp hbip.disjoint
  let B' : SimpleGraph W :=
    { Adj := fun x y ↦ B.Adj x y ∧ ((x ∈ I ∧ y ∈ R₂) ∨ (x ∈ R₂ ∧ y ∈ I))
      symm := ⟨fun _ _ ⟨h, hor⟩ ↦
        ⟨h.symm, hor.symm.imp (fun t ↦ ⟨t.2, t.1⟩) (fun t ↦ ⟨t.2, t.1⟩)⟩⟩
      loopless := ⟨fun x ⟨h, _⟩ ↦ B.loopless.irrefl x h⟩ }
  have hbip' : B'.IsBipartiteWith (I : Set W) (R₂ : Set W) :=
    ⟨hbip.disjoint.mono (Finset.coe_subset.mpr hI_V₁) (Finset.coe_subset.mpr Finset.sdiff_subset),
      fun {_ _} h ↦ h.2⟩
  have hhall : ∀ J ⊆ I, #J ≤ #(B'.neighborsIn R₂ J) := fun J hJI ↦ by
    let M' : Finset W := (M \ J) ∪ B'.neighborsIn R₂ J
    have hcov' : B.IsVertexCover (M' : Set W) := fun x y hxy ↦ by
      have hwlog : ∀ u v : W, B.Adj u v → u ∈ V₁ → v ∈ V₂ → u ∈ M' ∨ v ∈ M' :=
        fun u v huv hu₁ hv₂ ↦ by
          by_cases hvM : v ∈ M
          · exact .inr (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨hvM, fun hvJ ↦ Finset.disjoint_left.mp hdisj_V ((hJI.trans hI_V₁) hvJ) hv₂⟩)))
          · by_cases huJ : u ∈ J
            · have hvR₂ : v ∈ R₂ :=
                Finset.mem_sdiff.mpr ⟨hv₂, fun h ↦ hvM (Finset.mem_inter.mp h).2⟩
              exact .inr (Finset.mem_coe.mpr (Finset.mem_union_right _
                (SimpleGraph.mem_neighborsIn.mpr ⟨hvR₂, u, huJ, huv, .inl ⟨hJI huJ, hvR₂⟩⟩)))
            · exact .inl (Finset.mem_coe.mpr (Finset.mem_union_left _
                (Finset.mem_sdiff.mpr ⟨(hcov huv).resolve_right hvM, huJ⟩)))
      rcases hbip.mem_of_adj hxy with ⟨hx₁, hy₂⟩ | ⟨hx₂, hy₁⟩
      exacts [hwlog x y hxy hx₁ hy₂, (hwlog y x hxy.symm hy₁ hx₂).symm]
    have hle_min : #M ≤ #(M \ J ∪ B'.neighborsIn R₂ J) := hmin M' hcov'
    have hle_u := Finset.card_union_le (M \ J) (B'.neighborsIn R₂ J)
    have hsdiff := Finset.card_sdiff_add_card_eq_card (hJI.trans hI_M); omega
  obtain ⟨m, hm⟩ := hbip'.exists_isMatching_iff_exists_isOneToRMasterMap_one.mp
    (hbip'.exists_isMatching_iff_hall.mpr hhall)
  exact ⟨m, hm.mono_graph fun _ _ h ↦ h.1⟩

/-- Subgraph-matching companion to `\label{prop:vc}`. -/
theorem bipartite_min_vertexCover_exists_isMatching_into_sdiff {W : Type*} [DecidableEq W]
    {B : SimpleGraph W} {V₁ V₂ M I : Finset W}
    (hbip : B.IsBipartiteWith (V₁ : Set W) (V₂ : Set W))
    (hcov : B.IsVertexCover (M : Set W))
    (hmin : ∀ M' : Finset W, B.IsVertexCover (M' : Set W) → #M ≤ #M')
    (hI : I ⊆ V₁ ∩ M) :
    ∃ N : B.Subgraph, N.IsMatching ∧ (I : Set W) ⊆ N.verts ∧
      N.verts ⊆ (I : Set W) ∪ ((V₂ \ (V₂ ∩ M) : Finset W) : Set W) := by
  have hdisj : Disjoint I (V₂ \ (V₂ ∩ M)) :=
    (Finset.disjoint_coe.mp hbip.disjoint).mono (hI.trans Finset.inter_subset_left)
      Finset.sdiff_subset
  obtain ⟨N, hN, hsub, hverts, _⟩ :=
    (SimpleGraph.exists_isOneToRMasterMap_one_iff_exists_isMatching_of_disjoint hdisj).mp
      (bipartite_min_vertexCover_match_into_sdiff hbip hcov hmin hI)
  exact ⟨N, hN, hsub, hverts⟩

/-- Every arc-disjoint `$S$-packing` `𝒞` on a finite vertex type satisfies
`(packingVerts 𝒞).ncard ≤ 3 * 𝒞.ncard`. -/
theorem ncard_packingVerts_le_three_mul {V : Type*} [Finite V] {T : Digraph V} {S : Set V}
    {𝒞 : Set (Set V)} (h𝒞 : IsArcDisjointSPacking T S 𝒞) :
    (packingVerts 𝒞).ncard ≤ 3 * 𝒞.ncard := by
  classical
  have h𝒞fin := Set.toFinite 𝒞; let Cfin := h𝒞fin.toFinset
  have hΔfin : ∀ Δ : Set V, Δ.Finite := fun Δ ↦ Set.toFinite Δ
  have hPV_fin := Set.toFinite (packingVerts 𝒞)
  have hsub : hPV_fin.toFinset ⊆ Cfin.biUnion fun Δ ↦ (hΔfin Δ).toFinset := fun x hx ↦ by
    obtain ⟨Δ, hΔ, hxΔ⟩ := Set.mem_sUnion.mp (hPV_fin.mem_toFinset.mp hx)
    exact Finset.mem_biUnion.mpr ⟨Δ, h𝒞fin.mem_toFinset.mpr hΔ, (hΔfin Δ).mem_toFinset.mpr hxΔ⟩
  rw [Set.ncard_eq_toFinset_card _ hPV_fin, Set.ncard_eq_toFinset_card _ h𝒞fin]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have h3 : (∑ Δ ∈ Cfin, #(hΔfin Δ).toFinset) = ∑ _ ∈ Cfin, 3 := Finset.sum_congr rfl fun Δ hΔ ↦ by
    rw [← Set.ncard_eq_toFinset_card _ (hΔfin Δ)]
    exact (h𝒞.1 Δ (h𝒞fin.mem_toFinset.mp hΔ)).1.ncard_eq_three
  rw [h3]; simp [Cfin, Nat.mul_comm]

/-- A `t`-edge matching in `auxBipartiteH T S 𝒞` yields an arc-disjoint `$S$-packing` of size `t`
in `T` (`main.tex:863`). -/
theorem exists_isArcDisjointSPacking_of_cliqueUnion_auxBipartiteH {V : Type*} {T : Digraph V}
    (hT : T.IsOriented) {S : Set V} {𝒞 : Set (Set V)} {t : ℕ}
    (ht : SimpleGraph.cliqueUnion (fun _ : Fin t ↦ 2) ⊑ auxBipartiteH T S 𝒞) :
    ∃ 𝒞' : Set (Set V), IsArcDisjointSPacking T S 𝒞' ∧ 𝒞'.Finite ∧ 𝒞'.ncard = t := by
  obtain ⟨f, g, hf, hg, hfg, hadj⟩ := SimpleGraph.cliqueUnion_two_isContained_iff.mp ht
  have hex_pair : ∀ i : Fin t, ∃ (e : V × V) (y : V),
      ((f i = .inl e ∧ g i = .inr y) ∨ (f i = .inr y ∧ g i = .inl e)) ∧
      e ∈ packingArcs T 𝒞 ∧ y ∈ S \ packingVerts 𝒞 ∧ T.Adj y e.1 ∧ T.Adj e.2 y := fun i ↦ by
    have hi := hadj i; rcases hfi : f i with e | y <;> rcases hgi : g i with e' | y' <;>
      rw [hfi, hgi] at hi
    exacts [hi.elim, ⟨e, y', .inl ⟨rfl, rfl⟩, hi⟩, ⟨e', y, .inr ⟨rfl, rfl⟩, hi⟩, hi.elim]
  choose efn yfn hfg_eq he_pack hy_mem hy_e1 he2_y using hex_pair
  have he_inj : Function.Injective efn := fun i j hij ↦ by
    rcases hfg_eq i with ⟨hfi, _⟩ | ⟨_, hgi⟩ <;> rcases hfg_eq j with ⟨hfj, _⟩ | ⟨_, hgj⟩
    exacts [hf (hfi.trans (hij ▸ hfj.symm)), (hfg i j (hfi.trans (hij ▸ hgj.symm))).elim,
      (hfg j i (hfj.trans (hij.symm ▸ hgi.symm))).elim, hg (hgi.trans (hij ▸ hgj.symm))]
  have hy_inj : Function.Injective yfn := fun i j hij ↦ by
    rcases hfg_eq i with ⟨_, hgi⟩ | ⟨hfi, _⟩ <;> rcases hfg_eq j with ⟨_, hgj⟩ | ⟨hfj, _⟩
    exacts [hg (hgi.trans (hij ▸ hgj.symm)), (hfg j i (hfj.trans (hij.symm ▸ hgi.symm))).elim,
      (hfg i j (hfi.trans (hij ▸ hgj.symm))).elim, hf (hfi.trans (hij ▸ hfj.symm))]
  let tri : Fin t → Set V := fun i ↦ {(efn i).1, (efn i).2, yfn i}
  have htri_S : ∀ i : Fin t, IsSTriangle T S (tri i) ∧
      triangleArcs T (tri i) = {efn i, ((efn i).2, yfn i), (yfn i, (efn i).1)} := fun i ↦ by
    obtain ⟨_, _, he_adj, _, _⟩ := mem_packingArcs_iff.mp (he_pack i)
    obtain ⟨he1_V, he2_V⟩ := mem_packingVerts_of_mem_packingArcs (he_pack i)
    exact ⟨⟨⟨(efn i).1, (efn i).2, yfn i, hT.isLoopless.ne_of_adj he_adj,
      fun h ↦ (hy_mem i).2 (h ▸ he2_V), fun h ↦ (hy_mem i).2 (h ▸ he1_V), rfl,
      he_adj, he2_y i, hy_e1 i⟩, ⟨yfn i, by simp [tri], (hy_mem i).1⟩⟩,
      triangleArcs_eq_of_cyclic hT he_adj (he2_y i) (hy_e1 i)⟩
  have hdisj_pair : ∀ i j : Fin t, i ≠ j →
      Disjoint (triangleArcs T (tri i)) (triangleArcs T (tri j)) := by
    intro i j hne; rw [(htri_S i).2, (htri_S j).2]
    refine Set.disjoint_left.mpr fun a hai haj ↦ hne ?_
    obtain ⟨he1i, he2i⟩ := mem_packingVerts_of_mem_packingArcs (he_pack i)
    obtain ⟨he1j, he2j⟩ := mem_packingVerts_of_mem_packingArcs (he_pack j)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hai haj
    rcases hai with rfl | rfl | rfl <;> rcases haj with heq | heq | heq
    exacts [he_inj heq, ((hy_mem j).2 ((Prod.mk.inj heq).2 ▸ he2i)).elim,
      ((hy_mem j).2 ((Prod.mk.inj heq).1 ▸ he1i)).elim,
      ((hy_mem i).2 ((Prod.mk.inj heq).2 ▸ he2j)).elim, hy_inj (Prod.mk.inj heq).2,
      ((hy_mem i).2 ((Prod.mk.inj heq).2 ▸ he1j)).elim,
      ((hy_mem i).2 ((Prod.mk.inj heq).1 ▸ he1j)).elim,
      ((hy_mem j).2 ((Prod.mk.inj heq).2 ▸ he1i)).elim, hy_inj (Prod.mk.inj heq).1]
  have htri_inj : Function.Injective tri := fun i j hij ↦ by
    by_contra hne
    have hmem : efn i ∈ triangleArcs T (tri i) := by rw [(htri_S i).2]; simp
    exact Set.disjoint_left.mp (hdisj_pair i j hne) hmem (hij ▸ hmem)
  exact ⟨Set.range tri, ⟨by rintro _ ⟨i, rfl⟩; exact (htri_S i).1,
    by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne; exact hdisj_pair i j (fun h ↦ hne (congrArg tri h))⟩,
    Set.finite_range tri, by rw [Set.ncard_range_of_injective htri_inj, Nat.card_fin]⟩

/-- On a Yes-instance `(T, S, k)` over a finite vertex type, the matching number of
`auxBipartiteH T S 𝒞` is at most `k` (`main.tex:863`). -/
theorem matchingNumber_auxBipartiteH_le_of_yes {V : Type*} [Finite V] {T : Digraph V}
    (hT : T.IsOriented) {S : Set V} {k : ℤ} (𝒞 : Set (Set V)) (hyes : IsSubsetFASTRevYes T S k) :
    (((auxBipartiteH T S 𝒞).matchingNumber : ℕ) : ℤ) ≤ k := by
  obtain ⟨𝒞', hpack, _, hcard⟩ := exists_isArcDisjointSPacking_of_cliqueUnion_auxBipartiteH hT
    (SimpleGraph.cliqueUnion_two_isContained_matchingNumber (auxBipartiteH T S 𝒞))
  have hle := (obs_cfno_of_isArcDisjointSPacking hpack hyes).2.1; omega

/-- By König's theorem (`SimpleGraph.IsBipartite.matchingNumber_eq_vertexCoverNum`),
`auxBipartiteH T S 𝒞` admits a minimum vertex cover `M` of size `matchingNumber`. -/
theorem exists_min_vertexCover_auxBipartiteH {V : Type*} [Finite V]
    (T : Digraph V) (S : Set V) (𝒞 : Set (Set V)) :
    ∃ M : Finset ((V × V) ⊕ V),
      (auxBipartiteH T S 𝒞).IsVertexCover (M : Set ((V × V) ⊕ V)) ∧
      #M = (auxBipartiteH T S 𝒞).matchingNumber ∧
      ∀ M' : Finset ((V × V) ⊕ V),
        (auxBipartiteH T S 𝒞).IsVertexCover (M' : Set ((V × V) ⊕ V)) → #M ≤ #M' := by
  classical
  have _ : Fintype V := Fintype.ofFinite V; let H := auxBipartiteH T S 𝒞
  obtain ⟨C, hCenc, hCcov⟩ := H.vertexCoverNum_exists
  have hkonig := (isBipartite_auxBipartiteH T S 𝒞).matchingNumber_eq_vertexCoverNum
  rw [← hkonig, ← (Set.toFinite C).cast_ncard_eq, Nat.cast_inj] at hCenc
  let M : Finset ((V × V) ⊕ V) := (Set.toFinite C).toFinset
  have hM_card : #M = H.matchingNumber := (Set.ncard_eq_toFinset_card C _).symm.trans hCenc
  refine ⟨M, Set.Finite.coe_toFinset (Set.toFinite C) ▸ hCcov, hM_card, fun M' hM' ↦ ?_⟩
  have hle : H.vertexCoverNum ≤ (M' : Set ((V × V) ⊕ V)).encard := hM'.vertexCoverNum_le
  rw [← hkonig, ← M'.finite_toSet.cast_ncard_eq, Set.ncard_coe_finset, Nat.cast_le] at hle
  exact hM_card.trans_le hle

end PropVCAndMatchingBound

/-! ### 3. Singleton-Run Partition `P_σ`, `$S$-Safe` Claim, and Repaired `obs:safe` / `lem:ter2` -/

section SingletonRunAndSafeObs

/-- Splits a list `L` into singleton chunks `[w]` whenever `p w = true`, merging maximal
contiguous runs of elements with `p x = false` into single chunks (`main.tex:865`). -/
def splitAtSingletons {V : Type*} (p : V → Bool) : List V → List (List V)
  | [] => []
  | x :: xs =>
    if p x then [x] :: splitAtSingletons p xs
    else match splitAtSingletons p xs with
      | [] => [[x]]
      | (y :: ys) :: rest =>
        if p y then [x] :: (y :: ys) :: rest else (x :: y :: ys) :: rest
      | [] :: rest => [x] :: rest

lemma splitAtSingletons_spec {V : Type*} (p : V → Bool) (L : List V) :
    (splitAtSingletons p L).flatten = L ∧
    (∀ c ∈ splitAtSingletons p L, c ≠ []) ∧
    (∀ c ∈ splitAtSingletons p L, ∀ y ys, c = y :: ys → p y = true → ys = []) ∧
    (∀ w ∈ L, p w = true → [w] ∈ splitAtSingletons p L) ∧
    (splitAtSingletons p L).IsChain
      (fun c₁ c₂ ↦ (∃ w, c₁ = [w] ∧ p w = true) ∨ (∃ w, c₂ = [w] ∧ p w = true)) := by
  induction L with
  | nil => simp [splitAtSingletons]
  | cons x xs ih =>
    obtain ⟨hflat, hne, hhead, hmem, hch⟩ := ih
    by_cases hpx : p x = true
    · simp only [splitAtSingletons, hpx, ↓reduceIte]
      refine ⟨by simp [hflat], ?_, ?_, ?_, ?_⟩
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
        exacts [List.cons_ne_nil _ _, hne c hc']
      · intro c hc y ys heq hpy; rcases List.mem_cons.mp hc with rfl | hc'
        exacts [((List.cons.inj heq).2).symm, hhead c hc' y ys heq hpy]
      · intro w hw hpw; rcases List.mem_cons.mp hw with rfl | hw'
        exacts [List.mem_cons_self .., List.mem_cons_of_mem _ (hmem w hw' hpw)]
      · cases hcs : splitAtSingletons p xs with
        | nil => simp
        | cons c₂ rest => exact List.isChain_cons_cons.mpr ⟨.inl ⟨x, rfl, hpx⟩, hcs ▸ hch⟩
    · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [splitAtSingletons, hpxf, Bool.false_eq_true, ↓reduceIte]
      cases hcs : splitAtSingletons p xs with
      | nil =>
        have hxs : xs = [] := by rw [← hflat, hcs]; rfl
        subst hxs; simp [hpxf]
      | cons c₀ rest =>
        cases c₀ with
        | nil => exact (hne [] (hcs ▸ List.mem_cons_self ..) rfl).elim
        | cons y ys =>
          by_cases hpy : p y = true
          · have hys : ys = [] := hhead (y :: ys) (hcs ▸ List.mem_cons_self ..) y ys rfl hpy
            subst hys; simp only [hpy, ↓reduceIte]
            refine ⟨by rw [← hflat, hcs]; rfl, ?_, ?_, ?_,
              List.isChain_cons_cons.mpr ⟨.inr ⟨y, rfl, hpy⟩, hcs ▸ hch⟩⟩
            · simp only [List.mem_cons]; rintro c (rfl | rfl | hc2)
              exacts [List.cons_ne_nil _ _, List.cons_ne_nil _ _,
                hne c (hcs ▸ List.mem_cons_of_mem _ hc2)]
            · simp only [List.mem_cons]; rintro c (rfl | rfl | hc2) z zs heq hpz
              · rw [(List.cons.inj heq).1.symm, hpxf] at hpz; exact Bool.noConfusion hpz
              · exact ((List.cons.inj heq).2).symm
              · exact hhead c (hcs ▸ List.mem_cons_of_mem _ hc2) z zs heq hpz
            · simp only [List.mem_cons]; rintro w (rfl | hw') hpw
              · rw [hpxf] at hpw; exact Bool.noConfusion hpw
              · exact .inr (by simpa [hcs] using hmem w hw' hpw)
          · have hpyf : p y = false := Bool.eq_false_iff.mpr hpy
            simp only [hpyf, Bool.false_eq_true, ↓reduceIte]
            refine ⟨by rw [← hflat, hcs]; rfl, ?_, ?_, ?_, ?_⟩
            · simp only [List.mem_cons]; rintro c (rfl | hc')
              exacts [List.cons_ne_nil _ _, hne c (hcs ▸ List.mem_cons_of_mem _ hc')]
            · simp only [List.mem_cons]; rintro c (rfl | hc') z zs heq hpz
              · rw [(List.cons.inj heq).1.symm, hpxf] at hpz; exact Bool.noConfusion hpz
              · exact hhead c (hcs ▸ List.mem_cons_of_mem _ hc') z zs heq hpz
            · simp only [List.mem_cons]; rintro w (rfl | hw') hpw
              · rw [hpxf] at hpw; exact Bool.noConfusion hpw
              · have hm := hmem w hw' hpw; rw [hcs] at hm
                rcases List.mem_cons.mp hm with heq | hm'
                · rw [(List.cons.inj heq).1, hpyf] at hpw; exact Bool.noConfusion hpw
                · exact .inr hm'
            · rw [hcs] at hch
              cases rest with
              | nil => simp
              | cons c₂ rest' =>
                obtain ⟨hor, hch'⟩ := List.isChain_cons_cons.mp hch
                refine List.isChain_cons_cons.mpr ⟨.inr ?_, hch'⟩
                rcases hor with ⟨w, hw, hpw⟩ | h2
                · rw [← (List.cons.inj hw).1, hpyf] at hpw; exact Bool.noConfusion hpw
                · exact h2

lemma pairwise_chunks_of_flatten {V : Type*} {R : V → V → Prop} {cs : List (List V)}
    (hpw : cs.flatten.Pairwise R) :
    cs.Pairwise (fun c₁ c₂ ↦ ∀ x ∈ c₁, ∀ y ∈ c₂, R x y) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatten_cons, List.pairwise_append] at hpw
    exact List.pairwise_cons.mpr
      ⟨fun c₂ hc₂ x hx y hy ↦ hpw.2.2 x hx y (List.mem_flatten.mpr ⟨c₂, hc₂, hy⟩), ih hpw.2.1⟩

/-- Converts `L.Pairwise σ.le` and `L.Nodup` into strict `L.Pairwise σ.lt`. -/
theorem pairwise_lt_of_pairwise_le_of_nodup {V : Type*} (σ : LinearOrder V) :
    ∀ {L : List V}, L.Pairwise σ.le → L.Nodup → L.Pairwise σ.lt
  | [], _, _ => .nil
  | _ :: _, hp, hnd =>
    let ⟨h1, h2⟩ := List.pairwise_cons.mp hp
    let ⟨hn1, hn2⟩ := List.nodup_cons.mp hnd
    let _ : LinearOrder V := σ
    List.pairwise_cons.mpr ⟨fun y hy ↦ lt_of_le_of_ne (h1 y hy) fun h ↦ hn1 (h ▸ hy),
      pairwise_lt_of_pairwise_le_of_nodup σ h2 hn2⟩

/-- Computable ordered partition `P_σ` (`main.tex:865`) from a `σ`-sorted vertex list `verts`
covering `V` and a decidable subset `W : Set V`. -/
def singletonRunPartitionOfList {V : Type*} (σ : LinearOrder V) (W : Set V) [DecidablePred (· ∈ W)]
    (verts : List V) (hcov : ∀ v : V, v ∈ verts) (hsorted : verts.Pairwise σ.lt) :
    OrderedPartition V σ :=
  let p : V → Bool := fun v ↦ decide (v ∈ W)
  let cs := splitAtSingletons p verts
  have hspec := splitAtSingletons_spec p verts
  { parts := cs.map fun c ↦ {v : V | v ∈ c}
    parts_nonempty := by
      rintro U hU; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hU
      cases c with
      | nil => exact (hspec.2.1 [] hc rfl).elim
      | cons z zs => exact ⟨z, List.mem_cons_self ..⟩
    mem_parts := fun v ↦ by
      obtain ⟨c, hc, hvc⟩ := List.mem_flatten.mp (hspec.1.symm ▸ hcov v)
      exact ⟨{x : V | x ∈ c}, List.mem_map_of_mem hc, hvc⟩
    lt_of_index_lt := by
      intro i j hi hj hij x y hx hy; rw [List.length_map] at hi hj
      exact (List.pairwise_iff_getElem.mp
        (pairwise_chunks_of_flatten (hspec.1.symm ▸ hsorted))) i j hi hj hij
        x (by simpa using hx) y (by simpa using hy) }

theorem singleton_mem_parts_singletonRunPartitionOfList {V : Type*} (σ : LinearOrder V)
    (W : Set V) [DecidablePred (· ∈ W)] (verts : List V) (hcov : ∀ v : V, v ∈ verts)
    (hsorted : verts.Pairwise σ.lt) {w : V} (hw : w ∈ W) :
    ({w} : Set V) ∈ (singletonRunPartitionOfList σ W verts hcov hsorted).parts := by
  have hmem := (splitAtSingletons_spec (fun v ↦ decide (v ∈ W)) verts).2.2.2.1 w (hcov w)
    (decide_eq_true hw)
  have hset : ({v : V | v ∈ ([w] : List V)} : Set V) = {w} := by ext z; simp
  exact hset ▸ List.mem_map_of_mem hmem

/-- Every external backward arc of `singletonRunPartitionOfList` is `W`-backward in `σ`. -/
theorem isSBackwardArc_of_mem_externalBackwardArcs_singletonRunPartitionOfList {V : Type*}
    (D : Digraph V) (σ : LinearOrder V) (W : Set V) [DecidablePred (· ∈ W)] (verts : List V)
    (hcov : ∀ v : V, v ∈ verts) (hsorted : verts.Pairwise σ.lt) {e : V × V}
    (he : e ∈ externalBackwardArcs D (singletonRunPartitionOfList σ W verts hcov hsorted)) :
    IsSBackwardArc D σ W e := by
  let P := singletonRunPartitionOfList σ W verts hcov hsorted
  let cs := splitAtSingletons (fun v ↦ decide (v ∈ W)) verts
  have hspec := splitAtSingletons_spec (fun v ↦ decide (v ∈ W)) verts
  obtain ⟨hadj, hidx_lt⟩ := mem_externalBackwardArcs_iff_partIdx_lt.mp he
  have hlen_eq : P.parts.length = cs.length := List.length_map _
  have hj_len : (P.partIdx e.1).val < cs.length := hlen_eq ▸ (P.partIdx e.1).isLt
  have hi1_len : (P.partIdx e.2).val + 1 < cs.length :=
    Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hidx_lt) hj_len
  have hpart_mem : ∀ {i} (hi : i < cs.length) (x : V),
      x ∈ P.parts[i]'(hlen_eq.symm ▸ hi) → x ∈ cs[i]'hi := fun {i} hi x hx ↦ by
    have hmap : P.parts[i]'(hlen_eq.symm ▸ hi) = {v : V | v ∈ cs[i]'hi} :=
      List.getElem_map (f := fun c ↦ {v : V | v ∈ c}) ..
    rw [hmap] at hx; exact hx
  have he2_mem : e.2 ∈ cs[(P.partIdx e.2).val]'(Nat.lt_trans hidx_lt hj_len) :=
    hpart_mem _ e.2 (P.mem_parts_partIdx e.2)
  have he1_mem : e.1 ∈ cs[(P.partIdx e.1).val]'hj_len :=
    hpart_mem _ e.1 (P.mem_parts_partIdx e.1)
  refine ⟨hadj, P.lt_of_partIdx_lt hidx_lt, ?_⟩
  rcases List.isChain_iff_getElem.mp hspec.2.2.2.2 (P.partIdx e.2).val hi1_len with
    ⟨w, hw_eq, hpw⟩ | ⟨w, hw_eq, hpw⟩
  · exact .inl (List.mem_singleton.mp (hw_eq ▸ he2_mem) ▸ of_decide_eq_true hpw)
  · have hwW : w ∈ W := of_decide_eq_true hpw
    have hi1_parts : (P.partIdx e.2).val + 1 < P.parts.length :=
      Nat.lt_of_lt_of_eq hi1_len hlen_eq.symm
    have hw_part : w ∈ P.parts[(P.partIdx e.2).val + 1]'hi1_parts := by
      have hmap : P.parts[(P.partIdx e.2).val + 1]'hi1_parts =
          {v : V | v ∈ cs[(P.partIdx e.2).val + 1]'hi1_len} :=
        List.getElem_map (f := fun c ↦ {v : V | v ∈ c}) ..
      rw [hmap, hw_eq]; exact List.mem_singleton_self _
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hidx_lt) with hi1_eq | hi1_lt
    · have he1_mem' : e.1 ∈ cs[(P.partIdx e.2).val + 1]'hi1_len := by
        have : ∀ k₁ k₂ (hk₁ : k₁ < cs.length) (hk₂ : k₂ < cs.length), k₁ = k₂ →
            cs[k₁]'hk₁ = cs[k₂]'hk₂ := fun _ _ _ _ h ↦ by subst h; rfl
        exact (this _ _ hi1_len hj_len hi1_eq) ▸ he1_mem
      exact .inr (.inl (List.mem_singleton.mp (hw_eq ▸ he1_mem') ▸ hwW))
    · exact .inr (.inr ⟨w, hwW,
        P.lt_of_index_lt (P.partIdx e.2).isLt hi1_parts (Nat.lt_succ_self _)
          (P.mem_parts_partIdx e.2) hw_part,
        P.lt_of_index_lt hi1_parts (P.partIdx e.1).isLt hi1_lt hw_part
          (P.mem_parts_partIdx e.1)⟩)

/-- Canonical `P_σ` ordered partition on `[Finite V]` (`main.tex:865`). -/
noncomputable def singletonRunPartition {V : Type*} [Finite V] (σ : LinearOrder V) (W : Set V) :
    OrderedPartition V σ :=
  let _ : Fintype V := Fintype.ofFinite V
  let _ : LinearOrder V := σ
  let _ : DecidablePred (· ∈ W) := Classical.decPred _
  singletonRunPartitionOfList σ W (Finset.univ.sort σ.le)
    (fun v ↦ (Finset.mem_sort σ.le).mpr (Finset.mem_univ v))
    (pairwise_lt_of_pairwise_le_of_nodup σ
      (Finset.pairwise_sort Finset.univ σ.le) (Finset.sort_nodup Finset.univ σ.le))

/-- **`$S$-Safe` Claim (`main.tex:876-887`)**: for any conflict `$S$-packing` `𝒞` of a tournament
`T`, linear order `σ` satisfying `\label{lem:conpack}` (`hσ`), and minimum vertex cover `M` of
`auxBipartiteH T S 𝒞`, the singleton-run partition `P_σ` on
`W = {y ∈ S \ packingVerts 𝒞 | .inr y ∉ M}` is `W`-safe, `(S \ packingVerts 𝒞)`-safe, and
`$S$-safe`. -/
theorem isSafePartition_singletonRunPartitionOfList {V : Type*} [Finite V]
    {T : Digraph V} (hT : T.IsTournament) {S : Set V} {𝒞 : Set (Set V)}
    (_h𝒞 : IsConflictSPacking T S 𝒞) {σ : LinearOrder V}
    (hσ : ∀ e : V × V, IsSBackwardArc T σ (S \ packingVerts 𝒞) e → e ∈ packingArcs T 𝒞)
    {M : Finset ((V × V) ⊕ V)}
    (hcov : (auxBipartiteH T S 𝒞).IsVertexCover (M : Set ((V × V) ⊕ V)))
    (hmin : ∀ M' : Finset ((V × V) ⊕ V),
      (auxBipartiteH T S 𝒞).IsVertexCover (M' : Set ((V × V) ⊕ V)) → #M ≤ #M')
    {W : Set V} [DecidablePred (· ∈ W)]
    (hW : W = {y ∈ S \ packingVerts 𝒞 | Sum.inr y ∉ M})
    (verts : List V) (hverts : ∀ v : V, v ∈ verts) (hsorted : verts.Pairwise σ.lt) :
    let P := singletonRunPartitionOfList σ W verts hverts hsorted
    IsSafePartition T σ P W ∧ IsSafePartition T σ P (S \ packingVerts 𝒞) ∧
      IsSafePartition T σ P S := by
  intro P; classical
  have _ : Fintype V := Fintype.ofFinite V
  have hW_sub_S1 : W ⊆ S \ packingVerts 𝒞 := fun y hy ↦ (hW ▸ hy).1
  suffices hsafeW : IsSafePartition T σ P W from
    ⟨hsafeW, hsafeW.mono_set hW_sub_S1, (hsafeW.mono_set hW_sub_S1).mono_set Set.sdiff_subset⟩
  let B_E := externalBackwardArcs T P
  let H := auxBipartiteH T S 𝒞
  let X_fin : Finset ((V × V) ⊕ V) := (Set.toFinite (auxLeftX T 𝒞)).toFinset
  let Y_fin : Finset ((V × V) ⊕ V) := (Set.toFinite (auxRightY S 𝒞)).toFinset
  have hbip_fin : H.IsBipartiteWith (X_fin : Set ((V × V) ⊕ V)) (Y_fin : Set ((V × V) ⊕ V)) := by
    simpa only [X_fin, Y_fin, Set.Finite.coe_toFinset] using isBipartiteWith_auxBipartiteH T S 𝒞
  let I : Finset ((V × V) ⊕ V) := ((Set.toFinite B_E).toFinset).image Sum.inl
  have hBE_prop : ∀ e ∈ B_E, e ∈ packingArcs T 𝒞 ∧ Sum.inl e ∈ M := fun e he ↦ by
    have heW := isSBackwardArc_of_mem_externalBackwardArcs_singletonRunPartitionOfList T σ W
      verts hverts hsorted he
    have he_pack : e ∈ packingArcs T 𝒞 := hσ e (heW.mono_set hW_sub_S1)
    obtain ⟨he1_V, he2_V⟩ := mem_packingVerts_of_mem_packingArcs he_pack
    refine ⟨he_pack, ?_⟩
    rcases heW.2.2 with he2W | he1W | ⟨w, hwW, hvw_lt, hwu_lt⟩
    · exact ((hW_sub_S1 he2W).2 he2_V).elim
    · exact ((hW_sub_S1 he1W).2 he1_V).elim
    · obtain ⟨hw_S1, hw_notM⟩ := hW ▸ hwW
      let _ : LinearOrder V := σ
      have hvw_adj : T.Adj e.2 w := (hT.adj_or_adj (ne_of_lt hvw_lt)).resolve_right fun hwv ↦
        lt_asymm hvw_lt (lt_of_adj_of_sBackward_subset_packingArcs hT.isOriented hσ hwv
          (.inl hw_S1))
      have hwu_adj : T.Adj w e.1 := (hT.adj_or_adj (ne_of_lt hwu_lt)).resolve_right fun huw ↦
        lt_asymm hwu_lt (lt_of_adj_of_sBackward_subset_packingArcs hT.isOriented hσ huw
          (.inr hw_S1))
      have hadjH : H.Adj (.inl e) (.inr w) := ⟨he_pack, hw_S1, hwu_adj, hvw_adj⟩
      exact (hcov hadjH).resolve_right hw_notM
  have hI_sub : I ⊆ X_fin ∩ M := fun z hz ↦ by
    obtain ⟨e, he_fin, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨he_pack, he_M⟩ := hBE_prop e ((Set.toFinite B_E).mem_toFinset.mp he_fin)
    exact Finset.mem_inter.mpr
      ⟨(Set.toFinite (auxLeftX T 𝒞)).mem_toFinset.mpr ⟨e, he_pack, rfl⟩, he_M⟩
  obtain ⟨m, hm⟩ := bipartite_min_vertexCover_match_into_sdiff hbip_fin hcov hmin hI_sub
  obtain ⟨hm_map, hm_inj⟩ :=
    (SimpleGraph.isOneToRMasterMap_one_iff H I (Y_fin \ (Y_fin ∩ M)) m).mp hm
  have hex_w : ∀ e ∈ B_E, ∃ w : V, m (.inl e) = .inr w ∧ w ∈ W ∧ T.Adj e.2 w ∧ T.Adj w e.1 :=
    fun e he ↦ by
      obtain ⟨hm_mem, hm_adj⟩ := hm_map (.inl e)
        (Finset.mem_image_of_mem _ ((Set.toFinite B_E).mem_toFinset.mpr he))
      obtain ⟨hm_Y, hm_not⟩ := Finset.mem_sdiff.mp hm_mem
      obtain ⟨w, hw_S1, hw_eq⟩ := (Set.toFinite (auxRightY S 𝒞)).mem_toFinset.mp hm_Y
      have hm_eq : m (.inl e) = .inr w := hw_eq.symm
      have hw_notM : Sum.inr w ∉ M := fun hwM ↦ hm_not (Finset.mem_inter.mpr ⟨hm_Y, hm_eq ▸ hwM⟩)
      rw [hm_eq] at hm_adj
      exact ⟨w, hm_eq, hW.symm ▸ ⟨hw_S1, hw_notM⟩, hm_adj.2.2.2, hm_adj.2.2.1⟩
  let wOf : ∀ e, e ∈ B_E → V := fun e he ↦ Classical.choose (hex_w e he)
  have hwOf_spec : ∀ e (he : e ∈ B_E), m (.inl e) = .inr (wOf e he) ∧ wOf e he ∈ W ∧
      T.Adj e.2 (wOf e he) ∧ T.Adj (wOf e he) e.1 :=
    fun e he ↦ Classical.choose_spec (hex_w e he)
  let cert : (V × V) → List V := fun e ↦ if he : e ∈ B_E then [e.2, wOf e he, e.1] else []
  have hsing_ext : ∀ {x w : V}, w ∈ W → x ≠ w →
      ∀ U ∈ P.parts, ¬ (x ∈ U ∧ w ∈ U) ∧ ¬ (w ∈ U ∧ x ∈ U) := fun {x w} hwW hne U hU ↦ by
    have hsing := singleton_mem_parts_singletonRunPartitionOfList σ W verts hverts hsorted hwW
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hU
    obtain ⟨j, hj, hsing_j⟩ := List.getElem_of_mem hsing
    have heq_ij : ∀ hwU : w ∈ P.parts[i]'hi, i = j := fun hwU ↦ by
      by_contra hne_ij
      exact Set.disjoint_left.mp (P.disjoint_of_ne hi hj hne_ij) hwU (hsing_j ▸ rfl)
    exact ⟨fun ⟨hxU, hwU⟩ ↦ hne (Set.mem_singleton_iff.mp (hsing_j ▸ heq_ij hwU ▸ hxU)),
      fun ⟨hwU, hxU⟩ ↦ hne (Set.mem_singleton_iff.mp (hsing_j ▸ heq_ij hwU ▸ hxU))⟩
  refine ⟨Set.inter_subset_right, cert, fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  · have heB : e ∈ B_E := he
    rw [isArcCertificate_iff]; simp only [cert, heB, ↓reduceDIte]
    obtain ⟨_, hwW, hvw_adj, hwu_adj⟩ := hwOf_spec e he
    have hw_S1 : wOf e he ∈ S \ packingVerts 𝒞 := hW_sub_S1 hwW
    obtain ⟨he1_V, he2_V⟩ := mem_packingVerts_of_mem_packingArcs (hBE_prop e he).1
    have hvw_lt := lt_of_adj_of_sBackward_subset_packingArcs hT.isOriented hσ hvw_adj (.inr hw_S1)
    have hwu_lt := lt_of_adj_of_sBackward_subset_packingArcs hT.isOriented hσ hwu_adj (.inl hw_S1)
    have hne_vw : e.2 ≠ wOf e he := fun h ↦ hw_S1.2 (h ▸ he2_V)
    have hne_wu : wOf e he ≠ e.1 := fun h ↦ hw_S1.2 (h.symm ▸ he1_V)
    have hne_vu : e.2 ≠ e.1 := (hT.isLoopless.ne_of_adj he.1.1).symm
    have hvw_ext : (e.2, wOf e he) ∈ externalForwardArcs T P :=
      mem_externalForwardArcs_iff.mpr ⟨⟨hvw_adj, fun U hU ↦ (hsing_ext hwW hne_vw U hU).1⟩, hvw_lt⟩
    have hwu_ext : (wOf e he, e.1) ∈ externalForwardArcs T P :=
      mem_externalForwardArcs_iff.mpr
        ⟨⟨hwu_adj, fun U hU ↦ (hsing_ext hwW hne_wu.symm U hU).2⟩, hwu_lt⟩
    exact ⟨he.2, ⟨⟨by simp, by simp [hne_vw, hne_vu, hne_wu], List.isChain_cons_cons.mpr
      ⟨hvw_ext, List.isChain_cons_cons.mpr ⟨hwu_ext, List.isChain_singleton _⟩⟩⟩, rfl, rfl⟩,
      wOf e he, hwW, by simp⟩
  · refine Set.disjoint_left.mpr fun a ha₁ ha₂ ↦ hne ?_
    have he₁B : e₁ ∈ B_E := he₁; have he₂B : e₂ ∈ B_E := he₂
    simp only [cert, he₁B, he₂B, ↓reduceDIte, pathArcSet_cons_cons, pathArcSet_singleton,
      Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at ha₁ ha₂
    obtain ⟨hm₁, hw₁W, _, _⟩ := hwOf_spec e₁ he₁; obtain ⟨hm₂, _, _, _⟩ := hwOf_spec e₂ he₂
    obtain ⟨he1₂, he2₂⟩ := mem_packingVerts_of_mem_packingArcs (hBE_prop e₂ he₂).1
    have hw₁_notV : wOf e₁ he₁ ∉ packingVerts 𝒞 := (hW_sub_S1 hw₁W).2
    have hw_eq : wOf e₁ he₁ = wOf e₂ he₂ := by
      rcases ha₁ with rfl | rfl <;> rcases ha₂ with heq | heq
      exacts [(Prod.mk.inj heq).2, (hw₁_notV ((Prod.mk.inj heq).2 ▸ he1₂)).elim,
        (hw₁_notV ((Prod.mk.inj heq).1 ▸ he2₂)).elim, (Prod.mk.inj heq).1]
    exact Sum.inl.inj (hm_inj (Finset.mem_image_of_mem _ ((Set.toFinite B_E).mem_toFinset.mpr he₁))
      (Finset.mem_image_of_mem _ ((Set.toFinite B_E).mem_toFinset.mpr he₂))
      (hm₁.trans (hw_eq ▸ hm₂.symm)))

/-- Noncomputable `[Finite V]` wrapper for the `$S$-safe` Claim (`main.tex:876-887`). -/
theorem isSafePartition_singletonRunPartition {V : Type*} [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {S : Set V} {𝒞 : Set (Set V)} (h𝒞 : IsConflictSPacking T S 𝒞)
    {σ : LinearOrder V}
    (hσ : ∀ e : V × V, IsSBackwardArc T σ (S \ packingVerts 𝒞) e → e ∈ packingArcs T 𝒞)
    {M : Finset ((V × V) ⊕ V)}
    (hcov : (auxBipartiteH T S 𝒞).IsVertexCover (M : Set ((V × V) ⊕ V)))
    (hmin : ∀ M' : Finset ((V × V) ⊕ V),
      (auxBipartiteH T S 𝒞).IsVertexCover (M' : Set ((V × V) ⊕ V)) → #M ≤ #M') :
    let W := {y ∈ S \ packingVerts 𝒞 | Sum.inr y ∉ M}
    let P := singletonRunPartition σ W
    IsSafePartition T σ P W ∧ IsSafePartition T σ P (S \ packingVerts 𝒞) ∧
      IsSafePartition T σ P S := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : LinearOrder V := σ
  let _ : DecidablePred (· ∈ {y ∈ S \ packingVerts 𝒞 | Sum.inr y ∉ M}) := Classical.decPred _
  exact isSafePartition_singletonRunPartitionOfList hT h𝒞 hσ hcov hmin rfl
    (Finset.univ.sort σ.le) (fun v ↦ (Finset.mem_sort σ.le).mpr (Finset.mem_univ v))
    (pairwise_lt_of_pairwise_le_of_nodup σ
      (Finset.pairwise_sort Finset.univ σ.le) (Finset.sort_nodup Finset.univ σ.le))

/-- **Safe-Partition Existence (repaired, packing/matching-bounded form)** (`\label{obs:safe}`,
`main.tex:894-896`). -/
theorem obs_safe_of_packing_and_matching_le {V : Type*} [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {S : Set V} {k : ℤ} (_hk : 0 ≤ k)
    (htri : EveryTerminalInTriangle T S) (hS : 4 * k < (S.ncard : ℤ))
    {𝒞 : Set (Set V)} (h𝒞 : IsConflictSPacking T S 𝒞) (h𝒞_le : (𝒞.ncard : ℤ) ≤ k)
    (hmatch_le : (((auxBipartiteH T S 𝒞).matchingNumber : ℕ) : ℤ) ≤ k) :
    ∃ (S₁ : Set V) (σ : LinearOrder V) (P : OrderedPartition V σ),
      S₁ ⊆ S ∧ S₁.Nonempty ∧ IsSafePartition T σ P S₁ ∧ IsSafePartition T σ P S ∧
      (externalBackwardArcs T P).Nonempty := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨σ, hσ⟩ := exists_linearOrder_sBackward_subset_packingArcs hT h𝒞
  obtain ⟨M, hcov, hM_card, hmin⟩ := exists_min_vertexCover_auxBipartiteH T S 𝒞
  let S₁ := S \ packingVerts 𝒞; let W := {y ∈ S₁ | Sum.inr y ∉ M}
  let _ : LinearOrder V := σ; let verts := Finset.univ.sort σ.le
  have hverts : ∀ v : V, v ∈ verts := fun v ↦ (Finset.mem_sort σ.le).mpr (Finset.mem_univ v)
  have hsorted : verts.Pairwise σ.lt := pairwise_lt_of_pairwise_le_of_nodup σ
    (Finset.pairwise_sort Finset.univ σ.le) (Finset.sort_nodup Finset.univ σ.le)
  let P := singletonRunPartitionOfList σ W verts hverts hsorted
  obtain ⟨_, hsafe_S1, hsafe_S⟩ :=
    isSafePartition_singletonRunPartitionOfList hT h𝒞 hσ hcov hmin (W := W) rfl verts hverts hsorted
  have hPV_le : ((packingVerts 𝒞).ncard : ℤ) ≤ 3 * k := by
    have h3 := ncard_packingVerts_le_three_mul h𝒞.prop; omega
  have hS_split : S.ncard ≤ (S ∩ packingVerts 𝒞).ncard + S₁.ncard := by
    conv_lhs => rw [(Set.inter_union_sdiff S (packingVerts 𝒞)).symm]
    exact Set.ncard_union_le _ _
  have hS_inter_le := Set.ncard_le_ncard (Set.inter_subset_right (s := S) (t := packingVerts 𝒞))
  let MY : Set V := {y ∈ S₁ | Sum.inr y ∈ M}
  have hMY_le : MY.ncard ≤ #M := by
    rw [← Set.ncard_coe_finset M]
    exact Set.ncard_le_ncard_of_injOn Sum.inr (fun y hy ↦ hy.2) Sum.inr_injective.injOn
      M.finite_toSet
  have hS1_W : S₁.ncard ≤ MY.ncard + W.ncard := by
    have hu : S₁ ⊆ MY ∪ W := fun y hy ↦ by
      by_cases hm : Sum.inr y ∈ M; exacts [.inl ⟨hy, hm⟩, .inr ⟨hy, hm⟩]
    exact le_trans (Set.ncard_le_ncard hu) (Set.ncard_union_le MY W)
  obtain ⟨s, hsW⟩ := Set.nonempty_of_ncard_ne_zero (by omega : W.ncard ≠ 0)
  have hsS1 : s ∈ S₁ := hsW.1
  obtain ⟨⟨p, q⟩, hpq_pack, hadjH⟩ := obs_isolated hT.isOriented htri h𝒞 hsS1
  obtain ⟨hpV, hqV⟩ := mem_packingVerts_of_mem_packingArcs hpq_pack
  obtain ⟨_, _, hpq_adj, _, _⟩ := mem_packingArcs_iff.mp hpq_pack
  have hqs_lt := lt_of_adj_of_sBackward_subset_packingArcs hT.isOriented hσ hadjH.2.2.2 (.inr hsS1)
  have hsp_lt := lt_of_adj_of_sBackward_subset_packingArcs hT.isOriented hσ hadjH.2.2.1 (.inl hsS1)
  obtain ⟨is, his, hpart_is⟩ := List.getElem_of_mem
    (singleton_mem_parts_singletonRunPartitionOfList σ W verts hverts hsorted hsW)
  have his_eq : P.partIdx s = ⟨is, his⟩ := P.partIdx_eq_iff.mpr (hpart_is ▸ rfl)
  have hidx_qs : P.partIdx q < P.partIdx s :=
    lt_of_le_of_ne (P.partIdx_le_of_le (le_of_lt hqs_lt)) fun heq ↦ hsS1.2 <|
      (Set.mem_singleton_iff.mp (hpart_is ▸ ((heq.trans his_eq) ▸ P.mem_parts_partIdx q))) ▸ hqV
  have hidx_sp : P.partIdx s < P.partIdx p :=
    lt_of_le_of_ne (P.partIdx_le_of_le (le_of_lt hsp_lt)) fun heq ↦ hsS1.2 <|
      (Set.mem_singleton_iff.mp (hpart_is ▸ ((heq.symm.trans his_eq) ▸ P.mem_parts_partIdx p))) ▸
        hpV
  exact ⟨S₁, σ, P, Set.sdiff_subset, ⟨s, hsS1⟩, hsafe_S1, hsafe_S,
    ⟨(p, q), mem_externalBackwardArcs_iff_partIdx_lt.mpr ⟨hpq_adj, lt_trans hidx_qs hidx_sp⟩⟩⟩

/-- **Safe-Partition Existence (Yes-instance form)**. -/
theorem obs_safe_of_yes {V : Type*} [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S : Set V} {k : ℤ} (htri : EveryTerminalInTriangle T S) (hS : 4 * k < (S.ncard : ℤ))
    (hyes : IsSubsetFASTRevYes T S k) :
    ∃ (S₁ : Set V) (σ : LinearOrder V) (P : OrderedPartition V σ),
      S₁ ⊆ S ∧ S₁.Nonempty ∧ IsSafePartition T σ P S₁ ∧ IsSafePartition T σ P S ∧
      (externalBackwardArcs T P).Nonempty := by
  have hk : 0 ≤ k := by
    by_contra hlt; exact not_isSubsetFASTRevYes_of_neg (lt_of_not_ge hlt) hyes
  obtain ⟨𝒞, h𝒞⟩ := exists_isConflictSPacking T S
  exact obs_safe_of_packing_and_matching_le hT hk htri hS h𝒞 (obs_cfno h𝒞 hyes).1
    (matchingNumber_auxBipartiteH_le_of_yes hT.isOriented 𝒞 hyes)

/-- Reducedness with respect to `\label{redrule:safepartition}` (`main.tex:898-901`): every
`$S$-safe` ordered partition of `T` has empty `externalBackwardArcs`. -/
def IsReducedSafePartition {V : Type*} (T : Digraph V) (S : Set V) : Prop :=
  ∀ (σ : LinearOrder V) (P : OrderedPartition V σ),
    IsSafePartition T σ P S → externalBackwardArcs T P = ∅

/-- By `IsSafePartition.mono_set`, RR5 is inapplicable for `S` iff it is inapplicable for every
subset `S₁ ⊆ S`. -/
theorem isReducedSafePartition_iff_forall_subset {V : Type*} {T : Digraph V} {S : Set V} :
    IsReducedSafePartition T S ↔
      ∀ S₁ ⊆ S, ∀ (σ : LinearOrder V) (P : OrderedPartition V σ),
        IsSafePartition T σ P S₁ → externalBackwardArcs T P = ∅ :=
  ⟨fun h _ hsub σ P hsafe ↦ h σ P (hsafe.mono_set hsub),
   fun h σ P hsafe ↦ h S Set.Subset.rfl σ P hsafe⟩

/-- Combined reducedness predicate for Reduction Rules 1–5 (`main.tex:917-921`). -/
def IsReducedRR1To5 {V : Type*} (T : Digraph V) (S : Set V) (k : ℤ) : Prop :=
  IsReducedRR1To4 T S k ∧ IsReducedSafePartition T S

/-- **Linear `4 * k` Terminal Bound (Yes-instance form)** (`\label{lem:ter2}`, `main.tex:919-921`).
-/
theorem lem_ter2_of_yes {V : Type*} [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S : Set V} {k : ℤ} (hred : IsReducedRR1To5 T S k) (hyes : IsSubsetFASTRevYes T S k) :
    (S.ncard : ℤ) ≤ 4 * k := by
  by_contra hgt; push Not at hgt
  obtain ⟨_, σ, P, _, _, _, hsafe_S, hBE⟩ := obs_safe_of_yes hT hred.1.2.1 hgt hyes
  exact hBE.ne_empty (hred.2 σ P hsafe_S)

/-- **Linear `4 * k` Terminal Bound (unconditional repaired form)** (`\label{lem:ter2}`,
`main.tex:919-921`). -/
theorem lem_ter2_repaired {V : Type*} [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S : Set V} {k : ℤ} (hred : IsReducedRR1To5 T S k)
    (hnocheck : ¬ ∃ 𝒞 : Set (Set V), IsConflictSPacking T S 𝒞 ∧
      (k < (𝒞.ncard : ℤ) ∨ k < (((auxBipartiteH T S 𝒞).matchingNumber : ℕ) : ℤ))) :
    (S.ncard : ℤ) ≤ 4 * k := by
  by_contra hgt; push Not at hgt
  obtain ⟨𝒞, h𝒞⟩ := exists_isConflictSPacking T S
  have hle : (𝒞.ncard : ℤ) ≤ k ∧ (((auxBipartiteH T S 𝒞).matchingNumber : ℕ) : ℤ) ≤ k := by
    by_contra hnot; exact hnocheck ⟨𝒞, h𝒞, by omega⟩
  obtain ⟨_, σ, P, _, _, _, hsafe_S, hBE⟩ :=
    obs_safe_of_packing_and_matching_le hT (by linarith [hred.1.1]) hred.1.2.1 hgt h𝒞 hle.1 hle.2
  exact hBE.ne_empty (hred.2 σ P hsafe_S)

/-- **Standalone Soundness of Many-Types Rule** (`\label{redrule:many_types}`, `main.tex:950-964`):
under the standing Section 5.1 assumption that Reduction Rules 1–5 are inapplicable
(`IsReducedRR1To5`), every Yes-instance has at most `5 * k + 1` non-trivial equivalence classes. -/
theorem many_types_sound_of_isReducedRR1To5 {V : Type*} [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {S : Set V} {k : ℤ} (hred : IsReducedRR1To5 T S k)
    (hyes : IsSubsetFASTRevYes T S k) :
    ((nonTrivialEqvClasses T S).ncard : ℤ) ≤ 5 * k + 1 :=
  many_types_sound hT (lem_ter2_of_yes hT hred hyes) hyes

/-- Standalone contrapositive decision form of `\label{redrule:many_types}` (`main.tex:950-964`)
under `IsReducedRR1To5`: if `5 * k + 1 < ((nonTrivialEqvClasses T S).ncard : ℤ)`, then `(T, S, k)`
is a No-instance. -/
theorem not_isSubsetFASTRevYes_of_many_types_of_isReducedRR1To5 {V : Type*} [Finite V]
    {T : Digraph V} (hT : T.IsTournament) {S : Set V} {k : ℤ} (hred : IsReducedRR1To5 T S k)
    (hmany : 5 * k + 1 < ((nonTrivialEqvClasses T S).ncard : ℤ)) :
    ¬ IsSubsetFASTRevYes T S k :=
  fun hyes ↦ by have := many_types_sound_of_isReducedRR1To5 hT hred hyes; omega

end SingletonRunAndSafeObs

/-! ### 4. Paley `QR_11` and `paleyQR11.dijoin paleyQR11` Counterexample to Unrepaired `lem:ter2` -/

section PaleyQR11Counterexample

/-- Nonzero quadratic residues modulo `11`: `{1, 3, 4, 5, 9}`. -/
def qr11Residues : Finset (ZMod 11) := {1, 3, 4, 5, 9}

/-- The 11-vertex Paley tournament `QR_11` on `ZMod 11`, with `x → y` iff `y - x ∈ {1, 3, 4, 5, 9}`.
-/
def paleyQR11 : Digraph (ZMod 11) where
  Adj x y := x ≠ y ∧ y - x ∈ qr11Residues

instance instDecidableRelPaleyQR11Adj : DecidableRel paleyQR11.Adj :=
  fun _ _ ↦ instDecidableAnd

/-- `paleyQR11` is a tournament on `ZMod 11`. -/
theorem isTournament_paleyQR11 : paleyQR11.IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  have h1 : ∀ u : ZMod 11, ¬ paleyQR11.Adj u u := by decide
  have h2 : ∀ u v : ZMod 11, u ≠ v → (paleyQR11.Adj u v ↔ ¬ paleyQR11.Adj v u) := by decide
  exact ⟨h1, fun {u v} hne ↦ h2 u v hne⟩

private def arcSum {α : Type*} (D : Digraph α) [DecidableRel D.Adj] (W : Finset α) : ℤ :=
  ∑ u ∈ W, ∑ v ∈ W, if D.Adj u v then 1 else 0

private def ordTriSum {α : Type*} (D : Digraph α) [DecidableRel D.Adj] (W : Finset α) : ℤ :=
  ∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, if D.Adj a b ∧ D.Adj b c ∧ D.Adj c a then 1 else 0

private lemma two_mul_arcSum_eq {α : Type*} {D : Digraph α} [DecidableRel D.Adj]
    (hD : D.IsTournament) (W : Finset α) :
    2 * arcSum D W = (#W : ℤ) * ((#W : ℤ) - 1) := by
  classical
  have hswap : arcSum D W = ∑ u ∈ W, ∑ v ∈ W, if D.Adj v u then 1 else 0 := Finset.sum_comm
  have h2 : 2 * arcSum D W = ∑ u ∈ W, ∑ v ∈ W, if u = v then (0 : ℤ) else 1 := by
    rw [two_mul]; nth_rw 2 [hswap]; simp only [arcSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp [hD.isLoopless u]
    · rcases hD.adj_or_adj huv with h | h <;> simp [huv, h, hD.isOriented.not_adj_symm h]
  have hinner : ∀ u ∈ W, (∑ v ∈ W, if u = v then (0 : ℤ) else 1) = (#W : ℤ) - 1 := fun u hu ↦ by
    rw [← Finset.add_sum_erase _ _ hu, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
    have h1 : ∀ v ∈ W.erase u, (if u = v then (0 : ℤ) else 1) = 1 :=
      fun v hv ↦ by simp [(Finset.ne_of_mem_erase hv).symm]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem hu]
    have := Finset.card_pos.mpr ⟨u, hu⟩; omega
  rw [h2, Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]

private lemma eight_mul_ordTriSum_le {α : Type*} {D : Digraph α}
    [DecidableRel D.Adj] (hD : D.IsTournament) (W : Finset α) :
    8 * ordTriSum D W ≤ (#W : ℤ) * ((#W : ℤ) - 1) * ((#W : ℤ) + 1) := by
  classical
  let mZ : ℤ := (#W : ℤ)
  let f : α → α → ℤ := fun x y ↦ if D.Adj x y then 1 else 0
  let deg : α → ℤ := fun u ↦ ∑ v ∈ W, f u v
  have hS1 : 2 * (∑ u ∈ W, deg u) = mZ * (mZ - 1) := two_mul_arcSum_eq hD W
  have hf_opp : ∀ x y : α, x ≠ y → f y x = 1 - f x y := fun x y hne ↦ by
    rcases hD.adj_or_adj hne with h | h <;> simp [f, h, hD.isOriented.not_adj_symm h]
  have hpt : ∀ a b c : α, f a b * f b c * f c a + f b a * f c b * f a c =
      (if a ≠ b ∧ b ≠ c ∧ a ≠ c then (1 : ℤ) else 0) -
      f a b * f a c * (if b ≠ c then 1 else 0) - f b c * f b a * (if c ≠ a then 1 else 0) -
      f c a * f c b * (if a ≠ b then 1 else 0) := fun a b c ↦ by
    by_cases hab : a = b
    · subst hab; simp [f, hD.isLoopless a]
    · by_cases hbc : b = c
      · subst hbc; simp [f, hD.isLoopless b]
      · by_cases hac : a = c
        · subst hac; simp [f, hD.isLoopless a]
        · simp only [hab, hbc, hac, Ne.symm hac, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
            hf_opp a b hab, hf_opp b c hbc, hf_opp c a (Ne.symm hac)]; ring
  have hord_eq : ordTriSum D W = ∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, f a b * f b c * f c a :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by
      by_cases h1 : D.Adj a b <;> by_cases h2 : D.Adj b c <;> by_cases h3 : D.Adj c a <;>
        simp [f, h1, h2, h3]
  have hord_rev : (∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, f b a * f c b * f a c) = ordTriSum D W := by
    rw [hord_eq]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hdist_sum : (∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W,
      if a ≠ b ∧ b ≠ c ∧ a ≠ c then (1 : ℤ) else 0) = mZ * (mZ - 1) * (mZ - 2) := by
    have hc_sum : ∀ a ∈ W, ∀ b ∈ W, (∑ c ∈ W, if a ≠ b ∧ b ≠ c ∧ a ≠ c then (1 : ℤ) else 0) =
        if a ≠ b then mZ - 2 else 0 := fun a ha b hb ↦ by
      by_cases hab : a = b
      · simp [hab]
      · simp only [ne_eq, hab, not_false_eq_true, true_and, ↓reduceIte]
        have hb' : b ∈ W.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
        rw [← Finset.add_sum_erase _ _ ha, ite_eq_right_iff.mpr (fun h ↦ absurd rfl h.2), zero_add,
          ← Finset.add_sum_erase _ _ hb']
        simp only [not_true_eq_false, false_and, ↓reduceIte, zero_add]
        have hfn : ∀ c ∈ (W.erase a).erase b, (if ¬b = c ∧ ¬a = c then (1 : ℤ) else 0) = 1 :=
          fun c hc ↦ by
            obtain ⟨hcb, hca⟩ := Finset.mem_erase.mp hc
            simp [Ne.symm hcb, Ne.symm (Finset.mem_erase.mp hca).1]
        rw [Finset.sum_congr rfl hfn, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
        have := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩; dsimp [mZ]; omega
    have hb_sum : ∀ a ∈ W, (∑ b ∈ W, if a ≠ b then mZ - 2 else 0) =
        (mZ - 1) * (mZ - 2) := fun a ha ↦ by
      rw [← Finset.add_sum_erase _ _ ha]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      have hfn : ∀ b ∈ W.erase a, (if a ≠ b then mZ - 2 else 0) = mZ - 2 :=
        fun b hb ↦ by simp [(Finset.ne_of_mem_erase hb).symm]
      rw [Finset.sum_congr rfl hfn, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem ha]
      have := Finset.card_pos.mpr ⟨a, ha⟩
      rw [show ((#W - 1 : ℕ) : ℤ) = mZ - 1 by dsimp [mZ]; omega]
    rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl (hc_sum a ha),
      Finset.sum_congr rfl hb_sum, Finset.sum_const, nsmul_eq_mul]; dsimp [mZ]; ring
  have hdeg_pair : ∀ u ∈ W, (∑ b ∈ W, ∑ c ∈ W, f u b * f u c * (if b ≠ c then 1 else 0)) =
      deg u * (deg u - 1) := fun u _ ↦ by
    have hdiag : ∀ b ∈ W, (∑ c ∈ W, f u b * f u c * (if b ≠ c then 1 else 0)) =
        f u b * deg u - f u b := fun b hb ↦ by
      rw [← Finset.add_sum_erase _ _ hb]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
      have hfn : ∀ c ∈ W.erase b, f u b * f u c * (if b ≠ c then 1 else 0) = f u b * f u c :=
        fun c hc ↦ by simp [(Finset.ne_of_mem_erase hc).symm]
      rw [Finset.sum_congr rfl hfn, ← Finset.mul_sum]
      have hdeg_split : deg u = f u b + ∑ c ∈ W.erase b, f u c :=
        (Finset.add_sum_erase W (f u) hb).symm
      have hfb_sq : f u b * f u b = f u b := by by_cases h : D.Adj u b <;> simp [f, h]
      have hmul := congrArg (f u b * ·) hdeg_split
      rw [mul_add, hfb_sq] at hmul; linarith
    rw [Finset.sum_congr rfl hdiag, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  have hp1 : (∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, f a b * f a c * (if b ≠ c then 1 else 0)) =
      ∑ u ∈ W, deg u * (deg u - 1) := Finset.sum_congr rfl hdeg_pair
  have hp2 : (∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, f b c * f b a * (if c ≠ a then 1 else 0)) =
      ∑ u ∈ W, deg u * (deg u - 1) :=
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans
      (Finset.sum_congr rfl hdeg_pair)
  have hp3 : (∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, f c a * f c b * (if a ≠ b then 1 else 0)) =
      ∑ u ∈ W, deg u * (deg u - 1) :=
    ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl hdeg_pair)
  have h2ord : 2 * ordTriSum D W = mZ * (mZ - 1) * (mZ - 2) -
      3 * (∑ u ∈ W, deg u * (deg u - 1)) := by
    have hsum_pt : (∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, (f a b * f b c * f c a + f b a * f c b * f a c)) =
        ∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, ((if a ≠ b ∧ b ≠ c ∧ a ≠ c then (1 : ℤ) else 0) -
          f a b * f a c * (if b ≠ c then 1 else 0) - f b c * f b a * (if c ≠ a then 1 else 0) -
          f c a * f c b * (if a ≠ b then 1 else 0)) :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ hpt a b c
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_pt
    rw [← hord_eq, hord_rev, hdist_sum, hp1, hp2, hp3] at hsum_pt; linarith
  have hsq : 0 ≤ ∑ u ∈ W, (2 * deg u - (mZ - 1)) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq_exp : (∑ u ∈ W, (2 * deg u - (mZ - 1)) ^ 2) =
      4 * (∑ u ∈ W, deg u * (deg u - 1)) + (4 - 4 * (mZ - 1)) * (∑ u ∈ W, deg u) +
        mZ * (mZ - 1) ^ 2 := by
    have hfn : ∀ u ∈ W, (2 * deg u - (mZ - 1)) ^ 2 =
        4 * (deg u * (deg u - 1)) + (4 - 4 * (mZ - 1)) * deg u + (mZ - 1) ^ 2 := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hfn, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have h4deg : 4 * ∑ u ∈ W, deg u * (deg u - 1) ≥ mZ * (mZ - 1) * (mZ - 3) := by
    have hmul := hsq.trans_eq hsq_exp
    have h2S : 2 * ((4 - 4 * (mZ - 1)) * ∑ u ∈ W, deg u) =
        (4 - 4 * (mZ - 1)) * (mZ * (mZ - 1)) := by rw [mul_left_comm, hS1]
    linarith
  change 8 * ordTriSum D W ≤ mZ * (mZ - 1) * (mZ + 1)
  linarith

private lemma paleyQR11_arcSet_card :
    #((Finset.univ ×ˢ Finset.univ : Finset (ZMod 11 × ZMod 11)).filter
      fun e ↦ paleyQR11.Adj e.1 e.2) = 55 := by decide

private lemma paleyQR11_arc_third_sum (e : ZMod 11 × ZMod 11) (he : paleyQR11.Adj e.1 e.2) :
    (∑ c : ZMod 11, if paleyQR11.Adj e.2 c ∧ paleyQR11.Adj c e.1 then (1 : ℤ) else 0) = 3 := by
  have hshift : ∀ d ∈ qr11Residues,
      (∑ z : ZMod 11, if (d ≠ z ∧ z - d ∈ qr11Residues) ∧ (z ≠ 0 ∧ -z ∈ qr11Residues)
        then (1 : ℤ) else 0) = 3 := by decide
  rw [← hshift (e.2 - e.1) he.2]
  refine Fintype.sum_equiv (Equiv.subRight e.1) _ _ fun c ↦ ?_
  have h1 : (e.2 - e.1 ≠ c - e.1 ∧ (c - e.1) - (e.2 - e.1) ∈ qr11Residues) ↔
      paleyQR11.Adj e.2 c := by
    simp only [paleyQR11, ne_eq, sub_left_inj]
    exact and_congr_right fun _ ↦ by rw [show c - e.1 - (e.2 - e.1) = c - e.2 by ring]
  have h2 : (c - e.1 ≠ 0 ∧ -(c - e.1) ∈ qr11Residues) ↔ paleyQR11.Adj c e.1 := by
    simp only [paleyQR11, sub_ne_zero]
    exact and_congr_right fun _ ↦ by rw [show -(c - e.1) = e.1 - c by ring]
  simp only [Equiv.subRight_apply, h1, h2]

private lemma paleyQR11_ordTriSum_univ : ordTriSum paleyQR11 Finset.univ = 165 := by
  have ha0 : ∀ a : ZMod 11, (∑ b : ZMod 11, ∑ c : ZMod 11,
      if paleyQR11.Adj a b ∧ paleyQR11.Adj b c ∧ paleyQR11.Adj c a then (1 : ℤ) else 0) =
      (∑ b : ZMod 11, if paleyQR11.Adj a b then (3 : ℤ) else 0) := fun a ↦
    Finset.sum_congr rfl fun b _ ↦ by
      by_cases hab : paleyQR11.Adj a b
      · simp only [hab, true_and, ↓reduceIte]; exact paleyQR11_arc_third_sum (a, b) hab
      · simp [hab]
  have hout : ∀ a : ZMod 11, (∑ b : ZMod 11, if paleyQR11.Adj a b then (3 : ℤ) else 0) = 15 := by
    decide
  change ∑ a : ZMod 11, _ = 165; simp_rw [ha0, hout]; decide

/-- In `paleyQR11`, every ordered partition `P` with at least two parts satisfies
`(externalForwardArcs paleyQR11 P).ncard < 2 * (externalBackwardArcs paleyQR11 P).ncard`. -/
theorem paleyQR11_externalForwardArcs_lt_two_mul (σ : LinearOrder (ZMod 11))
    (P : OrderedPartition (ZMod 11) σ) (hlen : 2 ≤ P.parts.length) :
    (externalForwardArcs paleyQR11 P).ncard < 2 * (externalBackwardArcs paleyQR11 P).ncard := by
  classical
  let k := P.parts.length
  let W : Fin k → Finset (ZMod 11) := fun i ↦ (Set.toFinite (P.parts[i.val]'i.isLt)).toFinset
  have hW_pos : ∀ i : Fin k, 1 ≤ #(W i) := fun i ↦ by
    obtain ⟨z, hz⟩ := P.parts_nonempty _ (List.getElem_mem i.isLt)
    exact Finset.card_pos.mpr ⟨z, (Set.toFinite _).mem_toFinset.mpr hz⟩
  have hW_disj : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint W :=
    fun i _ j _ hne ↦ Finset.disjoint_left.mpr fun x hxi hxj ↦
      Set.disjoint_left.mp (P.disjoint_of_ne i.isLt j.isLt (Fin.val_ne_of_ne hne))
        ((Set.toFinite _).mem_toFinset.mp hxi) ((Set.toFinite _).mem_toFinset.mp hxj)
  have hW_sum : ∑ i : Fin k, #(W i) = 11 := by
    rw [← Finset.card_biUnion hW_disj]
    have huniv : Finset.univ.biUnion W = (Finset.univ : Finset (ZMod 11)) := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ trivial,
        fun _ ↦ ⟨P.partIdx x, (Set.toFinite _).mem_toFinset.mpr (P.mem_parts_partIdx x)⟩⟩
    rw [huniv]; decide
  have hW_le10 : ∀ i : Fin k, #(W i) ≤ 10 := fun i ↦ by
    obtain ⟨j, hji⟩ : ∃ j : Fin k, j ≠ i := if hi0 : i.val = 0 then
        ⟨⟨1, hlen⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      else ⟨⟨0, by omega⟩, fun h ↦ hi0 (congrArg Fin.val h).symm⟩
    have hle := Finset.add_le_sum (f := fun t : Fin k ↦ #(W t)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i) (Finset.mem_univ j) hji.symm
    have hj1 := hW_pos j; omega
  let AI := (Set.toFinite (internalArcs paleyQR11 P)).toFinset
  let FE := (Set.toFinite (externalForwardArcs paleyQR11 P)).toFinset
  let BE := (Set.toFinite (externalBackwardArcs paleyQR11 P)).toFinset
  have hAI_eq : (#AI : ℤ) = ∑ i : Fin k, arcSum paleyQR11 (W i) := by
    have hset : AI = Finset.univ.biUnion fun i : Fin k ↦
        ((W i) ×ˢ (W i)).filter fun e ↦ paleyQR11.Adj e.1 e.2 := by
      ext ⟨u, v⟩; simp only [AI, Set.Finite.mem_toFinset, mem_internalArcs_iff_partIdx_eq,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨hadj, heq⟩ ↦ ⟨P.partIdx u,
          ⟨⟨(Set.toFinite _).mem_toFinset.mpr (P.mem_parts_partIdx u),
            (Set.toFinite _).mem_toFinset.mpr (heq ▸ P.mem_parts_partIdx v)⟩, hadj⟩⟩,
        fun ⟨i, ⟨⟨hu, hv⟩, hadj⟩⟩ ↦ ⟨hadj,
          (P.partIdx_eq_iff.mpr ((Set.toFinite _).mem_toFinset.mp hu)).trans
            (P.partIdx_eq_iff.mpr ((Set.toFinite _).mem_toFinset.mp hv)).symm⟩⟩
    have hd : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
        (fun i : Fin k ↦ ((W i) ×ˢ (W i)).filter fun e ↦ paleyQR11.Adj e.1 e.2) :=
      fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun e hei hej ↦
        Finset.disjoint_left.mp (hW_disj (Finset.mem_univ i) (Finset.mem_univ j) hij)
          (Finset.mem_product.mp (Finset.mem_filter.mp hei).1).1
          (Finset.mem_product.mp (Finset.mem_filter.mp hej).1).1
    rw [hset, Finset.card_biUnion hd, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [arcSum, Finset.card_filter, Finset.sum_product, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  have h8_sum : 8 * (∑ i : Fin k, ordTriSum paleyQR11 (W i)) ≤ 22 * (#AI : ℤ) := by
    rw [Finset.mul_sum, hAI_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h8 := eight_mul_ordTriSum_le isTournament_paleyQR11 (W i)
    rw [← two_mul_arcSum_eq isTournament_paleyQR11 (W i)] at h8
    have hm10 : (#(W i) : ℤ) ≤ 10 := Int.ofNat_le.mpr (hW_le10 i)
    have hnn : 0 ≤ arcSum paleyQR11 (W i) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> omega
    nlinarith
  have harc_part : #AI + #FE + #BE = 55 := by
    have hd_FB : Disjoint FE BE := Finset.disjoint_left.mpr fun e hf hb ↦
      Set.disjoint_left.mp (disjoint_backwardArcs_forwardArcs paleyQR11 σ)
        ((Set.toFinite _).mem_toFinset.mp hb).2 ((Set.toFinite _).mem_toFinset.mp hf).2
    have hd_IE : Disjoint AI (FE ∪ BE) := Finset.disjoint_left.mpr fun e hi hfb ↦ by
      have heE : e ∈ externalArcs paleyQR11 P := by
        rw [externalArcs_eq_union]
        exact (Finset.mem_union.mp hfb).imp (Set.toFinite _).mem_toFinset.mp
          (Set.toFinite _).mem_toFinset.mp
      exact Set.disjoint_left.mp (disjoint_internalArcs_externalArcs paleyQR11 P)
        ((Set.toFinite _).mem_toFinset.mp hi) heE
    have hu_eq : AI ∪ (FE ∪ BE) =
        (Finset.univ ×ˢ Finset.univ).filter fun e ↦ paleyQR11.Adj e.1 e.2 := by
      ext e; simp only [Finset.mem_union, AI, FE, BE, Set.Finite.mem_toFinset, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and]
      rw [← Set.mem_union, ← externalArcs_eq_union, ← Set.mem_union,
        internalArcs_union_externalArcs, Digraph.mem_arcSet_iff]
    have hc := congrArg Finset.card hu_eq
    rw [Finset.card_union_of_disjoint hd_IE, Finset.card_union_of_disjoint hd_FB,
      paleyQR11_arcSet_card] at hc; omega
  have hcov_tri : 165 ≤ (∑ i : Fin k, ordTriSum paleyQR11 (W i)) + 9 * (#BE : ℤ) := by
    let ind : Prop → ℤ := fun Q ↦ @ite ℤ Q (Classical.propDecidable Q) 1 0
    have hind0 : ∀ Q, 0 ≤ ind Q := fun Q ↦ by dsimp [ind]; split_ifs <;> omega
    have hBE_mem : ∀ x y : ZMod 11, paleyQR11.Adj x y → P.partIdx y < P.partIdx x →
        (x, y) ∈ BE := fun x y h1 h2 ↦ (Set.toFinite _).mem_toFinset.mpr
      ((mem_externalBackwardArcs_iff_partIdx_lt (e := (x, y))).mpr ⟨h1, h2⟩)
    have hpt : ∀ a b c : ZMod 11,
        ind (paleyQR11.Adj a b ∧ paleyQR11.Adj b c ∧ paleyQR11.Adj c a) ≤
          (∑ i : Fin k, ind (a ∈ W i ∧ b ∈ W i ∧ c ∈ W i ∧
              paleyQR11.Adj a b ∧ paleyQR11.Adj b c ∧ paleyQR11.Adj c a)) +
          ind ((a, b) ∈ BE ∧ paleyQR11.Adj b c ∧ paleyQR11.Adj c a) +
          ind ((b, c) ∈ BE ∧ paleyQR11.Adj c a ∧ paleyQR11.Adj a b) +
          ind ((c, a) ∈ BE ∧ paleyQR11.Adj a b ∧ paleyQR11.Adj b c) := fun a b c ↦ by
      have hnn0 : 0 ≤ ∑ i : Fin k, ind (a ∈ W i ∧ b ∈ W i ∧ c ∈ W i ∧
          paleyQR11.Adj a b ∧ paleyQR11.Adj b c ∧ paleyQR11.Adj c a) :=
        Finset.sum_nonneg fun _ _ ↦ hind0 _
      have hb1 := hind0 ((a, b) ∈ BE ∧ paleyQR11.Adj b c ∧ paleyQR11.Adj c a)
      have hb2 := hind0 ((b, c) ∈ BE ∧ paleyQR11.Adj c a ∧ paleyQR11.Adj a b)
      have hb3 := hind0 ((c, a) ∈ BE ∧ paleyQR11.Adj a b ∧ paleyQR11.Adj b c)
      by_cases htri : paleyQR11.Adj a b ∧ paleyQR11.Adj b c ∧ paleyQR11.Adj c a
      · rcases htri with ⟨hab, hbc, hca⟩
        have hlhs : ind (paleyQR11.Adj a b ∧ paleyQR11.Adj b c ∧ paleyQR11.Adj c a) = 1 := by
          simp [ind, hab, hbc, hca]
        by_cases hall : P.partIdx a = P.partIdx b ∧ P.partIdx b = P.partIdx c
        · have hi_one : 1 ≤ ∑ i : Fin k, ind (a ∈ W i ∧ b ∈ W i ∧ c ∈ W i ∧
              paleyQR11.Adj a b ∧ paleyQR11.Adj b c ∧ paleyQR11.Adj c a) := by
            refine Finset.single_le_sum (fun _ _ ↦ hind0 _) (Finset.mem_univ (P.partIdx a))
              |>.trans' ?_
            have haW : a ∈ W (P.partIdx a) :=
              (Set.toFinite _).mem_toFinset.mpr (P.mem_parts_partIdx a)
            have hbW : b ∈ W (P.partIdx a) :=
              (Set.toFinite _).mem_toFinset.mpr (hall.1 ▸ P.mem_parts_partIdx b)
            have hcW : c ∈ W (P.partIdx a) :=
              (Set.toFinite _).mem_toFinset.mpr ((hall.1.trans hall.2) ▸ P.mem_parts_partIdx c)
            simp [ind, haW, hbW, hcW, hab, hbc, hca]
          linarith
        · have hex_back : P.partIdx b < P.partIdx a ∨ P.partIdx c < P.partIdx b ∨
              P.partIdx a < P.partIdx c := by
            by_contra hnone; push Not at hnone
            exact hall ⟨le_antisymm hnone.1 (le_trans hnone.2.1 hnone.2.2),
              le_antisymm hnone.2.1 (le_trans hnone.2.2 hnone.1)⟩
          rcases hex_back with hba | hcb | hac
          · have h1 : ind ((a, b) ∈ BE ∧ paleyQR11.Adj b c ∧ paleyQR11.Adj c a) = 1 := by
              simp [ind, hBE_mem a b hab hba, hbc, hca]
            linarith
          · have h1 : ind ((b, c) ∈ BE ∧ paleyQR11.Adj c a ∧ paleyQR11.Adj a b) = 1 := by
              simp [ind, hBE_mem b c hbc hcb, hca, hab]
            linarith
          · have h1 : ind ((c, a) ∈ BE ∧ paleyQR11.Adj a b ∧ paleyQR11.Adj b c) = 1 := by
              simp [ind, hBE_mem c a hca hac, hab, hbc]
            linarith
      · have hlhs : ind (paleyQR11.Adj a b ∧ paleyQR11.Adj b c ∧ paleyQR11.Adj c a) = 0 := by
          simp [ind, htri]
        linarith
    have hord_ind : ∀ S : Finset (ZMod 11), ordTriSum paleyQR11 S =
        ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
          ind (paleyQR11.Adj a b ∧ paleyQR11.Adj b c ∧ paleyQR11.Adj c a) :=
      fun S ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ by
          by_cases h : paleyQR11.Adj a b ∧ paleyQR11.Adj b c ∧ paleyQR11.Adj c a <;> simp [ind, h]
    have hsum_le : ordTriSum paleyQR11 Finset.univ ≤
        (∑ a : ZMod 11, ∑ b : ZMod 11, ∑ c : ZMod 11, ∑ i : Fin k,
          ind (a ∈ W i ∧ b ∈ W i ∧ c ∈ W i ∧
            paleyQR11.Adj a b ∧ paleyQR11.Adj b c ∧ paleyQR11.Adj c a)) +
        (∑ a : ZMod 11, ∑ b : ZMod 11, ∑ c : ZMod 11,
          ind ((a, b) ∈ BE ∧ paleyQR11.Adj b c ∧ paleyQR11.Adj c a)) +
        (∑ a : ZMod 11, ∑ b : ZMod 11, ∑ c : ZMod 11,
          ind ((b, c) ∈ BE ∧ paleyQR11.Adj c a ∧ paleyQR11.Adj a b)) +
        (∑ a : ZMod 11, ∑ b : ZMod 11, ∑ c : ZMod 11,
          ind ((c, a) ∈ BE ∧ paleyQR11.Adj a b ∧ paleyQR11.Adj b c)) := by
      have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod 11))) fun a _ ↦
        Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod 11))) fun b _ ↦
          Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod 11))) fun c _ ↦ hpt a b c
      simp only [Finset.sum_add_distrib] at hle
      simpa only [hord_ind Finset.univ] using hle
    have hsub_sum : ∀ (S : Finset (ZMod 11)) (g : ZMod 11 → ℤ),
        (∑ x ∈ S, g x) = ∑ x : ZMod 11, if x ∈ S then g x else 0 := fun S g ↦ by
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
    have hpart_sum : (∑ a : ZMod 11, ∑ b : ZMod 11, ∑ c : ZMod 11, ∑ i : Fin k,
        ind (a ∈ W i ∧ b ∈ W i ∧ c ∈ W i ∧
          paleyQR11.Adj a b ∧ paleyQR11.Adj b c ∧ paleyQR11.Adj c a)) =
        ∑ i : Fin k, ordTriSum paleyQR11 (W i) := by
      trans ∑ i : Fin k, ∑ a : ZMod 11, ∑ b : ZMod 11, ∑ c : ZMod 11,
        ind (a ∈ W i ∧ b ∈ W i ∧ c ∈ W i ∧
          paleyQR11.Adj a b ∧ paleyQR11.Adj b c ∧ paleyQR11.Adj c a)
      · simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod 11)))
          (t := (Finset.univ : Finset (Fin k)))]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hord_ind (W i), hsub_sum (W i)]
        refine Fintype.sum_congr _ _ fun a ↦ ?_
        by_cases ha : a ∈ W i
        · simp only [ha, true_and, ↓reduceIte]; rw [hsub_sum (W i)]
          refine Fintype.sum_congr _ _ fun b ↦ ?_
          by_cases hb : b ∈ W i
          · simp only [hb, true_and, ↓reduceIte]; rw [hsub_sum (W i)]
            exact Fintype.sum_congr _ _ fun c ↦ by by_cases hc : c ∈ W i <;> simp [ind, hc]
          · simp [ind, hb]
        · simp [ind, ha]
    have hBE_1 : (∑ a : ZMod 11, ∑ b : ZMod 11, ∑ c : ZMod 11,
        ind ((a, b) ∈ BE ∧ paleyQR11.Adj b c ∧ paleyQR11.Adj c a)) = 3 * (#BE : ℤ) := by
      have hinner : ∀ a b : ZMod 11,
          (∑ c : ZMod 11, ind ((a, b) ∈ BE ∧ paleyQR11.Adj b c ∧ paleyQR11.Adj c a)) =
          if (a, b) ∈ BE then 3 else 0 := fun a b ↦ by
        by_cases hab : (a, b) ∈ BE
        · simp only [hab, ↓reduceIte]
          rw [← paleyQR11_arc_third_sum (a, b)
            (mem_externalBackwardArcs_iff_partIdx_lt.mp ((Set.toFinite _).mem_toFinset.mp hab)).1]
          exact Fintype.sum_congr _ _ fun c ↦ by
            by_cases hc : paleyQR11.Adj b c ∧ paleyQR11.Adj c a <;> simp [ind, hc]
        · simp [ind, hab]
      simp_rw [hinner, ← Finset.sum_product', ← Finset.sum_filter]
      have hf_eq : (Finset.univ ×ˢ Finset.univ).filter (· ∈ BE) = BE := by ext ⟨_, _⟩; simp
      rw [hf_eq, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hBE_2 : (∑ a : ZMod 11, ∑ b : ZMod 11, ∑ c : ZMod 11,
        ind ((b, c) ∈ BE ∧ paleyQR11.Adj c a ∧ paleyQR11.Adj a b)) = 3 * (#BE : ℤ) :=
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans hBE_1
    have hBE_3 : (∑ a : ZMod 11, ∑ b : ZMod 11, ∑ c : ZMod 11,
        ind ((c, a) ∈ BE ∧ paleyQR11.Adj a b ∧ paleyQR11.Adj b c)) = 3 * (#BE : ℤ) :=
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans hBE_2
    rw [paleyQR11_ordTriSum_univ, hpart_sum, hBE_1, hBE_2, hBE_3] at hsum_le; linarith
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite (externalForwardArcs paleyQR11 P)),
    Set.ncard_eq_toFinset_card _ (Set.toFinite (externalBackwardArcs paleyQR11 P))]
  change #FE < 2 * #BE; omega

/-- **No-Safe-Partition Theorem on `paleyQR11`**: for every linear order `σ`, every ordered
partition `P` of `(ZMod 11, σ)`, and every terminal set `S' : Set (ZMod 11)`, if `P` is `S'`-safe
then `externalBackwardArcs paleyQR11 P = ∅`. -/
theorem paleyQR11_no_certified_partition (σ : LinearOrder (ZMod 11))
    (P : OrderedPartition (ZMod 11) σ) (S' : Set (ZMod 11))
    (hsafe : IsSafePartition paleyQR11 σ P S') :
    externalBackwardArcs paleyQR11 P = ∅ := by
  classical
  by_contra hne_empty
  obtain ⟨e₀, he₀⟩ := Set.nonempty_iff_ne_empty.mpr hne_empty
  have hlen : 2 ≤ P.parts.length := by
    have hlt := (mem_externalBackwardArcs_iff_partIdx_lt.mp he₀).2
    have h2 := (P.partIdx e₀.1).isLt; omega
  have hlt_FE := paleyQR11_externalForwardArcs_lt_two_mul σ P hlen
  obtain ⟨_, cert, hcert, hdisj⟩ := hsafe
  let BE := (Set.toFinite (externalBackwardArcs paleyQR11 P)).toFinset
  let FE := (Set.toFinite (externalForwardArcs paleyQR11 P)).toFinset
  let cf : ZMod 11 × ZMod 11 → Finset (ZMod 11 × ZMod 11) :=
    fun f ↦ (finite_pathArcSet (cert f)).toFinset
  have hcf_disj : (BE : Set (ZMod 11 × ZMod 11)).PairwiseDisjoint cf := fun f₁ hf₁ f₂ hf₂ hne ↦
    Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ Set.disjoint_left.mp
      (hdisj ((Set.toFinite _).mem_toFinset.mp hf₁) ((Set.toFinite _).mem_toFinset.mp hf₂) hne)
      ((finite_pathArcSet _).mem_toFinset.mp ha₁) ((finite_pathArcSet _).mem_toFinset.mp ha₂)
  have hcf_sub : BE.biUnion cf ⊆ FE := fun a ha ↦ by
    obtain ⟨f, hf, haf⟩ := Finset.mem_biUnion.mp ha
    have hc := hcert f ((Set.toFinite _).mem_toFinset.mp hf)
    exact (Set.toFinite _).mem_toFinset.mpr
      ((isChain_iff_pathArcSet_subset.mp hc.2.1.1.isChain)
        ((finite_pathArcSet _).mem_toFinset.mp haf))
  have h2le : 2 * #BE ≤ #FE := calc
    2 * #BE = ∑ _f ∈ BE, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ f ∈ BE, #(cf f) := Finset.sum_le_sum fun f hf ↦ by
        rw [← Set.ncard_eq_toFinset_card _ (finite_pathArcSet (cert f))]
        exact (hcert f ((Set.toFinite _).mem_toFinset.mp hf)).two_le_ncard_pathArcSet
          isTournament_paleyQR11.isOriented
    _ = #(BE.biUnion cf) := (Finset.card_biUnion hcf_disj).symm
    _ ≤ #FE := Finset.card_le_card hcf_sub
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite (externalForwardArcs paleyQR11 P)),
    Set.ncard_eq_toFinset_card _ (Set.toFinite (externalBackwardArcs paleyQR11 P))] at hlt_FE
  change #FE < 2 * #BE at hlt_FE; omega

private lemma mem_pathArcSet_map {W V : Type*} (ι : W → V) {a : W × W} {L : List W}
    (ha : a ∈ pathArcSet L) : (ι a.1, ι a.2) ∈ pathArcSet (L.map ι) := by
  induction L with
  | nil => simp at ha
  | cons x xs ih => cases xs with
    | nil => simp at ha
    | cons y ys =>
      rcases Set.mem_insert_iff.mp ha with rfl | hr
      exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ (ih hr)]

/-- Pullback of an `$S'$-safe` ordered partition along an injective induced-subdigraph embedding
whose image traps directed `DV`-paths from `ι v` to `ι u`. -/
theorem pullback_safe_partition {W V : Type*} {ι : W → V} (hι : Function.Injective ι)
    {DW : Digraph W} {DV : Digraph V} (hadj : ∀ u v : W, DW.Adj u v ↔ DV.Adj (ι u) (ι v))
    (htrap : ∀ u v : W, ∀ c : List V, c.IsChain DV.Adj → c.head? = some (ι v) →
      c.getLast? = some (ι u) → ∀ z ∈ c, z ∈ Set.range ι)
    (σ : LinearOrder V) (P : OrderedPartition V σ) (S' : Set V)
    (hsafe : IsSafePartition DV σ P S') {u₀ v₀ : W}
    (he₀ : (ι u₀, ι v₀) ∈ externalBackwardArcs DV P) :
    ∃ (σW : LinearOrder W) (PW : OrderedPartition W σW),
      IsSafePartition DW σW PW (ι ⁻¹' S') ∧ (u₀, v₀) ∈ externalBackwardArcs DW PW := by
  classical
  let _ : LinearOrder V := σ; let σW : LinearOrder W := LinearOrder.lift' ι hι
  let PW : OrderedPartition W σW :=
    { parts := P.parts.filterMap fun U ↦ if (ι ⁻¹' U).Nonempty then some (ι ⁻¹' U) else none
      parts_nonempty := fun UW hUW ↦ by
        obtain ⟨U, _, hif⟩ := List.mem_filterMap.mp hUW
        split_ifs at hif with hne; exact Option.some.inj hif ▸ hne
      mem_parts := fun w ↦ by
        obtain ⟨U, hU, hwU⟩ := P.mem_parts (ι w)
        exact ⟨ι ⁻¹' U, List.mem_filterMap.mpr
          ⟨U, hU, ite_eq_left_iff.mpr fun h ↦ absurd ⟨w, hwU⟩ h⟩, hwU⟩
      lt_of_index_lt := fun i j hi hj hij x y hx hy ↦ by
        have hpw : P.parts.Pairwise (fun U₁ U₂ ↦ ∀ x ∈ U₁, ∀ y ∈ U₂, σ.lt x y) :=
          List.pairwise_iff_getElem.mpr fun i j hi hj hij x hx y hy ↦
            P.lt_of_index_lt hi hj hij hx hy
        have hfm : ∀ L : List (Set V),
            L.Pairwise (fun U₁ U₂ ↦ ∀ x ∈ U₁, ∀ y ∈ U₂, σ.lt x y) →
            (L.filterMap fun U ↦ if (ι ⁻¹' U).Nonempty then some (ι ⁻¹' U) else none).Pairwise
              (fun W₁ W₂ ↦ ∀ x ∈ W₁, ∀ y ∈ W₂, σW.lt x y) := fun L ↦ by
          induction L with
          | nil => simp
          | cons U Us ih =>
            intro hL; obtain ⟨hrel, hUs⟩ := List.pairwise_cons.mp hL
            rw [List.filterMap_cons]; split_ifs with hne
            · refine List.pairwise_cons.mpr ⟨fun W₂ hW₂ x hx y hy ↦ ?_, ih hUs⟩
              obtain ⟨U₂, hU₂, hif₂⟩ := List.mem_filterMap.mp hW₂
              split_ifs at hif₂ with hne₂; cases hif₂; exact hrel U₂ hU₂ (ι x) hx (ι y) hy
            · exact ih hUs
        exact (List.pairwise_iff_getElem.mp (hfm P.parts hpw)) i j hi hj hij x hx y hy }
  have hext_iff : ∀ u v : W,
      (u, v) ∈ externalArcs DW PW ↔ (ι u, ι v) ∈ externalArcs DV P := fun u v ↦ by
    simp only [mem_externalArcs_iff, hadj u v]; refine and_congr_right fun _ ↦ ?_
    exact ⟨fun h U hU ⟨hu, hv⟩ ↦ h (ι ⁻¹' U) (List.mem_filterMap.mpr
        ⟨U, hU, ite_eq_left_iff.mpr fun hne ↦ absurd ⟨u, hu⟩ hne⟩) ⟨hu, hv⟩,
      fun h UW hUW ⟨hu, hv⟩ ↦ by
        obtain ⟨U, hU, hif⟩ := List.mem_filterMap.mp hUW
        split_ifs at hif with hne; cases hif; exact h U hU ⟨hu, hv⟩⟩
  have hback_map : ∀ u v : W, (u, v) ∈ externalBackwardArcs DW PW ↔
      (ι u, ι v) ∈ externalBackwardArcs DV P := fun u v ↦ by
    simp only [mem_externalBackwardArcs_iff, hext_iff u v]; rfl
  have hfwd_map : ∀ u v : W, (u, v) ∈ externalForwardArcs DW PW ↔
      (ι u, ι v) ∈ externalForwardArcs DV P := fun u v ↦ by
    simp only [mem_externalForwardArcs_iff, hext_iff u v]; rfl
  obtain ⟨_, cert, hcert, hdisj⟩ := hsafe
  let inv : V → W := fun z ↦ if hz : z ∈ Set.range ι then Classical.choose hz else u₀
  have hinv_ι : ∀ w : W, inv (ι w) = w := fun w ↦ by
    simp only [inv, Set.mem_range_self, ↓reduceDIte]
    exact hι (Classical.choose_spec (Set.mem_range_self w))
  have hmap_id : ∀ {L : List V}, (∀ z ∈ L, ι (inv z) = z) → (L.map inv).map ι = L := fun {L} ↦ by
    induction L with
    | nil => simp
    | cons z zs ih =>
      simp only [List.mem_cons, forall_eq_or_imp, List.map_cons]
      exact fun ⟨hz, hzs⟩ ↦ congrArg₂ List.cons hz (ih hzs)
  let certW : (W × W) → List W := fun e ↦ (cert (ι e.1, ι e.2)).map inv
  have hback_id : ∀ e ∈ externalBackwardArcs DW PW,
      (certW e).map ι = cert (ι e.1, ι e.2) := fun e he ↦ by
    obtain ⟨_, ⟨hpath, hhead, hlast⟩, _⟩ := hcert (ι e.1, ι e.2) ((hback_map e.1 e.2).mp he)
    have hch_DV : (cert (ι e.1, ι e.2)).IsChain DV.Adj := isChain_iff_pathArcSet_subset.mpr
      ((isChain_iff_pathArcSet_subset.mp hpath.isChain).trans
        (Set.inter_subset_left.trans fun _ h ↦ h.1))
    have hrng := htrap e.1 e.2 _ hch_DV hhead hlast
    exact hmap_id fun z hz ↦ by
      simp only [inv, hrng z hz, ↓reduceDIte]; exact Classical.choose_spec (hrng z hz)
  refine ⟨σW, PW, ⟨Set.inter_subset_right, certW, fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩,
    (hback_map u₀ v₀).mpr he₀⟩
  · obtain ⟨_, ⟨hpath, hhead, hlast⟩, s, hsS', hs_mem⟩ :=
      hcert (ι e.1, ι e.2) ((hback_map e.1 e.2).mp he)
    have hmap_back := hback_id e he
    have hne_W : certW e ≠ [] := fun h ↦ hpath.ne_nil (by rw [← hmap_back, h]; rfl)
    have hch_W : (certW e).IsChain (Digraph.ofArcSet (externalForwardArcs DW PW)).Adj := by
      rw [isChain_iff_pathArcSet_subset]; intro a ha
      exact (hfwd_map a.1 a.2).mpr
        ((isChain_iff_pathArcSet_subset.mp hpath.isChain) (hmap_back ▸ mem_pathArcSet_map ι ha))
    have hch_DV : (cert (ι e.1, ι e.2)).IsChain DV.Adj := isChain_iff_pathArcSet_subset.mpr
      ((isChain_iff_pathArcSet_subset.mp hpath.isChain).trans
        (Set.inter_subset_left.trans fun _ h ↦ h.1))
    obtain ⟨sw, hsw_eq⟩ := htrap e.1 e.2 _ hch_DV hhead hlast s hs_mem
    refine ⟨he.2, ⟨⟨hne_W, List.Nodup.of_map ι (hmap_back ▸ hpath.nodup), hch_W⟩,
      by simpa [certW, List.head?_map, hinv_ι] using congrArg (Option.map inv) hhead,
      by simpa [certW, List.getLast?_map, hinv_ι] using congrArg (Option.map inv) hlast⟩,
      sw, show ι sw ∈ S' from hsw_eq.symm ▸ hsS', ?_⟩
    simpa [certW, ← hsw_eq, hinv_ι] using List.mem_map_of_mem (f := inv) hs_mem
  · refine Set.disjoint_left.mpr fun a ha₁ ha₂ ↦ hne ?_
    have hv₁ := hback_id e₁ he₁ ▸ mem_pathArcSet_map ι ha₁
    have hv₂ := hback_id e₂ he₂ ▸ mem_pathArcSet_map ι ha₂
    have heq_ι : (ι e₁.1, ι e₁.2) = (ι e₂.1, ι e₂.2) := by
      by_contra hne_ι
      exact Set.disjoint_left.mp
        (hdisj ((hback_map e₁.1 e₁.2).mp he₁) ((hback_map e₂.1 e₂.2).mp he₂) hne_ι) hv₁ hv₂
    exact Prod.ext (hι (Prod.mk.inj heq_ι).1) (hι (Prod.mk.inj heq_ι).2)

/-- In `D₁.dijoin D₂`, directed chains starting in `Sum.inr` stay in `Sum.inr`, and directed chains
ending in `Sum.inl` stay in `Sum.inl`. -/
theorem chain_dijoin_inr_closed {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W} :
    ∀ {c : List (V ⊕ W)} (hne : c ≠ []), c.IsChain (D₁.dijoin D₂).Adj →
      (∀ z, c.head hne = .inr z → ∀ w ∈ c, w ∈ Set.range Sum.inr) ∧
      (∀ u, c.getLast hne = .inl u → ∀ w ∈ c, w ∈ Set.range Sum.inl) := by
  intro c; induction c with
  | nil => intro hne; exact absurd rfl hne
  | cons x xs ih => cases xs with
    | nil =>
      intro _ _; simp only [List.head_cons, List.getLast_singleton, List.mem_singleton]
      exact ⟨fun z hx _ hw ↦ ⟨z, (hw.trans hx).symm⟩, fun u hx _ hw ↦ ⟨u, (hw.trans hx).symm⟩⟩
    | cons y ys =>
      intro _ hch; obtain ⟨hxy, hys⟩ := List.isChain_cons_cons.mp hch
      obtain ⟨ih_inr, ih_inl⟩ := ih (List.cons_ne_nil y ys) hys
      refine ⟨fun z hx w hw ↦ ?_, fun u hlast w hw ↦ ?_⟩
      · dsimp only [List.head_cons] at hx; rcases y with u' | z'
        · rw [hx] at hxy; exact False.elim hxy
        · rcases List.mem_cons.mp hw with rfl | hw'; exacts [⟨z, hx.symm⟩, ih_inr z' rfl w hw']
      · rw [List.getLast_cons (List.cons_ne_nil y ys)] at hlast
        obtain ⟨u', hyu'⟩ := ih_inl u hlast y (List.mem_cons_self ..)
        rcases List.mem_cons.mp hw with rfl | hw'
        · rcases w with u₀ | z₀; exacts [⟨u₀, rfl⟩, by rw [← hyu'] at hxy; exact False.elim hxy]
        · exact ih_inl u hlast w hw'

/-- **Counterexample to unrepaired `obs:safe` and `lem:ter2`** (`arXiv:2503.07208v1`,
`main.tex:894-896, 919-921`): on `T_cex = paleyQR11.dijoin paleyQR11` (`22` vertices),
`S_cex = Set.univ`, and `k = 5`, we have `4 * 5 < 22 = |S_cex|`, `(T_cex, S_cex, 5)` is reduced
under RR1–RR4, and for **every** `S' ⊆ S_cex`, **every** linear order `σ`, and **every** ordered
partition `P` of `(T_cex, σ)`, if `P` is `S'`-safe then `externalBackwardArcs T_cex P = ∅`. -/
theorem qr11DijoinCounterexample :
    let T_cex := paleyQR11.dijoin paleyQR11
    let S_cex : Set (ZMod 11 ⊕ ZMod 11) := Set.univ
    let k_cex : ℤ := 5
    T_cex.IsTournament ∧ (S_cex.ncard : ℤ) = 22 ∧ 4 * k_cex < (S_cex.ncard : ℤ) ∧
    IsReducedRR1To4 T_cex S_cex k_cex ∧ IsReducedRR1To5 T_cex S_cex k_cex ∧
    (∀ (S' : Set (ZMod 11 ⊕ ZMod 11)), S' ⊆ S_cex →
      ∀ (σ : LinearOrder (ZMod 11 ⊕ ZMod 11)) (P : OrderedPartition (ZMod 11 ⊕ ZMod 11) σ),
        IsSafePartition T_cex σ P S' → externalBackwardArcs T_cex P = ∅) := by
  dsimp only; let T_cex := paleyQR11.dijoin paleyQR11
  have hT_cex : T_cex.IsTournament := isTournament_paleyQR11.dijoin isTournament_paleyQR11
  have hS_card : ((Set.univ : Set (ZMod 11 ⊕ ZMod 11)).ncard : ℤ) = 22 := by
    rw [Set.ncard_univ, Nat.card_sum, Nat.card_zmod 11]; rfl
  have htri_qr : ∀ x : ZMod 11, T_cex.IsCyclicTriangle {.inl x, .inl (x + 1), .inl (x + 2)} ∧
      T_cex.IsCyclicTriangle {.inr x, .inr (x + 1), .inr (x + 2)} := by
    have hdec : ∀ x : ZMod 11, x ≠ x + 1 ∧ x + 1 ≠ x + 2 ∧ x ≠ x + 2 ∧
        paleyQR11.Adj x (x + 1) ∧ paleyQR11.Adj (x + 1) (x + 2) ∧ paleyQR11.Adj (x + 2) x := by
      decide
    intro x; obtain ⟨hne01, hne12, hne02, ha1, ha2, ha3⟩ := hdec x
    exact ⟨⟨.inl x, .inl (x + 1), .inl (x + 2), Sum.inl_injective.ne hne01,
        Sum.inl_injective.ne hne12, Sum.inl_injective.ne hne02, rfl, ha1, ha2, ha3⟩,
      ⟨.inr x, .inr (x + 1), .inr (x + 2), Sum.inr_injective.ne hne01,
        Sum.inr_injective.ne hne12, Sum.inr_injective.ne hne02, rfl, ha1, ha2, ha3⟩⟩
  have htri_all : EveryTerminalInTriangle T_cex Set.univ := by
    rintro (x | x) _; exacts [⟨_, (htri_qr x).1, by simp⟩, ⟨_, (htri_qr x).2, by simp⟩]
  have harc_card : ∀ u v : ZMod 11, paleyQR11.Adj u v →
      #(Finset.univ.filter fun z : ZMod 11 ↦ paleyQR11.Adj v z ∧ paleyQR11.Adj z u) = 3 := by
    decide
  have hno_many : NoManySTrianglesOnArcs T_cex Set.univ 5 := by
    rintro (u | u) (v | v) huv
    · have hsub : {w : ZMod 11 ⊕ ZMod 11 | w ≠ Sum.inl u ∧ w ≠ Sum.inl v ∧
          T_cex.Adj (Sum.inl v) w ∧ T_cex.Adj w (Sum.inl u) ∧
          (Sum.inl (β := ZMod 11) u ∈ Set.univ ∨ Sum.inl (β := ZMod 11) v ∈ Set.univ ∨
            w ∈ Set.univ)} ⊆ Sum.inl '' (↑(Finset.univ.filter fun z : ZMod 11 ↦
            paleyQR11.Adj v z ∧ paleyQR11.Adj z u) : Set (ZMod 11)) := by
        rintro (z | z) ⟨_, _, hvz, hzu, _⟩; exacts [⟨z, Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hvz, hzu⟩), rfl⟩, False.elim hzu]
      have hle := (Set.ncard_le_ncard hsub).trans ((Set.ncard_image_le
        (Finset.finite_toSet _)).trans (by rw [Set.ncard_coe_finset, harc_card u v huv]))
      omega
    · have hemp' : {w : ZMod 11 ⊕ ZMod 11 | w ≠ Sum.inl u ∧ w ≠ Sum.inr v ∧
          T_cex.Adj (Sum.inr v) w ∧ T_cex.Adj w (Sum.inl u) ∧
          (Sum.inl (β := ZMod 11) u ∈ Set.univ ∨ Sum.inr (α := ZMod 11) v ∈ Set.univ ∨
            w ∈ Set.univ)} = ∅ := by ext (z | z) <;> simp [T_cex]
      rw [hemp', Set.ncard_empty]; omega
    · exact False.elim huv
    · have hsub : {w : ZMod 11 ⊕ ZMod 11 | w ≠ Sum.inr u ∧ w ≠ Sum.inr v ∧
          T_cex.Adj (Sum.inr v) w ∧ T_cex.Adj w (Sum.inr u) ∧
          (Sum.inr (α := ZMod 11) u ∈ Set.univ ∨ Sum.inr (α := ZMod 11) v ∈ Set.univ ∨
            w ∈ Set.univ)} ⊆ Sum.inr '' (↑(Finset.univ.filter fun z : ZMod 11 ↦
            paleyQR11.Adj v z ∧ paleyQR11.Adj z u) : Set (ZMod 11)) := by
        rintro (z | z) ⟨_, _, hvz, hzu, _⟩; exacts [False.elim hvz, ⟨z, Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hvz, hzu⟩), rfl⟩]
      have hle := (Set.ncard_le_ncard hsub).trans ((Set.ncard_image_le
        (Finset.finite_toSet _)).trans (by rw [Set.ncard_coe_finset, harc_card u v huv]))
      omega
  have hRR14 : IsReducedRR1To4 T_cex Set.univ 5 :=
    ⟨by omega, htri_all, hno_many, Set.toFinite _, by rw [hS_card]; omega⟩
  have hno_safe : ∀ (S' : Set (ZMod 11 ⊕ ZMod 11)), S' ⊆ Set.univ →
      ∀ (σ : LinearOrder (ZMod 11 ⊕ ZMod 11)) (P : OrderedPartition (ZMod 11 ⊕ ZMod 11) σ),
        IsSafePartition T_cex σ P S' → externalBackwardArcs T_cex P = ∅ := by
    intro S' _ σ P hsafe; by_contra hne_empty
    obtain ⟨⟨x₀, y₀⟩, he₀⟩ := Set.nonempty_iff_ne_empty.mpr hne_empty
    have ⟨_, cert, hcert, _⟩ := hsafe
    obtain ⟨_, ⟨hpath₀, hhead₀, hlast₀⟩, _⟩ := hcert (x₀, y₀) he₀
    dsimp only at hhead₀ hlast₀
    have hch₀ : (cert (x₀, y₀)).IsChain T_cex.Adj := isChain_iff_pathArcSet_subset.mpr
      ((isChain_iff_pathArcSet_subset.mp hpath₀.isChain).trans
        (Set.inter_subset_left.trans fun _ h ↦ h.1))
    have hhead₀_eq := Option.some.inj ((List.head?_eq_some_head hpath₀.ne_nil).symm.trans hhead₀)
    have hlast₀_eq :=
      Option.some.inj ((List.getLast?_eq_some_getLast hpath₀.ne_nil).symm.trans hlast₀)
    rcases x₀ with u₀ | u₀ <;> rcases y₀ with v₀ | v₀
    · have htrapL : ∀ u v : ZMod 11, ∀ c : List (ZMod 11 ⊕ ZMod 11), c.IsChain T_cex.Adj →
          c.head? = some (.inl v) → c.getLast? = some (.inl u) →
          ∀ z ∈ c, z ∈ Set.range Sum.inl := fun u _ c hch _ hlast ↦ by
        have hne : c ≠ [] := fun h ↦ by simp [h] at hlast
        exact (chain_dijoin_inr_closed hne hch).2 u
          (Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast))
      obtain ⟨σW, PW, hsafeW, heW⟩ := pullback_safe_partition Sum.inl_injective
        (DW := paleyQR11) (fun _ _ ↦ Iff.rfl) htrapL σ P S' hsafe he₀
      exact Set.notMem_empty _ (paleyQR11_no_certified_partition σW PW _ hsafeW ▸ heW)
    · have hm := List.getLast_mem hpath₀.ne_nil; rw [hlast₀_eq] at hm
      obtain ⟨z, hz⟩ := (chain_dijoin_inr_closed hpath₀.ne_nil hch₀).1 v₀ hhead₀_eq (.inl u₀) hm
      exact nomatch hz
    · exact False.elim he₀.1.1
    · have htrapR : ∀ u v : ZMod 11, ∀ c : List (ZMod 11 ⊕ ZMod 11), c.IsChain T_cex.Adj →
          c.head? = some (.inr v) → c.getLast? = some (.inr u) →
          ∀ z ∈ c, z ∈ Set.range Sum.inr := fun _ v c hch hhead _ ↦ by
        have hne : c ≠ [] := fun h ↦ by simp [h] at hhead
        exact (chain_dijoin_inr_closed hne hch).1 v
          (Option.some.inj ((List.head?_eq_some_head hne).symm.trans hhead))
      obtain ⟨σW, PW, hsafeW, heW⟩ := pullback_safe_partition Sum.inr_injective
        (DW := paleyQR11) (fun _ _ ↦ Iff.rfl) htrapR σ P S' hsafe he₀
      exact Set.notMem_empty _ (paleyQR11_no_certified_partition σW PW _ hsafeW ▸ heW)
  exact ⟨hT_cex, hS_card, by rw [hS_card]; omega, hRR14,
    ⟨hRR14, fun σ P hsafe ↦ hno_safe Set.univ Set.Subset.rfl σ P hsafe⟩, hno_safe⟩

end PaleyQR11Counterexample

end Papers.arxiv_2503_07208
