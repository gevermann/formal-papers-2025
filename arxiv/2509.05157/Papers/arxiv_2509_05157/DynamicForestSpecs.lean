module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05157.Defs
public import Papers.arxiv_2509_05157.StateProdSpecs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Dynamic Forest Specifications and Concrete Realizers

This module defines the `Cslib.DataStructure.StateTransitionSpec` interfaces for Section 3.1 and
Appendix B (`sec:dynamicforests`, `sec:appendixproof`) of
`main.tex` (lines 266–316 and 672–696), along with forest/tree-path
graph lemmas and concrete unconditional finite-graph realizers establishing non-vacuity of every
interface.

## Main definitions

* `edgeEndpoints`, `IsClosestMaxPathEdge`: deterministic edge endpoint extraction and
  closest-to-root maximum-weight tree-path edge predicate.
* `DSFState`, `DSFOp`, `dsfSpec`: Dynamic Spanning Forest interface (Section 3.1).
* `DCSState`, `DCSOp`, `dcsSpec`: Dynamic Cutset interface (Section 3.1).
* `MSFState`, `MSFOp`, `msfSpec`: Dynamic Minimum Spanning Forest interface (Appendix B).
* `DynamicTreeState`, `DynamicTreeOp`, `dynamicTreeSpec`: Sleator–Tarjan dynamic tree interface.
* `EulerTourOp`, `eulerTourSpec`: Henzinger–King Euler-tour tree interface.
* `finiteMSFImpl`, `finiteDynamicTreeImpl`, `finiteEulerTourImpl`: unconditional realizers.

## Main results

* `isAcyclic_insert_of_not_joins`, `joins_pathEdges_of_isAcyclic`, `exists_isClosestMaxPathEdge`,
  `subset_msf_of_zero_weight`: structural forest and MSF lemmas used in Appendix B.
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open Cslib.Multigraph Cslib.DataStructure

/-! ### Graph-theoretic forest, tree-path, and MSF exchange lemmas -/

section ForestHelpers

private theorem exists_sym2_endpoints {V : Type*} (e : Sym2 V) : ∃ u v : V, e = s(u, v) :=
  Sym2.ind (fun u v => ⟨u, v, rfl⟩) e

/-- Deterministic extraction of an unordered edge's endpoints `(u, v)` on `Fin n` (ordered `u ≤ v`
so the pair is independent of representative). -/
def edgeEndpoints {n : ℕ} (e : Sym2 (Fin n)) : Fin n × Fin n :=
  Sym2.lift ⟨fun a b => if a ≤ b then (a, b) else (b, a), fun a b => by
    by_cases h : a ≤ b
    · by_cases h2 : b ≤ a
      · have : a = b := le_antisymm h h2; subst this; simp
      · simp [h, h2]
    · have h2 : b ≤ a := le_of_not_ge h
      simp [h, h2]⟩ e

/-- `edgeEndpoints e` recovers the exact unordered pair `e`. -/
theorem edgeEndpoints_mk {n : ℕ} (e : Sym2 (Fin n)) :
    s((edgeEndpoints e).1, (edgeEndpoints e).2) = e := by
  refine Sym2.ind (fun a b => ?_) e
  simp only [edgeEndpoints, Sym2.lift_mk]
  split_ifs
  · rfl
  · exact Sym2.eq_swap

/-- If `e` is not a self-loop, then `(edgeEndpoints e).1 ≠ (edgeEndpoints e).2`. -/
theorem edgeEndpoints_ne_of_not_isDiag {n : ℕ} {e : Sym2 (Fin n)} (h : ¬e.IsDiag) :
    (edgeEndpoints e).1 ≠ (edgeEndpoints e).2 := by
  intro heq
  apply h
  rw [← edgeEndpoints_mk e, heq]
  exact Sym2.mk_isDiag_iff.mpr rfl

/-- Inserting an edge `e` whose endpoints are not joined in an acyclic set `F` preserves
acyclicity. -/
theorem isAcyclic_insert_of_not_joins {V E : Type*} [DecidableEq E] {ends : E → Sym2 V}
    {F : Finset E} (hF : IsAcyclic ends (F : Set E)) {e : E} {u v : V}
    (huv : ends e = s(u, v)) (hsep : ¬Joins ends (F : Set E) u v) :
    IsAcyclic ends ((Insert.insert e F : Finset E) : Set E) := by
  have heF : e ∉ F := fun hm => hsep (Joins.of_mem (Finset.mem_coe.mpr hm) huv)
  rw [isAcyclic_iff] at hF ⊢
  intro f hf a b hab hj
  rw [Finset.coe_insert] at hf hj
  rcases Set.mem_insert_iff.mp hf with rfl | hfF
  · have hsub : (Insert.insert f (F : Set E)) \ {f} ⊆ (F : Set E) := fun g hg => by
      rcases hg.1 with rfl | hgF
      · exact absurd rfl hg.2
      · exact hgF
    have hj' : Joins ends (F : Set E) a b := hj.mono hsub
    rcases Sym2.eq_iff.mp (huv.symm.trans hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hsep hj'
    · exact hsep hj'.symm
  · have hfe : f ≠ e := fun h => heF (h ▸ hfF)
    have hset : (Insert.insert e (F : Set E)) \ {f} = Insert.insert e ((F : Set E) \ {f}) := by
      ext g
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | hgF, hgf⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hgF, hgf⟩
      · rintro (rfl | ⟨hgF, hgf⟩)
        · exact ⟨Or.inl rfl, hfe.symm⟩
        · exact ⟨Or.inr hgF, hgf⟩
    rw [hset, joins_insert_iff] at hj
    rcases hj with hj | ⟨x, y, hxy, hax, hyb⟩
    · exact hF f hfF a b hab hj
    · have hj' : Joins ends (F : Set E) x y :=
        (hax.mono Set.sdiff_subset).symm.trans
          ((Joins.of_mem (Finset.mem_coe.mpr hfF) hab).trans (hyb.mono Set.sdiff_subset).symm)
      rcases Sym2.eq_iff.mp (huv.symm.trans hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsep hj'
      · exact hsep hj'.symm

/-- In an acyclic forest `F`, every pair of joined vertices `r, v` is joined using solely the
tree-path edges `{g ∈ F | ¬Joins (F \ {g}) r v}`. -/
theorem joins_pathEdges_of_isAcyclic {V E : Type*} [DecidableEq E] {ends : E → Sym2 V}
    {F : Finset E} (hF : IsAcyclic ends (F : Set E)) (r v : V)
    [DecidablePred fun g : E => ¬Joins ends ((F.erase g : Finset E) : Set E) r v]
    (hrv : Joins ends (F : Set E) r v) :
    Joins ends
      ((F.filter fun g => ¬Joins ends ((F.erase g : Finset E) : Set E) r v : Finset E) : Set E)
      r v := by
  classical
  have hex : ∃ k, ∃ S : Finset E, S.card = k ∧ S ⊆ F ∧ Joins ends (S : Set E) r v :=
    ⟨F.card, F, rfl, Subset.rfl, hrv⟩
  let m := Nat.find hex
  obtain ⟨S, hScard, hSsub, hSjoin⟩ := Nat.find_spec hex
  refine hSjoin.mono ?_
  intro g hg
  have hgS : g ∈ S := Finset.mem_coe.mp hg
  have hgF : g ∈ F := hSsub hgS
  refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hgF, fun hFerase => ?_⟩)
  have hSnot : ¬Joins ends ((S.erase g : Finset E) : Set E) r v := by
    intro hj'
    have hlt : (S.erase g).card < m := by
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨g, hgS⟩
      rw [Finset.card_erase_of_mem hgS]
      change S.card - 1 < Nat.find hex
      omega
    exact Nat.find_min hex hlt ⟨S.erase g, rfl, (Finset.erase_subset g S).trans hSsub, hj'⟩
  have h1 := hSjoin
  rw [← Finset.insert_erase hgS, Finset.coe_insert, joins_insert_iff] at h1
  rcases h1 with h | ⟨x, y, hxy, hrx, hyv⟩
  · exact absurd h hSnot
  · have hsubE : ((S.erase g : Finset E) : Set E) ⊆ ((F.erase g : Finset E) : Set E) :=
      Finset.coe_subset.mpr (Finset.erase_subset_erase g hSsub)
    have hj_xy : Joins ends ((F.erase g : Finset E) : Set E) x y :=
      (hrx.mono hsubE).symm.trans (hFerase.trans (hyv.mono hsubE).symm)
    rw [Finset.coe_erase] at hj_xy
    exact (isAcyclic_iff.mp hF) g hgF x y hxy hj_xy

/-- Characterization of the closest maximum-weight edge `e` on the unique `F`-tree path from `r`
to `v` (matching Sleator–Tarjan `reroot(r); max_edge(v)`, Appendix B, line 686). -/
def IsClosestMaxPathEdge {V E : Type*} [DecidableEq E] (ends : E → Sym2 V)
    (F : Finset E) (wt : E → ℕ) (r v : V) (e : E) : Prop :=
  e ∈ F ∧
  ¬Joins ends ((F.erase e : Finset E) : Set E) r v ∧
  (∀ g ∈ F, ¬Joins ends ((F.erase g : Finset E) : Set E) r v → wt g ≤ wt e) ∧
  (∃ a b : V, ends e = s(a, b) ∧
    Joins ends ((F.erase e : Finset E) : Set E) r a ∧
    ∀ g ∈ F, ¬Joins ends ((F.erase g : Finset E) : Set E) r a → wt g < wt e)

/-- Semantic unfolding of `IsClosestMaxPathEdge`. -/
theorem isClosestMaxPathEdge_iff {V E : Type*} [DecidableEq E] (ends : E → Sym2 V)
    (F : Finset E) (wt : E → ℕ) (r v : V) (e : E) :
    IsClosestMaxPathEdge ends F wt r v e ↔
      e ∈ F ∧
      ¬Joins ends ((F.erase e : Finset E) : Set E) r v ∧
      (∀ g ∈ F, ¬Joins ends ((F.erase g : Finset E) : Set E) r v → wt g ≤ wt e) ∧
      (∃ a b : V, ends e = s(a, b) ∧
        Joins ends ((F.erase e : Finset E) : Set E) r a ∧
        ∀ g ∈ F, ¬Joins ends ((F.erase g : Finset E) : Set E) r a → wt g < wt e) := by
  unfold IsClosestMaxPathEdge; rfl

/-- On an acyclic forest `F`, if `r ≠ v` are joined in `F`, then there exists an edge `e`
satisfying `IsClosestMaxPathEdge ends F wt r v e`. -/
theorem exists_isClosestMaxPathEdge {V E : Type*} [DecidableEq E] {ends : E → Sym2 V}
    {F : Finset E} (hF : IsAcyclic ends (F : Set E)) (wt : E → ℕ) {r v : V}
    (hne : r ≠ v) (hrv : Joins ends (F : Set E) r v) :
    ∃ e : E, IsClosestMaxPathEdge ends F wt r v e := by
  classical
  let P : Finset E := F.filter fun g => ¬Joins ends ((F.erase g : Finset E) : Set E) r v
  have hPjoin : Joins ends (P : Set E) r v := joins_pathEdges_of_isAcyclic hF r v hrv
  have hPne : P.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.coe_empty] at hPjoin
    have : r = v := by
      induction hPjoin with
      | refl => rfl
      | tail _ hstep _ => obtain ⟨_, hg, _⟩ := hstep; exact False.elim hg
    exact hne this
  obtain ⟨eMax, heMaxP, hmax⟩ := Finset.exists_max_image P wt hPne
  let M := wt eMax
  let H : Finset E := P.filter fun g => wt g = M
  have hHne : H.Nonempty := ⟨eMax, Finset.mem_filter.mpr ⟨heMaxP, rfl⟩⟩
  -- For any `e ∈ P`, splitting `F` at `e` determines a unique side joined to `r` in `F.erase e`.
  have hsplit : ∀ e ∈ P, ∃ a b : V, ends e = s(a, b) ∧
      Joins ends ((F.erase e : Finset E) : Set E) r a ∧
      Joins ends ((F.erase e : Finset E) : Set E) b v := by
    intro e heP
    have heF : e ∈ F := (Finset.mem_filter.mp heP).1
    have hnot : ¬Joins ends ((F.erase e : Finset E) : Set E) r v := (Finset.mem_filter.mp heP).2
    have h1 := hrv
    rw [← Finset.insert_erase heF, Finset.coe_insert, joins_insert_iff] at h1
    rcases h1 with h | ⟨a, b, hab, hra, hbv⟩
    · exact absurd h hnot
    · exact ⟨a, b, hab, hra, hbv⟩
  -- Prefix path-edge count from `r` to the `r`-side endpoint `a` of `e`.
  let pref (e : E) : Finset E :=
    if h : e ∈ P then
      let a := (hsplit e h).choose
      F.filter fun g => ¬Joins ends ((F.erase g : Finset E) : Set E) r a
    else ∅
  obtain ⟨e₀, he₀H, hmin_pref⟩ := Finset.exists_min_image H (fun e => (pref e).card) hHne
  obtain ⟨he₀P, he₀M⟩ := Finset.mem_filter.mp he₀H
  obtain ⟨he₀F, he₀not⟩ := Finset.mem_filter.mp he₀P
  let a₀ := (hsplit e₀ he₀P).choose
  obtain ⟨b₀, hab₀, hra₀, hb₀v⟩ := (hsplit e₀ he₀P).choose_spec
  refine ⟨e₀, he₀F, he₀not, fun g hgF hgnot => he₀M ▸ hmax g (Finset.mem_filter.mpr ⟨hgF, hgnot⟩),
    a₀, b₀, hab₀, hra₀, fun g hgF hgnot_a₀ => ?_⟩
  -- First show `g ∈ P` (i.e. `¬Joins (F.erase g) r v`).
  have hg_ne_e₀ : g ≠ e₀ := fun heq => hgnot_a₀ (heq ▸ hra₀)
  have hgP : g ∈ P := by
    refine Finset.mem_filter.mpr ⟨hgF, fun hgv => ?_⟩
    -- If `F.erase g` joins `r` to `v`, combine with `hb₀v` and `e₀`? Wait: does `e₀` lie in
    -- `F.erase g`? YES (`g ≠ e₀`)! If `Joins (F.erase g) r v` then either `F.erase g \ {e₀}`
    -- joins `r` to `v` (contradicting `he₀not`), or `F.erase g` uses `e₀` to go `r → a₀ → b₀ → v`
    -- (so `F.erase g` joins `r` to `a₀`, contradicting `hgnot_a₀`)!
    have he₀_in : e₀ ∈ F.erase g := Finset.mem_erase.mpr ⟨hg_ne_e₀.symm, he₀F⟩
    rw [← Finset.insert_erase he₀_in, Finset.coe_insert, joins_insert_iff] at hgv
    have hsub : (((F.erase g).erase e₀ : Finset E) : Set E) ⊆ ((F.erase e₀ : Finset E) : Set E) :=
      Finset.coe_subset.mpr (Finset.erase_subset_erase e₀ (Finset.erase_subset g F))
    rcases hgv with h | ⟨x, y, hxy, hrx, hyv⟩
    · exact he₀not (h.mono hsub)
    · have hsub' : (((F.erase g).erase e₀ : Finset E) : Set E) ⊆ ((F.erase g : Finset E) : Set E) :=
        Finset.coe_subset.mpr (Finset.erase_subset e₀ (F.erase g))
      rcases Sym2.eq_iff.mp (hab₀.symm.trans hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hgnot_a₀ (hrx.mono hsub')
      · -- `hrx : Joins ((F.erase g).erase e₀) r b₀` implies `Joins (F.erase e₀) r v`!
        exact he₀not ((hrx.mono hsub).trans hb₀v)
  have hwt_le : wt g ≤ M := hmax g hgP
  by_contra hlt
  have hwt_eq : wt g = M := by omega
  have hgH : g ∈ H := Finset.mem_filter.mpr ⟨hgP, hwt_eq⟩
  -- Show `pref g ⊂ pref e₀`, contradicting minimality of `(pref e₀).card`!
  let ag := (hsplit g hgP).choose
  obtain ⟨bg, habg, hrag, hbgv⟩ := (hsplit g hgP).choose_spec
  have hsub_pref : pref g ⊂ pref e₀ := by
    have hpe₀ : pref e₀ = F.filter fun h => ¬Joins ends ((F.erase h : Finset E) : Set E) r a₀ :=
      dite_eq_left he₀P
    have hpg : pref g = F.filter fun h => ¬Joins ends ((F.erase h : Finset E) : Set E) r ag :=
      dite_eq_left hgP
    rw [hpe₀, hpg, Finset.ssubset_iff_of_subset]
    · refine ⟨g, Finset.mem_filter.mpr ⟨hgF, hgnot_a₀⟩, ?_⟩
      simp only [Finset.mem_filter, not_and, not_not]
      intro _; exact hrag
    · intro h hh
      obtain ⟨hhF, hhnot_ag⟩ := Finset.mem_filter.mp hh
      refine Finset.mem_filter.mpr ⟨hhF, fun hha₀ => ?_⟩
      -- Since `g ∉ pref g` (`hrag`), `h ≠ g`. Split `hha₀ : Joins (F.erase h) r a₀`?
      -- Wait: `g` separates `r` from `a₀`, and `hrag : Joins (F.erase g) r ag`!
      -- If `Joins (F.erase h) r a₀`, then splitting at `g`: either `F.erase h \ {g}` joins `r`
      -- to `a₀` (contradicting `hgnot_a₀`), or it goes `r → ag → bg → a₀` (contra `hhnot_ag`).
      have hhg : h ≠ g := fun heq => hhnot_ag (heq ▸ hrag)
      have hg_in : g ∈ F.erase h := Finset.mem_erase.mpr ⟨hhg.symm, hgF⟩
      rw [← Finset.insert_erase hg_in, Finset.coe_insert, joins_insert_iff] at hha₀
      have hsub_g : (((F.erase h).erase g : Finset E) : Set E) ⊆ ((F.erase g : Finset E) : Set E) :=
        Finset.coe_subset.mpr (Finset.erase_subset_erase g (Finset.erase_subset h F))
      have hsub_h : (((F.erase h).erase g : Finset E) : Set E) ⊆ ((F.erase h : Finset E) : Set E) :=
        Finset.coe_subset.mpr (Finset.erase_subset g (F.erase h))
      rcases hha₀ with h1 | ⟨x, y, hxy, hrx, hya₀⟩
      · exact hgnot_a₀ (h1.mono hsub_g)
      · rcases Sym2.eq_iff.mp (habg.symm.trans hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hhnot_ag (hrx.mono hsub_h)
        · -- `hrx : Joins (F.erase g) r bg`, so `Joins (F.erase g) r v`, contradicting `hgP`!
          exact (Finset.mem_filter.mp hgP).2 ((hrx.mono hsub_g).trans hbgv)
  have hlt_card : (pref g).card < (pref e₀).card := Finset.card_lt_card hsub_pref
  have hle_card : (pref e₀).card ≤ (pref g).card := hmin_pref g hgH
  omega

/-- **Invariant (3) of Appendix B (`main.tex:684`)**: If `F ⊆ G` is acyclic, edges of `F` have
weight `0`, all edges of `G \ F` have weight `1`, and `F'` is any minimum spanning forest of
`(G, wt)`, then `F ⊆ F'`. -/
theorem subset_msf_of_zero_weight {V E : Type*} {ends : E → Sym2 V}
    {G F F' : Finset E} {wt : E → ℕ}
    (hFG : F ⊆ G) (hFacyc : IsAcyclic ends (F : Set E))
    (hwt0 : ∀ e ∈ G, wt e = 0 ↔ e ∈ F)
    (hF'span : IsSpanningForest ends G F')
    (hF'min : ∀ T : Finset E, IsSpanningForest ends G T →
      ∑ e ∈ F', wt e ≤ ∑ e ∈ T, wt e) :
    F ⊆ F' := by
  classical
  intro e heF
  by_contra heF'
  obtain ⟨u, v, huv⟩ := exists_sym2_endpoints (ends e)
  have heG : e ∈ G := hFG heF
  have hjF' : Joins ends (F' : Set E) u v := hF'span.joins e heG u v huv
  let P := F'.filter fun g => ¬Joins ends ((F'.erase g : Finset E) : Set E) u v
  have hPjoin : Joins ends (P : Set E) u v :=
    joins_pathEdges_of_isAcyclic hF'span.isAcyclic u v hjF'
  -- Not every edge of `P` can belong to `F`, otherwise `F \ {e}` would join `u` and `v`.
  have hex_out : ∃ g ∈ P, g ∉ F := by
    by_contra hall
    push Not at hall
    have hsub : (P : Set E) ⊆ (F : Set E) \ {e} := by
      intro g hg
      have hgP : g ∈ P := Finset.mem_coe.mp hg
      have hgF' : g ∈ F' := (Finset.mem_filter.mp hgP).1
      exact ⟨hall g hgP, fun hge => heF' (hge ▸ hgF')⟩
    exact (isAcyclic_iff.mp hFacyc) e heF u v huv (hPjoin.mono hsub)
  obtain ⟨g, hgP, hgF⟩ := hex_out
  obtain ⟨hgF', hgnot⟩ := Finset.mem_filter.mp hgP
  have hgG : g ∈ G := hF'span.subset hgF'
  have hwt_e : wt e = 0 := (hwt0 e heG).mpr heF
  have hwt_g : 1 ≤ wt g := Nat.pos_of_ne_zero fun h0 => hgF ((hwt0 g hgG).mp h0)
  -- Exchange `g` for `e` in `F'` to obtain a strictly lighter spanning forest of `G`!
  let T := Insert.insert e (F'.erase g)
  have hTacyc : IsAcyclic ends (T : Set E) := by
    have hsep : ¬Joins ends ((F'.erase g : Finset E) : Set E) u v := hgnot
    exact isAcyclic_insert_of_not_joins
      (hF'span.isAcyclic.mono (Finset.coe_subset.mpr (Finset.erase_subset g F'))) huv hsep
  have hTsub : T ⊆ G :=
    Finset.insert_subset heG ((Finset.erase_subset g F').trans hF'span.subset)
  have hTjoins_g : ∀ a b, ends g = s(a, b) → Joins ends (T : Set E) a b := by
    have h1 := hjF'
    rw [← Finset.insert_erase hgF', Finset.coe_insert, joins_insert_iff] at h1
    rcases h1 with h | ⟨x, y, hxy, hux, hyv⟩
    · exact absurd h hgnot
    · have hsubT : ((F'.erase g : Finset E) : Set E) ⊆ (T : Set E) :=
        Finset.coe_subset.mpr (Finset.subset_insert e (F'.erase g))
      have heT : e ∈ (T : Set E) := Finset.mem_coe.mpr (Finset.mem_insert_self e _)
      have hjxy : Joins ends (T : Set E) x y :=
        (hux.mono hsubT).symm.trans ((Joins.of_mem heT huv).trans (hyv.mono hsubT).symm)
      intro a b hab
      rcases Sym2.eq_iff.mp (hxy.symm.trans hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hjxy
      · exact hjxy.symm
  have hTspan : IsSpanningForest ends G T := by
    refine ⟨hTsub, hTacyc, fun f hfG c d hcd => ?_⟩
    refine (hF'span.joins f hfG c d hcd).of_forall ?_
    intro h hh a b hab
    by_cases hhg : h = g
    · subst hhg; exact hTjoins_g a b hab
    · exact Joins.of_mem (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hhg, Finset.mem_coe.mp hh⟩))) hab
  have hle := hF'min T hTspan
  have he_not_er : e ∉ F'.erase g := fun hm => heF' (Finset.mem_of_mem_erase hm)
  have hsumT : ∑ f ∈ T, wt f = wt e + ∑ f ∈ F'.erase g, wt f :=
    Finset.sum_insert he_not_er
  have hsumF' : ∑ f ∈ F', wt f = wt g + ∑ f ∈ F'.erase g, wt f :=
    (Finset.add_sum_erase F' wt hgF').symm
  omega

/-- **Core correctness lemma for `findCutEdge` (Appendix B, lines 694–695)**:
Under Invariants (1)–(3) (`F ⊆ F'`, `wt = 0 ↔ ∈ F`, `wt ≤ 1`), if `v` and `x` lie in the same
`F'`-tree but different `F`-trees, then any `e` satisfying `IsClosestMaxPathEdge id F' wt v x e`
belongs to `F'` and has one endpoint in the `F`-component of `v` and the other outside it. -/
theorem isClosestMaxPathEdge_crosses_component {n : ℕ} {F F' : Finset (Sym2 (Fin n))}
    {wt : Sym2 (Fin n) → ℕ}
    (hsub : F ⊆ F') (hF'acyc : IsAcyclic id (F' : Set (Sym2 (Fin n))))
    (hwt01 : ∀ g ∈ F', wt g = 0 ∨ wt g = 1)
    (hwt0 : ∀ g ∈ F', wt g = 0 ↔ g ∈ F)
    {v x : Fin n} (hjF' : Joins id (F' : Set (Sym2 (Fin n))) v x)
    (hsepF : ¬Joins id (F : Set (Sym2 (Fin n))) v x)
    {e : Sym2 (Fin n)} (hclosest : IsClosestMaxPathEdge id F' wt v x e) :
    e ∈ F' ∧ ∃ a b : Fin n, e = s(a, b) ∧
      Joins id (F : Set (Sym2 (Fin n))) v a ∧ ¬Joins id (F : Set (Sym2 (Fin n))) v b := by
  classical
  obtain ⟨heF', henot, hmax, a, b, hab, hva, hpref⟩ :=
    (isClosestMaxPathEdge_iff id F' wt v x e).mp hclosest
  -- First show `wt e = 1` (since some path edge on `v → x` must leave `v`'s `F`-component).
  let P := F'.filter fun g => ¬Joins id ((F'.erase g : Finset (Sym2 (Fin n))) : Set _) v x
  have hPjoin : Joins id (P : Set (Sym2 (Fin n))) v x :=
    joins_pathEdges_of_isAcyclic hF'acyc v x hjF'
  have hex_heavy : ∃ g ∈ P, g ∉ F := by
    by_contra hall
    push Not at hall
    exact hsepF (hPjoin.mono fun g hg => hall g (Finset.mem_coe.mp hg))
  obtain ⟨g₀, hg₀P, hg₀F⟩ := hex_heavy
  obtain ⟨hg₀F', hg₀not⟩ := Finset.mem_filter.mp hg₀P
  have hwt_g₀ : wt g₀ = 1 := (hwt01 g₀ hg₀F').resolve_left fun h0 => hg₀F ((hwt0 g₀ hg₀F').mp h0)
  have hwt_e_ge : 1 ≤ wt e := hwt_g₀ ▸ hmax g₀ hg₀F' hg₀not
  have hwt_e : wt e = 1 := (hwt01 e heF').resolve_left (by omega)
  have he_not_F : e ∉ F := fun hm => by have := (hwt0 e heF').mpr hm; omega
  -- Every path edge from `v` to `a` in `F'` has weight `< 1`, hence weight `0`, hence lies in `F`.
  have hva_F' : Joins id (F' : Set (Sym2 (Fin n))) v a :=
    hva.mono (Finset.coe_subset.mpr (Finset.erase_subset e F'))
  let Pa := F'.filter fun g => ¬Joins id ((F'.erase g : Finset (Sym2 (Fin n))) : Set _) v a
  have hPajoin : Joins id (Pa : Set (Sym2 (Fin n))) v a :=
    joins_pathEdges_of_isAcyclic hF'acyc v a hva_F'
  have hPa_sub_F : (Pa : Set (Sym2 (Fin n))) ⊆ (F : Set (Sym2 (Fin n))) := by
    intro g hg
    obtain ⟨hgF', hgnot⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hg)
    have hlt : wt g < 1 := hwt_e ▸ hpref g hgF' hgnot
    exact Finset.mem_coe.mpr ((hwt0 g hgF').mp (by omega))
  have hva_F : Joins id (F : Set (Sym2 (Fin n))) v a := hPajoin.mono hPa_sub_F
  -- `b` cannot be joined to `v` in `F`, else `a` and `b` would be joined in `F ⊆ F'.erase e`.
  have hvb_not : ¬Joins id (F : Set (Sym2 (Fin n))) v b := by
    intro hvb
    have hab_F : Joins id (F : Set (Sym2 (Fin n))) a b := hva_F.symm.trans hvb
    have hFsub : (F : Set (Sym2 (Fin n))) ⊆ (F' : Set (Sym2 (Fin n))) \ {e} := fun g hg =>
      ⟨hsub hg, fun heq => he_not_F (heq ▸ hg)⟩
    exact (isAcyclic_iff.mp hF'acyc) e heF' a b hab (hab_F.mono hFsub)
  exact ⟨heF', a, b, hab, hva_F, hvb_not⟩

end ForestHelpers

/-! ### Canonical `StateTransitionSpec` definitions (Section 3.1 & Appendix B) -/

section Interfaces

/-- State of the Dynamic Spanning Forest (DSF) data structure (`main.tex:268–273`). -/
structure DSFState (n : ℕ) where
  /-- Current edge set of the dynamic simple graph `G` on `Fin n`. -/
  edges : Finset (Sym2 (Fin n))
  /-- Maintained spanning forest `F ⊆ edges`. -/
  forest : Finset (Sym2 (Fin n))
  /-- Every edge in `edges` is non-diagonal (no self-loops). -/
  loopless : ∀ e ∈ edges, ¬e.IsDiag
  /-- `forest` is a spanning forest of `edges`. -/
  spanning : IsSpanningForest id edges forest

/-- Empty DSF state on `Fin n`. -/
def DSFState.empty (n : ℕ) : DSFState n where
  edges := ∅
  forest := ∅
  loopless := by simp
  spanning :=
    ⟨Subset.rfl, isAcyclic_iff.mpr (by simp), fun _ h => False.elim (Finset.notMem_empty _ h)⟩

/-- Operations supported by DSF (`main.tex:270–273`). -/
inductive DSFOp (n : ℕ) where
  | insert (e : Sym2 (Fin n))
  | delete (e : Sym2 (Fin n))
  deriving DecidableEq

/-- Return type of each DSF operation: `insert` reports whether `e` joined `F`; `delete` reports
an optional replacement edge inserted into `F`. -/
@[expose] def DSFOp.Result {n : ℕ} : DSFOp n → Type
  | .insert _ => Bool
  | .delete _ => Option (Sym2 (Fin n))

/-- Relational `StateTransitionSpec` for Dynamic Spanning Forest (`main.tex:268–273`). -/
@[expose] def dsfSpec (n : ℕ) : StateTransitionSpec.{0, 0, 0} where
  State := DSFState n
  Op := DSFOp n
  Result := DSFOp.Result
  valid s
    | .insert e => ¬e.IsDiag ∧ e ∉ s.edges
    | .delete e => e ∈ s.edges
  step s
    | .insert e => fun s' added =>
        s'.edges = Insert.insert e s.edges ∧
        let p := edgeEndpoints e
        (Joins id (s.forest : Set (Sym2 (Fin n))) p.1 p.2 →
          added = false ∧ s'.forest = s.forest) ∧
        (¬Joins id (s.forest : Set (Sym2 (Fin n))) p.1 p.2 →
          added = true ∧ s'.forest = Insert.insert e s.forest)
    | .delete e => fun s' rep? =>
        s'.edges = s.edges.erase e ∧
        (e ∉ s.forest → rep? = none ∧ s'.forest = s.forest) ∧
        (e ∈ s.forest →
          match rep? with
          | none => s'.forest = s.forest.erase e
          | some e' =>
              e' ∈ s.edges.erase e ∧ e' ∉ s.forest.erase e ∧
              s'.forest = Insert.insert e' (s.forest.erase e))

/-- State of the Dynamic Cutset (DCS) data structure (`main.tex:276–285`). -/
structure DCSState (n : ℕ) where
  /-- Current edge set of the dynamic simple graph `G` on `Fin n`. -/
  edges : Finset (Sym2 (Fin n))
  /-- User-controlled (not necessarily spanning) forest `F ⊆ edges`. -/
  forest : Finset (Sym2 (Fin n))
  /-- Every edge in `edges` is non-diagonal. -/
  loopless : ∀ e ∈ edges, ¬e.IsDiag
  /-- `forest` is a subset of `edges`. -/
  forest_subset : forest ⊆ edges
  /-- `forest` is acyclic. -/
  acyclic : IsAcyclic id (forest : Set (Sym2 (Fin n)))

/-- Empty DCS state on `Fin n`. -/
def DCSState.empty (n : ℕ) : DCSState n where
  edges := ∅
  forest := ∅
  loopless := by simp
  forest_subset := Subset.rfl
  acyclic := isAcyclic_iff.mpr (by simp)

/-- Operations supported by DCS (`main.tex:278–285`). -/
inductive DCSOp (n : ℕ) where
  | insertG (e : Sym2 (Fin n))
  | insertF (e : Sym2 (Fin n))
  | deleteG (e : Sym2 (Fin n))
  | deleteF (e : Sym2 (Fin n))
  | findCutEdge (v : Fin n)
  deriving DecidableEq

/-- Return type of each DCS operation. -/
@[expose] def DCSOp.Result {n : ℕ} : DCSOp n → Type
  | .insertG _ => Unit
  | .insertF _ => Bool
  | .deleteG _ => Unit
  | .deleteF _ => Bool
  | .findCutEdge _ => Option (Sym2 (Fin n))

/-- Relational `StateTransitionSpec` for the Dynamic Cutset problem (`main.tex:276–285`). -/
@[expose] def dcsSpec (n : ℕ) : StateTransitionSpec.{0, 0, 0} where
  State := DCSState n
  Op := DCSOp n
  Result := DCSOp.Result
  valid s
    | .insertG e => ¬e.IsDiag ∧ e ∉ s.edges
    | .insertF e => e ∈ s.edges
    | .deleteG e => e ∈ s.edges
    | .deleteF _ => True
    | .findCutEdge _ => True
  step s
    | .insertG e => fun s' _ =>
        s'.edges = Insert.insert e s.edges ∧ s'.forest = s.forest
    | .insertF e => fun s' added =>
        s'.edges = s.edges ∧
        let p := edgeEndpoints e
        ((e ∈ s.edges ∧ ¬Joins id (s.forest : Set (Sym2 (Fin n))) p.1 p.2) →
          added = true ∧ s'.forest = Insert.insert e s.forest) ∧
        (¬(e ∈ s.edges ∧ ¬Joins id (s.forest : Set (Sym2 (Fin n))) p.1 p.2) →
          added = false ∧ s'.forest = s.forest)
    | .deleteG e => fun s' _ =>
        s'.edges = s.edges.erase e ∧ s'.forest = s.forest.erase e
    | .deleteF e => fun s' removed =>
        s'.edges = s.edges ∧
        (e ∈ s.forest → removed = true ∧ s'.forest = s.forest.erase e) ∧
        (e ∉ s.forest → removed = false ∧ s'.forest = s.forest)
    | .findCutEdge v => fun s' e'? =>
        s' = s ∧
        match e'? with
        | none =>
            ∀ e ∈ s.edges, ∀ a b : Fin n, e = s(a, b) →
              (Joins id (s.forest : Set (Sym2 (Fin n))) v a ↔
                Joins id (s.forest : Set (Sym2 (Fin n))) v b)
        | some e' =>
            e' ∈ s.edges ∧ ∃ a b : Fin n, e' = s(a, b) ∧
              Joins id (s.forest : Set (Sym2 (Fin n))) v a ∧
              ¬Joins id (s.forest : Set (Sym2 (Fin n))) v b

/-- State of the Dynamic Minimum Spanning Forest (MSF) data structure (`main.tex:674–679`). -/
structure MSFState (n : ℕ) where
  /-- Current edge set of the dynamic weighted graph `G`. -/
  edges : Finset (Sym2 (Fin n))
  /-- Nonnegative integer weight function on edges. -/
  wt : Sym2 (Fin n) → ℕ
  /-- Maintained minimum spanning forest `F' ⊆ edges`. -/
  forest : Finset (Sym2 (Fin n))
  /-- No self-loops in `edges`. -/
  loopless : ∀ e ∈ edges, ¬e.IsDiag
  /-- `forest` is a spanning forest of `edges`. -/
  spanning : IsSpanningForest id edges forest
  /-- `forest` achieves minimum total weight among all spanning forests of `edges`. -/
  minimal : ∀ T : Finset (Sym2 (Fin n)),
    IsSpanningForest id edges T → ∑ e ∈ forest, wt e ≤ ∑ e ∈ T, wt e

/-- Empty MSF state on `Fin n`. -/
def MSFState.empty (n : ℕ) : MSFState n where
  edges := ∅
  wt := fun _ => 0
  forest := ∅
  loopless := by simp
  spanning :=
    ⟨Subset.rfl, isAcyclic_iff.mpr (by simp), fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  minimal := by intros; simp

/-- Operations supported by dynamic MSF (`main.tex:676–679`). -/
inductive MSFOp (n : ℕ) where
  | insert (e : Sym2 (Fin n)) (w : ℕ)
  | delete (e : Sym2 (Fin n))
  deriving DecidableEq

/-- Return type of dynamic MSF operations:
* `insert e w` returns `(evicted?, addedToF?)`;
* `delete e` returns `(wasInF?, replacementWithWeight?)`. -/
@[expose] def MSFOp.Result {n : ℕ} : MSFOp n → Type
  | .insert _ _ => Option (Sym2 (Fin n)) × Bool
  | .delete _ => Bool × Option (Sym2 (Fin n) × ℕ)

/-- Relational `StateTransitionSpec` for dynamic MSF (`main.tex:674–679`). -/
@[expose] def msfSpec (n : ℕ) : StateTransitionSpec.{0, 0, 0} where
  State := MSFState n
  Op := MSFOp n
  Result := MSFOp.Result
  valid s
    | .insert e _ => ¬e.IsDiag ∧ e ∉ s.edges
    | .delete e => e ∈ s.edges
  step s
    | .insert e w => fun s' res =>
        s'.edges = Insert.insert e s.edges ∧
        s'.wt = Function.update s.wt e w ∧
        match res with
        | (none, false) => s'.forest = s.forest
        | (none, true) => s'.forest = Insert.insert e s.forest
        | (some e', true) => e' ∈ s.forest ∧ s'.forest = Insert.insert e (s.forest.erase e')
        | (some _, false) => False
    | .delete e => fun s' res =>
        s'.edges = s.edges.erase e ∧
        s'.wt = s.wt ∧
        match res with
        | (false, none) => e ∉ s.forest ∧ s'.forest = s.forest
        | (true, none) => e ∈ s.forest ∧ s'.forest = s.forest.erase e
        | (true, some (e', w')) =>
            e ∈ s.forest ∧ e' ∈ s.edges.erase e ∧ e' ∉ s.forest ∧ w' = s.wt e' ∧
            s'.forest = Insert.insert e' (s.forest.erase e)
        | (false, some _) => False

/-- State of a weighted dynamic forest maintained by Sleator–Tarjan (ST) or Euler-tour (ET) trees
(`main.tex:686–688`). -/
structure DynamicTreeState (n : ℕ) where
  /-- Current forest edges. -/
  forest : Finset (Sym2 (Fin n))
  /-- Edge weights. -/
  wt : Sym2 (Fin n) → ℕ
  /-- No self-loops in `forest`. -/
  loopless : ∀ e ∈ forest, ¬e.IsDiag
  /-- `forest` is acyclic. -/
  acyclic : IsAcyclic id (forest : Set (Sym2 (Fin n)))

/-- Empty dynamic tree state on `Fin n`. -/
def DynamicTreeState.empty (n : ℕ) : DynamicTreeState n where
  forest := ∅
  wt := fun _ => 0
  loopless := by simp
  acyclic := isAcyclic_iff.mpr (by simp)

/-- Operations supported by Sleator–Tarjan dynamic trees (`main.tex:686, 690, 694–695`). -/
inductive DynamicTreeOp (n : ℕ) where
  | link (e : Sym2 (Fin n)) (w : ℕ)
  | cutIfMem (e : Sym2 (Fin n))
  | connected (u v : Fin n)
  | compSize (v : Fin n)
  | maxEdgeClosest (r v : Fin n)
  deriving DecidableEq

/-- Return type of Sleator–Tarjan dynamic tree operations. -/
@[expose] def DynamicTreeOp.Result {n : ℕ} : DynamicTreeOp n → Type
  | .link _ _ => Unit
  | .cutIfMem _ => Bool
  | .connected _ _ => Bool
  | .compSize _ => ℕ
  | .maxEdgeClosest _ _ => Option (Sym2 (Fin n))

/-- Relational `StateTransitionSpec` for Sleator–Tarjan dynamic trees (`main.tex:686`). -/
@[expose] def dynamicTreeSpec (n : ℕ) : StateTransitionSpec.{0, 0, 0} where
  State := DynamicTreeState n
  Op := DynamicTreeOp n
  Result := DynamicTreeOp.Result
  valid s
    | .link e _ =>
        ¬e.IsDiag ∧ e ∉ s.forest ∧
        ¬Joins id (s.forest : Set (Sym2 (Fin n))) (edgeEndpoints e).1 (edgeEndpoints e).2
    | .cutIfMem _ => True
    | .connected _ _ => True
    | .compSize _ => True
    | .maxEdgeClosest _ _ => True
  step s
    | .link e w => fun s' _ =>
        s'.forest = Insert.insert e s.forest ∧ s'.wt = Function.update s.wt e w
    | .cutIfMem e => fun s' removed =>
        s'.wt = s.wt ∧
        (e ∈ s.forest → removed = true ∧ s'.forest = s.forest.erase e) ∧
        (e ∉ s.forest → removed = false ∧ s'.forest = s.forest)
    | .connected u v => fun s' ans =>
        s' = s ∧ (ans = true ↔ Joins id (s.forest : Set (Sym2 (Fin n))) u v)
    | .compSize v => fun s' sz =>
        s' = s ∧
        ∃ C : Finset (Fin n),
          (∀ u, u ∈ C ↔ Joins id (s.forest : Set (Sym2 (Fin n))) v u) ∧ sz = C.card
    | .maxEdgeClosest r v => fun s' e? =>
        s' = s ∧
        ((r ≠ v ∧ Joins id (s.forest : Set (Sym2 (Fin n))) r v) →
          ∃ e, e? = some e ∧ IsClosestMaxPathEdge id s.forest s.wt r v e) ∧
        (¬(r ≠ v ∧ Joins id (s.forest : Set (Sym2 (Fin n))) r v) → e? = none)

/-- Operations supported by Euler-tour trees (`main.tex:688, 695`). -/
inductive EulerTourOp (n : ℕ) where
  | link (e : Sym2 (Fin n)) (w : ℕ)
  | cut (e : Sym2 (Fin n))
  | maxWeightEdgeInComp (v : Fin n)
  deriving DecidableEq

/-- Return type of Euler-tour tree operations. -/
@[expose] def EulerTourOp.Result {n : ℕ} : EulerTourOp n → Type
  | .link _ _ => Unit
  | .cut _ => Unit
  | .maxWeightEdgeInComp _ => Option (Sym2 (Fin n))

/-- Relational `StateTransitionSpec` for Euler-tour trees (`main.tex:688`). -/
@[expose] def eulerTourSpec (n : ℕ) : StateTransitionSpec.{0, 0, 0} where
  State := DynamicTreeState n
  Op := EulerTourOp n
  Result := EulerTourOp.Result
  valid s
    | .link e _ =>
        ¬e.IsDiag ∧ e ∉ s.forest ∧
        ¬Joins id (s.forest : Set (Sym2 (Fin n))) (edgeEndpoints e).1 (edgeEndpoints e).2
    | .cut e => e ∈ s.forest
    | .maxWeightEdgeInComp _ => True
  step s
    | .link e w => fun s' _ =>
        s'.forest = Insert.insert e s.forest ∧ s'.wt = Function.update s.wt e w
    | .cut e => fun s' _ =>
        s'.forest = s.forest.erase e ∧ s'.wt = s.wt
    | .maxWeightEdgeInComp v => fun s' e? =>
        s' = s ∧
        match e? with
        | none => ∀ e ∈ s.forest, ∀ a b : Fin n, e = s(a, b) →
            ¬Joins id (s.forest : Set (Sym2 (Fin n))) v a
        | some e =>
            e ∈ s.forest ∧
            (∃ a b : Fin n, e = s(a, b) ∧ Joins id (s.forest : Set (Sym2 (Fin n))) v a) ∧
            ∀ g ∈ s.forest,
              (∃ a b : Fin n, g = s(a, b) ∧ Joins id (s.forest : Set (Sym2 (Fin n))) v a) →
              s.wt g ≤ s.wt e

/-- Step characterization of `dsfSpec` for `insert`. -/
theorem dsfSpec_step_insert {n : ℕ} (s s' : DSFState n) (e : Sym2 (Fin n)) (added : Bool) :
    (dsfSpec n).step s (.insert e) s' added ↔
      s'.edges = Insert.insert e s.edges ∧
      (Joins id (s.forest : Set (Sym2 (Fin n))) (edgeEndpoints e).1 (edgeEndpoints e).2 →
        added = false ∧ s'.forest = s.forest) ∧
      (¬Joins id (s.forest : Set (Sym2 (Fin n))) (edgeEndpoints e).1 (edgeEndpoints e).2 →
        added = true ∧ s'.forest = Insert.insert e s.forest) := Iff.rfl

/-- Step characterization of `dsfSpec` for `delete`. -/
theorem dsfSpec_step_delete {n : ℕ} (s s' : DSFState n) (e : Sym2 (Fin n))
    (rep? : Option (Sym2 (Fin n))) :
    (dsfSpec n).step s (.delete e) s' rep? ↔
      s'.edges = s.edges.erase e ∧
      (e ∉ s.forest → rep? = none ∧ s'.forest = s.forest) ∧
      (e ∈ s.forest →
        match rep? with
        | none => s'.forest = s.forest.erase e
        | some e' =>
            e' ∈ s.edges.erase e ∧ e' ∉ s.forest.erase e ∧
            s'.forest = Insert.insert e' (s.forest.erase e)) := by
  cases rep? <;> exact Iff.rfl

/-- Validity of `dcsSpec` for `insertG`. -/
theorem dcsSpec_valid_insertG {n : ℕ} (s : DCSState n) (e : Sym2 (Fin n)) :
    (dcsSpec n).valid s (.insertG e) ↔ ¬e.IsDiag ∧ e ∉ s.edges := Iff.rfl

/-- Validity of `dcsSpec` for `insertF`. -/
theorem dcsSpec_valid_insertF {n : ℕ} (s : DCSState n) (e : Sym2 (Fin n)) :
    (dcsSpec n).valid s (.insertF e) ↔ e ∈ s.edges := Iff.rfl

/-- Validity of `dcsSpec` for `deleteG`. -/
theorem dcsSpec_valid_deleteG {n : ℕ} (s : DCSState n) (e : Sym2 (Fin n)) :
    (dcsSpec n).valid s (.deleteG e) ↔ e ∈ s.edges := Iff.rfl

/-- Step characterization of `dcsSpec` for `insertG`. -/
theorem dcsSpec_step_insertG {n : ℕ} (s s' : DCSState n) (e : Sym2 (Fin n)) (u : Unit) :
    (dcsSpec n).step s (.insertG e) s' u ↔
      s'.edges = Insert.insert e s.edges ∧ s'.forest = s.forest := Iff.rfl

/-- Step characterization of `dcsSpec` for `insertF`. -/
theorem dcsSpec_step_insertF {n : ℕ} (s s' : DCSState n) (e : Sym2 (Fin n)) (added : Bool) :
    (dcsSpec n).step s (.insertF e) s' added ↔
      s'.edges = s.edges ∧
      ((e ∈ s.edges ∧
        ¬Joins id (s.forest : Set (Sym2 (Fin n))) (edgeEndpoints e).1 (edgeEndpoints e).2) →
        added = true ∧ s'.forest = Insert.insert e s.forest) ∧
      (¬(e ∈ s.edges ∧
        ¬Joins id (s.forest : Set (Sym2 (Fin n))) (edgeEndpoints e).1 (edgeEndpoints e).2) →
        added = false ∧ s'.forest = s.forest) := Iff.rfl

/-- Step characterization of `dcsSpec` for `deleteG`. -/
theorem dcsSpec_step_deleteG {n : ℕ} (s s' : DCSState n) (e : Sym2 (Fin n)) (u : Unit) :
    (dcsSpec n).step s (.deleteG e) s' u ↔
      s'.edges = s.edges.erase e ∧ s'.forest = s.forest.erase e := Iff.rfl

/-- Step characterization of `dcsSpec` for `deleteF`. -/
theorem dcsSpec_step_deleteF {n : ℕ} (s s' : DCSState n) (e : Sym2 (Fin n)) (removed : Bool) :
    (dcsSpec n).step s (.deleteF e) s' removed ↔
      s'.edges = s.edges ∧
      (e ∈ s.forest → removed = true ∧ s'.forest = s.forest.erase e) ∧
      (e ∉ s.forest → removed = false ∧ s'.forest = s.forest) := Iff.rfl

/-- Step characterization of `dcsSpec` for `findCutEdge`. -/
theorem dcsSpec_step_findCutEdge {n : ℕ} (s s' : DCSState n) (v : Fin n)
    (e'? : Option (Sym2 (Fin n))) :
    (dcsSpec n).step s (.findCutEdge v) s' e'? ↔
      s' = s ∧
      match e'? with
      | none =>
          ∀ e ∈ s.edges, ∀ a b : Fin n, e = s(a, b) →
            (Joins id (s.forest : Set (Sym2 (Fin n))) v a ↔
              Joins id (s.forest : Set (Sym2 (Fin n))) v b)
      | some e' =>
          e' ∈ s.edges ∧ ∃ a b : Fin n, e' = s(a, b) ∧
            Joins id (s.forest : Set (Sym2 (Fin n))) v a ∧
            ¬Joins id (s.forest : Set (Sym2 (Fin n))) v b := by
  cases e'? <;> exact Iff.rfl

/-- Validity of `dynamicTreeSpec` for `link`. -/
theorem dynamicTreeSpec_valid_link {n : ℕ} (s : DynamicTreeState n) (e : Sym2 (Fin n)) (w : ℕ) :
    (dynamicTreeSpec n).valid s (.link e w) ↔
      ¬e.IsDiag ∧ e ∉ s.forest ∧
      ¬Joins id (s.forest : Set (Sym2 (Fin n))) (edgeEndpoints e).1 (edgeEndpoints e).2 := Iff.rfl

/-- Validity of `eulerTourSpec` for `link`. -/
theorem eulerTourSpec_valid_link {n : ℕ} (s : DynamicTreeState n) (e : Sym2 (Fin n)) (w : ℕ) :
    (eulerTourSpec n).valid s (.link e w) ↔
      ¬e.IsDiag ∧ e ∉ s.forest ∧
      ¬Joins id (s.forest : Set (Sym2 (Fin n))) (edgeEndpoints e).1 (edgeEndpoints e).2 := Iff.rfl

/-- Validity of `eulerTourSpec` for `cut`. -/
theorem eulerTourSpec_valid_cut {n : ℕ} (s : DynamicTreeState n) (e : Sym2 (Fin n)) :
    (eulerTourSpec n).valid s (.cut e) ↔ e ∈ s.forest := Iff.rfl

end Interfaces

/-! ### Unconditional finite-graph realizers (non-vacuity witnesses) -/

section ConcreteRealizers

/-- Canonical relational execution where the concrete state is the abstract state itself and any
valid transition step has unit trace. -/
@[expose] def canonicalExec (D : StateTransitionSpec.{0, 0, 0}) :
    Execution D D.State Unit :=
  fun s o a s' _ => D.step s o s' a

/-- Unconditional finite-graph realizer for `msfSpec n` proving that every valid `insert` and
`delete` admits a valid 1-edge-diff MSF transition (non-vacuity of `msfSpec n`). -/
noncomputable def finiteMSFImpl (n : ℕ) :
    StateTransitionImpl (msfSpec n) (canonicalExec (msfSpec n)) where
  rep s c := s = c
  correct {s c o a c' _} hr _ he := ⟨c', hr ▸ he, rfl⟩
  total {s c} o hr hv := by
    classical
    subst hr
    cases o with
    | insert e w =>
      obtain ⟨hnd, heG⟩ := hv
      let p := edgeEndpoints e
      have hep : e = s(p.1, p.2) := (edgeEndpoints_mk e).symm
      have hpne : p.1 ≠ p.2 := edgeEndpoints_ne_of_not_isDiag hnd
      let G' := Insert.insert e s.edges
      let wt' := Function.update s.wt e w
      have hloopless' : ∀ f ∈ G', ¬f.IsDiag := fun f hf => by
        rcases Finset.mem_insert.mp hf with rfl | hfG
        · exact hnd
        · exact s.loopless f hfG
      have hwt'_old : ∀ f ∈ s.edges, wt' f = s.wt f := fun f hf =>
        Function.update_of_ne (fun h : f = e => heG (h ▸ hf)) w s.wt
      by_cases hjoin : Joins id (s.forest : Set (Sym2 (Fin n))) p.1 p.2
      · -- Cycle case: find maximum-weight edge `e'` on the `s.forest`-path between `p.1` and `p.2`.
        let P := s.forest.filter fun g =>
          ¬Joins id ((s.forest.erase g : Finset (Sym2 (Fin n))) : Set _) p.1 p.2
        have hPjoin : Joins id (P : Set (Sym2 (Fin n))) p.1 p.2 :=
          joins_pathEdges_of_isAcyclic s.spanning.isAcyclic p.1 p.2 hjoin
        have hPne : P.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [hempty, Finset.coe_empty] at hPjoin
          have hEmptyEq : ∀ a b : Fin n, Joins id (∅ : Set (Sym2 (Fin n))) a b → a = b := by
            intro a b hj
            induction hj with
            | refl => rfl
            | tail _ hstep _ => obtain ⟨_, hg, _⟩ := hstep; exact False.elim hg
          exact hpne (hEmptyEq p.1 p.2 hPjoin)
        obtain ⟨e', he'P, he'max⟩ := Finset.exists_max_image P s.wt hPne
        obtain ⟨he'F, he'not⟩ := Finset.mem_filter.mp he'P
        have he'_ne_e : e' ≠ e := fun h => heG (h ▸ s.spanning.subset he'F)
        -- Key cut-exchange inequality for any spanning forest `T` of `G'` containing `e`.
        have hT_with_e : ∀ T : Finset (Sym2 (Fin n)),
            IsSpanningForest id G' T →
            e ∈ T →
            ∑ f ∈ s.forest, s.wt f ≤ (∑ f ∈ T.erase e, s.wt f) + s.wt e' := by
          intro T hTspan heT
          have henotT : ¬Joins id ((T.erase e : Finset (Sym2 (Fin n))) : Set _) p.1 p.2 := by
            rw [Finset.coe_erase]; exact (isAcyclic_iff.mp hTspan.isAcyclic) e heT p.1 p.2 hep
          obtain ⟨h, hhP, hcut⟩ :=
            hPjoin.exists_mem_edgeCut
              (P := {x | Joins id ((T.erase e : Finset (Sym2 (Fin n))) : Set _) p.1 x})
              (Joins.refl p.1) henotT
          obtain ⟨x, y, hxy, hx, hy⟩ := Graph.mem_edgeCut_iff.mp hcut
          simp only [Set.mem_ofPred_eq] at hx hy
          have hhF : h ∈ s.forest := (Finset.mem_filter.mp (Finset.mem_coe.mp hhP)).1
          have hhG : h ∈ s.edges := s.spanning.subset hhF
          have hsepT : ¬Joins id ((T.erase e : Finset (Sym2 (Fin n))) : Set _) x y :=
            fun hxy' => hy (hx.trans hxy')
          let T' := Insert.insert h (T.erase e)
          have hh_not_Ter : h ∉ T.erase e := fun hm =>
            hsepT (Joins.of_mem (Finset.mem_coe.mpr hm) hxy)
          have hT'sub : T' ⊆ s.edges := by
            intro f hf
            rcases Finset.mem_insert.mp hf with rfl | hfT
            · exact hhG
            · have hfG' := hTspan.subset (Finset.mem_of_mem_erase hfT)
              exact (Finset.mem_insert.mp hfG').resolve_left (Finset.ne_of_mem_erase hfT)
          have hT'acyc : IsAcyclic id (T' : Set (Sym2 (Fin n))) :=
            isAcyclic_insert_of_not_joins
              (hTspan.isAcyclic.mono (Finset.coe_subset.mpr (Finset.erase_subset e T))) hxy hsepT
          have hT'joins_e : Joins id (T' : Set (Sym2 (Fin n))) p.1 p.2 := by
            have hsubT' :
                ((T.erase e : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆
                  (T' : Set (Sym2 (Fin n))) :=
              Finset.coe_subset.mpr (Finset.subset_insert h (T.erase e))
            have hhT' : h ∈ (T' : Set (Sym2 (Fin n))) :=
              Finset.mem_coe.mpr (Finset.mem_insert_self h _)
            have h2 := hTspan.joins h (Finset.mem_insert_of_mem hhG) x y hxy
            rw [← Finset.insert_erase heT, Finset.coe_insert, joins_insert_iff] at h2
            rcases h2 with h0 | ⟨a, b, hab, hxa, hby⟩
            · exact absurd h0 hsepT
            · rcases Sym2.eq_iff.mp (hep.symm.trans hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (hxa.mono hsubT').symm.trans
                  ((Joins.of_mem hhT' hxy).trans (hby.mono hsubT').symm)
              · exact (hby.mono hsubT').trans
                  ((Joins.of_mem hhT' hxy).symm.trans (hxa.mono hsubT'))
          have hT'span : IsSpanningForest id s.edges T' := by
            refine ⟨hT'sub, hT'acyc, fun f hfG c d hcd => ?_⟩
            refine (hTspan.joins f (Finset.mem_insert_of_mem hfG) c d hcd).of_forall ?_
            intro g hg c' d' hcd'
            by_cases hge : g = e
            · subst hge
              rcases Sym2.eq_iff.mp (hep.symm.trans hcd') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hT'joins_e
              · exact hT'joins_e.symm
            · exact Joins.of_mem (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hge, Finset.mem_coe.mp hg⟩))) hcd'
          have hminT' := s.minimal T' hT'span
          have hsumT' : ∑ f ∈ T', s.wt f = s.wt h + ∑ f ∈ T.erase e, s.wt f :=
            Finset.sum_insert hh_not_Ter
          have hh_le : s.wt h ≤ s.wt e' := he'max h (Finset.mem_coe.mp hhP)
          omega
        by_cases hw : w < s.wt e'
        · -- Evict `e'` and insert `e`.
          let F' := Insert.insert e (s.forest.erase e')
          have he_not_Fer : e ∉ s.forest.erase e' := fun hm =>
            heG (s.spanning.subset (Finset.mem_of_mem_erase hm))
          have hF'sub : F' ⊆ G' :=
            Finset.insert_subset (Finset.mem_insert_self e _)
              ((Finset.erase_subset e' s.forest).trans
                (s.spanning.subset.trans (Finset.subset_insert e _)))
          have hF'acyc : IsAcyclic id (F' : Set (Sym2 (Fin n))) :=
            isAcyclic_insert_of_not_joins
              (s.spanning.isAcyclic.mono (Finset.coe_subset.mpr (Finset.erase_subset e' s.forest)))
              hep he'not
          have hF'joins_e' : ∀ a b : Fin n, e' = s(a, b) → Joins id (F' : Set _) a b := by
            have h1 := hjoin
            rw [← Finset.insert_erase he'F, Finset.coe_insert, joins_insert_iff] at h1
            rcases h1 with h0 | ⟨x, y, hxy, hpx, hyp⟩
            · exact absurd h0 he'not
            · have hsubF' :
                  ((s.forest.erase e' : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆
                    (F' : Set (Sym2 (Fin n))) :=
                Finset.coe_subset.mpr (Finset.subset_insert e _)
              have heF' : e ∈ (F' : Set (Sym2 (Fin n))) :=
                Finset.mem_coe.mpr (Finset.mem_insert_self e _)
              have hjxy : Joins id (F' : Set _) x y :=
                (hpx.mono hsubF').symm.trans ((Joins.of_mem heF' hep).trans (hyp.mono hsubF').symm)
              intro a b hab
              rcases Sym2.eq_iff.mp (hxy.symm.trans hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hjxy
              · exact hjxy.symm
          have hF'span : IsSpanningForest id G' F' := by
            refine ⟨hF'sub, hF'acyc, fun f hfG' a b hab => ?_⟩
            rcases Finset.mem_insert.mp hfG' with rfl | hfG
            · exact Joins.of_mem (Finset.mem_coe.mpr (Finset.mem_insert_self f _)) hab
            · refine (s.spanning.joins f hfG a b hab).of_forall ?_
              intro g hg c d hcd
              by_cases hge' : g = e'
              · subst hge'; exact hF'joins_e' c d hcd
              · exact Joins.of_mem (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨hge', Finset.mem_coe.mp hg⟩))) hcd
          have hF'min : ∀ T : Finset (Sym2 (Fin n)),
              IsSpanningForest id G' T →
              ∑ f ∈ F', wt' f ≤ ∑ f ∈ T, wt' f := by
            intro T hTspan
            have hsumF' : ∑ f ∈ F', wt' f = w + ∑ f ∈ s.forest.erase e', s.wt f := by
              rw [Finset.sum_insert he_not_Fer]
              dsimp only [wt']
              rw [Function.update_self]
              congr 1
              exact Finset.sum_congr rfl fun f hf =>
                hwt'_old f (s.spanning.subset (Finset.mem_of_mem_erase hf))
            have hsumF_old : ∑ f ∈ s.forest, s.wt f = s.wt e' + ∑ f ∈ s.forest.erase e', s.wt f :=
              (Finset.add_sum_erase s.forest s.wt he'F).symm
            by_cases heT : e ∈ T
            · have hsumT : ∑ f ∈ T, wt' f = w + ∑ f ∈ T.erase e, s.wt f := by
                rw [← Finset.add_sum_erase T wt' heT]
                dsimp only [wt']
                rw [Function.update_self]
                congr 1
                refine Finset.sum_congr rfl fun f hf => hwt'_old f ?_
                have hfG' := hTspan.subset (Finset.mem_of_mem_erase hf)
                exact (Finset.mem_insert.mp hfG').resolve_left (Finset.ne_of_mem_erase hf)
              have hle := hT_with_e T hTspan heT
              omega
            · have hTsub : T ⊆ s.edges := fun f hf =>
                (Finset.mem_insert.mp (hTspan.subset hf)).resolve_left fun h => heT (h ▸ hf)
              have hTspan_old : IsSpanningForest id s.edges T :=
                ⟨hTsub, hTspan.isAcyclic, fun f hf => hTspan.joins f (Finset.mem_insert_of_mem hf)⟩
              have hsumT : ∑ f ∈ T, wt' f = ∑ f ∈ T, s.wt f :=
                Finset.sum_congr rfl fun f hf => hwt'_old f (hTsub hf)
              have hle := s.minimal T hTspan_old
              omega
          refine ⟨(some e', true), ⟨G', wt', F', hloopless', hF'span, hF'min⟩, (),
            rfl, rfl, he'F, rfl⟩
        · -- Keep `s.forest` unchanged.
          have hF'span : IsSpanningForest id G' s.forest := by
            refine ⟨s.spanning.subset.trans (Finset.subset_insert e _), s.spanning.isAcyclic,
              fun f hfG' a b hab => ?_⟩
            rcases Finset.mem_insert.mp hfG' with rfl | hfG
            · rcases Sym2.eq_iff.mp (hep.symm.trans hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hjoin
              · exact hjoin.symm
            · exact s.spanning.joins f hfG a b hab
          have hF'min : ∀ T : Finset (Sym2 (Fin n)),
              IsSpanningForest id G' T →
              ∑ f ∈ s.forest, wt' f ≤ ∑ f ∈ T, wt' f := by
            intro T hTspan
            have hsumF : ∑ f ∈ s.forest, wt' f = ∑ f ∈ s.forest, s.wt f :=
              Finset.sum_congr rfl fun f hf => hwt'_old f (s.spanning.subset hf)
            by_cases heT : e ∈ T
            · have hsumT : ∑ f ∈ T, wt' f = w + ∑ f ∈ T.erase e, s.wt f := by
                rw [← Finset.add_sum_erase T wt' heT]
                dsimp only [wt']
                rw [Function.update_self]
                congr 1
                refine Finset.sum_congr rfl fun f hf => hwt'_old f ?_
                have hfG' := hTspan.subset (Finset.mem_of_mem_erase hf)
                exact (Finset.mem_insert.mp hfG').resolve_left (Finset.ne_of_mem_erase hf)
              have hle := hT_with_e T hTspan heT
              omega
            · have hTsub : T ⊆ s.edges := fun f hf =>
                (Finset.mem_insert.mp (hTspan.subset hf)).resolve_left fun h => heT (h ▸ hf)
              have hTspan_old : IsSpanningForest id s.edges T :=
                ⟨hTsub, hTspan.isAcyclic, fun f hf => hTspan.joins f (Finset.mem_insert_of_mem hf)⟩
              have hsumT : ∑ f ∈ T, wt' f = ∑ f ∈ T, s.wt f :=
                Finset.sum_congr rfl fun f hf => hwt'_old f (hTsub hf)
              have hle := s.minimal T hTspan_old
              omega
          refine ⟨(none, false), ⟨G', wt', s.forest, hloopless', hF'span, hF'min⟩, (),
            rfl, rfl, rfl⟩
      · -- Bridge case: `p.1` and `p.2` are disconnected in `s.forest`, so insert `e` into `F`.
        let F' := Insert.insert e s.forest
        have he_not_F : e ∉ s.forest := fun hm => heG (s.spanning.subset hm)
        have hF'span : IsSpanningForest id G' F' := by
          refine ⟨Finset.insert_subset_insert e s.spanning.subset,
            isAcyclic_insert_of_not_joins s.spanning.isAcyclic hep hjoin,
            fun f hfG' a b hab => ?_⟩
          rcases Finset.mem_insert.mp hfG' with rfl | hfG
          · exact Joins.of_mem (Finset.mem_coe.mpr (Finset.mem_insert_self f _)) hab
          · exact (s.spanning.joins f hfG a b hab).mono
              (Finset.coe_subset.mpr (Finset.subset_insert e _))
        have hF'min : ∀ T : Finset (Sym2 (Fin n)),
            IsSpanningForest id G' T →
            ∑ f ∈ F', wt' f ≤ ∑ f ∈ T, wt' f := by
          intro T hTspan
          have heT : e ∈ T := by
            by_contra hnot
            have hTsub : T ⊆ s.edges := fun f hf =>
              (Finset.mem_insert.mp (hTspan.subset hf)).resolve_left fun h => hnot (h ▸ hf)
            have hj := hTspan.joins e (Finset.mem_insert_self e _) p.1 p.2 hep
            have hj_old : Joins id (s.forest : Set _) p.1 p.2 :=
              hj.of_forall fun g hg a b hab =>
                s.spanning.joins g (hTsub (Finset.mem_coe.mp hg)) a b hab
            exact hjoin hj_old
          have hTsub_er : T.erase e ⊆ s.edges := fun f hf =>
            (Finset.mem_insert.mp (hTspan.subset (Finset.mem_of_mem_erase hf))).resolve_left
              (Finset.ne_of_mem_erase hf)
          have hTer_span : IsSpanningForest id s.edges (T.erase e) := by
            refine ⟨hTsub_er,
              hTspan.isAcyclic.mono (Finset.coe_subset.mpr (Finset.erase_subset e T)),
              fun f hfG a b hab => ?_⟩
            have hj := hTspan.joins f (Finset.mem_insert_of_mem hfG) a b hab
            rw [← Finset.insert_erase heT, Finset.coe_insert, joins_insert_iff] at hj
            rcases hj with h0 | ⟨x, y, hxy, hax, hyb⟩
            · exact h0
            · exfalso
              -- `a, b` are joined in `s.forest` (hence in `s.edges`), while `T.erase e ⊆ s.edges`,
              -- so `x` and `y` would be joined in `s.forest`, contradicting `hjoin`!
              have hax' : Joins id (s.forest : Set _) a x :=
                hax.of_forall fun g hg c d hcd =>
                  s.spanning.joins g (hTsub_er (Finset.mem_coe.mp hg)) c d hcd
              have hyb' : Joins id (s.forest : Set _) y b :=
                hyb.of_forall fun g hg c d hcd =>
                  s.spanning.joins g (hTsub_er (Finset.mem_coe.mp hg)) c d hcd
              have hxy_F : Joins id (s.forest : Set _) x y :=
                hax'.symm.trans ((s.spanning.joins f hfG a b hab).trans hyb'.symm)
              rcases Sym2.eq_iff.mp (hep.symm.trans hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hjoin hxy_F
              · exact hjoin hxy_F.symm
          have hsumF' : ∑ f ∈ F', wt' f = w + ∑ f ∈ s.forest, s.wt f := by
            rw [Finset.sum_insert he_not_F]
            dsimp only [wt']
            rw [Function.update_self]
            congr 1
            exact Finset.sum_congr rfl fun f hf => hwt'_old f (s.spanning.subset hf)
          have hsumT : ∑ f ∈ T, wt' f = w + ∑ f ∈ T.erase e, s.wt f := by
            rw [← Finset.add_sum_erase T wt' heT]
            dsimp only [wt']
            rw [Function.update_self]
            congr 1
            exact Finset.sum_congr rfl fun f hf => hwt'_old f (hTsub_er hf)
          have hle := s.minimal (T.erase e) hTer_span
          omega
        refine ⟨(none, true), ⟨G', wt', F', hloopless', hF'span, hF'min⟩, (), rfl, rfl, rfl⟩
    | delete e =>
      have heG : e ∈ s.edges := hv
      let G' := s.edges.erase e
      have hloopless' : ∀ f ∈ G', ¬f.IsDiag := fun f hf =>
        s.loopless f (Finset.mem_of_mem_erase hf)
      by_cases heF : e ∈ s.forest
      · let Fer := s.forest.erase e
        let p := edgeEndpoints e
        have hep : e = s(p.1, p.2) := (edgeEndpoints_mk e).symm
        have hsep_e : ¬Joins id (Fer : Set (Sym2 (Fin n))) p.1 p.2 := by
          rw [Finset.coe_erase]; exact (isAcyclic_iff.mp s.spanning.isAcyclic) e heF p.1 p.2 hep
        let C := G'.filter fun g =>
          ¬Joins id (Fer : Set (Sym2 (Fin n))) (edgeEndpoints g).1 (edgeEndpoints g).2
        by_cases hCne : C.Nonempty
        · -- Cut-replacement case: pick minimum-weight edge `e' ∈ C`.
          obtain ⟨e', he'C, he'min⟩ := Finset.exists_min_image C s.wt hCne
          obtain ⟨he'G', he'sep⟩ := Finset.mem_filter.mp he'C
          have he'G : e' ∈ s.edges := Finset.mem_of_mem_erase he'G'
          have he'_ne_e : e' ≠ e := Finset.ne_of_mem_erase he'G'
          have he'_not_F : e' ∉ s.forest := fun hm =>
            he'sep (Joins.of_mem (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨he'_ne_e, hm⟩))
              (edgeEndpoints_mk e').symm)
          let F' := Insert.insert e' Fer
          have hF'acyc : IsAcyclic id (F' : Set (Sym2 (Fin n))) :=
            isAcyclic_insert_of_not_joins
              (s.spanning.isAcyclic.mono (Finset.coe_subset.mpr (Finset.erase_subset e s.forest)))
              (edgeEndpoints_mk e').symm he'sep
          -- Every edge of `s.edges` whose ends were separated in `Fer` connects the `p.1` and `p.2`
          -- components of `Fer` (since `s.forest` spans `s.edges`).
          have hbridge_cut : ∀ g ∈ G', ∀ a b : Fin n, g = s(a, b) →
              ¬Joins id (Fer : Set _) a b →
              (Joins id (Fer : Set _) p.1 a ∧ Joins id (Fer : Set _) p.2 b) ∨
              (Joins id (Fer : Set _) p.1 b ∧ Joins id (Fer : Set _) p.2 a) := by
            intro g hgG' a b hab hsep_ab
            have hj := s.spanning.joins g (Finset.mem_of_mem_erase hgG') a b hab
            rw [← Finset.insert_erase heF, Finset.coe_insert, joins_insert_iff] at hj
            rcases hj with h0 | ⟨x, y, hxy, hax, hyb⟩
            · exact absurd h0 hsep_ab
            · rcases Sym2.eq_iff.mp (hep.symm.trans hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨hax.symm, hyb⟩
              · exact Or.inr ⟨hyb, hax.symm⟩
          have hF'joins_e : Joins id (F' : Set _) p.1 p.2 := by
            have hsubF' : (Fer : Set (Sym2 (Fin n))) ⊆ (F' : Set (Sym2 (Fin n))) :=
              Finset.coe_subset.mpr (Finset.subset_insert e' Fer)
            have he'F' : e' ∈ (F' : Set _) := Finset.mem_coe.mpr (Finset.mem_insert_self e' _)
            rcases hbridge_cut e' he'G' _ _ (edgeEndpoints_mk e').symm he'sep with
              ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact (h1.mono hsubF').trans ((Joins.of_mem he'F' (edgeEndpoints_mk e').symm).trans
                (h2.mono hsubF').symm)
            · exact (h1.mono hsubF').trans
                ((Joins.of_mem he'F' (edgeEndpoints_mk e').symm).symm.trans
                  (h2.mono hsubF').symm)
          have hF'span : IsSpanningForest id G' F' := by
            refine ⟨Finset.insert_subset he'G' (Finset.erase_subset_erase e s.spanning.subset),
              hF'acyc, fun f hfG' a b hab => ?_⟩
            refine (s.spanning.joins f (Finset.mem_of_mem_erase hfG') a b hab).of_forall ?_
            intro g hg c d hcd
            by_cases hge : g = e
            · subst hge
              rcases Sym2.eq_iff.mp (hep.symm.trans hcd) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hF'joins_e
              · exact hF'joins_e.symm
            · exact Joins.of_mem (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hge, Finset.mem_coe.mp hg⟩))) hcd
          have hF'min : ∀ T : Finset (Sym2 (Fin n)),
              IsSpanningForest id G' T →
              ∑ f ∈ F', s.wt f ≤ ∑ f ∈ T, s.wt f := by
            intro T hTspan
            -- `p.1` and `p.2` are joined in `F'`, hence in `G'`, hence in `T`.
            have hjT : Joins id (T : Set _) p.1 p.2 :=
              hF'joins_e.of_forall fun g hg a b hab =>
                hTspan.joins g (hF'span.subset (Finset.mem_coe.mp hg)) a b hab
            let PT := T.filter fun g => ¬Joins id ((T.erase g : Finset _) : Set _) p.1 p.2
            have hPTjoin : Joins id (PT : Set _) p.1 p.2 :=
              joins_pathEdges_of_isAcyclic hTspan.isAcyclic p.1 p.2 hjT
            obtain ⟨h, hhPT, hcut⟩ :=
              hPTjoin.exists_mem_edgeCut
                (P := {x | Joins id (Fer : Set _) p.1 x}) (Joins.refl p.1) hsep_e
            obtain ⟨x, y, hxy, hx, hy⟩ := Graph.mem_edgeCut_iff.mp hcut
            simp only [Set.mem_ofPred_eq] at hx hy
            obtain ⟨hhT, hhnotT⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hhPT)
            have hhG' : h ∈ G' := hTspan.subset hhT
            have hhC : h ∈ C := by
              refine Finset.mem_filter.mpr ⟨hhG', fun hj => ?_⟩
              rcases Sym2.eq_iff.mp ((edgeEndpoints_mk h).trans hxy) with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hy (hx.trans (h1 ▸ h2 ▸ hj))
              · exact hy (hx.trans (h1 ▸ h2 ▸ hj.symm))
            have hle_wt : s.wt e' ≤ s.wt h := he'min h hhC
            -- Exchange `h` for `e` in `T` to obtain a spanning forest `T'` of `s.edges`.
            let T' := Insert.insert e (T.erase h)
            have he_not_Ter : e ∉ T.erase h := fun hm =>
              (Finset.ne_of_mem_erase (hTspan.subset (Finset.mem_of_mem_erase hm))) rfl
            have hT'acyc : IsAcyclic id (T' : Set (Sym2 (Fin n))) :=
              isAcyclic_insert_of_not_joins
                (hTspan.isAcyclic.mono (Finset.coe_subset.mpr (Finset.erase_subset h T)))
                hep hhnotT
            have hT'joins_h : ∀ a b, h = s(a, b) → Joins id (T' : Set _) a b := by
              have h1 := hjT
              rw [← Finset.insert_erase hhT, Finset.coe_insert, joins_insert_iff] at h1
              rcases h1 with h0 | ⟨u, v, huv, hpu, hvp⟩
              · exact absurd h0 hhnotT
              · have hsubT' :
                    ((T.erase h : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆
                      (T' : Set (Sym2 (Fin n))) :=
                  Finset.coe_subset.mpr (Finset.subset_insert e _)
                have heT' : e ∈ (T' : Set _) := Finset.mem_coe.mpr (Finset.mem_insert_self e _)
                have hjuv : Joins id (T' : Set _) u v :=
                  (hpu.mono hsubT').symm.trans
                    ((Joins.of_mem heT' hep).trans (hvp.mono hsubT').symm)
                intro a b hab
                rcases Sym2.eq_iff.mp (huv.symm.trans hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hjuv
                · exact hjuv.symm
            have hT'span : IsSpanningForest id s.edges T' := by
              refine ⟨Finset.insert_subset heG
                ((Finset.erase_subset h T).trans (hTspan.subset.trans (Finset.erase_subset e _))),
                hT'acyc, fun f hfG a b hab => ?_⟩
              by_cases hfe : f = e
              · subst hfe; exact Joins.of_mem (Finset.mem_coe.mpr (Finset.mem_insert_self f _)) hab
              · refine (hTspan.joins f (Finset.mem_erase.mpr ⟨hfe, hfG⟩) a b hab).of_forall ?_
                intro g hg c d hcd
                by_cases hgh : g = h
                · subst hgh; exact hT'joins_h c d hcd
                · exact Joins.of_mem (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                    (Finset.mem_erase.mpr ⟨hgh, Finset.mem_coe.mp hg⟩))) hcd
            have hmin_old := s.minimal T' hT'span
            have hsumF' : ∑ f ∈ F', s.wt f = s.wt e' + ∑ f ∈ Fer, s.wt f :=
              Finset.sum_insert fun hm => he'_not_F (Finset.mem_of_mem_erase hm)
            have hsumF_old : ∑ f ∈ s.forest, s.wt f = s.wt e + ∑ f ∈ Fer, s.wt f :=
              (Finset.add_sum_erase s.forest s.wt heF).symm
            have hsumT' : ∑ f ∈ T', s.wt f = s.wt e + ∑ f ∈ T.erase h, s.wt f :=
              Finset.sum_insert he_not_Ter
            have hsumT : ∑ f ∈ T, s.wt f = s.wt h + ∑ f ∈ T.erase h, s.wt f :=
              (Finset.add_sum_erase T s.wt hhT).symm
            omega
          refine ⟨(true, some (e', s.wt e')), ⟨G', s.wt, F', hloopless', hF'span, hF'min⟩, (),
            rfl, rfl, heF, he'G', he'_not_F, rfl, rfl⟩
        · -- No replacement edge crosses the cut: `Fer` already spans `G'`.
          rw [Finset.not_nonempty_iff_eq_empty] at hCne
          have hFerspan : IsSpanningForest id G' Fer := by
            refine ⟨Finset.erase_subset_erase e s.spanning.subset,
              s.spanning.isAcyclic.mono (Finset.coe_subset.mpr (Finset.erase_subset e s.forest)),
              fun f hfG' a b hab => ?_⟩
            have hf_not_C : f ∉ C := by rw [hCne]; exact Finset.notMem_empty f
            have hj : Joins id (Fer : Set _) (edgeEndpoints f).1 (edgeEndpoints f).2 := by
              by_contra hnot
              exact hf_not_C (Finset.mem_filter.mpr ⟨hfG', hnot⟩)
            rcases Sym2.eq_iff.mp ((edgeEndpoints_mk f).trans hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hj
            · exact hj.symm
          have hFermin : ∀ T : Finset (Sym2 (Fin n)),
              IsSpanningForest id G' T →
              ∑ f ∈ Fer, s.wt f ≤ ∑ f ∈ T, s.wt f := by
            intro T hTspan
            have hsepT : ¬Joins id (T : Set _) p.1 p.2 := fun hj =>
              hsep_e (hj.of_forall fun g hg a b hab =>
                hFerspan.joins g (hTspan.subset (Finset.mem_coe.mp hg)) a b hab)
            let T' := Insert.insert e T
            have he_not_T : e ∉ T := fun hm => (Finset.ne_of_mem_erase (hTspan.subset hm)) rfl
            have hT'span : IsSpanningForest id s.edges T' := by
              refine ⟨Finset.insert_subset heG (hTspan.subset.trans (Finset.erase_subset e _)),
                isAcyclic_insert_of_not_joins hTspan.isAcyclic hep hsepT,
                fun f hfG a b hab => ?_⟩
              by_cases hfe : f = e
              · subst hfe; exact Joins.of_mem (Finset.mem_coe.mpr (Finset.mem_insert_self f _)) hab
              · exact (hTspan.joins f (Finset.mem_erase.mpr ⟨hfe, hfG⟩) a b hab).mono
                  (Finset.coe_subset.mpr (Finset.subset_insert e T))
            have hmin_old := s.minimal T' hT'span
            have hsumF_old : ∑ f ∈ s.forest, s.wt f = s.wt e + ∑ f ∈ Fer, s.wt f :=
              (Finset.add_sum_erase s.forest s.wt heF).symm
            have hsumT' : ∑ f ∈ T', s.wt f = s.wt e + ∑ f ∈ T, s.wt f :=
              Finset.sum_insert he_not_T
            omega
          refine ⟨(true, none), ⟨G', s.wt, Fer, hloopless', hFerspan, hFermin⟩, (),
            rfl, rfl, heF, rfl⟩
      · -- Non-tree edge deletion: `s.forest` remains an MSF of `G'`.
        have hFsub : s.forest ⊆ G' := fun f hf =>
          Finset.mem_erase.mpr ⟨fun h => heF (h ▸ hf), s.spanning.subset hf⟩
        have hFspan : IsSpanningForest id G' s.forest :=
          ⟨hFsub, s.spanning.isAcyclic,
            fun f hfG' => s.spanning.joins f (Finset.mem_of_mem_erase hfG')⟩
        have hFmin : ∀ T : Finset (Sym2 (Fin n)),
            IsSpanningForest id G' T →
            ∑ f ∈ s.forest, s.wt f ≤ ∑ f ∈ T, s.wt f := by
          intro T hTspan
          have hTspan_old : IsSpanningForest id s.edges T := by
            refine ⟨hTspan.subset.trans (Finset.erase_subset e _), hTspan.isAcyclic,
              fun f hfG a b hab => ?_⟩
            by_cases hfe : f = e
            · subst hfe
              exact (s.spanning.joins f hfG a b hab).of_forall fun g hg c d hcd =>
                hTspan.joins g (hFsub (Finset.mem_coe.mp hg)) c d hcd
            · exact hTspan.joins f (Finset.mem_erase.mpr ⟨hfe, hfG⟩) a b hab
          exact s.minimal T hTspan_old
        refine ⟨(false, none), ⟨G', s.wt, s.forest, hloopless', hFspan, hFmin⟩, (),
          rfl, rfl, heF, rfl⟩

/-- Unconditional finite-graph realizer for `dynamicTreeSpec n` (non-vacuity witness). -/
noncomputable def finiteDynamicTreeImpl (n : ℕ) :
    StateTransitionImpl (dynamicTreeSpec n) (canonicalExec (dynamicTreeSpec n)) where
  rep s c := s = c
  correct {s c o a c' _} hr _ he := ⟨c', hr ▸ he, rfl⟩
  total {s c} o hr hv := by
    classical
    subst hr
    cases o with
    | link e w =>
      obtain ⟨hnd, _, hsep⟩ := hv
      have hloopless' : ∀ f ∈ Insert.insert e s.forest, ¬f.IsDiag := fun f hf => by
        rcases Finset.mem_insert.mp hf with rfl | hfF
        · exact hnd
        · exact s.loopless f hfF
      have hacyc' :
          IsAcyclic id ((Insert.insert e s.forest : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) :=
        isAcyclic_insert_of_not_joins s.acyclic (edgeEndpoints_mk e).symm hsep
      exact ⟨(), ⟨Insert.insert e s.forest, Function.update s.wt e w, hloopless', hacyc'⟩, (),
        rfl, rfl⟩
    | cutIfMem e =>
      by_cases he : e ∈ s.forest
      · exact ⟨true, ⟨s.forest.erase e, s.wt,
          fun f hf => s.loopless f (Finset.mem_of_mem_erase hf),
          s.acyclic.mono (Finset.coe_subset.mpr (Finset.erase_subset e _))⟩, (),
          rfl, fun _ => ⟨rfl, rfl⟩, fun hnot => absurd he hnot⟩
      · exact ⟨false, s, (), rfl, fun hm => absurd hm he, fun _ => ⟨rfl, rfl⟩⟩
    | connected u v =>
      exact ⟨decide (Joins id (s.forest : Set _) u v), s, (), rfl, decide_eq_true_iff⟩
    | compSize v =>
      let C := Finset.univ.filter fun u : Fin n => Joins id (s.forest : Set _) v u
      exact ⟨C.card, s, (), rfl, C, fun u => by simp [C], rfl⟩
    | maxEdgeClosest r v =>
      by_cases h : r ≠ v ∧ Joins id (s.forest : Set _) r v
      · obtain ⟨e, he⟩ := exists_isClosestMaxPathEdge s.acyclic s.wt h.1 h.2
        exact ⟨some e, s, (), rfl, fun _ => ⟨e, rfl, he⟩, fun hn => absurd h hn⟩
      · exact ⟨none, s, (), rfl, fun h' => absurd h' h, fun _ => rfl⟩

/-- Unconditional finite-graph realizer for `eulerTourSpec n` (non-vacuity witness). -/
noncomputable def finiteEulerTourImpl (n : ℕ) :
    StateTransitionImpl (eulerTourSpec n) (canonicalExec (eulerTourSpec n)) where
  rep s c := s = c
  correct {s c o a c' _} hr _ he := ⟨c', hr ▸ he, rfl⟩
  total {s c} o hr hv := by
    classical
    subst hr
    cases o with
    | link e w =>
      obtain ⟨hnd, _, hsep⟩ := hv
      have hloopless' : ∀ f ∈ Insert.insert e s.forest, ¬f.IsDiag := fun f hf => by
        rcases Finset.mem_insert.mp hf with rfl | hfF
        · exact hnd
        · exact s.loopless f hfF
      have hacyc' :
          IsAcyclic id ((Insert.insert e s.forest : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) :=
        isAcyclic_insert_of_not_joins s.acyclic (edgeEndpoints_mk e).symm hsep
      exact ⟨(), ⟨Insert.insert e s.forest, Function.update s.wt e w, hloopless', hacyc'⟩, (),
        rfl, rfl⟩
    | cut e =>
      exact ⟨(), ⟨s.forest.erase e, s.wt,
        fun f hf => s.loopless f (Finset.mem_of_mem_erase hf),
        s.acyclic.mono (Finset.coe_subset.mpr (Finset.erase_subset e _))⟩, (), rfl, rfl⟩
    | maxWeightEdgeInComp v =>
      let Ecomp := s.forest.filter fun e =>
        ∃ a b : Fin n, e = s(a, b) ∧ Joins id (s.forest : Set _) v a
      by_cases hne : Ecomp.Nonempty
      · obtain ⟨e, heE, hmax⟩ := Finset.exists_max_image Ecomp s.wt hne
        obtain ⟨heF, hjoin⟩ := Finset.mem_filter.mp heE
        exact ⟨some e, s, (), rfl, heF, hjoin,
          fun g hgF hgj => hmax g (Finset.mem_filter.mpr ⟨hgF, hgj⟩)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨none, s, (), rfl, fun e heF a b hab hva => ?_⟩
        have hmem : e ∈ Ecomp := Finset.mem_filter.mpr ⟨heF, a, b, hab, hva⟩
        rw [hne] at hmem
        exact Finset.notMem_empty e hmem

/-- `finiteMSFImpl` represents states by equality. -/
theorem finiteMSFImpl_rep_refl {n : ℕ} (s : MSFState n) : (finiteMSFImpl n).rep s s := by
  unfold finiteMSFImpl; rfl

/-- `finiteDynamicTreeImpl` represents states by equality. -/
theorem finiteDynamicTreeImpl_rep_refl {n : ℕ} (s : DynamicTreeState n) :
    (finiteDynamicTreeImpl n).rep s s := by unfold finiteDynamicTreeImpl; rfl

/-- `finiteEulerTourImpl` represents states by equality. -/
theorem finiteEulerTourImpl_rep_refl {n : ℕ} (s : DynamicTreeState n) :
    (finiteEulerTourImpl n).rep s s := by unfold finiteEulerTourImpl; rfl

end ConcreteRealizers

end Papers.arxiv_2509_05157
