module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitchayut Saengrungkongka, "On
   $t$-intersecting Families of Spanning Trees", arXiv:2507.18629 (v1),
   https://arxiv.org/abs/2507.18629v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.Cayley
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Spanning Tree Enumeration and Matching-Forest Extremals

This module formalizes the spanning-tree enumeration lemmas from Pitchayut Saengrungkongka,
*"On $t$-intersecting Families of Spanning Trees"* (`arXiv:2507.18629v1`, Section 5 intro and
Section 5.3's Multivariate Cayley prerequisite; star-like tree bounds live in `StarLikeTrees.lean`):

1. **Multivariate Cayley identity**: `sum_isTree_prod_pow_ncard_neighborSet` evaluates
   $\sum_{T \in \mathcal{T}_n} \prod_{v} x_v^{\deg_T(v)} =
   \left(\prod_v x_v\right)\left(\sum_v x_v\right)^{n-2}$ over any commutative semiring `R`.
2. **Forest-extension tree counting**: helper bridges
   `isAcyclic_card_edgeFinset_add_card_connectedComponent` and `sum_connectedComponent_ncard_supp`,
   the contraction bijection `forestExtensionEquiv`, `card_spanningTrees_containing_eq` (`ℕ`), and
   `card_spanningTrees_containing_real_eq` (`ℝ`, unconditional in `r ≥ 1`).
3. **Matching-forest extremal corollary**: `IsMatchingGraph`
   formalizes vertex-disjoint matchings, proving `card_spanningTrees_containing_of_isMatchingGraph`
   (`2^t n^{n - t - 2}`), `card_spanningTrees_containing_nat_of_isMatchingGraph`, and the sharp
   `3/4` drop `card_spanningTrees_containing_le_of_not_isMatchingGraph`, together with the `Fin 4`
   witness `exists_isMatchingGraph_fin_four`.

## Source correspondence

From `tree_paper_O_n_.tex` (`arXiv:2507.18629v1`):

- `\label{lem:counting_trees}` (lines 592–599): `forestExtensionEquiv`,
  `card_spanningTrees_containing_eq`, `card_spanningTrees_containing_real_eq`.
- `\label{cor:trivial_case}` (lines 602–635): `IsMatchingGraph`,
  `card_spanningTrees_containing_of_isMatchingGraph`,
  `card_spanningTrees_containing_nat_of_isMatchingGraph`,
  `card_spanningTrees_containing_le_of_not_isMatchingGraph`.
- `\label{lem:few_star_like_trees}` prerequisite (lines 903–905):
  `sum_isTree_prod_pow_ncard_neighborSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_18629

open SimpleGraph

section MultivariateCayley

/-- **Multivariate Cayley identity.** For a finite vertex type `V` with `2 ≤ Fintype.card V` and
weights `x : V → R` in a commutative semiring, summing `∏ v, x v ^ (T.neighborSet v).ncard` over
all spanning trees `T` on `V` equals `(∏ v, x v) * (∑ v, x v) ^ (Fintype.card V - 2)`. -/
theorem sum_isTree_prod_pow_ncard_neighborSet {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (hV : 2 ≤ Fintype.card V) (x : V → R)
    [DecidablePred (fun T : SimpleGraph V ↦ T.IsTree)] :
    ∑ T ∈ (Finset.univ : Finset (SimpleGraph V)).filter (fun T ↦ T.IsTree),
        ∏ v : V, x v ^ (T.neighborSet v).ncard =
      (∏ v : V, x v) * (∑ v : V, x v) ^ (Fintype.card V - 2) := by
  classical
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let treeFin := (Finset.univ : Finset (SimpleGraph V)).filter (fun T ↦ T.IsTree)
  let anti := Finset.piAntidiag (Finset.univ : Finset V) (Fintype.card V - 2)
  let degSeq : SimpleGraph V → V → ℕ := fun T v ↦ (T.neighborSet v).ncard - 1
  have hmaps : ∀ T ∈ treeFin, degSeq T ∈ anti := fun T hT ↦
    Finset.mem_piAntidiag.mpr
      ⟨(Finset.mem_filter.mp hT).2.sum_ncard_neighborSet_sub_one, fun _ _ ↦ Finset.mem_univ _⟩
  have hprod : ∀ T ∈ treeFin,
      ∏ v : V, x v ^ (T.neighborSet v).ncard = (∏ v : V, x v ^ degSeq T v) * ∏ v : V, x v :=
    fun T hT ↦ by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [← pow_succ, Nat.sub_add_cancel ((Finset.mem_filter.mp hT).2.pos_ncard_neighborSet v)]
  calc
    ∑ T ∈ treeFin, ∏ v : V, x v ^ (T.neighborSet v).ncard
      = ∑ T ∈ treeFin, (∏ v : V, x v ^ degSeq T v) * ∏ v : V, x v := Finset.sum_congr rfl hprod
    _ = ∑ f ∈ anti, ∑ _T ∈ treeFin.filter (fun T ↦ degSeq T = f),
          (∏ v : V, x v ^ f v) * ∏ v : V, x v := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun T hT ↦ ?_
          rw [(Finset.mem_filter.mp hT).2]
    _ = ∑ f ∈ anti, ((Nat.multinomial Finset.univ f : R) * ∏ v : V, x v ^ f v) * ∏ v : V, x v := by
          refine Finset.sum_congr rfl fun f hf ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          congr 2
          have hcard_eq : (treeFin.filter (fun T ↦ degSeq T = f)).card =
              Nat.card {T : SimpleGraph V //
                T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = f v + 1} := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            congr 1; ext T
            simp only [treeFin, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun ⟨hT, hdeg⟩ ↦ ⟨hT, fun v ↦ ?_⟩, fun ⟨hT, hf'⟩ ↦ ⟨hT, funext fun v ↦ ?_⟩⟩
            · have hpos := hT.pos_ncard_neighborSet v
              have hv := congrFun hdeg v
              dsimp only [degSeq] at hv
              omega
            · simp only [degSeq, hf' v, Nat.add_sub_cancel]
          rw [hcard_eq, SimpleGraph.natCard_isTree_ncard_neighborSet_eq_succ hV f,
            ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_piAntidiag.mp hf).1).elim]
    _ = (∑ f ∈ anti, (Nat.multinomial Finset.univ f : R) * ∏ v : V, x v ^ f v) *
          ∏ v : V, x v := (Finset.sum_mul _ _ _).symm
    _ = (∏ v : V, x v) * (∑ v : V, x v) ^ (Fintype.card V - 2) := by
          rw [← Finset.sum_pow_eq_sum_piAntidiag Finset.univ x (Fintype.card V - 2), mul_comm]

end MultivariateCayley

section CountingTrees

private lemma isAcyclic_ncard_edgeSet_add_card_connectedComponent {V : Type*} [Fintype V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) [Fintype F.ConnectedComponent] :
    F.edgeSet.ncard + Fintype.card F.ConnectedComponent = Fintype.card V := by
  simpa only [Nat.card_eq_fintype_card] using hF.ncard_edgeSet_add_card_connectedComponent

/-- For an acyclic graph `F` on a finite vertex type `V`, `F.edgeFinset.card` plus the number of
connected components equals `Fintype.card V`. -/
theorem isAcyclic_card_edgeFinset_add_card_connectedComponent {V : Type*} [Fintype V]
    {F : SimpleGraph V} [Fintype F.edgeSet] [Fintype F.ConnectedComponent] (hF : F.IsAcyclic) :
    F.edgeFinset.card + Fintype.card F.ConnectedComponent = Fintype.card V := by
  rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]
  exact isAcyclic_ncard_edgeSet_add_card_connectedComponent hF

/-- The component support cardinalities of any graph on a finite vertex type sum to
`Fintype.card V`. -/
theorem sum_connectedComponent_ncard_supp {V : Type*} [Fintype V]
    (F : SimpleGraph V) [Fintype F.ConnectedComponent] :
    ∑ c : F.ConnectedComponent, c.supp.ncard = Fintype.card V := by
  simpa only [Nat.card_eq_fintype_card] using F.sum_connectedComponent_ncard_supp

private lemma adj_of_le_of_isAcyclic_of_reachable {V : Type*} {F T : SimpleGraph V}
    (hT : T.IsAcyclic) (hFT : F ≤ T) {u v : V} (hadj : T.Adj u v) (hreach : F.Reachable u v) :
    F.Adj u v := by
  classical
  obtain ⟨p⟩ := hreach
  let q : F.Path u v := p.toPath
  have hpath : (q.val.map (Hom.ofLE hFT)).IsPath :=
    q.isPath.map (f := Hom.ofLE hFT) Function.injective_id
  have heq := congrArg (fun r : T.Path u v ↦ r.val.edges)
    ((hT.subsingleton_path u v).elim ⟨_, hpath⟩ (Path.singleton hadj))
  simp only [Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq,
    Path.singleton_coe, Walk.edges_cons, Walk.edges_nil] at heq
  exact q.val.adj_of_mem_edges (heq ▸ List.mem_singleton_self _)

/-- Contraction of `T : SimpleGraph V` along the connected components of `F`. -/
@[expose] noncomputable def contractGraph {V : Type*} (F T : SimpleGraph V) :
    SimpleGraph F.ConnectedComponent where
  Adj c₁ c₂ := c₁ ≠ c₂ ∧ ∃ u ∈ c₁.supp, ∃ v ∈ c₂.supp, T.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem contractGraph_def {V : Type*} (F T : SimpleGraph V) :
    contractGraph F T =
      { Adj := fun c₁ c₂ ↦ c₁ ≠ c₂ ∧ ∃ u ∈ c₁.supp, ∃ v ∈ c₂.supp, T.Adj u v
        symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem contractGraph_adj {V : Type*} {F T : SimpleGraph V} {c₁ c₂ : F.ConnectedComponent} :
    (contractGraph F T).Adj c₁ c₂ ↔ c₁ ≠ c₂ ∧ ∃ u ∈ c₁.supp, ∃ v ∈ c₂.supp, T.Adj u v := by
  rw [contractGraph_def]

private lemma contractGraph_connected {V : Type*} {F T : SimpleGraph V} (hT : T.Connected) :
    (contractGraph F T).Connected := by
  have _ : Nonempty F.ConnectedComponent := Nonempty.map F.connectedComponentMk hT.nonempty
  refine { preconnected := fun c₁ c₂ ↦ ?_ }
  obtain ⟨u, hu⟩ := c₁.nonempty_supp
  obtain ⟨v, hv⟩ := c₂.nonempty_supp
  obtain ⟨p⟩ := hT u v
  rw [ConnectedComponent.mem_supp_iff] at hu hv
  rw [← hu, ← hv]
  clear hu hv c₁ c₂
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hadj _ ih =>
    by_cases hab : F.connectedComponentMk a = F.connectedComponentMk b
    · exact hab ▸ ih
    · exact (Adj.reachable (contractGraph_adj.mpr ⟨hab, a, rfl, b, rfl, hadj⟩)).trans ih

private lemma ncard_sdiff_edgeSet_eq {V : Type*} [Finite V] {F T : SimpleGraph V}
    (hF : F.IsAcyclic) (hT : T.IsTree) (hFT : F ≤ T) :
    (T.edgeSet \ F.edgeSet).ncard + 1 = Nat.card F.ConnectedComponent := by
  have hadd := Set.ncard_sdiff_add_ncard_of_subset (SimpleGraph.edgeSet_mono hFT) (Set.toFinite _)
  have hT_card := hT.ncard_edgeSet_add_one
  have hF_card := hF.ncard_edgeSet_add_card_connectedComponent
  have _ : Nonempty V := hT.connected.nonempty
  have hpos : 0 < Nat.card F.ConnectedComponent := Nat.card_pos
  omega

private lemma contractGraph_isTree_and_injOn {V : Type*} [Finite V] {F T : SimpleGraph V}
    (hF : F.IsAcyclic) (hT : T.IsTree) (hFT : F ≤ T) :
    (contractGraph F T).IsTree ∧
      Set.InjOn (Sym2.map F.connectedComponentMk) (T.edgeSet \ F.edgeSet) := by
  let S := contractGraph F T
  have hS_conn : S.Connected := contractGraph_connected hT.connected
  have hmaps : Set.MapsTo (Sym2.map F.connectedComponentMk) (T.edgeSet \ F.edgeSet) S.edgeSet := by
    rintro ⟨u, v⟩ ⟨hadj, hnotF⟩
    have hne : F.connectedComponentMk u ≠ F.connectedComponentMk v := fun hmk ↦
      hnotF (adj_of_le_of_isAcyclic_of_reachable hT.isAcyclic hFT hadj
        (ConnectedComponent.exact hmk))
    exact contractGraph_adj.mpr ⟨hne, u, rfl, v, rfl, hadj⟩
  have hsurj : Set.SurjOn (Sym2.map F.connectedComponentMk) (T.edgeSet \ F.edgeSet) S.edgeSet := by
    rintro ⟨c₁, c₂⟩ he'
    obtain ⟨hne, u, hu, v, hv, hadj⟩ := contractGraph_adj.mp he'
    rw [ConnectedComponent.mem_supp_iff] at hu hv
    exact ⟨s(u, v), ⟨hadj, fun hFuv ↦ hne (hu ▸ hv ▸ ConnectedComponent.sound hFuv.reachable)⟩,
      by simp [Sym2.map_mk, hu, hv]⟩
  have hfin_diff : (T.edgeSet \ F.edgeSet).Finite := Set.toFinite _
  have hle_diff : S.edgeSet.ncard ≤ (T.edgeSet \ F.edgeSet).ncard :=
    (Set.ncard_le_ncard hsurj (hfin_diff.image _)).trans (Set.ncard_image_le hfin_diff)
  have hge_conn := hS_conn.card_vert_le_card_edgeSet_add_one
  have hdiff := ncard_sdiff_edgeSet_eq hF hT hFT
  have hedge_eq : S.edgeSet.ncard + 1 = Nat.card F.ConnectedComponent := by
    rw [Nat.card_coe_set_eq] at hge_conn; omega
  have _ := Fintype.ofFinite ↥(T.edgeSet \ F.edgeSet)
  have _ := Fintype.ofFinite ↥S.edgeSet
  let g : ↥(T.edgeSet \ F.edgeSet) → ↥S.edgeSet := hmaps.restrict _ _ _
  have hg_surj : Function.Surjective g := fun ⟨b, hb⟩ ↦ by
    obtain ⟨a, ha, rfl⟩ := hsurj hb; exact ⟨⟨a, ha⟩, rfl⟩
  have hg_card : Fintype.card ↥(T.edgeSet \ F.edgeSet) = Fintype.card ↥S.edgeSet := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq]; omega
  have hg_inj := ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, hg_card⟩).1
  have hinj : Set.InjOn (Sym2.map F.connectedComponentMk) (T.edgeSet \ F.edgeSet) :=
    fun a ha b hb hab ↦ by
      have hge : g ⟨a, ha⟩ = g ⟨b, hb⟩ := Subtype.ext hab
      exact congrArg Subtype.val (hg_inj hge)
  exact ⟨isTree_iff_connected_and_card.mpr
    ⟨hS_conn, by rw [Nat.card_coe_set_eq]; exact hedge_eq⟩, hinj⟩

private lemma existsUnique_boundary_edge {V : Type*} [Finite V] {F T : SimpleGraph V}
    (hF : F.IsAcyclic) (hT : T.IsTree) (hFT : F ≤ T) {c₁ c₂ : F.ConnectedComponent}
    (hadj : (contractGraph F T).Adj c₁ c₂) :
    ∃! p : c₁.supp × c₂.supp, T.Adj p.1.1 p.2.1 := by
  have hinj := (contractGraph_isTree_and_injOn hF hT hFT).2
  obtain ⟨hne, u₀, hu₀, v₀, hv₀, hadj₀⟩ := contractGraph_adj.mp hadj
  refine ⟨⟨⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩⟩, hadj₀, ?_⟩
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ huv
  rw [ConnectedComponent.mem_supp_iff] at hu hv hu₀ hv₀
  have hm₁ : s(u, v) ∈ T.edgeSet \ F.edgeSet :=
    ⟨huv, fun hFuv ↦ hne (hu ▸ hv ▸ ConnectedComponent.sound hFuv.reachable)⟩
  have hm₀ : s(u₀, v₀) ∈ T.edgeSet \ F.edgeSet :=
    ⟨hadj₀, fun hFuv ↦ hne (hu₀ ▸ hv₀ ▸ ConnectedComponent.sound hFuv.reachable)⟩
  have hs_eq := hinj hm₁ hm₀ (by simp [Sym2.map_mk, hu, hv, hu₀, hv₀])
  rw [Sym2.eq_iff] at hs_eq
  rcases hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (hne (hu.symm.trans hv₀)).elim

/-- Lifting a component tree `S` and boundary vertex choices `φ` back to `SimpleGraph V`. -/
@[expose] def liftForestGraph {V : Type*} (F : SimpleGraph V) (S : SimpleGraph F.ConnectedComponent)
    (φ : (c : F.ConnectedComponent) → S.neighborSet c → c.supp) : SimpleGraph V where
  Adj u v := F.Adj u v ∨
    ∃ h : S.Adj (F.connectedComponentMk u) (F.connectedComponentMk v),
      u = (φ (F.connectedComponentMk u) ⟨F.connectedComponentMk v, h⟩).1 ∧
      v = (φ (F.connectedComponentMk v) ⟨F.connectedComponentMk u, h.symm⟩).1
  symm := ⟨fun _ _ h ↦ h.elim (fun hF ↦ Or.inl hF.symm)
    fun ⟨hS, hu, hv⟩ ↦ Or.inr ⟨hS.symm, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (F.loopless.irrefl _) fun ⟨hS, _⟩ ↦ S.loopless.irrefl _ hS⟩

theorem liftForestGraph_def {V : Type*} (F : SimpleGraph V)
    (S : SimpleGraph F.ConnectedComponent)
    (φ : (c : F.ConnectedComponent) → S.neighborSet c → c.supp) :
    liftForestGraph F S φ =
      { Adj := fun u v ↦ F.Adj u v ∨
          ∃ h : S.Adj (F.connectedComponentMk u) (F.connectedComponentMk v),
            u = (φ (F.connectedComponentMk u) ⟨F.connectedComponentMk v, h⟩).1 ∧
            v = (φ (F.connectedComponentMk v) ⟨F.connectedComponentMk u, h.symm⟩).1
        symm := ⟨fun _ _ h ↦ h.elim (fun hF ↦ Or.inl hF.symm)
          fun ⟨hS, hu, hv⟩ ↦ Or.inr ⟨hS.symm, hv, hu⟩⟩
        loopless := ⟨fun _ h ↦
          h.elim (F.loopless.irrefl _) fun ⟨hS, _⟩ ↦ S.loopless.irrefl _ hS⟩ } := rfl

@[simp, grind =]
theorem liftForestGraph_adj {V : Type*} {F : SimpleGraph V}
    {S : SimpleGraph F.ConnectedComponent}
    {φ : (c : F.ConnectedComponent) → S.neighborSet c → c.supp} {u v : V} :
    (liftForestGraph F S φ).Adj u v ↔
      F.Adj u v ∨ ∃ h : S.Adj (F.connectedComponentMk u) (F.connectedComponentMk v),
        u = (φ (F.connectedComponentMk u) ⟨F.connectedComponentMk v, h⟩).1 ∧
        v = (φ (F.connectedComponentMk v) ⟨F.connectedComponentMk u, h.symm⟩).1 := by
  rw [liftForestGraph_def]

private lemma coe_supp_congr {V : Type*} {F : SimpleGraph V}
    {S : SimpleGraph F.ConnectedComponent}
    (φ : (c : F.ConnectedComponent) → S.neighborSet c → c.supp)
    {c₁ c₁' c₂ c₂' : F.ConnectedComponent} (hc₁ : c₁ = c₁') (hc₂ : c₂ = c₂')
    (h : S.Adj c₁ c₂) (h' : S.Adj c₁' c₂') :
    (φ c₁ ⟨c₂, h⟩).1 = (φ c₁' ⟨c₂', h'⟩).1 := by
  subst hc₁; subst hc₂; rfl

private lemma liftForestGraph_adj_of_pair {V : Type*} {F : SimpleGraph V}
    {S : SimpleGraph F.ConnectedComponent}
    (φ : (c : F.ConnectedComponent) → S.neighborSet c → c.supp)
    {c₁ c₂ : F.ConnectedComponent} (h : S.Adj c₁ c₂) :
    (liftForestGraph F S φ).Adj (φ c₁ ⟨c₂, h⟩).1 (φ c₂ ⟨c₁, h.symm⟩).1 := by
  have h1 : F.connectedComponentMk (φ c₁ ⟨c₂, h⟩).1 = c₁ :=
    (ConnectedComponent.mem_supp_iff _ _).mp (φ c₁ ⟨c₂, h⟩).2
  have h2 : F.connectedComponentMk (φ c₂ ⟨c₁, h.symm⟩).1 = c₂ :=
    (ConnectedComponent.mem_supp_iff _ _).mp (φ c₂ ⟨c₁, h.symm⟩).2
  have h' : S.Adj (F.connectedComponentMk (φ c₁ ⟨c₂, h⟩).1)
      (F.connectedComponentMk (φ c₂ ⟨c₁, h.symm⟩).1) := by simpa [h1, h2] using h
  exact liftForestGraph_adj.mpr (Or.inr ⟨h',
    coe_supp_congr φ h1.symm h2.symm h h', coe_supp_congr φ h2.symm h1.symm h.symm h'.symm⟩)

private lemma liftForestGraph_connected {V : Type*} (F : SimpleGraph V)
    {S : SimpleGraph F.ConnectedComponent}
    (φ : (c : F.ConnectedComponent) → S.neighborSet c → c.supp) (hS : S.Connected) :
    (liftForestGraph F S φ).Connected := by
  let T := liftForestGraph F S φ
  have hFT : F ≤ T := fun _ _ h ↦ liftForestGraph_adj.mpr (Or.inl h)
  have _ : Nonempty V := SimpleGraph.nonempty_connectedComponent_iff.mp hS.nonempty
  refine { preconnected := fun u v ↦ ?_ }
  obtain ⟨p⟩ := hS (F.connectedComponentMk u) (F.connectedComponentMk v)
  have key : ∀ {c₁ c₂ : F.ConnectedComponent} (p : S.Walk c₁ c₂) (a b : V),
      a ∈ c₁.supp → b ∈ c₂.supp → T.Reachable a b := by
    intro c₁ c₂ p
    induction p with
    | nil => intro a b ha hb; exact (ConnectedComponent.reachable_of_mem_supp _ ha hb).mono hFT
    | @cons x y z hxy _ ih =>
      intro a b ha hb
      let a' := φ x ⟨y, hxy⟩
      let w' := φ y ⟨x, hxy.symm⟩
      exact (((ConnectedComponent.reachable_of_mem_supp x ha a'.2).mono hFT).trans
        (liftForestGraph_adj_of_pair φ hxy).reachable).trans (ih w'.1 b w'.2 hb)
  exact key p u v rfl rfl

private lemma liftForestGraph_isTree {V : Type*} [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) {S : SimpleGraph F.ConnectedComponent} (hS : S.IsTree)
    (φ : (c : F.ConnectedComponent) → S.neighborSet c → c.supp) :
    (liftForestGraph F S φ).IsTree := by
  let T := liftForestGraph F S φ
  have hFT : F ≤ T := fun _ _ h ↦ liftForestGraph_adj.mpr (Or.inl h)
  have hconn : T.Connected := liftForestGraph_connected F φ hS.connected
  have hbij : Set.BijOn (Sym2.map F.connectedComponentMk) (T.edgeSet \ F.edgeSet) S.edgeSet := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u, v⟩ ⟨heT, heF⟩
      exact (liftForestGraph_adj.mp heT).elim (fun h ↦ (heF h).elim) fun ⟨hS, _⟩ ↦ hS
    · rintro ⟨u₁, v₁⟩ ⟨he₁T, he₁F⟩ ⟨u₂, v₂⟩ ⟨he₂T, he₂F⟩ hmap
      rcases liftForestGraph_adj.mp he₁T with hF₁ | ⟨hS₁, hu₁, hv₁⟩
      · exact (he₁F hF₁).elim
      · rcases liftForestGraph_adj.mp he₂T with hF₂ | ⟨hS₂, hu₂, hv₂⟩
        · exact (he₂F hF₂).elim
        · simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
          rw [Sym2.eq_iff]
          rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hu₁.trans (coe_supp_congr φ h1 h2 hS₁ hS₂) |>.trans hu₂.symm,
              hv₁.trans (coe_supp_congr φ h2 h1 hS₁.symm hS₂.symm) |>.trans hv₂.symm⟩
          · exact Or.inr ⟨hu₁.trans (coe_supp_congr φ h1 h2 hS₁ hS₂.symm) |>.trans hv₂.symm,
              hv₁.trans (coe_supp_congr φ h2 h1 hS₁.symm hS₂) |>.trans hu₂.symm⟩
    · rintro ⟨c₁, c₂⟩ hS'
      let u := (φ c₁ ⟨c₂, hS'⟩).1
      let v := (φ c₂ ⟨c₁, hS'.symm⟩).1
      have hmu : F.connectedComponentMk u = c₁ :=
        (ConnectedComponent.mem_supp_iff _ _).mp (φ c₁ ⟨c₂, hS'⟩).2
      have hmv : F.connectedComponentMk v = c₂ :=
        (ConnectedComponent.mem_supp_iff _ _).mp (φ c₂ ⟨c₁, hS'.symm⟩).2
      exact ⟨s(u, v), ⟨liftForestGraph_adj_of_pair φ hS', fun hFuv ↦
        hS'.ne (hmu ▸ hmv ▸ ConnectedComponent.sound hFuv.reachable)⟩,
        by simp [Sym2.map_mk, hmu, hmv]⟩
  have hncard_diff := hbij.ncard_eq
  have hsub := Set.ncard_sdiff_add_ncard_of_subset (SimpleGraph.edgeSet_mono hFT) (Set.toFinite _)
  have hS_card := hS.ncard_edgeSet_add_one
  have hF_card := hF.ncard_edgeSet_add_card_connectedComponent
  have _ : Nonempty V := hconn.nonempty
  have hpos : 0 < Nat.card F.ConnectedComponent := Nat.card_pos
  have hT_card : T.edgeSet.ncard + 1 = Nat.card V := by omega
  exact isTree_iff_connected_and_card.mpr
    ⟨hconn, by rw [Nat.card_coe_set_eq]; exact hT_card⟩

private lemma heq_fiber_of_graph_eq {V : Type*} {F : SimpleGraph V}
    {S₁ S₂ : SimpleGraph F.ConnectedComponent} (h : S₁ = S₂)
    (f₁ : (c : F.ConnectedComponent) → S₁.neighborSet c → c.supp)
    (f₂ : (c : F.ConnectedComponent) → S₂.neighborSet c → c.supp)
    (hf : ∀ c c' (h₁ : S₁.Adj c c') (h₂ : S₂.Adj c c'), f₁ c ⟨c', h₁⟩ = f₂ c ⟨c', h₂⟩) :
    HEq f₁ f₂ := by
  subst h; rw [heq_iff_eq]; funext c ⟨c', hc'⟩; exact hf c c' hc' hc'

/-- Component-contraction bijection: spanning trees `T` on `V` containing an acyclic graph `F`
correspond bijectively to pairs `(S, φ)` where `S` is a spanning tree on `F.ConnectedComponent`
and `φ c` selects for each neighbor `c'` of `c` in `S` the endpoint in `c.supp`. -/
noncomputable def forestExtensionEquiv {V : Type*} [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) :
    {T : SimpleGraph V // T.IsTree ∧ F ≤ T} ≃
      Σ S : {S : SimpleGraph F.ConnectedComponent // S.IsTree},
        ((c : F.ConnectedComponent) → S.1.neighborSet c → c.supp) where
  toFun T :=
    ⟨⟨contractGraph F T.1, (contractGraph_isTree_and_injOn hF T.2.1 T.2.2).1⟩,
      fun _ c' ↦ (existsUnique_boundary_edge hF T.2.1 T.2.2 c'.2).choose.1⟩
  invFun p :=
    ⟨liftForestGraph F p.1.1 p.2, liftForestGraph_isTree hF p.1.2 p.2,
      fun _ _ h ↦ liftForestGraph_adj.mpr (Or.inl h)⟩
  left_inv T := by
    rcases T with ⟨T, hT, hFT⟩
    ext u v
    simp only [liftForestGraph_adj]
    constructor
    · rintro (hFuv | ⟨hS, hu, hv⟩)
      · exact hFT hFuv
      · let p := (existsUnique_boundary_edge hF hT hFT hS).choose
        have hp : T.Adj p.1.1 p.2.1 := (existsUnique_boundary_edge hF hT hFT hS).choose_spec.1
        have hsymm_eq := (existsUnique_boundary_edge hF hT hFT hS.symm).unique
          ((existsUnique_boundary_edge hF hT hFT hS.symm).choose_spec.1)
          (y₂ := (p.2, p.1)) hp.symm
        have hv' : p.2.1 = v := (congrArg (fun q ↦ q.1.1) hsymm_eq.symm).trans hv.symm
        exact Eq.mp (congrArg₂ T.Adj hu.symm hv') hp
    · intro hTuv
      by_cases hFuv : F.Adj u v
      · exact Or.inl hFuv
      · refine Or.inr ?_
        have hne : F.connectedComponentMk u ≠ F.connectedComponentMk v := fun hmk ↦
          hFuv (adj_of_le_of_isAcyclic_of_reachable hT.isAcyclic hFT hTuv
            (ConnectedComponent.exact hmk))
        have hS : (contractGraph F T).Adj
            (F.connectedComponentMk u) (F.connectedComponentMk v) :=
          contractGraph_adj.mpr ⟨hne, u, rfl, v, rfl, hTuv⟩
        refine ⟨hS, ?_, ?_⟩
        · have hu := (existsUnique_boundary_edge hF hT hFT hS).unique
            ((existsUnique_boundary_edge hF hT hFT hS).choose_spec.1)
            (y₂ := (⟨u, rfl⟩, ⟨v, rfl⟩)) hTuv
          exact congrArg (fun p ↦ p.1.1) hu.symm
        · have hv := (existsUnique_boundary_edge hF hT hFT hS.symm).unique
            ((existsUnique_boundary_edge hF hT hFT hS.symm).choose_spec.1)
            (y₂ := (⟨v, rfl⟩, ⟨u, rfl⟩)) hTuv.symm
          exact congrArg (fun p ↦ p.1.1) hv.symm
  right_inv p := by
    rcases p with ⟨⟨S, hS⟩, φ⟩
    have hcontract : contractGraph F (liftForestGraph F S φ) = S := by
      ext c₁ c₂
      rw [contractGraph_adj]
      constructor
      · rintro ⟨hne, u, hu, v, hv, hadj⟩
        rw [ConnectedComponent.mem_supp_iff] at hu hv
        rcases liftForestGraph_adj.mp hadj with hFuv | ⟨hS', _, _⟩
        · exact (hne (hu ▸ hv ▸ ConnectedComponent.sound hFuv.reachable)).elim
        · rwa [← hu, ← hv]
      · intro hSc
        exact ⟨hSc.ne, (φ c₁ ⟨c₂, hSc⟩).1, (φ c₁ ⟨c₂, hSc⟩).2,
          (φ c₂ ⟨c₁, hSc.symm⟩).1, (φ c₂ ⟨c₁, hSc.symm⟩).2, liftForestGraph_adj_of_pair φ hSc⟩
    refine Sigma.ext (Subtype.ext hcontract) ?_
    refine heq_fiber_of_graph_eq hcontract _ φ fun c c' h₁ h₂ ↦ ?_
    have hT' := liftForestGraph_isTree hF hS φ
    have hFT' : F ≤ liftForestGraph F S φ := fun _ _ h ↦ liftForestGraph_adj.mpr (Or.inl h)
    have hspec := (existsUnique_boundary_edge hF hT' hFT' h₁).choose_spec.1
    exact congrArg Prod.fst ((existsUnique_boundary_edge hF hT' hFT' h₁).unique hspec
      (y₂ := (φ c ⟨c', h₂⟩, φ c' ⟨c, h₂.symm⟩)) (liftForestGraph_adj_of_pair φ h₂))

/-- **`\label{lem:counting_trees}` (`ℕ` form).** For any acyclic graph `F` on a finite type `V`
having at least `2` connected components, the number of spanning trees `T` containing `F` equals
`(∏ c : F.ConnectedComponent, c.supp.ncard) * (Fintype.card V) ^ (r - 2)`, where
`r = Fintype.card F.ConnectedComponent`. -/
theorem card_spanningTrees_containing_eq {V : Type*} [Fintype V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) [Fintype F.ConnectedComponent]
    (hr : 2 ≤ Fintype.card F.ConnectedComponent) :
    {T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard =
      (∏ c : F.ConnectedComponent, c.supp.ncard) *
        (Fintype.card V) ^ (Fintype.card F.ConnectedComponent - 2) := by
  classical
  rw [← Nat.card_coe_set_eq]
  change Nat.card {T : SimpleGraph V // T.IsTree ∧ F ≤ T} = _
  rw [Nat.card_congr (forestExtensionEquiv hF), Nat.card_sigma]
  have hfib : ∀ S : {S : SimpleGraph F.ConnectedComponent // S.IsTree},
      Nat.card ((c : F.ConnectedComponent) → S.1.neighborSet c → c.supp) =
        ∏ c : F.ConnectedComponent, c.supp.ncard ^ (S.1.neighborSet c).ncard := by
    intro S
    rw [Nat.card_pi]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [Nat.card_fun, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  simp_rw [hfib]
  have hsum_eq : ∑ S : {S : SimpleGraph F.ConnectedComponent // S.IsTree},
        ∏ c : F.ConnectedComponent, c.supp.ncard ^ (S.1.neighborSet c).ncard =
      ∑ S ∈ (Finset.univ : Finset (SimpleGraph F.ConnectedComponent)).filter (fun S ↦ S.IsTree),
        ∏ c : F.ConnectedComponent, c.supp.ncard ^ (S.neighborSet c).ncard :=
    Finset.sum_bij (fun S _ ↦ S.1) (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun S hS ↦ ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hsum_eq, sum_isTree_prod_pow_ncard_neighborSet hr (fun c ↦ c.supp.ncard),
    sum_connectedComponent_ncard_supp F]

/-- **`\label{lem:counting_trees}` (`ℝ` form, unconditional in `r ≥ 1`).** For any acyclic graph
`F` on a nonempty finite vertex type `V`,
`|𝒯ₙ[F]| = (∏ c, |c|) * n ^ (n - 2 - ∑ c, (|c| - 1))`. -/
theorem card_spanningTrees_containing_real_eq {V : Type*} [Fintype V] [Nonempty V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) [Fintype F.ConnectedComponent] :
    ({T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard : ℝ) =
      (∏ c : F.ConnectedComponent, (c.supp.ncard : ℝ)) *
        (Fintype.card V : ℝ) ^
          ((Fintype.card V : ℤ) - 2 - ∑ c : F.ConnectedComponent, ((c.supp.ncard : ℤ) - 1)) := by
  have hsum_sub : ∑ c : F.ConnectedComponent, ((c.supp.ncard : ℤ) - 1) =
      (Fintype.card V : ℤ) - (Fintype.card F.ConnectedComponent : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast congrArg (fun k : ℕ ↦ (k : ℤ) - Fintype.card F.ConnectedComponent)
      (sum_connectedComponent_ncard_supp F)
  have hexp : (Fintype.card V : ℤ) - 2 - ∑ c : F.ConnectedComponent, ((c.supp.ncard : ℤ) - 1) =
      (Fintype.card F.ConnectedComponent : ℤ) - 2 := by linarith
  rw [hexp]
  rcases Nat.lt_or_ge (Fintype.card F.ConnectedComponent) 2 with h1 | h2
  · have hr_pos : 0 < Fintype.card F.ConnectedComponent := Fintype.card_pos
    have hr1 : Fintype.card F.ConnectedComponent = 1 := by omega
    have hF_tree : F.IsTree :=
      ⟨SimpleGraph.card_connectedComponent_eq_one_iff.mp (by rwa [Nat.card_eq_fintype_card]), hF⟩
    have hset : {T : SimpleGraph V | T.IsTree ∧ F ≤ T} = {F} := by
      ext T
      exact ⟨fun ⟨hT, hFT⟩ ↦ ((SimpleGraph.maximal_isAcyclic_iff_isTree.mpr hF_tree).eq_of_le
        hT.isAcyclic hFT).symm, by rintro rfl; exact ⟨hF_tree, le_rfl⟩⟩
    rw [hset, Set.ncard_singleton, hr1]
    have huniq := Fintype.card_eq_one_iff.mp hr1
    let _ : Unique F.ConnectedComponent := ⟨⟨huniq.choose⟩, fun y ↦ huniq.choose_spec y⟩
    have hsupp : (default : F.ConnectedComponent).supp = Set.univ := by
      ext v; simp [Subsingleton.elim (F.connectedComponentMk v) default]
    rw [Fintype.prod_unique, hsupp, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Nat.cast_one, Int.reduceSub, zpow_neg, zpow_one]
    exact (mul_inv_cancel₀ hV_ne).symm
  · have hcast : ((Fintype.card F.ConnectedComponent : ℤ) - 2) =
        ((Fintype.card F.ConnectedComponent - 2 : ℕ) : ℤ) := by omega
    rw [card_spanningTrees_containing_eq hF h2, hcast, zpow_natCast]
    push_cast; rfl

end CountingTrees

section MatchingExtremal

/-- A graph `F` is a **`t`-matching graph** if it is acyclic, has `t` edges, and every vertex has
degree at most `1`. -/
@[expose] def IsMatchingGraph {V : Type*} (t : ℕ) (F : SimpleGraph V) : Prop :=
  F.IsAcyclic ∧ F.edgeSet.ncard = t ∧ ∀ v : V, (F.neighborSet v).ncard ≤ 1

theorem isMatchingGraph_def {V : Type*} (t : ℕ) (F : SimpleGraph V) :
    IsMatchingGraph t F =
      (F.IsAcyclic ∧ F.edgeSet.ncard = t ∧ ∀ v : V, (F.neighborSet v).ncard ≤ 1) := rfl

@[simp, grind =]
theorem isMatchingGraph_iff {V : Type*} {t : ℕ} {F : SimpleGraph V} :
    IsMatchingGraph t F ↔
      F.IsAcyclic ∧ F.edgeSet.ncard = t ∧ ∀ v : V, (F.neighborSet v).ncard ≤ 1 := by
  rw [isMatchingGraph_def]

theorem isMatchingGraph_iff_card_edgeFinset {V : Type*} {t : ℕ} {F : SimpleGraph V}
    [Fintype F.edgeSet] :
    IsMatchingGraph t F ↔
      F.IsAcyclic ∧ F.edgeFinset.card = t ∧ ∀ v : V, (F.neighborSet v).ncard ≤ 1 := by
  rw [isMatchingGraph_iff, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard]

/-- Any `t`-matching graph on a finite vertex type `V` satisfies `2 * t ≤ Fintype.card V`. -/
theorem IsMatchingGraph.two_mul_le_card {V : Type*} [Fintype V] {t : ℕ} {F : SimpleGraph V}
    (hF : IsMatchingGraph t F) : 2 * t ≤ Fintype.card V := by
  classical
  have hsum : ∑ v : V, (F.neighborSet v).ncard = 2 * t := by
    simp_rw [F.ncard_neighborSet]
    rw [F.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card,
      Set.fintypeCard_eq_ncard, hF.2.1]
  have hle : ∑ v : V, (F.neighborSet v).ncard ≤ ∑ _v : V, 1 :=
    Finset.sum_le_sum fun v _ ↦ hF.2.2 v
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hsum] at hle
  exact hle

/-- Every connected component of a matching graph has cardinality at most `2`. -/
theorem IsMatchingGraph.ncard_supp_le_two {V : Type*} [Finite V] {t : ℕ} {F : SimpleGraph V}
    (hF : IsMatchingGraph t F) (c : F.ConnectedComponent) : c.supp.ncard ≤ 2 := by
  classical
  have _ := Fintype.ofFinite V
  have _ := Fintype.ofFinite ↥c.supp
  have hedge := (hF.1.isTree_connectedComponent c).ncard_edgeSet_add_one
  rw [← ConnectedComponent.ncard_supp] at hedge
  have hsum_deg : ∑ v : c, (c.toSimpleGraph.neighborSet v).ncard =
      2 * c.toSimpleGraph.edgeSet.ncard := by
    simp_rw [c.toSimpleGraph.ncard_neighborSet]
    rw [c.toSimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card,
      Set.fintypeCard_eq_ncard]
  have hle_sum : ∑ v : c, (c.toSimpleGraph.neighborSet v).ncard ≤ ∑ _v : c, 1 :=
    Finset.sum_le_sum fun v _ ↦ (Set.ncard_le_ncard_of_injOn Subtype.val
      (fun _ hw ↦ hw) (fun _ _ _ _ h ↦ Subtype.ext h) (Set.toFinite _)).trans (hF.2.2 v.1)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, ← ConnectedComponent.ncard_supp, hsum_deg] at hle_sum
  omega

private lemma prod_ncard_supp_eq_two_pow {V : Type*} [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) [Fintype F.ConnectedComponent]
    (hle : ∀ c : F.ConnectedComponent, c.supp.ncard ≤ 2) :
    ∏ c : F.ConnectedComponent, c.supp.ncard = 2 ^ F.edgeSet.ncard := by
  have _ := Fintype.ofFinite V
  have hterm : ∀ c : F.ConnectedComponent, c.supp.ncard = 2 ^ (c.supp.ncard - 1) := fun c ↦ by
    have hpos : 0 < c.supp.ncard := Set.ncard_pos (Set.toFinite _) |>.mpr c.nonempty_supp
    rcases Nat.lt_or_eq_of_le (hle c) with hlt | heq
    · have : c.supp.ncard = 1 := by omega
      simp [this]
    · simp [heq]
  have hsum : ∑ c : F.ConnectedComponent, (c.supp.ncard - 1) = F.edgeSet.ncard := by
    have h1 : ∀ c ∈ (Finset.univ : Finset F.ConnectedComponent), 1 ≤ c.supp.ncard :=
      fun c _ ↦ Set.ncard_pos (Set.toFinite _) |>.mpr c.nonempty_supp
    rw [Finset.sum_tsub_distrib Finset.univ h1, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one, sum_connectedComponent_ncard_supp F]
    have hadd := isAcyclic_ncard_edgeSet_add_card_connectedComponent hF
    omega
  rw [Finset.prod_congr rfl fun c _ ↦ hterm c, Finset.prod_pow_eq_pow_sum, hsum]

/-- **`\label{cor:trivial_case}` (a) (`ℝ` form).** If `F` is a `t`-matching graph on a nonempty
finite vertex type `V`, then `|𝒯ₙ[F]| = 2^t n^{n - t - 2}`. -/
theorem card_spanningTrees_containing_of_isMatchingGraph {V : Type*} [Fintype V] [Nonempty V]
    {t : ℕ} {F : SimpleGraph V} (hF : IsMatchingGraph t F) :
    ({T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard : ℝ) =
      (2 : ℝ) ^ t * (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2) := by
  classical
  rw [card_spanningTrees_containing_real_eq hF.1]
  have hprod : ∏ c : F.ConnectedComponent, c.supp.ncard = 2 ^ t := by
    rw [prod_ncard_supp_eq_two_pow hF.1 hF.ncard_supp_le_two, hF.2.1]
  have hsum : ∑ c : F.ConnectedComponent, ((c.supp.ncard : ℤ) - 1) = (t : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.cast_sum, sum_connectedComponent_ncard_supp F]
    have hadd := isAcyclic_ncard_edgeSet_add_card_connectedComponent hF.1
    rw [hF.2.1] at hadd; omega
  rw [← Nat.cast_prod, hprod, hsum]; push_cast; ring_nf

/-- **`\label{cor:trivial_case}` (a) (`ℕ` form).** If `F` is a `t`-matching graph on `V` with
`t + 2 ≤ Fintype.card V`, then `|𝒯ₙ[F]| = 2^t n^{n - t - 2}`. -/
theorem card_spanningTrees_containing_nat_of_isMatchingGraph {V : Type*} [Fintype V]
    {t : ℕ} {F : SimpleGraph V} (ht : t + 2 ≤ Fintype.card V) (hF : IsMatchingGraph t F) :
    {T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard =
      2 ^ t * (Fintype.card V) ^ (Fintype.card V - t - 2) := by
  classical
  have hadd := isAcyclic_ncard_edgeSet_add_card_connectedComponent hF.1
  rw [hF.2.1] at hadd
  rw [card_spanningTrees_containing_eq hF.1 (by omega),
    prod_ncard_supp_eq_two_pow hF.1 hF.ncard_supp_le_two, hF.2.1]
  congr 2; omega

private lemma nat_le_two_pow_sub_one (q : ℕ) (hq : 1 ≤ q) : (q : ℝ) ≤ (2 : ℝ) ^ (q - 1) := by
  rcases eq_or_lt_of_le hq with rfl | h2
  · norm_num
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
    induction k with
    | zero => norm_num
    | succ m ih =>
      rw [show 2 + (m + 1) - 1 = (2 + m - 1) + 1 by omega, pow_succ]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 + m - 1) := one_le_pow₀ (by norm_num)
      have hih := ih (by omega) (by omega)
      push_cast at hih ⊢; linarith

private lemma nat_le_three_fourths_mul_two_pow_sub_one (q : ℕ) (hq : 3 ≤ q) :
    (q : ℝ) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (q - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
  induction k with
  | zero => norm_num
  | succ m ih =>
    rw [show 3 + (m + 1) - 1 = (3 + m - 1) + 1 by omega, pow_succ]
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (3 + m - 1) := by
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (3 + m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hih := ih (by omega)
    push_cast at hih ⊢; linarith

/-- **`\label{cor:trivial_case}` (b).** If `F` is acyclic with `t` edges and is not a `t`-matching
graph, then `|𝒯ₙ[F]| ≤ (3/4) * 2^t n^{n - t - 2}` (the paper states `2 * t ≤ n` globally for both
parts of `\label{cor:trivial_case}`, though part (b) holds unconditionally). -/
theorem card_spanningTrees_containing_le_of_not_isMatchingGraph {V : Type*} [Fintype V]
    {t : ℕ} {F : SimpleGraph V} (hF : F.IsAcyclic) (hedge : F.edgeSet.ncard = t)
    (hnot : ¬ IsMatchingGraph t F) :
    ({T : SimpleGraph V | T.IsTree ∧ F ≤ T}.ncard : ℝ) ≤
      (3 / 4 : ℝ) * (2 : ℝ) ^ t * (Fintype.card V : ℝ) ^ ((Fintype.card V : ℤ) - (t : ℤ) - 2) := by
  classical
  have hdeg : ∃ v₀ : V, 2 ≤ (F.neighborSet v₀).ncard := by
    by_contra! hle
    exact hnot (isMatchingGraph_iff.mpr ⟨hF, hedge, fun v ↦ Nat.lt_succ_iff.mp (hle v)⟩)
  obtain ⟨v₀, hv₀⟩ := hdeg
  have _ : Nonempty V := ⟨v₀⟩
  rw [card_spanningTrees_containing_real_eq hF]
  let c₀ := F.connectedComponentMk v₀
  have hc₀_ge3 : 3 ≤ c₀.supp.ncard := by
    have hsub : insert v₀ (F.neighborSet v₀) ⊆ c₀.supp := fun x hx ↦
      (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ rfl) fun h ↦ (c₀.mem_supp_congr_adj h).mp rfl
    have hcard := Set.ncard_insert_of_notMem (F.notMem_neighborSet_self (a := v₀)) (Set.toFinite _)
    have hle_c := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  have h1 : ∀ c ∈ (Finset.univ : Finset F.ConnectedComponent), 1 ≤ c.supp.ncard :=
    fun c _ ↦ Set.ncard_pos (Set.toFinite _) |>.mpr c.nonempty_supp
  have hsum : ∑ c : F.ConnectedComponent, (c.supp.ncard - 1) = t := by
    rw [Finset.sum_tsub_distrib Finset.univ h1, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one, sum_connectedComponent_ncard_supp F]
    have hadd := isAcyclic_ncard_edgeSet_add_card_connectedComponent hF
    omega
  have hprod_le : ∏ c : F.ConnectedComponent, (c.supp.ncard : ℝ) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ t := by
    have hc_le : ∀ c : F.ConnectedComponent, (c.supp.ncard : ℝ) ≤ (2 : ℝ) ^ (c.supp.ncard - 1) :=
      fun c ↦ nat_le_two_pow_sub_one c.supp.ncard (h1 c (Finset.mem_univ c))
    have hc₀_le := nat_le_three_fourths_mul_two_pow_sub_one c₀.supp.ncard hc₀_ge3
    have hprod_erase := Finset.prod_le_prod₀ (s := Finset.univ.erase c₀)
      (fun _ _ ↦ Nat.cast_nonneg _) (fun c _ ↦ hc_le c)
    calc ∏ c : F.ConnectedComponent, (c.supp.ncard : ℝ)
        = (c₀.supp.ncard : ℝ) * ∏ c ∈ Finset.univ.erase c₀, (c.supp.ncard : ℝ) :=
            (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀)).symm
      _ ≤ ((3 / 4 : ℝ) * (2 : ℝ) ^ (c₀.supp.ncard - 1)) *
            ∏ c ∈ Finset.univ.erase c₀, (2 : ℝ) ^ (c.supp.ncard - 1) :=
            mul_le_mul hc₀_le hprod_erase (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
              (by positivity)
      _ = (3 / 4 : ℝ) * ∏ c : F.ConnectedComponent, (2 : ℝ) ^ (c.supp.ncard - 1) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun c ↦ (2 : ℝ) ^ (c.supp.ncard - 1))
              (Finset.mem_univ c₀)]; ring
      _ = (3 / 4 : ℝ) * (2 : ℝ) ^ t := by rw [Finset.prod_pow_eq_pow_sum, hsum]
  have hsum_z : ∑ c : F.ConnectedComponent, ((c.supp.ncard : ℤ) - 1) = (t : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.cast_sum, sum_connectedComponent_ncard_supp F]
    have hadd := isAcyclic_ncard_edgeSet_add_card_connectedComponent hF
    omega
  rw [hsum_z, show (Fintype.card V : ℤ) - 2 - (t : ℤ) = (Fintype.card V : ℤ) - (t : ℤ) - 2 by ring]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right hprod_le (zpow_nonneg (Nat.cast_nonneg _) _)

end MatchingExtremal

section Witness

/-- Non-vacuity and sharpness witness on `Fin 4`: a single edge `s(0, 1)` is a `1`-matching
graph with `2^1 * 4^(4 - 1 - 2) = 8` spanning trees extending it. -/
theorem exists_isMatchingGraph_fin_four :
    ∃ F : SimpleGraph (Fin 4),
      IsMatchingGraph 1 F ∧ {T : SimpleGraph (Fin 4) | T.IsTree ∧ F ≤ T}.ncard = 8 := by
  let F : SimpleGraph (Fin 4) := SimpleGraph.edge (0 : Fin 4) 1
  have hF_acyc : F.IsAcyclic := by
    rw [show F = ⊥ ⊔ SimpleGraph.edge (0 : Fin 4) 1 from (bot_sup_eq _).symm]
    exact (SimpleGraph.isAcyclic_bot (V := Fin 4)).sup_edge_of_not_reachable (by simp)
  have hedge : F.edgeSet.ncard = 1 := by
    have hs : F.edgeSet = {s((0 : Fin 4), 1)} := by
      ext e
      simp only [F, SimpleGraph.edgeSet_edge, Set.mem_sdiff, Set.mem_singleton_iff,
        Sym2.mem_diagSet]
      exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, by rw [he, Sym2.mk_isDiag_iff]; decide⟩⟩
    rw [hs, Set.ncard_singleton]
  have hdeg : ∀ v : Fin 4, (F.neighborSet v).ncard ≤ 1 := fun v ↦ by
    have hsub : F.neighborSet v ⊆ {if v = 0 then (1 : Fin 4) else 0} := fun w hw ↦ by
      fin_cases v <;> fin_cases w <;> simp_all [F, SimpleGraph.edge_adj]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_singleton _).le
  have hM : IsMatchingGraph 1 F := isMatchingGraph_iff.mpr ⟨hF_acyc, hedge, hdeg⟩
  refine ⟨F, hM, ?_⟩
  rw [card_spanningTrees_containing_nat_of_isMatchingGraph (by norm_num) hM, Fintype.card_fin]
  norm_num

end Witness

end Papers.arxiv_2507_18629
