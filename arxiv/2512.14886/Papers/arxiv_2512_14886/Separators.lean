module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Huang, Ying Ying Ye, "Chordal signed
   graphs and signed bigraphs", arXiv:2512.14886, https://arxiv.org/abs/2512.14886. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14886.Forbidden
import Papers.arxiv_2512_14886.ForbiddenBip
import Papers.arxiv_2512_14886.ForbiddenProps
import Mathlib.Tactic.FinCases

/-!
# Minimal Separating Sets and Forbidden Configurations in Separable Bigraphs

Formalizes Section 4.1 of Huang and Ye (`arXiv:2512.14886`):
- `MinimallySeparates` and existence of a minimally separating set from `IsSeparableBigraph`
  (`exists_minimallySeparates_of_isSeparableBigraph`);
- minimal-separator structure (`minimallySeparates_positiveBiclique_and_commonNeighbor`, Lemma
  `min-ss`): `S` induces a positive biclique and same-side pairs in `S` have common neighbors in
  both components when `G` is `{C_{2k} (k ≥ 3), D}`-free;
- existence of a signed simplicial edge in `H₁` or `H₂`
  (`exists_isSignedSimplicialEdge_of_minimallySeparates`, Lemma `h1orh2`);
- a 10-vertex counterexample (`ex`, `s2_5_counterexample`) showing that the `{C_{2k} (k ≥ 3)}`-free
  hypothesis is required in the `W₅ ∪ W₆ → F₅ ∪ D` implication, together with the repaired
  theorem (`s2_5_repaired`).
-/

public section

namespace Papers.arxiv_2512_14886

open SimpleGraph SimpleGraph.SignedSimpleGraph

section MinimallySeparates

/-- `MinimallySeparates G S H₁ H₂` holds when `H₁` and `H₂` are two distinct nontrivial connected
components of `G - S` (`G.induce Sᶜ`) and every vertex in `S` has a neighbor in `H₁` and a
neighbor in `H₂`. -/
structure MinimallySeparates {V : Type*} (G : SignedSimpleGraph V) (S H₁ H₂ : Set V) : Prop where
  /-- `H₁` is disjoint from `S`. -/
  sub_compl_left : H₁ ⊆ Sᶜ
  /-- `H₂` is disjoint from `S`. -/
  sub_compl_right : H₂ ⊆ Sᶜ
  /-- `H₁` and `H₂` are disjoint. -/
  disjoint : Disjoint H₁ H₂
  /-- `H₁` induces a connected subgraph. -/
  connected_left : (G.toSimpleGraph.induce H₁).Connected
  /-- `H₂` induces a connected subgraph. -/
  connected_right : (G.toSimpleGraph.induce H₂).Connected
  /-- `H₁` induces a nontrivial signed subgraph. -/
  nontrivial_left : (G.induce H₁).IsNontrivial
  /-- `H₂` induces a nontrivial signed subgraph. -/
  nontrivial_right : (G.induce H₂).IsNontrivial
  /-- No edge of `G` joins `H₁` to `Sᶜ \ H₁`. -/
  closed_left : ∀ ⦃u⦄, u ∈ H₁ → ∀ ⦃v⦄, v ∈ Sᶜ \ H₁ → ¬ G.Adj u v
  /-- No edge of `G` joins `H₂` to `Sᶜ \ H₂`. -/
  closed_right : ∀ ⦃u⦄, u ∈ H₂ → ∀ ⦃v⦄, v ∈ Sᶜ \ H₂ → ¬ G.Adj u v
  /-- Every vertex in `S` has a neighbor in `H₁` and a neighbor in `H₂`. -/
  adj_of_mem : ∀ ⦃s⦄, s ∈ S → (∃ u ∈ H₁, G.Adj s u) ∧ (∃ v ∈ H₂, G.Adj s v)

variable {V : Type*} {G : SignedSimpleGraph V} {S H₁ H₂ : Set V}

/-- Swapping `H₁` and `H₂` preserves `MinimallySeparates`. -/
theorem MinimallySeparates.symm (h : MinimallySeparates G S H₁ H₂) :
    MinimallySeparates G S H₂ H₁ where
  sub_compl_left := h.sub_compl_right
  sub_compl_right := h.sub_compl_left
  disjoint := h.disjoint.symm
  connected_left := h.connected_right
  connected_right := h.connected_left
  nontrivial_left := h.nontrivial_right
  nontrivial_right := h.nontrivial_left
  closed_left := h.closed_right
  closed_right := h.closed_left
  adj_of_mem := fun _ hs ↦ let ⟨h1, h2⟩ := h.adj_of_mem hs; ⟨h2, h1⟩

theorem MinimallySeparates.disjoint_left_H1 (h : MinimallySeparates G S H₁ H₂) : Disjoint S H₁ :=
  Set.subset_compl_iff_disjoint_left.mp h.sub_compl_left

theorem MinimallySeparates.disjoint_left_H2 (h : MinimallySeparates G S H₁ H₂) : Disjoint S H₂ :=
  Set.subset_compl_iff_disjoint_left.mp h.sub_compl_right

theorem MinimallySeparates.notMem_S_of_mem_H1 (h : MinimallySeparates G S H₁ H₂) {u : V}
    (hu : u ∈ H₁) : u ∉ S := h.sub_compl_left hu

theorem MinimallySeparates.notMem_S_of_mem_H2 (h : MinimallySeparates G S H₁ H₂) {v : V}
    (hv : v ∈ H₂) : v ∉ S := h.sub_compl_right hv

theorem MinimallySeparates.not_adj_between (h : MinimallySeparates G S H₁ H₂) {u v : V}
    (hu : u ∈ H₁) (hv : v ∈ H₂) : ¬ G.Adj u v :=
  h.closed_left hu ⟨h.sub_compl_right hv, Set.disjoint_right.mp h.disjoint hv⟩

private lemma reachable_induce_mono {G : SimpleGraph V} {A B : Set V} (hAB : A ⊆ B)
    {u v : A} (hr : (G.induce A).Reachable u v) :
    (G.induce B).Reachable ⟨u.1, hAB u.2⟩ ⟨v.1, hAB v.2⟩ := by
  obtain ⟨p⟩ := hr
  exact ⟨p.map ({ toFun := fun x ↦ ⟨x.1, hAB x.2⟩, map_rel' := fun h ↦ h } :
    G.induce A →g G.induce B)⟩

/-- If `S` minimally separates `H₁` and `H₂`, then `H₁ ∪ S` induces a connected subgraph. -/
theorem MinimallySeparates.induce_union_connected (h : MinimallySeparates G S H₁ H₂) :
    (G.toSimpleGraph.induce (H₁ ∪ S)).Connected := by
  obtain ⟨u₀⟩ := h.connected_left.nonempty
  have hu₀ : (⟨u₀.1, Or.inl u₀.2⟩ : (H₁ ∪ S : Set V)).1 ∈ H₁ ∪ S := Or.inl u₀.2
  have hreach : ∀ z : (H₁ ∪ S : Set V),
      (G.toSimpleGraph.induce (H₁ ∪ S)).Reachable ⟨u₀.1, Or.inl u₀.2⟩ z := by
    rintro ⟨z, hz | hz⟩
    · exact reachable_induce_mono (B := H₁ ∪ S) Set.subset_union_left
        (h.connected_left.preconnected u₀ ⟨z, hz⟩)
    · obtain ⟨w, hw, hzw⟩ := (h.adj_of_mem hz).1
      have hr := reachable_induce_mono (B := H₁ ∪ S) Set.subset_union_left
        (h.connected_left.preconnected u₀ ⟨w, hw⟩)
      exact hr.trans (Adj.reachable (show (G.toSimpleGraph.induce (H₁ ∪ S)).Adj
        ⟨w, Or.inl hw⟩ ⟨z, Or.inr hz⟩ from hzw.symm))
  have : Nonempty (H₁ ∪ S : Set V) := ⟨⟨u₀.1, hu₀⟩⟩
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- If `S` minimally separates `H₁` and `H₂`, then `H₂ ∪ S` induces a connected subgraph. -/
theorem MinimallySeparates.induce_union_connected_right (h : MinimallySeparates G S H₁ H₂) :
    (G.toSimpleGraph.induce (H₂ ∪ S)).Connected :=
  h.symm.induce_union_connected

private lemma exists_adj_of_connected_nontrivial {G : SimpleGraph V} {H : Set V}
    (hconn : (G.induce H).Connected) (hne : (G.induce H).edgeSet.Nonempty)
    {u : V} (hu : u ∈ H) : ∃ v ∈ H, G.Adj u v := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ a b =>
    by_cases hua : u = a.1
    · exact ⟨b.1, b.2, hua ▸ he⟩
    · obtain ⟨p⟩ := hconn.preconnected ⟨u, hu⟩ a
      cases p with
      | nil => exact absurd rfl hua
      | @cons _ w _ huw _ => exact ⟨w.1, w.2, huw⟩

private lemma walk_not_mem_of_closed {G : SimpleGraph V} {T H : Set V}
    (hclosed : ∀ ⦃a⦄, a ∈ H → ∀ ⦃b⦄, b ∈ T \ H → ¬ G.Adj a b)
    {u v : T} (p : (G.induce T).Walk u v) (hu : u.1 ∉ H) : v.1 ∉ H := by
  induction p with
  | nil => exact hu
  | @cons a w _ haw _ ih =>
    apply ih
    intro hw
    exact hclosed hw ⟨a.2, hu⟩ haw.symm

private lemma component_connected {G : SimpleGraph V} {T : Set V} {w₀ : T} :
    let C : Set V := {v : V | ∃ hv : v ∈ T, (G.induce T).Reachable w₀ ⟨v, hv⟩}
    (G.induce C).Connected := by
  intro C
  have hw₀C : w₀.1 ∈ C := ⟨w₀.2, .refl w₀⟩
  have hlift : ∀ {a b : T} (p : (G.induce T).Walk a b),
      (ha : a.1 ∈ C) → ∃ hb : b.1 ∈ C, (G.induce C).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro a b p
    induction p with
    | nil => intro ha; exact ⟨ha, .refl _⟩
    | @cons a c b hac _ ih =>
      intro ha
      have hcC : c.1 ∈ C := ⟨c.2, ha.2.trans (Adj.reachable hac)⟩
      obtain ⟨hbC, hcb⟩ := ih hcC
      exact ⟨hbC, (Adj.reachable (show (G.induce C).Adj ⟨a.1, ha⟩ ⟨c.1, hcC⟩ from hac)).trans hcb⟩
  have : Nonempty C := ⟨⟨w₀.1, hw₀C⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨hxT, ⟨px⟩⟩ := x.2
  obtain ⟨hyT, ⟨py⟩⟩ := y.2
  obtain ⟨hxC, hwx⟩ := hlift px hw₀C
  obtain ⟨hyC, hwy⟩ := hlift py hw₀C
  exact (show (G.induce C).Reachable ⟨w₀.1, hw₀C⟩ x from hwx).symm.trans hwy

private structure SeparatingPair {V : Type*} (G : SignedSimpleGraph V)
    (S H₁ H₂ : Set V) : Prop where
  sub_compl_left : H₁ ⊆ Sᶜ
  sub_compl_right : H₂ ⊆ Sᶜ
  disjoint : Disjoint H₁ H₂
  connected_left : (G.toSimpleGraph.induce H₁).Connected
  connected_right : (G.toSimpleGraph.induce H₂).Connected
  nontrivial_left : (G.induce H₁).IsNontrivial
  nontrivial_right : (G.induce H₂).IsNontrivial
  closed_left : ∀ ⦃u⦄, u ∈ H₁ → ∀ ⦃v⦄, v ∈ Sᶜ \ H₁ → ¬ G.Adj u v
  closed_right : ∀ ⦃u⦄, u ∈ H₂ → ∀ ⦃v⦄, v ∈ Sᶜ \ H₂ → ¬ G.Adj u v

private lemma separatingPair_symm {S H₁ H₂ : Set V} (h : SeparatingPair G S H₁ H₂) :
    SeparatingPair G S H₂ H₁ where
  sub_compl_left := h.sub_compl_right
  sub_compl_right := h.sub_compl_left
  disjoint := h.disjoint.symm
  connected_left := h.connected_right
  connected_right := h.connected_left
  nontrivial_left := h.nontrivial_right
  nontrivial_right := h.nontrivial_left
  closed_left := h.closed_right
  closed_right := h.closed_left

private lemma separatingPair_erase [DecidableEq V] {S : Finset V} {H₁ H₂ : Set V}
    (h : SeparatingPair G (S : Set V) H₁ H₂) {s : V}
    (hn : ¬ ∃ u ∈ H₁, G.Adj s u) :
    ∃ H₂' : Set V, SeparatingPair G (↑(S.erase s) : Set V) H₁ H₂' := by
  let S' := S.erase s
  have hsubT : (S : Set V)ᶜ ⊆ (S' : Set V)ᶜ := by
    intro x hx hxs; exact hx (Finset.erase_subset s S hxs)
  have hclosed₁ : ∀ ⦃u⦄, u ∈ H₁ → ∀ ⦃v⦄, v ∈ (S' : Set V)ᶜ \ H₁ → ¬ G.Adj u v := by
    intro u hu v ⟨hvS', hvH1⟩ hadj
    by_cases hvs : v = s
    · exact hn ⟨u, hu, hvs ▸ hadj.symm⟩
    · have hvS : v ∉ (S : Set V) := fun hv ↦
        hvS' (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hvs, Finset.mem_coe.mp hv⟩))
      exact h.closed_left hu ⟨hvS, hvH1⟩ hadj
  obtain ⟨w₀⟩ := h.connected_right.nonempty
  have hw₀' : w₀.1 ∈ (S' : Set V)ᶜ := hsubT (h.sub_compl_right w₀.2)
  let H₂' : Set V :=
    {v : V | ∃ hv : v ∈ (S' : Set V)ᶜ, (G.toSimpleGraph.induce (S' : Set V)ᶜ).Reachable
      ⟨w₀.1, hw₀'⟩ ⟨v, hv⟩}
  have hH₂_sub : H₂ ⊆ H₂' := by
    intro v hv
    refine ⟨hsubT (h.sub_compl_right hv), ?_⟩
    exact reachable_induce_mono (fun x hx ↦ hsubT (h.sub_compl_right hx))
      (h.connected_right.preconnected w₀ ⟨v, hv⟩)
  have hdisj : Disjoint H₁ H₂' := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    obtain ⟨hx', ⟨p⟩⟩ := hx₂
    have hw₀_not : w₀.1 ∉ H₁ := Set.disjoint_right.mp h.disjoint w₀.2
    exact walk_not_mem_of_closed hclosed₁ p hw₀_not hx₁
  have hconn₂ : (G.toSimpleGraph.induce H₂').Connected := component_connected
  have hnt₂ : (G.induce H₂').IsNontrivial := by
    obtain ⟨e, he⟩ := h.nontrivial_right
    induction e using Sym2.ind with | _ x y =>
      exact isNontrivial_iff.mpr ⟨⟨x.1, hH₂_sub x.2⟩, ⟨y.1, hH₂_sub y.2⟩, he⟩
  have hclosed₂ : ∀ ⦃u⦄, u ∈ H₂' → ∀ ⦃v⦄, v ∈ (S' : Set V)ᶜ \ H₂' → ¬ G.Adj u v := by
    intro u hu v ⟨hvS', hvH₂'⟩ hadj
    obtain ⟨huS', huR⟩ := hu
    exact hvH₂' ⟨hvS', huR.trans (Adj.reachable (show (G.toSimpleGraph.induce _).Adj
      ⟨u, huS'⟩ ⟨v, hvS'⟩ from hadj))⟩
  exact ⟨H₂', ⟨fun x hx ↦ hsubT (h.sub_compl_left hx), fun _ hx ↦ hx.1, hdisj,
    h.connected_left, hconn₂, h.nontrivial_left, hnt₂, hclosed₁, hclosed₂⟩⟩

/-- Every finite separable signed bigraph admits a minimal separating set `S` between two
nontrivial components `H₁, H₂` of `G - S`. -/
theorem exists_minimallySeparates_of_isSeparableBigraph [Finite V]
    (hsep : G.IsSeparableBigraph) : ∃ S H₁ H₂, MinimallySeparates G S H₁ H₂ := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨_, ⟨f⟩⟩ := hsep
  let a := f (.inl 0); let b := f (.inl 1); let c := f (.inr 0); let d := f (.inr 1)
  have hab : G.Adj a b := f.map_adj_iff.mpr (twoK2Graph_adj_inl.mpr (by decide))
  have hcd : G.Adj c d := f.map_adj_iff.mpr (twoK2Graph_adj_inr.mpr (by decide))
  have hac : ¬ G.Adj a c := mt f.map_adj_iff.mp (not_twoK2Graph_adj_inl_inr 0 0)
  have had : ¬ G.Adj a d := mt f.map_adj_iff.mp (not_twoK2Graph_adj_inl_inr 0 1)
  have hbc : ¬ G.Adj b c := mt f.map_adj_iff.mp (not_twoK2Graph_adj_inl_inr 1 0)
  have hbd : ¬ G.Adj b d := mt f.map_adj_iff.mp (not_twoK2Graph_adj_inl_inr 1 1)
  have hne_ac : a ≠ c := f.injective.ne (by decide)
  have hne_ad : a ≠ d := f.injective.ne (by decide)
  have hne_bc : b ≠ c := f.injective.ne (by decide)
  have hne_bd : b ≠ d := f.injective.ne (by decide)
  let S₀ : Finset V := Finset.univ.filter (fun v ↦ v ∉ ({a, b, c, d} : Finset V))
  have hS₀_compl : (S₀ : Set V)ᶜ = {a, b, c, d} := by
    ext v; dsimp only [S₀]; simp; tauto
  have hinit : ∃ (S : Finset V) (H₁ H₂ : Set V), SeparatingPair G (S : Set V) H₁ H₂ := by
    refine ⟨S₀, {a, b}, {c, d}, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hS₀_compl]; intro x hx; rcases hx with rfl | rfl <;> simp
    · rw [hS₀_compl]; intro x hx; rcases hx with rfl | rfl <;> simp
    · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        rcases hx1 with rfl | rfl <;> rcases hx2 with h1 | h1
        · exact hne_ac h1
        · exact hne_ad h1
        · exact hne_bc h1
        · exact hne_bd h1
    · have : Nonempty ({a, b} : Set V) := ⟨⟨a, by simp⟩⟩
      refine ⟨fun x y ↦ ?_⟩
      have hreach_a : ∀ z : ({a, b} : Set V), (G.toSimpleGraph.induce {a, b}).Reachable
          ⟨a, by simp⟩ z := by
        rintro ⟨z, rfl | rfl⟩
        · exact .refl _
        · exact Adj.reachable hab
      exact (hreach_a x).symm.trans (hreach_a y)
    · have : Nonempty ({c, d} : Set V) := ⟨⟨c, by simp⟩⟩
      refine ⟨fun x y ↦ ?_⟩
      have hreach_c : ∀ z : ({c, d} : Set V), (G.toSimpleGraph.induce {c, d}).Reachable
          ⟨c, by simp⟩ z := by
        rintro ⟨z, rfl | rfl⟩
        · exact .refl _
        · exact Adj.reachable hcd
      exact (hreach_c x).symm.trans (hreach_c y)
    · exact isNontrivial_iff.mpr ⟨⟨a, by simp⟩, ⟨b, by simp⟩, hab⟩
    · exact isNontrivial_iff.mpr ⟨⟨c, by simp⟩, ⟨d, by simp⟩, hcd⟩
    · rw [hS₀_compl]; intro u hu v ⟨hv, hvn⟩ hadj
      rcases hv with rfl | rfl | rfl | rfl
      · exact hvn (Or.inl rfl)
      · exact hvn (Or.inr rfl)
      · rcases hu with rfl | rfl; exacts [hac hadj, hbc hadj]
      · rcases hu with rfl | rfl; exacts [had hadj, hbd hadj]
    · rw [hS₀_compl]; intro u hu v ⟨hv, hvn⟩ hadj
      rcases hv with rfl | rfl | rfl | rfl
      · rcases hu with rfl | rfl; exacts [hac hadj.symm, had hadj.symm]
      · rcases hu with rfl | rfl; exacts [hbc hadj.symm, hbd hadj.symm]
      · exact hvn (Or.inl rfl)
      · exact hvn (Or.inr rfl)
  let P : ℕ → Prop := fun n ↦
    ∃ (S : Finset V) (H₁ H₂ : Set V), S.card = n ∧ SeparatingPair G (S : Set V) H₁ H₂
  have hex : ∃ n, P n := let ⟨S, H₁, H₂, h⟩ := hinit; ⟨S.card, S, H₁, H₂, rfl, h⟩
  obtain ⟨S, H₁, H₂, hcard, hpair⟩ := Nat.find_spec hex
  refine ⟨(S : Set V), H₁, H₂, hpair.sub_compl_left, hpair.sub_compl_right, hpair.disjoint,
    hpair.connected_left, hpair.connected_right, hpair.nontrivial_left, hpair.nontrivial_right,
    hpair.closed_left, hpair.closed_right, fun s hs ↦ ⟨?_, ?_⟩⟩
  · by_contra hn
    obtain ⟨H₂', hpair'⟩ := separatingPair_erase hpair hn
    have hle := Nat.find_min' hex ⟨S.erase s, H₁, H₂', rfl, hpair'⟩
    have hlt := Finset.card_erase_lt_of_mem hs
    omega
  · by_contra hn
    obtain ⟨H₁', hpair'⟩ := separatingPair_erase (separatingPair_symm hpair) hn
    have hle := Nat.find_min' hex ⟨S.erase s, H₂, H₁', rfl, hpair'⟩
    have hlt := Finset.card_erase_lt_of_mem hs
    omega

/-- Any signed bigraph with a minimally separating set `S` between two nontrivial components is
separable (`2K₂`-containing). -/
theorem MinimallySeparates.isSeparableBigraph (h : MinimallySeparates G S H₁ H₂)
    (hbip : G.IsSignedBigraph) : G.IsSeparableBigraph := by
  obtain ⟨e₁, he₁⟩ := h.nontrivial_left
  obtain ⟨e₂, he₂⟩ := h.nontrivial_right
  induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
      have hab : G.Adj a.1 b.1 := he₁
      have hcd : G.Adj c.1 d.1 := he₂
      let φ : Fin 2 ⊕ Fin 2 → V
        | .inl 0 => a.1 | .inl 1 => b.1 | .inr 0 => c.1 | .inr 1 => d.1
      have hdisj_ac : a.1 ≠ c.1 := fun heq ↦ Set.disjoint_left.mp h.disjoint a.2 (heq ▸ c.2)
      have hdisj_ad : a.1 ≠ d.1 := fun heq ↦ Set.disjoint_left.mp h.disjoint a.2 (heq ▸ d.2)
      have hdisj_bc : b.1 ≠ c.1 := fun heq ↦ Set.disjoint_left.mp h.disjoint b.2 (heq ▸ c.2)
      have hdisj_bd : b.1 ≠ d.1 := fun heq ↦ Set.disjoint_left.mp h.disjoint b.2 (heq ▸ d.2)
      have hinj : Function.Injective φ := by
        rintro (u | u) (v | v) hxy <;> fin_cases u <;> fin_cases v <;>
          first
          | rfl | exact absurd hxy hab.ne | exact absurd hxy hab.ne'
          | exact absurd hxy hcd.ne | exact absurd hxy hcd.ne'
          | exact absurd hxy hdisj_ac | exact absurd hxy hdisj_ad
          | exact absurd hxy hdisj_bc | exact absurd hxy hdisj_bd
          | exact absurd hxy hdisj_ac.symm | exact absurd hxy hdisj_ad.symm
          | exact absurd hxy hdisj_bc.symm | exact absurd hxy hdisj_bd.symm
      refine ⟨hbip, ⟨⟨⟨φ, hinj⟩, fun {x y} ↦ ?_⟩⟩⟩
      rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;>
        first
        | exact iff_of_true hab (by decide) | exact iff_of_true hab.symm (by decide)
        | exact iff_of_true hcd (by decide) | exact iff_of_true hcd.symm (by decide)
        | exact iff_of_false (G.not_adj_self _) (by decide)
        | exact iff_of_false (h.not_adj_between a.2 c.2) (by decide)
        | exact iff_of_false (h.not_adj_between a.2 d.2) (by decide)
        | exact iff_of_false (h.not_adj_between b.2 c.2) (by decide)
        | exact iff_of_false (h.not_adj_between b.2 d.2) (by decide)
        | exact iff_of_false (fun had ↦ h.not_adj_between a.2 c.2 had.symm) (by decide)
        | exact iff_of_false (fun had ↦ h.not_adj_between a.2 d.2 had.symm) (by decide)
        | exact iff_of_false (fun had ↦ h.not_adj_between b.2 c.2 had.symm) (by decide)
        | exact iff_of_false (fun had ↦ h.not_adj_between b.2 d.2 had.symm) (by decide)

end MinimallySeparates

section MinSeparatorStructure

variable {V : Type*} {G : SignedSimpleGraph V}

private lemma walk_bipartite_parity {X Y : Set V} (hXY : G.IsSignedBigraphWith X Y) :
    ∀ {u v : V} (p : G.toSimpleGraph.Walk u v),
      (u ∈ X → (Even p.length → v ∈ X) ∧ (Odd p.length → v ∈ Y)) ∧
      (u ∈ Y → (Even p.length → v ∈ Y) ∧ (Odd p.length → v ∈ X))
  | _, _, .nil => ⟨fun hx ↦ ⟨fun _ ↦ hx, fun h ↦ by simp at h⟩,
      fun hy ↦ ⟨fun _ ↦ hy, fun h ↦ by simp at h⟩⟩
  | _, _, .cons huw q => by
    have ih := walk_bipartite_parity hXY q
    refine ⟨fun huX ↦ ?_, fun huY ↦ ?_⟩
    · have hwY := hXY.mem_of_mem_adj huX huw
      rw [Walk.length_cons, Nat.even_add_one, Nat.odd_add_one, Nat.not_even_iff_odd,
        Nat.not_odd_iff_even]
      exact ⟨(ih.2 hwY).2, (ih.2 hwY).1⟩
    · have hwX := hXY.mem_of_mem_adj' huY huw.symm
      rw [Walk.length_cons, Nat.even_add_one, Nat.odd_add_one, Nat.not_even_iff_odd,
        Nat.not_odd_iff_even]
      exact ⟨(ih.1 hwX).2, (ih.1 hwX).1⟩

private structure MinAdjWalk {V : Type*} (G : SignedSimpleGraph V) (H : Set V) (u v : V) where
  start : H
  stop : H
  walk : (G.toSimpleGraph.induce H).Walk start stop
  adj_start : G.Adj u start.1
  adj_stop : G.Adj v stop.1
  inj : Function.Injective (fun i : Fin (walk.length + 1) ↦ (walk.getVert i.val).1)
  no_left : ∀ i : Fin (walk.length + 1), 0 < i.val → ¬ G.Adj u (walk.getVert i.val).1
  no_right : ∀ i : Fin (walk.length + 1), i.val < walk.length → ¬ G.Adj v (walk.getVert i.val).1
  no_chord : ∀ i j : Fin (walk.length + 1), i.val + 1 < j.val →
    ¬ G.Adj (walk.getVert i.val).1 (walk.getVert j.val).1

private lemma exists_minAdjWalk {H : Set V} (hconn : (G.toSimpleGraph.induce H).Connected)
    {u v : V} (hu : ∃ a ∈ H, G.Adj u a) (hv : ∃ b ∈ H, G.Adj v b) :
    Nonempty (MinAdjWalk G H u v) := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ (a b : H) (p : (G.toSimpleGraph.induce H).Walk a b),
      G.Adj u a.1 ∧ G.Adj v b.1 ∧ p.length = n
  have hex : ∃ n, P n := by
    obtain ⟨a, ha, hua⟩ := hu
    obtain ⟨b, hb, hvb⟩ := hv
    obtain ⟨p⟩ := hconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨p.length, ⟨a, ha⟩, ⟨b, hb⟩, p, hua, hvb, rfl⟩
  obtain ⟨a, b, p, hua, hvb, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ {a' b' : H} (q : (G.toSimpleGraph.induce H).Walk a' b'),
      G.Adj u a'.1 → G.Adj v b'.1 → p.length ≤ q.length := by
    intro a' b' q hua' hvb'
    rw [hlen]; exact Nat.find_min' hex ⟨a', b', q, hua', hvb', rfl⟩
  refine ⟨⟨a, b, p, hua, hvb, ?_, ?_, ?_, ?_⟩⟩
  · intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne)
        (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hne)))
    have hveq : p.getVert i.val = p.getVert j.val := Subtype.ext hij
    let q := (p.take i.val).append ((p.drop j.val).copy hveq.symm rfl)
    have hqlen : q.length = i.val + (p.length - j.val) := by
      rw [Walk.length_append, Walk.length_copy, Walk.take_length, Walk.drop_length,
        Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)]
    have hle := hmin q hua hvb
    have hjle : j.val ≤ p.length := Nat.le_of_lt_succ j.isLt
    omega
  · intro i hi hadj
    have hle := hmin (p.drop i.val) hadj hvb
    rw [Walk.drop_length] at hle
    have hile : i.val ≤ p.length := Nat.le_of_lt_succ i.isLt
    omega
  · intro i hi hadj
    have hle := hmin (p.take i.val) hua hadj
    rw [Walk.take_length, Nat.min_eq_left hi.le] at hle
    omega
  · intro i j hij hadj
    have hjle : j.val ≤ p.length := Nat.le_of_lt_succ j.isLt
    have hile : i.val ≤ p.length := by omega
    let q := ((p.take i.val).concat (show (G.toSimpleGraph.induce H).Adj
      (p.getVert i.val) (p.getVert j.val) from hadj)).append (p.drop j.val)
    have hqlen : q.length = i.val + 1 + (p.length - j.val) := by
      rw [Walk.length_append, Walk.length_concat, Walk.take_length, Walk.drop_length,
        Nat.min_eq_left hile]
    have hle := hmin q hua hvb
    omega

private lemma containsTemplate_C2k_of_one_minAdjWalk_aux {S H : Set V}
    (hH : H ⊆ Sᶜ) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (w : MinAdjWalk G H u v) {k : ℕ} (hk3 : 3 ≤ k) (hk2 : 2 * k = w.walk.length + 3) :
    G.ContainsTemplate (C2k k) := by
  let f : Fin (2 * k) → V := fun i ↦
    if i.val = 0 then u
    else if _ : i.val ≤ w.walk.length + 1 then (w.walk.getVert (i.val - 1)).1
    else v
  have hf0 : ∀ i : Fin (2 * k), i.val = 0 → f i = u := fun i hi ↦ by
    dsimp only [f]; simp [hi]
  have hfm : ∀ i : Fin (2 * k), 1 ≤ i.val → i.val ≤ w.walk.length + 1 →
      f i = (w.walk.getVert (i.val - 1)).1 := fun i hi1 hi2 ↦ by
    dsimp only [f]; split_ifs <;> first | omega | rfl
  have hfv : ∀ i : Fin (2 * k), i.val = w.walk.length + 2 → f i = v := fun i hi ↦ by
    dsimp only [f]; split_ifs <;> first | omega | rfl
  refine containsTemplate_C2k_of_nat_adj hk3 f ?_ ?_ ?_
  · intro i j hij
    have hi := i.isLt; have hj := j.isLt
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (by omega)
    · by_cases hjm : j.val ≤ w.walk.length + 1
      · rw [hf0 i hi0, hfm j (by omega) hjm] at hij
        exact absurd (hij ▸ hu) (hH (w.walk.getVert (j.val - 1)).2)
      · rw [hf0 i hi0, hfv j (by omega)] at hij; exact absurd hij huv.ne
    · by_cases him : i.val ≤ w.walk.length + 1
      · rw [hfm i (by omega) him, hf0 j hj0] at hij
        exact absurd (hij.symm ▸ hu) (hH (w.walk.getVert (i.val - 1)).2)
      · rw [hfv i (by omega), hf0 j hj0] at hij; exact absurd hij.symm huv.ne
    · by_cases him : i.val ≤ w.walk.length + 1 <;> by_cases hjm : j.val ≤ w.walk.length + 1
      · rw [hfm i (by omega) him, hfm j (by omega) hjm] at hij
        have heq := congrArg Fin.val (w.inj (a₁ := ⟨i.val - 1, by omega⟩)
          (a₂ := ⟨j.val - 1, by omega⟩) hij)
        dsimp only at heq; exact Fin.ext (by omega)
      · rw [hfm i (by omega) him, hfv j (by omega)] at hij
        exact absurd (hij.symm ▸ hv) (hH (w.walk.getVert (i.val - 1)).2)
      · rw [hfv i (by omega), hfm j (by omega) hjm] at hij
        exact absurd (hij ▸ hv) (hH (w.walk.getVert (j.val - 1)).2)
      · exact Fin.ext (by omega)
  · intro i
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have hmod : (i.val + 1) % (2 * k) = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
      have hnext : (⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
          ⟨1, by omega⟩ := Fin.ext hmod
      have h1 : f ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ = (w.walk.getVert 0).1 := by
        rw [hnext, hfm ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]; rfl
      rw [hf0 i hi0, h1, Walk.getVert_zero]
      exact w.adj_start
    · by_cases him : i.val ≤ w.walk.length
      · have hmod : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hnext : (⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
            ⟨i.val + 1, by omega⟩ := Fin.ext hmod
        have h1 : f ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ =
            (w.walk.getVert i.val).1 := by
          rw [hnext, hfm ⟨i.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
          dsimp only; rw [Nat.add_sub_cancel]
        rw [hfm i (by omega) (by omega), h1]
        have hstep := w.walk.adj_getVert_succ (i := i.val - 1) (by omega)
        rw [show i.val - 1 + 1 = i.val by omega] at hstep
        exact hstep
      · by_cases him1 : i.val = w.walk.length + 1
        · have hmod : (i.val + 1) % (2 * k) = w.walk.length + 2 := by
            rw [him1]; exact Nat.mod_eq_of_lt (by omega)
          rw [hfm i (by omega) (by omega), hfv _ hmod,
            show i.val - 1 = w.walk.length by omega, Walk.getVert_length]
          exact w.adj_stop.symm
        · have hmod : (i.val + 1) % (2 * k) = 0 := by
            rw [show i.val + 1 = 2 * k by omega, Nat.mod_self]
          rw [hfv i (by omega), hf0 _ hmod]; exact huv.symm
  · intro i j hij hne hclose
    have hi := i.isLt; have hj := j.isLt
    by_cases hi0 : i.val = 0
    · by_cases hjm : j.val ≤ w.walk.length + 1
      · rw [hf0 i hi0, hfm j (by omega) hjm]
        exact w.no_left ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
      · exfalso; apply hclose; exact ⟨hi0, by omega⟩
    · by_cases hjm : j.val ≤ w.walk.length + 1
      · rw [hfm i (by omega) (by omega), hfm j (by omega) hjm]
        exact w.no_chord ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
      · rw [hfm i (by omega) (by omega), hfv j (by omega)]
        intro hadj
        exact w.no_right ⟨i.val - 1, by omega⟩ (by dsimp only; omega) hadj.symm

private lemma containsTemplate_C2k_of_one_minAdjWalk {S H : Set V}
    (hH : H ⊆ Sᶜ) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (w : MinAdjWalk G H u v) (hodd : Odd w.walk.length) (h3 : 3 ≤ w.walk.length) :
    G.ContainsTemplate (C2k ((w.walk.length + 3) / 2)) := by
  obtain ⟨t, ht⟩ := hodd
  exact containsTemplate_C2k_of_one_minAdjWalk_aux hH hu hv huv w (by omega) (by omega)

private lemma containsTemplate_C2k_of_two_minAdjWalks_aux {S H₁ H₂ : Set V}
    (hsep : MinimallySeparates G S H₁ H₂) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (hnadj : ¬ G.Adj u v) (w₁ : MinAdjWalk G H₁ u v) (w₂ : MinAdjWalk G H₂ u v)
    {k : ℕ} (hk3 : 3 ≤ k) (hk2 : 2 * k = w₁.walk.length + w₂.walk.length + 4) :
    G.ContainsTemplate (C2k k) := by
  let f : Fin (2 * k) → V := fun i ↦
    if i.val = 0 then u
    else if _ : i.val ≤ w₁.walk.length + 1 then (w₁.walk.getVert (i.val - 1)).1
    else if i.val = w₁.walk.length + 2 then v
    else (w₂.walk.getVert (w₁.walk.length + w₂.walk.length + 3 - i.val)).1
  have hf0 : ∀ i : Fin (2 * k), i.val = 0 → f i = u := fun i hi ↦ by
    dsimp only [f]; simp [hi]
  have hfp : ∀ i : Fin (2 * k), 1 ≤ i.val → i.val ≤ w₁.walk.length + 1 →
      f i = (w₁.walk.getVert (i.val - 1)).1 := fun i hi1 hi2 ↦ by
    dsimp only [f]; split_ifs <;> first | omega | rfl
  have hfv : ∀ i : Fin (2 * k), i.val = w₁.walk.length + 2 → f i = v := fun i hi ↦ by
    dsimp only [f]; split_ifs <;> first | omega | rfl
  have hfq : ∀ i : Fin (2 * k), w₁.walk.length + 3 ≤ i.val →
      f i = (w₂.walk.getVert (w₁.walk.length + w₂.walk.length + 3 - i.val)).1 := fun i hi ↦ by
    dsimp only [f]; split_ifs <;> first | omega | rfl
  refine containsTemplate_C2k_of_nat_adj hk3 f ?_ ?_ ?_
  · intro i j hij
    have hi := i.isLt; have hj := j.isLt
    rcases (by omega : i.val = 0 ∨ (1 ≤ i.val ∧ i.val ≤ w₁.walk.length + 1) ∨
        i.val = w₁.walk.length + 2 ∨ w₁.walk.length + 3 ≤ i.val) with
      hi0 | ⟨hi1, hi2⟩ | hiv | hiq <;>
      rcases (by omega : j.val = 0 ∨ (1 ≤ j.val ∧ j.val ≤ w₁.walk.length + 1) ∨
        j.val = w₁.walk.length + 2 ∨ w₁.walk.length + 3 ≤ j.val) with
      hj0 | ⟨hj1, hj2⟩ | hjv | hjq
    · exact Fin.ext (by omega)
    · rw [hf0 i hi0, hfp j hj1 hj2] at hij
      exact absurd (hij ▸ hu) (hsep.notMem_S_of_mem_H1 (w₁.walk.getVert (j.val - 1)).2)
    · rw [hf0 i hi0, hfv j hjv] at hij; exact absurd hij huv
    · rw [hf0 i hi0, hfq j hjq] at hij
      exact absurd (hij ▸ hu) (hsep.notMem_S_of_mem_H2 (w₂.walk.getVert _).2)
    · rw [hfp i hi1 hi2, hf0 j hj0] at hij
      exact absurd (hij.symm ▸ hu) (hsep.notMem_S_of_mem_H1 (w₁.walk.getVert (i.val - 1)).2)
    · rw [hfp i hi1 hi2, hfp j hj1 hj2] at hij
      have heq := congrArg Fin.val (w₁.inj (a₁ := ⟨i.val - 1, by omega⟩)
        (a₂ := ⟨j.val - 1, by omega⟩) hij)
      dsimp only at heq; exact Fin.ext (by omega)
    · rw [hfp i hi1 hi2, hfv j hjv] at hij
      exact absurd (hij.symm ▸ hv) (hsep.notMem_S_of_mem_H1 (w₁.walk.getVert (i.val - 1)).2)
    · rw [hfp i hi1 hi2, hfq j hjq] at hij
      exact absurd (hij ▸ (w₁.walk.getVert _).2)
        (Set.disjoint_right.mp hsep.disjoint (w₂.walk.getVert _).2)
    · rw [hfv i hiv, hf0 j hj0] at hij; exact absurd hij.symm huv
    · rw [hfv i hiv, hfp j hj1 hj2] at hij
      exact absurd (hij ▸ hv) (hsep.notMem_S_of_mem_H1 (w₁.walk.getVert (j.val - 1)).2)
    · exact Fin.ext (by omega)
    · rw [hfv i hiv, hfq j hjq] at hij
      exact absurd (hij ▸ hv) (hsep.notMem_S_of_mem_H2 (w₂.walk.getVert _).2)
    · rw [hfq i hiq, hf0 j hj0] at hij
      exact absurd (hij.symm ▸ hu) (hsep.notMem_S_of_mem_H2 (w₂.walk.getVert _).2)
    · rw [hfq i hiq, hfp j hj1 hj2] at hij
      exact absurd (hij.symm ▸ (w₁.walk.getVert _).2)
        (Set.disjoint_right.mp hsep.disjoint (w₂.walk.getVert _).2)
    · rw [hfq i hiq, hfv j hjv] at hij
      exact absurd (hij.symm ▸ hv) (hsep.notMem_S_of_mem_H2 (w₂.walk.getVert _).2)
    · rw [hfq i hiq, hfq j hjq] at hij
      have heq := congrArg Fin.val (w₂.inj
        (a₁ := ⟨w₁.walk.length + w₂.walk.length + 3 - i.val, by omega⟩)
        (a₂ := ⟨w₁.walk.length + w₂.walk.length + 3 - j.val, by omega⟩) hij)
      dsimp only at heq; exact Fin.ext (by omega)
  · intro i
    have hi := i.isLt
    rcases (by omega : i.val = 0 ∨ (1 ≤ i.val ∧ i.val ≤ w₁.walk.length) ∨
        i.val = w₁.walk.length + 1 ∨ i.val = w₁.walk.length + 2 ∨
        (w₁.walk.length + 3 ≤ i.val ∧ i.val < w₁.walk.length + w₂.walk.length + 3) ∨
        i.val = w₁.walk.length + w₂.walk.length + 3) with
      hi0 | ⟨hi1, him⟩ | him1 | hiv | ⟨hiq1, hiq2⟩ | hiend
    · have hmod : (i.val + 1) % (2 * k) = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
      have hnext : (⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
          ⟨1, by omega⟩ := Fin.ext hmod
      have h1 : f ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ = (w₁.walk.getVert 0).1 := by
        rw [hnext, hfp ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]; rfl
      rw [hf0 i hi0, h1, Walk.getVert_zero]
      exact w₁.adj_start
    · have hmod : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hnext : (⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
          ⟨i.val + 1, by omega⟩ := Fin.ext hmod
      have h1 : f ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ =
          (w₁.walk.getVert i.val).1 := by
        rw [hnext, hfp ⟨i.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        dsimp only; rw [Nat.add_sub_cancel]
      rw [hfp i hi1 (by omega), h1]
      have hstep := w₁.walk.adj_getVert_succ (i := i.val - 1) (by omega)
      rw [show i.val - 1 + 1 = i.val by omega] at hstep
      exact hstep
    · have hmod : (i.val + 1) % (2 * k) = w₁.walk.length + 2 := by
        rw [him1]; exact Nat.mod_eq_of_lt (by omega)
      rw [hfp i (by omega) (by omega), hfv _ hmod,
        show i.val - 1 = w₁.walk.length by omega, Walk.getVert_length]
      exact w₁.adj_stop.symm
    · have hmod : (i.val + 1) % (2 * k) = w₁.walk.length + 3 := by
        rw [hiv]; exact Nat.mod_eq_of_lt (by omega)
      have hnext : (⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
          ⟨w₁.walk.length + 3, by omega⟩ := Fin.ext hmod
      have h1 : f ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ =
          (w₂.walk.getVert w₂.walk.length).1 := by
        rw [hnext, hfq ⟨w₁.walk.length + 3, by omega⟩ (by dsimp; omega)]
        dsimp only
        rw [show w₁.walk.length + w₂.walk.length + 3 - (w₁.walk.length + 3) =
          w₂.walk.length by omega]
      rw [hfv i hiv, h1, Walk.getVert_length]
      exact w₂.adj_stop
    · have hmod : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hnext : (⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
          ⟨i.val + 1, by omega⟩ := Fin.ext hmod
      have h1 : f ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ =
          (w₂.walk.getVert (w₁.walk.length + w₂.walk.length + 3 - (i.val + 1))).1 := by
        rw [hnext, hfq ⟨i.val + 1, by omega⟩ (by dsimp; omega)]
      rw [hfq i hiq1, h1]
      have hstep := w₂.walk.adj_getVert_succ
        (i := w₁.walk.length + w₂.walk.length + 3 - (i.val + 1)) (by omega)
      rw [show w₁.walk.length + w₂.walk.length + 3 - (i.val + 1) + 1 =
        w₁.walk.length + w₂.walk.length + 3 - i.val by omega] at hstep
      exact (show G.Adj _ _ from hstep).symm
    · have hmod : (i.val + 1) % (2 * k) = 0 := by
        rw [hiend, show w₁.walk.length + w₂.walk.length + 3 + 1 = 2 * k by omega, Nat.mod_self]
      rw [hfq i (by omega), hf0 _ hmod,
        show w₁.walk.length + w₂.walk.length + 3 - i.val = 0 by omega, Walk.getVert_zero]
      exact w₂.adj_start.symm
  · intro i j hij hne hclose
    have hi := i.isLt; have hj := j.isLt
    rcases (by omega : i.val = 0 ∨ (1 ≤ i.val ∧ i.val ≤ w₁.walk.length + 1) ∨
        i.val = w₁.walk.length + 2 ∨ w₁.walk.length + 3 ≤ i.val) with
      hi0 | ⟨hi1, hi2⟩ | hiv | hiq
    · rcases (by omega : (2 ≤ j.val ∧ j.val ≤ w₁.walk.length + 1) ∨
          j.val = w₁.walk.length + 2 ∨
          (w₁.walk.length + 3 ≤ j.val ∧ j.val < w₁.walk.length + w₂.walk.length + 3) ∨
          j.val = w₁.walk.length + w₂.walk.length + 3) with
        ⟨hj1, hj2⟩ | hjv | ⟨hjq1, hjq2⟩ | hjend
      · rw [hf0 i hi0, hfp j (by omega) hj2]
        exact w₁.no_left ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
      · rw [hf0 i hi0, hfv j hjv]; exact hnadj
      · rw [hf0 i hi0, hfq j hjq1]
        exact w₂.no_left ⟨w₁.walk.length + w₂.walk.length + 3 - j.val, by omega⟩
          (by dsimp only; omega)
      · exfalso; apply hclose; exact ⟨hi0, by omega⟩
    · rcases (by omega : (1 ≤ j.val ∧ j.val ≤ w₁.walk.length + 1) ∨
          j.val = w₁.walk.length + 2 ∨ w₁.walk.length + 3 ≤ j.val) with
        ⟨hj1, hj2⟩ | hjv | hjq
      · rw [hfp i hi1 hi2, hfp j hj1 hj2]
        exact w₁.no_chord ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
      · rw [hfp i hi1 hi2, hfv j hjv]
        intro hadj
        exact w₁.no_right ⟨i.val - 1, by omega⟩ (by dsimp only; omega) hadj.symm
      · rw [hfp i hi1 hi2, hfq j hjq]
        exact hsep.not_adj_between (w₁.walk.getVert _).2 (w₂.walk.getVert _).2
    · rw [hfv i hiv, hfq j (by omega)]
      exact w₂.no_right ⟨w₁.walk.length + w₂.walk.length + 3 - j.val, by omega⟩
        (by dsimp only; omega)
    · rw [hfq i hiq, hfq j (by omega)]
      intro hadj
      exact w₂.no_chord ⟨w₁.walk.length + w₂.walk.length + 3 - j.val, by omega⟩
        ⟨w₁.walk.length + w₂.walk.length + 3 - i.val, by omega⟩
        (by dsimp only; omega) hadj.symm

private lemma containsTemplate_C2k_of_two_minAdjWalks {S H₁ H₂ : Set V}
    (hsep : MinimallySeparates G S H₁ H₂) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (hnadj : ¬ G.Adj u v) (w₁ : MinAdjWalk G H₁ u v) (w₂ : MinAdjWalk G H₂ u v)
    (heven : Even (w₁.walk.length + w₂.walk.length)) (h2 : 2 ≤ w₁.walk.length + w₂.walk.length) :
    G.ContainsTemplate (C2k ((w₁.walk.length + w₂.walk.length + 4) / 2)) := by
  obtain ⟨t, ht⟩ := heven
  exact containsTemplate_C2k_of_two_minAdjWalks_aux hsep hu hv huv hnadj w₁ w₂
    (by omega) (by omega)

private lemma walk_parity_of_minAdjWalk {X Y : Set V} (hXY : G.IsSignedBigraphWith X Y)
    {H : Set V} {u v : V} (w : MinAdjWalk G H u v) :
    ((u ∈ X → v ∈ Y → Odd w.walk.length) ∧
     (u ∈ X → v ∈ X → Even w.walk.length) ∧
     (u ∈ Y → v ∈ Y → Even w.walk.length)) := by
  have ha := w.adj_start
  have hb := w.adj_stop
  let pG : G.toSimpleGraph.Walk w.start.1 w.stop.1 :=
    w.walk.map (SimpleGraph.Embedding.induce H).toHom
  have hlen : pG.length = w.walk.length := Walk.length_map _ _
  have hpar := walk_bipartite_parity hXY pG
  refine ⟨fun huX hvY ↦ ?_, fun huX hvX ↦ ?_, fun huY hvY ↦ ?_⟩
  · have haY : w.start.1 ∈ Y := hXY.mem_of_mem_adj huX ha
    have hbX : w.stop.1 ∈ X := hXY.symm.mem_of_mem_adj hvY hb
    by_contra hno
    rw [Nat.not_odd_iff_even, ← hlen] at hno
    exact Set.disjoint_left.mp hXY.disjoint hbX ((hpar.2 haY).1 hno)
  · have haY : w.start.1 ∈ Y := hXY.mem_of_mem_adj huX ha
    have hbY : w.stop.1 ∈ Y := hXY.mem_of_mem_adj hvX hb
    by_contra hne
    rw [Nat.not_even_iff_odd, ← hlen] at hne
    exact Set.disjoint_left.mp hXY.disjoint ((hpar.2 haY).2 hne) hbY
  · have haX : w.start.1 ∈ X := hXY.symm.mem_of_mem_adj huY ha
    have hbX : w.stop.1 ∈ X := hXY.symm.mem_of_mem_adj hvY hb
    by_contra hne
    rw [Nat.not_even_iff_odd, ← hlen] at hne
    exact Set.disjoint_left.mp hXY.disjoint hbX ((hpar.1 haX).2 hne)

/-- If `S` minimally separates `H₁` and `H₂` in a signed bigraph `G` avoiding `C_{2k}` (`k ≥ 3`)
and `D`, then `S` induces a positive biclique and any two distinct vertices of `S` in the same part
have a common neighbor in `H₁` and a common neighbor in `H₂`. -/
theorem minimallySeparates_positiveBiclique_and_commonNeighbor {X Y S H₁ H₂ : Set V}
    (hXY : G.IsSignedBigraphWith X Y) (hsep : MinimallySeparates G S H₁ H₂)
    (hC : ∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k))
    (hD : ¬ G.ContainsTemplate D) :
    G.IsPositiveBiclique X Y S ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ((u ∈ X ∧ v ∈ X) ∨ (u ∈ Y ∧ v ∈ Y)) →
        (∃ w ∈ H₁, G.Adj u w ∧ G.Adj v w) ∧ (∃ w' ∈ H₂, G.Adj u w' ∧ G.Adj v w') := by
  constructor
  · intro u ⟨huS, huX⟩ v ⟨hvS, hvY⟩
    have huv : u ≠ v := fun h ↦ Set.disjoint_left.mp hXY.disjoint huX (h ▸ hvY)
    obtain ⟨w₁⟩ := exists_minAdjWalk hsep.connected_left (hsep.adj_of_mem huS).1
      (hsep.adj_of_mem hvS).1
    obtain ⟨w₂⟩ := exists_minAdjWalk hsep.connected_right (hsep.adj_of_mem huS).2
      (hsep.adj_of_mem hvS).2
    have hodd₁ : Odd w₁.walk.length := (walk_parity_of_minAdjWalk hXY w₁).1 huX hvY
    have hodd₂ : Odd w₂.walk.length := (walk_parity_of_minAdjWalk hXY w₂).1 huX hvY
    have hm1 : 1 ≤ w₁.walk.length := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hodd₁
    have hn1 : 1 ≤ w₂.walk.length := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hodd₂
    have hadj : G.Adj u v := by
      by_contra hnadj
      have heven : Even (w₁.walk.length + w₂.walk.length) := hodd₁.add_odd hodd₂
      exact hC _ (by omega)
        (containsTemplate_C2k_of_two_minAdjWalks hsep huS hvS huv hnadj w₁ w₂ heven (by omega))
    have hm_eq : w₁.walk.length = 1 := by
      by_contra hne
      have hm3 : 3 ≤ w₁.walk.length := by obtain ⟨t, ht⟩ := hodd₁; omega
      exact hC _ (by omega)
        (containsTemplate_C2k_of_one_minAdjWalk hsep.sub_compl_left huS hvS hadj w₁ hodd₁ hm3)
    have hn_eq : w₂.walk.length = 1 := by
      by_contra hne
      have hn3 : 3 ≤ w₂.walk.length := by obtain ⟨t, ht⟩ := hodd₂; omega
      exact hC _ (by omega)
        (containsTemplate_C2k_of_one_minAdjWalk hsep.sub_compl_right huS hvS hadj w₂ hodd₂ hn3)
    by_contra hnpos
    have hneg : G.NegAdj u v := ⟨hadj, hnpos⟩
    have ha₁X : w₁.start.1 ∈ Y := hXY.mem_of_mem_adj huX w₁.adj_start
    have hb₁X : w₁.stop.1 ∈ X := hXY.symm.mem_of_mem_adj hvY w₁.adj_stop
    have ha₂X : w₂.start.1 ∈ Y := hXY.mem_of_mem_adj huX w₂.adj_start
    have hb₂X : w₂.stop.1 ∈ X := hXY.symm.mem_of_mem_adj hvY w₂.adj_stop
    have hstep₁ : G.Adj w₁.start.1 w₁.stop.1 := by
      have h := w₁.walk.adj_getVert_succ (i := 0) (by omega)
      rw [Walk.getVert_zero] at h
      have h1 : w₁.walk.getVert 1 = w₁.stop := by rw [← hm_eq, Walk.getVert_length]
      rw [h1] at h; exact h
    have hstep₂ : G.Adj w₂.start.1 w₂.stop.1 := by
      have h := w₂.walk.adj_getVert_succ (i := 0) (by omega)
      rw [Walk.getVert_zero] at h
      have h1 : w₂.walk.getVert 1 = w₂.stop := by rw [← hn_eq, Walk.getVert_length]
      rw [h1] at h; exact h
    have hb₁_ne_u : w₁.stop.1 ≠ u := fun h ↦
      hsep.notMem_S_of_mem_H1 w₁.stop.2 (by rw [h]; exact huS)
    have hb₁_ne_b₂ : w₁.stop.1 ≠ w₂.stop.1 := fun h ↦
      Set.disjoint_left.mp hsep.disjoint w₁.stop.2 (by rw [h]; exact w₂.stop.2)
    have hu_ne_b₂ : u ≠ w₂.stop.1 := fun h ↦
      hsep.notMem_S_of_mem_H2 w₂.stop.2 (by rw [← h]; exact huS)
    have ha₁_ne_v : w₁.start.1 ≠ v := fun h ↦
      hsep.notMem_S_of_mem_H1 w₁.start.2 (by rw [h]; exact hvS)
    have ha₁_ne_a₂ : w₁.start.1 ≠ w₂.start.1 := fun h ↦
      Set.disjoint_left.mp hsep.disjoint w₁.start.2 (by rw [h]; exact w₂.start.2)
    have hv_ne_a₂ : v ≠ w₂.start.1 := fun h ↦
      hsep.notMem_S_of_mem_H2 w₂.start.2 (by rw [← h]; exact hvS)
    exact hD (containsTemplate_D_of hXY hb₁X huX hb₂X ha₁X hvY ha₂X
      hb₁_ne_u hb₁_ne_b₂ hu_ne_b₂ ha₁_ne_v ha₁_ne_a₂ hv_ne_a₂
      (hsep.not_adj_between w₁.stop.2 w₂.start.2)
      (fun had ↦ hsep.not_adj_between w₁.start.2 w₂.stop.2 had.symm)
      hneg hstep₁.symm w₁.adj_stop.symm w₁.adj_start w₂.adj_start
      w₂.adj_stop.symm hstep₂.symm)
  · intro u huS v hvS huv hsame
    obtain ⟨w₁⟩ := exists_minAdjWalk hsep.connected_left (hsep.adj_of_mem huS).1
      (hsep.adj_of_mem hvS).1
    obtain ⟨w₂⟩ := exists_minAdjWalk hsep.connected_right (hsep.adj_of_mem huS).2
      (hsep.adj_of_mem hvS).2
    have hnadj : ¬ G.Adj u v := by
      rcases hsame with ⟨huX, hvX⟩ | ⟨huY, hvY⟩
      · exact fun h ↦ Set.disjoint_left.mp hXY.disjoint hvX (hXY.mem_of_mem_adj huX h)
      · exact fun h ↦ Set.disjoint_left.mp hXY.disjoint (hXY.mem_of_mem_adj' huY h.symm) hvY
    have hev₁ : Even w₁.walk.length := by
      rcases hsame with ⟨huX, hvX⟩ | ⟨huY, hvY⟩
      · exact (walk_parity_of_minAdjWalk hXY w₁).2.1 huX hvX
      · exact (walk_parity_of_minAdjWalk hXY w₁).2.2 huY hvY
    have hev₂ : Even w₂.walk.length := by
      rcases hsame with ⟨huX, hvX⟩ | ⟨huY, hvY⟩
      · exact (walk_parity_of_minAdjWalk hXY w₂).2.1 huX hvX
      · exact (walk_parity_of_minAdjWalk hXY w₂).2.2 huY hvY
    have hzero : w₁.walk.length = 0 ∧ w₂.walk.length = 0 := by
      by_contra hnz
      have h2 : 2 ≤ w₁.walk.length + w₂.walk.length := by
        obtain ⟨a, ha⟩ := hev₁; obtain ⟨b, hb⟩ := hev₂; omega
      exact hC _ (by omega)
        (containsTemplate_C2k_of_two_minAdjWalks hsep huS hvS huv hnadj w₁ w₂
          (hev₁.add hev₂) h2)
    have hst₁ : w₁.start = w₁.stop :=
      (Walk.getVert_zero w₁.walk).symm.trans
        ((congrArg w₁.walk.getVert hzero.1.symm).trans (Walk.getVert_length w₁.walk))
    have hst₂ : w₂.start = w₂.stop :=
      (Walk.getVert_zero w₂.walk).symm.trans
        ((congrArg w₂.walk.getVert hzero.2.symm).trans (Walk.getVert_length w₂.walk))
    exact ⟨⟨w₁.start.1, w₁.start.2, w₁.adj_start, by rw [hst₁]; exact w₁.adj_stop⟩,
      ⟨w₂.start.1, w₂.start.2, w₂.adj_start, by rw [hst₂]; exact w₂.adj_stop⟩⟩

end MinSeparatorStructure

section SimplicialEdgeInComponents

variable {V : Type*} {G : SignedSimpleGraph V}

private lemma not_mem_S_of_isSignedSimplicialAdj {S H₁ H₂ : Set V}
    (hsep : MinimallySeparates G S H₁ H₂) {a b : (S ∪ H₁ ∪ H₂ : Set V)}
    (hsim : (G.induce (S ∪ H₁ ∪ H₂)).IsSignedSimplicialAdj a b) : a.1 ∉ S := by
  intro haS
  let T := S ∪ H₁ ∪ H₂
  have hb : b.1 ∈ S ∨ b.1 ∈ H₁ ∨ b.1 ∈ H₂ := by
    rcases b.2 with (h | h) | h
    exacts [.inl h, .inr (.inl h), .inr (.inr h)]
  rcases hb with hbS | hb₁ | hb₂
  · obtain ⟨w, hw, hbw⟩ := (hsep.adj_of_mem hbS).1
    obtain ⟨v, hv, hav⟩ := (hsep.adj_of_mem haS).2
    have hwT : w ∈ T := Or.inl (Or.inr hw)
    have hvT : v ∈ T := Or.inr hv
    have hwa : (⟨w, hwT⟩ : T) ≠ a := fun h ↦
      hsep.notMem_S_of_mem_H1 hw
        (by have h' := congrArg Subtype.val h; dsimp at h'; rw [h']; exact haS)
    have hvb : (⟨v, hvT⟩ : T) ≠ b := fun h ↦
      hsep.notMem_S_of_mem_H2 hv
        (by have h' := congrArg Subtype.val h; dsimp at h'; rw [h']; exact hbS)
    exact hsep.not_adj_between hw hv (hsim.2 ⟨hbw, hwa⟩ ⟨hav, hvb⟩).adj
  · obtain ⟨w, hw, hbw⟩ := exists_adj_of_connected_nontrivial
      hsep.connected_left hsep.nontrivial_left hb₁
    obtain ⟨v, hv, hav⟩ := (hsep.adj_of_mem haS).2
    have hwT : w ∈ T := Or.inl (Or.inr hw)
    have hvT : v ∈ T := Or.inr hv
    have hwa : (⟨w, hwT⟩ : T) ≠ a := fun h ↦
      hsep.notMem_S_of_mem_H1 hw
        (by have h' := congrArg Subtype.val h; dsimp at h'; rw [h']; exact haS)
    have hvb : (⟨v, hvT⟩ : T) ≠ b := fun h ↦
      Set.disjoint_left.mp hsep.disjoint
        (by have h' := congrArg Subtype.val h; dsimp at h'; rw [h']; exact hb₁) hv
    exact hsep.not_adj_between hw hv (hsim.2 ⟨hbw, hwa⟩ ⟨hav, hvb⟩).adj
  · obtain ⟨w, hw, hbw⟩ := exists_adj_of_connected_nontrivial
      hsep.connected_right hsep.nontrivial_right hb₂
    obtain ⟨u, hu, hau⟩ := (hsep.adj_of_mem haS).1
    have hwT : w ∈ T := Or.inr hw
    have huT : u ∈ T := Or.inl (Or.inr hu)
    have hwa : (⟨w, hwT⟩ : T) ≠ a := fun h ↦
      hsep.notMem_S_of_mem_H2 hw
        (by have h' := congrArg Subtype.val h; dsimp at h'; rw [h']; exact haS)
    have hub : (⟨u, huT⟩ : T) ≠ b := fun h ↦
      Set.disjoint_left.mp hsep.disjoint hu
        (by have h' := congrArg Subtype.val h; dsimp at h'; rw [h']; exact hb₂)
    exact hsep.not_adj_between hu hw (hsim.2 ⟨hbw, hwa⟩ ⟨hau, hub⟩).adj.symm

/-- If `S` minimally separates `H₁` and `H₂` in a chordal signed bigraph `G`, then either `H₁` or
`H₂` contains a signed simplicial edge of `G`. -/
theorem exists_isSignedSimplicialEdge_of_minimallySeparates {S H₁ H₂ : Set V}
    (hG : G.IsChordalSignedBigraph) (hsep : MinimallySeparates G S H₁ H₂) :
    (∃ u v, u ∈ H₁ ∧ v ∈ H₁ ∧ G.IsSignedSimplicialEdge s(u, v)) ∨
    (∃ u v, u ∈ H₂ ∧ v ∈ H₂ ∧ G.IsSignedSimplicialEdge s(u, v)) := by
  let T := S ∪ H₁ ∪ H₂
  let G' := G.induce T
  have hG' : G'.IsChordalSignedBigraph := hG.induce T
  have hne' : G'.IsNontrivial := by
    obtain ⟨e, he⟩ := hsep.nontrivial_left
    induction e using Sym2.ind with | _ x y =>
      exact isNontrivial_iff.mpr ⟨⟨x.1, Or.inl (Or.inr x.2)⟩, ⟨y.1, Or.inl (Or.inr y.2)⟩, he⟩
  obtain ⟨e, he⟩ := hG'.exists_isSignedSimplicialEdge hne'
  induction e using Sym2.ind with | _ a b =>
    have hsim : G'.IsSignedSimplicialAdj a b := isSignedSimplicialEdge_mk.mp he
    have haS : a.1 ∉ S := not_mem_S_of_isSignedSimplicialAdj hsep hsim
    have hbS : b.1 ∉ S := not_mem_S_of_isSignedSimplicialAdj hsep hsim.symm
    have haH : a.1 ∈ H₁ ∨ a.1 ∈ H₂ := by
      rcases a.2 with (h | h) | h; exacts [absurd h haS, .inl h, .inr h]
    have hbH : b.1 ∈ H₁ ∨ b.1 ∈ H₂ := by
      rcases b.2 with (h | h) | h; exacts [absurd h hbS, .inl h, .inr h]
    have mem_T_of_adj_H1 : ∀ {z w : V}, z ∈ H₁ → G.Adj z w → w ∈ T := by
      intro z w hz hzw
      by_cases hwS : w ∈ S
      · exact Or.inl (Or.inl hwS)
      · by_cases hw₁ : w ∈ H₁
        · exact Or.inl (Or.inr hw₁)
        · exact absurd hzw (hsep.closed_left hz ⟨hwS, hw₁⟩)
    have mem_T_of_adj_H2 : ∀ {z w : V}, z ∈ H₂ → G.Adj z w → w ∈ T := by
      intro z w hz hzw
      by_cases hwS : w ∈ S
      · exact Or.inl (Or.inl hwS)
      · by_cases hw₂ : w ∈ H₂
        · exact Or.inr hw₂
        · exact absurd hzw (hsep.closed_right hz ⟨hwS, hw₂⟩)
    rcases haH with ha₁ | ha₂ <;> rcases hbH with hb₁ | hb₂
    · refine .inl ⟨a.1, b.1, ha₁, hb₁, isSignedSimplicialEdge_mk.mpr ⟨hsim.adj, fun x hx y hy ↦ ?_⟩⟩
      have hxT : x ∈ T := mem_T_of_adj_H1 hb₁ hx.1
      have hyT : y ∈ T := mem_T_of_adj_H1 ha₁ hy.1
      exact hsim.2 (x := ⟨x, hxT⟩) ⟨hx.1, fun h ↦ hx.2 (congrArg Subtype.val h)⟩
        (y := ⟨y, hyT⟩) ⟨hy.1, fun h ↦ hy.2 (congrArg Subtype.val h)⟩
    · exact absurd hsim.adj (hsep.not_adj_between ha₁ hb₂)
    · exact absurd hsim.adj.symm (hsep.not_adj_between hb₁ ha₂)
    · refine .inr ⟨a.1, b.1, ha₂, hb₂, isSignedSimplicialEdge_mk.mpr ⟨hsim.adj, fun x hx y hy ↦ ?_⟩⟩
      have hxT : x ∈ T := mem_T_of_adj_H2 hb₂ hx.1
      have hyT : y ∈ T := mem_T_of_adj_H2 ha₂ hy.1
      exact hsim.2 (x := ⟨x, hxT⟩) ⟨hx.1, fun h ↦ hx.2 (congrArg Subtype.val h)⟩
        (y := ⟨y, hyT⟩) ⟨hy.1, fun h ↦ hy.2 (congrArg Subtype.val h)⟩

end SimplicialEdgeInComponents

section CorollaryS25

/-- Edge pairs of the 10-vertex counterexample graph `ex`. -/
@[expose] def edgesEx : List (Fin 10 × Fin 10) :=
  [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (5, 6), (6, 7), (7, 8), (8, 9), (2, 5), (3, 9)]

/-- Positive edge pairs of the 10-vertex counterexample graph `ex`. -/
@[expose] def posEx : List (Fin 10 × Fin 10) :=
  [(0, 3), (0, 4), (1, 2), (1, 4), (5, 6), (6, 7), (7, 8), (8, 9), (2, 5), (3, 9)]

theorem edgesEx_def : edgesEx =
    [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (5, 6), (6, 7), (7, 8), (8, 9), (2, 5), (3, 9)] :=
  rfl

theorem posEx_def : posEx =
    [(0, 3), (0, 4), (1, 2), (1, 4), (5, 6), (6, 7), (7, 8), (8, 9), (2, 5), (3, 9)] :=
  rfl

/-- Concrete 10-vertex signed bigraph containing `W₆` across a minimal separator `{2, 3}`
between `{0, 1, 4}` and `{5, 6, 7, 8, 9}`, avoiding both `F₅` and `D` (since it contains an
induced `C₈`). -/
@[expose] def ex : SignedSimpleGraph (Fin 10) where
  toSimpleGraph := graphOfList edgesEx (by decide)
  posGraph := graphOfList posEx (by decide)
  posGraph_le := by
    intro u v h
    change pairSym posEx u v = true at h
    revert u v h
    decide

/-- Decidable adjacency instance for `ex.toSimpleGraph`. -/
local instance instDecidableExToSimpleGraphAdj : DecidableRel ex.toSimpleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (pairSym edgesEx u v = true))

/-- Decidable adjacency instance for `ex.posGraph`. -/
local instance instDecidableExPosGraphAdj : DecidableRel ex.posGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (pairSym posEx u v = true))

@[simp] theorem ex_adj_iff (u v : Fin 10) : ex.Adj u v ↔ pairSym edgesEx u v = true := Iff.rfl
@[simp] theorem ex_posAdj_iff (u v : Fin 10) :
    ex.PosAdj u v ↔ pairSym posEx u v = true := Iff.rfl

private lemma ex_negAdj_iff (u v : Fin 10) :
    ex.NegAdj u v ↔ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by
  revert u v; decide

private lemma ex_isSignedBigraph : ex.IsSignedBigraph := by
  let c : Fin 10 → Fin 2
    | 0 | 1 | 5 | 7 | 9 => 0
    | 2 | 3 | 4 | 6 | 8 => 1
  refine ⟨⟨c, fun {u v} h ↦ ?_⟩⟩
  revert u v h; decide

/-- The 10-vertex signed bigraph `ex` is separable, `{2, 3}` minimally separates `{0, 1, 4}` and
`{5, 6, 7, 8, 9}`, `ex.induce ({0, 1, 4} ∪ {2, 3})` contains `W₆` with separator intersection
`{2, 3}`, and `ex` avoids both `F₅` and `D`. -/
theorem s2_5_counterexample :
    ex.IsSeparableBigraph ∧
      MinimallySeparates ex {2, 3} {0, 1, 4} {5, 6, 7, 8, 9} ∧
      ContainsTemplateAt (ex.induce ({0, 1, 4} ∪ {2, 3})) W6 (Subtype.val ⁻¹' {2, 3}) {2, 3} ∧
      ¬ ex.ContainsTemplate F5 ∧
      ¬ ex.ContainsTemplate D := by
  let S : Set (Fin 10) := {2, 3}
  let H₁ : Set (Fin 10) := {0, 1, 4}
  let H₂ : Set (Fin 10) := {5, 6, 7, 8, 9}
  have hsep : MinimallySeparates ex S H₁ H₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hchk : ∀ z : Fin 10, (z = 0 ∨ z = 1 ∨ z = 4) → ¬ (z = 2 ∨ z = 3) := by decide
      exact hchk x hx
    · intro x hx
      have hchk : ∀ z : Fin 10,
          (z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9) → ¬ (z = 2 ∨ z = 3) := by decide
      exact hchk x hx
    · have hdisj : ∀ z : Fin 10,
          (z = 0 ∨ z = 1 ∨ z = 4) → ¬ (z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9) := by decide
      exact Set.disjoint_left.mpr hdisj
    · have : Nonempty H₁ := ⟨⟨0, by simp [H₁]⟩⟩
      refine ⟨fun x y ↦ ?_⟩
      have h0 : ∀ z : H₁, (ex.toSimpleGraph.induce H₁).Reachable ⟨0, by simp [H₁]⟩ z := by
        rintro ⟨z, hz⟩
        have h04 : (ex.toSimpleGraph.induce H₁).Adj ⟨0, by simp [H₁]⟩ ⟨4, by simp [H₁]⟩ :=
          (by decide : ex.Adj 0 4)
        have h41 : (ex.toSimpleGraph.induce H₁).Adj ⟨4, by simp [H₁]⟩ ⟨1, by simp [H₁]⟩ :=
          (by decide : ex.Adj 4 1)
        rcases hz with rfl | rfl | rfl
        · exact .refl _
        · exact (Adj.reachable h04).trans (Adj.reachable h41)
        · exact Adj.reachable h04
      exact (h0 x).symm.trans (h0 y)
    · have : Nonempty H₂ := ⟨⟨5, by simp [H₂]⟩⟩
      refine ⟨fun x y ↦ ?_⟩
      have h5 : ∀ z : H₂, (ex.toSimpleGraph.induce H₂).Reachable ⟨5, by simp [H₂]⟩ z := by
        rintro ⟨z, hz⟩
        have h56 : (ex.toSimpleGraph.induce H₂).Adj ⟨5, by simp [H₂]⟩ ⟨6, by simp [H₂]⟩ :=
          (by decide : ex.Adj 5 6)
        have h67 : (ex.toSimpleGraph.induce H₂).Adj ⟨6, by simp [H₂]⟩ ⟨7, by simp [H₂]⟩ :=
          (by decide : ex.Adj 6 7)
        have h78 : (ex.toSimpleGraph.induce H₂).Adj ⟨7, by simp [H₂]⟩ ⟨8, by simp [H₂]⟩ :=
          (by decide : ex.Adj 7 8)
        have h89 : (ex.toSimpleGraph.induce H₂).Adj ⟨8, by simp [H₂]⟩ ⟨9, by simp [H₂]⟩ :=
          (by decide : ex.Adj 8 9)
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact .refl _
        · exact Adj.reachable h56
        · exact (Adj.reachable h56).trans (Adj.reachable h67)
        · exact (Adj.reachable h56).trans ((Adj.reachable h67).trans (Adj.reachable h78))
        · exact (Adj.reachable h56).trans
            ((Adj.reachable h67).trans ((Adj.reachable h78).trans (Adj.reachable h89)))
      exact (h5 x).symm.trans (h5 y)
    · exact isNontrivial_iff.mpr ⟨⟨0, by simp [H₁]⟩, ⟨4, by simp [H₁]⟩, (by decide : ex.Adj 0 4)⟩
    · exact isNontrivial_iff.mpr ⟨⟨5, by simp [H₂]⟩, ⟨6, by simp [H₂]⟩, (by decide : ex.Adj 5 6)⟩
    · intro u hu v ⟨hvS, hvH⟩
      have hchk : ∀ u v : Fin 10, (u = 0 ∨ u = 1 ∨ u = 4) →
          ¬ (v = 2 ∨ v = 3) → ¬ (v = 0 ∨ v = 1 ∨ v = 4) → ¬ ex.Adj u v := by decide
      exact hchk u v hu hvS hvH
    · intro u hu v ⟨hvS, hvH⟩
      have hchk : ∀ u v : Fin 10, (u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9) →
          ¬ (v = 2 ∨ v = 3) → ¬ (v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9) →
          ¬ ex.Adj u v := by decide
      exact hchk u v hu hvS hvH
    · intro s hs; rcases hs with rfl | rfl
      · exact ⟨⟨1, by simp [H₁], (by decide : ex.Adj 2 1)⟩,
          ⟨5, by simp [H₂], (by decide : ex.Adj 2 5)⟩⟩
      · exact ⟨⟨0, by simp [H₁], (by decide : ex.Adj 3 0)⟩,
          ⟨9, by simp [H₂], (by decide : ex.Adj 3 9)⟩⟩
  have hW6 : ContainsTemplateAt (ex.induce (H₁ ∪ S)) W6 (Subtype.val ⁻¹' S) {2, 3} := by
    let φ : Fin 5 → (H₁ ∪ S : Set (Fin 10)) := fun i ↦
      ⟨⟨i.val, by omega⟩, by fin_cases i <;> simp [H₁, S]⟩
    have hinj : Function.Injective φ := fun i j hij ↦ by
      have h := congrArg Fin.val (congrArg Subtype.val hij)
      dsimp only [φ] at h
      exact Fin.ext h
    have hadj_chk : ∀ u v : Fin 5, pairSym edgesW6 u v = true ↔
        pairSym edgesEx ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ = true := by decide
    have hneg_chk : ∀ u v : Fin 5, pairSym negW6 u v = true →
        (⟨u.val, by omega⟩ = (1 : Fin 10) ∧ ⟨v.val, by omega⟩ = (3 : Fin 10)) ∨
        (⟨u.val, by omega⟩ = (3 : Fin 10) ∧ ⟨v.val, by omega⟩ = (1 : Fin 10)) := by decide
    refine ⟨φ, ⟨hinj, fun u v ↦ ?_, fun u v h ↦ False.elim h, fun u v h ↦ ?_⟩, fun w ↦ ?_⟩
    · rw [W6_adj_iff]
      exact (hadj_chk u v).trans (ex_adj_iff (φ u).1 (φ v).1).symm
    · rw [W6_reqNeg_adj] at h
      exact (ex_negAdj_iff (φ u).1 (φ v).1).mpr (hneg_chk u v h)
    · have hwS : ∀ x : Fin 5,
          ((⟨x.val, by omega⟩ : Fin 10) = 2 ∨ (⟨x.val, by omega⟩ : Fin 10) = 3) ↔
          (x = 2 ∨ x = 3) := by decide
      exact hwS w
  have hnoF5 : ¬ ex.ContainsTemplate F5 := by
    intro h
    obtain ⟨f, _, hneg⟩ := containsTemplate_iff.mp h
    have h13 := (ex_negAdj_iff (f 1) (f 3)).mp
      (hneg 1 3 ((F5_reqNeg_adj 1 3).mpr (by decide)))
    have h24 := (ex_negAdj_iff (f 2) (f 4)).mp
      (hneg 2 4 ((F5_reqNeg_adj 2 4).mpr (by decide)))
    have h12 : f 1 ≠ f 2 := f.injective.ne (by decide)
    have h14 : f 1 ≠ f 4 := f.injective.ne (by decide)
    have h32 : f 3 ≠ f 2 := f.injective.ne (by decide)
    have h34 : f 3 ≠ f 4 := f.injective.ne (by decide)
    rcases h13 with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> rcases h24 with ⟨h2, h4⟩ | ⟨h2, h4⟩ <;>
      simp_all
  have hnoD : ¬ ex.ContainsTemplate D := by
    intro h
    obtain ⟨f, _, hneg⟩ := containsTemplate_iff.mp h
    have h14 := (ex_negAdj_iff (f 1) (f 4)).mp
      (hneg 1 4 ((D_reqNeg_adj 1 4).mpr (by decide)))
    have h13 : ex.Adj (f 1) (f 3) := f.map_adj_iff.mpr ((D_adj_iff 1 3).mpr (by decide))
    have h15 : ex.Adj (f 1) (f 5) := f.map_adj_iff.mpr ((D_adj_iff 1 5).mpr (by decide))
    have h03 : ex.Adj (f 0) (f 3) := f.map_adj_iff.mpr ((D_adj_iff 0 3).mpr (by decide))
    have h04 : ex.Adj (f 0) (f 4) := f.map_adj_iff.mpr ((D_adj_iff 0 4).mpr (by decide))
    have h24 : ex.Adj (f 2) (f 4) := f.map_adj_iff.mpr ((D_adj_iff 2 4).mpr (by decide))
    have h25 : ex.Adj (f 2) (f 5) := f.map_adj_iff.mpr ((D_adj_iff 2 5).mpr (by decide))
    have h01 : f 0 ≠ f 1 := f.injective.ne (by decide)
    have h21 : f 2 ≠ f 1 := f.injective.ne (by decide)
    have h34 : f 3 ≠ f 4 := f.injective.ne (by decide)
    have h54 : f 5 ≠ f 4 := f.injective.ne (by decide)
    have h35 : f 3 ≠ f 5 := f.injective.ne (by decide)
    have no_common_23 : ∀ x : Fin 10, x ≠ 1 → ex.Adj x 2 → ex.Adj x 3 → False := by decide
    have no_common_91 : ∀ x : Fin 10, x ≠ 3 → ex.Adj x 9 → ex.Adj x 1 → False := by decide
    rcases h14 with ⟨hf1, hf4⟩ | ⟨hf1, hf4⟩
    · rw [hf1] at h13 h15 h01 h21; rw [hf4] at h34 h54 h04 h24
      have hnb1 : ∀ y : Fin 10, ex.Adj 1 y → y ≠ 3 → y = 2 ∨ y = 4 := by decide
      rcases hnb1 (f 3) h13 h34 with hf3 | hf3 <;> rcases hnb1 (f 5) h15 h54 with hf5 | hf5
      · exact h35 (hf3.trans hf5.symm)
      · exact no_common_23 (f 0) h01 (by rw [hf3] at h03; exact h03) h04
      · exact no_common_23 (f 2) h21 (by rw [hf5] at h25; exact h25) h24
      · exact h35 (hf3.trans hf5.symm)
    · rw [hf1] at h13 h15 h01 h21; rw [hf4] at h34 h54 h04 h24
      have hnb3 : ∀ y : Fin 10, ex.Adj 3 y → y ≠ 1 → y = 0 ∨ y = 9 := by decide
      rcases hnb3 (f 3) h13 h34 with hf3 | hf3 <;> rcases hnb3 (f 5) h15 h54 with hf5 | hf5
      · exact h35 (hf3.trans hf5.symm)
      · exact no_common_91 (f 2) h21 (by rw [hf5] at h25; exact h25) h24
      · exact no_common_91 (f 0) h01 (by rw [hf3] at h03; exact h03) h04
      · exact h35 (hf3.trans hf5.symm)
  exact ⟨hsep.isSeparableBigraph ex_isSignedBigraph, hsep, hW6, hnoF5, hnoD⟩

private lemma s2_5_repaired_left {V : Type*} {G : SignedSimpleGraph V} {X Y S H₁ H₂ : Set V}
    (hXY : G.IsSignedBigraphWith X Y) (hsep : MinimallySeparates G S H₁ H₂)
    (hC : ∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k))
    (hW : ContainsTemplateAt (G.induce (H₁ ∪ S)) W5 (Subtype.val ⁻¹' S) {2, 3} ∨
      ContainsTemplateAt (G.induce (H₁ ∪ S)) W6 (Subtype.val ⁻¹' S) {2, 3}) :
    G.ContainsTemplate F5 ∨ G.ContainsTemplate D := by
  by_cases hD : G.ContainsTemplate D
  · exact .inr hD
  · have aux : ∀ {X' Y' : Set V}, G.IsSignedBigraphWith X' Y' →
        (∃ φ : Fin 5 → (H₁ ∪ S : Set V),
          (MatchesTemplateAt (G.induce (H₁ ∪ S)) W5 (Subtype.val ⁻¹' S) {2, 3} φ ∨
           MatchesTemplateAt (G.induce (H₁ ∪ S)) W6 (Subtype.val ⁻¹' S) {2, 3} φ) ∧
          (φ 1).1 ∈ X') → G.ContainsTemplate F5 ∨ G.ContainsTemplate D := by
      intro X' Y' hXY' ⟨φ, hφ, h1X⟩
      have hv1 : (φ 1).1 ∈ X' := h1X
      have hφ_S : ∀ w : Fin 5, (φ w).1 ∈ S ↔ w ∈ ({2, 3} : Set (Fin 5)) := by
        rcases hφ with ⟨_, hS⟩ | ⟨_, hS⟩ <;> exact hS
      have hφ_H1 : ∀ {w : Fin 5}, w ∉ ({2, 3} : Set (Fin 5)) → (φ w).1 ∈ H₁ := by
        intro w hw
        have hnotS : (φ w).1 ∉ S := fun hs ↦ hw ((hφ_S w).mp hs)
        exact (φ w).2.resolve_right hnotS
      have hv2S : (φ 2).1 ∈ S := (hφ_S 2).mpr (by simp)
      have hv3S : (φ 3).1 ∈ S := (hφ_S 3).mpr (by simp)
      have hv0H1 : (φ 0).1 ∈ H₁ := hφ_H1 (by simp)
      have hv1H1 : (φ 1).1 ∈ H₁ := hφ_H1 (by simp)
      have hv4H1 : (φ 4).1 ∈ H₁ := hφ_H1 (by simp)
      have hadj12 : G.Adj (φ 1).1 (φ 2).1 := by
        rcases hφ with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact (hm.2.1 1 2).mp ((W5_adj_iff 1 2).mpr (by decide))
        · exact (hm.2.1 1 2).mp ((W6_adj_iff 1 2).mpr (by decide))
      have hadj13 : G.Adj (φ 1).1 (φ 3).1 := by
        rcases hφ with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact (hm.2.1 1 3).mp ((W5_adj_iff 1 3).mpr (by decide))
        · exact (hm.2.1 1 3).mp ((W6_adj_iff 1 3).mpr (by decide))
      have hadj14 : G.Adj (φ 1).1 (φ 4).1 := by
        rcases hφ with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact (hm.2.1 1 4).mp ((W5_adj_iff 1 4).mpr (by decide))
        · exact (hm.2.1 1 4).mp ((W6_adj_iff 1 4).mpr (by decide))
      have hadj03 : G.Adj (φ 0).1 (φ 3).1 := by
        rcases hφ with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact (hm.2.1 0 3).mp ((W5_adj_iff 0 3).mpr (by decide))
        · exact (hm.2.1 0 3).mp ((W6_adj_iff 0 3).mpr (by decide))
      have hadj04 : G.Adj (φ 0).1 (φ 4).1 := by
        rcases hφ with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact (hm.2.1 0 4).mp ((W5_adj_iff 0 4).mpr (by decide))
        · exact (hm.2.1 0 4).mp ((W6_adj_iff 0 4).mpr (by decide))
      have hv2Y : (φ 2).1 ∈ Y' := hXY'.mem_of_mem_adj hv1 hadj12
      have hv3Y : (φ 3).1 ∈ Y' := hXY'.mem_of_mem_adj hv1 hadj13
      have hv4Y : (φ 4).1 ∈ Y' := hXY'.mem_of_mem_adj hv1 hadj14
      have hv0X : (φ 0).1 ∈ X' := hXY'.mem_of_mem_adj' hv3Y hadj03
      have hinj : ∀ {i j : Fin 5}, i ≠ j → (φ i).1 ≠ (φ j).1 := by
        intro i j hij heq
        rcases hφ with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact hij (hm.1 (Subtype.ext heq))
        · exact hij (hm.1 (Subtype.ext heq))
      have h23 : (φ 2).1 ≠ (φ 3).1 := hinj (by decide)
      obtain ⟨_, hcommon⟩ :=
        minimallySeparates_positiveBiclique_and_commonNeighbor hXY' hsep hC hD
      obtain ⟨_, ⟨y, hyH2, hy2, hy3⟩⟩ :=
        hcommon (φ 2).1 hv2S (φ 3).1 hv3S h23 (Or.inr ⟨hv2Y, hv3Y⟩)
      have hyX : y ∈ X' := hXY'.mem_of_mem_adj' hv2Y hy2.symm
      have hy_ne_0 : y ≠ (φ 0).1 := fun h ↦
        Set.disjoint_right.mp hsep.disjoint hyH2 (by rw [h]; exact hv0H1)
      have hy_ne_1 : y ≠ (φ 1).1 := fun h ↦
        Set.disjoint_right.mp hsep.disjoint hyH2 (by rw [h]; exact hv1H1)
      have hn_y4 : ¬ G.Adj y (φ 4).1 := fun had ↦ hsep.not_adj_between hv4H1 hyH2 had.symm
      rcases hφ with ⟨hm5, _⟩ | ⟨hm6, _⟩
      · have hn02 : G.NegAdj (φ 0).1 (φ 2).1 :=
          hm5.2.2.2 0 2 ((W5_reqNeg_adj 0 2).mpr (by decide))
        have hn13 : G.NegAdj (φ 1).1 (φ 3).1 :=
          hm5.2.2.2 1 3 ((W5_reqNeg_adj 1 3).mpr (by decide))
        exact .inl (containsTemplate_F5_of hXY' hyX hv0X hv1 hv2Y hv3Y hv4Y
          hy_ne_0 hy_ne_1 (hinj (by decide)) h23 (hinj (by decide)) (hinj (by decide))
          hn_y4 hn02 hn13 hy2.symm hy3.symm hadj03 hadj04 hadj12 hadj14)
      · have hn02 : ¬ G.Adj (φ 0).1 (φ 2).1 :=
          mt (hm6.2.1 0 2).mpr (mt (W6_adj_iff 0 2).mp (by decide))
        have hn13 : G.NegAdj (φ 1).1 (φ 3).1 :=
          hm6.2.2.2 1 3 ((W6_reqNeg_adj 1 3).mpr (by decide))
        exact .inr (containsTemplate_D_of hXY' hv0X hv1 hyX hv4Y hv3Y hv2Y
          (hinj (by decide)) hy_ne_0.symm hy_ne_1.symm
          (hinj (by decide)) (hinj (by decide)) (hinj (by decide))
          hn02 hn_y4 hn13 hadj04 hadj03 hadj14 hadj12 hy3.symm hy2.symm)
    obtain ⟨φ, hφ⟩ : ∃ φ : Fin 5 → (H₁ ∪ S : Set V),
        MatchesTemplateAt (G.induce (H₁ ∪ S)) W5 (Subtype.val ⁻¹' S) {2, 3} φ ∨
        MatchesTemplateAt (G.induce (H₁ ∪ S)) W6 (Subtype.val ⁻¹' S) {2, 3} φ := by
      rcases hW with ⟨φ, h⟩ | ⟨φ, h⟩
      · exact ⟨φ, .inl h⟩
      · exact ⟨φ, .inr h⟩
    have hadj12 : G.Adj (φ 1).1 (φ 2).1 := by
      rcases hφ with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact (hm.2.1 1 2).mp ((W5_adj_iff 1 2).mpr (by decide))
      · exact (hm.2.1 1 2).mp ((W6_adj_iff 1 2).mpr (by decide))
    rcases hXY.mem_of_adj hadj12 with ⟨h1X, _⟩ | ⟨h1Y, _⟩
    · exact aux hXY ⟨φ, hφ, h1X⟩
    · exact aux hXY.symm ⟨φ, hφ, h1Y⟩

/-- If `G` is `{C_{2k} (k ≥ 3)}`-free, `S` minimally separates `H₁` and `H₂` with respect to a
bipartition `(X, Y)`, and either `G.induce (H₁ ∪ S)` or `G.induce (H₂ ∪ S)` contains `W₅` or `W₆`
intersecting `S` precisely at the two end-vertices `{2, 3}`, then `G` contains `F₅` or `D`. -/
theorem s2_5_repaired {V : Type*} {G : SignedSimpleGraph V} {X Y S H₁ H₂ : Set V}
    (hXY : G.IsSignedBigraphWith X Y) (hsep : MinimallySeparates G S H₁ H₂)
    (hC : ∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k))
    (hW : ContainsTemplateAt (G.induce (H₁ ∪ S)) W5 (Subtype.val ⁻¹' S) {2, 3} ∨
      ContainsTemplateAt (G.induce (H₁ ∪ S)) W6 (Subtype.val ⁻¹' S) {2, 3} ∨
      ContainsTemplateAt (G.induce (H₂ ∪ S)) W5 (Subtype.val ⁻¹' S) {2, 3} ∨
      ContainsTemplateAt (G.induce (H₂ ∪ S)) W6 (Subtype.val ⁻¹' S) {2, 3}) :
    G.ContainsTemplate F5 ∨ G.ContainsTemplate D := by
  rcases hW with h51 | h61 | h52 | h62
  · exact s2_5_repaired_left hXY hsep hC (.inl h51)
  · exact s2_5_repaired_left hXY hsep hC (.inr h61)
  · exact s2_5_repaired_left hXY hsep.symm hC (.inl h52)
  · exact s2_5_repaired_left hXY hsep.symm hC (.inr h62)

end CorollaryS25

end Papers.arxiv_2512_14886
