module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Chandra
   Chekuri, Shubhang Kulkarni, "Hypergraph Splitting-Off via Element-Connectivity Preserving
   Reductions", arXiv:2508.18637, https://arxiv.org/abs/2508.18637. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18637.LayeredGraph

import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Stage `G₃`, Claim 2.1, Construction of `H*`, and Lemma 2.1 (Section 2, Steps 4–6)

This module analyzes the edge-minimal stage `G₃` from `LayeredGraph.lean`:
- **Claim 2.1 (`claim:near-disjoint`)**: distinct hyperedges `e₁, e₂ ∈ F_a` adjacent to the same
  `a ∈ S₂` in `G₃` are almost-disjoint at `s` (`H.inc e₁ ∩ H.inc e₂ = {s}`).
- Construction of the resulting hypergraph `H* = st.Hstar` (Step 6).
- **Lemma 2.1 (`lem:preserve-connectivity`)**: `λ_{H*}(u, v) = λ_H(u, v)` for all distinct
  `u, v ∈ V₀`, proved via Step 5 contraction of `{(e, φ(e)) | e ∈ K}` to `G₄` and comparison
  with the Levi graph of `H*`.

## Main definitions

- `Papers.arxiv_2508_18637.SplittingOffStageG3.G3`: the reduced graph `G₃`.
- `Papers.arxiv_2508_18637.SplittingOffStageG3.Fa`: hyperedges in `K` adjacent to `a ∈ S₂`.
- `Papers.arxiv_2508_18637.SplittingOffStageG3.F0`: hyperedges incident to `s` outside `K`.
- `Papers.arxiv_2508_18637.SplittingOffStageG3.Hstar`: the split-off hypergraph `H*`.

## Main results

- `Papers.arxiv_2508_18637.SplittingOffStageG3.near_disjoint_of_adj_in_G3`: Claim 2.1.
- `Papers.arxiv_2508_18637.SplittingOffStageG3.preserve_connectivity`: Lemma 2.1.

## References

- K. Chandrasekaran, C. Chekuri, S. Kulkarni, *Hypergraph Splitting-Off via
  Element-Connectivity Preserving Reductions*, arXiv:2508.18637 (2025), Claim 2.1, Lemma 2.1.
-/

public section

namespace Papers.arxiv_2508_18637

open Finset SimpleGraph

universe u v

variable {V : Type u} {E : Type v}

namespace SplittingOffStageG3

variable [DecidableEq V] {H : MultiHypergraph V E} {s : V} (st : SplittingOffStageG3 H s)

/-- The graph `G₃` of stage `st`. -/
def G3 : SimpleGraph (↥(H.verts.erase s) ⊕ ↥H.edges ⊕ st.S₂) :=
  layeredGraph H s st.S₂ st.φ st.K ⊥

/-- The terminal set `V₀` in `G₃`. -/
noncomputable def T3 : Finset (↥(H.verts.erase s) ⊕ ↥H.edges ⊕ st.S₂) :=
  layeredTerminals H s st.S₂

/-- `F_a = { e ∈ K | φ(e) = a }`, the hyperedges adjacent to `a ∈ S₂` in `G₃`. -/
noncomputable def Fa (a : st.S₂) : Finset E := by
  classical
  exact st.K.filter fun e ↦ ∃ h : e ∈ H.incEdges s, st.φ ⟨e, h⟩ = a

/-- `F_0 = H.incEdges s \ K`, the hyperedges incident to `s` not adjacent to `S₂` in `G₃`. -/
noncomputable def F0 : Finset E := by
  classical
  exact H.incEdges s \ st.K

lemma mem_Fa_iff {a : st.S₂} {e : E} :
    e ∈ st.Fa a ↔ e ∈ st.K ∧ ∃ h : e ∈ H.incEdges s, st.φ ⟨e, h⟩ = a := by
  classical
  simp [Fa]

private lemma delete_edge_G3_eq {e : E} (heK : e ∈ st.K) :
    let heEs : e ∈ H.incEdges s := st.K_subset heK
    let heH : e ∈ H.edges := (MultiHypergraph.mem_incEdges_iff.1 heEs).1
    deleteSingleEdge st.G3 (Sum.inr (Sum.inl ⟨e, heH⟩)) (Sum.inr (Sum.inr (st.φ ⟨e, heEs⟩))) =
      layeredGraph H s st.S₂ st.φ (@Finset.erase E (Classical.decEq E) st.K e) ⊥ := by
  classical
  intro heEs heH
  ext x y
  rw [deleteSingleEdge_adj_iff]
  rcases x with w₁ | (e₁ | a₁) <;> rcases y with w₂ | (e₂ | a₂) <;>
    simp only [G3, layeredGraph_adj_inl_inl, layeredGraph_adj_inl_inr_inl,
      layeredGraph_adj_inl_inr_inr, layeredGraph_adj_inr_inl_inl, layeredGraph_adj_inr_inl_inr_inl,
      layeredGraph_adj_inr_inl_inr_inr, layeredGraph_adj_inr_inr_inl,
      layeredGraph_adj_inr_inr_inr_inl, layeredGraph_adj_inr_inr_inr_inr,
      SimpleGraph.bot_adj, false_and]
  · simp
  · simp
  · simp only [Finset.mem_erase]
    constructor
    · rintro ⟨⟨he₁K, he₁Es, rfl⟩, hne⟩
      refine ⟨⟨fun heq ↦ hne ?_, he₁K⟩, he₁Es, rfl⟩
      have hsub : e₁ = ⟨e, heH⟩ := Subtype.ext heq
      subst hsub; rfl
    · rintro ⟨⟨hne, he₁K⟩, he₁Es, rfl⟩
      refine ⟨⟨he₁K, he₁Es, rfl⟩, fun heq ↦ ?_⟩
      rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne (congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj h1)))
      · cases Sum.inr.inj h1
  · simp only [Finset.mem_erase]
    constructor
    · rintro ⟨⟨he₂K, he₂Es, rfl⟩, hne⟩
      refine ⟨⟨fun heq ↦ hne ?_, he₂K⟩, he₂Es, rfl⟩
      have hsub : e₂ = ⟨e, heH⟩ := Subtype.ext heq
      subst hsub; exact Sym2.eq_swap
    · rintro ⟨⟨hne, he₂K⟩, he₂Es, rfl⟩
      refine ⟨⟨he₂K, he₂Es, rfl⟩, fun heq ↦ ?_⟩
      rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · cases Sum.inr.inj h1
      · exact hne (congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj h2)))

/-- **Claim 2.1 (`claim:near-disjoint`, `main.tex:501-517`)**.
Let `a ∈ S₂` and let `eᵢ, eⱼ` be distinct hyperedges adjacent to `a` in `G₃`. Then `eᵢ` and `eⱼ`
are almost-disjoint in `H`, i.e., `H.inc eᵢ ∩ H.inc eⱼ = {s}`. -/
theorem near_disjoint_of_adj_in_G3 {a : st.S₂} {e₁ e₂ : E}
    (h1 : e₁ ∈ st.Fa a) (h2 : e₂ ∈ st.Fa a) (hne : e₁ ≠ e₂) :
    H.inc e₁ ∩ H.inc e₂ = {s} := by
  classical
  rcases st.mem_Fa_iff.1 h1 with ⟨he₁K, he₁Es, hφ₁⟩
  rcases st.mem_Fa_iff.1 h2 with ⟨he₂K, he₂Es, hφ₂⟩
  have he₁H : e₁ ∈ H.edges := (MultiHypergraph.mem_incEdges_iff.1 he₁Es).1
  have he₂H : e₂ ∈ H.edges := (MultiHypergraph.mem_incEdges_iff.1 he₂Es).1
  have hs₁ : s ∈ H.inc e₁ := (MultiHypergraph.mem_incEdges_iff.1 he₁Es).2
  have hs₂ : s ∈ H.inc e₂ := (MultiHypergraph.mem_incEdges_iff.1 he₂Es).2
  ext w
  rw [Finset.mem_inter, Finset.mem_singleton]
  refine ⟨fun ⟨hw₁, hw₂⟩ ↦ ?_, fun hw ↦ hw ▸ ⟨hs₁, hs₂⟩⟩
  by_contra hws
  have hwV : w ∈ H.verts.erase s := Finset.mem_erase.2 ⟨hws, H.inc_subset_verts he₁H hw₁⟩
  -- Step 1: Contracting `{e₁, a}` in `G₃` preserves element-connectivity (Thm 1.2 + minimality).
  let p₁ : ↥(H.verts.erase s) ⊕ ↥H.edges ⊕ st.S₂ := Sum.inr (Sum.inl ⟨e₁, he₁H⟩)
  let p₂ : ↥(H.verts.erase s) ⊕ ↥H.edges ⊕ st.S₂ := Sum.inr (Sum.inl ⟨e₂, he₂H⟩)
  let pa : ↥(H.verts.erase s) ⊕ ↥H.edges ⊕ st.S₂ := Sum.inr (Sum.inr a)
  have hadj₁ : st.G3.Adj p₁ pa := ⟨he₁K, he₁Es, hφ₁⟩
  have hadj₂ : st.G3.Adj p₂ pa := ⟨he₂K, he₂Es, hφ₂⟩
  have hnot_del₁ : ¬ ∀ x ∈ st.T3, ∀ y ∈ st.T3, x ≠ y →
      elemConn (deleteSingleEdge st.G3 p₁ pa) st.T3 x y = elemConn st.G3 st.T3 x y := by
    intro hdel
    obtain ⟨u, v, huv, hneq⟩ := st.minimal e₁ he₁K
    have h1eq : deleteSingleEdge st.G3 p₁ pa =
        layeredGraph H s st.S₂ st.φ (@Finset.erase E (Classical.decEq E) st.K e₁) ⊥ := by
      simpa [p₁, pa, hφ₁] using st.delete_edge_G3_eq he₁K
    have hpres := hdel (Sum.inl u) (inl_mem_layeredTerminals H s st.S₂ u)
      (Sum.inl v) (inl_mem_layeredTerminals H s st.S₂ v)
      (fun h ↦ huv (congrArg Subtype.val (Sum.inl.inj h)))
    rw [h1eq] at hpres
    dsimp only [G3, T3] at hpres
    rw [st.preserves u v huv] at hpres
    exact hneq hpres
  have hcon₁ : ∀ x ∈ st.T3, ∀ y ∈ st.T3, x ≠ y →
      elemConn (st.G3.contractEdge s(p₁, pa)) (contractTerminals st.T3 p₁ pa)
        (contractProj s(p₁, pa) x) (contractProj s(p₁, pa) y) = elemConn st.G3 st.T3 x y :=
    (chekuri_korula_reduction st.G3 st.T3 hadj₁
      (inr_notMem_layeredTerminals H s st.S₂ _)
      (inr_notMem_layeredTerminals H s st.S₂ _)).resolve_left hnot_del₁
  -- Step 2: In `G₃' = G₃ / {e₁, a}`, deleting `{e₂', a'}` preserves element-connectivity because
  -- terminal `w` is adjacent to both `e₂'` and `a'`.
  let π := contractProj s(p₁, pa)
  let G3' := st.G3.contractEdge s(p₁, pa)
  let T3' := contractTerminals st.T3 p₁ pa
  let G3'' := deleteSingleEdge G3' (π p₂) (π pa)
  let _ : Fintype (Quotient (edgeSetoid s(p₁, pa))) := Quotient.fintype (edgeSetoid s(p₁, pa))
  have hp2_ne_pa : π p₂ ≠ π pa := by
    intro heq
    rw [contractProj_eq_iff] at heq
    rcases heq with h | hpair
    · dsimp only [p₂, pa] at h; cases Sum.inr.inj h
    · rcases Sym2.eq_iff.1 hpair with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne (congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj h1))).symm
      · dsimp only [p₂, pa] at h1; cases Sum.inr.inj h1
  have hadj₂' : G3'.Adj (π p₂) (π pa) := contractEdge_adj_iff.2 ⟨hp2_ne_pa, p₂, pa, hadj₂, rfl, rfl⟩
  let pw' := π (Sum.inl ⟨w, hwV⟩)
  have hpw'_T : pw' ∈ T3' :=
    contractProj_mem_contractTerminals (inl_mem_layeredTerminals H s st.S₂ _)
  have hp2_notT : π p₂ ∉ T3' := by
    rw [mem_contractTerminals_iff]
    rintro ⟨t, htT, htq⟩
    obtain ⟨w₀, rfl⟩ := (mem_layeredTerminals_iff H s st.S₂ t).1 htT
    rcases contractProj_eq_iff.1 htq with h | hpair
    · dsimp only [p₂] at h; cases h
    · rcases Sym2.eq_iff.1 hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> (dsimp only [p₁, pa] at h; cases h)
  have hpa_notT : π pa ∉ T3' := by
    have heq : π pa = π p₁ := contractProj_eq_iff.2 (Or.inr Sym2.eq_swap)
    rw [heq]
    exact contractProj_notMem_contractTerminals_left
      (inr_notMem_layeredTerminals H s st.S₂ _) (inr_notMem_layeredTerminals H s st.S₂ _)
  have hne_w_p2 : pw' ≠ π p₂ := fun h ↦ hp2_notT (h ▸ hpw'_T)
  have hne_w_pa : pw' ≠ π pa := fun h ↦ hpa_notT (h ▸ hpw'_T)
  have hadj_w_p2 : G3''.Adj pw' (π p₂) := by
    rw [deleteSingleEdge_adj_iff]
    refine ⟨contractEdge_adj_iff.2 ⟨hne_w_p2, Sum.inl ⟨w, hwV⟩, p₂, hw₂, rfl, rfl⟩, fun heq ↦ ?_⟩
    rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne_w_p2 h1
    · exact hne_w_pa h1
  have hadj_w_pa : G3''.Adj pw' (π pa) := by
    rw [deleteSingleEdge_adj_iff]
    refine ⟨contractEdge_adj_iff.2 ⟨hne_w_pa, Sum.inl ⟨w, hwV⟩, p₁, hw₁, rfl,
      contractProj_eq_iff.2 (Or.inr rfl)⟩, fun heq ↦ ?_⟩
    rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne_w_p2 h1
    · exact hne_w_pa h1
  -- Show `elemConn G3'' T3' x y = elemConn G3' T3' x y` for all distinct `x, y ∈ T3'`.
  have hdel₂' : ∀ x ∈ T3', ∀ y ∈ T3', x ≠ y →
      elemConn G3'' T3' x y = elemConn G3' T3' x y := by
    intro x hx y hy hxy
    refine le_antisymm (elemConn_deleteSingleEdge_le G3' T3' (π p₂) (π pa) hxy) ?_
    obtain ⟨X, F, hcut, hcard⟩ := exists_isElemCut_card_eq_elemConn G3'' T3' hxy
    have hpw'_notX : pw' ∉ X := Finset.disjoint_right.1 hcut.1 hpw'_T
    -- Helper: lift any walk in `G3'` avoiding `{π p₂}` or `{π pa}` (or rerouting via `pw'`).
    by_cases hhit : π p₂ ∈ X ∨ π pa ∈ X
    · have hcut' : IsElemCut G3' T3' x y X F := by
        refine ⟨hcut.1,
          fun e he ↦ SimpleGraph.edgeSet_mono (deleteSingleEdge_le _ _ _) (hcut.2.1 e he),
          fun p ↦ ?_⟩
        by_contra h; push Not at h
        have hp_in : ∀ ed ∈ p.edges, ed ≠ s(π p₂, π pa) := by
          intro ed hed heq
          subst heq
          rcases hhit with hp2X | hpaX
          · exact h.1 (π p₂) (SimpleGraph.Walk.fst_mem_support_of_mem_edges p hed) hp2X
          · exact h.1 (π pa) (SimpleGraph.Walk.snd_mem_support_of_mem_edges p hed) hpaX
        have hlift : ∀ {c₁ c₂} (q : G3'.Walk c₁ c₂),
            (∀ ed ∈ q.edges, ed ≠ s(π p₂, π pa)) →
            ∃ q' : G3''.Walk c₁ c₂, q'.support = q.support ∧ q'.edges = q.edges := by
          intro c₁ c₂ q
          induction q with
          | nil => intro _; exact ⟨.nil, rfl, rfl⟩
          | cons hadj rest ih =>
            intro hne_ed
            have hstep : G3''.Adj _ _ :=
              (deleteSingleEdge_adj_iff _ _ _ _ _).2 ⟨hadj, hne_ed _ List.mem_cons_self⟩
            obtain ⟨q', hqs, hqe⟩ := ih (fun ed hed ↦ hne_ed ed (List.mem_cons_of_mem _ hed))
            exact ⟨SimpleGraph.Walk.cons hstep q', by simp [hqs], by simp [hqe]⟩
        obtain ⟨q', hqs, hqe⟩ := hlift p hp_in
        rcases hcut.2.2 q' with ⟨z, hz, hzX⟩ | ⟨ed, hed, hedF⟩
        · exact h.1 z (hqs ▸ hz) hzX
        · exact h.2 ed (hqe ▸ hed) hedF
      exact (elemConn_le_of_isElemCut hcut').trans hcard.le
    · push Not at hhit
      by_cases he1 : s(pw', π p₂) ∈ F
      · -- Replace `s(pw', π p₂) ∈ F` by `π p₂ ∈ X`.
        let X' := insert (π p₂) X
        let F' := F.erase s(pw', π p₂)
        have hcut' : IsElemCut G3' T3' x y X' F' := by
          refine ⟨Finset.disjoint_insert_left.2 ⟨hp2_notT, hcut.1⟩,
            fun e he ↦ SimpleGraph.edgeSet_mono (deleteSingleEdge_le _ _ _)
              (hcut.2.1 e (Finset.mem_of_mem_erase he)), fun p ↦ ?_⟩
          by_contra h; push Not at h
          have hlift : ∀ {c₁ c₂} (q : G3'.Walk c₁ c₂),
              (∀ z ∈ q.support, z ∉ X') → (∀ ed ∈ q.edges, ed ∉ F') →
              ∃ q' : G3''.Walk c₁ c₂, (∀ z ∈ q'.support, z ∉ X) ∧ (∀ ed ∈ q'.edges, ed ∉ F) := by
            intro c₁ c₂ q
            induction q with
            | nil =>
              intro hqX _
              exact ⟨.nil, fun z hz hX ↦ hqX z hz (Finset.mem_insert_of_mem hX), by simp⟩
            | cons hadj rest ih =>
              rename_i c₁ c₂ c₃
              intro hqX hqF
              have hc1_ne : c₁ ≠ π p₂ := fun heq ↦
                hqX c₁ List.mem_cons_self (heq ▸ Finset.mem_insert_self _ _)
              have hc2_ne : c₂ ≠ π p₂ := fun heq ↦
                hqX c₂ (List.mem_cons_of_mem _ rest.start_mem_support)
                  (heq ▸ Finset.mem_insert_self _ _)
              have hstep : G3''.Adj c₁ c₂ :=
                (deleteSingleEdge_adj_iff _ _ _ _ _).2 ⟨hadj, fun heq ↦ by
                  rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact hc1_ne h1
                  · exact hc2_ne h2⟩
              have hnotF : s(c₁, c₂) ∉ F := fun hmem ↦ by
                have hne_e : s(c₁, c₂) ≠ s(pw', π p₂) := fun heq ↦ by
                  rcases Sym2.eq_iff.1 heq with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact hc2_ne h2
                  · exact hc1_ne h1
                exact hqF _ List.mem_cons_self (Finset.mem_erase.2 ⟨hne_e, hmem⟩)
              obtain ⟨q', hq'X, hq'F⟩ := ih (fun z hz ↦ hqX z (List.mem_cons_of_mem _ hz))
                (fun ed hed ↦ hqF ed (List.mem_cons_of_mem _ hed))
              exact ⟨SimpleGraph.Walk.cons hstep q',
                fun z hz ↦ (List.mem_cons.1 hz).elim
                  (fun h ↦ h ▸ fun hX ↦ hqX c₁ List.mem_cons_self (Finset.mem_insert_of_mem hX))
                  (hq'X z),
                fun ed hed ↦ (List.mem_cons.1 hed).elim (fun h ↦ h ▸ hnotF) (hq'F ed)⟩
          obtain ⟨q', hq'X, hq'F⟩ := hlift p h.1 h.2
          rcases hcut.2.2 q' with ⟨z, hz, hzX⟩ | ⟨ed, hed, hedF⟩
          · exact hq'X z hz hzX
          · exact hq'F ed hed hedF
        have hle := elemConn_le_of_isElemCut hcut'
        have h1 : #X' ≤ #X + 1 := Finset.card_insert_le _ _
        have h2 : #F' = #F - 1 := Finset.card_erase_of_mem he1
        have hpos : 1 ≤ #F := Finset.one_le_card.2 ⟨s(pw', π p₂), he1⟩
        omega
      · by_cases he2 : s(pw', π pa) ∈ F
        · -- Symmetrically replace `s(pw', π pa) ∈ F` by `π pa ∈ X`.
          let X' := insert (π pa) X
          let F' := F.erase s(pw', π pa)
          have hcut' : IsElemCut G3' T3' x y X' F' := by
            refine ⟨Finset.disjoint_insert_left.2 ⟨hpa_notT, hcut.1⟩,
              fun e he ↦ SimpleGraph.edgeSet_mono (deleteSingleEdge_le _ _ _)
                (hcut.2.1 e (Finset.mem_of_mem_erase he)), fun p ↦ ?_⟩
            by_contra h; push Not at h
            have hlift : ∀ {c₁ c₂} (q : G3'.Walk c₁ c₂),
                (∀ z ∈ q.support, z ∉ X') → (∀ ed ∈ q.edges, ed ∉ F') →
                ∃ q' : G3''.Walk c₁ c₂, (∀ z ∈ q'.support, z ∉ X) ∧ (∀ ed ∈ q'.edges, ed ∉ F) := by
              intro c₁ c₂ q
              induction q with
              | nil =>
                intro hqX _
                exact ⟨.nil, fun z hz hX ↦ hqX z hz (Finset.mem_insert_of_mem hX), by simp⟩
              | cons hadj rest ih =>
                rename_i c₁ c₂ c₃
                intro hqX hqF
                have hc1_ne : c₁ ≠ π pa := fun heq ↦
                  hqX c₁ List.mem_cons_self (heq ▸ Finset.mem_insert_self _ _)
                have hc2_ne : c₂ ≠ π pa := fun heq ↦
                  hqX c₂ (List.mem_cons_of_mem _ rest.start_mem_support)
                    (heq ▸ Finset.mem_insert_self _ _)
                have hstep : G3''.Adj c₁ c₂ :=
                  (deleteSingleEdge_adj_iff _ _ _ _ _).2 ⟨hadj, fun heq ↦ by
                    rcases Sym2.eq_iff.1 heq with ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact hc2_ne h2
                    · exact hc1_ne h1⟩
                have hnotF : s(c₁, c₂) ∉ F := fun hmem ↦ by
                  have hne_e : s(c₁, c₂) ≠ s(pw', π pa) := fun heq ↦ by
                    rcases Sym2.eq_iff.1 heq with ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact hc2_ne h2
                    · exact hc1_ne h1
                  exact hqF _ List.mem_cons_self (Finset.mem_erase.2 ⟨hne_e, hmem⟩)
                obtain ⟨q', hq'X, hq'F⟩ := ih (fun z hz ↦ hqX z (List.mem_cons_of_mem _ hz))
                  (fun ed hed ↦ hqF ed (List.mem_cons_of_mem _ hed))
                exact ⟨SimpleGraph.Walk.cons hstep q',
                  fun z hz ↦ (List.mem_cons.1 hz).elim
                    (fun h ↦ h ▸ fun hX ↦ hqX c₁ List.mem_cons_self (Finset.mem_insert_of_mem hX))
                    (hq'X z),
                  fun ed hed ↦ (List.mem_cons.1 hed).elim (fun h ↦ h ▸ hnotF) (hq'F ed)⟩
            obtain ⟨q', hq'X, hq'F⟩ := hlift p h.1 h.2
            rcases hcut.2.2 q' with ⟨z, hz, hzX⟩ | ⟨ed, hed, hedF⟩
            · exact hq'X z hz hzX
            · exact hq'F ed hed hedF
          have hle := elemConn_le_of_isElemCut hcut'
          have h1 : #X' ≤ #X + 1 := Finset.card_insert_le _ _
          have h2 : #F' = #F - 1 := Finset.card_erase_of_mem he2
          have hpos : 1 ≤ #F := Finset.one_le_card.2 ⟨s(pw', π pa), he2⟩
          omega
        · -- Neither `s(pw', π p₂)` nor `s(pw', π pa)` is in `F`, and `pw' ∉ X`:
          -- reroute every traversal of `s(π p₂, π pa)` through `pw'`!
          have hcut' : IsElemCut G3' T3' x y X F := by
            refine ⟨hcut.1, fun e he ↦ SimpleGraph.edgeSet_mono (deleteSingleEdge_le _ _ _)
              (hcut.2.1 e he), fun p ↦ ?_⟩
            by_contra h; push Not at h
            have hreroute : ∀ {c₁ c₂} (q : G3'.Walk c₁ c₂),
                (∀ z ∈ q.support, z ∉ X) → (∀ ed ∈ q.edges, ed ∉ F) →
                ∃ q' : G3''.Walk c₁ c₂, (∀ z ∈ q'.support, z ∉ X) ∧ (∀ ed ∈ q'.edges, ed ∉ F) := by
              intro c₁ c₂ q
              induction q with
              | nil => intro hqX _; exact ⟨.nil, hqX, by simp⟩
              | cons hadj rest ih =>
                rename_i c₁ c₂ c₃
                intro hqX hqF
                obtain ⟨q', hq'X, hq'F⟩ := ih (fun z hz ↦ hqX z (List.mem_cons_of_mem _ hz))
                  (fun ed hed ↦ hqF ed (List.mem_cons_of_mem _ hed))
                by_cases hdel_ed : s(c₁, c₂) = s(π p₂, π pa)
                · rcases Sym2.eq_iff.1 hdel_ed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · refine ⟨SimpleGraph.Walk.cons hadj_w_p2.symm
                      (SimpleGraph.Walk.cons hadj_w_pa q'), fun z hz ↦ ?_, fun ed hed ↦ ?_⟩
                    · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                      rcases hz with rfl | rfl | hzq
                      · exact hhit.1
                      · exact hpw'_notX
                      · exact hq'X z hzq
                    · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hed
                      rcases hed with rfl | rfl | hedq
                      · rw [show s(π p₂, pw') = s(pw', π p₂) from Sym2.eq_swap]; exact he1
                      · exact he2
                      · exact hq'F ed hedq
                  · refine ⟨SimpleGraph.Walk.cons hadj_w_pa.symm
                      (SimpleGraph.Walk.cons hadj_w_p2 q'), fun z hz ↦ ?_, fun ed hed ↦ ?_⟩
                    · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                      rcases hz with rfl | rfl | hzq
                      · exact hhit.2
                      · exact hpw'_notX
                      · exact hq'X z hzq
                    · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hed
                      rcases hed with rfl | rfl | hedq
                      · rw [show s(π pa, pw') = s(pw', π pa) from Sym2.eq_swap]; exact he2
                      · exact he1
                      · exact hq'F ed hedq
                · have hstep : G3''.Adj c₁ c₂ :=
                    (deleteSingleEdge_adj_iff _ _ _ _ _).2 ⟨hadj, hdel_ed⟩
                  exact ⟨SimpleGraph.Walk.cons hstep q',
                    fun z hz ↦ (List.mem_cons.1 hz).elim
                      (fun heq ↦ heq ▸ hqX c₁ List.mem_cons_self) (hq'X z),
                    fun ed hed ↦ (List.mem_cons.1 hed).elim
                      (fun heq ↦ heq ▸ hqF _ List.mem_cons_self) (hq'F ed)⟩
            obtain ⟨q', hq'X, hq'F⟩ := hreroute p h.1 h.2
            rcases hcut.2.2 q' with ⟨z, hz, hzX⟩ | ⟨ed, hed, hedF⟩
            · exact hq'X z hz hzX
            · exact hq'F ed hed hedF
          exact (elemConn_le_of_isElemCut hcut').trans hcard.le
  -- Step 3: Apply Lemma 1.2 (`deletions_later_allow_deletions_now`) to get a contradiction
  -- with minimality of `K` at `e₂`!
  have hseq : ElemConnReductionSeq st.G3 st.T3 G3' T3' (π ∘ id) :=
    ElemConnReductionSeq.contract (ElemConnReductionSeq.refl st.G3 st.T3) hadj₁
      (inr_notMem_layeredTerminals H s st.S₂ _) (inr_notMem_layeredTerminals H s st.S₂ _) hcon₁
  have hdel₂ := deletions_later_allow_deletions_now hseq hadj₂' hdel₂'
  obtain ⟨u, v, huv, hneq⟩ := st.minimal e₂ he₂K
  have h2eq : deleteSingleEdge st.G3 p₂ pa =
      layeredGraph H s st.S₂ st.φ (@Finset.erase E (Classical.decEq E) st.K e₂) ⊥ := by
    simpa [p₂, pa, hφ₂] using st.delete_edge_G3_eq he₂K
  have hpres := hdel₂ (Sum.inl u) (inl_mem_layeredTerminals H s st.S₂ u)
    (Sum.inl v) (inl_mem_layeredTerminals H s st.S₂ v)
    (fun h ↦ huv (congrArg Subtype.val (Sum.inl.inj h)))
  rw [h2eq] at hpres
  dsimp only [G3, T3] at hpres
  rw [st.preserves u v huv] at hpres
  exact hneq hpres

/-- Canonical representative hyperedge `rep a ∈ Fa a` for each `a ∈ S₂` with `(Fa a).Nonempty`. -/
noncomputable def rep (a : st.S₂) (ha : (st.Fa a).Nonempty) : E :=
  ha.choose

lemma rep_mem_Fa {a : st.S₂} (ha : (st.Fa a).Nonempty) : st.rep a ha ∈ st.Fa a :=
  ha.choose_spec

lemma rep_injective {a b : st.S₂} (ha : (st.Fa a).Nonempty) (hb : (st.Fa b).Nonempty)
    (heq : st.rep a ha = st.rep b hb) : a = b := by
  have h1 := st.mem_Fa_iff.1 (st.rep_mem_Fa ha)
  have h2 := st.mem_Fa_iff.1 (heq ▸ st.rep_mem_Fa hb)
  rcases h1 with ⟨_, hEs1, hφ1⟩
  rcases h2 with ⟨_, hEs2, hφ2⟩
  exact hφ1.symm.trans hφ2

/-- The constructed hypergraph `H*` from Section 2 Step 6 (`main.tex:420`), realized on the same
vertex and edge index types `(V, E)`:
- Hyperedges not in `H.incEdges s` are unchanged.
- Hyperedges in `F₀ = H.incEdges s \ K` have `s` trimmed (`(H.inc e).erase s`).
- For each `a ∈ S₂` with `(Fa a).Nonempty`, `rep a` carries the merged trimmed hyperedge
  `((Fa a).biUnion H.inc).erase s`, and all other `e ∈ Fa a \ {rep a}` are removed. -/
noncomputable def Hstar : MultiHypergraph V E := by
  classical
  let activeS2 : Finset st.S₂ := Finset.univ.filter fun a ↦ (st.Fa a).Nonempty
  let repEdges : Finset E := activeS2.attach.image fun a ↦
    st.rep a.1 (Finset.mem_filter.1
      (show a.1 ∈ Finset.univ.filter fun b ↦ (st.Fa b).Nonempty from a.2)).2
  let E_star : Finset E := (H.edges \ st.K) ∪ repEdges
  let inc_star (e : E) : Finset V :=
    if h : ∃ a : st.S₂, ∃ ha : (st.Fa a).Nonempty, st.rep a ha = e then
      ((st.Fa h.choose).biUnion H.inc).erase s
    else if e ∈ H.edges \ st.K then
      (H.inc e).erase s
    else
      ∅
  exact
    { verts := H.verts
      edges := E_star
      inc := inc_star
      inc_subset_verts := fun e _ ↦ by
        simp only [inc_star]
        split_ifs with h1 h2
        · refine (Finset.erase_subset s _).trans (Finset.biUnion_subset.2 fun g hg ↦ ?_)
          exact H.inc_subset_verts
            (MultiHypergraph.mem_incEdges_iff.1 (st.K_subset (st.mem_Fa_iff.1 hg).1)).1
        · exact (Finset.erase_subset s _).trans (H.inc_subset_verts (Finset.mem_sdiff.1 h2).1)
        · exact Finset.empty_subset _
      inc_eq_empty_of_notMem := fun e he ↦ by
        simp only [inc_star]
        split_ifs with h1 h2
        · exfalso
          obtain ⟨a, ha, rfl⟩ := h1
          apply he
          refine Finset.mem_union_right _ (Finset.mem_image.2
            ⟨⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩, Finset.mem_attach _ _, rfl⟩)
        · exfalso; exact he (Finset.mem_union_left _ h2)
        · rfl }

lemma Hstar_verts : st.Hstar.verts = H.verts := by rfl

lemma mem_F0_iff {e : E} :
    e ∈ st.F0 ↔ e ∈ H.incEdges s ∧ e ∉ st.K := by
  classical
  simp [F0]

lemma mem_Hstar_edges_iff {e : E} :
    e ∈ st.Hstar.edges ↔
      (e ∈ H.edges ∧ e ∉ st.K) ∨ ∃ a : st.S₂, ∃ ha : (st.Fa a).Nonempty, st.rep a ha = e := by
  classical
  simp only [Hstar, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_attach,
    true_and, Subtype.exists, Finset.mem_filter, Finset.mem_univ]

lemma Hstar_inc_not_mem_K {e : E} (heH : e ∈ H.edges) (heK : e ∉ st.K) :
    st.Hstar.inc e = (H.inc e).erase s := by
  classical
  have hnotrep : ¬ ∃ a : st.S₂, ∃ ha : (st.Fa a).Nonempty, st.rep a ha = e := by
    rintro ⟨a, ha, rfl⟩
    exact heK (st.mem_Fa_iff.1 (st.rep_mem_Fa ha)).1
  simp [Hstar, hnotrep, heH, heK]

lemma Hstar_inc_rep {a : st.S₂} (ha : (st.Fa a).Nonempty) :
    st.Hstar.inc (st.rep a ha) = ((st.Fa a).biUnion H.inc).erase s := by
  classical
  have hex : ∃ b : st.S₂, ∃ hb : (st.Fa b).Nonempty, st.rep b hb = st.rep a ha := ⟨a, ha, rfl⟩
  have hch : hex.choose = a :=
    st.rep_injective hex.choose_spec.choose ha hex.choose_spec.choose_spec
  simp only [Hstar, hex, ↓reduceDIte, hch]

lemma Hstar_degree_s_eq_zero : st.Hstar.degree s = 0 := by
  classical
  rw [MultiHypergraph.degree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rcases MultiHypergraph.mem_incEdges_iff.1 he with ⟨_, hsinc⟩
  simp only [Hstar] at hsinc
  split_ifs at hsinc with h1 h2
  · exact (Finset.notMem_erase s _) hsinc
  · exact (Finset.notMem_erase s _) hsinc
  · exact Finset.notMem_empty s hsinc

/-- **Lemma 2.1 (`lem:preserve-connectivity`, `main.tex:434-464`)**:
`λ_{H*}(u, v) = λ_H(u, v)` for every distinct `u, v ∈ V₀ = H.verts.erase s`. -/
theorem preserve_connectivity :
    ∀ u v : ↥(H.verts.erase s), (u : V) ≠ (v : V) →
      hyperedgeConn st.Hstar u.1 v.1 = hyperedgeConn H u.1 v.1 := by
  classical
  -- Step 5: Contract all edges `{(e, φ(e)) | e ∈ K}` in `G₃` one by one along a nodup list `l`
  -- of `K`, preserving `elemConn` at every step via Lemma 1.2 + Theorem 1.2 + minimality of `K`.
  have hT_img : ∀ {V' W' : Type (max u v)} [Fintype V'] [Fintype W']
      {G₀ : SimpleGraph V'} {T₀ : Finset V'} {H' : SimpleGraph W'} {T' : Finset W'}
      {φ' : V' → W'}, ElemConnReductionSeq G₀ T₀ H' T' φ' →
      ∀ c ∈ T', ∃ t ∈ T₀, φ' t = c := by
    intro V' W' _ _ G₀ T₀ H' T' φ' hs
    induction hs with
    | refl => intro c hc; exact ⟨c, hc, rfl⟩
    | delete _ _ _ _ _ ih' => exact ih'
    | contract _ _ _ _ _ ih' =>
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := mem_contractTerminals_iff.1 hc
      obtain ⟨t, ht, rfl⟩ := ih' c₀ hc₀
      exact ⟨t, ht, rfl⟩
  let W0 := ↥(H.verts.erase s) ⊕ ↥H.edges ⊕ st.S₂
  -- Define the target equivalence relation after contracting a subset `L ⊆ K`:
  -- identify each `e ∈ L` with its unique neighbor `φ(e) ∈ S₂`.
  let tagL (L : Finset E) (hLK : L ⊆ st.K) : W0 → W0 := fun x ↦
    match x with
    | Sum.inl w => Sum.inl w
    | Sum.inr (Sum.inr a) => Sum.inr (Sum.inr a)
    | Sum.inr (Sum.inl e) =>
        if h : e.1 ∈ L then Sum.inr (Sum.inr (st.φ ⟨e.1, st.K_subset (hLK h)⟩))
        else Sum.inr (Sum.inl e)
  -- Graph `G_L` on the image type `{z : W0 // ∃ x, tagL L hLK x = z}` (or quotient of `G3` by
  -- `tagL L hLK`): actually we can just build an explicit `ElemConnReductionSeq st.G3 st.T3 ...`
  -- by induction on `L ⊆ st.K`!
  have hcontract_sub : ∀ L : Finset E, ∀ hLK : L ⊆ st.K,
      ∃ (W : Type (max u v)) (_ : Fintype W) (GL : SimpleGraph W) (TL : Finset W) (ψ : W0 → W),
        ElemConnReductionSeq st.G3 st.T3 GL TL ψ ∧
        (∀ x y : W0, ψ x = ψ y ↔ tagL L hLK x = tagL L hLK y) ∧
        (∀ c₁ c₂ : W, GL.Adj c₁ c₂ ↔
          c₁ ≠ c₂ ∧ ∃ x y : W0, st.G3.Adj x y ∧ ψ x = c₁ ∧ ψ y = c₂) := by
    intro L
    induction L using Finset.induction_on with
    | empty =>
      intro hLK
      refine ⟨W0, inferInstance, st.G3, st.T3, id, ElemConnReductionSeq.refl st.G3 st.T3,
        fun x y ↦ ?_, fun c₁ c₂ ↦ ?_⟩
      · rcases x with w₁ | (e₁ | a₁) <;> rcases y with w₂ | (e₂ | a₂) <;> simp [tagL]
      · exact ⟨fun h ↦ ⟨h.ne, c₁, c₂, h, rfl, rfl⟩, fun ⟨_, x, y, h, hx, hy⟩ ↦ hx ▸ hy ▸ h⟩
    | @insert e L henotL ih =>
      intro hLK
      have hLK' : L ⊆ st.K := (Finset.subset_insert e L).trans hLK
      have heK : e ∈ st.K := hLK (Finset.mem_insert_self e L)
      have heEs : e ∈ H.incEdges s := st.K_subset heK
      have heH : e ∈ H.edges := (MultiHypergraph.mem_incEdges_iff.1 heEs).1
      obtain ⟨W, hFW, GL, TL, ψ, hseq, hker, hadjL⟩ := ih hLK'
      let pe : W0 := Sum.inr (Sum.inl ⟨e, heH⟩)
      let pa : W0 := Sum.inr (Sum.inr (st.φ ⟨e, heEs⟩))
      have hadj_orig : st.G3.Adj pe pa := ⟨heK, heEs, rfl⟩
      have hne_ψ : ψ pe ≠ ψ pa := by
        intro h
        rw [hker] at h
        simp only [tagL, pe, pa, henotL, ↓reduceDIte] at h
        cases Sum.inr.inj h
      have hadj_GL : GL.Adj (ψ pe) (ψ pa) := (hadjL _ _).2 ⟨hne_ψ, pe, pa, hadj_orig, rfl, rfl⟩
      have hpe_notT : ψ pe ∉ TL := by
        intro hm
        obtain ⟨t, htT, htq⟩ := hT_img hseq (ψ pe) hm
        obtain ⟨w, rfl⟩ := (mem_layeredTerminals_iff H s st.S₂ t).1 htT
        have := (hker _ _).1 htq
        simp [tagL, pe, henotL] at this
      have hpa_notT : ψ pa ∉ TL := by
        intro hm
        obtain ⟨t, htT, htq⟩ := hT_img hseq (ψ pa) hm
        obtain ⟨w, rfl⟩ := (mem_layeredTerminals_iff H s st.S₂ t).1 htT
        have := (hker _ _).1 htq
        simp [tagL, pa] at this
      -- Deleting `(ψ pe, ψ pa)` from `GL` cannot preserve connectivity (Lemma 1.2 + minimality!).
      have hnot_del : ¬ ∀ x ∈ TL, ∀ y ∈ TL, x ≠ y →
          elemConn (deleteSingleEdge GL (ψ pe) (ψ pa)) TL x y = elemConn GL TL x y := by
        intro hdel
        have hdel0 := deletions_later_allow_deletions_now hseq hadj_GL hdel
        obtain ⟨u, v, huv, hneq⟩ := st.minimal e heK
        have hpres := hdel0 (Sum.inl u) (inl_mem_layeredTerminals H s st.S₂ u)
          (Sum.inl v) (inl_mem_layeredTerminals H s st.S₂ v)
          (fun h ↦ huv (congrArg Subtype.val (Sum.inl.inj h)))
        rw [st.delete_edge_G3_eq heK] at hpres
        dsimp only [G3, T3] at hpres
        rw [st.preserves u v huv] at hpres
        exact hneq hpres
      have hcon : ∀ x ∈ TL, ∀ y ∈ TL, x ≠ y →
          elemConn (GL.contractEdge s(ψ pe, ψ pa)) (contractTerminals TL (ψ pe) (ψ pa))
            (contractProj s(ψ pe, ψ pa) x) (contractProj s(ψ pe, ψ pa) y) = elemConn GL TL x y :=
        (chekuri_korula_reduction GL TL hadj_GL hpe_notT hpa_notT).resolve_left hnot_del
      let _ : Fintype (Quotient (edgeSetoid s(ψ pe, ψ pa))) :=
        Quotient.fintype (edgeSetoid s(ψ pe, ψ pa))
      refine ⟨Quotient (edgeSetoid s(ψ pe, ψ pa)), inferInstance,
        GL.contractEdge s(ψ pe, ψ pa), contractTerminals TL (ψ pe) (ψ pa),
        contractProj s(ψ pe, ψ pa) ∘ ψ,
        ElemConnReductionSeq.contract hseq hadj_GL hpe_notT hpa_notT hcon, ?_, ?_⟩
      · intro x y
        simp only [Function.comp_apply, contractProj_eq_iff, hker]
        have htag_step : ∀ z : W0,
            tagL (insert e L) hLK z =
              if tagL L hLK' z = pe then pa else tagL L hLK' z := by
          intro z
          rcases z with w | (e' | a')
          · simp [tagL, pe]
          · by_cases he' : e'.1 = e
            · have he'L : e'.1 ∉ L := he' ▸ henotL
              have hsub : e' = ⟨e, heH⟩ := Subtype.ext he'
              subst hsub
              simp [tagL, pe, pa, henotL]
            · by_cases he'L : e'.1 ∈ L
              · simp only [tagL, pe, he'L, Finset.mem_insert_of_mem he'L, ↓reduceDIte]
                exact (ite_eq_right fun h ↦ by cases Sum.inr.inj h).symm
              · have hne_pe : (Sum.inr (Sum.inl e') : W0) ≠ pe :=
                  fun h ↦ he' (congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj h)))
                simp [tagL, pe, he', he'L, hne_pe]
          · simp only [tagL, pe]
            exact (ite_eq_right fun h ↦ by cases Sum.inr.inj h).symm
        rw [htag_step x, htag_step y]
        have hpa_ne_pe : pa ≠ pe := fun h ↦ by cases Sum.inr.inj h
        have htag_pe : tagL L hLK' pe = pe := by simp [tagL, pe, henotL]
        have htag_pa : tagL L hLK' pa = pa := by simp [tagL, pa]
        rw [Sym2.eq_iff, hker x pe, hker y pa, hker x pa, hker y pe, htag_pe, htag_pa]
        constructor
        · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rw [h]
          · rw [h1, h2]; simp [hpa_ne_pe]
          · rw [h1, h2]; simp [hpa_ne_pe]
        · intro heq
          by_cases hx : tagL L hLK' x = pe <;> by_cases hy : tagL L hLK' y = pe
          · exact Or.inl (hx.trans hy.symm)
          · simp only [hx, hy, ↓reduceIte] at heq
            exact Or.inr (Or.inl ⟨hx, heq.symm⟩)
          · simp only [hx, hy, ↓reduceIte] at heq
            exact Or.inr (Or.inr ⟨heq, hy⟩)
          · simp only [hx, hy, ↓reduceIte] at heq
            exact Or.inl heq
      · intro c₁ c₂
        rw [contractEdge_adj_iff]
        constructor
        · rintro ⟨hneq, d₁, d₂, hd, hd₁, hd₂⟩
          obtain ⟨_, x, y, hxy, hx, hy⟩ := (hadjL d₁ d₂).1 hd
          exact ⟨hneq, x, y, hxy, by simp [hx, hd₁], by simp [hy, hd₂]⟩
        · rintro ⟨hneq, x, y, hxy, hx, hy⟩
          have hdne : ψ x ≠ ψ y := fun h ↦
            hneq (hx ▸ hy ▸ congrArg (contractProj s(ψ pe, ψ pa)) h)
          exact ⟨hneq, ψ x, ψ y, (hadjL _ _).2 ⟨hdne, x, y, hxy, rfl, rfl⟩, hx, hy⟩
  -- Apply `hcontract_sub` to `L = st.K` to get `G₄`!
  obtain ⟨W4, hFW4, G4, T4, ψ4, hseq4, hker4, hadj4⟩ := hcontract_sub st.K Finset.Subset.rfl
  -- Step 6: Compare `elemConn G4 T4 (ψ4 (inl u)) (ψ4 (inl v))` with `hyperedgeConn st.Hstar u v`!
  -- Notice `G4` is bipartite between `T4 = {ψ4 (inl w) | w ∈ V₀}` and `W4 \ T4`:
  -- every `z ∈ W4 \ T4` has neighbors in `T4` corresponding either to `Hstar.inc e` (for some
  -- unique `e ∈ Hstar.edges`) or to `∅` (isolated `a ∈ S₂` with `Fa a = ∅`).
  intro u v huv
  have hne_inl : (Sum.inl u : W0) ≠ Sum.inl v := fun h ↦ huv (congrArg Subtype.val (Sum.inl.inj h))
  have hG4_eq_H : elemConn G4 T4 (ψ4 (Sum.inl u)) (ψ4 (Sum.inl v)) = hyperedgeConn H u.1 v.1 := by
    rw [hseq4.preserves_elemConn (inl_mem_layeredTerminals H s st.S₂ u)
      (inl_mem_layeredTerminals H s st.S₂ v) hne_inl]
    exact st.preserves u v huv
  rw [← hG4_eq_H]
  have huV : u.1 ∈ st.Hstar.verts := by rw [st.Hstar_verts]; exact (Finset.mem_erase.1 u.2).2
  have hvV : v.1 ∈ st.Hstar.verts := by rw [st.Hstar_verts]; exact (Finset.mem_erase.1 v.2).2
  have hne4 : ψ4 (Sum.inl u) ≠ ψ4 (Sum.inl v) := fun h ↦
    hne_inl (hseq4.injOn_terminals (inl_mem_layeredTerminals H s st.S₂ u)
      (inl_mem_layeredTerminals H s st.S₂ v) h)
  -- Characterize edges of `G4`: every edge of `G4` joins `ψ4 (inl w)` (`w ∈ V₀`) to `ψ4 (inr _)`,
  -- specifically to the unique `z_e ∈ W4 \ T4` representing `e ∈ Hstar.edges` with `w.1 ∈ inc e`.
  let nodeOfEdge (e : st.Hstar.edges) : W4 :=
    if h : ∃ a : st.S₂, ∃ ha : (st.Fa a).Nonempty, st.rep a ha = e.1 then
      ψ4 (Sum.inr (Sum.inr h.choose))
    else
      ψ4 (Sum.inr (Sum.inl ⟨e.1, by
        rcases st.mem_Hstar_edges_iff.1 e.2 with ⟨heH, _⟩ | ⟨a, ha, heq⟩
        · exact heH
        · exact (MultiHypergraph.mem_incEdges_iff.1
            (st.K_subset (st.mem_Fa_iff.1 (heq ▸ st.rep_mem_Fa ha)).1)).1⟩))
  have hnodeOfEdge_inj : Function.Injective nodeOfEdge := by
    intro e₁ e₂ heq
    apply Subtype.ext
    simp only [nodeOfEdge] at heq
    split_ifs at heq with h1 h2 h2
    · have ha : h1.choose = h2.choose := by
        have := (hker4 _ _).1 heq
        simp only [tagL] at this
        exact Sum.inr.inj (Sum.inr.inj this)
      rw [← h1.choose_spec.choose_spec, ← h2.choose_spec.choose_spec]
      have hrep_eq : ∀ {a b : st.S₂} (ha : (st.Fa a).Nonempty) (hb : (st.Fa b).Nonempty),
          a = b → st.rep a ha = st.rep b hb := by rintro a _ ha hb rfl; rfl
      exact hrep_eq _ _ ha
    · have := (hker4 _ _).1 heq
      have he2notK : e₂.1 ∉ st.K := by
        rcases st.mem_Hstar_edges_iff.1 e₂.2 with ⟨_, hnot⟩ | ⟨a, ha, haeq⟩
        · exact hnot
        · exact False.elim (h2 ⟨a, ha, haeq⟩)
      simp only [tagL, he2notK, ↓reduceDIte] at this
      cases Sum.inr.inj this
    · have := (hker4 _ _).1 heq
      have he1notK : e₁.1 ∉ st.K := by
        rcases st.mem_Hstar_edges_iff.1 e₁.2 with ⟨_, hnot⟩ | ⟨a, ha, haeq⟩
        · exact hnot
        · exact False.elim (h1 ⟨a, ha, haeq⟩)
      simp only [tagL, he1notK, ↓reduceDIte] at this
      cases Sum.inr.inj this
    · have he1notK : e₁.1 ∉ st.K := by
        rcases st.mem_Hstar_edges_iff.1 e₁.2 with ⟨_, hnot⟩ | ⟨a, ha, haeq⟩
        · exact hnot
        · exact False.elim (h1 ⟨a, ha, haeq⟩)
      have he2notK : e₂.1 ∉ st.K := by
        rcases st.mem_Hstar_edges_iff.1 e₂.2 with ⟨_, hnot⟩ | ⟨a, ha, haeq⟩
        · exact hnot
        · exact False.elim (h2 ⟨a, ha, haeq⟩)
      have := (hker4 _ _).1 heq
      simp only [tagL, he1notK, he2notK, ↓reduceDIte] at this
      exact congrArg (Subtype.val : ↥H.edges → E) (Sum.inl.inj (Sum.inr.inj this))
  have hnodeOfEdge_notT : ∀ e : st.Hstar.edges, nodeOfEdge e ∉ T4 := by
    intro e hm
    obtain ⟨t, htT, htq⟩ := hT_img hseq4 _ hm
    obtain ⟨w, rfl⟩ := (mem_layeredTerminals_iff H s st.S₂ t).1 htT
    simp only [nodeOfEdge] at htq
    split_ifs at htq with h1
    · have := (hker4 _ _).1 htq
      dsimp only [tagL] at this
      cases this
    · have := (hker4 _ _).1 htq
      have henotK : e.1 ∉ st.K := by
        rcases st.mem_Hstar_edges_iff.1 e.2 with ⟨_, hnot⟩ | ⟨a, ha, heq⟩
        · exact hnot
        · exact False.elim (h1 ⟨a, ha, heq⟩)
      simp [tagL, henotK] at this
  have hG4_adj_node : ∀ (w : ↥(H.verts.erase s)) (e : st.Hstar.edges),
      G4.Adj (ψ4 (Sum.inl w)) (nodeOfEdge e) ↔ w.1 ∈ st.Hstar.inc e.1 := by
    intro w e
    rw [hadj4]
    have hne : ψ4 (Sum.inl w) ≠ nodeOfEdge e := fun h ↦
      hnodeOfEdge_notT e (h ▸ hseq4.mem_terminals (inl_mem_layeredTerminals H s st.S₂ w))
    rw [and_iff_right hne]
    dsimp only [nodeOfEdge]
    split_ifs with h1
    · let a := h1.choose
      have ha : (st.Fa a).Nonempty := h1.choose_spec.choose
      have hrepa : st.rep a ha = e.1 := h1.choose_spec.choose_spec
      have hinc_e : st.Hstar.inc e.1 = ((st.Fa a).biUnion H.inc).erase s :=
        hrepa ▸ st.Hstar_inc_rep ha
      rw [hinc_e, Finset.mem_erase, Finset.mem_biUnion]
      constructor
      · rintro ⟨x, y, hxy, hx, hy⟩
        have hx' : x = Sum.inl w := by
          have := (hker4 _ _).1 hx
          rcases x with wx | (ex | ax)
          · dsimp only [tagL] at this; exact this
          · by_cases heK : ex.1 ∈ st.K <;> simp [tagL, heK] at this
          · dsimp only [tagL] at this; cases this
        subst hx'
        rcases y with wy | (ey | ay)
        · exact False.elim hxy
        · have hyK : ey.1 ∈ st.K := by
            by_contra hnot
            have := (hker4 _ _).1 hy
            simp only [tagL, hnot, ↓reduceDIte] at this
            cases Sum.inr.inj this
          have hφy : st.φ ⟨ey.1, st.K_subset hyK⟩ = a := by
            have := (hker4 _ _).1 hy
            simp only [tagL, hyK, ↓reduceDIte] at this
            exact Sum.inr.inj (Sum.inr.inj this)
          exact ⟨(Finset.mem_erase.1 w.2).1, ey.1, st.mem_Fa_iff.2 ⟨hyK, st.K_subset hyK, hφy⟩, hxy⟩
        · exact False.elim hxy
      · rintro ⟨_, g, hgFa, hwg⟩
        rcases st.mem_Fa_iff.1 hgFa with ⟨hgK, hgEs, hφg⟩
        have hgH : g ∈ H.edges := (MultiHypergraph.mem_incEdges_iff.1 hgEs).1
        refine ⟨Sum.inl w, Sum.inr (Sum.inl ⟨g, hgH⟩), hwg, rfl, (hker4 _ _).2 ?_⟩
        simp [tagL, hgK, hφg, a]
    · have henotK : e.1 ∉ st.K := by
        rcases st.mem_Hstar_edges_iff.1 e.2 with ⟨_, hnot⟩ | ⟨a, ha, heq⟩
        · exact hnot
        · exact False.elim (h1 ⟨a, ha, heq⟩)
      have heH : e.1 ∈ H.edges := by
        rcases st.mem_Hstar_edges_iff.1 e.2 with ⟨hm, _⟩ | ⟨a, ha, heq⟩
        · exact hm
        · exact False.elim (h1 ⟨a, ha, heq⟩)
      rw [st.Hstar_inc_not_mem_K heH henotK, Finset.mem_erase]
      constructor
      · rintro ⟨x, y, hxy, hx, hy⟩
        have hx' : x = Sum.inl w := by
          have := (hker4 _ _).1 hx
          rcases x with wx | (ex | ax)
          · dsimp only [tagL] at this; exact this
          · by_cases heK : ex.1 ∈ st.K <;> simp [tagL, heK] at this
          · dsimp only [tagL] at this; cases this
        subst hx'
        rcases y with wy | (ey | ay)
        · exact False.elim hxy
        · have hy' : ey = ⟨e.1, heH⟩ := by
            have := (hker4 _ _).1 hy
            by_cases heK : ey.1 ∈ st.K
            · simp only [tagL, heK, henotK, ↓reduceDIte] at this; cases Sum.inr.inj this
            · simp only [tagL, heK, henotK, ↓reduceDIte] at this
              exact Sum.inl.inj (Sum.inr.inj this)
          subst hy'
          exact ⟨(Finset.mem_erase.1 w.2).1, hxy⟩
        · exact False.elim hxy
      · rintro ⟨_, hwe⟩
        exact ⟨Sum.inl w, Sum.inr (Sum.inl ⟨e.1, heH⟩), hwe, rfl, rfl⟩
  -- Moreover, EVERY edge of `G4` joins some `ψ4 (inl w)` to some `nodeOfEdge e`!
  have hG4_edges_bipartite : ∀ {c₁ c₂ : W4}, G4.Adj c₁ c₂ →
      (∃ w : ↥(H.verts.erase s), ∃ e : st.Hstar.edges,
        c₁ = ψ4 (Sum.inl w) ∧ c₂ = nodeOfEdge e ∧ w.1 ∈ st.Hstar.inc e.1) ∨
      (∃ w : ↥(H.verts.erase s), ∃ e : st.Hstar.edges,
        c₁ = nodeOfEdge e ∧ c₂ = ψ4 (Sum.inl w) ∧ w.1 ∈ st.Hstar.inc e.1) := by
    intro c₁ c₂ hadj
    obtain ⟨hne, x, y, hxy, hx, hy⟩ := (hadj4 c₁ c₂).1 hadj
    have hside : ∀ (w : ↥(H.verts.erase s)) (ey : H.edges), w.1 ∈ H.inc ey.1 →
        ∃ e : st.Hstar.edges,
          ψ4 (Sum.inr (Sum.inl ey)) = nodeOfEdge e ∧ w.1 ∈ st.Hstar.inc e.1 := by
      intro w ey hwy
      by_cases heyK : ey.1 ∈ st.K
      · let a := st.φ ⟨ey.1, st.K_subset heyK⟩
        have ha : (st.Fa a).Nonempty := ⟨ey.1, st.mem_Fa_iff.2 ⟨heyK, st.K_subset heyK, rfl⟩⟩
        have hrep_mem : st.rep a ha ∈ st.Hstar.edges :=
          st.mem_Hstar_edges_iff.2 (Or.inr ⟨a, ha, rfl⟩)
        refine ⟨⟨st.rep a ha, hrep_mem⟩, ?_, ?_⟩
        · simp only [nodeOfEdge]
          have hex : ∃ b : st.S₂, ∃ hb : (st.Fa b).Nonempty, st.rep b hb = st.rep a ha :=
            ⟨a, ha, rfl⟩
          have hch : hex.choose = a :=
            st.rep_injective hex.choose_spec.choose ha hex.choose_spec.choose_spec
          simp only [hex, ↓reduceDIte, hch]
          exact (hker4 _ _).2 (by simp [tagL, heyK, a])
        · rw [st.Hstar_inc_rep ha, Finset.mem_erase, Finset.mem_biUnion]
          exact ⟨(Finset.mem_erase.1 w.2).1, ey.1,
            st.mem_Fa_iff.2 ⟨heyK, st.K_subset heyK, rfl⟩, hwy⟩
      · have hey_mem : ey.1 ∈ st.Hstar.edges :=
          st.mem_Hstar_edges_iff.2 (Or.inl ⟨ey.2, heyK⟩)
        refine ⟨⟨ey.1, hey_mem⟩, ?_, ?_⟩
        · simp only [nodeOfEdge]
          have hno : ¬ ∃ b : st.S₂, ∃ hb : (st.Fa b).Nonempty, st.rep b hb = ey.1 := by
            rintro ⟨b, hb, h⟩; exact heyK (st.mem_Fa_iff.1 (h ▸ st.rep_mem_Fa hb)).1
          simp [hno]
        · rw [st.Hstar_inc_not_mem_K ey.2 heyK, Finset.mem_erase]
          exact ⟨(Finset.mem_erase.1 w.2).1, hwy⟩
    rcases x with wx | (ex | ax) <;> rcases y with wy | (ey | ay)
    · exact False.elim hxy
    · obtain ⟨e, heq, hwe⟩ := hside wx ey hxy
      exact Or.inl ⟨wx, e, hx.symm, hy ▸ heq, hwe⟩
    · exact False.elim hxy
    · obtain ⟨e, heq, hwe⟩ := hside wy ex hxy
      exact Or.inr ⟨wy, e, hx ▸ heq, hy.symm, hwe⟩
    · exact False.elim hxy
    · exfalso
      rcases hxy with ⟨hexK, hexEs, rfl⟩
      apply hne
      rw [← hx, ← hy]
      exact (hker4 _ _).2 (by simp [tagL, hexK])
    · exact False.elim hxy
    · exfalso
      rcases hxy with ⟨heyK, heyEs, rfl⟩
      apply hne
      rw [← hx, ← hy]
      exact (hker4 _ _).2 (by simp [tagL, heyK])
    · exact False.elim hxy
  -- Now prove `hyperedgeConn st.Hstar u.1 v.1 = elemConn G4 T4 (ψ4 (inl u)) (ψ4 (inl v))`!
  refine le_antisymm ?_ ?_
  · -- `λ_{H*}(u, v) ≤ κ'_{G₄}(u, v)`: project a minimum element-cut `(X, F)` in `G4` to `Hstar`.
    obtain ⟨X, F, hcut, hcard⟩ := exists_isElemCut_card_eq_elemConn G4 T4 hne4
    let X_v : Finset E :=
      (Finset.univ.filter fun e : st.Hstar.edges ↦ nodeOfEdge e ∈ X).image Subtype.val
    let extractG4 (ed : Sym2 W4) : Option E :=
      if h : ∃ e : st.Hstar.edges, nodeOfEdge e ∈ ed then some h.choose.1 else none
    let X_f : Finset E := F.biUnion fun ed ↦ match extractG4 ed with | some e => {e} | none => ∅
    let X_E : Finset E := X_v ∪ X_f
    have hXv_card : #X_v ≤ #X := by
      have h1 : #(Finset.univ.filter fun e : st.Hstar.edges ↦ nodeOfEdge e ∈ X) ≤ #X :=
        Finset.card_le_card_of_injOn nodeOfEdge (fun e he ↦ (Finset.mem_filter.1 he).2)
          (fun _ _ _ _ h ↦ hnodeOfEdge_inj h)
      exact Finset.card_image_le.trans h1
    have hXf_card : #X_f ≤ #F := by
      calc #X_f ≤ ∑ ed ∈ F, #(match extractG4 ed with | some e => ({e} : Finset E) | none => ∅) :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ed ∈ F, 1 := Finset.sum_le_sum fun ed _ ↦ by cases extractG4 ed <;> simp
        _ = #F := by simp
    have hXE_card : #X_E ≤ #X + #F :=
      (Finset.card_union_le X_v X_f).trans (add_le_add hXv_card hXf_card)
    have hmem_Xf : ∀ (w : ↥(H.verts.erase s)) (e : st.Hstar.edges),
        s(ψ4 (Sum.inl w), nodeOfEdge e) ∈ F → e.1 ∈ X_E := by
      intro w e hed
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.2 ⟨s(ψ4 (Sum.inl w), nodeOfEdge e), hed, ?_⟩
      have hex : ∃ e' : st.Hstar.edges, nodeOfEdge e' ∈ s(ψ4 (Sum.inl w), nodeOfEdge e) :=
        ⟨e, Sym2.mem_mk_right _ _⟩
      have hch : hex.choose = e := by
        have hm := hex.choose_spec
        rw [Sym2.mem_iff] at hm
        rcases hm with h1 | h2
        · exfalso
          exact hnodeOfEdge_notT hex.choose
            (h1.symm ▸ hseq4.mem_terminals (inl_mem_layeredTerminals H s st.S₂ w))
        · exact hnodeOfEdge_inj h2
      simp only [extractG4, hex, ↓reduceDIte, hch, Finset.mem_singleton]
    let H' := st.Hstar.deleteEdges X_E
    have hnot_reach : ¬ H'.VertReachable u.1 v.1 := by
      intro hreach
      have hlift : ∀ {a b : V}, Relation.ReflTransGen H'.Adj a b →
          ∀ (ha : a ∈ H.verts.erase s) (hb : b ∈ H.verts.erase s),
          ∃ p : G4.Walk (ψ4 (Sum.inl ⟨a, ha⟩)) (ψ4 (Sum.inl ⟨b, hb⟩)),
            (∀ x ∈ p.support, x ∉ X) ∧ (∀ ed ∈ p.edges, ed ∉ F) := by
        intro a b hr
        induction hr with
        | refl =>
          intro ha hb
          exact ⟨.nil, by simp [Finset.disjoint_right.1 hcut.1
            (hseq4.mem_terminals (inl_mem_layeredTerminals H s st.S₂ _))], by simp⟩
        | @tail x y _ hadj ih =>
          intro ha hy
          rcases hadj with ⟨e, heH', hxinc, hyinc⟩
          rcases MultiHypergraph.mem_deleteEdges_edges_iff.1 heH' with ⟨heHs, henotXE⟩
          rw [MultiHypergraph.deleteEdges_inc_of_notMem henotXE] at hxinc hyinc
          have hxs : x ≠ s := fun h ↦ by
            have hdeg0 := st.Hstar_degree_s_eq_zero
            rw [MultiHypergraph.degree_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              at hdeg0
            exact hdeg0 e (MultiHypergraph.mem_incEdges_iff.2 ⟨heHs, h ▸ hxinc⟩)
          have hxV : x ∈ H.verts.erase s :=
            Finset.mem_erase.2 ⟨hxs, st.Hstar_verts ▸ st.Hstar.inc_subset_verts heHs hxinc⟩
          obtain ⟨p, hpX, hpF⟩ := ih ha hxV
          let e' : st.Hstar.edges := ⟨e, heHs⟩
          have hadj1 : G4.Adj (ψ4 (Sum.inl ⟨x, hxV⟩)) (nodeOfEdge e') :=
            (hG4_adj_node ⟨x, hxV⟩ e').2 hxinc
          have hadj2 : G4.Adj (nodeOfEdge e') (ψ4 (Sum.inl ⟨y, hy⟩)) :=
            ((hG4_adj_node ⟨y, hy⟩ e').2 hyinc).symm
          have henotX : nodeOfEdge e' ∉ X := fun h ↦
            henotXE (Finset.mem_union_left _
              (Finset.mem_image.2 ⟨e', Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩))
          have hed1 : s(ψ4 (Sum.inl ⟨x, hxV⟩), nodeOfEdge e') ∉ F :=
            fun h ↦ henotXE (hmem_Xf ⟨x, hxV⟩ e' h)
          have hed2 : s(nodeOfEdge e', ψ4 (Sum.inl ⟨y, hy⟩)) ∉ F :=
            fun h ↦ henotXE (hmem_Xf ⟨y, hy⟩ e' (Sym2.eq_swap ▸ h))
          let step : G4.Walk (ψ4 (Sum.inl ⟨x, hxV⟩)) (ψ4 (Sum.inl ⟨y, hy⟩)) :=
            SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 .nil)
          refine ⟨p.append step, fun z hz ↦ ?_, fun ed hed ↦ ?_⟩
          · rw [SimpleGraph.Walk.mem_support_append_iff] at hz
            rcases hz with h1 | h2
            · exact hpX z h1
            · simp only [step, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl | rfl
              · exact Finset.disjoint_right.1 hcut.1
                  (hseq4.mem_terminals (inl_mem_layeredTerminals H s st.S₂ _))
              · exact henotX
              · exact Finset.disjoint_right.1 hcut.1
                  (hseq4.mem_terminals (inl_mem_layeredTerminals H s st.S₂ _))
          · rw [SimpleGraph.Walk.edges_append, List.mem_append] at hed
            rcases hed with h1 | h2
            · exact hpF ed h1
            · simp only [step, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
                List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl
              · exact hed1
              · exact hed2
      obtain ⟨p, hpX, hpF⟩ := hlift hreach.2.2 u.2 v.2
      rcases hcut.2.2 p with ⟨z, hz, hzX⟩ | ⟨ed, hed, hedF⟩
      · exact hpX z hz hzX
      · exact hpF ed hed hedF
    let S := H'.componentOf u.1
    have hSsub : S ⊆ st.Hstar.verts := (H'.componentOf_subset_verts u.1).trans (by simp [H'])
    have huS : u.1 ∈ S := H'.mem_componentOf_self (by simp [H', huV])
    have hvS : v.1 ∉ S := fun h ↦ hnot_reach (MultiHypergraph.mem_componentOf_iff.1 h)
    have hcut_sub : st.Hstar.cutEdges S ⊆ X_E := by
      intro e he
      rcases MultiHypergraph.mem_cutEdges_iff.1 he with ⟨heHs, ⟨a, hae, haS⟩, ⟨b, hbe, hbS⟩⟩
      by_contra henotXE
      have heH' : e ∈ H'.edges := MultiHypergraph.mem_deleteEdges_edges_iff.2 ⟨heHs, henotXE⟩
      have hreach_ab : H'.VertReachable a b :=
        MultiHypergraph.VertReachable.of_mem_inc heH'
          (by rwa [MultiHypergraph.deleteEdges_inc_of_notMem henotXE])
          (by rwa [MultiHypergraph.deleteEdges_inc_of_notMem henotXE])
      exact hbS (MultiHypergraph.mem_componentOf_iff.2
        ((MultiHypergraph.mem_componentOf_iff.1 haS).trans hreach_ab))
    have hle1 := hyperedgeConn_le_cutCard hSsub huS hvS
    have hle2 : st.Hstar.cutCard S ≤ #X_E := Finset.card_le_card hcut_sub
    omega
  · -- `κ'_{G₄}(u, v) ≤ λ_{H*}(u, v)`: any cut `S` of `Hstar` gives a pure non-terminal cut in `G4`.
    obtain ⟨S, _, huS, hvS, hScard⟩ := exists_cutCard_eq_hyperedgeConn st.Hstar huV huv
    let X : Finset W4 :=
      (Finset.univ.filter fun e : st.Hstar.edges ↦ e.1 ∈ st.Hstar.cutEdges S).image nodeOfEdge
    have hcut : IsElemCut G4 T4 (ψ4 (Sum.inl u)) (ψ4 (Sum.inl v)) X ∅ := by
      refine ⟨?_, by simp, fun p ↦ Or.inl ?_⟩
      · rw [Finset.disjoint_left]
        intro z hzX hzT
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hzX
        exact hnodeOfEdge_notT e hzT
      · by_contra hnot
        push Not at hnot
        have hstay : ∀ {x y : W4} (q : G4.Walk x y),
            (∀ z ∈ q.support, z ∉ X) →
            (∀ a : ↥(H.verts.erase s), x = ψ4 (Sum.inl a) → a.1 ∈ S) →
            (∀ e : st.Hstar.edges, x = nodeOfEdge e → ∃ a ∈ st.Hstar.inc e.1, a ∈ S) →
            (∀ b : ↥(H.verts.erase s), y = ψ4 (Sum.inl b) → b.1 ∈ S) := by
          intro x y q
          induction q with
          | nil => intro _ h1 _ b hb; exact h1 b hb
          | cons hadj rest ih =>
            rename_i x₁ x₂ x₃
            intro hqX h1 h2 b hb
            refine ih (fun z hz ↦ hqX z (List.mem_cons_of_mem _ hz)) ?_ ?_ b hb
            · intro a ha
              subst ha
              rcases hG4_edges_bipartite hadj with
                  ⟨w, e, _, heq, _⟩ | ⟨w, e, hx1, heq, hwe⟩
              · exfalso
                exact hnodeOfEdge_notT e
                  (heq ▸ hseq4.mem_terminals (inl_mem_layeredTerminals H s st.S₂ a))
              · have hwa : w = a := Sum.inl.inj (hseq4.injOn_terminals
                  (inl_mem_layeredTerminals H s st.S₂ w) (inl_mem_layeredTerminals H s st.S₂ a)
                  heq.symm)
                subst hwa
                obtain ⟨z, hze, hzS⟩ := h2 e hx1
                by_contra haS
                apply hqX (nodeOfEdge e) (hx1 ▸ List.mem_cons_self)
                exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  MultiHypergraph.mem_cutEdges_iff.2 ⟨e.2, ⟨z, hze, hzS⟩, ⟨w.1, hwe, haS⟩⟩⟩, rfl⟩
            · intro e he
              subst he
              rcases hG4_edges_bipartite hadj with
                  ⟨w, e', hx1, heq, hwe⟩ | ⟨w, e', _, heq, _⟩
              · have hee' : e' = e := hnodeOfEdge_inj heq.symm
                subst hee'
                exact ⟨w.1, hwe, h1 w hx1⟩
              · exfalso
                exact hnodeOfEdge_notT e
                  (heq ▸ hseq4.mem_terminals (inl_mem_layeredTerminals H s st.S₂ w))
        exact hvS (hstay p hnot
          (fun a ha ↦ by
            have hua : u = a := Sum.inl.inj (hseq4.injOn_terminals
              (inl_mem_layeredTerminals H s st.S₂ u) (inl_mem_layeredTerminals H s st.S₂ a) ha)
            exact hua ▸ huS)
          (fun e he ↦ False.elim (hnodeOfEdge_notT e
            (he ▸ hseq4.mem_terminals (inl_mem_layeredTerminals H s st.S₂ u)))) v rfl)
    have hXcard : #X = st.Hstar.cutCard S := by
      rw [st.Hstar.cutCard_def]
      have h1 : #X = #(Finset.univ.filter fun e : st.Hstar.edges ↦ e.1 ∈ st.Hstar.cutEdges S) :=
        Finset.card_image_of_injective _ hnodeOfEdge_inj
      rw [h1]
      refine Finset.card_nbij Subtype.val (fun e he ↦ (Finset.mem_filter.1 he).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
      exact ⟨⟨e, st.Hstar.cutEdges_subset_edges S he⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, rfl⟩
    have hle := elemConn_le_of_isElemCut hcut
    simp only [Finset.card_empty, add_zero, hXcard, hScard] at hle
    exact hle

end SplittingOffStageG3

end Papers.arxiv_2508_18637
