module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Samir Khuller, Emilie Rivkin,
   "Weighted Partition Vertex and Edge Cover", arXiv:2508.13055,
   https://arxiv.org/abs/2508.13055. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13055.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.1–4.2: W-PEC to WBM Reduction (`lem:PEC-WBM`) and Extended-Graph Core

This module proves Lemma `lem:PEC-WBM` (`main.tex:408-411`) of Rajni Dabas, Samir Khuller, and
Emilie Rivkin, *Weighted Partition Vertex and Edge Cover* (`arXiv:2508.13055`), together with the
shared bipartite-extended graph infrastructure (`extendedGraph`, `extendedWeight`,
`IsUpperDegreeSubgraph`, and `extended_weight_eq`) used by both the maximum-weight matching
reduction and the sparse contracted `f`-factor reduction in `EdgeCover.lean`.

## Main definitions

* `Papers.arxiv_2508_13055.wpecToWBM`, `Papers.arxiv_2508_13055.wbmToWPEC`: the exact
  reduction between Weighted Partition Edge Cover (W-PEC) and Weighted Budgeted Matching (WBM) on
  `2n` vertices and at most `m + n` edges.
* `Papers.arxiv_2508_13055.IsUpperDegreeSubgraph`: upper-degree-bounded subgraph (`f`-factor /
  `b`-matching).
* `Papers.arxiv_2508_13055.extendedGraph`, `Papers.arxiv_2508_13055.extendedWeight`,
  `Papers.arxiv_2508_13055.restrictToG`, `Papers.arxiv_2508_13055.matchedOriginal`.

## Main results

* `Papers.arxiv_2508_13055.wpecToWBM_card_edges_le`: edge bound `|E(G')| ≤ m + n`.
* `Papers.arxiv_2508_13055.lemma_PEC_WBM`: Lemma `lem:PEC-WBM` (`main.tex:408-411`).
* `Papers.arxiv_2508_13055.extended_weight_eq`: master weight identity
  `∑_{e ∈ F} c_H(e) = |matchedOriginal F| · M - ∑_{e ∈ F ∩ E(G)} c(e)` (`main.tex:531, 537`).
-/

public section

namespace Papers.arxiv_2508_13055

/-! ### 1. Reduction from W-PEC to Weighted Budgeted Matching (`lem:PEC-WBM`, `main.tex:408-411`) -/

section PECToWBM

variable {V : Type*} {ω : ℕ} [Fintype V]

/-- The finite set of edges of `inst.G` incident to vertex `v`. -/
noncomputable def incidentEdges (inst : WPECInstance V ω) (v : V) : Finset (Sym2 V) := by
  classical
  exact inst.G.edgeFinset.filter (fun e ↦ v ∈ e)

/-- Membership characterization for `incidentEdges`. -/
theorem mem_incidentEdges (inst : WPECInstance V ω) {v : V} {e : Sym2 V} :
    e ∈ incidentEdges inst v ↔ e ∈ inst.G.edgeSet ∧ v ∈ e := by
  classical
  simp [incidentEdges, SimpleGraph.mem_edgeFinset]

/-- Minimum weight among edges of `inst.G` incident to a non-isolated vertex `v`. -/
noncomputable def minIncidentWeight (inst : WPECInstance V ω) (v : V)
    (hv : (incidentEdges inst v).Nonempty) : ℝ :=
  (incidentEdges inst v).inf' hv inst.c

/-- A minimum-weight edge of `inst.G` incident to a non-isolated vertex `v`. -/
noncomputable def minIncidentEdge (inst : WPECInstance V ω) (v : V)
    (hv : (incidentEdges inst v).Nonempty) : Sym2 V :=
  ((incidentEdges inst v).exists_min_image inst.c hv).choose

/-- `minIncidentEdge` is an edge of `inst.G` incident to `v`. -/
theorem minIncidentEdge_mem (inst : WPECInstance V ω) {v : V}
    (hv : (incidentEdges inst v).Nonempty) :
    minIncidentEdge inst v hv ∈ inst.G.edgeSet ∧ v ∈ minIncidentEdge inst v hv :=
  (mem_incidentEdges inst).1 ((incidentEdges inst v).exists_min_image inst.c hv).choose_spec.1

/-- `minIncidentWeight` lower-bounds every edge incident to `v`. -/
theorem minIncidentWeight_le (inst : WPECInstance V ω) {v : V}
    (hv : (incidentEdges inst v).Nonempty) {e : Sym2 V} (heG : e ∈ inst.G.edgeSet) (hve : v ∈ e) :
    minIncidentWeight inst v hv ≤ inst.c e :=
  Finset.inf'_le inst.c ((mem_incidentEdges inst).2 ⟨heG, hve⟩)

/-- `minIncidentEdge` attains `minIncidentWeight`. -/
theorem minIncidentEdge_weight (inst : WPECInstance V ω) {v : V}
    (hv : (incidentEdges inst v).Nonempty) :
    inst.c (minIncidentEdge inst v hv) = minIncidentWeight inst v hv := by
  have hspec := ((incidentEdges inst v).exists_min_image inst.c hv).choose_spec
  apply le_antisymm
  · exact (Finset.le_inf'_iff hv inst.c).2 fun e he ↦ hspec.2 e he
  · exact Finset.inf'_le inst.c hspec.1

/-- `minIncidentWeight` is nonnegative. -/
theorem minIncidentWeight_nonneg (inst : WPECInstance V ω) {v : V}
    (hv : (incidentEdges inst v).Nonempty) :
    0 ≤ minIncidentWeight inst v hv :=
  (Finset.le_inf'_iff hv inst.c).2 fun e _ ↦ inst.c_nonneg e

/-- Underlying graph of the W-PEC to WBM reduction (`main.tex:408-411`): a copy of `G` on
`Sum.inl V` plus an auxiliary copy `Sum.inr V`, with an edge `{inl v, inr v}` whenever `v` is
non-isolated in `G`. -/
def wpecToWBMGraph (inst : WPECInstance V ω) : SimpleGraph (V ⊕ V) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => inst.G.Adj u v
    | Sum.inl v, Sum.inr w => v = w ∧ (incidentEdges inst v).Nonempty
    | Sum.inr w, Sum.inl v => v = w ∧ (incidentEdges inst v).Nonempty
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact SimpleGraph.Adj.symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x
    · exact inst.G.loopless.irrefl _ h
    · exact h⟩

private noncomputable def wpecToWBMWeightPair (inst : WPECInstance V ω) (x y : V ⊕ V) : ℝ := by
  classical
  exact match x, y with
  | Sum.inl u, Sum.inl v => inst.c s(u, v)
  | Sum.inl v, Sum.inr _ =>
    if hv : (incidentEdges inst v).Nonempty then minIncidentWeight inst v hv else 0
  | Sum.inr _, Sum.inl v =>
    if hv : (incidentEdges inst v).Nonempty then minIncidentWeight inst v hv else 0
  | Sum.inr _, Sum.inr _ => 0

private theorem wpecToWBMWeightPair_symm (inst : WPECInstance V ω) (x y : V ⊕ V) :
    wpecToWBMWeightPair inst x y = wpecToWBMWeightPair inst y x := by
  cases x <;> cases y <;> simp [wpecToWBMWeightPair, Sym2.eq_swap]

/-- The reduced **Weighted Budgeted Matching** instance `wpecToWBM inst` on `V ⊕ V` (`2n`
vertices, `≤ m + n` edges) with `ω + 1` groups (the auxiliary copy gets requirement `0`). -/
noncomputable def wpecToWBM (inst : WPECInstance V ω) : WBMInstance (V ⊕ V) (ω + 1) where
  G := wpecToWBMGraph inst
  c := Sym2.lift ⟨wpecToWBMWeightPair inst, wpecToWBMWeightPair_symm inst⟩
  c_nonneg := fun e ↦ by
    classical
    induction e using Sym2.inductionOn with
    | hf x y =>
      simp only [Sym2.lift_mk]
      cases x <;> cases y
      · exact inst.c_nonneg _
      · dsimp only [wpecToWBMWeightPair]
        split_ifs with hv
        · exact minIncidentWeight_nonneg inst hv
        · exact le_rfl
      · dsimp only [wpecToWBMWeightPair]
        split_ifs with hv
        · exact minIncidentWeight_nonneg inst hv
        · exact le_rfl
      · exact le_rfl
  group := fun x ↦
    match x with
    | Sum.inl v => (inst.group v).castSucc
    | Sum.inr _ => Fin.last ω
  r := Fin.snoc inst.r 0

/-- Edge count of `wpecToWBM inst`: at most `m + n` (`main.tex:409`). -/
theorem wpecToWBM_card_edges_le (inst : WPECInstance V ω)
    [DecidableRel (wpecToWBM inst).G.Adj] [DecidableRel inst.G.Adj] :
    (wpecToWBM inst).G.edgeFinset.card ≤ inst.G.edgeFinset.card + Fintype.card V := by
  classical
  have hsub : (wpecToWBM inst).G.edgeFinset ⊆
      inst.G.edgeFinset.image (Sym2.map Sum.inl) ∪
        Finset.univ.image (fun v : V ↦ s(Sum.inl v, Sum.inr v)) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.inductionOn with
    | hf x y =>
      have hadj : (wpecToWBMGraph inst).Adj x y := (wpecToWBMGraph inst).mem_edgeSet.1 he
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨s(u, v), ?_, rfl⟩)
          exact SimpleGraph.mem_edgeFinset.2 hadj
        | inr w =>
          obtain ⟨rfl, _⟩ := hadj
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
      | inr w =>
        cases y with
        | inl v =>
          obtain ⟨rfl, _⟩ := hadj
          refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨v, Finset.mem_univ v, ?_⟩)
          exact Sym2.eq_swap
        | inr _ => exact hadj.elim
  calc
    (wpecToWBM inst).G.edgeFinset.card
      ≤ (inst.G.edgeFinset.image (Sym2.map Sum.inl) ∪
          Finset.univ.image (fun v : V ↦ s(Sum.inl v, Sum.inr v))).card :=
        Finset.card_le_card hsub
    _ ≤ (inst.G.edgeFinset.image (Sym2.map Sum.inl)).card +
          (Finset.univ.image (fun v : V ↦ s(Sum.inl v, Sum.inr v))).card :=
        Finset.card_union_le _ _
    _ ≤ inst.G.edgeFinset.card + Fintype.card V :=
        Nat.add_le_add Finset.card_image_le (Finset.card_image_le.trans (by simp))

/-- Star-decomposition forward transformation: every edge subset `F ⊆ E(G)` yields a matching
`M'` in `wpecToWBM inst` matching the exact same vertices of `V` with weight at most `c(F)`. -/
theorem exists_wbm_of_edgeSet (inst : WPECInstance V ω) {F : Finset (Sym2 V)}
    (hFG : ∀ e ∈ F, e ∈ inst.G.edgeSet) :
    ∃ M' : Finset (Sym2 (V ⊕ V)),
      IsMatchingEdgeSet (wpecToWBM inst).G M' ∧
      (∀ v : V, Sum.inl v ∈ coveredVertices M' ↔ v ∈ coveredVertices F) ∧
      (wpecToWBM inst).edgeWeight M' ≤ inst.edgeWeight F := by
  classical
  have hinr_to_inl : ∀ {M : Finset (Sym2 (V ⊕ V))},
      (∀ e ∈ M, e ∈ (wpecToWBMGraph inst).edgeSet) →
      ∀ v : V, Sum.inr v ∈ coveredVertices M → Sum.inl v ∈ coveredVertices M := by
    intro M hM v hv
    obtain ⟨e, heM, hve⟩ := mem_coveredVertices.1 hv
    have heG := hM e heM
    induction e using Sym2.inductionOn with
    | hf x y =>
      have hadj : (wpecToWBMGraph inst).Adj x y := (wpecToWBMGraph inst).mem_edgeSet.1 heG
      rcases Sym2.mem_iff.1 hve with h1 | h2
      · subst h1
        cases y with
        | inl u =>
          obtain ⟨rfl, _⟩ := hadj
          exact mem_coveredVertices.2 ⟨s(Sum.inr u, Sum.inl u), heM, Sym2.mem_mk_right _ _⟩
        | inr _ => exact hadj.elim
      · subst h2
        cases x with
        | inl u =>
          obtain ⟨rfl, _⟩ := hadj
          exact mem_coveredVertices.2 ⟨s(Sum.inl u, Sum.inr u), heM, Sym2.mem_mk_left _ _⟩
        | inr _ => exact hadj.elim
  have hind : ∀ k : ℕ, ∀ F : Finset (Sym2 V), F.card = k →
      (∀ e ∈ F, e ∈ inst.G.edgeSet) →
      ∃ M' : Finset (Sym2 (V ⊕ V)),
        IsMatchingEdgeSet (wpecToWBM inst).G M' ∧
        (∀ v : V, Sum.inl v ∈ coveredVertices M' ↔ v ∈ coveredVertices F) ∧
        (wpecToWBM inst).edgeWeight M' ≤ inst.edgeWeight F := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro F hFcard hFG
      by_cases hFempty : F = ∅
      · subst hFempty
        refine ⟨∅, isMatchingEdgeSet_empty _, fun v ↦ by simp, by
          simp [WBMInstance.edgeWeight_eq_sum, WPECInstance.edgeWeight_eq_sum]⟩
      · by_cases hred : ∃ e ∈ F, coveredVertices (F.erase e) = coveredVertices F
        · obtain ⟨e, heF, hcovEq⟩ := hred
          have hcardLt : (F.erase e).card < k := by
            rw [← hFcard]
            exact Finset.card_erase_lt_of_mem heF
          obtain ⟨M', hMmatch, hMcov, hMwt⟩ :=
            ih (F.erase e).card hcardLt (F.erase e) rfl
              (fun e' he' ↦ hFG e' (Finset.mem_of_mem_erase he'))
          refine ⟨M', hMmatch, fun v ↦ by rw [hMcov v, hcovEq],
            hMwt.trans (inst.edgeWeight_mono (Finset.erase_subset e F))⟩
        · push Not at hred
          obtain ⟨e0, he0F⟩ := Finset.nonempty_iff_ne_empty.2 hFempty
          have hex_uniq : ∀ e ∈ F, ∃ w ∈ e, ∀ e' ∈ F, w ∈ e' → e' = e := by
            intro e he
            have hne := hred e he
            have hssub : coveredVertices (F.erase e) ⊂ coveredVertices F :=
              Finset.ssubset_iff_subset_ne.2
                ⟨coveredVertices_mono (Finset.erase_subset e F), hne⟩
            obtain ⟨w, hwF, hwNot⟩ := Finset.exists_of_ssubset hssub
            obtain ⟨e', he'F, hwe'⟩ := mem_coveredVertices.1 hwF
            have he'eq : e' = e := by
              by_contra hneq
              exact hwNot (mem_coveredVertices.2 ⟨e', Finset.mem_erase.2 ⟨hneq, he'F⟩, hwe'⟩)
            subst he'eq
            refine ⟨w, hwe', fun e'' he'' hwe'' ↦ ?_⟩
            by_contra hneq
            exact hwNot (mem_coveredVertices.2 ⟨e'', Finset.mem_erase.2 ⟨hneq, he''⟩, hwe''⟩)
          obtain ⟨leaf0, hleaf0_e0, hleaf0_uniq⟩ := hex_uniq e0 he0F
          have hex_center : ∃ center : V, center ≠ leaf0 ∧ e0 = s(center, leaf0) := by
            have he0G := hFG e0 he0F
            induction e0 using Sym2.inductionOn with
            | hf a b =>
              have hab : a ≠ b := inst.G.ne_of_adj (inst.G.mem_edgeSet.1 he0G)
              rcases Sym2.mem_iff.1 hleaf0_e0 with h1 | h2
              · subst h1; exact ⟨b, hab.symm, Sym2.eq_swap⟩
              · subst h2; exact ⟨a, hab, rfl⟩
          obtain ⟨center, hcl_ne, he0_eq⟩ := hex_center
          let star : Finset (Sym2 V) := F.filter (fun e ↦ center ∈ e)
          let Frest : Finset (Sym2 V) := F \ star
          have he0_star : e0 ∈ star :=
            Finset.mem_filter.2 ⟨he0F, he0_eq ▸ Sym2.mem_mk_left center leaf0⟩
          have hstar_sub : star ⊆ F := Finset.filter_subset _ _
          have hrest_lt : Frest.card < k := by
            rw [← hFcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset, fun h ↦ ?_⟩
            have : e0 ∈ Frest := h ▸ he0F
            exact (Finset.mem_sdiff.1 this).2 he0_star
          let leaves : Finset V := (coveredVertices star).erase center
          have hleaf0_mem : leaf0 ∈ leaves :=
            Finset.mem_erase.2 ⟨hcl_ne.symm, mem_coveredVertices.2 ⟨e0, he0_star, hleaf0_e0⟩⟩
          have hstar_leaf_uniq : ∀ w ∈ leaves,
              s(center, w) ∈ star ∧ ∀ e ∈ F, w ∈ e → e = s(center, w) := by
            intro w hw
            have hwne : w ≠ center := (Finset.mem_erase.1 hw).1
            obtain ⟨e, hestar, hwe⟩ := mem_coveredVertices.1 (Finset.mem_erase.1 hw).2
            have heF : e ∈ F := (Finset.mem_filter.1 hestar).1
            have hce : center ∈ e := (Finset.mem_filter.1 hestar).2
            have he_eq : e = s(center, w) := by
              induction e using Sym2.inductionOn with
              | hf a b =>
                rcases Sym2.mem_iff.1 hce with rfl | rfl <;>
                  rcases Sym2.mem_iff.1 hwe with rfl | rfl
                · exact (hwne rfl).elim
                · rfl
                · exact Sym2.eq_swap
                · exact (hwne rfl).elim
            subst he_eq
            refine ⟨hestar, fun e' he'F hwe' ↦ ?_⟩
            by_cases h_is_e0 : s(center, w) = e0
            · rw [h_is_e0] at hwe ⊢
              have hw_eq : w = leaf0 := by
                rw [he0_eq] at h_is_e0
                rcases Sym2.eq_iff.1 h_is_e0 with ⟨_, h⟩ | ⟨_, h⟩
                · exact h
                · exact (hwne h).elim
              subst hw_eq
              exact hleaf0_uniq e' he'F hwe'
            · obtain ⟨u, hu_mem, hu_uniq⟩ := hex_uniq s(center, w) heF
              rcases Sym2.mem_iff.1 hu_mem with hu_c | hu_w
              · rw [hu_c] at hu_uniq
                have he0_eq' := hu_uniq e0 he0F (he0_eq ▸ Sym2.mem_mk_left center leaf0)
                exact (h_is_e0 he0_eq'.symm).elim
              · rw [hu_w] at hu_uniq
                exact hu_uniq e' he'F hwe'
          obtain ⟨Mrest, hMrest_match, hMrest_cov, hMrest_wt⟩ :=
            ih Frest.card hrest_lt Frest rfl (fun e he ↦ hFG e (Finset.mem_sdiff.1 he).1)
          obtain ⟨hMrest_edges, hMrest_pair⟩ := (isMatchingEdgeSet_iff _ _).1 hMrest_match
          let Mstar : Finset (Sym2 (V ⊕ V)) :=
            insert s(Sum.inl center, Sum.inl leaf0)
              ((leaves.erase leaf0).image (fun w ↦ s(Sum.inl w, Sum.inr w)))
          have hstar_disj_rest : Disjoint (coveredVertices star) (coveredVertices Frest) := by
            rw [Finset.disjoint_left]
            intro x hxstar hxrest
            obtain ⟨e, heRest, hxe⟩ := mem_coveredVertices.1 hxrest
            have heF : e ∈ F := (Finset.mem_sdiff.1 heRest).1
            have heNotStar : e ∉ star := (Finset.mem_sdiff.1 heRest).2
            by_cases hxc : x = center
            · subst hxc
              exact heNotStar (Finset.mem_filter.2 ⟨heF, hxe⟩)
            · have hxleaf : x ∈ leaves := Finset.mem_erase.2 ⟨hxc, hxstar⟩
              obtain ⟨hxstar', hxuniq⟩ := hstar_leaf_uniq x hxleaf
              exact heNotStar ((hxuniq e heF hxe) ▸ hxstar')
          have hcov_star_eq : coveredVertices star = insert center leaves := by
            ext x
            by_cases hxc : x = center
            · subst hxc
              simp only [Finset.mem_insert, true_or, iff_true]
              exact mem_coveredVertices.2 ⟨e0, he0_star, he0_eq ▸ Sym2.mem_mk_left _ _⟩
            · simp [leaves, hxc]
          have hMstar_edges : ∀ e ∈ Mstar, e ∈ (wpecToWBMGraph inst).edgeSet := by
            intro e he
            rcases Finset.mem_insert.1 he with rfl | haux
            · exact (wpecToWBMGraph inst).mem_edgeSet.2
                (inst.G.mem_edgeSet.1 (he0_eq ▸ hFG e0 he0F))
            · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 haux
              have hwleaf : w ∈ leaves := Finset.mem_of_mem_erase hw
              obtain ⟨hsw, _⟩ := hstar_leaf_uniq w hwleaf
              have hswG : s(center, w) ∈ inst.G.edgeSet := hFG _ (hstar_sub hsw)
              have hne_inc : (incidentEdges inst w).Nonempty :=
                ⟨s(center, w), (mem_incidentEdges inst).2 ⟨hswG, Sym2.mem_mk_right _ _⟩⟩
              exact (wpecToWBMGraph inst).mem_edgeSet.2 ⟨rfl, hne_inc⟩
          have hMstar_pair : (Mstar : Set (Sym2 (V ⊕ V))).Pairwise
              (fun e1 e2 ↦ ∀ x : V ⊕ V, x ∈ e1 → x ∉ e2) := by
            intro e1 he1 e2 he2 hne x hx1 hx2
            rcases Finset.mem_insert.1 he1 with rfl | h1 <;>
              rcases Finset.mem_insert.1 he2 with rfl | h2
            · exact hne rfl
            · obtain ⟨w2, hw2, rfl⟩ := Finset.mem_image.1 h2
              have hw2ne_c : w2 ≠ center := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hw2)).1
              have hw2ne_l : w2 ≠ leaf0 := (Finset.mem_erase.1 hw2).1
              rcases Sym2.mem_iff.1 hx1 with rfl | rfl <;>
                rcases Sym2.mem_iff.1 hx2 with h | h <;>
                simp only [Sum.inl.injEq, reduceCtorEq] at h
              · exact hw2ne_c h.symm
              · exact hw2ne_l h.symm
            · obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.1 h1
              have hw1ne_c : w1 ≠ center := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hw1)).1
              have hw1ne_l : w1 ≠ leaf0 := (Finset.mem_erase.1 hw1).1
              rcases Sym2.mem_iff.1 hx2 with rfl | rfl <;>
                rcases Sym2.mem_iff.1 hx1 with h | h <;>
                simp only [Sum.inl.injEq, reduceCtorEq] at h
              · exact hw1ne_c h.symm
              · exact hw1ne_l h.symm
            · obtain ⟨w1, _, rfl⟩ := Finset.mem_image.1 h1
              obtain ⟨w2, _, rfl⟩ := Finset.mem_image.1 h2
              rcases Sym2.mem_iff.1 hx1 with rfl | rfl <;>
                rcases Sym2.mem_iff.1 hx2 with h | h <;>
                simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
              · subst h; exact hne rfl
              · subst h; exact hne rfl
          have hMstar_cov_inl : ∀ v : V,
              Sum.inl v ∈ coveredVertices Mstar ↔ v ∈ coveredVertices star := by
            intro v
            rw [hcov_star_eq, mem_coveredVertices]
            constructor
            · rintro ⟨e, heM, hve⟩
              rcases Finset.mem_insert.1 heM with rfl | haux
              · rcases Sym2.mem_iff.1 hve with h | h <;>
                  simp only [Sum.inl.injEq] at h
                · subst h; exact Finset.mem_insert_self _ _
                · subst h; exact Finset.mem_insert_of_mem hleaf0_mem
              · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 haux
                rcases Sym2.mem_iff.1 hve with h | h <;>
                  simp only [Sum.inl.injEq, reduceCtorEq] at h
                subst h
                exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hw)
            · intro hv
              rcases Finset.mem_insert.1 hv with hvc | hvleaf
              · rw [hvc]
                exact ⟨s(Sum.inl center, Sum.inl leaf0), Finset.mem_insert_self _ _,
                  Sym2.mem_mk_left _ _⟩
              · by_cases hvl : v = leaf0
                · rw [hvl]
                  exact ⟨s(Sum.inl center, Sum.inl leaf0), Finset.mem_insert_self _ _,
                    Sym2.mem_mk_right _ _⟩
                · exact ⟨s(Sum.inl v, Sum.inr v),
                    Finset.mem_insert_of_mem
                      (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hvl, hvleaf⟩)),
                    Sym2.mem_mk_left _ _⟩
          have hMunion_match : IsMatchingEdgeSet (wpecToWBM inst).G (Mstar ∪ Mrest) := by
            rw [isMatchingEdgeSet_iff]
            refine ⟨fun e he ↦ ?_, ?_⟩
            · rcases Finset.mem_union.1 he with h | h
              · exact hMstar_edges e h
              · exact hMrest_edges e h
            · intro e1 he1 e2 he2 hne x hx1 hx2
              have hdisj_x : ¬ (x ∈ coveredVertices Mstar ∧ x ∈ coveredVertices Mrest) := by
                rintro ⟨hxM1, hxM2⟩
                cases x with
                | inl v =>
                  exact Finset.disjoint_left.1 hstar_disj_rest
                    ((hMstar_cov_inl v).1 hxM1) ((hMrest_cov v).1 hxM2)
                | inr v =>
                  exact Finset.disjoint_left.1 hstar_disj_rest
                    ((hMstar_cov_inl v).1 (hinr_to_inl hMstar_edges v hxM1))
                    ((hMrest_cov v).1 (hinr_to_inl hMrest_edges v hxM2))
              rcases Finset.mem_union.1 he1 with h1 | h1 <;>
                rcases Finset.mem_union.1 he2 with h2 | h2
              · exact hMstar_pair h1 h2 hne x hx1 hx2
              · exact hdisj_x ⟨mem_coveredVertices.2 ⟨e1, h1, hx1⟩,
                  mem_coveredVertices.2 ⟨e2, h2, hx2⟩⟩
              · exact hdisj_x ⟨mem_coveredVertices.2 ⟨e2, h2, hx2⟩,
                  mem_coveredVertices.2 ⟨e1, h1, hx1⟩⟩
              · exact hMrest_pair h1 h2 hne x hx1 hx2
          have hMunion_cov : ∀ v : V, Sum.inl v ∈ coveredVertices (Mstar ∪ Mrest) ↔
              v ∈ coveredVertices F := by
            intro v
            have hFsplit : F = star ∪ Frest := (Finset.union_sdiff_of_subset hstar_sub).symm
            rw [coveredVertices_union, Finset.mem_union, hMstar_cov_inl v, hMrest_cov v, hFsplit,
              coveredVertices_union, Finset.mem_union]
          have hMstar_wt : (wpecToWBM inst).edgeWeight Mstar ≤ inst.edgeWeight star := by
            rw [WBMInstance.edgeWeight_eq_sum, WPECInstance.edgeWeight_eq_sum]
            have hnotmem : s(Sum.inl center, Sum.inl leaf0) ∉
                (leaves.erase leaf0).image (fun w ↦ s(Sum.inl w, Sum.inr w)) := by
              intro h
              obtain ⟨w, _, heq⟩ := Finset.mem_image.1 h
              rcases Sym2.eq_iff.1 heq with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact Sum.inl_ne_inr h2.symm
              · exact Sum.inl_ne_inr h2.symm
            rw [Finset.sum_insert hnotmem]
            have hinj_aux : Set.InjOn (fun w : V ↦ s(Sum.inl w, Sum.inr w))
                (leaves.erase leaf0 : Set V) := by
              intro a _ b _ heq
              rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact Sum.inl_injective h1
              · exact (Sum.inl_ne_inr h1).elim
            rw [Finset.sum_image (fun a ha b hb h ↦ hinj_aux ha hb h)]
            have hstar_eq_img : star = leaves.image (fun w ↦ s(center, w)) := by
              ext e
              constructor
              · intro he
                have hce : center ∈ e := (Finset.mem_filter.1 he).2
                have heG : e ∈ inst.G.edgeSet := hFG e (hstar_sub he)
                induction e using Sym2.inductionOn with
                | hf a b =>
                  have hab : a ≠ b := inst.G.ne_of_adj (inst.G.mem_edgeSet.1 heG)
                  rcases Sym2.mem_iff.1 hce with hca | hcb
                  · rw [hca]
                    exact Finset.mem_image.2 ⟨b,
                      Finset.mem_erase.2 ⟨hca ▸ hab.symm,
                        mem_coveredVertices.2 ⟨s(a, b), he, Sym2.mem_mk_right _ _⟩⟩,
                      rfl⟩
                  · rw [hcb]
                    exact Finset.mem_image.2 ⟨a,
                      Finset.mem_erase.2 ⟨hcb ▸ hab,
                        mem_coveredVertices.2 ⟨s(a, b), he, Sym2.mem_mk_left _ _⟩⟩,
                      Sym2.eq_swap⟩
              · intro he
                obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 he
                exact (hstar_leaf_uniq w hw).1
            have hinj_star : Set.InjOn (fun w : V ↦ s(center, w)) (leaves : Set V) := by
              intro a ha b hb heq
              have hane : a ≠ center := (Finset.mem_erase.1 ha).1
              rcases Sym2.eq_iff.1 heq with ⟨_, h⟩ | ⟨_, h⟩
              · exact h
              · exact (hane h).elim
            rw [hstar_eq_img, Finset.sum_image (fun a ha b hb h ↦ hinj_star ha hb h),
              ← Finset.add_sum_erase leaves (fun w ↦ inst.c s(center, w)) hleaf0_mem]
            have hfirst : (wpecToWBM inst).c s(Sum.inl center, Sum.inl leaf0) =
                inst.c s(center, leaf0) := by
              simp [wpecToWBM, wpecToWBMWeightPair]
            rw [hfirst]
            gcongr with w hw
            have hwleaf : w ∈ leaves := Finset.mem_of_mem_erase hw
            have hswG : s(center, w) ∈ inst.G.edgeSet :=
              hFG _ (hstar_sub (hstar_leaf_uniq w hwleaf).1)
            have hne_inc : (incidentEdges inst w).Nonempty :=
              ⟨s(center, w), (mem_incidentEdges inst).2 ⟨hswG, Sym2.mem_mk_right _ _⟩⟩
            simp only [wpecToWBM, Sym2.lift_mk, wpecToWBMWeightPair, hne_inc, ↓reduceDIte]
            exact minIncidentWeight_le inst hne_inc hswG (Sym2.mem_mk_right _ _)
          have htot_wt : (wpecToWBM inst).edgeWeight (Mstar ∪ Mrest) ≤ inst.edgeWeight F := by
            have h1 : (wpecToWBM inst).edgeWeight (Mstar ∪ Mrest) ≤
                (wpecToWBM inst).edgeWeight Mstar + (wpecToWBM inst).edgeWeight Mrest := by
              rw [WBMInstance.edgeWeight_eq_sum, WBMInstance.edgeWeight_eq_sum,
                WBMInstance.edgeWeight_eq_sum]
              have hadd := Finset.sum_union_inter (s₁ := Mstar) (s₂ := Mrest)
                (f := (wpecToWBM inst).c)
              have hinter : 0 ≤ ∑ e ∈ Mstar ∩ Mrest, (wpecToWBM inst).c e :=
                Finset.sum_nonneg fun e _ ↦ (wpecToWBM inst).c_nonneg e
              linarith
            have h2 : inst.edgeWeight star + inst.edgeWeight Frest = inst.edgeWeight F := by
              rw [WPECInstance.edgeWeight_eq_sum, WPECInstance.edgeWeight_eq_sum,
                WPECInstance.edgeWeight_eq_sum, add_comm]
              exact Finset.sum_sdiff hstar_sub
            linarith
          exact ⟨Mstar ∪ Mrest, hMunion_match, hMunion_cov, htot_wt⟩
  exact hind F.card F rfl hFG

private noncomputable def mapWBMEdgePair (inst : WPECInstance V ω) (x y : V ⊕ V) : Sym2 V := by
  classical
  exact match x, y with
  | Sum.inl u, Sum.inl v => s(u, v)
  | Sum.inl v, Sum.inr _ =>
    if hv : (incidentEdges inst v).Nonempty then minIncidentEdge inst v hv else s(v, v)
  | Sum.inr _, Sum.inl v =>
    if hv : (incidentEdges inst v).Nonempty then minIncidentEdge inst v hv else s(v, v)
  | Sum.inr u, Sum.inr v => s(u, v)

private theorem mapWBMEdgePair_symm (inst : WPECInstance V ω) (x y : V ⊕ V) :
    mapWBMEdgePair inst x y = mapWBMEdgePair inst y x := by
  cases x <;> cases y <;> simp [mapWBMEdgePair, Sym2.eq_swap]

/-- Backward transformation mapping a budgeted matching `M'` of `wpecToWBM inst` to an edge cover
of `inst` (`main.tex:411`): keep original edges and replace each auxiliary edge `{inl v, inr v}`
by a minimum-weight incident edge of `v`. -/
noncomputable def wbmToWPEC (inst : WPECInstance V ω) (M' : Finset (Sym2 (V ⊕ V))) :
    Finset (Sym2 V) := by
  classical
  exact M'.image (Sym2.lift ⟨mapWBMEdgePair inst, mapWBMEdgePair_symm inst⟩)

/-- Backward correctness: `wbmToWPEC` preserves feasibility and does not increase total weight. -/
theorem wbmToWPEC_feasible_and_weight_le (inst : WPECInstance V ω)
    {M' : Finset (Sym2 (V ⊕ V))} (hM' : (wpecToWBM inst).IsFeasibleWBM M') :
    inst.IsFeasibleEdgeCover (wbmToWPEC inst M') ∧
      inst.edgeWeight (wbmToWPEC inst M') ≤ (wpecToWBM inst).edgeWeight M' := by
  classical
  let f : Sym2 (V ⊕ V) → Sym2 V := Sym2.lift ⟨mapWBMEdgePair inst, mapWBMEdgePair_symm inst⟩
  obtain ⟨hmatch, hgroups⟩ := (WBMInstance.isFeasibleWBM_iff _ _).1 hM'
  obtain ⟨hmatch_edges, _⟩ := (isMatchingEdgeSet_iff _ _).1 hmatch
  have hf_edge : ∀ e' ∈ M', f e' ∈ inst.G.edgeSet := by
    intro e' he'
    have he'G := hmatch_edges e' he'
    induction e' using Sym2.inductionOn with
    | hf x y =>
      have hadj : (wpecToWBMGraph inst).Adj x y := (wpecToWBMGraph inst).mem_edgeSet.1 he'G
      cases x with
      | inl u =>
        cases y with
        | inl v => exact inst.G.mem_edgeSet.2 hadj
        | inr w =>
          obtain ⟨rfl, hv⟩ := hadj
          simp only [f, Sym2.lift_mk, mapWBMEdgePair, hv, ↓reduceDIte]
          exact (minIncidentEdge_mem inst hv).1
      | inr w =>
        cases y with
        | inl v =>
          obtain ⟨rfl, hv⟩ := hadj
          simp only [f, Sym2.lift_mk, mapWBMEdgePair, hv, ↓reduceDIte]
          exact (minIncidentEdge_mem inst hv).1
        | inr _ => exact hadj.elim
  have hf_cov : ∀ v : V, Sum.inl v ∈ coveredVertices M' →
      v ∈ coveredVertices (wbmToWPEC inst M') := by
    intro v hv
    obtain ⟨e', he'M, hve'⟩ := mem_coveredVertices.1 hv
    have he'G := hmatch_edges e' he'M
    refine mem_coveredVertices.2 ⟨f e', Finset.mem_image_of_mem f he'M, ?_⟩
    induction e' using Sym2.inductionOn with
    | hf x y =>
      have hadj : (wpecToWBMGraph inst).Adj x y := (wpecToWBMGraph inst).mem_edgeSet.1 he'G
      cases x with
      | inl u =>
        cases y with
        | inl w =>
          rcases Sym2.mem_iff.1 hve' with h | h <;> simp only [Sum.inl.injEq] at h <;> subst h
          · exact Sym2.mem_mk_left _ _
          · exact Sym2.mem_mk_right _ _
        | inr w =>
          obtain ⟨rfl, hvne⟩ := hadj
          rcases Sym2.mem_iff.1 hve' with h | h <;>
            simp only [Sum.inl.injEq, reduceCtorEq] at h
          subst h
          simp only [f, Sym2.lift_mk, mapWBMEdgePair, hvne, ↓reduceDIte]
          exact (minIncidentEdge_mem inst hvne).2
      | inr w =>
        cases y with
        | inl u =>
          obtain ⟨rfl, hvne⟩ := hadj
          rcases Sym2.mem_iff.1 hve' with h | h <;>
            simp only [Sum.inl.injEq, reduceCtorEq] at h
          subst h
          simp only [f, Sym2.lift_mk, mapWBMEdgePair, hvne, ↓reduceDIte]
          exact (minIncidentEdge_mem inst hvne).2
        | inr _ => exact hadj.elim
  have hfeas : inst.IsFeasibleEdgeCover (wbmToWPEC inst M') := by
    rw [WPECInstance.isFeasibleEdgeCover_iff]
    refine ⟨fun e he ↦ ?_, fun g ↦ ?_⟩
    · obtain ⟨e', he'M, rfl⟩ := Finset.mem_image.1 he
      exact hf_edge e' he'M
    · have hg := hgroups g.castSucc
      have hr : (wpecToWBM inst).r g.castSucc = inst.r g := by
        simp [wpecToWBM, Fin.snoc_castSucc]
      rw [hr] at hg
      have hinj : ((wpecToWBM inst).groupVertices g.castSucc ∩ coveredVertices M').card ≤
          (inst.groupVertices g ∩ coveredVertices (wbmToWPEC inst M')).card := by
        let sub := (wpecToWBM inst).groupVertices g.castSucc ∩ coveredVertices M'
        have hsub : sub ⊆
            (inst.groupVertices g ∩ coveredVertices (wbmToWPEC inst M')).image Sum.inl := by
          intro x hx
          obtain ⟨hxg, hxcov⟩ := Finset.mem_inter.1 hx
          rw [WBMInstance.mem_groupVertices] at hxg
          cases x with
          | inl v =>
            have hvg : inst.group v = g := Fin.castSucc_injective ω hxg
            exact Finset.mem_image_of_mem Sum.inl
              (Finset.mem_inter.2 ⟨(WPECInstance.mem_groupVertices inst).2 hvg, hf_cov v hxcov⟩)
          | inr v =>
            simp [wpecToWBM] at hxg
            exact (Fin.castSucc_ne_last g hxg.symm).elim
        calc
          sub.card
            ≤ ((inst.groupVertices g ∩ coveredVertices (wbmToWPEC inst M')).image Sum.inl).card :=
              Finset.card_le_card hsub
          _ ≤ (inst.groupVertices g ∩ coveredVertices (wbmToWPEC inst M')).card :=
              Finset.card_image_le
      exact hg.trans hinj
  have hwt : inst.edgeWeight (wbmToWPEC inst M') ≤ (wpecToWBM inst).edgeWeight M' := by
    rw [WPECInstance.edgeWeight_eq_sum, WBMInstance.edgeWeight_eq_sum]
    have h1 : ∑ e ∈ M'.image f, inst.c e ≤ ∑ e' ∈ M', inst.c (f e') :=
      Finset.sum_image_le_of_nonneg fun e _ ↦ inst.c_nonneg e
    have h2 : ∑ e' ∈ M', inst.c (f e') = ∑ e' ∈ M', (wpecToWBM inst).c e' := by
      refine Finset.sum_congr rfl fun e' he' ↦ ?_
      have he'G := hmatch_edges e' he'
      induction e' using Sym2.inductionOn with
      | hf x y =>
        have hadj : (wpecToWBMGraph inst).Adj x y := (wpecToWBMGraph inst).mem_edgeSet.1 he'G
        cases x with
        | inl u =>
          cases y with
          | inl v => simp [f, wpecToWBM, mapWBMEdgePair, wpecToWBMWeightPair]
          | inr w =>
            obtain ⟨rfl, hvne⟩ := hadj
            simp [f, wpecToWBM, mapWBMEdgePair, wpecToWBMWeightPair, hvne,
              minIncidentEdge_weight inst hvne]
        | inr w =>
          cases y with
          | inl v =>
            obtain ⟨rfl, hvne⟩ := hadj
            simp [f, wpecToWBM, mapWBMEdgePair, wpecToWBMWeightPair, hvne,
              minIncidentEdge_weight inst hvne]
          | inr _ => exact hadj.elim
    exact h1.trans h2.le
  exact ⟨hfeas, hwt⟩

/-- **Lemma `lem:PEC-WBM` (`main.tex:408-411`)**: exact reduction of Weighted Partition Edge Cover
to Weighted Budgeted Matching on `2n` vertices and `≤ m + n` edges:
1. `Fintype.card (V ⊕ V) = 2 * Fintype.card V`;
2. `inst` has a feasible edge cover iff `wpecToWBM inst` has a feasible budgeted matching;
3. any optimal WBM matching `M'` of `wpecToWBM inst` maps via `wbmToWPEC inst M'` to an optimal
   W-PEC edge cover of `inst` with identical optimal weight. -/
theorem lemma_PEC_WBM (inst : WPECInstance V ω) :
    Fintype.card (V ⊕ V) = 2 * Fintype.card V ∧
    ((∃ F, inst.IsFeasibleEdgeCover F) ↔ (∃ M', (wpecToWBM inst).IsFeasibleWBM M')) ∧
    (∀ M', (wpecToWBM inst).IsOptimalWBM M' →
      inst.IsOptimalEdgeCover (wbmToWPEC inst M') ∧
        inst.edgeWeight (wbmToWPEC inst M') = (wpecToWBM inst).edgeWeight M') := by
  classical
  have hfwd : ∀ F, inst.IsFeasibleEdgeCover F →
      ∃ M', (wpecToWBM inst).IsFeasibleWBM M' ∧
        (wpecToWBM inst).edgeWeight M' ≤ inst.edgeWeight F := by
    intro F hF
    obtain ⟨hFG, hgroups⟩ := (WPECInstance.isFeasibleEdgeCover_iff _ _).1 hF
    obtain ⟨M', hMmatch, hMcov, hMwt⟩ := exists_wbm_of_edgeSet inst hFG
    refine ⟨M', ?_, hMwt⟩
    rw [WBMInstance.isFeasibleWBM_iff]
    refine ⟨hMmatch, fun g' ↦ ?_⟩
    refine Fin.lastCases ?_ ?_ g'
    · simp [wpecToWBM]
    · intro g
      simp only [wpecToWBM, Fin.snoc_castSucc]
      have hcard : (inst.groupVertices g ∩ coveredVertices F).card ≤
          ((wpecToWBM inst).groupVertices g.castSucc ∩ coveredVertices M').card := by
        have hsub : (inst.groupVertices g ∩ coveredVertices F).image Sum.inl ⊆
            (wpecToWBM inst).groupVertices g.castSucc ∩ coveredVertices M' := by
          intro x hx
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨hvg, hvcov⟩ := Finset.mem_inter.1 hv
          exact Finset.mem_inter.2
            ⟨(WBMInstance.mem_groupVertices _).2 (by
              simp [wpecToWBM, (WPECInstance.mem_groupVertices inst).1 hvg]),
             (hMcov v).2 hvcov⟩
        calc
          (inst.groupVertices g ∩ coveredVertices F).card
            = ((inst.groupVertices g ∩ coveredVertices F).image Sum.inl).card :=
              (Finset.card_image_of_injective _ Sum.inl_injective).symm
          _ ≤ ((wpecToWBM inst).groupVertices g.castSucc ∩ coveredVertices M').card :=
              Finset.card_le_card hsub
      exact (hgroups g).trans hcard
  refine ⟨by rw [Fintype.card_sum, two_mul], ?_, ?_⟩
  · constructor
    · rintro ⟨F, hF⟩
      obtain ⟨M', hM', _⟩ := hfwd F hF
      exact ⟨M', hM'⟩
    · rintro ⟨M', hM'⟩
      exact ⟨wbmToWPEC inst M', (wbmToWPEC_feasible_and_weight_le inst hM').1⟩
  · intro M' hM'opt
    obtain ⟨hM'feas, hM'min⟩ := (WBMInstance.isOptimalWBM_iff _ _).1 hM'opt
    obtain ⟨hFfeas, hFwt⟩ := wbmToWPEC_feasible_and_weight_le inst hM'feas
    have hopt : inst.IsOptimalEdgeCover (wbmToWPEC inst M') := by
      rw [WPECInstance.isOptimalEdgeCover_iff]
      refine ⟨hFfeas, fun F' hF' ↦ ?_⟩
      obtain ⟨M'', hM''feas, hM''wt⟩ := hfwd F' hF'
      have hle := hM'min M'' hM''feas
      linarith
    have heq : inst.edgeWeight (wbmToWPEC inst M') = (wpecToWBM inst).edgeWeight M' := by
      apply le_antisymm hFwt
      obtain ⟨M'', hM''feas, hM''wt⟩ := hfwd (wbmToWPEC inst M') hFfeas
      have hle := hM'min M'' hM''feas
      linarith
    exact ⟨hopt, heq⟩

/-- Feasibility of group-size bounds is preserved exactly by `wpecToWBM`. -/
theorem wpecToWBM_r_le_groupVertices_iff (inst : WPECInstance V ω) :
    (∀ g', (wpecToWBM inst).r g' ≤ ((wpecToWBM inst).groupVertices g').card) ↔
      (∀ g, inst.r g ≤ (inst.groupVertices g).card) := by
  classical
  have hcard_cast : ∀ g : Fin ω,
      ((wpecToWBM inst).groupVertices g.castSucc).card = (inst.groupVertices g).card := by
    intro g
    have hEq : (wpecToWBM inst).groupVertices g.castSucc =
        (inst.groupVertices g).image Sum.inl := by
      ext x
      rw [WBMInstance.mem_groupVertices, Finset.mem_image]
      cases x with
      | inl v =>
        simp only [wpecToWBM, Fin.castSucc_inj, WPECInstance.mem_groupVertices, Sum.inl.injEq,
          exists_eq_right]
      | inr v =>
        simp only [wpecToWBM, reduceCtorEq, and_false, exists_false, iff_false]
        exact (Fin.castSucc_ne_last g).symm
    rw [hEq, Finset.card_image_of_injective _ Sum.inl_injective]
  have hr_cast : ∀ g : Fin ω, (wpecToWBM inst).r g.castSucc = inst.r g := fun g ↦ by
    simp [wpecToWBM, Fin.snoc_castSucc]
  constructor
  · intro h g
    have hg := h g.castSucc
    rwa [hr_cast g, hcard_cast g] at hg
  · intro h g'
    refine Fin.lastCases ?_ ?_ g'
    · simp [wpecToWBM]
    · intro g
      rw [hr_cast g, hcard_cast g]
      exact h g

end PECToWBM

/-! ### 2. Unified Weight Identity for Bipartite-Extended `V ⊕ B` Reductions -/

section ExtendedGraphCore

/-- Upper-degree-bounded subgraph (`f`-factor / `b`-matching): a subset of edges `F ⊆ E(H)` such
that every vertex `x` is incident to at most `b x` edges in `F` (`main.tex:578`). -/
def IsUpperDegreeSubgraph {W : Type*} (H : SimpleGraph W) (b : W → ℕ)
    (F : Finset (Sym2 W)) : Prop := by
  classical
  exact (∀ e ∈ F, e ∈ H.edgeSet) ∧ ∀ x : W, (F.filter (fun e ↦ x ∈ e)).card ≤ b x

/-- Characterization of `IsUpperDegreeSubgraph`. -/
theorem isUpperDegreeSubgraph_iff {W : Type*} [DecidableEq W] (H : SimpleGraph W) (b : W → ℕ)
    (F : Finset (Sym2 W)) :
    IsUpperDegreeSubgraph H b F ↔
      (∀ e ∈ F, e ∈ H.edgeSet) ∧ ∀ x : W, (F.filter (fun e ↦ x ∈ e)).card ≤ b x := by
  classical
  unfold IsUpperDegreeSubgraph
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun x ↦ ?_⟩ <;>
    · convert h2 x using 2
      ext e
      simp

/-- A matching is an upper-degree-bounded subgraph with degree cap `1` at every vertex. -/
theorem isMatchingEdgeSet_iff_isUpperDegreeSubgraph_one {W : Type*} (H : SimpleGraph W)
    (M : Finset (Sym2 W)) :
    IsMatchingEdgeSet H M ↔ IsUpperDegreeSubgraph H (fun _ ↦ 1) M := by
  classical
  rw [isMatchingEdgeSet_iff, isUpperDegreeSubgraph_iff]
  constructor
  · rintro ⟨hsub, hpair⟩
    refine ⟨hsub, fun x ↦ Finset.card_le_one.2 fun e1 he1 e2 he2 ↦ ?_⟩
    by_contra hne
    exact hpair (Finset.mem_filter.1 he1).1 (Finset.mem_filter.1 he2).1 hne x
      (Finset.mem_filter.1 he1).2 (Finset.mem_filter.1 he2).2
  · rintro ⟨hsub, hdeg⟩
    refine ⟨hsub, fun e1 he1 e2 he2 hne x hx1 hx2 ↦ ?_⟩
    have hle := hdeg x
    have h1 : e1 ∈ M.filter (fun e ↦ x ∈ e) := Finset.mem_filter.2 ⟨he1, hx1⟩
    have h2 : e2 ∈ M.filter (fun e ↦ x ∈ e) := Finset.mem_filter.2 ⟨he2, hx2⟩
    exact hne (Finset.card_le_one.1 hle e1 h1 e2 h2)

/-- Extended graph on `V ⊕ B` keeping `G` on `V` and adding cross-edges specified by
`cross : V → B → Prop` (with no edges inside `B`). -/
def extendedGraph {V B : Type*} (G : SimpleGraph V) (cross : V → B → Prop) :
    SimpleGraph (V ⊕ B) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl v, Sum.inr a => cross v a
    | Sum.inr a, Sum.inl v => cross v a
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact SimpleGraph.Adj.symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x
    · exact G.loopless.irrefl _ h
    · exact h⟩

/-- Adjacency of two original vertices in `extendedGraph G cross`. -/
theorem extendedGraph_adj_inl_inl {V B : Type*} (G : SimpleGraph V) (cross : V → B → Prop)
    (u v : V) :
    (extendedGraph G cross).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := by
  rfl

/-- Adjacency of an original vertex and an auxiliary vertex in `extendedGraph G cross`. -/
theorem extendedGraph_adj_inl_inr {V B : Type*} (G : SimpleGraph V) (cross : V → B → Prop)
    (v : V) (a : B) :
    (extendedGraph G cross).Adj (Sum.inl v) (Sum.inr a) ↔ cross v a := by
  rfl

/-- Adjacency of an auxiliary vertex and an original vertex in `extendedGraph G cross`. -/
theorem extendedGraph_adj_inr_inl {V B : Type*} (G : SimpleGraph V) (cross : V → B → Prop)
    (a : B) (v : V) :
    (extendedGraph G cross).Adj (Sum.inr a) (Sum.inl v) ↔ cross v a := by
  rfl

/-- Auxiliary vertices in `extendedGraph G cross` are never adjacent to each other. -/
theorem extendedGraph_not_adj_inr_inr {V B : Type*} (G : SimpleGraph V) (cross : V → B → Prop)
    (a b : B) :
    ¬ (extendedGraph G cross).Adj (Sum.inr a) (Sum.inr b) := by
  exact id

private def extWeightPair {V B : Type*} (c : Sym2 V → ℝ) (M_val : ℝ) (x y : V ⊕ B) : ℝ :=
  match x, y with
  | Sum.inl u, Sum.inl v => 2 * M_val - c s(u, v)
  | Sum.inl _, Sum.inr _ => M_val
  | Sum.inr _, Sum.inl _ => M_val
  | Sum.inr _, Sum.inr _ => 0

private theorem extWeightPair_symm {V B : Type*} (c : Sym2 V → ℝ) (M_val : ℝ) (x y : V ⊕ B) :
    extWeightPair (B := B) c M_val x y = extWeightPair (B := B) c M_val y x := by
  cases x <;> cases y <;> simp [extWeightPair, Sym2.eq_swap]

/-- Edge weight function on `V ⊕ B`: `2M - c(e)` on original edges of `G` and `M` on auxiliary
cross-edges (`main.tex:417`). -/
def extendedWeight {V B : Type*} (c : Sym2 V → ℝ) (M_val : ℝ) : Sym2 (V ⊕ B) → ℝ :=
  Sym2.lift ⟨extWeightPair c M_val, extWeightPair_symm c M_val⟩

/-- Restrict a subgraph `F` of `V ⊕ B` back to original edges of `G`: `F ∩ E(G)`. -/
noncomputable def restrictToG {V B : Type*} [Fintype V] (G : SimpleGraph V)
    (F : Finset (Sym2 (V ⊕ B))) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e ↦ e.map Sum.inl ∈ F)

/-- Membership characterization for `restrictToG`. -/
theorem mem_restrictToG {V B : Type*} [Fintype V] {G : SimpleGraph V}
    {F : Finset (Sym2 (V ⊕ B))} {e : Sym2 V} :
    e ∈ restrictToG G F ↔ e ∈ G.edgeSet ∧ e.map Sum.inl ∈ F := by
  classical
  simp [restrictToG, SimpleGraph.mem_edgeFinset]

/-- The set of original vertices `v ∈ V` incident to at least one edge of `F`. -/
noncomputable def matchedOriginal {V B : Type*} [Fintype V] [Fintype B]
    (F : Finset (Sym2 (V ⊕ B))) : Finset V := by
  classical
  exact Finset.univ.filter (fun v : V ↦ Sum.inl v ∈ coveredVertices F)

/-- Membership characterization for `matchedOriginal`. -/
theorem mem_matchedOriginal {V B : Type*} [Fintype V] [Fintype B]
    {F : Finset (Sym2 (V ⊕ B))} {v : V} :
    v ∈ matchedOriginal F ↔ Sum.inl v ∈ coveredVertices F := by
  classical
  simp [matchedOriginal]

/-- **Master Weight Identity** (`main.tex:531, 537`): for any subgraph `F` of
`extendedGraph G cross` in which every original vertex `Sum.inl v` is incident to at most one
edge of `F`:
1. `restrictToG G F` is a valid matching in `G`, and
2. `∑ e ∈ F, extendedWeight c M_val e = (matchedOriginal F).card * M_val - c(restrictToG G F)`.
-/
theorem extended_weight_eq {V B : Type*} [Fintype V] [Fintype B] (G : SimpleGraph V)
    (cross : V → B → Prop) (c : Sym2 V → ℝ) (M_val : ℝ) {F : Finset (Sym2 (V ⊕ B))}
    (hFE : ∀ e ∈ F, e ∈ (extendedGraph G cross).edgeSet)
    (hdegV : ∀ v : V, ∀ e1 ∈ F, ∀ e2 ∈ F, Sum.inl v ∈ e1 → Sum.inl v ∈ e2 → e1 = e2) :
    IsMatchingEdgeSet G (restrictToG G F) ∧
      ∑ e ∈ F, extendedWeight c M_val e =
        ((matchedOriginal F).card : ℝ) * M_val - ∑ e ∈ restrictToG G F, c e := by
  classical
  have hmatch : IsMatchingEdgeSet G (restrictToG G F) := by
    rw [isMatchingEdgeSet_iff]
    refine ⟨fun e he ↦ (mem_restrictToG.1 he).1, fun e1 he1 e2 he2 hne v hv1 hv2 ↦ ?_⟩
    have heq := hdegV v (e1.map Sum.inl) (mem_restrictToG.1 he1).2 (e2.map Sum.inl)
      (mem_restrictToG.1 he2).2 (Sym2.mem_map.2 ⟨v, hv1, rfl⟩) (Sym2.mem_map.2 ⟨v, hv2, rfl⟩)
    exact hne (Sym2.map.injective Sum.inl_injective heq)
  let Forig : Finset (Sym2 (V ⊕ B)) := (restrictToG G F).image (Sym2.map Sum.inl)
  let Faux : Finset (Sym2 (V ⊕ B)) := F \ Forig
  have hForig_sub : Forig ⊆ F := by
    intro e he
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 he
    exact (mem_restrictToG.1 he0).2
  have hFaux_classify : ∀ e ∈ Faux, ∃ (v : V) (a : B), e = s(Sum.inl v, Sum.inr a) := by
    intro e he
    have heF : e ∈ F := (Finset.mem_sdiff.1 he).1
    have heNot : e ∉ Forig := (Finset.mem_sdiff.1 he).2
    have heG := hFE e heF
    induction e using Sym2.inductionOn with
    | hf x y =>
      have hadj : (extendedGraph G cross).Adj x y := (extendedGraph G cross).mem_edgeSet.1 heG
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          exfalso
          apply heNot
          refine Finset.mem_image.2 ⟨s(u, v), mem_restrictToG.2 ⟨G.mem_edgeSet.2 hadj, heF⟩, rfl⟩
        | inr a => exact ⟨u, a, rfl⟩
      | inr a =>
        cases y with
        | inl v => exact ⟨v, a, Sym2.eq_swap⟩
        | inr _ => exact hadj.elim
  have hwt_orig : ∑ e ∈ Forig, extendedWeight c M_val e =
      2 * ((restrictToG G F).card : ℝ) * M_val - ∑ e ∈ restrictToG G F, c e := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Sym2.map.injective Sum.inl_injective h)]
    have hterm : ∀ e ∈ restrictToG G F,
        extendedWeight (B := B) c M_val (e.map Sum.inl) = 2 * M_val - c e := by
      intro e _
      induction e using Sym2.inductionOn with
      | hf u v => simp [extendedWeight, extWeightPair]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hwt_aux : ∑ e ∈ Faux, extendedWeight c M_val e = (Faux.card : ℝ) * M_val := by
    have hterm : ∀ e ∈ Faux, extendedWeight c M_val e = M_val := by
      intro e he
      obtain ⟨v, a, rfl⟩ := hFaux_classify e he
      simp [extendedWeight, extWeightPair]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  let leftAux : Finset V := Finset.univ.filter (fun v : V ↦ ∃ e ∈ Faux, Sum.inl v ∈ e)
  have hcov_eq : matchedOriginal F = coveredVertices (restrictToG G F) ∪ leftAux := by
    ext v
    rw [mem_matchedOriginal, mem_coveredVertices, Finset.mem_union, mem_coveredVertices]
    simp only [leftAux, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, heF, hve⟩
      by_cases heO : e ∈ Forig
      · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 heO
        refine Or.inl ⟨e0, he0, ?_⟩
        obtain ⟨u, hu, huEq⟩ := Sym2.mem_map.1 hve
        exact (Sum.inl_injective huEq) ▸ hu
      · exact Or.inr ⟨e, Finset.mem_sdiff.2 ⟨heF, heO⟩, hve⟩
    · rintro (⟨e0, he0, hve0⟩ | ⟨e, heA, hve⟩)
      · exact ⟨e0.map Sum.inl, (mem_restrictToG.1 he0).2, Sym2.mem_map.2 ⟨v, hve0, rfl⟩⟩
      · exact ⟨e, (Finset.mem_sdiff.1 heA).1, hve⟩
  have hdisj : Disjoint (coveredVertices (restrictToG G F)) leftAux := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨e0, he0, hve0⟩ := mem_coveredVertices.1 hv1
    obtain ⟨eA, heA, hveA⟩ := (Finset.mem_filter.1 hv2).2
    have heq := hdegV v (e0.map Sum.inl) (mem_restrictToG.1 he0).2 eA (Finset.mem_sdiff.1 heA).1
      (Sym2.mem_map.2 ⟨v, hve0, rfl⟩) hveA
    exact (Finset.mem_sdiff.1 heA).2 (heq ▸ Finset.mem_image_of_mem _ he0)
  have hcard_aux : leftAux.card = Faux.card := by
    have hex_left : ∀ e ∈ Faux, ∃ v ∈ leftAux, Sum.inl v ∈ e := by
      intro e he
      obtain ⟨v, a, rfl⟩ := hFaux_classify e he
      exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, s(Sum.inl v, Sum.inr a), he,
        Sym2.mem_mk_left _ _⟩, Sym2.mem_mk_left _ _⟩
    symm
    refine Finset.card_bij (fun e he ↦ (hex_left e he).choose)
      (fun e he ↦ (hex_left e he).choose_spec.1) ?_ ?_
    · intro e1 he1 e2 he2 heq
      set v := (hex_left e1 he1).choose
      exact hdegV v e1 (Finset.mem_sdiff.1 he1).1 e2 (Finset.mem_sdiff.1 he2).1
        (hex_left e1 he1).choose_spec.2 (heq ▸ (hex_left e2 he2).choose_spec.2)
    · intro v hv
      obtain ⟨e, heA, hve⟩ := (Finset.mem_filter.1 hv).2
      refine ⟨e, heA, ?_⟩
      obtain ⟨u, a, he_eq⟩ := hFaux_classify e heA
      have hv_eq : v = u := by
        rw [he_eq] at hve
        rcases Sym2.mem_iff.1 hve with h | h <;>
          simp only [Sum.inl.injEq, reduceCtorEq] at h
        exact h
      have hch : Sum.inl (hex_left e heA).choose ∈ s(Sum.inl u, Sum.inr a) :=
        he_eq ▸ (hex_left e heA).choose_spec.2
      rcases Sym2.mem_iff.1 hch with h | h <;>
        simp only [Sum.inl.injEq, reduceCtorEq] at h
      rw [h, hv_eq]
  have hcard_tot : (matchedOriginal F).card = 2 * (restrictToG G F).card + Faux.card := by
    rw [hcov_eq, Finset.card_union_of_disjoint hdisj,
      card_coveredVertices_of_isMatchingEdgeSet hmatch, hcard_aux]
  have hsum_split : ∑ e ∈ F, extendedWeight c M_val e =
      (∑ e ∈ Forig, extendedWeight c M_val e) + ∑ e ∈ Faux, extendedWeight c M_val e := by
    rw [add_comm]
    exact (Finset.sum_sdiff hForig_sub).symm
  refine ⟨hmatch, ?_⟩
  rw [hsum_split, hwt_orig, hwt_aux, hcard_tot]
  push_cast
  ring

end ExtendedGraphCore

end Papers.arxiv_2508_13055
