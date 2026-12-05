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

public import Papers.arxiv_2508_13055.EdgeCoverReduction

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4: Weighted Budgeted Matching Reductions and Theorem 4 (`thm:EC`)

This module completes the formalization of Section 4 of Dabas, Khuller, and Rivkin
(`arXiv:2508.13055`, `main.tex:415-581`) on top of `EdgeCoverReduction`:

1. Reduction from Weighted Budgeted Matching (`WBMInstance`) to Maximum-Weight Matching on an
   auxiliary graph `H` with `|V(H)| ≤ 2n` and `|E(H)| ≤ m + n^2` (`wbmRedGraph_size_bounds`,
   `lemma_feasibility`, `lemma_optimality`, `lemma_min_max`).
2. Sparse contracted `f`-factor (`b`-matching) reduction `H_c` with `n + ω` vertices, `m + n`
   edges, and total degree capacity `∑ b(x) ≤ 2n` (`wbmContractedGraph_bounds`,
   `wbm_contracted_fFactor_equiv`).
3. **Theorem 4 (`theorem_EC`, `thm:EC`)**: composing `lem:PEC-WBM` (`lemma_PEC_WBM`) with the
   contracted `f`-factor reduction gives an exact reduction from Weighted Partition Edge Cover to a
   single maximum-weight `f`-factor problem with `2n + ω + 1` vertices, `≤ m + 3n` edges, and
   total capacity `≤ 4n`.
4. Non-degenerate non-vacuity witness on the 6-vertex, 3-group Figure 1 graph (`wpec_nonvacuity`).
-/

namespace Papers.arxiv_2508_13055

public section

/-! ### 1. Reduction from WBM to Maximum-Weight Matching (`lem:min-max`, `lem:feasibility`,
`lem:optimality`, `main.tex:415-546`) -/

section WBMToMaxMatching

variable {V : Type*} {ω : ℕ} [Fintype V]

/-- Auxiliary vertex set `⨆_g S'_g` with `|S'_g| = |S_g| - r_g` (`main.tex:417`). -/
abbrev WBMAuxVert (inst : WBMInstance V ω) :=
  Σ g : Fin ω, Fin ((inst.groupVertices g).card - inst.r g)

/-- Vertex type `V ⊕ (⨆_g S'_g)` of the auxiliary graph `H` (`main.tex:417`). -/
abbrev WBMRedVert (inst : WBMInstance V ω) := V ⊕ WBMAuxVert inst

/-- The auxiliary graph `H` of Section 4 (`main.tex:417`, Figure 1): copy of `G` plus complete
bipartite connections between each group `S_g` and its `|S_g| - r_g` auxiliary nodes `S'_g`. -/
def wbmRedGraph (inst : WBMInstance V ω) : SimpleGraph (WBMRedVert inst) :=
  extendedGraph inst.G (fun v a ↦ inst.group v = a.1)

/-- Edge weights `c_H` on `H`: `2M - c(e)` on `G`-edges and `M` on auxiliary edges
(`main.tex:417`). -/
def wbmRedWeight (inst : WBMInstance V ω) (M_val : ℝ) : Sym2 (WBMRedVert inst) → ℝ :=
  extendedWeight inst.c M_val

/-- Total weight of a matching `M_H` in `H`. -/
def wbmRedMatchingWeight (inst : WBMInstance V ω) (M_val : ℝ)
    (M_H : Finset (Sym2 (WBMRedVert inst))) : ℝ :=
  ∑ e ∈ M_H, wbmRedWeight inst M_val e

/-- `M_H` is a maximum-weight matching in `H`. -/
def IsMaxWeightMatchingH (inst : WBMInstance V ω) (M_val : ℝ)
    (M_H : Finset (Sym2 (WBMRedVert inst))) : Prop :=
  IsMatchingEdgeSet (wbmRedGraph inst) M_H ∧
    ∀ M' : Finset (Sym2 (WBMRedVert inst)), IsMatchingEdgeSet (wbmRedGraph inst) M' →
      wbmRedMatchingWeight inst M_val M' ≤ wbmRedMatchingWeight inst M_val M_H

/-- Characterization of `IsMaxWeightMatchingH`. -/
theorem isMaxWeightMatchingH_iff (inst : WBMInstance V ω) (M_val : ℝ)
    (M_H : Finset (Sym2 (WBMRedVert inst))) :
    IsMaxWeightMatchingH inst M_val M_H ↔
      IsMatchingEdgeSet (wbmRedGraph inst) M_H ∧
        ∀ M' : Finset (Sym2 (WBMRedVert inst)), IsMatchingEdgeSet (wbmRedGraph inst) M' →
          wbmRedMatchingWeight inst M_val M' ≤ wbmRedMatchingWeight inst M_val M_H := by
  rfl

/-- Sum formula for `wbmRedMatchingWeight`. -/
theorem wbmRedMatchingWeight_eq_sum (inst : WBMInstance V ω) (M_val : ℝ)
    (M_H : Finset (Sym2 (WBMRedVert inst))) :
    wbmRedMatchingWeight inst M_val M_H = ∑ e ∈ M_H, extendedWeight inst.c M_val e := by
  rfl

/-- Size bounds for `H` (`lem:min-max`, `main.tex:506`):
`|V(H)| ≤ 2n` and `|E(H)| ≤ m + n^2`. -/
theorem wbmRedGraph_size_bounds (inst : WBMInstance V ω)
    [DecidableRel (wbmRedGraph inst).Adj] [DecidableRel inst.G.Adj] :
    Fintype.card (WBMRedVert inst) ≤ 2 * Fintype.card V ∧
      (wbmRedGraph inst).edgeFinset.card ≤ inst.G.edgeFinset.card + (Fintype.card V) ^ 2 := by
  classical
  have hsum_groups : ∑ g : Fin ω, (inst.groupVertices g).card = Fintype.card V := by
    have hpart : (Finset.univ : Finset (Fin ω)).biUnion inst.groupVertices = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, WBMInstance.mem_groupVertices, true_and,
        iff_true]
      exact ⟨inst.group v, rfl⟩
    have hdisj :
        ((Finset.univ : Finset (Fin ω)) : Set (Fin ω)).PairwiseDisjoint inst.groupVertices := by
      intro g1 _ g2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hne (((WBMInstance.mem_groupVertices inst).1 hv1).symm.trans
        ((WBMInstance.mem_groupVertices inst).1 hv2))
    rw [← Finset.card_biUnion hdisj, hpart, Finset.card_univ]
  have haux_card : Fintype.card (WBMAuxVert inst) ≤ Fintype.card V := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      ∑ g : Fin ω, ((inst.groupVertices g).card - inst.r g)
        ≤ ∑ g : Fin ω, (inst.groupVertices g).card :=
          Finset.sum_le_sum fun g _ ↦ Nat.sub_le _ _
      _ = Fintype.card V := hsum_groups
  have hvcard : Fintype.card (WBMRedVert inst) ≤ 2 * Fintype.card V := by
    rw [Fintype.card_sum, two_mul]
    omega
  have hecard : (wbmRedGraph inst).edgeFinset.card ≤
      inst.G.edgeFinset.card + (Fintype.card V) ^ 2 := by
    have hsub : (wbmRedGraph inst).edgeFinset ⊆
        inst.G.edgeFinset.image (Sym2.map Sum.inl) ∪
          (Finset.univ ×ˢ Finset.univ).image
            (fun p : V × WBMAuxVert inst ↦ s(Sum.inl p.1, Sum.inr p.2)) := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.inductionOn with
      | hf x y =>
        have hadj : (wbmRedGraph inst).Adj x y := (wbmRedGraph inst).mem_edgeSet.1 he
        cases x with
        | inl u =>
          cases y with
          | inl v =>
            have hG : inst.G.Adj u v := (extendedGraph_adj_inl_inl inst.G _ u v).1 hadj
            exact Finset.mem_union_left _
              (Finset.mem_image.2 ⟨s(u, v), SimpleGraph.mem_edgeFinset.2 hG, rfl⟩)
          | inr a =>
            exact Finset.mem_union_right _
              (Finset.mem_image.2 ⟨(u, a), Finset.mem_univ _, rfl⟩)
        | inr a =>
          cases y with
          | inl v =>
            exact Finset.mem_union_right _
              (Finset.mem_image.2 ⟨(v, a), Finset.mem_univ _, Sym2.eq_swap⟩)
          | inr b =>
            exact ((extendedGraph_not_adj_inr_inr inst.G _ a b) hadj).elim
    calc
      (wbmRedGraph inst).edgeFinset.card
        ≤ (inst.G.edgeFinset.image (Sym2.map Sum.inl) ∪
            (Finset.univ ×ˢ Finset.univ).image
              (fun p : V × WBMAuxVert inst ↦ s(Sum.inl p.1, Sum.inr p.2))).card :=
          Finset.card_le_card hsub
      _ ≤ (inst.G.edgeFinset.image (Sym2.map Sum.inl)).card +
            ((Finset.univ ×ˢ Finset.univ).image
              (fun p : V × WBMAuxVert inst ↦ s(Sum.inl p.1, Sum.inr p.2))).card :=
          Finset.card_union_le _ _
      _ ≤ inst.G.edgeFinset.card + Fintype.card V * Fintype.card (WBMAuxVert inst) := by
          refine Nat.add_le_add Finset.card_image_le ?_
          exact Finset.card_image_le.trans (by simp)
      _ ≤ inst.G.edgeFinset.card + (Fintype.card V) ^ 2 := by
          rw [sq]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ haux_card) _
  exact ⟨hvcard, hecard⟩

/-- Extending any feasible WBM matching `M*` of `inst` to a matching `M*_H` in `H` that matches
all `n` vertices of `V` with weight `n · M - c(M*)` (`main.tex:515-517, 529-532`). -/
theorem exists_matching_extension_H (inst : WBMInstance V ω) (M_val : ℝ)
    {M : Finset (Sym2 V)} (hM : inst.IsFeasibleWBM M) :
    ∃ M_H : Finset (Sym2 (WBMRedVert inst)),
      IsMatchingEdgeSet (wbmRedGraph inst) M_H ∧
      restrictToG inst.G M_H = M ∧
      (matchedOriginal M_H).card = Fintype.card V ∧
      wbmRedMatchingWeight inst M_val M_H = (Fintype.card V : ℝ) * M_val - inst.edgeWeight M := by
  classical
  obtain ⟨hMmatch, hMgroups⟩ := (WBMInstance.isFeasibleWBM_iff _ _).1 hM
  obtain ⟨hM_edges, hM_pair⟩ := (isMatchingEdgeSet_iff _ _).1 hMmatch
  let U : Fin ω → Finset V := fun g ↦ inst.groupVertices g \ coveredVertices M
  have hUcard : ∀ g : Fin ω, (U g).card ≤ (inst.groupVertices g).card - inst.r g := fun g ↦ by
    have hsplit : (inst.groupVertices g ∩ coveredVertices M).card + (U g).card =
        (inst.groupVertices g).card := Finset.card_inter_add_card_sdiff _ _
    have hge := hMgroups g
    omega
  let emb : ∀ g : Fin ω, U g ↪ Fin ((inst.groupVertices g).card - inst.r g) := fun g ↦
    (Finset.equivFin (U g)).toEmbedding.trans (Fin.castLEEmb (hUcard g))
  let auxEdges : Finset (Sym2 (WBMRedVert inst)) :=
    Finset.univ.biUnion fun g : Fin ω ↦
      (U g).attach.image fun u ↦ s(Sum.inl u.1, Sum.inr ⟨g, emb g u⟩)
  let M_H : Finset (Sym2 (WBMRedVert inst)) := M.image (Sym2.map Sum.inl) ∪ auxEdges
  have hM_H_edges : ∀ e ∈ M_H, e ∈ (wbmRedGraph inst).edgeSet := by
    intro e he
    rcases Finset.mem_union.1 he with h1 | h2
    · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 h1
      induction e0 using Sym2.inductionOn with
      | hf a b =>
        exact (wbmRedGraph inst).mem_edgeSet.2
          ((extendedGraph_adj_inl_inl inst.G _ a b).2 (inst.G.mem_edgeSet.1 (hM_edges _ he0)))
    · obtain ⟨g, _, h2'⟩ := Finset.mem_biUnion.1 h2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h2'
      have hug : inst.group u.1 = g :=
        (WBMInstance.mem_groupVertices inst).1 (Finset.mem_sdiff.1 u.2).1
      let a : WBMAuxVert inst := ⟨g, emb g u⟩
      exact (wbmRedGraph inst).mem_edgeSet.2
        ((extendedGraph_adj_inl_inr inst.G (fun v (b : WBMAuxVert inst) ↦ inst.group v = b.1)
          u.1 a).2 hug)
  have hM_H_pair : (M_H : Set (Sym2 (WBMRedVert inst))).Pairwise
      (fun e1 e2 ↦ ∀ x, x ∈ e1 → x ∉ e2) := by
    intro e1 he1 e2 he2 hne x hx1 hx2
    rcases Finset.mem_union.1 he1 with h1 | h1 <;> rcases Finset.mem_union.1 he2 with h2 | h2
    · obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.1 h2
      have hne' : a1 ≠ a2 := fun h ↦ hne (congrArg _ h)
      cases x with
      | inl v =>
        obtain ⟨v1, hv1, hEq1⟩ := Sym2.mem_map.1 hx1
        obtain ⟨v2, hv2, hEq2⟩ := Sym2.mem_map.1 hx2
        have h1' : v1 = v := Sum.inl_injective hEq1
        have h2' : v2 = v := Sum.inl_injective hEq2
        exact hM_pair ha1 ha2 hne' v (h1' ▸ hv1) (h2' ▸ hv2)
      | inr _ =>
        obtain ⟨_, _, hEq⟩ := Sym2.mem_map.1 hx1
        exact Sum.inl_ne_inr hEq
    · obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨g2, _, h2'⟩ := Finset.mem_biUnion.1 h2
      obtain ⟨u2, _, rfl⟩ := Finset.mem_image.1 h2'
      cases x with
      | inl v =>
        obtain ⟨v1, hv1, hEq1⟩ := Sym2.mem_map.1 hx1
        have h1' : v1 = v := Sum.inl_injective hEq1
        rcases Sym2.mem_iff.1 hx2 with h | h
        · have hv : v = u2.1 := Sum.inl_injective h
          exact (Finset.mem_sdiff.1 u2.2).2 (mem_coveredVertices.2 ⟨a1, ha1, hv ▸ h1' ▸ hv1⟩)
        · exact Sum.inl_ne_inr h
      | inr _ =>
        obtain ⟨_, _, hEq⟩ := Sym2.mem_map.1 hx1
        exact Sum.inl_ne_inr hEq
    · obtain ⟨g1, _, h1'⟩ := Finset.mem_biUnion.1 h1
      obtain ⟨u1, _, rfl⟩ := Finset.mem_image.1 h1'
      obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.1 h2
      cases x with
      | inl v =>
        obtain ⟨v2, hv2, hEq2⟩ := Sym2.mem_map.1 hx2
        have h2' : v2 = v := Sum.inl_injective hEq2
        rcases Sym2.mem_iff.1 hx1 with h | h
        · have hv : v = u1.1 := Sum.inl_injective h
          exact (Finset.mem_sdiff.1 u1.2).2 (mem_coveredVertices.2 ⟨a2, ha2, hv ▸ h2' ▸ hv2⟩)
        · exact Sum.inl_ne_inr h
      | inr _ =>
        obtain ⟨_, _, hEq⟩ := Sym2.mem_map.1 hx2
        exact Sum.inl_ne_inr hEq
    · obtain ⟨g1, _, h1'⟩ := Finset.mem_biUnion.1 h1
      obtain ⟨u1, _, rfl⟩ := Finset.mem_image.1 h1'
      obtain ⟨g2, _, h2'⟩ := Finset.mem_biUnion.1 h2
      obtain ⟨u2, _, rfl⟩ := Finset.mem_image.1 h2'
      cases x with
      | inl v =>
        rcases Sym2.mem_iff.1 hx1 with h1v | h1v
        · rcases Sym2.mem_iff.1 hx2 with h2v | h2v
          · have huEq : u1.1 = u2.1 := (Sum.inl_injective h1v).symm.trans (Sum.inl_injective h2v)
            have hg1 : inst.group u1.1 = g1 :=
              (WBMInstance.mem_groupVertices inst).1 (Finset.mem_sdiff.1 u1.2).1
            have hg2 : inst.group u2.1 = g2 :=
              (WBMInstance.mem_groupVertices inst).1 (Finset.mem_sdiff.1 u2.2).1
            have hgEq : g1 = g2 := by rw [← hg1, huEq, hg2]
            subst hgEq
            have huSub : u1 = u2 := Subtype.ext huEq
            subst huSub
            exact hne rfl
          · exact Sum.inl_ne_inr h2v
        · exact Sum.inl_ne_inr h1v
      | inr a =>
        rcases Sym2.mem_iff.1 hx1 with h1a | h1a
        · exact Sum.inr_ne_inl h1a
        · rcases Sym2.mem_iff.1 hx2 with h2a | h2a
          · exact Sum.inr_ne_inl h2a
          · have hsig : (⟨g1, emb g1 u1⟩ : WBMAuxVert inst) = ⟨g2, emb g2 u2⟩ :=
              (Sum.inr_injective h1a).symm.trans (Sum.inr_injective h2a)
            have hgEq : g1 = g2 := congrArg Sigma.fst hsig
            subst hgEq
            have hemb : emb g1 u1 = emb g1 u2 := eq_of_heq (Sigma.ext_iff.1 hsig).2
            have huEq : u1 = u2 := (emb g1).injective hemb
            subst huEq
            exact hne rfl
  have hM_H_match : IsMatchingEdgeSet (wbmRedGraph inst) M_H :=
    (isMatchingEdgeSet_iff _ _).2 ⟨hM_H_edges, hM_H_pair⟩
  have hrestrict : restrictToG inst.G M_H = M := by
    ext e
    rw [mem_restrictToG]
    constructor
    · rintro ⟨_, heM_H⟩
      rcases Finset.mem_union.1 heM_H with h1 | h2
      · obtain ⟨e0, he0, heq⟩ := Finset.mem_image.1 h1
        rwa [Sym2.map.injective Sum.inl_injective heq] at he0
      · obtain ⟨g, _, h2'⟩ := Finset.mem_biUnion.1 h2
        obtain ⟨u, _, heq⟩ := Finset.mem_image.1 h2'
        induction e using Sym2.inductionOn with
        | hf a b =>
          change _ = s(Sum.inl a, Sum.inl b) at heq
          rcases Sym2.eq_iff.1 heq with ⟨_, h⟩ | ⟨_, h⟩
          · exact (Sum.inr_ne_inl h).elim
          · exact (Sum.inr_ne_inl h).elim
    · intro heM
      exact ⟨hM_edges e heM, Finset.mem_union_left _ (Finset.mem_image_of_mem _ heM)⟩
  have hmatchAll : matchedOriginal M_H = Finset.univ := by
    ext v
    simp only [mem_matchedOriginal, Finset.mem_univ, iff_true, mem_coveredVertices]
    by_cases hvcov : v ∈ coveredVertices M
    · obtain ⟨e, heM, hve⟩ := mem_coveredVertices.1 hvcov
      exact ⟨e.map Sum.inl, Finset.mem_union_left _ (Finset.mem_image_of_mem _ heM),
        Sym2.mem_map.2 ⟨v, hve, rfl⟩⟩
    · let g := inst.group v
      have hvU : v ∈ U g := Finset.mem_sdiff.2
        ⟨(WBMInstance.mem_groupVertices inst).2 rfl, hvcov⟩
      refine ⟨s(Sum.inl v, Sum.inr ⟨g, emb g ⟨v, hvU⟩⟩), Finset.mem_union_right _ ?_,
        Sym2.mem_mk_left _ _⟩
      exact Finset.mem_biUnion.2 ⟨g, Finset.mem_univ g,
        Finset.mem_image.2 ⟨⟨v, hvU⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hdegV : ∀ v : V, ∀ e1 ∈ M_H, ∀ e2 ∈ M_H, Sum.inl v ∈ e1 → Sum.inl v ∈ e2 → e1 = e2 := by
    intro v e1 he1 e2 he2 hv1 hv2
    by_contra hne
    exact hM_H_pair he1 he2 hne (Sum.inl v) hv1 hv2
  have hwt := (extended_weight_eq inst.G _ inst.c M_val hM_H_edges hdegV).2
  rw [hmatchAll, Finset.card_univ, hrestrict] at hwt
  refine ⟨M_H, hM_H_match, hrestrict, by rw [hmatchAll, Finset.card_univ], ?_⟩
  rw [wbmRedMatchingWeight_eq_sum, WBMInstance.edgeWeight_eq_sum]
  exact hwt

/-- **Lemma `lem:feasibility` (`main.tex:509-520`) and threshold test (`main.tex:418`)**:
for any `M_val > ∑_{e ∈ E(G)} c(e)`:
1. Under the well-formedness guard `∀ g, r_g ≤ |S_g|` (required for `|S_g| - r_g` in `ℕ`), any
   matching `M_H` in `H` of weight `> (n - 1) · M_val` matches all `n` vertices of `V`, and
   `restrictToG inst.G M_H` matches at least `r_g` vertices in every group `S_g` (is WBM-feasible).
2. Unconditionally, `inst` admits a feasible WBM matching iff `∀ g, r_g ≤ |S_g|` and a
   maximum-weight matching `M_H` in `H` has weight strictly exceeding `(n - 1) · M_val`. -/
theorem lemma_feasibility (inst : WBMInstance V ω) [DecidableRel inst.G.Adj]
    {M_val : ℝ} (hM_large : ∑ e ∈ inst.G.edgeFinset, inst.c e < M_val) :
    ((∀ g, inst.r g ≤ (inst.groupVertices g).card) →
      ∀ M_H, IsMatchingEdgeSet (wbmRedGraph inst) M_H →
        ((Fintype.card V : ℝ) - 1) * M_val < wbmRedMatchingWeight inst M_val M_H →
        (matchedOriginal M_H).card = Fintype.card V ∧
          inst.IsFeasibleWBM (restrictToG inst.G M_H)) ∧
    (∀ M_H, IsMaxWeightMatchingH inst M_val M_H →
      ((∃ M, inst.IsFeasibleWBM M) ↔
        (∀ g, inst.r g ≤ (inst.groupVertices g).card) ∧
          ((Fintype.card V : ℝ) - 1) * M_val < wbmRedMatchingWeight inst M_val M_H)) := by
  classical
  have hM_pos : 0 < M_val :=
    lt_of_le_of_lt (Finset.sum_nonneg fun e _ ↦ inst.c_nonneg e) hM_large
  have hpart1 : (∀ g, inst.r g ≤ (inst.groupVertices g).card) →
      ∀ M_H, IsMatchingEdgeSet (wbmRedGraph inst) M_H →
        ((Fintype.card V : ℝ) - 1) * M_val < wbmRedMatchingWeight inst M_val M_H →
        (matchedOriginal M_H).card = Fintype.card V ∧
          inst.IsFeasibleWBM (restrictToG inst.G M_H) := by
    intro hr M_H hMH hgt
    obtain ⟨hMH_edges, hMH_pair⟩ := (isMatchingEdgeSet_iff _ _).1 hMH
    have hdegV : ∀ v : V, ∀ e1 ∈ M_H, ∀ e2 ∈ M_H, Sum.inl v ∈ e1 → Sum.inl v ∈ e2 → e1 = e2 := by
      intro v e1 he1 e2 he2 hv1 hv2
      by_contra hne
      exact hMH_pair he1 he2 hne (Sum.inl v) hv1 hv2
    obtain ⟨hmatchG, hwt⟩ := extended_weight_eq inst.G _ inst.c M_val hMH_edges hdegV
    have hcost_nn : 0 ≤ ∑ e ∈ restrictToG inst.G M_H, inst.c e :=
      Finset.sum_nonneg fun e _ ↦ inst.c_nonneg e
    have hcard_le : (matchedOriginal M_H).card ≤ Fintype.card V :=
      (Finset.card_le_univ _).trans le_rfl
    have hcard_eq : (matchedOriginal M_H).card = Fintype.card V := by
      by_contra hne
      have hlt_nat : (matchedOriginal M_H).card ≤ Fintype.card V - 1 := by omega
      have hle_real : ((matchedOriginal M_H).card : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
        have hposV : 1 ≤ Fintype.card V := by omega
        have : ((matchedOriginal M_H).card : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
          exact_mod_cast hlt_nat
        rw [Nat.cast_sub hposV, Nat.cast_one] at this
        exact this
      have hmul : ((matchedOriginal M_H).card : ℝ) * M_val ≤
          ((Fintype.card V : ℝ) - 1) * M_val := mul_le_mul_of_nonneg_right hle_real hM_pos.le
      have hwt' : wbmRedMatchingWeight inst M_val M_H =
          ((matchedOriginal M_H).card : ℝ) * M_val - ∑ e ∈ restrictToG inst.G M_H, inst.c e := by
        rw [wbmRedMatchingWeight_eq_sum]; exact hwt
      linarith
    have hall : ∀ v : V, Sum.inl v ∈ coveredVertices M_H := fun v ↦ by
      have hEq : matchedOriginal M_H = Finset.univ :=
        Finset.eq_univ_of_card _ hcard_eq
      exact mem_matchedOriginal.1 (hEq ▸ Finset.mem_univ v)
    refine ⟨hcard_eq, ?_⟩
    rw [WBMInstance.isFeasibleWBM_iff]
    refine ⟨hmatchG, fun g ↦ ?_⟩
    let U_g := inst.groupVertices g \ coveredVertices (restrictToG inst.G M_H)
    have hmap_aux : ∀ v ∈ U_g, ∃ a : Fin ((inst.groupVertices g).card - inst.r g),
        s(Sum.inl v, Sum.inr ⟨g, a⟩) ∈ M_H := by
      intro v hv
      have hvg : inst.group v = g :=
        (WBMInstance.mem_groupVertices inst).1 (Finset.mem_sdiff.1 hv).1
      have hvNotG : v ∉ coveredVertices (restrictToG inst.G M_H) := (Finset.mem_sdiff.1 hv).2
      obtain ⟨e, heM, hve⟩ := mem_coveredVertices.1 (hall v)
      have heG := hMH_edges e heM
      induction e using Sym2.inductionOn with
      | hf x y =>
        have hadj : (wbmRedGraph inst).Adj x y := (wbmRedGraph inst).mem_edgeSet.1 heG
        cases x with
        | inl u =>
          cases y with
          | inl w =>
            exfalso
            apply hvNotG
            have hG : inst.G.Adj u w := (extendedGraph_adj_inl_inl inst.G _ u w).1 hadj
            refine mem_coveredVertices.2 ⟨s(u, w),
              mem_restrictToG.2 ⟨inst.G.mem_edgeSet.2 hG, heM⟩, ?_⟩
            rcases Sym2.mem_iff.1 hve with h | h
            · rw [Sum.inl_injective h]; exact Sym2.mem_mk_left _ _
            · rw [Sum.inl_injective h]; exact Sym2.mem_mk_right _ _
          | inr a =>
            rcases Sym2.mem_iff.1 hve with h | h
            · have hvEq : v = u := Sum.inl_injective h
              have hcr : inst.group u = a.1 := (extendedGraph_adj_inl_inr inst.G _ u a).1 hadj
              have ha1 : a.1 = g := hcr.symm.trans (hvEq ▸ hvg)
              rcases a with ⟨g', idx⟩
              dsimp only at ha1
              subst ha1
              exact ⟨idx, hvEq ▸ heM⟩
            · exact (Sum.inl_ne_inr h).elim
        | inr a =>
          cases y with
          | inl w =>
            rcases Sym2.mem_iff.1 hve with h | h
            · exact (Sum.inl_ne_inr h).elim
            · have hvEq : v = w := Sum.inl_injective h
              have hcr : inst.group w = a.1 := (extendedGraph_adj_inr_inl inst.G _ a w).1 hadj
              have ha1 : a.1 = g := hcr.symm.trans (hvEq ▸ hvg)
              rcases a with ⟨g', idx⟩
              dsimp only at ha1
              subst ha1
              exact ⟨idx, by rw [hvEq]; rwa [Sym2.eq_swap] at heM⟩
          | inr b =>
            exact ((extendedGraph_not_adj_inr_inr inst.G _ a b) hadj).elim
    have hUcard : U_g.card ≤ (inst.groupVertices g).card - inst.r g := by
      have hinj : ∀ v1 (hv1 : v1 ∈ U_g) v2 (hv2 : v2 ∈ U_g),
          (hmap_aux v1 hv1).choose = (hmap_aux v2 hv2).choose → v1 = v2 := by
        intro v1 hv1 v2 hv2 heq
        set a := (hmap_aux v1 hv1).choose
        let b : WBMAuxVert inst := ⟨g, a⟩
        have h1 : s(Sum.inl v1, Sum.inr b) ∈ M_H := (hmap_aux v1 hv1).choose_spec
        have h2 : s(Sum.inl v2, Sum.inr b) ∈ M_H := by
          dsimp only [b]
          rw [heq]
          exact (hmap_aux v2 hv2).choose_spec
        have hpairEq : s(Sum.inl v1, Sum.inr b) = s(Sum.inl v2, Sum.inr b) := by
          by_contra hne
          exact hMH_pair h1 h2 hne (Sum.inr b) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
        rcases Sym2.eq_iff.1 hpairEq with ⟨h, _⟩ | ⟨h, _⟩
        · exact Sum.inl_injective h
        · exact (Sum.inl_ne_inr h).elim
      calc
        U_g.card = (U_g.attach.image fun v ↦ (hmap_aux v.1 v.2).choose).card := by
          rw [Finset.card_image_of_injective, Finset.card_attach]
          intro v1 v2 heq
          exact Subtype.ext (hinj v1.1 v1.2 v2.1 v2.2 heq)
        _ ≤ (Finset.univ : Finset (Fin ((inst.groupVertices g).card - inst.r g))).card :=
          Finset.card_le_univ _
        _ = (inst.groupVertices g).card - inst.r g := Finset.card_fin _
    have hsplit : (inst.groupVertices g ∩ coveredVertices (restrictToG inst.G M_H)).card +
        U_g.card = (inst.groupVertices g).card := Finset.card_inter_add_card_sdiff _ _
    have hrg := hr g
    omega
  refine ⟨hpart1, fun M_H hmax ↦ ?_⟩
  obtain ⟨hmax_match, hmax_le⟩ := (isMaxWeightMatchingH_iff _ _ _).1 hmax
  constructor
  · rintro ⟨M, hM⟩
    have hr : ∀ g, inst.r g ≤ (inst.groupVertices g).card := fun g ↦
      (((WBMInstance.isFeasibleWBM_iff _ _).1 hM).2 g).trans
        (Finset.card_le_card Finset.inter_subset_left)
    obtain ⟨M_H', hMH'match, _, _, hwt'⟩ := exists_matching_extension_H inst M_val hM
    have hM_edges := ((isMatchingEdgeSet_iff _ _).1 ((WBMInstance.isFeasibleWBM_iff _ _).1 hM).1).1
    have hcost_lt : inst.edgeWeight M < M_val := by
      rw [WBMInstance.edgeWeight_eq_sum]
      have hsub : M ⊆ inst.G.edgeFinset := fun e he ↦
        SimpleGraph.mem_edgeFinset.2 (hM_edges e he)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ inst.c_nonneg e).trans_lt
        hM_large
    have hle := hmax_le M_H' hMH'match
    exact ⟨hr, by linarith⟩
  · rintro ⟨hr, hgt⟩
    exact ⟨restrictToG inst.G M_H, (hpart1 hr M_H hmax_match hgt).2⟩

/-- **Lemma `lem:optimality` (`main.tex:523-546`)**: if `inst` is WBM-feasible, `M_val > ∑ c(e)`,
and `M_H` is a maximum-weight matching in `H`, then `restrictToG inst.G M_H` is an **optimal**
Weighted Budgeted Matching for `inst`. -/
theorem lemma_optimality (inst : WBMInstance V ω) [DecidableRel inst.G.Adj]
    {M_val : ℝ} (hM_large : ∑ e ∈ inst.G.edgeFinset, inst.c e < M_val)
    (hfeas : ∃ M, inst.IsFeasibleWBM M) {M_H : Finset (Sym2 (WBMRedVert inst))}
    (hmax : IsMaxWeightMatchingH inst M_val M_H) :
    inst.IsOptimalWBM (restrictToG inst.G M_H) := by
  classical
  obtain ⟨hmax_match, hmax_le⟩ := (isMaxWeightMatchingH_iff _ _ _).1 hmax
  obtain ⟨hMH_edges, hMH_pair⟩ := (isMatchingEdgeSet_iff _ _).1 hmax_match
  obtain ⟨hpart1, hiff⟩ := lemma_feasibility inst hM_large
  obtain ⟨hr, hgt⟩ := (hiff M_H hmax).1 hfeas
  obtain ⟨hcard_eq, hres_feas⟩ := hpart1 hr M_H hmax_match hgt
  have hdegV : ∀ v : V, ∀ e1 ∈ M_H, ∀ e2 ∈ M_H, Sum.inl v ∈ e1 → Sum.inl v ∈ e2 → e1 = e2 := by
    intro v e1 he1 e2 he2 hv1 hv2
    by_contra hne
    exact hMH_pair he1 he2 hne (Sum.inl v) hv1 hv2
  have hwt := (extended_weight_eq inst.G _ inst.c M_val hMH_edges hdegV).2
  rw [hcard_eq] at hwt
  rw [WBMInstance.isOptimalWBM_iff]
  refine ⟨hres_feas, fun M' hM' ↦ ?_⟩
  obtain ⟨M_H', hMH'match, _, _, hwt'⟩ := exists_matching_extension_H inst M_val hM'
  have hle := hmax_le M_H' hMH'match
  have hwt_M : wbmRedMatchingWeight inst M_val M_H =
      (Fintype.card V : ℝ) * M_val - inst.edgeWeight (restrictToG inst.G M_H) := by
    rw [wbmRedMatchingWeight_eq_sum, WBMInstance.edgeWeight_eq_sum]
    exact hwt
  linarith

/-- **Lemma `lem:min-max` (`main.tex:505-507`)**: complete reduction from Weighted Budgeted
Matching to Maximum-Weight Matching on `|V(H)| ≤ 2n` vertices and `|E(H)| ≤ m + n^2` edges. -/
theorem lemma_min_max (inst : WBMInstance V ω)
    [DecidableRel (wbmRedGraph inst).Adj] [DecidableRel inst.G.Adj] :
    Fintype.card (WBMRedVert inst) ≤ 2 * Fintype.card V ∧
    (wbmRedGraph inst).edgeFinset.card ≤ inst.G.edgeFinset.card + (Fintype.card V) ^ 2 ∧
    ∃ M_val : ℝ, ∑ e ∈ inst.G.edgeFinset, inst.c e < M_val ∧
      ∀ M_H, IsMaxWeightMatchingH inst M_val M_H →
        ((∃ M, inst.IsFeasibleWBM M) ↔
          (∀ g, inst.r g ≤ (inst.groupVertices g).card) ∧
            ((Fintype.card V : ℝ) - 1) * M_val < wbmRedMatchingWeight inst M_val M_H) ∧
        ((∃ M, inst.IsFeasibleWBM M) → inst.IsOptimalWBM (restrictToG inst.G M_H)) := by
  obtain ⟨hv, he⟩ := wbmRedGraph_size_bounds inst
  let M_val : ℝ := 1 + ∑ e ∈ inst.G.edgeFinset, inst.c e
  have hM : ∑ e ∈ inst.G.edgeFinset, inst.c e < M_val := by dsimp [M_val]; linarith
  exact ⟨hv, he, M_val, hM, fun M_H hmax ↦
    ⟨(lemma_feasibility inst hM).2 M_H hmax, fun hfeas ↦ lemma_optimality inst hM hfeas hmax⟩⟩

end WBMToMaxMatching

/-! ### 2. Sparse Contracted `f`-Factor Reduction and Theorem 4 (`thm:EC`) -/

section ContractedFFactor

variable {V : Type*} {ω : ℕ} [Fintype V]

/-- Contracted graph `H_c` on `V ⊕ Fin ω` (`main.tex:578-579`): contract each auxiliary set `S'_g`
into a single node `s'_g` adjacent to every vertex in `S_g`. -/
def wbmContractedGraph (inst : WBMInstance V ω) : SimpleGraph (V ⊕ Fin ω) :=
  extendedGraph inst.G (fun v g ↦ inst.group v = g)

/-- Degree upper bounds `b` on `H_c` (`main.tex:578`): `b(v) = 1` for `v ∈ V` and
`b(s'_g) = |S_g| - r_g` for each contracted group node `s'_g`. -/
def wbmContractedCap (inst : WBMInstance V ω) : V ⊕ Fin ω → ℕ
  | Sum.inl _ => 1
  | Sum.inr g => (inst.groupVertices g).card - inst.r g

/-- Edge weight function on `H_c`: `2M - c(e)` on `G`-edges and `M` on edges `{v, s'_g}`. -/
def wbmContractedWeight (inst : WBMInstance V ω) (M_val : ℝ) : Sym2 (V ⊕ Fin ω) → ℝ :=
  extendedWeight inst.c M_val

/-- Total weight of a subgraph `F_c` in `H_c`. -/
def wbmContractedSubgraphWeight (inst : WBMInstance V ω) (M_val : ℝ)
    (F_c : Finset (Sym2 (V ⊕ Fin ω))) : ℝ :=
  ∑ e ∈ F_c, wbmContractedWeight inst M_val e

/-- `F_c` is a maximum-weight upper-degree-bounded subgraph (`f`-factor) of `(H_c, b)`. -/
def IsMaxWeightFFactor (inst : WBMInstance V ω) (M_val : ℝ)
    (F_c : Finset (Sym2 (V ⊕ Fin ω))) : Prop :=
  IsUpperDegreeSubgraph (wbmContractedGraph inst) (wbmContractedCap inst) F_c ∧
    ∀ F', IsUpperDegreeSubgraph (wbmContractedGraph inst) (wbmContractedCap inst) F' →
      wbmContractedSubgraphWeight inst M_val F' ≤ wbmContractedSubgraphWeight inst M_val F_c

/-- Characterization of `IsMaxWeightFFactor`. -/
theorem isMaxWeightFFactor_iff (inst : WBMInstance V ω) (M_val : ℝ)
    (F_c : Finset (Sym2 (V ⊕ Fin ω))) :
    IsMaxWeightFFactor inst M_val F_c ↔
      IsUpperDegreeSubgraph (wbmContractedGraph inst) (wbmContractedCap inst) F_c ∧
        ∀ F', IsUpperDegreeSubgraph (wbmContractedGraph inst) (wbmContractedCap inst) F' →
          wbmContractedSubgraphWeight inst M_val F' ≤
            wbmContractedSubgraphWeight inst M_val F_c := by
  rfl

omit [Fintype V] in
/-- Sum formula for `wbmContractedSubgraphWeight`. -/
theorem wbmContractedSubgraphWeight_eq_sum (inst : WBMInstance V ω) (M_val : ℝ)
    (F_c : Finset (Sym2 (V ⊕ Fin ω))) :
    wbmContractedSubgraphWeight inst M_val F_c = ∑ e ∈ F_c, extendedWeight inst.c M_val e := by
  rfl

/-- Sparsity & capacity bounds of the contracted `f`-factor instance (`main.tex:579`):
`|V(H_c)| = n + ω`, `|E(H_c)| = m + n`, and total degree capacity `∑_x b(x) ≤ 2n`. -/
theorem wbmContractedGraph_bounds (inst : WBMInstance V ω)
    [DecidableRel (wbmContractedGraph inst).Adj] [DecidableRel inst.G.Adj] :
    Fintype.card (V ⊕ Fin ω) = Fintype.card V + ω ∧
    (wbmContractedGraph inst).edgeFinset.card = inst.G.edgeFinset.card + Fintype.card V ∧
    ∑ x : V ⊕ Fin ω, wbmContractedCap inst x ≤ 2 * Fintype.card V := by
  classical
  have hv : Fintype.card (V ⊕ Fin ω) = Fintype.card V + ω := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have he : (wbmContractedGraph inst).edgeFinset.card =
      inst.G.edgeFinset.card + Fintype.card V := by
    have hEq : (wbmContractedGraph inst).edgeFinset =
        inst.G.edgeFinset.image (Sym2.map Sum.inl) ∪
          Finset.univ.image (fun v : V ↦ s(Sum.inl v, Sum.inr (inst.group v))) := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_union]
      induction e using Sym2.inductionOn with
      | hf x y =>
        constructor
        · intro heG
          have hadj : (wbmContractedGraph inst).Adj x y :=
            (wbmContractedGraph inst).mem_edgeSet.1 heG
          cases x with
          | inl u =>
            cases y with
            | inl v =>
              have hG : inst.G.Adj u v := (extendedGraph_adj_inl_inl inst.G _ u v).1 hadj
              exact Or.inl (Finset.mem_image.2 ⟨s(u, v), SimpleGraph.mem_edgeFinset.2 hG, rfl⟩)
            | inr g =>
              have hg : inst.group u = g := (extendedGraph_adj_inl_inr inst.G _ u g).1 hadj
              subst hg
              exact Or.inr (Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩)
          | inr g =>
            cases y with
            | inl v =>
              have hg : inst.group v = g := (extendedGraph_adj_inr_inl inst.G _ g v).1 hadj
              subst hg
              exact Or.inr (Finset.mem_image.2 ⟨v, Finset.mem_univ v, Sym2.eq_swap⟩)
            | inr g' =>
              exact ((extendedGraph_not_adj_inr_inr inst.G _ g g') hadj).elim
        · rintro (h1 | h2)
          · obtain ⟨e0, he0, heq⟩ := Finset.mem_image.1 h1
            rw [← heq]
            induction e0 using Sym2.inductionOn with
            | hf u v =>
              exact (wbmContractedGraph inst).mem_edgeSet.2
                ((extendedGraph_adj_inl_inl inst.G _ u v).2 (SimpleGraph.mem_edgeFinset.1 he0))
          · obtain ⟨v, _, heq⟩ := Finset.mem_image.1 h2
            rw [← heq]
            exact (wbmContractedGraph inst).mem_edgeSet.2
              ((extendedGraph_adj_inl_inr inst.G _ v (inst.group v)).2 rfl)
    have hdisj : Disjoint (inst.G.edgeFinset.image (Sym2.map Sum.inl))
        (Finset.univ.image (fun v : V ↦ s(Sum.inl v, Sum.inr (inst.group v)))) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨e0, _, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨v, _, heq⟩ := Finset.mem_image.1 h2
      induction e0 using Sym2.inductionOn with
      | hf a b =>
        change _ = s(Sum.inl a, Sum.inl b) at heq
        rcases Sym2.eq_iff.1 heq with ⟨_, h⟩ | ⟨_, h⟩
        · exact Sum.inr_ne_inl h
        · exact Sum.inr_ne_inl h
    have hinj2 : Function.Injective (fun v : V ↦ s(Sum.inl v, Sum.inr (inst.group v))) := by
      intro u v heq
      rcases Sym2.eq_iff.1 heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact Sum.inl_injective h
      · exact (Sum.inl_ne_inr h).elim
    rw [hEq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
      Finset.card_image_of_injective _ hinj2, Finset.card_univ]
  have hcap : ∑ x : V ⊕ Fin ω, wbmContractedCap inst x ≤ 2 * Fintype.card V := by
    rw [Fintype.sum_sum_type]
    simp only [wbmContractedCap, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    have hsum_groups : ∑ g : Fin ω, (inst.groupVertices g).card = Fintype.card V := by
      have hpart : (Finset.univ : Finset (Fin ω)).biUnion inst.groupVertices = Finset.univ := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, WBMInstance.mem_groupVertices, true_and,
          iff_true]
        exact ⟨inst.group v, rfl⟩
      have hdisj : ((Finset.univ : Finset (Fin ω)) : Set (Fin ω)).PairwiseDisjoint
          inst.groupVertices := by
        intro g1 _ g2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact hne (((WBMInstance.mem_groupVertices inst).1 hv1).symm.trans
          ((WBMInstance.mem_groupVertices inst).1 hv2))
      rw [← Finset.card_biUnion hdisj, hpart, Finset.card_univ]
    have hle : ∑ g : Fin ω, ((inst.groupVertices g).card - inst.r g) ≤ Fintype.card V :=
      (Finset.sum_le_sum fun g _ ↦ Nat.sub_le _ _).trans hsum_groups.le
    omega
  exact ⟨hv, he, hcap⟩

/-- Exact equivalence between Weighted Budgeted Matching and the sparse contracted `f`-factor
instance `(wbmContractedGraph inst, wbmContractedCap inst)` (`main.tex:578-579`). -/
theorem wbm_contracted_fFactor_equiv (inst : WBMInstance V ω) [DecidableRel inst.G.Adj]
    {M_val : ℝ} (hM_large : ∑ e ∈ inst.G.edgeFinset, inst.c e < M_val) :
    ∀ F_c, IsMaxWeightFFactor inst M_val F_c →
      ((∃ M, inst.IsFeasibleWBM M) ↔
        (∀ g, inst.r g ≤ (inst.groupVertices g).card) ∧
          ((Fintype.card V : ℝ) - 1) * M_val < wbmContractedSubgraphWeight inst M_val F_c) ∧
      ((∃ M, inst.IsFeasibleWBM M) → inst.IsOptimalWBM (restrictToG inst.G F_c)) := by
  classical
  have hM_pos : 0 < M_val :=
    lt_of_le_of_lt (Finset.sum_nonneg fun e _ ↦ inst.c_nonneg e) hM_large
  have hext : ∀ M, inst.IsFeasibleWBM M →
      ∃ F_c, IsUpperDegreeSubgraph (wbmContractedGraph inst) (wbmContractedCap inst) F_c ∧
        wbmContractedSubgraphWeight inst M_val F_c =
          (Fintype.card V : ℝ) * M_val - inst.edgeWeight M := by
    intro M hM
    obtain ⟨hMmatch, hMgroups⟩ := (WBMInstance.isFeasibleWBM_iff _ _).1 hM
    obtain ⟨hM_edges, hM_pair⟩ := (isMatchingEdgeSet_iff _ _).1 hMmatch
    let unm : Finset V := Finset.univ \ coveredVertices M
    let F_c : Finset (Sym2 (V ⊕ Fin ω)) :=
      M.image (Sym2.map Sum.inl) ∪ unm.image (fun v ↦ s(Sum.inl v, Sum.inr (inst.group v)))
    have hFE : ∀ e ∈ F_c, e ∈ (wbmContractedGraph inst).edgeSet := by
      intro e he
      rcases Finset.mem_union.1 he with h1 | h2
      · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 h1
        induction e0 using Sym2.inductionOn with
        | hf a b =>
          exact (wbmContractedGraph inst).mem_edgeSet.2
            ((extendedGraph_adj_inl_inl inst.G _ a b).2 (inst.G.mem_edgeSet.1 (hM_edges _ he0)))
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 h2
        exact (wbmContractedGraph inst).mem_edgeSet.2
          ((extendedGraph_adj_inl_inr inst.G _ v (inst.group v)).2 rfl)
    have hdegV_eq :
        ∀ v : V, ∀ e1 ∈ F_c, ∀ e2 ∈ F_c, Sum.inl v ∈ e1 → Sum.inl v ∈ e2 → e1 = e2 := by
      intro v e1 h1F e2 h2F h1v h2v
      rcases Finset.mem_union.1 h1F with h1 | h1 <;> rcases Finset.mem_union.1 h2F with h2 | h2
      · obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.1 h2
        by_contra hne
        have hne' : a1 ≠ a2 := fun h ↦ hne (congrArg _ h)
        obtain ⟨v1, hv1, hEq1⟩ := Sym2.mem_map.1 h1v
        obtain ⟨v2, hv2, hEq2⟩ := Sym2.mem_map.1 h2v
        exact hM_pair ha1 ha2 hne' v (Sum.inl_injective hEq1 ▸ hv1) (Sum.inl_injective hEq2 ▸ hv2)
      · obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h2
        obtain ⟨v1, hv1, hEq1⟩ := Sym2.mem_map.1 h1v
        rcases Sym2.mem_iff.1 h2v with h | h
        · have hv : v = u := Sum.inl_injective h
          exact ((Finset.mem_sdiff.1 hu).2
            (mem_coveredVertices.2 ⟨a1, ha1, hv ▸ Sum.inl_injective hEq1 ▸ hv1⟩)).elim
        · exact (Sum.inl_ne_inr h).elim
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.1 h2
        obtain ⟨v2, hv2, hEq2⟩ := Sym2.mem_map.1 h2v
        rcases Sym2.mem_iff.1 h1v with h | h
        · have hv : v = u := Sum.inl_injective h
          exact ((Finset.mem_sdiff.1 hu).2
            (mem_coveredVertices.2 ⟨a2, ha2, hv ▸ Sum.inl_injective hEq2 ▸ hv2⟩)).elim
        · exact (Sum.inl_ne_inr h).elim
      · obtain ⟨u1, _, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨u2, _, rfl⟩ := Finset.mem_image.1 h2
        rcases Sym2.mem_iff.1 h1v with h1' | h1'
        · rcases Sym2.mem_iff.1 h2v with h2' | h2'
          · have hu : u1 = u2 := (Sum.inl_injective h1').symm.trans (Sum.inl_injective h2')
            rw [hu]
          · exact (Sum.inl_ne_inr h2').elim
        · exact (Sum.inl_ne_inr h1').elim
    have hdeg : ∀ x : V ⊕ Fin ω, (F_c.filter (fun e ↦ x ∈ e)).card ≤ wbmContractedCap inst x := by
      intro x
      cases x with
      | inl v =>
        exact Finset.card_le_one.2 fun e1 he1 e2 he2 ↦
          hdegV_eq v e1 (Finset.mem_filter.1 he1).1 e2 (Finset.mem_filter.1 he2).1
            (Finset.mem_filter.1 he1).2 (Finset.mem_filter.1 he2).2
      | inr g =>
        have hsub : F_c.filter (fun e ↦ Sum.inr g ∈ e) ⊆
            (inst.groupVertices g \ coveredVertices M).image
              (fun v ↦ s(Sum.inl v, Sum.inr (inst.group v))) := by
          intro e he
          have heF := (Finset.mem_filter.1 he).1
          have heg := (Finset.mem_filter.1 he).2
          rcases Finset.mem_union.1 heF with h1 | h2
          · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 h1
            obtain ⟨_, _, hEq⟩ := Sym2.mem_map.1 heg
            exact (Sum.inl_ne_inr hEq).elim
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h2
            rcases Sym2.mem_iff.1 heg with h | h
            · exact (Sum.inr_ne_inl h).elim
            · have hg : g = inst.group v := Sum.inr_injective h
              refine Finset.mem_image_of_mem _ (Finset.mem_sdiff.2
                ⟨(WBMInstance.mem_groupVertices inst).2 hg.symm, (Finset.mem_sdiff.1 hv).2⟩)
        have hUcard : (inst.groupVertices g \ coveredVertices M).card ≤
            (inst.groupVertices g).card - inst.r g := by
          have hsplit := Finset.card_inter_add_card_sdiff (inst.groupVertices g) (coveredVertices M)
          have hge := hMgroups g
          omega
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hUcard)
    have hrestrict : restrictToG inst.G F_c = M := by
      ext e
      rw [mem_restrictToG]
      constructor
      · rintro ⟨_, heF⟩
        rcases Finset.mem_union.1 heF with h1 | h2
        · obtain ⟨e0, he0, heq⟩ := Finset.mem_image.1 h1
          rwa [Sym2.map.injective Sum.inl_injective heq] at he0
        · obtain ⟨v, _, heq⟩ := Finset.mem_image.1 h2
          induction e using Sym2.inductionOn with
          | hf a b =>
            change _ = s(Sum.inl a, Sum.inl b) at heq
            rcases Sym2.eq_iff.1 heq with ⟨_, h⟩ | ⟨_, h⟩
            · exact (Sum.inr_ne_inl h).elim
            · exact (Sum.inr_ne_inl h).elim
      · intro heM
        exact ⟨hM_edges e heM, Finset.mem_union_left _ (Finset.mem_image_of_mem _ heM)⟩
    have hmatchAll : matchedOriginal F_c = Finset.univ := by
      ext v
      simp only [mem_matchedOriginal, Finset.mem_univ, iff_true, mem_coveredVertices]
      by_cases hv : v ∈ coveredVertices M
      · obtain ⟨e, heM, hve⟩ := mem_coveredVertices.1 hv
        exact ⟨e.map Sum.inl, Finset.mem_union_left _ (Finset.mem_image_of_mem _ heM),
          Sym2.mem_map.2 ⟨v, hve, rfl⟩⟩
      · exact ⟨s(Sum.inl v, Sum.inr (inst.group v)),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _
            (Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hv⟩)),
          Sym2.mem_mk_left _ _⟩
    have hwt := (extended_weight_eq inst.G _ inst.c M_val hFE hdegV_eq).2
    rw [hmatchAll, Finset.card_univ, hrestrict] at hwt
    refine ⟨F_c, (isUpperDegreeSubgraph_iff _ _ _).2 ⟨hFE, hdeg⟩, ?_⟩
    rw [wbmContractedSubgraphWeight_eq_sum, WBMInstance.edgeWeight_eq_sum]
    exact hwt
  have hfeas_of_gt : (∀ g, inst.r g ≤ (inst.groupVertices g).card) →
      ∀ F_c, IsUpperDegreeSubgraph (wbmContractedGraph inst) (wbmContractedCap inst) F_c →
      ((Fintype.card V : ℝ) - 1) * M_val < wbmContractedSubgraphWeight inst M_val F_c →
      (matchedOriginal F_c).card = Fintype.card V ∧
        inst.IsFeasibleWBM (restrictToG inst.G F_c) := by
    intro hr F_c hFc hgt
    obtain ⟨hFE, hdeg⟩ := (isUpperDegreeSubgraph_iff _ _ _).1 hFc
    have hdegV_eq :
        ∀ v : V, ∀ e1 ∈ F_c, ∀ e2 ∈ F_c, Sum.inl v ∈ e1 → Sum.inl v ∈ e2 → e1 = e2 :=
      fun v e1 he1 e2 he2 hv1 hv2 ↦
        Finset.card_le_one.1 (hdeg (Sum.inl v)) e1 (Finset.mem_filter.2 ⟨he1, hv1⟩) e2
          (Finset.mem_filter.2 ⟨he2, hv2⟩)
    obtain ⟨hmatchG, hwt⟩ := extended_weight_eq inst.G _ inst.c M_val hFE hdegV_eq
    have hcost_nn : 0 ≤ ∑ e ∈ restrictToG inst.G F_c, inst.c e :=
      Finset.sum_nonneg fun e _ ↦ inst.c_nonneg e
    have hcard_eq : (matchedOriginal F_c).card = Fintype.card V := by
      have hcard_le : (matchedOriginal F_c).card ≤ Fintype.card V := Finset.card_le_univ _
      by_contra hne
      have hlt_nat : (matchedOriginal F_c).card ≤ Fintype.card V - 1 := by omega
      have hle_real : ((matchedOriginal F_c).card : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
        have hposV : 1 ≤ Fintype.card V := by omega
        have : ((matchedOriginal F_c).card : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
          exact_mod_cast hlt_nat
        rw [Nat.cast_sub hposV, Nat.cast_one] at this
        exact this
      have hmul := mul_le_mul_of_nonneg_right hle_real hM_pos.le
      have hwt' : wbmContractedSubgraphWeight inst M_val F_c =
          ((matchedOriginal F_c).card : ℝ) * M_val - ∑ e ∈ restrictToG inst.G F_c, inst.c e := by
        rw [wbmContractedSubgraphWeight_eq_sum]; exact hwt
      linarith
    have hall : ∀ v : V, Sum.inl v ∈ coveredVertices F_c := fun v ↦
      mem_matchedOriginal.1 ((Finset.eq_univ_of_card _ hcard_eq) ▸ Finset.mem_univ v)
    refine ⟨hcard_eq, ?_⟩
    rw [WBMInstance.isFeasibleWBM_iff]
    refine ⟨hmatchG, fun g ↦ ?_⟩
    let U_g := inst.groupVertices g \ coveredVertices (restrictToG inst.G F_c)
    have hsub : U_g.image (fun v ↦ s(Sum.inl v, Sum.inr g)) ⊆
        F_c.filter (fun e ↦ Sum.inr g ∈ e) := by
      intro e he
      obtain ⟨v, hvU, rfl⟩ := Finset.mem_image.1 he
      have hvg : inst.group v = g :=
        (WBMInstance.mem_groupVertices inst).1 (Finset.mem_sdiff.1 hvU).1
      have hvNotG : v ∉ coveredVertices (restrictToG inst.G F_c) := (Finset.mem_sdiff.1 hvU).2
      obtain ⟨e', he'F, hve'⟩ := mem_coveredVertices.1 (hall v)
      have he'G := hFE e' he'F
      induction e' using Sym2.inductionOn with
      | hf x y =>
        have hadj : (wbmContractedGraph inst).Adj x y :=
          (wbmContractedGraph inst).mem_edgeSet.1 he'G
        cases x with
        | inl u =>
          cases y with
          | inl w =>
            exfalso
            apply hvNotG
            have hG : inst.G.Adj u w := (extendedGraph_adj_inl_inl inst.G _ u w).1 hadj
            refine mem_coveredVertices.2 ⟨s(u, w),
              mem_restrictToG.2 ⟨inst.G.mem_edgeSet.2 hG, he'F⟩, ?_⟩
            rcases Sym2.mem_iff.1 hve' with h | h
            · rw [Sum.inl_injective h]; exact Sym2.mem_mk_left _ _
            · rw [Sum.inl_injective h]; exact Sym2.mem_mk_right _ _
          | inr g' =>
            rcases Sym2.mem_iff.1 hve' with h | h
            · have hvEq : v = u := Sum.inl_injective h
              have hcr : inst.group u = g' := (extendedGraph_adj_inl_inr inst.G _ u g').1 hadj
              have hg' : g' = g := hcr.symm.trans (hvEq ▸ hvg)
              subst hg'
              exact Finset.mem_filter.2 ⟨hvEq ▸ he'F, Sym2.mem_mk_right _ _⟩
            · exact (Sum.inl_ne_inr h).elim
        | inr g' =>
          cases y with
          | inl w =>
            rcases Sym2.mem_iff.1 hve' with h | h
            · exact (Sum.inl_ne_inr h).elim
            · have hvEq : v = w := Sum.inl_injective h
              have hcr : inst.group w = g' := (extendedGraph_adj_inr_inl inst.G _ g' w).1 hadj
              have hg' : g' = g := hcr.symm.trans (hvEq ▸ hvg)
              subst hg'
              exact Finset.mem_filter.2
                ⟨by rw [hvEq]; rwa [Sym2.eq_swap] at he'F, Sym2.mem_mk_right _ _⟩
          | inr g'' =>
            exact ((extendedGraph_not_adj_inr_inr inst.G _ g' g'') hadj).elim
    have hinj : Function.Injective (fun v : V ↦ s(Sum.inl v, Sum.inr g)) := by
      intro a b heq
      rcases Sym2.eq_iff.1 heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact Sum.inl_injective h
      · exact (Sum.inl_ne_inr h).elim
    have hUcard : U_g.card ≤ (inst.groupVertices g).card - inst.r g := by
      calc
        U_g.card = (U_g.image (fun v ↦ s(Sum.inl v, Sum.inr g))).card :=
          (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (F_c.filter (fun e ↦ Sum.inr g ∈ e)).card := Finset.card_le_card hsub
        _ ≤ (inst.groupVertices g).card - inst.r g := hdeg (Sum.inr g)
    have hsplit : (inst.groupVertices g ∩ coveredVertices (restrictToG inst.G F_c)).card +
        U_g.card = (inst.groupVertices g).card := Finset.card_inter_add_card_sdiff _ _
    have hrg := hr g
    omega
  intro F_c hmax
  obtain ⟨hmax_deg, hmax_le⟩ := (isMaxWeightFFactor_iff _ _ _).1 hmax
  have hiff : (∃ M, inst.IsFeasibleWBM M) ↔
      (∀ g, inst.r g ≤ (inst.groupVertices g).card) ∧
        ((Fintype.card V : ℝ) - 1) * M_val < wbmContractedSubgraphWeight inst M_val F_c := by
    constructor
    · rintro ⟨M, hM⟩
      have hr : ∀ g, inst.r g ≤ (inst.groupVertices g).card := fun g ↦
        (((WBMInstance.isFeasibleWBM_iff _ _).1 hM).2 g).trans
          (Finset.card_le_card Finset.inter_subset_left)
      obtain ⟨F', hF'deg, hF'wt⟩ := hext M hM
      have hM_edges :=
        ((isMatchingEdgeSet_iff _ _).1 ((WBMInstance.isFeasibleWBM_iff _ _).1 hM).1).1
      have hcost_lt : inst.edgeWeight M < M_val := by
        rw [WBMInstance.edgeWeight_eq_sum]
        have hsub : M ⊆ inst.G.edgeFinset := fun e he ↦
          SimpleGraph.mem_edgeFinset.2 (hM_edges e he)
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ inst.c_nonneg e).trans_lt
          hM_large
      have hle := hmax_le F' hF'deg
      exact ⟨hr, by linarith⟩
    · rintro ⟨hr, hgt⟩
      exact ⟨restrictToG inst.G F_c, (hfeas_of_gt hr F_c hmax_deg hgt).2⟩
  refine ⟨hiff, fun hfeas ↦ ?_⟩
  obtain ⟨hr, hgt⟩ := hiff.1 hfeas
  obtain ⟨hcard_eq, hres_feas⟩ := hfeas_of_gt hr F_c hmax_deg hgt
  obtain ⟨hFE, hdeg⟩ := (isUpperDegreeSubgraph_iff _ _ _).1 hmax_deg
  have hdegV_eq :
      ∀ v : V, ∀ e1 ∈ F_c, ∀ e2 ∈ F_c, Sum.inl v ∈ e1 → Sum.inl v ∈ e2 → e1 = e2 :=
    fun v e1 he1 e2 he2 hv1 hv2 ↦
      Finset.card_le_one.1 (hdeg (Sum.inl v)) e1 (Finset.mem_filter.2 ⟨he1, hv1⟩) e2
        (Finset.mem_filter.2 ⟨he2, hv2⟩)
  have hwt := (extended_weight_eq inst.G _ inst.c M_val hFE hdegV_eq).2
  rw [hcard_eq] at hwt
  rw [WBMInstance.isOptimalWBM_iff]
  refine ⟨hres_feas, fun M' hM' ↦ ?_⟩
  obtain ⟨F', hF'deg, hF'wt⟩ := hext M' hM'
  have hle := hmax_le F' hF'deg
  have hwt' : wbmContractedSubgraphWeight inst M_val F_c =
      (Fintype.card V : ℝ) * M_val - inst.edgeWeight (restrictToG inst.G F_c) := by
    rw [wbmContractedSubgraphWeight_eq_sum, WBMInstance.edgeWeight_eq_sum]
    exact hwt
  linarith

/-- **Theorem 4 (`thm:EC`, `main.tex:179-182, 578-581`)**:
composing `lem:PEC-WBM` (`wpecToWBM`) with the contracted `f`-factor reduction
(`wbmContractedGraph`, `wbmContractedCap`) reduces any Weighted Partition Edge Cover instance on
`n` vertices, `m` edges, and `ω` groups to a single maximum-weight upper-degree-bounded subgraph
(`f`-factor) problem with:
1. `2n + ω + 1` vertices,
2. at most `m + 3n` edges,
3. total degree capacity `∑_x b(x) ≤ 4n` (giving `O(mn + n^2 log n)` time via Gabow's algorithm),
4. exact feasibility characterization (`∀ g, r_g ≤ |V_g|` and max `f`-factor weight
   `> (2n - 1) · M`), and
5. exact recovery of an optimal W-PEC edge cover `wbmToWPEC inst (restrictToG _ F_c)`. -/
theorem theorem_EC (inst : WPECInstance V ω)
    [DecidableRel (wbmContractedGraph (wpecToWBM inst)).Adj]
    [DecidableRel (wpecToWBM inst).G.Adj] [DecidableRel inst.G.Adj] :
    let wbm := wpecToWBM inst
    Fintype.card ((V ⊕ V) ⊕ Fin (ω + 1)) = 2 * Fintype.card V + ω + 1 ∧
    (wbmContractedGraph wbm).edgeFinset.card ≤ inst.G.edgeFinset.card + 3 * Fintype.card V ∧
    ∑ x : (V ⊕ V) ⊕ Fin (ω + 1), wbmContractedCap wbm x ≤ 4 * Fintype.card V ∧
    ∃ M_val : ℝ, ∑ e ∈ wbm.G.edgeFinset, wbm.c e < M_val ∧
      ∀ F_c, IsMaxWeightFFactor wbm M_val F_c →
        ((∃ F, inst.IsFeasibleEdgeCover F) ↔
          (∀ g, inst.r g ≤ (inst.groupVertices g).card) ∧
            ((2 * Fintype.card V : ℝ) - 1) * M_val <
              wbmContractedSubgraphWeight wbm M_val F_c) ∧
        ((∃ F, inst.IsFeasibleEdgeCover F) →
          inst.IsOptimalEdgeCover (wbmToWPEC inst (restrictToG wbm.G F_c))) := by
  intro wbm
  obtain ⟨hv, he, hcap⟩ := wbmContractedGraph_bounds wbm
  have h2n : Fintype.card (V ⊕ V) = 2 * Fintype.card V := by
    rw [Fintype.card_sum, two_mul]
  have hwe := wpecToWBM_card_edges_le inst
  let M_val : ℝ := 1 + ∑ e ∈ wbm.G.edgeFinset, wbm.c e
  have hM : ∑ e ∈ wbm.G.edgeFinset, wbm.c e < M_val := by dsimp [M_val]; linarith
  obtain ⟨_, hfeas_equiv, hopt_trans⟩ := lemma_PEC_WBM inst
  refine ⟨by omega, ?_, by omega, M_val, hM, fun F_c hmax ↦ ?_⟩
  · dsimp only [wbm] at he ⊢
    omega
  · obtain ⟨hiff_wbm, hopt_wbm⟩ := wbm_contracted_fFactor_equiv wbm hM F_c hmax
    have hcard_cast : (Fintype.card (V ⊕ V) : ℝ) = 2 * (Fintype.card V : ℝ) := by
      rw [h2n]; push_cast; ring
    rw [hcard_cast, wpecToWBM_r_le_groupVertices_iff inst] at hiff_wbm
    exact ⟨hfeas_equiv.trans hiff_wbm, fun hfeas ↦
      (hopt_trans _ (hopt_wbm (hfeas_equiv.1 hfeas))).1⟩

end ContractedFFactor

/-! ### 3. Non-Degenerate Non-Vacuity Witness (Figure 1 Instance, `main.tex:421-503`) -/

section Witness

private def fig1Weight (u v : Fin 6) : ℝ :=
  match u.val, v.val with
  | 0, 3 | 3, 0 => 11
  | 3, 1 | 1, 3 => 2
  | 1, 2 | 2, 1 => 5
  | 3, 4 | 4, 3 => 7
  | 2, 5 | 5, 2 => 6
  | 1, 5 | 5, 1 => 3
  | _, _ => 0

private theorem fig1Weight_symm (u v : Fin 6) : fig1Weight u v = fig1Weight v u := by
  fin_cases u <;> fin_cases v <;> rfl

private theorem fig1Weight_nonneg (u v : Fin 6) : 0 ≤ fig1Weight u v := by
  fin_cases u <;> fin_cases v <;> norm_num [fig1Weight]

/-- The 6-vertex, 3-group weighted graph from Figure 1 (`main.tex:421-503`):
vertices `0, 1, 2` in group 0 (`S_1`), `3, 4` in group 1 (`S_2`), `5` in group 2 (`S_3`),
with requirements `r_1 = r_2 = r_3 = 1` and edge weights `{11, 2, 5, 7, 6, 3}`. -/
def figure1WPECInstance : WPECInstance (Fin 6) 3 where
  G :=
    SimpleGraph.fromRel fun u v : Fin 6 ↦
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
      (u = 3 ∧ v = 4) ∨ (u = 2 ∧ v = 5) ∨ (u = 1 ∧ v = 5)
  c := Sym2.lift ⟨fig1Weight, fig1Weight_symm⟩
  c_nonneg := fun e ↦ by
    induction e using Sym2.inductionOn with
    | hf u v => exact fig1Weight_nonneg u v
  group v :=
    match v.val with
    | 0 | 1 | 2 => 0
    | 3 | 4 => 1
    | _ => 2
  r _ := 1

/-- Non-degenerate non-vacuity witness for Section 4 (`theorem_EC` / `lemma_PEC_WBM`): on the
6-vertex, 3-group instance of Figure 1, `{s(1, 3), s(1, 5)}` is a feasible edge cover of weight
`5`, guaranteeing feasibility of `wpecToWBM figure1WPECInstance` and existence of an optimal
edge cover. -/
theorem wpec_nonvacuity :
    figure1WPECInstance.IsFeasibleEdgeCover {s(1, 3), s(1, 5)} ∧
    figure1WPECInstance.edgeWeight {s(1, 3), s(1, 5)} = 5 ∧
    (∃ M', (wpecToWBM figure1WPECInstance).IsFeasibleWBM M') ∧
    ∃ F, figure1WPECInstance.IsOptimalEdgeCover F := by
  have h13 : s((1 : Fin 6), 3) ∈ figure1WPECInstance.G.edgeSet :=
    figure1WPECInstance.G.mem_edgeSet.2 ⟨by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have h15 : s((1 : Fin 6), 5) ∈ figure1WPECInstance.G.edgeSet :=
    figure1WPECInstance.G.mem_edgeSet.2
      ⟨by decide, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))⟩
  have hfeas : figure1WPECInstance.IsFeasibleEdgeCover {s(1, 3), s(1, 5)} := by
    rw [WPECInstance.isFeasibleEdgeCover_iff]
    refine ⟨fun e he ↦ ?_, fun g ↦ ?_⟩
    · rcases Finset.mem_insert.1 he with rfl | h
      · exact h13
      · rw [Finset.mem_singleton.1 h]; exact h15
    · fin_cases g
      · have h1 : (1 : Fin 6) ∈ figure1WPECInstance.groupVertices 0 ∩
            coveredVertices {s(1, 3), s(1, 5)} :=
          Finset.mem_inter.2 ⟨(WPECInstance.mem_groupVertices _).2 rfl,
            mem_coveredVertices.2 ⟨s(1, 3), Finset.mem_insert_self _ _, Sym2.mem_mk_left _ _⟩⟩
        exact Finset.one_le_card.2 ⟨1, h1⟩
      · have h3 : (3 : Fin 6) ∈ figure1WPECInstance.groupVertices 1 ∩
            coveredVertices {s(1, 3), s(1, 5)} :=
          Finset.mem_inter.2 ⟨(WPECInstance.mem_groupVertices _).2 rfl,
            mem_coveredVertices.2 ⟨s(1, 3), Finset.mem_insert_self _ _, Sym2.mem_mk_right _ _⟩⟩
        exact Finset.one_le_card.2 ⟨3, h3⟩
      · have h5 : (5 : Fin 6) ∈ figure1WPECInstance.groupVertices 2 ∩
            coveredVertices {s(1, 3), s(1, 5)} :=
          Finset.mem_inter.2 ⟨(WPECInstance.mem_groupVertices _).2 rfl,
            mem_coveredVertices.2 ⟨s(1, 5), Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
              Sym2.mem_mk_right _ _⟩⟩
        exact Finset.one_le_card.2 ⟨5, h5⟩
  have hne : (s((1 : Fin 6), 3) : Sym2 (Fin 6)) ≠ s(1, 5) := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨_, h35⟩ | ⟨h15', _⟩
    · exact absurd h35 (by decide)
    · exact absurd h15' (by decide)
  have hwt : figure1WPECInstance.edgeWeight {s(1, 3), s(1, 5)} = 5 := by
    rw [WPECInstance.edgeWeight_eq_sum, Finset.sum_pair hne]
    simp only [figure1WPECInstance, Sym2.lift_mk, fig1Weight]
    norm_num
  exact ⟨hfeas, hwt, (lemma_PEC_WBM figure1WPECInstance).2.1.1 ⟨_, hfeas⟩,
    figure1WPECInstance.exists_optimal_edgeCover ⟨_, hfeas⟩⟩

end Witness

end

end Papers.arxiv_2508_13055
