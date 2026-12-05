module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Flores, Elisenda Molina, Juan
   Tejada, "Measuring leadership and productivity in an organisational structure",
   arXiv:2508.00181, https://arxiv.org/abs/2508.00181v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00181.ConvexityExample
public import Papers.arxiv_2508_00181.LeadershipMeasure
public import Papers.arxiv_2508_00181.Productivity

/-!
# Compiling Counterexamples for Source Discrepancies

This module formalizes executable counterexamples on concrete finite organisational situations
(each satisfying the paper's standing assumption `2 ≤ Fintype.card N`, acyclic digraph, and
superadditive TU game) witnessing every substantive mathematical clarification documented under
`## Formalization Notes` in `Papers/arxiv_2508_00181/README.md`:

1. **Nonnegativity under superadditivity alone (`erratum_nonnegativity_of_superadditive`,
   L362, L403)**: on `Fin 2` with `{0 → 1}` and `TuGame.negWeightFinTwo`, both agents receive
   strictly negative Average Forest values (`-1 < 0`).
2. **Linearity domain with negative scalars (`erratum_linearity_negative_scalar`, L437–441)**: on
   `Fin 2`, `0 • S₁.game + (-1) • S₂.game` fails superadditivity.
3. **Theorem `\label{th:2}` necessity under non-additivity
   (`erratum_productivity_converse_nonadditive`, L598)**: on `Fin 4` with weakly connected non-QSC
   acyclic digraph `{0 → 1, 1 → 2, 3 → 2}` and convex, non-additive game `TuGame.unanimity {0, 1}`,
   maximum productivity `S.productivity = S.game Finset.univ` is still attained.
4. **Local digraph arc set omission (`erratum_rawLocalDigraph_invariance`, L870)**: on
   `fiveNodeDigraph` (`Fin 5`) with `convexityCounterGame`, deleting `(0, 2)` leaves both
   `localVertexFinset` and `rawLocalDigraph` at vertex `4` (`5` in 1-based indexing) unchanged
   while strictly decreasing `averageForest` at vertex `4` (`5` to `9 / 2`).
5. **Indirect subordinate reduction missing exclusion of direct competitors
   (`erratum_indirect_subordinate_reduction`, `\label{indirect-competitors-effect}` `(iv)`,
   L1076)**: on `Fin 3` with `{0 → 1, 1 → 2, 0 → 2}` and `TuGame.attachment`, deleting `(1, 2)`
   satisfies `1 ∉ IC(1, 2)` and `0 ∈ P(1) \ IC(1, 2)`, yet strictly increases `AF_0` (`3 / 2` to
   `2`).
6. **Dummy player quantification (`erratum_dummy_player_quantification`, L208)**: literal
   quantification over all coalitions `S ⊆ N` (including `i ∈ S`) rejects genuine dummy players
   with nonzero singleton worth, such as player `0` in `TuGame.unanimity {0}` on `Fin 2`.

## Main declarations

- `Papers.arxiv_2508_00181.erratum_nonnegativity_of_superadditive`
- `Papers.arxiv_2508_00181.erratum_linearity_negative_scalar`
- `Papers.arxiv_2508_00181.erratum_productivity_converse_nonadditive`
- `Papers.arxiv_2508_00181.erratum_rawLocalDigraph_invariance`
- `Papers.arxiv_2508_00181.erratum_indirect_subordinate_reduction`
- `Papers.arxiv_2508_00181.erratum_dummy_player_quantification`

## Source correspondence

Anchored to `Productivity.tex` (`arXiv:2508.00181`), L208,
L362/L403, L437–441, L598, L870, and L1076.

## Formalization Notes

See `## Formalization Notes` in `Papers/arxiv_2508_00181/README.md` for full collegial discussion
and cross-references.
-/

@[expose] public section

namespace Papers.arxiv_2508_00181

open Digraph Finset Relation GameTheory

section Counterexamples

private lemma isAcyclic_of_val_lt' {n : ℕ} {D : Digraph (Fin n)}
    (hlt : ∀ ⦃a b : Fin n⦄, D.Adj a b → a.val < b.val) : D.IsAcyclic := by
  have htr : ∀ ⦃a b : Fin n⦄, TransGen D.Adj a b → a.val < b.val := by
    intro a b hab
    induction hab with
    | single h => exact hlt h
    | tail _ h ih => exact lt_trans ih (hlt h)
  exact fun v hv ↦ Nat.lt_irrefl _ (htr hv)

/-- On `Fin 2` (`2 ≤ Fintype.card (Fin 2)`) with rooted tree `0 → 1` and additive (hence
superadditive) game `TuGame.negWeightFinTwo`, both agents have strictly negative Average Forest
values (`-1 < 0`). -/
theorem erratum_nonnegativity_of_superadditive :
    ∃ (S : OrgSituation (Fin 2)),
      2 ≤ Fintype.card (Fin 2) ∧
        S.averageForest 0 < 0 ∧ S.averageForest 1 < 0 := by
  let D : Digraph (Fin 2) := ofArcSet {(0, 1)}
  have hD_adj : ∀ a b : Fin 2, D.Adj a b ↔ a = 0 ∧ b = 1 := fun a b ↦ by
    simp [D]
  have hD_acyc : D.IsAcyclic := isAcyclic_of_val_lt' fun a b hab ↦ by
    obtain ⟨rfl, rfl⟩ := (hD_adj a b).mp hab
    decide
  have hD_out : D.IsOutForest := ⟨hD_acyc, fun u₁ u₂ v h₁ h₂ ↦
    ((hD_adj u₁ v).mp h₁).1.trans ((hD_adj u₂ v).mp h₂).1.symm⟩
  let S : OrgSituation (Fin 2) :=
    OrgSituation.ofDecidable D TuGame.negWeightFinTwo hD_acyc TuGame.isSuperadditive_negWeightFinTwo
  have hc0 : D.closedSuccessorsFinset 0 = {0, 1} := by
    ext x
    simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h; induction h with
      | refl => exact .inl rfl
      | @tail a b _ hab _ =>
        obtain ⟨_, rfl⟩ := (hD_adj a b).mp hab
        exact .inr rfl
    · rintro (rfl | rfl)
      · exact .refl
      · exact .single ((hD_adj 0 1).mpr ⟨rfl, rfl⟩)
  have hc1 : D.closedSuccessorsFinset 1 = {1} := by
    ext x
    simp only [mem_closedSuccessorsFinset, Finset.mem_singleton]
    constructor
    · intro h; induction h with
      | refl => rfl
      | @tail a b _ hab _ =>
        obtain ⟨h1, _⟩ := (hD_adj a b).mp hab
        fin_cases x <;> simp_all
    · rintro rfl; exact .refl
  have hout0 : D.outNeighborsFinset 0 = {1} := by
    ext x; fin_cases x <;> simp [mem_outNeighborsFinset, hD_adj]
  have hs1 : D.IsSink 1 := fun w hw ↦ absurd ((hD_adj 1 w).mp hw).1 (by decide)
  have h0 : S.averageForest 0 = -1 := by
    rw [OrgSituation.averageForest_of_isOutForest S hD_out, OrgSituation.marginalContribVec_def,
      marginalContribVec_def]
    simp only [S, OrgSituation.ofDecidable_digraph, OrgSituation.ofDecidable_game]
    rw [hc0, hout0, Finset.sum_singleton, hc1]
    have h01 : TuGame.negWeightFinTwo {0, 1} = -2 := by
      rw [TuGame.negWeightFinTwo_apply]
      norm_num
    have h1 : TuGame.negWeightFinTwo {1} = -1 := by
      rw [TuGame.negWeightFinTwo_apply]
      norm_num
    rw [h01, h1]
    norm_num
  have h1 : S.averageForest 1 = -1 := by
    rw [OrgSituation.averageForest_of_isOutForest S hD_out, OrgSituation.marginalContribVec_def]
    simp only [S, OrgSituation.ofDecidable_digraph, OrgSituation.ofDecidable_game]
    rw [marginalContribVec_of_isSink _ hs1, TuGame.negWeightFinTwo_apply, Finset.card_singleton]
    norm_num
  refine ⟨S, by decide, ?_, ?_⟩
  · rw [h0]; norm_num
  · rw [h1]; norm_num

/-- Two organisational situations on `Fin 2` (`2 ≤ Fintype.card (Fin 2)`) sharing the same acyclic
digraph whose linear combination `0 • S₁.game + (-1) • S₂.game` fails superadditivity. -/
theorem erratum_linearity_negative_scalar :
    ∃ (S₁ S₂ : OrgSituation (Fin 2)) (a b : ℝ),
      2 ≤ Fintype.card (Fin 2) ∧
        S₁.digraph = S₂.digraph ∧ ¬ (a • S₁.game + b • S₂.game).IsSuperadditive := by
  let D : Digraph (Fin 2) := ⊥
  have hD : D.IsAcyclic := fun _ h ↦ by
    obtain ⟨_, h', _⟩ := TransGen.head'_iff.mp h
    exact h'
  let T : Finset (Fin 2) := {0, 1}
  have hT : T.Nonempty := ⟨0, by simp [T]⟩
  let S₁ : OrgSituation (Fin 2) := OrgSituation.ofDecidable D 0 hD TuGame.isSuperadditive_zero
  let S₂ : OrgSituation (Fin 2) :=
    OrgSituation.ofDecidable D (TuGame.unanimity T hT) hD (TuGame.isSuperadditive_unanimity T hT)
  refine ⟨S₁, S₂, 0, -1, by decide, rfl, fun hsup ↦ ?_⟩
  have hle := hsup (Finset.disjoint_singleton.mpr (by decide : (0 : Fin 2) ≠ 1))
  have h01 : ({0} ∪ {1} : Finset (Fin 2)) = T := by decide
  have hvT : TuGame.unanimity T hT T = 1 := TuGame.unanimity_of_subset hT Finset.Subset.rfl
  have hv0 : TuGame.unanimity T hT {0} = 0 := TuGame.unanimity_of_not_subset hT (by decide)
  have hv1 : TuGame.unanimity T hT {1} = 0 := TuGame.unanimity_of_not_subset hT (by decide)
  simp only [S₁, S₂, OrgSituation.ofDecidable_game, zero_smul, zero_add, neg_smul, one_smul,
    TuGame.neg_apply, h01, hvT, hv0, hv1] at hle
  norm_num at hle

/-- On `Fin 4` (`2 ≤ Fintype.card (Fin 4)`) with weakly connected acyclic digraph
`{0 → 1, 1 → 2, 3 → 2}` (which has two sources `0` and `3` and is not quasi-strongly connected)
and the convex, non-additive game `TuGame.unanimity {0, 1}`, maximum productivity
`S.productivity = S.game Finset.univ` is still attained. -/
theorem erratum_productivity_converse_nonadditive :
    ∃ (S : OrgSituation (Fin 4)),
      2 ≤ Fintype.card (Fin 4) ∧
        (∀ a b : Fin 4, S.digraph.toWCC a = S.digraph.toWCC b) ∧
        ¬ S.digraph.IsQuasiStronglyConnected ∧
        S.game.IsConvex ∧
        ¬ S.game.IsAdditive ∧
        S.productivity = S.game Finset.univ := by
  let D : Digraph (Fin 4) := ofArcSet {(0, 1), (1, 2), (3, 2)}
  have hD_adj : ∀ a b : Fin 4, D.Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 2) := by
    intro a b; simp [D]
  have hD_acyc : D.IsAcyclic := by
    let ord : Fin 4 → ℕ := ![0, 1, 3, 2]
    have hord : ∀ ⦃a b : Fin 4⦄, D.Adj a b → ord a < ord b := by
      intro a b hab
      rcases (hD_adj a b).mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have htr : ∀ ⦃a b : Fin 4⦄, TransGen D.Adj a b → ord a < ord b := by
      intro a b hab
      induction hab with
      | single h => exact hord h
      | tail _ h ih => exact lt_trans ih (hord h)
    exact fun v hv ↦ Nat.lt_irrefl _ (htr hv)
  let T : Finset (Fin 4) := {0, 1}
  have hT : T.Nonempty := ⟨0, by simp [T]⟩
  let v : TuGame (Fin 4) ℝ := TuGame.unanimity T hT
  let S : OrgSituation (Fin 4) :=
    OrgSituation.ofDecidable D v hD_acyc (TuGame.isSuperadditive_unanimity T hT)
  have hD_wc : ∀ a b : Fin 4, D.toWCC a = D.toWCC b := by
    intro a b
    have h01 : D.toWCC 0 = D.toWCC 1 := toWCC_eq_of_adj ((hD_adj 0 1).mpr (.inl ⟨rfl, rfl⟩))
    have h12 : D.toWCC 1 = D.toWCC 2 := toWCC_eq_of_adj ((hD_adj 1 2).mpr (.inr (.inl ⟨rfl, rfl⟩)))
    have h32 : D.toWCC 3 = D.toWCC 2 := toWCC_eq_of_adj ((hD_adj 3 2).mpr (.inr (.inr ⟨rfl, rfl⟩)))
    fin_cases a <;> fin_cases b <;> simp [h01, h12, h32]
  have hD_nqsc : ¬ D.IsQuasiStronglyConnected := by
    rw [hD_acyc.isQuasiStronglyConnected_iff_card_sources_eq_one]
    have hsrc : D.sourceFinset = {0, 3} := by
      ext x
      simp only [mem_sourceFinset, isSource_iff, Finset.mem_insert, Finset.mem_singleton]
      fin_cases x
      · exact ⟨fun _ ↦ .inl rfl, fun _ u hu ↦ by fin_cases u <;> simp [hD_adj] at hu⟩
      · exact ⟨fun h ↦ absurd ((hD_adj 0 1).mpr (.inl ⟨rfl, rfl⟩)) (h 0), fun h ↦ by simp at h⟩
      · exact ⟨fun h ↦ absurd ((hD_adj 1 2).mpr (.inr (.inl ⟨rfl, rfl⟩))) (h 1),
          fun h ↦ by simp at h⟩
      · exact ⟨fun _ ↦ .inr rfl, fun _ u hu ↦ by fin_cases u <;> simp [hD_adj] at hu⟩
    rw [hsrc, Finset.card_pair (by decide)]
    norm_num
  have hv_nadd : ¬ v.IsAdditive := by
    intro hadd
    have heq := hadd (Finset.disjoint_singleton.mpr (by decide : (0 : Fin 4) ≠ 1))
    have h01 : ({0} ∪ {1} : Finset (Fin 4)) = T := by decide
    have hvT : v T = 1 := TuGame.unanimity_of_subset hT Finset.Subset.rfl
    have hv0 : v {0} = 0 := TuGame.unanimity_of_not_subset hT (by decide)
    have hv1 : v {1} = 0 := TuGame.unanimity_of_not_subset hT (by decide)
    rw [h01, hvT, hv0, hv1] at heq
    norm_num at heq
  have hprod : S.productivity = S.game Finset.univ := by
    rw [OrgSituation.productivity_eq_univ_iff_forall_forest]
    intro F hF
    have hF_max := mem_maximalSpanningOutForestFinset.mp hF
    have hF_out := hF_max.isOutForest
    have h0_src : F.IsSource 0 :=
      (hF_max.isSource_iff hD_acyc 0).mpr fun u hu ↦ by fin_cases u <;> simp [hD_adj] at hu
    have h0_mem : (0 : Fin 4) ∈ F.sourceFinset := mem_sourceFinset.mpr h0_src
    have h1_nsD : ¬ D.IsSource 1 := fun hs ↦ hs 0 ((hD_adj 0 1).mpr (.inl ⟨rfl, rfl⟩))
    have h1_nsF : ¬ F.IsSource 1 := (hF_max.isSource_iff hD_acyc 1).not.mpr h1_nsD
    have h1_ex : ∃ u : Fin 4, F.Adj u 1 := by
      by_contra hnone; push Not at hnone; exact h1_nsF hnone
    obtain ⟨u, hu1⟩ := h1_ex
    have hu0 : u = 0 := by
      have hu1D := hF_max.le hu1
      rcases (hD_adj u 1).mp hu1D with ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · rfl
      · simp at h2
      · simp at h2
    have h01F : F.Adj 0 1 := hu0 ▸ hu1
    have hT_sub : T ⊆ F.closedSuccessorsFinset 0 := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_closedSuccessorsFinset]
      rcases hx with rfl | rfl
      · exact .refl
      · exact .single h01F
    have h_other : ∀ r ∈ F.sourceFinset.erase 0, v (F.closedSuccessorsFinset r) = 0 := by
      intro r hr
      refine TuGame.unanimity_of_not_subset hT fun hsub ↦ ?_
      have h0r : (0 : Fin 4) ∈ F.closedSuccessorsFinset r := hsub (by simp [T])
      have hdisj := hF_out.pairwiseDisjoint_closedSuccessorsFinset_sourceFinset
        (mem_sourceFinset.mpr h0_src) (Finset.mem_of_mem_erase hr)
        (Finset.ne_of_mem_erase hr).symm
      exact Finset.disjoint_left.mp hdisj (self_mem_closedSuccessorsFinset F 0) h0r
    have hv0 : v (F.closedSuccessorsFinset 0) = 1 := TuGame.unanimity_of_subset hT hT_sub
    have hvu : v Finset.univ = 1 := TuGame.unanimity_of_subset hT (Finset.subset_univ T)
    change ∑ r ∈ F.sourceFinset, v (F.closedSuccessorsFinset r) = v Finset.univ
    rw [← Finset.add_sum_erase F.sourceFinset (fun r ↦ v (F.closedSuccessorsFinset r)) h0_mem,
      Finset.sum_eq_zero h_other, add_zero, hv0, hvu]
  exact ⟨S, by decide, hD_wc, hD_nqsc, TuGame.isConvex_unanimity T hT, hv_nadd, hprod⟩

/-- On `fiveNodeDigraph` (`Fin 5`, `2 ≤ 5`) with `convexityCounterGame`, deleting `(0, 2)` leaves
both the local vertex set `localVertexFinset` and the literal arc set `rawLocalDigraph` at vertex
`4` (`5` in 1-based indexing) unchanged, while `averageForest` strictly decreases from `5` to
`9 / 2`. -/
theorem erratum_rawLocalDigraph_invariance :
    let S : OrgSituation (Fin 5) :=
      OrgSituation.ofDecidable fiveNodeDigraph convexityCounterGame
        isAcyclic_fiveNodeDigraph isSuperadditive_convexityCounterGame
    2 ≤ Fintype.card (Fin 5) ∧
      S.digraph.Adj 0 2 ∧
      localVertexFinset S.digraph 4 = localVertexFinset (S.digraph.deleteArc 0 2) 4 ∧
      rawLocalDigraph S.digraph 4 = rawLocalDigraph (S.digraph.deleteArc 0 2) 4 ∧
      averageForest (S.digraph.deleteArc 0 2) S.game 4 < S.averageForest 4 := by
  let S : OrgSituation (Fin 5) :=
    OrgSituation.ofDecidable fiveNodeDigraph convexityCounterGame
      isAcyclic_fiveNodeDigraph isSuperadditive_convexityCounterGame
  have hss : fiveNodeDigraph.strictSuccessorsFinset 4 = {1, 2, 3} := by
    ext x
    simp only [mem_strictSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
    have h43 : fiveNodeDigraph.Adj 4 3 := by simp
    have h31 : fiveNodeDigraph.Adj 3 1 := by simp
    have h32 : fiveNodeDigraph.Adj 3 2 := by simp
    constructor
    · intro h4x
      induction h4x with
      | @single y h4y =>
        fin_cases y <;> simp at h4y ; simp
      | @tail a b _ hab ih =>
        rcases ih with rfl | rfl | rfl
        · fin_cases b <;> simp at hab ; simp
        · fin_cases b <;> simp at hab
        · fin_cases b <;> simp at hab <;> simp
    · rintro (rfl | rfl | rfl)
      · exact (TransGen.single h43).tail h31
      · exact (TransGen.single h43).tail h32
      · exact .single h43
  have hss' : (fiveNodeDigraph.deleteArc 0 2).strictSuccessorsFinset 4 = {1, 2, 3} := by
    ext x
    simp only [mem_strictSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
    have h43 : (fiveNodeDigraph.deleteArc 0 2).Adj 4 3 := by simp [deleteArc_adj]
    have h31 : (fiveNodeDigraph.deleteArc 0 2).Adj 3 1 := by simp [deleteArc_adj]
    have h32 : (fiveNodeDigraph.deleteArc 0 2).Adj 3 2 := by simp [deleteArc_adj]
    constructor
    · intro h4x
      have h4xD := TransGen.mono (fiveNodeDigraph.deleteArc_le 0 2) _ _ h4x
      rw [← mem_strictSuccessorsFinset, hss] at h4xD
      simpa using h4xD
    · rintro (rfl | rfl | rfl)
      · exact (TransGen.single h43).tail h31
      · exact (TransGen.single h43).tail h32
      · exact .single h43
  have hcs : fiveNodeDigraph.closedSuccessorsFinset 4 = {1, 2, 3, 4} := by
    ext x
    rw [mem_closedSuccessorsFinset, reflTransGen_iff_eq_or_transGen, ← mem_strictSuccessorsFinset,
      hss]
    fin_cases x <;> simp
  have hcs' : (fiveNodeDigraph.deleteArc 0 2).closedSuccessorsFinset 4 = {1, 2, 3, 4} := by
    ext x
    rw [mem_closedSuccessorsFinset, reflTransGen_iff_eq_or_transGen, ← mem_strictSuccessorsFinset,
      hss']
    fin_cases x <;> simp
  have hloc :
      localVertexFinset fiveNodeDigraph 4 =
        localVertexFinset (fiveNodeDigraph.deleteArc 0 2) 4 := by
    ext v
    simp only [localVertexFinset_def, Finset.mem_union, Finset.mem_biUnion,
      mem_inNeighborsFinset, hss, hss', hcs, hcs']
    fin_cases v <;> simp [deleteArc_adj]
  have hraw :
      rawLocalDigraph fiveNodeDigraph 4 = rawLocalDigraph (fiveNodeDigraph.deleteArc 0 2) 4 := by
    ext u v
    change ((fiveNodeDigraph.Adj u v ∧ u ∈ fiveNodeDigraph.closedSuccessorsFinset 4 ∧
        v ∈ fiveNodeDigraph.closedSuccessorsFinset 4) ∨
        ((∃ w ∈ fiveNodeDigraph.strictSuccessorsFinset 4, fiveNodeDigraph.Adj u w) ∧
          v ∈ fiveNodeDigraph.strictSuccessorsFinset 4)) ↔
      (((fiveNodeDigraph.deleteArc 0 2).Adj u v ∧
          u ∈ (fiveNodeDigraph.deleteArc 0 2).closedSuccessorsFinset 4 ∧
          v ∈ (fiveNodeDigraph.deleteArc 0 2).closedSuccessorsFinset 4) ∨
        ((∃ w ∈ (fiveNodeDigraph.deleteArc 0 2).strictSuccessorsFinset 4,
            (fiveNodeDigraph.deleteArc 0 2).Adj u w) ∧
          v ∈ (fiveNodeDigraph.deleteArc 0 2).strictSuccessorsFinset 4))
    rw [hss, hss', hcs, hcs']
    fin_cases u <;> fin_cases v <;> simp [deleteArc_adj]
  refine ⟨by decide, by simp, hloc, hraw, ?_⟩
  simpa [S, OrgSituation.averageForest_def] using
    averageForest_fiveNodeDigraph_convexityCounterGame_gt

/-- Without excluding `k ∈ directCompetitors S.digraph i₀ j₀`, a strict predecessor
`k ∈ S.digraph.strictPredecessorsFinset i₀ \ indirectCompetitors S.digraph i₀ j₀` can strictly
gain under deleting `(i₀, j₀)` on `Fin 3` (`{(0, 1), (1, 2), (0, 2)}` with `TuGame.attachment`,
deleting `(1, 2)` and evaluating at `k = 0`). -/
theorem erratum_indirect_subordinate_reduction :
    ∃ (S : OrgSituation (Fin 3)) (i₀ j₀ k : Fin 3),
      2 ≤ Fintype.card (Fin 3) ∧
        S.game.IsConvex ∧
        S.digraph.Adj i₀ j₀ ∧
        i₀ ∉ indirectCompetitors S.digraph i₀ j₀ ∧
        k ∈ S.digraph.strictPredecessorsFinset i₀ ∧
        k ∉ indirectCompetitors S.digraph i₀ j₀ ∧
        S.averageForest k < averageForest (S.digraph.deleteArc i₀ j₀) S.game k := by
  let D : Digraph (Fin 3) := ofArcSet {(0, 1), (1, 2), (0, 2)}
  let Fa : Digraph (Fin 3) := ofArcSet {(0, 1)} ⊔ ofArcSet {(0, 2)}
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨hD, -, hFa_out, hFa_mc, -, -, hAF_D, -⟩ := averageForest_tri_attachment h01 h02 h12
  let S : OrgSituation (Fin 3) := OrgSituation.ofDecidable D TuGame.attachment hD
    TuGame.isSuperadditive_attachment
  have h1_not_ic : (1 : Fin 3) ∉ indirectCompetitors D 1 2 := by
    rw [mem_indirectCompetitors]
    rintro ⟨p, hp1, hp2, h1p⟩
    simp only [D, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hp2
    have hp0 : p = 0 := by omega
    subst hp0
    exact hD 0 (TransGen.head (by simp) h1p)
  have h0_not_ic : (0 : Fin 3) ∉ indirectCompetitors D 1 2 := by
    rw [mem_indirectCompetitors]
    rintro ⟨p, hp1, hp2, h0p⟩
    simp only [D, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hp2
    have hp0 : p = 0 := by omega
    subst hp0
    exact hD 0 h0p
  have hdel_eq : D.deleteArc 1 2 = Fa := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [D, Fa, deleteArc_adj]
  have hAF_del : averageForest (D.deleteArc 1 2) TuGame.attachment 0 = 2 := by
    rw [hdel_eq, averageForest_of_isOutForest hFa_out, hFa_mc]
  refine ⟨S, 1, 2, 0, by decide, TuGame.isConvex_attachment, by simp [S, D], h1_not_ic,
    mem_strictPredecessorsFinset.mpr (.single (by simp [S, D])), h0_not_ic, ?_⟩
  change averageForest D TuGame.attachment 0 < averageForest (D.deleteArc 1 2) TuGame.attachment 0
  rw [hAF_D, hAF_del]
  norm_num

/-- Quantifying `v (insert i Q) = v Q + v {i}` over all `Q : Finset N` (including `i ∈ Q`)
rejects genuine dummy players with nonzero singleton worth (such as `0` in `TuGame.unanimity {0}`
on `Fin 2`). -/
theorem erratum_dummy_player_quantification :
    ∃ (v : TuGame (Fin 2) ℝ) (i : Fin 2),
      2 ≤ Fintype.card (Fin 2) ∧
        v.IsSuperadditive ∧
        v.IsDummyPlayer i ∧
        ¬ (∀ Q : Finset (Fin 2), v (insert i Q) = v Q + v {i}) := by
  let T : Finset (Fin 2) := {0}
  have hT : T.Nonempty := ⟨0, by simp [T]⟩
  let v : TuGame (Fin 2) ℝ := TuGame.unanimity T hT
  refine ⟨v, 0, by decide, TuGame.isSuperadditive_unanimity T hT, ?_, ?_⟩
  · rw [TuGame.isDummyPlayer_iff]
    intro Q h0Q
    have hv0 : v {0} = 1 := TuGame.unanimity_of_subset hT (by simp [T])
    by_cases h : T ⊆ Q
    · exfalso; exact h0Q (h (by simp [T]))
    · have hsub : T ⊆ insert 0 Q := by simp [T]
      rw [TuGame.unanimity_of_subset hT hsub, TuGame.unanimity_of_not_subset hT h, hv0, zero_add]
  · intro hall
    have heq := hall {0}
    have hv0 : v {0} = 1 := TuGame.unanimity_of_subset hT (by simp [T])
    simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (0 : Fin 2)), hv0] at heq
    norm_num at heq

end Counterexamples

end Papers.arxiv_2508_00181
