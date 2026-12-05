module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Gregory Gutin, Xiangzhou Liu,
   Anders Yeo, Yacong Zhou, "Feedback vertex sets of digraphs with bounded maximum degree",
   arXiv:2512.01676 (v1), https://arxiv.org/abs/2512.01676. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.FeedbackVertexSet
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.Linarith

/-!
# Tightness Constructions and Lower Bounds for Bounded-Degree Feedback Vertex Sets

This module constructs all five finite tightness witnesses and the infinite odd-cycle exception
family from Ai, Gutin, Liu, Yeo, and Zhou (`arXiv:2512.01676v1`), verifying their exact degrees,
structural properties, feedback vertex numbers, and resulting lower bounds on
`Digraph.orientedMaxDegreeFvsSup`:

1. `orgraph4Witness` (`Fin 7`, 2-regular oriented): `Δ = 4`, `fvs = 3`, `3 / 7 ≤ f(4)`.
2. `digraph4Witness` (`Fin 5`, non-symmetric): loopless, connected, `Δ = 4`, `fvs = 2`.
3. `orgraph5Witness` (`Fin 6`, tournament): `Δ = 5`, `fvs = 3`, `1 / 2 ≤ f(5)`.
4. `digraph5Witness` (`Fin 6`, digraph): loopless, connected, `Δ = 5`, `fvs = 4`.
5. `paleyT7` (`Fin 7`, Paley tournament): 3-regular, `Δ = 6`, `fvs = 4`, `4 / 7 ≤ f(6)`.
6. Bidirected odd cycles `(SimpleGraph.cycleGraph (2 * k + 3)).toDigraph`: loopless, symmetric,
   connected, `Δ = 4`, and `fvs = k + 2 > (2 * k + 3) / 2`.

## Main declarations

- Order-7 2-regular oriented graph: `orgraph4Witness`, `orgraph4Witness_isOriented`,
  `orgraph4Witness_isRegularOfDegree`, `orgraph4Witness_maxTotalDegree`, `orgraph4Witness_fvs`,
  `three_sevenths_le_orientedMaxDegreeFvsSup_four`
- Order-5 non-symmetric digraph: `digraph4Witness`, `digraph4Witness_isLoopless`,
  `digraph4Witness_connected`, `digraph4Witness_maxTotalDegree`, `digraph4Witness_not_symmetric`,
  `digraph4Witness_fvs`
- Order-6 tournament: `orgraph5Witness`, `orgraph5Witness_isOriented`,
  `orgraph5Witness_maxTotalDegree`, `orgraph5Witness_fvs`,
  `one_half_le_orientedMaxDegreeFvsSup_five`
- Order-6 digraph: `digraph5Witness`, `digraph5Witness_isLoopless`, `digraph5Witness_connected`,
  `digraph5Witness_maxTotalDegree`, `digraph5Witness_fvs`
- Paley tournament `T₇`: `paleyT7`, `paleyT7_isOriented`, `paleyT7_isRegularOfDegree`,
  `paleyT7_maxTotalDegree`, `paleyT7_fvs`, `four_sevenths_le_orientedMaxDegreeFvsSup_six`
- Odd-cycle exception family: `cycleGraph_odd_toDigraph_isLoopless`,
  `cycleGraph_odd_toDigraph_isSymmetric`, `cycleGraph_odd_toDigraph_connected`,
  `cycleGraph_odd_toDigraph_maxTotalDegree`, `cycleGraph_odd_toDigraph_fvs`,
  `half_lt_cycleGraph_odd_toDigraph_fvs`

## Source correspondence

- `main-2.tex` (`arXiv:2512.01676v1`): Figures `\label{orgraph4}`, and Section
  `\label{4direct}` / Theorem `\label{thm:fvs4di}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_01676

open Finset Function Relation

/-! ### Helper Lemmas for Finite Witnesses -/

section Helpers

private lemma feedbackVertexNumber_le_card_of_rank {V : Type*} [Finite V] {D : Digraph V}
    (S : Finset V) (rank : V → ℕ)
    (hrank : ∀ a b : V, a ∉ S → b ∉ S → D.Adj a b → rank a < rank b) :
    D.feedbackVertexNumber ≤ S.card :=
  Digraph.feedbackVertexNumber_le_card_of_isFeedbackVertexSet <| by
    rw [Digraph.isFeedbackVertexSet_iff]
    intro v hvv
    have htrans : ∀ {a b : ((S : Set V)ᶜ : Set V)},
        TransGen (D.induce (S : Set V)ᶜ).Adj a b → rank a.1 < rank b.1 := by
      intro a b hab
      induction hab with
      | @single y h => exact hrank _ _ a.2 y.2 (Digraph.induce_adj.mp h)
      | @tail y z _ h ih => exact ih.trans (hrank _ _ y.2 z.2 (Digraph.induce_adj.mp h))
    exact lt_irrefl _ (htrans hvv)

private lemma not_isFeedbackVertexSet_of_twoCycle {V : Type*} {D : Digraph V} {S : Set V}
    {a b : V} (ha : a ∉ S) (hb : b ∉ S) (hab : D.Adj a b) (hba : D.Adj b a) :
    ¬ D.IsFeedbackVertexSet S := fun hS ↦ by
  have h1 : (D.induce Sᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ := Digraph.induce_adj.mpr hab
  have h2 : (D.induce Sᶜ).Adj ⟨b, hb⟩ ⟨a, ha⟩ := Digraph.induce_adj.mpr hba
  exact Digraph.isFeedbackVertexSet_iff.mp hS ⟨a, ha⟩ ((TransGen.single h1).tail h2)

private lemma not_isFeedbackVertexSet_of_threeCycle {V : Type*} {D : Digraph V} {S : Set V}
    {a b c : V} (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S)
    (hab : D.Adj a b) (hbc : D.Adj b c) (hca : D.Adj c a) :
    ¬ D.IsFeedbackVertexSet S := fun hS ↦ by
  have h1 : (D.induce Sᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ := Digraph.induce_adj.mpr hab
  have h2 : (D.induce Sᶜ).Adj ⟨b, hb⟩ ⟨c, hc⟩ := Digraph.induce_adj.mpr hbc
  have h3 : (D.induce Sᶜ).Adj ⟨c, hc⟩ ⟨a, ha⟩ := Digraph.induce_adj.mpr hca
  exact Digraph.isFeedbackVertexSet_iff.mp hS ⟨a, ha⟩ (((TransGen.single h1).tail h2).tail h3)

private lemma subset_pair_of_ncard_le_two {V : Type*} [Finite V] [Nonempty V] {S : Set V}
    (h : S.ncard ≤ 2) : ∃ x y : V, S ⊆ {x, y} := by
  classical
  let F : Finset V := (Set.toFinite S).toFinset
  have hF_card : F.card = S.ncard := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hcard : F.card ≤ 2 := hF_card.trans_le h
  rcases Nat.le_succ_iff.mp hcard with hle1 | h2
  · rcases Nat.le_succ_iff.mp hle1 with h0 | h1
    · have hempty : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
      refine ⟨Classical.arbitrary V, Classical.arbitrary V, fun v hv ↦ ?_⟩
      have hv' : v ∈ F := (Set.Finite.mem_toFinset _).mpr hv
      rw [hempty] at hv'; simp at hv'
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      refine ⟨a, a, fun v hv ↦ ?_⟩
      have hv' : v ∈ F := (Set.Finite.mem_toFinset _).mpr hv
      rw [ha] at hv'; simp [Finset.mem_singleton.mp hv']
  · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp h2
    refine ⟨a, b, fun v hv ↦ ?_⟩
    have hv' : v ∈ F := (Set.Finite.mem_toFinset _).mpr hv
    rw [hab] at hv'; simpa [Finset.mem_insert, Finset.mem_singleton] using hv'

private lemma maxTotalDegree_eq_of_le_and_witness {V : Type*} [Fintype V] {D : Digraph V}
    {m : ℕ} (v₀ : V) (hle : ∀ v : V, D.totalDegree v ≤ m) (heq : D.totalDegree v₀ = m) :
    D.maxTotalDegree = m :=
  le_antisymm (Digraph.maxTotalDegree_le_iff.mpr hle) (heq ▸ D.totalDegree_le_maxTotalDegree v₀)

private lemma maxTotalDegree_of_isRegularOfDegree {V : Type*} [Fintype V] (v₀ : V)
    {D : Digraph V} {d : ℕ} (hreg : D.IsRegularOfDegree d) : D.maxTotalDegree = 2 * d := by
  have hdeg : ∀ v : V, D.totalDegree v = 2 * d := fun v ↦ by
    rw [Digraph.totalDegree_def, hreg.outDegree_eq v, hreg.inDegree_eq v, two_mul]
  exact maxTotalDegree_eq_of_le_and_witness v₀ (fun v ↦ (hdeg v).le) (hdeg v₀)

private lemma maxTotalDegree_of_filter_le {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] {m : ℕ} (v₀ : V)
    (hle : ∀ v : V, #(Finset.univ.filter (D.Adj v ·)) + #(Finset.univ.filter (D.Adj · v)) ≤ m)
    (heq : #(Finset.univ.filter (D.Adj v₀ ·)) + #(Finset.univ.filter (D.Adj · v₀)) = m) :
    D.maxTotalDegree = m := by
  have htd : ∀ v : V, D.totalDegree v =
      #(Finset.univ.filter (D.Adj v ·)) + #(Finset.univ.filter (D.Adj · v)) := fun v ↦ by
    rw [Digraph.totalDegree_def, Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  exact maxTotalDegree_eq_of_le_and_witness v₀
    (fun v ↦ (htd v).symm ▸ hle v) ((htd v₀).symm ▸ heq)

private lemma isRegularOfDegree_of_card_filter {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] {d : ℕ}
    (h : ∀ v : V, #(Finset.univ.filter (D.Adj v ·)) = d ∧ #(Finset.univ.filter (D.Adj · v)) = d) :
    D.IsRegularOfDegree d := fun v ↦ by
  rw [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]; exact h v

private lemma three_le_fvs_of_pair_hits_threeCycle {V : Type*} [Finite V] [Nonempty V]
    {D : Digraph V}
    (htri : ∀ x y : V, ∃ a b c : V,
      a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ c ≠ x ∧ c ≠ y ∧ D.Adj a b ∧ D.Adj b c ∧ D.Adj c a) :
    3 ≤ D.feedbackVertexNumber := by
  obtain ⟨S, hS, hScard⟩ := D.exists_isFeedbackVertexSet_ncard_eq
  by_contra hlt
  obtain ⟨x, y, hxy⟩ := subset_pair_of_ncard_le_two (by omega : S.ncard ≤ 2)
  obtain ⟨a, b, c, hax, hay, hbx, hby, hcx, hcy, hab, hbc, hca⟩ := htri x y
  exact not_isFeedbackVertexSet_of_threeCycle
    (fun h ↦ (hxy h).elim hax hay) (fun h ↦ (hxy h).elim hbx hby)
    (fun h ↦ (hxy h).elim hcx hcy) hab hbc hca hS

private lemma two_le_inter_of_clique {V : Type*} [Finite V] [DecidableEq V]
    {D : Digraph V} {S : Set V} (hS : D.IsFeedbackVertexSet S) (A : Finset V) (hA : A.card = 3)
    (hcyc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → D.Adj a b) :
    2 ≤ (A ∩ (Set.toFinite S).toFinset).card := by
  have hdiff : (A \ (Set.toFinite S).toFinset).card ≤ 1 := by
    by_contra hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hgt)
    rw [Finset.mem_sdiff] at ha hb
    exact not_isFeedbackVertexSet_of_twoCycle
      (fun h ↦ ha.2 ((Set.Finite.mem_toFinset _).mpr h))
      (fun h ↦ hb.2 ((Set.Finite.mem_toFinset _).mpr h))
      (hcyc a ha.1 b hb.1 hab) (hcyc b hb.1 a ha.1 hab.symm) hS
  have hsplit := Finset.card_sdiff_add_card_inter A (Set.toFinite S).toFinset
  omega

private lemma compl_finset_card_add {n : ℕ} (S : Set (Fin n)) (T : Finset (Fin n))
    (hT : ∀ x, x ∈ T ↔ x ∉ S) : S.ncard + T.card = n := by
  classical
  have hcompl : (Set.toFinite S).toFinsetᶜ = T := by ext x; simp [hT]
  have hsum := Finset.card_add_card_compl (Set.toFinite S).toFinset
  rw [hcompl, Fintype.card_fin] at hsum
  have hS : (Set.toFinite S).toFinset.card = S.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  omega

end Helpers

/-! ### Section 1: Order-7 2-Regular Oriented Graph (`orgraph4`) -/

section Orgraph4

/-- The 2-regular oriented circulant digraph on `Fin 7` with step set `{1, 5}`, witnessing
tightness of the `3n / 7` feedback vertex set bound for oriented graphs with `Δ ≤ 4`. -/
def orgraph4Witness : Digraph (Fin 7) where Adj u v := v - u = 1 ∨ v - u = 5

/-- Adjacency characterization of `orgraph4Witness`. -/
@[simp] theorem orgraph4Witness_adj (u v : Fin 7) :
    orgraph4Witness.Adj u v ↔ v - u = 1 ∨ v - u = 5 := .rfl

private instance instDecidableRelOrgraph4Witness : DecidableRel orgraph4Witness.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v - u = 1 ∨ v - u = 5))

/-- `orgraph4Witness` is an oriented (asymmetric) digraph. -/
theorem orgraph4Witness_isOriented : orgraph4Witness.IsOriented := by
  have h : ∀ u v : Fin 7, orgraph4Witness.Adj u v → ¬ orgraph4Witness.Adj v u := by decide
  exact fun u v ↦ h u v

/-- Every vertex of `orgraph4Witness` has outdegree `2` and indegree `2`. -/
theorem orgraph4Witness_isRegularOfDegree : orgraph4Witness.IsRegularOfDegree 2 :=
  isRegularOfDegree_of_card_filter orgraph4Witness (by decide)

/-- The maximum total degree of `orgraph4Witness` equals `4`. -/
theorem orgraph4Witness_maxTotalDegree : orgraph4Witness.maxTotalDegree = 4 :=
  maxTotalDegree_of_isRegularOfDegree 0 orgraph4Witness_isRegularOfDegree

/-- The feedback vertex number of `orgraph4Witness` equals `3`. -/
theorem orgraph4Witness_fvs : orgraph4Witness.feedbackVertexNumber = 3 := by
  apply le_antisymm
  · let S : Finset (Fin 7) := {0, 2, 4}
    let rank : Fin 7 → ℕ := fun v ↦
      match v.val with | 5 => 0 | 3 => 1 | 1 => 2 | 6 => 3 | _ => 0
    have hrank : ∀ a b : Fin 7, a ∉ S → b ∉ S → orgraph4Witness.Adj a b → rank a < rank b := by
      decide
    exact (feedbackVertexNumber_le_card_of_rank S rank hrank).trans (by decide : S.card ≤ 3)
  · exact three_le_fvs_of_pair_hits_threeCycle (by decide)

/-- Lower bound `3 / 7 ≤ f(4)` on the extremal oriented-graph feedback vertex set ratio at
maximum total degree `4`. -/
theorem three_sevenths_le_orientedMaxDegreeFvsSup_four :
    (3 : ℝ) / 7 ≤ Digraph.orientedMaxDegreeFvsSup 4 := by
  simpa [orgraph4Witness_fvs] using
    Digraph.le_orientedMaxDegreeFvsSup orgraph4Witness_isOriented orgraph4Witness_maxTotalDegree.le

end Orgraph4

/-! ### Section 2: Order-5 Non-Symmetric Digraph (`digraph4`) -/

section Digraph4

/-- The order-5 digraph obtained from the bidirected 5-cycle by deleting the arc `1 → 0`,
witnessing tightness of the `n / 2` feedback vertex set bound for connected digraphs with `Δ ≤ 4`
outside the bidirected odd-cycle family. -/
def digraph4Witness : Digraph (Fin 5) where
  Adj u v := (SimpleGraph.cycleGraph 5).Adj u v ∧ ¬ (u = 1 ∧ v = 0)

/-- Adjacency characterization of `digraph4Witness`. -/
@[simp] theorem digraph4Witness_adj (u v : Fin 5) :
    digraph4Witness.Adj u v ↔ (SimpleGraph.cycleGraph 5).Adj u v ∧ ¬ (u = 1 ∧ v = 0) := .rfl

private instance instDecidableRelDigraph4Witness : DecidableRel digraph4Witness.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((SimpleGraph.cycleGraph 5).Adj u v ∧ ¬ (u = 1 ∧ v = 0)))

/-- `digraph4Witness` is loopless. -/
theorem digraph4Witness_isLoopless : digraph4Witness.IsLoopless :=
  fun v hv ↦ (SimpleGraph.cycleGraph 5).loopless.irrefl v hv.1

private lemma digraph4Witness_toSimpleGraphInclusive :
    digraph4Witness.toSimpleGraphInclusive = SimpleGraph.cycleGraph 5 := by
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, digraph4Witness_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun h' ↦ h'.1) (fun h' ↦ h'.1.symm), fun h ↦ ⟨h.ne, ?_⟩⟩
  by_cases h10 : u = 1 ∧ v = 0
  · exact Or.inr ⟨h.symm, fun ⟨hv1, _⟩ ↦ Fin.zero_ne_one (h10.2.symm.trans hv1)⟩
  · exact Or.inl ⟨h, h10⟩

/-- The underlying undirected graph of `digraph4Witness` is connected. -/
theorem digraph4Witness_connected : digraph4Witness.toSimpleGraphInclusive.Connected :=
  digraph4Witness_toSimpleGraphInclusive ▸ SimpleGraph.connected_cycleGraph_add_one

/-- `digraph4Witness` is not symmetric, hence does not belong to the bidirected odd-cycle class. -/
theorem digraph4Witness_not_symmetric : ¬ digraph4Witness.IsSymmetric := fun hsymm ↦
  (hsymm (by decide : digraph4Witness.Adj 0 1)).2 ⟨rfl, rfl⟩

/-- The maximum total degree of `digraph4Witness` equals `4`. -/
theorem digraph4Witness_maxTotalDegree : digraph4Witness.maxTotalDegree = 4 :=
  maxTotalDegree_of_filter_le digraph4Witness 2 (by decide) (by decide)

/-- The feedback vertex number of `digraph4Witness` equals `2`. -/
theorem digraph4Witness_fvs : digraph4Witness.feedbackVertexNumber = 2 := by
  apply le_antisymm
  · let S : Finset (Fin 5) := {2, 4}
    have hrank : ∀ a b : Fin 5, a ∉ S → b ∉ S → digraph4Witness.Adj a b → a.val < b.val := by
      decide
    exact (feedbackVertexNumber_le_card_of_rank S Fin.val hrank).trans (by decide : S.card ≤ 2)
  · obtain ⟨S, hS, hScard⟩ := digraph4Witness.exists_isFeedbackVertexSet_ncard_eq
    have hit12 : (1 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S := by
      by_contra h; push Not at h
      exact not_isFeedbackVertexSet_of_twoCycle h.1 h.2 (by decide) (by decide) hS
    have hit34 : (3 : Fin 5) ∈ S ∨ (4 : Fin 5) ∈ S := by
      by_contra h; push Not at h
      exact not_isFeedbackVertexSet_of_twoCycle h.1 h.2 (by decide) (by decide) hS
    obtain ⟨a, haS, ha12⟩ : ∃ a ∈ S, a = (1 : Fin 5) ∨ a = 2 :=
      hit12.elim (fun h ↦ ⟨1, h, Or.inl rfl⟩) (fun h ↦ ⟨2, h, Or.inr rfl⟩)
    obtain ⟨b, hbS, hb34⟩ : ∃ b ∈ S, b = (3 : Fin 5) ∨ b = 4 :=
      hit34.elim (fun h ↦ ⟨3, h, Or.inl rfl⟩) (fun h ↦ ⟨4, h, Or.inr rfl⟩)
    have hab : a ≠ b := by rcases ha12 with rfl | rfl <;> rcases hb34 with rfl | rfl <;> decide
    have hsub : ({a, b} : Set (Fin 5)) ⊆ S := fun x hx ↦ by
      rcases hx with rfl | rfl <;> assumption
    rw [← hScard, ← Set.ncard_pair hab]
    exact Set.ncard_le_ncard hsub (Set.toFinite S)

end Digraph4

/-! ### Section 3: Order-6 Tournament (`orgraph5`) -/

section Orgraph5

/-- The order-6 tournament on `Fin 6` witnessing tightness of the `n / 2` feedback vertex set
bound for oriented graphs with `Δ ≤ 5`. -/
def orgraph5Witness : Digraph (Fin 6) where
  Adj u v :=
    (match u.val, v.val with
      | 0, 1 | 2, 0 | 3, 0 | 0, 4 | 5, 0 => true
      | 2, 1 | 1, 3 | 4, 1 | 1, 5 => true
      | 2, 3 | 4, 2 | 5, 2 => true
      | 3, 4 | 3, 5 | 4, 5 => true
      | _, _ => false) = true

/-- Adjacency characterization of `orgraph5Witness`. -/
@[simp] theorem orgraph5Witness_adj (u v : Fin 6) :
    orgraph5Witness.Adj u v ↔
      (match u.val, v.val with
        | 0, 1 | 2, 0 | 3, 0 | 0, 4 | 5, 0 => true
        | 2, 1 | 1, 3 | 4, 1 | 1, 5 => true
        | 2, 3 | 4, 2 | 5, 2 => true
        | 3, 4 | 3, 5 | 4, 5 => true
        | _, _ => false) = true := .rfl

private instance instDecidableRelOrgraph5Witness : DecidableRel orgraph5Witness.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((match u.val, v.val with
    | 0, 1 | 2, 0 | 3, 0 | 0, 4 | 5, 0 => true
    | 2, 1 | 1, 3 | 4, 1 | 1, 5 => true
    | 2, 3 | 4, 2 | 5, 2 => true
    | 3, 4 | 3, 5 | 4, 5 => true
    | _, _ => false) = true))

/-- `orgraph5Witness` is an oriented (asymmetric) digraph. -/
theorem orgraph5Witness_isOriented : orgraph5Witness.IsOriented := by
  have h : ∀ u v : Fin 6, orgraph5Witness.Adj u v → ¬ orgraph5Witness.Adj v u := by decide
  exact fun u v ↦ h u v

/-- The maximum total degree of `orgraph5Witness` equals `5`. -/
theorem orgraph5Witness_maxTotalDegree : orgraph5Witness.maxTotalDegree = 5 :=
  maxTotalDegree_of_filter_le orgraph5Witness 0 (by decide) (by decide)

/-- The feedback vertex number of `orgraph5Witness` equals `3`. -/
theorem orgraph5Witness_fvs : orgraph5Witness.feedbackVertexNumber = 3 := by
  apply le_antisymm
  · let S : Finset (Fin 6) := {0, 1, 2}
    have hrank : ∀ a b : Fin 6, a ∉ S → b ∉ S → orgraph5Witness.Adj a b → a.val < b.val := by
      decide
    exact (feedbackVertexNumber_le_card_of_rank S Fin.val hrank).trans (by decide : S.card ≤ 3)
  · exact three_le_fvs_of_pair_hits_threeCycle (by decide)

/-- Lower bound `1 / 2 ≤ f(5)` on the extremal oriented-graph feedback vertex set ratio at
maximum total degree `5`. -/
theorem one_half_le_orientedMaxDegreeFvsSup_five :
    (1 : ℝ) / 2 ≤ Digraph.orientedMaxDegreeFvsSup 5 := by
  have h := Digraph.le_orientedMaxDegreeFvsSup
    orgraph5Witness_isOriented orgraph5Witness_maxTotalDegree.le
  rw [orgraph5Witness_fvs, Fintype.card_fin] at h
  linarith

end Orgraph5

/-! ### Section 4: Order-6 Digraph (`digraph5`) -/

section Digraph5

/-- The order-6 digraph consisting of two disjoint bidirected triangles `{0, 1, 2}` and `{3, 4, 5}`
joined by the directed matching `0 → 3`, `1 → 4`, `2 → 5`, witnessing tightness of the `2n / 3`
feedback vertex set bound for digraphs with `Δ ≤ 5`. -/
def digraph5Witness : Digraph (Fin 6) where
  Adj u v :=
    (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
    (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) ∨
    u.val + 3 = v.val

/-- Adjacency characterization of `digraph5Witness`. -/
@[simp] theorem digraph5Witness_adj (u v : Fin 6) :
    digraph5Witness.Adj u v ↔
      (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
      (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) ∨
      u.val + 3 = v.val := .rfl

private instance instDecidableRelDigraph5Witness : DecidableRel digraph5Witness.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
    (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) ∨ u.val + 3 = v.val))

/-- `digraph5Witness` is loopless. -/
theorem digraph5Witness_isLoopless : digraph5Witness.IsLoopless := by
  intro v hv
  rcases hv with ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | hadd
  · exact hne rfl
  · exact hne rfl
  · omega

/-- The underlying undirected graph of `digraph5Witness` is connected. -/
theorem digraph5Witness_connected : digraph5Witness.toSimpleGraphInclusive.Connected := by
  have h01 : digraph5Witness.toSimpleGraphInclusive.Adj 0 1 := ⟨by decide, Or.inl (by decide)⟩
  have h02 : digraph5Witness.toSimpleGraphInclusive.Adj 0 2 := ⟨by decide, Or.inl (by decide)⟩
  have h03 : digraph5Witness.toSimpleGraphInclusive.Adj 0 3 := ⟨by decide, Or.inl (by decide)⟩
  have h34 : digraph5Witness.toSimpleGraphInclusive.Adj 3 4 := ⟨by decide, Or.inl (by decide)⟩
  have h35 : digraph5Witness.toSimpleGraphInclusive.Adj 3 5 := ⟨by decide, Or.inl (by decide)⟩
  have hreach0 : ∀ v : Fin 6, digraph5Witness.toSimpleGraphInclusive.Reachable 0 v := fun v ↦
    match v with
    | ⟨0, _⟩ => SimpleGraph.Reachable.refl 0
    | ⟨1, _⟩ => h01.reachable
    | ⟨2, _⟩ => h02.reachable
    | ⟨3, _⟩ => h03.reachable
    | ⟨4, _⟩ => h03.reachable.trans h34.reachable
    | ⟨5, _⟩ => h03.reachable.trans h35.reachable
  exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

/-- The maximum total degree of `digraph5Witness` equals `5`. -/
theorem digraph5Witness_maxTotalDegree : digraph5Witness.maxTotalDegree = 5 :=
  maxTotalDegree_of_filter_le digraph5Witness 0 (by decide) (by decide)

/-- The feedback vertex number of `digraph5Witness` equals `4`. -/
theorem digraph5Witness_fvs : digraph5Witness.feedbackVertexNumber = 4 := by
  apply le_antisymm
  · let S : Finset (Fin 6) := {0, 1, 3, 4}
    have hrank : ∀ a b : Fin 6, a ∉ S → b ∉ S → digraph5Witness.Adj a b → a.val < b.val := by
      decide
    exact (feedbackVertexNumber_le_card_of_rank S Fin.val hrank).trans (by decide : S.card ≤ 4)
  · obtain ⟨S, hS, hScard⟩ := digraph5Witness.exists_isFeedbackVertexSet_ncard_eq
    let F : Finset (Fin 6) := (Set.toFinite S).toFinset
    let A : Finset (Fin 6) := {0, 1, 2}
    let B : Finset (Fin 6) := {3, 4, 5}
    have hA_inter := two_le_inter_of_clique hS A (by decide) (by decide)
    have hB_inter := two_le_inter_of_clique hS B (by decide) (by decide)
    have hdisj : Disjoint (A ∩ F) (B ∩ F) := by
      have hAB : ∀ x : Fin 6, x ∈ A → x ∈ B → False := by decide
      exact Finset.disjoint_left.mpr fun x hxA hxB ↦
        hAB x (Finset.mem_inter.mp hxA).1 (Finset.mem_inter.mp hxB).1
    have hle : 4 ≤ F.card := calc
      4 ≤ (A ∩ F).card + (B ∩ F).card := Nat.add_le_add hA_inter hB_inter
      _ = ((A ∩ F) ∪ (B ∩ F)).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ F.card := Finset.card_le_card
        (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hFcard : F.card = digraph5Witness.feedbackVertexNumber := by
      rw [← hScard, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    omega

end Digraph5

/-! ### Section 5: Paley Tournament on 7 Vertices (`PalT7`) -/

section PaleyT7

/-- The Paley tournament `T₇` on `Fin 7`, with arcs `u → v` whenever `v - u ∈ {1, 2, 4}` mod `7`,
providing the lower bound `4 / 7 ≤ f(6)`. -/
def paleyT7 : Digraph (Fin 7) where Adj u v := v - u = 1 ∨ v - u = 2 ∨ v - u = 4

/-- Adjacency characterization of `paleyT7`. -/
@[simp] theorem paleyT7_adj (u v : Fin 7) :
    paleyT7.Adj u v ↔ v - u = 1 ∨ v - u = 2 ∨ v - u = 4 := .rfl

private instance instDecidableRelPaleyT7 : DecidableRel paleyT7.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v - u = 1 ∨ v - u = 2 ∨ v - u = 4))

/-- `paleyT7` is an oriented (asymmetric) digraph. -/
theorem paleyT7_isOriented : paleyT7.IsOriented := by
  have h : ∀ u v : Fin 7, paleyT7.Adj u v → ¬ paleyT7.Adj v u := by decide
  exact fun u v ↦ h u v

/-- Every vertex of `paleyT7` has outdegree `3` and indegree `3`. -/
theorem paleyT7_isRegularOfDegree : paleyT7.IsRegularOfDegree 3 :=
  isRegularOfDegree_of_card_filter paleyT7 (by decide)

/-- The maximum total degree of `paleyT7` equals `6`. -/
theorem paleyT7_maxTotalDegree : paleyT7.maxTotalDegree = 6 :=
  maxTotalDegree_of_isRegularOfDegree 0 paleyT7_isRegularOfDegree

/-- The feedback vertex number of `paleyT7` equals `4`. The lower bound follows from the fact that
every out-neighborhood `N^+(v) = {v + 1, v + 2, v + 4}` induces a directed 3-cycle, so `paleyT7`
contains no 4-vertex acyclic subtournament. -/
theorem paleyT7_fvs : paleyT7.feedbackVertexNumber = 4 := by
  apply le_antisymm
  · let S : Finset (Fin 7) := {3, 4, 5, 6}
    have hrank : ∀ a b : Fin 7, a ∉ S → b ∉ S → paleyT7.Adj a b → a.val < b.val := by decide
    exact (feedbackVertexNumber_le_card_of_rank S Fin.val hrank).trans (by decide : S.card ≤ 4)
  · classical
    obtain ⟨S, hS, hScard⟩ := paleyT7.exists_isFeedbackVertexSet_ncard_eq
    by_contra hlt
    let T : Finset (Fin 7) := Sᶜ.toFinset
    have hT_card : 4 ≤ T.card := by have := compl_finset_card_add S T (fun x ↦ by simp [T]); omega
    have hne : Nonempty (Sᶜ : Set (Fin 7)) := by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      exact ⟨⟨v, Set.mem_toFinset.mp hv⟩⟩
    obtain ⟨⟨v, hv⟩, hv_src⟩ := (Digraph.isFeedbackVertexSet_iff.mp hS).exists_isSource
    let T' : Finset (Fin 7) := T.erase v
    have hT'_card : 3 ≤ T'.card := by
      rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr hv)]; exact Nat.sub_le_sub_right hT_card 1
    have htourn : ∀ u w : Fin 7, u ≠ w → paleyT7.Adj u w ∨ paleyT7.Adj w u := by decide
    have hsub : T' ⊆ ({v + 1, v + 2, v + 4} : Finset (Fin 7)) := by
      intro w hw
      have hnot_in : ¬ paleyT7.Adj w v := fun hadj ↦
        hv_src.not_adj ⟨w, Set.mem_toFinset.mp (Finset.mem_erase.mp hw).2⟩
          (Digraph.induce_adj.mpr hadj)
      have hout := (htourn v w (Finset.mem_erase.mp hw).1.symm).resolve_right hnot_in
      rw [paleyT7_adj] at hout
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hout with h1 | h2 | h4
      · exact Or.inl (eq_add_of_sub_eq' h1)
      · exact Or.inr (Or.inl (eq_add_of_sub_eq' h2))
      · exact Or.inr (Or.inr (eq_add_of_sub_eq' h4))
    have h3_card : ({v + 1, v + 2, v + 4} : Finset (Fin 7)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    have hT'_eq : T' = {v + 1, v + 2, v + 4} :=
      Finset.eq_of_subset_of_card_le hsub (h3_card.trans hT'_card)
    have hmem : ∀ u ∈ ({v + 1, v + 2, v + 4} : Finset (Fin 7)), u ∉ S := fun u hu ↦
      Set.mem_toFinset.mp (Finset.mem_erase.mp (hT'_eq ▸ hu)).2
    have hcyc : ∀ v : Fin 7, paleyT7.Adj (v + 1) (v + 2) ∧
        paleyT7.Adj (v + 2) (v + 4) ∧ paleyT7.Adj (v + 4) (v + 1) := by decide
    exact not_isFeedbackVertexSet_of_threeCycle
      (hmem (v + 1) (by simp)) (hmem (v + 2) (by simp)) (hmem (v + 4) (by simp))
      (hcyc v).1 (hcyc v).2.1 (hcyc v).2.2 hS

/-- Lower bound `4 / 7 ≤ f(6)` on the extremal oriented-graph feedback vertex set ratio at
maximum total degree `6`. -/
theorem four_sevenths_le_orientedMaxDegreeFvsSup_six :
    (4 : ℝ) / 7 ≤ Digraph.orientedMaxDegreeFvsSup 6 := by
  simpa [paleyT7_fvs] using
    Digraph.le_orientedMaxDegreeFvsSup paleyT7_isOriented paleyT7_maxTotalDegree.le

end PaleyT7

/-! ### Section 6: Sharpness of the Bidirected Odd-Cycle Exception Class -/

section OddCycleException

private lemma isFeedbackVertexSet_toDigraph_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    G.toDigraph.IsFeedbackVertexSet S ↔ G.IsVertexCover S := by
  constructor
  · intro hS u v huv; by_contra h; push Not at h
    exact not_isFeedbackVertexSet_of_twoCycle h.1 h.2 huv huv.symm hS
  · intro hS; rw [Digraph.isFeedbackVertexSet_iff]
    have hbot : G.toDigraph.induce Sᶜ = ⊥ := by
      ext a b
      simp only [Digraph.induce_adj, SimpleGraph.toDigraph_adj, Digraph.bot_adj, iff_false]
      exact fun hab ↦ (hS hab).elim a.2 b.2
    exact hbot ▸ Digraph.isAcyclic_bot

private lemma totalDegree_toDigraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : G.toDigraph.totalDegree v = 2 * G.degree v := by
  have hout : G.toDigraph.outDegree v = G.degree v := by
    let _instDec : DecidableRel G.toDigraph.Adj := fun u w ↦ inferInstanceAs (Decidable (G.Adj u w))
    rw [Digraph.outDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  have hin : G.toDigraph.inDegree v = G.degree v := by
    rw [← Digraph.outDegree_reverse, SimpleGraph.reverse_toDigraph, hout]
  rw [Digraph.totalDegree_def, hout, hin, two_mul]

/-- Every bidirected odd cycle `(cycleGraph (2 * k + 3)).toDigraph` is loopless. -/
theorem cycleGraph_odd_toDigraph_isLoopless (k : ℕ) :
    (SimpleGraph.cycleGraph (2 * k + 3)).toDigraph.IsLoopless :=
  SimpleGraph.isLoopless_toDigraph _

/-- Every bidirected odd cycle `(cycleGraph (2 * k + 3)).toDigraph` is symmetric. -/
theorem cycleGraph_odd_toDigraph_isSymmetric (k : ℕ) :
    (SimpleGraph.cycleGraph (2 * k + 3)).toDigraph.IsSymmetric :=
  SimpleGraph.isSymmetric_toDigraph _

/-- Every bidirected odd cycle `(cycleGraph (2 * k + 3)).toDigraph` is weakly connected. -/
theorem cycleGraph_odd_toDigraph_connected (k : ℕ) :
    (SimpleGraph.cycleGraph (2 * k + 3)).toDigraph.toSimpleGraphInclusive.Connected :=
  (SimpleGraph.toSimpleGraphInclusive_toDigraph _).symm ▸ SimpleGraph.connected_cycleGraph_add_one

/-- Every bidirected odd cycle `(cycleGraph (2 * k + 3)).toDigraph` has maximum total degree `4`.
-/
theorem cycleGraph_odd_toDigraph_maxTotalDegree (k : ℕ) :
    (SimpleGraph.cycleGraph (2 * k + 3)).toDigraph.maxTotalDegree = 4 :=
  maxTotalDegree_eq_of_le_and_witness 0
    (fun v ↦ by rw [totalDegree_toDigraph, SimpleGraph.cycleGraph_degree_three_le])
    (by rw [totalDegree_toDigraph, SimpleGraph.cycleGraph_degree_three_le])

/-- The feedback vertex number of the bidirected odd cycle on `2 * k + 3` vertices equals
`k + 2`. -/
theorem cycleGraph_odd_toDigraph_fvs (k : ℕ) :
    (SimpleGraph.cycleGraph (2 * k + 3)).toDigraph.feedbackVertexNumber = k + 2 := by
  let G := SimpleGraph.cycleGraph (2 * k + 3)
  apply le_antisymm
  · let f : Fin (k + 1) → Fin (2 * k + 3) := fun i ↦ ⟨2 * i.val, by omega⟩
    have hf_inj : Injective f := fun i j hij ↦ by
      have hval := congrArg Fin.val hij; dsimp only [f] at hval; exact Fin.ext (by omega)
    let I : Finset (Fin (2 * k + 3)) := Finset.univ.image f
    let S : Finset (Fin (2 * k + 3)) := Iᶜ
    have hI_card : I.card = k + 1 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hS_card : S.card = k + 2 := by
      have h : I.card + S.card = 2 * k + 3 := by simp [S]
      omega
    have hcov : G.IsVertexCover (S : Set (Fin (2 * k + 3))) := by
      intro u v huv; by_contra h; push Not at h
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (show u ∈ I by simpa [S] using h.1)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (show v ∈ I by simpa [S] using h.2)
      have hstep : ∀ a b : Fin (k + 1), f a - f b ≠ (1 : Fin (2 * k + 3)) := by
        intro a b heq
        have hval := congrArg Fin.val (sub_eq_iff_eq_add.mp heq)
        have hfb_lt : 1 + 2 * b.val < 2 * k + 3 := by omega
        have hrhs : ((1 : Fin (2 * k + 3)) + f b).val = (1 + 2 * b.val) % (2 * k + 3) := by
          simp [f, Fin.val_add]
        rw [hrhs, Nat.mod_eq_of_lt hfb_lt] at hval; dsimp only [f] at hval; omega
      exact (SimpleGraph.cycleGraph_adj.mp huv).elim (hstep i j) (hstep j i)
    exact hS_card ▸ Digraph.feedbackVertexNumber_le_card_of_isFeedbackVertexSet
      (isFeedbackVertexSet_toDigraph_iff.mpr hcov)
  · classical
    obtain ⟨S, hS, hScard⟩ := G.toDigraph.exists_isFeedbackVertexSet_ncard_eq
    have hcov : G.IsVertexCover S := isFeedbackVertexSet_toDigraph_iff.mp hS
    let T : Finset (Fin (2 * k + 3)) := Sᶜ.toFinset
    let shift : Fin (2 * k + 3) → Fin (2 * k + 3) := fun v ↦ v + 1
    have hdisj : Disjoint T (T.image shift) := Finset.disjoint_left.mpr fun w hwT hwIm ↦ by
      obtain ⟨v, hvT, rfl⟩ := Finset.mem_image.mp hwIm
      exact (hcov (SimpleGraph.cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left v 1)))).elim
        (Set.mem_toFinset.mp hvT) (Set.mem_toFinset.mp hwT)
    have hT_le : 2 * T.card ≤ 2 * k + 3 := calc
      2 * T.card = T.card + (T.image shift).card := by
        rw [two_mul, Finset.card_image_of_injective _ (fun _ _ h ↦ add_right_cancel h)]
      _ = (T ∪ T.image shift).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ 2 * k + 3 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have hsum := compl_finset_card_add S T (fun x ↦ by simp [T])
    rw [← hScard]
    omega

/-- Every bidirected odd cycle on `2 * k + 3` vertices strictly exceeds the `n / 2` feedback vertex
set threshold, demonstrating that the bidirected odd-cycle family must be excluded from the
`fvs(D) ≤ |V(D)| / 2` bound for connected digraphs with `Δ ≤ 4`. -/
theorem half_lt_cycleGraph_odd_toDigraph_fvs (k : ℕ) :
    (2 * k + 3 : ℝ) / 2 <
      ((SimpleGraph.cycleGraph (2 * k + 3)).toDigraph.feedbackVertexNumber : ℝ) := by
  rw [cycleGraph_odd_toDigraph_fvs]; push_cast; linarith

end OddCycleException

end Papers.arxiv_2512_01676
