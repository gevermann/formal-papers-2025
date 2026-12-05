module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adil Chhabra, Christian Schulz, Bora Uçar,
   Loris Wilwert, "Near-Optimal Minimum Cuts in Hypergraphs at Scale", arXiv:2504.19842,
   https://arxiv.org/abs/2504.19842. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19842.BIPAndPipeline

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Counterexamples, Sharpness Witnesses, and Joint Non-Vacuity (`arXiv:2504.19842`)

This module provides compiling, standard-Lean-axioms counterexamples, sharpness witnesses, and
intended-domain joint non-vacuity witnesses for Chhabra, Schulz, Uçar, and Wilwert, *Near-Optimal
Minimum Cuts in Hypergraphs at Scale* (`arXiv:2504.19842`, `main.tex`):

## Main results

- `heavyEdge_bound_tight_increase_witness`: 3-vertex witness showing that when `λ(H) = λ̂`
  (Reduction Rule 2, `main.tex:230-234`), contracting a heavy edge can strictly increase `λ(H')`
  above `λ(H)`, confirming the sharp invariant `min λ̂ (λ(H')) = λ(H)` (and Algorithm 1's final
  return value at `|V| ≥ 2`).
- `heicut_singleEdge_collapse_witness`: 2-vertex single-edge witness (`ω = 5`) collapsing to
  `|V'| = 1, |E'| = 0`, illustrating why Algorithm 1 (`main.tex:188, 192-194`) must guard the
  `δ_ω` update with `|V'| ≥ 2` and check `|V| = 1` before `|E| = 0`.
- `nestedSubstructure_spanning_edge_counterexample`: 6-vertex counterexample to unguarded
  Reduction Rule 4 (`NestedSubstructure`, `main.tex:242-248`) when `H.inc e = H.verts`.
- `imbalancedVertex_nonstrict_simultaneous_counterexample`: 7-vertex reconstruction of Figure 2
  (`fig:pruningrule5problem`, `main.tex:259, 276`) with `λ(H) = 6 < 12 = δ_ω(H)`.
- `imbalancedTriangle_disjunction_counterexample`: 4-vertex counterexample to the literal
  disjunctive (`or`) condition in Reduction Rule 6 (`ImbalancedTriangle`, `main.tex:263-267`).
- `absorptionScore_selfLoop_argmax_witness`: 5-vertex hypergraph witness showing that Eq. (4)'s
  self-loop term (`main.tex:315`) strictly favors a vertex's own singleton cluster over every
  neighbor's cluster while loopless clique expansion (`main.tex:319`) strictly favors neighbors.
- `intended_domain_joint_nonvacuity_witness`: non-degenerate weighted multi-hypergraph with
  size-3+ hyperedges, parallel hyperedges, and `λ(H) < δ_ω(H)` jointly inhabiting our headline
  theorems.
-/

public section

open scoped Finset

namespace Papers.arxiv_2504_19842

/-! ### Shared witness helpers -/

section Helpers

variable {V E : Type*}

/-- Construct a `MultiHypergraph` on full finite vertex and edge sets from an incidence map. -/
private abbrev mkUnivHypergraph [Fintype V] [Fintype E] (incFn : E → Finset V) :
    MultiHypergraph V E :=
  { verts := Finset.univ
    edges := Finset.univ
    inc := incFn
    inc_subset_verts := fun _ _ _ _ ↦ Finset.mem_univ _
    inc_eq_empty_of_notMem := fun _ h ↦ False.elim (h (Finset.mem_univ _)) }

/-- Membership in `(contractSet H S r).verts` when `S` is nonempty and `S ⊆ H.verts`. -/
private lemma mem_contractSet_verts_of_nonempty {H : MultiHypergraph V E} {S : Finset V} {r w : V}
    (hSne : S.Nonempty) (hSsub : S ⊆ H.verts) :
    w ∈ (contractSet H S r).verts ↔ w = r ∨ (w ∈ H.verts ∧ w ∉ S) := by
  rw [mem_contractSet_verts_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    by_cases hvS : v ∈ S
    · exact Or.inl (contractMap_of_mem hvS)
    · rw [contractMap_of_notMem hvS]
      exact Or.inr ⟨hv, hvS⟩
  · rintro (rfl | ⟨hwV, hwS⟩)
    · obtain ⟨s, hs⟩ := hSne
      exact ⟨s, hSsub hs, contractMap_of_mem hs⟩
    · exact ⟨w, hwV, contractMap_of_notMem hwS⟩

/-- Any cut `A` splitting a weight-`W` triangle `(a, b, c)` cuts at least two of its three edges. -/
private lemma triangle_split_cutVal_ge [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    {ω : E → ℝ} {a b c : V} {e_ab e_bc e_ac : E} {W : ℝ}
    (hne1 : e_ab ≠ e_bc) (hne2 : e_ab ≠ e_ac) (hne3 : e_bc ≠ e_ac)
    (he1 : e_ab ∈ H.edges) (he2 : e_bc ∈ H.edges) (he3 : e_ac ∈ H.edges)
    (hinc1 : H.inc e_ab = {a, b}) (hinc2 : H.inc e_bc = {b, c}) (hinc3 : H.inc e_ac = {a, c})
    (hw1 : ω e_ab = W) (hw2 : ω e_bc = W) (hw3 : ω e_ac = W)
    {A : Finset V} (hnotIn : ¬ (a ∈ A ∧ b ∈ A ∧ c ∈ A)) (hnotOut : ¬ (a ∉ A ∧ b ∉ A ∧ c ∉ A)) :
    ∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ e₁ ∈ ({e_ab, e_bc, e_ac} : Finset E) ∧
      e₂ ∈ ({e_ab, e_bc, e_ac} : Finset E) ∧ e₁ ∈ H.cutEdges A ∧ e₂ ∈ H.cutEdges A ∧
      ω e₁ = W ∧ ω e₂ = W := by
  have hmem : ∀ {f : E} {x y : V}, f ∈ H.edges → H.inc f = {x, y} → x ∈ A → y ∉ A →
      f ∈ H.cutEdges A := fun {_ x y} hf hinc hx hy ↦
    MultiHypergraph.mem_cutEdges_iff.mpr
      ⟨hf, ⟨x, by rw [hinc]; simp, hx⟩, ⟨y, by rw [hinc]; simp, hy⟩⟩
  have hmem' : ∀ {f : E} {x y : V}, f ∈ H.edges → H.inc f = {x, y} → x ∉ A → y ∈ A →
      f ∈ H.cutEdges A := fun {_ x y} hf hinc hx hy ↦
    MultiHypergraph.mem_cutEdges_iff.mpr
      ⟨hf, ⟨y, by rw [hinc]; simp, hy⟩, ⟨x, by rw [hinc]; simp, hx⟩⟩
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A
  · exact False.elim (hnotIn ⟨ha, hb, hc⟩)
  · exact ⟨e_bc, e_ac, hne3, by simp, by simp, hmem he2 hinc2 hb hc, hmem he3 hinc3 ha hc,
      hw2, hw3⟩
  · exact ⟨e_ab, e_bc, hne1, by simp, by simp, hmem he1 hinc1 ha hb, hmem' he2 hinc2 hb hc,
      hw1, hw2⟩
  · exact ⟨e_ab, e_ac, hne2, by simp, by simp, hmem he1 hinc1 ha hb, hmem he3 hinc3 ha hc,
      hw1, hw3⟩
  · exact ⟨e_ab, e_ac, hne2, by simp, by simp, hmem' he1 hinc1 ha hb, hmem' he3 hinc3 ha hc,
      hw1, hw3⟩
  · exact ⟨e_ab, e_bc, hne1, by simp, by simp, hmem' he1 hinc1 ha hb, hmem he2 hinc2 hb hc,
      hw1, hw2⟩
  · exact ⟨e_bc, e_ac, hne3, by simp, by simp, hmem' he2 hinc2 hb hc, hmem' he3 hinc3 ha hc,
      hw2, hw3⟩
  · exact False.elim (hnotOut ⟨ha, hb, hc⟩)

end Helpers

/-! ### Rule 2 & Algorithm 1 Boundary Witnesses (`main.tex:188, 192-196, 230-234`) -/

/-- Sharpness witness for Reduction Rule 2 when `λ(H) = lamHat`: on the 3-vertex path
`0 —(5)— 1 —(6)— 2` with `λ(H) = δ_ω(H) = 5 = lamHat`, contracting the heavy edge `{0, 1}`
produces a 2-vertex hypergraph with `λ(H') = 6 > 5`, confirming that the exact invariant is
`min lamHat (λ(H')) = λ(H)` rather than `λ(H') = λ(H)`. -/
theorem heavyEdge_bound_tight_increase_witness :
    ∃ (H : MultiHypergraph (Fin 3) (Fin 2)) (ω : Fin 2 → ℝ),
      2 ≤ #H.verts ∧ (∀ e ∈ H.edges, 0 ≤ ω e) ∧
      (0 : Fin 2) ∈ H.edges ∧ 2 ≤ #(H.inc 0) ∧ minWeightedDegree H ω ≤ ω 0 ∧
      minCut H ω = 5 ∧ minWeightedDegree H ω = 5 ∧
      2 ≤ #(contractEdge H 0 0).verts ∧
      minCut (contractEdge H 0 0) ω = 6 ∧
      min (minWeightedDegree H ω) (minCut (contractEdge H 0 0) ω) = minCut H ω := by
  classical
  let H : MultiHypergraph (Fin 3) (Fin 2) := mkUnivHypergraph fun e ↦
    if e = 0 then ({0, 1} : Finset (Fin 3)) else ({1, 2} : Finset (Fin 3))
  let ω : Fin 2 → ℝ := fun e ↦ if e = 0 then 5 else 6
  have hω : ∀ e ∈ H.edges, 0 ≤ ω e := by intro e _; fin_cases e <;> simp [ω]
  have hdeg0 : weightedDegree H ω 0 = 5 := by
    have hi : H.incEdges 0 = {0} := by
      ext e; fin_cases e <;> simp [H, MultiHypergraph.mem_incEdges_iff]
    rw [weightedDegree_eq_sum, hi]; simp [ω]
  have hdeg1 : weightedDegree H ω 1 = 11 := by
    have hi : H.incEdges 1 = {0, 1} := by
      ext e; fin_cases e <;> simp [H, MultiHypergraph.mem_incEdges_iff]
    rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
  have hdeg2 : weightedDegree H ω 2 = 6 := by
    have hi : H.incEdges 2 = {1} := by
      ext e; fin_cases e <;> simp [H, MultiHypergraph.mem_incEdges_iff]
    rw [weightedDegree_eq_sum, hi]; simp [ω]
  have hminDeg : minWeightedDegree H ω = 5 := by
    apply le_antisymm (hdeg0 ▸ minWeightedDegree_le ω (Finset.mem_univ 0))
    apply le_minWeightedDegree ⟨0, Finset.mem_univ 0⟩
    intro v _
    match v with
    | 0 => linarith [hdeg0]
    | 1 => linarith [hdeg1]
    | 2 => linarith [hdeg2]
  have hcut0 : H.cutVal ω {0} = 5 := by
    have hc : H.cutEdges {0} = {0} := by
      ext e; fin_cases e <;> simp [H, MultiHypergraph.mem_cutEdges_iff]
    rw [MultiHypergraph.cutVal_def, hc]; simp [ω]
  have hminH : minCut H ω = 5 := by
    apply le_antisymm
    · rw [← hcut0]
      exact minCut_le_cutVal ω (isNonTrivialCut_singleton (by decide) (Finset.mem_univ 0))
    · rw [le_minCut_iff (by decide)]
      intro A hA
      by_cases h01 : (0 : Fin 3) ∈ A ↔ (1 : Fin 3) ∈ A
      · have h12 : (1 : Fin 3) ∈ A ↔ (2 : Fin 3) ∉ A := by
          obtain ⟨_, ⟨u, huA⟩, v, _, hvA⟩ := isNonTrivialCut_iff.mp hA
          fin_cases u <;> fin_cases v <;> tauto
        linarith [heavyEdge_cutVal_ge hω (e := 1) (Finset.mem_univ 1) (lamHat := 6)
          (by simp [ω]) (u := 1) (v := 2) (by simp [H]) (by simp [H]) h12]
      · exact heavyEdge_cutVal_ge hω (e := 0) (Finset.mem_univ 0) (lamHat := 5)
          (by simp [ω]) (u := 0) (v := 1) (by simp [H]) (by simp [H]) (by tauto)
  have hV' : (contractEdge H 0 0).verts = {0, 2} := by
    ext v
    rw [contractEdge_verts, mem_contractSet_verts_of_nonempty (by simp [H]) (by simp [H])]
    fin_cases v <;> simp [H]
  have hcardV' : #(contractEdge H 0 0).verts = 2 := by rw [hV']; decide
  have hminH' : minCut (contractEdge H 0 0) ω = 6 := by
    have hcut' : (contractEdge H 0 0).cutVal ω {0} = 6 := by
      rw [cutVal_contractEdge_eq_contractSet, contractSet_eq_contract, cutVal_contract_eq_preimage]
      have hpb : pullbackCut H (contractMap (H.inc 0) 0) {0} = {0, 1} := by
        ext v; rw [mem_pullbackCut_iff]
        fin_cases v <;> simp [H, contractMap_of_mem, contractMap_of_notMem]
      rw [hpb]
      have hc : H.cutEdges {0, 1} = {1} := by
        ext e; fin_cases e <;> simp [H, MultiHypergraph.mem_cutEdges_iff]
      rw [MultiHypergraph.cutVal_def, hc]; simp [ω]
    apply le_antisymm
    · rw [← hcut']
      exact minCut_le_cutVal ω (isNonTrivialCut_singleton (by omega) (by rw [hV']; simp))
    · rw [le_minCut_iff (by omega)]
      intro A' hA'
      obtain ⟨hsub, ⟨u, huA⟩, v, hvV, hvA⟩ := isNonTrivialCut_iff.mp hA'
      rw [hV'] at hsub hvV
      have huV : u ∈ ({0, 2} : Finset (Fin 3)) := hsub huA
      have hcase : A' = {0} ∨ A' = {2} := by
        rcases Finset.mem_insert.mp huV with rfl | huV
        · left
          have h2not : (2 : Fin 3) ∉ A' := by
            rcases Finset.mem_insert.mp hvV with rfl | hvV
            · exact False.elim (hvA huA)
            · rwa [Finset.mem_singleton.mp hvV] at hvA
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
            · rfl
            · exact False.elim (h2not (Finset.mem_singleton.mp hx' ▸ hx))
          · rintro rfl; exact huA
        · right
          have hu2 : u = 2 := Finset.mem_singleton.mp huV
          subst hu2
          have h0not : (0 : Fin 3) ∉ A' := by
            rcases Finset.mem_insert.mp hvV with rfl | hvV
            · exact hvA
            · exact False.elim (hvA (Finset.mem_singleton.mp hvV ▸ huA))
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
            · exact False.elim (h0not hx)
            · exact Finset.mem_singleton.mp hx'
          · rintro rfl; exact huA
      rcases hcase with rfl | rfl
      · linarith
      · have hcompl : (contractEdge H 0 0).verts \ {0} = {2} := by rw [hV']; decide
        rw [← hcompl, MultiHypergraph.cutVal_sdiff_verts]
        linarith
  refine ⟨H, ω, by decide, hω, Finset.mem_univ 0, by simp [H], by rw [hminDeg]; simp [ω],
    hminH, hminDeg, by omega, hminH', ?_⟩
  rw [hminDeg, hminH', hminH]; norm_num

/-- **Algorithm 1 boundary witness (`main.tex:188, 192-194`)**: On a single size-2 edge `{0, 1}`
of weight `5`, contracting via Reduction Rule 2 yields `#V' = 1`, `E' = ∅`, and `δ_ω(H') = 0`,
while `λ(H) = 5 = λ̂`. This demonstrates why Algorithm 1 must guard `λ̂ ← min(λ̂, δ_ω(H'))` with
`#V' ≥ 2` and check `#V = 1` before `#E = 0`. -/
theorem heicut_singleEdge_collapse_witness :
    ∃ (H : MultiHypergraph (Fin 2) (Fin 1)) (ω : Fin 1 → ℝ),
      2 ≤ #H.verts ∧ (∀ e ∈ H.edges, 0 ≤ ω e) ∧
      minCut H ω = 5 ∧ minWeightedDegree H ω = 5 ∧
      #(contractEdge H 0 0).verts = 1 ∧ (contractEdge H 0 0).edges = ∅ ∧
      minWeightedDegree (contractEdge H 0 0) ω = 0 := by
  classical
  let H : MultiHypergraph (Fin 2) (Fin 1) := mkUnivHypergraph (fun _ ↦ Finset.univ)
  let ω : Fin 1 → ℝ := fun _ ↦ 5
  have hω : ∀ e ∈ H.edges, 0 ≤ ω e := fun _ _ ↦ by norm_num [ω]
  have hdeg : ∀ v : Fin 2, weightedDegree H ω v = 5 := by
    intro v
    have hi : H.incEdges v = {0} := by
      ext e; fin_cases e; simp [H, MultiHypergraph.mem_incEdges_iff]
    rw [weightedDegree_eq_sum, hi]; simp [ω]
  have hminDeg : minWeightedDegree H ω = 5 :=
    le_antisymm (hdeg 0 ▸ minWeightedDegree_le ω (Finset.mem_univ 0))
      (le_minWeightedDegree ⟨0, Finset.mem_univ 0⟩ fun v _ ↦ by rw [hdeg v])
  have hminH : minCut H ω = 5 := by
    apply le_antisymm
    · have hcut0 : H.cutVal ω {0} = 5 := by
        have hc : H.cutEdges {0} = {0} := by
          ext e; fin_cases e; simp [H, MultiHypergraph.mem_cutEdges_iff]
        rw [MultiHypergraph.cutVal_def, hc]; simp [ω]
      rw [← hcut0]
      exact minCut_le_cutVal ω (isNonTrivialCut_singleton (by decide) (Finset.mem_univ 0))
    · rw [le_minCut_iff (by decide)]
      intro A hA
      obtain ⟨_, ⟨u, huA⟩, v, _, hvA⟩ := isNonTrivialCut_iff.mp hA
      exact heavyEdge_cutVal_ge hω (e := 0) (Finset.mem_univ 0) (lamHat := 5) (by norm_num [ω])
        (u := u) (v := v) (Finset.mem_univ u) (Finset.mem_univ v) (by tauto)
  have hV' : (contractEdge H 0 0).verts = {0} := by
    ext v
    rw [contractEdge_verts, mem_contractSet_verts_of_nonempty ⟨0, Finset.mem_univ 0⟩ (by simp [H])]
    fin_cases v <;> simp [H]
  have hE' : (contractEdge H 0 0).edges = ∅ := by
    ext e; fin_cases e; simp [mem_contractEdge_edges_iff]
  have hdeg' : minWeightedDegree (contractEdge H 0 0) ω = 0 := by
    have h0 : weightedDegree (contractEdge H 0 0) ω 0 = 0 := by
      have hi : (contractEdge H 0 0).incEdges 0 = ∅ := by
        ext e; simp [MultiHypergraph.mem_incEdges_iff, hE']
      rw [weightedDegree_eq_sum, hi]; simp
    apply le_antisymm
    · rw [← h0]; exact minWeightedDegree_le ω (by rw [hV']; simp)
    · exact minWeightedDegree_nonneg fun e he ↦ by
        rw [hE'] at he; exact False.elim (Finset.notMem_empty e he)
  exact ⟨H, ω, by decide, hω, hminH, hminDeg, by rw [hV']; simp, hE', hdeg'⟩

/-! ### Rule 4 Counterexample (`main.tex:242-248`) -/

/-- **Counterexample to unguarded Reduction Rule 4 (`main.tex:242-248`) when `H.inc e = H.verts`**:
On a 6-vertex hypergraph `H` (positive weights, all edges of size `≥ 2`, Rules 1–3 inapplicable,
`λ(H) = 2 < 21 = δ_ω(H)`), the spanning hyperedge `e = V` strictly contains `e₁ = {0, 1}` with
no escape path leaving `e` (vacuously, as `V \ e = ∅`), yet contracting `U = {0, 1}` increases
the minimum cut from `2` to `21` (and `min δ_ω(H) λ(H') = 21 > 2`). -/
theorem nestedSubstructure_spanning_edge_counterexample :
    ∃ (H : MultiHypergraph (Fin 6) (Fin 8)) (ω : Fin 8 → ℝ),
      2 ≤ #H.verts ∧
      (∀ f ∈ H.edges, 2 ≤ #(H.inc f) ∧ 0 < ω f) ∧
      (0 : Fin 8) ∈ H.edges ∧ (1 : Fin 8) ∈ H.edges ∧
      H.inc 1 ⊂ H.inc 0 ∧
      NoEscapeEdgePath H 0 (H.inc 1) ∧
      minWeightedDegree H ω = 21 ∧
      (∀ f ∈ H.edges, ω f < minWeightedDegree H ω) ∧
      minCut H ω = 2 ∧
      2 ≤ #(contractSet H (H.inc 1) 0).verts ∧
      minCut (contractSet H (H.inc 1) 0) ω = 21 ∧
      minCut H ω < min (minWeightedDegree H ω) (minCut (contractSet H (H.inc 1) 0) ω) := by
  classical
  let incFn : Fin 8 → Finset (Fin 6)
    | 0 => Finset.univ
    | 1 => {0, 1}
    | 2 => {0, 2}
    | 3 => {0, 4}
    | 4 => {2, 4}
    | 5 => {1, 3}
    | 6 => {1, 5}
    | 7 => {3, 5}
  let H : MultiHypergraph (Fin 6) (Fin 8) := mkUnivHypergraph incFn
  let ω : Fin 8 → ℝ := fun e ↦ if e = 0 ∨ e = 1 then 1 else 10
  have hωpos : ∀ f ∈ H.edges, 2 ≤ #(H.inc f) ∧ 0 < ω f := by
    intro f _; fin_cases f <;> constructor <;> (try decide) <;> simp [ω]
  have hω : ∀ f ∈ H.edges, 0 ≤ ω f := fun f hf ↦ le_of_lt (hωpos f hf).2
  have hnoEsc : NoEscapeEdgePath H 0 (H.inc 1) :=
    noEscapeEdgePath_iff.mpr fun _ _ v _ hvnot ↦ False.elim (hvnot (Finset.mem_univ v))
  have hdeg : ∀ v : Fin 6, weightedDegree H ω v = if v = 0 ∨ v = 1 then 22 else 21 := by
    intro v
    match v with
    | 0 =>
      have hi : H.incEdges 0 = {0, 1, 2, 3} := by
        ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
      rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
    | 1 =>
      have hi : H.incEdges 1 = {0, 1, 5, 6} := by
        ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
      rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
    | 2 =>
      have hi : H.incEdges 2 = {0, 2, 4} := by
        ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
      rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
    | 3 =>
      have hi : H.incEdges 3 = {0, 5, 7} := by
        ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
      rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
    | 4 =>
      have hi : H.incEdges 4 = {0, 3, 4} := by
        ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
      rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
    | 5 =>
      have hi : H.incEdges 5 = {0, 6, 7} := by
        ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
      rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
  have hminDeg : minWeightedDegree H ω = 21 := by
    apply le_antisymm
    · have h2 : weightedDegree H ω 2 = 21 := by
        have h := hdeg 2
        simpa using h
      rw [← h2]; exact minWeightedDegree_le ω (Finset.mem_univ 2)
    · apply le_minWeightedDegree ⟨0, Finset.mem_univ 0⟩
      intro v _; have hv := hdeg v; split_ifs at hv <;> linarith
  have htri_even : ∀ A : Finset (Fin 6),
      ¬ ((0 : Fin 6) ∈ A ∧ (2 : Fin 6) ∈ A ∧ (4 : Fin 6) ∈ A) →
      ¬ ((0 : Fin 6) ∉ A ∧ (2 : Fin 6) ∉ A ∧ (4 : Fin 6) ∉ A) →
      21 ≤ H.cutVal ω A := by
    intro A h1 h2
    obtain ⟨e₁, e₂, hne12, he1S, he2S, he1C, he2C, hw1, hw2⟩ :=
      triangle_split_cutVal_ge (H := H) (ω := ω) (a := (0 : Fin 6)) (b := 2) (c := 4)
        (e_ab := (2 : Fin 8)) (e_bc := 4) (e_ac := 3) (W := 10)
        (by decide) (by decide) (by decide) (Finset.mem_univ _) (Finset.mem_univ _)
        (Finset.mem_univ _) rfl rfl rfl (by simp [ω]) (by simp [ω]) (by simp [ω]) h1 h2
    have h0cut : (0 : Fin 8) ∈ H.cutEdges A := by
      rw [MultiHypergraph.mem_cutEdges_iff]
      refine ⟨Finset.mem_univ 0, ?_, ?_⟩
      · by_contra hall; push Not at hall
        exact h2 ⟨hall 0 (Finset.mem_univ 0), hall 2 (Finset.mem_univ 2),
          hall 4 (Finset.mem_univ 4)⟩
      · by_contra hall; push Not at hall
        exact h1 ⟨hall 0 (Finset.mem_univ 0), hall 2 (Finset.mem_univ 2),
          hall 4 (Finset.mem_univ 4)⟩
    have hne10 : e₁ ≠ 0 := by fin_cases e₁ <;> simp_all
    have hne20 : e₂ ≠ 0 := by fin_cases e₂ <;> simp_all
    rw [H.cutVal_def]
    calc (21 : ℝ) = ω 0 + (ω e₁ + ω e₂) := by simp [ω, hw1, hw2]; norm_num
      _ = ∑ f ∈ ({0, e₁, e₂} : Finset (Fin 8)), ω f := by
        rw [Finset.sum_insert (by simp [hne10.symm, hne20.symm]), Finset.sum_pair hne12]
      _ ≤ ∑ f ∈ H.cutEdges A, ω f :=
        Finset.sum_le_sum_of_subset_of_nonneg (by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact h0cut
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact he1C
            · rw [Finset.mem_singleton.mp hx]; exact he2C)
          (fun f hf _ ↦ hω f (H.cutEdges_subset_edges A hf))
  have htri_odd : ∀ A : Finset (Fin 6),
      ¬ ((1 : Fin 6) ∈ A ∧ (3 : Fin 6) ∈ A ∧ (5 : Fin 6) ∈ A) →
      ¬ ((1 : Fin 6) ∉ A ∧ (3 : Fin 6) ∉ A ∧ (5 : Fin 6) ∉ A) →
      21 ≤ H.cutVal ω A := by
    intro A h1 h2
    obtain ⟨e₁, e₂, hne12, he1S, he2S, he1C, he2C, hw1, hw2⟩ :=
      triangle_split_cutVal_ge (H := H) (ω := ω) (a := (1 : Fin 6)) (b := 3) (c := 5)
        (e_ab := (5 : Fin 8)) (e_bc := 7) (e_ac := 6) (W := 10)
        (by decide) (by decide) (by decide) (Finset.mem_univ _) (Finset.mem_univ _)
        (Finset.mem_univ _) rfl rfl rfl (by simp [ω]) (by simp [ω]) (by simp [ω]) h1 h2
    have h0cut : (0 : Fin 8) ∈ H.cutEdges A := by
      rw [MultiHypergraph.mem_cutEdges_iff]
      refine ⟨Finset.mem_univ 0, ?_, ?_⟩
      · by_contra hall; push Not at hall
        exact h2 ⟨hall 1 (Finset.mem_univ 1), hall 3 (Finset.mem_univ 3),
          hall 5 (Finset.mem_univ 5)⟩
      · by_contra hall; push Not at hall
        exact h1 ⟨hall 1 (Finset.mem_univ 1), hall 3 (Finset.mem_univ 3),
          hall 5 (Finset.mem_univ 5)⟩
    have hne10 : e₁ ≠ 0 := by fin_cases e₁ <;> simp_all
    have hne20 : e₂ ≠ 0 := by fin_cases e₂ <;> simp_all
    rw [H.cutVal_def]
    calc (21 : ℝ) = ω 0 + (ω e₁ + ω e₂) := by simp [ω, hw1, hw2]; norm_num
      _ = ∑ f ∈ ({0, e₁, e₂} : Finset (Fin 8)), ω f := by
        rw [Finset.sum_insert (by simp [hne10.symm, hne20.symm]), Finset.sum_pair hne12]
      _ ≤ ∑ f ∈ H.cutEdges A, ω f :=
        Finset.sum_le_sum_of_subset_of_nonneg (by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact h0cut
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact he1C
            · rw [Finset.mem_singleton.mp hx]; exact he2C)
          (fun f hf _ ↦ hω f (H.cutEdges_subset_edges A hf))
  have hcutEven : H.cutVal ω {0, 2, 4} = 2 := by
    have hc : H.cutEdges {0, 2, 4} = {0, 1} := by
      ext e
      match e with
      | 0 =>
        simp only [H, incFn, MultiHypergraph.mem_cutEdges_iff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, true_or, iff_true]
        exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
      | 1 => simp [H, incFn, MultiHypergraph.mem_cutEdges_iff]
      | 2 => simp [H, incFn, MultiHypergraph.mem_cutEdges_iff]
      | 3 => simp [H, incFn, MultiHypergraph.mem_cutEdges_iff]
      | 4 => simp [H, incFn, MultiHypergraph.mem_cutEdges_iff]
      | 5 => simp [H, incFn, MultiHypergraph.mem_cutEdges_iff]
      | 6 => simp [H, incFn, MultiHypergraph.mem_cutEdges_iff]
      | 7 => simp [H, incFn, MultiHypergraph.mem_cutEdges_iff]
    rw [MultiHypergraph.cutVal_def, hc]; simp [ω]; norm_num
  have hminH : minCut H ω = 2 := by
    apply le_antisymm
    · rw [← hcutEven]
      exact minCut_le_cutVal ω
        (isNonTrivialCut_iff_nonempty_ssubset.mpr ⟨by decide, by dsimp only [H]; decide⟩)
    · rw [le_minCut_iff (by decide)]
      intro A hA
      by_cases hev : ((0 : Fin 6) ∈ A ∧ (2 : Fin 6) ∈ A ∧ (4 : Fin 6) ∈ A) ∨
          ((0 : Fin 6) ∉ A ∧ (2 : Fin 6) ∉ A ∧ (4 : Fin 6) ∉ A)
      · by_cases hodd : ((1 : Fin 6) ∈ A ∧ (3 : Fin 6) ∈ A ∧ (5 : Fin 6) ∈ A) ∨
            ((1 : Fin 6) ∉ A ∧ (3 : Fin 6) ∉ A ∧ (5 : Fin 6) ∉ A)
        · have h01 : (0 : Fin 6) ∈ A ↔ (1 : Fin 6) ∉ A := by
            obtain ⟨_, ⟨u, huA⟩, v, _, hvA⟩ := isNonTrivialCut_iff.mp hA
            rcases hev with ⟨h0, h2, h4⟩ | ⟨h0, h2, h4⟩ <;>
              rcases hodd with ⟨h1, h3, h5⟩ | ⟨h1, h3, h5⟩
            · exfalso
              match v with
              | 0 => exact hvA h0
              | 1 => exact hvA h1
              | 2 => exact hvA h2
              | 3 => exact hvA h3
              | 4 => exact hvA h4
              | 5 => exact hvA h5
            · tauto
            · tauto
            · exfalso
              match u with
              | 0 => exact h0 huA
              | 1 => exact h1 huA
              | 2 => exact h2 huA
              | 3 => exact h3 huA
              | 4 => exact h4 huA
              | 5 => exact h5 huA
          have h01cut : ({0, 1} : Finset (Fin 8)) ⊆ H.cutEdges A := by
            intro e he
            rcases Finset.mem_insert.mp he with rfl | he
            · rw [MultiHypergraph.mem_cutEdges_iff]
              by_cases h0A : (0 : Fin 6) ∈ A
              · exact ⟨Finset.mem_univ 0, ⟨0, Finset.mem_univ 0, h0A⟩,
                  ⟨1, Finset.mem_univ 1, h01.mp h0A⟩⟩
              · exact ⟨Finset.mem_univ 0, ⟨1, Finset.mem_univ 1, by tauto⟩,
                  ⟨0, Finset.mem_univ 0, h0A⟩⟩
            · rw [Finset.mem_singleton.mp he, MultiHypergraph.mem_cutEdges_iff]
              by_cases h0A : (0 : Fin 6) ∈ A
              · exact ⟨Finset.mem_univ 1, ⟨0, by simp [H, incFn], h0A⟩,
                  ⟨1, by simp [H, incFn], h01.mp h0A⟩⟩
              · exact ⟨Finset.mem_univ 1, ⟨1, by simp [H, incFn], by tauto⟩,
                  ⟨0, by simp [H, incFn], h0A⟩⟩
          rw [H.cutVal_def]
          calc (2 : ℝ) = ω 0 + ω 1 := by simp [ω]; norm_num
            _ = ∑ f ∈ ({0, 1} : Finset (Fin 8)), ω f := (Finset.sum_pair (by decide)).symm
            _ ≤ ∑ f ∈ H.cutEdges A, ω f :=
              Finset.sum_le_sum_of_subset_of_nonneg h01cut
                (fun f hf _ ↦ hω f (H.cutEdges_subset_edges A hf))
        · have ⟨h1, h2⟩ := not_or.mp hodd; linarith [htri_odd A h1 h2]
      · have ⟨h1, h2⟩ := not_or.mp hev; linarith [htri_even A h1 h2]
  have hV' : (contractSet H (H.inc 1) 0).verts = {0, 2, 3, 4, 5} := by
    ext v
    rw [mem_contractSet_verts_of_nonempty (by simp [H, incFn]) (by simp [H])]
    fin_cases v <;> simp [H, incFn]
  have hcardV' : 2 ≤ #(contractSet H (H.inc 1) 0).verts := by rw [hV']; decide
  have hminH' : minCut (contractSet H (H.inc 1) 0) ω = 21 := by
    have hcut2 : (contractSet H (H.inc 1) 0).cutVal ω {2} = 21 := by
      rw [contractSet_eq_contract, cutVal_contract_eq_preimage]
      have hpb : pullbackCut H (contractMap (H.inc 1) 0) {2} = {2} := by
        ext v; rw [mem_pullbackCut_iff]
        fin_cases v <;> simp [H, incFn, contractMap_of_mem, contractMap_of_notMem]
      rw [hpb, cutVal_singleton_eq_weightedDegree ω 2
        (fun e he hc ↦ by have := (hωpos e he).1; omega)]
      have h2 : weightedDegree H ω 2 = 21 := by
        have h := hdeg 2
        simpa using h
      exact h2
    apply le_antisymm
    · rw [← hcut2]
      exact minCut_le_cutVal ω (isNonTrivialCut_singleton hcardV' (by rw [hV']; simp))
    · rw [le_minCut_iff hcardV']
      intro A' hA'
      rw [contractSet_eq_contract, cutVal_contract_eq_preimage]
      let A := pullbackCut H (contractMap (H.inc 1) 0) A'
      have hA : IsNonTrivialCut H A := isNonTrivialCut_pullback
        (by rw [← contractSet_eq_contract]; exact hA')
      have h01same : (0 : Fin 6) ∈ A ↔ (1 : Fin 6) ∈ A := by
        simp only [A, H, mem_pullbackCut_iff, Finset.mem_univ, true_and,
          contractMap_of_mem (by simp [H, incFn] : (0 : Fin 6) ∈ H.inc 1),
          contractMap_of_mem (by simp [H, incFn] : (1 : Fin 6) ∈ H.inc 1)]
      by_cases hev : ((0 : Fin 6) ∈ A ∧ (2 : Fin 6) ∈ A ∧ (4 : Fin 6) ∈ A) ∨
          ((0 : Fin 6) ∉ A ∧ (2 : Fin 6) ∉ A ∧ (4 : Fin 6) ∉ A)
      · by_cases hodd : ((1 : Fin 6) ∈ A ∧ (3 : Fin 6) ∈ A ∧ (5 : Fin 6) ∈ A) ∨
            ((1 : Fin 6) ∉ A ∧ (3 : Fin 6) ∉ A ∧ (5 : Fin 6) ∉ A)
        · exfalso
          obtain ⟨_, ⟨u, huA⟩, v, _, hvA⟩ := isNonTrivialCut_iff.mp hA
          rcases hev with ⟨h0, h2, h4⟩ | ⟨h0, h2, h4⟩ <;>
            rcases hodd with ⟨h1, h3, h5⟩ | ⟨h1, h3, h5⟩
          · fin_cases v <;> dsimp only at hvA
            · exact hvA h0
            · exact hvA h1
            · exact hvA h2
            · exact hvA h3
            · exact hvA h4
            · exact hvA h5
          · exact h1 (h01same.mp h0)
          · exact h0 (h01same.mpr h1)
          · fin_cases u <;> dsimp only at huA
            · exact h0 huA
            · exact h1 huA
            · exact h2 huA
            · exact h3 huA
            · exact h4 huA
            · exact h5 huA
        · have ⟨h1, h2⟩ := not_or.mp hodd; exact htri_odd A h1 h2
      · have ⟨h1, h2⟩ := not_or.mp hev; exact htri_even A h1 h2
  refine ⟨H, ω, by decide, hωpos, Finset.mem_univ 0, Finset.mem_univ 1,
    by dsimp only [H, incFn]; decide, hnoEsc, hminDeg, ?_, hminH, hcardV', hminH', ?_⟩
  · intro f _; rw [hminDeg]; simp only [ω]; split_ifs <;> norm_num
  · rw [hminH, hminDeg, hminH']; norm_num

/-! ### Rule 5 Figure 2 Counterexample (`fig:pruningrule5problem`, `main.tex:259, 276`) -/

/-- **Figure 2 (`fig:pruningrule5problem`, `main.tex:259, 276`)**: Concrete 7-vertex hypergraph
with `λ(H) = 6 < 12 = δ_ω(H)` where two adjacent edges `{2, 3}` and `{3, 4}` (weight `6` each)
both satisfy the non-strict inequality `d_ω(3) = 12 ≤ 2 · 6`, and contracting both simultaneously
(merging `{2, 3, 4}`) raises `λ(H')` to `20` (`min 12 20 = 12 > 6`). -/
theorem imbalancedVertex_nonstrict_simultaneous_counterexample :
    ∃ (H : MultiHypergraph (Fin 7) (Fin 8)) (ω : Fin 8 → ℝ),
      2 ≤ #H.verts ∧ (∀ f ∈ H.edges, 2 ≤ #(H.inc f) ∧ 0 < ω f) ∧
      (6 : Fin 8) ∈ H.edges ∧ (7 : Fin 8) ∈ H.edges ∧
      H.inc 6 = {2, 3} ∧ H.inc 7 = {3, 4} ∧
      weightedDegree H ω 3 ≤ 2 * ω 6 ∧ weightedDegree H ω 3 ≤ 2 * ω 7 ∧
      minWeightedDegree H ω = 12 ∧ minCut H ω = 6 ∧
      2 ≤ #(contractSet H ({2, 3, 4} : Finset (Fin 7)) 2).verts ∧
      minCut (contractSet H ({2, 3, 4} : Finset (Fin 7)) 2) ω = 20 ∧
      minCut H ω < min (minWeightedDegree H ω)
        (minCut (contractSet H ({2, 3, 4} : Finset (Fin 7)) 2) ω) := by
  classical
  let incFn : Fin 8 → Finset (Fin 7)
    | 0 => {0, 1}
    | 1 => {0, 2}
    | 2 => {1, 2}
    | 3 => {4, 5}
    | 4 => {4, 6}
    | 5 => {5, 6}
    | 6 => {2, 3}
    | 7 => {3, 4}
  let H : MultiHypergraph (Fin 7) (Fin 8) := mkUnivHypergraph incFn
  let ω : Fin 8 → ℝ := fun e ↦ if e = 6 ∨ e = 7 then 6 else 10
  have hωpos : ∀ f ∈ H.edges, 2 ≤ #(H.inc f) ∧ 0 < ω f := by
    intro f _; fin_cases f <;> constructor <;> (try decide) <;> simp [ω]
  have hω : ∀ f ∈ H.edges, 0 ≤ ω f := fun f hf ↦ le_of_lt (hωpos f hf).2
  have hdeg3 : weightedDegree H ω 3 = 12 := by
    have hi : H.incEdges 3 = {6, 7} := by
      ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
    rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
  have hdeg_ge : ∀ v : Fin 7, 12 ≤ weightedDegree H ω v := by
    intro v
    match v with
    | 0 =>
      have hi : H.incEdges 0 = {0, 1} := by
        ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
      rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
    | 1 =>
      have hi : H.incEdges 1 = {0, 2} := by
        ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
      rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
    | 2 =>
      have hi : H.incEdges 2 = {1, 2, 6} := by
        ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
      rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
    | 3 => linarith [hdeg3]
    | 4 =>
      have hi : H.incEdges 4 = {3, 4, 7} := by
        ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
      rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
    | 5 =>
      have hi : H.incEdges 5 = {3, 5} := by
        ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
      rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
    | 6 =>
      have hi : H.incEdges 6 = {4, 5} := by
        ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
      rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
  have hminDeg : minWeightedDegree H ω = 12 :=
    le_antisymm (hdeg3 ▸ minWeightedDegree_le ω (Finset.mem_univ 3))
      (le_minWeightedDegree ⟨3, Finset.mem_univ 3⟩ fun v _ ↦ hdeg_ge v)
  have htri_left : ∀ A : Finset (Fin 7),
      ¬ ((0 : Fin 7) ∈ A ∧ (1 : Fin 7) ∈ A ∧ (2 : Fin 7) ∈ A) →
      ¬ ((0 : Fin 7) ∉ A ∧ (1 : Fin 7) ∉ A ∧ (2 : Fin 7) ∉ A) →
      20 ≤ H.cutVal ω A := by
    intro A h1 h2
    obtain ⟨e₁, e₂, hne, _, _, he1C, he2C, hw1, hw2⟩ :=
      triangle_split_cutVal_ge (H := H) (ω := ω) (a := (0 : Fin 7)) (b := 1) (c := 2)
        (e_ab := (0 : Fin 8)) (e_bc := 2) (e_ac := 1) (W := 10)
        (by decide) (by decide) (by decide) (Finset.mem_univ _) (Finset.mem_univ _)
        (Finset.mem_univ _) rfl rfl rfl (by simp [ω]) (by simp [ω]) (by simp [ω]) h1 h2
    rw [H.cutVal_def]
    calc (20 : ℝ) = ω e₁ + ω e₂ := by linarith
      _ = ∑ f ∈ ({e₁, e₂} : Finset (Fin 8)), ω f := (Finset.sum_pair hne).symm
      _ ≤ ∑ f ∈ H.cutEdges A, ω f :=
        Finset.sum_le_sum_of_subset_of_nonneg (by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact he1C
          · rw [Finset.mem_singleton.mp hx]; exact he2C)
          (fun f hf _ ↦ hω f (H.cutEdges_subset_edges A hf))
  have htri_right : ∀ A : Finset (Fin 7),
      ¬ ((4 : Fin 7) ∈ A ∧ (5 : Fin 7) ∈ A ∧ (6 : Fin 7) ∈ A) →
      ¬ ((4 : Fin 7) ∉ A ∧ (5 : Fin 7) ∉ A ∧ (6 : Fin 7) ∉ A) →
      20 ≤ H.cutVal ω A := by
    intro A h1 h2
    obtain ⟨e₁, e₂, hne, _, _, he1C, he2C, hw1, hw2⟩ :=
      triangle_split_cutVal_ge (H := H) (ω := ω) (a := (4 : Fin 7)) (b := 5) (c := 6)
        (e_ab := (3 : Fin 8)) (e_bc := 5) (e_ac := 4) (W := 10)
        (by decide) (by decide) (by decide) (Finset.mem_univ _) (Finset.mem_univ _)
        (Finset.mem_univ _) rfl rfl rfl (by simp [ω]) (by simp [ω]) (by simp [ω]) h1 h2
    rw [H.cutVal_def]
    calc (20 : ℝ) = ω e₁ + ω e₂ := by linarith
      _ = ∑ f ∈ ({e₁, e₂} : Finset (Fin 8)), ω f := (Finset.sum_pair hne).symm
      _ ≤ ∑ f ∈ H.cutEdges A, ω f :=
        Finset.sum_le_sum_of_subset_of_nonneg (by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact he1C
          · rw [Finset.mem_singleton.mp hx]; exact he2C)
          (fun f hf _ ↦ hω f (H.cutEdges_subset_edges A hf))
  have hcutL : H.cutVal ω {0, 1, 2} = 6 := by
    have hc : H.cutEdges {0, 1, 2} = {6} := by
      ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_cutEdges_iff]
    rw [MultiHypergraph.cutVal_def, hc]; simp [ω]
  have hminH : minCut H ω = 6 := by
    apply le_antisymm
    · rw [← hcutL]
      exact minCut_le_cutVal ω
        (isNonTrivialCut_iff_nonempty_ssubset.mpr ⟨by decide, by dsimp only [H]; decide⟩)
    · rw [le_minCut_iff (by decide)]
      intro A hA
      by_cases hL : ((0 : Fin 7) ∈ A ∧ (1 : Fin 7) ∈ A ∧ (2 : Fin 7) ∈ A) ∨
          ((0 : Fin 7) ∉ A ∧ (1 : Fin 7) ∉ A ∧ (2 : Fin 7) ∉ A)
      · by_cases hR : ((4 : Fin 7) ∈ A ∧ (5 : Fin 7) ∈ A ∧ (6 : Fin 7) ∈ A) ∨
            ((4 : Fin 7) ∉ A ∧ (5 : Fin 7) ∉ A ∧ (6 : Fin 7) ∉ A)
        · by_cases h23 : (2 : Fin 7) ∈ A ↔ (3 : Fin 7) ∈ A
          · have h34 : (3 : Fin 7) ∈ A ↔ (4 : Fin 7) ∉ A := by
              obtain ⟨_, ⟨u, huA⟩, v, _, hvA⟩ := isNonTrivialCut_iff.mp hA
              rcases hL with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
                rcases hR with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
              · exfalso
                have h3 := h23.mp h2
                match v with
                | 0 => exact hvA h0
                | 1 => exact hvA h1
                | 2 => exact hvA h2
                | 3 => exact hvA h3
                | 4 => exact hvA h4
                | 5 => exact hvA h5
                | 6 => exact hvA h6
              · have h3 := h23.mp h2; tauto
              · have h3 : (3 : Fin 7) ∉ A := fun h ↦ h2 (h23.mpr h); tauto
              · exfalso
                have h3 : (3 : Fin 7) ∉ A := fun h ↦ h2 (h23.mpr h)
                match u with
                | 0 => exact h0 huA
                | 1 => exact h1 huA
                | 2 => exact h2 huA
                | 3 => exact h3 huA
                | 4 => exact h4 huA
                | 5 => exact h5 huA
                | 6 => exact h6 huA
            exact heavyEdge_cutVal_ge hω (e := 7) (Finset.mem_univ 7) (lamHat := 6)
              (by simp [ω]) (u := 3) (v := 4) (by simp [H, incFn]) (by simp [H, incFn]) h34
          · exact heavyEdge_cutVal_ge hω (e := 6) (Finset.mem_univ 6) (lamHat := 6)
              (by simp [ω]) (u := 2) (v := 3) (by simp [H, incFn]) (by simp [H, incFn]) (by tauto)
        · have ⟨h1, h2⟩ := not_or.mp hR; linarith [htri_right A h1 h2]
      · have ⟨h1, h2⟩ := not_or.mp hL; linarith [htri_left A h1 h2]
  let S : Finset (Fin 7) := {2, 3, 4}
  have hV' : (contractSet H S 2).verts = {0, 1, 2, 5, 6} := by
    ext v
    rw [mem_contractSet_verts_of_nonempty (by decide : S.Nonempty) (by simp [H])]
    fin_cases v <;> simp [S, H]
  have hcardV' : 2 ≤ #(contractSet H S 2).verts := by rw [hV']; decide
  have hminH' : minCut (contractSet H S 2) ω = 20 := by
    have hcut0 : (contractSet H S 2).cutVal ω {0} = 20 := by
      rw [contractSet_eq_contract, cutVal_contract_eq_preimage]
      have hpb : pullbackCut H (contractMap S 2) {0} = {0} := by
        ext v; rw [mem_pullbackCut_iff]
        fin_cases v <;> simp [S, H, contractMap_of_mem, contractMap_of_notMem]
      rw [hpb, cutVal_singleton_eq_weightedDegree ω 0
        (fun e he hc ↦ by have := (hωpos e he).1; omega)]
      have hi : H.incEdges 0 = {0, 1} := by
        ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
      rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
    apply le_antisymm
    · rw [← hcut0]
      exact minCut_le_cutVal ω (isNonTrivialCut_singleton hcardV' (by rw [hV']; simp))
    · rw [le_minCut_iff hcardV']
      intro A' hA'
      rw [contractSet_eq_contract, cutVal_contract_eq_preimage]
      let A := pullbackCut H (contractMap S 2) A'
      have hA : IsNonTrivialCut H A := isNonTrivialCut_pullback
        (by rw [← contractSet_eq_contract]; exact hA')
      have h23 : (2 : Fin 7) ∈ A ↔ (3 : Fin 7) ∈ A := by
        simp only [A, H, mem_pullbackCut_iff, Finset.mem_univ, true_and,
          contractMap_of_mem (by decide : (2 : Fin 7) ∈ S),
          contractMap_of_mem (by decide : (3 : Fin 7) ∈ S)]
      have h24 : (2 : Fin 7) ∈ A ↔ (4 : Fin 7) ∈ A := by
        simp only [A, H, mem_pullbackCut_iff, Finset.mem_univ, true_and,
          contractMap_of_mem (by decide : (2 : Fin 7) ∈ S),
          contractMap_of_mem (by decide : (4 : Fin 7) ∈ S)]
      by_cases hL : ((0 : Fin 7) ∈ A ∧ (1 : Fin 7) ∈ A ∧ (2 : Fin 7) ∈ A) ∨
          ((0 : Fin 7) ∉ A ∧ (1 : Fin 7) ∉ A ∧ (2 : Fin 7) ∉ A)
      · by_cases hR : ((4 : Fin 7) ∈ A ∧ (5 : Fin 7) ∈ A ∧ (6 : Fin 7) ∈ A) ∨
            ((4 : Fin 7) ∉ A ∧ (5 : Fin 7) ∉ A ∧ (6 : Fin 7) ∉ A)
        · exfalso
          obtain ⟨_, ⟨u, huA⟩, v, _, hvA⟩ := isNonTrivialCut_iff.mp hA
          rcases hL with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
            rcases hR with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
          · have h3 := h23.mp h2
            fin_cases v <;> dsimp only at hvA
            · exact hvA h0
            · exact hvA h1
            · exact hvA h2
            · exact hvA h3
            · exact hvA h4
            · exact hvA h5
            · exact hvA h6
          · exact h4 (h24.mp h2)
          · exact h2 (h24.mpr h4)
          · have h3 : (3 : Fin 7) ∉ A := fun h ↦ h2 (h23.mpr h)
            fin_cases u <;> dsimp only at huA
            · exact h0 huA
            · exact h1 huA
            · exact h2 huA
            · exact h3 huA
            · exact h4 huA
            · exact h5 huA
            · exact h6 huA
        · have ⟨h1, h2⟩ := not_or.mp hR; exact htri_right A h1 h2
      · have ⟨h1, h2⟩ := not_or.mp hL; exact htri_left A h1 h2
  refine ⟨H, ω, by decide, hωpos, Finset.mem_univ 6, Finset.mem_univ 7, rfl, rfl,
    by rw [hdeg3]; simp [ω]; norm_num, by rw [hdeg3]; simp [ω]; norm_num,
    hminDeg, hminH, hcardV', hminH', ?_⟩
  rw [hminH, hminDeg, hminH']; norm_num

/-! ### Rule 6 Counterexample (`main.tex:263-267`) -/

/-- **Counterexample to the literal disjunctive `or` condition in Reduction Rule 6
(`main.tex:263-267`)**: On a 4-vertex graph `H` (`u = 0, w = 1, v = 2, x = 3`) with edges
`{0, 1}` (wt 10), `{2, 3}` (wt 10), `{0, 2}` (wt 1), `{1, 2}` (wt 1), the triangle `(0, 2, 1)`
satisfies the paper's literal disjunctive inequality `d_ω(0) = 11 < 22 = 2 (ω(e_{02}) + ω(e_{01}))`
with `λ(H) = 2 < 10 = δ_ω(H)`, yet contracting `e_{02} = {0, 2}` increases `λ` from `2` to `10`
(and `min δ_ω(H) λ(H') = 10 > 2`). -/
theorem imbalancedTriangle_disjunction_counterexample :
    ∃ (H : MultiHypergraph (Fin 4) (Fin 4)) (ω : Fin 4 → ℝ),
      2 ≤ #H.verts ∧ (∀ f ∈ H.edges, 2 ≤ #(H.inc f) ∧ 0 < ω f) ∧
      (2 : Fin 4) ∈ H.edges ∧ (0 : Fin 4) ∈ H.edges ∧ (3 : Fin 4) ∈ H.edges ∧
      H.inc 2 = {0, 2} ∧ H.inc 0 = {0, 1} ∧ H.inc 3 = {2, 1} ∧
      weightedDegree H ω 0 < 2 * (ω 2 + ω 0) ∧
      minWeightedDegree H ω = 10 ∧ minCut H ω = 2 ∧
      2 ≤ #(contractEdge H 2 0).verts ∧
      minCut (contractEdge H 2 0) ω = 10 ∧
      minCut H ω < min (minWeightedDegree H ω) (minCut (contractEdge H 2 0) ω) := by
  classical
  let incFn : Fin 4 → Finset (Fin 4)
    | 0 => {0, 1}
    | 1 => {2, 3}
    | 2 => {0, 2}
    | 3 => {2, 1}
  let H : MultiHypergraph (Fin 4) (Fin 4) := mkUnivHypergraph incFn
  let ω : Fin 4 → ℝ := fun e ↦ if e = 0 ∨ e = 1 then 10 else 1
  have hωpos : ∀ f ∈ H.edges, 2 ≤ #(H.inc f) ∧ 0 < ω f := by
    intro f _; fin_cases f <;> constructor <;> (try decide) <;> simp [ω]
  have hω : ∀ f ∈ H.edges, 0 ≤ ω f := fun f hf ↦ le_of_lt (hωpos f hf).2
  have hdeg0 : weightedDegree H ω 0 = 11 := by
    have hi : H.incEdges 0 = {0, 2} := by
      ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
    rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
  have hdeg1 : weightedDegree H ω 1 = 11 := by
    have hi : H.incEdges 1 = {0, 3} := by
      ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
    rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
  have hdeg2 : weightedDegree H ω 2 = 12 := by
    have hi : H.incEdges 2 = {1, 2, 3} := by
      ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
    rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
  have hdeg3 : weightedDegree H ω 3 = 10 := by
    have hi : H.incEdges 3 = {1} := by
      ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
    rw [weightedDegree_eq_sum, hi]; simp [ω]
  have hminDeg : minWeightedDegree H ω = 10 := by
    apply le_antisymm (hdeg3 ▸ minWeightedDegree_le ω (Finset.mem_univ 3))
    apply le_minWeightedDegree ⟨3, Finset.mem_univ 3⟩
    intro v _
    match v with
    | 0 => linarith [hdeg0]
    | 1 => linarith [hdeg1]
    | 2 => linarith [hdeg2]
    | 3 => linarith [hdeg3]
  have hcut01 : H.cutVal ω {0, 1} = 2 := by
    have hc : H.cutEdges {0, 1} = {2, 3} := by
      ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_cutEdges_iff]
    rw [MultiHypergraph.cutVal_def, hc]; simp [ω]; norm_num
  have hminH : minCut H ω = 2 := by
    apply le_antisymm
    · rw [← hcut01]
      exact minCut_le_cutVal ω
        (isNonTrivialCut_iff_nonempty_ssubset.mpr ⟨by decide, by dsimp only [H]; decide⟩)
    · rw [le_minCut_iff (by decide)]
      intro A hA
      by_cases h01 : (0 : Fin 4) ∈ A ↔ (1 : Fin 4) ∈ A
      · by_cases h23 : (2 : Fin 4) ∈ A ↔ (3 : Fin 4) ∈ A
        · have h02 : (0 : Fin 4) ∈ A ↔ (2 : Fin 4) ∉ A := by
            obtain ⟨_, ⟨u, huA⟩, v, _, hvA⟩ := isNonTrivialCut_iff.mp hA
            fin_cases u <;> fin_cases v <;> tauto
          have hsub : ({2, 3} : Finset (Fin 4)) ⊆ H.cutEdges A := by
            intro e he
            rcases Finset.mem_insert.mp he with rfl | he
            · rw [MultiHypergraph.mem_cutEdges_iff]
              by_cases h0A : (0 : Fin 4) ∈ A
              · exact ⟨Finset.mem_univ 2, ⟨0, by simp [H, incFn], h0A⟩,
                  ⟨2, by simp [H, incFn], h02.mp h0A⟩⟩
              · exact ⟨Finset.mem_univ 2, ⟨2, by simp [H, incFn], by tauto⟩,
                  ⟨0, by simp [H, incFn], h0A⟩⟩
            · rw [Finset.mem_singleton.mp he, MultiHypergraph.mem_cutEdges_iff]
              by_cases h1A : (1 : Fin 4) ∈ A
              · exact ⟨Finset.mem_univ 3, ⟨1, by simp [H, incFn], h1A⟩,
                  ⟨2, by simp [H, incFn], h02.mp (h01.mpr h1A)⟩⟩
              · exact ⟨Finset.mem_univ 3, ⟨2, by simp [H, incFn], by tauto⟩,
                  ⟨1, by simp [H, incFn], h1A⟩⟩
          rw [H.cutVal_def]
          calc (2 : ℝ) = ω 2 + ω 3 := by simp [ω]; norm_num
            _ = ∑ f ∈ ({2, 3} : Finset (Fin 4)), ω f := (Finset.sum_pair (by decide)).symm
            _ ≤ ∑ f ∈ H.cutEdges A, ω f :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun f hf _ ↦ hω f (H.cutEdges_subset_edges A hf))
        · linarith [heavyEdge_cutVal_ge hω (e := 1) (Finset.mem_univ 1) (lamHat := 10)
            (by simp [ω]) (A := A) (u := 2) (v := 3) (by simp [H, incFn]) (by simp [H, incFn])
            (by tauto)]
      · linarith [heavyEdge_cutVal_ge hω (e := 0) (Finset.mem_univ 0) (lamHat := 10)
          (by simp [ω]) (A := A) (u := 0) (v := 1) (by simp [H, incFn]) (by simp [H, incFn])
          (by tauto)]
  have hV' : (contractEdge H 2 0).verts = {0, 1, 3} := by
    ext v
    rw [contractEdge_verts, mem_contractSet_verts_of_nonempty (by simp [H, incFn]) (by simp [H])]
    fin_cases v <;> simp [H, incFn]
  have hcardV' : 2 ≤ #(contractEdge H 2 0).verts := by rw [hV']; decide
  have hminH' : minCut (contractEdge H 2 0) ω = 10 := by
    have hcut3 : (contractEdge H 2 0).cutVal ω {3} = 10 := by
      rw [cutVal_contractEdge_eq_contractSet, contractSet_eq_contract, cutVal_contract_eq_preimage]
      have hpb : pullbackCut H (contractMap (H.inc 2) 0) {3} = {3} := by
        ext v; rw [mem_pullbackCut_iff]
        fin_cases v <;> simp [H, incFn, contractMap_of_mem, contractMap_of_notMem]
      rw [hpb, cutVal_singleton_eq_weightedDegree ω 3
        (fun e he hc ↦ by have := (hωpos e he).1; omega), hdeg3]
    apply le_antisymm
    · rw [← hcut3]
      exact minCut_le_cutVal ω (isNonTrivialCut_singleton hcardV' (by rw [hV']; simp))
    · rw [le_minCut_iff hcardV']
      intro A' hA'
      rw [cutVal_contractEdge_eq_contractSet, contractSet_eq_contract, cutVal_contract_eq_preimage]
      let A := pullbackCut H (contractMap (H.inc 2) 0) A'
      have hA : IsNonTrivialCut H A := isNonTrivialCut_pullback
        (isNonTrivialCut_iff_nonempty_ssubset.mpr
          ⟨hA'.nonempty, by
            rw [← contractSet_eq_contract, ← contractEdge_verts]; exact hA'.ssubset_verts⟩)
      have h02same : (0 : Fin 4) ∈ A ↔ (2 : Fin 4) ∈ A := by
        simp only [A, H, mem_pullbackCut_iff, Finset.mem_univ, true_and,
          contractMap_of_mem (by simp [H, incFn] : (0 : Fin 4) ∈ H.inc 2),
          contractMap_of_mem (by simp [H, incFn] : (2 : Fin 4) ∈ H.inc 2)]
      by_cases h01 : (0 : Fin 4) ∈ A ↔ (1 : Fin 4) ∈ A
      · have h23 : (2 : Fin 4) ∈ A ↔ (3 : Fin 4) ∉ A := by
          obtain ⟨_, ⟨u, huA⟩, v, _, hvA⟩ := isNonTrivialCut_iff.mp hA
          fin_cases u <;> fin_cases v <;> tauto
        exact heavyEdge_cutVal_ge hω (e := 1) (Finset.mem_univ 1) (lamHat := 10)
          (by simp [ω]) (u := 2) (v := 3) (by simp [H, incFn]) (by simp [H, incFn]) h23
      · exact heavyEdge_cutVal_ge hω (e := 0) (Finset.mem_univ 0) (lamHat := 10)
          (by simp [ω]) (u := 0) (v := 1) (by simp [H, incFn]) (by simp [H, incFn]) (by tauto)
  refine ⟨H, ω, by decide, hωpos, Finset.mem_univ 2, Finset.mem_univ 0, Finset.mem_univ 3,
    rfl, rfl, rfl, by rw [hdeg0]; simp [ω]; norm_num, hminDeg, hminH, hcardV', hminH', ?_⟩
  rw [hminH, hminDeg, hminH']; norm_num

/-! ### Eq. (4) Self-Loop Witness (`main.tex:315, 319`) and Intended-Domain Joint Non-Vacuity -/

/-- **Eq. (4) self-loop distinction witness (`main.tex:315, 319`)**: On a 5-vertex hypergraph with
two 3-edges `{0, 1, 2}` and `{0, 3, 4}` (weight `2` each) and initial singleton clusters `{0}`,
`{1}`, the literal Eq. (4) score at vertex `0` strictly favors its own singleton cluster `{0}`
(`score = 2 > 1`), whereas the loopless clique-expansion score strictly favors `{1}` (`0 < 1`). -/
theorem absorptionScore_selfLoop_argmax_witness :
    ∃ (H : MultiHypergraph (Fin 5) (Fin 2)) (ω : Fin 2 → ℝ),
      (∀ e ∈ H.edges, 2 ≤ #(H.inc e)) ∧
      absorptionScore H ω 0 {0} = 2 ∧
      absorptionScore H ω 0 {1} = 1 ∧
      absorptionScoreLoopless H ω 0 {0} = 0 ∧
      absorptionScoreLoopless H ω 0 {1} = 1 := by
  classical
  let H : MultiHypergraph (Fin 5) (Fin 2) := mkUnivHypergraph fun e ↦
    if e = 0 then ({0, 1, 2} : Finset (Fin 5)) else ({0, 3, 4} : Finset (Fin 5))
  let ω : Fin 2 → ℝ := fun _ ↦ 2
  have hge2 : ∀ e ∈ H.edges, 2 ≤ #(H.inc e) := by intro e _; fin_cases e <;> decide
  have hi0 : H.incEdges 0 = ({0, 1} : Finset (Fin 2)) := by
    ext e; fin_cases e <;> simp [H, MultiHypergraph.mem_incEdges_iff]
  have hs0 : absorptionScore H ω 0 {0} = 2 := by
    rw [absorptionScore_eq_sum, hi0, Finset.sum_pair (by decide)]
    have hc0 : #((H.inc 0) ∩ ({0} : Finset (Fin 5))) = 1 := by decide
    have hc1 : #((H.inc 1) ∩ ({0} : Finset (Fin 5))) = 1 := by decide
    have he0 : #(H.inc 0) = 3 := by decide
    have he1 : #(H.inc 1) = 3 := by decide
    simp only [hc0, hc1, he0, he1, ω]; norm_num
  have hs1 : absorptionScore H ω 0 {1} = 1 := by
    rw [absorptionScore_eq_sum, hi0, Finset.sum_pair (by decide)]
    have hc0 : #((H.inc 0) ∩ ({1} : Finset (Fin 5))) = 1 := by decide
    have hc1 : #((H.inc 1) ∩ ({1} : Finset (Fin 5))) = 0 := by decide
    have he0 : #(H.inc 0) = 3 := by decide
    have he1 : #(H.inc 1) = 3 := by decide
    simp only [hc0, hc1, he0, he1, ω]; norm_num
  have hl0 : absorptionScoreLoopless H ω 0 {0} = 0 := by
    rw [absorptionScoreLoopless_eq_sum, hi0, Finset.sum_pair (by decide)]
    have hc0 : #((H.inc 0).erase 0 ∩ ({0} : Finset (Fin 5))) = 0 := by decide
    have hc1 : #((H.inc 1).erase 0 ∩ ({0} : Finset (Fin 5))) = 0 := by decide
    simp only [hc0, hc1, Nat.cast_zero, zero_mul, add_zero]
  have hl1 : absorptionScoreLoopless H ω 0 {1} = 1 := by
    have hdiff := absorptionScore_eq_loopless_add_selfLoop ω hge2 0 {1}
    have hnot : (0 : Fin 5) ∉ ({1} : Finset (Fin 5)) := by decide
    simp only [hnot, ↓reduceIte, add_zero] at hdiff
    linarith
  exact ⟨H, ω, hge2, hs0, hs1, hl0, hl1⟩

/-- **Intended-domain joint non-vacuity witness**: A concrete non-degenerate 5-vertex weighted
multi-hypergraph with genuine size-3 hyperedges, parallel hyperedges, proper nested substructure
(`e_nested ⊂ e_parent ⊂ V`), heavy overlap (`≥ 2` hyperedges with overlap size `≥ 2`),
strictly non-trivial minimum cut (`λ(H) < δ_ω(H)`), exact BIP optimality, and a verified
multi-step `HeiCutExactStep` reduction sequence. -/
theorem intended_domain_joint_nonvacuity_witness :
    ∃ (H : MultiHypergraph (Fin 5) (Fin 5)) (ω : Fin 5 → ℝ),
      2 ≤ #H.verts ∧
      (∀ e ∈ H.edges, 2 ≤ #(H.inc e) ∧ 0 < ω e) ∧
      -- Genuine size-3 hyperedge and parallel hyperedges
      #(H.inc 0) = 3 ∧ H.inc 1 = H.inc 2 ∧ (1 : Fin 5) ≠ 2 ∧
      -- Non-trivial minimum cut strictly below minimum weighted degree
      minCut H ω = 1 ∧ minWeightedDegree H ω = 5 ∧ minCut H ω < minWeightedDegree H ω ∧
      -- Exact BIP optimality holds on `H`
      bipOpt H ω = minCut H ω ∧
      -- Repaired Rule 4 applies to proper hyperedge `e = 0` (`{0, 1, 2} ⊂ V`) and `U = {0, 1}`
      H.inc 0 ⊂ H.verts ∧ H.inc 1 ⊂ H.inc 0 ∧ NoEscapeEdgePath H 0 (H.inc 1) ∧
      -- Rule 3 HeavyOverlap applies to parallel pair `{1, 2}` (`ω(1) + ω(2) = 6 ≥ 5 = δ_ω`)
      2 ≤ #(hyperedgeOverlap H {1, 2}) ∧
      minWeightedDegree H ω ≤ ∑ e ∈ ({1, 2} : Finset (Fin 5)), ω e ∧
      -- Multi-step exact reduction sequence reaches a smaller hypergraph preserving the invariant
      ∃ H' lamHat',
        Relation.ReflTransGen (HeiCutExactStep ω) (H, minWeightedDegree H ω) (H', lamHat') ∧
        #H'.verts < #H.verts ∧ min lamHat' (minCut H' ω) = minCut H ω := by
  classical
  -- `e₀ = {0, 1, 2}` (wt 4), parallel `e₁ = e₂ = {0, 1}` (wt 3 each), `e₃ = {3, 4}` (wt 5),
  -- bridge `e₄ = {2, 3}` (wt 1); degrees: 10, 10, 5, 6, 5 (`δ_ω = 5`, `λ = 1`).
  let incFn : Fin 5 → Finset (Fin 5)
    | 0 => {0, 1, 2}
    | 1 => {0, 1}
    | 2 => {0, 1}
    | 3 => {3, 4}
    | 4 => {2, 3}
  let H : MultiHypergraph (Fin 5) (Fin 5) := mkUnivHypergraph incFn
  let ω : Fin 5 → ℝ
    | 0 => 4
    | 1 => 3
    | 2 => 3
    | 3 => 5
    | 4 => 1
  have hωpos : ∀ e ∈ H.edges, 2 ≤ #(H.inc e) ∧ 0 < ω e := by
    intro e _; fin_cases e <;> constructor <;> (try decide) <;> simp [ω]
  have hω : ∀ e ∈ H.edges, 0 ≤ ω e := fun e he ↦ le_of_lt (hωpos e he).2
  have hdeg2 : weightedDegree H ω 2 = 5 := by
    have hi : H.incEdges 2 = {0, 4} := by
      ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
    rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
  have hdeg_ge : ∀ v : Fin 5, 5 ≤ weightedDegree H ω v := by
    intro v
    match v with
    | 0 =>
      have hi : H.incEdges 0 = {0, 1, 2} := by
        ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
      rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
    | 1 =>
      have hi : H.incEdges 1 = {0, 1, 2} := by
        ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
      rw [weightedDegree_eq_sum, hi]; simp [ω]; norm_num
    | 2 => linarith [hdeg2]
    | 3 =>
      have hi : H.incEdges 3 = {3, 4} := by
        ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
      rw [weightedDegree_eq_sum, hi]; simp only [Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4), ω]
      norm_num
    | 4 =>
      have hi : H.incEdges 4 = {3} := by
        ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_incEdges_iff]
      rw [weightedDegree_eq_sum, hi]; simp only [Finset.sum_singleton, ω]
      norm_num
  have hminDeg : minWeightedDegree H ω = 5 :=
    le_antisymm (hdeg2 ▸ minWeightedDegree_le ω (Finset.mem_univ 2))
      (le_minWeightedDegree ⟨2, Finset.mem_univ 2⟩ fun v _ ↦ hdeg_ge v)
  have hcut012 : H.cutVal ω {0, 1, 2} = 1 := by
    have hc : H.cutEdges {0, 1, 2} = {4} := by
      ext e; fin_cases e <;> simp [H, incFn, MultiHypergraph.mem_cutEdges_iff]
    rw [MultiHypergraph.cutVal_def, hc]; simp [ω]
  have hminH : minCut H ω = 1 := by
    apply le_antisymm
    · rw [← hcut012]
      exact minCut_le_cutVal ω
        (isNonTrivialCut_iff_nonempty_ssubset.mpr ⟨by decide, by dsimp only [H]; decide⟩)
    · rw [le_minCut_iff (by decide)]
      intro A hA
      by_cases h012 : ((0 : Fin 5) ∈ A ∧ (1 : Fin 5) ∈ A ∧ (2 : Fin 5) ∈ A) ∨
          ((0 : Fin 5) ∉ A ∧ (1 : Fin 5) ∉ A ∧ (2 : Fin 5) ∉ A)
      · by_cases h34 : (3 : Fin 5) ∈ A ↔ (4 : Fin 5) ∈ A
        · have h23 : (2 : Fin 5) ∈ A ↔ (3 : Fin 5) ∉ A := by
            obtain ⟨_, ⟨u, huA⟩, v, _, hvA⟩ := isNonTrivialCut_iff.mp hA
            rcases h012 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> fin_cases u <;> fin_cases v <;> tauto
          exact heavyEdge_cutVal_ge hω (e := 4) (Finset.mem_univ 4) (lamHat := 1)
            (by norm_num [ω]) (u := 2) (v := 3) (by simp [H, incFn]) (by simp [H, incFn]) h23
        · linarith [heavyEdge_cutVal_ge hω (e := 3) (Finset.mem_univ 3) (lamHat := 5)
            (by norm_num [ω]) (A := A) (u := 3) (v := 4) (by simp [H, incFn]) (by simp [H, incFn])
            (by tauto)]
      · -- `e₀ = {0, 1, 2}` is split, contributing `ω 0 = 4 ≥ 1`
        have h0cut : (0 : Fin 5) ∈ H.cutEdges A := by
          rw [MultiHypergraph.mem_cutEdges_iff]
          have ⟨h1, h2⟩ := not_or.mp h012
          refine ⟨Finset.mem_univ 0, ?_, ?_⟩
          · by_contra hall; push Not at hall
            exact h2 ⟨hall 0 (by simp [H, incFn]), hall 1 (by simp [H, incFn]),
              hall 2 (by simp [H, incFn])⟩
          · by_contra hall; push Not at hall
            exact h1 ⟨hall 0 (by simp [H, incFn]), hall 1 (by simp [H, incFn]),
              hall 2 (by simp [H, incFn])⟩
        rw [H.cutVal_def]
        calc (1 : ℝ) ≤ ω 0 := by norm_num [ω]
          _ = ∑ f ∈ ({0} : Finset (Fin 5)), ω f := (Finset.sum_singleton _ _).symm
          _ ≤ ∑ f ∈ H.cutEdges A, ω f := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.singleton_subset_iff.mpr h0cut)
              (fun f hf _ ↦ hω f (H.cutEdges_subset_edges A hf))
  have hnoEsc : NoEscapeEdgePath H 0 (H.inc 1) := by
    rw [noEscapeEdgePath_iff]
    intro u hu v _ hvnot ⟨P, hP⟩
    have hreach := vertReachable_of_isConnectedEdgePathBetween hP
    -- In `nonSupersetSubhypergraph H 0`, `0` is removed, so edges from `{0, 1}` stay in `{0, 1}`
    have hclosed : ∀ x y : Fin 5,
        Relation.ReflTransGen (nonSupersetSubhypergraph H 0).Adj x y →
        x ∈ ({0, 1} : Finset (Fin 5)) → y ∈ ({0, 1} : Finset (Fin 5)) := by
      intro x y hrt hx01
      induction hrt with
      | refl => exact hx01
      | @tail a b _ hab ih =>
        obtain ⟨f, hf', ha, hb⟩ := (MultiHypergraph.adj_def _ a b).mp hab
        rw [nonSupersetSubhypergraph_inc_of_mem_edges hf'] at ha hb
        have hfne0 : ¬ (H.inc 0 ⊆ H.inc f) :=
          (mem_nonSupersetSubhypergraph_edges_iff.mp hf').2
        match f with
        | 0 => exact False.elim (hfne0 Finset.Subset.rfl)
        | 1 => exact hb
        | 2 => exact hb
        | 3 =>
          simp only [H, incFn, Finset.mem_insert, Finset.mem_singleton] at ha ih
          rcases ha with rfl | rfl <;> simp at ih
        | 4 =>
          simp only [H, incFn, Finset.mem_insert, Finset.mem_singleton] at ha ih
          rcases ha with rfl | rfl <;> simp at ih
    have hv01 : v ∈ ({0, 1} : Finset (Fin 5)) :=
      hclosed u v ((MultiHypergraph.vertReachable_def _ u v).mp hreach).2.2 hu
    apply hvnot
    simp only [H, incFn, Finset.mem_insert, Finset.mem_singleton] at hv01 ⊢
    tauto
  have hov : hyperedgeOverlap H {1, 2} = {0, 1} := by
    ext v; rw [mem_hyperedgeOverlap_iff]
    fin_cases v <;> simp [H, incFn]
  have hstep_ov : HeiCutExactStep ω (H, minWeightedDegree H ω)
      (contractSet H (hyperedgeOverlap H {1, 2}) 0, minWeightedDegree H ω) :=
    HeiCutExactStep.rule3HeavyOverlap H (minWeightedDegree H ω) (by decide) {1, 2}
      (fun _ _ ↦ Finset.mem_univ _) (by decide) (by rw [hov]; decide)
      (by rw [hminDeg, Finset.sum_pair (by decide)]; norm_num [ω]) 0 (by rw [hov]; simp)
  have hV' : (contractSet H (hyperedgeOverlap H {1, 2}) 0).verts = {0, 2, 3, 4} := by
    ext v
    rw [mem_contractSet_verts_of_nonempty (by rw [hov]; decide) (by simp [H]), hov]
    fin_cases v <;> simp [H]
  have hterm := (heiCut_termination_exact (by decide) hω
    (Relation.ReflTransGen.single hstep_ov)).2.2 (by rw [hV']; decide)
  have hω' : ∀ e ∈ (contractSet H (hyperedgeOverlap H {1, 2}) 0).edges, 0 ≤ ω e :=
    fun e he ↦ hω e (by rw [contractSet_edges] at he; exact he)
  rw [bipOpt_eq_minCut (by rw [hV']; decide) hω'] at hterm
  refine ⟨H, ω, by decide, hωpos, by decide, rfl, by decide, hminH, hminDeg,
    by rw [hminH, hminDeg]; norm_num, bipOpt_eq_minCut (by decide) hω,
    by dsimp only [H, incFn]; decide, by dsimp only [H, incFn]; decide, hnoEsc,
    by rw [hov]; decide, by rw [hminDeg, Finset.sum_pair (by decide)]; norm_num [ω],
    contractSet H (hyperedgeOverlap H {1, 2}) 0, minWeightedDegree H ω,
    Relation.ReflTransGen.single hstep_ov, by rw [hV']; decide, hterm⟩

end Papers.arxiv_2504_19842
