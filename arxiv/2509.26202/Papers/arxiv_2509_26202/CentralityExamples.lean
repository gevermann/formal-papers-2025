module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjiang Bu, Yue Chu, Qingying Zhang,
   Jiang Zhou, "Perron-Frobenius theorem for dual tensors and its applications",
   arXiv:2509.26202, https://arxiv.org/abs/2509.26202. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26202.HypergraphCentrality
public import TauCeti.Combinatorics.Hypergraph.Basic

import PaperLib.Combinatorics.Hypergraph.SpectralDigraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases

/-!
# Concrete Dual Centrality Computations for Regular Graphs and Hypergraphs

This module formalizes Section 5 of Changjiang Bu, Yue Chu, Qingying Zhang, and Jiang Zhou,
"Perron-Frobenius theorem for dual tensors and its applications" (`arXiv:2509.26202`), plus
figure-derived regular graph and hypergraph examples (`graph1.png`, `hypergraph2.png`) and
Tables 1, 3, and 4:

1. **Perturbation independence (`stdPartVec_centralityVector_indep`)**: adding any dual
   perturbation `𝒜_d` to `H.adjTensor m` leaves the standard eigenvector centrality `x_s`
   unchanged (`0928.tex:300`).
2. **Example 1 (`graph1.png`, Figure 1, Table 1, `0928.tex:303-333`)**: `fig1Graph` on `Fin 8`
   (connected `3`-regular graph on 8 vertices, outer 8-cycle with chords `(0,4),(1,7),(2,5),(3,6)`
   where `i : Fin 8` corresponds to vertex `i + 1`), perturbed on the triangle `{0, 1, 7}`
   (`{1, 2, 8}`), yielding `λ_s = 3`, `λ_d = 3/4`, exact `x_d`, 4-decimal numerical bounds
   matching Table 1 within `5e-5`, and the ranking `1 = 2 = 8 > 3 = 5 = 7 > 4 = 6`.
3. **Example 2 (`hypergraph2.png`, Figure 2, Tables 3 & 4, `0928.tex:351-400`)**: `fig2Uniform`
   and `fig2Hypergraph` on `Fin 9` (connected `2`-regular `3`-uniform hypergraph with 6
   hyperedges), analyzed under:
   - Perturbation of `{0, 1, 2}` (`{1, 2, 3}`): `λ_s = 2`, `λ_d = 2/3`, exact `x_d`, 4-decimal
     bounds matching Table 3 within `5e-5`, and ranking `1 = 2 = 3 > 4 = 5 = 6 = 7 = 8 = 9`.
   - Perturbation of `{3, 4, 5}` (`{4, 5, 6}`): `λ_s = 2`, `λ_d = 2/3`, exact `x_d`, 4-decimal
     bounds matching Table 4 within `5e-5`, and ranking `4 = 5 > 6 > 1 > 2 > 7 > 3 > 8 = 9`.

## Source correspondence

* `0928.tex:300`: `stdPartVec_centralityVector_indep`.
* `0928.tex:303-333`, `graph1.png`, Table 1: `fig1Graph`, `fig1Perturb`, `fig1_centrality_exact`,
  `fig1_table1_bounds`, `fig1_ranking`.
* `0928.tex:351-400`, `hypergraph2.png`, Tables 3–4: `fig2Uniform`, `fig2Hypergraph`,
  `fig2_table3_exact`, `fig2_table3_bounds`, `fig2_table3_ranking`, `fig2_table4_exact`,
  `fig2_table4_bounds`, `fig2_table4_ranking`.
-/

public section

namespace Papers.arxiv_2509_26202

open DualNumber TrivSqZeroExt Matrix
open scoped Finset Hypergraph

/-! ### 1. Perturbation invariance of the standard centrality vector `x_s` -/

section PerturbationInvariance

/-- Perturbing the adjacency tensor `H.adjTensor m` by any dual part leaves the standard-part
eigenvector centrality `stdPartVec (centralityVector ...)` completely unchanged. -/
theorem stdPartVec_centralityVector_indep {m : ℕ} {V : Type*} [Fintype V] [Nontrivial V]
    (hm : 2 ≤ m) {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform m)
    (hConn : H.IsConnected) {A₁ A₂ : Hypermatrix m V ℝ[ε]}
    (hStd₁ : stdPartTensor A₁ = H.adjTensor m)
    (hStd₂ : stdPartTensor A₂ = H.adjTensor m) :
    stdPartVec (centralityVector hm hV hU hConn hStd₁) =
      stdPartVec (centralityVector hm hV hU hConn hStd₂) := by
  classical
  have hIrr : (H.adjTensor m).IsWeaklyIrreducible :=
    (H.isWeaklyIrreducible_adjTensor_iff hm hV hU).mpr hConn
  obtain ⟨-, hx₁, heig₁, -, hnorm₁⟩ := centralityPair_spec hm hV hU hConn hStd₁
  obtain ⟨-, hx₂, heig₂, -, hnorm₂⟩ := centralityPair_spec hm hV hU hConn hStd₂
  have h41₁ := thm4_1_of_isDualEigenvector hm hV hU hConn hStd₁ hx₁ heig₁
  have h41₂ := thm4_1_of_isDualEigenvector hm hV hU hConn hStd₂ hx₂ heig₂
  have hs₁ : stdPartVec (centralityVector hm hV hU hConn hStd₁) ∈
      Hypermatrix.unitSphereNonneg m V :=
    Hypermatrix.mem_unitSphereNonneg.mpr ⟨fun i ↦ (isPosDualVec_iff.mp hx₁ i).le, hnorm₁⟩
  have hs₂ : stdPartVec (centralityVector hm hV hU hConn hStd₂) ∈
      Hypermatrix.unitSphereNonneg m V :=
    Hypermatrix.mem_unitSphereNonneg.mpr ⟨fun i ↦ (isPosDualVec_iff.mp hx₂ i).le, hnorm₂⟩
  have he₁ : (H.adjTensor m).IsEigenvector (H.adjTensor m).spectralRadius
      (stdPartVec (centralityVector hm hV hU hConn hStd₁)) := by
    simpa only [← Hypergraph.spectralRadius_def, ← h41₁.1.1] using h41₁.1.2.1
  have he₂ : (H.adjTensor m).IsEigenvector (H.adjTensor m).spectralRadius
      (stdPartVec (centralityVector hm hV hU hConn hStd₂)) := by
    simpa only [← Hypergraph.spectralRadius_def, ← h41₂.1.1] using h41₂.1.2.1
  rw [Hypermatrix.eq_perronEigenvector_of_isEigenvector_of_mem_unitSphereNonneg hm
      (H.isNonneg_adjTensor m) hIrr hs₁ he₁,
    Hypermatrix.eq_perronEigenvector_of_isEigenvector_of_mem_unitSphereNonneg hm
      (H.isNonneg_adjTensor m) hIrr hs₂ he₂]

end PerturbationInvariance

/-! ### 2. Figure 1 (`graph1.png`): `3`-regular graph on `Fin 8` (Table 1) -/

section Figure1Example

/-- Edge list of the `3`-regular graph on `Fin 8` shown in `graph1.png`. -/
@[expose] def fig1EdgeList : List (Fin 8 × Fin 8) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 0),
   (0, 4), (1, 7), (2, 5), (3, 6)]

/-- Boolean adjacency predicate for `fig1Graph`. -/
@[expose] def fig1AdjBool (u v : Fin 8) : Bool :=
  decide ((u, v) ∈ fig1EdgeList) || decide ((v, u) ∈ fig1EdgeList)

/-- The `3`-regular graph on 8 vertices shown in `graph1.png` (identifying vertex `k + 1` with
`k : Fin 8`). -/
@[expose] def fig1Graph : SimpleGraph (Fin 8) where
  Adj u v := fig1AdjBool u v = true
  symm := ⟨fun _ _ h ↦ by simpa [fig1AdjBool, Bool.or_comm] using h⟩
  loopless := ⟨fun u h ↦ by revert u; decide⟩

instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (fig1AdjBool u v = true))

/-- Hypergraph view of `fig1Graph`. -/
@[expose] noncomputable def fig1Hypergraph : Hypergraph (Fin 8) :=
  fig1Graph.toHypergraph

theorem fig1Graph_isRegular : fig1Graph.IsRegularOfDegree 3 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  revert v
  decide

theorem fig1Graph_connected : fig1Graph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact (SimpleGraph.Adj.reachable (u := 0) (v := 1) (by decide)).trans
      (SimpleGraph.Adj.reachable (by decide))
  · exact (SimpleGraph.Adj.reachable (u := 0) (v := 4) (by decide)).trans
      (SimpleGraph.Adj.reachable (by decide))
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact (SimpleGraph.Adj.reachable (u := 0) (v := 4) (by decide)).trans
      (SimpleGraph.Adj.reachable (by decide))
  · exact (SimpleGraph.Adj.reachable (u := 0) (v := 7) (by decide)).trans
      (SimpleGraph.Adj.reachable (by decide))
  · exact SimpleGraph.Adj.reachable (by decide)

theorem fig1Hypergraph_vertexSet : V(fig1Hypergraph) = Set.univ :=
  SimpleGraph.toHypergraph_vertexSet fig1Graph

theorem fig1Hypergraph_isUniform : fig1Hypergraph.IsUniform 2 :=
  SimpleGraph.toHypergraph_isUniform fig1Graph

theorem fig1Hypergraph_isConnected : fig1Hypergraph.IsConnected :=
  (isConnected_toHypergraph_iff fig1Graph).mpr fig1Graph_connected

/-- Boolean adjacency predicate for `fig1TriangleGraph`. -/
@[expose] def fig1TriAdjBool (u v : Fin 8) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 7) || (u == 7 && v == 1) ||
  (u == 0 && v == 7) || (u == 7 && v == 0)

/-- The triangle `{0, 1, 7}` (`{1, 2, 8}`) subgraph supporting the dual perturbation in Table 1. -/
@[expose] def fig1TriangleGraph : SimpleGraph (Fin 8) where
  Adj u v := fig1TriAdjBool u v = true
  symm := ⟨fun u v h ↦ by revert u v; decide⟩
  loopless := ⟨fun u h ↦ by revert u; decide⟩

instance instDecidableRelFig1TriangleGraphAdj : DecidableRel fig1TriangleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (fig1TriAdjBool u v = true))

/-- The dual perturbation matrix `A_d` for Figure 1, equal to `1` on the six directed edges of
triangle `{0, 1, 7}` (`{1, 2, 8}`) and `0` elsewhere. -/
@[expose] noncomputable def fig1Perturb : Hypermatrix 2 (Fin 8) ℝ :=
  fig1TriangleGraph.toHypergraph.adjTensor 2

private lemma range_fin_two_eq_pair_iff {α : Type*} (idx : Fin 2 → α) {a b : α} (hab : a ≠ b) :
    Set.range idx = ({a, b} : Set α) ↔ (idx 0 = a ∧ idx 1 = b) ∨ (idx 0 = b ∧ idx 1 = a) := by
  have hrange : Set.range idx = ({idx 0, idx 1} : Set α) := by
    ext w
    simp [Fin.exists_fin_two, eq_comm]
  rw [hrange]
  constructor
  · intro heq
    have h0 : idx 0 = a ∨ idx 0 = b := by
      have hm : idx 0 ∈ ({a, b} : Set α) := by rw [← heq]; exact Set.mem_insert _ _
      simpa using hm
    have h1 : idx 1 = a ∨ idx 1 = b := by
      have hm : idx 1 ∈ ({a, b} : Set α) := by
        rw [← heq]; exact Set.mem_insert_of_mem _ (rfl : idx 1 ∈ ({idx 1} : Set α))
      simpa using hm
    have ha : a = idx 0 ∨ a = idx 1 := by
      have hm : a ∈ ({idx 0, idx 1} : Set α) := by rw [heq]; exact Set.mem_insert _ _
      simpa using hm
    have hb : b = idx 0 ∨ b = idx 1 := by
      have hm : b ∈ ({idx 0, idx 1} : Set α) := by
        rw [heq]; exact Set.mem_insert_of_mem _ (rfl : b ∈ ({b} : Set α))
      simpa using hm
    rcases h0 with h0' | h0' <;> rcases h1 with h1' | h1'
    · exfalso; rw [h0', h1'] at hb; rcases hb with h | h <;> exact hab h.symm
    · exact Or.inl ⟨h0', h1'⟩
    · exact Or.inr ⟨h0', h1'⟩
    · exfalso; rw [h0', h1'] at ha; rcases ha with h | h <;> exact hab h
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · simp [h0, h1]
    · simp [h0, h1, Set.pair_comm]

theorem fig1Perturb_apply (idx : Fin 2 → Fin 8) :
    fig1Perturb idx =
      if (idx 0 = 0 ∧ idx 1 = 1) ∨ (idx 0 = 1 ∧ idx 1 = 0) ∨
         (idx 0 = 1 ∧ idx 1 = 7) ∨ (idx 0 = 7 ∧ idx 1 = 1) ∨
         (idx 0 = 0 ∧ idx 1 = 7) ∨ (idx 0 = 7 ∧ idx 1 = 0) then 1 else 0 := by
  rw [fig1Perturb, Hypergraph.adjTensor_apply, SimpleGraph.toHypergraph_edgeSet]
  simp only [Set.mem_ofPred_eq]
  have htri : ∀ u v : Fin 8, fig1TriangleGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 7) ∨ (u = 7 ∧ v = 1) ∨
      (u = 0 ∧ v = 7) ∨ (u = 7 ∧ v = 0) := by
    intro u v
    simp [fig1TriangleGraph, fig1TriAdjBool, or_assoc]
  have hiff : (∃ u v : Fin 8, fig1TriangleGraph.Adj u v ∧ Set.range idx = {u, v}) ↔
      ((idx 0 = 0 ∧ idx 1 = 1) ∨ (idx 0 = 1 ∧ idx 1 = 0) ∨
       (idx 0 = 1 ∧ idx 1 = 7) ∨ (idx 0 = 7 ∧ idx 1 = 1) ∨
       (idx 0 = 0 ∧ idx 1 = 7) ∨ (idx 0 = 7 ∧ idx 1 = 0)) := by
    constructor
    · rintro ⟨u, v, huv, hrg⟩
      rcases (htri u v).mp huv with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · rw [range_fin_two_eq_pair_iff idx (by decide)] at hrg
          tauto
    · intro h
      rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨0, 1, by decide, (range_fin_two_eq_pair_iff idx (by decide)).mpr (Or.inl ⟨h0, h1⟩)⟩
      · exact ⟨1, 0, by decide, (range_fin_two_eq_pair_iff idx (by decide)).mpr (Or.inl ⟨h0, h1⟩)⟩
      · exact ⟨1, 7, by decide, (range_fin_two_eq_pair_iff idx (by decide)).mpr (Or.inl ⟨h0, h1⟩)⟩
      · exact ⟨7, 1, by decide, (range_fin_two_eq_pair_iff idx (by decide)).mpr (Or.inl ⟨h0, h1⟩)⟩
      · exact ⟨0, 7, by decide, (range_fin_two_eq_pair_iff idx (by decide)).mpr (Or.inl ⟨h0, h1⟩)⟩
      · exact ⟨7, 0, by decide, (range_fin_two_eq_pair_iff idx (by decide)).mpr (Or.inl ⟨h0, h1⟩)⟩
  by_cases h₁ : ∃ u v : Fin 8, fig1TriangleGraph.Adj u v ∧ Set.range idx = {u, v}
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h₁), ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h₁))]
    norm_num
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h₁),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h₁ (hiff.mpr h)))]

/-- The dual tensor `𝒜 = 𝒜_G + A_d ε` for Figure 1. -/
@[expose] noncomputable def fig1DualTensor : Hypermatrix 2 (Fin 8) ℝ[ε] :=
  mkDualTensor (fig1Hypergraph.adjTensor 2) fig1Perturb

theorem fig1DualTensor_std : stdPartTensor fig1DualTensor = fig1Hypergraph.adjTensor 2 :=
  stdPartTensor_mkDualTensor _ _

private noncomputable def fig1XdRat : Fin 8 → ℝ :=
  ![27 / 32, 27 / 32, -13 / 32, -21 / 32, -13 / 32, -21 / 32, -13 / 32, 27 / 32]

private lemma fig1_adjMatrix_mulVec_one (i : Fin 8) :
    (fig1Graph.adjMatrix ℝ *ᵥ (1 : Fin 8 → ℝ)) i = 3 := by
  change (fig1Graph.adjMatrix ℝ *ᵥ Function.const _ (1 : ℝ)) i = 3
  rw [SimpleGraph.adjMatrix_mulVec_const_apply_of_regular fig1Graph_isRegular, mul_one]
  norm_num

private lemma fig1_tri_mulVec_one :
    fig1TriangleGraph.adjMatrix ℝ *ᵥ (1 : Fin 8 → ℝ) = ![2, 2, 0, 0, 0, 0, 0, 2] := by
  ext i
  rw [mulVec, dotProduct, Fin.sum_univ_eight]
  simp only [SimpleGraph.adjMatrix_apply, Pi.one_apply, mul_one]
  have hadj : ∀ a b : Fin 8, (if fig1TriangleGraph.Adj a b then (1 : ℝ) else 0) =
      if fig1TriAdjBool a b then 1 else 0 := fun a b ↦ by
    by_cases h : fig1TriAdjBool a b = true
    · have ha : fig1TriangleGraph.Adj a b := h
      simp [ha, h]
    · have ha : ¬ fig1TriangleGraph.Adj a b := h
      simp [ha, h]
  simp_rw [hadj]
  fin_cases i <;> simp [fig1TriAdjBool] <;> norm_num

private lemma fig1_dualMat_mulVec_rat :
    ((3 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) - fig1Graph.adjMatrix ℝ) *ᵥ fig1XdRat =
      ![2, 2, 0, 0, 0, 0, 0, 2] - (3 / 4 : ℝ) • (1 : Fin 8 → ℝ) := by
  ext i
  rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.sub_apply, mulVec, dotProduct]
  simp only [SimpleGraph.adjMatrix_apply]
  have hadj : ∀ u v : Fin 8, (if fig1Graph.Adj u v then (1 : ℝ) else 0) * fig1XdRat v =
      if fig1AdjBool u v then fig1XdRat v else 0 := fun u v ↦ by
    by_cases h : fig1AdjBool u v = true
    · have ha : fig1Graph.Adj u v := h
      simp [ha, h]
    · have ha : ¬ fig1Graph.Adj u v := h
      simp [ha, h]
  simp_rw [hadj]
  fin_cases i <;>
    simp [Fin.sum_univ_eight, fig1AdjBool, fig1EdgeList, fig1XdRat] <;>
    norm_num

private lemma fig1_sum_rat_eq_zero : ∑ i : Fin 8, fig1XdRat i = 0 := by
  simp [fig1XdRat, Fin.sum_univ_eight]
  norm_num

/-- Exact closed-form centrality eigenvalue and centrality vector for Figure 1 (`graph1.png`). -/
theorem fig1_centrality_exact :
    let lam := centralityEigenvalue (by omega : 2 ≤ 2) fig1Hypergraph_vertexSet
      fig1Hypergraph_isUniform fig1Hypergraph_isConnected fig1DualTensor_std
    let x := centralityVector (by omega : 2 ≤ 2) fig1Hypergraph_vertexSet
      fig1Hypergraph_isUniform fig1Hypergraph_isConnected fig1DualTensor_std
    let s8 : ℝ := (8 : ℝ) ^ (-(1 / 2 : ℝ))
    lam = inl 3 + inr (3 / 4) ∧
      stdPartVec x = s8 • (1 : Fin 8 → ℝ) ∧
      dualPartVec x = s8 • ![27 / 32, 27 / 32, -13 / 32, -21 / 32,
        -13 / 32, -21 / 32, -13 / 32, 27 / 32] := by
  have hs8_def :
      Hypermatrix.uniformVec 2 (Fin 8) = ((8 : ℝ) ^ (-(1 / 2 : ℝ))) • (1 : Fin 8 → ℝ) := by
    ext i
    simp [Hypermatrix.uniformVec_apply]
    norm_num
  let s8 : ℝ := (8 : ℝ) ^ (-(1 / 2 : ℝ))
  let xs : Fin 8 → ℝ := Hypermatrix.uniformVec 2 (Fin 8)
  let xd : Fin 8 → ℝ := s8 • fig1XdRat
  have hxs_eq : xs = s8 • (1 : Fin 8 → ℝ) := hs8_def
  have hs8_pos : 0 < s8 := Real.rpow_pos_of_pos (by norm_num) _
  have hxs_pos : ∀ i : Fin 8, 0 < xs i :=
    Hypermatrix.mem_posOrthant.mp Hypermatrix.uniformVec_mem_posOrthant
  have hxs_ne : xs ≠ 0 := by
    intro h0
    have hp := hxs_pos 0
    simp [h0] at hp
  have heig_s : (fig1Hypergraph.adjTensor 2).IsEigenvector 3 xs := by
    refine ⟨hxs_ne, ?_⟩
    rw [hxs_eq, fig1Hypergraph, contract_adjTensor_toHypergraph, mulVec_smul]
    ext i
    rw [Pi.smul_apply, smul_eq_mul, fig1_adjMatrix_mulVec_one]
    simp [mul_comm]
  have hnorm : ∑ i : Fin 8, xs i ^ 2 = 1 :=
    (Hypermatrix.mem_unitSphereNonneg.mp (Hypermatrix.uniformVec_mem_unitSphereNonneg (by omega))).2
  have hlin : hypergraphDualMatrix 2 fig1Hypergraph 3 xs *ᵥ xd =
      Hypermatrix.contract (dualPartTensor fig1DualTensor) xs -
        (3 / 4 : ℝ) • Hypermatrix.powVec (2 - 1) xs := by
    rw [fig1Hypergraph, hypergraphDualMatrix_toHypergraph,
      show dualPartTensor fig1DualTensor = fig1Perturb from dualPartTensor_mkDualTensor _ _]
    change ((3 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) - fig1Graph.adjMatrix ℝ) *ᵥ (s8 • fig1XdRat) =
      Hypermatrix.contract fig1Perturb xs - (3 / 4 : ℝ) • Hypermatrix.powVec 1 xs
    rw [mulVec_smul, fig1_dualMat_mulVec_rat, fig1Perturb, contract_adjTensor_toHypergraph, hxs_eq,
      mulVec_smul, fig1_tri_mulVec_one]
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Hypermatrix.powVec_apply, pow_one]
    fin_cases i <;> simp <;> ring
  have horth : xs ⬝ᵥ xd = 0 := by
    rw [hxs_eq]
    simp only [xd, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
    have : ∑ i : Fin 8, s8 * (s8 * fig1XdRat i) = s8 * s8 * ∑ i : Fin 8, fig1XdRat i := by
      simp_rw [← mul_assoc, ← Finset.mul_sum]
    rw [this, fig1_sum_rat_eq_zero, mul_zero]
  have hsolve := centralityVector_eq_of_solve (by omega : 2 ≤ 2) fig1Hypergraph_vertexSet
    fig1Hypergraph_isUniform fig1Hypergraph_isConnected fig1DualTensor_std
    (by norm_num : (0 : ℝ) < 3) hxs_pos heig_s hnorm hlin horth
  refine ⟨hsolve.1, ?_, ?_⟩
  · rw [hsolve.2, stdPartVec_mkDualVec, hxs_eq]
  · rw [hsolve.2, dualPartVec_mkDualVec]
    rfl

private lemma s8_bounds :
    (0.353553 : ℝ) < (8 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (8 : ℝ) ^ (-(1 / 2 : ℝ)) < (0.353554 : ℝ) := by
  have hsqrt_lo : (2.828427 : ℝ) < Real.sqrt 8 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt_hi : Real.sqrt 8 < (2.828428 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs8_eq : (8 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 8)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
  rw [hs8_eq]
  have hpos_lo : (0 : ℝ) < 2.828427 := by norm_num
  have hpos_sq : (0 : ℝ) < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · exact lt_of_lt_of_le (by norm_num) (inv_anti₀ hpos_sq hsqrt_hi.le)
  · exact lt_of_le_of_lt (inv_anti₀ hpos_lo hsqrt_lo.le) (by norm_num)

/-- Numerical 4-decimal verification of Table 1 (`0928.tex:325-326`): every entry of `x_s` and
`x_d` lies within `5e-5` of the published table value. -/
theorem fig1_table1_bounds :
    let x := centralityVector (by omega : 2 ≤ 2) fig1Hypergraph_vertexSet
      fig1Hypergraph_isUniform fig1Hypergraph_isConnected fig1DualTensor_std
    (∀ i : Fin 8, |stdPartVec x i - 0.3536| < 5e-5) ∧
      |dualPartVec x 0 - 0.2983| < 5e-5 ∧
      |dualPartVec x 1 - 0.2983| < 5e-5 ∧
      |dualPartVec x 2 - (-0.1436)| < 5e-5 ∧
      |dualPartVec x 3 - (-0.2320)| < 5e-5 ∧
      |dualPartVec x 4 - (-0.1436)| < 5e-5 ∧
      |dualPartVec x 5 - (-0.2320)| < 5e-5 ∧
      |dualPartVec x 6 - (-0.1436)| < 5e-5 ∧
      |dualPartVec x 7 - 0.2983| < 5e-5 := by
  obtain ⟨_, hxs, hxd⟩ := fig1_centrality_exact
  obtain ⟨hlo, hhi⟩ := s8_bounds
  let v : Fin 8 → ℝ := ![27 / 32, 27 / 32, -13 / 32, -21 / 32,
    -13 / 32, -21 / 32, -13 / 32, 27 / 32]
  have hv0 : v 0 = 27 / 32 := by simp [v]
  have hv1 : v 1 = 27 / 32 := by simp [v]
  have hv2 : v 2 = -13 / 32 := by simp [v]
  have hv3 : v 3 = -21 / 32 := by simp [v]
  have hv4 : v 4 = -13 / 32 := by simp [v]
  have hv5 : v 5 = -21 / 32 := by simp [v]
  have hv6 : v 6 = -13 / 32 := by simp [v]
  have hv7 : v 7 = 27 / 32 := by simp [v]
  simp only [hxs, hxd, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
  change (∀ _ : Fin 8, |(8 : ℝ) ^ (-(1 / 2 : ℝ)) - 0.3536| < 5e-5) ∧
    |(8 : ℝ) ^ (-(1 / 2 : ℝ)) * v 0 - 0.2983| < 5e-5 ∧
    |(8 : ℝ) ^ (-(1 / 2 : ℝ)) * v 1 - 0.2983| < 5e-5 ∧
    |(8 : ℝ) ^ (-(1 / 2 : ℝ)) * v 2 - (-0.1436)| < 5e-5 ∧
    |(8 : ℝ) ^ (-(1 / 2 : ℝ)) * v 3 - (-0.2320)| < 5e-5 ∧
    |(8 : ℝ) ^ (-(1 / 2 : ℝ)) * v 4 - (-0.1436)| < 5e-5 ∧
    |(8 : ℝ) ^ (-(1 / 2 : ℝ)) * v 5 - (-0.2320)| < 5e-5 ∧
    |(8 : ℝ) ^ (-(1 / 2 : ℝ)) * v 6 - (-0.1436)| < 5e-5 ∧
    |(8 : ℝ) ^ (-(1 / 2 : ℝ)) * v 7 - 0.2983| < 5e-5
  rw [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
  refine ⟨fun _ ↦ abs_lt.mpr ⟨by linarith, by linarith⟩, ?_⟩
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Vertex centrality ranking for Figure 1 (`0928.tex:331`): all `x_s` scores tie, while `x_d`
strictly separates vertices into `0 = 1 = 7 > 2 = 4 = 6 > 3 = 5` (i.e.,
`1 = 2 = 8 > 3 = 5 = 7 > 4 = 6`). -/
theorem fig1_ranking :
    let x := centralityVector (by omega : 2 ≤ 2) fig1Hypergraph_vertexSet
      fig1Hypergraph_isUniform fig1Hypergraph_isConnected fig1DualTensor_std
    (∀ i j : Fin 8, stdPartVec x i = stdPartVec x j) ∧
      dualPartVec x 0 = dualPartVec x 1 ∧
      dualPartVec x 1 = dualPartVec x 7 ∧
      dualPartVec x 7 > dualPartVec x 2 ∧
      dualPartVec x 2 = dualPartVec x 4 ∧
      dualPartVec x 4 = dualPartVec x 6 ∧
      dualPartVec x 6 > dualPartVec x 3 ∧
      dualPartVec x 3 = dualPartVec x 5 := by
  obtain ⟨_, hxs, hxd⟩ := fig1_centrality_exact
  have hs8_pos : (0 : ℝ) < (8 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  simp only [hxs, hxd, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
  refine ⟨fun _ _ ↦ trivial, by simp, by simp, ?_, by simp, by simp, ?_, by simp⟩
  · simpa using mul_lt_mul_of_pos_left (by norm_num : (-13 / 32 : ℝ) < 27 / 32) hs8_pos
  · simpa using mul_lt_mul_of_pos_left (by norm_num : (-21 / 32 : ℝ) < -13 / 32) hs8_pos

end Figure1Example

/-! ### 3. Figure 2 (`hypergraph2.png`): `2`-regular `3`-uniform hypergraph on `Fin 9` -/

section Figure2Example

/-- Edge finset of the `2`-regular `3`-uniform hypergraph on `Fin 9` shown in `hypergraph2.png`. -/
@[expose] def fig2Edges : Finset (Finset (Fin 9)) :=
  {{0, 1, 2}, {0, 3, 4}, {3, 4, 5}, {1, 5, 6}, {2, 7, 8}, {6, 7, 8}}

/-- The `3`-uniform `2`-regular hypergraph on 9 vertices shown in `hypergraph2.png` (identifying
vertex `k + 1` with `k : Fin 9`), constructed via `TauCeti.UniformHypergraph`. -/
@[expose] def fig2Uniform : TauCeti.UniformHypergraph 3 (Fin 9) where
  edges := fig2Edges
  edge_card := by
    intro e he
    simp only [fig2Edges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Set-based `Hypergraph` view of `fig2Uniform`. -/
@[expose] noncomputable def fig2Hypergraph : Hypergraph (Fin 9) :=
  fig2Uniform.toHypergraph

theorem fig2Hypergraph_vertexSet : V(fig2Hypergraph) = Set.univ :=
  fig2Uniform.toHypergraph_vertexSet

theorem fig2Hypergraph_isUniform : fig2Hypergraph.IsUniform 3 :=
  fig2Uniform.isUniform_toHypergraph

private lemma fig2_sum_edges {α : Type*} [AddCommMonoid α] (f : Finset (Fin 9) → α) :
    ∑ e ∈ fig2Edges, f e = f {0, 1, 2} + f {0, 3, 4} + f {3, 4, 5} +
      f {1, 5, 6} + f {2, 7, 8} + f {6, 7, 8} := by
  have h1 : ({0, 1, 2} : Finset (Fin 9)) ∉ ({({0, 3, 4} : Finset (Fin 9)), {3, 4, 5}, {1, 5, 6},
      {2, 7, 8}, {6, 7, 8}} : Finset (Finset (Fin 9))) := by
    intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h
    · have := congrArg ((1 : Fin 9) ∈ ·) h; simp at this
    · have := congrArg ((0 : Fin 9) ∈ ·) h; simp at this
    · have := congrArg ((0 : Fin 9) ∈ ·) h; simp at this
    · have := congrArg ((0 : Fin 9) ∈ ·) h; simp at this
    · have := congrArg ((0 : Fin 9) ∈ ·) h; simp at this
  have h2 : ({0, 3, 4} : Finset (Fin 9)) ∉ ({({3, 4, 5} : Finset (Fin 9)), {1, 5, 6},
      {2, 7, 8}, {6, 7, 8}} : Finset (Finset (Fin 9))) := by
    intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h <;>
      · have := congrArg ((0 : Fin 9) ∈ ·) h; simp at this
  have h3 : ({3, 4, 5} : Finset (Fin 9)) ∉ ({({1, 5, 6} : Finset (Fin 9)), {2, 7, 8},
      {6, 7, 8}} : Finset (Finset (Fin 9))) := by
    intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;>
      · have := congrArg ((3 : Fin 9) ∈ ·) h; simp at this
  have h4 : ({1, 5, 6} : Finset (Fin 9)) ∉ ({({2, 7, 8} : Finset (Fin 9)), {6, 7, 8}} :
      Finset (Finset (Fin 9))) := by
    intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;>
      · have := congrArg ((1 : Fin 9) ∈ ·) h; simp at this
  have h5 : ({2, 7, 8} : Finset (Fin 9)) ∉ ({({6, 7, 8} : Finset (Fin 9))} :
      Finset (Finset (Fin 9))) := by
    intro h; rw [Finset.mem_singleton] at h
    have := congrArg ((2 : Fin 9) ∈ ·) h; simp at this
  rw [fig2Edges, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]
  abel

theorem fig2Hypergraph_isRegular : fig2Hypergraph.IsRegularOfDegree 2 := by
  rw [Hypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ fig2Hypergraph_vertexSet]
  intro v
  rw [fig2Hypergraph, TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter,
    Finset.card_filter]
  change ∑ e ∈ fig2Edges, (if v ∈ e then 1 else 0) = 2
  rw [fig2_sum_edges]
  fin_cases v <;> simp

theorem fig2Hypergraph_isConnected : fig2Hypergraph.IsConnected := by
  rw [Hypergraph.isConnected_def, fig2Hypergraph_vertexSet]
  refine ⟨Set.univ_nonempty, fun u _ v _ ↦ ?_⟩
  have hreach0 : ∀ w : Fin 9, fig2Hypergraph.VertReachable 0 w := by
    have he012 : (({0, 1, 2} : Finset (Fin 9)) : Set (Fin 9)) ∈ E(fig2Hypergraph) :=
      TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr (by simp [fig2Uniform, fig2Edges])
    have he034 : (({0, 3, 4} : Finset (Fin 9)) : Set (Fin 9)) ∈ E(fig2Hypergraph) :=
      TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr (by simp [fig2Uniform, fig2Edges])
    have he345 : (({3, 4, 5} : Finset (Fin 9)) : Set (Fin 9)) ∈ E(fig2Hypergraph) :=
      TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr (by simp [fig2Uniform, fig2Edges])
    have he156 : (({1, 5, 6} : Finset (Fin 9)) : Set (Fin 9)) ∈ E(fig2Hypergraph) :=
      TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr (by simp [fig2Uniform, fig2Edges])
    have he278 : (({2, 7, 8} : Finset (Fin 9)) : Set (Fin 9)) ∈ E(fig2Hypergraph) :=
      TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr (by simp [fig2Uniform, fig2Edges])
    intro w
    fin_cases w
    · exact .refl (by simp [fig2Hypergraph_vertexSet])
    · exact Hypergraph.VertReachable.of_mem_edgeSet (u := 0) (v := 1) he012 (by simp) (by simp)
    · exact Hypergraph.VertReachable.of_mem_edgeSet (u := 0) (v := 2) he012 (by simp) (by simp)
    · exact Hypergraph.VertReachable.of_mem_edgeSet (u := 0) (v := 3) he034 (by simp) (by simp)
    · exact Hypergraph.VertReachable.of_mem_edgeSet (u := 0) (v := 4) he034 (by simp) (by simp)
    · exact (Hypergraph.VertReachable.of_mem_edgeSet (u := 0) (v := 3) he034
        (by simp) (by simp)).trans
        (Hypergraph.VertReachable.of_mem_edgeSet (u := 3) (v := 5) he345 (by simp) (by simp))
    · exact (Hypergraph.VertReachable.of_mem_edgeSet (u := 0) (v := 1) he012
        (by simp) (by simp)).trans
        (Hypergraph.VertReachable.of_mem_edgeSet (u := 1) (v := 6) he156 (by simp) (by simp))
    · exact (Hypergraph.VertReachable.of_mem_edgeSet (u := 0) (v := 2) he012
        (by simp) (by simp)).trans
        (Hypergraph.VertReachable.of_mem_edgeSet (u := 2) (v := 7) he278 (by simp) (by simp))
    · exact (Hypergraph.VertReachable.of_mem_edgeSet (u := 0) (v := 2) he012
        (by simp) (by simp)).trans
        (Hypergraph.VertReachable.of_mem_edgeSet (u := 2) (v := 8) he278 (by simp) (by simp))
  exact (hreach0 u).symm.trans (hreach0 v)

private def singleEdgeHypergraph {V : Type*} (e₀ : Finset V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {(e₀ : Set V)}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma singleEdgeHypergraph_isUniform {V : Type*} {e₀ : Finset V} (he : #e₀ = 3) :
    (singleEdgeHypergraph e₀).IsUniform 3 := by
  rintro _ rfl
  exact ⟨e₀.finite_toSet, by simpa using he⟩

/-- The rank-3 perturbation tensor `(𝒜_d)` associated with a single `3`-edge `e₀`: entry `(i,j,k)`
equals `1` when `{i, j, k} = e₀` (`#e₀ = 3`, i.e., `(i, j, k)` is one of the 6 permutations of
`e₀`) and `0` otherwise. -/
noncomputable def edgePerturb3 {V : Type*} (e₀ : Finset V) : Hypermatrix 3 V ℝ :=
  (2 : ℝ) • (singleEdgeHypergraph e₀).adjTensor 3

theorem edgePerturb3_apply {V : Type*} (e₀ : Finset V) (idx : Fin 3 → V) :
    edgePerturb3 e₀ idx = if Set.range idx = (e₀ : Set V) then 1 else 0 := by
  rw [edgePerturb3, Pi.smul_apply, smul_eq_mul, Hypergraph.adjTensor_apply]
  change (2 : ℝ) * (if Set.range idx = (e₀ : Set V) then 1 / ((3 - 1).factorial : ℝ) else 0) = _
  split_ifs <;> norm_num

private lemma contract_edgePerturb3_const {V : Type*} [Fintype V] [DecidableEq V]
    {e₀ : Finset V} (he : #e₀ = 3) (c : ℝ) (i : V) :
    Hypermatrix.contract (edgePerturb3 e₀) (fun _ ↦ c) i = if i ∈ e₀ then 2 * c ^ 2 else 0 := by
  rw [edgePerturb3, Hypermatrix.contract_smul_left, Pi.smul_apply, smul_eq_mul,
    Hypergraph.contract_adjTensor_apply (by omega : 1 ≤ 3) (singleEdgeHypergraph_isUniform he)]
  have hinc : (singleEdgeHypergraph e₀).incEdgeFinset i = if i ∈ e₀ then {e₀} else ∅ := by
    ext e
    simp only [Hypergraph.mem_incEdgeFinset, singleEdgeHypergraph, Set.mem_singleton_iff,
      Finset.coe_inj]
    split_ifs with hi
    · simp only [Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hi⟩⟩
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hii⟩
      exact hi hii
  rw [hinc]
  split_ifs with hi
  · rw [Finset.sum_singleton, Finset.prod_const]
    have hcard : #(e₀.erase i) = 2 := by rw [Finset.card_erase_of_mem hi, he]
    congr 2
    convert hcard
  · simp

private lemma fig2_adjTensor_eigenvector_const (c : ℝ) :
    Hypermatrix.contract (fig2Hypergraph.adjTensor 3) (fun _ ↦ c) =
      (2 : ℝ) • Hypermatrix.powVec 2 (fun _ : Fin 9 ↦ c) := by
  have hc : (fun _ : Fin 9 ↦ c) = c • (1 : Fin 9 → ℝ) := funext fun _ ↦ (mul_one c).symm
  rw [hc, Hypermatrix.contract_smul_right (by omega : 1 ≤ 3)]
  ext i
  rw [Pi.smul_apply, smul_eq_mul,
    fig2Hypergraph.contract_adjTensor_one (by omega : 1 ≤ 3) fig2Hypergraph_isUniform i]
  have hdeg : fig2Hypergraph.degree i = 2 :=
    (Hypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ fig2Hypergraph_vertexSet 2).mp
      fig2Hypergraph_isRegular i
  rw [hdeg]
  simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply, Pi.one_apply, mul_one]
  norm_num
  ring

private lemma fig2_edgeFinset_eq : fig2Hypergraph.edgeFinset = fig2Edges := by
  ext e
  simp [fig2Hypergraph, fig2Uniform]

private lemma fig2_dualMat_mulVec_const_smul (c : ℝ) (q : Fin 9 → ℝ) (u : Fin 9) :
    (hypergraphDualMatrix 3 fig2Hypergraph 2 (fun _ ↦ c) *ᵥ (c • q)) u =
      c ^ 2 * (4 * q u - ∑ v ∈ Finset.univ.erase u,
        ((fig2Edges.filter fun e ↦ u ∈ e ∧ v ∈ e).card : ℝ) * q v) := by
  rw [mulVec, dotProduct]
  have hsplit : (∑ v : Fin 9, hypergraphDualMatrix 3 fig2Hypergraph 2 (fun _ ↦ c) u v *
      (c • q) v) =
      hypergraphDualMatrix 3 fig2Hypergraph 2 (fun _ ↦ c) u u * (c * q u) +
        ∑ v ∈ Finset.univ.erase u,
          hypergraphDualMatrix 3 fig2Hypergraph 2 (fun _ ↦ c) u v * (c * q v) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    simp [Pi.smul_apply, smul_eq_mul]
  rw [hsplit, hypergraphDualMatrix_apply_self]
  have hsum : (∑ v ∈ Finset.univ.erase u,
        hypergraphDualMatrix 3 fig2Hypergraph 2 (fun _ ↦ c) u v * (c * q v)) =
      c ^ 2 * -∑ v ∈ Finset.univ.erase u,
        ((fig2Edges.filter fun e ↦ u ∈ e ∧ v ∈ e).card : ℝ) * q v := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
    rw [hypergraphDualMatrix_apply_ne _ _ _ _ huv, fig2_edgeFinset_eq]
    have hprod : ∀ e ∈ fig2Edges.filter (fun e ↦ u ∈ e ∧ v ∈ e),
        (∏ _w ∈ e \ {u, v}, c) = c := fun e he ↦ by
      have he_mem := Finset.mem_filter.mp he
      have he_card : #e = 3 := fig2Uniform.edge_card e he_mem.1
      have hsub : {u, v} ⊆ e := fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> [exact he_mem.2.1; exact he_mem.2.2]
      rw [Finset.prod_const, Finset.card_sdiff_of_subset hsub, he_card, Finset.card_pair huv]
      simp
    rw [Finset.sum_congr rfl hprod, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum]
  norm_num
  ring

private lemma s9_bounds :
    (0.4807498 : ℝ) < (9 : ℝ) ^ (-(1 / 3 : ℝ)) ∧ (9 : ℝ) ^ (-(1 / 3 : ℝ)) < (0.4807499 : ℝ) := by
  have hpos9 : (0 : ℝ) < 9 := by norm_num
  have hpow_lo : (2.0800838 : ℝ) < (9 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) ≤ 2.0800838)
      (Real.rpow_nonneg hpos9.le _) (by norm_num : (0 : ℝ) < 3), ← Real.rpow_mul hpos9.le]
    norm_num
  have hpow_hi : (9 : ℝ) ^ (1 / 3 : ℝ) < (2.0800839 : ℝ) := by
    rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg hpos9.le _)
      (by norm_num : (0 : ℝ) ≤ 2.0800839) (by norm_num : (0 : ℝ) < 3), ← Real.rpow_mul hpos9.le]
    norm_num
  have hs9_eq : (9 : ℝ) ^ (-(1 / 3 : ℝ)) = ((9 : ℝ) ^ (1 / 3 : ℝ))⁻¹ :=
    Real.rpow_neg hpos9.le (1 / 3)
  rw [hs9_eq]
  have hp : (0 : ℝ) < (9 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hpos9 (1 / 3)
  constructor
  · exact lt_of_lt_of_le (by norm_num) (inv_anti₀ hp hpow_hi.le)
  · exact lt_of_le_of_lt (inv_anti₀ (by norm_num) hpow_lo.le) (by norm_num)

private def inTriple (u a b c : Fin 9) : Bool :=
  u == a || u == b || u == c

private lemma inTriple_iff (u a b c : Fin 9) :
    inTriple u a b c = true ↔ u ∈ ({a, b, c} : Finset (Fin 9)) := by
  simp [inTriple, Bool.or_eq_true, beq_iff_eq, or_assoc]

private def fig2CommonPair (u v : Fin 9) : ℕ :=
  (if inTriple u 0 1 2 && inTriple v 0 1 2 then 1 else 0) +
  (if inTriple u 0 3 4 && inTriple v 0 3 4 then 1 else 0) +
  (if inTriple u 3 4 5 && inTriple v 3 4 5 then 1 else 0) +
  (if inTriple u 1 5 6 && inTriple v 1 5 6 then 1 else 0) +
  (if inTriple u 2 7 8 && inTriple v 2 7 8 then 1 else 0) +
  (if inTriple u 6 7 8 && inTriple v 6 7 8 then 1 else 0)

private lemma fig2_commonPair_eq (u v : Fin 9) :
    (fig2Edges.filter fun e ↦ u ∈ e ∧ v ∈ e).card = fig2CommonPair u v := by
  rw [Finset.card_filter, fig2_sum_edges]
  simp only [fig2CommonPair, Bool.and_eq_true, inTriple_iff]

private lemma fig2_lin_of_int (q : Fin 9 → ℤ) (den : ℝ) (rhs : Fin 9 → ℤ)
    (hq : ∀ u : Fin 9,
      4 * q u - (∑ v : Fin 9, if v = u then (0 : ℤ) else (fig2CommonPair u v : ℤ) * q v) =
        rhs u) (u : Fin 9) :
    4 * ((q u : ℝ) / den) - ∑ v ∈ Finset.univ.erase u,
      ((fig2Edges.filter fun e ↦ u ∈ e ∧ v ∈ e).card : ℝ) * ((q v : ℝ) / den) =
      (rhs u : ℝ) / den := by
  have hsum_eq : (∑ v ∈ Finset.univ.erase u,
      ((fig2Edges.filter fun e ↦ u ∈ e ∧ v ∈ e).card : ℝ) * ((q v : ℝ) / den)) =
      (∑ v : Fin 9, if v = u then (0 : ℝ) else (fig2CommonPair u v : ℝ) * (q v : ℝ)) / den := by
    have hfull : (∑ v : Fin 9, if v = u then (0 : ℝ) else (fig2CommonPair u v : ℝ) * (q v : ℝ)) =
        ∑ v ∈ Finset.univ.erase u, (fig2CommonPair u v : ℝ) * (q v : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ (fun v ↦
        if v = u then (0 : ℝ) else (fig2CommonPair u v : ℝ) * (q v : ℝ)) (Finset.mem_univ u)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne : v ≠ u := (Finset.mem_erase.mp hv).1
      simp [hne]
    rw [hfull, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [fig2_commonPair_eq]
    ring
  rw [hsum_eq, mul_div_assoc', ← sub_div]
  congr 1
  have hcast := congrArg (fun z : ℤ ↦ (z : ℝ)) (hq u)
  push_cast at hcast
  exact hcast

/-! #### Table 3: Perturbation of `{0, 1, 2}` (`{1, 2, 3}`) -/

/-- Dual tensor for Figure 2, Table 3: `𝒜 = 𝒜_H + 𝒜_d ε` perturbing hyperedge `{0, 1, 2}`
(`{1, 2, 3}`). -/
@[expose] noncomputable def fig2DualTensorTable3 : Hypermatrix 3 (Fin 9) ℝ[ε] :=
  mkDualTensor (fig2Hypergraph.adjTensor 3) (edgePerturb3 {0, 1, 2})

theorem fig2DualTensorTable3_std :
    stdPartTensor fig2DualTensorTable3 = fig2Hypergraph.adjTensor 3 :=
  stdPartTensor_mkDualTensor _ _

private def fig2XdTable3Int : Fin 9 → ℤ :=
  ![4, 4, 4, -2, -2, -2, -2, -2, -2]

private noncomputable def fig2XdTable3Rat : Fin 9 → ℝ :=
  fun i ↦ (fig2XdTable3Int i : ℝ) / 9

private lemma fig2_table3_lin (u : Fin 9) :
    4 * fig2XdTable3Rat u - ∑ v ∈ Finset.univ.erase u,
      ((fig2Edges.filter fun e ↦ u ∈ e ∧ v ∈ e).card : ℝ) * fig2XdTable3Rat v =
      (if u ∈ ({0, 1, 2} : Finset (Fin 9)) then (2 : ℝ) else 0) - 2 / 3 := by
  have hq : ∀ w : Fin 9,
      4 * fig2XdTable3Int w -
        (∑ v : Fin 9, if v = w then (0 : ℤ) else (fig2CommonPair w v : ℤ) * fig2XdTable3Int v) =
        (if inTriple w 0 1 2 then (18 : ℤ) else 0) - 6 := by
    decide
  have hreal : 4 * fig2XdTable3Rat u - ∑ v ∈ Finset.univ.erase u,
      ((fig2Edges.filter fun e ↦ u ∈ e ∧ v ∈ e).card : ℝ) * fig2XdTable3Rat v =
      (((if inTriple u 0 1 2 then (18 : ℤ) else 0) - 6 : ℤ) : ℝ) / 9 :=
    fig2_lin_of_int fig2XdTable3Int 9 _ hq u
  rw [hreal]
  fin_cases u <;> simp [inTriple] <;> norm_num

private lemma fig2_table3_sum_rat : ∑ i : Fin 9, fig2XdTable3Rat i = 0 := by
  have hq : ∑ i : Fin 9, fig2XdTable3Int i = 0 := by decide
  have hcast : ∑ i : Fin 9, (fig2XdTable3Int i : ℝ) = 0 := by exact_mod_cast hq
  simp only [fig2XdTable3Rat, ← Finset.sum_div, hcast, zero_div]

/-- Exact closed-form centrality eigenvalue and centrality vector for Figure 2, Table 3. -/
theorem fig2_table3_exact :
    let lam := centralityEigenvalue (by omega : 2 ≤ 3) fig2Hypergraph_vertexSet
      fig2Hypergraph_isUniform fig2Hypergraph_isConnected fig2DualTensorTable3_std
    let x := centralityVector (by omega : 2 ≤ 3) fig2Hypergraph_vertexSet
      fig2Hypergraph_isUniform fig2Hypergraph_isConnected fig2DualTensorTable3_std
    let s9 : ℝ := (9 : ℝ) ^ (-(1 / 3 : ℝ))
    lam = inl 2 + inr (2 / 3) ∧
      stdPartVec x = (fun _ ↦ s9) ∧
      dualPartVec x = s9 • ![4 / 9, 4 / 9, 4 / 9, -2 / 9, -2 / 9, -2 / 9,
        -2 / 9, -2 / 9, -2 / 9] := by
  let s9 : ℝ := (9 : ℝ) ^ (-(1 / 3 : ℝ))
  let xs : Fin 9 → ℝ := Hypermatrix.uniformVec 3 (Fin 9)
  let xd : Fin 9 → ℝ := s9 • fig2XdTable3Rat
  have hxs_eq : xs = fun _ ↦ s9 := by
    ext i
    simp [xs, Hypermatrix.uniformVec_apply, s9]
    norm_num
  have hxs_pos : ∀ i : Fin 9, 0 < xs i :=
    Hypermatrix.mem_posOrthant.mp Hypermatrix.uniformVec_mem_posOrthant
  have hxs_ne : xs ≠ 0 := by
    intro h0
    have hp := hxs_pos 0
    simp [h0] at hp
  have heig_s : (fig2Hypergraph.adjTensor 3).IsEigenvector 2 xs := by
    refine ⟨hxs_ne, ?_⟩
    rw [hxs_eq]
    exact fig2_adjTensor_eigenvector_const s9
  have hnorm : ∑ i : Fin 9, xs i ^ 3 = 1 :=
    (Hypermatrix.mem_unitSphereNonneg.mp (Hypermatrix.uniformVec_mem_unitSphereNonneg (by omega))).2
  have hlin : hypergraphDualMatrix 3 fig2Hypergraph 2 xs *ᵥ xd =
      Hypermatrix.contract (dualPartTensor fig2DualTensorTable3) xs -
        (2 / 3 : ℝ) • Hypermatrix.powVec (3 - 1) xs := by
    ext u
    rw [hxs_eq, fig2_dualMat_mulVec_const_smul s9 fig2XdTable3Rat u, fig2_table3_lin u,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply,
      show dualPartTensor fig2DualTensorTable3 = edgePerturb3 {0, 1, 2} from
        dualPartTensor_mkDualTensor _ _,
      contract_edgePerturb3_const (by decide : #({0, 1, 2} : Finset (Fin 9)) = 3) s9 u]
    simp only [show 3 - 1 = 2 by omega]
    split_ifs <;> ring
  have horth : xs ⬝ᵥ xd = 0 := by
    rw [hxs_eq]
    simp only [xd, dotProduct, Pi.smul_apply, smul_eq_mul]
    have : ∑ i : Fin 9, s9 * (s9 * fig2XdTable3Rat i) =
        s9 * s9 * ∑ i : Fin 9, fig2XdTable3Rat i := by
      simp_rw [← mul_assoc, ← Finset.mul_sum]
    rw [this, fig2_table3_sum_rat, mul_zero]
  have hsolve := centralityVector_eq_of_solve (by omega : 2 ≤ 3) fig2Hypergraph_vertexSet
    fig2Hypergraph_isUniform fig2Hypergraph_isConnected fig2DualTensorTable3_std
    (by norm_num : (0 : ℝ) < 2) hxs_pos heig_s hnorm hlin horth
  refine ⟨hsolve.1, ?_, ?_⟩
  · rw [hsolve.2, stdPartVec_mkDualVec, hxs_eq]
  · rw [hsolve.2, dualPartVec_mkDualVec]
    have hrat : fig2XdTable3Rat = ![4 / 9, 4 / 9, 4 / 9, -2 / 9, -2 / 9, -2 / 9,
        -2 / 9, -2 / 9, -2 / 9] := by
      ext i; fin_cases i <;> simp [fig2XdTable3Rat, fig2XdTable3Int]
    dsimp only [xd]
    rw [hrat]

/-- Numerical 4-decimal verification of Table 3 (`0928.tex:372-373`): every entry of `x_s` and
`x_d` lies within `5e-5` of the published table value. -/
theorem fig2_table3_bounds :
    let x := centralityVector (by omega : 2 ≤ 3) fig2Hypergraph_vertexSet
      fig2Hypergraph_isUniform fig2Hypergraph_isConnected fig2DualTensorTable3_std
    (∀ i : Fin 9, |stdPartVec x i - 0.4807| < 5e-5) ∧
      (∀ i ∈ ({0, 1, 2} : Finset (Fin 9)), |dualPartVec x i - 0.2137| < 5e-5) ∧
      (∀ i ∈ ({3, 4, 5, 6, 7, 8} : Finset (Fin 9)), |dualPartVec x i - (-0.1068)| < 5e-5) := by
  obtain ⟨_, hxs, hxd⟩ := fig2_table3_exact
  obtain ⟨hlo, hhi⟩ := s9_bounds
  let v : Fin 9 → ℝ := ![4 / 9, 4 / 9, 4 / 9, -2 / 9, -2 / 9, -2 / 9, -2 / 9, -2 / 9, -2 / 9]
  have htop : ∀ j ∈ ({0, 1, 2} : Finset (Fin 9)), v j = 4 / 9 := fun j hj ↦ by
    fin_cases j <;> simp_all [v]
  have hbot : ∀ j ∈ ({3, 4, 5, 6, 7, 8} : Finset (Fin 9)), v j = -2 / 9 := fun j hj ↦ by
    fin_cases j <;> simp_all [v]
  simp only [hxs, hxd, Pi.smul_apply, smul_eq_mul]
  change (∀ _ : Fin 9, |(9 : ℝ) ^ (-(1 / 3 : ℝ)) - 0.4807| < 5e-5) ∧
    (∀ i ∈ ({0, 1, 2} : Finset (Fin 9)), |(9 : ℝ) ^ (-(1 / 3 : ℝ)) * v i - 0.2137| < 5e-5) ∧
    (∀ i ∈ ({3, 4, 5, 6, 7, 8} : Finset (Fin 9)),
      |(9 : ℝ) ^ (-(1 / 3 : ℝ)) * v i - (-0.1068)| < 5e-5)
  refine ⟨fun _ ↦ abs_lt.mpr ⟨by linarith, by linarith⟩, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [htop i hi]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · rw [hbot i hi]; exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Vertex centrality ranking for Figure 2, Table 3 (`0928.tex:378-379`): `x_s` ties all 9
vertices, while `x_d` ranks `0 = 1 = 2 > 3 = 4 = 5 = 6 = 7 = 8` (i.e.,
`1 = 2 = 3 > 4 = 5 = 6 = 7 = 8 = 9`). -/
theorem fig2_table3_ranking :
    let x := centralityVector (by omega : 2 ≤ 3) fig2Hypergraph_vertexSet
      fig2Hypergraph_isUniform fig2Hypergraph_isConnected fig2DualTensorTable3_std
    (∀ i j : Fin 9, stdPartVec x i = stdPartVec x j) ∧
      dualPartVec x 0 = dualPartVec x 1 ∧
      dualPartVec x 1 = dualPartVec x 2 ∧
      dualPartVec x 2 > dualPartVec x 3 ∧
      dualPartVec x 3 = dualPartVec x 4 ∧
      dualPartVec x 4 = dualPartVec x 5 ∧
      dualPartVec x 5 = dualPartVec x 6 ∧
      dualPartVec x 6 = dualPartVec x 7 ∧
      dualPartVec x 7 = dualPartVec x 8 := by
  obtain ⟨_, hxs, hxd⟩ := fig2_table3_exact
  have hs9_pos : (0 : ℝ) < (9 : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  simp only [hxs, hxd, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun _ _ ↦ trivial, by simp, by simp, ?_, by simp, by simp, by simp, by simp, by simp⟩
  simpa using mul_lt_mul_of_pos_left (by norm_num : (-2 / 9 : ℝ) < 4 / 9) hs9_pos

/-! #### Table 4: Perturbation of `{3, 4, 5}` (`{4, 5, 6}`) -/

/-- Dual tensor for Figure 2, Table 4: `𝒜 = 𝒜_H + 𝒜_d ε` perturbing hyperedge `{3, 4, 5}`
(`{4, 5, 6}`). -/
@[expose] noncomputable def fig2DualTensorTable4 : Hypermatrix 3 (Fin 9) ℝ[ε] :=
  mkDualTensor (fig2Hypergraph.adjTensor 3) (edgePerturb3 {3, 4, 5})

theorem fig2DualTensorTable4_std :
    stdPartTensor fig2DualTensorTable4 = fig2Hypergraph.adjTensor 3 :=
  stdPartTensor_mkDualTensor _ _

private def fig2XdTable4Int : Fin 9 → ℤ :=
  ![8, -10, -28, 50, 50, 32, -22, -40, -40]

private noncomputable def fig2XdTable4Rat : Fin 9 → ℝ :=
  fun i ↦ (fig2XdTable4Int i : ℝ) / 45

private lemma fig2_table4_lin (u : Fin 9) :
    4 * fig2XdTable4Rat u - ∑ v ∈ Finset.univ.erase u,
      ((fig2Edges.filter fun e ↦ u ∈ e ∧ v ∈ e).card : ℝ) * fig2XdTable4Rat v =
      (if u ∈ ({3, 4, 5} : Finset (Fin 9)) then (2 : ℝ) else 0) - 2 / 3 := by
  have hq : ∀ w : Fin 9,
      4 * fig2XdTable4Int w -
        (∑ v : Fin 9, if v = w then (0 : ℤ) else (fig2CommonPair w v : ℤ) * fig2XdTable4Int v) =
        (if inTriple w 3 4 5 then (90 : ℤ) else 0) - 30 := by
    decide
  have hreal : 4 * fig2XdTable4Rat u - ∑ v ∈ Finset.univ.erase u,
      ((fig2Edges.filter fun e ↦ u ∈ e ∧ v ∈ e).card : ℝ) * fig2XdTable4Rat v =
      (((if inTriple u 3 4 5 then (90 : ℤ) else 0) - 30 : ℤ) : ℝ) / 45 :=
    fig2_lin_of_int fig2XdTable4Int 45 _ hq u
  rw [hreal]
  fin_cases u <;> simp [inTriple] <;> norm_num

private lemma fig2_table4_sum_rat : ∑ i : Fin 9, fig2XdTable4Rat i = 0 := by
  have hq : ∑ i : Fin 9, fig2XdTable4Int i = 0 := by decide
  have hcast : ∑ i : Fin 9, (fig2XdTable4Int i : ℝ) = 0 := by exact_mod_cast hq
  simp only [fig2XdTable4Rat, ← Finset.sum_div, hcast, zero_div]

/-- Exact closed-form centrality eigenvalue and centrality vector for Figure 2, Table 4. -/
theorem fig2_table4_exact :
    let lam := centralityEigenvalue (by omega : 2 ≤ 3) fig2Hypergraph_vertexSet
      fig2Hypergraph_isUniform fig2Hypergraph_isConnected fig2DualTensorTable4_std
    let x := centralityVector (by omega : 2 ≤ 3) fig2Hypergraph_vertexSet
      fig2Hypergraph_isUniform fig2Hypergraph_isConnected fig2DualTensorTable4_std
    let s9 : ℝ := (9 : ℝ) ^ (-(1 / 3 : ℝ))
    lam = inl 2 + inr (2 / 3) ∧
      stdPartVec x = (fun _ ↦ s9) ∧
      dualPartVec x = s9 • ![8 / 45, -10 / 45, -28 / 45, 50 / 45, 50 / 45,
        32 / 45, -22 / 45, -40 / 45, -40 / 45] := by
  let s9 : ℝ := (9 : ℝ) ^ (-(1 / 3 : ℝ))
  let xs : Fin 9 → ℝ := Hypermatrix.uniformVec 3 (Fin 9)
  let xd : Fin 9 → ℝ := s9 • fig2XdTable4Rat
  have hxs_eq : xs = fun _ ↦ s9 := by
    ext i
    simp [xs, Hypermatrix.uniformVec_apply, s9]
    norm_num
  have hxs_pos : ∀ i : Fin 9, 0 < xs i :=
    Hypermatrix.mem_posOrthant.mp Hypermatrix.uniformVec_mem_posOrthant
  have hxs_ne : xs ≠ 0 := by
    intro h0
    have hp := hxs_pos 0
    simp [h0] at hp
  have heig_s : (fig2Hypergraph.adjTensor 3).IsEigenvector 2 xs := by
    refine ⟨hxs_ne, ?_⟩
    rw [hxs_eq]
    exact fig2_adjTensor_eigenvector_const s9
  have hnorm : ∑ i : Fin 9, xs i ^ 3 = 1 :=
    (Hypermatrix.mem_unitSphereNonneg.mp (Hypermatrix.uniformVec_mem_unitSphereNonneg (by omega))).2
  have hlin : hypergraphDualMatrix 3 fig2Hypergraph 2 xs *ᵥ xd =
      Hypermatrix.contract (dualPartTensor fig2DualTensorTable4) xs -
        (2 / 3 : ℝ) • Hypermatrix.powVec (3 - 1) xs := by
    ext u
    rw [hxs_eq, fig2_dualMat_mulVec_const_smul s9 fig2XdTable4Rat u, fig2_table4_lin u,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply,
      show dualPartTensor fig2DualTensorTable4 = edgePerturb3 {3, 4, 5} from
        dualPartTensor_mkDualTensor _ _,
      contract_edgePerturb3_const (by decide : #({3, 4, 5} : Finset (Fin 9)) = 3) s9 u]
    simp only [show 3 - 1 = 2 by omega]
    split_ifs <;> ring
  have horth : xs ⬝ᵥ xd = 0 := by
    rw [hxs_eq]
    simp only [xd, dotProduct, Pi.smul_apply, smul_eq_mul]
    have : ∑ i : Fin 9, s9 * (s9 * fig2XdTable4Rat i) =
        s9 * s9 * ∑ i : Fin 9, fig2XdTable4Rat i := by
      simp_rw [← mul_assoc, ← Finset.mul_sum]
    rw [this, fig2_table4_sum_rat, mul_zero]
  have hsolve := centralityVector_eq_of_solve (by omega : 2 ≤ 3) fig2Hypergraph_vertexSet
    fig2Hypergraph_isUniform fig2Hypergraph_isConnected fig2DualTensorTable4_std
    (by norm_num : (0 : ℝ) < 2) hxs_pos heig_s hnorm hlin horth
  refine ⟨hsolve.1, ?_, ?_⟩
  · rw [hsolve.2, stdPartVec_mkDualVec, hxs_eq]
  · rw [hsolve.2, dualPartVec_mkDualVec]
    have hrat : fig2XdTable4Rat = ![8 / 45, -10 / 45, -28 / 45, 50 / 45, 50 / 45,
        32 / 45, -22 / 45, -40 / 45, -40 / 45] := by
      ext i; fin_cases i <;> simp [fig2XdTable4Rat, fig2XdTable4Int]
    dsimp only [xd]
    rw [hrat]

/-- Numerical 4-decimal verification of Table 4 (`0928.tex:392-393`): every entry of `x_s` and
`x_d` lies within `5e-5` of the published table value. -/
theorem fig2_table4_bounds :
    let x := centralityVector (by omega : 2 ≤ 3) fig2Hypergraph_vertexSet
      fig2Hypergraph_isUniform fig2Hypergraph_isConnected fig2DualTensorTable4_std
    (∀ i : Fin 9, |stdPartVec x i - 0.4807| < 5e-5) ∧
      |dualPartVec x 0 - 0.0855| < 5e-5 ∧
      |dualPartVec x 1 - (-0.1068)| < 5e-5 ∧
      |dualPartVec x 2 - (-0.2991)| < 5e-5 ∧
      |dualPartVec x 3 - 0.5342| < 5e-5 ∧
      |dualPartVec x 4 - 0.5342| < 5e-5 ∧
      |dualPartVec x 5 - 0.3419| < 5e-5 ∧
      |dualPartVec x 6 - (-0.2350)| < 5e-5 ∧
      |dualPartVec x 7 - (-0.4273)| < 5e-5 ∧
      |dualPartVec x 8 - (-0.4273)| < 5e-5 := by
  obtain ⟨_, hxs, hxd⟩ := fig2_table4_exact
  obtain ⟨hlo, hhi⟩ := s9_bounds
  let v : Fin 9 → ℝ := ![8 / 45, -10 / 45, -28 / 45, 50 / 45, 50 / 45,
    32 / 45, -22 / 45, -40 / 45, -40 / 45]
  have hv0 : v 0 = 8 / 45 := by simp [v]
  have hv1 : v 1 = -10 / 45 := by simp [v]
  have hv2 : v 2 = -28 / 45 := by simp [v]
  have hv3 : v 3 = 50 / 45 := by simp [v]
  have hv4 : v 4 = 50 / 45 := by simp [v]
  have hv5 : v 5 = 32 / 45 := by simp [v]
  have hv6 : v 6 = -22 / 45 := by simp [v]
  have hv7 : v 7 = -40 / 45 := by simp [v]
  have hv8 : v 8 = -40 / 45 := by simp [v]
  simp only [hxs, hxd, Pi.smul_apply, smul_eq_mul]
  change (∀ _ : Fin 9, |(9 : ℝ) ^ (-(1 / 3 : ℝ)) - 0.4807| < 5e-5) ∧
    |(9 : ℝ) ^ (-(1 / 3 : ℝ)) * v 0 - 0.0855| < 5e-5 ∧
    |(9 : ℝ) ^ (-(1 / 3 : ℝ)) * v 1 - (-0.1068)| < 5e-5 ∧
    |(9 : ℝ) ^ (-(1 / 3 : ℝ)) * v 2 - (-0.2991)| < 5e-5 ∧
    |(9 : ℝ) ^ (-(1 / 3 : ℝ)) * v 3 - 0.5342| < 5e-5 ∧
    |(9 : ℝ) ^ (-(1 / 3 : ℝ)) * v 4 - 0.5342| < 5e-5 ∧
    |(9 : ℝ) ^ (-(1 / 3 : ℝ)) * v 5 - 0.3419| < 5e-5 ∧
    |(9 : ℝ) ^ (-(1 / 3 : ℝ)) * v 6 - (-0.2350)| < 5e-5 ∧
    |(9 : ℝ) ^ (-(1 / 3 : ℝ)) * v 7 - (-0.4273)| < 5e-5 ∧
    |(9 : ℝ) ^ (-(1 / 3 : ℝ)) * v 8 - (-0.4273)| < 5e-5
  rw [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8]
  refine ⟨fun _ ↦ abs_lt.mpr ⟨by linarith, by linarith⟩, ?_⟩
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Vertex centrality ranking for Figure 2, Table 4 (`0928.tex:398`): `x_d` ranks
`3 = 4 > 5 > 0 > 1 > 6 > 2 > 7 = 8` (i.e., `4 = 5 > 6 > 1 > 2 > 7 > 3 > 8 = 9`). -/
theorem fig2_table4_ranking :
    let x := centralityVector (by omega : 2 ≤ 3) fig2Hypergraph_vertexSet
      fig2Hypergraph_isUniform fig2Hypergraph_isConnected fig2DualTensorTable4_std
    dualPartVec x 3 = dualPartVec x 4 ∧
      dualPartVec x 4 > dualPartVec x 5 ∧
      dualPartVec x 5 > dualPartVec x 0 ∧
      dualPartVec x 0 > dualPartVec x 1 ∧
      dualPartVec x 1 > dualPartVec x 6 ∧
      dualPartVec x 6 > dualPartVec x 2 ∧
      dualPartVec x 2 > dualPartVec x 7 ∧
      dualPartVec x 7 = dualPartVec x 8 := by
  obtain ⟨_, _, hxd⟩ := fig2_table4_exact
  have hs9_pos : (0 : ℝ) < (9 : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  simp only [hxd, Pi.smul_apply, smul_eq_mul]
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;>
    simpa using mul_lt_mul_of_pos_left (by norm_num) hs9_pos

end Figure2Example

end Papers.arxiv_2509_26202

