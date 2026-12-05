module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Veronica Phan, "A simple proof that the edge density of Fon-der-Flaass (3,4)-graph is >=
(7/16)(1-o(1))", arXiv:2507.17666v1 (2025-07-23), https://arxiv.org/abs/2507.17666v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2507_17666/README.md. -/

public import Papers.arxiv_2507_17666.VertexDeletionIdentity

/-!
# Source Proof-Step Errata (`arXiv:2507.17666`)

Formalizes compiling Lean counterexamples and sharp repairs for two intermediate proof-step
discrepancies in Section 3 of `main.tex`
(all main theorem and lemma statements hold as stated):

1. **Zero-weight vertex-deletion swap** (Section 3, proof of , line 83): the text
   writes that when `a = 0`, `L_{BF}(G) = L_{BF}(G_a)`, where `G_a` deletes vertex `b` and assigns
   `a + b` to `a`. In fact `L_{BF}(G) = L_{BF}(G_b)` when `a = 0` (`G_b` deletes `a`), whereas
   `L_{BF}(G) = L_{BF}(G_a)` holds when `b = 0`.
2. **Quadratic-to-absolute-value step** (Section 3, proof of , lines 89–90): the
   display writes `=` rather than `≥` between `(1 / 2) * (S_a + S_b - (S_a - S_b) ^ 2) - S_{a, b}`
   and `(1 / 2) * (S_a + S_b - |S_a - S_b|) - S_{a, b}`.

## Main declarations

- `erratum_reduce_zero_weight_left_false`
- `erratum_reduce_sq_eq_abs_false`
- `bfLagrangian_reduce_sq_ge_abs`

## Source correspondence

`main.tex`:
- Section 3 (proof of , line 83): `erratum_reduce_zero_weight_left_false`
  (repaired by `bfLagrangian_eq_delete_right_of_zero` and `bfLagrangian_eq_delete_left_of_zero` in
  `CompleteReduction.lean`).
- Section 3 (proof of , lines 89–90): `erratum_reduce_sq_eq_abs_false`,
  `bfLagrangian_reduce_sq_ge_abs`.

## Formalization notes

Documents the two Section 3 intermediate proof-step repairs above; see
`Papers/arxiv_2507_17666/README.md` (`## Formalization Notes`).
-/

public section

open Finset

namespace Papers.arxiv_2507_17666

section Errata

/-- Counterexample to Section 3, line 83 of `main.tex`: on the
3-vertex graph with sole edge `{1, 2}`, non-adjacent vertices `a = 0, b = 1`, and weights
`w = (0, 1 / 2, 1 / 2)`, all hypotheses hold (`a ≠ b`, `¬ G.Adj a b`, `∀ x, 0 ≤ w x`,
`∑ x, w x = 1`, `w a = 0`), yet `L_{BF}(G, w) = 3 / 32 ≠ 0 = L_{BF}(G_a, w_a)`. -/
theorem erratum_reduce_zero_weight_left_false :
    ¬ (∀ (G : SimpleGraph (Fin 3)) (w : Fin 3 → ℝ) (a b : Fin 3),
        a ≠ b → ¬ G.Adj a b → (∀ x, 0 ≤ w x) → ∑ x, w x = 1 → w a = 0 →
          bfLagrangian G w = bfLagrangian (G.deleteVertex b) (mergeWeight w a b)) := by
  intro h
  let G : SimpleGraph (Fin 3) :=
    SimpleGraph.fromRel (fun i j : Fin 3 ↦ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
  let w : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
  have hab : (0 : Fin 3) ≠ 1 := by decide
  have hnot : ¬ G.Adj 0 1 := by simp [G, SimpleGraph.fromRel_adj]
  have hw_nonneg : ∀ x : Fin 3, 0 ≤ w x := fun x ↦ by
    fin_cases x <;> simp [w]
  have hw_sum : ∑ x : Fin 3, w x = 1 := by
    simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hwa : w 0 = 0 := rfl
  have heq := h G w 0 1 hab hnot hw_nonneg hw_sum hwa
  have hG_edges : (bfHypergraph G).edges = ∅ := by
    ext e
    simp only [mem_bfHypergraph_edges_iff, notMem_empty, iff_false, not_and]
    intro he3
    rw [two_le_inducedEdgeCount_iff_three he3]
    rintro ⟨x, _, y, _, z, _, hxy, hyz, hxz, hadj1, hadj2⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp_all [G, SimpleGraph.fromRel_adj]
  have hGa_edges : (bfHypergraph (G.deleteVertex (1 : Fin 3))).edges = ∅ := by
    ext e
    simp only [mem_bfHypergraph_edges_iff, notMem_empty, iff_false, not_and]
    intro he3
    have hle : #e ≤ Fintype.card {v : Fin 3 // v ≠ 1} := e.card_le_univ
    have hcard : Fintype.card {v : Fin 3 // v ≠ 1} = 2 := by decide
    omega
  have hLG : bfLagrangian G w = 3 / 32 := by
    classical
    rw [bfLagrangian_eq_double_sum, TauCeti.UniformHypergraph.lagrangianPoly_def,
      hG_edges, sum_empty, zero_add]
    simp only [Fin.sum_univ_three, G, SimpleGraph.fromRel_adj, w,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hLGa : bfLagrangian (G.deleteVertex (1 : Fin 3)) (mergeWeight w 0 1) = 0 := by
    classical
    rw [bfLagrangian_eq_double_sum, TauCeti.UniformHypergraph.lagrangianPoly_def,
      hGa_edges, sum_empty, zero_add]
    have hadj_empty : ∀ u v : {v : Fin 3 // v ≠ 1}, ¬ G.Adj u.1 v.1 := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ hadj
      fin_cases u <;> fin_cases v <;> dsimp at hu hv <;>
        first | exact hu rfl | exact hv rfl | simp_all [G, SimpleGraph.fromRel_adj]
    simp [hadj_empty]
  rw [hLG, hLGa] at heq
  norm_num at heq

/-- Counterexample to Section 3, lines 89–90 of `main.tex`: on the
3-vertex graph with sole edge `{0, 2}`, non-adjacent vertices `a = 0, b = 1`, and uniform weights
`w = (1 / 3, 1 / 3, 1 / 3)`, all hypotheses hold (`0 < w a`, `0 < w b`), yet `(S_a - S_b)^2 =
1 / 9 ≠ 1 / 3 = |S_a - S_b|`, so the line-89 expression strictly exceeds the line-90 expression. -/
theorem erratum_reduce_sq_eq_abs_false :
    ¬ (∀ (G : SimpleGraph (Fin 3)) (w : Fin 3 → ℝ) (a b : Fin 3),
        a ≠ b → ¬ G.Adj a b → (∀ x, 0 ≤ w x) → ∑ x, w x = 1 →
        0 < w a → 0 < w b →
          w a * w b * (w a + w b) *
              (((1 : ℝ) / 2) * (nbrWeight G w a + nbrWeight G w b -
                (nbrWeight G w a - nbrWeight G w b) ^ 2) - commonNbrWeight G w a b) =
            w a * w b * (w a + w b) *
              (((1 : ℝ) / 2) * (nbrWeight G w a + nbrWeight G w b -
                |nbrWeight G w a - nbrWeight G w b|) - commonNbrWeight G w a b)) := by
  intro h
  let G : SimpleGraph (Fin 3) :=
    SimpleGraph.fromRel (fun i j : Fin 3 ↦ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))
  let w : Fin 3 → ℝ := fun _ ↦ (1 : ℝ) / 3
  have hab : (0 : Fin 3) ≠ 1 := by decide
  have hnot : ¬ G.Adj 0 1 := by simp [G, SimpleGraph.fromRel_adj]
  have hw_nonneg : ∀ x : Fin 3, 0 ≤ w x := fun _ ↦ by norm_num [w]
  have hw_sum : ∑ x : Fin 3, w x = 1 := by simp [w]
  have hwa : 0 < w 0 := by norm_num [w]
  have hwb : 0 < w 1 := by norm_num [w]
  have heq := h G w 0 1 hab hnot hw_nonneg hw_sum hwa hwb
  classical
  have hSa : nbrWeight G w 0 = 1 / 3 := by
    rw [nbrWeight_eq_sum]
    simp only [Fin.sum_univ_three, G, SimpleGraph.fromRel_adj, w]
    norm_num
  have hSb : nbrWeight G w 1 = 0 := by
    rw [nbrWeight_eq_sum]
    simp only [Fin.sum_univ_three, G, SimpleGraph.fromRel_adj, w]
    norm_num
  have hSab : commonNbrWeight G w 0 1 = 0 := by
    rw [commonNbrWeight_eq_sum_adj G hab hnot]
    simp only [Fin.sum_univ_three, G, SimpleGraph.fromRel_adj, w]
    norm_num
  rw [hSa, hSb, hSab] at heq
  norm_num [w] at heq

/-- Repaired inequality for lines 89–90 of Section 3: whenever `∀ x, 0 ≤ w x`
and `∑ x, w x = 1`, we have `|S_a - S_b| ≤ 1`, hence `(S_a - S_b) ^ 2 ≤ |S_a - S_b|` and the
line-89 quantity is at least the line-90 quantity. -/
theorem bfLagrangian_reduce_sq_ge_abs {V : Type*} [Fintype V] (G : SimpleGraph V)
    {w : V → ℝ} (hw_nonneg : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) {a b : V} :
    w a * w b * (w a + w b) *
        (((1 : ℝ) / 2) * (nbrWeight G w a + nbrWeight G w b -
          |nbrWeight G w a - nbrWeight G w b|) - commonNbrWeight G w a b) ≤
      w a * w b * (w a + w b) *
        (((1 : ℝ) / 2) * (nbrWeight G w a + nbrWeight G w b -
          (nbrWeight G w a - nbrWeight G w b) ^ 2) - commonNbrWeight G w a b) := by
  have habs := abs_nbrWeight_sub_le_one G hw_nonneg hw_sum a b
  have hsq : (nbrWeight G w a - nbrWeight G w b) ^ 2 ≤ |nbrWeight G w a - nbrWeight G w b| := by
    rw [← sq_abs (nbrWeight G w a - nbrWeight G w b)]
    nlinarith [abs_nonneg (nbrWeight G w a - nbrWeight G w b)]
  have hcoeff : 0 ≤ w a * w b * (w a + w b) := by
    have ha := hw_nonneg a
    have hb := hw_nonneg b
    positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hcoeff

end Errata

end Papers.arxiv_2507_17666
