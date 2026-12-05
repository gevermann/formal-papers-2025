module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runhua Wang, Qing Ling, Hoi-To Wai, Zhi
   Tian, "Byzantine-Resilient Decentralized Online Resource Allocation", arXiv:2508.08658,
   https://arxiv.org/abs/2508.08658. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08658.NonVacuity

import Mathlib.Tactic.FinCases

/-!
# Source Discrepancy Counterexamples: Robust Aggregation (`arXiv:2508.08658`)

Machine-checked counterexamples on genuine doubly stochastic and row-stochastic instances
disproving the aggregation-rule discrepancies in `main.tex` (with
convergence-analysis counterexamples formalized in `Errata.lean`).

All declarations lie strictly inside `Papers.arxiv_2508_08658` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `erratum_arc_literal_sc_false`: disproves `main.tex`'s literal `S_i^c` (which includes `i` even
  though `y_i = λ_i` is unclipped, `main.tex:1634, 1638, 1716`): falsifies
  `lemma-Variance-reduction` in both Case 1 and Case 2, witnesses the `∑_{S_i^c} e_{ij} = 1`
  division-by-zero boundary under `≥ C_i`, and falsifies `lemma-AGG-ARC-definition1` Case 2
  with `ρtilde > 0` on a genuine `PropertyOne` base rule.
- `erratum_arc_case2_false`: disproves `lemma-Variance-reduction` Case 2, `lemma-Bias-clipping`
  Case 2, and `lemma-AGG-ARC-definition1` Case 2 (`main.tex:1675-1844`) under the repaired
  `arcClippedSet` (`S_i^c \ {i}`, excluding `i`) on `K₄` with symmetric doubly stochastic weights
  and valid `ARC` bounds `b_k = |N_k \ H|` and `2 b_k < |N_k|`.
- `erratum_scc_ios_arc`: disproves `\label{Definition1-SCC}` (`main.tex:1501-1514`) and
  `\label{Definition1-IOS}` (`main.tex:1547-1562`) on three counts: non-doubly-stochastic `E` on
  asymmetric `K₄` with `W_k < 1/3`, failure of the `SCC(ARC)` contraction constant across all
  benign `k ∈ H` on symmetric `K₅`, and negative `1 - bᵢ max_{Sᵢ} ẽᵢⱼ` denominator in `IOS(ARC)`
  on `K₅`.
-/

@[expose] public section

namespace Papers.arxiv_2508_08658

open Finset Matrix
open scoped BigOperators InnerProductSpace

/-! ### 0. Shared Matrix, Graph, and Threshold Witness Helpers -/

section Helpers

private lemma mat_doublyStochastic_fin4 {Etilde : Matrix (Fin 4) (Fin 4) ℝ}
    (hnn : ∀ i j : Fin 4, 0 ≤ Etilde i j)
    (hrow : ∀ i : Fin 4, ∑ j : Fin 4, Etilde i j = 1)
    (hcol : ∀ j : Fin 4, ∑ i : Fin 4, Etilde i j = 1) :
    Etilde ∈ doublyStochastic ℝ (Fin 4) := by
  rw [mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic,
    Matrix.mem_rowStochastic_iff_sum, Matrix.mem_colStochastic_iff_sum]
  exact ⟨⟨hnn, hrow⟩, ⟨hnn, hcol⟩⟩

private lemma mat_doublyStochastic_fin5_symm {Etilde : Matrix (Fin 5) (Fin 5) ℝ}
    (hnn : ∀ i j : Fin 5, 0 ≤ Etilde i j)
    (hsym : ∀ i j : Fin 5, Etilde i j = Etilde j i)
    (hrow : ∀ i : Fin 5, ∑ j : Fin 5, Etilde i j = 1) :
    Etilde ∈ doublyStochastic ℝ (Fin 5) := by
  rw [mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic,
    Matrix.mem_rowStochastic_iff_sum, Matrix.mem_colStochastic_iff_sum]
  exact ⟨⟨hnn, hrow⟩, ⟨hnn, fun j ↦ by simpa [hsym] using hrow j⟩⟩

private lemma benignAdjMatrix_top_fin4_ds {H : Finset (Fin 4)} {Etilde : Matrix (Fin 4) (Fin 4) ℝ}
    (hE : Etilde ∈ doublyStochastic ℝ (Fin 4))
    (hpos : ∀ u v : Fin 4, 0 < Etilde u v ↔ (⊤ : SimpleGraph (Fin 4)).Adj u v ∨ u = v)
    (hsym : ∀ u v : Fin 4, Etilde u v = Etilde v u) :
    benignAdjMatrix (⊤ : SimpleGraph (Fin 4)) H Etilde ∈ doublyStochastic ℝ ↥H := by
  have hE_row0 := (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hE).1
  have hrow := benignAdjMatrix_row_sum (⊤ : SimpleGraph (Fin 4)) H hE_row0 hpos
  have hsymE : ∀ a b : ↥H,
      benignAdjMatrix (⊤ : SimpleGraph (Fin 4)) H Etilde a b =
        benignAdjMatrix (⊤ : SimpleGraph (Fin 4)) H Etilde b a := fun a b ↦ by
    rcases eq_or_ne a b with rfl | hab
    · rfl
    · rw [benignAdjMatrix_offDiag _ _ _ hab, benignAdjMatrix_offDiag _ _ _ hab.symm, hsym a.1 b.1]
      split_ifs <;> simp_all [ne_comm]
  have hnn : ∀ a b : ↥H, 0 ≤ benignAdjMatrix (⊤ : SimpleGraph (Fin 4)) H Etilde a b := fun a b ↦ by
    by_cases hb : b ∈ benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H a
    · exact (benignAdjMatrix_pos_of_mem (⊤ : SimpleGraph (Fin 4)) H hE_row0 hpos hb).1.le
    · rw [benignAdjMatrix_zero_of_notMem _ _ _ hb]
  rw [mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic,
    Matrix.mem_rowStochastic_iff_sum, Matrix.mem_colStochastic_iff_sum]
  exact ⟨⟨hnn, hrow⟩, ⟨hnn, fun b ↦ by simpa [hsymE] using hrow b⟩⟩

private lemma arcThreshold_eq_of_perm {V : Type*} {d : ℕ} (N : Finset V) (b : ℕ)
    (msg : V → EuclideanSpace ℝ (Fin d)) (l : List ℝ)
    (hsorted : l.Pairwise (fun x y ↦ y ≤ x))
    (hperm : List.Perm (N.toList.map fun j ↦ ‖msg j‖) l) :
    arcThreshold N b msg = l.getD b 0 := by
  have hsorted_perm : List.Perm ((arcSortedList N msg).map fun j ↦ ‖msg j‖) l :=
    ((List.mergeSort_perm N.toList _).map fun j ↦ ‖msg j‖).trans hperm
  have hpw : ((arcSortedList N msg).map fun j ↦ ‖msg j‖).Pairwise (fun x y ↦ y ≤ x) := by
    have h0 : (arcSortedList N msg).Pairwise (fun a b ↦ ‖msg b‖ ≤ ‖msg a‖) := by
      have hp := List.pairwise_mergeSort (l := N.toList)
        (le := fun a b ↦ @decide (‖msg b‖ ≤ ‖msg a‖) (Classical.propDecidable _))
        (fun _ _ _ h1 h2 ↦ by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact h2.trans h1)
        (fun a b ↦ by rcases le_total ‖msg b‖ ‖msg a‖ with h | h <;> simp [h])
      exact hp.imp (@decide_eq_true_eq _ (Classical.propDecidable _)).mp
    exact List.pairwise_map.mpr h0
  have heq : (arcSortedList N msg).map (fun j ↦ ‖msg j‖) = l :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) hpw hsorted hsorted_perm
  have hget := congrArg (fun xs : List ℝ ↦ xs[b]?) heq
  rw [List.getElem?_map] at hget
  rw [arcThreshold_def, hget]; rfl

private lemma fold_max_zero_le_local {α : Type*} (s : Finset α) (f : α → ℝ) {B : ℝ}
    (h0 : 0 ≤ B) (hf : ∀ x ∈ s, f x ≤ B) : s.fold max (0 : ℝ) f ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a t ha ih =>
      rw [Finset.fold_insert ha]
      exact max_le (hf a (Finset.mem_insert_self _ _))
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma le_fold_max_zero_local {α : Type*} (s : Finset α) (f : α → ℝ) {x : α}
    (hx : x ∈ s) : f x ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hx (Finset.notMem_empty _)
  | insert a t ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · exact le_max_left _ _
      · exact (ih hxt).trans (le_max_right _ _)

end Helpers

/-! ### 1. Erratum 3: Literal `S_i^c` (`i ∈ S_i^c`) and Case 2 of `ARC` Bridges -/

section Erratum3

private noncomputable def litCase1Etilde : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![2 / 10, 6 / 10, 1 / 10, 1 / 10], ![6 / 10, 2 / 10, 1 / 10, 1 / 10],
    ![1 / 10, 1 / 10, 4 / 10, 4 / 10], ![1 / 10, 1 / 10, 4 / 10, 4 / 10]]

private lemma litCase1Etilde_ds : litCase1Etilde ∈ doublyStochastic ℝ (Fin 4) :=
  mat_doublyStochastic_fin4
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [litCase1Etilde])
    (fun i ↦ by fin_cases i <;> simp [litCase1Etilde, Fin.sum_univ_four] <;> norm_num)
    (fun j ↦ by fin_cases j <;> simp [litCase1Etilde, Fin.sum_univ_four] <;> norm_num)

private lemma litCase1Etilde_pos_iff (u v : Fin 4) :
    0 < litCase1Etilde u v ↔ (⊤ : SimpleGraph (Fin 4)).Adj u v ∨ u = v :=
  ⟨fun _ ↦ (eq_or_ne u v).elim .inr .inl,
    fun _ ↦ by fin_cases u <;> fin_cases v <;> norm_num [litCase1Etilde]⟩

private noncomputable def arc4Etilde : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1 / 10, 7 / 10, 1 / 10, 1 / 10], ![7 / 10, 1 / 10, 1 / 10, 1 / 10],
    ![1 / 10, 1 / 10, 4 / 10, 4 / 10], ![1 / 10, 1 / 10, 4 / 10, 4 / 10]]

private lemma arc4Etilde_doublyStochastic : arc4Etilde ∈ doublyStochastic ℝ (Fin 4) :=
  mat_doublyStochastic_fin4
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [arc4Etilde])
    (fun i ↦ by fin_cases i <;> simp [arc4Etilde, Fin.sum_univ_four] <;> norm_num)
    (fun j ↦ by fin_cases j <;> simp [arc4Etilde, Fin.sum_univ_four] <;> norm_num)

private lemma arc4Etilde_pos_iff (u v : Fin 4) :
    0 < arc4Etilde u v ↔ (⊤ : SimpleGraph (Fin 4)).Adj u v ∨ u = v :=
  ⟨fun _ ↦ (eq_or_ne u v).elim .inr .inl,
    fun _ ↦ by fin_cases u <;> fin_cases v <;> norm_num [arc4Etilde]⟩

private lemma fin4_h3_mem_cases (x : ↥({0, 1, 2} : Finset (Fin 4))) :
    x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by
  have hx := x.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; exact hx

private lemma fin4_h3_b_cond :
    ∀ k : ↥({0, 1, 2} : Finset (Fin 4)),
      1 = (((⊤ : SimpleGraph (Fin 4)).neighborFinset k.1).filter
        (· ∉ ({0, 1, 2} : Finset (Fin 4)))).card ∧
      2 * 1 < ((⊤ : SimpleGraph (Fin 4)).neighborFinset k.1).card := fun k ↦ by
  rcases fin4_h3_mem_cases k with hk | hk | hk <;> rw [hk] <;> decide

private noncomputable def aggReflect4 {V : Type*} [DecidableEq V] {d : ℕ}
    (H : Finset V) (E : Matrix ↥H ↥H ℝ) (i : ↥H) (selfVal : EuclideanSpace ℝ (Fin d))
    (msg : V → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let yBar := ∑ j : ↥H, E i j • (if j = i then selfVal else msg j.1)
  yBar - (1 / 2 : ℝ) • (selfVal - yBar)

/-- Disproof of the literal `S_i^c` (including `i`, `main.tex:1634, 1638, 1716`) `ARC` bridge
statements on symmetric doubly stochastic `K₄` graphs (`H = {0, 1, 2}`, `b = 1`):
1. Under literal `S_i^c` (both `> C_i` and `≥ C_i`), `lemma-Variance-reduction` fails even in
   Case 1 (`‖\bar{λ}_0‖ = 0 ≤ 0 = C_0`, `21 > 0`), and `≥ C_i` produces `∑_{S_0^c} e_{0j} = 1`
   (division by zero in `\eqref{eq-Bias-clipping}` and `lemma-AGG-ARC-definition1`).
2. Under literal `S_i^c` (both `> C_i` and `≥ C_i`), `lemma-Variance-reduction` Case 2
   (`13.41 > 1.7`) and `lemma-AGG-ARC-definition1` Case 2 with `ρtilde = 5 / 4 > 0` on a genuine
   `PropertyOne` base rule (`99.0025 > 92.25`) both fail. -/
theorem erratum_arc_literal_sc_false :
    (∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (H : Finset (Fin 4))
        (Etilde : Matrix (Fin 4) (Fin 4) ℝ) (E : Matrix ↥H ↥H ℝ) (b : ↥H → ℕ) (i : ↥H)
        (lam : ↥H → EuclideanSpace ℝ (Fin 1)) (msg : Fin 4 → EuclideanSpace ℝ (Fin 1)),
        G.Connected ∧ (G.induce (H : Set (Fin 4))).Connected ∧
        Etilde ∈ doublyStochastic ℝ (Fin 4) ∧
        (∀ u v, 0 < Etilde u v ↔ G.Adj u v ∨ u = v) ∧
        E = benignAdjMatrix G H Etilde ∧ E ∈ doublyStochastic ℝ ↥H ∧
        (∀ k : ↥H, b k = ((G.neighborFinset k.1).filter (· ∉ H)).card ∧
          2 * b k < (G.neighborFinset k.1).card) ∧
        (∀ j : ↥H, msg j.1 = lam j) ∧
        let C := arcThreshold (G.neighborFinset i.1) (b i) msg
        let S := benignClosedNbrs G H i
        let ScGt := S.filter fun j ↦ C < ‖lam j‖
        let ScGe := S.filter fun j ↦ C ≤ ‖lam j‖
        let y := arcClipVec G (b i) i lam msg
        let lamBar := ∑ j ∈ S, E i j • lam j
        let yBar := ∑ j ∈ S, E i j • y j
        ‖lamBar‖ ≤ C ∧
        ¬ (∑ j ∈ S, E i j * ‖y j - yBar‖ ^ 2 ≤
            ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2 - ∑ j ∈ ScGt, E i j * (‖lam j‖ - C) ^ 2) ∧
        ¬ (∑ j ∈ S, E i j * ‖y j - yBar‖ ^ 2 ≤
            ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2 - ∑ j ∈ ScGe, E i j * (‖lam j‖ - C) ^ 2) ∧
        ∑ j ∈ ScGe, E i j = 1) ∧
    (∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (H : Finset (Fin 4))
        (Etilde : Matrix (Fin 4) (Fin 4) ℝ) (E : Matrix ↥H ↥H ℝ) (b : ↥H → ℕ)
        (agg : ↥H → EuclideanSpace ℝ (Fin 1) → (Fin 4 → EuclideanSpace ℝ (Fin 1)) →
          EuclideanSpace ℝ (Fin 1))
        (ρtilde : ℝ) (i : ↥H) (lam : ↥H → EuclideanSpace ℝ (Fin 1))
        (msg : Fin 4 → EuclideanSpace ℝ (Fin 1)),
        G.Connected ∧ (G.induce (H : Set (Fin 4))).Connected ∧
        Etilde ∈ doublyStochastic ℝ (Fin 4) ∧
        (∀ u v, 0 < Etilde u v ↔ G.Adj u v ∨ u = v) ∧
        E = benignAdjMatrix G H Etilde ∧ E ∈ doublyStochastic ℝ ↥H ∧
        (∀ k : ↥H, b k = ((G.neighborFinset k.1).filter (· ∉ H)).card ∧
          2 * b k < (G.neighborFinset k.1).card) ∧
        0 < ρtilde ∧ PropertyOne G H agg ρtilde E ∧
        (∀ j : ↥H, msg j.1 = lam j) ∧
        let C := arcThreshold (G.neighborFinset i.1) (b i) msg
        let S := benignClosedNbrs G H i
        let ScGt := S.filter fun j ↦ C < ‖lam j‖
        let ScGe := S.filter fun j ↦ C ≤ ‖lam j‖
        let y := arcClipVec G (b i) i lam msg
        let lamBar := ∑ j ∈ S, E i j • lam j
        let yBar := ∑ j ∈ S, E i j • y j
        C < ‖lamBar‖ ∧ ∑ j ∈ ScGt, E i j < 1 ∧ ∑ j ∈ ScGe, E i j < 1 ∧
        ¬ (∑ j ∈ S, E i j * ‖y j - yBar‖ ^ 2 ≤
            ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2 -
            (1 - ∑ j ∈ ScGt, E i j) * (‖lamBar‖ - C) ^ 2 -
            ∑ j ∈ ScGt, E i j * (‖lam j‖ - ‖lamBar‖) ^ 2) ∧
        ¬ (‖agg i (lam i) (arcClip (G.neighborFinset i.1) (b i) msg) - lamBar‖ ^ 2 ≤
            (ρtilde + (∑ j ∈ ScGt, E i j) / (1 - ∑ j ∈ ScGt, E i j)) *
              ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2) ∧
        ¬ (∑ j ∈ S, E i j * ‖y j - yBar‖ ^ 2 ≤
            ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2 -
            (1 - ∑ j ∈ ScGe, E i j) * (‖lamBar‖ - C) ^ 2 -
            ∑ j ∈ ScGe, E i j * (‖lam j‖ - ‖lamBar‖) ^ 2) ∧
        ¬ (‖agg i (lam i) (arcClip (G.neighborFinset i.1) (b i) msg) - lamBar‖ ^ 2 ≤
            (ρtilde + (∑ j ∈ ScGe, E i j) / (1 - ∑ j ∈ ScGe, E i j)) *
              ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2)) := by
  let H : Finset (Fin 4) := {0, 1, 2}
  let i0 : ↥H := ⟨0, by simp [H]⟩
  let i1 : ↥H := ⟨1, by simp [H]⟩
  let i2 : ↥H := ⟨2, by simp [H]⟩
  have hH_ne : H.Nonempty := ⟨0, by simp [H]⟩
  have hmem : ∀ x : ↥H, x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := fin4_h3_mem_cases
  have huniv : (Finset.univ : Finset ↥H) = {i0, i1, i2} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff]
    exact hmem x
  have hS : benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0 = {i0, i1, i2} := by
    rw [← huniv]; ext x; simp only [mem_benignClosedNbrs, Finset.mem_univ, iff_true]
    exact (eq_or_ne x i0).elim .inr fun hne ↦ .inl (Subtype.coe_ne_coe.mpr hne.symm)
  have hN0 : (⊤ : SimpleGraph (Fin 4)).neighborFinset 0 = {1, 2, 3} := by decide
  have hd0 : ((⊤ : SimpleGraph (Fin 4)).neighborFinset 0).filter (· ∉ H) = {3} := by decide
  refine ⟨?_, ?_⟩
  · let E1 := benignAdjMatrix (⊤ : SimpleGraph (Fin 4)) H litCase1Etilde
    have hE1_ds : E1 ∈ doublyStochastic ℝ ↥H :=
      benignAdjMatrix_top_fin4_ds litCase1Etilde_ds litCase1Etilde_pos_iff
        (fun u v ↦ by fin_cases u <;> fin_cases v <;> rfl)
    let lam : ↥H → EuclideanSpace ℝ (Fin 1) :=
      fun j ↦ if j.1 = 0 then vec1 10 else if j.1 = 1 then vec1 (-5) else 0
    let msg : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
      fun j ↦ if j = 0 then vec1 10 else if j = 1 then vec1 (-5) else 0
    have hmsg : ∀ j : ↥H, msg j.1 = lam j := fun j ↦ by
      rcases hmem j with h | h | h <;> simp [msg, lam, h]
    refine ⟨⊤, inferInstance, H, litCase1Etilde, E1, fun _ ↦ 1, i0, lam, msg,
      top_fin_connected 4, top_fin_induce_connected H hH_ne, litCase1Etilde_ds,
      litCase1Etilde_pos_iff, rfl, hE1_ds, fin4_h3_b_cond, hmsg, ?_⟩
    have hperm : List.Perm (((⊤ : SimpleGraph (Fin 4)).neighborFinset 0).toList.map fun j ↦
        ‖msg j‖) [5, 0, 0] := by
      have hto : List.Perm ((⊤ : SimpleGraph (Fin 4)).neighborFinset 0).toList [1, 2, 3] :=
        (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)).mpr fun y ↦ by
          rw [hN0]; simp [Finset.mem_toList]
      simpa [msg, norm_vec1] using hto.map (fun j ↦ ‖msg j‖)
    have hC : arcThreshold ((⊤ : SimpleGraph (Fin 4)).neighborFinset 0) 1 msg = 0 :=
      arcThreshold_eq_of_perm _ 1 msg [5, 0, 0] (by simp) hperm
    have hE0 : E1 i0 i0 = 3 / 10 ∧ E1 i0 i1 = 6 / 10 ∧ E1 i0 i2 = 1 / 10 := by
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [E1]; rw [benignAdjMatrix_diag, show i0.1 = 0 from rfl, hd0,
          Finset.sum_singleton]; simp [litCase1Etilde]; norm_num
      · dsimp only [E1]; rw [benignAdjMatrix_offDiag _ _ _ (show i0 ≠ i1 by decide)]
        simp [SimpleGraph.top_adj, i0, i1, litCase1Etilde]
      · dsimp only [E1]; rw [benignAdjMatrix_offDiag _ _ _ (show i0 ≠ i2 by decide)]
        simp [SimpleGraph.top_adj, i0, i2, litCase1Etilde]
    have hScGt : (benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0).filter (fun j ↦ 0 < ‖lam j‖) =
        {i0, i1} := by
      ext x; rw [Finset.mem_filter, hS]
      rcases hmem x with hx | hx | hx <;> simp [i0, i1, i2, lam, hx, norm_vec1, Subtype.ext_iff]
    have hScGe : (benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0).filter (fun j ↦ 0 ≤ ‖lam j‖) =
        {i0, i1, i2} := by
      ext x; rw [Finset.mem_filter, hS]
      rcases hmem x with hx | hx | hx <;> simp [i0, i1, i2, lam, hx, norm_vec1, Subtype.ext_iff]
    have hy : arcClipVec (⊤ : SimpleGraph (Fin 4)) 1 i0 lam msg i0 = vec1 10 ∧
        arcClipVec (⊤ : SimpleGraph (Fin 4)) 1 i0 lam msg i1 = 0 ∧
        arcClipVec (⊤ : SimpleGraph (Fin 4)) 1 i0 lam msg i2 = 0 := by
      refine ⟨by simp [arcClipVec_apply, lam, i0], ?_, ?_⟩
      · rw [arcClipVec_apply]
        simp only [show i1 ≠ i0 by decide, ↓reduceIte, arcClip_apply, i0, hC, clipVec_zero_radius]
      · rw [arcClipVec_apply]
        simp only [show i2 ≠ i0 by decide, ↓reduceIte, arcClip_apply, i0, hC, clipVec_zero_radius]
    have hlamBar : ∑ j ∈ benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0,
        E1 i0 j • lam j = 0 := by
      rw [hS, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hE0.1, hE0.2.1, hE0.2.2]
      simp only [lam, i0, i1, i2]; norm_num
      rw [vec1_smul, vec1_smul, vec1_add, ← vec1_zero]; congr 1; norm_num
    have hyBar : ∑ j ∈ benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0,
        E1 i0 j • arcClipVec (⊤ : SimpleGraph (Fin 4)) 1 i0 lam msg j = vec1 3 := by
      rw [hS, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hE0.1, hE0.2.1, hE0.2.2,
        hy.1, hy.2.1, hy.2.2]
      simp only [smul_zero, add_zero]; rw [vec1_smul]; congr 1; norm_num
    have hvar_y : ∑ j ∈ benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0,
        E1 i0 j * ‖arcClipVec (⊤ : SimpleGraph (Fin 4)) 1 i0 lam msg j - vec1 3‖ ^ 2 = 21 := by
      rw [hS, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hE0.1, hE0.2.1, hE0.2.2,
        hy.1, hy.2.1, hy.2.2]
      simp only [zero_sub, norm_neg, norm_vec1_sq]; rw [vec1_sub, norm_vec1_sq]; norm_num
    have hvar_lam : ∑ j ∈ benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0,
        E1 i0 j * ‖lam j - 0‖ ^ 2 = 45 := by
      rw [hS, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hE0.1, hE0.2.1, hE0.2.2]
      simp [lam, i0, i1, i2, norm_vec1_sq]; norm_num
    have hgt_sum : ∑ j ∈ (benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0).filter
        (fun j ↦ 0 < ‖lam j‖), E1 i0 j * (‖lam j‖ - 0) ^ 2 = 45 := by
      rw [hScGt, Finset.sum_pair (by decide), hE0.1, hE0.2.1]
      simp [lam, i0, i1, norm_vec1]; norm_num
    have hge_sum : ∑ j ∈ (benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0).filter
        (fun j ↦ 0 ≤ ‖lam j‖), E1 i0 j * (‖lam j‖ - 0) ^ 2 = 45 := by
      rw [hScGe, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        hE0.1, hE0.2.1, hE0.2.2]
      simp [lam, i0, i1, i2, norm_vec1]; norm_num
    have hge_w : ∑ j ∈ (benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0).filter
        (fun j ↦ 0 ≤ ‖lam j‖), E1 i0 j = 1 := by
      rw [hScGe, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        hE0.1, hE0.2.1, hE0.2.2]; norm_num
    dsimp only
    rw [show arcThreshold ((⊤ : SimpleGraph (Fin 4)).neighborFinset i0.1) 1 msg = 0 from hC,
      hlamBar, hyBar, hvar_y, hvar_lam, hgt_sum, hge_sum, hge_w, norm_zero]
    exact ⟨le_rfl, by norm_num, by norm_num, rfl⟩
  · let E2 := benignAdjMatrix (⊤ : SimpleGraph (Fin 4)) H arc4Etilde
    have hE2_ds : E2 ∈ doublyStochastic ℝ ↥H :=
      benignAdjMatrix_top_fin4_ds arc4Etilde_doublyStochastic arc4Etilde_pos_iff
        (fun u v ↦ by fin_cases u <;> fin_cases v <;> rfl)
    have hE2_row := (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hE2_ds).1
    have hE2_diag : ∀ k : ↥H, 1 / 5 ≤ E2 k k := fun k ↦ by
      dsimp only [E2]; rw [benignAdjMatrix_diag]
      have hd : (1 / 5 : ℝ) ≤ arc4Etilde k.1 k.1 + ∑ j ∈ (⊤ : SimpleGraph (Fin 4)).neighborFinset
          k.1 with j ∉ H, arc4Etilde k.1 j := by
        rcases hmem k with hk | hk | hk
        · have hf : ((⊤ : SimpleGraph (Fin 4)).neighborFinset 0).filter (· ∉ H) = {3} := by
            decide
          rw [hk, hf, Finset.sum_singleton]; norm_num [arc4Etilde]
        · have hf : ((⊤ : SimpleGraph (Fin 4)).neighborFinset 1).filter (· ∉ H) = {3} := by
            decide
          rw [hk, hf, Finset.sum_singleton]; norm_num [arc4Etilde]
        · have hf : ((⊤ : SimpleGraph (Fin 4)).neighborFinset 2).filter (· ∉ H) = {3} := by
            decide
          rw [hk, hf, Finset.sum_singleton]; norm_num [arc4Etilde]
      exact hd
    have hP1 : PropertyOne (d := 1) (⊤ : SimpleGraph (Fin 4)) H (aggReflect4 H E2) (5 / 4) E2 := by
      refine ⟨by norm_num, fun a b hb ↦ benignAdjMatrix_pos_of_mem _ H
        (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
          arc4Etilde_doublyStochastic).1 arc4Etilde_pos_iff hb,
        fun a b hb ↦ benignAdjMatrix_zero_of_notMem _ _ _ hb,
        fun a ↦ (Matrix.mem_rowStochastic_iff_sum.mp hE2_row).2 a, fun k lvec m hmsg' ↦ ?_⟩
      let lbar : EuclideanSpace ℝ (Fin 1) := ∑ j : ↥H, E2 k j • lvec j
      have heq : (∑ j : ↥H, E2 k j • (if j = k then lvec k else m j.1)) = lbar :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs with h <;> [subst h; rw [hmsg' j]]; rfl
      dsimp only [aggReflect4]
      rw [heq, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num),
        mul_pow, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
      have hterm : E2 k k * ‖lvec k - lbar‖ ^ 2 ≤
          ∑ j : ↥H, E2 k j * ‖lvec j - lbar‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : ↥H ↦ E2 k j * ‖lvec j - lbar‖ ^ 2)
          (fun j _ ↦ mul_nonneg ((Matrix.mem_rowStochastic_iff_sum.mp hE2_row).1 k j)
            (sq_nonneg _)) (Finset.mem_univ k)
      have hscale := mul_le_mul_of_nonneg_right (hE2_diag k) (sq_nonneg ‖lvec k - lbar‖)
      linarith
    let lam : ↥H → EuclideanSpace ℝ (Fin 1) := fun j ↦ if j.1 = 2 then 0 else vec1 10
    let msg : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
      fun j ↦ if j = 2 then 0 else if j = 3 then vec1 1 else vec1 10
    have hmsg : ∀ j : ↥H, msg j.1 = lam j := fun j ↦ by
      rcases hmem j with h | h | h <;> simp [msg, lam, h]
    refine ⟨⊤, inferInstance, H, arc4Etilde, E2, fun _ ↦ 1, aggReflect4 H E2, 5 / 4, i0,
      lam, msg, top_fin_connected 4, top_fin_induce_connected H hH_ne,
      arc4Etilde_doublyStochastic, arc4Etilde_pos_iff, rfl, hE2_ds, fin4_h3_b_cond,
      by norm_num, hP1, hmsg, ?_⟩
    have hperm : List.Perm (((⊤ : SimpleGraph (Fin 4)).neighborFinset 0).toList.map fun j ↦
        ‖msg j‖) [10, 1, 0] := by
      have hto : List.Perm ((⊤ : SimpleGraph (Fin 4)).neighborFinset 0).toList [1, 2, 3] :=
        (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)).mpr fun y ↦ by
          rw [hN0]; simp [Finset.mem_toList]
      have hm := hto.map (fun j ↦ ‖msg j‖)
      have h1 : ‖msg 1‖ = 10 := by simp [msg, norm_vec1]
      have h2 : ‖msg 2‖ = 0 := by simp [msg]
      have h3 : ‖msg 3‖ = 1 := by simp [msg, norm_vec1]
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, h1, h2, h3] at hm
      exact hm.trans (List.Perm.cons 10 (List.Perm.swap 1 0 []))
    have hC : arcThreshold ((⊤ : SimpleGraph (Fin 4)).neighborFinset 0) 1 msg = 1 :=
      arcThreshold_eq_of_perm _ 1 msg [10, 1, 0] (by simp) hperm
    have hE0 : E2 i0 i0 = 2 / 10 ∧ E2 i0 i1 = 7 / 10 ∧ E2 i0 i2 = 1 / 10 := by
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [E2]; rw [benignAdjMatrix_diag, show i0.1 = 0 from rfl, hd0,
          Finset.sum_singleton]; simp [arc4Etilde]; norm_num
      · dsimp only [E2]; rw [benignAdjMatrix_offDiag _ _ _ (show i0 ≠ i1 by decide)]
        simp [SimpleGraph.top_adj, i0, i1, arc4Etilde]
      · dsimp only [E2]; rw [benignAdjMatrix_offDiag _ _ _ (show i0 ≠ i2 by decide)]
        simp [SimpleGraph.top_adj, i0, i2, arc4Etilde]
    have hScGt : (benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0).filter (fun j ↦ 1 < ‖lam j‖) =
        {i0, i1} := by
      ext x; rw [Finset.mem_filter, hS]
      rcases hmem x with hx | hx | hx <;>
        simp [i0, i1, i2, lam, hx, norm_vec1, Subtype.ext_iff]
    have hScGe : (benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0).filter (fun j ↦ 1 ≤ ‖lam j‖) =
        {i0, i1} := by
      ext x; rw [Finset.mem_filter, hS]
      rcases hmem x with hx | hx | hx <;>
        simp [i0, i1, i2, lam, hx, norm_vec1, Subtype.ext_iff]
    have hy : arcClipVec (⊤ : SimpleGraph (Fin 4)) 1 i0 lam msg i0 = vec1 10 ∧
        arcClipVec (⊤ : SimpleGraph (Fin 4)) 1 i0 lam msg i1 = vec1 1 ∧
        arcClipVec (⊤ : SimpleGraph (Fin 4)) 1 i0 lam msg i2 = 0 := by
      refine ⟨by simp [arcClipVec_apply, lam, i0], ?_, ?_⟩
      · rw [arcClipVec_apply]
        simp only [show i1 ≠ i0 by decide, ↓reduceIte, arcClip_apply, i0, hC]
        have hmsg1 : msg i1.1 = vec1 10 := by simp [msg, i1]
        rw [hmsg1, clipVec_eq_smul zero_le_one (by norm_num [norm_vec1] : (1 : ℝ) < ‖vec1 10‖),
          norm_vec1, show |(10 : ℝ)| = 10 by norm_num, vec1_smul]
        congr 1; norm_num
      · rw [arcClipVec_apply]
        simp only [show i2 ≠ i0 by decide, ↓reduceIte, arcClip_apply, i0, hC]
        have hmsg2 : msg i2.1 = 0 := by simp [msg, i2]
        rw [hmsg2, clipVec_zero]
    have hlamBar : ∑ j ∈ benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0,
        E2 i0 j • lam j = vec1 9 := by
      rw [hS, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hE0.1, hE0.2.1, hE0.2.2]
      have h02 : (0 : Fin 4) ≠ 2 := by decide
      have h12 : (1 : Fin 4) ≠ 2 := by decide
      simp only [lam, i0, i1, i2, h02, h12, ↓reduceIte, smul_zero, add_zero]
      rw [vec1_smul, vec1_smul, vec1_add]; congr 1; norm_num
    have hyBar : ∑ j ∈ benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0,
        E2 i0 j • arcClipVec (⊤ : SimpleGraph (Fin 4)) 1 i0 lam msg j = vec1 (27 / 10) := by
      rw [hS, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hE0.1, hE0.2.1, hE0.2.2,
        hy.1, hy.2.1, hy.2.2]
      simp only [smul_zero, add_zero]; rw [vec1_smul, vec1_smul, vec1_add]; congr 1; norm_num
    have hSc_w : ∑ j ∈ (benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0).filter
        (fun j ↦ 1 < ‖lam j‖), E2 i0 j = 9 / 10 := by
      rw [hScGt, Finset.sum_pair (by decide), hE0.1, hE0.2.1]; norm_num
    have hvar_y : ∑ j ∈ benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0,
        E2 i0 j * ‖arcClipVec (⊤ : SimpleGraph (Fin 4)) 1 i0 lam msg j - vec1 (27 / 10)‖ ^ 2 =
          1341 / 100 := by
      rw [hS, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hE0.1, hE0.2.1, hE0.2.2,
        hy.1, hy.2.1, hy.2.2]
      simp only [zero_sub, norm_neg, norm_vec1_sq, vec1_sub]; norm_num
    have hvar_lam : ∑ j ∈ benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0,
        E2 i0 j * ‖lam j - vec1 9‖ ^ 2 = 9 := by
      rw [hS, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hE0.1, hE0.2.1, hE0.2.2]
      have h02 : (0 : Fin 4) ≠ 2 := by decide
      have h12 : (1 : Fin 4) ≠ 2 := by decide
      simp only [lam, i0, i1, i2, h02, h12, eq_self, ↓reduceIte, zero_sub, norm_neg, norm_vec1_sq]
      rw [vec1_sub, norm_vec1_sq]; norm_num
    have hSc_diff : ∑ j ∈ (benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0).filter
        (fun j ↦ 1 < ‖lam j‖), E2 i0 j * (‖lam j‖ - ‖vec1 9‖) ^ 2 = 9 / 10 := by
      rw [hScGt, Finset.sum_pair (by decide), hE0.1, hE0.2.1]
      simp [lam, i0, i1, norm_vec1]; norm_num
    have hagg_out : aggReflect4 H E2 i0 (lam i0)
        (arcClip ((⊤ : SimpleGraph (Fin 4)).neighborFinset i0.1) 1 msg) = vec1 (-19 / 20) := by
      have hyBar_univ : ∑ j : ↥H, E2 i0 j • (if j = i0 then lam i0 else
          arcClip ((⊤ : SimpleGraph (Fin 4)).neighborFinset i0.1) 1 msg j.1) =
          vec1 (27 / 10) := by
        rw [← hyBar, hS, huniv]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [arcClipVec_apply]
      dsimp only [aggReflect4]
      rw [hyBar_univ, show lam i0 = vec1 10 by simp [lam, i0], vec1_sub, vec1_smul, vec1_sub]
      congr 1; norm_num
    dsimp only
    rw [show arcThreshold ((⊤ : SimpleGraph (Fin 4)).neighborFinset i0.1) 1 msg = 1 from hC,
      show (benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0).filter (fun j ↦ 1 ≤ ‖lam j‖) =
        (benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0).filter (fun j ↦ 1 < ‖lam j‖) from
          hScGe.trans hScGt.symm,
      hlamBar, hyBar, hSc_w, hvar_y, hvar_lam, hSc_diff, hagg_out, norm_vec1, vec1_sub,
      norm_vec1_sq]
    norm_num

/-- Disproof of `lemma-Variance-reduction` Case 2 (`\eqref{eq-Variance-reduction-case2}`),
`lemma-Bias-clipping` (`\eqref{eq-Bias-clipping}`, `\eqref{BC-2-case2-2}`), and
`lemma-AGG-ARC-definition1` Case 2 (`\eqref{definition1-AGG-ARC-5}`, `main.tex:1675-1844`) under
repaired `arcClippedSet` (`S_i^c \ {i}`, excluding `i`) on `K₄` with symmetric doubly stochastic
`Etilde` and `E` and valid `ARC` bounds (`b_k = |N_k \ H|` and `2 b_k < |N_k|`): agent `0` does
not clip its own `λ₀`, so `‖\bar{y}₀‖ = 2 > 0 = C₀` and all three Case 2 bounds fail
(`16 > -16` and `49 > 21`). -/
theorem erratum_arc_case2_false :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (H : Finset (Fin 4))
      (Etilde : Matrix (Fin 4) (Fin 4) ℝ) (E : Matrix ↥H ↥H ℝ) (b : ↥H → ℕ)
      (agg : ↥H → EuclideanSpace ℝ (Fin 1) → (Fin 4 → EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1))
      (i : ↥H) (lam : ↥H → EuclideanSpace ℝ (Fin 1))
      (msg : Fin 4 → EuclideanSpace ℝ (Fin 1)),
      G.Connected ∧ (G.induce (H : Set (Fin 4))).Connected ∧
      Etilde ∈ doublyStochastic ℝ (Fin 4) ∧
      (∀ u v, 0 < Etilde u v ↔ G.Adj u v ∨ u = v) ∧
      E = benignAdjMatrix G H Etilde ∧ E ∈ doublyStochastic ℝ ↥H ∧
      (∀ k : ↥H, b k = ((G.neighborFinset k.1).filter (· ∉ H)).card ∧
        2 * b k < (G.neighborFinset k.1).card) ∧
      PropertyOne G H agg 0 E ∧ PropertyTwo G H agg ∧
      (∀ j : ↥H, msg j.1 = lam j) ∧
      let C := arcThreshold (G.neighborFinset i.1) (b i) msg
      let S := benignClosedNbrs G H i
      let Sc := arcClippedSet G H i C lam
      let y := arcClipVec G (b i) i lam msg
      let lamBar := ∑ j ∈ S, E i j • lam j
      let yBar := ∑ j ∈ S, E i j • y j
      C < ‖lamBar‖ ∧ ∑ j ∈ Sc, E i j < 1 ∧
      ¬ (∑ j ∈ S, E i j * ‖y j - yBar‖ ^ 2 ≤
          ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2 -
          (1 - ∑ j ∈ Sc, E i j) * (‖lamBar‖ - C) ^ 2 -
          ∑ j ∈ Sc, E i j * (‖lam j‖ - ‖lamBar‖) ^ 2) ∧
      ¬ (‖lamBar - yBar‖ ^ 2 ≤
          ((∑ j ∈ Sc, E i j) / (1 - ∑ j ∈ Sc, E i j)) *
            ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2) ∧
      ¬ (‖agg i (lam i) (arcClip (G.neighborFinset i.1) (b i) msg) - lamBar‖ ^ 2 ≤
          (0 + (∑ j ∈ Sc, E i j) / (1 - ∑ j ∈ Sc, E i j)) *
            ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2) := by
  let H : Finset (Fin 4) := {0, 1, 2}
  let i0 : ↥H := ⟨0, by simp [H]⟩
  let i1 : ↥H := ⟨1, by simp [H]⟩
  let i2 : ↥H := ⟨2, by simp [H]⟩
  have hH_ne : H.Nonempty := ⟨0, by simp [H]⟩
  have hmem : ∀ x : ↥H, x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := fin4_h3_mem_cases
  have huniv : (Finset.univ : Finset ↥H) = {i0, i1, i2} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff]
    exact hmem x
  let E := benignAdjMatrix (⊤ : SimpleGraph (Fin 4)) H arc4Etilde
  have hE_ds : E ∈ doublyStochastic ℝ ↥H :=
    benignAdjMatrix_top_fin4_ds arc4Etilde_doublyStochastic arc4Etilde_pos_iff
      (fun u v ↦ by fin_cases u <;> fin_cases v <;> rfl)
  have hE_row := (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hE_ds).1
  have hagg := weightedAgg_propertyOne_two (d := 1) (⊤ : SimpleGraph (Fin 4)) H E
    (fun a b hb ↦ benignAdjMatrix_pos_of_mem (⊤ : SimpleGraph (Fin 4)) H
      (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
        arc4Etilde_doublyStochastic).1 arc4Etilde_pos_iff hb)
    (fun a b hb ↦ benignAdjMatrix_zero_of_notMem _ _ _ hb)
    (fun a ↦ (Matrix.mem_rowStochastic_iff_sum.mp hE_row).2 a)
  let lam : ↥H → EuclideanSpace ℝ (Fin 1) := fun j ↦ if j.1 = 2 then 0 else vec1 10
  let msg : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun j ↦ if j = 2 ∨ j = 3 then 0 else vec1 10
  have hmsg : ∀ j : ↥H, msg j.1 = lam j := fun j ↦ by
    rcases hmem j with h | h | h <;> simp [msg, lam, h]
  refine ⟨⊤, inferInstance, H, arc4Etilde, E, fun _ ↦ 1, _, i0, lam, msg,
    top_fin_connected 4, top_fin_induce_connected H hH_ne, arc4Etilde_doublyStochastic,
    arc4Etilde_pos_iff, rfl, hE_ds, fin4_h3_b_cond, hagg.1, hagg.2, hmsg, ?_⟩
  have hN0 : (⊤ : SimpleGraph (Fin 4)).neighborFinset 0 = {1, 2, 3} := by decide
  have hperm : List.Perm (((⊤ : SimpleGraph (Fin 4)).neighborFinset 0).toList.map fun j ↦ ‖msg j‖)
      [10, 0, 0] := by
    have hto : List.Perm ((⊤ : SimpleGraph (Fin 4)).neighborFinset 0).toList [1, 2, 3] :=
      (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)).mpr fun y ↦ by
        rw [hN0]; simp [Finset.mem_toList]
    simpa [msg, norm_vec1] using hto.map (fun j ↦ ‖msg j‖)
  have hC : arcThreshold ((⊤ : SimpleGraph (Fin 4)).neighborFinset 0) 1 msg = 0 :=
    arcThreshold_eq_of_perm _ 1 msg [10, 0, 0] (by simp) hperm
  have hS : benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0 = {i0, i1, i2} := by
    rw [← huniv]; ext x; simp only [mem_benignClosedNbrs, Finset.mem_univ, iff_true]
    exact (eq_or_ne x i0).elim .inr fun hne ↦ .inl (Subtype.coe_ne_coe.mpr hne.symm)
  have hSc : arcClippedSet (⊤ : SimpleGraph (Fin 4)) H i0 0 lam = {i1} := by
    ext x; rw [mem_arcClippedSet]
    rcases hmem x with hx | hx | hx <;> simp [i0, i1, lam, hx, norm_vec1, Subtype.ext_iff]
  have hE0 : E i0 i0 = 2 / 10 ∧ E i0 i1 = 7 / 10 ∧ E i0 i2 = 1 / 10 := by
    have hd : ((⊤ : SimpleGraph (Fin 4)).neighborFinset 0).filter (· ∉ H) = {3} := by decide
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [E]
      rw [benignAdjMatrix_diag, show i0.1 = 0 from rfl, hd, Finset.sum_singleton]
      simp [arc4Etilde]; norm_num
    · dsimp only [E]
      rw [benignAdjMatrix_offDiag (⊤ : SimpleGraph (Fin 4)) H arc4Etilde (show i0 ≠ i1 by decide)]
      simp [SimpleGraph.top_adj, i0, i1, arc4Etilde]
    · dsimp only [E]
      rw [benignAdjMatrix_offDiag (⊤ : SimpleGraph (Fin 4)) H arc4Etilde (show i0 ≠ i2 by decide)]
      simp [SimpleGraph.top_adj, i0, i2, arc4Etilde]
  have hy : arcClipVec (⊤ : SimpleGraph (Fin 4)) 1 i0 lam msg i0 = vec1 10 ∧
      arcClipVec (⊤ : SimpleGraph (Fin 4)) 1 i0 lam msg i1 = 0 ∧
      arcClipVec (⊤ : SimpleGraph (Fin 4)) 1 i0 lam msg i2 = 0 := by
    refine ⟨by simp [arcClipVec_apply, lam, i0], ?_, ?_⟩
    · rw [arcClipVec_apply]
      simp only [show i1 ≠ i0 by decide, ↓reduceIte, arcClip_apply, i0, hC, clipVec_zero_radius]
    · rw [arcClipVec_apply]
      simp only [show i2 ≠ i0 by decide, ↓reduceIte, arcClip_apply, i0, hC, clipVec_zero_radius]
  have hlamBar :
      ∑ j ∈ benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0, E i0 j • lam j = vec1 9 := by
    rw [hS, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hE0.1, hE0.2.1, hE0.2.2]
    have h02 : (0 : Fin 4) ≠ 2 := by decide
    have h12 : (1 : Fin 4) ≠ 2 := by decide
    simp only [lam, i0, i1, i2, h02, h12, ↓reduceIte, smul_zero, add_zero]
    rw [vec1_smul, vec1_smul, vec1_add]; congr 1; norm_num
  have hyBar : ∑ j ∈ benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0,
      E i0 j • arcClipVec (⊤ : SimpleGraph (Fin 4)) 1 i0 lam msg j = vec1 2 := by
    rw [hS, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hE0.1, hE0.2.1, hE0.2.2,
      hy.1, hy.2.1, hy.2.2]
    simp only [smul_zero, add_zero]; rw [vec1_smul]; congr 1; norm_num
  have hSc_sum : ∑ j ∈ arcClippedSet (⊤ : SimpleGraph (Fin 4)) H i0 0 lam, E i0 j = 7 / 10 := by
    rw [hSc, Finset.sum_singleton, hE0.2.1]
  have hvar_y : ∑ j ∈ benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0,
      E i0 j * ‖arcClipVec (⊤ : SimpleGraph (Fin 4)) 1 i0 lam msg j - vec1 2‖ ^ 2 = 16 := by
    rw [hS, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hE0.1, hE0.2.1, hE0.2.2,
      hy.1, hy.2.1, hy.2.2]
    simp only [zero_sub, norm_neg, norm_vec1_sq]; rw [vec1_sub, norm_vec1_sq]; norm_num
  have hvar_lam : ∑ j ∈ benignClosedNbrs (⊤ : SimpleGraph (Fin 4)) H i0,
      E i0 j * ‖lam j - vec1 9‖ ^ 2 = 9 := by
    rw [hS, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hE0.1, hE0.2.1, hE0.2.2]
    have h02 : (0 : Fin 4) ≠ 2 := by decide
    have h12 : (1 : Fin 4) ≠ 2 := by decide
    simp only [lam, i0, i1, i2, h02, h12, eq_self, ↓reduceIte, zero_sub, norm_neg, norm_vec1_sq]
    rw [vec1_sub, norm_vec1_sq]; norm_num
  have hSc_diff : ∑ j ∈ arcClippedSet (⊤ : SimpleGraph (Fin 4)) H i0 0 lam,
      E i0 j * (‖lam j‖ - ‖vec1 9‖) ^ 2 = 7 / 10 := by
    rw [hSc, Finset.sum_singleton, hE0.2.1]
    simp [lam, i1, norm_vec1]; norm_num
  have hagg_out : (∑ j : ↥H, E i0 j • (if j = i0 then lam i0 else
      arcClip ((⊤ : SimpleGraph (Fin 4)).neighborFinset i0.1) 1 msg j.1)) = vec1 2 := by
    rw [← hyBar, hS, huniv]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [arcClipVec_apply]
  dsimp only
  rw [show arcThreshold ((⊤ : SimpleGraph (Fin 4)).neighborFinset i0.1) 1 msg = 0 from hC,
    hlamBar, hyBar, hSc_sum, hvar_y, hvar_lam, hSc_diff, hagg_out, norm_vec1, vec1_sub,
    norm_vec1_sq, vec1_sub, norm_vec1_sq]
  norm_num

end Erratum3

/-! ### 2. Erratum 4: `Definition1-SCC` and `Definition1-IOS` (`main.tex:1501-1562`) -/

section Erratum4

private noncomputable def asym4Etilde : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1 / 2, 1 / 4, 1 / 6, 1 / 12], ![1 / 12, 1 / 2, 1 / 4, 1 / 6],
    ![1 / 6, 1 / 12, 1 / 2, 1 / 4], ![1 / 4, 1 / 6, 1 / 12, 1 / 2]]

private lemma asym4Etilde_ds : asym4Etilde ∈ doublyStochastic ℝ (Fin 4) :=
  mat_doublyStochastic_fin4
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [asym4Etilde])
    (fun i ↦ by fin_cases i <;> simp [asym4Etilde, Fin.sum_univ_four] <;> norm_num)
    (fun j ↦ by fin_cases j <;> simp [asym4Etilde, Fin.sum_univ_four] <;> norm_num)

private lemma asym4Etilde_pos_iff (u v : Fin 4) :
    0 < asym4Etilde u v ↔ (⊤ : SimpleGraph (Fin 4)).Adj u v ∨ u = v :=
  ⟨fun _ ↦ (eq_or_ne u v).elim .inr .inl,
    fun _ ↦ by fin_cases u <;> fin_cases v <;> norm_num [asym4Etilde]⟩

private lemma asym4Etilde_offDiag_le (u v : Fin 4) (h : u ≠ v) :
    asym4Etilde u v ≤ 1 / 4 := by
  fin_cases u <;> fin_cases v <;> simp_all [asym4Etilde] <;> norm_num

private noncomputable def scc5Etilde : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![490 / 1000, 490 / 1000, 9 / 1000, 9 / 1000, 2 / 1000],
    ![490 / 1000, 490 / 1000, 9 / 1000, 9 / 1000, 2 / 1000],
    ![9 / 1000, 9 / 1000, 490 / 1000, 490 / 1000, 2 / 1000],
    ![9 / 1000, 9 / 1000, 490 / 1000, 490 / 1000, 2 / 1000],
    ![2 / 1000, 2 / 1000, 2 / 1000, 2 / 1000, 992 / 1000]]

private lemma scc5Etilde_ds : scc5Etilde ∈ doublyStochastic ℝ (Fin 5) :=
  mat_doublyStochastic_fin5_symm
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [scc5Etilde])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun i ↦ by fin_cases i <;> simp [scc5Etilde, Fin.sum_univ_five] <;> norm_num)

private lemma scc5Etilde_pos_iff (u v : Fin 5) :
    0 < scc5Etilde u v ↔ (⊤ : SimpleGraph (Fin 5)).Adj u v ∨ u = v :=
  ⟨fun _ ↦ (eq_or_ne u v).elim .inr .inl,
    fun _ ↦ by fin_cases u <;> fin_cases v <;> norm_num [scc5Etilde]⟩

private noncomputable def ios5Etilde : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ if i = j then 50001 / 100000 else 49999 / 400000

private lemma ios5Etilde_ds : ios5Etilde ∈ doublyStochastic ℝ (Fin 5) := by
  rw [mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic,
    Matrix.mem_rowStochastic_iff_sum, Matrix.mem_colStochastic_iff_sum]
  refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_⟩, ⟨fun i j ↦ ?_, fun j ↦ ?_⟩⟩
  · by_cases h : i = j <;> simp only [ios5Etilde, Matrix.of_apply, h, ↓reduceIte] <;> norm_num
  · fin_cases i <;> simp [ios5Etilde, Fin.sum_univ_five] <;> norm_num
  · by_cases h : i = j <;> simp only [ios5Etilde, Matrix.of_apply, h, ↓reduceIte] <;> norm_num
  · fin_cases j <;> simp [ios5Etilde, Fin.sum_univ_five] <;> norm_num

/-- Disproof of `\label{Definition1-SCC}` (`main.tex:1501-1514`) and `\label{Definition1-IOS}`
(`main.tex:1547-1562`) on all three flaws:
1. Asymmetric doubly stochastic positive `Etilde` on `K₄` (`H = {0, 1, 2}`, `b = 1`) satisfies
   `2 b_k < |N_k|` and `W_k = 1 / 4 < 1 / 3` for all `k ∈ H`, yet produces non-doubly-stochastic
   `E` (column `0` sum `5 / 6 ≠ 1`).
2. `SCC(ARC)` on symmetric `K₅` (`H = {0, 1, 2, 3}`, `b = 1`) in Case 2 exceeds the literal
   `max_{k ∈ H} rhoClaim(k)` contraction constant across every benign `k ∈ H`
   (`2420.64 > 2.7546 * 176.76`, with `1 - b_k max_{S_k} ẽ_{kj} = 51 / 100 > 0` for all `k`).
3. `IOS(ARC)` on `K₅` with `bᵢ = 2`, `ẽᵢᵢ = 50001 / 100000`, and `ẽᵢⱼ = 49999 / 400000` (`i ≠ j`)
   has `Wᵢ = 49999 / 200000 < 1 / 3` yet `1 - bᵢ max_{Sᵢ} ẽᵢⱼ = -1 / 50000 < 0` and literal
   claimed contraction bound `< 0`. -/
theorem erratum_scc_ios_arc :
    (∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (H : Finset (Fin 4))
        (Etilde : Matrix (Fin 4) (Fin 4) ℝ) (b : ↥H → ℕ),
        G.Connected ∧ (G.induce (H : Set (Fin 4))).Connected ∧
        Etilde ∈ doublyStochastic ℝ (Fin 4) ∧
        (∀ u v, 0 < Etilde u v ↔ G.Adj u v ∨ u = v) ∧
        (∀ k : ↥H, b k = ((G.neighborFinset k.1).filter (· ∉ H)).card ∧
          2 * b k < (G.neighborFinset k.1).card ∧
          iosMaxByzWeight G Etilde b k < 1 / 3) ∧
        benignAdjMatrix G H Etilde ∉ doublyStochastic ℝ ↥H) ∧
    (∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (H : Finset (Fin 5))
        (Etilde : Matrix (Fin 5) (Fin 5) ℝ) (τ : ↥H → ℝ) (b : ↥H → ℕ) (i : ↥H)
        (lam : ↥H → EuclideanSpace ℝ (Fin 1)) (msg : Fin 5 → EuclideanSpace ℝ (Fin 1)),
        G.Connected ∧ (G.induce (H : Set (Fin 5))).Connected ∧
        Etilde ∈ doublyStochastic ℝ (Fin 5) ∧
        (∀ u v, 0 < Etilde u v ↔ G.Adj u v ∨ u = v) ∧
        (∀ k : ↥H, ((G.neighborFinset k.1).filter (· ∉ H)).Nonempty ∧
          b k = ((G.neighborFinset k.1).filter (· ∉ H)).card ∧
          2 * b k < (G.neighborFinset k.1).card) ∧
        (∀ j : ↥H, msg j.1 = lam j) ∧
        (∀ k : ↥H, let yk := arcClipVec G (b k) k lam msg
          τ k = sccIdealThreshold G H Etilde k yk) ∧
        ∀ k : ↥H,
          (let E := benignAdjMatrix G H Etilde
           let sB := ∑ j ∈ G.neighborFinset k.1 with j ∉ H, Etilde k.1 j
           let emin := benignMinWeight G H Etilde k
           let nbrMax := benignNbrMaxWeight G H Etilde k
           let rhoClaim := 8 * sB * (1 + emin) / emin +
             (b k : ℝ) * max (Etilde k.1 k.1) nbrMax /
               (1 - (b k : ℝ) * max (Etilde k.1 k.1) nbrMax)
           let lamBar := ∑ j : ↥H, E i j • lam j
           0 < 1 - (b k : ℝ) * max (Etilde k.1 k.1) nbrMax ∧
           ¬ (‖sccArcAggregate G H Etilde τ b i (lam i) msg - lamBar‖ ^ 2 ≤
               rhoClaim * ∑ j : ↥H, E i j * ‖lam j - lamBar‖ ^ 2))) ∧
    (∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (H : Finset (Fin 5))
        (Etilde : Matrix (Fin 5) (Fin 5) ℝ) (b : ↥H → ℕ) (i : ↥H),
        G.Connected ∧ (G.induce (H : Set (Fin 5))).Connected ∧
        Etilde ∈ doublyStochastic ℝ (Fin 5) ∧
        (∀ u v, 0 < Etilde u v ↔ G.Adj u v ∨ u = v) ∧
        (∀ k : ↥H, b k = ((G.neighborFinset k.1).filter (· ∉ H)).card) ∧
        iosMaxByzWeight G Etilde b i < 1 / 3 ∧
        2 * b i ≤ (G.neighborFinset i.1).card ∧
        (let W := iosMaxByzWeight G Etilde b i
         let emin := benignMinWeight G H Etilde i
         let smax := (benignClosedNbrs G H i).sup' ⟨i, self_mem_benignClosedNbrs G H i⟩
           fun j ↦ Etilde i.1 j.1
         1 - (b i : ℝ) * smax < 0 ∧
         (15 * W) ^ 2 / (emin ^ 2 * (1 - 3 * W) ^ 2) +
           ((b i : ℝ) * smax) / (1 - (b i : ℝ) * smax) < 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · let H4 : Finset (Fin 4) := {0, 1, 2}
    let i0 : ↥H4 := ⟨0, by simp [H4]⟩
    let i1 : ↥H4 := ⟨1, by simp [H4]⟩
    let i2 : ↥H4 := ⟨2, by simp [H4]⟩
    have hmem4 : ∀ x : ↥H4, x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := fin4_h3_mem_cases
    have huniv4 : (Finset.univ : Finset ↥H4) = {i0, i1, i2} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
        Subtype.ext_iff]
      exact hmem4 x
    have hk_cond : ∀ k : ↥H4,
        1 = (((⊤ : SimpleGraph (Fin 4)).neighborFinset k.1).filter (· ∉ H4)).card ∧
          2 * 1 < ((⊤ : SimpleGraph (Fin 4)).neighborFinset k.1).card ∧
          iosMaxByzWeight (⊤ : SimpleGraph (Fin 4)) asym4Etilde (fun _ ↦ 1) k < 1 / 3 := by
      intro k
      have hb := fin4_h3_b_cond k
      refine ⟨hb.1, hb.2, ?_⟩
      rw [iosMaxByzWeight_def]
      refine (fold_max_zero_le_local _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4) fun S hS ↦ ?_).trans_lt
        (by norm_num)
      rw [Finset.mem_powersetCard] at hS
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS.2
      rw [Finset.sum_singleton]
      have hadj : (⊤ : SimpleGraph (Fin 4)).Adj k.1 j :=
        ((⊤ : SimpleGraph (Fin 4)).mem_neighborFinset _ _).mp
          (hS.1 (Finset.mem_singleton_self j))
      exact asym4Etilde_offDiag_le k.1 j hadj
    refine ⟨⊤, inferInstance, H4, asym4Etilde, fun _ ↦ 1, top_fin_connected 4,
      top_fin_induce_connected H4 ⟨0, by simp [H4]⟩, asym4Etilde_ds, asym4Etilde_pos_iff,
      hk_cond, fun hds ↦ ?_⟩
    have hcol := (Matrix.mem_colStochastic_iff_sum.mp
      (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hds).2).2 i0
    have hd0 : ((⊤ : SimpleGraph (Fin 4)).neighborFinset 0).filter (· ∉ H4) = {3} := by decide
    rw [huniv4, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      benignAdjMatrix_diag,
      benignAdjMatrix_offDiag (⊤ : SimpleGraph (Fin 4)) H4 asym4Etilde (show i1 ≠ i0 by decide),
      benignAdjMatrix_offDiag (⊤ : SimpleGraph (Fin 4)) H4 asym4Etilde (show i2 ≠ i0 by decide),
      show i0.1 = 0 from rfl, hd0, Finset.sum_singleton] at hcol
    simp [SimpleGraph.top_adj, i1, i2, asym4Etilde] at hcol; norm_num at hcol
  · let H5 : Finset (Fin 5) := {0, 1, 2, 3}
    let i0 : ↥H5 := ⟨0, by simp [H5]⟩
    let i1 : ↥H5 := ⟨1, by simp [H5]⟩
    let i2 : ↥H5 := ⟨2, by simp [H5]⟩
    let i3 : ↥H5 := ⟨3, by simp [H5]⟩
    have hmem5 : ∀ x : ↥H5, x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 := fun x ↦ by
      have hx := x.2; simp only [H5, Finset.mem_insert, Finset.mem_singleton] at hx; exact hx
    have hH5 : (Finset.univ : Finset ↥H5) = {i0, i1, i2, i3} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
        Subtype.ext_iff]
      exact hmem5 x
    let lam : ↥H5 → EuclideanSpace ℝ (Fin 1) :=
      fun j ↦ if j.1 = 0 ∨ j.1 = 1 then vec1 100 else 0
    let msg : Fin 5 → EuclideanSpace ℝ (Fin 1) :=
      fun j ↦ if j = 0 ∨ j = 1 then vec1 100 else 0
    let b : ↥H5 → ℕ := fun _ ↦ 1
    let τ : ↥H5 → ℝ := fun k ↦
      sccIdealThreshold (⊤ : SimpleGraph (Fin 5)) H5 scc5Etilde k
        (arcClipVec (⊤ : SimpleGraph (Fin 5)) (b k) k lam msg)
    have hk_byz : ∀ k : ↥H5,
        (((⊤ : SimpleGraph (Fin 5)).neighborFinset k.1).filter (· ∉ H5)).Nonempty ∧
          b k = (((⊤ : SimpleGraph (Fin 5)).neighborFinset k.1).filter (· ∉ H5)).card ∧
          2 * b k < ((⊤ : SimpleGraph (Fin 5)).neighborFinset k.1).card := fun k ↦ by
      rcases hmem5 k with h | h | h | h <;> rw [h] <;> decide
    refine ⟨⊤, inferInstance, H5, scc5Etilde, τ, b, i0, lam, msg, top_fin_connected 5,
      top_fin_induce_connected H5 ⟨0, by simp [H5]⟩, scc5Etilde_ds, scc5Etilde_pos_iff,
      hk_byz, fun j ↦ by rcases hmem5 j with h | h | h | h <;> simp [msg, lam, h],
      fun _ ↦ rfl, ?_⟩
    let y := arcClipVec (⊤ : SimpleGraph (Fin 5)) 1 i0 lam msg
    have hN0 : (⊤ : SimpleGraph (Fin 5)).neighborFinset 0 = {1, 2, 3, 4} := by decide
    have hperm : List.Perm (((⊤ : SimpleGraph (Fin 5)).neighborFinset 0).toList.map fun j ↦
        ‖msg j‖) [100, 0, 0, 0] := by
      have hto : List.Perm ((⊤ : SimpleGraph (Fin 5)).neighborFinset 0).toList [1, 2, 3, 4] :=
        (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)).mpr fun y ↦ by
          rw [hN0]; simp [Finset.mem_toList]
      simpa [msg, norm_vec1] using hto.map (fun j ↦ ‖msg j‖)
    have hC0 : arcThreshold ((⊤ : SimpleGraph (Fin 5)).neighborFinset 0) 1 msg = 0 :=
      arcThreshold_eq_of_perm _ 1 msg [100, 0, 0, 0] (by simp) hperm
    have hclip_j : ∀ j ∈ (⊤ : SimpleGraph (Fin 5)).neighborFinset 0,
        arcClip ((⊤ : SimpleGraph (Fin 5)).neighborFinset 0) 1 msg j = 0 := fun j _ ↦ by
      rw [arcClip_apply, hC0, clipVec_zero_radius]
    have hy_vals : y i0 = vec1 100 ∧ y i1 = 0 ∧ y i2 = 0 ∧ y i3 = 0 := by
      refine ⟨by simp [y, lam, i0], ?_, ?_, ?_⟩
      · dsimp only [y]; rw [arcClipVec_apply]
        simp only [show i1 ≠ i0 by decide, ↓reduceIte]
        exact hclip_j i1.1 (by rw [hN0]; decide)
      · dsimp only [y]; rw [arcClipVec_apply]
        simp only [show i2 ≠ i0 by decide, ↓reduceIte]
        exact hclip_j i2.1 (by rw [hN0]; decide)
      · dsimp only [y]; rw [arcClipVec_apply]
        simp only [show i3 ≠ i0 by decide, ↓reduceIte]
        exact hclip_j i3.1 (by rw [hN0]; decide)
    have hS0 : benignClosedNbrs (⊤ : SimpleGraph (Fin 5)) H5 i0 = {i0, i1, i2, i3} := by
      rw [← hH5]; ext x; simp only [mem_benignClosedNbrs, Finset.mem_univ, iff_true]
      exact (eq_or_ne x i0).elim .inr fun h ↦ .inl (Subtype.coe_ne_coe.mpr h.symm)
    have hB0 : ((⊤ : SimpleGraph (Fin 5)).neighborFinset 0).filter (· ∉ H5) = {4} := by decide
    have hτ_gt : (100 : ℝ) ≤ τ i0 := by
      change (100 : ℝ) ≤ sccIdealThreshold (⊤ : SimpleGraph (Fin 5)) H5 scc5Etilde i0 y
      rw [sccIdealThreshold_def]
      refine Real.le_sqrt_of_sq_le ?_
      rw [hB0, Finset.sum_singleton, hS0, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        hy_vals.1, hy_vals.2.1, hy_vals.2.2.1, hy_vals.2.2.2]
      simp [scc5Etilde, i0, i1, i2, i3, norm_vec1_sq]; norm_num
    have hout : sccArcAggregate (⊤ : SimpleGraph (Fin 5)) H5 scc5Etilde τ b i0 (lam i0) msg =
        vec1 49 := by
      rw [sccArcAggregate_def, sccAggregate_def, show lam i0 = vec1 100 by simp [lam, i0]]
      have hsum : ∑ j ∈ (⊤ : SimpleGraph (Fin 5)).neighborFinset 0,
          scc5Etilde 0 j • (vec1 100 + clipVec (τ i0) (arcClip _ (b i0) msg j - vec1 100)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hclip_j j hj, zero_sub, clipVec_eq_self (by simpa [norm_vec1] using hτ_gt),
            add_neg_cancel, smul_zero]
      rw [hsum, add_zero, vec1_smul]; norm_num [scc5Etilde, i0]
    have hlam0 : lam i0 = vec1 100 := by simp [lam, i0]
    have hlam1 : lam i1 = vec1 100 := by simp [lam, i1]
    have hlam2 : lam i2 = 0 := by simp [lam, i2]
    have hlam3 : lam i3 = 0 := by simp [lam, i3]
    have hlamBar : ∑ j : ↥H5, benignAdjMatrix (⊤ : SimpleGraph (Fin 5)) H5 scc5Etilde i0 j •
        lam j = vec1 (491 / 5) := by
      rw [hH5, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_pair (by decide), benignAdjMatrix_diag,
        benignAdjMatrix_offDiag (⊤ : SimpleGraph (Fin 5)) H5 scc5Etilde (show i0 ≠ i1 by decide),
        benignAdjMatrix_offDiag (⊤ : SimpleGraph (Fin 5)) H5 scc5Etilde (show i0 ≠ i2 by decide),
        benignAdjMatrix_offDiag (⊤ : SimpleGraph (Fin 5)) H5 scc5Etilde (show i0 ≠ i3 by decide),
        show i0.1 = 0 from rfl, hB0, Finset.sum_singleton]
      simp only [hlam0, hlam1, hlam2, hlam3, smul_zero, add_zero, i1, scc5Etilde, Matrix.of_apply]
      rw [vec1_smul, vec1_smul, vec1_add]; congr 1; norm_num
    have hvar : ∑ j : ↥H5, benignAdjMatrix (⊤ : SimpleGraph (Fin 5)) H5 scc5Etilde i0 j *
        ‖lam j - vec1 (491 / 5)‖ ^ 2 = 22095 / 125 := by
      rw [hH5, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_pair (by decide), benignAdjMatrix_diag,
        benignAdjMatrix_offDiag (⊤ : SimpleGraph (Fin 5)) H5 scc5Etilde (show i0 ≠ i1 by decide),
        benignAdjMatrix_offDiag (⊤ : SimpleGraph (Fin 5)) H5 scc5Etilde (show i0 ≠ i2 by decide),
        benignAdjMatrix_offDiag (⊤ : SimpleGraph (Fin 5)) H5 scc5Etilde (show i0 ≠ i3 by decide),
        show i0.1 = 0 from rfl, hB0, Finset.sum_singleton]
      simp only [hlam0, hlam1, hlam2, hlam3, zero_sub, norm_neg, norm_vec1_sq, i1, i2, i3,
        scc5Etilde, Matrix.of_apply]
      rw [vec1_sub, norm_vec1_sq]; norm_num
    intro k
    have hsBk : ∑ j ∈ (⊤ : SimpleGraph (Fin 5)).neighborFinset k.1 with j ∉ H5, scc5Etilde k.1 j =
        2 / 1000 := by
      have hBk : ((⊤ : SimpleGraph (Fin 5)).neighborFinset k.1).filter (· ∉ H5) = {4} := by
        rcases hmem5 k with hk | hk | hk | hk <;> rw [hk] <;> decide
      rw [hBk, Finset.sum_singleton]
      rcases hmem5 k with hk | hk | hk | hk <;> simp [scc5Etilde, hk]
    have hemink : benignMinWeight (⊤ : SimpleGraph (Fin 5)) H5 scc5Etilde k = 9 / 1000 := by
      rw [benignMinWeight_def]
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun j _ ↦ ?_)
      · rcases hmem5 k with hk | hk | hk | hk
        · exact (Finset.inf'_le (fun j : ↥H5 ↦ scc5Etilde k.1 j.1)
            ((mem_benignClosedNbrs _ H5 k i2).mpr
              (.inl (show (⊤ : SimpleGraph (Fin 5)).Adj k.1 i2.1 by rw [hk]; decide)))).trans_eq
            (by norm_num [scc5Etilde, hk, i2])
        · exact (Finset.inf'_le (fun j : ↥H5 ↦ scc5Etilde k.1 j.1)
            ((mem_benignClosedNbrs _ H5 k i2).mpr
              (.inl (show (⊤ : SimpleGraph (Fin 5)).Adj k.1 i2.1 by rw [hk]; decide)))).trans_eq
            (by norm_num [scc5Etilde, hk, i2])
        · exact (Finset.inf'_le (fun j : ↥H5 ↦ scc5Etilde k.1 j.1)
            ((mem_benignClosedNbrs _ H5 k i0).mpr
              (.inl (show (⊤ : SimpleGraph (Fin 5)).Adj k.1 i0.1 by rw [hk]; decide)))).trans_eq
            (by norm_num [scc5Etilde, hk, i0])
        · exact (Finset.inf'_le (fun j : ↥H5 ↦ scc5Etilde k.1 j.1)
            ((mem_benignClosedNbrs _ H5 k i0).mpr
              (.inl (show (⊤ : SimpleGraph (Fin 5)).Adj k.1 i0.1 by rw [hk]; decide)))).trans_eq
            (by norm_num [scc5Etilde, hk, i0])
      · rcases hmem5 k with hk | hk | hk | hk <;> rcases hmem5 j with hj | hj | hj | hj <;>
          simp [scc5Etilde, hk, hj] <;> norm_num
    have hnbrMaxk : benignNbrMaxWeight (⊤ : SimpleGraph (Fin 5)) H5 scc5Etilde k = 49 / 100 := by
      rw [benignNbrMaxWeight_def]
      refine le_antisymm
        (fold_max_zero_le_local _ _ (by norm_num : (0 : ℝ) ≤ 49 / 100) fun j hj ↦ ?_) ?_
      · have hjH : j ∈ H5 := (Finset.mem_filter.mp hj).2
        simp only [H5, Finset.mem_insert, Finset.mem_singleton] at hjH
        rcases hmem5 k with hk | hk | hk | hk <;> rcases hjH with hj' | hj' | hj' | hj' <;>
          simp [scc5Etilde, hk, hj'] <;> norm_num
      · rcases hmem5 k with hk | hk | hk | hk
        · have hmem1 : (1 : Fin 5) ∈ ((⊤ : SimpleGraph (Fin 5)).neighborFinset k.1).filter
              (· ∈ H5) := by rw [hk]; decide
          exact (by norm_num [scc5Etilde, hk] : (49 / 100 : ℝ) = scc5Etilde k.1 1) ▸
            le_fold_max_zero_local _ _ hmem1
        · have hmem0 : (0 : Fin 5) ∈ ((⊤ : SimpleGraph (Fin 5)).neighborFinset k.1).filter
              (· ∈ H5) := by rw [hk]; decide
          exact (by norm_num [scc5Etilde, hk] : (49 / 100 : ℝ) = scc5Etilde k.1 0) ▸
            le_fold_max_zero_local _ _ hmem0
        · have hmem3 : (3 : Fin 5) ∈ ((⊤ : SimpleGraph (Fin 5)).neighborFinset k.1).filter
              (· ∈ H5) := by rw [hk]; decide
          exact (by norm_num [scc5Etilde, hk] : (49 / 100 : ℝ) = scc5Etilde k.1 3) ▸
            le_fold_max_zero_local _ _ hmem3
        · have hmem2 : (2 : Fin 5) ∈ ((⊤ : SimpleGraph (Fin 5)).neighborFinset k.1).filter
              (· ∈ H5) := by rw [hk]; decide
          exact (by norm_num [scc5Etilde, hk] : (49 / 100 : ℝ) = scc5Etilde k.1 2) ▸
            le_fold_max_zero_local _ _ hmem2
    have hdiagk : scc5Etilde k.1 k.1 = 49 / 100 := by
      rcases hmem5 k with hk | hk | hk | hk <;> simp [scc5Etilde, hk] <;> norm_num
    dsimp only
    rw [hout, hlamBar, hvar, hsBk, hemink, hnbrMaxk, hdiagk, show (b k : ℝ) = 1 by simp [b],
      show max (49 / 100 : ℝ) (49 / 100) = 49 / 100 by norm_num, vec1_sub, norm_vec1_sq]
    norm_num
  · let H3 : Finset (Fin 5) := {0, 1, 2}
    let i0 : ↥H3 := ⟨0, by simp [H3]⟩
    let i1 : ↥H3 := ⟨1, by simp [H3]⟩
    have hN0 : (⊤ : SimpleGraph (Fin 5)).neighborFinset 0 = {1, 2, 3, 4} := by decide
    let b : ↥H3 → ℕ := fun _ ↦ 2
    have hb_eq : ∀ k : ↥H3, b k = (((⊤ : SimpleGraph (Fin 5)).neighborFinset k.1).filter
        (· ∉ H3)).card := fun k ↦ by
      have hk := k.2; simp only [H3, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with h | h | h <;> rw [h] <;> decide
    have hW : iosMaxByzWeight (⊤ : SimpleGraph (Fin 5)) ios5Etilde b i0 = 49999 / 200000 := by
      rw [iosMaxByzWeight_def]
      refine le_antisymm ?_ ?_
      · refine fold_max_zero_le_local _ _ (by norm_num : (0 : ℝ) ≤ 49999 / 200000) fun S hS ↦ ?_
        rw [Finset.mem_powersetCard] at hS
        have hsub : S ⊆ {1, 2, 3, 4} := hN0 ▸ hS.1
        have hsum : ∑ j ∈ S, ios5Etilde 0 j ≤ ∑ _j ∈ S, (49999 / 400000 : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ by
            have hj0 : 0 ≠ j := fun h ↦ by have := hsub hj; rw [← h] at this; simp at this
            simp [ios5Etilde, hj0]
        exact hsum.trans (by simp [hS.2, b]; norm_num)
      · have hS : ({1, 2} : Finset (Fin 5)) ∈
            ((⊤ : SimpleGraph (Fin 5)).neighborFinset i0.1).powersetCard (b i0) :=
          Finset.mem_powersetCard.mpr ⟨by rw [show i0.1 = 0 from rfl, hN0]; decide, by simp [b]⟩
        have hval : ∑ j ∈ ({1, 2} : Finset (Fin 5)), ios5Etilde i0.1 j = 49999 / 200000 := by
          simp [ios5Etilde, i0]; norm_num
        exact hval ▸ le_fold_max_zero_local _ (fun S ↦ ∑ j ∈ S, ios5Etilde i0.1 j) hS
    have hemin : benignMinWeight (⊤ : SimpleGraph (Fin 5)) H3 ios5Etilde i0 = 49999 / 400000 := by
      rw [benignMinWeight_def]
      refine le_antisymm
        ((Finset.inf'_le (fun j : ↥H3 ↦ ios5Etilde i0.1 j.1)
          ((mem_benignClosedNbrs _ H3 i0 i1).mpr
            (.inl (Subtype.coe_ne_coe.mpr (by decide))))).trans_eq
          (by simp [ios5Etilde, i0, i1]))
        (Finset.le_inf' _ _ fun j _ ↦ ?_)
      have hj := j.2; simp only [H3, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with h | h | h <;>
        (simp only [ios5Etilde, Matrix.of_apply, i0, h, ↓reduceIte]; norm_num)
    have hsmax : (benignClosedNbrs (⊤ : SimpleGraph (Fin 5)) H3 i0).sup'
        ⟨i0, self_mem_benignClosedNbrs (⊤ : SimpleGraph (Fin 5)) H3 i0⟩
        (fun j ↦ ios5Etilde i0.1 j.1) = 50001 / 100000 := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
      · have hj := j.2; simp only [H3, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with h | h | h <;>
          (simp only [ios5Etilde, Matrix.of_apply, i0, h, ↓reduceIte]; norm_num)
      · exact (by simp [ios5Etilde, i0] : (50001 / 100000 : ℝ) = ios5Etilde i0.1 i0.1) ▸
          Finset.le_sup' (fun j : ↥H3 ↦ ios5Etilde i0.1 j.1)
            (self_mem_benignClosedNbrs (⊤ : SimpleGraph (Fin 5)) H3 i0)
    refine ⟨⊤, inferInstance, H3, ios5Etilde, b, i0, top_fin_connected 5,
      top_fin_induce_connected H3 ⟨0, by simp [H3]⟩, ios5Etilde_ds,
      fun u v ↦ ⟨fun _ ↦ (eq_or_ne u v).elim .inr .inl, fun _ ↦ by
        by_cases h : u = v <;> simp only [ios5Etilde, Matrix.of_apply, h, ↓reduceIte] <;> norm_num⟩,
      hb_eq, by rw [hW]; norm_num, by rw [hN0]; norm_num [b], ?_⟩
    dsimp only
    rw [hW, hemin, hsmax, show (b i0 : ℝ) = 2 by simp [b]]
    norm_num

end Erratum4

end Papers.arxiv_2508_08658
