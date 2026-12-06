module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priti Prasanna Mondal, M. Rajesh Kannan,
   Fouzul Atik, "When Are Standard Graph Products Isomorphic?", arXiv:2508.04137v1,
   https://arxiv.org/abs/2508.04137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import Papers.arxiv_2508_04137.OddCycleDistance

import Papers.arxiv_2508_04137.CartKron

/-!
# Boundary Witnesses and Discrepancy Counterexamples for `arXiv:2508.04137v1`

This module formalizes concrete, compiling counterexamples on finite connected simple graphs
backing each boundary/typographical statement discrepancy documented in
`README.md` under `## Formalization Notes`:

1. **Single-vertex `K₁` boundary in Kronecker-product connectivity** (Theorem 2.2,
   `main.tex:119–121`; cf. `iso_boxProd_tensorProd_fin_one` in `CartKron.lean` for Theorem 3.1,
   `main.tex:221–223`):
   - `not_connected_tensorProd_top_fin_one_cycleGraph_three`: `K₁ ⊗ C₃` is disconnected despite
     both factors being connected simple graphs and `C₃` containing an odd simple cycle.
   - `connected_tensorProd_top_fin_one_self_without_odd_isCycle`: `K₁ ⊗ K₁` is connected despite
     neither factor containing an odd simple cycle.
   - `card_connectedComponent_tensorProd_top_fin_one_pathGraph_three`: `K₁` and `P₃` are both
     connected bipartite simple graphs, yet `K₁ ⊗ P₃` has `3 ≠ 2` connected components.
2. **Unbound variable `p` (for `m`) in Indulal's Cartesian distance-spectrum formula**
   (Theorem 2.6, `main.tex:160–163`):
   - `roots_charpoly_distanceMatrix_boxProd_completeGraph_two_three` and
     `mem_roots_charpoly_distanceMatrix_boxProd_completeGraph_two_three_iff`: for `G = K₂`
     (`m = 2`, `s = 1`) and `H = K₃` (`n = 3`, `t = 2`), the distance spectrum of `K₂ □ K₃` is
     `{7, 0, 0, -2, -2, -3}`, so for every `p : ℕ` one has `3 * 1 + p * 2 ∈ spec_D(K₂ □ K₃)` if
     and only if `p = 2 = m`.
3. **Order-`3` odd-cycle boundary `C₃ □ C₃ ≃g C₃ ⊗ C₃` (`n = 1` in `C_{2n+1}`)** (Section 3,
   `main.tex:304`, and Remark 3.1, `main.tex:306–308`):
   - `rookThreeIntersectionArray`, `isDistanceRegular_boxProd_cycleGraph_three`, and
     `isDistanceRegular_tensorProd_cycleGraph_three`: for `n = 1` (`2n + 1 = 3`), both
     `cycleGraph 3 □ cycleGraph 3` and `(cycleGraph 3).tensorProd (cycleGraph 3)` are
     distance-regular of valency `4`, diameter `d = 2`, intersection array `(4, 2; 1, 2)` (the
     `3 × 3` rook / Hamming graph `H(2, 3)`), and have `(3 + 3) / 2 = 3 = d + 1` distinct distance
     eigenvalues, confirming the sharp `n ≥ 2` (`2n + 1 ≥ 5`) threshold in
     `not_isDistanceRegular_boxProd_cycleGraph_odd` and `remark_iso_family`.

## Main declarations

- `not_connected_tensorProd_top_fin_one_cycleGraph_three`
- `connected_tensorProd_top_fin_one_self_without_odd_isCycle`
- `card_connectedComponent_tensorProd_top_fin_one_pathGraph_three`
- `roots_charpoly_distanceMatrix_boxProd_completeGraph_two_three`
- `mem_roots_charpoly_distanceMatrix_boxProd_completeGraph_two_three_iff`
- `rookThreeIntersectionArray`
- `isDistanceRegular_boxProd_cycleGraph_three`
- `isDistanceRegular_tensorProd_cycleGraph_three`

## Source correspondence

Corresponds to the boundary analysis of `main.tex` documented in `README.md` under
`## Formalization Notes` (Theorem 2.2 at `main.tex:119–121`, Theorem 2.6 at `main.tex:160–163`,
Theorem 3.1 at `main.tex:221–223`, Theorem 3.2 at `main.tex:284–286` via `CartKron.lean`, and
Section 3 `main.tex:304` / Remark 3.1 at `main.tex:306–308`).

## Formalization Notes

See `README.md` under `## Formalization Notes` for full details on each discrepancy verified here.
-/

public section

namespace Papers.arxiv_2508_04137

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Single-Vertex `K₁` Boundary Witnesses for Weichsel's Theorem -/

section SingletonKroneckerBoundary

/-- Boundary witness for Theorem 2.2 (`main.tex:119–121`, sufficiency without `[Nontrivial]`):
`K₁ = (⊤ : SimpleGraph (Fin 1))` and `cycleGraph 3` are finite connected simple graphs and
`cycleGraph 3` contains a triangle (`IsCycle` of odd length `3`), yet `K₁.tensorProd (cycleGraph 3)`
is edgeless on `3` vertices and therefore disconnected. -/
theorem not_connected_tensorProd_top_fin_one_cycleGraph_three :
    (⊤ : SimpleGraph (Fin 1)).Connected ∧
      (cycleGraph 3).Connected ∧
      (∃ (v : Fin 3) (c : (cycleGraph 3).Walk v v), c.IsCycle ∧ Odd c.length) ∧
      ¬ ((⊤ : SimpleGraph (Fin 1)).tensorProd (cycleGraph 3)).Connected := by
  refine ⟨connected_top, connected_cycleGraph_add_one, ?_, ?_⟩
  · have h01 : (cycleGraph 3).Adj 0 1 := by decide
    have h12 : (cycleGraph 3).Adj 1 2 := by decide
    have h20 : (cycleGraph 3).Adj 2 0 := by decide
    refine ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_, ⟨1, rfl⟩⟩
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · exact Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp)) (by simp)
    · simp
  · intro hconn
    obtain ⟨w⟩ := hconn ((0 : Fin 1), (0 : Fin 3)) ((0 : Fin 1), (1 : Fin 3))
    cases w with
    | @cons _ q _ hadj _ =>
      exact (⊤ : SimpleGraph (Fin 1)).loopless.irrefl 0
        (Subsingleton.elim (0 : Fin 1) q.1 ▸ (tensorProd_adj.mp hadj).1)

/-- Boundary witness for Theorem 2.2 (`main.tex:119–121`, necessity without `[Nontrivial]`):
`K₁ = (⊤ : SimpleGraph (Fin 1))` is connected and `K₁.tensorProd K₁` is connected (having a single
vertex), yet `K₁` contains no cycle of odd length. -/
theorem connected_tensorProd_top_fin_one_self_without_odd_isCycle :
    (⊤ : SimpleGraph (Fin 1)).Connected ∧
      ((⊤ : SimpleGraph (Fin 1)).tensorProd (⊤ : SimpleGraph (Fin 1))).Connected ∧
      ¬ (∃ (u : Fin 1) (c : (⊤ : SimpleGraph (Fin 1)).Walk u u), c.IsCycle ∧ Odd c.length) := by
  refine ⟨connected_top, ?_, ?_⟩
  · refine ⟨fun p q ↦ ?_⟩
    rw [Subsingleton.elim p q]
  · rintro ⟨u, c, hc, _⟩
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ v _ hadj _ =>
      exact (⊤ : SimpleGraph (Fin 1)).loopless.irrefl u (Subsingleton.elim u v ▸ hadj)

/-- Boundary witness for Theorem 2.2 (`main.tex:119–121`, bipartite component count without
`[Nontrivial]`):
`K₁ = (⊤ : SimpleGraph (Fin 1))` and `pathGraph 3` are both connected bipartite simple graphs, yet
`K₁.tensorProd (pathGraph 3)` is edgeless on `3` vertices and has `3 ≠ 2` connected components. -/
theorem card_connectedComponent_tensorProd_top_fin_one_pathGraph_three :
    (⊤ : SimpleGraph (Fin 1)).Connected ∧
      (pathGraph 3).Connected ∧
      (⊤ : SimpleGraph (Fin 1)).IsBipartite ∧
      (pathGraph 3).IsBipartite ∧
      Nat.card ((⊤ : SimpleGraph (Fin 1)).tensorProd (pathGraph 3)).ConnectedComponent = 3 := by
  refine ⟨connected_top, connected_pathGraph.mpr (by decide), ?_, ?_, ?_⟩
  · refine ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) fun {u v} hadj _ ↦ ?_⟩
    exact ((⊤ : SimpleGraph (Fin 1)).loopless.irrefl u (Subsingleton.elim u v ▸ hadj)).elim
  · refine ⟨Coloring.mk (fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} hadj hcol ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> revert hadj hcol <;> decide
  · have hbot : (⊤ : SimpleGraph (Fin 1)).tensorProd (pathGraph 3) = ⊥ := by
      ext p q
      simp only [tensorProd_adj, bot_adj, iff_false, not_and]
      intro hadj _
      exact (⊤ : SimpleGraph (Fin 1)).loopless.irrefl p.1 (Subsingleton.elim p.1 q.1 ▸ hadj)
    rw [hbot]
    let G0 : SimpleGraph (Fin 1 × Fin 3) := ⊥
    have e : G0.ConnectedComponent ≃ Fin 1 × Fin 3 :=
      { toFun := ConnectedComponent.lift (id : Fin 1 × Fin 3 → Fin 1 × Fin 3) fun u v p _ ↦ by
          cases p with
          | nil => rfl
          | @cons _ _ _ hadj _ => exact False.elim hadj
        invFun := G0.connectedComponentMk
        left_inv := fun c ↦ by
          induction c using ConnectedComponent.ind with
          | h v => rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e]
    simp

end SingletonKroneckerBoundary

/-! ### 2. `K₂ □ K₃` Witness for the `ns + mt` Formula in Indulal's Theorem -/

section IndulalFormulaWitness

private lemma isTransmissionRegular_top_fin {k : ℕ} (hk : 1 ≤ k) :
    IsTransmissionRegular (⊤ : SimpleGraph (Fin k)) (k - 1) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ⟨connected_top, fun v ↦ ?_⟩
  simpa [Fintype.card_fin] using transmission_top v

private lemma distEigenvalues_top_fin_two :
    distEigenvalues (⊤ : SimpleGraph (Fin 2)) ⟨0, by simp⟩ = 1 ∧
      distEigenvalues (⊤ : SimpleGraph (Fin 2)) ⟨1, by simp⟩ = -1 := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := (⊤ : SimpleGraph (Fin 2)).distanceMatrix ℝ
  have hG : IsTransmissionRegular (⊤ : SimpleGraph (Fin 2)) 1 :=
    isTransmissionRegular_top_fin (by decide)
  have h0 : distEigenvalues (⊤ : SimpleGraph (Fin 2)) ⟨0, by simp⟩ = 1 := by
    simpa using distEigenvalues_zero_eq_of_isTransmissionRegular hG
  have hmem_neg1 : (-1 : ℝ) ∈ D.charpoly.roots := by
    rw [Polynomial.mem_roots ((Matrix.charpoly_monic D).ne_zero), Polynomial.IsRoot.def,
      Matrix.eval_charpoly]
    have hdet : (Matrix.diagonal (fun _ : Fin 2 ↦ (-1 : ℝ)) - D).det = 0 := by
      have hd01 : (⊤ : SimpleGraph (Fin 2)).dist 0 1 = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
      have hd10 : (⊤ : SimpleGraph (Fin 2)).dist 1 0 = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
      rw [Matrix.det_fin_two]
      simp [D, distanceMatrix_apply, hd01, hd10]
    exact hdet
  rw [roots_charpoly_distanceMatrix_real] at hmem_neg1
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))).val =
      {⟨0, by simp⟩, ⟨1, by simp⟩} := by
    have hset : (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))) =
        {⟨0, by simp⟩, ⟨1, by simp⟩} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
      have hi : i.val < 2 := i.isLt.trans_eq (Fintype.card_fin 2)
      omega
    rw [hset]; rfl
  rw [huniv] at hmem_neg1
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.mem_cons, Multiset.mem_singleton, h0] at hmem_neg1
  rcases hmem_neg1 with hbad | h1
  · norm_num at hbad
  · exact ⟨h0, h1.symm⟩

private lemma distEigenvalues_top_fin_three :
    distEigenvalues (⊤ : SimpleGraph (Fin 3)) ⟨0, by simp⟩ = 2 ∧
      distEigenvalues (⊤ : SimpleGraph (Fin 3)) ⟨1, by simp⟩ = -1 ∧
      distEigenvalues (⊤ : SimpleGraph (Fin 3)) ⟨2, by simp⟩ = -1 := by
  have heq : (⊤ : SimpleGraph (Fin 3)) = cycleGraph 3 := by
    ext u v; fin_cases u <;> fin_cases v <;> decide
  have hroots : ((⊤ : SimpleGraph (Fin 3)).distanceMatrix ℝ).charpoly.roots =
      {(2 : ℝ), -1, -1} := by
    rw [heq, roots_charpoly_distanceMatrix_cycleGraph_odd (n := 3) (by decide) ⟨1, rfl⟩]
    have h0 : cycleDistEigval 3 0 = 2 := by
      simpa using cycleDistEigval_zero (n := 3) ⟨1, rfl⟩
    have h1 : cycleDistEigval 3 1 = -1 := by
      rw [cycleDistEigval_def]
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Nat.cast_ofNat, one_mul]
      rw [show 2 * Real.pi * 1 * 1 / (3 : ℝ) = 2 * Real.pi / 3 by ring]
      have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
        rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
        ring
      linarith
    have huniv : (Finset.univ : Finset (Fin 3)).val = {0, 1, 2} := rfl
    have hf0 : cycleFourierFreq 3 0 = 0 := by decide
    have hf1 : cycleFourierFreq 3 1 = 1 := by decide
    have hf2 : cycleFourierFreq 3 2 = 1 := by decide
    rw [huniv]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      hf0, hf1, hf2, h0, h1]
  have hH : IsTransmissionRegular (⊤ : SimpleGraph (Fin 3)) 2 :=
    isTransmissionRegular_top_fin (by decide)
  have hH0 : distEigenvalues (⊤ : SimpleGraph (Fin 3)) ⟨0, by simp⟩ = 2 := by
    simpa using distEigenvalues_zero_eq_of_isTransmissionRegular hH
  rw [roots_charpoly_distanceMatrix_real] at hroots
  have huniv3 : (Finset.univ : Finset (Fin (Fintype.card (Fin 3)))).val =
      {⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩} := by
    have hset : (Finset.univ : Finset (Fin (Fintype.card (Fin 3)))) =
        {⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
      have hi : i.val < 3 := i.isLt.trans_eq (Fintype.card_fin 3)
      omega
    rw [hset]; rfl
  rw [huniv3] at hroots
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, hH0] at hroots
  have htail : ({distEigenvalues (⊤ : SimpleGraph (Fin 3)) ⟨1, by simp⟩,
      distEigenvalues (⊤ : SimpleGraph (Fin 3)) ⟨2, by simp⟩} : Multiset ℝ) = {-1, -1} := by
    simpa using (Multiset.cons_inj_right (2 : ℝ)).mp hroots
  have hm1 : distEigenvalues (⊤ : SimpleGraph (Fin 3)) ⟨1, by simp⟩ ∈ ({-1, -1} : Multiset ℝ) := by
    rw [← htail]; simp
  have hm2 : distEigenvalues (⊤ : SimpleGraph (Fin 3)) ⟨2, by simp⟩ ∈ ({-1, -1} : Multiset ℝ) := by
    rw [← htail]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hm1 hm2
  exact ⟨hH0, hm1, hm2⟩

/-- Explicit distance spectrum of `K₂ □ K₃` (`m = 2`, `s = 1`, `n = 3`, `t = 2`):
the characteristic roots of `((K₂ □ K₃).distanceMatrix ℝ)` are `{7, -3, -2, -2, 0, 0}`, matching
`n * s + m * t = 3 * 1 + 2 * 2 = 7`. -/
theorem roots_charpoly_distanceMatrix_boxProd_completeGraph_two_three :
    (((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))).distanceMatrix ℝ).charpoly.roots =
      {(7 : ℝ), -3, -2, -2, 0, 0} := by
  have hG : IsTransmissionRegular (⊤ : SimpleGraph (Fin 2)) 1 :=
    isTransmissionRegular_top_fin (by decide)
  have hH : IsTransmissionRegular (⊤ : SimpleGraph (Fin 3)) 2 :=
    isTransmissionRegular_top_fin (by decide)
  rw [roots_charpoly_distanceMatrix_boxProd_of_isTransmissionRegular hG hH]
  obtain ⟨_, hG1⟩ := distEigenvalues_top_fin_two
  obtain ⟨_, hH1, hH2⟩ := distEigenvalues_top_fin_three
  have herase2 : (Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 2)))).val =
      {⟨1, by simp⟩} := by
    have hset : (Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 2)))) =
        {⟨1, by simp⟩} := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton, ne_eq,
        Fin.ext_iff]
      have hi : i.val < 2 := i.isLt.trans_eq (Fintype.card_fin 2)
      omega
    rw [hset]; rfl
  have herase3 : (Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 3)))).val =
      {⟨1, by simp⟩, ⟨2, by simp⟩} := by
    have hset : (Finset.univ.erase (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 3)))) =
        {⟨1, by simp⟩, ⟨2, by simp⟩} := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton, ne_eq, Fin.ext_iff]
      have hi : i.val < 3 := i.isLt.trans_eq (Fintype.card_fin 3)
      omega
    rw [hset]; rfl
  rw [herase2, herase3]
  simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, hG1, hH1, hH2, Nat.reduceSub, Nat.reduceMul,
    Multiset.replicate_succ, Multiset.replicate_zero, Multiset.singleton_add, Multiset.cons_add]
  norm_num

/-- Witness for the typographical `ns + pt` (intended `ns + mt`) term in Theorem 2.6
(`main.tex:162`): for `G = K₂` (`m = 2`, `s = 1`) and `H = K₃` (`n = 3`, `t = 2`), a candidate value
`3 * 1 + p * 2` (`p : ℕ`) belongs to the distance spectrum of `K₂ □ K₃` if and only if `p = 2`. -/
theorem mem_roots_charpoly_distanceMatrix_boxProd_completeGraph_two_three_iff (p : ℕ) :
    ((3 : ℝ) * 1 + (p : ℝ) * 2) ∈
      (((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))).distanceMatrix ℝ).charpoly.roots ↔
      p = 2 := by
  rw [roots_charpoly_distanceMatrix_boxProd_completeGraph_two_three]
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun hp ↦ by subst hp; norm_num⟩
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  rcases h with h | h | h | h | h | h
  · exact_mod_cast (by linarith : (p : ℝ) = 2)
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

end IndulalFormulaWitness

/-! ### 3. `C₃ □ C₃` and `C₃ ⊗ C₃` Distance-Regularity Witness (`n = 1` Boundary) -/

section CycleThreeRookWitness

/-- The intersection array `(4, 2; 1, 2)` of the `3 × 3` rook / Hamming graph
`cycleGraph 3 □ cycleGraph 3`. -/
@[expose, nolint defsWithUnderscore]
def rookThreeIntersectionArray : IntersectionArray 2 where
  b i := if i.val = 0 then 4 else 2
  c i := if i.val = 0 then 1 else 2

private lemma dist_cycleGraph_three_eq_ite (a b : Fin 3) :
    (cycleGraph 3).dist a b = if a = b then 0 else 1 := by
  have hd := dist_cycleGraph_of_odd (n := 3) (by decide) ⟨1, rfl⟩ a b
  rw [hd, cycleDist_def]
  fin_cases a <;> fin_cases b <;> decide

private lemma dist_boxProd_cycleGraph_three (u v : Fin 3 × Fin 3) :
    (cycleGraph 3 □ cycleGraph 3).dist u v =
      (if u.1 = v.1 then 0 else 1) + (if u.2 = v.2 then 0 else 1) := by
  have hc : (cycleGraph 3).Connected := connected_cycleGraph_add_one
  rw [dist_boxProd_of_connected hc hc, dist_cycleGraph_three_eq_ite, dist_cycleGraph_three_eq_ite]

/-- Boundary witness for Section 3, `main.tex:304` (`n = 1` in `C_{2n+1} □ C_{2n+1}`):
`cycleGraph 3 □ cycleGraph 3` is distance-regular of valency `4` and diameter `2` with
intersection array `(4, 2; 1, 2)`, showing that non-distance-regularity of `C_{2n+1} □ C_{2n+1}`
requires `n ≥ 2` (`2n + 1 ≥ 5`). -/
theorem isDistanceRegular_boxProd_cycleGraph_three :
    (cycleGraph 3 □ cycleGraph 3).IsDistanceRegular 4 2 rookThreeIntersectionArray := by
  have hc3 : (cycleGraph 3).Connected := connected_cycleGraph_add_one
  have hconn : (cycleGraph 3 □ cycleGraph 3).Connected := hc3.boxProd hc3
  have hdiam : (cycleGraph 3 □ cycleGraph 3).diam = 2 := by
    rw [diam_boxProd_eq hc3 hc3, diam_cycleGraph_eq (by decide : 1 ≤ 3)]
  have hreg : ∀ v : Fin 3 × Fin 3, ((cycleGraph 3 □ cycleGraph 3).neighborSet v).ncard = 4 := by
    intro v
    rw [ncard_neighborSet, degree_boxProd_pair,
      isRegularOfDegree_cycleGraph (by decide : 3 ≤ 3) v.1,
      isRegularOfDegree_cycleGraph (by decide : 3 ≤ 3) v.2]
  have hcnt : ∀ (u v : Fin 3 × Fin 3) (j : ℕ),
      (cycleGraph 3 □ cycleGraph 3).neighborSphereCount u v j =
        (Finset.univ.filter fun w : Fin 3 × Fin 3 ↦
          (cycleGraph 3 □ cycleGraph 3).Adj v w ∧
            (if u.1 = w.1 then 0 else 1) + (if u.2 = w.2 then 0 else 1) = j).card := by
    intro u v j
    rw [neighborSphereCount_eq_card_neighborSphereFinset]
    congr 1
    ext w
    rw [hconn.mem_neighborSphereFinset_iff, Finset.mem_filter, eq_true (Finset.mem_univ w),
      true_and, dist_boxProd_cycleGraph_three]
  refine ⟨hconn, hreg, hdiam, ?_, ?_⟩
  · intro u v i huv
    rw [dist_boxProd_cycleGraph_three] at huv
    rw [hcnt, rookThreeIntersectionArray]
    fin_cases i <;> fin_cases u <;> fin_cases v <;> revert huv <;> decide
  · intro u v i huv
    rw [dist_boxProd_cycleGraph_three] at huv
    rw [hcnt, rookThreeIntersectionArray]
    fin_cases i <;> fin_cases u <;> fin_cases v <;> revert huv <;> decide

/-- Boundary witness for Remark 3.1 (`main.tex:306–308`) at `n = 3`:
`(cycleGraph 3).tensorProd (cycleGraph 3)` is distance-regular of valency `4` and diameter `d = 2`
with intersection array `(4, 2; 1, 2)`, and has `(3 + 3) / 2 = 3 = d + 1` distinct real distance
eigenvalues, confirming that both non-distance-regularity and `< d + 1` distinct distance
eigenvalues require odd `n ≥ 5`. -/
theorem isDistanceRegular_tensorProd_cycleGraph_three :
    let G := (cycleGraph 3).tensorProd (cycleGraph 3)
    G.IsDistanceRegular 4 2 rookThreeIntersectionArray ∧
      G.diam = 2 ∧
      (G.distanceMatrix ℝ).charpoly.roots.toFinset.card = G.diam + 1 := by
  intro G
  have hiso := oddCycleBoxTensorIso (n := 3) (by decide) ⟨1, rfl⟩
  have hdr : G.IsDistanceRegular 4 2 rookThreeIntersectionArray :=
    hiso.isDistanceRegular_iff.mp isDistanceRegular_boxProd_cycleGraph_three
  have hdiam : G.diam = 2 := diam_tensorProd_cycleGraph_odd_self (by decide) ⟨1, rfl⟩
  have hcard : (G.distanceMatrix ℝ).charpoly.roots.toFinset.card = 3 :=
    card_toFinset_roots_charpoly_distanceMatrix_tensorProd_cycleGraph_odd (by decide) ⟨1, rfl⟩
  exact ⟨hdr, hdiam, by omega⟩

end CycleThreeRookWitness

end Papers.arxiv_2508_04137
