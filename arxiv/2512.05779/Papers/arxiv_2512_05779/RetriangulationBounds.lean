module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Huszár, Clément Maria, "On Sparse
   Representations of 3-Manifolds", arXiv:2512.05779 (v2), https://arxiv.org/abs/2512.05779,
   DOI: https://doi.org/10.4230/LIPIcs.SoCG.2026.58. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05779.HeegaardDiagram
public import Papers.arxiv_2512_05779.RetriangulationValence

/-!
# Retriangulation Size, Treewidth, and Iterated Valence Bounds

This module completes Section 4 (`retriangulate.tex`) and the main sparsity theorems of
Kristóf Huszár and Clément Maria, *On Sparse Representations of 3-Manifolds* (`arXiv:2512.05779v2`),
under standard Lean axioms:

1. **Single-step tetrahedron and vertex counts (`retriangulate.tex`, lines 151–177)**:
   * **Lemma 13 (`\label{lem:numtet}`, `Triangulation3D.numTetrahedra_retriangulate_le`)**:
     $|\mathcal{T}^\ast(3)| \le (28 + 4\sqrt{6})\,n + (16 + 4\sqrt{6})\,\mathbf{v}$.
   * **Lemma 14 (`\label{lem:vertices}`, `Triangulation3D.numVertices_retriangulate_le`)**:
     $|\mathcal{T}^\ast(0)| \le (6 + \sqrt{6})\,(n + \mathbf{v})$.
2. **Single-step retriangulation operator (`retriStep`) and Theorem 6**:
   `retriStep` applies `T.retriangulate` whenever $\Delta(\mathcal{T}) > 9$ and keeps $\mathcal{T}$
   unchanged when $\Delta(\mathcal{T}) \le 9$. Theorem 6 (`itestep_retriangulation`) packages the
   tetrahedron, vertex, discrete-radical valence (`max (Nat.sqrt Δ + 4) 9`), and sharp
   treewidth (`< 36 * (tw + 1)`) bounds.
3. **Iterated retriangulation (`retriIter`) and Theorem 5**:
   iterating `retriStep` $p(\Delta_0)$ times (`numRetriSteps`) yields a triangulation with maximum
   edge valence at most $9$, treewidth $< (\mathrm{tw} + 1)(\log_2 \Delta_0)^{5.17}$, and
   tetrahedron and vertex counts $\le 2(n + \mathbf{v})(\log_2 \Delta_0)^{5.48}$
   (`generalalgo_retriangulation`, `Triangulation3D.generalalgo_retriangulation`).
4. **Sparse Heegaard diagrams (`intro.tex`, Corollary 3)**:
   applying `inducedHeegaardDiagram` to `retriIter (BundledTriangulation3D.ofTri T)` produces a
   Heegaard diagram in which every $\alpha$-curve meets at most $9$ $\beta$-curves, every
   $\beta$-curve meets at most $3$ $\alpha$-curves, $|V(\mathcal{D})| \le 12(n + \mathbf{v})
   (\log_2 \Delta_0)^{5.48}$, $g(\mathscr{S}) \le 2(n + \mathbf{v})(\log_2 \Delta_0)^{5.48} + 1$,
   and $\mathrm{tw}(\mathcal{D}) < 12(\mathrm{tw} + 1)(\log_2 \Delta_0)^{5.17}$
   (`Triangulation3D.sparse_heegaard_diagram_corollary`).
5. **Concrete $S^3$ triangulations**: instantiations on `oneTetTriangulation`,
   `twoTetTriangulation`, and the high-valence triangulation `tenTetHighValenceS3`
   ($\Delta = 10 > 9$, `numRetriSteps 10 = 1`).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2512_05779

/-! ### 1. Lemmas 13 and 14: Single-Step Tetrahedron and Vertex Counts -/

/-- Real upper bound $m_F \le \sqrt{k} + 4$ on the inner-ring vertex count of a spine $2$-face. -/
theorem spineRingCount_le_real_sqrt_add_four (k : ℕ) :
    (spineRingCount k : ℝ) ≤ Real.sqrt k + 4 := by
  have hnat : spineRingCount k ≤ Nat.sqrt k + 4 := by
    simpa [paperRingParam_def] using spineRingCount_le_paperRingParam k
  have hreal : (spineRingCount k : ℝ) ≤ (Nat.sqrt k : ℝ) + 4 := by exact_mod_cast hnat
  have hsqrt : (Nat.sqrt k : ℝ) ≤ Real.sqrt k := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg _), sq]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le k)
  linarith

namespace Triangulation3D

variable {Tet : Type*} [Fintype Tet] [DecidableEq Tet] (T : Triangulation3D Tet)

/-- **Lemma 13 (`\label{lem:numtet}`, `retriangulate.tex:151–162`)**:
the retriangulation $\mathcal{T}^\ast$ has at most
$(28 + 4\sqrt{6}) n + (16 + 4\sqrt{6}) \mathbf{v}$ tetrahedra. -/
theorem numTetrahedra_retriangulate_le :
    (T.retriangulate.numTetrahedra : ℝ) ≤
      (28 + 4 * Real.sqrt 6) * (T.numTetrahedra : ℝ) +
        (16 + 4 * Real.sqrt 6) * (T.numVertices : ℝ) := by
  rw [T.numTetrahedra_retriangulate]
  push_cast
  have hterm : ∑ e : T.Edge,
      (2 : ℝ) * ((T.valence e : ℝ) + 2 * (spineRingCount (T.valence e) : ℝ)) ≤
      ∑ e : T.Edge, (2 * (T.valence e : ℝ) + 4 * Real.sqrt (T.valence e : ℝ) + 16) := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    linarith [spineRingCount_le_real_sqrt_add_four (T.valence e)]
  have hsplit : ∑ e : T.Edge,
      (2 * (T.valence e : ℝ) + 4 * Real.sqrt (T.valence e : ℝ) + 16) =
      2 * (∑ e : T.Edge, (T.valence e : ℝ)) +
        4 * (∑ e : T.Edge, Real.sqrt (T.valence e : ℝ)) +
        16 * (Fintype.card T.Edge : ℝ) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_comm (Fintype.card T.Edge : ℝ) 16]
  have hval : (∑ e : T.Edge, (T.valence e : ℝ)) = 6 * (T.numTetrahedra : ℝ) := by
    exact_mod_cast T.sum_valence_eq_six_mul_numTetrahedra
  have hedge : (Fintype.card T.Edge : ℝ) = (T.numVertices : ℝ) + (T.numTetrahedra : ℝ) := by
    have he : (T.numEdges : ℝ) = (T.numVertices : ℝ) + (T.numTetrahedra : ℝ) := by
      exact_mod_cast T.numEdges_eq_numVertices_add_numTetrahedra
    simpa [numEdges_def] using he
  have hsqrt : ∑ e : T.Edge, Real.sqrt (T.valence e : ℝ) ≤
      Real.sqrt 6 * ((T.numTetrahedra : ℝ) + (T.numVertices : ℝ)) :=
    T.sum_sqrt_valence_le
  linarith

/-- **Lemma 14 (`\label{lem:vertices}`, `retriangulate.tex:164–177`)**:
the retriangulation $\mathcal{T}^\ast$ has at most $(6 + \sqrt{6})(n + \mathbf{v})$ vertices. -/
theorem numVertices_retriangulate_le :
    (T.retriangulate.numVertices : ℝ) ≤
      (6 + Real.sqrt 6) * ((T.numTetrahedra : ℝ) + (T.numVertices : ℝ)) := by
  rw [T.numVertices_retriangulate]
  push_cast
  have hterm : ∑ e : T.Edge, ((spineRingCount (T.valence e) : ℝ) + 1) ≤
      ∑ e : T.Edge, (Real.sqrt (T.valence e : ℝ) + 5) := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    linarith [spineRingCount_le_real_sqrt_add_four (T.valence e)]
  have hsplit : ∑ e : T.Edge, (Real.sqrt (T.valence e : ℝ) + 5) =
      (∑ e : T.Edge, Real.sqrt (T.valence e : ℝ)) + 5 * (Fintype.card T.Edge : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hedge : (Fintype.card T.Edge : ℝ) = (T.numVertices : ℝ) + (T.numTetrahedra : ℝ) := by
    have he : (T.numEdges : ℝ) = (T.numVertices : ℝ) + (T.numTetrahedra : ℝ) := by
      exact_mod_cast T.numEdges_eq_numVertices_add_numTetrahedra
    simpa [numEdges_def] using he
  have hsqrt : ∑ e : T.Edge, Real.sqrt (T.valence e : ℝ) ≤
      Real.sqrt 6 * ((T.numTetrahedra : ℝ) + (T.numVertices : ℝ)) :=
    T.sum_sqrt_valence_le
  linarith

end Triangulation3D

/-! ### 2. Single-Step Retriangulation Operator and Theorem 6 -/

/-- Bundle a triangulation `T : Triangulation3D Tet` (`Tet : Type`) as a
`BundledTriangulation3D`. -/
@[expose] def BundledTriangulation3D.ofTri {Tet : Type} [Fintype Tet] [DecidableEq Tet]
    (T : Triangulation3D Tet) : BundledTriangulation3D :=
  ⟨Tet, T⟩

/-- Definitional expansion of `BundledTriangulation3D.ofTri`. -/
lemma BundledTriangulation3D.ofTri_def {Tet : Type} [Fintype Tet] [DecidableEq Tet]
    (T : Triangulation3D Tet) : BundledTriangulation3D.ofTri T = ⟨Tet, T⟩ := rfl

@[simp] lemma BundledTriangulation3D.ofTri_numTetrahedra {Tet : Type} [Fintype Tet]
    [DecidableEq Tet] (T : Triangulation3D Tet) :
    (BundledTriangulation3D.ofTri T).numTetrahedra = T.numTetrahedra := rfl

@[simp] lemma BundledTriangulation3D.ofTri_numVertices {Tet : Type} [Fintype Tet]
    [DecidableEq Tet] (T : Triangulation3D Tet) :
    (BundledTriangulation3D.ofTri T).numVertices = T.numVertices := rfl

@[simp] lemma BundledTriangulation3D.ofTri_maxValence {Tet : Type} [Fintype Tet]
    [DecidableEq Tet] (T : Triangulation3D Tet) :
    (BundledTriangulation3D.ofTri T).maxValence = T.maxValence := rfl

@[simp] lemma BundledTriangulation3D.ofTri_treewidth {Tet : Type} [Fintype Tet]
    [DecidableEq Tet] (T : Triangulation3D Tet) :
    (BundledTriangulation3D.ofTri T).treewidth = T.treewidth := rfl

/-- Single-step retriangulation operator (`retriangulate.tex`, proof of Theorem 6, line 182):
returns `B` unchanged if `B.maxValence ≤ 9`, and applies `B.tri.retriangulate` otherwise. -/
@[expose] noncomputable def retriStep (B : BundledTriangulation3D) : BundledTriangulation3D :=
  if B.maxValence ≤ 9 then B else ⟨B.tri.RetriTet, B.tri.retriangulate⟩

/-- Definitional expansion of `retriStep`. -/
lemma retriStep_def (B : BundledTriangulation3D) :
    retriStep B = if B.maxValence ≤ 9 then B else ⟨B.tri.RetriTet, B.tri.retriangulate⟩ := rfl

/-- When `B.maxValence ≤ 9`, `retriStep B` is the identity. -/
@[simp] lemma retriStep_of_le_nine {B : BundledTriangulation3D} (h : B.maxValence ≤ 9) :
    retriStep B = B := by
  simp [retriStep, h]

/-- When `9 < B.maxValence`, `retriStep B` produces the retriangulation `B.tri.retriangulate`. -/
lemma retriStep_of_gt_nine {B : BundledTriangulation3D} (h : 9 < B.maxValence) :
    retriStep B = ⟨B.tri.RetriTet, B.tri.retriangulate⟩ := by
  simp [retriStep, show ¬ B.maxValence ≤ 9 by omega]

/-- Single-step tetrahedron bound for `retriStep`. -/
theorem retriStep_numTetrahedra_le (B : BundledTriangulation3D) :
    ((retriStep B).numTetrahedra : ℝ) ≤
      (28 + 4 * Real.sqrt 6) * (B.numTetrahedra : ℝ) +
        (16 + 4 * Real.sqrt 6) * (B.numVertices : ℝ) := by
  by_cases h : B.maxValence ≤ 9
  · rw [retriStep_of_le_nine h]
    have hsqrt : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
    nlinarith
  · rw [retriStep_of_gt_nine (by omega)]
    exact B.tri.numTetrahedra_retriangulate_le

/-- Single-step vertex bound for `retriStep`. -/
theorem retriStep_numVertices_le (B : BundledTriangulation3D) :
    ((retriStep B).numVertices : ℝ) ≤
      (6 + Real.sqrt 6) * ((B.numTetrahedra : ℝ) + (B.numVertices : ℝ)) := by
  by_cases h : B.maxValence ≤ 9
  · rw [retriStep_of_le_nine h]
    have hsqrt : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
    nlinarith
  · rw [retriStep_of_gt_nine (by omega)]
    exact B.tri.numVertices_retriangulate_le

/-- Single-step maximum edge valence bound for `retriStep`. -/
theorem retriStep_maxValence_le (B : BundledTriangulation3D) :
    (retriStep B).maxValence ≤ discreteRadicalStep B.maxValence := by
  by_cases h : B.maxValence ≤ 9
  · rw [retriStep_of_le_nine h, discreteRadicalStep_def]
    omega
  · rw [retriStep_of_gt_nine (by omega)]
    exact B.tri.maxValence_retriangulate_le_discreteRadicalStep

/-- Sharp single-step treewidth bound `(retriStep B).treewidth < 36 * (B.treewidth + 1)`. -/
theorem retriStep_treewidth_lt (B : BundledTriangulation3D) :
    (retriStep B).treewidth < 36 * (B.treewidth + 1) := by
  by_cases h : B.maxValence ≤ 9
  · rw [retriStep_of_le_nine h]
    omega
  · rw [retriStep_of_gt_nine (by omega)]
    exact B.tri.treewidth_retriangulate_lt

/-- **Theorem 6 (`\label{thm:itestep}`, `retriangulate.tex:13–16` and `181–183`)**:
single-step retriangulation bounds on tetrahedra, vertices, maximum edge valence, and treewidth. -/
theorem itestep_retriangulation (B : BundledTriangulation3D) :
    ((retriStep B).numTetrahedra : ℝ) ≤
      (28 + 4 * Real.sqrt 6) * (B.numTetrahedra : ℝ) +
        (16 + 4 * Real.sqrt 6) * (B.numVertices : ℝ) ∧
    ((retriStep B).numVertices : ℝ) ≤
      (6 + Real.sqrt 6) * ((B.numTetrahedra : ℝ) + (B.numVertices : ℝ)) ∧
    (retriStep B).maxValence ≤ max (Nat.sqrt B.maxValence + 4) 9 ∧
    (retriStep B).treewidth < 36 * (B.treewidth + 1) :=
  ⟨retriStep_numTetrahedra_le B, retriStep_numVertices_le B,
    retriStep_maxValence_le B, retriStep_treewidth_lt B⟩

/-! ### 3. Iterated Retriangulation and Theorem 5 -/

/-- Iterated retriangulation operator (`retriangulate.tex`, line 188), applying `retriStep`
`numRetriSteps B.maxValence` times starting from `B`. -/
@[expose] noncomputable def retriIter (B : BundledTriangulation3D) : BundledTriangulation3D :=
  (retriStep^[numRetriSteps B.maxValence]) B

/-- Definitional expansion of `retriIter`. -/
lemma retriIter_def (B : BundledTriangulation3D) :
    retriIter B = (retriStep^[numRetriSteps B.maxValence]) B := rfl

private lemma numRetriSteps_eq_ite (Δ₀ : ℕ) :
    numRetriSteps Δ₀ = if Δ₀ ≤ 9 then 0 else Nat.floor (Real.logb 2 (Real.logb 2 (Δ₀ : ℝ))) :=
  rfl

private lemma numRetriSteps_of_le_nine {Δ₀ : ℕ} (h : Δ₀ ≤ 9) : numRetriSteps Δ₀ = 0 := by
  rw [numRetriSteps_eq_ite, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

/-- When `B.maxValence ≤ 9`, `numRetriSteps B.maxValence = 0` and `retriIter B = B`. -/
@[simp] lemma retriIter_of_le_nine {B : BundledTriangulation3D} (h : B.maxValence ≤ 9) :
    retriIter B = B := by
  rw [retriIter_def, numRetriSteps_of_le_nine h, Function.iterate_zero_apply]

private lemma discreteRadicalStep_mono : Monotone discreteRadicalStep := by
  intro a b hab
  rw [discreteRadicalStep_def, discreteRadicalStep_def]
  have hsq : Nat.sqrt a ≤ Nat.sqrt b := Nat.sqrt_le_sqrt hab
  omega

/-- Inductive maximum edge valence bound after `r` steps of `retriStep`. -/
theorem retriStep_iterate_maxValence_le (B : BundledTriangulation3D) (r : ℕ) :
    ((retriStep^[r]) B).maxValence ≤ (discreteRadicalStep^[r]) B.maxValence := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (retriStep_maxValence_le _).trans (discreteRadicalStep_mono ih)

/-- Inductive treewidth bound after `r` steps of `retriStep`:
$\mathrm{tw}(\mathcal{T}_r) < 36^r (\mathrm{tw}(\mathcal{T}_0) + 1)$. -/
theorem retriStep_iterate_treewidth_lt (B : BundledTriangulation3D) (r : ℕ) :
    ((retriStep^[r]) B).treewidth < 36 ^ r * (B.treewidth + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have hstep := retriStep_treewidth_lt ((retriStep^[r]) B)
    have hmul : 36 * (((retriStep^[r]) B).treewidth + 1) ≤ 36 * (36 ^ r * (B.treewidth + 1)) :=
      Nat.mul_le_mul_left 36 (by omega)
    calc
      (retriStep ((retriStep^[r]) B)).treewidth
        < 36 * (((retriStep^[r]) B).treewidth + 1) := hstep
      _ ≤ 36 * (36 ^ r * (B.treewidth + 1)) := hmul
      _ = 36 ^ (r + 1) * (B.treewidth + 1) := by ring

/-- Inductive tetrahedron and vertex bounds after `r` steps of `retriStep` in terms of the
coupled linear recurrence `(retriTetSeq, retriVertSeq)` of Lemma 23. -/
theorem retriStep_iterate_size_le (B : BundledTriangulation3D) (r : ℕ) :
    (((retriStep^[r]) B).numTetrahedra : ℝ) ≤
        retriTetSeq B.numTetrahedra B.numVertices r ∧
      (((retriStep^[r]) B).numVertices : ℝ) ≤
        retriVertSeq B.numTetrahedra B.numVertices r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', retriTetSeq_succ, retriVertSeq_succ]
    have hsqrt : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
    have htet := retriStep_numTetrahedra_le ((retriStep^[r]) B)
    have hvert := retriStep_numVertices_le ((retriStep^[r]) B)
    exact ⟨by nlinarith, by nlinarith⟩

/-- **Theorem 5 and Theorem 2 (`\label{thm:generalalgo-intro}`,
`retriangulate.tex:5–9` & `187–189`, `intro.tex:50–53`)**:
iterating `retriStep` `numRetriSteps B.maxValence` times on any bundled triangulation `B` with
`2 ≤ B.maxValence` achieves maximum edge valence at most $9$, treewidth strictly below
$(\mathrm{tw} + 1)(\log_2 \Delta)^{5.17}$, and tetrahedron and vertex counts at most
$2(n + \mathbf{v})(\log_2 \Delta)^{5.48}$. -/
theorem generalalgo_retriangulation (B : BundledTriangulation3D) (hΔ : 2 ≤ B.maxValence) :
    (retriIter B).maxValence ≤ 9 ∧
    ((retriIter B).treewidth : ℝ) <
      ((B.treewidth : ℝ) + 1) * (Real.logb 2 (B.maxValence : ℝ)) ^ (5.17 : ℝ) ∧
    ((retriIter B).numTetrahedra : ℝ) ≤
      2 * ((B.numTetrahedra : ℝ) + (B.numVertices : ℝ)) *
        (Real.logb 2 (B.maxValence : ℝ)) ^ (5.48 : ℝ) ∧
    ((retriIter B).numVertices : ℝ) ≤
      2 * ((B.numTetrahedra : ℝ) + (B.numVertices : ℝ)) *
        (Real.logb 2 (B.maxValence : ℝ)) ^ (5.48 : ℝ) := by
  set p := numRetriSteps B.maxValence
  have hmax : (retriIter B).maxValence ≤ 9 :=
    (retriStep_iterate_maxValence_le B p).trans
      (discreteRadicalStep_iterate_numRetriSteps_le_nine B.maxValence)
  have htw : ((retriIter B).treewidth : ℝ) <
      ((B.treewidth : ℝ) + 1) * (Real.logb 2 (B.maxValence : ℝ)) ^ (5.17 : ℝ) := by
    have hlt : ((retriIter B).treewidth : ℝ) < (36 : ℝ) ^ p * ((B.treewidth : ℝ) + 1) := by
      exact_mod_cast retriStep_iterate_treewidth_lt B p
    have hpow : (36 : ℝ) ^ p ≤ (Real.logb 2 (B.maxValence : ℝ)) ^ (5.17 : ℝ) :=
      thirty_six_pow_numRetriSteps_le hΔ
    have htw_pos : (0 : ℝ) ≤ (B.treewidth : ℝ) + 1 := by positivity
    calc
      ((retriIter B).treewidth : ℝ)
        < (36 : ℝ) ^ p * ((B.treewidth : ℝ) + 1) := hlt
      _ ≤ (Real.logb 2 (B.maxValence : ℝ)) ^ (5.17 : ℝ) * ((B.treewidth : ℝ) + 1) := by gcongr
      _ = ((B.treewidth : ℝ) + 1) * (Real.logb 2 (B.maxValence : ℝ)) ^ (5.17 : ℝ) := by ring
  have hsz : ((retriIter B).numTetrahedra : ℝ) ≤ retriTetSeq B.numTetrahedra B.numVertices p ∧
      ((retriIter B).numVertices : ℝ) ≤ retriVertSeq B.numTetrahedra B.numVertices p :=
    retriStep_iterate_size_le B p
  have hnonneg := retriTetSeq_nonneg_and_retriVertSeq_nonneg
    (Nat.cast_nonneg B.numTetrahedra) (Nat.cast_nonneg B.numVertices) p
  have hsum : retriTetSeq B.numTetrahedra B.numVertices p +
      retriVertSeq B.numTetrahedra B.numVertices p ≤
      2 * ((B.numTetrahedra : ℝ) + (B.numVertices : ℝ)) *
        (Real.logb 2 (B.maxValence : ℝ)) ^ (5.48 : ℝ) := by
    have heig := retriTetSeq_add_retriVertSeq_le_two_mul_dominantEigenvalue_pow
      (Nat.cast_nonneg B.numTetrahedra) (Nat.cast_nonneg B.numVertices) p
    have hdom : retriDominantEigenvalue ^ p ≤
        (Real.logb 2 (B.maxValence : ℝ)) ^ (5.48 : ℝ) :=
      dominantEigenvalue_pow_numRetriSteps_le hΔ
    have hnv : (0 : ℝ) ≤ (B.numTetrahedra : ℝ) + (B.numVertices : ℝ) := by positivity
    calc
      retriTetSeq B.numTetrahedra B.numVertices p +
          retriVertSeq B.numTetrahedra B.numVertices p
        ≤ 2 * retriDominantEigenvalue ^ p * ((B.numTetrahedra : ℝ) + (B.numVertices : ℝ)) := heig
      _ ≤ 2 * (Real.logb 2 (B.maxValence : ℝ)) ^ (5.48 : ℝ) *
            ((B.numTetrahedra : ℝ) + (B.numVertices : ℝ)) := by gcongr
      _ = 2 * ((B.numTetrahedra : ℝ) + (B.numVertices : ℝ)) *
            (Real.logb 2 (B.maxValence : ℝ)) ^ (5.48 : ℝ) := by ring
  exact ⟨hmax, htw, by linarith [hsz.1, hnonneg.2], by linarith [hsz.2, hnonneg.1]⟩

/-- **Theorem 5 directly on a nonempty `T : Triangulation3D Tet`**:
discharges `2 ≤ T.maxValence` automatically via `T.two_le_maxValence`. -/
theorem Triangulation3D.generalalgo_retriangulation {Tet : Type} [Fintype Tet] [DecidableEq Tet]
    [Nonempty Tet] (T : Triangulation3D Tet) :
    let B := retriIter (BundledTriangulation3D.ofTri T)
    B.maxValence ≤ 9 ∧
    (B.treewidth : ℝ) <
      ((T.treewidth : ℝ) + 1) * (Real.logb 2 (T.maxValence : ℝ)) ^ (5.17 : ℝ) ∧
    (B.numTetrahedra : ℝ) ≤
      2 * ((T.numTetrahedra : ℝ) + (T.numVertices : ℝ)) *
        (Real.logb 2 (T.maxValence : ℝ)) ^ (5.48 : ℝ) ∧
    (B.numVertices : ℝ) ≤
      2 * ((T.numTetrahedra : ℝ) + (T.numVertices : ℝ)) *
        (Real.logb 2 (T.maxValence : ℝ)) ^ (5.48 : ℝ) :=
  Papers.arxiv_2512_05779.generalalgo_retriangulation
    (BundledTriangulation3D.ofTri T) T.two_le_maxValence

/-! ### 4. Corollary 3: Sparse Induced Heegaard Diagrams (`intro.tex:57–59`) -/

/-- **Corollary 3 (`intro.tex`, lines 57–59)**:
let `B* := retriIter (BundledTriangulation3D.ofTri T)` and `D := B*.tri.inducedHeegaardDiagram`
for a nonempty triangulation `T : Triangulation3D Tet` with $n$ tetrahedra, $\mathbf{v}$ vertices,
treewidth $\mathrm{tw}$, and maximum edge valence $\Delta$. Then:
1. every $\alpha$-curve intersects at most $9$ $\beta$-curves;
2. every $\beta$-curve intersects at most $3$ $\alpha$-curves;
3. $|V(\mathcal{D})| \le 12 (n + \mathbf{v}) (\log_2 \Delta)^{5.48}$;
4. $g(\mathscr{S}) \le 2 (n + \mathbf{v}) (\log_2 \Delta)^{5.48} + 1$;
5. $\mathrm{tw}(\mathcal{D}) < 12 (\mathrm{tw} + 1) (\log_2 \Delta)^{5.17}$. -/
theorem Triangulation3D.sparse_heegaard_diagram_corollary {Tet : Type} [Fintype Tet]
    [DecidableEq Tet] [Nonempty Tet] (T : Triangulation3D Tet) :
    let B := retriIter (BundledTriangulation3D.ofTri T)
    let D := B.tri.inducedHeegaardDiagram
    (∀ e, (D.alphaIntersections e).card ≤ 9) ∧
    (∀ t, (D.betaIntersections t).card ≤ 3) ∧
    (D.numVertices : ℝ) ≤
      12 * ((T.numTetrahedra : ℝ) + (T.numVertices : ℝ)) *
        (Real.logb 2 (T.maxValence : ℝ)) ^ (5.48 : ℝ) ∧
    (D.surfaceGenus : ℝ) ≤
      2 * ((T.numTetrahedra : ℝ) + (T.numVertices : ℝ)) *
        (Real.logb 2 (T.maxValence : ℝ)) ^ (5.48 : ℝ) + 1 ∧
    (D.treewidth : ℝ) <
      12 * ((T.treewidth : ℝ) + 1) * (Real.logb 2 (T.maxValence : ℝ)) ^ (5.17 : ℝ) := by
  dsimp only
  set B := retriIter (BundledTriangulation3D.ofTri T)
  set D := B.tri.inducedHeegaardDiagram
  obtain ⟨hmax, _, htet, _⟩ := T.generalalgo_retriangulation
  have halpha : ∀ e, (D.alphaIntersections e).card ≤ 9 := fun e ↦
    (B.tri.card_alphaIntersections_le_maxValence e).trans hmax
  have hbeta : ∀ t, (D.betaIntersections t).card ≤ 3 :=
    B.tri.card_betaIntersections_le_three
  have hvert : (D.numVertices : ℝ) ≤
      12 * ((T.numTetrahedra : ℝ) + (T.numVertices : ℝ)) *
        (Real.logb 2 (T.maxValence : ℝ)) ^ (5.48 : ℝ) := by
    have hdv : (D.numVertices : ℝ) = 6 * (B.numTetrahedra : ℝ) := by
      exact_mod_cast B.tri.numVertices_inducedHeegaardDiagram
    linarith
  have hgenus : (D.surfaceGenus : ℝ) ≤
      2 * ((T.numTetrahedra : ℝ) + (T.numVertices : ℝ)) *
        (Real.logb 2 (T.maxValence : ℝ)) ^ (5.48 : ℝ) + 1 := by
    have hdg : (D.surfaceGenus : ℝ) = (B.numTetrahedra : ℝ) + 1 := by
      change ((B.tri.numTetrahedra + 1 : ℕ) : ℝ) = (B.numTetrahedra : ℝ) + 1
      push_cast; rfl
    linarith
  have htw : (D.treewidth : ℝ) <
      12 * ((T.treewidth : ℝ) + 1) * (Real.logb 2 (T.maxValence : ℝ)) ^ (5.17 : ℝ) := by
    have hdt : D.treewidth ≤ 12 * B.treewidth + 11 :=
      B.tri.treewidth_inducedHeegaardDiagram_le
    have hbt : B.treewidth < 36 ^ numRetriSteps T.maxValence * (T.treewidth + 1) :=
      retriStep_iterate_treewidth_lt (BundledTriangulation3D.ofTri T) (numRetriSteps T.maxValence)
    have hlt_nat : D.treewidth < 12 * (36 ^ numRetriSteps T.maxValence * (T.treewidth + 1)) := by
      omega
    have hlt_real : (D.treewidth : ℝ) <
        12 * ((36 : ℝ) ^ numRetriSteps T.maxValence * ((T.treewidth : ℝ) + 1)) := by
      exact_mod_cast hlt_nat
    have hpow : (36 : ℝ) ^ numRetriSteps T.maxValence ≤
        (Real.logb 2 (T.maxValence : ℝ)) ^ (5.17 : ℝ) :=
      thirty_six_pow_numRetriSteps_le T.two_le_maxValence
    have htw_pos : (0 : ℝ) ≤ (T.treewidth : ℝ) + 1 := by positivity
    calc
      (D.treewidth : ℝ)
        < 12 * ((36 : ℝ) ^ numRetriSteps T.maxValence * ((T.treewidth : ℝ) + 1)) := hlt_real
      _ ≤ 12 * ((Real.logb 2 (T.maxValence : ℝ)) ^ (5.17 : ℝ) * ((T.treewidth : ℝ) + 1)) := by
          gcongr
      _ = 12 * ((T.treewidth : ℝ) + 1) * (Real.logb 2 (T.maxValence : ℝ)) ^ (5.17 : ℝ) := by
          ring
  exact ⟨halpha, hbeta, hvert, hgenus, htw⟩

/-! ### 5. Concrete Intended-Domain Instantiations -/

section ConcreteInstantiations

/-- At $\Delta_0 = 10 > 9$, `numRetriSteps 10 = 1`, so `retriIter` executes one genuine
annulus-regime retriangulation step. -/
@[simp] theorem numRetriSteps_ten : numRetriSteps 10 = 1 := by
  have h10_4 : ((2 : ℝ) ^ (2 : ℝ)) < ((10 : ℕ) : ℝ) := by norm_num
  have hlog10_gt2 : 2 < Real.logb 2 ((10 : ℕ) : ℝ) :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)).mpr h10_4
  have hlog10_gt1 : 1 < Real.logb 2 (Real.logb 2 ((10 : ℕ) : ℝ)) :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)).mpr (by norm_num; exact hlog10_gt2)
  have h10_16 : ((10 : ℕ) : ℝ) < (2 : ℝ) ^ (4 : ℝ) := by norm_num
  have hlog10_lt4 : Real.logb 2 ((10 : ℕ) : ℝ) < 4 :=
    (Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)).mpr h10_16
  have hlog10_lt2 : Real.logb 2 (Real.logb 2 ((10 : ℕ) : ℝ)) < 2 :=
    (Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)).mpr (by norm_num; exact hlog10_lt4)
  have hlo : 1 ≤ Nat.floor (Real.logb 2 (Real.logb 2 ((10 : ℕ) : ℝ))) :=
    Nat.le_floor (by norm_num; exact hlog10_gt1.le)
  have hhi : Nat.floor (Real.logb 2 (Real.logb 2 ((10 : ℕ) : ℝ))) < 2 :=
    (Nat.floor_lt (by linarith)).mpr (by norm_num; exact hlog10_lt2)
  have hp_eq : numRetriSteps 10 = Nat.floor (Real.logb 2 (Real.logb 2 ((10 : ℕ) : ℝ))) := by
    rw [numRetriSteps_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  omega

/-- Concrete instantiation of Theorems 2 & 5 and Corollary 3 on `oneTetTriangulation`
($n = 1, \mathbf{v} = 1, \Delta = 5 \le 9, \mathrm{tw} = 0, p = 0$). -/
theorem oneTetTriangulation_retriIter_and_corollary :
    let B := retriIter (BundledTriangulation3D.ofTri oneTetTriangulation)
    let D := B.tri.inducedHeegaardDiagram
    numRetriSteps oneTetTriangulation.maxValence = 0 ∧
    B = BundledTriangulation3D.ofTri oneTetTriangulation ∧
    B.numTetrahedra = 1 ∧ B.numVertices = 1 ∧ B.maxValence = 5 ∧ B.treewidth = 0 ∧
    D.numVertices = 6 ∧ D.surfaceGenus = 2 ∧ D.treewidth ≤ 11 ∧
    (∀ e, (D.alphaIntersections e).card ≤ 9) ∧
    (∀ t, (D.betaIntersections t).card ≤ 3) ∧
    (D.numVertices : ℝ) ≤
      12 * ((oneTetTriangulation.numTetrahedra : ℝ) +
        (oneTetTriangulation.numVertices : ℝ)) *
        (Real.logb 2 (oneTetTriangulation.maxValence : ℝ)) ^ (5.48 : ℝ) ∧
    (D.surfaceGenus : ℝ) ≤
      2 * ((oneTetTriangulation.numTetrahedra : ℝ) +
        (oneTetTriangulation.numVertices : ℝ)) *
        (Real.logb 2 (oneTetTriangulation.maxValence : ℝ)) ^ (5.48 : ℝ) + 1 ∧
    (D.treewidth : ℝ) <
      12 * ((oneTetTriangulation.treewidth : ℝ) + 1) *
        (Real.logb 2 (oneTetTriangulation.maxValence : ℝ)) ^ (5.17 : ℝ) := by
  obtain ⟨hn, _, _, hv, hΔ⟩ := oneTetTriangulation_counts
  have htw := oneTetTriangulation_treewidth
  have hp : numRetriSteps oneTetTriangulation.maxValence = 0 :=
    numRetriSteps_of_le_nine (by omega)
  have hB : retriIter (BundledTriangulation3D.ofTri oneTetTriangulation) =
      BundledTriangulation3D.ofTri oneTetTriangulation :=
    retriIter_of_le_nine (by change oneTetTriangulation.maxValence ≤ 9; omega)
  obtain ⟨hα, hβ, hDv, hDg, hDtw⟩ := oneTetTriangulation.sparse_heegaard_diagram_corollary
  have hD0 := oneTetTriangulation_heegaard_bounds
  dsimp only
  refine ⟨hp, hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hα, hβ, hDv, hDg, hDtw⟩
  · rw [hB]; exact hn
  · rw [hB]; exact hv
  · rw [hB]; exact hΔ
  · rw [hB]; exact htw
  · rw [hB]; exact hD0.1
  · rw [hB]
    change oneTetTriangulation.numTetrahedra + 1 = 2
    omega
  · rw [hB]; exact hD0.2

/-- Concrete instantiation of Theorems 2 & 5 and Corollary 3 on `twoTetTriangulation`
($n = 2, \mathbf{v} = 4, \Delta = 2 \le 9, \mathrm{tw} = 1, p = 0$). -/
theorem twoTetTriangulation_retriIter_and_corollary :
    let B := retriIter (BundledTriangulation3D.ofTri twoTetTriangulation)
    let D := B.tri.inducedHeegaardDiagram
    numRetriSteps twoTetTriangulation.maxValence = 0 ∧
    B = BundledTriangulation3D.ofTri twoTetTriangulation ∧
    B.numTetrahedra = 2 ∧ B.numVertices = 4 ∧ B.maxValence = 2 ∧ B.treewidth = 1 ∧
    D.numVertices = 12 ∧ D.surfaceGenus = 3 ∧ D.treewidth ≤ 23 ∧
    (∀ e, (D.alphaIntersections e).card ≤ 9) ∧
    (∀ t, (D.betaIntersections t).card ≤ 3) ∧
    (D.numVertices : ℝ) ≤
      12 * ((twoTetTriangulation.numTetrahedra : ℝ) +
        (twoTetTriangulation.numVertices : ℝ)) *
        (Real.logb 2 (twoTetTriangulation.maxValence : ℝ)) ^ (5.48 : ℝ) ∧
    (D.surfaceGenus : ℝ) ≤
      2 * ((twoTetTriangulation.numTetrahedra : ℝ) +
        (twoTetTriangulation.numVertices : ℝ)) *
        (Real.logb 2 (twoTetTriangulation.maxValence : ℝ)) ^ (5.48 : ℝ) + 1 ∧
    (D.treewidth : ℝ) <
      12 * ((twoTetTriangulation.treewidth : ℝ) + 1) *
        (Real.logb 2 (twoTetTriangulation.maxValence : ℝ)) ^ (5.17 : ℝ) := by
  obtain ⟨hn, _, _, hv, hΔ⟩ := twoTetTriangulation_counts
  have htw := twoTetTriangulation_treewidth
  have hp : numRetriSteps twoTetTriangulation.maxValence = 0 :=
    numRetriSteps_of_le_nine (by omega)
  have hB : retriIter (BundledTriangulation3D.ofTri twoTetTriangulation) =
      BundledTriangulation3D.ofTri twoTetTriangulation :=
    retriIter_of_le_nine (by change twoTetTriangulation.maxValence ≤ 9; omega)
  obtain ⟨hα, hβ, hDv, hDg, hDtw⟩ := twoTetTriangulation.sparse_heegaard_diagram_corollary
  have hD0 := twoTetTriangulation_heegaard_bounds
  dsimp only
  refine ⟨hp, hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hα, hβ, hDv, hDg, hDtw⟩
  · rw [hB]; exact hn
  · rw [hB]; exact hv
  · rw [hB]; exact hΔ
  · rw [hB]; exact htw
  · rw [hB]; exact hD0.1
  · rw [hB]
    change twoTetTriangulation.numTetrahedra + 1 = 3
    omega
  · rw [hB]; exact hD0.2

private lemma bundled_numVertices_inducedHeegaardDiagram (B : BundledTriangulation3D) :
    B.tri.inducedHeegaardDiagram.numVertices = 6 * B.numTetrahedra :=
  B.tri.numVertices_inducedHeegaardDiagram

/-- Concrete instantiation of Theorems 2 & 5 and Corollary 3 on `tenTetHighValenceS3`
($n = 10, \mathbf{v} = 8, \Delta = 10 > 9$): since `numRetriSteps 10 = 1`, `retriIter` performs one
genuine annulus-regime retriangulation step, reducing maximum edge valence from $10$ to at most $9$
and yielding a sparse Heegaard diagram satisfying all five Corollary 3 bounds. -/
theorem tenTetHighValenceS3_retriIter_and_corollary :
    let B := retriIter (BundledTriangulation3D.ofTri tenTetHighValenceS3)
    let D := B.tri.inducedHeegaardDiagram
    numRetriSteps tenTetHighValenceS3.maxValence = 1 ∧
    B = ⟨tenTetHighValenceS3.RetriTet, tenTetHighValenceS3.retriangulate⟩ ∧
    B.maxValence ≤ 9 ∧
    D.numVertices = 6 * B.numTetrahedra ∧
    D.surfaceGenus = B.numTetrahedra + 1 ∧
    (∀ e, (D.alphaIntersections e).card ≤ 9) ∧
    (∀ t, (D.betaIntersections t).card ≤ 3) ∧
    (D.numVertices : ℝ) ≤
      12 * ((tenTetHighValenceS3.numTetrahedra : ℝ) +
        (tenTetHighValenceS3.numVertices : ℝ)) *
        (Real.logb 2 (tenTetHighValenceS3.maxValence : ℝ)) ^ (5.48 : ℝ) ∧
    (D.surfaceGenus : ℝ) ≤
      2 * ((tenTetHighValenceS3.numTetrahedra : ℝ) +
        (tenTetHighValenceS3.numVertices : ℝ)) *
        (Real.logb 2 (tenTetHighValenceS3.maxValence : ℝ)) ^ (5.48 : ℝ) + 1 ∧
    (D.treewidth : ℝ) <
      12 * ((tenTetHighValenceS3.treewidth : ℝ) + 1) *
        (Real.logb 2 (tenTetHighValenceS3.maxValence : ℝ)) ^ (5.17 : ℝ) := by
  have hΔ : tenTetHighValenceS3.maxValence = 10 := tenTetHighValenceS3_counts.2.2.2.2
  have hp : numRetriSteps tenTetHighValenceS3.maxValence = 1 := by rw [hΔ, numRetriSteps_ten]
  have hB : retriIter (BundledTriangulation3D.ofTri tenTetHighValenceS3) =
      ⟨tenTetHighValenceS3.RetriTet, tenTetHighValenceS3.retriangulate⟩ := by
    rw [retriIter_def, BundledTriangulation3D.ofTri_maxValence, hp, Function.iterate_one]
    exact retriStep_of_gt_nine (by change 9 < tenTetHighValenceS3.maxValence; omega)
  obtain ⟨hmax, _, _, _⟩ := tenTetHighValenceS3.generalalgo_retriangulation
  obtain ⟨hα, hβ, hDv, hDg, hDtw⟩ := tenTetHighValenceS3.sparse_heegaard_diagram_corollary
  exact ⟨hp, hB, hmax,
    bundled_numVertices_inducedHeegaardDiagram
      (retriIter (BundledTriangulation3D.ofTri tenTetHighValenceS3)),
    rfl, hα, hβ, hDv, hDg, hDtw⟩

end ConcreteInstantiations

end Papers.arxiv_2512_05779
