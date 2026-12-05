module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idweep J. Gogoi, J. Buragohain, A. Bharali,
   E. Devi, "On Randić energy of a vertex", arXiv:2509.22539, https://arxiv.org/abs/2509.22539v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.LinearAlgebra.Lagrange

/-!
# Core Definitions and Spectral Expansions for Randić Vertex Energy

This module defines the Randić matrix $R(G)$, total Randić energy $\mathcal{RE}(G)$, matrix
absolute value $|R(G)|$, and Randić vertex energy $\mathcal{RE}_G(v)$ on finite simple graphs,
establishes their isomorphism and disjoint-union invariance, proves the spectral decomposition
formulas for $\mathcal{RE}_G(v)$ and diagonal entries of $R(G)^k$ ($k = 2, 4$), and analyzes the
7-vertex illustrative graph of Example 2.1 in Idweep J. Gogoi, J. Buragohain, A. Bharali, and
E. Devi, *"On Randić energy of a vertex"* (`arXiv:2509.22539v1`).

## Main declarations

- **Core definitions and basic API**: `randicMatrix`, `randicMatrix_def`, `randicMatrix_apply`,
  `randicMatrix_apply_of_adj`, `randicMatrix_apply_self`, `trace_randicMatrix`,
  `isSymm_randicMatrix`, `isHermitian_randicMatrix`, `randicEigenvalues`, `randicEigenvalues_def`,
  `randicEigenvalues_eq_eigenvalues₀`, `randicEigenvalues_antitone`,
  `sum_randicEigenvalues_eq_zero`, `randicEnergy`, `randicEnergy_def`, `randicEnergy_nonneg`,
  `randicEnergy_eq_sum_abs_eigenvalues`, `absRandicMatrix`, `absRandicMatrix_def`,
  `randicVertexEnergy`, `randicVertexEnergy_def`, `degree_pos_of_adj`.
- **Invariance under isomorphisms and disjoint unions**: `Iso.randicMatrix_reindex`,
  `Iso.randicVertexEnergy_eq`, `Iso.randicEnergy_eq`, `randicVertexEnergy_sum_inl`, and
  `randicVertexEnergy_sum_inr`.
- **Spectral representations and higher powers (Section 2)**:
  `randicVertexEnergy_eq_sum_sq_mul_abs`,
  `randicVertexEnergy_eq_sum_eigenvectorUnitary_sq_mul_abs`, `randicVertexEnergy_nonneg`,
  `sum_randicVertexEnergy_eq_randicEnergy`, `randicMatrix_pow_diag_eq_sum_sq_mul_pow`,
  `randicMatrix_sq_diag_eq`, and `randicMatrix_pow_four_diag_eq`.
- **7-vertex graph of Example 2.1**: `exampleSevenGraph`, `exampleSevenGraph_degrees`,
  `one_mem_spectrum_randicMatrix_exampleSevenGraph`,
  `zero_mem_spectrum_randicMatrix_exampleSevenGraph`,
  `neg_half_mem_spectrum_randicMatrix_exampleSevenGraph`,
  `randicVertexEnergy_exampleSevenGraph_zero_eq_two`, and
  `randicVertexEnergy_exampleSevenGraph_four_eq_five`.

## Source correspondence

Corresponds to `Randic_energy_of_a_vertex.tex`
(`arXiv:2509.22539v1`), Sections 1–2:
- Section 1 & Section 2 setup: `randicMatrix`, `randicEnergy`, `absRandicMatrix`,
  `randicVertexEnergy`, `sum_randicVertexEnergy_eq_randicEnergy`.
- Lemma 2.1: `randicVertexEnergy_eq_sum_sq_mul_abs`,
  `randicVertexEnergy_eq_sum_eigenvectorUnitary_sq_mul_abs`.
- Example 2.1: `exampleSevenGraph` and its degree, eigenvalue, and symmetry theorems.
- Lemma 2.2:
  `randicMatrix_pow_diag_eq_sum_sq_mul_pow`, `randicMatrix_sq_diag_eq`,
  `randicMatrix_pow_four_diag_eq`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2509_22539

/-! ### 1. Core Definitions and Basic Properties -/

section CoreDefinitions

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **Randić matrix** $R(G)$ of a finite simple graph $G$, whose $(u, v)$-entry is
$1 / \sqrt{\deg_G(u)\deg_G(v)}$ when $u \sim v$ and $0$ otherwise. -/
noncomputable def randicMatrix : Matrix V V ℝ :=
  G.weightedAdjMatrix SimpleGraph.randicWeight

/-- Definitional expansion of `randicMatrix`. -/
theorem randicMatrix_def :
    randicMatrix G = G.weightedAdjMatrix SimpleGraph.randicWeight := by rfl

/-- Entrywise evaluation of `randicMatrix`. -/
@[simp, grind =]
theorem randicMatrix_apply (u v : V) :
    randicMatrix G u v =
      if G.Adj u v then SimpleGraph.randicWeight (G.degree u) (G.degree v) else 0 :=
  G.weightedAdjMatrix_apply SimpleGraph.randicWeight u v

/-- Explicit entry of `randicMatrix` on adjacent vertices `u` and `v`. -/
theorem randicMatrix_apply_of_adj {u v : V} (hadj : G.Adj u v) :
    randicMatrix G u v = 1 / Real.sqrt ((G.degree u : ℝ) * G.degree v) := by
  simp [hadj, SimpleGraph.randicWeight_def]

/-- Diagonal entries of `randicMatrix` vanish. -/
theorem randicMatrix_apply_self (u : V) : randicMatrix G u u = 0 :=
  G.weightedAdjMatrix_apply_self SimpleGraph.randicWeight u

/-- The trace of `randicMatrix` is `0`. -/
@[simp]
theorem trace_randicMatrix : (randicMatrix G).trace = 0 :=
  G.trace_weightedAdjMatrix SimpleGraph.randicWeight

/-- The Randić matrix `randicMatrix G` is symmetric. -/
theorem isSymm_randicMatrix : (randicMatrix G).IsSymm :=
  G.isSymm_weightedAdjMatrix SimpleGraph.randicWeight SimpleGraph.randicWeight_comm

/-- The Randić matrix `randicMatrix G` is real Hermitian. -/
theorem isHermitian_randicMatrix : (randicMatrix G).IsHermitian :=
  G.isHermitian_weightedAdjMatrix SimpleGraph.randicWeight SimpleGraph.randicWeight_comm

/-- Any vertex incident to an edge has positive degree. -/
theorem degree_pos_of_adj {u v : V} (h : G.Adj u v) : 0 < G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

/-- The ordered real eigenvalues $\lambda_1 \ge \dots \ge \lambda_n$ of `randicMatrix G`. -/
noncomputable def randicEigenvalues [DecidableEq V] : Fin (Fintype.card V) → ℝ :=
  G.weightedAdjEigenvalues SimpleGraph.randicWeight SimpleGraph.randicWeight_comm

/-- Definitional expansion of `randicEigenvalues`. -/
theorem randicEigenvalues_def [DecidableEq V] :
    randicEigenvalues G =
      G.weightedAdjEigenvalues SimpleGraph.randicWeight SimpleGraph.randicWeight_comm := by rfl

/-- The ordered Randić eigenvalues coincide with `(isHermitian_randicMatrix G).eigenvalues₀`. -/
theorem randicEigenvalues_eq_eigenvalues₀ [DecidableEq V] :
    randicEigenvalues G = (isHermitian_randicMatrix G).eigenvalues₀ := by
  rw [randicEigenvalues_def, SimpleGraph.weightedAdjEigenvalues_def]
  rfl

/-- The ordered Randić eigenvalues are antitone (nonincreasing). -/
theorem randicEigenvalues_antitone [DecidableEq V] : Antitone (randicEigenvalues G) :=
  G.weightedAdjEigenvalues_antitone SimpleGraph.randicWeight SimpleGraph.randicWeight_comm

/-- The sum of the ordered Randić eigenvalues is `0`. -/
theorem sum_randicEigenvalues_eq_zero [DecidableEq V] :
    ∑ i : Fin (Fintype.card V), randicEigenvalues G i = 0 :=
  G.sum_weightedAdjEigenvalues_eq_zero SimpleGraph.randicWeight SimpleGraph.randicWeight_comm

/-- The **Randić energy** $\mathcal{RE}(G)$ of a finite simple graph $G$. -/
noncomputable def randicEnergy [DecidableEq V] : ℝ :=
  G.degreeWeightedEnergy SimpleGraph.randicWeight

/-- Definitional expansion of `randicEnergy`. -/
theorem randicEnergy_def [DecidableEq V] :
    randicEnergy G = G.degreeWeightedEnergy SimpleGraph.randicWeight := by rfl

/-- The Randić energy of any finite simple graph is nonnegative. -/
theorem randicEnergy_nonneg [DecidableEq V] : 0 ≤ randicEnergy G :=
  G.degreeWeightedEnergy_nonneg SimpleGraph.randicWeight

/-- The Randić energy equals the sum of absolute values of `randicEigenvalues`. -/
theorem randicEnergy_eq_sum_abs_eigenvalues [DecidableEq V] :
    randicEnergy G = ∑ i : Fin (Fintype.card V), |randicEigenvalues G i| :=
  G.weightedEnergy_eq_sum_weightedAdjEigenvalues SimpleGraph.randicWeight
    SimpleGraph.randicWeight_comm

/-- The matrix absolute value $|R(G)| = (R(G) R(G)^*)^{1/2}$ defined via the continuous
functional calculus `cfc abs (randicMatrix G)`. -/
noncomputable def absRandicMatrix [DecidableEq V] : Matrix V V ℝ :=
  cfc (abs : ℝ → ℝ) (randicMatrix G)

/-- Definitional expansion of `absRandicMatrix`. -/
theorem absRandicMatrix_def [DecidableEq V] :
    absRandicMatrix G = cfc (abs : ℝ → ℝ) (randicMatrix G) := by rfl

/-- The **Randić energy of a vertex** $\mathcal{RE}_G(v) = |R(G)|_{vv}$ for $v \in V(G)$. -/
noncomputable def randicVertexEnergy [DecidableEq V] (v : V) : ℝ :=
  absRandicMatrix G v v

/-- Definitional expansion of `randicVertexEnergy`. -/
theorem randicVertexEnergy_def [DecidableEq V] (v : V) :
    randicVertexEnergy G v = absRandicMatrix G v v := by rfl

end CoreDefinitions

/-! ### 2. Isomorphism and Disjoint-Union Invariance -/

section BasicVertexEnergyAPI

variable {V W : Type*} [Fintype V] [Fintype W]

private lemma cfc_eq_aeval_lagrange [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) (s : Finset ℝ) (hs : spectrum ℝ A ⊆ (s : Set ℝ)) :
    cfc f A = Polynomial.aeval A (Lagrange.interpolate s id f) := by
  rw [← cfc_polynomial (Lagrange.interpolate s id f) A hA.isSelfAdjoint]
  exact cfc_congr fun x hx ↦ (Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hs hx)).symm

private lemma spectrum_subset_image_eigenvalues [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) :
    spectrum ℝ A ⊆ ((Finset.univ.image hA.eigenvalues : Finset ℝ) : Set ℝ) := by
  intro x hx
  rw [hA.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  simp

private lemma cfc_reindex [DecidableEq V] [DecidableEq W] (σ : V ≃ W) (f : ℝ → ℝ)
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    cfc f (Matrix.reindex σ σ A) = Matrix.reindex σ σ (cfc f A) := by
  have hA' : (Matrix.reindex σ σ A).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext u v
    simpa [Matrix.conjTranspose_apply, Matrix.reindex_apply] using
      congrFun (congrFun hA.eq (σ.symm u)) (σ.symm v)
  let s : Finset ℝ := Finset.univ.image hA.eigenvalues ∪ Finset.univ.image hA'.eigenvalues
  have hs : spectrum ℝ A ⊆ (s : Set ℝ) :=
    (spectrum_subset_image_eigenvalues hA).trans (Finset.coe_subset.mpr Finset.subset_union_left)
  have hs' : spectrum ℝ (Matrix.reindex σ σ A) ⊆ (s : Set ℝ) :=
    (spectrum_subset_image_eigenvalues hA').trans
      (Finset.coe_subset.mpr Finset.subset_union_right)
  rw [cfc_eq_aeval_lagrange hA' f s hs', cfc_eq_aeval_lagrange hA f s hs]
  have hmap := DFunLike.congr_fun
    (Polynomial.aeval_algEquiv (Matrix.reindexAlgEquiv ℝ ℝ σ) A) (Lagrange.interpolate s id f)
  simp only [AlgHom.comp_apply, Matrix.coe_reindexAlgEquiv] at hmap
  exact hmap

private lemma aeval_fromBlocks_diag [DecidableEq V] [DecidableEq W]
    (A : Matrix V V ℝ) (B : Matrix W W ℝ) (q : ℝ[X]) :
    Polynomial.aeval (Matrix.fromBlocks A 0 0 B) q =
      Matrix.fromBlocks (Polynomial.aeval A q) 0 0 (Polynomial.aeval B q) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂, Matrix.fromBlocks_add]
  | monomial k a =>
    have hpow : ∀ n : ℕ, (Matrix.fromBlocks A (0 : Matrix V W ℝ) 0 B) ^ n =
        Matrix.fromBlocks (A ^ n) 0 0 (B ^ n) := by
      intro n
      induction n with
      | zero => simp [Matrix.fromBlocks_one]
      | succ n ih => rw [pow_succ, ih, Matrix.fromBlocks_multiply]; simp [pow_succ]
    simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow,
      Matrix.fromBlocks_smul]

private lemma cfc_fromBlocks_diag [DecidableEq V] [DecidableEq W]
    {A : Matrix V V ℝ} {B : Matrix W W ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f : ℝ → ℝ) :
    cfc f (Matrix.fromBlocks A 0 0 B) = Matrix.fromBlocks (cfc f A) 0 0 (cfc f B) := by
  have hAB : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁]
      have hA' := hA.apply i j
      simpa only [star_trivial] using hA'
    · simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply]
    · simp only [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₂₂]
      have hB' := hB.apply i j
      simpa only [star_trivial] using hB'
  let s : Finset ℝ := Finset.univ.image hA.eigenvalues ∪ Finset.univ.image hB.eigenvalues ∪
    Finset.univ.image hAB.eigenvalues
  have hsA : spectrum ℝ A ⊆ (s : Set ℝ) :=
    (spectrum_subset_image_eigenvalues hA).trans
      (Finset.coe_subset.mpr (Finset.subset_union_left.trans Finset.subset_union_left))
  have hsB : spectrum ℝ B ⊆ (s : Set ℝ) :=
    (spectrum_subset_image_eigenvalues hB).trans
      (Finset.coe_subset.mpr (Finset.subset_union_right.trans Finset.subset_union_left))
  have hsAB : spectrum ℝ (Matrix.fromBlocks A 0 0 B) ⊆ (s : Set ℝ) :=
    (spectrum_subset_image_eigenvalues hAB).trans
      (Finset.coe_subset.mpr Finset.subset_union_right)
  rw [cfc_eq_aeval_lagrange hAB f s hsAB, cfc_eq_aeval_lagrange hA f s hsA,
    cfc_eq_aeval_lagrange hB f s hsB, aeval_fromBlocks_diag]

/-- Reindexing `randicMatrix G` along a graph isomorphism `e : G ≃g H` yields `randicMatrix H`. -/
theorem Iso.randicMatrix_reindex {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    Matrix.reindex e.toEquiv e.toEquiv (randicMatrix G) = randicMatrix H :=
  e.weightedAdjMatrix_reindex SimpleGraph.randicWeight

/-- Graph isomorphisms preserve Randić vertex energy. -/
@[simp, grind =]
theorem Iso.randicVertexEnergy_eq [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) :
    randicVertexEnergy H (e v) = randicVertexEnergy G v := by
  rw [randicVertexEnergy_def, randicVertexEnergy_def, absRandicMatrix_def, absRandicMatrix_def,
    ← Iso.randicMatrix_reindex e, cfc_reindex e.toEquiv abs (isHermitian_randicMatrix G),
    Matrix.reindex_apply, Matrix.submatrix_apply]
  exact congrArg (fun u ↦ cfc abs (randicMatrix G) u u) (e.symm_apply_apply v)

/-- Graph isomorphisms preserve total Randić energy. -/
theorem Iso.randicEnergy_eq [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    randicEnergy G = randicEnergy H :=
  e.weightedEnergy_eq SimpleGraph.randicWeight

private lemma degree_sum_inl {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel (G ⊕g H).Adj] (v : V) :
    (G ⊕g H).degree (.inl v) = G.degree v := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl u => ⟨u, (SimpleGraph.sum_adj_inl (H := H)).mp hx⟩
        | .inr w => False.elim (SimpleGraph.not_adj_sum_inl_inr (G := G) (H := H) v w hx)
      invFun := fun ⟨u, hu⟩ ↦ ⟨.inl u, (SimpleGraph.sum_adj_inl (H := H)).mpr hu⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with
        | inl _ => rfl
        | inr w => exact False.elim (SimpleGraph.not_adj_sum_inl_inr (G := G) (H := H) v w hx)
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma degree_sum_inr {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] (w : W) :
    (G ⊕g H).degree (.inr w) = H.degree w := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl v => False.elim (SimpleGraph.not_adj_sum_inl_inr (G := G) (H := H) v w hx.symm)
        | .inr z => ⟨z, (SimpleGraph.sum_adj_inr (G := G)).mp hx⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨.inr z, (SimpleGraph.sum_adj_inr (G := G)).mpr hz⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with
        | inl v => exact False.elim (SimpleGraph.not_adj_sum_inl_inr (G := G) (H := H) v w hx.symm)
        | inr _ => rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma randicMatrix_sum_eq_fromBlocks (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] :
    randicMatrix (G ⊕g H) = Matrix.fromBlocks (randicMatrix G) 0 0 (randicMatrix H) := by
  ext x y
  rcases x with u | u <;> rcases y with v | v
  · simp [randicMatrix_apply, degree_sum_inl]
  · simp [randicMatrix_apply]
  · simp [randicMatrix_apply]
  · simp [randicMatrix_apply, degree_sum_inr]

/-- Randić vertex energy on the left summand of a disjoint union `G ⊕g H` equals that in `G`. -/
@[simp]
theorem randicVertexEnergy_sum_inl [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel (G ⊕g H).Adj] (v : V) :
    randicVertexEnergy (G ⊕g H) (.inl v) = randicVertexEnergy G v := by
  classical
  rw [randicVertexEnergy_def, randicVertexEnergy_def, absRandicMatrix_def, absRandicMatrix_def,
    randicMatrix_sum_eq_fromBlocks,
    cfc_fromBlocks_diag (isHermitian_randicMatrix G) (isHermitian_randicMatrix H) abs,
    Matrix.fromBlocks_apply₁₁]

/-- Randić vertex energy on the right summand of a disjoint union `G ⊕g H` equals that in `H`. -/
@[simp]
theorem randicVertexEnergy_sum_inr [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] (w : W) :
    randicVertexEnergy (G ⊕g H) (.inr w) = randicVertexEnergy H w := by
  classical
  rw [randicVertexEnergy_def, randicVertexEnergy_def, absRandicMatrix_def, absRandicMatrix_def,
    randicMatrix_sum_eq_fromBlocks,
    cfc_fromBlocks_diag (isHermitian_randicMatrix G) (isHermitian_randicMatrix H) abs,
    Matrix.fromBlocks_apply₂₂]

end BasicVertexEnergyAPI

/-! ### 3. Spectral Expansions and Higher-Power Diagonal Formulas (Section 2) -/

section SpectralAndPowers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Evaluation of a polynomial on an orthogonally diagonalized real symmetric matrix. -/
theorem aeval_orth_conj_diagonal {Y : Matrix V V ℝ} (hY : Y * Yᵀ = 1) (lam : V → ℝ)
    (q : ℝ[X]) :
    Polynomial.aeval (Y * Matrix.diagonal lam * Yᵀ) q =
      Y * Matrix.diagonal (fun j ↦ q.eval (lam j)) * Yᵀ := by
  have hYt : Yᵀ * Y = 1 := mul_eq_one_comm.mp hY
  have hpow : ∀ k : ℕ,
      (Y * Matrix.diagonal lam * Yᵀ) ^ k = Y * Matrix.diagonal (fun j ↦ lam j ^ k) * Yᵀ := by
    intro k
    induction k with
    | zero => simp [Matrix.diagonal_one, hY]
    | succ k ih =>
      calc
        (Y * Matrix.diagonal lam * Yᵀ) ^ (k + 1)
            = (Y * Matrix.diagonal lam * Yᵀ) ^ k * (Y * Matrix.diagonal lam * Yᵀ) := pow_succ _ k
        _ = (Y * Matrix.diagonal (fun j ↦ lam j ^ k) * Yᵀ) *
              (Y * Matrix.diagonal lam * Yᵀ) := by rw [ih]
        _ = Y * (Matrix.diagonal (fun j ↦ lam j ^ k) * ((Yᵀ * Y) * Matrix.diagonal lam)) * Yᵀ := by
              simp only [Matrix.mul_assoc]
        _ = Y * (Matrix.diagonal (fun j ↦ lam j ^ k) * Matrix.diagonal lam) * Yᵀ := by
              rw [hYt, Matrix.one_mul]
        _ = Y * Matrix.diagonal (fun j ↦ lam j ^ (k + 1)) * Yᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, hpow]
    ext i j
    simp only [Polynomial.eval_monomial, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Spectral expansion of vertex energy: for any orthogonal matrix `Y : Matrix V V ℝ` (`Y * Yᵀ = 1`)
diagonalizing `randicMatrix G = Y * Matrix.diagonal lam * Yᵀ`, the Randić energy of vertex `v`
equals `∑ j, (Y v j) ^ 2 * |lam j|`. -/
theorem randicVertexEnergy_eq_sum_sq_mul_abs {Y : Matrix V V ℝ} (hY : Y * Yᵀ = 1)
    {lam : V → ℝ} (hR : randicMatrix G = Y * Matrix.diagonal lam * Yᵀ) (v : V) :
    randicVertexEnergy G v = ∑ j : V, (Y v j) ^ 2 * |lam j| := by
  let s : Finset ℝ :=
    Finset.univ.image (isHermitian_randicMatrix G).eigenvalues ∪ Finset.univ.image lam
  let q : ℝ[X] := Lagrange.interpolate s id abs
  have hs : spectrum ℝ (randicMatrix G) ⊆ (s : Set ℝ) :=
    (spectrum_subset_image_eigenvalues (isHermitian_randicMatrix G)).trans
      (Finset.coe_subset.mpr Finset.subset_union_left)
  have hmem : ∀ j : V, lam j ∈ (s : Set ℝ) := fun j ↦
    Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hcfc : absRandicMatrix G = Y * Matrix.diagonal (fun j ↦ |lam j|) * Yᵀ := by
    rw [absRandicMatrix_def,
      cfc_eq_aeval_lagrange (isHermitian_randicMatrix G) abs s hs,
      hR, aeval_orth_conj_diagonal hY lam q]
    refine congrArg (· * Yᵀ) (congrArg (Y * ·) (congrArg Matrix.diagonal (funext fun j ↦ ?_)))
    exact Lagrange.eval_interpolate_at_node abs (Set.injOn_id _) (hmem j)
  rw [randicVertexEnergy_def, hcfc]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Specialization of `randicVertexEnergy_eq_sum_sq_mul_abs` to the canonical spectral
decomposition `(isHermitian_randicMatrix G).eigenvectorUnitary` and
`(isHermitian_randicMatrix G).eigenvalues`. -/
theorem randicVertexEnergy_eq_sum_eigenvectorUnitary_sq_mul_abs (v : V) :
    randicVertexEnergy G v =
      ∑ j : V,
        ((isHermitian_randicMatrix G).eigenvectorUnitary.1 v j) ^ 2 *
          |(isHermitian_randicMatrix G).eigenvalues j| := by
  let hH : (randicMatrix G).IsHermitian := isHermitian_randicMatrix G
  have hY : (hH.eigenvectorUnitary : Matrix V V ℝ) *
      (hH.eigenvectorUnitary : Matrix V V ℝ)ᵀ = 1 := by
    have hu := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hR : randicMatrix G = (hH.eigenvectorUnitary : Matrix V V ℝ) *
      Matrix.diagonal hH.eigenvalues * (hH.eigenvectorUnitary : Matrix V V ℝ)ᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  exact randicVertexEnergy_eq_sum_sq_mul_abs G hY hR v

/-- Every vertex has nonnegative Randić vertex energy. -/
theorem randicVertexEnergy_nonneg (v : V) : 0 ≤ randicVertexEnergy G v := by
  rw [randicVertexEnergy_eq_sum_eigenvectorUnitary_sq_mul_abs]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _)

/-- **Partition of Randić energy across vertices**: summing `randicVertexEnergy G v` over all
vertices `v : V` yields the total Randić energy `randicEnergy G`. -/
theorem sum_randicVertexEnergy_eq_randicEnergy :
    ∑ v : V, randicVertexEnergy G v = randicEnergy G := by
  let hH : (randicMatrix G).IsHermitian := isHermitian_randicMatrix G
  have hY : (hH.eigenvectorUnitary : Matrix V V ℝ)ᵀ *
      (hH.eigenvectorUnitary : Matrix V V ℝ) = 1 := by
    have hu := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hcol : ∀ j : V, ∑ v : V, ((hH.eigenvectorUnitary : Matrix V V ℝ) v j) ^ 2 = 1 := fun j ↦ by
    have hjj := congrFun (congrFun hY j) j
    simpa [Matrix.mul_apply, sq] using hjj
  calc
    ∑ v : V, randicVertexEnergy G v
        = ∑ v : V, ∑ j : V, ((hH.eigenvectorUnitary : Matrix V V ℝ) v j) ^ 2 *
            |hH.eigenvalues j| :=
          Finset.sum_congr rfl fun v _ ↦ randicVertexEnergy_eq_sum_eigenvectorUnitary_sq_mul_abs G v
    _ = ∑ j : V, (∑ v : V, ((hH.eigenvectorUnitary : Matrix V V ℝ) v j) ^ 2) *
          |hH.eigenvalues j| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j : V, |hH.eigenvalues j| :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hcol j, one_mul]
    _ = randicEnergy G := by
          rw [randicEnergy_def, G.weightedEnergy_eq_energy_of_symm SimpleGraph.randicWeight
            SimpleGraph.randicWeight_comm]
          exact hH.energy_def.symm

/-- Spectral expansion of diagonal entries of matrix powers: for any orthogonal matrix
`Y : Matrix V V ℝ` (`Y * Yᵀ = 1`) with `randicMatrix G = Y * Matrix.diagonal lam * Yᵀ`, the
`(v, v)` entry of `(randicMatrix G) ^ k` equals `∑ j, (Y v j) ^ 2 * lam j ^ k`. -/
theorem randicMatrix_pow_diag_eq_sum_sq_mul_pow {Y : Matrix V V ℝ} (hY : Y * Yᵀ = 1)
    {lam : V → ℝ} (hR : randicMatrix G = Y * Matrix.diagonal lam * Yᵀ) (k : ℕ) (v : V) :
    ((randicMatrix G) ^ k) v v = ∑ j : V, (Y v j) ^ 2 * lam j ^ k := by
  have hpow : (randicMatrix G) ^ k = Y * Matrix.diagonal (fun j ↦ lam j ^ k) * Yᵀ := by
    simpa [hR] using aeval_orth_conj_diagonal hY lam (Polynomial.monomial k (1 : ℝ))
  rw [hpow]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma randicMatrix_sq_apply (v u : V) :
    ((randicMatrix G) ^ 2) v u =
      (1 / Real.sqrt ((G.degree v : ℝ) * G.degree u)) *
        ∑ w ∈ G.neighborFinset v ∩ G.neighborFinset u, (1 / (G.degree w : ℝ)) := by
  rw [sq, Matrix.mul_apply]
  have hfilt :
      ∑ w : V, randicMatrix G v w * randicMatrix G w u =
        ∑ w ∈ G.neighborFinset v ∩ G.neighborFinset u,
          randicMatrix G v w * randicMatrix G w u := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    intro w _ hw
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      not_and_or] at hw
    rcases hw with hvw | huw
    · simp [randicMatrix_apply, hvw]
    · have hwu : ¬ G.Adj w u := fun h ↦ huw h.symm
      simp [randicMatrix_apply, hwu]
  rw [hfilt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
  have hdv : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr (degree_pos_of_adj G hw.1)
  have hdu : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (degree_pos_of_adj G hw.2)
  have hdw : (0 : ℝ) < G.degree w := Nat.cast_pos.mpr (degree_pos_of_adj G hw.1.symm)
  rw [randicMatrix_apply_of_adj G hw.1, randicMatrix_apply_of_adj G hw.2.symm,
    Real.sqrt_mul hdv.le, Real.sqrt_mul hdw.le, Real.sqrt_mul hdv.le]
  have hsq : Real.sqrt (G.degree w) * Real.sqrt (G.degree w) = (G.degree w : ℝ) :=
    Real.mul_self_sqrt hdw.le
  field_simp [(Real.sqrt_pos.mpr hdv).ne', (Real.sqrt_pos.mpr hdu).ne',
    (Real.sqrt_pos.mpr hdw).ne']
  linarith [hsq]

/-- Diagonal entry of `R(G) ^ 2`:
`(R(G)^2)_{vv} = (1 / d_v) * ∑_{u ~ v} (1 / d_u)`. -/
theorem randicMatrix_sq_diag_eq (v : V) :
    ((randicMatrix G) ^ 2) v v =
      (1 / (G.degree v : ℝ)) * ∑ u ∈ G.neighborFinset v, (1 / (G.degree u : ℝ)) := by
  rw [randicMatrix_sq_apply, Finset.inter_self,
    Real.sqrt_mul_self (Nat.cast_nonneg (G.degree v))]

/-- Diagonal entry of `R(G) ^ 4`:
`(R(G)^4)_{vv} = ∑_{u ∈ V} (1 / (d_v d_u)) * (∑_{w ~ v, u} (1 / d_w))^2`. -/
theorem randicMatrix_pow_four_diag_eq (v : V) :
    ((randicMatrix G) ^ 4) v v =
      ∑ u : V,
        (1 / ((G.degree v : ℝ) * G.degree u)) *
          (∑ w ∈ G.neighborFinset v ∩ G.neighborFinset u, (1 / (G.degree w : ℝ))) ^ 2 := by
  have h4 : (randicMatrix G) ^ 4 = (randicMatrix G) ^ 2 * (randicMatrix G) ^ 2 := by
    rw [← pow_add]
  rw [h4, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsymm : ((randicMatrix G) ^ 2) u v = ((randicMatrix G) ^ 2) v u :=
    congrFun (congrFun ((isSymm_randicMatrix G).pow 2) v) u
  rw [hsymm, randicMatrix_sq_apply]
  have hsq :
      (Real.sqrt ((G.degree v : ℝ) * G.degree u)) ^ 2 = (G.degree v : ℝ) * G.degree u :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  calc
    ((1 / Real.sqrt ((G.degree v : ℝ) * G.degree u)) *
        ∑ w ∈ G.neighborFinset v ∩ G.neighborFinset u, (1 / (G.degree w : ℝ))) *
      ((1 / Real.sqrt ((G.degree v : ℝ) * G.degree u)) *
        ∑ w ∈ G.neighborFinset v ∩ G.neighborFinset u, (1 / (G.degree w : ℝ)))
        = (1 / (Real.sqrt ((G.degree v : ℝ) * G.degree u)) ^ 2) *
            (∑ w ∈ G.neighborFinset v ∩ G.neighborFinset u, (1 / (G.degree w : ℝ))) ^ 2 := by ring
    _ = (1 / ((G.degree v : ℝ) * G.degree u)) *
          (∑ w ∈ G.neighborFinset v ∩ G.neighborFinset u, (1 / (G.degree w : ℝ))) ^ 2 := by
          rw [hsq]

end SpectralAndPowers

/-! ### 4. Seven-Vertex Graph of Example 2.1 -/

section ExampleSevenGraph

/-- Adjacency predicate for the 7-vertex illustrative graph. -/
@[expose] def exampleSevenAdj (i j : Fin 7) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => true
  | 1, 2 | 2, 1 => true
  | 2, 3 | 3, 2 => true
  | 1, 3 | 3, 1 => true
  | 0, 3 | 3, 0 => true
  | 3, 4 | 4, 3 => true
  | 4, 5 | 5, 4 => true
  | 3, 5 | 5, 3 => true
  | 3, 6 | 6, 3 => true
  | _, _ => false

/-- The 7-vertex, 9-edge illustrative simple graph with vertices `0..6` (corresponding to
$v_1,\dots,v_7$) and edges `{0,1}, {1,2}, {2,3}, {1,3}, {0,3}, {3,4}, {4,5}, {3,5}, {3,6}`. -/
@[expose] def exampleSevenGraph : SimpleGraph (Fin 7) where
  Adj i j := exampleSevenAdj i j = true
  symm := ⟨fun i j ↦ by revert i j; decide⟩
  loopless := ⟨fun i ↦ by revert i; decide⟩

/-- Adjacency characterization of `exampleSevenGraph`. -/
@[simp]
theorem exampleSevenGraph_adj (i j : Fin 7) :
    exampleSevenGraph.Adj i j ↔ exampleSevenAdj i j = true := Iff.rfl

/-- Decidable adjacency instance for `exampleSevenGraph`. -/
instance instDecidableRelExampleSevenGraphAdj : DecidableRel exampleSevenGraph.Adj :=
  fun i j ↦ instDecidableEqBool (exampleSevenAdj i j) true

/-- Vertex degrees of `exampleSevenGraph`: `(2, 3, 2, 6, 2, 2, 1)`. -/
theorem exampleSevenGraph_degrees :
    exampleSevenGraph.degree 0 = 2 ∧
      exampleSevenGraph.degree 1 = 3 ∧
      exampleSevenGraph.degree 2 = 2 ∧
      exampleSevenGraph.degree 3 = 6 ∧
      exampleSevenGraph.degree 4 = 2 ∧
      exampleSevenGraph.degree 5 = 2 ∧
      exampleSevenGraph.degree 6 = 1 := by
  decide

private lemma mem_spectrum_of_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {μ : ℝ} {x : n → ℝ} (hx : x ≠ 0) (heig : M *ᵥ x = μ • x) :
    μ ∈ spectrum ℝ M := by
  rw [spectrum.mem_iff]
  intro hunit
  have hzero : (algebraMap ℝ (Matrix n n ℝ) μ - M) *ᵥ x = 0 := by
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, heig, sub_self]
  obtain ⟨u, hu⟩ := hunit
  rw [← hu] at hzero
  have hinv := congrArg ((↑u⁻¹ : Matrix n n ℝ) *ᵥ ·) hzero
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact hx hinv

private lemma exampleSeven_mulVec_eq (x : Fin 7 → ℝ) (μ : ℝ)
    (h : ∀ i : Fin 7,
      (∑ j : Fin 7,
        (if exampleSevenAdj i j = true then
          SimpleGraph.randicWeight (exampleSevenGraph.degree i) (exampleSevenGraph.degree j)
        else 0) * x j) = μ * x i) :
    randicMatrix exampleSevenGraph *ᵥ x = μ • x := by
  ext i
  simpa [Matrix.mulVec, dotProduct, randicMatrix_apply, exampleSevenGraph_adj] using h i

private lemma exampleSeven_mulVec_one_row (i : Fin 7) :
    (∑ j : Fin 7,
      (if exampleSevenAdj i j = true then
        SimpleGraph.randicWeight (exampleSevenGraph.degree i) (exampleSevenGraph.degree j)
      else 0) * Real.sqrt (exampleSevenGraph.degree j)) =
      1 * Real.sqrt (exampleSevenGraph.degree i) := by
  rcases exampleSevenGraph_degrees with ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hne3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  fin_cases i
  · simp [Fin.sum_univ_succ, exampleSevenAdj, SimpleGraph.randicWeight_def, hd0, hd1, hd3]
    field_simp [hne2, hne3]; nlinarith [h2, h3]
  · simp [Fin.sum_univ_succ, exampleSevenAdj, SimpleGraph.randicWeight_def, hd0, hd1, hd2, hd3]
    field_simp [hne2, hne3]; nlinarith [h2, h3]
  · simp [Fin.sum_univ_succ, exampleSevenAdj, SimpleGraph.randicWeight_def, hd1, hd2, hd3]
    field_simp [hne2, hne3]; nlinarith [h2, h3]
  · simp [Fin.sum_univ_succ, exampleSevenAdj, SimpleGraph.randicWeight_def,
      hd0, hd1, hd2, hd3, hd4, hd5, hd6]
    field_simp [hne2, hne3]; nlinarith [h2, h3, h6]
  · simp [Fin.sum_univ_succ, exampleSevenAdj, SimpleGraph.randicWeight_def, hd3, hd4, hd5]
    field_simp [hne2, hne3]; nlinarith [h2, h3]
  · simp [Fin.sum_univ_succ, exampleSevenAdj, SimpleGraph.randicWeight_def, hd3, hd4, hd5]
    field_simp [hne2, hne3]; nlinarith [h2, h3]
  · simp [Fin.sum_univ_succ, exampleSevenAdj, SimpleGraph.randicWeight_def, hd3, hd6]

/-- `1` is an eigenvalue of `randicMatrix exampleSevenGraph`. -/
theorem one_mem_spectrum_randicMatrix_exampleSevenGraph :
    (1 : ℝ) ∈ spectrum ℝ (randicMatrix exampleSevenGraph) := by
  let x : Fin 7 → ℝ := fun i ↦ Real.sqrt (exampleSevenGraph.degree i)
  have hx : x ≠ 0 := fun h0 ↦ by
    have h6 := congrFun h0 6
    simp [x, exampleSevenGraph_degrees.2.2.2.2.2.2] at h6
  exact mem_spectrum_of_mulVec_eq_smul hx (exampleSeven_mulVec_eq x 1 exampleSeven_mulVec_one_row)

/-- `0` is an eigenvalue of `randicMatrix exampleSevenGraph` (from the false twins `0` and `2`). -/
theorem zero_mem_spectrum_randicMatrix_exampleSevenGraph :
    (0 : ℝ) ∈ spectrum ℝ (randicMatrix exampleSevenGraph) := by
  let x : Fin 7 → ℝ := ![1, 0, -1, 0, 0, 0, 0]
  have hx : x ≠ 0 := fun h0 ↦ by simpa [x] using congrFun h0 0
  refine mem_spectrum_of_mulVec_eq_smul hx (exampleSeven_mulVec_eq x 0 fun i ↦ ?_)
  rcases exampleSevenGraph_degrees with ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩
  fin_cases i <;>
    simp [x, Fin.sum_univ_succ, exampleSevenAdj, SimpleGraph.randicWeight_def,
      hd0, hd1, hd2, hd3, hd4, hd5, hd6]

/-- `-1 / 2` is an eigenvalue of `randicMatrix exampleSevenGraph` (from the true twins `4` and
`5`). -/
theorem neg_half_mem_spectrum_randicMatrix_exampleSevenGraph :
    (-1 / 2 : ℝ) ∈ spectrum ℝ (randicMatrix exampleSevenGraph) := by
  let x : Fin 7 → ℝ := ![0, 0, 0, 0, 1, -1, 0]
  have hx : x ≠ 0 := fun h0 ↦ by simpa [x] using congrFun h0 4
  refine mem_spectrum_of_mulVec_eq_smul hx (exampleSeven_mulVec_eq x (-1 / 2) fun i ↦ ?_)
  rcases exampleSevenGraph_degrees with ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩
  have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  fin_cases i <;>
    simp [x, Fin.sum_univ_succ, exampleSevenAdj, SimpleGraph.randicWeight_def,
      hd0, hd1, hd2, hd3, hd4, hd5, hd6, hinv2] <;>
    norm_num

/-- Graph automorphism of `exampleSevenGraph` swapping vertices `0` and `2`. -/
def exampleSevenAutZeroTwo : exampleSevenGraph ≃g exampleSevenGraph where
  toEquiv := Equiv.swap 0 2
  map_rel_iff' {a b} := by simp only [exampleSevenGraph_adj]; revert a b; decide

/-- Graph automorphism of `exampleSevenGraph` swapping vertices `4` and `5`. -/
def exampleSevenAutFourFive : exampleSevenGraph ≃g exampleSevenGraph where
  toEquiv := Equiv.swap 4 5
  map_rel_iff' {a b} := by simp only [exampleSevenGraph_adj]; revert a b; decide

/-- Vertices `0` and `2` of `exampleSevenGraph` have equal Randić vertex energy. -/
theorem randicVertexEnergy_exampleSevenGraph_zero_eq_two :
    randicVertexEnergy exampleSevenGraph 0 = randicVertexEnergy exampleSevenGraph 2 := by
  simpa [exampleSevenAutZeroTwo] using (Iso.randicVertexEnergy_eq exampleSevenAutZeroTwo 0).symm

/-- Vertices `4` and `5` of `exampleSevenGraph` have equal Randić vertex energy. -/
theorem randicVertexEnergy_exampleSevenGraph_four_eq_five :
    randicVertexEnergy exampleSevenGraph 4 = randicVertexEnergy exampleSevenGraph 5 := by
  simpa [exampleSevenAutFourFive] using (Iso.randicVertexEnergy_eq exampleSevenAutFourFive 4).symm

end ExampleSevenGraph

end Papers.arxiv_2509_22539
