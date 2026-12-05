module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Vu Anh, Mehmet Dik, Nguyen Viet Anh,
   "Lipschitz Bounds for Persistent Laplacian Eigenvalues under One-Simplex Insertions",
   arXiv:2506.21352 (v1), https://arxiv.org/abs/2506.21352. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2506_21352.SimplexInsertion

import Papers.arxiv_2506_21352.MatrixPerturbation
import Papers.arxiv_2506_21352.RankOneDecomposition
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral Interlacing and Lipschitz Bounds for Up-Persistent Laplacians

Main spectral perturbation theorems for up-persistent Laplacians `Δ_k^K` and ambient
up-Laplacians `L_k^{\mathrm{up}}(K)` under single-simplex and batch-simplex insertions:

1. **Zero-padded spectrum & dimension-jump interlacing**:
   when `∂_{k+1} σ ∉ U_k(K)`, the ascending eigenvalues of `Δ_k^{K'}` interlace
   `zeroPadUpEigenvalues K k = (0, λ₀(Δ_k^K), ..., λ_{m-1}(Δ_k^K))` (Lemma 3.3).
2. **Main Theorem (repaired quadratic, square-root, and low-dimensional forms — Theorem 3.1)**:
   - **Sharp quadratic eigenvalue bound**: inserting a `(k + 1)`-simplex `σ ∉ K` shifts every
     ascending eigenvalue of `Δ_k^K` (and of `L_k^{\mathrm{up}}(K)`) by an amount in
     `[0, ‖∂_{k+1} σ‖₂²] = [0, k + 2]`.
   - **Sharp linear square-root (singular value) Lipschitz bound**:
     `|√(λ_j(Δ_k^{K'})) - √(λ_j(diag(Δ_k^K, 0)))| ≤ ‖∂_{k+1} σ‖₂ = √(k + 2)` (and similarly on
     `U_k(K)` when `∂_{k+1} σ ∈ U_k(K)`, and on `L_k^{\mathrm{up}}(K)`).
   - **Low-dimensional linear `2 ‖∂_{k+1} σ‖₂` specialization (`k ≤ 2`, i.e., `dim σ ≤ 3`)**:
     for edges (`k = 0`), triangles (`k = 1`), and tetrahedra (`k = 2`),
     `|λ_j(Δ_k^{K'}) - λ_j| ≤ 2 ‖∂_{k+1} σ‖₂` holds verbatim.
3. **Ambient single-step and `t`-step batch extensions** (Section 3.4).

## Main declarations

- `Papers.arxiv_2506_21352.zeroPadUpEigenvalues`,
  `Papers.arxiv_2506_21352.zeroPadUpEigenvalues_nonneg`.
- `Papers.arxiv_2506_21352.upEigenvalues_insertSimplex_interlaces`,
  `Papers.arxiv_2506_21352.upEigenvalues_insertSimplex_sub_le_of_notMem`,
  `Papers.arxiv_2506_21352.upEigenvalues_insertSimplex_sub_le_of_mem`.
- `Papers.arxiv_2506_21352.abs_sqrt_upEigenvalues_insertSimplex_sub_le_of_notMem`,
  `Papers.arxiv_2506_21352.abs_sqrt_upEigenvalues_insertSimplex_sub_le_of_mem`,
  `Papers.arxiv_2506_21352.abs_upEigenvalues_insertSimplex_sub_le_two_mul_norm_of_le_two`,
  `Papers.arxiv_2506_21352.abs_upEigenvalues_insertSimplex_sub_le_two_mul_norm_of_le_two_of_mem`.
- `Papers.arxiv_2506_21352.ambientUpEigenvalues_insertSimplex_sub_le`,
  `Papers.arxiv_2506_21352.abs_sqrt_ambientUpEigenvalues_insertSimplex_sub_le`,
  `Papers.arxiv_2506_21352.ambientUpEigenvalues_insertSimplex_batch_sub_le`,
  `Papers.arxiv_2506_21352.abs_sqrt_ambientUpEigenvalues_insertSimplex_batch_sub_le`.

## Source correspondence

- `main.tex` (`arXiv:2506.21352v1`):
  - Lemma 3.3 (`\label{lem:interlace}`, lines 399–482):
    `upEigenvalues_insertSimplex_interlaces`.
  - Theorem 3.1 (`\label{thm:lipschitz}`, lines 257–270 & 618–654, repaired):
    `upEigenvalues_insertSimplex_sub_le_of_notMem`,
    `upEigenvalues_insertSimplex_sub_le_of_mem`,
    `abs_sqrt_upEigenvalues_insertSimplex_sub_le_of_notMem`,
    `abs_sqrt_upEigenvalues_insertSimplex_sub_le_of_mem`,
    `abs_upEigenvalues_insertSimplex_sub_le_two_mul_norm_of_le_two`,
    `abs_upEigenvalues_insertSimplex_sub_le_two_mul_norm_of_le_two_of_mem`.
  - Section 3.4 (`\label{ss:discuss}`, lines 672–678):
    `ambientUpEigenvalues_insertSimplex_batch_sub_le`,
    `abs_sqrt_ambientUpEigenvalues_insertSimplex_batch_sub_le`.

## Formalization Notes

- Theorem 3.1 states `|λ_j^{K'}(r) - λ_j^K(r)| ≤ 2 ‖∂σ‖₂` for all
  simplex dimensions and eigen-indices. Because Lemma 3.5 omitted the
  square root on the left-hand side, the universally valid bounds are
  `0 ≤ λ_j(Δ_k^{K'}) - λ_j(diag(Δ_k^K, 0)) ≤ ‖∂_{k+1} σ‖₂² = k + 2` and
  `|√(λ_j(Δ_k^{K'})) - √(λ_j(diag(Δ_k^K, 0)))| ≤ ‖∂_{k+1} σ‖₂ = √(k + 2)`. The linear bound
  `2 ‖∂_{k+1} σ‖₂` holds whenever `k ≤ 2` (simplices of dimension `≤ 3`), which covers all edges,
  triangles, and tetrahedra.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_21352

open scoped BigOperators InnerProductSpace Matrix
open AbstractSimplicialComplex Matrix

/-! ### 1. Up-Persistent Laplacian Interlacing and Repaired Lipschitz Bounds -/

section UpPersistentBounds

variable {V : Type*} [LinearOrder V] (K : AbstractSimplicialComplex V)
  [Finite (TauCeti.SetLike.Face K)]

/-- Zero-padded ascending spectrum `(0, λ₀(Δ_k^K), ..., λ_{m - 1}(Δ_k^K))` of length `m + 1`
associated with `diag(Δ_k^K, 0)`. -/
noncomputable def zeroPadUpEigenvalues (k : ℕ) : Fin (upDim K k + 1) → ℝ :=
  Fin.cases 0 (upEigenvalues K k)

/-- Definitional equation for `zeroPadUpEigenvalues`. -/
theorem zeroPadUpEigenvalues_def (k : ℕ) (j : Fin (upDim K k + 1)) :
    zeroPadUpEigenvalues K k j = Fin.cases 0 (upEigenvalues K k) j := rfl

/-- The first entry of `zeroPadUpEigenvalues K k` is `0`. -/
@[simp, grind =]
theorem zeroPadUpEigenvalues_zero (k : ℕ) : zeroPadUpEigenvalues K k 0 = 0 := rfl

/-- The `(j + 1)`-st entry of `zeroPadUpEigenvalues K k` is `upEigenvalues K k j`. -/
@[simp, grind =]
theorem zeroPadUpEigenvalues_succ (k : ℕ) (j : Fin (upDim K k)) :
    zeroPadUpEigenvalues K k j.succ = upEigenvalues K k j := rfl

/-- Every entry of `zeroPadUpEigenvalues K k` is nonnegative. -/
theorem zeroPadUpEigenvalues_nonneg (k : ℕ) (j : Fin (upDim K k + 1)) :
    0 ≤ zeroPadUpEigenvalues K k j := by
  induction j using Fin.cases with
  | zero => simp
  | succ i => exact upEigenvalues_nonneg K k i

private lemma zeroPadUpEigenvalues_eq_eigenvaluesInc {k m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ (upImageSubmodule K k)) (j : Fin (m + 1)) :
    let hm : upDim K k = m := by
      rw [upDim_def, Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]
    let hM_psd := posSemidef_upLaplacianMatrix K k b
    (isHermitian_zeroPadMatrix hM_psd.isHermitian).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (m + 1)).symm j) =
      zeroPadUpEigenvalues K k (Fin.cast (by rw [hm]) j) := by
  intro hm hM_psd
  induction j using Fin.cases with
  | zero =>
    have hcast0 : (Fin.cast (Fintype.card_fin (m + 1)).symm (0 : Fin (m + 1))) =
        ⟨0, by simp⟩ := Fin.ext rfl
    have hcast0' : (Fin.cast (by rw [hm]) (0 : Fin (m + 1))) = (0 : Fin (upDim K k + 1)) :=
      Fin.ext rfl
    rw [hcast0, hcast0', eigenvaluesInc_zeroPadMatrix_zero hM_psd, zeroPadUpEigenvalues_zero]
  | succ i =>
    have hcast_s : (Fin.cast (Fintype.card_fin (m + 1)).symm i.succ) =
        ⟨i.1 + 1, by simp⟩ := Fin.ext rfl
    have hcast_s' : ∀ h : m + 1 = upDim K k + 1,
        Fin.cast h i.succ = (Fin.cast (by omega : m = upDim K k) i).succ :=
      fun _ ↦ Fin.ext rfl
    rw [hcast_s, eigenvaluesInc_zeroPadMatrix_succ hM_psd i,
      eigenvaluesInc_upLaplacianMatrix K k b i, hcast_s' _, zeroPadUpEigenvalues_succ]

private def canonicalUpBasis (k : ℕ) :
    OrthonormalBasis (Fin (upDim K k)) ℝ (upImageSubmodule K k) :=
  (stdOrthonormalBasis ℝ (upImageSubmodule K k)).reindex (finCongr rfl)

/-- **Up-persistent Laplacian dimension-jump interlacing**: when `∂_{k + 1} σ ∉ U_k(K)`, the
ascending eigenvalues of `Δ_k^{K'}` interlace `zeroPadUpEigenvalues K k`:
`zeroPadUpEigenvalues K k j.castSucc ≤ λ_j(Δ_k^{K'}) ≤ zeroPadUpEigenvalues K k j.succ`. -/
theorem upEigenvalues_insertSimplex_interlaces {k : ℕ} (σ : Finset V) (hcard : σ.card = k + 2)
    (hnotMem : σ ∉ K) (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K)
    (hu : boundaryChain K σ hcard hfaces ∉ upImageSubmodule K k) :
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex K σ hσ hfaces
    ∃ hdim : upDim K' k = upDim K k + 1,
      ∀ j : Fin (upDim K k),
        zeroPadUpEigenvalues K k j.castSucc ≤
          upEigenvalues K' k (Fin.cast hdim.symm j.castSucc) ∧
        upEigenvalues K' k (Fin.cast hdim.symm j.castSucc) ≤
          zeroPadUpEigenvalues K k j.succ := by
  intro hσ K'
  let b := canonicalUpBasis K k
  obtain ⟨hdim, b', uCoord, _, hmat⟩ :=
    insertSimplex_upPersistentLaplacian_matrix_of_notMem K σ hcard hnotMem hfaces hu b
  refine ⟨hdim, fun j ↦ ?_⟩
  let hA := isHermitian_zeroPadMatrix (posSemidef_upLaplacianMatrix K k b).isHermitian
  let hB := hA.add (isHermitian_vecMulVec_self uCoord)
  have hinter := interlaces_of_add_vecMulVec hA uCoord j
  have hB_eq : upEigenvalues K' k (Fin.cast hdim.symm j.castSucc) =
      hB.eigenvaluesInc ⟨j.1, by simp⟩ := by
    have heig' := eigenvaluesInc_upLaplacianMatrix K' k b' j.castSucc
    have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hmat
      (isHermitian_upLaplacianMatrix K' k b') hB
    have hcast1 : ∀ h : upDim K k + 1 = upDim K' k,
        Fin.cast h j.castSucc = Fin.cast hdim.symm j.castSucc := fun _ ↦ Fin.ext rfl
    have hcast2 : (Fin.cast (Fintype.card_fin (upDim K k + 1)).symm j.castSucc) =
        ⟨j.1, by simp⟩ := Fin.ext rfl
    rw [hcast1 _] at heig'
    rw [← heig', hcongr, hcast2]
  have hA0 : hA.eigenvaluesInc ⟨j.1, by simp⟩ = zeroPadUpEigenvalues K k j.castSucc :=
    zeroPadUpEigenvalues_eq_eigenvaluesInc K b j.castSucc
  have hA1 : hA.eigenvaluesInc ⟨j.1 + 1, by simp⟩ = zeroPadUpEigenvalues K k j.succ :=
    zeroPadUpEigenvalues_eq_eigenvaluesInc K b j.succ
  rw [hB_eq, ← hA0, ← hA1]
  exact hinter

/-- **Main Theorem (repaired quadratic eigenvalue bound, `∂_{k + 1} σ ∉ U_k(K)`)**: inserting a
`(k + 1)`-simplex `σ ∉ K` with `∂_{k + 1} σ ∉ U_k(K)` shifts every ascending eigenvalue of
`Δ_k^{K'}` relative to `zeroPadUpEigenvalues K k` by an amount in
`[0, ‖∂_{k + 1} σ‖₂²] = [0, k + 2]`. -/
theorem upEigenvalues_insertSimplex_sub_le_of_notMem {k : ℕ} (σ : Finset V)
    (hcard : σ.card = k + 2) (hnotMem : σ ∉ K)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K)
    (hu : boundaryChain K σ hcard hfaces ∉ upImageSubmodule K k) :
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex K σ hσ hfaces
    ∃ hdim : upDim K' k = upDim K k + 1,
      ∀ j : Fin (upDim K k + 1),
        0 ≤ upEigenvalues K' k (Fin.cast hdim.symm j) - zeroPadUpEigenvalues K k j ∧
        upEigenvalues K' k (Fin.cast hdim.symm j) - zeroPadUpEigenvalues K k j ≤
          ‖boundaryChain K σ hcard hfaces‖ ^ 2 := by
  intro hσ K'
  let b := canonicalUpBasis K k
  obtain ⟨hdim, b', uCoord, hu_dot, hmat⟩ :=
    insertSimplex_upPersistentLaplacian_matrix_of_notMem K σ hcard hnotMem hfaces hu b
  refine ⟨hdim, fun j ↦ ?_⟩
  let hA := isHermitian_zeroPadMatrix (posSemidef_upLaplacianMatrix K k b).isHermitian
  let hB := hA.add (isHermitian_vecMulVec_self uCoord)
  have hweyl := eigenvaluesInc_add_vecMulVec_sub_le hA uCoord
    (Fin.cast (Fintype.card_fin (upDim K k + 1)).symm j)
  have hB_eq : upEigenvalues K' k (Fin.cast hdim.symm j) =
      hB.eigenvaluesInc (Fin.cast (Fintype.card_fin (upDim K k + 1)).symm j) := by
    have heig' := eigenvaluesInc_upLaplacianMatrix K' k b' j
    have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hmat
      (isHermitian_upLaplacianMatrix K' k b') hB
    have hcast1 : ∀ h : upDim K k + 1 = upDim K' k,
        Fin.cast h j = Fin.cast hdim.symm j := fun _ ↦ Fin.ext rfl
    rw [hcast1 _] at heig'
    rw [← heig', hcongr]
  have hA_eq : hA.eigenvaluesInc (Fin.cast (Fintype.card_fin (upDim K k + 1)).symm j) =
      zeroPadUpEigenvalues K k j :=
    zeroPadUpEigenvalues_eq_eigenvaluesInc K b j
  rw [norm_sq_boundaryChain K σ hcard hfaces]
  rw [hu_dot] at hweyl
  rw [hB_eq, ← hA_eq]
  exact hweyl

/-- **Main Theorem (repaired quadratic eigenvalue bound, `∂_{k + 1} σ ∈ U_k(K)`)**: when
`∂_{k + 1} σ ∈ U_k(K)`, `dim U_k(K') = dim U_k(K)` and every ascending eigenvalue of `Δ_k^{K'}`
shifts from `Δ_k^K` by an amount in `[0, ‖∂_{k + 1} σ‖₂²] = [0, k + 2]`. -/
theorem upEigenvalues_insertSimplex_sub_le_of_mem {k : ℕ} (σ : Finset V)
    (hcard : σ.card = k + 2) (hnotMem : σ ∉ K)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K)
    (hu : boundaryChain K σ hcard hfaces ∈ upImageSubmodule K k) :
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex K σ hσ hfaces
    ∃ hdim : upDim K' k = upDim K k,
      ∀ j : Fin (upDim K k),
        0 ≤ upEigenvalues K' k (Fin.cast hdim.symm j) - upEigenvalues K k j ∧
        upEigenvalues K' k (Fin.cast hdim.symm j) - upEigenvalues K k j ≤
          ‖boundaryChain K σ hcard hfaces‖ ^ 2 := by
  intro hσ K'
  let b := canonicalUpBasis K k
  obtain ⟨hdim, b', uCoord, hu_dot, hmat⟩ :=
    insertSimplex_upPersistentLaplacian_matrix_of_mem K σ hcard hnotMem hfaces hu b
  refine ⟨hdim, fun j ↦ ?_⟩
  let hM := isHermitian_upLaplacianMatrix K k b
  let hB := hM.add (isHermitian_vecMulVec_self uCoord)
  have hweyl := eigenvaluesInc_add_vecMulVec_sub_le hM uCoord
    (Fin.cast (Fintype.card_fin (upDim K k)).symm j)
  have hB_eq : upEigenvalues K' k (Fin.cast hdim.symm j) =
      hB.eigenvaluesInc (Fin.cast (Fintype.card_fin (upDim K k)).symm j) := by
    have heig' := eigenvaluesInc_upLaplacianMatrix K' k b' j
    have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hmat
      (isHermitian_upLaplacianMatrix K' k b') hB
    have hcast1 : ∀ h : upDim K k = upDim K' k,
        Fin.cast h j = Fin.cast hdim.symm j := fun _ ↦ Fin.ext rfl
    rw [hcast1 _] at heig'
    rw [← heig', hcongr]
  have hM_eq : hM.eigenvaluesInc (Fin.cast (Fintype.card_fin (upDim K k)).symm j) =
      upEigenvalues K k j :=
    eigenvaluesInc_upLaplacianMatrix K k b j
  rw [norm_sq_boundaryChain K σ hcard hfaces]
  rw [hu_dot] at hweyl
  rw [hB_eq, ← hM_eq]
  exact hweyl

private lemma abs_sqrt_sub_sqrt_le_of_bounds {x y r : ℝ} (hx : 0 ≤ x)
    (hbounds : 0 ≤ y - x ∧ y - x ≤ r ^ 2) (hr : 0 ≤ r) :
    |Real.sqrt y - Real.sqrt x| ≤ r := by
  have hxy : x ≤ y := sub_nonneg.mp hbounds.1
  have hy : 0 ≤ y := hx.trans hxy
  have hsqrt_le : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  rw [abs_of_nonneg (sub_nonneg.mpr hsqrt_le)]
  refine (sq_le_sq₀ (sub_nonneg.mpr hsqrt_le) hr).mp ?_
  have hmul : (Real.sqrt y - Real.sqrt x) ^ 2 ≤
      (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (by linarith [Real.sqrt_nonneg x]) (sub_nonneg.mpr hsqrt_le)
  have hdiff : (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) = y - x := by
    ring_nf
    rw [Real.sq_sqrt hy, Real.sq_sqrt hx]
  exact hmul.trans (hdiff ▸ hbounds.2)

/-- **Main Theorem (repaired linear square-root Lipschitz bound, `∂_{k + 1} σ ∉ U_k(K)`)**:
`|√(λ_j(Δ_k^{K'})) - √(λ_j(diag(Δ_k^K, 0)))| ≤ ‖∂_{k + 1} σ‖₂ = √(k + 2)`. -/
theorem abs_sqrt_upEigenvalues_insertSimplex_sub_le_of_notMem {k : ℕ} (σ : Finset V)
    (hcard : σ.card = k + 2) (hnotMem : σ ∉ K)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K)
    (hu : boundaryChain K σ hcard hfaces ∉ upImageSubmodule K k) :
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex K σ hσ hfaces
    ∃ hdim : upDim K' k = upDim K k + 1,
      ∀ j : Fin (upDim K k + 1),
        |Real.sqrt (upEigenvalues K' k (Fin.cast hdim.symm j)) -
            Real.sqrt (zeroPadUpEigenvalues K k j)| ≤
          ‖boundaryChain K σ hcard hfaces‖ := by
  obtain ⟨hdim, hbounds⟩ :=
    upEigenvalues_insertSimplex_sub_le_of_notMem K σ hcard hnotMem hfaces hu
  exact ⟨hdim, fun j ↦ abs_sqrt_sub_sqrt_le_of_bounds (zeroPadUpEigenvalues_nonneg K k j)
    (hbounds j) (norm_nonneg _)⟩

/-- **Main Theorem (repaired linear square-root Lipschitz bound, `∂_{k + 1} σ ∈ U_k(K)`)**:
`|√(λ_j(Δ_k^{K'})) - √(λ_j(Δ_k^K))| ≤ ‖∂_{k + 1} σ‖₂ = √(k + 2)`. -/
theorem abs_sqrt_upEigenvalues_insertSimplex_sub_le_of_mem {k : ℕ} (σ : Finset V)
    (hcard : σ.card = k + 2) (hnotMem : σ ∉ K)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K)
    (hu : boundaryChain K σ hcard hfaces ∈ upImageSubmodule K k) :
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex K σ hσ hfaces
    ∃ hdim : upDim K' k = upDim K k,
      ∀ j : Fin (upDim K k),
        |Real.sqrt (upEigenvalues K' k (Fin.cast hdim.symm j)) -
            Real.sqrt (upEigenvalues K k j)| ≤
          ‖boundaryChain K σ hcard hfaces‖ := by
  obtain ⟨hdim, hbounds⟩ :=
    upEigenvalues_insertSimplex_sub_le_of_mem K σ hcard hnotMem hfaces hu
  exact ⟨hdim, fun j ↦ abs_sqrt_sub_sqrt_le_of_bounds (upEigenvalues_nonneg K k j)
    (hbounds j) (norm_nonneg _)⟩

private lemma abs_sub_le_two_mul_norm_of_le_two {x y r : ℝ} (hk : r ^ 2 ≤ 4) (hr : 0 ≤ r)
    (hbounds : 0 ≤ y - x ∧ y - x ≤ r ^ 2) : |y - x| ≤ 2 * r := by
  rw [abs_of_nonneg hbounds.1]
  have hr2 : r ≤ 2 := by
    rw [← Real.sqrt_sq hr, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num; exact hk)
  calc y - x ≤ r ^ 2 := hbounds.2
    _ = r * r := sq r
    _ ≤ 2 * r := mul_le_mul_of_nonneg_right hr2 hr

/-- **Low-dimensional `2 ‖∂_{k + 1} σ‖₂` specialization (`k ≤ 2`, i.e., `dim σ ≤ 3`)**: for edges
(`k = 0`), triangles (`k = 1`), and tetrahedra (`k = 2`), `‖∂_{k + 1} σ‖₂² = k + 2 ≤ 4`, so
`|λ_j(Δ_k^{K'}) - λ_j(diag(Δ_k^K, 0))| ≤ 2 ‖∂_{k + 1} σ‖₂` holds verbatim. -/
theorem abs_upEigenvalues_insertSimplex_sub_le_two_mul_norm_of_le_two {k : ℕ} (hk : k ≤ 2)
    (σ : Finset V) (hcard : σ.card = k + 2) (hnotMem : σ ∉ K)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K)
    (hu : boundaryChain K σ hcard hfaces ∉ upImageSubmodule K k) :
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex K σ hσ hfaces
    ∃ hdim : upDim K' k = upDim K k + 1,
      ∀ j : Fin (upDim K k + 1),
        |upEigenvalues K' k (Fin.cast hdim.symm j) - zeroPadUpEigenvalues K k j| ≤
          2 * ‖boundaryChain K σ hcard hfaces‖ := by
  obtain ⟨hdim, hbounds⟩ :=
    upEigenvalues_insertSimplex_sub_le_of_notMem K σ hcard hnotMem hfaces hu
  have hsq4 : ‖boundaryChain K σ hcard hfaces‖ ^ 2 ≤ 4 := by
    rw [norm_sq_boundaryChain K σ hcard hfaces]
    have : (k : ℝ) ≤ 2 := Nat.cast_le.mpr hk
    linarith
  exact ⟨hdim, fun j ↦
    abs_sub_le_two_mul_norm_of_le_two hsq4 (norm_nonneg _) (hbounds j)⟩

/-- **Low-dimensional `2 ‖∂_{k + 1} σ‖₂` specialization (`k ≤ 2`, `∂_{k + 1} σ ∈ U_k(K)`)**:
when `k ≤ 2` and `∂_{k + 1} σ ∈ U_k(K)`,
`|λ_j(Δ_k^{K'}) - λ_j(Δ_k^K)| ≤ 2 ‖∂_{k + 1} σ‖₂`. -/
theorem abs_upEigenvalues_insertSimplex_sub_le_two_mul_norm_of_le_two_of_mem {k : ℕ}
    (hk : k ≤ 2) (σ : Finset V) (hcard : σ.card = k + 2) (hnotMem : σ ∉ K)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K)
    (hu : boundaryChain K σ hcard hfaces ∈ upImageSubmodule K k) :
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex K σ hσ hfaces
    ∃ hdim : upDim K' k = upDim K k,
      ∀ j : Fin (upDim K k),
        |upEigenvalues K' k (Fin.cast hdim.symm j) - upEigenvalues K k j| ≤
          2 * ‖boundaryChain K σ hcard hfaces‖ := by
  obtain ⟨hdim, hbounds⟩ :=
    upEigenvalues_insertSimplex_sub_le_of_mem K σ hcard hnotMem hfaces hu
  have hsq4 : ‖boundaryChain K σ hcard hfaces‖ ^ 2 ≤ 4 := by
    rw [norm_sq_boundaryChain K σ hcard hfaces]
    have : (k : ℝ) ≤ 2 := Nat.cast_le.mpr hk
    linarith
  exact ⟨hdim, fun j ↦
    abs_sub_le_two_mul_norm_of_le_two hsq4 (norm_nonneg _) (hbounds j)⟩

end UpPersistentBounds

/-! ### 2. Ambient Up-Laplacian Single-Step and Batch `t`-Simplex Bounds -/

private lemma ambientUpEigenvalues_congr {V : Type*} [LinearOrder V]
    {K₁ K₂ : AbstractSimplicialComplex V} (h : K₁ = K₂)
    [Finite (TauCeti.SetLike.Face K₁)] [Finite (TauCeti.SetLike.Face K₂)]
    (k : ℕ) (i : Fin (K₁.faceCount k)) :
    ambientUpEigenvalues K₁ k i =
      ambientUpEigenvalues K₂ k (Fin.cast (by subst h; rfl) i) := by
  subst h
  rfl

section AmbientUpBounds

variable {V : Type*} [LinearOrder V] (K : AbstractSimplicialComplex V)
  [Finite (TauCeti.SetLike.Face K)]

/-- **Ambient up-Laplacian single-simplex bound**: inserting a `(k + 1)`-simplex `σ ∉ K` shifts
every ascending eigenvalue of `L_k^{\mathrm{up}}(K)` on `C_k(K)` by an amount in
`[0, ‖∂_{k + 1} σ‖₂²] = [0, k + 2]`, without changing the ambient space dimension. -/
theorem ambientUpEigenvalues_insertSimplex_sub_le {k : ℕ} (σ : Finset V) (hcard : σ.card = k + 2)
    (hnotMem : σ ∉ K) (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) :
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex K σ hσ hfaces
    ∃ hcard_eq : K'.faceCount k = K.faceCount k,
      ∀ j : Fin (K.faceCount k),
        0 ≤ ambientUpEigenvalues K' k (Fin.cast hcard_eq.symm j) - ambientUpEigenvalues K k j ∧
        ambientUpEigenvalues K' k (Fin.cast hcard_eq.symm j) - ambientUpEigenvalues K k j ≤
          ‖boundaryChain K σ hcard hfaces‖ ^ 2 := by
  intro hσ K'
  have hcard_eq : K'.faceCount k = K.faceCount k := by
    rw [← K'.natCard_realizationCell_eq_faceCount k, ← K.natCard_realizationCell_eq_faceCount k]
    exact Nat.card_congr (insertSimplexCellEquiv K σ hcard hσ hfaces).symm
  refine ⟨hcard_eq, fun j ↦ ?_⟩
  let n := K.faceCount k
  have hn : Module.finrank ℝ (K.HilbertChain k) = n := finrank_hilbertChain K k
  let b : OrthonormalBasis (Fin n) ℝ (K.HilbertChain k) :=
    (stdOrthonormalBasis ℝ (K.HilbertChain k)).reindex (finCongr hn)
  let e := insertSimplexHilbertChainEquiv K σ hcard hσ hfaces
  let b' : OrthonormalBasis (Fin n) ℝ (K'.HilbertChain k) := b.map e
  let u := boundaryChain K σ hcard hfaces
  let uCoord : Fin n → ℝ := fun p ↦ ⟪u, b p⟫_ℝ
  have hu_dot : uCoord ⬝ᵥ uCoord = (k + 2 : ℝ) := by
    have hparseval := b.sum_sq_norm_inner_right u
    have hsum_eq : uCoord ⬝ᵥ uCoord = ∑ p : Fin n, ‖⟪b p, u⟫_ℝ‖ ^ 2 := by
      simp only [dotProduct, uCoord, Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [sq, real_inner_comm (b p) u]
    rw [hsum_eq, hparseval]
    exact norm_sq_boundaryChain K σ hcard hfaces
  have hmat : ambientUpLaplacianMatrix K' k b' =
      ambientUpLaplacianMatrix K k b + Matrix.vecMulVec uCoord uCoord := by
    ext p q
    simp only [ambientUpLaplacianMatrix_apply, Matrix.add_apply,
      Matrix.vecMulVec_apply, b', OrthonormalBasis.map_apply]
    have hrew : ambientUpLaplacian K' k (e (b q)) =
        e (e.symm (ambientUpLaplacian K' k (e (b q)))) :=
      (e.apply_symm_apply _).symm
    rw [hrew, e.inner_map_map,
      insertSimplex_ambientUpLaplacian_apply K σ hcard hnotMem hfaces (b q),
      inner_add_left, real_inner_smul_left]
    congr 1
    rw [mul_comm]
    congr 1
    exact real_inner_comm _ _
  let hM := isHermitian_ambientUpLaplacianMatrix K k b
  let hB := hM.add (isHermitian_vecMulVec_self uCoord)
  have hweyl := eigenvaluesInc_add_vecMulVec_sub_le hM uCoord
    (Fin.cast (Fintype.card_fin n).symm j)
  have hM_eq : hM.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j) =
      ambientUpEigenvalues K k j := by
    have heig := eigenvaluesInc_ambientUpLaplacianMatrix K k b j
    have hcastM : ∀ h : n = K.faceCount k,
        Fin.cast h j = j := fun _ ↦ Fin.ext rfl
    rw [hcastM _] at heig
    exact heig
  have hB_eq : ambientUpEigenvalues K' k (Fin.cast hcard_eq.symm j) =
      hB.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j) := by
    have heig' := eigenvaluesInc_ambientUpLaplacianMatrix K' k b' j
    have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hmat
      (isHermitian_ambientUpLaplacianMatrix K' k b') hB
    have hcast' : ∀ h : n = K'.faceCount k,
        Fin.cast h j = Fin.cast hcard_eq.symm j := fun _ ↦ Fin.ext rfl
    rw [hcast' _] at heig'
    rw [← heig', hcongr]
  rw [norm_sq_boundaryChain K σ hcard hfaces]
  rw [hu_dot] at hweyl
  rw [hB_eq, ← hM_eq]
  exact hweyl

/-- **Ambient up-Laplacian square-root Lipschitz bound**: inserting a `(k + 1)`-simplex `σ ∉ K`
satisfies `|√(λ_j(L_k^{\mathrm{up}}(K'))) - √(λ_j(L_k^{\mathrm{up}}(K)))| ≤ ‖∂_{k + 1} σ‖₂`. -/
theorem abs_sqrt_ambientUpEigenvalues_insertSimplex_sub_le {k : ℕ} (σ : Finset V)
    (hcard : σ.card = k + 2) (hnotMem : σ ∉ K)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) :
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex K σ hσ hfaces
    ∃ hcard_eq : K'.faceCount k = K.faceCount k,
      ∀ j : Fin (K.faceCount k),
        |Real.sqrt (ambientUpEigenvalues K' k (Fin.cast hcard_eq.symm j)) -
            Real.sqrt (ambientUpEigenvalues K k j)| ≤
          ‖boundaryChain K σ hcard hfaces‖ := by
  obtain ⟨hcard_eq, hbounds⟩ :=
    ambientUpEigenvalues_insertSimplex_sub_le K σ hcard hnotMem hfaces
  exact ⟨hcard_eq, fun j ↦ abs_sqrt_sub_sqrt_le_of_bounds (ambientUpEigenvalues_nonneg K k j)
    (hbounds j) (norm_nonneg _)⟩

/-- **Batch `t`-simplex insertion bound**: sequentially inserting `t` `(k + 1)`-simplices
into a chain of complexes `K₀, K₁, ..., K_t` shifts each eigenvalue of `L_k^{\mathrm{up}}` by an
amount in `[0, t * (k + 2)]`. -/
theorem ambientUpEigenvalues_insertSimplex_batch_sub_le {k t : ℕ}
    (Kseq : Fin (t + 1) → AbstractSimplicialComplex V)
    [∀ s, Finite (TauCeti.SetLike.Face (Kseq s))]
    (σ : Fin t → Finset V) (hcard : ∀ s : Fin t, (σ s).card = k + 2)
    (hnotMem : ∀ s : Fin t, σ s ∉ Kseq s.castSucc)
    (hfaces : ∀ s : Fin t, ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ s → τ ∈ Kseq s.castSucc)
    (hstep : ∀ s : Fin t,
      Kseq s.succ = insertSimplex (Kseq s.castSucc) (σ s)
        (Finset.card_pos.mp (by have := hcard s; omega)) (hfaces s)) :
    ∃ hcard_eq : (Kseq (Fin.last t)).faceCount k = (Kseq 0).faceCount k,
      ∀ j : Fin ((Kseq 0).faceCount k),
        0 ≤ ambientUpEigenvalues (Kseq (Fin.last t)) k (Fin.cast hcard_eq.symm j) -
            ambientUpEigenvalues (Kseq 0) k j ∧
        ambientUpEigenvalues (Kseq (Fin.last t)) k (Fin.cast hcard_eq.symm j) -
            ambientUpEigenvalues (Kseq 0) k j ≤
          (t : ℝ) * (k + 2 : ℝ) := by
  induction t with
  | zero =>
    refine ⟨rfl, fun j ↦ ?_⟩
    simp
  | succ t ih =>
    let Kseq' : Fin (t + 1) → AbstractSimplicialComplex V := fun s ↦ Kseq s.castSucc
    have ih' := ih Kseq' (fun s ↦ σ s.castSucc) (fun s ↦ hcard s.castSucc)
      (fun s ↦ hnotMem s.castSucc) (fun s ↦ hfaces s.castSucc) (fun s ↦ hstep s.castSucc)
    obtain ⟨hcard1_raw, hbounds1⟩ := ih'
    let Kprev := Kseq (Fin.last t).castSucc
    have hcard1 : Kprev.faceCount k = (Kseq 0).faceCount k := hcard1_raw
    let Kins := insertSimplex Kprev (σ (Fin.last t))
      (Finset.card_pos.mp (by have := hcard (Fin.last t); omega)) (hfaces (Fin.last t))
    have hlast_eq : Kseq (Fin.last (t + 1)) = Kins := hstep (Fin.last t)
    obtain ⟨hcard2_ins, hbounds2_ins⟩ := ambientUpEigenvalues_insertSimplex_sub_le Kprev
      (σ (Fin.last t)) (hcard (Fin.last t)) (hnotMem (Fin.last t)) (hfaces (Fin.last t))
    have hcard2 : (Kseq (Fin.last (t + 1))).faceCount k = Kprev.faceCount k := by
      rw [hlast_eq]
      exact hcard2_ins
    refine ⟨hcard2.trans hcard1, fun j ↦ ?_⟩
    have hb1 : 0 ≤ ambientUpEigenvalues Kprev k (Fin.cast hcard1.symm j) -
        ambientUpEigenvalues (Kseq 0) k j ∧
        ambientUpEigenvalues Kprev k (Fin.cast hcard1.symm j) -
          ambientUpEigenvalues (Kseq 0) k j ≤ (t : ℝ) * (k + 2 : ℝ) := hbounds1 j
    have hb2 := hbounds2_ins (Fin.cast hcard1.symm j)
    rw [norm_sq_boundaryChain Kprev (σ (Fin.last t)) (hcard (Fin.last t))
      (hfaces (Fin.last t))] at hb2
    have heig_last : ambientUpEigenvalues (Kseq (Fin.last (t + 1))) k
        (Fin.cast (hcard2.trans hcard1).symm j) =
        ambientUpEigenvalues Kins k (Fin.cast hcard2_ins.symm (Fin.cast hcard1.symm j)) := by
      rw [ambientUpEigenvalues_congr hlast_eq k]
      congr 1
    rw [heig_last]
    have hcast_prod : ((t + 1 : ℕ) : ℝ) * (k + 2 : ℝ) =
        (t : ℝ) * (k + 2 : ℝ) + (k + 2 : ℝ) := by
      push_cast
      ring
    rw [hcast_prod]
    exact ⟨by linarith [hb1.1, hb2.1], by linarith [hb1.2, hb2.2]⟩

/-- **Batch `t`-simplex square-root Lipschitz bound**: sequentially inserting `t`
`(k + 1)`-simplices shifts `√(λ_j(L_k^{\mathrm{up}}))` by at most `t * √(k + 2)`. -/
theorem abs_sqrt_ambientUpEigenvalues_insertSimplex_batch_sub_le {k t : ℕ}
    (Kseq : Fin (t + 1) → AbstractSimplicialComplex V)
    [∀ s, Finite (TauCeti.SetLike.Face (Kseq s))]
    (σ : Fin t → Finset V) (hcard : ∀ s : Fin t, (σ s).card = k + 2)
    (hnotMem : ∀ s : Fin t, σ s ∉ Kseq s.castSucc)
    (hfaces : ∀ s : Fin t, ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ s → τ ∈ Kseq s.castSucc)
    (hstep : ∀ s : Fin t,
      Kseq s.succ = insertSimplex (Kseq s.castSucc) (σ s)
        (Finset.card_pos.mp (by have := hcard s; omega)) (hfaces s)) :
    ∃ hcard_eq : (Kseq (Fin.last t)).faceCount k = (Kseq 0).faceCount k,
      ∀ j : Fin ((Kseq 0).faceCount k),
        |Real.sqrt (ambientUpEigenvalues (Kseq (Fin.last t)) k (Fin.cast hcard_eq.symm j)) -
            Real.sqrt (ambientUpEigenvalues (Kseq 0) k j)| ≤
          (t : ℝ) * Real.sqrt (k + 2 : ℝ) := by
  obtain ⟨hcard_eq, hbounds⟩ :=
    ambientUpEigenvalues_insertSimplex_batch_sub_le Kseq σ hcard hnotMem hfaces hstep
  refine ⟨hcard_eq, fun j ↦ ?_⟩
  have hr : 0 ≤ (t : ℝ) * Real.sqrt (k + 2 : ℝ) := by positivity
  have hsq : ((t : ℝ) * Real.sqrt (k + 2 : ℝ)) ^ 2 = (t : ℝ) ^ 2 * (k + 2 : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hle : (t : ℝ) * (k + 2 : ℝ) ≤ ((t : ℝ) * Real.sqrt (k + 2 : ℝ)) ^ 2 := by
    rw [hsq]
    cases t with
    | zero => simp
    | succ t =>
      have ht1 : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos t
      nlinarith [show (0 : ℝ) ≤ k + 2 by positivity]
  exact abs_sqrt_sub_sqrt_le_of_bounds (ambientUpEigenvalues_nonneg (Kseq 0) k j)
    ⟨(hbounds j).1, (hbounds j).2.trans hle⟩ hr

/-- **Low-dimensional batch `t`-simplex linear bound (`k ≤ 2`)**: for `k ≤ 2`, sequentially
inserting `t` `(k + 1)`-simplices shifts each eigenvalue of `L_k^{\mathrm{up}}` by at most
`2 * t * √(k + 2)`. -/
theorem abs_ambientUpEigenvalues_insertSimplex_batch_sub_le_two_mul_sqrt {k t : ℕ} (hk : k ≤ 2)
    (Kseq : Fin (t + 1) → AbstractSimplicialComplex V)
    [∀ s, Finite (TauCeti.SetLike.Face (Kseq s))]
    (σ : Fin t → Finset V) (hcard : ∀ s : Fin t, (σ s).card = k + 2)
    (hnotMem : ∀ s : Fin t, σ s ∉ Kseq s.castSucc)
    (hfaces : ∀ s : Fin t, ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ s → τ ∈ Kseq s.castSucc)
    (hstep : ∀ s : Fin t,
      Kseq s.succ = insertSimplex (Kseq s.castSucc) (σ s)
        (Finset.card_pos.mp (by have := hcard s; omega)) (hfaces s)) :
    ∃ hcard_eq : (Kseq (Fin.last t)).faceCount k = (Kseq 0).faceCount k,
      ∀ j : Fin ((Kseq 0).faceCount k),
        |ambientUpEigenvalues (Kseq (Fin.last t)) k (Fin.cast hcard_eq.symm j) -
            ambientUpEigenvalues (Kseq 0) k j| ≤
          2 * (t : ℝ) * Real.sqrt (k + 2 : ℝ) := by
  obtain ⟨hcard_eq, hbounds⟩ :=
    ambientUpEigenvalues_insertSimplex_batch_sub_le Kseq σ hcard hnotMem hfaces hstep
  have hk2 : (k + 2 : ℝ) ≤ 2 * Real.sqrt (k + 2 : ℝ) := by
    have hk_le : (k : ℝ) ≤ 2 := Nat.cast_le.mpr hk
    have hsqrt2 : Real.sqrt (k + 2 : ℝ) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    calc (k + 2 : ℝ)
        = Real.sqrt (k + 2 : ℝ) * Real.sqrt (k + 2 : ℝ) :=
            (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ 2 * Real.sqrt (k + 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg _)
  refine ⟨hcard_eq, fun j ↦ ?_⟩
  rw [abs_of_nonneg (hbounds j).1]
  calc ambientUpEigenvalues (Kseq (Fin.last t)) k (Fin.cast hcard_eq.symm j) -
        ambientUpEigenvalues (Kseq 0) k j
      ≤ (t : ℝ) * (k + 2 : ℝ) := (hbounds j).2
    _ ≤ (t : ℝ) * (2 * Real.sqrt (k + 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hk2 (Nat.cast_nonneg t)
    _ = 2 * (t : ℝ) * Real.sqrt (k + 2 : ℝ) := by ring

end AmbientUpBounds

end Papers.arxiv_2506_21352
