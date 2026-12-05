module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Vu Anh, Mehmet Dik, Nguyen Viet Anh,
   "Lipschitz Bounds for Persistent Laplacian Eigenvalues under One-Simplex Insertions",
   arXiv:2506.21352 (v1), https://arxiv.org/abs/2506.21352. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2506_21352.PerturbationBounds

/-!
# Filtration-Scale (`r ≥ 0`) and Degree-Shifted `k`-Simplex Perturbation Bounds

Filtration-level (`r ≥ 0`) perturbation bounds and degree-shifted `k`-simplex (`k ≥ 1`) insertion
bounds for up-persistent Laplacians:

1. **Filtration-scale bounds (`r ≥ 0`)**: quadratic, square-root, and `k ≤ 2` linear `2 ‖∂σ‖₂`
   bounds on `ComplexFiltration` at arbitrary filtration radius `r ≥ 0` for both
   `∂_{k + 1} σ ∉ U_k(r)` and `∂_{k + 1} σ ∈ U_k(r)`.
2. **Degree-shifted `k`-simplex insertion (`k ≥ 1`)**: inserting a `k`-simplex `σ`
   (`σ.card = k + 1`) appends `∂_k σ ∈ C_{k - 1}(K)` to `∂_k`, shifting eigenvalues of
   `Δ_{k - 1}^K` by `[0, k + 1]`, `√(λ_j)` by at most `√(k + 1)`, and (for `1 ≤ k ≤ 3`, i.e.,
   edges, triangles, and tetrahedra) `|λ_j(Δ_{k - 1}^{K'}) - λ_j| ≤ 2 √(k + 1)`, both for single
   complexes and across `ComplexFiltration` at scale `r ≥ 0`.

## Main declarations

- `ComplexFiltration.upEigenvalues_insertSimplex_sub_le_of_notMem`,
  `ComplexFiltration.abs_sqrt_upEigenvalues_insertSimplex_sub_le_of_notMem`,
  `ComplexFiltration.upEigenvalues_insertSimplex_sub_le_of_mem`,
  `ComplexFiltration.abs_sqrt_upEigenvalues_insertSimplex_sub_le_of_mem`,
  `ComplexFiltration.abs_upEigenvalues_insertSimplex_two_mul_norm_of_notMem`,
  `ComplexFiltration.abs_upEigenvalues_insertSimplex_two_mul_norm_of_mem`.
- `Papers.arxiv_2506_21352.upEigenvalues_pred_insertSimplex_sub_le`,
  `Papers.arxiv_2506_21352.upEigenvalues_pred_insertSimplex_sub_le_of_mem`,
  `Papers.arxiv_2506_21352.abs_upEigenvalues_pred_insertSimplex_sub_le_two_mul_sqrt`,
  `Papers.arxiv_2506_21352.abs_upEigenvalues_pred_insertSimplex_sub_le_two_mul_sqrt_of_mem`,
  `ComplexFiltration.upEigenvalues_pred_insertSimplex_sub_le_of_notMem`,
  `ComplexFiltration.upEigenvalues_pred_insertSimplex_sub_le_of_mem`.

## Source correspondence

- `main.tex` (`arXiv:2506.21352v1`):
  - Theorem 3.1 (`\label{thm:lipschitz}`, lines 257–270 & 618–654, repaired) at filtration scale
    `r ≥ 0` and degree-shifted `k`-simplex indexing (`k ≥ 1`).

## Formalization Notes

- See `README.md#formalization-notes` for why the square-root and quadratic bounds hold across
  all dimensions `k`, whereas the un-square-rooted linear bound `2 ‖∂σ‖₂` holds for simplices of
  dimension `≤ 3`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_21352

open scoped BigOperators InnerProductSpace Matrix
open AbstractSimplicialComplex Matrix

/-! ### 1. Filtration-Scale and Degree-Shifted `k`-Simplex Bounds -/

section FiltrationAndDegreeShifted

variable {V : Type*} [LinearOrder V]

/-- **Filtration-scale quadratic bound at scale `r ≥ 0`**: at any filtration radius `r ≥ 0`,
inserting a `(k + 1)`-simplex `σ ∉ F.complex r` (with `∂_{k + 1} σ ∉ U_k(r)`) shifts every
ascending eigenvalue of `Δ_k^F(r)` by an amount in `[0, ‖∂_{k + 1} σ‖₂²]`. -/
theorem ComplexFiltration.upEigenvalues_insertSimplex_sub_le_of_notMem
    (F : ComplexFiltration V) (k : ℕ) (r : ℝ) (hr : 0 ≤ r) (σ : Finset V)
    (hcard : σ.card = k + 2) (hnotMem : σ ∉ F.complex r)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ F.complex r)
    (hu : let := F.finite_face hr
      boundaryChain (F.complex r) σ hcard hfaces ∉ upImageSubmodule (F.complex r) k) :
    (let := F.finite_face hr
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex (F.complex r) σ hσ hfaces
    ∃ hdim : _root_.Papers.arxiv_2506_21352.upDim K' k = F.upDim k r hr + 1,
      ∀ j : Fin (F.upDim k r hr + 1),
        0 ≤ _root_.Papers.arxiv_2506_21352.upEigenvalues K' k (Fin.cast hdim.symm j) -
            zeroPadUpEigenvalues (F.complex r) k j ∧
        _root_.Papers.arxiv_2506_21352.upEigenvalues K' k (Fin.cast hdim.symm j) -
            zeroPadUpEigenvalues (F.complex r) k j ≤
          ‖boundaryChain (F.complex r) σ hcard hfaces‖ ^ 2) :=
  let := F.finite_face hr
  _root_.Papers.arxiv_2506_21352.upEigenvalues_insertSimplex_sub_le_of_notMem
    (F.complex r) σ hcard hnotMem hfaces hu

/-- **Filtration-scale linear square-root Lipschitz bound at scale `r ≥ 0`**:
`|√(λ_j(Δ_k^{K'})) - √(λ_j(diag(Δ_k^F(r), 0)))| ≤ ‖∂_{k + 1} σ‖₂ = √(k + 2)`. -/
theorem ComplexFiltration.abs_sqrt_upEigenvalues_insertSimplex_sub_le_of_notMem
    (F : ComplexFiltration V) (k : ℕ) (r : ℝ) (hr : 0 ≤ r) (σ : Finset V)
    (hcard : σ.card = k + 2) (hnotMem : σ ∉ F.complex r)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ F.complex r)
    (hu : let := F.finite_face hr
      boundaryChain (F.complex r) σ hcard hfaces ∉ upImageSubmodule (F.complex r) k) :
    (let := F.finite_face hr
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex (F.complex r) σ hσ hfaces
    ∃ hdim : _root_.Papers.arxiv_2506_21352.upDim K' k = F.upDim k r hr + 1,
      ∀ j : Fin (F.upDim k r hr + 1),
        |Real.sqrt (_root_.Papers.arxiv_2506_21352.upEigenvalues K' k (Fin.cast hdim.symm j)) -
            Real.sqrt (zeroPadUpEigenvalues (F.complex r) k j)| ≤
          ‖boundaryChain (F.complex r) σ hcard hfaces‖) :=
  let := F.finite_face hr
  _root_.Papers.arxiv_2506_21352.abs_sqrt_upEigenvalues_insertSimplex_sub_le_of_notMem
    (F.complex r) σ hcard hnotMem hfaces hu

/-- **Filtration-scale quadratic bound (`∂_{k + 1} σ ∈ U_k(r)`)**: at scale `r ≥ 0`, when
`∂_{k + 1} σ ∈ U_k(r)`, inserting `σ ∉ F.complex r` preserves `dim U_k(r)` and shifts each
eigenvalue of `Δ_k^F(r)` by an amount in `[0, ‖∂_{k + 1} σ‖₂²]`. -/
theorem ComplexFiltration.upEigenvalues_insertSimplex_sub_le_of_mem
    (F : ComplexFiltration V) (k : ℕ) (r : ℝ) (hr : 0 ≤ r) (σ : Finset V)
    (hcard : σ.card = k + 2) (hnotMem : σ ∉ F.complex r)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ F.complex r)
    (hu : let := F.finite_face hr
      boundaryChain (F.complex r) σ hcard hfaces ∈ upImageSubmodule (F.complex r) k) :
    (let := F.finite_face hr
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex (F.complex r) σ hσ hfaces
    ∃ hdim : _root_.Papers.arxiv_2506_21352.upDim K' k = F.upDim k r hr,
      ∀ j : Fin (F.upDim k r hr),
        0 ≤ _root_.Papers.arxiv_2506_21352.upEigenvalues K' k (Fin.cast hdim.symm j) -
            F.upEigenvalues k r hr j ∧
        _root_.Papers.arxiv_2506_21352.upEigenvalues K' k (Fin.cast hdim.symm j) -
            F.upEigenvalues k r hr j ≤
          ‖boundaryChain (F.complex r) σ hcard hfaces‖ ^ 2) :=
  let := F.finite_face hr
  _root_.Papers.arxiv_2506_21352.upEigenvalues_insertSimplex_sub_le_of_mem
    (F.complex r) σ hcard hnotMem hfaces hu

/-- **Filtration-scale linear square-root Lipschitz bound (`∂_{k + 1} σ ∈ U_k(r)`)**:
`|√(λ_j(Δ_k^{K'})) - √(λ_j(Δ_k^F(r)))| ≤ ‖∂_{k + 1} σ‖₂ = √(k + 2)`. -/
theorem ComplexFiltration.abs_sqrt_upEigenvalues_insertSimplex_sub_le_of_mem
    (F : ComplexFiltration V) (k : ℕ) (r : ℝ) (hr : 0 ≤ r) (σ : Finset V)
    (hcard : σ.card = k + 2) (hnotMem : σ ∉ F.complex r)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ F.complex r)
    (hu : let := F.finite_face hr
      boundaryChain (F.complex r) σ hcard hfaces ∈ upImageSubmodule (F.complex r) k) :
    (let := F.finite_face hr
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex (F.complex r) σ hσ hfaces
    ∃ hdim : _root_.Papers.arxiv_2506_21352.upDim K' k = F.upDim k r hr,
      ∀ j : Fin (F.upDim k r hr),
        |Real.sqrt (_root_.Papers.arxiv_2506_21352.upEigenvalues K' k (Fin.cast hdim.symm j)) -
            Real.sqrt (F.upEigenvalues k r hr j)| ≤
          ‖boundaryChain (F.complex r) σ hcard hfaces‖) :=
  let := F.finite_face hr
  _root_.Papers.arxiv_2506_21352.abs_sqrt_upEigenvalues_insertSimplex_sub_le_of_mem
    (F.complex r) σ hcard hnotMem hfaces hu

/-- **Filtration-scale low-dimensional `2 ‖∂_{k + 1} σ‖₂` specialization (`k ≤ 2`,
`∂_{k + 1} σ ∉ U_k(r)`)**: at scale `r ≥ 0` and `k ≤ 2`,
`|λ_j(Δ_k^{K'}) - λ_j(diag(Δ_k^F(r), 0))| ≤ 2 ‖∂_{k + 1} σ‖₂`. -/
theorem ComplexFiltration.abs_upEigenvalues_insertSimplex_two_mul_norm_of_notMem
    (F : ComplexFiltration V) {k : ℕ} (hk : k ≤ 2) (r : ℝ) (hr : 0 ≤ r) (σ : Finset V)
    (hcard : σ.card = k + 2) (hnotMem : σ ∉ F.complex r)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ F.complex r)
    (hu : let := F.finite_face hr
      boundaryChain (F.complex r) σ hcard hfaces ∉ upImageSubmodule (F.complex r) k) :
    (let := F.finite_face hr
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex (F.complex r) σ hσ hfaces
    ∃ hdim : _root_.Papers.arxiv_2506_21352.upDim K' k = F.upDim k r hr + 1,
      ∀ j : Fin (F.upDim k r hr + 1),
        |_root_.Papers.arxiv_2506_21352.upEigenvalues K' k (Fin.cast hdim.symm j) -
            zeroPadUpEigenvalues (F.complex r) k j| ≤
          2 * ‖boundaryChain (F.complex r) σ hcard hfaces‖) :=
  let := F.finite_face hr
  _root_.Papers.arxiv_2506_21352.abs_upEigenvalues_insertSimplex_sub_le_two_mul_norm_of_le_two
    (F.complex r) hk σ hcard hnotMem hfaces hu

/-- **Filtration-scale low-dimensional `2 ‖∂_{k + 1} σ‖₂` specialization (`k ≤ 2`,
`∂_{k + 1} σ ∈ U_k(r)`)**: at scale `r ≥ 0` and `k ≤ 2`,
`|λ_j(Δ_k^{K'}) - λ_j(Δ_k^F(r))| ≤ 2 ‖∂_{k + 1} σ‖₂`. -/
theorem ComplexFiltration.abs_upEigenvalues_insertSimplex_two_mul_norm_of_mem
    (F : ComplexFiltration V) {k : ℕ} (hk : k ≤ 2) (r : ℝ) (hr : 0 ≤ r) (σ : Finset V)
    (hcard : σ.card = k + 2) (hnotMem : σ ∉ F.complex r)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ F.complex r)
    (hu : let := F.finite_face hr
      boundaryChain (F.complex r) σ hcard hfaces ∈ upImageSubmodule (F.complex r) k) :
    (let := F.finite_face hr
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex (F.complex r) σ hσ hfaces
    ∃ hdim : _root_.Papers.arxiv_2506_21352.upDim K' k = F.upDim k r hr,
      ∀ j : Fin (F.upDim k r hr),
        |_root_.Papers.arxiv_2506_21352.upEigenvalues K' k (Fin.cast hdim.symm j) -
            F.upEigenvalues k r hr j| ≤
          2 * ‖boundaryChain (F.complex r) σ hcard hfaces‖) :=
  let := F.finite_face hr
  arxiv_2506_21352.abs_upEigenvalues_insertSimplex_sub_le_two_mul_norm_of_le_two_of_mem
    (F.complex r) hk σ hcard hnotMem hfaces hu

/-- **Degree-shifted `k`-simplex insertion (`k ≥ 1`)**: inserting a `k`-simplex `σ` (`k ≥ 1`,
`σ.card = k + 1`) into `K` appends `∂_k σ ∈ C_{k - 1}(K)` to `∂_k`, shifting every ascending
eigenvalue of `Δ_{k - 1}^K` by an amount in `[0, ‖∂_k σ‖₂²] = [0, k + 1]` and `√(λ_j)` by
at most `‖∂_k σ‖₂ = √(k + 1)`. -/
theorem upEigenvalues_pred_insertSimplex_sub_le (K : AbstractSimplicialComplex V)
    [Finite (TauCeti.SetLike.Face K)] {k : ℕ} (hk : 1 ≤ k) (σ : Finset V)
    (hcard : σ.card = k + 1) (hnotMem : σ ∉ K)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K)
    (hu : boundaryChain K σ (by omega : σ.card = (k - 1) + 2) hfaces ∉
      upImageSubmodule K (k - 1)) :
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex K σ hσ hfaces
    ∃ hdim : upDim K' (k - 1) = upDim K (k - 1) + 1,
      ∀ j : Fin (upDim K (k - 1) + 1),
        0 ≤ upEigenvalues K' (k - 1) (Fin.cast hdim.symm j) -
            zeroPadUpEigenvalues K (k - 1) j ∧
        upEigenvalues K' (k - 1) (Fin.cast hdim.symm j) -
            zeroPadUpEigenvalues K (k - 1) j ≤ (k + 1 : ℝ) ∧
        |Real.sqrt (upEigenvalues K' (k - 1) (Fin.cast hdim.symm j)) -
            Real.sqrt (zeroPadUpEigenvalues K (k - 1) j)| ≤
          Real.sqrt (k + 1 : ℝ) := by
  have hcard' : σ.card = (k - 1) + 2 := by omega
  obtain ⟨hdim, hq⟩ :=
    upEigenvalues_insertSimplex_sub_le_of_notMem K σ hcard' hnotMem hfaces hu
  obtain ⟨hdim', hs⟩ :=
    abs_sqrt_upEigenvalues_insertSimplex_sub_le_of_notMem K σ hcard' hnotMem hfaces hu
  have hdim_eq : hdim = hdim' := Subsingleton.elim _ _
  refine ⟨hdim, fun j ↦ ?_⟩
  have hnorm_sq := norm_sq_boundaryChain K σ hcard' hfaces
  have hnorm := norm_boundaryChain K σ hcard' hfaces
  have hk_cast : ((k - 1 : ℕ) + 2 : ℝ) = (k + 1 : ℝ) := by
    have : (k - 1 : ℕ) + 2 = k + 1 := by omega
    exact_mod_cast this
  refine ⟨(hq j).1, (hq j).2.trans_eq (hnorm_sq.trans hk_cast), ?_⟩
  simpa only [hdim_eq, hnorm, hk_cast] using hs j

/-- **Degree-shifted `k`-simplex insertion (`k ≥ 1`, `∂_k σ ∈ U_{k - 1}(K)`)**: inserting a
`k`-simplex `σ` (`k ≥ 1`) whose boundary already lies in `U_{k - 1}(K)` shifts every ascending
eigenvalue of `Δ_{k - 1}^K` by an amount in `[0, k + 1]` and `√(λ_j)` by at most `√(k + 1)`. -/
theorem upEigenvalues_pred_insertSimplex_sub_le_of_mem (K : AbstractSimplicialComplex V)
    [Finite (TauCeti.SetLike.Face K)] {k : ℕ} (hk : 1 ≤ k) (σ : Finset V)
    (hcard : σ.card = k + 1) (hnotMem : σ ∉ K)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K)
    (hu : boundaryChain K σ (by omega : σ.card = (k - 1) + 2) hfaces ∈
      upImageSubmodule K (k - 1)) :
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex K σ hσ hfaces
    ∃ hdim : upDim K' (k - 1) = upDim K (k - 1),
      ∀ j : Fin (upDim K (k - 1)),
        0 ≤ upEigenvalues K' (k - 1) (Fin.cast hdim.symm j) -
            upEigenvalues K (k - 1) j ∧
        upEigenvalues K' (k - 1) (Fin.cast hdim.symm j) -
            upEigenvalues K (k - 1) j ≤ (k + 1 : ℝ) ∧
        |Real.sqrt (upEigenvalues K' (k - 1) (Fin.cast hdim.symm j)) -
            Real.sqrt (upEigenvalues K (k - 1) j)| ≤
          Real.sqrt (k + 1 : ℝ) := by
  have hcard' : σ.card = (k - 1) + 2 := by omega
  obtain ⟨hdim, hq⟩ := upEigenvalues_insertSimplex_sub_le_of_mem K σ hcard' hnotMem hfaces hu
  obtain ⟨hdim', hs⟩ :=
    abs_sqrt_upEigenvalues_insertSimplex_sub_le_of_mem K σ hcard' hnotMem hfaces hu
  have hdim_eq : hdim = hdim' := Subsingleton.elim _ _
  refine ⟨hdim, fun j ↦ ?_⟩
  have hnorm_sq := norm_sq_boundaryChain K σ hcard' hfaces
  have hnorm := norm_boundaryChain K σ hcard' hfaces
  have hk_cast : ((k - 1 : ℕ) + 2 : ℝ) = (k + 1 : ℝ) := by
    have : (k - 1 : ℕ) + 2 = k + 1 := by omega
    exact_mod_cast this
  refine ⟨(hq j).1, (hq j).2.trans_eq (hnorm_sq.trans hk_cast), ?_⟩
  simpa only [hdim_eq, hnorm, hk_cast] using hs j

/-- **Low-dimensional degree-shifted `k`-simplex bound (`1 ≤ k ≤ 3`, `∂_k σ ∉ U_{k - 1}(K)`)**:
for edges (`k = 1`), triangles (`k = 2`), and tetrahedra (`k = 3`), inserting `σ` shifts
every eigenvalue of `Δ_{k - 1}^K` by at most `2 √(k + 1) = 2 ‖∂_k σ‖₂`. -/
theorem abs_upEigenvalues_pred_insertSimplex_sub_le_two_mul_sqrt
    (K : AbstractSimplicialComplex V) [Finite (TauCeti.SetLike.Face K)]
    {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (σ : Finset V)
    (hcard : σ.card = k + 1) (hnotMem : σ ∉ K)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K)
    (hu : boundaryChain K σ (by omega : σ.card = (k - 1) + 2) hfaces ∉
      upImageSubmodule K (k - 1)) :
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex K σ hσ hfaces
    ∃ hdim : upDim K' (k - 1) = upDim K (k - 1) + 1,
      ∀ j : Fin (upDim K (k - 1) + 1),
        |upEigenvalues K' (k - 1) (Fin.cast hdim.symm j) -
            zeroPadUpEigenvalues K (k - 1) j| ≤
          2 * Real.sqrt (k + 1 : ℝ) := by
  have hcard' : σ.card = (k - 1) + 2 := by omega
  have hk2 : k - 1 ≤ 2 := by omega
  obtain ⟨hdim, hlin⟩ :=
    abs_upEigenvalues_insertSimplex_sub_le_two_mul_norm_of_le_two
      K hk2 σ hcard' hnotMem hfaces hu
  have hnorm := norm_boundaryChain K σ hcard' hfaces
  have hk_cast : ((k - 1 : ℕ) + 2 : ℝ) = (k + 1 : ℝ) := by
    have : (k - 1 : ℕ) + 2 = k + 1 := by omega
    exact_mod_cast this
  refine ⟨hdim, fun j ↦ ?_⟩
  simpa only [hnorm, hk_cast] using hlin j

/-- **Low-dimensional degree-shifted `k`-simplex bound (`1 ≤ k ≤ 3`, `∂_k σ ∈ U_{k - 1}(K)`)**:
for edges (`k = 1`), triangles (`k = 2`), and tetrahedra (`k = 3`), inserting `σ` shifts
every eigenvalue of `Δ_{k - 1}^K` by at most `2 √(k + 1) = 2 ‖∂_k σ‖₂`. -/
theorem abs_upEigenvalues_pred_insertSimplex_sub_le_two_mul_sqrt_of_mem
    (K : AbstractSimplicialComplex V) [Finite (TauCeti.SetLike.Face K)]
    {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (σ : Finset V)
    (hcard : σ.card = k + 1) (hnotMem : σ ∉ K)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K)
    (hu : boundaryChain K σ (by omega : σ.card = (k - 1) + 2) hfaces ∈
      upImageSubmodule K (k - 1)) :
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex K σ hσ hfaces
    ∃ hdim : upDim K' (k - 1) = upDim K (k - 1),
      ∀ j : Fin (upDim K (k - 1)),
        |upEigenvalues K' (k - 1) (Fin.cast hdim.symm j) -
            upEigenvalues K (k - 1) j| ≤
          2 * Real.sqrt (k + 1 : ℝ) := by
  have hcard' : σ.card = (k - 1) + 2 := by omega
  have hk2 : k - 1 ≤ 2 := by omega
  obtain ⟨hdim, hlin⟩ :=
    abs_upEigenvalues_insertSimplex_sub_le_two_mul_norm_of_le_two_of_mem
      K hk2 σ hcard' hnotMem hfaces hu
  have hnorm := norm_boundaryChain K σ hcard' hfaces
  have hk_cast : ((k - 1 : ℕ) + 2 : ℝ) = (k + 1 : ℝ) := by
    have : (k - 1 : ℕ) + 2 = k + 1 := by omega
    exact_mod_cast this
  refine ⟨hdim, fun j ↦ ?_⟩
  simpa only [hnorm, hk_cast] using hlin j

/-- **Filtration-scale degree-shifted `k`-simplex insertion (`k ≥ 1`, `∂_k σ ∉ U_{k - 1}(r)`)**:
at scale `r ≥ 0`, inserting a `k`-simplex `σ` (`k ≥ 1`) shifts every ascending eigenvalue of
`Δ_{k - 1}^F(r)` by an amount in `[0, k + 1]` and `√(λ_j)` by at most `√(k + 1)`. -/
theorem ComplexFiltration.upEigenvalues_pred_insertSimplex_sub_le_of_notMem
    (F : ComplexFiltration V) {k : ℕ} (hk : 1 ≤ k) (r : ℝ) (hr : 0 ≤ r) (σ : Finset V)
    (hcard : σ.card = k + 1) (hnotMem : σ ∉ F.complex r)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ F.complex r)
    (hu : let := F.finite_face hr
      boundaryChain (F.complex r) σ (by omega : σ.card = (k - 1) + 2) hfaces ∉
        upImageSubmodule (F.complex r) (k - 1)) :
    let := F.finite_face hr
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex (F.complex r) σ hσ hfaces
    ∃ hdim : _root_.Papers.arxiv_2506_21352.upDim K' (k - 1) = F.upDim (k - 1) r hr + 1,
      ∀ j : Fin (F.upDim (k - 1) r hr + 1),
        0 ≤ _root_.Papers.arxiv_2506_21352.upEigenvalues K' (k - 1) (Fin.cast hdim.symm j) -
            zeroPadUpEigenvalues (F.complex r) (k - 1) j ∧
        _root_.Papers.arxiv_2506_21352.upEigenvalues K' (k - 1) (Fin.cast hdim.symm j) -
            zeroPadUpEigenvalues (F.complex r) (k - 1) j ≤ (k + 1 : ℝ) ∧
        |Real.sqrt (_root_.Papers.arxiv_2506_21352.upEigenvalues
              K' (k - 1) (Fin.cast hdim.symm j)) -
            Real.sqrt (zeroPadUpEigenvalues (F.complex r) (k - 1) j)| ≤
          Real.sqrt (k + 1 : ℝ) :=
  let := F.finite_face hr
  _root_.Papers.arxiv_2506_21352.upEigenvalues_pred_insertSimplex_sub_le
    (F.complex r) hk σ hcard hnotMem hfaces hu

/-- **Filtration-scale degree-shifted `k`-simplex insertion (`k ≥ 1`, `∂_k σ ∈ U_{k - 1}(r)`)**:
at scale `r ≥ 0`, inserting a `k`-simplex `σ` (`k ≥ 1`) with `∂_k σ ∈ U_{k - 1}(r)` shifts
every ascending eigenvalue of `Δ_{k - 1}^F(r)` by `[0, k + 1]` and `√(λ_j)` by `≤ √(k + 1)`. -/
theorem ComplexFiltration.upEigenvalues_pred_insertSimplex_sub_le_of_mem
    (F : ComplexFiltration V) {k : ℕ} (hk : 1 ≤ k) (r : ℝ) (hr : 0 ≤ r) (σ : Finset V)
    (hcard : σ.card = k + 1) (hnotMem : σ ∉ F.complex r)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ F.complex r)
    (hu : let := F.finite_face hr
      boundaryChain (F.complex r) σ (by omega : σ.card = (k - 1) + 2) hfaces ∈
        upImageSubmodule (F.complex r) (k - 1)) :
    let := F.finite_face hr
    let hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
    let K' := insertSimplex (F.complex r) σ hσ hfaces
    ∃ hdim : _root_.Papers.arxiv_2506_21352.upDim K' (k - 1) = F.upDim (k - 1) r hr,
      ∀ j : Fin (F.upDim (k - 1) r hr),
        0 ≤ _root_.Papers.arxiv_2506_21352.upEigenvalues K' (k - 1) (Fin.cast hdim.symm j) -
            F.upEigenvalues (k - 1) r hr j ∧
        _root_.Papers.arxiv_2506_21352.upEigenvalues K' (k - 1) (Fin.cast hdim.symm j) -
            F.upEigenvalues (k - 1) r hr j ≤ (k + 1 : ℝ) ∧
        |Real.sqrt (_root_.Papers.arxiv_2506_21352.upEigenvalues
              K' (k - 1) (Fin.cast hdim.symm j)) -
            Real.sqrt (F.upEigenvalues (k - 1) r hr j)| ≤
          Real.sqrt (k + 1 : ℝ) :=
  let := F.finite_face hr
  _root_.Papers.arxiv_2506_21352.upEigenvalues_pred_insertSimplex_sub_le_of_mem
    (F.complex r) hk σ hcard hnotMem hfaces hu

end FiltrationAndDegreeShifted

end Papers.arxiv_2506_21352
