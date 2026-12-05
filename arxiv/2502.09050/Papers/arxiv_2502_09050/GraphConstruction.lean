module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chae-Hyun Kim, Yoon-Ryung Choi, Jin-Duk
   Park, Won-Yong Shin, "Leveraging Member-Group Relations via Multi-View Graph Filtering for
   Effective Group Recommendation", arXiv:2502.09050 (v1), https://arxiv.org/abs/2502.09050.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.GraphFilter

import Mathlib.Tactic.FinCases

/-!
# Multi-View Item Similarity Graph Construction (`Group-GF`)

Formalization of Sections 2.1, 2.2, 3.1, and 3.2 of
*Leveraging Member–Group Relations via Multi-View Graph Filtering for Effective Group
Recommendation* (`arXiv:2502.09050v1`):

1. **Graph signals, Laplacians, Dirichlet smoothness, and spectral filters** (Section 2.1):
   bridges the graph Laplacian $L = D - A$, Dirichlet smoothness energy
   $S(\mathbf{x}) = \sum_{i, j} A_{i, j}(x_i - x_j)^2$, graph Fourier transform, and spectral
   filter convolution to `Matrix.outLaplacian`, `Matrix.dirichletSmoothness`,
   `Matrix.IsHermitian.graphFourierTransform`, and `Matrix.IsHermitian.graphConv`.
2. **Augmented item similarity graphs** (Section 3.1):
   constructs the canonical individual item similarity graph $\tilde{P} = \tilde{R}^\top \tilde{R}$,
   augmented member and group interaction matrices $\hat{R}_u = R_u \,\|\, M^\top$ and
   $\hat{R}_g = R_g \,\|\, M$, normalized matrices $\tilde{R}_u, \tilde{R}_g$, principal
   item-block submatrices $\tilde{P}_u^\dagger, \tilde{P}_g^\dagger$, and Hadamard-power
   adjusted similarity graphs $\bar{P}_u, \bar{P}_g$.
3. **Unified item similarity graph** (Section 3.2):
   constructs the stacked interaction matrix $R_{\mathrm{uni}} = [R_g;\, R_u]$, normalized matrix
   $\tilde{R}_{\mathrm{uni}}$, unadjusted similarity graph $\tilde{P}_{\mathrm{uni}}$, and
   Hadamard-power adjusted unified graph $\bar{P}_{\mathrm{uni}}$.
4. **Spectral & Loewner interval guarantees**:
   proves symmetry, entrywise $[0, 1]$ bounds (for real exponents $s \ge 0$), and Loewner-interval
   $0 \preceq \bar{P}_* \preceq 1$ bounds (for natural exponents $s \ge 1$) for all three views,
   plus a non-degenerate `Fin 2` witness.

## Main declarations

- **Section 2.1 (Graph filtering preliminaries)**:
  `Papers.arxiv_2502_09050.graphLaplacian`, `Papers.arxiv_2502_09050.signalSmoothness`,
  `Papers.arxiv_2502_09050.dotProduct_graphLaplacian_mulVec_eq_half_signalSmoothness`,
  `Papers.arxiv_2502_09050.graphFilterConv`, `Papers.arxiv_2502_09050.gft_graphFilterConv`.
- **Section 3.1 (Augmented item similarity graphs)**:
  `Papers.arxiv_2502_09050.canonicalIndividualItemSim`,
  `Papers.arxiv_2502_09050.augMemberInteraction`, `Papers.arxiv_2502_09050.augGroupInteraction`,
  `Papers.arxiv_2502_09050.normAugMemberInteraction`,
  `Papers.arxiv_2502_09050.normAugGroupInteraction`,
  `Papers.arxiv_2502_09050.augMemberFullSim`, `Papers.arxiv_2502_09050.augGroupFullSim`,
  `Papers.arxiv_2502_09050.augMemberItemSim`, `Papers.arxiv_2502_09050.augGroupItemSim`,
  `Papers.arxiv_2502_09050.adjMemberItemSim`, `Papers.arxiv_2502_09050.adjGroupItemSim`,
  `Papers.arxiv_2502_09050.adjMemberItemSimNat`,
  `Papers.arxiv_2502_09050.adjGroupItemSimNat`.
- **Section 3.2 (Unified item similarity graph)**:
  `Papers.arxiv_2502_09050.unifiedInteraction`,
  `Papers.arxiv_2502_09050.normUnifiedInteraction`,
  `Papers.arxiv_2502_09050.unadjUnifiedItemSim`,
  `Papers.arxiv_2502_09050.adjUnifiedItemSim`,
  `Papers.arxiv_2502_09050.adjUnifiedItemSimNat`.
- **Loewner interval & non-vacuity**:
  `Papers.arxiv_2502_09050.posSemidef_one_sub_adjMemberItemSimNat`,
  `Papers.arxiv_2502_09050.posSemidef_one_sub_adjGroupItemSimNat`,
  `Papers.arxiv_2502_09050.posSemidef_one_sub_adjUnifiedItemSimNat`,
  `Papers.arxiv_2502_09050.multiViewGraphConstruction_fin2_witness`.

## Source correspondence

- `arXiv:2502.09050v1`:
  - Section 2.1 (Eq. (1)).
  - Section 2.2.
  - Section 3.1 (Eqs. (3), (4), (5), (6)).
  - Section 3.2 (Eqs. (8), (9)).
-/

@[expose] public section

namespace Papers.arxiv_2502_09050

open Matrix

/-! ### 1. Graph Filtering Preliminaries (Section 2.1) -/

section GraphPreliminaries

variable {V : Type*} [Fintype V]

/-- The graph Laplacian $L = D - A$ with $D = \mathrm{diag}(A \mathbf{1})$ for a weighted graph
with adjacency matrix `A : Matrix V V ℝ`. -/
def graphLaplacian [DecidableEq V] (A : Matrix V V ℝ) : Matrix V V ℝ :=
  A.outLaplacian

/-- Definitional expansion of `graphLaplacian`. -/
theorem graphLaplacian_def [DecidableEq V] (A : Matrix V V ℝ) :
    graphLaplacian A = A.outLaplacian :=
  rfl

/-- The Dirichlet smoothness measure $S(\mathbf{x}) = \sum_{i, j} A_{i, j}(x_i - x_j)^2$ of a
graph signal `x : V → ℝ` on a weighted graph with adjacency matrix `A`. -/
def signalSmoothness (A : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  A.dirichletSmoothness x

/-- Definitional expansion of `signalSmoothness`. -/
theorem signalSmoothness_def (A : Matrix V V ℝ) (x : V → ℝ) :
    signalSmoothness A x = A.dirichletSmoothness x :=
  rfl

/-- For a symmetric weighted adjacency matrix `A`, the Laplacian quadratic form `x ⬝ᵥ L *ᵥ x`
equals half the Dirichlet smoothness energy `signalSmoothness A x`. -/
theorem dotProduct_graphLaplacian_mulVec_eq_half_signalSmoothness [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (x : V → ℝ) :
    x ⬝ᵥ graphLaplacian A *ᵥ x = (2 : ℝ)⁻¹ * signalSmoothness A x :=
  hA.dotProduct_outLaplacian_mulVec_eq_half_dirichletSmoothness x

/-- Spectral graph convolution
$H(L)\mathbf{x} = U \mathrm{diag}(h(\lambda_1), \dots, h(\lambda_{|V|})) U^\top \mathbf{x}$
of a graph signal `x : V → ℝ` with a spectral filter having frequency response `h : ℝ → ℝ`. -/
noncomputable def graphFilterConv [DecidableEq V] {L : Matrix V V ℝ} (hL : L.IsHermitian)
    (h : ℝ → ℝ) (x : V → ℝ) : V → ℝ :=
  hL.graphConv h x

/-- Definitional expansion of `graphFilterConv`. -/
theorem graphFilterConv_def [DecidableEq V] {L : Matrix V V ℝ} (hL : L.IsHermitian)
    (h : ℝ → ℝ) (x : V → ℝ) :
    graphFilterConv hL h x = hL.graphConv h x :=
  rfl

/-- Applying the graph Fourier transform to `graphFilterConv hL h x` multiplies each spectral
coordinate by `h (hL.eigenvalues k)`. -/
theorem gft_graphFilterConv [DecidableEq V] {L : Matrix V V ℝ} (hL : L.IsHermitian)
    (h : ℝ → ℝ) (x : V → ℝ) :
    hL.graphFourierTransform (graphFilterConv hL h x) =
      fun k ↦ h (hL.eigenvalues k) * hL.graphFourierTransform x k :=
  hL.graphFourierTransform_graphConv h x

end GraphPreliminaries

/-! ### 2. Augmented Item Similarity Graphs (Section 3.1) -/

section AugmentedGraphs

section RawConcatenation

variable {U I G : Type*}

/-- Augmented member-level interaction matrix $\hat{R}_u = R_u \,\|\, M^\top$ concatenating
the member–item matrix `Ru` and transposed member–group matrix `Mᵀ`. -/
def augMemberInteraction (Ru : Matrix U I ℝ) (M : Matrix G U ℝ) : Matrix U (I ⊕ G) ℝ :=
  Matrix.of fun u ↦ Sum.elim (Ru u) (Mᵀ u)

/-- Definitional expansion of `augMemberInteraction`. -/
theorem augMemberInteraction_def (Ru : Matrix U I ℝ) (M : Matrix G U ℝ) :
    augMemberInteraction Ru M = Matrix.of fun u ↦ Sum.elim (Ru u) (Mᵀ u) :=
  rfl

@[simp]
theorem augMemberInteraction_apply_inl (Ru : Matrix U I ℝ) (M : Matrix G U ℝ) (u : U) (i : I) :
    augMemberInteraction Ru M u (Sum.inl i) = Ru u i :=
  rfl

@[simp]
theorem augMemberInteraction_apply_inr (Ru : Matrix U I ℝ) (M : Matrix G U ℝ) (u : U) (g : G) :
    augMemberInteraction Ru M u (Sum.inr g) = M g u :=
  rfl

/-- Augmented group-level interaction matrix $\hat{R}_g = R_g \,\|\, M$ concatenating
the group–item matrix `Rg` and member–group relation matrix `M`. -/
def augGroupInteraction (Rg : Matrix G I ℝ) (M : Matrix G U ℝ) : Matrix G (I ⊕ U) ℝ :=
  Matrix.of fun g ↦ Sum.elim (Rg g) (M g)

/-- Definitional expansion of `augGroupInteraction`. -/
theorem augGroupInteraction_def (Rg : Matrix G I ℝ) (M : Matrix G U ℝ) :
    augGroupInteraction Rg M = Matrix.of fun g ↦ Sum.elim (Rg g) (M g) :=
  rfl

@[simp]
theorem augGroupInteraction_apply_inl (Rg : Matrix G I ℝ) (M : Matrix G U ℝ) (g : G) (i : I) :
    augGroupInteraction Rg M g (Sum.inl i) = Rg g i :=
  rfl

@[simp]
theorem augGroupInteraction_apply_inr (Rg : Matrix G I ℝ) (M : Matrix G U ℝ) (g : G) (u : U) :
    augGroupInteraction Rg M g (Sum.inr u) = M g u :=
  rfl

/-- Entrywise nonnegativity of `augMemberInteraction Ru M` when `Ru` and `M` are nonnegative. -/
theorem augMemberInteraction_nonneg {Ru : Matrix U I ℝ} {M : Matrix G U ℝ}
    (hRu : ∀ u i, 0 ≤ Ru u i) (hM : ∀ g u, 0 ≤ M g u) (u : U) (k : I ⊕ G) :
    0 ≤ augMemberInteraction Ru M u k := by
  cases k with
  | inl i => exact hRu u i
  | inr g => exact hM g u

/-- Entrywise nonnegativity of `augGroupInteraction Rg M` when `Rg` and `M` are nonnegative. -/
theorem augGroupInteraction_nonneg {Rg : Matrix G I ℝ} {M : Matrix G U ℝ}
    (hRg : ∀ g i, 0 ≤ Rg g i) (hM : ∀ g u, 0 ≤ M g u) (g : G) (k : I ⊕ U) :
    0 ≤ augGroupInteraction Rg M g k := by
  cases k with
  | inl i => exact hRg g i
  | inr u => exact hM g u

end RawConcatenation

variable {U I G : Type*} [Fintype U] [Fintype I] [Fintype G]
  [DecidableEq U] [DecidableEq I] [DecidableEq G]

/-- Canonical individual-recommendation item similarity graph
$\tilde{P} = \tilde{R}^\top \tilde{R}$ where
$\tilde{R} = D_{\mathcal{U}}^{-1/2} R D_{\mathcal{I}}^{-1/2}$. -/
noncomputable def canonicalIndividualItemSim (R : Matrix U I ℝ) : Matrix I I ℝ :=
  biNormGram R

/-- Definitional expansion of `canonicalIndividualItemSim`. -/
theorem canonicalIndividualItemSim_def (R : Matrix U I ℝ) :
    canonicalIndividualItemSim R = biNormGram R :=
  rfl

/-- Bi-normalized augmented member interaction matrix
$\tilde{R}_u = D_{\mathcal{U}}^{-0.5} \hat{R}_u D_{\mathcal{I}_u}^{-0.5}$. -/
noncomputable def normAugMemberInteraction (Ru : Matrix U I ℝ) (M : Matrix G U ℝ) :
    Matrix U (I ⊕ G) ℝ :=
  biNormalize (augMemberInteraction Ru M)

/-- Definitional expansion of `normAugMemberInteraction`. -/
theorem normAugMemberInteraction_def (Ru : Matrix U I ℝ) (M : Matrix G U ℝ) :
    normAugMemberInteraction Ru M = biNormalize (augMemberInteraction Ru M) :=
  rfl

/-- Bi-normalized augmented group interaction matrix
$\tilde{R}_g = D_{\mathcal{G}}^{-0.5} \hat{R}_g D_{\mathcal{I}_g}^{-0.5}$. -/
noncomputable def normAugGroupInteraction (Rg : Matrix G I ℝ) (M : Matrix G U ℝ) :
    Matrix G (I ⊕ U) ℝ :=
  biNormalize (augGroupInteraction Rg M)

/-- Definitional expansion of `normAugGroupInteraction`. -/
theorem normAugGroupInteraction_def (Rg : Matrix G I ℝ) (M : Matrix G U ℝ) :
    normAugGroupInteraction Rg M = biNormalize (augGroupInteraction Rg M) :=
  rfl

/-- Full augmented member similarity matrix $\tilde{P}_u = \tilde{R}_u^\top \tilde{R}_u$. -/
noncomputable def augMemberFullSim (Ru : Matrix U I ℝ) (M : Matrix G U ℝ) :
    Matrix (I ⊕ G) (I ⊕ G) ℝ :=
  biNormGram (augMemberInteraction Ru M)

/-- Definitional expansion of `augMemberFullSim`. -/
theorem augMemberFullSim_def (Ru : Matrix U I ℝ) (M : Matrix G U ℝ) :
    augMemberFullSim Ru M = biNormGram (augMemberInteraction Ru M) :=
  rfl

/-- Full augmented group similarity matrix $\tilde{P}_g = \tilde{R}_g^\top \tilde{R}_g$. -/
noncomputable def augGroupFullSim (Rg : Matrix G I ℝ) (M : Matrix G U ℝ) :
    Matrix (I ⊕ U) (I ⊕ U) ℝ :=
  biNormGram (augGroupInteraction Rg M)

/-- Definitional expansion of `augGroupFullSim`. -/
theorem augGroupFullSim_def (Rg : Matrix G I ℝ) (M : Matrix G U ℝ) :
    augGroupFullSim Rg M = biNormGram (augGroupInteraction Rg M) :=
  rfl

/-- Principal item-by-item submatrix
$\tilde{P}_u^\dagger = \tilde{P}_{u[:|\mathcal{I}|, :|\mathcal{I}|]}$
extracted from the full augmented member similarity graph. -/
noncomputable def augMemberItemSim (Ru : Matrix U I ℝ) (M : Matrix G U ℝ) : Matrix I I ℝ :=
  (augMemberFullSim Ru M).submatrix Sum.inl Sum.inl

/-- Definitional expansion of `augMemberItemSim`. -/
theorem augMemberItemSim_def (Ru : Matrix U I ℝ) (M : Matrix G U ℝ) :
    augMemberItemSim Ru M = (augMemberFullSim Ru M).submatrix Sum.inl Sum.inl :=
  rfl

@[simp]
theorem augMemberItemSim_apply (Ru : Matrix U I ℝ) (M : Matrix G U ℝ) (i₁ i₂ : I) :
    augMemberItemSim Ru M i₁ i₂ = augMemberFullSim Ru M (Sum.inl i₁) (Sum.inl i₂) :=
  rfl

/-- Principal item-by-item submatrix
$\tilde{P}_g^\dagger = \tilde{P}_{g[:|\mathcal{I}|, :|\mathcal{I}|]}$
extracted from the full augmented group similarity graph. -/
noncomputable def augGroupItemSim (Rg : Matrix G I ℝ) (M : Matrix G U ℝ) : Matrix I I ℝ :=
  (augGroupFullSim Rg M).submatrix Sum.inl Sum.inl

/-- Definitional expansion of `augGroupItemSim`. -/
theorem augGroupItemSim_def (Rg : Matrix G I ℝ) (M : Matrix G U ℝ) :
    augGroupItemSim Rg M = (augGroupFullSim Rg M).submatrix Sum.inl Sum.inl :=
  rfl

@[simp]
theorem augGroupItemSim_apply (Rg : Matrix G I ℝ) (M : Matrix G U ℝ) (i₁ i₂ : I) :
    augGroupItemSim Rg M i₁ i₂ = augGroupFullSim Rg M (Sum.inl i₁) (Sum.inl i₂) :=
  rfl

/-- Hadamard-power adjusted member-view item similarity graph
$\bar{P}_u = (\tilde{P}_u^\dagger)^{\circ s}$ with real adjustment exponent `s`. -/
noncomputable def adjMemberItemSim (Ru : Matrix U I ℝ) (M : Matrix G U ℝ) (s : ℝ) :
    Matrix I I ℝ :=
  (augMemberItemSim Ru M).hadamardPow s

/-- Definitional expansion of `adjMemberItemSim`. -/
theorem adjMemberItemSim_def (Ru : Matrix U I ℝ) (M : Matrix G U ℝ) (s : ℝ) :
    adjMemberItemSim Ru M s = (augMemberItemSim Ru M).hadamardPow s :=
  rfl

@[simp]
theorem adjMemberItemSim_apply (Ru : Matrix U I ℝ) (M : Matrix G U ℝ) (s : ℝ) (i₁ i₂ : I) :
    adjMemberItemSim Ru M s i₁ i₂ = Real.rpow (augMemberItemSim Ru M i₁ i₂) s :=
  rfl

/-- Hadamard-power adjusted group-view item similarity graph
$\bar{P}_g = (\tilde{P}_g^\dagger)^{\circ s}$ with real adjustment exponent `s`. -/
noncomputable def adjGroupItemSim (Rg : Matrix G I ℝ) (M : Matrix G U ℝ) (s : ℝ) :
    Matrix I I ℝ :=
  (augGroupItemSim Rg M).hadamardPow s

/-- Definitional expansion of `adjGroupItemSim`. -/
theorem adjGroupItemSim_def (Rg : Matrix G I ℝ) (M : Matrix G U ℝ) (s : ℝ) :
    adjGroupItemSim Rg M s = (augGroupItemSim Rg M).hadamardPow s :=
  rfl

@[simp]
theorem adjGroupItemSim_apply (Rg : Matrix G I ℝ) (M : Matrix G U ℝ) (s : ℝ) (i₁ i₂ : I) :
    adjGroupItemSim Rg M s i₁ i₂ = Real.rpow (augGroupItemSim Rg M i₁ i₂) s :=
  rfl

/-- Natural-exponent Hadamard power specialization $\bar{P}_u = (\tilde{P}_u^\dagger)^{\circ k}$. -/
noncomputable def adjMemberItemSimNat (Ru : Matrix U I ℝ) (M : Matrix G U ℝ) (k : ℕ) :
    Matrix I I ℝ :=
  (augMemberItemSim Ru M).hadamardPowNat k

/-- Natural-exponent Hadamard power specialization $\bar{P}_g = (\tilde{P}_g^\dagger)^{\circ k}$. -/
noncomputable def adjGroupItemSimNat (Rg : Matrix G I ℝ) (M : Matrix G U ℝ) (k : ℕ) :
    Matrix I I ℝ :=
  (augGroupItemSim Rg M).hadamardPowNat k

@[simp]
theorem adjMemberItemSim_natCast (Ru : Matrix U I ℝ) (M : Matrix G U ℝ) (k : ℕ) :
    adjMemberItemSim Ru M (k : ℝ) = adjMemberItemSimNat Ru M k :=
  hadamardPow_natCast _ k

@[simp]
theorem adjGroupItemSim_natCast (Rg : Matrix G I ℝ) (M : Matrix G U ℝ) (k : ℕ) :
    adjGroupItemSim Rg M (k : ℝ) = adjGroupItemSimNat Rg M k :=
  hadamardPow_natCast _ k

end AugmentedGraphs

/-! ### 3. Unified Item Similarity Graph (Section 3.2) -/

section UnifiedGraph

section RawStack

variable {U I G : Type*}

/-- Unified interaction matrix $R_{\mathrm{uni}} = [R_g;\, R_u]$ stacking group–item and
member–item interaction matrices along the item dimension. -/
def unifiedInteraction (Ru : Matrix U I ℝ) (Rg : Matrix G I ℝ) : Matrix (G ⊕ U) I ℝ :=
  Matrix.of (Sum.elim Rg Ru)

/-- Definitional expansion of `unifiedInteraction`. -/
theorem unifiedInteraction_def (Ru : Matrix U I ℝ) (Rg : Matrix G I ℝ) :
    unifiedInteraction Ru Rg = Matrix.of (Sum.elim Rg Ru) :=
  rfl

@[simp]
theorem unifiedInteraction_apply_inl (Ru : Matrix U I ℝ) (Rg : Matrix G I ℝ) (g : G) (i : I) :
    unifiedInteraction Ru Rg (Sum.inl g) i = Rg g i :=
  rfl

@[simp]
theorem unifiedInteraction_apply_inr (Ru : Matrix U I ℝ) (Rg : Matrix G I ℝ) (u : U) (i : I) :
    unifiedInteraction Ru Rg (Sum.inr u) i = Ru u i :=
  rfl

/-- Entrywise nonnegativity of `unifiedInteraction Ru Rg` when `Ru` and `Rg` are nonnegative. -/
theorem unifiedInteraction_nonneg {Ru : Matrix U I ℝ} {Rg : Matrix G I ℝ}
    (hRu : ∀ u i, 0 ≤ Ru u i) (hRg : ∀ g i, 0 ≤ Rg g i) (k : G ⊕ U) (i : I) :
    0 ≤ unifiedInteraction Ru Rg k i := by
  cases k with
  | inl g => exact hRg g i
  | inr u => exact hRu u i

end RawStack

variable {U I G : Type*} [Fintype U] [Fintype I] [Fintype G]
  [DecidableEq U] [DecidableEq I] [DecidableEq G]

/-- Bi-normalized unified interaction matrix
$\tilde{R}_{\mathrm{uni}} = D_{\mathrm{uni}}^{-0.5} R_{\mathrm{uni}}
D_{\mathcal{I}_{\mathrm{uni}}}^{-0.5}$. -/
noncomputable def normUnifiedInteraction (Ru : Matrix U I ℝ) (Rg : Matrix G I ℝ) :
    Matrix (G ⊕ U) I ℝ :=
  biNormalize (unifiedInteraction Ru Rg)

/-- Definitional expansion of `normUnifiedInteraction`. -/
theorem normUnifiedInteraction_def (Ru : Matrix U I ℝ) (Rg : Matrix G I ℝ) :
    normUnifiedInteraction Ru Rg = biNormalize (unifiedInteraction Ru Rg) :=
  rfl

/-- Unadjusted unified item similarity graph
$\tilde{P}_{\mathrm{uni}} = \tilde{R}_{\mathrm{uni}}^\top \tilde{R}_{\mathrm{uni}}$. -/
noncomputable def unadjUnifiedItemSim (Ru : Matrix U I ℝ) (Rg : Matrix G I ℝ) : Matrix I I ℝ :=
  biNormGram (unifiedInteraction Ru Rg)

/-- Definitional expansion of `unadjUnifiedItemSim`. -/
theorem unadjUnifiedItemSim_def (Ru : Matrix U I ℝ) (Rg : Matrix G I ℝ) :
    unadjUnifiedItemSim Ru Rg = biNormGram (unifiedInteraction Ru Rg) :=
  rfl

/-- Hadamard-power adjusted unified item similarity graph
$\bar{P}_{\mathrm{uni}} = \tilde{P}_{\mathrm{uni}}^{\circ s}$ with real adjustment exponent `s`. -/
noncomputable def adjUnifiedItemSim (Ru : Matrix U I ℝ) (Rg : Matrix G I ℝ) (s : ℝ) :
    Matrix I I ℝ :=
  (unadjUnifiedItemSim Ru Rg).hadamardPow s

/-- Definitional expansion of `adjUnifiedItemSim`. -/
theorem adjUnifiedItemSim_def (Ru : Matrix U I ℝ) (Rg : Matrix G I ℝ) (s : ℝ) :
    adjUnifiedItemSim Ru Rg s = (unadjUnifiedItemSim Ru Rg).hadamardPow s :=
  rfl

@[simp]
theorem adjUnifiedItemSim_apply (Ru : Matrix U I ℝ) (Rg : Matrix G I ℝ) (s : ℝ) (i₁ i₂ : I) :
    adjUnifiedItemSim Ru Rg s i₁ i₂ = Real.rpow (unadjUnifiedItemSim Ru Rg i₁ i₂) s :=
  rfl

/-- Natural-exponent Hadamard power specialization
$\bar{P}_{\mathrm{uni}} = \tilde{P}_{\mathrm{uni}}^{\circ k}$. -/
noncomputable def adjUnifiedItemSimNat (Ru : Matrix U I ℝ) (Rg : Matrix G I ℝ) (k : ℕ) :
    Matrix I I ℝ :=
  (unadjUnifiedItemSim Ru Rg).hadamardPowNat k

@[simp]
theorem adjUnifiedItemSim_natCast (Ru : Matrix U I ℝ) (Rg : Matrix G I ℝ) (k : ℕ) :
    adjUnifiedItemSim Ru Rg (k : ℝ) = adjUnifiedItemSimNat Ru Rg k :=
  hadamardPow_natCast _ k

end UnifiedGraph

/-! ### 4. Spectral, Entrywise, and Loewner Interval Bounds for the Three Views -/

section SpectralAndLoewnerBounds

variable {U I G : Type*} [Fintype U] [Fintype I] [Fintype G]
  [DecidableEq U] [DecidableEq I] [DecidableEq G]

/-- Symmetry of the unadjusted member-view item similarity matrix $\tilde{P}_u^\dagger$. -/
theorem isSymm_augMemberItemSim (Ru : Matrix U I ℝ) (M : Matrix G U ℝ) :
    (augMemberItemSim Ru M).IsSymm :=
  (isSymm_biNormGram _).submatrix Sum.inl

/-- Symmetry of the unadjusted group-view item similarity matrix $\tilde{P}_g^\dagger$. -/
theorem isSymm_augGroupItemSim (Rg : Matrix G I ℝ) (M : Matrix G U ℝ) :
    (augGroupItemSim Rg M).IsSymm :=
  (isSymm_biNormGram _).submatrix Sum.inl

/-- Symmetry of the unadjusted unified item similarity matrix $\tilde{P}_{\mathrm{uni}}$. -/
theorem isSymm_unadjUnifiedItemSim (Ru : Matrix U I ℝ) (Rg : Matrix G I ℝ) :
    (unadjUnifiedItemSim Ru Rg).IsSymm :=
  isSymm_biNormGram _

/-- Symmetry of the adjusted member-view item similarity graph $\bar{P}_u$. -/
theorem isSymm_adjMemberItemSim (Ru : Matrix U I ℝ) (M : Matrix G U ℝ) (s : ℝ) :
    (adjMemberItemSim Ru M s).IsSymm :=
  isSymm_hadamardPow (isSymm_augMemberItemSim Ru M) s

/-- Symmetry of the adjusted group-view item similarity graph $\bar{P}_g$. -/
theorem isSymm_adjGroupItemSim (Rg : Matrix G I ℝ) (M : Matrix G U ℝ) (s : ℝ) :
    (adjGroupItemSim Rg M s).IsSymm :=
  isSymm_hadamardPow (isSymm_augGroupItemSim Rg M) s

/-- Symmetry of the adjusted unified item similarity graph $\bar{P}_{\mathrm{uni}}$. -/
theorem isSymm_adjUnifiedItemSim (Ru : Matrix U I ℝ) (Rg : Matrix G I ℝ) (s : ℝ) :
    (adjUnifiedItemSim Ru Rg s).IsSymm :=
  isSymm_hadamardPow (isSymm_unadjUnifiedItemSim Ru Rg) s

/-- Entrywise `[0, 1]` bounds for $\bar{P}_u$ when $R_u, M \ge 0$ and $s \ge 0$. -/
theorem adjMemberItemSim_mem_Icc {Ru : Matrix U I ℝ} {M : Matrix G U ℝ}
    (hRu : ∀ u i, 0 ≤ Ru u i) (hM : ∀ g u, 0 ≤ M g u) {s : ℝ} (hs : 0 ≤ s) (i₁ i₂ : I) :
    0 ≤ adjMemberItemSim Ru M s i₁ i₂ ∧ adjMemberItemSim Ru M s i₁ i₂ ≤ 1 := by
  have hnonneg := augMemberInteraction_nonneg hRu hM
  refine ⟨hadamardPow_apply_nonneg (biNormGram_apply_nonneg hnonneg _ _) s,
    hadamardPow_apply_le_one (biNormGram_apply_nonneg hnonneg _ _)
      (biNormGram_apply_le_one hnonneg _ _) hs⟩

/-- Entrywise `[0, 1]` bounds for $\bar{P}_g$ when $R_g, M \ge 0$ and $s \ge 0$. -/
theorem adjGroupItemSim_mem_Icc {Rg : Matrix G I ℝ} {M : Matrix G U ℝ}
    (hRg : ∀ g i, 0 ≤ Rg g i) (hM : ∀ g u, 0 ≤ M g u) {s : ℝ} (hs : 0 ≤ s) (i₁ i₂ : I) :
    0 ≤ adjGroupItemSim Rg M s i₁ i₂ ∧ adjGroupItemSim Rg M s i₁ i₂ ≤ 1 := by
  have hnonneg := augGroupInteraction_nonneg hRg hM
  refine ⟨hadamardPow_apply_nonneg (biNormGram_apply_nonneg hnonneg _ _) s,
    hadamardPow_apply_le_one (biNormGram_apply_nonneg hnonneg _ _)
      (biNormGram_apply_le_one hnonneg _ _) hs⟩

/-- Entrywise `[0, 1]` bounds for $\bar{P}_{\mathrm{uni}}$ when $R_u, R_g \ge 0$ and $s \ge 0$. -/
theorem adjUnifiedItemSim_mem_Icc {Ru : Matrix U I ℝ} {Rg : Matrix G I ℝ}
    (hRu : ∀ u i, 0 ≤ Ru u i) (hRg : ∀ g i, 0 ≤ Rg g i) {s : ℝ} (hs : 0 ≤ s) (i₁ i₂ : I) :
    0 ≤ adjUnifiedItemSim Ru Rg s i₁ i₂ ∧ adjUnifiedItemSim Ru Rg s i₁ i₂ ≤ 1 := by
  have hnonneg := unifiedInteraction_nonneg hRu hRg
  refine ⟨hadamardPow_apply_nonneg (biNormGram_apply_nonneg hnonneg _ _) s,
    hadamardPow_apply_le_one (biNormGram_apply_nonneg hnonneg _ _)
      (biNormGram_apply_le_one hnonneg _ _) hs⟩

/-- Positive semidefiniteness of $\bar{P}_u = (\tilde{P}_u^\dagger)^{\circ k}$
for any $k \in \mathbb{N}$. -/
theorem posSemidef_adjMemberItemSimNat (Ru : Matrix U I ℝ) (M : Matrix G U ℝ) (k : ℕ) :
    (adjMemberItemSimNat Ru M k).PosSemidef :=
  posSemidef_hadamardPowNat ((posSemidef_biNormGram _).submatrix Sum.inl) k

/-- Loewner upper bound $1 - \bar{P}_u \succeq 0$ for $\bar{P}_u = (\tilde{P}_u^\dagger)^{\circ k}$
when $R_u, M \ge 0$ and $k \ge 1$. -/
theorem posSemidef_one_sub_adjMemberItemSimNat {Ru : Matrix U I ℝ} {M : Matrix G U ℝ}
    (hRu : ∀ u i, 0 ≤ Ru u i) (hM : ∀ g u, 0 ≤ M g u) {k : ℕ} (hk : 1 ≤ k) :
    (1 - adjMemberItemSimNat Ru M k).PosSemidef :=
  posSemidef_one_sub_hadamardPowNat ((posSemidef_biNormGram _).submatrix Sum.inl)
    (posSemidef_one_sub_submatrix
      (posSemidef_one_sub_biNormGram (augMemberInteraction_nonneg hRu hM)) Sum.inl_injective) hk

/-- Positive semidefiniteness of $\bar{P}_g = (\tilde{P}_g^\dagger)^{\circ k}$
for any $k \in \mathbb{N}$. -/
theorem posSemidef_adjGroupItemSimNat (Rg : Matrix G I ℝ) (M : Matrix G U ℝ) (k : ℕ) :
    (adjGroupItemSimNat Rg M k).PosSemidef :=
  posSemidef_hadamardPowNat ((posSemidef_biNormGram _).submatrix Sum.inl) k

/-- Loewner upper bound $1 - \bar{P}_g \succeq 0$ for $\bar{P}_g = (\tilde{P}_g^\dagger)^{\circ k}$
when $R_g, M \ge 0$ and $k \ge 1$. -/
theorem posSemidef_one_sub_adjGroupItemSimNat {Rg : Matrix G I ℝ} {M : Matrix G U ℝ}
    (hRg : ∀ g i, 0 ≤ Rg g i) (hM : ∀ g u, 0 ≤ M g u) {k : ℕ} (hk : 1 ≤ k) :
    (1 - adjGroupItemSimNat Rg M k).PosSemidef :=
  posSemidef_one_sub_hadamardPowNat ((posSemidef_biNormGram _).submatrix Sum.inl)
    (posSemidef_one_sub_submatrix
      (posSemidef_one_sub_biNormGram (augGroupInteraction_nonneg hRg hM)) Sum.inl_injective) hk

/-- Positive semidefiniteness of $\bar{P}_{\mathrm{uni}} = \tilde{P}_{\mathrm{uni}}^{\circ k}$
for any $k \in \mathbb{N}$. -/
theorem posSemidef_adjUnifiedItemSimNat (Ru : Matrix U I ℝ) (Rg : Matrix G I ℝ) (k : ℕ) :
    (adjUnifiedItemSimNat Ru Rg k).PosSemidef :=
  posSemidef_hadamardPowNat (posSemidef_biNormGram _) k

/-- Loewner upper bound $1 - \bar{P}_{\mathrm{uni}} \succeq 0$ for
$\bar{P}_{\mathrm{uni}} = \tilde{P}_{\mathrm{uni}}^{\circ k}$ when $R_u, R_g \ge 0$
and $k \ge 1$. -/
theorem posSemidef_one_sub_adjUnifiedItemSimNat {Ru : Matrix U I ℝ} {Rg : Matrix G I ℝ}
    (hRu : ∀ u i, 0 ≤ Ru u i) (hRg : ∀ g i, 0 ≤ Rg g i) {k : ℕ} (hk : 1 ≤ k) :
    (1 - adjUnifiedItemSimNat Ru Rg k).PosSemidef :=
  posSemidef_one_sub_hadamardPowNat (posSemidef_biNormGram _)
    (posSemidef_one_sub_biNormGram (unifiedInteraction_nonneg hRu hRg)) hk

/-- Concrete non-vacuity witness on `Fin 2`: binary member–item, group–item, and member–group
interaction matrices producing non-diagonal adjusted item similarity graphs
$\bar{P}_u, \bar{P}_g, \bar{P}_{\mathrm{uni}}$ with $0 \preceq \bar{P}_* \preceq 1$ for $s = 2$. -/
theorem multiViewGraphConstruction_fin2_witness :
    let Ru : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 0]]
    let Rg : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
    (adjMemberItemSimNat Ru M 2).PosSemidef ∧
      (1 - adjMemberItemSimNat Ru M 2).PosSemidef ∧
      (adjGroupItemSimNat Rg M 2).PosSemidef ∧
      (1 - adjGroupItemSimNat Rg M 2).PosSemidef ∧
      (adjUnifiedItemSimNat Ru Rg 2).PosSemidef ∧
      (1 - adjUnifiedItemSimNat Ru Rg 2).PosSemidef := by
  dsimp only
  set Ru : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 0]]
  set Rg : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  have hRu : ∀ u i, 0 ≤ Ru u i := fun u i ↦ by fin_cases u <;> fin_cases i <;> norm_num [Ru]
  have hRg : ∀ g i, 0 ≤ Rg g i := fun g i ↦ by fin_cases g <;> fin_cases i <;> norm_num [Rg]
  have hM : ∀ g u, 0 ≤ M g u := fun g u ↦ by fin_cases g <;> fin_cases u <;> norm_num [M]
  exact ⟨posSemidef_adjMemberItemSimNat Ru M 2,
    posSemidef_one_sub_adjMemberItemSimNat hRu hM (by norm_num),
    posSemidef_adjGroupItemSimNat Rg M 2,
    posSemidef_one_sub_adjGroupItemSimNat hRg hM (by norm_num),
    posSemidef_adjUnifiedItemSimNat Ru Rg 2,
    posSemidef_one_sub_adjUnifiedItemSimNat hRu hRg (by norm_num)⟩

end SpectralAndLoewnerBounds

end Papers.arxiv_2502_09050
