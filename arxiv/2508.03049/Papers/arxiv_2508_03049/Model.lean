module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhang, Chao Yi, Mingxi Ma, Mengling He,
   Chao Wang, "Low-rankness and Smoothness Meet Subspace: A Unified Tensor Regularization for
   Hyperspectral Image Super-resolution", arXiv:2508.03049, https://arxiv.org/abs/2508.03049.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TubalTensor.Basic
public import PaperLib.LinearAlgebra.TubalTensor.LogProximal
public import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# JLRST Hyperspectral Image Super-Resolution Model (`arXiv:2508.03049`, Sections 2 & 3.1–3.3)

Formalizes the tensor preliminaries, hyperspectral/multispectral degradation model, orthogonal
spectral subspace factorization, nonlocal patch grouping, and Joint Low-Rankness and Smoothness
Tensor (JLRST) regularization objective from Sections 2 and 3.1–3.3 of Zhang et al.,
`arXiv:2508.03049`:
- Mode-`n` matricization laws `X_{(n)} = B A_{(n)}` (Definition 2.1, Eq. (1)) and mode-`n`
  circular difference gradients `∇_n(X) = X ×_n D_{I_n}` (Definition 2.3, Eq. (3));
- LR-HSI spatial degradation `X_{(3)} = Z_{(3)} B S` (Eq. (7)) and HR-MSI spectral degradation
  `Y_{(3)} = F Z_{(3)}` (Eq. (8));
- Low-dimensional spectral subspace factorization `Z = C ×_3 R` with `Rᵀ R = I_L` (Eqs. (9)–(12)),
  tube-fiber Frobenius norm preservation `‖Z(i, j, :)‖ = ‖C(i, j, :)‖`, and SVD spectral basis
  extraction from `X_{(3)}` (Eqs. (13)–(14));
- Nonlocal patch clustering `{C^n ∈ ℝ^{K_n × L × q}}_{n=1}^N`, extraction/embedding adjointness,
  mode-3 LTNN (Eq. (4)), JLRST regularizer `‖X‖_{JLRST} = ∑_{i=1}^3 α_i ‖∇_i(X)‖_{LTNN}`
  (Eq. (5)), and full JLRST HSI-SR objective (Eq. (17)).
-/

@[expose] public section

namespace Papers.arxiv_2508_03049

open TubalTensor

section ObservationAndSubspace

variable {W H S w h s L : ℕ}

/-- Linear degradation operators of the hyperspectral image super-resolution (HSI-SR) forward
model (`arXiv:2508.03049`, Section 3.1, Eqs. (7)–(8)):
- `B ∈ ℝ^{(W × H) × (W × H)}`: spatial point spread function (blurring) matrix;
- `S_down ∈ ℝ^{(W × H) × (w × h)}`: spatial downsampling matrix;
- `F ∈ ℝ^{s × S}`: multispectral sensor spectral response matrix. -/
structure HSISRObservationModel (W H S w h s : ℕ) where
  /-- Spatial point spread operator `B : ℝ^{(W × H) × (W × H)}`. -/
  B : Matrix (Fin W × Fin H) (Fin W × Fin H) ℝ
  /-- Spatial downsampling operator `S : ℝ^{(W × H) × (w × h)}`. -/
  S_down : Matrix (Fin W × Fin H) (Fin w × Fin h) ℝ
  /-- Spectral response operator `F : ℝ^{s × S}`. -/
  F : Matrix (Fin s) (Fin S) ℝ

/-- Spatial degradation forward map producing the observed LR-HSI `X ∈ ℝ^{w × h × S}` from a
target HR-HSI `Z ∈ ℝ^{W × H × S}` via `X_{(3)} = Z_{(3)} B S` (Eq. (7)). -/
def lrHSIModel (M : HSISRObservationModel W H S w h s) (Z : Tensor3 ℝ W H S) :
    Tensor3 ℝ w h S :=
  mode3Fold (mode3Unfold Z * M.B * M.S_down)

/-- Spectral degradation forward map producing the observed HR-MSI `Y ∈ ℝ^{W × H × s}` from a
target HR-HSI `Z ∈ ℝ^{W × H × S}` via `Y = Z ×_3 F` (Eq. (8)). -/
def hrMSIModel (M : HSISRObservationModel W H S w h s) (Z : Tensor3 ℝ W H S) :
    Tensor3 ℝ W H s :=
  mode3Prod Z M.F

/-- Mode-3 unfolding of `lrHSIModel M Z` satisfies `X_{(3)} = Z_{(3)} B S` (Eq. (7)). -/
theorem mode3Unfold_lrHSIModel (M : HSISRObservationModel W H S w h s) (Z : Tensor3 ℝ W H S) :
    mode3Unfold (lrHSIModel M Z) = mode3Unfold Z * M.B * M.S_down :=
  mode3Unfold_mode3Fold _

/-- Mode-3 unfolding of `hrMSIModel M Z` satisfies `Y_{(3)} = F Z_{(3)}` (Eq. (8)). -/
theorem mode3Unfold_hrMSIModel (M : HSISRObservationModel W H S w h s) (Z : Tensor3 ℝ W H S) :
    mode3Unfold (hrMSIModel M Z) = M.F * mode3Unfold Z :=
  mode3Unfold_mode3Prod Z M.F

/-- Spectral subspace reconstruction `Z = C ×_3 R` from coefficient tensor `C ∈ ℝ^{W × H × L}`
and spectral basis `R ∈ ℝ^{S × L}` (`arXiv:2508.03049`, Eq. (9)). -/
def reconstructHRHSI (R : Matrix (Fin S) (Fin L) ℝ) (C : Tensor3 ℝ W H L) :
    Tensor3 ℝ W H S :=
  mode3Prod C R

/-- Unfolded subspace factorization `Z_{(3)} = R C_{(3)}` (Eq. (10)). -/
theorem mode3Unfold_reconstructHRHSI (R : Matrix (Fin S) (Fin L) ℝ) (C : Tensor3 ℝ W H L) :
    mode3Unfold (reconstructHRHSI R C) = R * mode3Unfold C :=
  mode3Unfold_mode3Prod C R

/-- **Tube-fiber Frobenius norm preservation** (`arXiv:2508.03049`, Section 3.2): when the
spectral basis `R ∈ ℝ^{S × L}` has orthonormal columns (`Rᵀ R = I_L`), every spatial pixel
`(i, j)` satisfies `‖Z(i, j, :)‖_2 = ‖C(i, j, :)‖_2`, preserving nonlocal self-similarities
from the image domain to the subspace coefficient domain. -/
theorem tubeFiber_norm_reconstructHRHSI {R : Matrix (Fin S) (Fin L) ℝ}
    (hR : R.IsOrthonormalCols) (C : Tensor3 ℝ W H L) (i : Fin W) (j : Fin H) :
    ‖WithLp.toLp 2 (tubeFiber (reconstructHRHSI R C) i j)‖ =
      ‖WithLp.toLp 2 (tubeFiber C i j)‖ :=
  tubeFiber_norm_mode3Prod_of_isOrthonormalCols C hR i j

/-- Global Frobenius norm preservation `‖C ×_3 R‖_F = ‖C‖_F` when `Rᵀ R = I_L`. -/
theorem frobNorm_reconstructHRHSI {R : Matrix (Fin S) (Fin L) ℝ}
    (hR : R.IsOrthonormalCols) (C : Tensor3 ℝ W H L) :
    frobNorm (reconstructHRHSI R C) = frobNorm C :=
  frobNorm_mode3Prod_of_isOrthonormalCols C hR

/-- Substituted LR-HSI observation equation `X_{(3)} = R C_{(3)} B S` (Eq. (11)). -/
theorem mode3Unfold_lrHSIModel_reconstruct (M : HSISRObservationModel W H S w h s)
    (R : Matrix (Fin S) (Fin L) ℝ) (C : Tensor3 ℝ W H L) :
    mode3Unfold (lrHSIModel M (reconstructHRHSI R C)) =
      R * mode3Unfold C * M.B * M.S_down := by
  rw [mode3Unfold_lrHSIModel, mode3Unfold_reconstructHRHSI]

/-- Substituted HR-MSI observation equation `Y_{(3)} = F R C_{(3)}` (Eq. (12)). -/
theorem mode3Unfold_hrMSIModel_reconstruct (M : HSISRObservationModel W H S w h s)
    (R : Matrix (Fin S) (Fin L) ℝ) (C : Tensor3 ℝ W H L) :
    mode3Unfold (hrMSIModel M (reconstructHRHSI R C)) =
      (M.F * R) * mode3Unfold C := by
  rw [mode3Unfold_hrMSIModel, mode3Unfold_reconstructHRHSI, Matrix.mul_assoc]

/-- Top-`L` spectral basis matrix `R = U(:, 1 : L) ∈ ℝ^{S × L}` extracted from a left singular
isometry `U : EuclideanSpace ℝ (Fin S) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin S)` for `L ≤ S`
(`arXiv:2508.03049`, Eqs. (13)–(14)). -/
noncomputable def spectralBasisOfIsometry (hL : L ≤ S)
    (U : EuclideanSpace ℝ (Fin S) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin S)) :
    Matrix (Fin S) (Fin L) ℝ :=
  Matrix.of fun i j ↦
    (U (EuclideanSpace.single (Fin.castLE hL j) (1 : ℝ))).ofLp i

/-- The truncated left singular matrix `R = U(:, 1 : L)` extracted from an isometric left
singular factor satisfies `Rᵀ R = I_L` (`Matrix.IsOrthonormalCols`). -/
theorem isOrthonormalCols_spectralBasisOfIsometry (hL : L ≤ S)
    (U : EuclideanSpace ℝ (Fin S) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin S)) :
    (spectralBasisOfIsometry hL U).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, spectralBasisOfIsometry, Matrix.of_apply,
    Matrix.one_apply]
  have hinner :
      inner ℝ (U (EuclideanSpace.single (Fin.castLE hL j₁) (1 : ℝ)))
        (U (EuclideanSpace.single (Fin.castLE hL j₂) (1 : ℝ))) =
      inner ℝ (EuclideanSpace.single (Fin.castLE hL j₁) (1 : ℝ))
        (EuclideanSpace.single (Fin.castLE hL j₂) (1 : ℝ)) :=
    U.inner_map_map _ _
  rw [PiLp.inner_apply, PiLp.inner_apply] at hinner
  simp only [RCLike.inner_apply, conj_trivial] at hinner
  have hrhs :
      ∑ x : Fin S,
        (EuclideanSpace.single (Fin.castLE hL j₂) (1 : ℝ)).ofLp x *
          (EuclideanSpace.single (Fin.castLE hL j₁) (1 : ℝ)).ofLp x =
      if j₁ = j₂ then 1 else 0 := by
    rw [Finset.sum_eq_single (Fin.castLE hL j₂)]
    · simp only [PiLp.single_apply, ↓reduceIte]
      by_cases h : j₁ = j₂
      · subst h; simp
      · have hne : Fin.castLE hL j₂ ≠ Fin.castLE hL j₁ :=
          fun heq ↦ h (Fin.castLE_injective hL heq).symm
        simp [h, hne]
    · intro x _ hx
      simp [PiLp.single_apply, hx]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simpa only [mul_comm] using hinner.trans hrhs

/-- Existence of an SVD-derived orthonormal spectral basis `R ∈ ℝ^{S × L}` from the mode-3
unfolding `X_{(3)} ∈ ℝ^{S × (w × h)}` of the LR-HSI (`arXiv:2508.03049`, Eqs. (13)–(14)). -/
theorem exists_svdSpectralBasis (X : Tensor3 ℝ w h S) (hL : L ≤ S) :
    ∃ (U : EuclideanSpace ℝ (Fin S) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin S))
      (V : EuclideanSpace ℝ (Fin w × Fin h) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin w × Fin h)),
      (spectralBasisOfIsometry hL U).IsOrthonormalCols ∧
        Matrix.toEuclideanLin (mode3Unfold X) =
          U.toLinearEquiv.toLinearMap ∘ₗ
            Matrix.toLin
              ((EuclideanSpace.basisFun (Fin w × Fin h) ℝ).reindex
                (Fintype.equivFin (Fin w × Fin h))).toBasis
              (EuclideanSpace.basisFun (Fin S) ℝ).toBasis
              (Matrix.of fun (j : Fin S) (i : Fin (Fintype.card (Fin w × Fin h))) ↦
                if (j : ℕ) = (i : ℕ) then
                  (Matrix.toEuclideanLin (mode3Unfold X)).singularValues (i : ℕ)
                else 0) ∘ₗ
            V.toLinearEquiv.toLinearMap := by
  let e := (EuclideanSpace.basisFun (Fin w × Fin h) ℝ).reindex
    (Fintype.equivFin (Fin w × Fin h))
  let f := EuclideanSpace.basisFun (Fin S) ℝ
  obtain ⟨U, V, hSVD⟩ :=
    LinearMap.exists_linearIsometryEquiv_eq_comp_toLin_comp
      (Matrix.toEuclideanLin (mode3Unfold X)) e f
  exact ⟨U, V, isOrthonormalCols_spectralBasisOfIsometry hL U, hSVD⟩

end ObservationAndSubspace

section PatchClusteringAndJLRST

variable {W H S w h s L N q : ℕ}

/-- Nonlocal patch grouping structure on the `W × H` spatial grid (`arXiv:2508.03049`,
Section 3.3): partitions patches into `N` clusters, where the `n`-th cluster contains
`clusterSize n = K_n` patches, each having `q` spatial pixels indexed by `Fin q`. -/
structure PatchClustering (W H L N q : ℕ) where
  /-- Number of patches `K_n` in the `n`-th cluster. -/
  clusterSize : Fin N → ℕ
  /-- Spatial pixel coordinate `(i, j) ∈ Fin W × Fin H` of the `r`-th pixel in the `p`-th
  patch of cluster `n`. -/
  patchPixel : (n : Fin N) → Fin (clusterSize n) → Fin q → Fin W × Fin H

/-- Group tensor extraction `C ↦ C^n ∈ ℝ^{K_n × L × q}` collecting the `K_n`
subspace-coefficient patches of cluster `n` (`arXiv:2508.03049`, Section 3.3). -/
def extractGroupTensor (G : PatchClustering W H L N q) (C : Tensor3 ℝ W H L) (n : Fin N) :
    Tensor3 ℝ (G.clusterSize n) L q :=
  fun p l r ↦ C (G.patchPixel n p r).1 (G.patchPixel n p r).2 l

@[simp]
theorem extractGroupTensor_apply (G : PatchClustering W H L N q) (C : Tensor3 ℝ W H L)
    (n : Fin N) (p : Fin (G.clusterSize n)) (l : Fin L) (r : Fin q) :
    extractGroupTensor G C n p l r = C (G.patchPixel n p r).1 (G.patchPixel n p r).2 l := rfl

/-- Group extraction as an `ℝ`-linear map
`Tensor3 ℝ W H L →ₗ[ℝ] Tensor3 ℝ (G.clusterSize n) L q`. -/
def extractGroupLinearMap (G : PatchClustering W H L N q) (n : Fin N) :
    Tensor3 ℝ W H L →ₗ[ℝ] Tensor3 ℝ (G.clusterSize n) L q where
  toFun C := extractGroupTensor G C n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Frobenius adjoint embedding `H^n ↦ P_n^T(H^n) ∈ ℝ^{W × H × L}` summing patch entries back to
their spatial pixel locations `(i, j)`. -/
def patchEmbeddingAdjoint (G : PatchClustering W H L N q) (n : Fin N)
    (H_n : Tensor3 ℝ (G.clusterSize n) L q) : Tensor3 ℝ W H L :=
  fun i j l ↦
    ∑ p : Fin (G.clusterSize n), ∑ r : Fin q,
      if G.patchPixel n p r = (i, j) then H_n p l r else 0

@[simp]
theorem patchEmbeddingAdjoint_apply (G : PatchClustering W H L N q) (n : Fin N)
    (H_n : Tensor3 ℝ (G.clusterSize n) L q) (i : Fin W) (j : Fin H) (l : Fin L) :
    patchEmbeddingAdjoint G n H_n i j l =
      ∑ p : Fin (G.clusterSize n), ∑ r : Fin q,
        if G.patchPixel n p r = (i, j) then H_n p l r else 0 := rfl

/-- Exact Frobenius inner-product adjointness `⟨P_n(C), H^n⟩_F = ⟨C, P_n^T(H^n)⟩_F`. -/
theorem frobInner_extractGroup_left (G : PatchClustering W H L N q) (n : Fin N)
    (C : Tensor3 ℝ W H L) (H_n : Tensor3 ℝ (G.clusterSize n) L q) :
    frobInner (extractGroupTensor G C n) H_n =
      frobInner C (patchEmbeddingAdjoint G n H_n) := by
  simp only [frobInner_def, star_trivial, extractGroupTensor, patchEmbeddingAdjoint]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => enter [2, i]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hleft :
      ∑ p : Fin (G.clusterSize n), ∑ r : Fin q,
        C (G.patchPixel n p r).1 (G.patchPixel n p r).2 l * H_n p l r =
      ∑ p : Fin (G.clusterSize n), ∑ r : Fin q, ∑ i : Fin W, ∑ j : Fin H,
        if G.patchPixel n p r = (i, j) then C i j l * H_n p l r else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single (G.patchPixel n p r).1]
    · rw [Finset.sum_eq_single (G.patchPixel n p r).2]
      · simp
      · intro j _ hj
        have hne : G.patchPixel n p r ≠ ((G.patchPixel n p r).1, j) := by
          intro heq; exact hj (congrArg Prod.snd heq).symm
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : G.patchPixel n p r ≠ (i, j) := by
        intro heq; exact hi (congrArg Prod.fst heq).symm
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hleft]
  conv_lhs => enter [2, p]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs <;> ring

/-- Joint Low-Rankness and Smoothness Tensor (JLRST) regularizer on a third-order tensor
`‖X‖_{JLRST} = ∑_{i=1}^3 α_i ‖∇_i(X)‖_{LTNN, ε}` (`arXiv:2508.03049`, Eq. (5)). -/
noncomputable def jlrstNorm (α : Fin 3 → ℝ) (ε : ℝ) {I₁ I₂ I₃ : ℕ}
    (X : Tensor3 ℝ I₁ I₂ I₃) : ℝ :=
  ∑ t : Fin 3, α t * ltnnNorm ε (modeGrad t X)

/-- Cluster-aggregated JLRST regularizer `∑_{n=1}^N ‖C^n‖_{JLRST}` (`arXiv:2508.03049`,
Eq. (17)). -/
noncomputable def jlrstRegularizer (G : PatchClustering W H L N q) (α : Fin 3 → ℝ) (ε : ℝ)
    (C : Tensor3 ℝ W H L) : ℝ :=
  ∑ n : Fin N, jlrstNorm α ε (extractGroupTensor G C n)

/-- Quadratic data-fidelity term
`‖X_{(3)} - R C_{(3)} B S‖_F^2 + ‖Y_{(3)} - F R C_{(3)}‖_F^2` (`arXiv:2508.03049`, Eq. (15)). -/
noncomputable def jlrstFidelity (M : HSISRObservationModel W H S w h s)
    (R : Matrix (Fin S) (Fin L) ℝ) (X : Tensor3 ℝ w h S) (Y : Tensor3 ℝ W H s)
    (C : Tensor3 ℝ W H L) : ℝ :=
  frobNorm (mode3Fold (mode3Unfold X - R * mode3Unfold C * M.B * M.S_down)) ^ 2 +
    frobNorm (mode3Fold (mode3Unfold Y - M.F * R * mode3Unfold C)) ^ 2

theorem jlrstFidelity_def (M : HSISRObservationModel W H S w h s)
    (R : Matrix (Fin S) (Fin L) ℝ) (X : Tensor3 ℝ w h S) (Y : Tensor3 ℝ W H s)
    (C : Tensor3 ℝ W H L) :
    jlrstFidelity M R X Y C =
      frobNorm (mode3Fold (mode3Unfold X - R * mode3Unfold C * M.B * M.S_down)) ^ 2 +
        frobNorm (mode3Fold (mode3Unfold Y - M.F * R * mode3Unfold C)) ^ 2 := rfl

/-- Equivalence between matrix-unfolded fidelity (Eq. (15)) and tensor-domain forward-model
fidelity `‖X - lrHSIModel M (C ×_3 R)‖_F^2 + ‖Y - hrMSIModel M (C ×_3 R)‖_F^2`. -/
theorem jlrstFidelity_eq_tensorNorm (M : HSISRObservationModel W H S w h s)
    (R : Matrix (Fin S) (Fin L) ℝ) (X : Tensor3 ℝ w h S) (Y : Tensor3 ℝ W H s)
    (C : Tensor3 ℝ W H L) :
    jlrstFidelity M R X Y C =
      frobNorm (X - lrHSIModel M (reconstructHRHSI R C)) ^ 2 +
        frobNorm (Y - hrMSIModel M (reconstructHRHSI R C)) ^ 2 := by
  have h1 :
      mode3Fold (mode3Unfold X - R * mode3Unfold C * M.B * M.S_down) =
        X - lrHSIModel M (reconstructHRHSI R C) := by
    ext i j k
    have hlr := congr_fun (congr_fun (mode3Unfold_lrHSIModel_reconstruct M R C) k) (i, j)
    rw [mode3Fold_apply, Matrix.sub_apply, mode3Unfold_apply, ← hlr, mode3Unfold_apply]
    rfl
  have h2 :
      mode3Fold (mode3Unfold Y - M.F * R * mode3Unfold C) =
        Y - hrMSIModel M (reconstructHRHSI R C) := by
    ext i j k
    have hhr := congr_fun (congr_fun (mode3Unfold_hrMSIModel_reconstruct M R C) k) (i, j)
    rw [mode3Fold_apply, Matrix.sub_apply, mode3Unfold_apply, ← hhr, mode3Unfold_apply]
    rfl
  rw [jlrstFidelity, h1, h2]

/-- Full JLRST hyperspectral image super-resolution objective function (`arXiv:2508.03049`,
Eq. (17)):
`J(C) = ‖X_{(3)} - R C_{(3)} B S‖_F^2 + ‖Y_{(3)} - F R C_{(3)}‖_F^2 + ∑_{n=1}^N ‖C^n‖_{JLRST}`. -/
noncomputable def jlrstObjective (M : HSISRObservationModel W H S w h s)
    (R : Matrix (Fin S) (Fin L) ℝ) (G : PatchClustering W H L N q) (α : Fin 3 → ℝ) (ε : ℝ)
    (X : Tensor3 ℝ w h S) (Y : Tensor3 ℝ W H s) (C : Tensor3 ℝ W H L) : ℝ :=
  jlrstFidelity M R X Y C + jlrstRegularizer G α ε C

theorem jlrstObjective_def (M : HSISRObservationModel W H S w h s)
    (R : Matrix (Fin S) (Fin L) ℝ) (G : PatchClustering W H L N q) (α : Fin 3 → ℝ) (ε : ℝ)
    (X : Tensor3 ℝ w h S) (Y : Tensor3 ℝ W H s) (C : Tensor3 ℝ W H L) :
    jlrstObjective M R G α ε X Y C =
      jlrstFidelity M R X Y C + jlrstRegularizer G α ε C := rfl

end PatchClusteringAndJLRST

end Papers.arxiv_2508_03049
