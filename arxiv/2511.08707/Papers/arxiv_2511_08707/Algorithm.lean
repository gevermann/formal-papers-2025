module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuojun Tian, Mehdi Bennis, "Compositional
   Distributed Learning for Multi-View Perception: A Maximal Coding Rate Reduction Perspective",
   arXiv:2511.08707 (v1), https://arxiv.org/abs/2511.08707v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import Papers.arxiv_2511_08707.Defs

/-!
# Section III: Proposed Algorithm (Periodic Basis Fusion, Lemma 1, and CDL-MVP)

Formalizes Section III of Zhuojun Tian and Mehdi Bennis, *"Compositional Distributed Learning for
Multi-View Perception: A Maximal Coding Rate Reduction Perspective"* (`arXiv:2511.08707v1`):
* **Section III-A (`Full.tex:136-156`)**: Periodic basis fusion via truncated singular value
  decomposition (SVD), including local principal component extraction
  $\hat{\bm{U}}_{i,k} = \bm{U}_{i,k}[:, 0:p_k]$, multi-agent basis concatenation
  $\tilde{\bm{U}}_k = [\hat{\bm{U}}_{1,k}, \dots, \hat{\bm{U}}_{N,k}]$, fused basis extraction
  $\hat{\bm{U}}_{\mathrm{fuse},k} = \bar{\bm{U}}_k[:, 0:P_k]$ (Equation (4)),
  global column orthonormality, and per-round truncated SVD computational complexity
  $\sum_{k=1}^K (M d p_k + N d p_k P_k)$.
* **Section III-B (`Full.tex:158-208`)**: Orthogonal projection matrix
  $\bm{P}_k = \bm{U}_{\mathrm{fuse},k} \bm{U}_{\mathrm{fuse},k}^\top$, **Lemma 1** (`\label{l1}`,
  `Full.tex:166-168`), the projection regularization loss
  $\sum_{k=1}^K \|\bm{Z}_{i,k} - \bm{P}_k \bm{Z}_{i,k}\|_F^2$, the local training objective
  $\mathcal{L}_i(\bm{Z}_i)$ (Equation (5)), unit-sphere column feature
  normalization ensuring $\|\bm{Z}_{i,k}\|_F^2 = m_{i,k}$, and **Algorithm 1** (`\label{Alg1}`,
  Compositional Distributed Learning for Multi-View Perception, CDL-MVP).
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2511_08707

/-! ### 1. Section III-A: Periodic Basis Fusion (`Full.tex:136-156`) -/

/-- Extraction of the leading $p$ columns $\bm{U}[:, 0:p] \in \mathbb{R}^{d \times p}$ from a
left singular vector matrix $\bm{U} \in \mathbb{R}^{d \times d}$ for $p \le d$
(`Full.tex:139-140`, Equation (4) `\label{get_Ufuse}`, `Full.tex:147-151`). -/
def extractLeadingCols {d p : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (hp : p ≤ d) :
    Matrix (Fin d) (Fin p) ℝ :=
  U.submatrix id (Fin.castLE hp)

/-- Definitional expansion of `extractLeadingCols`. -/
theorem extractLeadingCols_def {d p : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (hp : p ≤ d) :
    extractLeadingCols U hp = U.submatrix id (Fin.castLE hp) := by rfl

@[simp]
theorem extractLeadingCols_apply {d p : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (hp : p ≤ d)
    (r : Fin d) (c : Fin p) :
    extractLeadingCols U hp r c = U r (Fin.castLE hp c) := by rfl

/-- If $\bm{U} \in \mathbb{R}^{d \times d}$ has orthonormal columns, then its leading $p \le d$
columns $\bm{U}[:, 0:p] \in \mathbb{R}^{d \times p}$ are orthonormal (`Full.tex:139, 152`). -/
theorem isOrthonormalCols_extractLeadingCols {d p : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U.IsOrthonormalCols) (hp : p ≤ d) :
    (extractLeadingCols U hp).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hU ⊢
  ext a b
  have hab : (Uᵀ * U) (Fin.castLE hp a) (Fin.castLE hp b) =
      (1 : Matrix (Fin d) (Fin d) ℝ) (Fin.castLE hp a) (Fin.castLE hp b) :=
    congrFun (congrFun hU _) _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, extractLeadingCols_apply,
    Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hp).eq_iff] using hab

/-- If $\bm{U} \in \mathrm{O}(d)$ is an orthogonal matrix, then its leading $p \le d$ columns
$\bm{U}[:, 0:p] \in \mathbb{R}^{d \times p}$ have orthonormal columns (`Full.tex:139, 152`). -/
theorem isOrthonormalCols_extractLeadingCols_of_mem_orthogonalGroup {d p : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hp : p ≤ d) :
    (extractLeadingCols U hp).IsOrthonormalCols := by
  refine isOrthonormalCols_extractLeadingCols ?_ hp
  rw [Matrix.isOrthonormalCols_iff]
  exact (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU

/-- If $\bm{U} \in \mathrm{U}(d, \mathbb{R})$ is a real unitary matrix, then its leading
$p \le d$ columns $\bm{U}[:, 0:p] \in \mathbb{R}^{d \times p}$ have orthonormal columns
(`Full.tex:139, 152`). -/
theorem isOrthonormalCols_extractLeadingCols_of_mem_unitaryGroup {d p : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℝ) (hp : p ≤ d) :
    (extractLeadingCols U hp).IsOrthonormalCols := by
  refine isOrthonormalCols_extractLeadingCols ?_ hp
  rw [Matrix.isOrthonormalCols_iff, ← Matrix.conjTranspose_eq_transpose_of_trivial U,
    ← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp hU

/-- Local principal component basis $\hat{\bm{U}}_{i,k} = \bm{U}_{i,k}[:, 0:p_k] \in
\mathbb{R}^{d \times p_k}$ obtained from the leading $p_k$ left singular vectors of agent $i$'s
class-$k$ feature matrix $\bm{Z}_{i,k} \in \mathbb{R}^{d \times m_{i,k}}$ (`Full.tex:138-140`). -/
noncomputable def localPrincipalBasis {d m_ik p_k : ℕ}
    (Z_ik : Matrix (Fin d) (Fin m_ik) ℝ) (hp : p_k ≤ d) : Matrix (Fin d) (Fin p_k) ℝ :=
  ((Matrix.exists_unitary_full_svd Z_ik).choose : Matrix (Fin d) (Fin d) ℝ).submatrix id
    (Fin.castLE hp)

/-- Definitional expansion of `localPrincipalBasis`. -/
theorem localPrincipalBasis_def {d m_ik p_k : ℕ}
    (Z_ik : Matrix (Fin d) (Fin m_ik) ℝ) (hp : p_k ≤ d) :
    localPrincipalBasis Z_ik hp =
      ((Matrix.exists_unitary_full_svd Z_ik).choose : Matrix (Fin d) (Fin d) ℝ).submatrix id
        (Fin.castLE hp) := by rfl

/-- `localPrincipalBasis` is `extractLeadingCols` applied to the left singular matrix of the
full unitary SVD of $\bm{Z}_{i,k}$. -/
theorem localPrincipalBasis_eq_extractLeadingCols {d m_ik p_k : ℕ}
    (Z_ik : Matrix (Fin d) (Fin m_ik) ℝ) (hp : p_k ≤ d) :
    localPrincipalBasis Z_ik hp =
      extractLeadingCols
        ((Matrix.exists_unitary_full_svd Z_ik).choose : Matrix (Fin d) (Fin d) ℝ) hp := by rfl

@[simp]
theorem localPrincipalBasis_apply {d m_ik p_k : ℕ}
    (Z_ik : Matrix (Fin d) (Fin m_ik) ℝ) (hp : p_k ≤ d) (r : Fin d) (c : Fin p_k) :
    localPrincipalBasis Z_ik hp r c =
      ((Matrix.exists_unitary_full_svd Z_ik).choose : Matrix (Fin d) (Fin d) ℝ) r
        (Fin.castLE hp c) := by rfl

/-- The local principal basis $\hat{\bm{U}}_{i,k} = \bm{U}_{i,k}[:, 0:p_k]$ has orthonormal
columns (`Full.tex:139-140`). -/
theorem isOrthonormalCols_localPrincipalBasis {d m_ik p_k : ℕ}
    (Z_ik : Matrix (Fin d) (Fin m_ik) ℝ) (hp : p_k ≤ d) :
    (localPrincipalBasis Z_ik hp).IsOrthonormalCols := by
  rw [localPrincipalBasis_eq_extractLeadingCols]
  exact isOrthonormalCols_extractLeadingCols_of_mem_unitaryGroup
    (Matrix.exists_unitary_full_svd Z_ik).choose.2 hp

private theorem mul_toEuclideanLin_eq {ι κ μ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) (x : EuclideanSpace ℝ μ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private theorem norm_transpose_toEuclideanLin_sq {d : ℕ} {κ : Type*}
    [Fintype κ] (M : Matrix (Fin d) κ ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖Mᵀ.toEuclideanLin x‖ ^ 2 = ⟪x, (M * Mᵀ).toEuclideanLin x⟫_ℝ := by
  classical
  have hconj : Mᵀ = Mᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  calc ‖Mᵀ.toEuclideanLin x‖ ^ 2
      = ⟪Mᴴ.toEuclideanLin x, Mᴴ.toEuclideanLin x⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, hconj]
    _ = ⟪x, M.toEuclideanLin (Mᴴ.toEuclideanLin x)⟫_ℝ := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    _ = ⟪x, (M * Mᵀ).toEuclideanLin x⟫_ℝ := by
        rw [← hconj, mul_toEuclideanLin_eq]

private theorem isTopLeftSingularBasis_submatrix_equiv {d : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix (Fin d) ι ℝ) (e : κ ≃ ι) {r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : Matrix.IsTopLeftSingularBasis (A.submatrix id e) r U) :
    Matrix.IsTopLeftSingularBasis A r U := by
  let B := A.submatrix id e
  change Matrix.IsTopLeftSingularBasis B r U at hU
  let P_e : Matrix ι κ ℝ := Matrix.of fun i k ↦ if e k = i then 1 else 0
  have hP_e : P_e.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P_e, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e k₁)]
    · by_cases hk : k₁ = k₂
      · subst hk; simp
      · have hne : e k₁ ≠ e k₂ := fun h ↦ hk (e.injective h)
        simp [hk, Ne.symm hne]
    · intro i _ hi
      simp [Ne.symm hi]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hB_eq : B = A * P_e := by
    ext i k
    simp only [B, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, P_e, Matrix.of_apply]
    rw [Finset.sum_eq_single (e k)]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hB_mul : B * Bᵀ = A * Aᵀ := by
    ext i j
    simp only [B, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply]
    exact Equiv.sum_comp e fun a ↦ A i a * A j a
  have hP_eT : P_eᵀ.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
    ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P_e, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm i₁)]
    · by_cases hi : i₁ = i₂
      · subst hi; simp
      · simp only [Equiv.apply_symm_apply, hi, ↓reduceIte, mul_zero]
    · intro k _ hk
      have hne : e k ≠ i₁ := fun h ↦ hk (e.symm_apply_eq.mpr h.symm).symm
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hB_sv : ∀ k : ℕ, B.singularValue k = A.singularValue k := by
    intro k
    rw [show B = A * (P_eᵀ)ᵀ by rw [Matrix.transpose_transpose]; exact hB_eq]
    exact hP_eT.singularValue_mul_transpose_right A k
  have hBt_norm : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖Bᵀ.toEuclideanLin x‖ = ‖Aᵀ.toEuclideanLin x‖ := by
    intro x
    have h1 : ‖Bᵀ.toEuclideanLin x‖ ^ 2 = ‖Aᵀ.toEuclideanLin x‖ ^ 2 := by
      rw [norm_transpose_toEuclideanLin_sq B x, norm_transpose_toEuclideanLin_sq A x, hB_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  rcases hU with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro x hx
    have h2' := h2 x hx
    rwa [hB_mul] at h2'
  · intro x hx
    have hle := h3 x hx
    rwa [hB_sv, hBt_norm] at hle
  · intro y hy
    have hle := h4 y hy
    rwa [hB_sv, hBt_norm] at hle

/-- Extracting the leading $r \le d$ columns of $\bm{U}$ from any full unitary SVD of
$\bm{A} \in \mathbb{R}^{d \times m}$ produces a top-$r$ left singular basis of $\bm{A}$. -/
theorem isTopLeftSingularBasis_extractLeadingCols_of_isUnitaryFullSVD {d m r : ℕ}
    {U : Matrix.unitaryGroup (Fin d) ℝ} {σ : Fin (min d m) → ℝ}
    {V : Matrix.unitaryGroup (Fin m) ℝ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hD : Matrix.IsUnitaryFullSVD A U σ V) (hr : r ≤ d) :
    Matrix.IsTopLeftSingularBasis A r
      (extractLeadingCols (U : Matrix (Fin d) (Fin d) ℝ) hr) := by
  let Umat : Matrix (Fin d) (Fin d) ℝ := (U : Matrix (Fin d) (Fin d) ℝ)
  have hconjU : Umatᵀ = Umatᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial Umat).symm
  have hUtU : Umatᵀ * Umat = 1 := by
    rw [hconjU, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp U.2
  have hUUt : Umat * Umatᵀ = 1 := by
    rw [hconjU, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp U.2
  have hUT_orth : Umatᵀ.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
    exact hUUt
  let μ : Fin d → ℝ := fun j ↦ if hj : j.1 < min d m then σ ⟨j.1, hj⟩ ^ 2 else 0
  have hσ_sq :
      Matrix.rectDiagMatrix σ * (Matrix.rectDiagMatrix σ)ᴴ = Matrix.diagonal μ := by
    rw [Matrix.rectDiagMatrix_mul_conjTranspose]
    congr 1
    funext j
    by_cases hj : j.1 < min d m
    · simp only [μ, dite_eq_left hj, star_trivial, sq]
    · simp only [μ, dite_eq_right hj]
  have hAAt : A * Aᵀ = Umat * Matrix.diagonal μ * Umatᵀ := by
    have hD_gram := Matrix.mul_conjTranspose_mul_eq_of_isUnitaryFullSVD hD
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hD_gram
    calc A * Aᵀ
        = (A * Aᴴ) * (Umat * Umatᵀ) := by
          rw [hUUt, Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial A]
      _ = ((A * Aᴴ) * Umat) * Umatᵀ := by simp only [Matrix.mul_assoc]
      _ = (Umat * (Matrix.rectDiagMatrix σ * (Matrix.rectDiagMatrix σ)ᴴ)) * Umatᵀ := by
          change ((A * Aᴴ) * (U : Matrix (Fin d) (Fin d) ℝ)) * Umatᵀ = _
          rw [hD_gram]
      _ = Umat * Matrix.diagonal μ * Umatᵀ := by rw [hσ_sq]
  have hμ_sv : ∀ j : Fin d, μ j = A.singularValue j.1 ^ 2 := fun j ↦ by
    by_cases hj : j.1 < min d m
    · simp only [μ, dite_eq_left hj]
      rw [Matrix.singularValues_eq_of_isUnitaryFullSVD hD ⟨j.1, hj⟩, Matrix.singularValue_def]
    · simp only [μ, dite_eq_right hj]
      have hrk : A.rank ≤ j.1 := by
        have h1 : A.rank ≤ d := by simpa only [Fintype.card_fin] using A.rank_le_card_height
        have h2 : A.rank ≤ m := by simpa only [Fintype.card_fin] using A.rank_le_card_width
        have h3 : A.rank ≤ min d m := le_min h1 h2
        omega
      rw [Matrix.singularValue_eq_zero_of_rank_le hrk, zero_pow two_ne_zero]
  have hU_orth : (extractLeadingCols Umat hr).IsOrthonormalCols :=
    isOrthonormalCols_extractLeadingCols_of_mem_unitaryGroup U.2 hr
  have hcoord_norm : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖x‖ ^ 2 = ∑ j : Fin d, ((Umatᵀ.toEuclideanLin x).ofLp j) ^ 2 := fun x ↦ by
    rw [← hUT_orth.norm_toEuclideanLin x, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hAt_norm : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖Aᵀ.toEuclideanLin x‖ ^ 2 =
        ∑ j : Fin d, A.singularValue j.1 ^ 2 * ((Umatᵀ.toEuclideanLin x).ofLp j) ^ 2 := by
    intro x
    have hconjA : Aᵀ = Aᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial A).symm
    have h1 : ‖Aᵀ.toEuclideanLin x‖ ^ 2 = ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ := by
      calc ‖Aᵀ.toEuclideanLin x‖ ^ 2
          = ⟪Aᴴ.toEuclideanLin x, Aᴴ.toEuclideanLin x⟫_ℝ := by
            rw [← real_inner_self_eq_norm_sq, hconjA]
        _ = ⟪x, A.toEuclideanLin (Aᴴ.toEuclideanLin x)⟫_ℝ := by
            rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
        _ = ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ := by
            rw [← hconjA, mul_toEuclideanLin_eq]
    calc ‖Aᵀ.toEuclideanLin x‖ ^ 2
        = ⟪x, (A * Aᵀ).toEuclideanLin x⟫_ℝ := h1
      _ = ⟪x, Umat.toEuclideanLin
            ((Matrix.diagonal μ).toEuclideanLin (Umatᵀ.toEuclideanLin x))⟫_ℝ := by
          rw [hAAt, mul_toEuclideanLin_eq, mul_toEuclideanLin_eq]
      _ = ⟪Umatᴴ.toEuclideanLin x,
            (Matrix.diagonal μ).toEuclideanLin (Umatᵀ.toEuclideanLin x)⟫_ℝ := by
          rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      _ = ⟪Umatᵀ.toEuclideanLin x,
            (Matrix.diagonal μ).toEuclideanLin (Umatᵀ.toEuclideanLin x)⟫_ℝ := by
          rw [← hconjU]
      _ = ∑ j : Fin d, A.singularValue j.1 ^ 2 * ((Umatᵀ.toEuclideanLin x).ofLp j) ^ 2 := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change ((Matrix.diagonal μ) *ᵥ (Umatᵀ *ᵥ x.ofLp)) j *
            (Umatᵀ.toEuclideanLin x).ofLp j = _
          rw [Matrix.mulVec_diagonal]
          change μ j * (Umatᵀ.toEuclideanLin x).ofLp j * (Umatᵀ.toEuclideanLin x).ofLp j = _
          rw [hμ_sv j]
          ring
  have hmem_coord : ∀ {x : EuclideanSpace ℝ (Fin d)},
      x ∈ LinearMap.range (extractLeadingCols Umat hr).toEuclideanLin →
        ∀ j : Fin d, r ≤ j.1 → (Umatᵀ.toEuclideanLin x).ofLp j = 0 := by
    rintro x ⟨y, rfl⟩ j hj
    rw [← mul_toEuclideanLin_eq]
    change ((Umatᵀ * extractLeadingCols Umat hr) *ᵥ y.ofLp) j = 0
    have hzero_row : ∀ a : Fin r, (Umatᵀ * extractLeadingCols Umat hr) j a = 0 := fun a ↦ by
      have hab : (Umatᵀ * Umat) j (Fin.castLE hr a) =
          (1 : Matrix (Fin d) (Fin d) ℝ) j (Fin.castLE hr a) := congrFun (congrFun hUtU j) _
      have hne : j ≠ Fin.castLE hr a := fun h ↦ by
        have hval := congrArg Fin.val h
        simp only [Fin.val_castLE] at hval
        omega
      simp only [Matrix.mul_apply, Matrix.transpose_apply, extractLeadingCols_apply,
        Matrix.one_apply, hne, ↓reduceIte] at hab ⊢
      exact hab
    simp [Matrix.mulVec, dotProduct, hzero_row]
  have horth_coord : ∀ {y : EuclideanSpace ℝ (Fin d)},
      y ∈ (LinearMap.range (extractLeadingCols Umat hr).toEuclideanLin)ᗮ →
        ∀ j : Fin d, j.1 < r → (Umatᵀ.toEuclideanLin y).ofLp j = 0 := by
    intro y hy j hj
    let ej : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single ⟨j.1, hj⟩ 1
    have hmem : (extractLeadingCols Umat hr).toEuclideanLin ej ∈
        LinearMap.range (extractLeadingCols Umat hr).toEuclideanLin := ⟨ej, rfl⟩
    have hperp := hy _ hmem
    have heq : (extractLeadingCols Umat hr).toEuclideanLin ej =
        Umat.toEuclideanLin (EuclideanSpace.single j 1) := by
      ext i
      change (extractLeadingCols Umat hr *ᵥ ej.ofLp) i =
        (Umat *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i
      simp only [Matrix.mulVec, dotProduct, ej]
      rw [Finset.sum_eq_single ⟨j.1, hj⟩, Finset.sum_eq_single j]
      · simp [extractLeadingCols_apply, Fin.castLE]
      · intro a _ ha; simp [ha]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · intro a _ ha; simp [ha]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [heq, ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← hconjU] at hperp
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using hperp
  refine ⟨hU_orth, ?_, ?_, ?_⟩
  · intro x hx
    let c := Umatᵀ.toEuclideanLin x
    let y' : EuclideanSpace ℝ (Fin r) :=
      WithLp.toLp 2 fun a ↦ μ (Fin.castLE hr a) * c.ofLp (Fin.castLE hr a)
    refine ⟨y', ?_⟩
    have hlin : (extractLeadingCols Umat hr).toEuclideanLin y' =
        Umat.toEuclideanLin ((Matrix.diagonal μ).toEuclideanLin c) := by
      ext i
      change (extractLeadingCols Umat hr *ᵥ y'.ofLp) i =
        (Umat *ᵥ (Matrix.diagonal μ *ᵥ c.ofLp)) i
      have hdiag : Matrix.diagonal μ *ᵥ c.ofLp = fun j ↦ μ j * c.ofLp j :=
        funext fun j ↦ Matrix.mulVec_diagonal μ c.ofLp j
      rw [hdiag]
      simp only [Matrix.mulVec, dotProduct, y']
      have hsplit :
          (∑ j : Fin d, Umat i j * (μ j * c.ofLp j)) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < r),
              Umat i j * (μ j * c.ofLp j) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
        have hj : r ≤ j.1 := by simpa using hnot
        rw [hmem_coord hx j hj, mul_zero, mul_zero]
      rw [hsplit]
      refine Finset.sum_bij (fun a _ ↦ Fin.castLE hr a)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
        (fun _ _ _ _ h ↦ Fin.castLE_injective hr h)
        (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun a _ ↦ ?_
      simp [extractLeadingCols_apply]
    rw [hlin, hAAt, mul_toEuclideanLin_eq, mul_toEuclideanLin_eq]
  · intro x hx
    split_ifs with hr0
    · simp
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      refine (sq_le_sq₀ (mul_nonneg (Matrix.singularValue_nonneg A _) (norm_nonneg x))
        (norm_nonneg _)).mp ?_
      rw [mul_pow, hcoord_norm x, hAt_norm x, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : j.1 < r
      · have hanti := Matrix.singularValue_antitone A (show j.1 ≤ r - 1 by omega)
        have hsq : A.singularValue (r - 1) ^ 2 ≤ A.singularValue j.1 ^ 2 :=
          pow_le_pow_left₀ (Matrix.singularValue_nonneg A _) hanti 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      · have hj' : r ≤ j.1 := by omega
        rw [hmem_coord hx j hj']
        simp
  · intro y hy
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Matrix.singularValue_nonneg A r) (norm_nonneg y))).mp ?_
    rw [mul_pow, hcoord_norm y, hAt_norm y, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j.1 < r
    · rw [horth_coord hy j hj]
      simp
    · have hanti := Matrix.singularValue_antitone A (show r ≤ j.1 by omega)
      have hsq : A.singularValue j.1 ^ 2 ≤ A.singularValue r ^ 2 :=
        pow_le_pow_left₀ (Matrix.singularValue_nonneg A _) hanti 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- The local principal basis $\hat{\bm{U}}_{i,k} = \bm{U}_{i,k}[:, 0:p_k]$ is a top-$p_k$ left
singular basis of $\bm{Z}_{i,k}$ (`Full.tex:138-140`). -/
theorem isTopLeftSingularBasis_localPrincipalBasis {d m_ik p_k : ℕ}
    (Z_ik : Matrix (Fin d) (Fin m_ik) ℝ) (hp : p_k ≤ d) :
    Matrix.IsTopLeftSingularBasis Z_ik p_k (localPrincipalBasis Z_ik hp) := by
  rw [localPrincipalBasis_eq_extractLeadingCols]
  rcases (Matrix.exists_unitary_full_svd Z_ik).choose_spec with ⟨_, _, hSVD, _⟩
  exact isTopLeftSingularBasis_extractLeadingCols_of_isUnitaryFullSVD hSVD hp

/-- Fused class-$k$ basis matrix $\hat{\bm{U}}_{\mathrm{fuse},k} = \bar{\bm{U}}_k[:, 0:P_k] \in
\mathbb{R}^{d \times P_k}$ obtained directly from the leading $P_k$ left singular vectors of a
full unitary SVD of $\tilde{\bm{U}}_k = [\hat{\bm{U}}_{1,k}, \dots, \hat{\bm{U}}_{N,k}]$
(Equation (4), `Full.tex:144-152`). -/
noncomputable def fusedBasis {N d P_k : ℕ} {p : Fin N → ℕ}
    (U_hat : (i : Fin N) → Matrix (Fin d) (Fin (p i)) ℝ) (hP : P_k ≤ d) :
    Matrix (Fin d) (Fin P_k) ℝ :=
  extractLeadingCols
    ((Matrix.exists_unitary_full_svd
      ((Matrix.sigmaFromCols U_hat).submatrix id
        (Fintype.equivFin (Σ i : Fin N, Fin (p i))).symm)).choose :
      Matrix (Fin d) (Fin d) ℝ)
    hP

/-- Definitional expansion of `fusedBasis`. -/
theorem fusedBasis_def {N d P_k : ℕ} {p : Fin N → ℕ}
    (U_hat : (i : Fin N) → Matrix (Fin d) (Fin (p i)) ℝ) (hP : P_k ≤ d) :
    fusedBasis U_hat hP =
      extractLeadingCols
        ((Matrix.exists_unitary_full_svd
          ((Matrix.sigmaFromCols U_hat).submatrix id
            (Fintype.equivFin (Σ i : Fin N, Fin (p i))).symm)).choose :
          Matrix (Fin d) (Fin d) ℝ)
        hP := by rfl

/-- `fusedBasis U_hat hP` is a top-$P_k$ left singular basis of `Matrix.sigmaFromCols U_hat`. -/
theorem isTopLeftSingularBasis_fusedBasis {N d P_k : ℕ} {p : Fin N → ℕ}
    (U_hat : (i : Fin N) → Matrix (Fin d) (Fin (p i)) ℝ) (hP : P_k ≤ d) :
    Matrix.IsTopLeftSingularBasis (Matrix.sigmaFromCols U_hat) P_k (fusedBasis U_hat hP) := by
  let e := (Fintype.equivFin (Σ i : Fin N, Fin (p i))).symm
  rcases (Matrix.exists_unitary_full_svd
      ((Matrix.sigmaFromCols U_hat).submatrix id e)).choose_spec with ⟨_, _, hSVD, _⟩
  exact isTopLeftSingularBasis_submatrix_equiv (Matrix.sigmaFromCols U_hat) e
    (isTopLeftSingularBasis_extractLeadingCols_of_isUnitaryFullSVD hSVD hP)

/-- **Global orthogonalization of the fused basis** (`Full.tex:152`): the fused basis matrix
$\hat{\bm{U}}_{\mathrm{fuse},k} \in \mathbb{R}^{d \times P_k}$ has orthonormal columns. -/
theorem isOrthonormalCols_fusedBasis {N d P_k : ℕ} {p : Fin N → ℕ}
    (U_hat : (i : Fin N) → Matrix (Fin d) (Fin (p i)) ℝ) (hP : P_k ≤ d) :
    (fusedBasis U_hat hP).IsOrthonormalCols :=
  ((Matrix.isTopLeftSingularBasis_def (Matrix.sigmaFromCols U_hat) P_k (fusedBasis U_hat hP)).mp
    (isTopLeftSingularBasis_fusedBasis U_hat hP)).1

/-- Per-round truncated SVD computational complexity across all $K$ classes and $N$ agents
(`Full.tex:154`):
$$\sum_{k=1}^K \left(M d p_k + N d p_k P_k\right), \quad M = \sum_{i=1}^N m_i.$$ -/
def svdRoundComplexity {N K : ℕ} (d : ℕ) (m : Fin N → ℕ) (p P : Fin K → ℕ) : ℕ :=
  ∑ k : Fin K, ((∑ i : Fin N, m i) * d * p k + N * d * p k * P k)

/-- Definitional expansion of `svdRoundComplexity`. -/
theorem svdRoundComplexity_def {N K : ℕ} (d : ℕ) (m : Fin N → ℕ) (p P : Fin K → ℕ) :
    svdRoundComplexity d m p P =
      ∑ k : Fin K, ((∑ i : Fin N, m i) * d * p k + N * d * p k * P k) := by rfl

/-- Factored form of the per-round truncated SVD computational cost (`Full.tex:154`):
$$\sum_{k=1}^K \left(M d p_k + N d p_k P_k\right) =
\sum_{k=1}^K d p_k \left(M + N P_k\right).$$ -/
theorem svdRoundComplexity_eq_sum_mul {N K : ℕ} (d : ℕ) (m : Fin N → ℕ) (p P : Fin K → ℕ) :
    svdRoundComplexity d m p P =
      ∑ k : Fin K, d * p k * ((∑ i : Fin N, m i) + N * P k) := by
  rw [svdRoundComplexity_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The per-round truncated SVD complexity is strictly positive whenever $d > 0$ and at least one
class has positive local and fused basis dimensions $p_k, P_k > 0$ across $N > 0$ agents. -/
theorem svdRoundComplexity_pos {N K d : ℕ} {m : Fin N → ℕ} {p P : Fin K → ℕ}
    (hN : 0 < N) (hd : 0 < d) (k₀ : Fin K) (hp : 0 < p k₀) (hP : 0 < P k₀) :
    0 < svdRoundComplexity d m p P := by
  rw [svdRoundComplexity_def]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k₀))
  have hterm : 0 < N * d * p k₀ * P k₀ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hN hd) hp) hP
  omega

/-! ### 2. Section III-B: Orthogonal Projection Operator and Lemma 1 (`Full.tex:158-168`) -/

/-- The class-$k$ subspace projection matrix (`Full.tex:162`):
$$\bm{P}_k = \bm{U}_{\mathrm{fuse},k} \bm{U}_{\mathrm{fuse},k}^\top \in
\mathbb{R}^{d \times d}.$$ -/
def projMatrix {d P_k : ℕ} (U_fuse : Matrix (Fin d) (Fin P_k) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  U_fuse * U_fuseᵀ

/-- Definitional expansion of `projMatrix`. -/
theorem projMatrix_def {d P_k : ℕ} (U_fuse : Matrix (Fin d) (Fin P_k) ℝ) :
    projMatrix U_fuse = U_fuse * U_fuseᵀ := by rfl

@[simp]
theorem projMatrix_apply {d P_k : ℕ} (U_fuse : Matrix (Fin d) (Fin P_k) ℝ) (r s : Fin d) :
    projMatrix U_fuse r s = ∑ j : Fin P_k, U_fuse r j * U_fuse s j := by
  simp [projMatrix_def, Matrix.mul_apply]

/-- **Lemma 1 (idempotence)** (`\label{l1}`, `Full.tex:166-168`): for any fused basis
$\bm{U}_{\mathrm{fuse},k} \in \mathbb{R}^{d \times P_k}$ with orthonormal columns,
$\bm{P}_k^2 = \bm{P}_k$. -/
theorem lemma1_projMatrix_sq {d P_k : ℕ} {U_fuse : Matrix (Fin d) (Fin P_k) ℝ}
    (hU : U_fuse.IsOrthonormalCols) :
    projMatrix U_fuse * projMatrix U_fuse = projMatrix U_fuse := by
  rw [projMatrix_def, Matrix.mul_assoc, ← Matrix.mul_assoc U_fuseᵀ,
    Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul]

/-- **Lemma 1 (symmetry)** (`\label{l1}`, `Full.tex:166-168`):
$\bm{P}_k^\top = \bm{P}_k$. -/
theorem lemma1_projMatrix_transpose {d P_k : ℕ} (U_fuse : Matrix (Fin d) (Fin P_k) ℝ) :
    (projMatrix U_fuse)ᵀ = projMatrix U_fuse := by
  rw [projMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- **Lemma 1 (orthogonal projection operator identity)** (`\label{l1}`, `Full.tex:166-168`):
for any $\bm{U}_{\mathrm{fuse},k} \in \mathbb{R}^{d \times P_k}$ with orthonormal columns,
$\bm{P}_k$ acts on $\mathbb{R}^d$ as the Euclidean orthogonal projection (`starProjection`) onto
the column subspace $\mathrm{range}(\bm{U}_{\mathrm{fuse},k})$. -/
theorem lemma1_projMatrix_eq_starProjection {d P_k : ℕ} {U_fuse : Matrix (Fin d) (Fin P_k) ℝ}
    (hU : U_fuse.IsOrthonormalCols) :
    LinearMap.toContinuousLinearMap (projMatrix U_fuse).toEuclideanLin =
      (LinearMap.range U_fuse.toEuclideanLin).starProjection := by
  rw [projMatrix_def]
  exact hU.toEuclideanLin_mul_transpose_eq_starProjection

/-- **Lemma 1 (subspace image)** (`\label{l1}`, `Full.tex:166-168`): for any
$\bm{U}_{\mathrm{fuse},k} \in \mathbb{R}^{d \times P_k}$ with orthonormal columns, the range of
$\bm{P}_k$ coincides with the column subspace spanned by $\bm{U}_{\mathrm{fuse},k}$. -/
theorem lemma1_projMatrix_range {d P_k : ℕ} {U_fuse : Matrix (Fin d) (Fin P_k) ℝ}
    (hU : U_fuse.IsOrthonormalCols) :
    LinearMap.range (projMatrix U_fuse).toEuclideanLin =
      LinearMap.range U_fuse.toEuclideanLin := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine ⟨U_fuseᵀ.toEuclideanLin x, ?_⟩
    rw [projMatrix_def]
    ext i
    exact congrFun (Matrix.mulVec_mulVec x.ofLp U_fuse U_fuseᵀ) i
  · rintro _ ⟨y, rfl⟩
    refine ⟨U_fuse.toEuclideanLin y, ?_⟩
    have hmul : projMatrix U_fuse * U_fuse = U_fuse := by
      rw [projMatrix_def, Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hU, Matrix.mul_one]
    calc
      (projMatrix U_fuse).toEuclideanLin (U_fuse.toEuclideanLin y)
        = (projMatrix U_fuse * U_fuse).toEuclideanLin y := by
            ext i
            exact congrFun (Matrix.mulVec_mulVec y.ofLp (projMatrix U_fuse) U_fuse) i
      _ = U_fuse.toEuclideanLin y := by rw [hmul]

/-- Every vector projected by $\bm{P}_k$ lies in the subspace spanned by the basis
$\bm{U}_{\mathrm{fuse},k}$ (`Full.tex:167-168`). -/
theorem lemma1_projMatrix_mem_range {d P_k : ℕ} (U_fuse : Matrix (Fin d) (Fin P_k) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (projMatrix U_fuse).toEuclideanLin x ∈ LinearMap.range U_fuse.toEuclideanLin := by
  refine ⟨U_fuseᵀ.toEuclideanLin x, ?_⟩
  rw [projMatrix_def]
  ext i
  exact congrFun (Matrix.mulVec_mulVec x.ofLp U_fuse U_fuseᵀ) i

/-- **Lemma 1 (subspace invariance)** (`\label{l1}`, `Full.tex:166-168`): for any
$\bm{U}_{\mathrm{fuse},k} \in \mathbb{R}^{d \times P_k}$ with orthonormal columns, $\bm{P}_k$ acts
as the identity on $\mathrm{range}(\bm{U}_{\mathrm{fuse},k})$. -/
theorem lemma1_projMatrix_apply_of_mem {d P_k : ℕ} {U_fuse : Matrix (Fin d) (Fin P_k) ℝ}
    (hU : U_fuse.IsOrthonormalCols) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ LinearMap.range U_fuse.toEuclideanLin) :
    (projMatrix U_fuse).toEuclideanLin x = x := by
  have hstar :
      (LinearMap.range U_fuse.toEuclideanLin).starProjection x =
        (projMatrix U_fuse).toEuclideanLin x :=
    DFunLike.congr_fun (lemma1_projMatrix_eq_starProjection hU).symm x
  rw [← hstar]
  exact Submodule.starProjection_eq_self_iff.mpr hx

/-- **Lemma 1** (`\label{l1}`, `Full.tex:166-168`): for any basis matrix
$\bm{U}_{\mathrm{fuse},k} \in \mathbb{R}^{d \times P_k}$ with orthonormal columns,
$\bm{P}_k = \bm{U}_{\mathrm{fuse},k}\bm{U}_{\mathrm{fuse},k}^\top \in \mathbb{R}^{d \times d}$ is
the orthogonal projection operator onto the subspace spanned by $\bm{U}_{\mathrm{fuse},k}$,
satisfying $\bm{P}_k^2 = \bm{P}_k$ and $\bm{P}_k^\top = \bm{P}_k$. -/
theorem lemma1_orthogonal_projection {d P_k : ℕ} {U_fuse : Matrix (Fin d) (Fin P_k) ℝ}
    (hU : U_fuse.IsOrthonormalCols) :
    projMatrix U_fuse * projMatrix U_fuse = projMatrix U_fuse ∧
      (projMatrix U_fuse)ᵀ = projMatrix U_fuse ∧
      LinearMap.toContinuousLinearMap (projMatrix U_fuse).toEuclideanLin =
        (LinearMap.range U_fuse.toEuclideanLin).starProjection ∧
      LinearMap.range (projMatrix U_fuse).toEuclideanLin =
        LinearMap.range U_fuse.toEuclideanLin ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        (projMatrix U_fuse).toEuclideanLin x ∈ LinearMap.range U_fuse.toEuclideanLin :=
  ⟨lemma1_projMatrix_sq hU,
    lemma1_projMatrix_transpose U_fuse,
    lemma1_projMatrix_eq_starProjection hU,
    lemma1_projMatrix_range hU,
    lemma1_projMatrix_mem_range U_fuse⟩

/-! ### 3. Section III-B: Projection Loss, Local Objective (Equation (5)), and Normalization -/

/-- Projection $\bm{P}_k \bm{Z}_{i,k} \in \mathbb{R}^{d \times m_{i,k}}$ of agent $i$'s class-$k$
output features onto the $k$-th fused subspace (`Full.tex:169`). -/
def projectClassFeatures {d P_k m_ik : ℕ} (U_fuse : Matrix (Fin d) (Fin P_k) ℝ)
    (Z_ik : Matrix (Fin d) (Fin m_ik) ℝ) : Matrix (Fin d) (Fin m_ik) ℝ :=
  projMatrix U_fuse * Z_ik

/-- Definitional expansion of `projectClassFeatures`. -/
theorem projectClassFeatures_def {d P_k m_ik : ℕ} (U_fuse : Matrix (Fin d) (Fin P_k) ℝ)
    (Z_ik : Matrix (Fin d) (Fin m_ik) ℝ) :
    projectClassFeatures U_fuse Z_ik = projMatrix U_fuse * Z_ik := by rfl

/-- The subspace alignment projection loss across all $K$ classes (`Full.tex:170`):
$$\sum_{k=1}^K \|\bm{Z}_{i,k} - \bm{P}_k \bm{Z}_{i,k}\|_F^2.$$ -/
noncomputable def projectionLoss {d K : ℕ} {P_k m_k : Fin K → ℕ}
    (U_fuse : (k : Fin K) → Matrix (Fin d) (Fin (P_k k)) ℝ)
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) : ℝ :=
  ∑ k : Fin K, ‖Z_k k - projMatrix (U_fuse k) * Z_k k‖ ^ 2

/-- Definitional expansion of `projectionLoss`. -/
theorem projectionLoss_def {d K : ℕ} {P_k m_k : Fin K → ℕ}
    (U_fuse : (k : Fin K) → Matrix (Fin d) (Fin (P_k k)) ℝ)
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) :
    projectionLoss U_fuse Z_k =
      ∑ k : Fin K, ‖Z_k k - projMatrix (U_fuse k) * Z_k k‖ ^ 2 := by rfl

/-- The projection loss $\sum_{k=1}^K \|\bm{Z}_{i,k} - \bm{P}_k \bm{Z}_{i,k}\|_F^2$ is always
nonnegative. -/
theorem projectionLoss_nonneg {d K : ℕ} {P_k m_k : Fin K → ℕ}
    (U_fuse : (k : Fin K) → Matrix (Fin d) (Fin (P_k k)) ℝ)
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) :
    0 ≤ projectionLoss U_fuse Z_k := by
  rw [projectionLoss_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The projection loss vanishes whenever each class feature matrix $\bm{Z}_{i,k}$ already lies in
its fused subspace ($\bm{P}_k \bm{Z}_{i,k} = \bm{Z}_{i,k}$). -/
theorem projectionLoss_eq_zero_of_proj_eq {d K : ℕ} {P_k m_k : Fin K → ℕ}
    {U_fuse : (k : Fin K) → Matrix (Fin d) (Fin (P_k k)) ℝ}
    {Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ}
    (halign : ∀ k : Fin K, projMatrix (U_fuse k) * Z_k k = Z_k k) :
    projectionLoss U_fuse Z_k = 0 := by
  rw [projectionLoss_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [halign k, sub_self, norm_zero, sq, mul_zero]

/-- For a class-partitioned feature matrix $\bm{Z}_i = [\bm{Z}_{i,1}, \dots, \bm{Z}_{i,K}]$ and
diagonal class indicators $\bm{\Pi}_k$, the $\bm{\Pi}_k$-masked projection residual sum equals
`projectionLoss`. -/
theorem sum_norm_sq_sigmaFromCols_mul_classMembershipMatrix
    {d K : ℕ} {P_k m_k : Fin K → ℕ}
    (U_fuse : (k : Fin K) → Matrix (Fin d) (Fin (P_k k)) ℝ)
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) :
    ∑ k : Fin K,
        ‖(Matrix.sigmaFromCols Z_k - projMatrix (U_fuse k) * Matrix.sigmaFromCols Z_k) *
            classMembershipMatrix m_k k‖ ^ 2 =
      projectionLoss U_fuse Z_k := by
  rw [projectionLoss_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq1 :
      ‖(Matrix.sigmaFromCols Z_k - projMatrix (U_fuse k) * Matrix.sigmaFromCols Z_k) *
          classMembershipMatrix m_k k‖ ^ 2 =
        ∑ r : Fin d, ∑ c : Σ l : Fin K, Fin (m_k l),
          (((Matrix.sigmaFromCols Z_k - projMatrix (U_fuse k) * Matrix.sigmaFromCols Z_k) *
            classMembershipMatrix m_k k) r c) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ (sq _).symm
  have hsq2 :
      ‖Z_k k - projMatrix (U_fuse k) * Z_k k‖ ^ 2 =
        ∑ r : Fin d, ∑ c : Fin (m_k k), ((Z_k k - projMatrix (U_fuse k) * Z_k k) r c) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ (sq _).symm
  rw [hsq1, hsq2]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_sigma, Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [classMembershipMatrix_def, Matrix.mul_diagonal]
    simp [Matrix.mul_apply]
  · intro l _ hlk
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [classMembershipMatrix_def, Matrix.mul_diagonal]
    simp [hlk]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- **Local objective function of agent $i$** (Equation (5),
`Full.tex:171-176`):
$$\mathcal{L}_i(\bm{Z}_i) = R^c(\bm{Z}_i, \epsilon \mid \bm{\Pi}_i) - R(\bm{Z}_i, \epsilon)
+ \lambda \sum_{k=1}^K \|(\bm{Z}_i - \bm{P}_k \bm{Z}_i) \bm{\Pi}_{i,k}\|_F^2.$$ -/
noncomputable def localLoss {d K : ℕ} {P_k : Fin K → ℕ} {ι : Type*} [Fintype ι]
    (Z : Matrix (Fin d) ι ℝ) (ε : ℝ) (Pi_k : Fin K → Matrix ι ι ℝ) (lam : ℝ)
    (U_fuse : (k : Fin K) → Matrix (Fin d) (Fin (P_k k)) ℝ) : ℝ :=
  classCodingRate Z ε Pi_k - codingRate Z ε +
    lam * ∑ k : Fin K, ‖(Z - projMatrix (U_fuse k) * Z) * Pi_k k‖ ^ 2

/-- Definitional expansion of `localLoss`. -/
theorem localLoss_def {d K : ℕ} {P_k : Fin K → ℕ} {ι : Type*} [Fintype ι]
    (Z : Matrix (Fin d) ι ℝ) (ε : ℝ) (Pi_k : Fin K → Matrix ι ι ℝ) (lam : ℝ)
    (U_fuse : (k : Fin K) → Matrix (Fin d) (Fin (P_k k)) ℝ) :
    localLoss Z ε Pi_k lam U_fuse =
      classCodingRate Z ε Pi_k - codingRate Z ε +
        lam * ∑ k : Fin K, ‖(Z - projMatrix (U_fuse k) * Z) * Pi_k k‖ ^ 2 := by rfl

/-- The local loss $\mathcal{L}_i(\bm{Z}_i)$ equals the negated $\text{MCR}^2$ objective
$-\mathcal{M}(\bm{Z}_i)$ plus the $\lambda$-weighted masked projection loss (`Full.tex:171-174`). -/
theorem localLoss_eq_neg_mcr2Objective_add_projectionLoss
    {d K : ℕ} {P_k : Fin K → ℕ} {ι : Type*} [Fintype ι]
    (Z : Matrix (Fin d) ι ℝ) (ε : ℝ) (Pi_k : Fin K → Matrix ι ι ℝ) (lam : ℝ)
    (U_fuse : (k : Fin K) → Matrix (Fin d) (Fin (P_k k)) ℝ) :
    localLoss Z ε Pi_k lam U_fuse =
      -mcr2Objective Z ε Pi_k +
        lam * ∑ k : Fin K, ‖(Z - projMatrix (U_fuse k) * Z) * Pi_k k‖ ^ 2 := by
  rw [localLoss_def, mcr2Objective_def]
  ring

/-- Block-partitioned representation of the local loss function (Equation (5)):
$$\mathcal{L}_i(\bm{Z}_i) = \sum_{k=1}^K \frac{m_{i,k}}{m_i} R(\bm{Z}_{i,k}, \epsilon)
- R(\bm{Z}_i, \epsilon) + \lambda \sum_{k=1}^K \|\bm{Z}_{i,k} - \bm{P}_k \bm{Z}_{i,k}\|_F^2.$$ -/
noncomputable def blockLocalLoss {d K : ℕ} {P_k m_k : Fin K → ℕ}
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ)
    (ε lam : ℝ) (U_fuse : (k : Fin K) → Matrix (Fin d) (Fin (P_k k)) ℝ) : ℝ :=
  blockClassCodingRate Z_k ε - codingRate (Matrix.sigmaFromCols Z_k) ε +
    lam * projectionLoss U_fuse Z_k

/-- Definitional expansion of `blockLocalLoss`. -/
theorem blockLocalLoss_def {d K : ℕ} {P_k m_k : Fin K → ℕ}
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ)
    (ε lam : ℝ) (U_fuse : (k : Fin K) → Matrix (Fin d) (Fin (P_k k)) ℝ) :
    blockLocalLoss Z_k ε lam U_fuse =
      blockClassCodingRate Z_k ε - codingRate (Matrix.sigmaFromCols Z_k) ε +
        lam * projectionLoss U_fuse Z_k := by rfl

/-- `blockLocalLoss` equals the negated block $\text{MCR}^2$ objective plus the $\lambda$-weighted
projection loss. -/
theorem blockLocalLoss_eq_neg_blockMcr2Objective_add_projectionLoss
    {d K : ℕ} {P_k m_k : Fin K → ℕ}
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ)
    (ε lam : ℝ) (U_fuse : (k : Fin K) → Matrix (Fin d) (Fin (P_k k)) ℝ) :
    blockLocalLoss Z_k ε lam U_fuse =
      -blockMcr2Objective Z_k ε + lam * projectionLoss U_fuse Z_k := by
  rw [blockLocalLoss_def, blockMcr2Objective_def]
  ring

/-- On a class-partitioned feature matrix $\bm{Z}_i = [\bm{Z}_{i,1}, \dots, \bm{Z}_{i,K}]$,
`localLoss` coincides identically with `blockLocalLoss`. -/
theorem localLoss_eq_blockLocalLoss {d K : ℕ} {P_k m_k : Fin K → ℕ}
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) (ε lam : ℝ)
    (U_fuse : (k : Fin K) → Matrix (Fin d) (Fin (P_k k)) ℝ) :
    localLoss (Matrix.sigmaFromCols Z_k) ε (classMembershipMatrix m_k) lam U_fuse =
      blockLocalLoss Z_k ε lam U_fuse := by
  rw [localLoss_def, blockLocalLoss_def, classCodingRate_eq_blockClassCodingRate,
    sum_norm_sq_sigmaFromCols_mul_classMembershipMatrix]

/-- Per-class Frobenius norm constraint $\|\bm{Z}_{i,k}\|_F^2 = m_{i,k}$ for all $1 \le k \le K$
in Equation (5) (`\label{local_loss}`, `Full.tex:175`). -/
def IsFeatureNormalized {d K : ℕ} {m_k : Fin K → ℕ}
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) : Prop :=
  ∀ k : Fin K, ‖Z_k k‖ ^ 2 = (m_k k : ℝ)

/-- Definitional expansion of `IsFeatureNormalized`. -/
theorem isFeatureNormalized_def {d K : ℕ} {m_k : Fin K → ℕ}
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) :
    IsFeatureNormalized Z_k ↔ ∀ k : Fin K, ‖Z_k k‖ ^ 2 = (m_k k : ℝ) := Iff.rfl

@[simp]
theorem isFeatureNormalized_iff {d K : ℕ} {m_k : Fin K → ℕ}
    {Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ} :
    IsFeatureNormalized Z_k ↔ ∀ k : Fin K, ‖Z_k k‖ ^ 2 = (m_k k : ℝ) := Iff.rfl

/-- Unit-sphere column feature normalization (`Full.tex:178`): every column feature vector
$\bm{z}_{i,k,j} \in \mathbb{R}^d$ of $\bm{Z}_{i,k} \in \mathbb{R}^{d \times m_{i,k}}$ has unit
Euclidean norm $\sum_{r=1}^d Z_{r,j}^2 = 1$. -/
def HasUnitSphereColumns {d m : ℕ} (Z : Matrix (Fin d) (Fin m) ℝ) : Prop :=
  ∀ j : Fin m, ∑ r : Fin d, (Z r j) ^ 2 = 1

/-- Definitional expansion of `HasUnitSphereColumns`. -/
theorem hasUnitSphereColumns_def {d m : ℕ} (Z : Matrix (Fin d) (Fin m) ℝ) :
    HasUnitSphereColumns Z ↔ ∀ j : Fin m, ∑ r : Fin d, (Z r j) ^ 2 = 1 := Iff.rfl

@[simp]
theorem hasUnitSphereColumns_iff {d m : ℕ} {Z : Matrix (Fin d) (Fin m) ℝ} :
    HasUnitSphereColumns Z ↔ ∀ j : Fin m, ∑ r : Fin d, (Z r j) ^ 2 = 1 := Iff.rfl

/-- If every column of $\bm{Z} \in \mathbb{R}^{d \times m}$ lies on the unit sphere in
$\mathbb{R}^d$, then $\|\bm{Z}\|_F^2 = m$ (`Full.tex:178`). -/
theorem frobenius_norm_sq_eq_of_hasUnitSphereColumns {d m : ℕ} {Z : Matrix (Fin d) (Fin m) ℝ}
    (hZ : HasUnitSphereColumns Z) :
    ‖Z‖ ^ 2 = (m : ℝ) := by
  have hsum : ‖Z‖ ^ 2 = ∑ r : Fin d, ∑ j : Fin m, (Z r j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (Z r j)).symm
  rw [hsum, Finset.sum_comm]
  simp [hasUnitSphereColumns_iff.mp hZ]

/-- Normalizing each column feature vector of $\bm{Z}_{i,k}$ to lie on the unit sphere guarantees
the constraint $\|\bm{Z}_{i,k}\|_F^2 = m_{i,k}$ for all $1 \le k \le K$ (`Full.tex:175-178`). -/
theorem isFeatureNormalized_of_hasUnitSphereColumns {d K : ℕ} {m_k : Fin K → ℕ}
    {Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ}
    (hunit : ∀ k : Fin K, HasUnitSphereColumns (Z_k k)) :
    IsFeatureNormalized Z_k :=
  fun k ↦ frobenius_norm_sq_eq_of_hasUnitSphereColumns (hunit k)

/-! ### 4. Section III-B: Algorithm 1 (CDL-MVP, `Full.tex:181-208`) -/

/-- Per-round state of **Algorithm 1: Compositional Distributed Learning for Multi-View Perception
(CDL-MVP)** (`\label{Alg1}`, `Full.tex:181-208`) at communication round $t$ across $N$ distributed
agents and $K$ classes. -/
@[ext]
structure CDLMVPRound (N K d : ℕ) (m : Fin N → Fin K → ℕ) (p P : Fin K → ℕ)
    (Param : Fin N → Type*) where
  /-- Communication round index $t \in \mathbb{N}$ (`Full.tex:185, 190`). -/
  round : ℕ
  /-- Local encoder parameters $\bm{\theta}_i^{(t)}$ at each agent $i$ (`Full.tex:185, 200`). -/
  params : (i : Fin N) → Param i
  /-- Local class-$k$ output feature matrices $\bm{Z}_{i,k}^{(t)} \in \mathbb{R}^{d \times m_{i,k}}$
  at each agent $i$ (`Full.tex:203`). -/
  features : (i : Fin N) → (k : Fin K) → Matrix (Fin d) (Fin (m i k)) ℝ
  /-- Transmitted local principal component bases $\hat{\bm{U}}_{i,k}^{(t)} \in
  \mathbb{R}^{d \times p_k}$ (`Full.tex:186, 204`). -/
  localBases : (i : Fin N) → (k : Fin K) → Matrix (Fin d) (Fin (p k)) ℝ
  /-- Fused class-$k$ basis matrices $\hat{\bm{U}}_{\mathrm{fuse},k}^{(t)} \in
  \mathbb{R}^{d \times P_k}$ (`Full.tex:195`). -/
  fusedBases : (k : Fin K) → Matrix (Fin d) (Fin (P k)) ℝ
  /-- Class-$k$ orthogonal projection matrices $\bm{P}_k^{(t)} =
  \hat{\bm{U}}_{\mathrm{fuse},k}^{(t)} (\hat{\bm{U}}_{\mathrm{fuse},k}^{(t)})^\top \in
  \mathbb{R}^{d \times d}$ (`Full.tex:195`). -/
  projMatrices : (k : Fin K) → Matrix (Fin d) (Fin d) ℝ

/-- Initialization round ($t = 0$) of **Algorithm 1 (CDL-MVP)** (`\label{Alg1}`,
`Full.tex:183-187`), computing initial features $\bm{Z}_{i,k}^{(0)}$ from
`MultiViewNetwork.outputFeatures`, local principal bases $\hat{\bm{U}}_{i,k}^{(0)}$, fused bases,
and projection matrices. -/
noncomputable def cdlMvpInit {N K d : ℕ} {m : Fin N → Fin K → ℕ} {p P : Fin K → ℕ}
    {Input Param : Fin N → Type*}
    (net : MultiViewNetwork N d (fun i ↦ ∑ k : Fin K, m i k) Input Param)
    (X : (i : Fin N) → Input i) (θ₀ : (i : Fin N) → Param i)
    (hp : ∀ k : Fin K, p k ≤ d) (hP : ∀ k : Fin K, P k ≤ d) :
    CDLMVPRound N K d m p P Param :=
  let Z0 : (i : Fin N) → (k : Fin K) → Matrix (Fin d) (Fin (m i k)) ℝ :=
    fun i k ↦ extractClassBlock (net.outputFeatures i (X i) (θ₀ i)) k
  let Uloc : (i : Fin N) → (k : Fin K) → Matrix (Fin d) (Fin (p k)) ℝ :=
    fun i k ↦ localPrincipalBasis (Z0 i k) (hp k)
  let Ufuse : (k : Fin K) → Matrix (Fin d) (Fin (P k)) ℝ :=
    fun k ↦ fusedBasis (fun i ↦ Uloc i k) (hP k)
  ⟨0, θ₀, Z0, Uloc, Ufuse, fun k ↦ projMatrix (Ufuse k)⟩

/-- One outer communication round ($t \mapsto t + 1$) of **Algorithm 1 (CDL-MVP)**
(`\label{Alg1}`, `Full.tex:189-206`): fuse the received local bases from `state` to obtain
$\hat{\bm{U}}_{\mathrm{fuse},k}^{(t+1)}$ and $\bm{P}_k^{(t+1)}$, perform local inner updates
via `update`, recompute class features $\bm{Z}_{i,k}^{(t+1)}$ via `MultiViewNetwork.outputFeatures`,
and extract updated local principal bases $\hat{\bm{U}}_{i,k}^{(t+1)}$. -/
noncomputable def cdlMvpStep {N K d : ℕ} {m : Fin N → Fin K → ℕ} {p P : Fin K → ℕ}
    {Input Param : Fin N → Type*}
    (net : MultiViewNetwork N d (fun i ↦ ∑ k : Fin K, m i k) Input Param)
    (X : (i : Fin N) → Input i)
    (update : (i : Fin N) → Param i → ((k : Fin K) → Matrix (Fin d) (Fin d) ℝ) → Param i)
    (hp : ∀ k : Fin K, p k ≤ d) (hP : ∀ k : Fin K, P k ≤ d)
    (state : CDLMVPRound N K d m p P Param) :
    CDLMVPRound N K d m p P Param :=
  let Ufuse : (k : Fin K) → Matrix (Fin d) (Fin (P k)) ℝ :=
    fun k ↦ fusedBasis (fun i ↦ state.localBases i k) (hP k)
  let Pk : (k : Fin K) → Matrix (Fin d) (Fin d) ℝ :=
    fun k ↦ projMatrix (Ufuse k)
  let θ' : (i : Fin N) → Param i := fun i ↦ update i (state.params i) Pk
  let Z' : (i : Fin N) → (k : Fin K) → Matrix (Fin d) (Fin (m i k)) ℝ :=
    fun i k ↦ extractClassBlock (net.outputFeatures i (X i) (θ' i)) k
  let Uloc' : (i : Fin N) → (k : Fin K) → Matrix (Fin d) (Fin (p k)) ℝ :=
    fun i k ↦ localPrincipalBasis (Z' i k) (hp k)
  ⟨state.round + 1, θ', Z', Uloc', Ufuse, Pk⟩

/-- Multi-round trajectory $t \mapsto \text{round}_t$ of **Algorithm 1 (CDL-MVP)**
(`\label{Alg1}`, `Full.tex:181-208`). -/
noncomputable def cdlMvpTrajectory {N K d : ℕ} {m : Fin N → Fin K → ℕ} {p P : Fin K → ℕ}
    {Input Param : Fin N → Type*}
    (net : MultiViewNetwork N d (fun i ↦ ∑ k : Fin K, m i k) Input Param)
    (X : (i : Fin N) → Input i) (θ₀ : (i : Fin N) → Param i)
    (update : (i : Fin N) → Param i → ((k : Fin K) → Matrix (Fin d) (Fin d) ℝ) → Param i)
    (hp : ∀ k : Fin K, p k ≤ d) (hP : ∀ k : Fin K, P k ≤ d) :
    ℕ → CDLMVPRound N K d m p P Param
  | 0 => cdlMvpInit net X θ₀ hp hP
  | t + 1 => cdlMvpStep net X update hp hP (cdlMvpTrajectory net X θ₀ update hp hP t)

/-- At communication round $t$, the `round` field of `cdlMvpTrajectory` equals $t$. -/
@[simp]
theorem cdlMvpTrajectory_round {N K d : ℕ} {m : Fin N → Fin K → ℕ} {p P : Fin K → ℕ}
    {Input Param : Fin N → Type*}
    (net : MultiViewNetwork N d (fun i ↦ ∑ k : Fin K, m i k) Input Param)
    (X : (i : Fin N) → Input i) (θ₀ : (i : Fin N) → Param i)
    (update : (i : Fin N) → Param i → ((k : Fin K) → Matrix (Fin d) (Fin d) ℝ) → Param i)
    (hp : ∀ k : Fin K, p k ≤ d) (hP : ∀ k : Fin K, P k ≤ d) (t : ℕ) :
    (cdlMvpTrajectory net X θ₀ update hp hP t).round = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [cdlMvpTrajectory, cdlMvpStep, ih]

/-- At every communication round $t$ of Algorithm 1, each agent's transmitted local principal
basis $\hat{\bm{U}}_{i,k}^{(t)}$ has orthonormal columns. -/
theorem cdlMvpTrajectory_localBases_orthonormal
    {N K d : ℕ} {m : Fin N → Fin K → ℕ} {p P : Fin K → ℕ} {Input Param : Fin N → Type*}
    (net : MultiViewNetwork N d (fun i ↦ ∑ k : Fin K, m i k) Input Param)
    (X : (i : Fin N) → Input i) (θ₀ : (i : Fin N) → Param i)
    (update : (i : Fin N) → Param i → ((k : Fin K) → Matrix (Fin d) (Fin d) ℝ) → Param i)
    (hp : ∀ k : Fin K, p k ≤ d) (hP : ∀ k : Fin K, P k ≤ d)
    (t : ℕ) (i : Fin N) (k : Fin K) :
    ((cdlMvpTrajectory net X θ₀ update hp hP t).localBases i k).IsOrthonormalCols := by
  cases t with
  | zero => exact isOrthonormalCols_localPrincipalBasis _ (hp k)
  | succ t => exact isOrthonormalCols_localPrincipalBasis _ (hp k)

/-- At every communication round $t$ of Algorithm 1, each agent's transmitted local principal
basis $\hat{\bm{U}}_{i,k}^{(t)}$ is a top-$p_k$ left singular basis of $\bm{Z}_{i,k}^{(t)}$. -/
theorem cdlMvpTrajectory_localBases_isTopLeftSingularBasis
    {N K d : ℕ} {m : Fin N → Fin K → ℕ} {p P : Fin K → ℕ} {Input Param : Fin N → Type*}
    (net : MultiViewNetwork N d (fun i ↦ ∑ k : Fin K, m i k) Input Param)
    (X : (i : Fin N) → Input i) (θ₀ : (i : Fin N) → Param i)
    (update : (i : Fin N) → Param i → ((k : Fin K) → Matrix (Fin d) (Fin d) ℝ) → Param i)
    (hp : ∀ k : Fin K, p k ≤ d) (hP : ∀ k : Fin K, P k ≤ d)
    (t : ℕ) (i : Fin N) (k : Fin K) :
    Matrix.IsTopLeftSingularBasis ((cdlMvpTrajectory net X θ₀ update hp hP t).features i k)
      (p k) ((cdlMvpTrajectory net X θ₀ update hp hP t).localBases i k) := by
  cases t with
  | zero => exact isTopLeftSingularBasis_localPrincipalBasis _ (hp k)
  | succ t => exact isTopLeftSingularBasis_localPrincipalBasis _ (hp k)

/-- At communication round $t + 1$ of Algorithm 1, the fused basis
$\hat{\bm{U}}_{\mathrm{fuse},k}^{(t+1)}$ is a top-$P_k$ left singular basis of the concatenated
multi-agent basis matrix
$\tilde{\bm{U}}_k^{(t)} = [\hat{\bm{U}}_{1,k}^{(t)}, \dots, \hat{\bm{U}}_{N,k}^{(t)}]$. -/
theorem cdlMvpTrajectory_fusedBases_isTopLeftSingularBasis
    {N K d : ℕ} {m : Fin N → Fin K → ℕ} {p P : Fin K → ℕ} {Input Param : Fin N → Type*}
    (net : MultiViewNetwork N d (fun i ↦ ∑ k : Fin K, m i k) Input Param)
    (X : (i : Fin N) → Input i) (θ₀ : (i : Fin N) → Param i)
    (update : (i : Fin N) → Param i → ((k : Fin K) → Matrix (Fin d) (Fin d) ℝ) → Param i)
    (hp : ∀ k : Fin K, p k ≤ d) (hP : ∀ k : Fin K, P k ≤ d) (t : ℕ) (k : Fin K) :
    Matrix.IsTopLeftSingularBasis
      (Matrix.sigmaFromCols fun i ↦ (cdlMvpTrajectory net X θ₀ update hp hP t).localBases i k)
      (P k) ((cdlMvpTrajectory net X θ₀ update hp hP (t + 1)).fusedBases k) :=
  isTopLeftSingularBasis_fusedBasis _ (hP k)

/-- At every communication round $t$ of Algorithm 1, the fused basis
$\hat{\bm{U}}_{\mathrm{fuse},k}^{(t)}$ has orthonormal columns. -/
theorem cdlMvpTrajectory_fusedBases_orthonormal
    {N K d : ℕ} {m : Fin N → Fin K → ℕ} {p P : Fin K → ℕ} {Input Param : Fin N → Type*}
    (net : MultiViewNetwork N d (fun i ↦ ∑ k : Fin K, m i k) Input Param)
    (X : (i : Fin N) → Input i) (θ₀ : (i : Fin N) → Param i)
    (update : (i : Fin N) → Param i → ((k : Fin K) → Matrix (Fin d) (Fin d) ℝ) → Param i)
    (hp : ∀ k : Fin K, p k ≤ d) (hP : ∀ k : Fin K, P k ≤ d) (t : ℕ) (k : Fin K) :
    ((cdlMvpTrajectory net X θ₀ update hp hP t).fusedBases k).IsOrthonormalCols := by
  cases t with
  | zero => exact isOrthonormalCols_fusedBasis _ (hP k)
  | succ t => exact isOrthonormalCols_fusedBasis _ (hP k)

/-- At every communication round $t$ of Algorithm 1, $\bm{P}_k^{(t)}$ equals
`projMatrix (fusedBases k)` and satisfies **Lemma 1**: idempotence, symmetry, and
Euclidean `starProjection` onto $\mathrm{range}(\hat{\bm{U}}_{\mathrm{fuse},k}^{(t)})$. -/
theorem cdlMvpTrajectory_projMatrices_orthogonal_projection
    {N K d : ℕ} {m : Fin N → Fin K → ℕ} {p P : Fin K → ℕ} {Input Param : Fin N → Type*}
    (net : MultiViewNetwork N d (fun i ↦ ∑ k : Fin K, m i k) Input Param)
    (X : (i : Fin N) → Input i) (θ₀ : (i : Fin N) → Param i)
    (update : (i : Fin N) → Param i → ((k : Fin K) → Matrix (Fin d) (Fin d) ℝ) → Param i)
    (hp : ∀ k : Fin K, p k ≤ d) (hP : ∀ k : Fin K, P k ≤ d) (t : ℕ) (k : Fin K) :
    let S := cdlMvpTrajectory net X θ₀ update hp hP t
    S.projMatrices k = projMatrix (S.fusedBases k) ∧
      S.projMatrices k * S.projMatrices k = S.projMatrices k ∧
      (S.projMatrices k)ᵀ = S.projMatrices k ∧
      LinearMap.toContinuousLinearMap (S.projMatrices k).toEuclideanLin =
        (LinearMap.range (S.fusedBases k).toEuclideanLin).starProjection := by
  have hproj : (cdlMvpTrajectory net X θ₀ update hp hP t).projMatrices k =
      projMatrix ((cdlMvpTrajectory net X θ₀ update hp hP t).fusedBases k) := by
    cases t <;> rfl
  have hU := cdlMvpTrajectory_fusedBases_orthonormal net X θ₀ update hp hP t k
  dsimp only
  rw [hproj]
  exact ⟨rfl, lemma1_projMatrix_sq hU, lemma1_projMatrix_transpose _,
    lemma1_projMatrix_eq_starProjection hU⟩

/-- When agent $i$'s class features $\bm{Z}_{i,k}^{(t)}$ at round $t$ are aligned with the fused
subspaces ($\bm{P}_k^{(t)} \bm{Z}_{i,k}^{(t)} = \bm{Z}_{i,k}^{(t)}$), the projection loss in
Equation (5) vanishes and the local loss reduces to $-\mathcal{M}(\bm{Z}_i^{(t)})$. -/
theorem cdlMvpTrajectory_localLoss_of_aligned
    {N K d : ℕ} {m : Fin N → Fin K → ℕ} {p P : Fin K → ℕ} {Input Param : Fin N → Type*}
    (net : MultiViewNetwork N d (fun i ↦ ∑ k : Fin K, m i k) Input Param)
    (X : (i : Fin N) → Input i) (θ₀ : (i : Fin N) → Param i)
    (update : (i : Fin N) → Param i → ((k : Fin K) → Matrix (Fin d) (Fin d) ℝ) → Param i)
    (hp : ∀ k : Fin K, p k ≤ d) (hP : ∀ k : Fin K, P k ≤ d)
    (t : ℕ) (i : Fin N) (ε lam : ℝ)
    (halign : ∀ k : Fin K,
      (cdlMvpTrajectory net X θ₀ update hp hP t).projMatrices k *
          (cdlMvpTrajectory net X θ₀ update hp hP t).features i k =
        (cdlMvpTrajectory net X θ₀ update hp hP t).features i k) :
    localLoss (Matrix.sigmaFromCols ((cdlMvpTrajectory net X θ₀ update hp hP t).features i))
        ε (classMembershipMatrix (m i)) lam
        (cdlMvpTrajectory net X θ₀ update hp hP t).fusedBases =
      -mcr2Objective
        (Matrix.sigmaFromCols ((cdlMvpTrajectory net X θ₀ update hp hP t).features i))
        ε (classMembershipMatrix (m i)) := by
  have halign' : ∀ k : Fin K,
      projMatrix ((cdlMvpTrajectory net X θ₀ update hp hP t).fusedBases k) *
          (cdlMvpTrajectory net X θ₀ update hp hP t).features i k =
        (cdlMvpTrajectory net X θ₀ update hp hP t).features i k := fun k ↦ by
    have hp_eq := (cdlMvpTrajectory_projMatrices_orthogonal_projection net X θ₀ update hp hP t k).1
    simpa only [← hp_eq] using halign k
  rw [localLoss_eq_neg_mcr2Objective_add_projectionLoss,
    sum_norm_sq_sigmaFromCols_mul_classMembershipMatrix,
    projectionLoss_eq_zero_of_proj_eq halign', mul_zero, add_zero]

/-! ### 5. Non-Vacuity Witnesses (`d = 2, K = 2` and `d = 3, N = 2, K = 2`) -/

/-- Concrete non-vacuity witness on $d = 2$ and $K = 2$: the rank-$1$ basis
$\bm{U}_{\mathrm{fuse}} = [1, 0]^\top \in \mathbb{R}^{2 \times 1}$ has orthonormal columns, its
projection matrix $\bm{P} = \mathrm{diag}(1, 0)$ satisfies Lemma 1, and unit-sphere column feature
matrices satisfy the normalization constraint $\|\bm{Z}_k\|_F^2 = m_k$ with vanishing projection
loss when aligned. -/
theorem lemma1_and_unitSphere_nonvacuous_fin_two :
    let U : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let Z : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ !![1; 0]
    U.IsOrthonormalCols ∧
      projMatrix U * projMatrix U = projMatrix U ∧
      (projMatrix U)ᵀ = projMatrix U ∧
      IsFeatureNormalized Z ∧
      projectionLoss (fun _ ↦ U) Z = 0 := by
  dsimp only
  have hU : (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
  have hunit : ∀ k : Fin 2, HasUnitSphereColumns (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) := by
    intro _ j
    fin_cases j
    simp [Fin.sum_univ_two]
  have halign : ∀ k : Fin 2,
      projMatrix (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) * (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) =
        !![1; 0] := by
    intro _
    rw [projMatrix_def, Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hU, Matrix.mul_one]
  exact ⟨hU, lemma1_projMatrix_sq hU, lemma1_projMatrix_transpose _,
    isFeatureNormalized_of_hasUnitSphereColumns hunit,
    projectionLoss_eq_zero_of_proj_eq halign⟩

/-- Concrete two-round Algorithm 1 (`CDL-MVP`) non-vacuity witness on $d = 3, N = 2, K = 2$ with
heterogeneous unit-sphere initial features, nontrivial parameter updates across rounds, orthonormal
local/fused bases, top-$P_k$ SVD fusion, and Lemma 1 projections. -/
theorem algorithm1_trajectory_nonvacuous :
    ∃ (net : MultiViewNetwork 2 3 (fun _ ↦ ∑ _k : Fin 2, 1) (fun _ ↦ Unit) (fun _ ↦ ℝ))
      (X : Fin 2 → Unit) (θ₀ : Fin 2 → ℝ)
      (update : Fin 2 → ℝ → (Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) → ℝ)
      (hp : ∀ _ : Fin 2, (1 : ℕ) ≤ 3) (hP : ∀ _ : Fin 2, (1 : ℕ) ≤ 3),
      let traj := cdlMvpTrajectory net X θ₀ update hp hP
      net.graph.Adj 0 1 ∧
      (traj 0).features 1 0 ≠ (traj 0).features 0 0 ∧
      (traj 1).params 0 ≠ (traj 0).params 0 ∧
      (traj 2).round = 2 ∧
      (∀ t : Fin 3, ∀ i k, HasUnitSphereColumns ((traj t.1).features i k)) ∧
      (∀ t : Fin 3, ∀ i, IsFeatureNormalized ((traj t.1).features i)) ∧
      (∀ t : Fin 3, ∀ i k, ((traj t.1).localBases i k).IsOrthonormalCols) ∧
      (∀ k : Fin 2, Matrix.IsTopLeftSingularBasis
        (Matrix.sigmaFromCols fun i ↦ (traj 0).localBases i k) 1 ((traj 1).fusedBases k)) ∧
      (∀ k : Fin 2, (traj 2).projMatrices k * (traj 2).projMatrices k = (traj 2).projMatrices k ∧
        ((traj 2).projMatrices k)ᵀ = (traj 2).projMatrices k) := by
  let Z_init0 : Matrix (Fin 3) (Fin (∑ _k : Fin 2, (1 : ℕ))) ℝ := Matrix.of fun r c ↦
    if r.1 = 0 ∧ c.1 = 0 then 1 else if r.1 = 1 ∧ c.1 = 1 then 1 else 0
  let Z_init1 : Matrix (Fin 3) (Fin (∑ _k : Fin 2, (1 : ℕ))) ℝ := Matrix.of fun r c ↦
    if r.1 = 0 ∧ c.1 = 0 then 3 / 5
    else if r.1 = 1 ∧ c.1 = 0 then 4 / 5
    else if r.1 = 2 ∧ c.1 = 1 then 1
    else 0
  let Z_init : Fin 2 → Matrix (Fin 3) (Fin (∑ _k : Fin 2, (1 : ℕ))) ℝ := fun i ↦
    if i = 0 then Z_init0 else Z_init1
  let Z_post : Matrix (Fin 3) (Fin (∑ _k : Fin 2, (1 : ℕ))) ℝ := Z_init0
  let net : MultiViewNetwork 2 3 (fun _ ↦ ∑ _k : Fin 2, 1) (fun _ ↦ Unit) (fun _ ↦ ℝ) :=
    { graph := ⊤
      encoder := fun i _ θ ↦ if θ = 0 then Z_init i else Z_post }
  let X : Fin 2 → Unit := fun _ ↦ ()
  let θ₀ : Fin 2 → ℝ := fun _ ↦ 0
  let update : Fin 2 → ℝ → (Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) → ℝ :=
    fun _ θ P_k ↦ if P_k 0 = 0 then θ else θ + 1
  have hp : ∀ _ : Fin 2, (1 : ℕ) ≤ 3 := fun _ ↦ by decide
  have hP : ∀ _ : Fin 2, (1 : ℕ) ≤ 3 := fun _ ↦ by decide
  let traj := cdlMvpTrajectory net X θ₀ update hp hP
  have hP0_ne : ∀ U : Matrix (Fin 3) (Fin 1) ℝ, U.IsOrthonormalCols → projMatrix U ≠ 0 := by
    intro U hU h0
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
      calc (1 : Matrix (Fin 1) (Fin 1) ℝ)
          = (Uᵀ * U) * (Uᵀ * U) := by rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul]
        _ = Uᵀ * (projMatrix U * U) := by simp only [projMatrix_def, Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.zero_mul, Matrix.mul_zero]
    have h00 := congrFun (congrFun h1 0) 0
    norm_num at h00
  have hunit_cols : ∀ M : Matrix (Fin 3) (Fin (∑ _k : Fin 2, (1 : ℕ))) ℝ,
      (∀ c : Fin (∑ _k : Fin 2, (1 : ℕ)), ∑ r : Fin 3, (M r c) ^ 2 = 1) →
      ∀ k : Fin 2, HasUnitSphereColumns (extractClassBlock M k) := by
    intro M hM k j
    fin_cases j
    simpa [extractClassBlock_apply] using hM (finSigmaFinEquiv ⟨k, 0⟩)
  have hunit_Z0 : ∀ c : Fin (∑ _k : Fin 2, (1 : ℕ)), ∑ r : Fin 3, (Z_init0 r c) ^ 2 = 1 := by
    intro ⟨c, hc⟩
    change c < 2 at hc
    rw [Fin.sum_univ_three]
    interval_cases c <;> simp [Z_init0]
  have hunit_Z1 : ∀ c : Fin (∑ _k : Fin 2, (1 : ℕ)), ∑ r : Fin 3, (Z_init1 r c) ^ 2 = 1 := by
    intro ⟨c, hc⟩
    change c < 2 at hc
    rw [Fin.sum_univ_three]
    interval_cases c <;> simp [Z_init1]; norm_num
  have hunit_init : ∀ i k, HasUnitSphereColumns (extractClassBlock (Z_init i) k) := by
    intro i
    fin_cases i
    · exact hunit_cols Z_init0 hunit_Z0
    · exact hunit_cols Z_init1 hunit_Z1
  have hunit_post : ∀ k, HasUnitSphereColumns (extractClassBlock Z_post k) :=
    hunit_cols Z_init0 hunit_Z0
  have hfeat_unit : ∀ t : Fin 3, ∀ i k, HasUnitSphereColumns ((traj t.1).features i k) := by
    intro t i k
    have hif : ∀ θ : ℝ, HasUnitSphereColumns
        (extractClassBlock (if θ = 0 then Z_init i else Z_post) k) := by
      intro θ
      split_ifs
      · exact hunit_init i k
      · exact hunit_post k
    fin_cases t
    · dsimp only [traj, cdlMvpTrajectory, cdlMvpInit]
      rw [MultiViewNetwork.outputFeatures_def]
      exact hif _
    · dsimp only [traj, cdlMvpTrajectory, cdlMvpStep]
      rw [MultiViewNetwork.outputFeatures_def]
      exact hif _
    · dsimp only [traj, cdlMvpTrajectory, cdlMvpStep]
      rw [MultiViewNetwork.outputFeatures_def]
      exact hif _
  refine ⟨net, X, θ₀, update, hp, hP, by simp [net], ?_, ?_,
    cdlMvpTrajectory_round net X θ₀ update hp hP 2, hfeat_unit,
    fun t i ↦ isFeatureNormalized_of_hasUnitSphereColumns (hfeat_unit t i),
    fun t i k ↦ cdlMvpTrajectory_localBases_orthonormal net X θ₀ update hp hP t.1 i k,
    fun k ↦ cdlMvpTrajectory_fusedBases_isTopLeftSingularBasis net X θ₀ update hp hP 0 k,
    fun k ↦ ⟨(cdlMvpTrajectory_projMatrices_orthogonal_projection
        net X θ₀ update hp hP 2 k).2.1,
      (cdlMvpTrajectory_projMatrices_orthogonal_projection
        net X θ₀ update hp hP 2 k).2.2.1⟩⟩
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    dsimp only [cdlMvpTrajectory, cdlMvpInit, net, θ₀] at h00
    rw [MultiViewNetwork.outputFeatures_def, extractClassBlock_apply,
      extractClassBlock_apply] at h00
    have hfin0 : (finSigmaFinEquiv (n := fun _ : Fin 2 ↦ (1 : ℕ)) ⟨0, 0⟩).1 = 0 := by decide
    simp [Z_init, Z_init0, Z_init1, hfin0] at h00
    norm_num at h00
  · have hne :
        projMatrix (fusedBasis (fun i ↦ (cdlMvpInit net X θ₀ hp hP).localBases i 0) (hP 0)) ≠
          0 :=
      hP0_ne _ (isOrthonormalCols_fusedBasis _ (hP 0))
    dsimp only [traj, cdlMvpTrajectory, cdlMvpStep, update]
    split_ifs with h0
    · exact absurd h0 hne
    · linarith

end Papers.arxiv_2511_08707
