module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina-Beatrice Haas, Yuji Nakatsukasa,
   "Sharp error bounds for approximate eigenvalues and singular values from subspace methods",
   arXiv:2506.01207 (v2), https://arxiv.org/abs/2506.01207. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01207.ClusterBounds

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Error Bounds for Well-Separated Ritz Values

Quadratic residual perturbation bounds and global one-to-one correspondence for well-separated
Ritz values of Hermitian matrices over `[RCLike 𝕜]`, formalizing Sections 1, 2, and 3.1 of
`main.tex` (`arXiv:2506.01207v2`).

## Main declarations

- `Papers.«arxiv-2506.01207».singleColPerturb`,
  `Papers.«arxiv-2506.01207».singleColPerturb_def`,
  `Papers.«arxiv-2506.01207».singleColPerturb_apply`,
  `Papers.«arxiv-2506.01207».singleColPerturb_apply_self`,
  `Papers.«arxiv-2506.01207».singleColPerturb_apply_of_ne`,
  `Papers.«arxiv-2506.01207».deleteColPerturb`,
  `Papers.«arxiv-2506.01207».deleteColPerturb_def`,
  `Papers.«arxiv-2506.01207».deleteColPerturb_apply`,
  `Papers.«arxiv-2506.01207».deleteColPerturb_apply_self`,
  `Papers.«arxiv-2506.01207».deleteColPerturb_apply_of_ne`,
  `Papers.«arxiv-2506.01207».singleColPerturb_eq_clusterColsPerturb_singleton`,
  `Papers.«arxiv-2506.01207».deleteColPerturb_eq_complColsPerturb_singleton`,
  `Papers.«arxiv-2506.01207».deleteColPerturb_add_singleColPerturb`,
  `Papers.«arxiv-2506.01207».singleColPerturb_add_deleteColPerturb`,
  `Papers.«arxiv-2506.01207».rayleighRitz_fromBlocks_eq_add_singleColPerturb`,
  `Papers.«arxiv-2506.01207».l2_opNorm_singleColPerturb`,
  `Papers.«arxiv-2506.01207».l2_opNorm_blockDilation_conjTranspose_singleColPerturb`,
  `Papers.«arxiv-2506.01207».re_inner_blockDilation_singleColPerturb`,
  `Papers.«arxiv-2506.01207».abs_re_inner_blockDilation_singleColPerturb_le_mul_coord`,
  `Papers.«arxiv-2506.01207».abs_re_inner_blockDilation_singleColPerturb_le`,
  `Papers.«arxiv-2506.01207».hasDerivAt_pencil_eigenvalues₀_of_simple`,
  `Papers.«arxiv-2506.01207».abs_eigenvalues₀_singleCol_sub_eq_abs_integral_of_simple`,
  `Papers.«arxiv-2506.01207».abs_eigenvalues₀_singleCol_sub_le_two_mul_integral_tail_of_simple`,
  `Papers.«arxiv-2506.01207».abs_eigenvalues₀_singleCol_sub_le_two_mul_integral`,
  `Papers.«arxiv-2506.01207».norm_eigenvector_separated_off_coord_le`,
  `Papers.«arxiv-2506.01207».mul_norm_eigenvector_tail_le_mul_coord`,
  `Papers.«arxiv-2506.01207».norm_eigenvector_tail_le_mul_coord_of_separated_gap`,
  `Papers.«arxiv-2506.01207».norm_eigenvector_tail_le_of_separated_gap`,
  `Papers.«arxiv-2506.01207».existsUnique_eigenvalues₀_blockDiag_and_deleteColPerturb`,
  `Papers.«arxiv-2506.01207».abs_eigenvalues₀_sub_le_of_separated_path_gap`,
  `Papers.«arxiv-2506.01207».abs_eigenvalues₀_sub_le_of_separated_weyl_gap_of_blockDiag`,
  `Papers.«arxiv-2506.01207».exists_eigenvalues₀_abs_sub_le_of_separated_weyl_gap`,
  `Papers.«arxiv-2506.01207».exists_eigenvalues₀_abs_sub_le_of_separated_inf'`,
  `Papers.«arxiv-2506.01207».exists_embedding_abs_eigenvalues₀_sub_le_of_separated_weyl_gap`,
  `Papers.«arxiv-2506.01207».exists_embedding_abs_eigenvalues₀_sub_le_of_separated_inf'`.

## Source correspondence

`main.tex` (`arXiv:2506.01207v2`, Sections 1, 2, and 3.1): single-column variation
(`Papers.«arxiv-2506.01207».singleColPerturb`..
`Papers.«arxiv-2506.01207».abs_eigenvalues₀_singleCol_sub_le_two_mul_integral`) and separated
tail, homotopy, and global one-to-one correspondence
(`Papers.«arxiv-2506.01207».norm_eigenvector_separated_off_coord_le`..
`Papers.«arxiv-2506.01207».exists_embedding_abs_eigenvalues₀_sub_le_of_separated_inf'`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_01207

open Filter Topology Matrix
open scoped InnerProductSpace Matrix

section PrivateHelpers

private lemma eigenvalues₀_congr {p : Type*} [Fintype p] [DecidableEq p] {𝕜 : Type*} [RCLike 𝕜]
    {M₁ M₂ : Matrix p p 𝕜} (h : M₁ = M₂) (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian)
    (r : Fin (Fintype.card p)) : h₁.eigenvalues₀ r = h₂.eigenvalues₀ r := by subst h; rfl

private lemma norm_inl_single_le_norm {𝕜 k m : Type*} [RCLike 𝕜] [Fintype k] [Fintype m]
    (u : EuclideanSpace 𝕜 (k ⊕ m)) (i : k) : ‖u.ofLp (Sum.inl i)‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    exact (Finset.single_le_sum (f := fun j : k ↦ ‖u.ofLp (Sum.inl j)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma norm_toLp_real_smul_col {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m]
    (E : Matrix m k 𝕜) (ε : ℝ) (j : k) :
    ‖WithLp.toLp 2 (((ε : 𝕜) • E).col j)‖ = |ε| * ‖WithLp.toLp 2 (E.col j)‖ := by
  rw [show (WithLp.toLp 2 (((ε : 𝕜) • E).col j) : EuclideanSpace 𝕜 m) =
    (ε : 𝕜) • WithLp.toLp 2 (E.col j) by ext; rfl, norm_smul, RCLike.norm_ofReal]

private lemma norm_proj_eq_of_simple_eigenvector {𝕜 n E : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {r : Fin (Fintype.card n)}
    (hsimple : ∀ j, j ≠ r → hA.eigenvalues₀ j ≠ hA.eigenvalues₀ r)
    (P : EuclideanSpace 𝕜 n →ₗ[𝕜] E) {x v : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
    (heig_x : A.toEuclideanLin x = ((hA.eigenvalues₀ r : ℝ) : 𝕜) • x)
    (heig_v : A.toEuclideanLin v = ((hA.eigenvalues₀ r : ℝ) : 𝕜) • v) : ‖P v‖ = ‖P x‖ := by
  let hS := isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hS.eigenvectorBasis finrank_euclideanSpace
  have hb_eig : ∀ j, A.toEuclideanLin (b j) = ((hA.eigenvalues₀ j : ℝ) : 𝕜) • b j :=
    fun j ↦ by simpa only [Matrix.IsHermitian.eigenvalues₀] using
      hS.apply_eigenvectorBasis finrank_euclideanSpace j
  have hrep : ∀ w : EuclideanSpace 𝕜 n, ‖w‖ = 1 →
      A.toEuclideanLin w = ((hA.eigenvalues₀ r : ℝ) : 𝕜) • w →
      ‖P w‖ = ‖P (b r)‖ := fun w hw heig ↦ by
    have hzero : ∀ j, j ≠ r → b.repr w j = 0 := fun j hj ↦ by
      have h1 := b.repr_apply_of_eigenbasis A.toEuclideanLin hb_eig w j
      rw [heig, map_smul, PiLp.smul_apply, smul_eq_mul] at h1
      exact (mul_eq_zero.mp (show ((hA.eigenvalues₀ r - hA.eigenvalues₀ j : ℝ) : 𝕜) *
          b.repr w j = 0 by push_cast; linear_combination h1)).resolve_left
        (RCLike.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hsimple j hj).symm))
    have hw_eq : w = b.repr w r • b r := by
      conv_lhs => rw [← b.sum_repr w]
      exact Finset.sum_eq_single r (fun j _ hj ↦ by rw [hzero j hj, zero_smul])
        fun hr ↦ (hr (Finset.mem_univ r)).elim
    rw [hw_eq, norm_smul, b.orthonormal.1 r, mul_one] at hw
    rw [hw_eq, map_smul, norm_smul, hw, one_mul]
  exact (hrep v hv heig_v).trans (hrep x hx heig_x).symm

private lemma continuousOn_norm_linearMap_of_simple {𝕜 n E : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H₀ F : Matrix n n 𝕜} (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian)
    (r : Fin (Fintype.card n))
    (hsimple : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j ≠ r,
      (hH₀.add_real_smul hF t).eigenvalues₀ j ≠ (hH₀.add_real_smul hF t).eigenvalues₀ r)
    (P : EuclideanSpace 𝕜 n →ₗ[𝕜] E) {x : ℝ → EuclideanSpace 𝕜 n}
    (hx_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x t‖ = 1)
    (heig : ∀ t ∈ Set.Icc (0 : ℝ) 1, (H₀ + (t : 𝕜) • F).toEuclideanLin (x t) =
      (((hH₀.add_real_smul hF t).eigenvalues₀ r : ℝ) : 𝕜) • x t) :
    ContinuousOn (fun t ↦ ‖P (x t)‖) (Set.Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro s t₀ hs_lim; by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop
    (Filter.frequently_atTop.mpr hfreq : ∃ᶠ k in atTop, ε ≤ dist ‖P (x (s k).1)‖ ‖P (x t₀.1)‖)
  obtain ⟨v, hv_sph, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace 𝕜 n) 1).tendsto_subseq fun k ↦
      mem_sphere_zero_iff_norm.mpr (hx_norm (s (φ k)).1 (s (φ k)).2)
  have hs_sub : Tendsto (fun k ↦ (s (φ (ψ k))).1) atTop (𝓝 t₀.1) :=
    (continuous_subtype_val.continuousAt.tendsto.comp hs_lim).comp
      (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
  have hlhs : Tendsto (fun k ↦ (H₀ + ((s (φ (ψ k))).1 : 𝕜) • F).toEuclideanLin
      (x (s (φ (ψ k))).1)) atTop (𝓝 ((H₀ + (t₀.1 : 𝕜) • F).toEuclideanLin v)) := by
    simp_rw [fun (t : ℝ) (w : EuclideanSpace 𝕜 n) ↦
      show (H₀ + (t : 𝕜) • F).toEuclideanLin w =
        H₀.toEuclideanLin w + (t : 𝕜) • F.toEuclideanLin w by
        rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]]
    exact (H₀.toEuclideanLin.continuous_of_finiteDimensional.continuousAt.tendsto.comp hψ_lim).add
      ((RCLike.continuous_ofReal.continuousAt.tendsto.comp hs_sub).smul
        (F.toEuclideanLin.continuous_of_finiteDimensional.continuousAt.tendsto.comp hψ_lim))
  have heig_lim : Tendsto (fun k ↦
      (((hH₀.add_real_smul hF (s (φ (ψ k))).1).eigenvalues₀ r : ℝ) : 𝕜) • x (s (φ (ψ k))).1)
      atTop (𝓝 ((((hH₀.add_real_smul hF t₀.1).eigenvalues₀ r : ℝ) : 𝕜) • v)) :=
    (RCLike.continuous_ofReal.continuousAt.tendsto.comp
      (((hH₀.continuous_pencil_eigenvalues₀ hF r).tendsto t₀.1).comp hs_sub)).smul hψ_lim
  have hP_eq := norm_proj_eq_of_simple_eigenvector (hH₀.add_real_smul hF t₀.1)
    (hsimple t₀.1 t₀.2) P (hx_norm t₀.1 t₀.2) (mem_sphere_zero_iff_norm.mp hv_sph)
    (heig t₀.1 t₀.2) (tendsto_nhds_unique ((funext fun k ↦ heig _ (s (φ (ψ k))).2 :
      (fun k ↦ (H₀ + ((s (φ (ψ k))).1 : 𝕜) • F).toEuclideanLin (x (s (φ (ψ k))).1)) = _) ▸ hlhs)
      heig_lim)
  have hP_lim : Tendsto (fun k ↦ dist ‖P (x (s (φ (ψ k))).1)‖ ‖P (x t₀.1)‖) atTop (𝓝 0) := by
    simpa [hP_eq] using ((continuous_norm.comp
      P.continuous_of_finiteDimensional).continuousAt.tendsto.comp hψ_lim).dist
      (tendsto_const_nhds (x := ‖P (x t₀.1)‖))
  obtain ⟨k, hk⟩ := (hP_lim.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge (hφ_prop (ψ k))) hk

end PrivateHelpers

/-! ### 1. Single-Column Perturbation and Section 2 Integral Variation -/

section SingleColPerturb

variable {R m k : Type*} [Zero R] [DecidableEq k]

/-- The `m × k` perturbation matrix retaining column `i` of `E` and zeroing all other columns. -/
@[expose] def singleColPerturb (E : Matrix m k R) (i : k) : Matrix m k R :=
  Matrix.of fun r j ↦ if j = i then E r j else 0

/-- Definitional expansion of `Papers.«arxiv-2506.01207».singleColPerturb`. -/
theorem singleColPerturb_def (E : Matrix m k R) (i : k) :
    singleColPerturb E i = Matrix.of fun r j ↦ if j = i then E r j else 0 := rfl

@[simp, grind =] theorem singleColPerturb_apply (E : Matrix m k R) (i : k) (r : m) (j : k) :
    singleColPerturb E i r j = if j = i then E r j else 0 := rfl

/-- Entry `(r, i)` of `singleColPerturb E i` equals `E r i`. -/
theorem singleColPerturb_apply_self (E : Matrix m k R) (i : k) (r : m) :
    singleColPerturb E i r i = E r i := by simp

/-- For `j ≠ i`, entry `(r, j)` of `singleColPerturb E i` equals `0`. -/
theorem singleColPerturb_apply_of_ne (E : Matrix m k R) {i : k} (r : m) {j : k} (hij : j ≠ i) :
    singleColPerturb E i r j = 0 := by simp [hij]

/-- The `m × k` perturbation matrix zeroing column `i` of `E` and retaining all other columns. -/
@[expose] def deleteColPerturb (E : Matrix m k R) (i : k) : Matrix m k R :=
  Matrix.of fun r j ↦ if j = i then 0 else E r j

/-- Definitional expansion of `Papers.«arxiv-2506.01207».deleteColPerturb`. -/
theorem deleteColPerturb_def (E : Matrix m k R) (i : k) :
    deleteColPerturb E i = Matrix.of fun r j ↦ if j = i then 0 else E r j := rfl

@[simp, grind =] theorem deleteColPerturb_apply (E : Matrix m k R) (i : k) (r : m) (j : k) :
    deleteColPerturb E i r j = if j = i then 0 else E r j := rfl

/-- Entry `(r, i)` of `deleteColPerturb E i` equals `0`. -/
theorem deleteColPerturb_apply_self (E : Matrix m k R) (i : k) (r : m) :
    deleteColPerturb E i r i = 0 := by simp

/-- For `j ≠ i`, entry `(r, j)` of `deleteColPerturb E i` equals `E r j`. -/
theorem deleteColPerturb_apply_of_ne (E : Matrix m k R) {i : k} (r : m) {j : k} (hij : j ≠ i) :
    deleteColPerturb E i r j = E r j := by simp [hij]

/-- `singleColPerturb E i` coincides with `clusterColsPerturb E {i}`. -/
theorem singleColPerturb_eq_clusterColsPerturb_singleton (E : Matrix m k R) (i : k) :
    singleColPerturb E i = clusterColsPerturb E {i} := by ext r j; simp

/-- `deleteColPerturb E i` coincides with `complColsPerturb E {i}`. -/
theorem deleteColPerturb_eq_complColsPerturb_singleton (E : Matrix m k R) (i : k) :
    deleteColPerturb E i = complColsPerturb E {i} := by ext r j; simp

/-- Summing `deleteColPerturb E i` and `singleColPerturb E i` recovers `E`. -/
@[simp] theorem deleteColPerturb_add_singleColPerturb {R' : Type*} [AddZeroClass R']
    (E : Matrix m k R') (i : k) : deleteColPerturb E i + singleColPerturb E i = E := by
  ext r j; by_cases hij : j = i <;> simp [hij]

/-- Summing `singleColPerturb E i` and `deleteColPerturb E i` recovers `E`. -/
@[simp] theorem singleColPerturb_add_deleteColPerturb {R' : Type*} [AddZeroClass R']
    (E : Matrix m k R') (i : k) : singleColPerturb E i + deleteColPerturb E i = E := by
  ext r j; by_cases hij : j = i <;> simp [hij]

end SingleColPerturb

section SingleColRayleigh

open scoped Matrix.Norms.L2Operator

variable {𝕜 m k : Type*} [RCLike 𝕜]

/-- Splitting the Rayleigh–Ritz block matrix into the `i`-th column-deleted block matrix plus
`blockDilation (singleColPerturb E i)ᴴ`. -/
theorem rayleighRitz_fromBlocks_eq_add_singleColPerturb [DecidableEq k] (θ : k → ℝ)
    (E : Matrix m k 𝕜) (i : k) (A₂ : Matrix m m 𝕜) :
    fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ E A₂ =
      fromBlocks (diagonal (RCLike.ofReal ∘ θ)) (deleteColPerturb E i)ᴴ
        (deleteColPerturb E i) A₂ + blockDilation (singleColPerturb E i)ᴴ := by
  rw [deleteColPerturb_eq_complColsPerturb_singleton,
    singleColPerturb_eq_clusterColsPerturb_singleton]
  exact rayleighRitz_fromBlocks_eq_add_blockDilation θ E {i} A₂

/-- The `ℓ₂` operator norm of `singleColPerturb E i` equals `‖WithLp.toLp 2 (E.col i)‖`. -/
@[simp] theorem l2_opNorm_singleColPerturb [Fintype m] [Fintype k] [DecidableEq k]
    (E : Matrix m k 𝕜) (i : k) : ‖singleColPerturb E i‖ = ‖WithLp.toLp 2 (E.col i)‖ := by
  rw [singleColPerturb_eq_clusterColsPerturb_singleton, l2_opNorm_clusterColsPerturb,
    l2_opNorm_clusterSubmatrix_singleton]

/-- The `ℓ₂` operator norm of `blockDilation (singleColPerturb E i)ᴴ` equals
`‖WithLp.toLp 2 (E.col i)‖`. -/
theorem l2_opNorm_blockDilation_conjTranspose_singleColPerturb [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] (E : Matrix m k 𝕜) (i : k) :
    ‖blockDilation (singleColPerturb E i)ᴴ‖ = ‖WithLp.toLp 2 (E.col i)‖ := by
  rw [singleColPerturb_eq_clusterColsPerturb_singleton,
    l2_opNorm_blockDilation_conjTranspose_clusterColsPerturb, l2_opNorm_clusterSubmatrix_singleton]

variable [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- Exact real quadratic-form formula for `blockDilation (singleColPerturb E i)ᴴ`. -/
theorem re_inner_blockDilation_singleColPerturb (E : Matrix m k 𝕜) (i : k)
    (u : EuclideanSpace 𝕜 (k ⊕ m)) :
    RCLike.re ⟪u, (blockDilation (singleColPerturb E i)ᴴ).toEuclideanLin u⟫_𝕜 =
      2 * RCLike.re (⟪WithLp.toLp 2 (u.ofLp ∘ Sum.inr), WithLp.toLp 2 (E.col i)⟫_𝕜 *
        u.ofLp (Sum.inl i)) := by
  rw [re_inner_blockDilation_conjTranspose_toEuclideanLin,
    show (singleColPerturb E i).toEuclideanLin (WithLp.toLp 2 (u.ofLp ∘ Sum.inl)) =
      u.ofLp (Sum.inl i) • WithLp.toLp 2 (E.col i) by
      ext r; simp [toLpLin_apply, mulVec, dotProduct, mul_comm],
    inner_smul_right, mul_comm (u.ofLp (Sum.inl i))]

/-- Coordinatewise quadratic-form bound for `blockDilation (singleColPerturb E i)ᴴ`. -/
theorem abs_re_inner_blockDilation_singleColPerturb_le_mul_coord (E : Matrix m k 𝕜) (i : k)
    (u : EuclideanSpace 𝕜 (k ⊕ m)) :
    |RCLike.re ⟪u, (blockDilation (singleColPerturb E i)ᴴ).toEuclideanLin u⟫_𝕜| ≤
      2 * ‖WithLp.toLp 2 (E.col i)‖ * ‖u.ofLp (Sum.inl i)‖ *
        ‖WithLp.toLp 2 (u.ofLp ∘ Sum.inr)‖ := by
  rw [re_inner_blockDilation_singleColPerturb, abs_mul, abs_of_nonneg (by positivity)]
  have hre := ((RCLike.abs_re_le_norm _).trans_eq (norm_mul _ _)).trans
    (mul_le_mul_of_nonneg_right (norm_inner_le_norm (WithLp.toLp 2 (u.ofLp ∘ Sum.inr))
      (WithLp.toLp 2 (E.col i))) (norm_nonneg (u.ofLp (Sum.inl i))))
  exact (mul_le_mul_of_nonneg_left hre (by positivity)).trans_eq (by ring)

/-- Unit-vector quadratic-form bound for `blockDilation (singleColPerturb E i)ᴴ`. -/
theorem abs_re_inner_blockDilation_singleColPerturb_le (E : Matrix m k 𝕜) (i : k)
    {u : EuclideanSpace 𝕜 (k ⊕ m)} (hu : ‖u‖ = 1) :
    |RCLike.re ⟪u, (blockDilation (singleColPerturb E i)ᴴ).toEuclideanLin u⟫_𝕜| ≤
      2 * ‖WithLp.toLp 2 (E.col i)‖ * ‖WithLp.toLp 2 (u.ofLp ∘ Sum.inr)‖ := by
  have hcoord : ‖u.ofLp (Sum.inl i)‖ ≤ 1 := (norm_inl_single_le_norm u i).trans_eq hu
  exact ((abs_re_inner_blockDilation_singleColPerturb_le_mul_coord E i u).trans
    (by gcongr : _ ≤ 2 * ‖WithLp.toLp 2 (E.col i)‖ * 1 *
      ‖WithLp.toLp 2 (u.ofLp ∘ Sum.inr)‖)).trans_eq (by ring)

end SingleColRayleigh

section SectionTwoIntegral

variable {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- **First eigenvalue variation (Lemma 1, `\label{lem0}`, `\label{pert}`)**: if the `r`-th
sorted eigenvalue `λ_r(t₀)` of `H₀ + (t₀ : 𝕜) • F` is simple and `x` is any unit eigenvector at
`λ_r(t₀)`, then `t ↦ (hH₀.add_real_smul hF t).eigenvalues₀ r` has derivative
`RCLike.re ⟪x, F.toEuclideanLin x⟫_𝕜` at `t₀`. -/
theorem hasDerivAt_pencil_eigenvalues₀_of_simple {n : Type*} [Fintype n] [DecidableEq n]
    {H₀ F : Matrix n n 𝕜} (hH₀ : H₀.IsHermitian) (hF : F.IsHermitian)
    (r : Fin (Fintype.card n)) (t₀ : ℝ)
    (hsimple : ∀ j : Fin (Fintype.card n), j ≠ r →
      (hH₀.add_real_smul hF t₀).eigenvalues₀ j ≠ (hH₀.add_real_smul hF t₀).eigenvalues₀ r)
    {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1)
    (heig : (H₀ + (t₀ : 𝕜) • F).toEuclideanLin x =
      (((hH₀.add_real_smul hF t₀).eigenvalues₀ r : ℝ) : 𝕜) • x) :
    HasDerivAt (fun t : ℝ ↦ (hH₀.add_real_smul hF t).eigenvalues₀ r)
      (RCLike.re ⟪x, F.toEuclideanLin x⟫_𝕜) t₀ :=
  Matrix.IsHermitian.hasDerivAt_pencil_eigenvalues₀_of_simple hH₀ hF r t₀ hsimple hx heig

/-- **Simple-eigenvalue single-column integral identity**: if `λ_r(t)` is simple for all
`t ∈ Set.Icc 0 1` along `H₀ + (t : 𝕜) • blockDilation (singleColPerturb E i)ᴴ` and `x t` is any
unit eigenvector at `λ_r(t)` on `Set.Icc 0 1`, then the perturbation change equals the absolute
Rayleigh integral. -/
theorem abs_eigenvalues₀_singleCol_sub_eq_abs_integral_of_simple
    {H₀ : Matrix (k ⊕ m) (k ⊕ m) 𝕜} (hH₀ : H₀.IsHermitian) (E : Matrix m k 𝕜) (i : k)
    (r : Fin (Fintype.card (k ⊕ m)))
    (hsimple : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j ≠ r,
      (hH₀.add_real_smul (isHermitian_blockDilation (singleColPerturb E i)ᴴ) t).eigenvalues₀ j ≠
      (hH₀.add_real_smul (isHermitian_blockDilation (singleColPerturb E i)ᴴ) t).eigenvalues₀ r)
    {x : ℝ → EuclideanSpace 𝕜 (k ⊕ m)} (hx_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x t‖ = 1)
    (heig : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (H₀ + (t : 𝕜) • blockDilation (singleColPerturb E i)ᴴ).toEuclideanLin (x t) =
        (((hH₀.add_real_smul (isHermitian_blockDilation (singleColPerturb E i)ᴴ) t).eigenvalues₀
          r : ℝ) : 𝕜) • x t) :
    let F := blockDilation (singleColPerturb E i)ᴴ
    let hF := isHermitian_blockDilation (singleColPerturb E i)ᴴ
    |(hH₀.add hF).eigenvalues₀ r - hH₀.eigenvalues₀ r| =
      |∫ t in (0 : ℝ)..1, RCLike.re ⟪x t, F.toEuclideanLin (x t)⟫_𝕜| :=
  congrArg abs (hH₀.eigenvalues₀_pencil_one_sub_zero_eq_integral_of_simple
    (isHermitian_blockDilation (singleColPerturb E i)ᴴ) r hsimple hx_norm heig)

/-- **Simple-eigenvalue tail integral bound**: without assuming continuity of `x`, simplicity of
`λ_r(t)` on `Set.Icc 0 1` guarantees `ContinuousOn` of
`t ↦ ‖WithLp.toLp 2 ((x t).ofLp ∘ Sum.inr)‖` and bounds
`|(hH₀.add hF).eigenvalues₀ r - hH₀.eigenvalues₀ r|` by
`2 * ‖WithLp.toLp 2 (E.col i)‖ * ∫ t in 0..1, ‖WithLp.toLp 2 ((x t).ofLp ∘ Sum.inr)‖`. -/
theorem abs_eigenvalues₀_singleCol_sub_le_two_mul_integral_tail_of_simple
    {H₀ : Matrix (k ⊕ m) (k ⊕ m) 𝕜} (hH₀ : H₀.IsHermitian) (E : Matrix m k 𝕜) (i : k)
    (r : Fin (Fintype.card (k ⊕ m)))
    (hsimple : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j ≠ r,
      (hH₀.add_real_smul (isHermitian_blockDilation (singleColPerturb E i)ᴴ) t).eigenvalues₀ j ≠
      (hH₀.add_real_smul (isHermitian_blockDilation (singleColPerturb E i)ᴴ) t).eigenvalues₀ r)
    {x : ℝ → EuclideanSpace 𝕜 (k ⊕ m)} (hx_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x t‖ = 1)
    (heig : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (H₀ + (t : 𝕜) • blockDilation (singleColPerturb E i)ᴴ).toEuclideanLin (x t) =
        (((hH₀.add_real_smul (isHermitian_blockDilation (singleColPerturb E i)ᴴ) t).eigenvalues₀
          r : ℝ) : 𝕜) • x t) :
    let hF := isHermitian_blockDilation (singleColPerturb E i)ᴴ
    |(hH₀.add hF).eigenvalues₀ r - hH₀.eigenvalues₀ r| ≤
      2 * ‖WithLp.toLp 2 (E.col i)‖ *
        ∫ t in (0 : ℝ)..1, ‖WithLp.toLp 2 ((x t).ofLp ∘ Sum.inr)‖ := by
  intro hF; let F := blockDilation (singleColPerturb E i)ᴴ
  let P : EuclideanSpace 𝕜 (k ⊕ m) →ₗ[𝕜] EuclideanSpace 𝕜 m :=
    { toFun := fun u ↦ WithLp.toLp 2 (u.ofLp ∘ Sum.inr), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  refine (hH₀.abs_eigenvalues₀_pencil_one_sub_zero_le_integral_of_simple hF r hsimple hx_norm
    heig).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one
    ((hH₀.continuousOn_re_inner_pencil_of_simple hF r hsimple hx_norm
      heig).abs.intervalIntegrable_of_Icc zero_le_one)
    ((continuousOn_const.mul (continuousOn_norm_linearMap_of_simple hH₀ hF r hsimple P hx_norm
      heig)).intervalIntegrable_of_Icc zero_le_one)
    fun t ht ↦ abs_re_inner_blockDilation_singleColPerturb_le E i (hx_norm t ht)

/-- **Unconditional Dini tail integral bound**: across arbitrary eigenvalue crossings, any
function `g : ℝ → ℝ` continuous on `Set.Icc 0 1` bounding `‖WithLp.toLp 2 (u.ofLp ∘ Sum.inr)‖`
for all `t ∈ Set.Ico 0 1` and all unit `λ_r(t)`-eigenvectors `u` gives `|(hH₀.add hF).eigenvalues₀
r - hH₀.eigenvalues₀ r| ≤ 2 * ‖WithLp.toLp 2 (E.col i)‖ * ∫ t in 0..1, g t`. -/
theorem abs_eigenvalues₀_singleCol_sub_le_two_mul_integral
    {H₀ : Matrix (k ⊕ m) (k ⊕ m) 𝕜} (hH₀ : H₀.IsHermitian) (E : Matrix m k 𝕜) (i : k)
    (r : Fin (Fintype.card (k ⊕ m))) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1))
    (hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ u : EuclideanSpace 𝕜 (k ⊕ m), ‖u‖ = 1 →
      (H₀ + (t : 𝕜) • blockDilation (singleColPerturb E i)ᴴ).toEuclideanLin u =
        (((hH₀.add_real_smul (isHermitian_blockDilation (singleColPerturb E i)ᴴ) t).eigenvalues₀
          r : ℝ) : 𝕜) • u →
      ‖WithLp.toLp 2 (u.ofLp ∘ Sum.inr)‖ ≤ g t) :
    let hF := isHermitian_blockDilation (singleColPerturb E i)ᴴ
    |(hH₀.add hF).eigenvalues₀ r - hH₀.eigenvalues₀ r| ≤
      2 * ‖WithLp.toLp 2 (E.col i)‖ * ∫ t in (0 : ℝ)..1, g t := by
  intro hF; rw [← intervalIntegral.integral_const_mul]
  exact hH₀.abs_eigenvalues₀_pencil_one_sub_zero_le_of_integral hF r (continuousOn_const.mul hg)
    fun t ht u hu heig ↦ (abs_re_inner_blockDilation_singleColPerturb_le E i hu).trans
      (mul_le_mul_of_nonneg_left (hbound t ht u hu heig) (by positivity))

end SectionTwoIntegral

/-! ### 2. Separated Ritz Value Bounds and Global One-to-One Correspondence -/

section SeparatedTailBounds

variable {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- **Off-diagonal eigenvector coordinate bound** (`eq:xi2`): for `j ≠ i` with `0 < |μ - θ j|`,
`‖u.ofLp (Sum.inl j)‖ ≤ ‖WithLp.toLp 2 (E.col j)‖ * ‖y‖ / |μ - θ j|`. -/
theorem norm_eigenvector_separated_off_coord_le (θ : k → ℝ) (E : Matrix m k 𝕜) (i : k)
    (A₂ : Matrix m m 𝕜) (t μ : ℝ) {u : EuclideanSpace 𝕜 (k ⊕ m)}
    (heig : (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) (deleteColPerturb E i)ᴴ
        (deleteColPerturb E i) A₂ + (t : 𝕜) • blockDilation (singleColPerturb E i)ᴴ).toEuclideanLin
        u = (μ : 𝕜) • u)
    {j : k} (hij : j ≠ i) (hgap : 0 < |μ - θ j|) :
    ‖u.ofLp (Sum.inl j)‖ ≤
      ‖WithLp.toLp 2 (E.col j)‖ * ‖WithLp.toLp 2 (u.ofLp ∘ Sum.inr)‖ / |μ - θ j| := by
  rw [deleteColPerturb_eq_complColsPerturb_singleton,
    singleColPerturb_eq_clusterColsPerturb_singleton] at heig
  exact norm_eigenvector_compl_coord_le θ E {i} A₂ t μ heig (Finset.notMem_singleton.mpr hij) hgap

private lemma separated_pencil_eigenvector_tail_eq (θ : k → ℝ) (E : Matrix m k 𝕜) (i : k)
    (A₂ : Matrix m m 𝕜) (t μ : ℝ) {u : EuclideanSpace 𝕜 (k ⊕ m)}
    (heig : (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) (deleteColPerturb E i)ᴴ
        (deleteColPerturb E i) A₂ + (t : 𝕜) • blockDilation (singleColPerturb E i)ᴴ).toEuclideanLin
        u = (μ : 𝕜) • u) :
    let y : EuclideanSpace 𝕜 m := WithLp.toLp 2 (u.ofLp ∘ Sum.inr)
    (μ : 𝕜) • y - A₂.toEuclideanLin y =
      ((t : 𝕜) * u.ofLp (Sum.inl i)) • WithLp.toLp 2 (E.col i) +
        ∑ j ∈ Finset.univ.erase i, u.ofLp (Sum.inl j) • WithLp.toLp 2 (E.col j) := by
  intro y; ext r
  have hrow := congrArg (fun w : EuclideanSpace 𝕜 (k ⊕ m) ↦ w.ofLp (Sum.inr r)) heig
  simp only [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    blockDilation_apply_inr_inl, blockDilation_apply_inr_inr, conjTranspose_apply, star_star,
    mul_zero, add_zero, PiLp.smul_apply] at hrow
  have hsplit : (∑ j : k, (deleteColPerturb E i r j + (t : 𝕜) * singleColPerturb E i r j) *
      u.ofLp (Sum.inl j)) = (t : 𝕜) * u.ofLp (Sum.inl i) * E r i +
        ∑ j ∈ Finset.univ.erase i, u.ofLp (Sum.inl j) * E r j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [deleteColPerturb_apply_self, singleColPerturb_apply_self, zero_add]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hij := Finset.ne_of_mem_erase hj
    rw [deleteColPerturb_apply_of_ne E r hij, singleColPerturb_apply_of_ne E r hij, mul_zero,
      add_zero, mul_comm]
  rw [hsplit] at hrow
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    show (A₂.toEuclideanLin y).ofLp r = ∑ s : m, A₂ r s * u.ofLp (Sum.inr s) by
      simp [y, toLpLin_apply, mulVec, dotProduct],
    y, Function.comp_apply, col_apply, smul_eq_mul]
  linear_combination -hrow

/-- **Master separated-tail inequality** (`eq:A`): for `0 ≤ t`,
`(δi - ∑ j ≠ i, ‖E.col j‖ ^ 2 / δij j) * ‖y‖ ≤ t * ‖E.col i‖ * ‖u.ofLp (Sum.inl i)‖`. -/
theorem mul_norm_eigenvector_tail_le_mul_coord {θ : k → ℝ} {E : Matrix m k 𝕜} {i : k}
    {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian) {t μ δi : ℝ} {δij : k → ℝ} (ht : 0 ≤ t)
    {u : EuclideanSpace 𝕜 (k ⊕ m)}
    (heig : (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) (deleteColPerturb E i)ᴴ
        (deleteColPerturb E i) A₂ + (t : 𝕜) • blockDilation (singleColPerturb E i)ᴴ).toEuclideanLin
        u = (μ : 𝕜) • u)
    (hgap₂ : ∀ l : m, δi ≤ |μ - hA₂.eigenvalues l|)
    (hgap₁ : ∀ j : k, j ≠ i → 0 < δij j ∧ δij j ≤ |μ - θ j|) :
    (δi - ∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δij j) *
        ‖WithLp.toLp 2 (u.ofLp ∘ Sum.inr)‖ ≤
      t * ‖WithLp.toLp 2 (E.col i)‖ * ‖u.ofLp (Sum.inl i)‖ := by
  let y := WithLp.toLp 2 (u.ofLp ∘ Sum.inr)
  have hres : δi * ‖y‖ ≤ ‖(μ : 𝕜) • y - A₂.toEuclideanLin y‖ :=
    norm_sub_rev (A₂.toEuclideanLin y) ((μ : 𝕜) • y) ▸
      hA₂.mul_norm_le_norm_toEuclideanLin_sub_smul hgap₂ y
  have hhead : ‖((t : 𝕜) * u.ofLp (Sum.inl i)) • WithLp.toLp 2 (E.col i)‖ =
      t * ‖WithLp.toLp 2 (E.col i)‖ * ‖u.ofLp (Sum.inl i)‖ := by
    rw [norm_smul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg ht]; ring
  have hsum_norm : ‖∑ j ∈ Finset.univ.erase i, u.ofLp (Sum.inl j) • WithLp.toLp 2 (E.col j)‖ ≤
      (∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δij j) * ‖y‖ := by
    rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hij := Finset.ne_of_mem_erase hj; obtain ⟨hδ_pos, hδ_le⟩ := hgap₁ j hij
    have hcoord := (norm_eigenvector_separated_off_coord_le θ E i A₂ t μ heig hij
      (hδ_pos.trans_le hδ_le)).trans
      (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hδ_pos hδ_le)
    rw [norm_smul]; exact (mul_le_mul_of_nonneg_right hcoord (norm_nonneg _)).trans_eq (by ring)
  have htri := (hres.trans_eq (congrArg norm (separated_pencil_eigenvector_tail_eq
    θ E i A₂ t μ heig))).trans ((norm_add_le _ _).trans (add_le_add hhead.le hsum_norm))
  linarith

/-- **Linear-in-`t` separated eigenvector tail bound with coordinate factor**: when the effective
denominator is positive, `‖y‖ ≤ t * di * ‖E.col i‖ * ‖u.ofLp (Sum.inl i)‖`. -/
theorem norm_eigenvector_tail_le_mul_coord_of_separated_gap {θ : k → ℝ} {E : Matrix m k 𝕜} {i : k}
    {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian) {t μ δi : ℝ} {δij : k → ℝ} (ht : 0 ≤ t)
    {u : EuclideanSpace 𝕜 (k ⊕ m)}
    (heig : (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) (deleteColPerturb E i)ᴴ
        (deleteColPerturb E i) A₂ + (t : 𝕜) • blockDilation (singleColPerturb E i)ᴴ).toEuclideanLin
        u = (μ : 𝕜) • u)
    (hgap₂ : ∀ l : m, δi ≤ |μ - hA₂.eigenvalues l|)
    (hgap₁ : ∀ j : k, j ≠ i → 0 < δij j ∧ δij j ≤ |μ - θ j|)
    (hdenom : 0 < δi - ∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δij j) :
    ‖WithLp.toLp 2 (u.ofLp ∘ Sum.inr)‖ ≤
      t * (δi - ∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δij j)⁻¹ *
        ‖WithLp.toLp 2 (E.col i)‖ * ‖u.ofLp (Sum.inl i)‖ := by
  set denom := δi - ∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δij j
  rw [← inv_mul_cancel_left₀ hdenom.ne' ‖WithLp.toLp 2 (u.ofLp ∘ Sum.inr)‖]
  exact (mul_le_mul_of_nonneg_left (mul_norm_eigenvector_tail_le_mul_coord hA₂ ht heig hgap₂ hgap₁)
    (inv_nonneg.mpr hdenom.le)).trans_eq (by ring)

/-- **Linear-in-`t` unit-eigenvector tail bound**: for `‖u‖ = 1` and `0 ≤ t`,
`‖y‖ ≤ t * di * ‖WithLp.toLp 2 (E.col i)‖`. -/
theorem norm_eigenvector_tail_le_of_separated_gap {θ : k → ℝ} {E : Matrix m k 𝕜} {i : k}
    {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian) {t μ δi : ℝ} {δij : k → ℝ} (ht : 0 ≤ t)
    {u : EuclideanSpace 𝕜 (k ⊕ m)} (hu : ‖u‖ = 1)
    (heig : (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) (deleteColPerturb E i)ᴴ
        (deleteColPerturb E i) A₂ + (t : 𝕜) • blockDilation (singleColPerturb E i)ᴴ).toEuclideanLin
        u = (μ : 𝕜) • u)
    (hgap₂ : ∀ l : m, δi ≤ |μ - hA₂.eigenvalues l|)
    (hgap₁ : ∀ j : k, j ≠ i → 0 < δij j ∧ δij j ≤ |μ - θ j|)
    (hdenom : 0 < δi - ∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δij j) :
    ‖WithLp.toLp 2 (u.ofLp ∘ Sum.inr)‖ ≤
      t * (δi - ∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δij j)⁻¹ *
        ‖WithLp.toLp 2 (E.col i)‖ := by
  exact (norm_eigenvector_tail_le_mul_coord_of_separated_gap hA₂ ht heig hgap₂ hgap₁ hdenom).trans
    (mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg ht (inv_nonneg.mpr hdenom.le)) (norm_nonneg _))
      ((norm_inl_single_le_norm u i).trans_eq hu))

end SeparatedTailBounds

section SeparatedHomotopyAndMain

open scoped Matrix.Norms.L2Operator

private lemma fromBlocks_add_real_smul_blockDilation_deleteCol {𝕜 m k : Type*} [RCLike 𝕜]
    [DecidableEq k] (θ : k → ℝ) (E : Matrix m k 𝕜) (i : k) (A₂ : Matrix m m 𝕜) (s : ℝ) :
    fromBlocks (diagonal (RCLike.ofReal ∘ θ)) (0 : Matrix m k 𝕜)ᴴ 0 A₂ +
        (s : 𝕜) • blockDilation (deleteColPerturb E i)ᴴ =
      fromBlocks (diagonal (RCLike.ofReal ∘ θ)) (deleteColPerturb ((s : 𝕜) • E) i)ᴴ
        (deleteColPerturb ((s : 𝕜) • E) i) A₂ := by
  ext (a | a) (b | b)
  · simp
  · simp only [Matrix.add_apply, Matrix.smul_apply, fromBlocks_apply₁₂, conjTranspose_zero,
      Matrix.zero_apply, blockDilation_apply_inl_inr, conjTranspose_apply, deleteColPerturb_apply,
      zero_add, smul_eq_mul, RCLike.star_def]; split_ifs <;> simp [RCLike.conj_ofReal]
  · simp only [Matrix.add_apply, Matrix.smul_apply, fromBlocks_apply₂₁, Matrix.zero_apply,
      blockDilation_apply_inr_inl, conjTranspose_apply, star_star, deleteColPerturb_apply,
      zero_add, smul_eq_mul]; split_ifs <;> simp
  · simp

variable {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

private lemma eigenspace_fromBlocks_deleteColPerturb (θ : k → ℝ) (E' : Matrix m k 𝕜) (i : k)
    {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian) {δi : ℝ} {δij : k → ℝ}
    (hgap₂ : ∀ l : m, δi ≤ |θ i - hA₂.eigenvalues l|)
    (hgap₁ : ∀ j : k, j ≠ i → 0 < δij j ∧ δij j ≤ |θ j - θ i|)
    (hdenom : 0 < δi - ∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E'.col j)‖ ^ 2 / δij j) :
    Module.End.eigenspace (fromBlocks (diagonal (RCLike.ofReal ∘ θ))
        (deleteColPerturb E' i)ᴴ (deleteColPerturb E' i) A₂).toEuclideanLin (θ i : 𝕜) =
      𝕜 ∙ EuclideanSpace.single (Sum.inl i) 1 := by
  apply le_antisymm
  · intro u hu
    have heig_u : (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) (deleteColPerturb E' i)ᴴ
          (deleteColPerturb E' i) A₂ +
        ((0 : ℝ) : 𝕜) • blockDilation (singleColPerturb E' i)ᴴ).toEuclideanLin u =
        (θ i : 𝕜) • u := by
      rw [RCLike.ofReal_zero, zero_smul, add_zero]; exact Module.End.mem_eigenspace_iff.mp hu
    have hmul := mul_norm_eigenvector_tail_le_mul_coord (θ := θ) (E := E') (i := i) hA₂ (t := 0)
      (μ := θ i) le_rfl heig_u hgap₂
      (fun j hij ↦ ⟨(hgap₁ j hij).1, by rw [abs_sub_comm]; exact (hgap₁ j hij).2⟩)
    set y := WithLp.toLp 2 (u.ofLp ∘ Sum.inr)
    have hy0 : ‖y‖ = 0 := le_antisymm
      (le_of_mul_le_mul_left (by simpa only [zero_mul, mul_zero] using hmul) hdenom) (norm_nonneg _)
    have hoff0 : ∀ j : k, j ≠ i → u.ofLp (Sum.inl j) = 0 := fun j hij ↦ by
      have hle := norm_eigenvector_separated_off_coord_le θ E' i A₂ 0 (θ i) heig_u hij
        ((hgap₁ j hij).1.trans_le (by rw [abs_sub_comm]; exact (hgap₁ j hij).2))
      change ‖u.ofLp (Sum.inl j)‖ ≤ ‖WithLp.toLp 2 (E'.col j)‖ * ‖y‖ / |θ i - θ j| at hle
      rw [hy0, mul_zero, zero_div] at hle; exact norm_le_zero_iff.mp hle
    have hinr0 : ∀ r : m, u.ofLp (Sum.inr r) = 0 := fun r ↦
      congrArg (fun w : EuclideanSpace 𝕜 m ↦ w.ofLp r) (norm_eq_zero.mp hy0)
    rw [show u = u.ofLp (Sum.inl i) • EuclideanSpace.single (Sum.inl i) 1 by
      ext (j | r)
      · by_cases hji : j = i
        · subst hji; simp [EuclideanSpace.single]
        · simp [EuclideanSpace.single, hoff0 j hji, hji]
      · simp [EuclideanSpace.single, hinr0 r]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff,
      deleteColPerturb_eq_complColsPerturb_singleton]
    exact toEuclideanLin_fromBlocks_complColsPerturb_single_inl θ E' {i} A₂
      ⟨i, Finset.mem_singleton_self i⟩

private lemma ncard_eigenvalues₀_homotopy_eq_one (θ : k → ℝ) (E : Matrix m k 𝕜) (i : k)
    {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian) {δi : ℝ} {δij : k → ℝ}
    (hgap₂ : ∀ l : m, δi ≤ |θ i - hA₂.eigenvalues l|)
    (hgap₁ : ∀ j : k, j ≠ i → 0 < δij j ∧ δij j ≤ |θ j - θ i|)
    (hdenom : 0 < δi - ∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δij j)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let hDiag := isHermitian_rayleighRitz_fromBlocks θ (0 : Matrix m k 𝕜) hA₂
    let hG := isHermitian_blockDilation (deleteColPerturb E i)ᴴ
    {r : Fin (Fintype.card (k ⊕ m)) |
      (hDiag.add_real_smul hG s).eigenvalues₀ r = θ i}.ncard = 1 := by
  intro hDiag hG
  have hSymm := isSymmetric_toEuclideanLin_iff.mpr (hDiag.add_real_smul hG s)
  have hset : {r : Fin (Fintype.card (k ⊕ m)) | (hDiag.add_real_smul hG s).eigenvalues₀ r = θ i} =
      ↑(Finset.univ.filter fun r : Fin (Fintype.card (k ⊕ m)) ↦
        (hSymm.eigenvalues finrank_euclideanSpace r : 𝕜) = (θ i : 𝕜)) := by
    ext r; simp [IsHermitian.eigenvalues₀]
  have hdenom_s : 0 < δi - ∑ j ∈ Finset.univ.erase i,
      ‖WithLp.toLp 2 (((s : 𝕜) • E).col j)‖ ^ 2 / δij j :=
    hdenom.trans_le (sub_le_sub_left (Finset.sum_le_sum fun j hj ↦
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (by
        rw [norm_toLp_real_smul_col, abs_of_nonneg hs.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hs.2) 2)
        (hgap₁ j (Finset.ne_of_mem_erase hj)).1.le) δi)
  rw [hset, Set.ncard_coe_finset, hSymm.card_filter_eigenvalues_eq finrank_euclideanSpace (θ i : 𝕜),
    fromBlocks_add_real_smul_blockDilation_deleteCol θ E i A₂ s,
    eigenspace_fromBlocks_deleteColPerturb θ ((s : 𝕜) • E) i hA₂ hgap₂ hgap₁ hdenom_s]
  exact finrank_span_singleton fun h0 ↦ one_ne_zero (α := 𝕜) (by
    simpa [EuclideanSpace.single] using
      congrArg (fun w : EuclideanSpace 𝕜 (k ⊕ m) ↦ w.ofLp (Sum.inl i)) h0)

/-- **Multiplicity-1 clopen homotopy (`\label{thm:main}`)**: when `θ i` satisfies the separated
`A₂`-gap, off-diagonal `θ`-gaps, and positive effective denominator, there is a unique index
`r : Fin (Fintype.card (k ⊕ m))` at which
`(isHermitian_rayleighRitz_fromBlocks θ 0 hA₂).eigenvalues₀` equals `θ i`, and that **same** index
`(isHermitian_rayleighRitz_fromBlocks θ (deleteColPerturb E i) hA₂).eigenvalues₀` equals `θ i`. -/
theorem existsUnique_eigenvalues₀_blockDiag_and_deleteColPerturb
    (θ : k → ℝ) (E : Matrix m k 𝕜) (i : k) {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian)
    {δi : ℝ} {δij : k → ℝ} (hgap₂ : ∀ l : m, δi ≤ |θ i - hA₂.eigenvalues l|)
    (hgap₁ : ∀ j : k, j ≠ i → 0 < δij j ∧ δij j ≤ |θ j - θ i|)
    (hdenom : 0 < δi - ∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δij j) :
    ∃ r : Fin (Fintype.card (k ⊕ m)),
      (isHermitian_rayleighRitz_fromBlocks θ 0 hA₂).eigenvalues₀ r = θ i ∧
      (isHermitian_rayleighRitz_fromBlocks θ (deleteColPerturb E i) hA₂).eigenvalues₀ r = θ i ∧
      (∀ r', (isHermitian_rayleighRitz_fromBlocks θ 0 hA₂).eigenvalues₀ r' = θ i → r' = r) ∧
      (∀ r', (isHermitian_rayleighRitz_fromBlocks θ (deleteColPerturb E i) hA₂).eigenvalues₀ r' =
        θ i → r' = r) := by
  let hDiag := isHermitian_rayleighRitz_fromBlocks θ (0 : Matrix m k 𝕜) hA₂
  let hDel := isHermitian_rayleighRitz_fromBlocks θ (deleteColPerturb E i) hA₂
  let hG := isHermitian_blockDilation (deleteColPerturb E i)ᴴ
  have huniq : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ r, (hDiag.add_real_smul hG s).eigenvalues₀ r = θ i ∧
      ∀ r', (hDiag.add_real_smul hG s).eigenvalues₀ r' = θ i → r' = r := fun s hs ↦ by
    obtain ⟨r, hr⟩ := Set.ncard_eq_one.mp
      (ncard_eigenvalues₀_homotopy_eq_one θ E i hA₂ hgap₂ hgap₁ hdenom hs)
    exact ⟨r, (Set.eq_singleton_iff_unique_mem.mp hr).1, (Set.eq_singleton_iff_unique_mem.mp hr).2⟩
  obtain ⟨r₀, hr₀_eq, hr₀_uniq⟩ := huniq 0 ⟨le_rfl, zero_le_one⟩
  have hU_clopen : IsClopen {s : Set.Icc (0 : ℝ) 1 |
      (hDiag.add_real_smul hG s.1).eigenvalues₀ r₀ = θ i} := by
    refine ⟨isClosed_singleton.preimage
      ((hDiag.continuous_pencil_eigenvalues₀ hG r₀).comp continuous_subtype_val),
      isOpen_iff_mem_nhds.mpr fun s₀ hs₀ ↦ ?_⟩
    obtain ⟨_, _, hr_s_uniq⟩ := huniq s₀.1 s₀.2
    have hall : ∀ᶠ s : Set.Icc (0 : ℝ) 1 in 𝓝 s₀,
        ∀ r ∈ Finset.univ.erase r₀, (hDiag.add_real_smul hG s.1).eigenvalues₀ r ≠ θ i :=
      (Filter.eventually_all_finset _).mpr fun r hr ↦
        ((hDiag.continuous_pencil_eigenvalues₀ hG r).comp
          continuous_subtype_val).continuousAt.eventually_ne
          (fun h ↦ (Finset.ne_of_mem_erase hr) ((hr_s_uniq r h).trans (hr_s_uniq r₀ hs₀).symm))
    filter_upwards [hall] with s hs_ne
    obtain ⟨r₁, hr₁_eq, -⟩ := huniq s.1 s.2; by_contra hne
    exact hs_ne r₁ (Finset.mem_erase.mpr ⟨fun h ↦ hne (h ▸ hr₁_eq), Finset.mem_univ r₁⟩) hr₁_eq
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have h1_mem : (hDiag.add_real_smul hG 1).eigenvalues₀ r₀ = θ i :=
    Set.eq_univ_iff_forall.mp (hU_clopen.eq_univ ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, hr₀_eq⟩)
      ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have hDel_eq_add : fromBlocks (diagonal (RCLike.ofReal ∘ θ)) (0 : Matrix m k 𝕜)ᴴ 0 A₂ +
      blockDilation (deleteColPerturb E i)ᴴ =
      fromBlocks (diagonal (RCLike.ofReal ∘ θ)) (deleteColPerturb E i)ᴴ
        (deleteColPerturb E i) A₂ := by
    simpa only [RCLike.ofReal_one, one_smul] using
      fromBlocks_add_real_smul_blockDilation_deleteCol θ E i A₂ 1
  obtain ⟨r₁, _, hr₁_uniq⟩ := huniq 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨r₀, by rwa [← hDiag.add_real_smul_zero_eigenvalues₀ hG r₀],
    by rwa [eigenvalues₀_congr hDel_eq_add.symm hDel (hDiag.add hG) r₀,
      ← hDiag.add_real_smul_one_eigenvalues₀ hG r₀],
    fun r' hr' ↦ hr₀_uniq r' (by rwa [hDiag.add_real_smul_zero_eigenvalues₀ hG r']),
    fun r' hr' ↦ ?_⟩
  rw [eigenvalues₀_congr hDel_eq_add.symm hDel (hDiag.add hG) r',
    ← hDiag.add_real_smul_one_eigenvalues₀ hG r'] at hr'
  exact (hr₁_uniq r' hr').trans (hr₁_uniq r₀ h1_mem).symm

/-- **Path-gap quadratic error bound for a separated Ritz value**: under uniform path gaps `δi` and
`δij j` (`j ≠ i`) along `t ∈ Set.Icc (0 : ℝ) 1` with positive denominator,
`|hA.eigenvalues₀ r - θ i| ≤ di * ‖WithLp.toLp 2 (E.col i)‖ ^ 2` and
`|hA.eigenvalues₀ r - θ i| ≤ ‖WithLp.toLp 2 (E.col i)‖`. -/
theorem abs_eigenvalues₀_sub_le_of_separated_path_gap (θ : k → ℝ) (E : Matrix m k 𝕜) (i : k)
    {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian) {r : Fin (Fintype.card (k ⊕ m))}
    (hr₀ : (isHermitian_rayleighRitz_fromBlocks θ (deleteColPerturb E i) hA₂).eigenvalues₀ r = θ i)
    {δi : ℝ} {δij : k → ℝ}
    (hgap₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ l : m,
      δi ≤ |((isHermitian_rayleighRitz_fromBlocks θ (deleteColPerturb E i) hA₂).add_real_smul
        (isHermitian_blockDilation (singleColPerturb E i)ᴴ) t).eigenvalues₀ r -
        hA₂.eigenvalues l|)
    (hgap₁ : ∀ j : k, j ≠ i → 0 < δij j ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      δij j ≤ |((isHermitian_rayleighRitz_fromBlocks θ (deleteColPerturb E i) hA₂).add_real_smul
        (isHermitian_blockDilation (singleColPerturb E i)ᴴ) t).eigenvalues₀ r - θ j|)
    (hdenom : 0 < δi - ∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δij j) :
    let hA := isHermitian_rayleighRitz_fromBlocks θ E hA₂
    let di := (δi - ∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δij j)⁻¹
    |hA.eigenvalues₀ r - θ i| ≤ di * ‖WithLp.toLp 2 (E.col i)‖ ^ 2 ∧
      |hA.eigenvalues₀ r - θ i| ≤ ‖WithLp.toLp 2 (E.col i)‖ := by
  intro hA di
  let hDel := isHermitian_rayleighRitz_fromBlocks θ (deleteColPerturb E i) hA₂
  let hF := isHermitian_blockDilation (singleColPerturb E i)ᴴ
  have hsum_eq := rayleighRitz_fromBlocks_eq_add_singleColPerturb θ E i A₂
  refine ⟨?_, ?_⟩
  · rw [eigenvalues₀_congr hsum_eq hA (hDel.add hF) r, ← hr₀]
    exact hDel.abs_eigenvalues₀_pencil_one_sub_zero_le_of_linear_bound hF r
      (C := di * ‖WithLp.toLp 2 (E.col i)‖ ^ 2) fun t ht u hu heig ↦
      (abs_re_inner_blockDilation_singleColPerturb_le E i hu).trans ((mul_le_mul_of_nonneg_left
        (norm_eigenvector_tail_le_of_separated_gap hA₂ ht.1 hu heig (hgap₂ t ⟨ht.1, ht.2.le⟩)
          (fun j hij ↦ ⟨(hgap₁ j hij).1, (hgap₁ j hij).2 t ⟨ht.1, ht.2.le⟩⟩) hdenom)
        (by positivity)).trans_eq (by ring))
  · rw [← hr₀]; refine (hA.abs_eigenvalues₀_sub_le_norm hDel r).trans_eq ?_
    rw [hsum_eq, add_sub_cancel_left, l2_opNorm_blockDilation_conjTranspose_singleColPerturb]

/-- **Canonical-index Weyl-gap bound for a separated Ritz value**: given the unique index `r`
with `(isHermitian_rayleighRitz_fromBlocks θ 0 hA₂).eigenvalues₀ r = θ i`, the separated Weyl-gap
hypotheses yield both `|hA.eigenvalues₀ r - θ i| ≤ di * ‖WithLp.toLp 2 (E.col i)‖ ^ 2` and
`|hA.eigenvalues₀ r - θ i| ≤ ‖WithLp.toLp 2 (E.col i)‖`. -/
theorem abs_eigenvalues₀_sub_le_of_separated_weyl_gap_of_blockDiag
    (θ : k → ℝ) (E : Matrix m k 𝕜) (i : k) {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian)
    {r : Fin (Fintype.card (k ⊕ m))}
    (hr_diag : (isHermitian_rayleighRitz_fromBlocks θ 0 hA₂).eigenvalues₀ r = θ i)
    {δi : ℝ} {δij : k → ℝ}
    (hgap₂ : ∀ l : m, δi + ‖WithLp.toLp 2 (E.col i)‖ ≤ |θ i - hA₂.eigenvalues l|)
    (hgap₁ : ∀ j : k, j ≠ i → 0 < δij j ∧ δij j + ‖WithLp.toLp 2 (E.col i)‖ ≤ |θ j - θ i|)
    (hdenom : 0 < δi - ∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δij j) :
    let hA := isHermitian_rayleighRitz_fromBlocks θ E hA₂
    let di := (δi - ∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δij j)⁻¹
    |hA.eigenvalues₀ r - θ i| ≤ di * ‖WithLp.toLp 2 (E.col i)‖ ^ 2 ∧
      |hA.eigenvalues₀ r - θ i| ≤ ‖WithLp.toLp 2 (E.col i)‖ := by
  obtain ⟨r', -, hr'₁, hr'₀_uniq, -⟩ := existsUnique_eigenvalues₀_blockDiag_and_deleteColPerturb
    θ E i hA₂ (fun l ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hgap₂ l))
    (fun j hij ↦ ⟨(hgap₁ j hij).1, (le_add_of_nonneg_right (norm_nonneg _)).trans (hgap₁ j hij).2⟩)
    hdenom
  obtain rfl : r = r' := hr'₀_uniq r hr_diag
  let hDel := isHermitian_rayleighRitz_fromBlocks θ (deleteColPerturb E i) hA₂
  let hF := isHermitian_blockDilation (singleColPerturb E i)ᴴ
  have hdrift : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(hDel.add_real_smul hF t).eigenvalues₀ r - θ i| ≤ ‖WithLp.toLp 2 (E.col i)‖ :=
    fun t ht ↦ by
      rw [← hr'₁]
      refine ((hDel.add_real_smul hF t).abs_eigenvalues₀_sub_le_norm hDel r).trans ?_
      rw [add_sub_cancel_left, norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht.1,
        l2_opNorm_blockDilation_conjTranspose_singleColPerturb]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  refine abs_eigenvalues₀_sub_le_of_separated_path_gap θ E i hA₂ hr'₁ (fun t ht l ↦ ?_)
    (fun j hij ↦ ⟨(hgap₁ j hij).1, fun t ht ↦ ?_⟩) hdenom
  · have htri := abs_sub_le (θ i) ((hDel.add_real_smul hF t).eigenvalues₀ r) (hA₂.eigenvalues l)
    rw [abs_sub_comm (θ i) ((hDel.add_real_smul hF t).eigenvalues₀ r)] at htri
    linarith [hgap₂ l, hdrift t ht]
  · have htri := abs_sub_le (θ j) ((hDel.add_real_smul hF t).eigenvalues₀ r) (θ i)
    rw [abs_sub_comm (θ j) ((hDel.add_real_smul hF t).eigenvalues₀ r)] at htri
    linarith [(hgap₁ j hij).2, hdrift t ht]

/-- **Single-index Weyl-gap bound**: if `θ i` satisfies the Weyl-deflated `A₂`-gap,
off-diagonal `θ`-gaps, and positive effective denominator, some eigenvalue of the Rayleigh–Ritz
block matrix lies within both `di * ‖WithLp.toLp 2 (E.col i)‖ ^ 2` and `‖WithLp.toLp 2 (E.col i)‖`
of `θ i`. -/
theorem exists_eigenvalues₀_abs_sub_le_of_separated_weyl_gap
    (θ : k → ℝ) (E : Matrix m k 𝕜) (i : k) {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian)
    {δi : ℝ} {δij : k → ℝ}
    (hgap₂ : ∀ l : m, δi + ‖WithLp.toLp 2 (E.col i)‖ ≤ |θ i - hA₂.eigenvalues l|)
    (hgap₁ : ∀ j : k, j ≠ i → 0 < δij j ∧ δij j + ‖WithLp.toLp 2 (E.col i)‖ ≤ |θ j - θ i|)
    (hdenom : 0 < δi - ∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δij j) :
    let hA := isHermitian_rayleighRitz_fromBlocks θ E hA₂
    let di := (δi - ∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δij j)⁻¹
    ∃ r : Fin (Fintype.card (k ⊕ m)),
      |hA.eigenvalues₀ r - θ i| ≤ di * ‖WithLp.toLp 2 (E.col i)‖ ^ 2 ∧
        |hA.eigenvalues₀ r - θ i| ≤ ‖WithLp.toLp 2 (E.col i)‖ := by
  obtain ⟨r, hr₀, -⟩ := existsUnique_eigenvalues₀_blockDiag_and_deleteColPerturb θ E i hA₂
    (fun l ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hgap₂ l))
    (fun j hij ↦ ⟨(hgap₁ j hij).1, (le_add_of_nonneg_right (norm_nonneg _)).trans (hgap₁ j hij).2⟩)
    hdenom
  exact ⟨r, abs_eigenvalues₀_sub_le_of_separated_weyl_gap_of_blockDiag θ E i hA₂ hr₀ hgap₂ hgap₁
    hdenom⟩

/-- **`[Nonempty m]` concrete `Finset.inf'` single-index bound** instantiating the minimum
`A₂`-gap in `exists_eigenvalues₀_abs_sub_le_of_separated_weyl_gap`. -/
theorem exists_eigenvalues₀_abs_sub_le_of_separated_inf' [Nonempty m]
    (θ : k → ℝ) (E : Matrix m k 𝕜) (i : k) {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian)
    (hδij : ∀ j : k, j ≠ i → 0 < |θ i - θ j| - ‖WithLp.toLp 2 (E.col i)‖)
    (hdenom : 0 < (Finset.univ.inf' Finset.univ_nonempty (fun l : m ↦ |θ i - hA₂.eigenvalues l|) -
        ‖WithLp.toLp 2 (E.col i)‖) -
      ∑ j ∈ Finset.univ.erase i,
        ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / (|θ i - θ j| - ‖WithLp.toLp 2 (E.col i)‖)) :
    let hA := isHermitian_rayleighRitz_fromBlocks θ E hA₂
    let δi := Finset.univ.inf' Finset.univ_nonempty (fun l : m ↦ |θ i - hA₂.eigenvalues l|) -
      ‖WithLp.toLp 2 (E.col i)‖
    let di := (δi - ∑ j ∈ Finset.univ.erase i,
      ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / (|θ i - θ j| - ‖WithLp.toLp 2 (E.col i)‖))⁻¹
    ∃ r : Fin (Fintype.card (k ⊕ m)),
      |hA.eigenvalues₀ r - θ i| ≤ di * ‖WithLp.toLp 2 (E.col i)‖ ^ 2 ∧
        |hA.eigenvalues₀ r - θ i| ≤ ‖WithLp.toLp 2 (E.col i)‖ :=
  exists_eigenvalues₀_abs_sub_le_of_separated_weyl_gap θ E i hA₂
    (fun l ↦ by
      have hle := Finset.inf'_le (fun l' : m ↦ |θ i - hA₂.eigenvalues l'|) (Finset.mem_univ l)
      linarith)
    (fun j hij ↦ ⟨hδij j hij, by rw [abs_sub_comm (θ j) (θ i)]; linarith⟩) hdenom

/-- **Global One-to-One Correspondence**: when the separated Weyl-gap hypotheses hold for every
`i : k`, there exists an injective embedding `σ : k ↪ Fin (Fintype.card (k ⊕ m))` which is
strictly order-reversing (`θ i < θ j → σ j < σ i`), matches the block-diagonal eigenvalue
`(isHermitian_rayleighRitz_fromBlocks θ 0 hA₂).eigenvalues₀ (σ i) = θ i`, and satisfies both
`|hA.eigenvalues₀ (σ i) - θ i| ≤ d i * ‖WithLp.toLp 2 (E.col i)‖ ^ 2` and
`|hA.eigenvalues₀ (σ i) - θ i| ≤ ‖WithLp.toLp 2 (E.col i)‖` for every `i : k`. -/
theorem exists_embedding_abs_eigenvalues₀_sub_le_of_separated_weyl_gap
    (θ : k → ℝ) (E : Matrix m k 𝕜) {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian)
    {δ : k → ℝ} {δ_off : k → k → ℝ}
    (hgap₂ : ∀ i : k, ∀ l : m, δ i + ‖WithLp.toLp 2 (E.col i)‖ ≤ |θ i - hA₂.eigenvalues l|)
    (hgap₁ : ∀ i j : k, j ≠ i →
      0 < δ_off i j ∧ δ_off i j + ‖WithLp.toLp 2 (E.col i)‖ ≤ |θ j - θ i|)
    (hdenom : ∀ i : k, 0 < δ i -
      ∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δ_off i j) :
    let hA := isHermitian_rayleighRitz_fromBlocks θ E hA₂
    let d := fun i : k ↦
      (δ i - ∑ j ∈ Finset.univ.erase i, ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / δ_off i j)⁻¹
    ∃ σ : k ↪ Fin (Fintype.card (k ⊕ m)),
      (∀ i j : k, θ i < θ j → σ j < σ i) ∧
      (∀ i : k, (isHermitian_rayleighRitz_fromBlocks θ 0 hA₂).eigenvalues₀ (σ i) = θ i) ∧
      (∀ i : k, |hA.eigenvalues₀ (σ i) - θ i| ≤ d i * ‖WithLp.toLp 2 (E.col i)‖ ^ 2 ∧
        |hA.eigenvalues₀ (σ i) - θ i| ≤ ‖WithLp.toLp 2 (E.col i)‖) := by
  let hDiag := isHermitian_rayleighRitz_fromBlocks θ (0 : Matrix m k 𝕜) hA₂
  have hex : ∀ i : k, ∃ r : Fin (Fintype.card (k ⊕ m)), hDiag.eigenvalues₀ r = θ i := fun i ↦ by
    obtain ⟨r, hr₀, -⟩ := existsUnique_eigenvalues₀_blockDiag_and_deleteColPerturb θ E i hA₂
      (fun l ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hgap₂ i l))
      (fun j hij ↦ ⟨(hgap₁ i j hij).1,
        (le_add_of_nonneg_right (norm_nonneg _)).trans (hgap₁ i j hij).2⟩) (hdenom i)
    exact ⟨r, hr₀⟩
  choose σFun hσFun using hex
  refine ⟨⟨σFun, fun i j hij ↦ by
    by_contra hne
    have hpos : 0 < |θ j - θ i| := (hgap₁ i j (Ne.symm hne)).1.trans_le
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (hgap₁ i j (Ne.symm hne)).2)
    exact (fun h ↦ by simp [h] at hpos)
      ((hσFun i).symm.trans ((congrArg hDiag.eigenvalues₀ hij).trans (hσFun j)))⟩,
    fun i j hij ↦ not_le.mp fun hle ↦ by
      have he : hDiag.eigenvalues₀ (σFun j) ≤ hDiag.eigenvalues₀ (σFun i) :=
        hDiag.eigenvalues₀_antitone hle
      rw [hσFun i, hσFun j] at he; linarith,
    hσFun, fun i ↦ abs_eigenvalues₀_sub_le_of_separated_weyl_gap_of_blockDiag θ E i hA₂
      (hσFun i) (hgap₂ i) (hgap₁ i) (hdenom i)⟩

/-- **`[Nonempty m]` concrete `Finset.inf'` global one-to-one correspondence** instantiating the
minimum `A₂`-gaps in `exists_embedding_abs_eigenvalues₀_sub_le_of_separated_weyl_gap`. -/
theorem exists_embedding_abs_eigenvalues₀_sub_le_of_separated_inf' [Nonempty m]
    (θ : k → ℝ) (E : Matrix m k 𝕜) {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian)
    (hδij : ∀ i j : k, j ≠ i → 0 < |θ i - θ j| - ‖WithLp.toLp 2 (E.col i)‖)
    (hdenom : ∀ i : k, 0 <
      (Finset.univ.inf' Finset.univ_nonempty (fun l : m ↦ |θ i - hA₂.eigenvalues l|) -
          ‖WithLp.toLp 2 (E.col i)‖) -
        ∑ j ∈ Finset.univ.erase i,
          ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / (|θ i - θ j| - ‖WithLp.toLp 2 (E.col i)‖)) :
    let hA := isHermitian_rayleighRitz_fromBlocks θ E hA₂
    let δ := fun i : k ↦
      Finset.univ.inf' Finset.univ_nonempty (fun l : m ↦ |θ i - hA₂.eigenvalues l|) -
        ‖WithLp.toLp 2 (E.col i)‖
    let d := fun i : k ↦ (δ i - ∑ j ∈ Finset.univ.erase i,
      ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / (|θ i - θ j| - ‖WithLp.toLp 2 (E.col i)‖))⁻¹
    ∃ σ : k ↪ Fin (Fintype.card (k ⊕ m)),
      (∀ i j : k, θ i < θ j → σ j < σ i) ∧
      (∀ i : k, (isHermitian_rayleighRitz_fromBlocks θ 0 hA₂).eigenvalues₀ (σ i) = θ i) ∧
      (∀ i : k, |hA.eigenvalues₀ (σ i) - θ i| ≤ d i * ‖WithLp.toLp 2 (E.col i)‖ ^ 2 ∧
        |hA.eigenvalues₀ (σ i) - θ i| ≤ ‖WithLp.toLp 2 (E.col i)‖) :=
  exists_embedding_abs_eigenvalues₀_sub_le_of_separated_weyl_gap θ E hA₂
    (fun i l ↦ by
      have := Finset.inf'_le (fun l' : m ↦ |θ i - hA₂.eigenvalues l'|) (Finset.mem_univ l)
      linarith)
    (fun i j hij ↦ ⟨hδij i j hij, by rw [abs_sub_comm (θ j) (θ i)]; linarith⟩) hdenom

end SeparatedHomotopyAndMain

end Papers.arxiv_2506_01207

end
