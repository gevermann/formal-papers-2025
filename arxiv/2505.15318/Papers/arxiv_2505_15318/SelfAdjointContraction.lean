module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Sinha, Bhartendu Kumar, Chirayu D.
   Athalye, Kunal N. Chaudhury, "Linear Convergence of Plug-and-Play Algorithms with Kernel
   Denoisers", arXiv:2505.15318 (v1), https://arxiv.org/abs/2505.15318v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Papers.arxiv_2505_15318.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Self-Adjoint Operator Products, Spectral Contraction Bounds, and Affine Iterations

Spectral contraction theory on finite-dimensional real inner-product spaces, matrix specializations
in the $\mathbf{D}$-quadratic and Euclidean operator norms, and global linear convergence of
contractive affine fixed-point iterations for `arXiv:2505.15318v1`.

## Main declarations

* `Papers.arxiv_2505_15318.norm_le_one_of_spectrum_subset_Icc`,
  `norm_apply_eq_iff_mem_fixedPoints`, `norm_apply_lt_of_ne`: spectral norm bound and fixed-point
  characterization of norm-preserving vectors when $\sigma(M) \subseteq (-1, 1]$.
* `Papers.arxiv_2505_15318.norm_comp_lt_one_of_disjoint_fixedPoints`,
  `norm_comp_comm_of_isSelfAdjoint`, `norm_apply_sq_le_sub_inner_sq`: qualitative product
  contraction $\|M N\| < 1$, adjoint symmetry $\|N M\| = \|M N\|$, and eigenvector norm bound.
* `Papers.arxiv_2505_15318.norm_comp_sq_le_of_orthonormalEigenbasis`,
  `norm_comp_sq_le_of_unit_eigenvector_and_bound`,
  `norm_apply_le_of_orthogonal_simple_eigenvalue`: quantitative contraction-factor bounds.
* `Papers.arxiv_2505_15318.dOpNorm_mul_lt_one_of_disjoint_fixedPoints`,
  `dOpNorm_mul_sq_le_of_simple_eigenvalue`, `existsUnique_fixedPoint_of_dOpNorm_lt_one`,
  `convergesLinearly_of_dOpNorm_lt_one`, `convergesLinearly_of_l2_opNorm_lt_one`: matrix-level
  contraction bounds and affine fixed-point linear convergence.

## Source correspondence

* `manuscript.tex` `linconv` (L473–483), `MN-lemma-1` (L526–529, L1007–1014), `prop:ctr-fix`
  (L534–537), `MN-lemma-2` (L611–623, L1016–1042), `rmk:MNswitch` (L629–632), `prop:normHx`
  (L834–840).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_15318

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Spectral Norm Bounds and Fixed-Point Characterization (`prop:ctr-fix`) -/

section SelfAdjointOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every eigenvalue in the spectral decomposition of a symmetric continuous linear endomorphism
belongs to its operator spectrum over `ℝ`. -/
theorem isSymmetric_eigenvalues_mem_spectrum {M : E →L[ℝ] E}
    (hM : (M : E →ₗ[ℝ] E).IsSymmetric) {n : ℕ} (hn : Module.finrank ℝ E = n) (i : Fin n) :
    hM.eigenvalues hn i ∈ spectrum ℝ M := by
  rw [ContinuousLinearMap.spectrum_eq]
  exact (Module.End.hasEigenvalue_of_hasEigenvector
    (hM.hasEigenvector_eigenvectorBasis hn i)).mem_spectrum

/-- If $M$ is self-adjoint with $\sigma(M) \subseteq [-1, 1]$, then $\|M x\| \le \|x\|$. -/
theorem norm_apply_le_of_spectrum_subset_Icc {M : E →L[ℝ] E} (hM : IsSelfAdjoint M)
    (hspec : spectrum ℝ M ⊆ Set.Icc (-1) 1) (x : E) :
    ‖M x‖ ≤ ‖x‖ := by
  have hMsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hM
  set n := Module.finrank ℝ E
  have hn : Module.finrank ℝ E = n := rfl
  let b := hMsym.eigenvectorBasis hn
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [show M x = (M : E →ₗ[ℝ] E) x from rfl,
    LinearMap.sq_norm_apply_eq_sum_of_eigenbasis (M : E →ₗ[ℝ] E) b
      (hMsym.apply_eigenvectorBasis hn) x,
    ← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hμ := abs_le.mpr (hspec (isSymmetric_eigenvalues_mem_spectrum hMsym hn i))
  have hμ_sq : ‖hMsym.eigenvalues hn i‖ ^ 2 ≤ 1 := by
    rwa [Real.norm_eq_abs, sq_le_one_iff_abs_le_one, abs_abs]
  simpa using mul_le_mul_of_nonneg_right hμ_sq (sq_nonneg ‖b.repr x i‖)

/-- If $M$ is self-adjoint with $\sigma(M) \subseteq [-1, 1]$, then $\|M\| \le 1$. -/
theorem norm_le_one_of_spectrum_subset_Icc {M : E →L[ℝ] E} (hM : IsSelfAdjoint M)
    (hspec : spectrum ℝ M ⊆ Set.Icc (-1) 1) :
    ‖M‖ ≤ 1 :=
  M.opNorm_le_bound zero_le_one fun x ↦ by
    simpa using norm_apply_le_of_spectrum_subset_Icc hM hspec x

/-- For self-adjoint $M$ with $\sigma(M) \subseteq (-1, 1]$, $\|M x\| = \|x\|$ holds if and only if
$x \in \mathrm{fix}(M)$ (i.e., $M x = x$). -/
theorem norm_apply_eq_iff_mem_fixedPoints {M : E →L[ℝ] E} (hM : IsSelfAdjoint M)
    (hspec : spectrum ℝ M ⊆ Set.Ioc (-1) 1) (x : E) :
    ‖M x‖ = ‖x‖ ↔ x ∈ Function.fixedPoints M := by
  constructor
  · intro hnorm
    have hMsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hM
    set n := Module.finrank ℝ E
    have hn : Module.finrank ℝ E = n := rfl
    let b := hMsym.eigenvectorBasis hn
    have hMsq : ‖M x‖ ^ 2 = ∑ i : Fin n, (hMsym.eigenvalues hn i) ^ 2 * (b.repr x i) ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using LinearMap.sq_norm_apply_eq_sum_of_eigenbasis
        (M : E →ₗ[ℝ] E) b (hMsym.apply_eigenvectorBasis hn) x
    have hxsq : ‖x‖ ^ 2 = ∑ i : Fin n, (b.repr x i) ^ 2 := by
      rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hdiff : ∑ i : Fin n, (1 - (hMsym.eigenvalues hn i) ^ 2) * (b.repr x i) ^ 2 = 0 := by
      have hsub : ‖x‖ ^ 2 - ‖M x‖ ^ 2 = 0 := by rw [hnorm, sub_self]
      rw [hxsq, hMsq, ← Finset.sum_sub_distrib] at hsub
      exact (Finset.sum_congr rfl fun i _ ↦ by ring).trans hsub
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
      have hμ := hspec (isSymmetric_eigenvalues_mem_spectrum hMsym hn i)
      exact mul_nonneg (by nlinarith [hμ.1, hμ.2]) (sq_nonneg _)).mp hdiff
    apply b.repr.injective
    ext i
    have hμ := hspec (isSymmetric_eigenvalues_mem_spectrum hMsym hn i)
    rw [show b.repr (M x) i = hMsym.eigenvalues hn i * b.repr x i from
      hMsym.eigenvectorBasis_apply_self_apply hn x i]
    rcases mul_eq_zero.mp (hzero i (Finset.mem_univ i)) with hμ1 | hxi
    · rw [show hMsym.eigenvalues hn i = 1 by nlinarith [hμ.1, hμ.2], one_mul]
    · rw [sq_eq_zero_iff.mp hxi, mul_zero]
  · intro hx; rw [hx]

/-- If $M$ is self-adjoint with $\sigma(M) \subseteq (-1, 1]$ and $M x \neq x$, then
$\|M x\| < \|x\|$. -/
theorem norm_apply_lt_of_ne {M : E →L[ℝ] E} (hM : IsSelfAdjoint M)
    (hspec : spectrum ℝ M ⊆ Set.Ioc (-1) 1) {x : E} (hx : M x ≠ x) :
    ‖M x‖ < ‖x‖ :=
  lt_of_le_of_ne
    (norm_apply_le_of_spectrum_subset_Icc hM (hspec.trans Set.Ioc_subset_Icc_self) x)
    (mt (norm_apply_eq_iff_mem_fixedPoints hM hspec x).mp hx)

/-! ### 2. Qualitative Contraction of Self-Adjoint Products (`MN-lemma-1`) -/

/-- If $M, N$ are self-adjoint with $\sigma(M), \sigma(N) \subseteq (-1, 1]$ and trivial common
fixed points, then $\|M (N x)\| < \|x\|$ for every nonzero $x$. -/
theorem norm_comp_apply_lt_of_ne_zero {M N : E →L[ℝ] E} (hM : IsSelfAdjoint M)
    (hN : IsSelfAdjoint N) (hM_spec : spectrum ℝ M ⊆ Set.Ioc (-1) 1)
    (hN_spec : spectrum ℝ N ⊆ Set.Ioc (-1) 1) (hfix : ∀ x : E, M x = x → N x = x → x = 0)
    {x : E} (hx : x ≠ 0) :
    ‖M (N x)‖ < ‖x‖ := by
  by_cases hNx : N x = x
  · rw [hNx]; exact norm_apply_lt_of_ne hM hM_spec fun hMx ↦ hx (hfix x hMx hNx)
  · exact lt_of_le_of_lt
      (norm_apply_le_of_spectrum_subset_Icc hM (hM_spec.trans Set.Ioc_subset_Icc_self) (N x))
      (norm_apply_lt_of_ne hN hN_spec hNx)

/-- If $M, N$ are self-adjoint on a finite-dimensional real inner-product space with
$\sigma(M), \sigma(N) \subseteq (-1, 1]$ and $\mathrm{fix}(M) \cap \mathrm{fix}(N) = \{0\}$, then
$\|M N\| < 1$. -/
theorem norm_comp_lt_one_of_disjoint_fixedPoints {M N : E →L[ℝ] E} (hM : IsSelfAdjoint M)
    (hN : IsSelfAdjoint N) (hM_spec : spectrum ℝ M ⊆ Set.Ioc (-1) 1)
    (hN_spec : spectrum ℝ N ⊆ Set.Ioc (-1) 1) (hfix : ∀ x : E, M x = x → N x = x → x = 0) :
    ‖M.comp N‖ < 1 := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · rw [Subsingleton.elim (M.comp N) 0, norm_zero]; exact one_pos
  · obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) (M.comp N).continuous.norm.continuousOn
    have hx₀_norm : ‖x₀‖ = 1 := by simpa using hx₀_mem
    have hx₀_ne : x₀ ≠ 0 := by rintro rfl; simp at hx₀_norm
    have hlt : ‖(M.comp N) x₀‖ < 1 := by
      simpa [hx₀_norm] using norm_comp_apply_lt_of_ne_zero hM hN hM_spec hN_spec hfix hx₀_ne
    refine lt_of_le_of_lt ((M.comp N).opNorm_le_bound (norm_nonneg _) fun x ↦ ?_) hlt
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu_mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hx_pos.ne']
      have hu_le : ‖x‖⁻¹ * ‖(M.comp N) x‖ ≤ ‖(M.comp N) x₀‖ := by
        simpa [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm] using hx₀_max hu_mem
      simpa [mul_comm] using (inv_mul_le_iff₀ hx_pos).mp hu_le

/-! ### 3. Adjoint Norm Symmetry (`rmk:MNswitch`) and Quadratic Contraction (`prop:normHx`) -/

/-- For self-adjoint operators $M$ and $N$, $\|N M\| = \|M N\|$. -/
theorem norm_comp_comm_of_isSelfAdjoint {M N : E →L[ℝ] E} (hM : IsSelfAdjoint M)
    (hN : IsSelfAdjoint N) :
    ‖N.comp M‖ = ‖M.comp N‖ := by
  rw [← ContinuousLinearMap.adjoint.norm_map (N.comp M), ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp hM, ContinuousLinearMap.isSelfAdjoint_iff'.mp hN]

omit [FiniteDimensional ℝ E] in
private theorem inner_orth_decomp {w : E} (hw : ‖w‖ = 1) (x : E) :
    ⟪w, x - (⟪w, x⟫ : ℝ) • w⟫ = 0 ∧ ‖x‖ ^ 2 = ⟪w, x⟫ ^ 2 + ‖x - (⟪w, x⟫ : ℝ) • w‖ ^ 2 := by
  let c : ℝ := ⟪w, x⟫
  have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have horth : ⟪w, x - c • w⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, hww, mul_one, sub_self]
  refine ⟨horth, ?_⟩
  conv_lhs => rw [show x = c • w + (x - c • w) from (add_sub_cancel _ _).symm]
  rw [norm_add_sq_real, inner_smul_left, RCLike.conj_to_real, horth, mul_zero, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs]

/-- If $H$ is self-adjoint with $\sigma(H) \subseteq [-1, 1]$ and $w$ is a unit eigenvector of $H$
with eigenvalue $\xi$, then $\|H x\|^2 \le \|x\|^2 - (1 - \xi^2)\langle w, x \rangle^2$. -/
theorem norm_apply_sq_le_sub_inner_sq {H : E →L[ℝ] E} (hH : IsSelfAdjoint H)
    (hspec : spectrum ℝ H ⊆ Set.Icc (-1) 1) {w : E} {ξ : ℝ} (hw : ‖w‖ = 1) (hHw : H w = ξ • w)
    (x : E) :
    ‖H x‖ ^ 2 ≤ ‖x‖ ^ 2 - (1 - ξ ^ 2) * ⟪w, x⟫ ^ 2 := by
  let c : ℝ := ⟪w, x⟫
  let y : E := x - c • w
  obtain ⟨horth, hx_sq⟩ := inner_orth_decomp hw x
  change ‖x‖ ^ 2 = c ^ 2 + ‖y‖ ^ 2 at hx_sq
  have hHsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hH
  have hHy_orth : ⟪w, H y⟫ = 0 := by
    rw [show ⟪w, H y⟫ = ⟪H w, y⟫ from (hHsym w y).symm, hHw, inner_smul_left,
      RCLike.conj_to_real, horth, mul_zero]
  have hHx_eq : H x = (c * ξ) • w + H y := by
    rw [show x = c • w + y from (add_sub_cancel _ _).symm, map_add, map_smul, hHw, smul_smul]
  have hHx_sq : ‖H x‖ ^ 2 = c ^ 2 * ξ ^ 2 + ‖H y‖ ^ 2 := by
    rw [hHx_eq, norm_add_sq_real, inner_smul_left, RCLike.conj_to_real, hHy_orth, mul_zero,
      mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs, mul_pow]
  have hHy_le : ‖H y‖ ^ 2 ≤ ‖y‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (norm_apply_le_of_spectrum_subset_Icc hH hspec y)
  linarith

/-! ### 4. Quantitative Contraction Bounds (`MN-lemma-2`) -/

/-- Orthogonal-complement norm bound $\|M y\| \le \beta \|y\|$ when $\langle q_1, y \rangle = 0$,
$q_1$ spans the $\lambda_1$-eigenspace of self-adjoint $M$, and every other eigenvalue satisfies
$|\mu| \le \beta$. -/
theorem norm_apply_le_of_orthogonal_eigenvector_unique {M : E →L[ℝ] E} (hM : IsSelfAdjoint M)
    {q₁ : E} {lam₁ β : ℝ} (hsimple : ∀ v : E, M v = lam₁ • v → ∃ c : ℝ, v = c • q₁)
    (hβ : 0 ≤ β) (hspec : ∀ μ ∈ spectrum ℝ M, μ ≠ lam₁ → |μ| ≤ β) {y : E}
    (horth : ⟪q₁, y⟫ = 0) :
    ‖M y‖ ≤ β * ‖y‖ := by
  have hMsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hM
  set n := Module.finrank ℝ E
  have hn : Module.finrank ℝ E = n := rfl
  let b := hMsym.eigenvectorBasis hn
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hβ (norm_nonneg y))).mp ?_
  rw [show M y = (M : E →ₗ[ℝ] E) y from rfl,
    LinearMap.sq_norm_apply_eq_sum_of_eigenbasis (M : E →ₗ[ℝ] E) b
      (hMsym.apply_eigenvectorBasis hn) y,
    mul_pow, ← b.repr.norm_map y, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : hMsym.eigenvalues hn i = lam₁
  · have hbi : M (b i) = lam₁ • b i := by
      change (M : E →ₗ[ℝ] E) (hMsym.eigenvectorBasis hn i) = lam₁ • b i
      rw [hMsym.apply_eigenvectorBasis hn i, hi]; rfl
    obtain ⟨c, hc⟩ := hsimple (b i) hbi
    rw [b.repr_apply_apply, hc, inner_smul_left, RCLike.conj_to_real, horth, mul_zero]; simp
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hβ).mpr
      (hspec (hMsym.eigenvalues hn i) (isSymmetric_eigenvalues_mem_spectrum hMsym hn i) hi)

/-- Orthogonal-complement norm bound $\|M y\| \le \beta \|y\|$ when $\lambda_1$ has eigenspace
dimension at most $1$ and all other eigenvalues of self-adjoint $M$ satisfy $|\mu| \le \beta$. -/
theorem norm_apply_le_of_orthogonal_simple_eigenvalue {M : E →L[ℝ] E} (hM : IsSelfAdjoint M)
    {q₁ : E} {lam₁ β : ℝ} (hq₁ : ‖q₁‖ = 1) (hMq₁ : M q₁ = lam₁ • q₁)
    (hmult : Module.finrank ℝ (Module.End.eigenspace (M : E →ₗ[ℝ] E) lam₁) ≤ 1)
    (hβ : 0 ≤ β) (hspec : ∀ μ ∈ spectrum ℝ M, μ ≠ lam₁ → |μ| ≤ β) {y : E}
    (horth : ⟪q₁, y⟫ = 0) :
    ‖M y‖ ≤ β * ‖y‖ := by
  refine norm_apply_le_of_orthogonal_eigenvector_unique hM (fun v hv ↦ ?_) hβ hspec horth
  let q₁' : Module.End.eigenspace (M : E →ₗ[ℝ] E) lam₁ :=
    ⟨q₁, Module.End.mem_eigenspace_iff.mpr hMq₁⟩
  have hq₁'_ne : q₁' ≠ 0 := fun h0 ↦ by
    have hq0 : q₁ = 0 := congr_arg Subtype.val h0; simp [hq0] at hq₁
  have hspan_top : Submodule.span ℝ ({q₁'} : Set _) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := finrank_span_singleton (K := ℝ) hq₁'_ne
    have hle := Submodule.finrank_le (Submodule.span ℝ ({q₁'} : Set _))
    omega
  have hv_mem : (⟨v, Module.End.mem_eigenspace_iff.mpr hv⟩ :
      Module.End.eigenspace (M : E →ₗ[ℝ] E) lam₁) ∈ Submodule.span ℝ ({q₁'} : Set _) :=
    hspan_top ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem
  exact ⟨c, (congr_arg Subtype.val hc).symm⟩

/-- Quantitative contraction bound $\|M N\|^2 \le (\lambda_1^2 - \beta^2)\|N q_1\|^2 + \beta^2$
given a unit eigenvector $q_1$ of self-adjoint $M$ with eigenvalue $\lambda_1$ and a norm bound
$\beta \in [0, |\lambda_1|]$ on $q_1^\perp$. -/
theorem norm_comp_sq_le_of_unit_eigenvector_and_bound {M N : E →L[ℝ] E} (hM : IsSelfAdjoint M)
    (hN : IsSelfAdjoint N) (hN_spec : spectrum ℝ N ⊆ Set.Icc (-1) 1) {q₁ : E} {lam₁ β : ℝ}
    (hq₁ : ‖q₁‖ = 1) (hMq₁ : M q₁ = lam₁ • q₁) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ |lam₁|)
    (hM_orth : ∀ y : E, ⟪q₁, y⟫ = 0 → ‖M y‖ ≤ β * ‖y‖) :
    ‖M.comp N‖ ^ 2 ≤ (lam₁ ^ 2 - β ^ 2) * ‖N q₁‖ ^ 2 + β ^ 2 := by
  have hgap_nn : 0 ≤ lam₁ ^ 2 - β ^ 2 := by
    have hβ_sq : β ^ 2 ≤ lam₁ ^ 2 := by
      simpa [sq_abs] using (sq_le_sq₀ hβ₀ (abs_nonneg lam₁)).mpr hβ₁
    linarith
  set R : ℝ := (lam₁ ^ 2 - β ^ 2) * ‖N q₁‖ ^ 2 + β ^ 2
  have hR_nn : 0 ≤ R := add_nonneg (mul_nonneg hgap_nn (sq_nonneg _)) (sq_nonneg _)
  have hMsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hM
  have hNsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hN
  have hbound : ‖M.comp N‖ ≤ Real.sqrt R := by
    refine (M.comp N).opNorm_le_bound (Real.sqrt_nonneg R) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg R) (norm_nonneg x))).mp ?_
    rw [mul_pow, Real.sq_sqrt hR_nn]
    let z : E := N x
    let c : ℝ := ⟪q₁, z⟫
    let y : E := z - c • q₁
    obtain ⟨hy_orth, hz_sq⟩ := inner_orth_decomp hq₁ z
    change ‖z‖ ^ 2 = c ^ 2 + ‖y‖ ^ 2 at hz_sq
    have hMy_orth : ⟪q₁, M y⟫ = 0 := by
      rw [show ⟪q₁, M y⟫ = ⟪M q₁, y⟫ from (hMsym q₁ y).symm, hMq₁, inner_smul_left,
        RCLike.conj_to_real, hy_orth, mul_zero]
    have hMz_eq : M z = (lam₁ * c) • q₁ + M y := by
      rw [show z = c • q₁ + y from (add_sub_cancel _ _).symm, map_add, map_smul, hMq₁, smul_smul,
        mul_comm]
    have hMz_sq : ‖M z‖ ^ 2 = lam₁ ^ 2 * c ^ 2 + ‖M y‖ ^ 2 := by
      rw [hMz_eq, norm_add_sq_real, inner_smul_left, RCLike.conj_to_real, hMy_orth, mul_zero,
        mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hq₁, mul_one, sq_abs, mul_pow]
    have hMy_sq : ‖M y‖ ^ 2 ≤ β ^ 2 * ‖y‖ ^ 2 := by
      simpa [mul_pow] using
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hβ₀ (norm_nonneg y))).mpr (hM_orth y hy_orth)
    have hzy : β ^ 2 * ‖y‖ ^ 2 = β ^ 2 * ‖z‖ ^ 2 - β ^ 2 * c ^ 2 := by rw [hz_sq]; ring
    have hcs : c ^ 2 ≤ ‖N q₁‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [show c = ⟪N q₁, x⟫ from (hNsym q₁ x).symm, ← mul_pow, ← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (abs_real_inner_le_norm (N q₁) x)
    have hNx_sq : ‖z‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (norm_apply_le_of_spectrum_subset_Icc hN hN_spec x)
    calc
      ‖(M.comp N) x‖ ^ 2 = ‖M z‖ ^ 2 := rfl
      _ ≤ (lam₁ ^ 2 - β ^ 2) * c ^ 2 + β ^ 2 * ‖z‖ ^ 2 := by linarith
      _ ≤ (lam₁ ^ 2 - β ^ 2) * (‖N q₁‖ ^ 2 * ‖x‖ ^ 2) + β ^ 2 * ‖x‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hcs hgap_nn)
          (mul_le_mul_of_nonneg_left hNx_sq (sq_nonneg β))
      _ = R * ‖x‖ ^ 2 := by ring
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg R)).mpr hbound).trans_eq
    (Real.sq_sqrt hR_nn)

/-- Orthonormal-eigenbasis quantitative contraction bound
$\|M N\|^2 \le (\lambda_1^2 - \lambda_2^2)\|N q_1\|^2 + \lambda_2^2$ when $q$ is an orthonormal
eigenbasis of $M$ with $|\lambda_1| \ge |\lambda_2| \ge |\lambda_i|$ for all $i \ge 2$. -/
theorem norm_comp_sq_le_of_orthonormalEigenbasis {M N : E →L[ℝ] E} (hN : IsSelfAdjoint N)
    (hN_spec : spectrum ℝ N ⊆ Set.Icc (-1) 1) {n : ℕ} (hn : 2 ≤ n)
    (q : OrthonormalBasis (Fin n) ℝ E) {lam : Fin n → ℝ}
    (hq : ∀ i : Fin n, M (q i) = lam i • q i)
    (hlam_tail : ∀ i : Fin n, 1 ≤ (i : ℕ) → |lam i| ≤ |lam ⟨1, by omega⟩|)
    (hlam_top : |lam ⟨1, by omega⟩| ≤ |lam ⟨0, by omega⟩|) :
    ‖M.comp N‖ ^ 2 ≤
      (lam ⟨0, by omega⟩ ^ 2 - lam ⟨1, by omega⟩ ^ 2) * ‖N (q ⟨0, by omega⟩)‖ ^ 2 +
        lam ⟨1, by omega⟩ ^ 2 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hgap : 0 ≤ lam i₀ ^ 2 - lam i₁ ^ 2 := by
    have h1 : lam i₁ ^ 2 ≤ lam i₀ ^ 2 := by
      simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hlam_top
    linarith
  set R : ℝ := (lam i₀ ^ 2 - lam i₁ ^ 2) * ‖N (q i₀)‖ ^ 2 + lam i₁ ^ 2
  have hR_nn : 0 ≤ R := add_nonneg (mul_nonneg hgap (sq_nonneg _)) (sq_nonneg _)
  have hNsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hN
  have hbound : ‖M.comp N‖ ≤ Real.sqrt R := by
    refine (M.comp N).opNorm_le_bound (Real.sqrt_nonneg R) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg R) (norm_nonneg x))).mp ?_
    rw [mul_pow, Real.sq_sqrt hR_nn]
    have hMsq : ‖(M.comp N) x‖ ^ 2 = ∑ i : Fin n, lam i ^ 2 * (q.repr (N x) i) ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using
        LinearMap.sq_norm_apply_eq_sum_of_eigenbasis (M : E →ₗ[ℝ] E) q hq (N x)
    have hNsq : ‖N x‖ ^ 2 = ∑ i : Fin n, (q.repr (N x) i) ^ 2 := by
      rw [← q.repr.norm_map (N x), EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hregroup : ∑ i : Fin n, lam i ^ 2 * (q.repr (N x) i) ^ 2 ≤
        (lam i₀ ^ 2 - lam i₁ ^ 2) * (q.repr (N x) i₀) ^ 2 + lam i₁ ^ 2 * ‖N x‖ ^ 2 := by
      rw [hNsq, Finset.mul_sum, show (lam i₀ ^ 2 - lam i₁ ^ 2) * (q.repr (N x) i₀) ^ 2 =
        ∑ i : Fin n, if i = i₀ then (lam i₀ ^ 2 - lam i₁ ^ 2) * (q.repr (N x) i₀) ^ 2 else 0 by
        simp, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi; simp only [↓reduceIte]; ring_nf; exact le_rfl
      · simp only [hi, ↓reduceIte, zero_add]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hi1 : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_iff.mpr hi)
        simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (hlam_tail i hi1)
    have hcs : (q.repr (N x) i₀) ^ 2 ≤ ‖N (q i₀)‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [q.repr_apply_apply, show ⟪q i₀, N x⟫ = ⟪N (q i₀), x⟫ from (hNsym (q i₀) x).symm,
        ← mul_pow, ← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (abs_real_inner_le_norm (N (q i₀)) x)
    have hNx_sq : ‖N x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (norm_apply_le_of_spectrum_subset_Icc hN hN_spec x)
    calc
      ‖(M.comp N) x‖ ^ 2 ≤
          (lam i₀ ^ 2 - lam i₁ ^ 2) * (q.repr (N x) i₀) ^ 2 + lam i₁ ^ 2 * ‖N x‖ ^ 2 :=
        hMsq ▸ hregroup
      _ ≤ (lam i₀ ^ 2 - lam i₁ ^ 2) * (‖N (q i₀)‖ ^ 2 * ‖x‖ ^ 2) + lam i₁ ^ 2 * ‖x‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hcs hgap)
          (mul_le_mul_of_nonneg_left hNx_sq (sq_nonneg _))
      _ = R * ‖x‖ ^ 2 := by ring
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg R)).mpr hbound).trans_eq
    (Real.sq_sqrt hR_nn)

end SelfAdjointOperators

/-! ### 5. Matrix-Level Contraction Bounds in $\|\cdot\|_{\mathbf{D}}$ and $\|\cdot\|_2$ -/

section MatrixContraction

variable {ι : Type*} [Fintype ι]

/-- Adjoint symmetry $\|N M\|_D = \|M N\|_D$ for $D$-self-adjoint matrices $M$ and $N$. -/
theorem dOpNorm_mul_comm_of_isSymm {D M N : Matrix ι ι ℝ} (hD : D.PosDef)
    (hDM : (D * M).IsSymm) (hDN : (D * N).IsSymm) :
    dOpNorm D (N * M) = dOpNorm D (M * N) := by
  have _ : Fact D.PosDef := ⟨hD⟩
  rw [dOpNorm_eq_norm_toQuadraticCLM, dOpNorm_eq_norm_toQuadraticCLM, toQuadraticCLM_mul,
    toQuadraticCLM_mul]
  exact norm_comp_comm_of_isSelfAdjoint ((isSelfAdjoint_toQuadraticCLM_iff D M).mpr hDM)
    ((isSelfAdjoint_toQuadraticCLM_iff D N).mpr hDN)

/-- Matrix product contraction $\|M N\|_D < 1$ when $D \succ 0$, $D M$ and $D N$ are symmetric,
$\sigma(M), \sigma(N) \subseteq (-1, 1]$, and $\mathrm{fix}(M) \cap \mathrm{fix}(N) = \{0\}$. -/
theorem dOpNorm_mul_lt_one_of_disjoint_fixedPoints [DecidableEq ι] {D M N : Matrix ι ι ℝ}
    (hD : D.PosDef) (hDM : (D * M).IsSymm) (hDN : (D * N).IsSymm)
    (hM_spec : spectrum ℝ M ⊆ Set.Ioc (-1) 1) (hN_spec : spectrum ℝ N ⊆ Set.Ioc (-1) 1)
    (hfix : ∀ x : ι → ℝ, M *ᵥ x = x → N *ᵥ x = x → x = 0) :
    dOpNorm D (M * N) < 1 := by
  have _ : Fact D.PosDef := ⟨hD⟩
  rw [dOpNorm_eq_norm_toQuadraticCLM, toQuadraticCLM_mul]
  refine norm_comp_lt_one_of_disjoint_fixedPoints
    ((isSelfAdjoint_toQuadraticCLM_iff D M).mpr hDM)
    ((isSelfAdjoint_toQuadraticCLM_iff D N).mpr hDN)
    (by rwa [spectrum_toQuadraticCLM]) (by rwa [spectrum_toQuadraticCLM]) fun x hMx hNx ↦ ?_
  ext i
  simp [hfix x.ofQuadratic (by simpa [QuadraticSpace.ext_iff] using hMx)
    (by simpa [QuadraticSpace.ext_iff] using hNx)]

/-- Euclidean matrix product contraction $\|M N\|_2 < 1$ for symmetric matrices $M, N$ with
$\sigma(M), \sigma(N) \subseteq (-1, 1]$ and $\mathrm{fix}(M) \cap \mathrm{fix}(N) = \{0\}$. -/
theorem l2_opNorm_mul_lt_one_of_disjoint_fixedPoints [DecidableEq ι] {M N : Matrix ι ι ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) (hM_spec : spectrum ℝ M ⊆ Set.Ioc (-1) 1)
    (hN_spec : spectrum ℝ N ⊆ Set.Ioc (-1) 1)
    (hfix : ∀ x : ι → ℝ, M *ᵥ x = x → N *ᵥ x = x → x = 0) :
    ‖M * N‖ < 1 := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  rw [← dOpNorm_one_matrix]
  exact dOpNorm_mul_lt_one_of_disjoint_fixedPoints PosDef.one (by simpa using hM)
    (by simpa using hN) hM_spec hN_spec hfix

/-- Quadratic norm contraction $\|H x\|_D^2 \le \|x\|_D^2 - (1 - \xi^2)\langle w, x \rangle_D^2$
along a $D$-unit eigenvector $w$ of a $D$-self-adjoint matrix $H$ with
$\sigma(H) \subseteq [-1, 1]$. -/
theorem dNorm_mulVec_sq_le_sub_dInner_sq [DecidableEq ι] {D H : Matrix ι ι ℝ} (hD : D.PosDef)
    (hDH : (D * H).IsSymm) (hspec : spectrum ℝ H ⊆ Set.Icc (-1) 1) {w : ι → ℝ} {ξ : ℝ}
    (hw : dNorm D w = 1) (hHw : H *ᵥ w = ξ • w) (x : ι → ℝ) :
    dNorm D (H *ᵥ x) ^ 2 ≤ dNorm D x ^ 2 - (1 - ξ ^ 2) * dInner D w x ^ 2 := by
  have _ : Fact D.PosDef := ⟨hD⟩
  simpa using norm_apply_sq_le_sub_inner_sq ((isSelfAdjoint_toQuadraticCLM_iff D H).mpr hDH)
    (by rwa [spectrum_toQuadraticCLM]) (by simpa using hw) (by ext i; simp [hHw]) (toQuadratic D x)

/-- Quantitative contraction bound
$\|M N\|_D^2 \le (\lambda_1^2 - \beta^2)\|N q_1\|_D^2 + \beta^2$ for $D$-self-adjoint matrices
when $q_1$ spans the $\lambda_1$-eigenspace of $M$ and all other eigenvalues satisfy
$|\mu| \le \beta$. -/
theorem dOpNorm_mul_sq_le_of_simple_eigenvalue [DecidableEq ι] {D M N : Matrix ι ι ℝ}
    (hD : D.PosDef) (hDM : (D * M).IsSymm) (hDN : (D * N).IsSymm)
    (hN_spec : spectrum ℝ N ⊆ Set.Icc (-1) 1) {q₁ : ι → ℝ} {lam₁ β : ℝ}
    (hq₁ : dNorm D q₁ = 1) (hMq₁ : M *ᵥ q₁ = lam₁ • q₁)
    (hsimple : ∀ v : ι → ℝ, M *ᵥ v = lam₁ • v → ∃ c : ℝ, v = c • q₁)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ |lam₁|) (hspec : ∀ μ ∈ spectrum ℝ M, μ ≠ lam₁ → |μ| ≤ β) :
    dOpNorm D (M * N) ^ 2 ≤ (lam₁ ^ 2 - β ^ 2) * dNorm D (N *ᵥ q₁) ^ 2 + β ^ 2 := by
  have _ : Fact D.PosDef := ⟨hD⟩
  have hM_sa := (isSelfAdjoint_toQuadraticCLM_iff D M).mpr hDM
  have hN_sa := (isSelfAdjoint_toQuadraticCLM_iff D N).mpr hDN
  have hsimple' : ∀ v : QuadraticSpace D,
      toQuadraticCLM D M v = lam₁ • v → ∃ c : ℝ, v = c • toQuadratic D q₁ := fun v hv ↦ by
    obtain ⟨c, hc⟩ := hsimple v.ofQuadratic (by simpa [QuadraticSpace.ext_iff] using hv)
    exact ⟨c, QuadraticSpace.ext hc⟩
  rw [dOpNorm_eq_norm_toQuadraticCLM, toQuadraticCLM_mul]
  simpa using norm_comp_sq_le_of_unit_eigenvector_and_bound hM_sa hN_sa
    (by rwa [spectrum_toQuadraticCLM]) (by simpa using hq₁) (by ext i; simp [hMq₁]) hβ₀ hβ₁
    fun _ hy ↦ norm_apply_le_of_orthogonal_eigenvector_unique hM_sa hsimple' hβ₀
      (by rwa [spectrum_toQuadraticCLM]) hy

/-- Switched matrix quantitative contraction bound
$\|N M\|_D^2 \le (\lambda_1^2 - \beta^2)\|N q_1\|_D^2 + \beta^2$ via $D$-adjoint symmetry. -/
theorem dOpNorm_mul_sq_le_of_simple_eigenvalue_right [DecidableEq ι] {D M N : Matrix ι ι ℝ}
    (hD : D.PosDef) (hDM : (D * M).IsSymm) (hDN : (D * N).IsSymm)
    (hN_spec : spectrum ℝ N ⊆ Set.Icc (-1) 1) {q₁ : ι → ℝ} {lam₁ β : ℝ}
    (hq₁ : dNorm D q₁ = 1) (hMq₁ : M *ᵥ q₁ = lam₁ • q₁)
    (hsimple : ∀ v : ι → ℝ, M *ᵥ v = lam₁ • v → ∃ c : ℝ, v = c • q₁)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ |lam₁|) (hspec : ∀ μ ∈ spectrum ℝ M, μ ≠ lam₁ → |μ| ≤ β) :
    dOpNorm D (N * M) ^ 2 ≤ (lam₁ ^ 2 - β ^ 2) * dNorm D (N *ᵥ q₁) ^ 2 + β ^ 2 := by
  rw [dOpNorm_mul_comm_of_isSymm hD hDM hDN]
  exact dOpNorm_mul_sq_le_of_simple_eigenvalue hD hDM hDN hN_spec hq₁ hMq₁ hsimple hβ₀ hβ₁ hspec

end MatrixContraction

/-! ### 6. Affine Fixed-Point Iteration and Global Linear Convergence (`linconv`) -/

section AffineLinearConvergence

private theorem convergesLinearly_of_linearEquiv {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : (ι → ℝ) ≃ₗ[ℝ] E) {x : ℕ → (ι → ℝ)}
    (hx : ConvergesLinearlyInNorm (fun v ↦ ‖e v‖) x) :
    ConvergesLinearly x := by
  rw [convergesLinearly_def]
  exact ⟨fun v ↦ ‖e v‖, fun v ↦ norm_nonneg (e v),
    fun v hv ↦ (map_eq_zero_iff e e.injective).mp (norm_eq_zero.mp hv),
    fun c v ↦ by dsimp only; rw [map_smul, norm_smul, Real.norm_eq_abs],
    fun u v ↦ by dsimp only; rw [map_add]; exact norm_add_le (e u) (e v), hx⟩

/-- Linear convergence in `dNorm D` for positive definite $D$ implies `ConvergesLinearly`. -/
theorem convergesLinearly_of_dNorm {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ} (hD : D.PosDef)
    {x : ℕ → (ι → ℝ)} (hx : ConvergesLinearlyInNorm (dNorm D) x) :
    ConvergesLinearly x := by
  have _ : Fact D.PosDef := ⟨hD⟩
  rw [show dNorm D = fun v ↦ ‖toQuadratic D v‖ from
    funext fun v ↦ (norm_quadraticSpace D (toQuadratic D v)).symm] at hx
  exact convergesLinearly_of_linearEquiv (toQuadratic D) hx

/-- Linear convergence in the Euclidean $\ell_2$ norm implies `ConvergesLinearly`. -/
theorem convergesLinearly_of_l2Norm {ι : Type*} [Fintype ι] {x : ℕ → (ι → ℝ)}
    (hx : ConvergesLinearlyInNorm (fun v ↦ ‖WithLp.toLp 2 v‖) x) :
    ConvergesLinearly x :=
  convergesLinearly_of_linearEquiv (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm hx

/-- Shifted-index criterion for `ConvergesLinearlyInNorm`: if $\|y_{k+2} - y_{k+1}\| \le M \delta^k$
for all $k \ge 0$ with $M \ge 0$ and $\delta \in [0, 1)$, then $\{y_k\}$ converges linearly. -/
theorem convergesLinearlyInNorm_of_tail {α : Type*} [Sub α] {normFn : α → ℝ} {y : ℕ → α}
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : δ ∈ Set.Ico (0 : ℝ) 1)
    (htail : ∀ k : ℕ, normFn (y (k + 2) - y (k + 1)) ≤ M * δ ^ k) :
    ConvergesLinearlyInNorm normFn y := by
  rw [convergesLinearlyInNorm_iff]
  let δ' : ℝ := max δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_of_lt_of_le (by norm_num) (le_max_right δ (1 / 2))
  refine ⟨max 1 (max (normFn (y 1 - y 0)) (M / δ')), lt_of_lt_of_le one_pos (le_max_left _ _),
    δ', ⟨hδ'_pos.le, max_lt hδ.2 (by norm_num)⟩, fun k ↦ ?_⟩
  rcases k with _ | m
  · simp only [pow_zero, mul_one]; exact (le_max_left _ _).trans (le_max_right _ _)
  · calc
      normFn (y (m + 2) - y (m + 1)) ≤ M * δ ^ m := htail m
      _ ≤ M * δ' ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.1 (le_max_left _ _) m) hM
      _ = (M / δ') * δ' ^ (m + 1) := by rw [pow_succ', ← mul_assoc, div_mul_cancel₀ M hδ'_pos.ne']
      _ ≤ max 1 (max (normFn (y 1 - y 0)) (M / δ')) * δ' ^ (m + 1) :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          (pow_nonneg hδ'_pos.le _)

/-- Existence and uniqueness of the fixed point $x_* = P x_* + q$ when $D \succ 0$ and
$\|P\|_D < 1$. -/
theorem existsUnique_fixedPoint_of_dOpNorm_lt_one {ι : Type*} [Fintype ι] {D P : Matrix ι ι ℝ}
    (hD : D.PosDef) (q : ι → ℝ) (hP : dOpNorm D P < 1) :
    ∃! x_star : ι → ℝ, P *ᵥ x_star + q = x_star := by
  have _ : Fact D.PosDef := ⟨hD⟩
  let K : NNReal := Real.toNNReal (dOpNorm D P)
  have hK_lt : K < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ (dOpNorm_nonneg D P)]; exact hP
  let T : QuadraticSpace D → QuadraticSpace D := fun u ↦ toQuadraticCLM D P u + toQuadratic D q
  have hLip : LipschitzWith K T := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (dOpNorm_nonneg D P),
      dOpNorm_eq_norm_toQuadraticCLM]
    have hsub : T u - T v = toQuadraticCLM D P (u - v) := by
      dsimp only [T]; rw [add_sub_add_right_eq_sub, ← map_sub]
    rw [hsub]; exact (toQuadraticCLM D P).le_opNorm (u - v)
  have hContr : ContractingWith K T := ⟨hK_lt, hLip⟩
  let u_star : QuadraticSpace D := ContractingWith.fixedPoint T hContr
  have hu_fix : T u_star = u_star := hContr.fixedPoint_isFixedPt
  refine ⟨u_star.ofQuadratic, ?_, fun y hy ↦ ?_⟩
  · simpa [T] using congr_arg QuadraticSpace.ofQuadratic hu_fix
  · dsimp only at hy
    have hy' : Function.IsFixedPt T (toQuadratic D y) := by
      change toQuadraticCLM D P (toQuadratic D y) + toQuadratic D q = toQuadratic D y
      ext i; simpa using congr_fun hy i
    exact congr_arg QuadraticSpace.ofQuadratic (hContr.fixedPoint_unique hy')

/-- Geometric error bound $\|x_k - x_*\|_D \le \|P\|_D^k \|x_0 - x_*\|_D$ around a fixed point
$x_* = P x_* + q$ of an affine iteration $x_{k+1} = P x_k + q$. -/
theorem dNorm_affine_iter_sub_fixedPoint_le {ι : Type*} [Fintype ι] {D P : Matrix ι ι ℝ}
    (hD : D.PosDef) {q x_star : ι → ℝ} {x : ℕ → (ι → ℝ)}
    (hx : ∀ k : ℕ, x (k + 1) = P *ᵥ x k + q) (hstar : P *ᵥ x_star + q = x_star) (k : ℕ) :
    dNorm D (x k - x_star) ≤ (dOpNorm D P) ^ k * dNorm D (x 0 - x_star) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : x (k + 1) - x_star = P *ᵥ (x k - x_star) := by
      calc
        x (k + 1) - x_star = (P *ᵥ x k + q) - (P *ᵥ x_star + q) := by rw [hx k, hstar]
        _ = P *ᵥ (x k - x_star) := by rw [add_sub_add_right_eq_sub, ← mulVec_sub]
    rw [hstep, pow_succ', mul_assoc]
    exact (dNorm_mulVec_le hD P (x k - x_star)).trans
      (mul_le_mul_of_nonneg_left ih (dOpNorm_nonneg D P))

/-- Convergence $x_k \to x_*$ of an affine iteration $x_{k+1} = P x_k + q$ to its fixed point
$x_* = P x_* + q$ when $D \succ 0$ and $\|P\|_D < 1$. -/
theorem tendsto_affine_iter_of_dOpNorm_lt_one {ι : Type*} [Fintype ι] {D P : Matrix ι ι ℝ}
    (hD : D.PosDef) {q x_star : ι → ℝ} {x : ℕ → (ι → ℝ)}
    (hx : ∀ k : ℕ, x (k + 1) = P *ᵥ x k + q) (hstar : P *ᵥ x_star + q = x_star)
    (hP : dOpNorm D P < 1) :
    Filter.Tendsto x Filter.atTop (nhds x_star) := by
  have _ : Fact D.PosDef := ⟨hD⟩
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (dOpNorm D P) ^ k * dNorm D (x 0 - x_star))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (dOpNorm_nonneg D P) hP).mul_const
      (dNorm D (x 0 - x_star))
  have hdist : Filter.Tendsto (fun k : ℕ ↦ dist (toQuadratic D (x k)) (toQuadratic D x_star))
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ by
        rw [dist_quadraticSpace]
        simpa using dNorm_affine_iter_sub_fixedPoint_le hD hx hstar k) hpow
  have hcont : Continuous ((toQuadratic D).symm.toLinearMap : QuadraticSpace D → (ι → ℝ)) :=
    LinearMap.continuous_of_finiteDimensional _
  exact (hcont.tendsto (toQuadratic D x_star)).comp (tendsto_iff_dist_tendsto_zero.mpr hdist)

/-- Linear convergence of $x_{k+1} = P x_k + q$ in `dNorm D` when $D \succ 0$ and $\|P\|_D < 1$. -/
theorem convergesLinearlyInNorm_of_dOpNorm_lt_one {ι : Type*} [Fintype ι] {D P : Matrix ι ι ℝ}
    (hD : D.PosDef) {q : ι → ℝ} {x : ℕ → (ι → ℝ)}
    (hx : ∀ k : ℕ, x (k + 1) = P *ᵥ x k + q) (hP : dOpNorm D P < 1) :
    ConvergesLinearlyInNorm (dNorm D) x := by
  rw [convergesLinearlyInNorm_iff]
  refine ⟨max 1 (dNorm D (x 1 - x 0)), lt_of_lt_of_le one_pos (le_max_left _ _),
    dOpNorm D P, ⟨dOpNorm_nonneg D P, hP⟩, fun k ↦ ?_⟩
  have hstep : dNorm D (x (k + 1) - x k) ≤ (dOpNorm D P) ^ k * dNorm D (x 1 - x 0) := by
    simpa using dNorm_affine_iter_sub_fixedPoint_le hD (q := 0) (x_star := 0)
      (x := fun m ↦ x (m + 1) - x m)
      (fun m ↦ by rw [hx (m + 1), hx m, add_sub_add_right_eq_sub, ← mulVec_sub, add_zero])
      (by simp) k
  exact (hstep.trans_eq (mul_comm _ _)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (dOpNorm_nonneg D P) k))

/-- Global linear convergence `ConvergesLinearly x` of $x_{k+1} = P x_k + q$ when $D \succ 0$ and
$\|P\|_D < 1$. -/
theorem convergesLinearly_of_dOpNorm_lt_one {ι : Type*} [Fintype ι] {D P : Matrix ι ι ℝ}
    (hD : D.PosDef) {q : ι → ℝ} {x : ℕ → (ι → ℝ)}
    (hx : ∀ k : ℕ, x (k + 1) = P *ᵥ x k + q) (hP : dOpNorm D P < 1) :
    ConvergesLinearly x :=
  convergesLinearly_of_dNorm hD (convergesLinearlyInNorm_of_dOpNorm_lt_one hD hx hP)

/-- Quadratic norm with $D = I$ coincides with the Euclidean $\ell_2$ norm. -/
theorem dNorm_one_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    dNorm (1 : Matrix ι ι ℝ) v = ‖WithLp.toLp 2 v‖ := by
  refine (sq_eq_sq₀ (dNorm_nonneg _ _) (norm_nonneg _)).mp ?_
  rw [show (1 : Matrix ι ι ℝ) = diagonal (fun _ : ι ↦ (1 : ℝ)) from diagonal_one.symm,
    dNorm_diagonal_sq (fun _ ↦ zero_le_one), EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Existence and uniqueness of the fixed point $x_* = P x_* + q$ when $\|P\|_2 < 1$. -/
theorem existsUnique_fixedPoint_of_l2_opNorm_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (q : ι → ℝ) (hP : ‖P‖ < 1) :
    ∃! x_star : ι → ℝ, P *ᵥ x_star + q = x_star := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  rw [← dOpNorm_one_matrix] at hP
  exact existsUnique_fixedPoint_of_dOpNorm_lt_one PosDef.one q hP

/-- Euclidean geometric error bound $\|x_k - x_*\|_2 \le \|P\|_2^k \|x_0 - x_*\|_2$ around a fixed
point $x_* = P x_* + q$ of $x_{k+1} = P x_k + q$. -/
theorem l2Norm_affine_iter_sub_fixedPoint_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {q x_star : ι → ℝ} {x : ℕ → (ι → ℝ)}
    (hx : ∀ k : ℕ, x (k + 1) = P *ᵥ x k + q) (hstar : P *ᵥ x_star + q = x_star) (k : ℕ) :
    ‖WithLp.toLp 2 (x k - x_star)‖ ≤ ‖P‖ ^ k * ‖WithLp.toLp 2 (x 0 - x_star)‖ := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  simpa [dNorm_one_matrix, dOpNorm_one_matrix] using
    dNorm_affine_iter_sub_fixedPoint_le PosDef.one hx hstar k

/-- Convergence $x_k \to x_*$ of $x_{k+1} = P x_k + q$ to its fixed point $x_* = P x_* + q$ when
$\|P\|_2 < 1$. -/
theorem tendsto_affine_iter_of_l2_opNorm_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {q x_star : ι → ℝ} {x : ℕ → (ι → ℝ)}
    (hx : ∀ k : ℕ, x (k + 1) = P *ᵥ x k + q) (hstar : P *ᵥ x_star + q = x_star)
    (hP : ‖P‖ < 1) :
    Filter.Tendsto x Filter.atTop (nhds x_star) := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  rw [← dOpNorm_one_matrix] at hP
  exact tendsto_affine_iter_of_dOpNorm_lt_one PosDef.one hx hstar hP

/-- Linear convergence of $x_{k+1} = P x_k + q$ in the Euclidean $\ell_2$ norm when
$\|P\|_2 < 1$. -/
theorem convergesLinearlyInNorm_of_l2_opNorm_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {q : ι → ℝ} {x : ℕ → (ι → ℝ)}
    (hx : ∀ k : ℕ, x (k + 1) = P *ᵥ x k + q) (hP : ‖P‖ < 1) :
    ConvergesLinearlyInNorm (fun v ↦ ‖WithLp.toLp 2 v‖) x := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  rw [← dOpNorm_one_matrix] at hP
  simpa [funext dNorm_one_matrix] using convergesLinearlyInNorm_of_dOpNorm_lt_one PosDef.one hx hP

/-- Global linear convergence `ConvergesLinearly x` of $x_{k+1} = P x_k + q$ when $\|P\|_2 < 1$. -/
theorem convergesLinearly_of_l2_opNorm_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {q : ι → ℝ} {x : ℕ → (ι → ℝ)}
    (hx : ∀ k : ℕ, x (k + 1) = P *ᵥ x k + q) (hP : ‖P‖ < 1) :
    ConvergesLinearly x :=
  convergesLinearly_of_l2Norm (convergesLinearlyInNorm_of_l2_opNorm_lt_one hx hP)

end AffineLinearConvergence

end Papers.arxiv_2505_15318
