module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhao Jin, Yinhua Xia, Yan Xu, "Kernel
   compensation method for Maxwell eigenproblem with mimetic finite difference discretization",
   arXiv:2503.19379, https://arxiv.org/abs/2503.19379v1, DOI: https://doi.org/10.1002/num.23171.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19379.KernelCompensationVariational
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Kernel Compensation Method: FEM Comparison and Adaptive Penalty Doubling

This module formalizes the comparison with generalized finite element eigenproblems (Section 3.3)
and the adaptive Rayleigh recomputation criterion and finite termination of penalty doubling
(Sections 4.4–4.5 of Jin–Xia–Xu, `arXiv:2503.19379v1`) under standard Lean axioms.

## Main results

- **Section 3.3**: `mInner`, `IsMOrtho`, `mOrthoSubspaces`, `mOrthoSubspaces_ortho_and_sup_eq_top`,
  `posDefInvSqrt`, `posDefInvSqrt_spec`, `fem_transformed_compatibility`,
  `fem_generalized_eigenpair_iff_kcmOperator`, `erratum_fem_missing_Minv_disproof`, and
  `erratum_fem_missing_omega_sq`.
- **Sections 4.4–4.5**: `div_eq_zero_of_curl_eigenpair_ne_zero`,
  `erratum_prop44_zero_eig_disproof`, `rayleighRecompute`, `rayleighRecompute_eq_eig_iff_div_zero`,
  `algKcm_check_iff`, and `algKcm_doubling_terminates`.
-/

public section

namespace Papers.arxiv_2503_19379

open scoped ComplexOrder InnerProductSpace Matrix

noncomputable section

section Section33

private lemma toEuclideanLin_mul_eq_comp {a b c : Type*}
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    (X : Matrix a b ℂ) (Y : Matrix b c ℂ) :
    (X * Y).toEuclideanLin = X.toEuclideanLin ∘ₗ Y.toEuclideanLin := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- `M`-weighted inner product `⟪M x, y⟫_ℂ` for finite element formulations. -/
def mInner {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) : ℂ :=
  ⟪M.toEuclideanLin x, y⟫_ℂ

theorem mInner_def {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) :
    mInner M x y = ⟪M.toEuclideanLin x, y⟫_ℂ := by rfl

@[simp, grind =]
theorem mInner_apply {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) :
    mInner M x y = ⟪M.toEuclideanLin x, y⟫_ℂ := by rfl

/-- Mutual `M`-orthogonality of two subspaces `U, V ≤ EuclideanSpace ℂ n`. -/
def IsMOrtho {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (U V : Submodule ℂ (EuclideanSpace ℂ n)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ V, mInner M x y = 0

theorem isMOrtho_def {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (U V : Submodule ℂ (EuclideanSpace ℂ n)) :
    IsMOrtho M U V = (∀ x ∈ U, ∀ y ∈ V, mInner M x y = 0) := by rfl

@[simp, grind =]
theorem isMOrtho_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (U V : Submodule ℂ (EuclideanSpace ℂ n)) :
    IsMOrtho M U V ↔ ∀ x ∈ U, ∀ y ∈ V, ⟪M.toEuclideanLin x, y⟫_ℂ = 0 := by
  simp only [isMOrtho_def, mInner_apply]

/-- The corrected `M`-orthogonal FEM decomposition
`(im (M⁻¹ * A), im (M⁻¹ * Bᴴ), harmonicSubspace A B)` for `B * M⁻¹ * A = 0`. -/
def mOrthoSubspaces {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (M : Matrix n n ℂ) (A : Matrix n n ℂ) (B : Matrix p n ℂ) :
    Submodule ℂ (EuclideanSpace ℂ n) × Submodule ℂ (EuclideanSpace ℂ n) ×
      Submodule ℂ (EuclideanSpace ℂ n) :=
  (LinearMap.range (M⁻¹ * A).toEuclideanLin,
    LinearMap.range (M⁻¹ * Bᴴ).toEuclideanLin,
    harmonicSubspace A B)

theorem mOrthoSubspaces_def {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    [DecidableEq p] (M : Matrix n n ℂ) (A : Matrix n n ℂ) (B : Matrix p n ℂ) :
    mOrthoSubspaces M A B =
      (LinearMap.range (M⁻¹ * A).toEuclideanLin,
        LinearMap.range (M⁻¹ * Bᴴ).toEuclideanLin,
        harmonicSubspace A B) := by rfl

@[simp, grind =]
theorem mOrthoSubspaces_fst {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    [DecidableEq p] (M : Matrix n n ℂ) (A : Matrix n n ℂ) (B : Matrix p n ℂ) :
    (mOrthoSubspaces M A B).1 = LinearMap.range (M⁻¹ * A).toEuclideanLin := by rfl

@[simp, grind =]
theorem mOrthoSubspaces_snd_fst {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    [DecidableEq p] (M : Matrix n n ℂ) (A : Matrix n n ℂ) (B : Matrix p n ℂ) :
    (mOrthoSubspaces M A B).2.1 = LinearMap.range (M⁻¹ * Bᴴ).toEuclideanLin := by rfl

@[simp, grind =]
theorem mOrthoSubspaces_snd_snd {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    [DecidableEq p] (M : Matrix n n ℂ) (A : Matrix n n ℂ) (B : Matrix p n ℂ) :
    (mOrthoSubspaces M A B).2.2 = harmonicSubspace A B := by rfl

/-- Under `M.PosDef` and `B * M⁻¹ * A = 0`, the three subspaces of `mOrthoSubspaces M A B`
are pairwise `M`-orthogonal and span `EuclideanSpace ℂ n`. -/
theorem mOrthoSubspaces_ortho_and_sup_eq_top {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {M : Matrix n n ℂ} (hM : M.PosDef)
    {A : Matrix n n ℂ} {B : Matrix p n ℂ} (hBM : B * M⁻¹ * A = 0) :
    IsMOrtho M (mOrthoSubspaces M A B).1 (mOrthoSubspaces M A B).2.1 ∧
      IsMOrtho M (mOrthoSubspaces M A B).1 (mOrthoSubspaces M A B).2.2 ∧
      IsMOrtho M (mOrthoSubspaces M A B).2.1 (mOrthoSubspaces M A B).2.2 ∧
      ((mOrthoSubspaces M A B).1 ⊔ (mOrthoSubspaces M A B).2.1) ⊔
        (mOrthoSubspaces M A B).2.2 = ⊤ := by
  have hMinv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)
  have hMA : M * (M⁻¹ * A) = A := by rw [← Matrix.mul_assoc, hMinv, Matrix.one_mul]
  have hMB : M * (M⁻¹ * Bᴴ) = Bᴴ := by rw [← Matrix.mul_assoc, hMinv, Matrix.one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isMOrtho_iff, mOrthoSubspaces_fst, mOrthoSubspaces_snd_fst]
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_eq_comp, hMA,
      toEuclideanLin_mul_eq_comp, LinearMap.comp_apply,
      ← hM.inv.isHermitian.eq, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, ← toEuclideanLin_mul_eq_comp,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      ← LinearMap.comp_apply, ← toEuclideanLin_mul_eq_comp, ← Matrix.mul_assoc, hBM,
      map_zero, LinearMap.zero_apply, inner_zero_left]
  · rw [isMOrtho_iff, mOrthoSubspaces_fst, mOrthoSubspaces_snd_snd]
    rintro _ ⟨u, rfl⟩ h hh; rw [mem_harmonicSubspace_iff] at hh
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_eq_comp, hMA,
      ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hh.1, inner_zero_right]
  · rw [isMOrtho_iff, mOrthoSubspaces_snd_fst, mOrthoSubspaces_snd_snd]
    rintro _ ⟨v, rfl⟩ h hh; rw [mem_harmonicSubspace_iff] at hh
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_eq_comp, hMB,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      hh.2, inner_zero_right]
  · rw [mOrthoSubspaces_fst, mOrthoSubspaces_snd_fst, mOrthoSubspaces_snd_snd]
    set W := (LinearMap.range (M⁻¹ * A).toEuclideanLin ⊔
      LinearMap.range (M⁻¹ * Bᴴ).toEuclideanLin) ⊔ harmonicSubspace A B
    have hW_orth_bot : Wᗮ = ⊥ := by
      rw [eq_bot_iff]; intro z hz; rw [Submodule.mem_orthogonal] at hz
      have hy_mem : M⁻¹.toEuclideanLin z ∈ harmonicSubspace A B := by
        rw [mem_harmonicSubspace_iff]; refine ⟨?_, ?_⟩
        · apply ext_inner_left ℂ; intro u
          rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
            ← hM.inv.isHermitian.eq, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, ← toEuclideanLin_mul_eq_comp,
            inner_zero_right]
          exact hz _ (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨u, rfl⟩))
        · apply ext_inner_left ℂ; intro v
          rw [inner_zero_right, ← LinearMap.adjoint_inner_left,
            ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := B),
            ← hM.inv.isHermitian.eq,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := M⁻¹),
            LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
            ← toEuclideanLin_mul_eq_comp]
          exact hz _ (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨v, rfl⟩))
      have hz_inner : ⟪z, M⁻¹.toEuclideanLin z⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp (hz _ (Submodule.mem_sup_right hy_mem))
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hz_inner
      have hz_quad : star z.ofLp ⬝ᵥ (M⁻¹ *ᵥ z.ofLp) = 0 := by
        simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp] using hz_inner
      rw [Submodule.mem_bot]; by_contra hzne
      have hzne' : z.ofLp ≠ 0 := fun h ↦ hzne (WithLp.ofLp_injective 2 (by simpa using h))
      exact (hM.inv.dotProduct_mulVec_pos hzne').ne' hz_quad
    have h := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := W)
    rwa [hW_orth_bot, sup_bot_eq] at h

/-- Inverse square root `M^{-1/2}` via continuous functional calculus `cfc (t ↦ (√t)⁻¹) M`. -/
def posDefInvSqrt {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) M

theorem posDefInvSqrt_def {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    posDefInvSqrt M = cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) M := by rfl

@[simp, grind =]
theorem posDefInvSqrt_apply {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (i j : n) :
    posDefInvSqrt M i j = cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) M i j := by rfl

/-- Properties of `S = posDefInvSqrt M` for `M.PosDef`: `S` is positive definite,
`S * S = M⁻¹`, and `S * M * S = 1`. -/
theorem posDefInvSqrt_spec {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.PosDef) :
    (posDefInvSqrt M).PosDef ∧
      posDefInvSqrt M * posDefInvSqrt M = M⁻¹ ∧
      posDefInvSqrt M * M * posDefInvSqrt M = 1 := by
  let f : ℝ → ℝ := fun t ↦ (Real.sqrt t)⁻¹
  have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ M) :=
    fun g ↦ M.finite_real_spectrum.continuousOn g
  have hspec_pos : ∀ t ∈ spectrum ℝ M, 0 < t := fun t ht ↦ by
    rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i, rfl⟩ := ht; exact hM.eigenvalues_pos i
  have hS_herm : (posDefInvSqrt M).IsHermitian := by
    rw [posDefInvSqrt_def, Matrix.isHermitian_iff_isSelfAdjoint]; exact cfc_predicate f M
  have hS_sq : posDefInvSqrt M * posDefInvSqrt M = M⁻¹ := by
    rw [posDefInvSqrt_def, ← cfc_mul f f M (hcont f) (hcont f)]
    have hcongr : cfc (fun t ↦ f t * f t) M = cfc (fun t : ℝ ↦ t⁻¹) M :=
      cfc_congr fun t ht ↦ by
        dsimp only [f]; rw [← mul_inv, Real.mul_self_sqrt (hspec_pos t ht).le]
    rw [hcongr]
    let u : (Matrix n n ℂ)ˣ := hM.isUnit.unit
    have hu : (u : Matrix n n ℂ) = M := hM.isUnit.unit_spec
    have hinv_eq : ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = M⁻¹ :=
      (Matrix.inv_eq_right_inv (hu ▸ u.mul_inv)).symm
    have hcfc := cfc_inv_id (R := ℝ) u (hu.symm ▸ hM.isHermitian.isSelfAdjoint)
    rwa [hu, hinv_eq] at hcfc
  have hSMS : posDefInvSqrt M * M * posDefInvSqrt M = 1 := by
    rw [posDefInvSqrt_def, hM.isHermitian.cfc_mul f,
      ← cfc_mul (fun t ↦ f t * t) f M (hcont _) (hcont _)]
    have hcongr : cfc (fun t ↦ f t * t * f t) M = cfc (1 : ℝ → ℝ) M :=
      cfc_congr fun t ht ↦ by
        have ht0 := (hspec_pos t ht).ne'
        have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (hspec_pos t ht).le
        dsimp only [f, Pi.one_apply]
        calc (Real.sqrt t)⁻¹ * t * (Real.sqrt t)⁻¹
            = (Real.sqrt t * Real.sqrt t)⁻¹ * t := by ring
          _ = t⁻¹ * t := by rw [hsq]
          _ = 1 := inv_mul_cancel₀ ht0
    rw [hcongr, cfc_one ℝ M hM.isHermitian.isSelfAdjoint]
  have hS_posDef : (posDefInvSqrt M).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hS_herm fun x hx ↦ ?_
    let ux : EuclideanSpace ℂ n := WithLp.toLp 2 x
    have hux : ux ≠ 0 := fun h ↦ hx (by simpa [ux] using congrArg WithLp.ofLp h)
    let c : n → ℂ := fun i ↦ hM.isHermitian.eigenvectorBasis.repr ux i
    let b : n → EuclideanSpace ℂ n := fun i ↦ hM.isHermitian.eigenvectorBasis i
    have hsum_ux : ux = ∑ i : n, c i • b i := (hM.isHermitian.eigenvectorBasis.sum_repr ux).symm
    have hS_apply : (posDefInvSqrt M).toEuclideanLin ux =
        ∑ i : n, (c i * (f (hM.isHermitian.eigenvalues i) : ℂ)) • b i := by
      conv_lhs => rw [hsum_ux]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.map_smul, posDefInvSqrt_def,
        hM.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul f
          (hM.isHermitian.toEuclideanLin_eigenvectorBasis i), smul_smul]; rfl
    have hval : star x ⬝ᵥ (posDefInvSqrt M *ᵥ x) =
        ((∑ i : n, f (hM.isHermitian.eigenvalues i) * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
      calc star x ⬝ᵥ (posDefInvSqrt M *ᵥ x)
          = ⟪ux, (posDefInvSqrt M).toEuclideanLin ux⟫_ℂ := by
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
        _ = ⟪∑ i : n, c i • b i,
              ∑ i : n, (c i * (f (hM.isHermitian.eigenvalues i) : ℂ)) • b i⟫_ℂ := by
              rw [← hsum_ux, hS_apply]
        _ = ∑ i : n, (starRingEnd ℂ) (c i) *
              (c i * (f (hM.isHermitian.eigenvalues i) : ℂ)) :=
              hM.isHermitian.eigenvectorBasis.orthonormal.inner_sum c _ Finset.univ
        _ = ((∑ i : n, f (hM.isHermitian.eigenvalues i) * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← mul_assoc, Complex.conj_mul', mul_comm, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hval, Complex.lt_def, Complex.zero_re, Complex.zero_im, Complex.ofReal_re,
      Complex.ofReal_im]
    refine ⟨?_, rfl⟩
    have hex_ne : ∃ i : n, c i ≠ 0 := by
      by_contra! hall; apply hux; rw [hsum_ux]; simp [hall]
    obtain ⟨i₀, hi₀⟩ := hex_ne
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have : 0 < f (hM.isHermitian.eigenvalues i) :=
        inv_pos.mpr (Real.sqrt_pos.mpr (hM.eigenvalues_pos i))
      positivity
    · have : 0 < f (hM.isHermitian.eigenvalues i₀) :=
        inv_pos.mpr (Real.sqrt_pos.mpr (hM.eigenvalues_pos i₀))
      have : 0 < ‖c i₀‖ := norm_pos_iff.mpr hi₀
      positivity
  exact ⟨hS_posDef, hS_sq, hSMS⟩

/-- Under `M.PosDef` and `B * M⁻¹ * A = 0`, the transformed operators `S * A` and `B * S`
(with `S = posDefInvSqrt M`) satisfy `(B * S) * (S * A) = 0`. -/
theorem fem_transformed_compatibility {n p : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosDef) {A : Matrix n n ℂ} {B : Matrix p n ℂ}
    (hBM : B * M⁻¹ * A = 0) :
    (B * posDefInvSqrt M) * (posDefInvSqrt M * A) = 0 := by
  have hSq := (posDefInvSqrt_spec hM).2.1
  calc (B * posDefInvSqrt M) * (posDefInvSqrt M * A)
      = B * (posDefInvSqrt M * posDefInvSqrt M) * A := by simp only [Matrix.mul_assoc]
    _ = B * M⁻¹ * A := by rw [hSq]
    _ = 0 := hBM

/-- Spectral equivalence between the generalized FEM eigenproblem
`(kcmOperator A B M₀ γ) *ᵥ x = lam • (M *ᵥ x)` and the standard Hermitian eigenproblem
`(kcmOperator (S * A) (B * S) M₀ γ) *ᵥ y = lam • y` under `y = S⁻¹ *ᵥ x` (`S = posDefInvSqrt M`),
preserving the divergence-free condition `B *ᵥ x = 0 ↔ (B * S) *ᵥ y = 0`. -/
theorem fem_generalized_eigenpair_iff_kcmOperator {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] {M : Matrix n n ℂ} (hM : M.PosDef)
    (A : Matrix n n ℂ) (B : Matrix p n ℂ) (M₀ : Matrix n n ℂ) (γ lam : ℝ) (x : n → ℂ) :
    let S := posDefInvSqrt M
    ((kcmOperator A B M₀ γ) *ᵥ x = (lam : ℂ) • (M *ᵥ x) ↔
      (kcmOperator (S * A) (B * S) M₀ γ) *ᵥ (S⁻¹ *ᵥ x) = (lam : ℂ) • (S⁻¹ *ᵥ x)) ∧
    (B *ᵥ x = 0 ↔ (B * S) *ᵥ (S⁻¹ *ᵥ x) = 0) := by
  intro S
  obtain ⟨hS_pd, _, hSMS⟩ := posDefInvSqrt_spec hM
  have hS_unit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_pd.isUnit
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_unit
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_unit
  have hS_herm : Sᴴ = S := hS_pd.isHermitian.eq
  have hKeq : kcmOperator (S * A) (B * S) M₀ γ = S * kcmOperator A B M₀ γ * S := by
    simp only [kcmOperator_def, Matrix.conjTranspose_mul, hS_herm, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hSM_eq : S * M = S⁻¹ := (Matrix.inv_eq_left_inv hSMS).symm
  have hSM_x : S *ᵥ (M *ᵥ x) = S⁻¹ *ᵥ x := by rw [Matrix.mulVec_mulVec, hSM_eq]
  have hK_x : (kcmOperator (S * A) (B * S) M₀ γ) *ᵥ (S⁻¹ *ᵥ x) =
      S *ᵥ ((kcmOperator A B M₀ γ) *ᵥ x) := by
    rw [hKeq, Matrix.mulVec_mulVec, Matrix.mul_assoc, hSSinv, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
  constructor
  · rw [hK_x, ← hSM_x, ← Matrix.mulVec_smul S (lam : ℂ) (M *ᵥ x)]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by
      have h' := congrArg (S⁻¹ *ᵥ ·) h
      rwa [Matrix.mulVec_mulVec, hSinvS, Matrix.one_mulVec,
        Matrix.mulVec_mulVec, hSinvS, Matrix.one_mulVec] at h'⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hSSinv, Matrix.mul_one]

/-- Counterexample disproving the FEM decomposition without `M⁻¹`: there exist `2 × 2`
positive definite `M`, `A`, `B` satisfying `B * M⁻¹ * A = 0` such that `im A` and `im Bᴴ` are not
`M`-orthogonal. -/
theorem erratum_fem_missing_Minv_disproof :
    ∃ (M A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 1) (Fin 2) ℂ),
      M.PosDef ∧ B * M⁻¹ * A = 0 ∧
      ¬IsMOrtho M (LinearMap.range A.toEuclideanLin) (LinearMap.range Bᴴ.toEuclideanLin) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 1], ![1, 1]]
  let Minv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -1], ![-1, 2]]
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![1, 0]]
  let B : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, 0]]
  have hMM : M * Minv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hMinv_eq : M⁻¹ = Minv := Matrix.inv_eq_right_inv hMM
  have hM_pd : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [M]
    · have hquad : star x ⬝ᵥ (M *ᵥ x) =
          ((‖x 0‖ ^ 2 + ‖x 0 + x 1‖ ^ 2 : ℝ) : ℂ) := by
        simp only [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Pi.star_apply, RCLike.star_def, Complex.ofReal_add, Complex.ofReal_pow,
          ← Complex.conj_mul', map_add]
        ring
      rw [hquad, Complex.lt_def, Complex.zero_re, Complex.zero_im, Complex.ofReal_re,
        Complex.ofReal_im]
      refine ⟨?_, rfl⟩
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i <;> assumption)
        have : 0 < ‖x 0 + x 1‖ := by rw [hx0, zero_add]; exact norm_pos_iff.mpr hx1
        positivity
      · have : 0 < ‖x 0‖ := norm_pos_iff.mpr hx0; positivity
  have hBM : B * M⁻¹ * A = 0 := by
    rw [hMinv_eq]; ext i j; fin_cases i; fin_cases j <;>
      simp [B, Minv, A, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨M, A, B, hM_pd, hBM, ?_⟩
  rw [isMOrtho_iff]; push Not
  refine ⟨A.toEuclideanLin (WithLp.toLp 2 ![1, 0]), ⟨WithLp.toLp 2 ![1, 0], rfl⟩,
    Bᴴ.toEuclideanLin (WithLp.toLp 2 ![1]), ⟨WithLp.toLp 2 ![1], rfl⟩, ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hval : (Bᴴ.toEuclideanLin (WithLp.toLp 2 ![1])).ofLp ⬝ᵥ
      star (M.toEuclideanLin (A.toEuclideanLin (WithLp.toLp 2 ![1, 0]))).ofLp = 3 := by
    simp only [M, A, B, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, WithLp.ofLp_toLp,
      Pi.star_apply, RCLike.star_def, map_add, map_mul, map_one, map_zero, map_ofNat]
    norm_num
  rw [hval]; norm_num

/-- Counterexample confirming the missing eigenvalue factor `ω²` in the unnumbered FEM equation
`(A M₀ Aᴴ + γ Bᴴ B) x = M x`: at `ω = 2` with `A ≠ 0` and `B ≠ 0`, a nonzero solution of
`(A M₀ Aᴴ) x = ω² M x` with `B x = 0` does not satisfy `(A M₀ Aᴴ + γ Bᴴ B) x = M x` for any
`γ`. -/
theorem erratum_fem_missing_omega_sq :
    ∃ (M A M₀ : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 1) (Fin 2) ℂ)
      (x : Fin 2 → ℂ) (ω : ℝ),
      M.PosDef ∧ M₀.PosDef ∧ A ≠ 0 ∧ B ≠ 0 ∧ B * M⁻¹ * A = 0 ∧ x ≠ 0 ∧ ω = 2 ∧
      (A * M₀ * Aᴴ) *ᵥ x = ((ω ^ 2 : ℝ) : ℂ) • (M *ᵥ x) ∧ B *ᵥ x = 0 ∧
      ∀ γ : ℝ, (kcmOperator A B M₀ γ) *ᵥ x ≠ M *ᵥ x := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := 1
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 0]
  let M₀ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let B : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![0, 1]]
  let x : Fin 2 → ℂ := ![1, 0]
  have hA0 : A ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [A] at h00
  have hB0 : B ≠ 0 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [B] at h01
  have hBM : B * M⁻¹ * A = 0 := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [M, A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hx0 : x ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp [x] at h0
  have hAx : (A * M₀ * Aᴴ) *ᵥ x = (((2 : ℝ) ^ 2 : ℝ) : ℂ) • (M *ᵥ x) := by
    ext i; fin_cases i <;>
      simp [M, A, M₀, x, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hBx : B *ᵥ x = 0 := by
    ext i; fin_cases i
    simp [B, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨M, A, M₀, B, x, 2, Matrix.PosDef.one, Matrix.PosDef.one, hA0, hB0, hBM, hx0, rfl,
    hAx, hBx, fun γ h ↦ ?_⟩
  have h0 := congrFun h 0
  simp [M, A, M₀, B, x, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] at h0
  norm_num at h0

end Section33

section Section44And45

/-- Divergence-free property for nonzero curl eigenpairs: if `B * A = 0` and
`(A * M₀ * Aᴴ) *ᵥ v = μ • v` with `μ ≠ 0`, then `B *ᵥ v = 0`. -/
theorem div_eq_zero_of_curl_eigenpair_ne_zero {n p : Type*} [Fintype n]
    {A : Matrix n n ℂ} {B : Matrix p n ℂ} {M₀ : Matrix n n ℂ}
    (hBA : B * A = 0) {v : n → ℂ} {μ : ℂ} (hμ : μ ≠ 0)
    (heig : (A * M₀ * Aᴴ) *ᵥ v = μ • v) : B *ᵥ v = 0 := by
  have hv : v = A *ᵥ (μ⁻¹ • (M₀ *ᵥ (Aᴴ *ᵥ v))) := by
    calc v = μ⁻¹ • (μ • v) := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = μ⁻¹ • ((A * M₀ * Aᴴ) *ᵥ v) := by rw [heig]
      _ = A *ᵥ (μ⁻¹ • (M₀ *ᵥ (Aᴴ *ᵥ v))) := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hv, Matrix.mulVec_mulVec, hBA, Matrix.zero_mulVec]

/-- Counterexample showing the divergence-free property fails for zero-eigenvalue eigenvectors:
there exist `A ≠ 0`, `B ≠ 0`, `M₀` (`M₀.PosDef`, `B * A = 0`) and `v ≠ 0` with
`(A * M₀ * Aᴴ) *ᵥ v = 0 • v` yet `B *ᵥ v ≠ 0`. -/
theorem erratum_prop44_zero_eig_disproof :
    ∃ (A M₀ : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 1) (Fin 2) ℂ) (v : Fin 2 → ℂ),
      M₀.PosDef ∧ A ≠ 0 ∧ B ≠ 0 ∧ B * A = 0 ∧ v ≠ 0 ∧
      (A * M₀ * Aᴴ) *ᵥ v = (0 : ℂ) • v ∧ B *ᵥ v ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
  let M₀ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let B : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, 0]]
  let v : Fin 2 → ℂ := ![1, 0]
  have hA0 : A ≠ 0 := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1
    simp [A] at h11
  have hB0 : B ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [B] at h00
  have hBA : B * A = 0 := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hv0 : v ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp [v] at h0
  have hAv : (A * M₀ * Aᴴ) *ᵥ v = (0 : ℂ) • v := by
    ext i; fin_cases i <;>
      simp [A, M₀, v, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨A, M₀, B, v, Matrix.PosDef.one, hA0, hB0, hBA, hv0, hAv, fun h ↦ ?_⟩
  have h0 := congrFun h 0
  simp [B, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0

/-- Recomputed Rayleigh quotient `Re ⟪(A * M₀ * Aᴴ) x, x⟫ / ‖x‖²` for the adaptive
recomputing criterion. -/
def rayleighRecompute {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (M₀ : Matrix n n ℂ) (x : EuclideanSpace ℂ n) : ℝ :=
  RCLike.re ⟪(A * M₀ * Aᴴ).toEuclideanLin x, x⟫_ℂ / ‖x‖ ^ 2

theorem rayleighRecompute_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (M₀ : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    rayleighRecompute A M₀ x =
      RCLike.re ⟪(A * M₀ * Aᴴ).toEuclideanLin x, x⟫_ℂ / ‖x‖ ^ 2 := by rfl

@[simp, grind =]
theorem rayleighRecompute_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (M₀ : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    rayleighRecompute A M₀ x =
      RCLike.re ⟪(A * M₀ * Aᴴ).toEuclideanLin x, x⟫_ℂ / ‖x‖ ^ 2 := by rfl

/-- Recomputation check: for a nonzero eigenpair `(lam, x)` of `kcmOperator A B M₀ γ` (`γ > 0`),
`rayleighRecompute A M₀ x = lam` holds if and only if `B *ᵥ x.ofLp = 0`. -/
theorem rayleighRecompute_eq_eig_iff_div_zero {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] {A : Matrix n n ℂ} {B : Matrix p n ℂ} {M₀ : Matrix n n ℂ}
    {γ lam : ℝ} (hγ : 0 < γ) {x : EuclideanSpace ℂ n} (hx : x ≠ 0)
    (heig : (kcmOperator A B M₀ γ).toEuclideanLin x = (lam : ℂ) • x) :
    rayleighRecompute A M₀ x = lam ↔ B *ᵥ x.ofLp = 0 := by
  classical
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hinner : RCLike.re ⟪(kcmOperator A B M₀ γ).toEuclideanLin x, x⟫_ℂ = lam * ‖x‖ ^ 2 := by
    rw [heig, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]; norm_cast
  have hsplit : RCLike.re ⟪(kcmOperator A B M₀ γ).toEuclideanLin x, x⟫_ℂ =
      RCLike.re ⟪(A * M₀ * Aᴴ).toEuclideanLin x, x⟫_ℂ + γ * ‖B.toEuclideanLin x‖ ^ 2 := by
    rw [kcmOperator_toEuclideanLin, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_left, inner_smul_left, map_add, Complex.conj_ofReal]
    congr 1
    rw [toEuclideanLin_mul_eq_comp, LinearMap.comp_apply,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]; norm_cast
  rw [rayleighRecompute_def, div_eq_iff hnorm_pos.ne']
  have hdiff : RCLike.re ⟪(A * M₀ * Aᴴ).toEuclideanLin x, x⟫_ℂ = lam * ‖x‖ ^ 2 ↔
      γ * ‖B.toEuclideanLin x‖ ^ 2 = 0 := by constructor <;> intro h <;> linarith
  rw [hdiff, mul_eq_zero, or_iff_right hγ.ne', sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp h,
    fun h ↦ WithLp.ofLp_injective 2 (by simpa [Matrix.toLpLin_apply] using h)⟩

/-- Full adaptive recomputation check: for a nonzero eigenpair `(lam, x)` of
`kcmOperator A B M₀ γ` (`γ > 0`), `rayleighRecompute A M₀ x = lam` holds if and only if
`x` is a divergence-free eigenpair of `A * M₀ * Aᴴ` with eigenvalue `lam`. -/
theorem algKcm_check_iff {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℂ} {B : Matrix p n ℂ} {M₀ : Matrix n n ℂ}
    {γ lam : ℝ} (hγ : 0 < γ) {x : EuclideanSpace ℂ n} (hx : x ≠ 0)
    (heig : (kcmOperator A B M₀ γ).toEuclideanLin x = (lam : ℂ) • x) :
    (rayleighRecompute A M₀ x = lam ↔ B *ᵥ x.ofLp = 0) ∧
      (rayleighRecompute A M₀ x = lam ↔
        (A * M₀ * Aᴴ).toEuclideanLin x = (lam : ℂ) • x ∧ B *ᵥ x.ofLp = 0) := by
  classical
  have h1 := rayleighRecompute_eq_eig_iff_div_zero hγ hx heig
  refine ⟨h1, ⟨fun h ↦ ?_, fun h ↦ h1.mpr h.2⟩⟩
  have hBx : B *ᵥ x.ofLp = 0 := h1.mp h
  have hBBx : (Bᴴ * B).toEuclideanLin x = 0 := by
    rw [toEuclideanLin_mul_eq_comp, LinearMap.comp_apply,
      show B.toEuclideanLin x = 0 from
        WithLp.ofLp_injective 2 (by simpa [Matrix.toLpLin_apply] using hBx), map_zero]
  rw [kcmOperator_toEuclideanLin, LinearMap.add_apply, LinearMap.smul_apply, hBBx,
    smul_zero, add_zero] at heig
  exact ⟨heig, hBx⟩

/-- Finite termination of penalty doubling: for any `γ₀ > 0`, `M₀.PosDef`, `B * A = 0`, and
`m ≤ rank (A * M₀ * Aᴴ)`, there exists `k : ℕ` such that at `γ = 2 ^ k * γ₀`, the first `m`
nonzero ascending eigenvalues of `kcmOperator A B M₀ γ` equal those of `A * M₀ * Aᴴ`, and every
nonzero eigenvector `x` of any such eigenvalue satisfies `B *ᵥ x.ofLp = 0`,
`(A * M₀ * Aᴴ).toEuclideanLin x = lam • x`, and `rayleighRecompute A M₀ x = lam`. -/
theorem algKcm_doubling_terminates {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] {A : Matrix n n ℂ} {B : Matrix p n ℂ} {M₀ : Matrix n n ℂ}
    (hM₀ : M₀.PosDef) (hBA : B * A = 0) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {m : ℕ} (hm : m ≤ (A * M₀ * Aᴴ).rank) :
    let hA := isHermitian_mul_mul_conjTranspose A hM₀.isHermitian
    let dimH := Module.finrank ℂ (harmonicSubspace A B)
    ∃ k : ℕ,
      let γ := (2 : ℝ) ^ k * γ₀
      let hT := isHermitian_kcmOperator A B hM₀.isHermitian γ
      ∀ (i : ℕ) (_ : i < m) (hidx : dimH + i < Fintype.card n),
        let lam := hT.eigenvaluesInc ⟨dimH + i, hidx⟩
        lam = posEigenvalue (A * M₀ * Aᴴ) hA (i + 1) ∧
        ∀ x : EuclideanSpace ℂ n, x ≠ 0 →
          (kcmOperator A B M₀ γ).toEuclideanLin x = (lam : ℂ) • x →
          B *ᵥ x.ofLp = 0 ∧
            (A * M₀ * Aᴴ).toEuclideanLin x = (lam : ℂ) • x ∧
            rayleighRecompute A M₀ x = lam := by
  classical
  intro hA dimH
  let hB : (Bᴴ * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  have hchoose : ∃ k : ℕ, ∀ (_ : 1 ≤ m) (_ : 1 ≤ (Bᴴ * B).rank),
      posEigenvalue (A * M₀ * Aᴴ) hA m <
        ((2 : ℝ) ^ k * γ₀) * posEigenvalue (Bᴴ * B) hB 1 := by
    by_cases hcond : 1 ≤ m ∧ 1 ≤ (Bᴴ * B).rank
    · obtain ⟨_, μB, _, _, _, _, hμB_pos, _, hμB_eq, _⟩ :=
        posSemidef_spectral_block (Matrix.posSemidef_conjTranspose_mul_self B)
      have hlamB1_pos : 0 < posEigenvalue (Bᴴ * B) hB 1 := by
        rw [← hμB_eq ⟨0, hcond.2⟩]; exact hμB_pos ⟨0, hcond.2⟩
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt
        (posEigenvalue (A * M₀ * Aᴴ) hA m / (γ₀ * posEigenvalue (Bᴴ * B) hB 1))
        (by norm_num : (1 : ℝ) < 2)
      refine ⟨k, fun _ _ ↦ ?_⟩
      have hmul := (div_lt_iff₀ (mul_pos hγ₀ hlamB1_pos)).mp hk
      linarith
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hcond⟩
  obtain ⟨k, hk_crit⟩ := hchoose
  refine ⟨k, fun i hi hidx ↦ ?_⟩
  let γ : ℝ := (2 : ℝ) ^ k * γ₀
  have hγ : 0 < γ := mul_pos (pow_pos (by norm_num) k) hγ₀
  let hT := isHermitian_kcmOperator A B hM₀.isHermitian γ
  have hlam_eq : hT.eigenvaluesInc ⟨dimH + i, hidx⟩ =
      posEigenvalue (A * M₀ * Aᴴ) hA (i + 1) :=
    kcmOperator_spuriousFree_of_gt hM₀ hBA hγ hm hk_crit i hi
  refine ⟨hlam_eq, fun x hx heig ↦ ?_⟩
  obtain ⟨w, μA, μB, σ, _, hμA_mono, hμA_pos, hμA_eq, _, hμB_mono, _, hμB_eq, _,
      _, hwR_mem, heigH, heigR, _⟩ := kcm_sorted_eigenbasis hM₀ hBA hγ
  have hT_symm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hT
  have hlam_pos : 0 < hT.eigenvaluesInc ⟨dimH + i, hidx⟩ := by
    rw [hlam_eq, ← hμA_eq ⟨i, by omega⟩]; exact hμA_pos ⟨i, by omega⟩
  have hlam_le_m : hT.eigenvaluesInc ⟨dimH + i, hidx⟩ ≤
      posEigenvalue (A * M₀ * Aᴴ) hA m := by
    rw [hlam_eq, ← hμA_eq ⟨i, by omega⟩,
      show posEigenvalue (A * M₀ * Aᴴ) hA m = μA ⟨m - 1, by omega⟩ by
        rw [hμA_eq ⟨m - 1, by omega⟩]; congr 1; dsimp only; omega]
    exact hμA_mono (show i ≤ m - 1 by omega)
  have hcoord_zero : ∀ idx, ∀ μ : ℝ, μ ≠ hT.eigenvaluesInc ⟨dimH + i, hidx⟩ →
      (kcmOperator A B M₀ γ).toEuclideanLin (w idx) = (μ : ℂ) • w idx →
      ⟪w idx, x⟫_ℂ = 0 := fun idx μ hne hw_eig ↦ by
    have h1 : ⟪(kcmOperator A B M₀ γ).toEuclideanLin (w idx), x⟫_ℂ =
        (μ : ℂ) * ⟪w idx, x⟫_ℂ := by
      rw [hw_eig, inner_smul_left, Complex.conj_ofReal]
    have h2 : ⟪(kcmOperator A B M₀ γ).toEuclideanLin (w idx), x⟫_ℂ =
        (hT.eigenvaluesInc ⟨dimH + i, hidx⟩ : ℂ) * ⟪w idx, x⟫_ℂ := by
      rw [hT_symm, heig, inner_smul_right]
    have hdiff : ((μ - hT.eigenvaluesInc ⟨dimH + i, hidx⟩ : ℝ) : ℂ) * ⟪w idx, x⟫_ℂ = 0 := by
      rw [Complex.ofReal_sub, sub_mul]; linear_combination h1.symm.trans h2
    exact (mul_eq_zero.mp hdiff).resolve_left
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
  have hx_in_imA : x ∈ LinearMap.range A.toEuclideanLin := by
    rw [← w.sum_repr' x]
    refine Submodule.sum_mem _ fun idx _ ↦ ?_
    rcases idx with c | r
    · rw [hcoord_zero _ 0 hlam_pos.ne (heigH c), zero_smul]; exact Submodule.zero_mem _
    · have hmem := hwR_mem r
      have hr_eig := heigR r
      cases h : finSumFinEquiv.symm (σ r) with
      | inl a => rw [h] at hmem; exact Submodule.smul_mem _ _ hmem
      | inr b =>
        rw [h, Sum.elim_inr] at hr_eig
        have hlt : hT.eigenvaluesInc ⟨dimH + i, hidx⟩ < γ * μB b := by
          have hrB : 1 ≤ (Bᴴ * B).rank := by have := b.2; omega
          have hleB : posEigenvalue (Bᴴ * B) hB 1 ≤ μB b := by
            rw [← hμB_eq ⟨0, hrB⟩]; exact hμB_mono (Fin.le_def.mpr (Nat.zero_le b.1))
          exact (hlam_le_m.trans_lt (hk_crit (by omega) hrB)).trans_le
            (mul_le_mul_of_nonneg_left hleB hγ.le)
        rw [hcoord_zero _ (γ * μB b) hlt.ne' hr_eig, zero_smul]; exact Submodule.zero_mem _
  obtain ⟨u, hu⟩ := hx_in_imA
  have hBx : B *ᵥ x.ofLp = 0 := by
    have hux : x.ofLp = A *ᵥ u.ofLp := by
      simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hu.symm
    rw [hux, Matrix.mulVec_mulVec, hBA, Matrix.zero_mulVec]
  have hchk := algKcm_check_iff hγ hx heig
  have hray : rayleighRecompute A M₀ x = hT.eigenvaluesInc ⟨dimH + i, hidx⟩ := hchk.1.mpr hBx
  exact ⟨hBx, (hchk.2.mp hray).1, hray⟩

end Section44And45

end

end Papers.arxiv_2503_19379

end
