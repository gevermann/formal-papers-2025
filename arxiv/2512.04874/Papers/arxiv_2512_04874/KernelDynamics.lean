module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Shorting Dynamics and
   Structured Kernel Regularization", arXiv:2512.04874 (v1), https://arxiv.org/abs/2512.04874.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.KernelDominance

/-!
# Kernel Shorting Dynamics

Formalization of Section 2 of James Tian, *Shorting Dynamics and Structured Kernel
Regularization* (`arXiv:2512.04874v1`):

1. **Minimal feature factorization uniqueness
   (`existsUnique_linearIsometryEquiv_of_minimal_factorization`,
   `existsUnique_linearIsometryEquiv_canonicalFeatureMap`)**: any two minimal Hilbert-space
   feature realizations of the same positive semidefinite kernel are uniquely unitarily
   equivalent (`skernel.tex:238-260`).
2. **Operator shorting sequence (`shortingStep`, `shortingSeq`)**: recursive nonlinear update
   `R_{n+1} = R_n^{1/2} (1 - T_{n+1}) R_n^{1/2}` starting from `R_0 = 1` for effects
   `0 ≤ T_n ≤ 1`.
3. **Positivity, Loewner monotonicity, and telescoping residuals**:
   `0 ≤ R_{n+1} ≤ R_n ≤ 1`, per-step defect `R_n - R_{n+1} = R_n^{1/2} T_{n+1} R_n^{1/2}`,
   and finite sum `1 - R_N = ∑_{m=0}^{N-1} R_m^{1/2} T_{m+1} R_m^{1/2}`.
4. **Strong operator limit and residual series**: strong convergence `R_n → R_∞` to a positive
   operator `0 ≤ R_∞ ≤ 1` and strong series identity
   `1 - R_∞ = ∑_{m=0}^∞ R_m^{1/2} T_{m+1} R_m^{1/2}`.
5. **Induced operator-valued kernel flow**: positive semidefiniteness, Loewner monotonicity
   `K_{n+1} ⪯ K_n`, positive residual kernels `K^{(m)}`, strong convergence `K_n(s, t) → K_∞(s, t)`,
   and strong residual series for `K_0 - K_∞`.

## Main declarations

* `Papers.«arxiv-2512.04874».existsUnique_linearIsometryEquiv_of_minimal_factorization`,
  `Papers.«arxiv-2512.04874».existsUnique_linearIsometryEquiv_canonicalFeatureMap`.
* `Papers.«arxiv-2512.04874».shortingStep`, `Papers.«arxiv-2512.04874».shortingSeq`,
  `Papers.«arxiv-2512.04874».shortingSeq_nonneg`, `Papers.«arxiv-2512.04874».shortingSeq_succ_le`,
  `Papers.«arxiv-2512.04874».shortingSeq_antitone`, `Papers.«arxiv-2512.04874».shortingSeq_le_one`.
* `Papers.«arxiv-2512.04874».shortingResidualOp`,
  `Papers.«arxiv-2512.04874».shortingResidualOp_nonneg`,
  `Papers.«arxiv-2512.04874».shortingSeq_sub_succ`,
  `Papers.«arxiv-2512.04874».one_sub_shortingSeq_eq_sum`.
* `Papers.«arxiv-2512.04874».shortingLimit`, `Papers.«arxiv-2512.04874».shortingLimit_nonneg`,
  `Papers.«arxiv-2512.04874».tendsto_shortingSeq_apply`,
  `Papers.«arxiv-2512.04874».hasSum_shortingResidualOp_apply`,
  `Papers.«arxiv-2512.04874».tendsto_sum_shortingResidualOp_apply`,
  `Papers.«arxiv-2512.04874».tsum_shortingResidualOp_apply`.
* `Papers.«arxiv-2512.04874».shortingKernel`, `Papers.«arxiv-2512.04874».shortingResidualKernel`,
  `Papers.«arxiv-2512.04874».shortingLimitKernel`,
  `Papers.«arxiv-2512.04874».posSemidef_shortingKernel`,
  `Papers.«arxiv-2512.04874».shortingKernel_loewner_antitone`,
  `Papers.«arxiv-2512.04874».shortingKernel_diag_antitone`,
  `Papers.«arxiv-2512.04874».posSemidef_shortingResidualKernel`,
  `Papers.«arxiv-2512.04874».sub_shortingKernel_eq_sum`,
  `Papers.«arxiv-2512.04874».tendsto_shortingKernel_apply`,
  `Papers.«arxiv-2512.04874».hasSum_shortingResidualKernel_apply`,
  `Papers.«arxiv-2512.04874».tendsto_sum_shortingResidualKernel_apply`.

## Source correspondence

* `skernel.tex` (`arXiv:2512.04874v1`, `\label{sec:2}`):
  - Minimal feature factorization uniqueness (`skernel.tex:238-260`):
    `existsUnique_linearIsometryEquiv_of_minimal_factorization`,
    `existsUnique_linearIsometryEquiv_canonicalFeatureMap`.
  - Equation `\eqref{eq:b-0}` (`skernel.tex:267-281`): `shortingStep`, `shortingSeq`,
    `shortingKernel`, `shortingKernel_zero`.
  - Lemma 2.1 (`skernel.tex:286-292`): `shortingSeq_nonneg`, `shortingSeq_succ_le`,
    `shortingSeq_antitone`, `shortingSeq_le_one`.
  - Lemma 2.2 (`skernel.tex:310-319`, `\label{eq:b-1}`, `\label{eq:b-2}`):
    `shortingResidualOp`, `shortingResidualOp_nonneg`, `shortingSeq_sub_succ`,
    `one_sub_shortingSeq_eq_sum`.
  - Theorem 2.3 (`skernel.tex:331-339`, `\label{thm:b-3}`, `\label{eq:b-3}`):
    `shortingLimit`, `shortingLimit_nonneg`, `shortingLimit_le_shortingSeq`,
    `tendsto_shortingSeq_apply`, `hasSum_shortingResidualOp_apply`,
    `tendsto_sum_shortingResidualOp_apply`, `tsum_shortingResidualOp_apply`.
  - Theorem 2.4 (`skernel.tex:357-386`, `\label{thm:b-4}`): `shortingResidualKernel`,
    `shortingLimitKernel`, `posSemidef_shortingKernel`, `shortingKernel_loewner_antitone`,
    `shortingKernel_diag_antitone`, `posSemidef_shortingResidualKernel`,
    `sub_shortingKernel_eq_sum`, `tendsto_shortingKernel_apply`,
    `hasSum_shortingResidualKernel_apply`, `tendsto_sum_shortingResidualKernel_apply`.
-/

public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2512_04874

/-! ### 1. Uniqueness of minimal feature factorizations -/

section MinimalFactorization

variable {𝕜 S H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Uniqueness of minimal Hilbert-space feature factorizations up to a unique unitary
equivalence (`LinearIsometryEquiv`): if `V₁ : S → H →L[𝕜] ℋ₁` and `V₂ : S → H →L[𝕜] ℋ₂`
induce the same operator-valued kernel and each has dense finite-combination span, there
exists a unique `U : ℋ₁ ≃ₗᵢ[𝕜] ℋ₂` intertwining `V₁` and `V₂`. -/
theorem existsUnique_linearIsometryEquiv_of_minimal_factorization
    {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace 𝕜 ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace 𝕜 ℋ₂] [CompleteSpace ℋ₂]
    (V₁ : S → H →L[𝕜] ℋ₁) (V₂ : S → H →L[𝕜] ℋ₂)
    (hker : ∀ s t : S, (V₁ s).adjoint ∘L V₁ t = (V₂ s).adjoint ∘L V₂ t)
    (hdense₁ : DenseRange (Finsupp.lsum 𝕜 fun s : S ↦ (V₁ s).toLinearMap))
    (hdense₂ : DenseRange (Finsupp.lsum 𝕜 fun s : S ↦ (V₂ s).toLinearMap)) :
    ∃! U : ℋ₁ ≃ₗᵢ[𝕜] ℋ₂, ∀ s : S, (U : ℋ₁ →L[𝕜] ℋ₂) ∘L V₁ s = V₂ s := by
  let E₁ : (S →₀ H) →ₗ[𝕜] ℋ₁ := Finsupp.lsum 𝕜 fun s ↦ (V₁ s).toLinearMap
  let E₂ : (S →₀ H) →ₗ[𝕜] ℋ₂ := Finsupp.lsum 𝕜 fun s ↦ (V₂ s).toLinearMap
  have hE₁ (x : S →₀ H) : E₁ x = x.sum fun s h ↦ V₁ s h := rfl
  have hE₂ (x : S →₀ H) : E₂ x = x.sum fun s h ↦ V₂ s h := rfl
  have hinner (x y : S →₀ H) : ⟪E₁ x, E₁ y⟫_𝕜 = ⟪E₂ x, E₂ y⟫_𝕜 := by
    rw [hE₁, hE₁, hE₂, hE₂, Finsupp.sum_inner, Finsupp.sum_inner]
    refine Finsupp.sum_congr fun s₁ h₁ ↦ ?_
    rw [Finsupp.inner_sum, Finsupp.inner_sum]
    refine Finsupp.sum_congr fun s₂ h₂ ↦ ?_
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun L : H →L[𝕜] H ↦ ⟪x s₁, L (y s₂)⟫_𝕜) (hker s₁ s₂)
  have hnorm (x : S →₀ H) : ‖E₂ x‖ = ‖E₁ x‖ := by
    have hsq : (‖E₂ x‖ ^ 2 : 𝕜) = (‖E₁ x‖ ^ 2 : 𝕜) := by
      rw [← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K, hinner]
    have hsq' : ‖E₂ x‖ ^ 2 = ‖E₁ x‖ ^ 2 := by exact_mod_cast hsq
    nlinarith [norm_nonneg (E₁ x), norm_nonneg (E₂ x)]
  let U₀ : ℋ₁ →L[𝕜] ℋ₂ := E₂.extendOfNorm E₁
  let W₀ : ℋ₂ →L[𝕜] ℋ₁ := E₁.extendOfNorm E₂
  have hU₀_apply (x : S →₀ H) : U₀ (E₁ x) = E₂ x :=
    LinearMap.extendOfNorm_eq hdense₁ ⟨1, fun y ↦ by rw [one_mul, hnorm y]⟩ x
  have hW₀_apply (x : S →₀ H) : W₀ (E₂ x) = E₁ x :=
    LinearMap.extendOfNorm_eq hdense₂ ⟨1, fun y ↦ by rw [one_mul, hnorm y]⟩ x
  have hWU (u : ℋ₁) : W₀ (U₀ u) = u :=
    congrFun (hdense₁.equalizer (W₀.continuous.comp U₀.continuous) continuous_id
      (funext fun x ↦ by change W₀ (U₀ (E₁ x)) = E₁ x; rw [hU₀_apply, hW₀_apply])) u
  have hUW (v : ℋ₂) : U₀ (W₀ v) = v :=
    congrFun (hdense₂.equalizer (U₀.continuous.comp W₀.continuous) continuous_id
      (funext fun x ↦ by change U₀ (W₀ (E₂ x)) = E₂ x; rw [hW₀_apply, hU₀_apply])) v
  have hU₀_norm (u : ℋ₁) : ‖U₀ u‖ = ‖u‖ :=
    congrFun (hdense₁.equalizer (continuous_norm.comp U₀.continuous) continuous_norm
      (funext fun x ↦ by change ‖U₀ (E₁ x)‖ = ‖E₁ x‖; rw [hU₀_apply, hnorm])) u
  let U : ℋ₁ ≃ₗᵢ[𝕜] ℋ₂ :=
    { toLinearEquiv :=
        { toFun := U₀, invFun := W₀, map_add' := U₀.map_add, map_smul' := U₀.map_smul,
          left_inv := hWU, right_inv := hUW }
      norm_map' := hU₀_norm }
  have hU_intertwine (s : S) : (U : ℋ₁ →L[𝕜] ℋ₂) ∘L V₁ s = V₂ s := by
    ext h
    have h1 : E₁ (Finsupp.single s h) = V₁ s h := by simp [E₁]
    have h2 : E₂ (Finsupp.single s h) = V₂ s h := by simp [E₂]
    change U₀ (V₁ s h) = V₂ s h
    rw [← h1, hU₀_apply, h2]
  refine ⟨U, hU_intertwine, fun U' hU' ↦ LinearIsometryEquiv.ext fun u ↦ ?_⟩
  have hU'_E (x : S →₀ H) : U' (E₁ x) = U (E₁ x) := by
    change U' (x.sum fun s h ↦ V₁ s h) = U₀ (E₁ x)
    rw [map_finsuppSum, hU₀_apply]
    refine Finsupp.sum_congr fun s _ ↦ ?_
    exact congrArg (fun L : H →L[𝕜] ℋ₂ ↦ L (x s)) (hU' s)
  exact congrFun (hdense₁.equalizer U'.continuous U.continuous (funext hU'_E)) u

/-- Canonical uniqueness of minimal feature realizations: any minimal feature factorization
`(ℋ, V)` of a positive semidefinite kernel `K` is uniquely unitarily equivalent to the
canonical RKHS realization `(RKHS.OfKernel K, RKHS.canonicalFeatureMap K)`. -/
theorem existsUnique_linearIsometryEquiv_canonicalFeatureMap
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace 𝕜 ℋ] [CompleteSpace ℋ]
    (V : S → H →L[𝕜] ℋ)
    (hker : ∀ s t : S, (V s).adjoint ∘L V t = K s t)
    (hdense : DenseRange (Finsupp.lsum 𝕜 fun s : S ↦ (V s).toLinearMap)) :
    ∃! U : RKHS.OfKernel K ≃ₗᵢ[𝕜] ℋ,
      ∀ s : S, (U : RKHS.OfKernel K →L[𝕜] ℋ) ∘L RKHS.canonicalFeatureMap K s = V s :=
  existsUnique_linearIsometryEquiv_of_minimal_factorization
    (RKHS.canonicalFeatureMap K) V
    (fun s t ↦ (RKHS.canonicalFeatureMap_adjoint_comp K s t).trans (hker s t).symm)
    (RKHS.denseRange_finsuppLsum_canonicalFeatureMap K) hdense

end MinimalFactorization

/-! ### 2. Operator shorting sequence, monotonicity, residuals, and strong limit -/

section OperatorShorting

variable {𝕜 ℋ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup ℋ] [InnerProductSpace 𝕜 ℋ] [CompleteSpace ℋ]

omit [CompleteSpace ℋ] in
private lemma one_comp_self (f : ℋ →L[𝕜] ℋ) : (1 : ℋ →L[𝕜] ℋ) ∘L f = f := by
  ext x; simp

omit [CompleteSpace ℋ] in
private lemma comp_one_self (f : ℋ →L[𝕜] ℋ) : f ∘L (1 : ℋ →L[𝕜] ℋ) = f := by
  ext x; simp

omit [CompleteSpace ℋ] in
private lemma zero_le_one_op : (0 : ℋ →L[𝕜] ℋ) ≤ 1 :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one

/-- One nonlinear shorting update `R.posSqrt ∘L (1 - T) ∘L R.posSqrt`. -/
@[expose] def shortingStep (R T : ℋ →L[𝕜] ℋ) : ℋ →L[𝕜] ℋ :=
  R.posSqrt ∘L (1 - T) ∘L R.posSqrt

/-- Definitional unfolding of `shortingStep`. -/
theorem shortingStep_def (R T : ℋ →L[𝕜] ℋ) :
    shortingStep R T = R.posSqrt ∘L (1 - T) ∘L R.posSqrt := rfl

/-- Pointwise evaluation of `shortingStep`. -/
@[simp]
theorem shortingStep_apply (R T : ℋ →L[𝕜] ℋ) (x : ℋ) :
    shortingStep R T x = R.posSqrt ((1 - T) (R.posSqrt x)) := rfl

/-- If `T ≤ 1`, then `0 ≤ shortingStep R T`. -/
theorem shortingStep_nonneg (R : ℋ →L[𝕜] ℋ) {T : ℋ →L[𝕜] ℋ} (hT : T ≤ 1) :
    0 ≤ shortingStep R T := by
  rw [shortingStep_def, ContinuousLinearMap.nonneg_iff_isPositive]
  have h1 : (1 - T).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hT)
  have h2 := h1.adjoint_conj R.posSqrt
  rwa [ContinuousLinearMap.adjoint_posSqrt] at h2

/-- If `0 ≤ R` and `0 ≤ T`, then `shortingStep R T ≤ R`. -/
theorem shortingStep_le {R T : ℋ →L[𝕜] ℋ} (hR : 0 ≤ R) (hT : 0 ≤ T) :
    shortingStep R T ≤ R := by
  rw [shortingStep_def, ContinuousLinearMap.le_def]
  have hsub : R - R.posSqrt ∘L (1 - T) ∘L R.posSqrt = R.posSqrt ∘L T ∘L R.posSqrt := by
    calc R - R.posSqrt ∘L (1 - T) ∘L R.posSqrt
        = R.posSqrt ∘L R.posSqrt -
            (R.posSqrt ∘L (1 : ℋ →L[𝕜] ℋ) ∘L R.posSqrt - R.posSqrt ∘L T ∘L R.posSqrt) := by
          rw [ContinuousLinearMap.posSqrt_comp_posSqrt hR, ContinuousLinearMap.sub_comp,
            ContinuousLinearMap.comp_sub]
      _ = R.posSqrt ∘L R.posSqrt - (R.posSqrt ∘L R.posSqrt - R.posSqrt ∘L T ∘L R.posSqrt) := by
          rw [one_comp_self]
      _ = R.posSqrt ∘L T ∘L R.posSqrt := sub_sub_cancel _ _
  rw [hsub]
  have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).adjoint_conj R.posSqrt
  rwa [ContinuousLinearMap.adjoint_posSqrt] at h1

/-- Recursive operator sequence `R_0 = 1`, `R_{n+1} = R_n^{1/2} (1 - T_{n+1}) R_n^{1/2}`. -/
@[expose] def shortingSeq (T : ℕ → ℋ →L[𝕜] ℋ) : ℕ → ℋ →L[𝕜] ℋ
  | 0 => 1
  | n + 1 => shortingStep (shortingSeq T n) (T (n + 1))

/-- Base step `shortingSeq T 0 = 1`. -/
@[simp]
theorem shortingSeq_zero (T : ℕ → ℋ →L[𝕜] ℋ) : shortingSeq T 0 = 1 := rfl

/-- Recursive step `shortingSeq T (n + 1) = shortingStep (shortingSeq T n) (T (n + 1))`. -/
theorem shortingSeq_succ (T : ℕ → ℋ →L[𝕜] ℋ) (n : ℕ) :
    shortingSeq T (n + 1) = shortingStep (shortingSeq T n) (T (n + 1)) := rfl

/-- Pointwise evaluation of `shortingSeq T (n + 1)`. -/
@[simp]
theorem shortingSeq_succ_apply (T : ℕ → ℋ →L[𝕜] ℋ) (n : ℕ) (x : ℋ) :
    shortingSeq T (n + 1) x =
      (shortingSeq T n).posSqrt ((1 - T (n + 1)) ((shortingSeq T n).posSqrt x)) := rfl

/-- Every iterate `R_n = shortingSeq T n` is a positive operator when `0 ≤ T_n ≤ 1` for `n ≥ 1`. -/
theorem shortingSeq_nonneg (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) :
    ∀ n : ℕ, 0 ≤ shortingSeq T n
  | 0 => zero_le_one_op
  | n + 1 => shortingStep_nonneg (shortingSeq T n) (hT (n + 1) (Nat.succ_pos n)).2

/-- Stepwise Loewner monotonicity `R_{n+1} ≤ R_n` for `0 ≤ T_n ≤ 1`. -/
theorem shortingSeq_succ_le (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (n : ℕ) :
    shortingSeq T (n + 1) ≤ shortingSeq T n :=
  shortingStep_le (shortingSeq_nonneg T hT n) (hT (n + 1) (Nat.succ_pos n)).1

/-- The operator sequence `shortingSeq T` is antitone in the Loewner order. -/
theorem shortingSeq_antitone (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) :
    Antitone (shortingSeq T) :=
  antitone_nat_of_succ_le (shortingSeq_succ_le T hT)

/-- Every iterate satisfies `shortingSeq T n ≤ 1`. -/
theorem shortingSeq_le_one (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (n : ℕ) :
    shortingSeq T n ≤ 1 := by
  simpa using shortingSeq_antitone T hT (Nat.zero_le n)

/-- Every iterate `R_n` is self-adjoint. -/
theorem isSelfAdjoint_shortingSeq (T : ℕ → ℋ →L[𝕜] ℋ)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (n : ℕ) :
    IsSelfAdjoint (shortingSeq T n) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (shortingSeq_nonneg T hT n)).isSelfAdjoint

/-- Stepwise positive residual operator `R_m^{1/2} T_{m+1} R_m^{1/2}`. -/
@[expose] def shortingResidualOp (T : ℕ → ℋ →L[𝕜] ℋ) (m : ℕ) : ℋ →L[𝕜] ℋ :=
  (shortingSeq T m).posSqrt ∘L T (m + 1) ∘L (shortingSeq T m).posSqrt

/-- Definitional unfolding of `shortingResidualOp`. -/
theorem shortingResidualOp_def (T : ℕ → ℋ →L[𝕜] ℋ) (m : ℕ) :
    shortingResidualOp T m =
      (shortingSeq T m).posSqrt ∘L T (m + 1) ∘L (shortingSeq T m).posSqrt := rfl

/-- Pointwise evaluation of `shortingResidualOp`. -/
@[simp]
theorem shortingResidualOp_apply (T : ℕ → ℋ →L[𝕜] ℋ) (m : ℕ) (x : ℋ) :
    shortingResidualOp T m x =
      (shortingSeq T m).posSqrt (T (m + 1) ((shortingSeq T m).posSqrt x)) := rfl

/-- Each residual operator `R_m^{1/2} T_{m+1} R_m^{1/2}` is positive. -/
theorem shortingResidualOp_nonneg (T : ℕ → ℋ →L[𝕜] ℋ)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (m : ℕ) :
    0 ≤ shortingResidualOp T m := by
  rw [shortingResidualOp_def, ContinuousLinearMap.nonneg_iff_isPositive]
  have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (hT (m + 1) (Nat.succ_pos m)).1).adjoint_conj (shortingSeq T m).posSqrt
  rwa [ContinuousLinearMap.adjoint_posSqrt] at h1

/-- Exact single-step residual identity `R_n - R_{n+1} = R_n^{1/2} T_{n+1} R_n^{1/2}`. -/
theorem shortingSeq_sub_succ (T : ℕ → ℋ →L[𝕜] ℋ)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (n : ℕ) :
    shortingSeq T n - shortingSeq T (n + 1) = shortingResidualOp T n := by
  rw [shortingSeq_succ, shortingStep_def, shortingResidualOp_def]
  calc shortingSeq T n -
        (shortingSeq T n).posSqrt ∘L (1 - T (n + 1)) ∘L (shortingSeq T n).posSqrt
      = (shortingSeq T n).posSqrt ∘L (shortingSeq T n).posSqrt -
          ((shortingSeq T n).posSqrt ∘L (1 : ℋ →L[𝕜] ℋ) ∘L (shortingSeq T n).posSqrt -
            (shortingSeq T n).posSqrt ∘L T (n + 1) ∘L (shortingSeq T n).posSqrt) := by
        rw [ContinuousLinearMap.posSqrt_comp_posSqrt (shortingSeq_nonneg T hT n),
          ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    _ = (shortingSeq T n).posSqrt ∘L (shortingSeq T n).posSqrt -
          ((shortingSeq T n).posSqrt ∘L (shortingSeq T n).posSqrt -
            (shortingSeq T n).posSqrt ∘L T (n + 1) ∘L (shortingSeq T n).posSqrt) := by
        rw [one_comp_self]
    _ = (shortingSeq T n).posSqrt ∘L T (n + 1) ∘L (shortingSeq T n).posSqrt :=
        sub_sub_cancel _ _

/-- Telescoping finite residual decomposition
`1 - R_N = ∑ m ∈ Finset.range N, R_m^{1/2} T_{m+1} R_m^{1/2}`. -/
theorem one_sub_shortingSeq_eq_sum (T : ℕ → ℋ →L[𝕜] ℋ)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (N : ℕ) :
    1 - shortingSeq T N = ∑ m ∈ Finset.range N, shortingResidualOp T m := by
  have hsum : ∑ m ∈ Finset.range N, shortingResidualOp T m =
      ∑ m ∈ Finset.range N, (shortingSeq T m - shortingSeq T (m + 1)) :=
    Finset.sum_congr rfl fun m _ ↦ (shortingSeq_sub_succ T hT m).symm
  rw [hsum, Finset.sum_range_sub' (shortingSeq T) N, shortingSeq_zero]

/-- Strong operator limit `R_∞` of the monotone positive sequence `shortingSeq T`. -/
@[expose] def shortingLimit (T : ℕ → ℋ →L[𝕜] ℋ)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) : ℋ →L[𝕜] ℋ :=
  (ContinuousLinearMap.exists_sotLimit_of_antitone_bddBelow
    (IsSelfAdjoint.zero (ℋ →L[𝕜] ℋ))
    (shortingSeq_antitone T hT)
    (shortingSeq_nonneg T hT)).choose

private lemma shortingLimit_spec (T : ℕ → ℋ →L[𝕜] ℋ)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) :
    IsSelfAdjoint (shortingLimit T hT) ∧
      (∀ x, Tendsto (fun n ↦ shortingSeq T n x) atTop (𝓝 (shortingLimit T hT x))) ∧
      (∀ n, shortingLimit T hT ≤ shortingSeq T n) ∧
      0 ≤ shortingLimit T hT :=
  (ContinuousLinearMap.exists_sotLimit_of_antitone_bddBelow
    (IsSelfAdjoint.zero (ℋ →L[𝕜] ℋ))
    (shortingSeq_antitone T hT)
    (shortingSeq_nonneg T hT)).choose_spec

/-- The strong limit `R_∞` is positive (`0 ≤ R_∞`). -/
theorem shortingLimit_nonneg (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) :
    0 ≤ shortingLimit T hT :=
  (shortingLimit_spec T hT).2.2.2

/-- The strong limit satisfies `R_∞ ≤ R_n` for every `n`. -/
theorem shortingLimit_le_shortingSeq (T : ℕ → ℋ →L[𝕜] ℋ)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (n : ℕ) :
    shortingLimit T hT ≤ shortingSeq T n :=
  (shortingLimit_spec T hT).2.2.1 n

/-- The strong limit satisfies `R_∞ ≤ 1`. -/
theorem shortingLimit_le_one (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) :
    shortingLimit T hT ≤ 1 := by
  simpa using shortingLimit_le_shortingSeq T hT 0

/-- The strong limit `R_∞` is self-adjoint. -/
theorem isSelfAdjoint_shortingLimit (T : ℕ → ℋ →L[𝕜] ℋ)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) :
    IsSelfAdjoint (shortingLimit T hT) :=
  (shortingLimit_spec T hT).1

/-- Strong operator convergence `R_n x → R_∞ x` for every `x : ℋ`. -/
theorem tendsto_shortingSeq_apply (T : ℕ → ℋ →L[𝕜] ℋ)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (x : ℋ) :
    Tendsto (fun n ↦ shortingSeq T n x) atTop (𝓝 (shortingLimit T hT x)) :=
  (shortingLimit_spec T hT).2.1 x

/-- Uniqueness of the strong operator limit `R_∞`. -/
theorem eq_shortingLimit_of_tendsto_pointwise (T : ℕ → ℋ →L[𝕜] ℋ)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) {L : ℋ →L[𝕜] ℋ}
    (hL : ∀ x, Tendsto (fun n ↦ shortingSeq T n x) atTop (𝓝 (L x))) :
    L = shortingLimit T hT :=
  ContinuousLinearMap.ext fun x ↦
    tendsto_nhds_unique (hL x) (tendsto_shortingSeq_apply T hT x)

/-- Quadratic form and inner-product convergence `⟪x, R_n y⟫_𝕜 → ⟪x, R_∞ y⟫_𝕜`. -/
theorem tendsto_inner_shortingSeq (T : ℕ → ℋ →L[𝕜] ℋ)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (x y : ℋ) :
    Tendsto (fun n ↦ ⟪x, shortingSeq T n y⟫_𝕜) atTop (𝓝 ⟪x, shortingLimit T hT y⟫_𝕜) :=
  tendsto_const_nhds.inner (tendsto_shortingSeq_apply T hT y)

/-- Strong convergence of the residual series
`1 - R_∞ = ∑_{m=0}^∞ R_m^{1/2} T_{m+1} R_m^{1/2}`. -/
theorem hasSum_shortingResidualOp_apply (T : ℕ → ℋ →L[𝕜] ℋ)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (x : ℋ) :
    HasSum (fun m ↦ shortingResidualOp T m x) ((1 - shortingLimit T hT) x) := by
  have hbdd : ∀ s : Finset ℕ, ∑ m ∈ s, shortingResidualOp T m ≤ (1 : ℋ →L[𝕜] ℋ) := by
    intro s
    obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
    have hle1 : ∑ m ∈ s, shortingResidualOp T m ≤
        ∑ m ∈ Finset.range N, shortingResidualOp T m :=
      Finset.sum_le_sum_of_subset_of_nonneg hN fun m _ _ ↦ shortingResidualOp_nonneg T hT m
    have hle2 : ∑ m ∈ Finset.range N, shortingResidualOp T m ≤ 1 := by
      rw [← one_sub_shortingSeq_eq_sum T hT N, sub_le_self_iff]
      exact shortingSeq_nonneg T hT N
    exact hle1.trans hle2
  obtain ⟨S, _, _, hS⟩ := ContinuousLinearMap.exists_hasSum_of_nonneg_finset_sum_le
    (IsSelfAdjoint.one (ℋ →L[𝕜] ℋ)) (shortingResidualOp_nonneg T hT) hbdd
  have hS_nat : Tendsto (fun N ↦ ∑ m ∈ Finset.range N, shortingResidualOp T m x)
      atTop (𝓝 (S x)) :=
    (hS x).tendsto_sum_nat
  have hlim_nat : Tendsto (fun N ↦ ∑ m ∈ Finset.range N, shortingResidualOp T m x)
      atTop (𝓝 ((1 - shortingLimit T hT) x)) := by
    have hrew : (fun N ↦ ∑ m ∈ Finset.range N, shortingResidualOp T m x) =
        fun N ↦ x - shortingSeq T N x := by
      ext N
      have h := congrArg (fun L : ℋ →L[𝕜] ℋ ↦ L x) (one_sub_shortingSeq_eq_sum T hT N).symm
      simpa using h
    rw [hrew]
    simpa using (tendsto_const_nhds (x := x)).sub (tendsto_shortingSeq_apply T hT x)
  rw [tendsto_nhds_unique hlim_nat hS_nat]
  exact hS x

/-- Sequential partial-sum strong convergence
`∑_{m=0}^{N-1} R_m^{1/2} T_{m+1} R_m^{1/2} x → (1 - R_∞) x` as `N → ∞`. -/
theorem tendsto_sum_shortingResidualOp_apply (T : ℕ → ℋ →L[𝕜] ℋ)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (x : ℋ) :
    Tendsto (fun N ↦ ∑ m ∈ Finset.range N, shortingResidualOp T m x)
      atTop (𝓝 ((1 - shortingLimit T hT) x)) :=
  (hasSum_shortingResidualOp_apply T hT x).tendsto_sum_nat

/-- Topological sum identity `(∑' m, R_m^{1/2} T_{m+1} R_m^{1/2} x) = (1 - R_∞) x`. -/
theorem tsum_shortingResidualOp_apply (T : ℕ → ℋ →L[𝕜] ℋ)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (x : ℋ) :
    (∑' m, shortingResidualOp T m x) = (1 - shortingLimit T hT) x :=
  (hasSum_shortingResidualOp_apply T hT x).tsum_eq

end OperatorShorting

/-! ### 3. Induced operator-valued kernel flow and Theorem 2.4 -/

section KernelShorting

variable {𝕜 S H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Shorted operator-valued kernel `K_n(s, t) = V(s)† ∘L R_n ∘L V(t)` on `RKHS.OfKernel K`. -/
@[expose] def shortingKernel (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (n : ℕ) : Matrix S S (H →L[𝕜] H) :=
  Matrix.of fun s t ↦
    (RKHS.canonicalFeatureMap K s).adjoint ∘L shortingSeq T n ∘L RKHS.canonicalFeatureMap K t

/-- Definitional unfolding of `shortingKernel`. -/
theorem shortingKernel_def (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (n : ℕ) :
    shortingKernel K T n = Matrix.of fun s t ↦
      (RKHS.canonicalFeatureMap K s).adjoint ∘L
        shortingSeq T n ∘L RKHS.canonicalFeatureMap K t := rfl

/-- Entrywise evaluation of `shortingKernel`. -/
@[simp]
theorem shortingKernel_apply (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (n : ℕ) (s t : S) :
    shortingKernel K T n s t =
      (RKHS.canonicalFeatureMap K s).adjoint ∘L
        shortingSeq T n ∘L RKHS.canonicalFeatureMap K t := rfl

/-- Initial kernel identity `shortingKernel K T 0 = K`. -/
@[simp]
theorem shortingKernel_zero (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) :
    shortingKernel K T 0 = K := by
  ext s t h
  simp only [shortingKernel_apply, shortingSeq_zero, ContinuousLinearMap.comp_apply]
  exact congrArg (fun L : H →L[𝕜] H ↦ L h) (RKHS.canonicalFeatureMap_adjoint_comp K s t)

/-- Residual operator-valued kernel `K^{(m)}(s, t) = V(s)† ∘L R_m^{1/2} T_{m+1} R_m^{1/2} ∘L V(t)`.
-/
@[expose] def shortingResidualKernel (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (m : ℕ) : Matrix S S (H →L[𝕜] H) :=
  Matrix.of fun s t ↦
    (RKHS.canonicalFeatureMap K s).adjoint ∘L
      shortingResidualOp T m ∘L RKHS.canonicalFeatureMap K t

/-- Definitional unfolding of `shortingResidualKernel`. -/
theorem shortingResidualKernel_def (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (m : ℕ) :
    shortingResidualKernel K T m = Matrix.of fun s t ↦
      (RKHS.canonicalFeatureMap K s).adjoint ∘L
        shortingResidualOp T m ∘L RKHS.canonicalFeatureMap K t := rfl

/-- Entrywise evaluation of `shortingResidualKernel`. -/
@[simp]
theorem shortingResidualKernel_apply (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (m : ℕ) (s t : S) :
    shortingResidualKernel K T m s t =
      (RKHS.canonicalFeatureMap K s).adjoint ∘L
        shortingResidualOp T m ∘L RKHS.canonicalFeatureMap K t := rfl

/-- Limiting operator-valued kernel `K_∞(s, t) = V(s)† ∘L R_∞ ∘L V(t)`. -/
@[expose] def shortingLimitKernel (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) : Matrix S S (H →L[𝕜] H) :=
  Matrix.of fun s t ↦
    (RKHS.canonicalFeatureMap K s).adjoint ∘L
      shortingLimit T hT ∘L RKHS.canonicalFeatureMap K t

/-- Definitional unfolding of `shortingLimitKernel`. -/
theorem shortingLimitKernel_def (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) :
    shortingLimitKernel K T hT = Matrix.of fun s t ↦
      (RKHS.canonicalFeatureMap K s).adjoint ∘L
        shortingLimit T hT ∘L RKHS.canonicalFeatureMap K t := rfl

/-- Entrywise evaluation of `shortingLimitKernel`. -/
@[simp]
theorem shortingLimitKernel_apply (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (s t : S) :
    shortingLimitKernel K T hT s t =
      (RKHS.canonicalFeatureMap K s).adjoint ∘L
        shortingLimit T hT ∘L RKHS.canonicalFeatureMap K t := rfl

/-- Every shorted kernel `shortingKernel K T n` is positive semidefinite. -/
theorem posSemidef_shortingKernel (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (n : ℕ) :
    (shortingKernel K T n).PosSemidef := by
  rw [shortingKernel_def]
  exact RKHS.posSemidef_featureConj (RKHS.canonicalFeatureMap K) (shortingSeq_nonneg T hT n)

/-- The shorted kernel sequence decreases in the kernel Loewner order (`K_{n+1} ⪯ K_n`). -/
theorem shortingKernel_loewner_antitone (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (n : ℕ) :
    (shortingKernel K T n - shortingKernel K T (n + 1)).PosSemidef := by
  rw [shortingKernel_def, shortingKernel_def]
  exact RKHS.featureConj_loewner_mono (RKHS.canonicalFeatureMap K)
    (shortingSeq_succ_le T hT n)

/-- Operator Loewner monotonicity on diagonal blocks:
`K_{n+1}(s, s) ≤ K_n(s, s)` for every `n : ℕ` and `s : S`. -/
theorem shortingKernel_diag_antitone (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (n : ℕ) (s : S) :
    shortingKernel K T (n + 1) s s ≤ shortingKernel K T n s s := by
  rw [← sub_nonneg, shortingKernel_apply, shortingKernel_apply,
    ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.nonneg_iff_isPositive]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (sub_nonneg.mpr (shortingSeq_succ_le T hT n))).adjoint_conj (RKHS.canonicalFeatureMap K s)

/-- Each residual kernel `shortingResidualKernel K T m` is positive semidefinite. -/
theorem posSemidef_shortingResidualKernel (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (m : ℕ) :
    (shortingResidualKernel K T m).PosSemidef := by
  rw [shortingResidualKernel_def]
  exact RKHS.posSemidef_featureConj (RKHS.canonicalFeatureMap K)
    (shortingResidualOp_nonneg T hT m)

/-- Finite telescoping kernel decomposition `K - K_N = ∑ m ∈ Finset.range N, K^{(m)}`. -/
theorem sub_shortingKernel_eq_sum (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (N : ℕ) :
    K - shortingKernel K T N = ∑ m ∈ Finset.range N, shortingResidualKernel K T m := by
  ext s t h
  have h1 : K s t - shortingKernel K T N s t =
      (RKHS.canonicalFeatureMap K s).adjoint ∘L
        (1 - shortingSeq T N) ∘L RKHS.canonicalFeatureMap K t := by
    ext v
    have h0 : (RKHS.canonicalFeatureMap K s).adjoint
        (RKHS.canonicalFeatureMap K t v) = K s t v :=
      congrArg (fun L : H →L[𝕜] H ↦ L v) (RKHS.canonicalFeatureMap_adjoint_comp K s t)
    simp [shortingKernel_apply, h0]
  have h2 : (1 - shortingSeq T N) (RKHS.canonicalFeatureMap K t h) =
      ∑ m ∈ Finset.range N, shortingResidualOp T m (RKHS.canonicalFeatureMap K t h) := by
    have hsum := congrArg (fun L : RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K ↦
      L (RKHS.canonicalFeatureMap K t h)) (one_sub_shortingSeq_eq_sum T hT N)
    simpa only [sum_apply] using hsum
  simp only [Matrix.sub_apply, Matrix.sum_apply, sub_apply, sum_apply]
  rw [show K s t h - shortingKernel K T N s t h = (K s t - shortingKernel K T N s t) h from rfl,
    h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h2, map_sum]
  rfl

/-- Strong operator convergence of `K_n(s, t)` to `K_∞(s, t)` for all `s, t : S`. -/
theorem tendsto_shortingKernel_apply (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (s t : S) (h : H) :
    Tendsto (fun n ↦ shortingKernel K T n s t h) atTop
      (𝓝 (shortingLimitKernel K T hT s t h)) := by
  simpa only [shortingKernel_apply, shortingLimitKernel_apply,
    ContinuousLinearMap.comp_apply, Function.comp_def] using
    ((RKHS.canonicalFeatureMap K s).adjoint.continuous.tendsto _).comp
      (tendsto_shortingSeq_apply T hT (RKHS.canonicalFeatureMap K t h))

/-- Strong convergence of the infinite residual kernel series
`(K_0(s, t) - K_∞(s, t)) h = ∑_{m=0}^∞ K^{(m)}(s, t) h`. -/
theorem hasSum_shortingResidualKernel_apply (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (s t : S) (h : H) :
    HasSum (fun m ↦ shortingResidualKernel K T m s t h)
      ((K s t - shortingLimitKernel K T hT s t) h) := by
  have hrew : (fun m ↦ shortingResidualKernel K T m s t h) =
      fun m ↦ (RKHS.canonicalFeatureMap K s).adjoint
        (shortingResidualOp T m (RKHS.canonicalFeatureMap K t h)) := rfl
  have htarget : (K s t - shortingLimitKernel K T hT s t) h =
      (RKHS.canonicalFeatureMap K s).adjoint
        ((1 - shortingLimit T hT) (RKHS.canonicalFeatureMap K t h)) := by
    have h0 : (RKHS.canonicalFeatureMap K s).adjoint
        (RKHS.canonicalFeatureMap K t h) = K s t h :=
      congrArg (fun L : H →L[𝕜] H ↦ L h) (RKHS.canonicalFeatureMap_adjoint_comp K s t)
    simp [shortingLimitKernel_apply, h0]
  rw [hrew, htarget]
  exact (hasSum_shortingResidualOp_apply T hT (RKHS.canonicalFeatureMap K t h)).mapL
    (RKHS.canonicalFeatureMap K s).adjoint

/-- Sequential partial-sum strong convergence of the residual kernel series
`∑_{m=0}^{N-1} K^{(m)}(s, t) h → (K_0(s, t) - K_∞(s, t)) h` as `N → ∞`. -/
theorem tendsto_sum_shortingResidualKernel_apply (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K)
    (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1) (s t : S) (h : H) :
    Tendsto (fun N ↦ ∑ m ∈ Finset.range N, shortingResidualKernel K T m s t h)
      atTop (𝓝 ((K s t - shortingLimitKernel K T hT s t) h)) :=
  (hasSum_shortingResidualKernel_apply K T hT s t h).tendsto_sum_nat

end KernelShorting

end Papers.arxiv_2512_04874

end
