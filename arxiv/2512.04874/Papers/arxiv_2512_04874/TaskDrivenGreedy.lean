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

public import Papers.arxiv_2512_04874.TaskEnergy

/-!
# Greedy Rank-One Shorting and Nuisance-Invariant KRR Limits

Formalization of Sections 5.3–5.5 of James Tian, *Shorting Dynamics and Structured Kernel
Regularization* (`arXiv:2512.04874v1`):

1. **Greedy rank-one shorting (`Theorem 5.2`)**:
   finite-rank permanence along `R_n` and `B_n`, Rayleigh upper bound
   `E_n - E_{n+1} ≤ B_n.topEigenvalue` for every unit vector `w`, exact eigenspace
   characterization `RCLike.re ⟪w, B_n w⟫_𝕜 = B_n.topEigenvalue ↔ B_n w = B_n.topEigenvalue • w`,
   existence of a unit leading eigenvector `w_n ∈ range R_n` attaining
   `E_n - E_{n+1} = B_n.topEigenvalue` whenever `R_n ≠ 0`, and automatic range-closure membership
   of any nonzero-eigenvalue eigenvector of `B_n`.
2. **Specialization to KRR and nuisance-invariant limits (`Sections 5.4–5.5`, `Corollary 5.3`)**:
   greedy energy decomposition for `B = Σ_X`, explicit limit kernel
   `K_∞(s, t) = V(s)† P_{Uᗮ} V(t)` under `T_n = P_U`, label dependence of `f_∞` solely through
   the component visible via `P_{Uᗮ} ∘L V_X`, dynamic nuisance decay `⟪f_n, g⟫_{K_0} → 0` for
   `g ∈ U`, Loewner maximality of `K_∞`, and minimal extended RKHS norm and KRR objective
   optimality among all `U`-annihilating kernels `Ktilde ⪯ K_0`.

## Main declarations

* `Papers.«arxiv-2512.04874».rankOne_self_nonneg`,
  `Papers.«arxiv-2512.04874».rankOne_mem_effectInterval`,
  `Papers.«arxiv-2512.04874».rankOne_comp_starProjection_eq`,
  `Papers.«arxiv-2512.04874».hasFiniteRange_shortingSeq_succ`,
  `Papers.«arxiv-2512.04874».hasFiniteRange_conjugatedTaskOp_of_shortingSeq`,
  `Papers.«arxiv-2512.04874».taskEnergy_rankOne_step_le_topEigenvalue`,
  `Papers.«arxiv-2512.04874».re_inner_conjugatedTaskOp_eq_topEigenvalue_iff`,
  `Papers.«arxiv-2512.04874».exists_greedy_rankOne_eigenvector`,
  `Papers.«arxiv-2512.04874».conjugatedTaskOp_eq_zero_of_mem_ker`,
  `Papers.«arxiv-2512.04874».eigenvector_mem_range_closure_of_ne_zero`.
* `Papers.«arxiv-2512.04874».empiricalFeatureCov_taskEnergy_sub_succ_of_diag`,
  `Papers.«arxiv-2512.04874».empiricalFeatureCov_taskEnergy_sub_succ`,
  `Papers.«arxiv-2512.04874».nuisanceProjection_shortingLimitKernel`,
  `Papers.«arxiv-2512.04874».nuisanceProjection_shortingLimitGramOp_eq`,
  `Papers.«arxiv-2512.04874».nuisanceProjection_shortingLimitKRRAmbient_eq_of_visible_eq`,
  `Papers.«arxiv-2512.04874».nuisanceProjection_tendsto_inner_zero`,
  `Papers.«arxiv-2512.04874».nuisanceProjection_eq_shortingLimitKernel_of_isMax`,
  `Papers.«arxiv-2512.04874».nuisanceProjection_extNorm_and_krrObjective_le`.

## Source correspondence

* `skernel.tex` (`arXiv:2512.04874v1`, `\label{sec:5}`):
  - Theorem 5.2 (`skernel.tex:1023-1074`, `\label{thm:greedy}`): `rankOne_self_nonneg`,
    `rankOne_mem_effectInterval`, `rankOne_comp_starProjection_eq`,
    `hasFiniteRange_shortingSeq_succ`, `hasFiniteRange_conjugatedTaskOp_of_shortingSeq`,
    `taskEnergy_rankOne_step_le_topEigenvalue`,
    `re_inner_conjugatedTaskOp_eq_topEigenvalue_iff`, `exists_greedy_rankOne_eigenvector`,
    `conjugatedTaskOp_eq_zero_of_mem_ker`, `eigenvector_mem_range_closure_of_ne_zero`.
  - KRR covariance specialization & Corollary 5.3 (`skernel.tex:1082-1151`, `\label{cor:5-3}`):
    `empiricalFeatureCov_taskEnergy_sub_succ_of_diag`,
    `empiricalFeatureCov_taskEnergy_sub_succ`, `nuisanceProjection_shortingLimitKernel`,
    `nuisanceProjection_shortingLimitGramOp_eq`,
    `nuisanceProjection_shortingLimitKRRAmbient_eq_of_visible_eq`,
    `nuisanceProjection_tendsto_inner_zero`,
    `nuisanceProjection_eq_shortingLimitKernel_of_isMax`,
    `nuisanceProjection_extNorm_and_krrObjective_le`.
-/

public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2512_04874

/-! ### 3. Greedy rank-one shorting -/

section GreedyRankOne

variable {𝕜 ℋ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup ℋ] [InnerProductSpace 𝕜 ℋ] [CompleteSpace ℋ]

private lemma isSelfAdjoint_subProjection (V : Submodule 𝕜 ℋ) [V.HasOrthogonalProjection] :
    IsSelfAdjoint V.starProjection := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
  have h1 : ⟪V.starProjection x, y - V.starProjection y⟫_𝕜 = 0 :=
    Submodule.inner_right_of_mem_orthogonal (V.starProjection_apply_mem x)
      (V.sub_starProjection_mem_orthogonal y)
  have h2 : ⟪x - V.starProjection x, V.starProjection y⟫_𝕜 = 0 :=
    Submodule.inner_left_of_mem_orthogonal (V.starProjection_apply_mem y)
      (V.sub_starProjection_mem_orthogonal x)
  rw [inner_sub_right, sub_eq_zero] at h1
  rw [inner_sub_left, sub_eq_zero] at h2
  exact h1.trans h2.symm

/-- Any rank-one outer product `InnerProductSpace.rankOne 𝕜 w w` is positive (`0 ≤ |w⟩⟨w|`). -/
theorem rankOne_self_nonneg (w : ℋ) : 0 ≤ InnerProductSpace.rankOne 𝕜 w w := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_left,
      inner_smul_right, ← inner_conj_symm x w]
    ring
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    simp only [InnerProductSpace.rankOne_apply, inner_smul_left, RCLike.conj_mul,
      RCLike.re_ofReal_pow]
    exact sq_nonneg _

/-- Any unit rank-one projector `InnerProductSpace.rankOne 𝕜 w w` (`‖w‖ = 1`) satisfies
`0 ≤ |w⟩⟨w| ≤ 1`. -/
theorem rankOne_mem_effectInterval {w : ℋ} (hw : ‖w‖ = 1) :
    0 ≤ InnerProductSpace.rankOne 𝕜 w w ∧ InnerProductSpace.rankOne 𝕜 w w ≤ 1 := by
  refine ⟨rankOne_self_nonneg w, ?_⟩
  have hsa : IsSelfAdjoint (InnerProductSpace.rankOne 𝕜 w w) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (rankOne_self_nonneg w)).isSelfAdjoint
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(IsSelfAdjoint.one (ℋ →L[𝕜] ℋ)).sub hsa, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, one_apply_eq_self, inner_sub_left,
    map_sub, inner_self_eq_norm_sq_to_K]
  simp only [InnerProductSpace.rankOne_apply, inner_smul_left, RCLike.conj_mul,
    RCLike.re_ofReal_pow, sub_nonneg]
  have hcs : ‖⟪w, x⟫_𝕜‖ ≤ 1 * ‖x‖ := hw ▸ norm_inner_le_norm w x
  rw [one_mul] at hcs
  exact pow_le_pow_left₀ (norm_nonneg _) hcs 2

/-- Subspace support of a rank-one projection: if `w ∈ V`, then
`V.starProjection ∘L rankOne 𝕜 w w ∘L V.starProjection = rankOne 𝕜 w w`. -/
theorem rankOne_comp_starProjection_eq (V : Submodule 𝕜 ℋ) [V.HasOrthogonalProjection]
    {w : ℋ} (hw : w ∈ V) :
    V.starProjection ∘L InnerProductSpace.rankOne 𝕜 w w ∘L V.starProjection =
      InnerProductSpace.rankOne 𝕜 w w := by
  ext x
  have hPw : V.starProjection w = w := V.starProjection_eq_self_iff.mpr hw
  have hadj : ⟪w, V.starProjection x⟫_𝕜 = ⟪w, x⟫_𝕜 := by
    calc ⟪w, V.starProjection x⟫_𝕜
        = ⟪V.starProjection w, x⟫_𝕜 := by
          rw [← ContinuousLinearMap.adjoint_inner_left,
            (isSelfAdjoint_subProjection V).adjoint_eq]
      _ = ⟪w, x⟫_𝕜 := by rw [hPw]
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, map_smul,
    hPw, hadj]

/-- Finite-rank permanence across shorting steps: if `R_n` has finite rank, then `R_{n+1}` has
finite rank. -/
theorem hasFiniteRange_shortingSeq_succ {T : ℕ → ℋ →L[𝕜] ℋ}
    (hT : ∀ k ≥ 1, 0 ≤ T k ∧ T k ≤ 1) {n : ℕ}
    (hfin : (shortingSeq T n : ℋ →ₗ[𝕜] ℋ).HasFiniteRange) :
    (shortingSeq T (n + 1) : ℋ →ₗ[𝕜] ℋ).HasFiniteRange :=
  ContinuousLinearMap.hasFiniteRange_posSqrt (shortingSeq_nonneg T hT n) hfin
    |>.comp_right ((1 - T (n + 1) : ℋ →L[𝕜] ℋ) : ℋ →ₗ[𝕜] ℋ)
    |>.comp_right ((shortingSeq T n).posSqrt : ℋ →ₗ[𝕜] ℋ)

/-- Finite-rank permanence for `B_n = R_n^{1/2} B R_n^{1/2}` whenever `R_n` has finite rank. -/
theorem hasFiniteRange_conjugatedTaskOp_of_shortingSeq (B : ℋ →L[𝕜] ℋ)
    {T : ℕ → ℋ →L[𝕜] ℋ} (hT : ∀ k ≥ 1, 0 ≤ T k ∧ T k ≤ 1) {n : ℕ}
    (hfin : (shortingSeq T n : ℋ →ₗ[𝕜] ℋ).HasFiniteRange) :
    (conjugatedTaskOp B T n : ℋ →ₗ[𝕜] ℋ).HasFiniteRange :=
  ContinuousLinearMap.hasFiniteRange_posSqrt (shortingSeq_nonneg T hT n) hfin
    |>.comp_left (B : ℋ →ₗ[𝕜] ℋ)
    |>.comp_left ((shortingSeq T n).posSqrt : ℋ →ₗ[𝕜] ℋ)

/-- Rayleigh quotient upper bound: if `B_n` has finite rank (in particular whenever `R_n` or `B` has
finite rank), then for every unit vector `w` (`‖w‖ = 1`) and rank-one step
`T (n + 1) = rankOne 𝕜 w w`, `E_n - E_{n+1} ≤ (conjugatedTaskOp B T n).topEigenvalue`. -/
theorem taskEnergy_rankOne_step_le_topEigenvalue
    {B : ℋ →L[𝕜] ℋ} (hB : 0 ≤ B)
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ k ≥ 1, 0 ≤ T k ∧ T k ≤ 1) (n : ℕ)
    (hBn_fin : (conjugatedTaskOp B T n : ℋ →ₗ[𝕜] ℋ).HasFiniteRange)
    {w : ℋ} (hw : ‖w‖ = 1) (hT1 : T (n + 1) = InnerProductSpace.rankOne 𝕜 w w) :
    taskEnergy B T n - taskEnergy B T (n + 1) ≤
      (conjugatedTaskOp B T n).topEigenvalue := by
  rw [taskEnergy_rankOne_step hB T hT n (hasFiniteRange_nuclearENorm_lt_top hBn_fin) w hT1]
  exact ContinuousLinearMap.re_inner_le_topEigenvalue (conjugatedTaskOp_nonneg hB T n)
    hBn_fin.isCompactOperator hw

/-- Exact eigenspace characterization of Rayleigh quotient maximizers: for `0 ≤ B`, finite-rank
`B_n = R_n^{1/2} B R_n^{1/2}`, and `‖w‖ = 1`, `RCLike.re ⟪w, B_n w⟫_𝕜 = B_n.topEigenvalue` holds if
and only if `B_n w = (B_n.topEigenvalue : 𝕜) • w`. -/
theorem re_inner_conjugatedTaskOp_eq_topEigenvalue_iff
    {B : ℋ →L[𝕜] ℋ} (hB : 0 ≤ B)
    (T : ℕ → ℋ →L[𝕜] ℋ) (n : ℕ)
    (hBn_fin : (conjugatedTaskOp B T n : ℋ →ₗ[𝕜] ℋ).HasFiniteRange)
    {w : ℋ} (hw : ‖w‖ = 1) :
    RCLike.re ⟪w, conjugatedTaskOp B T n w⟫_𝕜 = (conjugatedTaskOp B T n).topEigenvalue ↔
      conjugatedTaskOp B T n w = ((conjugatedTaskOp B T n).topEigenvalue : 𝕜) • w := by
  set A := conjugatedTaskOp B T n
  set μ : ℝ := A.topEigenvalue
  have hA0 : 0 ≤ A := conjugatedTaskOp_nonneg hB T n
  have hAsa : IsSelfAdjoint A := isSelfAdjoint_conjugatedTaskOp hB T n
  have hD0 : 0 ≤ (μ : 𝕜) • (1 : ℋ →L[𝕜] ℋ) - A := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    have hμsa : IsSelfAdjoint ((μ : 𝕜) • (1 : ℋ →L[𝕜] ℋ)) :=
      (IsSelfAdjoint.of_nonneg
        (RCLike.ofReal_nonneg.mpr (ContinuousLinearMap.topEigenvalue_nonneg A))).smul
        (IsSelfAdjoint.one (ℋ →L[𝕜] ℋ))
    refine ⟨hμsa.sub hAsa, fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, smul_apply, one_apply_eq_self,
      inner_sub_left, inner_smul_left, RCLike.conj_ofReal, map_sub, RCLike.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re, inner_re_symm, sub_nonneg]
    exact ContinuousLinearMap.re_inner_le_topEigenvalue_mul_norm_sq hA0 hBn_fin.isCompactOperator x
  constructor
  · intro hre
    set D : ℋ →L[𝕜] ℋ := (μ : 𝕜) • (1 : ℋ →L[𝕜] ℋ) - A
    have hsq : ‖D.posSqrt w‖ ^ 2 = 0 := by
      rw [ContinuousLinearMap.norm_posSqrt_apply_sq hD0]
      change RCLike.re ⟪((μ : 𝕜) • (1 : ℋ →L[𝕜] ℋ) - A) w, w⟫_𝕜 = 0
      rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
        RCLike.conj_ofReal, map_sub, RCLike.re_ofReal_mul, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, RCLike.ofReal_re, hw, one_pow, mul_one, inner_re_symm, hre, sub_self]
    have hsqrt0 : D.posSqrt w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hDw : D w = 0 := by
      rw [← ContinuousLinearMap.posSqrt_posSqrt_apply hD0, hsqrt0, map_zero]
    rw [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at hDw
    exact hDw.symm
  · intro heig
    rw [heig, inner_smul_right, RCLike.re_ofReal_mul, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, RCLike.ofReal_re, hw, one_pow, mul_one]

private lemma shortingSeq_eq_of_prefix (T T' : ℕ → ℋ →L[𝕜] ℋ) :
    ∀ n : ℕ, (∀ k ≤ n, T' k = T k) → shortingSeq T' n = shortingSeq T n
  | 0, _ => rfl
  | m + 1, hprefix => by
    have hm := shortingSeq_eq_of_prefix T T' m fun k hk ↦ hprefix k (Nat.le_succ_of_le hk)
    rw [shortingSeq_succ, shortingSeq_succ, hm, hprefix (m + 1) le_rfl]

/-- Greedy rank-one shorting: suppose `0 ≤ B`, `R_n = shortingSeq T n` has finite rank, and
`R_n ≠ 0`. Then there exists a unit leading eigenvector
`w_n ∈ LinearMap.range (R_n : ℋ →ₗ[𝕜] ℋ)` (hence `w_n ∈ overline{ran R_n}`) of
`B_n = R_n^{1/2} B R_n^{1/2}` with eigenvalue `B_n.topEigenvalue` such that choosing
`T'_{n+1} = |w_n⟩⟨w_n|` yields `E_n - E'_{n+1} = B_n.topEigenvalue`, and for every unit vector `w`
(`T''_{n+1} = |w⟩⟨w|`), `E_n - E''_{n+1} ≤ B_n.topEigenvalue`. -/
theorem exists_greedy_rankOne_eigenvector
    {B : ℋ →L[𝕜] ℋ} (hB : 0 ≤ B)
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ k ≥ 1, 0 ≤ T k ∧ T k ≤ 1) (n : ℕ)
    (hRn_fin : (shortingSeq T n : ℋ →ₗ[𝕜] ℋ).HasFiniteRange)
    (hRn_ne : shortingSeq T n ≠ 0) :
    ∃ w₀ : ℋ, ‖w₀‖ = 1 ∧
      w₀ ∈ LinearMap.range (shortingSeq T n : ℋ →ₗ[𝕜] ℋ) ∧
      w₀ ∈ (shortingSeq T n : ℋ →ₗ[𝕜] ℋ).range.topologicalClosure ∧
      conjugatedTaskOp B T n w₀ =
        ((conjugatedTaskOp B T n).topEigenvalue : 𝕜) • w₀ ∧
      RCLike.re ⟪w₀, conjugatedTaskOp B T n w₀⟫_𝕜 =
        (conjugatedTaskOp B T n).topEigenvalue ∧
      (∀ T' : ℕ → ℋ →L[𝕜] ℋ,
        (∀ k ≤ n, T' k = T k) →
        (∀ k ≥ 1, 0 ≤ T' k ∧ T' k ≤ 1) →
        T' (n + 1) = InnerProductSpace.rankOne 𝕜 w₀ w₀ →
        taskEnergy B T' n - taskEnergy B T' (n + 1) =
          (conjugatedTaskOp B T n).topEigenvalue) ∧
      (∀ w : ℋ, ‖w‖ = 1 → ∀ T'' : ℕ → ℋ →L[𝕜] ℋ,
        (∀ k ≤ n, T'' k = T k) →
        (∀ k ≥ 1, 0 ≤ T'' k ∧ T'' k ≤ 1) →
        T'' (n + 1) = InnerProductSpace.rankOne 𝕜 w w →
        taskEnergy B T'' n - taskEnergy B T'' (n + 1) ≤
          (conjugatedTaskOp B T n).topEigenvalue) := by
  have hsqrt_range :
      LinearMap.range ((shortingSeq T n).posSqrt : ℋ →ₗ[𝕜] ℋ) ≤
        LinearMap.range (shortingSeq T n : ℋ →ₗ[𝕜] ℋ) := by
    have hRn0 := shortingSeq_nonneg T hT n
    have hRnsa := (ContinuousLinearMap.nonneg_iff_isPositive.mp hRn0).isSelfAdjoint
    have hR_fin : FiniteDimensional 𝕜 (LinearMap.range (shortingSeq T n : ℋ →ₗ[𝕜] ℋ)) :=
      Module.Finite.iff_fg.mpr hRn_fin
    have hclos : ((shortingSeq T n).posSqrt : ℋ →ₗ[𝕜] ℋ).range.topologicalClosure =
        (shortingSeq T n : ℋ →ₗ[𝕜] ℋ).range := by
      calc ((shortingSeq T n).posSqrt : ℋ →ₗ[𝕜] ℋ).range.topologicalClosure
          = (LinearMap.ker (shortingSeq T n : ℋ →ₗ[𝕜] ℋ)).orthogonal :=
            ContinuousLinearMap.topologicalClosure_range_posSqrt hRn0
        _ = ((shortingSeq T n).adjoint : ℋ →ₗ[𝕜] ℋ).range.topologicalClosure :=
            ContinuousLinearMap.orthogonal_ker (shortingSeq T n)
        _ = (shortingSeq T n : ℋ →ₗ[𝕜] ℋ).range.topologicalClosure := by rw [hRnsa.adjoint_eq]
        _ = (shortingSeq T n : ℋ →ₗ[𝕜] ℋ).range :=
            (shortingSeq T n : ℋ →ₗ[𝕜] ℋ).range.topologicalClosure_eq_self
    rw [← hclos]
    exact ((shortingSeq T n).posSqrt : ℋ →ₗ[𝕜] ℋ).range.le_topologicalClosure
  have hBn_fin : (conjugatedTaskOp B T n : ℋ →ₗ[𝕜] ℋ).HasFiniteRange :=
    hasFiniteRange_conjugatedTaskOp_of_shortingSeq B hT hRn_fin
  have hBn_comp : IsCompactOperator (conjugatedTaskOp B T n) := hBn_fin.isCompactOperator
  obtain ⟨w₀, hw₀_norm, hw₀_range, hw₀_eig, hw₀_re⟩ :
      ∃ w₀ : ℋ, ‖w₀‖ = 1 ∧
        w₀ ∈ LinearMap.range (shortingSeq T n : ℋ →ₗ[𝕜] ℋ) ∧
        conjugatedTaskOp B T n w₀ =
          ((conjugatedTaskOp B T n).topEigenvalue : 𝕜) • w₀ ∧
        RCLike.re ⟪w₀, conjugatedTaskOp B T n w₀⟫_𝕜 =
          (conjugatedTaskOp B T n).topEigenvalue := by
    by_cases hBn0 : conjugatedTaskOp B T n = 0
    · obtain ⟨u, hu⟩ := DFunLike.ne_iff.mp hRn_ne
      set v : ℋ := shortingSeq T n u
      have hv_ne : v ≠ 0 := hu
      set w₀ : ℋ := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
      have hw₀_norm : ‖w₀‖ = 1 := by
        simp [w₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
      have hw₀_range : w₀ ∈ LinearMap.range (shortingSeq T n : ℋ →ₗ[𝕜] ℋ) :=
        ⟨((‖v‖⁻¹ : ℝ) : 𝕜) • u, by simp [w₀, v, map_smul]⟩
      have htop0 : (0 : ℋ →L[𝕜] ℋ).topEigenvalue = 0 := by
        rw [ContinuousLinearMap.topEigenvalue_def]
        have hset : (Set.range fun w : ℋ ↦
            if ‖w‖ = 1 then RCLike.re ⟪w, (0 : ℋ →L[𝕜] ℋ) w⟫_𝕜 else 0) = {0} := by
          ext r
          simp
        rw [hset, csSup_singleton]
      refine ⟨w₀, hw₀_norm, hw₀_range, ?_, ?_⟩
      · rw [hBn0, htop0]
        simp
      · rw [hBn0, htop0]
        simp
    · obtain ⟨w₀, hw₀_norm, hw₀_eig, hw₀_Brange, _, hw₀_re⟩ :=
        ContinuousLinearMap.exists_unit_eigenvector_topEigenvalue_of_ne_zero
          (conjugatedTaskOp_nonneg hB T n) hBn_comp hBn0
      have hw₀_range : w₀ ∈ LinearMap.range (shortingSeq T n : ℋ →ₗ[𝕜] ℋ) := by
        obtain ⟨y, rfl⟩ := hw₀_Brange
        exact hsqrt_range ⟨B ((shortingSeq T n).posSqrt y), rfl⟩
      exact ⟨w₀, hw₀_norm, hw₀_range, hw₀_eig, hw₀_re⟩
  refine ⟨w₀, hw₀_norm, hw₀_range,
    (shortingSeq T n : ℋ →ₗ[𝕜] ℋ).range.le_topologicalClosure hw₀_range,
    hw₀_eig, hw₀_re, ?_, ?_⟩
  · intro T' hprefix hT' hT'1
    have hRn' : shortingSeq T' n = shortingSeq T n := shortingSeq_eq_of_prefix T T' n hprefix
    have hBn'_eq : conjugatedTaskOp B T' n = conjugatedTaskOp B T n := by
      simp only [conjugatedTaskOp_def, hRn']
    have hBn'_fin : (conjugatedTaskOp B T' n : ℋ →ₗ[𝕜] ℋ).HasFiniteRange := by
      rw [hBn'_eq]
      exact hBn_fin
    rw [taskEnergy_rankOne_step hB T' hT' n (hasFiniteRange_nuclearENorm_lt_top hBn'_fin) w₀ hT'1,
      hBn'_eq, hw₀_re]
  · intro w hw T'' hprefix hT'' hT''1
    have hRn'' : shortingSeq T'' n = shortingSeq T n := shortingSeq_eq_of_prefix T T'' n hprefix
    have hBn''_eq : conjugatedTaskOp B T'' n = conjugatedTaskOp B T n := by
      simp only [conjugatedTaskOp_def, hRn'']
    have hBn''_fin : (conjugatedTaskOp B T'' n : ℋ →ₗ[𝕜] ℋ).HasFiniteRange := by
      rw [hBn''_eq]
      exact hBn_fin
    have hle := taskEnergy_rankOne_step_le_topEigenvalue hB T'' hT'' n hBn''_fin hw hT''1
    rwa [hBn''_eq] at hle

/-- `conjugatedTaskOp B T n` vanishes identically on `ker (shortingSeq T n)`. -/
theorem conjugatedTaskOp_eq_zero_of_mem_ker
    {B : ℋ →L[𝕜] ℋ} (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ k ≥ 1, 0 ≤ T k ∧ T k ≤ 1) (n : ℕ)
    {x : ℋ} (hx : x ∈ LinearMap.ker (shortingSeq T n : ℋ →ₗ[𝕜] ℋ)) :
    conjugatedTaskOp B T n x = 0 := by
  have hRn0 := shortingSeq_nonneg T hT n
  have hsq : ‖(shortingSeq T n).posSqrt x‖ ^ 2 = 0 := by
    rw [ContinuousLinearMap.norm_posSqrt_apply_sq hRn0]
    change RCLike.re ⟪(shortingSeq T n : ℋ →ₗ[𝕜] ℋ) x, x⟫_𝕜 = 0
    rw [LinearMap.mem_ker.mp hx, inner_zero_left, map_zero]
  have hsqrt0 : (shortingSeq T n).posSqrt x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [conjugatedTaskOp_apply, hsqrt0, map_zero, map_zero]

/-- Any nonzero-eigenvalue eigenvector of `B_n = R_n^{1/2} B R_n^{1/2}` lies in
`overline{ran R_n}`. -/
theorem eigenvector_mem_range_closure_of_ne_zero
    {B : ℋ →L[𝕜] ℋ} (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ k ≥ 1, 0 ≤ T k ∧ T k ≤ 1) (n : ℕ)
    {w : ℋ} {μ : 𝕜} (hμ : μ ≠ 0) (heig : conjugatedTaskOp B T n w = μ • w) :
    w ∈ (shortingSeq T n : ℋ →ₗ[𝕜] ℋ).range.topologicalClosure := by
  have hRn0 := shortingSeq_nonneg T hT n
  have hRnsa := (ContinuousLinearMap.nonneg_iff_isPositive.mp hRn0).isSelfAdjoint
  have hclos : ((shortingSeq T n).posSqrt : ℋ →ₗ[𝕜] ℋ).range.topologicalClosure =
      (shortingSeq T n : ℋ →ₗ[𝕜] ℋ).range.topologicalClosure := by
    calc ((shortingSeq T n).posSqrt : ℋ →ₗ[𝕜] ℋ).range.topologicalClosure
        = (LinearMap.ker (shortingSeq T n : ℋ →ₗ[𝕜] ℋ)).orthogonal :=
          ContinuousLinearMap.topologicalClosure_range_posSqrt hRn0
      _ = ((shortingSeq T n).adjoint : ℋ →ₗ[𝕜] ℋ).range.topologicalClosure :=
          ContinuousLinearMap.orthogonal_ker (shortingSeq T n)
      _ = (shortingSeq T n : ℋ →ₗ[𝕜] ℋ).range.topologicalClosure := by rw [hRnsa.adjoint_eq]
  rw [← hclos]
  refine ((shortingSeq T n).posSqrt : ℋ →ₗ[𝕜] ℋ).range.le_topologicalClosure ?_
  refine ⟨μ⁻¹ • B ((shortingSeq T n).posSqrt w), ?_⟩
  change (shortingSeq T n).posSqrt (μ⁻¹ • B ((shortingSeq T n).posSqrt w)) = w
  rw [map_smul, ← conjugatedTaskOp_apply, heig, smul_smul, inv_mul_cancel₀ hμ, one_smul]

end GreedyRankOne

/-! ### 4. Specialization to KRR and nuisance-invariant limits -/

section KRRSpecializationAndNuisanceLimits

variable {𝕜 S H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Energy-drop identity for empirical feature covariance `B = empiricalFeatureCov K s` on an
arbitrary complete Hilbert space `H` whenever each diagonal kernel evaluation `K (s i) (s i)` has
finite nuclear gauge. -/
theorem empiricalFeatureCov_taskEnergy_sub_succ_of_diag
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    {m : ℕ} (s : Fin m → S) (hdiag : ∀ i : Fin m, (K (s i) (s i)).nuclearENorm < ∞)
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ k ≥ 1, 0 ≤ T k ∧ T k ≤ 1)
    (n : ℕ) :
    taskEnergy (empiricalFeatureCov K s) T n -
        taskEnergy (empiricalFeatureCov K s) T (n + 1) =
      RCLike.re (conjugatedTaskOp (empiricalFeatureCov K s) T n ∘L T (n + 1)).operatorTrace :=
  taskEnergy_sub_succ (empiricalFeatureCov_nonneg K s) T hT n
    (conjugatedTaskOp_nuclearENorm_lt_top
      (empiricalFeatureCov_nuclearENorm_lt_top_of_diag K s hdiag) T n)

/-- Energy-drop identity for empirical feature covariance `B = empiricalFeatureCov K s` when `H` is
finite-dimensional. -/
theorem empiricalFeatureCov_taskEnergy_sub_succ
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef] [FiniteDimensional 𝕜 H]
    {m : ℕ} (s : Fin m → S)
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ k ≥ 1, 0 ≤ T k ∧ T k ≤ 1)
    (n : ℕ) :
    taskEnergy (empiricalFeatureCov K s) T n -
        taskEnergy (empiricalFeatureCov K s) T (n + 1) =
      RCLike.re (conjugatedTaskOp (empiricalFeatureCov K s) T n ∘L T (n + 1)).operatorTrace :=
  taskEnergy_sub_succ (empiricalFeatureCov_nonneg K s) T hT n
    (conjugatedTaskOp_nuclearENorm_lt_top
      (hasFiniteRange_nuclearENorm_lt_top (hasFiniteRange_empiricalFeatureCov K s)) T n)

/-- Positive-semidefinite `Fact` instance for the pure-projection shorted limit kernel. -/
instance instFactPosSemidefNuisanceShortingLimitKernel
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (U : Submodule 𝕜 (RKHS.OfKernel K)) [CompleteSpace U] :
    Fact (shortingLimitKernel K (fun _ ↦ U.starProjection)
      (fun _ _ ↦ starProjection_mem_effectInterval U)).PosSemidef :=
  ⟨(shortingLimitKernel_posSemidef_and_le K (fun _ ↦ U.starProjection)
    (fun _ _ ↦ starProjection_mem_effectInterval U)).1⟩

/-- For pure projection shorting `T_n = P_U`, the limit kernel is
`K_∞(s, t) = V(s)† ∘L P_{Uᗮ} ∘L V(t)`. -/
theorem nuisanceProjection_shortingLimitKernel
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (U : Submodule 𝕜 (RKHS.OfKernel K)) [CompleteSpace U] (s t : S) :
    shortingLimitKernel K (fun _ ↦ U.starProjection)
        (fun _ _ ↦ starProjection_mem_effectInterval U) s t =
      (RKHS.canonicalFeatureMap K s).adjoint ∘L
        (Uᗮ : Submodule 𝕜 (RKHS.OfKernel K)).starProjection ∘L
          RKHS.canonicalFeatureMap K t := by
  rw [shortingLimitKernel_apply, shortingLimit_starProjection U]

/-- Under `T_n = P_U`, `G_∞` factors through `P_{Uᗮ} ∘L V_X` as
`(P_{Uᗮ} ∘L V_X)† ∘L (P_{Uᗮ} ∘L V_X)`. -/
theorem nuisanceProjection_shortingLimitGramOp_eq
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (U : Submodule 𝕜 (RKHS.OfKernel K)) [CompleteSpace U]
    {m : ℕ} (s : Fin m → S) :
    let Vperp := (Uᗮ : Submodule 𝕜 (RKHS.OfKernel K)).starProjection ∘L samplingOp K s
    shortingLimitGramOp K (fun _ ↦ U.starProjection)
      (fun _ _ ↦ starProjection_mem_effectInterval U) s = Vperp.adjoint ∘L Vperp := by
  intro Vperp
  set Porth : RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K :=
    (Uᗮ : Submodule 𝕜 (RKHS.OfKernel K)).starProjection
  have hPorth_sa : IsSelfAdjoint Porth :=
    isSelfAdjoint_subProjection (Uᗮ : Submodule 𝕜 (RKHS.OfKernel K))
  have hPorth_idem : Porth ∘L Porth = Porth :=
    (Uᗮ : Submodule 𝕜 (RKHS.OfKernel K)).isIdempotentElem_starProjection.eq
  rw [shortingLimitGramOp_eq_adjoint_conj, shortingLimit_starProjection U]
  calc (samplingOp K s).adjoint ∘L Porth ∘L samplingOp K s
      = (samplingOp K s).adjoint ∘L (Porth.adjoint ∘L Porth) ∘L samplingOp K s := by
        rw [hPorth_sa.adjoint_eq, hPorth_idem]
    _ = ((samplingOp K s).adjoint ∘L Porth.adjoint) ∘L (Porth ∘L samplingOp K s) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = Vperp.adjoint ∘L Vperp := by
        rw [← ContinuousLinearMap.adjoint_comp]

/-- Label-visibility invariance of `f_∞`: if `y₁, y₂ : H^m` have the same image under
`P_{Uᗮ} ∘L V_X` (so `y₁ - y₂ ∈ ker (P_{Uᗮ} ∘L V_X)`), then the limiting KRR predictors coincide. -/
theorem nuisanceProjection_shortingLimitKRRAmbient_eq_of_visible_eq
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (U : Submodule 𝕜 (RKHS.OfKernel K)) [CompleteSpace U]
    {m : ℕ} (s : Fin m → S) {lam : ℝ} (hlam : 0 < lam)
    {y₁ y₂ : SampleSpace H m}
    (hvis : (Uᗮ : Submodule 𝕜 (RKHS.OfKernel K)).starProjection (samplingOp K s y₁) =
      (Uᗮ : Submodule 𝕜 (RKHS.OfKernel K)).starProjection (samplingOp K s y₂)) :
    shortingLimitKRRAmbient K (fun _ ↦ U.starProjection)
        (fun _ _ ↦ starProjection_mem_effectInterval U) s y₁ hlam =
      shortingLimitKRRAmbient K (fun _ ↦ U.starProjection)
        (fun _ _ ↦ starProjection_mem_effectInterval U) s y₂ hlam := by
  set T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K := fun _ ↦ U.starProjection
  let hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1 := fun _ _ ↦ starProjection_mem_effectInterval U
  set Porth : RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K :=
    (Uᗮ : Submodule 𝕜 (RKHS.OfKernel K)).starProjection
  set Vperp : SampleSpace H m →L[𝕜] RKHS.OfKernel K := Porth ∘L samplingOp K s
  set Ginf := shortingLimitGramOp K T hT s
  have hGinf_nn := shortingLimitGramOp_nonneg K T hT s
  have hVperp_sub : Vperp (y₁ - y₂) = 0 := by
    rw [ContinuousLinearMap.comp_apply, map_sub, map_sub, hvis, sub_self]
  have hG_sub : Ginf (y₁ - y₂) = 0 := by
    have hGeq : Ginf = Vperp.adjoint ∘L Vperp :=
      nuisanceProjection_shortingLimitGramOp_eq K U s
    rw [hGeq, ContinuousLinearMap.comp_apply, hVperp_sub, map_zero]
  have hsys_diff : (Ginf + (lam : 𝕜) • (1 : SampleSpace H m →L[𝕜] SampleSpace H m))
      (((lam⁻¹ : ℝ) : 𝕜) • (y₁ - y₂)) = y₁ - y₂ := by
    rw [add_apply, smul_apply, one_apply_eq_self, map_smul, hG_sub, smul_zero, zero_add,
      smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hlam.ne', RCLike.ofReal_one, one_smul]
  have hc_diff : shortingLimitKRRCoeffs K T hT s y₁ hlam -
      shortingLimitKRRCoeffs K T hT s y₂ hlam = ((lam⁻¹ : ℝ) : 𝕜) • (y₁ - y₂) := by
    rw [shortingLimitKRRCoeffs_def, shortingLimitKRRCoeffs_def, ← map_sub]
    have hinv := congrArg (ContinuousLinearMap.resolventOp Ginf hGinf_nn hlam) hsys_diff
    rw [← ContinuousLinearMap.comp_apply, ContinuousLinearMap.resolventOp_comp_add_smul,
      one_apply_eq_self] at hinv
    exact hinv.symm
  rw [shortingLimitKRRAmbient_def, shortingLimitKRRAmbient_def,
    shortingLimit_starProjection U]
  change Vperp (shortingLimitKRRCoeffs K T hT s y₁ hlam) =
    Vperp (shortingLimitKRRCoeffs K T hT s y₂ hlam)
  rw [← sub_eq_zero, ← map_sub, hc_diff, map_smul, hVperp_sub, smul_zero]

/-- Under `T_n = P_U`, for any `g ∈ U`, `⟪f_n, g⟫_{K_0} → 0` as `n → ∞`. -/
theorem nuisanceProjection_tendsto_inner_zero
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (U : Submodule 𝕜 (RKHS.OfKernel K)) [CompleteSpace U]
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam)
    {g : RKHS.OfKernel K} (hg : g ∈ U) :
    Tendsto (fun n ↦ ⟪shortingKRRAmbient K (fun _ ↦ U.starProjection)
        (fun _ _ ↦ starProjection_mem_effectInterval U) s y hlam n, g⟫_𝕜)
      atTop (𝓝 0) :=
  tendsto_inner_shortingKRRAmbient_zero K U (fun _ ↦ U.starProjection)
    (fun _ _ ↦ starProjection_mem_effectInterval U)
    (fun _ _ ↦ by simpa using smul_starProjection_comp_eq U (1 : 𝕜))
    (fun _ hx ↦ tendsto_inner_shortingSeq_starProjection_zero U hx) s y hlam hg

/-- Under `T_n = P_U`, `K_∞` is the unique Loewner-maximal kernel among all positive kernels
`Ktilde ⪯ K` whose Radon–Nikodym contraction annihilates `U`. -/
theorem nuisanceProjection_eq_shortingLimitKernel_of_isMax
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (U : Submodule 𝕜 (RKHS.OfKernel K)) [CompleteSpace U]
    {Ktilde : Matrix S S (H →L[𝕜] H)} (hKtilde : Ktilde.PosSemidef)
    (hKle : (K - Ktilde).PosSemidef)
    (hKmax : ∀ K' : Matrix S S (H →L[𝕜] H),
      K'.PosSemidef → (K - K').PosSemidef →
      (∃ Q' : RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K,
        0 ≤ Q' ∧ Q' ≤ 1 ∧
        (∀ s t, K' s t =
          (RKHS.canonicalFeatureMap K s).adjoint ∘L Q' ∘L RKHS.canonicalFeatureMap K t) ∧
        ∀ u ∈ U, Q' u = 0) →
      (K' - Ktilde).PosSemidef → (Ktilde - K').PosSemidef)
    (hKtilde_ann : ∃ Q : RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K,
      0 ≤ Q ∧ Q ≤ 1 ∧
      (∀ s t, Ktilde s t =
        (RKHS.canonicalFeatureMap K s).adjoint ∘L Q ∘L RKHS.canonicalFeatureMap K t) ∧
      ∀ u ∈ U, Q u = 0) :
    Ktilde = shortingLimitKernel K (fun _ ↦ U.starProjection)
      (fun _ _ ↦ starProjection_mem_effectInterval U) :=
  eq_shortingLimitKernel_of_isMax_annihilating K U (fun _ ↦ U.starProjection)
    (fun _ _ ↦ starProjection_mem_effectInterval U)
    (fun _ _ ↦ by simpa using smul_starProjection_comp_eq U (1 : 𝕜))
    (fun _ hx ↦ tendsto_inner_shortingSeq_starProjection_zero U hx)
    hKtilde hKle hKmax hKtilde_ann

/-- Among all `U`-annihilating kernels `Ktilde ⪯ K`, `K_∞` assigns the smallest extended RKHS norm
(`‖g‖_{K_∞} ≤ ‖g‖_{Ktilde}`) for every `g : S → H`, and therefore `f_∞` achieves the smallest
regularized KRR objective among all elements of `RKHS.OfKernel Ktilde`. -/
theorem nuisanceProjection_extNorm_and_krrObjective_le
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (U : Submodule 𝕜 (RKHS.OfKernel K)) [CompleteSpace U]
    {Ktilde : Matrix S S (H →L[𝕜] H)} [Fact Ktilde.PosSemidef]
    {Q : RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K} (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (hQker : ∀ s t,
      Ktilde s t = (RKHS.canonicalFeatureMap K s).adjoint ∘L Q ∘L RKHS.canonicalFeatureMap K t)
    (hQU : ∀ u ∈ U, Q u = 0) :
    (∀ g : S → H,
      RKHS.extNorm (shortingLimitKernel K (fun _ ↦ U.starProjection)
        (fun _ _ ↦ starProjection_mem_effectInterval U)) g ≤
        RKHS.extNorm Ktilde g) ∧
    (∀ {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam)
      (ftilde : RKHS.OfKernel Ktilde),
      ∃ f_inf : RKHS.OfKernel (shortingLimitKernel K (fun _ ↦ U.starProjection)
        (fun _ _ ↦ starProjection_mem_effectInterval U)),
        (∀ t, f_inf t =
          shortingLimitKRRAmbient K (fun _ ↦ U.starProjection)
            (fun _ _ ↦ starProjection_mem_effectInterval U) s y hlam t) ∧
        krrObjective (𝕜 := 𝕜) s y lam f_inf ≤ krrObjective (𝕜 := 𝕜) s y lam ftilde) := by
  let hT : ∀ n ≥ 1, 0 ≤ U.starProjection ∧ U.starProjection ≤ 1 :=
    fun _ _ ↦ starProjection_mem_effectInterval U
  have hle : (shortingLimitKernel K (fun _ ↦ U.starProjection) hT - Ktilde).PosSemidef :=
    kernel_le_shortingLimitKernel_of_annihilates K U (fun _ ↦ U.starProjection) hT
      (fun _ _ ↦ by simpa using smul_starProjection_comp_eq U (1 : 𝕜))
      (fun _ hx ↦ tendsto_inner_shortingSeq_starProjection_zero U hx) hQ0 hQ1 hQker hQU
  refine ⟨fun g ↦ RKHS.extNorm_antitone_of_kernel_le hle g, fun {m} s y lam hlam ftilde ↦ ?_⟩
  set T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K := fun _ ↦ U.starProjection
  set Kinf := shortingLimitKernel K T hT
  obtain ⟨f_rep, hf_rep_coe, hf_rep_norm⟩ :=
    (RKHS.existsUnique_coe_eq_and_norm_le_of_kernel_le hle ftilde).exists
  let cinf := shortingLimitKRRCoeffs K T hT s y hlam
  let f_inf : RKHS.OfKernel Kinf :=
    ∑ i : Fin m, RKHS.kerFun (RKHS.OfKernel Kinf) (s i) (cinf.ofLp i)
  have hf_inf_apply (t : S) : f_inf t = shortingLimitKRRAmbient K T hT s y hlam t := by
    rw [← RKHS.coeCLM_apply (𝕜 := 𝕜), map_sum, Finset.sum_apply, shortingLimitKRRAmbient_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RKHS.coeCLM_apply, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel]
  have hf_inf_opt : krrObjective (𝕜 := 𝕜) s y lam f_inf ≤ krrObjective (𝕜 := 𝕜) s y lam f_rep := by
    let d := f_rep - f_inf
    have hf_eq : f_rep = f_inf + d := (add_sub_cancel f_inf f_rep).symm
    have hsample_eq (i : Fin m) : f_inf (s i) - y.ofLp i = -((lam : 𝕜) • cinf.ofLp i) := by
      have hsys := congrArg (fun v : SampleSpace H m ↦ v.ofLp i)
        (ContinuousLinearMap.apply_add_smul_resolventOp
          (shortingLimitGramOp K T hT s) (shortingLimitGramOp_nonneg K T hT s) hlam y)
      simp only [PiLp.add_apply, PiLp.smul_apply, shortingLimitGramOp_apply] at hsys
      have hc_eq : ((shortingLimitGramOp K T hT s).resolventOp
          (shortingLimitGramOp_nonneg K T hT s) hlam y) = cinf := rfl
      rw [hc_eq] at hsys
      rw [hf_inf_apply, shortingLimitKRRAmbient_apply, ← hsys]
      abel
    have hcross : (∑ i : Fin m, RCLike.re ⟪f_inf (s i) - y.ofLp i, d (s i)⟫_𝕜) +
        lam * RCLike.re ⟪f_inf, d⟫_𝕜 = 0 := by
      have h1 : (∑ i : Fin m, RCLike.re ⟪f_inf (s i) - y.ofLp i, d (s i)⟫_𝕜) =
          -(lam * ∑ i : Fin m, RCLike.re ⟪cinf.ofLp i, d (s i)⟫_𝕜) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hsample_eq i, inner_neg_left, inner_smul_left, RCLike.conj_ofReal, map_neg,
          RCLike.re_ofReal_mul]
      have h2 : RCLike.re ⟪f_inf, d⟫_𝕜 = ∑ i : Fin m, RCLike.re ⟪cinf.ofLp i, d (s i)⟫_𝕜 := by
        dsimp only [f_inf]
        rw [sum_inner, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RKHS.kerFun_inner]
      rw [h1, h2]
      ring
    have hterm_sq (i : Fin m) :
        ‖f_rep (s i) - y.ofLp i‖ ^ 2 =
          ‖f_inf (s i) - y.ofLp i‖ ^ 2 + 2 * RCLike.re ⟪f_inf (s i) - y.ofLp i, d (s i)⟫_𝕜 +
            ‖d (s i)‖ ^ 2 := by
      have hrew : f_rep (s i) - y.ofLp i = (f_inf (s i) - y.ofLp i) + d (s i) := by
        simp only [d, RKHS.coe_sub, Pi.sub_apply]
        abel
      rw [hrew, norm_add_sq (𝕜 := 𝕜)]
    have hnorm_sq : ‖f_rep‖ ^ 2 = ‖f_inf‖ ^ 2 + 2 * RCLike.re ⟪f_inf, d⟫_𝕜 + ‖d‖ ^ 2 := by
      rw [hf_eq, norm_add_sq (𝕜 := 𝕜)]
    simp only [krrObjective_def]
    simp_rw [hterm_sq, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm_sq]
    have h1 : 0 ≤ ∑ i : Fin m, ‖d (s i)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ lam * ‖d‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
    linarith
  have hf_rep_tilde :
      krrObjective (𝕜 := 𝕜) s y lam f_rep ≤ krrObjective (𝕜 := 𝕜) s y lam ftilde := by
    simp only [krrObjective_def]
    have hpts : (∑ i : Fin m, ‖f_rep (s i) - y.ofLp i‖ ^ 2) =
        ∑ i : Fin m, ‖ftilde (s i) - y.ofLp i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hf_rep_coe (s i)]
    rw [hpts]
    have hnorm : lam * ‖f_rep‖ ^ 2 ≤ lam * ‖ftilde‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hf_rep_norm 2) hlam.le
    linarith
  exact ⟨f_inf, hf_inf_apply, hf_inf_opt.trans hf_rep_tilde⟩

end KRRSpecializationAndNuisanceLimits

end Papers.arxiv_2512_04874

end
