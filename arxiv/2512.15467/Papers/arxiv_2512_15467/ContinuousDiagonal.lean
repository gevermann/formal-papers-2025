module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Müller, Yuri Tomilov, "On
   regularity of compressions and diagonals of operator functions", arXiv:2512.15467,
   https://arxiv.org/abs/2512.15467, DOI: https://doi.org/10.1112/jlms.70433. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15467.DiagonalEngine

/-!
# Continuous Orthonormal Diagonals of Operator-Valued Functions

Continuous unit-vector quadratic-form perturbations and continuous orthonormal-basis diagonalization
theorems for operator-valued functions on `[0, 1]` from Vladimir Müller and Yuri Tomilov, *On
regularity of compressions and diagonals of operator functions* (`arXiv:2512.15467`,
`continuous_parameter22.tex`), formalized on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.15467».approx_unit_diagonal_perturbation`,
  `Papers.«arxiv-2512.15467».approx_unit_diagonal_perturbation_sInf`: rank-one approximate
  unit-vector quadratic-form refinement inside `Submodule.span ℂ {v t} ⊔ M`.
- `Papers.«arxiv-2512.15467».exact_unit_diagonal_perturbation`,
  `Papers.«arxiv-2512.15467».exact_unit_diagonal_perturbation_sInf`: exact continuous unit-vector
  quadratic-form realization within `12 * √(ε / θ)` inside `Submodule.span ℂ {v t} ⊔ M`.
- `Papers.«arxiv-2512.15467».continuous_orthonormal_diagonal_of_le_infDist`,
  `Papers.«arxiv-2512.15467».continuous_orthonormal_diagonal`: non-stationary continuous
  orthonormal-basis diagonalization with equicontinuity preservation.
- `Papers.«arxiv-2512.15467».continuous_lp_infty_orthonormal_diagonal`: `ℓ^∞`-valued continuous
  orthonormal-basis diagonalization under uniform closed-disk inclusion in `W_e(A(t))`.
- `Papers.«arxiv-2512.15467».continuous_lp_infty_orthonormal_diagonal_quadCycleL2_witness`:
  intended-domain non-vacuity witness on `lp (fun _ : ℕ ↦ ℂ) 2`.

## Source correspondence

- `continuous_parameter22.tex`:
  - Section 6 (`\label{6.1}`, `lines 1561–1665`): `approx_unit_diagonal_perturbation`,
    `approx_unit_diagonal_perturbation_sInf`.
  - Section 6 (`\label{T12}`, `lines 1671–1706`): `exact_unit_diagonal_perturbation`,
    `exact_unit_diagonal_perturbation_sInf`.
  - Section 1 (`\label{diagonal_intro}`, `lines 362–378`) and Section 6 (`lines 1713–1948`):
    `continuous_orthonormal_diagonal_of_le_infDist`, `continuous_orthonormal_diagonal`.
  - Section 1 (`\label{cor_diag_intro}`, `lines 382–394`):
    `continuous_lp_infty_orthonormal_diagonal`.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace Papers.arxiv_2512_15467

/-! ### Local One-Dimensional Compression Bridges on Essential-Numerical-Range Subspaces -/

section LocalBridges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma not_finiteDimensional_of_mem_interior_essentialNumericalRange
    {T : H →L[ℂ] H} {z : ℂ} (hz : z ∈ interior T.essentialNumericalRange) :
    ¬ FiniteDimensional ℂ H := fun hfin ↦ by
  rw [T.essentialNumericalRange_eq_empty_of_finiteDimensional, interior_empty] at hz
  exact Set.notMem_empty z hz

omit [CompleteSpace H] in
private lemma sInf_infDist_frontier_le (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H))
    (d : C(Set.Icc (0 : ℝ) 1, ℂ)) (t : Set.Icc (0 : ℝ) 1) :
    sInf (Set.range fun s ↦ Metric.infDist (d s) (frontier (A s).essentialNumericalRange)) ≤
      Metric.infDist (d t) (frontier (A t).essentialNumericalRange) :=
  csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact Metric.infDist_nonneg⟩ ⟨t, rfl⟩

private lemma closedBall_subset_shifted_subspace_compression
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (d : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hd : ∀ t, d t ∈ interior (A t).essentialNumericalRange)
    {θ : ℝ} (hθ_pos : 0 < θ)
    (hθ : ∀ t, θ ≤ Metric.infDist (d t) (frontier (A t).essentialNumericalRange))
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (hWM : ∀ t,
      have : CompleteSpace M := hM.completeSpace_coe
      ((A t).compression M.subtypeL).essentialNumericalRange =
        (A t).essentialNumericalRange)
    (t : Set.Icc (0 : ℝ) 1) :
    have : CompleteSpace M := hM.completeSpace_coe
    Metric.closedBall (0 : ℂ) θ ⊆
      ((A t).compression M.subtypeL - d t • (1 : M →L[ℂ] M)).essentialNumericalRange := by
  have : CompleteSpace M := hM.completeSpace_coe
  have hball : Metric.ball (d t) θ ⊆ (A t).essentialNumericalRange :=
    Convex.ball_subset_of_le_infDist_frontier (A t).isCompact_essentialNumericalRange (hd t) (hθ t)
  have hclosedBall : Metric.closedBall (d t) θ ⊆
      ((A t).compression M.subtypeL).essentialNumericalRange := by
    rw [hWM t, ← closure_ball (d t) hθ_pos.ne']
    exact closure_minimal hball (A t).isClosed_essentialNumericalRange
  intro _ z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [ContinuousLinearMap.essentialNumericalRange_sub_smul_one]
  refine ⟨z + d t, hclosedBall ?_, add_sub_cancel_right z (d t)⟩
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
  exact hz

private lemma realize_approx_1d_essentialNumericalRange
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (d : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hd : ∀ t, d t ∈ interior (A t).essentialNumericalRange)
    {θ : ℝ} (hθ_pos : 0 < θ)
    (hθ : ∀ t, θ ≤ Metric.infDist (d t) (frontier (A t).essentialNumericalRange))
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (hWM : ∀ t,
      have : CompleteSpace M := hM.completeSpace_coe
      ((A t).compression M.subtypeL).essentialNumericalRange =
        (A t).essentialNumericalRange) :
    ∀ (N : Submodule ℂ M), IsClosed (N : Set M) → FiniteDimensional ℂ (M ⧸ N) →
      ∀ (d' : C(Set.Icc (0 : ℝ) 1, ℂ)),
        (∀ t, ‖d' t - d t‖ < θ) →
        (∀ t, (∀ x : H, (⟪x, A t x⟫_ℂ).im = 0) → (d t).im = 0 → (d' t).im = 0) →
        ∀ η > 0, ∃ r : C(Set.Icc (0 : ℝ) 1, M),
          (∀ t, r t ∈ N) ∧ (∀ t, ‖r t‖ = 1) ∧
          (∀ t, ‖⟪(r t : H), A t (r t : H)⟫_ℂ - d' t‖ ≤ η) := by
  have : CompleteSpace M := hM.completeSpace_coe
  intro N hN hN_codim d' hd'_lt _ η hη
  let B_M : C(Set.Icc (0 : ℝ) 1, M →L[ℂ] M) :=
    ⟨fun t ↦ (A t).compression M.subtypeL - d t • (1 : M →L[ℂ] M), by
      simp_rw [ContinuousLinearMap.compression_def]
      exact (continuous_const.clm_comp (A.continuous.clm_comp continuous_const)).sub
        (d.continuous.smul continuous_const)⟩
  have hBM_we : ∀ t, (0 : ℂ) ∈ interior (B_M t).essentialNumericalRange ∧
      θ ≤ Metric.infDist (0 : ℂ) (frontier (B_M t).essentialNumericalRange) := fun t ↦
    closedBall_subset_essentialNumericalRange_imp hθ_pos
      (closedBall_subset_shifted_subspace_compression A d hd hθ_pos hθ M hM hWM t)
  let D : C(Set.Icc (0 : ℝ) 1, ℂ →L[ℂ] ℂ) :=
    ⟨fun t ↦ (d' t - d t) • (1 : ℂ →L[ℂ] ℂ),
      (d'.continuous.sub d.continuous).smul continuous_const⟩
  have h1_le : ‖(1 : ℂ →L[ℂ] ℂ)‖ ≤ 1 :=
    (1 : ℂ →L[ℂ] ℂ).opNorm_le_bound zero_le_one fun z ↦ by simp
  have hD_lt : ∀ t, ‖D t‖ < Metric.infDist (0 : ℂ) (frontier (B_M t).essentialNumericalRange) :=
    fun t ↦ by
      have hle : ‖D t‖ ≤ ‖d' t - d t‖ := by
        change ‖(d' t - d t) • (1 : ℂ →L[ℂ] ℂ)‖ ≤ ‖d' t - d t‖
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) h1_le
      exact (hle.trans_lt (hd'_lt t)).trans_le (hBM_we t).2
  obtain ⟨V, hV_iso, -, hV_span, hV_err⟩ :=
    approx_finiteDim_compression_lip B_M (fun t ↦ (hBM_we t).1) D hD_lt hη N hN
  let r : C(Set.Icc (0 : ℝ) 1, M) :=
    ⟨fun t ↦ V t (1 : ℂ), (ContinuousLinearMap.apply ℂ M (1 : ℂ)).continuous.comp V.continuous⟩
  refine ⟨r, fun t ↦ hV_span.1 (apply_mem_closedSpanOpRange V t (1 : ℂ)), fun t ↦ ?_, fun t ↦ ?_⟩
  · change ‖V t (1 : ℂ)‖ = 1
    rw [(hV_iso t).norm_map_of_map_zero (map_zero _), norm_one]
  · have hr1 : ‖r t‖ = 1 := by
      change ‖V t (1 : ℂ)‖ = 1
      rw [(hV_iso t).norm_map_of_map_zero (map_zero _), norm_one]
    have hpair : ⟪(1 : ℂ), ((B_M t).compression (V t) - D t) (1 : ℂ)⟫_ℂ =
        ⟪(r t : H), A t (r t : H)⟫_ℂ - d' t := by
      rw [sub_apply, inner_sub_right, (B_M t).inner_compression_apply]
      change ⟪r t, ((A t).compression M.subtypeL - d t • (1 : M →L[ℂ] M)) (r t)⟫_ℂ -
        ⟪(1 : ℂ), ((d' t - d t) • (1 : ℂ →L[ℂ] ℂ)) (1 : ℂ)⟫_ℂ = _
      rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
        (A t).inner_compression_apply, inner_self_eq_norm_sq_to_K, hr1, smul_apply,
        one_apply_eq_self, RCLike.inner_apply]
      simp
    rw [← hpair]
    have hb1 := norm_inner_le_norm (𝕜 := ℂ) (1 : ℂ) (((B_M t).compression (V t) - D t) (1 : ℂ))
    have hb2 := ((B_M t).compression (V t) - D t).le_opNorm (1 : ℂ)
    rw [norm_one, one_mul] at hb1
    rw [norm_one, mul_one] at hb2
    exact hb1.trans (hb2.trans (hV_err t))

private lemma realize_exact_1d_essentialNumericalRange
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (d : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hd : ∀ t, d t ∈ interior (A t).essentialNumericalRange)
    {θ : ℝ} (hθ_pos : 0 < θ)
    (hθ : ∀ t, θ ≤ Metric.infDist (d t) (frontier (A t).essentialNumericalRange))
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (hWM : ∀ t,
      have : CompleteSpace M := hM.completeSpace_coe
      ((A t).compression M.subtypeL).essentialNumericalRange =
        (A t).essentialNumericalRange)
    {δ_d : ℝ → ℝ} (hδ_d : HasModulusOfContinuity d δ_d) :
    ∀ (N : Submodule ℂ M), IsClosed (N : Set M) → FiniteDimensional ℂ (M ⧸ N) →
      ∃ u : C(Set.Icc (0 : ℝ) 1, M),
        (∀ t, u t ∈ N) ∧ (∀ t, ‖u t‖ = 1) ∧
        (∀ t, ⟪(u t : H), A t (u t : H)⟫_ℂ = d t) ∧
        HasModulusOfContinuity (fun t ↦ (u t : H))
          (t5Modulus θ (fun s ↦ A.modulusOfContinuity s + δ_d s) (fun _ ↦ 0)) := by
  have : CompleteSpace M := hM.completeSpace_coe
  intro N hN hN_codim
  let B_M : C(Set.Icc (0 : ℝ) 1, M →L[ℂ] M) :=
    ⟨fun t ↦ (A t).compression M.subtypeL - d t • (1 : M →L[ℂ] M), by
      simp_rw [ContinuousLinearMap.compression_def]
      exact (continuous_const.clm_comp (A.continuous.clm_comp continuous_const)).sub
        (d.continuous.smul continuous_const)⟩
  let δ_BM : ℝ → ℝ := fun s ↦ A.modulusOfContinuity s + δ_d s
  have hδA := hasModulusOfContinuity_modulusOfContinuity A
  have hδBM_mod : IsModulusOfContinuity δ_BM :=
    ⟨fun s hs ↦ add_nonneg (hδA.1.nonneg hs) (hδ_d.1.nonneg hs),
      fun _ hs₁ _ _ hle ↦ add_le_add (hδA.1.mono hs₁ hle) (hδ_d.1.mono hs₁ hle),
      by simp [δ_BM, hδ_d.1.map_zero],
      by simpa [δ_BM] using hδA.1.tendsto_zero.add hδ_d.1.tendsto_zero⟩
  have h1M_le : ‖(1 : M →L[ℂ] M)‖ ≤ 1 :=
    (1 : M →L[ℂ] M).opNorm_le_bound zero_le_one fun m ↦ by simp
  have hBM_mod : HasModulusOfContinuity B_M δ_BM := by
    refine ⟨hδBM_mod, fun t s ↦ ?_⟩
    rw [dist_eq_norm]
    have hrew : B_M t - B_M s =
        (A t - A s).compression M.subtypeL - (d t - d s) • (1 : M →L[ℂ] M) := by
      ext m
      simp only [B_M, ContinuousMap.coe_mk, sub_apply, smul_apply, one_apply_eq_self,
        ContinuousLinearMap.compression_def, ContinuousLinearMap.comp_apply, map_sub, sub_smul]
      abel
    rw [hrew]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (opNorm_compression_le_of_isometry (A t - A s) M.subtypeₗᵢ.isometry).trans
        (by rw [← dist_eq_norm]; exact hδA.dist_le t s)
    · rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) h1M_le).trans
        (by rw [← dist_eq_norm]; exact hδ_d.dist_le t s)
  let D₀ : C(Set.Icc (0 : ℝ) 1, ℂ →L[ℂ] ℂ) := 0
  have hD₀_mod : HasModulusOfContinuity D₀ (fun _ ↦ 0) :=
    ⟨isModulusOfContinuity_zero, fun _ _ ↦ by simp [D₀]⟩
  have hW : ∀ t, Metric.closedBall (0 : ℂ) (‖D₀ t‖ + θ) ⊆ (B_M t).essentialNumericalRange :=
    fun t ↦ by
      simpa [D₀, B_M] using
        closedBall_subset_shifted_subspace_compression A d hd hθ_pos hθ M hM hWM t
  obtain ⟨V, hV_iso, hV_span, hV_mod, hV_comp⟩ :=
    finiteDim_continuous_compression_of_modulus B_M D₀ hθ_pos hW N hN hBM_mod hD₀_mod
  let u : C(Set.Icc (0 : ℝ) 1, M) :=
    ⟨fun t ↦ V t (1 : ℂ), (ContinuousLinearMap.apply ℂ M (1 : ℂ)).continuous.comp V.continuous⟩
  refine ⟨u, fun t ↦ hV_span (apply_mem_closedSpanOpRange V t (1 : ℂ)), fun t ↦ ?_, fun t ↦ ?_,
    ⟨hV_mod.1, fun t s ↦ ?_⟩⟩
  · change ‖V t (1 : ℂ)‖ = 1
    rw [(hV_iso t).norm_map_of_map_zero (map_zero _), norm_one]
  · have hu1 : ‖u t‖ = 1 := by
      change ‖V t (1 : ℂ)‖ = 1
      rw [(hV_iso t).norm_map_of_map_zero (map_zero _), norm_one]
    have h0 : ⟪(1 : ℂ), (B_M t).compression (V t) (1 : ℂ)⟫_ℂ = 0 := by
      rw [hV_comp t]; simp [D₀]
    rw [(B_M t).inner_compression_apply] at h0
    change ⟪u t, ((A t).compression M.subtypeL - d t • (1 : M →L[ℂ] M)) (u t)⟫_ℂ = 0 at h0
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
      (A t).inner_compression_apply, inner_self_eq_norm_sq_to_K, hu1] at h0
    simp only [RCLike.ofReal_one, one_pow, mul_one, sub_eq_zero] at h0
    exact h0
  · rw [dist_eq_norm]
    change ‖(V t (1 : ℂ) : H) - (V s (1 : ℂ) : H)‖ ≤ _
    rw [← Submodule.coe_sub, Submodule.norm_coe, ← sub_apply]
    exact ((V t - V s).le_opNorm (1 : ℂ)).trans
      (by rw [norm_one, mul_one, ← dist_eq_norm]; exact hV_mod.dist_le t s)

end LocalBridges

/-! ### Perturbation and Exact Realization of Unit-Vector Quadratic Forms -/

section UnitVectorPerturbations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Approximate unit-vector quadratic-form perturbation inside `Submodule.span ℂ {v t} ⊔ M` when
the compression of `A(t)` to a closed subspace `M` preserves `essentialNumericalRange`. -/
theorem approx_unit_diagonal_perturbation
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (d : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hd : ∀ t, d t ∈ interior (A t).essentialNumericalRange)
    {θ : ℝ} (hθ : ∀ t, θ ≤ Metric.infDist (d t) (frontier (A t).essentialNumericalRange))
    {ε : ℝ} (hε : 0 < ε) (hεθ : ε < θ)
    (v : C(Set.Icc (0 : ℝ) 1, H)) (hv_unit : ∀ t, ‖v t‖ = 1)
    (hv_err : ∀ t, ‖⟪v t, A t (v t)⟫_ℂ - d t‖ ≤ ε)
    {ε' : ℝ} (hε' : 0 < ε')
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (hWM : ∀ t,
      have : CompleteSpace M := hM.completeSpace_coe
      ((A t).compression M.subtypeL).essentialNumericalRange =
        (A t).essentialNumericalRange) :
    ∃ v_tilde : C(Set.Icc (0 : ℝ) 1, H),
      (∀ t, ‖v_tilde t‖ = 1) ∧
      (∀ t, ‖⟪v_tilde t, A t (v_tilde t)⟫_ℂ - d t‖ ≤ ε') ∧
      (∀ t, ‖v_tilde t - v t‖ ≤ 3 * Real.sqrt (ε / θ)) ∧
      (∀ t, v_tilde t ∈ Submodule.span ℂ {v t} ⊔ M) := by
  have : CompleteSpace M := hM.completeSpace_coe
  have : FiniteDimensional ℂ (M ⧸ (⊤ : Submodule ℂ M)) := inferInstance
  obtain ⟨v_tilde, h1, h2, h3, h4⟩ := approx_unit_diagonal_of_realize A d hε hεθ hε' v hv_unit
    hv_err M hM ⊤ isClosed_univ
    (realize_approx_1d_essentialNumericalRange A d hd (hε.trans hεθ) hθ M hM hWM)
  refine ⟨v_tilde, h1, h2, h3, fun t ↦ ?_⟩
  simpa [Submodule.map_top, Submodule.range_subtype] using h4 t

/-- Specialization of `approx_unit_diagonal_perturbation` with `θ` set to the infimum of
`Metric.infDist (d t) (frontier (A t).essentialNumericalRange)` over `t ∈ [0, 1]`. -/
theorem approx_unit_diagonal_perturbation_sInf
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (d : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hd : ∀ t, d t ∈ interior (A t).essentialNumericalRange)
    {ε : ℝ} (hε : 0 < ε)
    (hεθ : ε < sInf (Set.range fun t ↦
      Metric.infDist (d t) (frontier (A t).essentialNumericalRange)))
    (v : C(Set.Icc (0 : ℝ) 1, H)) (hv_unit : ∀ t, ‖v t‖ = 1)
    (hv_err : ∀ t, ‖⟪v t, A t (v t)⟫_ℂ - d t‖ ≤ ε)
    {ε' : ℝ} (hε' : 0 < ε')
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (hWM : ∀ t,
      have : CompleteSpace M := hM.completeSpace_coe
      ((A t).compression M.subtypeL).essentialNumericalRange =
        (A t).essentialNumericalRange) :
    let θ := sInf (Set.range fun t ↦
      Metric.infDist (d t) (frontier (A t).essentialNumericalRange))
    ∃ v_tilde : C(Set.Icc (0 : ℝ) 1, H),
      (∀ t, ‖v_tilde t‖ = 1) ∧
      (∀ t, ‖⟪v_tilde t, A t (v_tilde t)⟫_ℂ - d t‖ ≤ ε') ∧
      (∀ t, ‖v_tilde t - v t‖ ≤ 3 * Real.sqrt (ε / θ)) ∧
      (∀ t, v_tilde t ∈ Submodule.span ℂ {v t} ⊔ M) :=
  approx_unit_diagonal_perturbation A d hd (sInf_infDist_frontier_le A d) hε hεθ v hv_unit
    hv_err hε' M hM hWM

/-- Exact continuous unit-vector quadratic-form perturbation within `12 * √(ε / θ)` inside
`Submodule.span ℂ {v t} ⊔ M` when the compression of `A(t)` to `M` preserves
`essentialNumericalRange`. -/
theorem exact_unit_diagonal_perturbation
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (d : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hd : ∀ t, d t ∈ interior (A t).essentialNumericalRange)
    {θ : ℝ} (hθ : ∀ t, θ ≤ Metric.infDist (d t) (frontier (A t).essentialNumericalRange))
    {ε : ℝ} (hε : 0 < ε) (hεθ : ε < θ)
    (v : C(Set.Icc (0 : ℝ) 1, H)) (hv_unit : ∀ t, ‖v t‖ = 1)
    (hv_err : ∀ t, ‖⟪v t, A t (v t)⟫_ℂ - d t‖ ≤ ε)
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (hWM : ∀ t,
      have : CompleteSpace M := hM.completeSpace_coe
      ((A t).compression M.subtypeL).essentialNumericalRange =
        (A t).essentialNumericalRange) :
    ∃ u : C(Set.Icc (0 : ℝ) 1, H),
      (∀ t, ‖u t‖ = 1) ∧
      (∀ t, ⟪u t, A t (u t)⟫_ℂ = d t) ∧
      (∀ t, ‖u t - v t‖ ≤ 12 * Real.sqrt (ε / θ)) ∧
      (∀ t, u t ∈ Submodule.span ℂ {v t} ⊔ M) := by
  have : CompleteSpace M := hM.completeSpace_coe
  have : FiniteDimensional ℂ (M ⧸ (⊤ : Submodule ℂ M)) := inferInstance
  obtain ⟨u, h1, h2, h3, h4⟩ := exact_unit_diagonal_of_realize A d hε hεθ v hv_unit hv_err
    M hM ⊤ isClosed_univ
    (realize_approx_1d_essentialNumericalRange A d hd (hε.trans hεθ) hθ M hM hWM)
  refine ⟨u, h1, h2, h3, fun t ↦ ?_⟩
  simpa [Submodule.map_top, Submodule.range_subtype] using h4 t

/-- Specialization of `exact_unit_diagonal_perturbation` with `θ` set to the infimum of
`Metric.infDist (d t) (frontier (A t).essentialNumericalRange)` over `t ∈ [0, 1]`. -/
theorem exact_unit_diagonal_perturbation_sInf
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (d : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hd : ∀ t, d t ∈ interior (A t).essentialNumericalRange)
    {ε : ℝ} (hε : 0 < ε)
    (hεθ : ε < sInf (Set.range fun t ↦
      Metric.infDist (d t) (frontier (A t).essentialNumericalRange)))
    (v : C(Set.Icc (0 : ℝ) 1, H)) (hv_unit : ∀ t, ‖v t‖ = 1)
    (hv_err : ∀ t, ‖⟪v t, A t (v t)⟫_ℂ - d t‖ ≤ ε)
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (hWM : ∀ t,
      have : CompleteSpace M := hM.completeSpace_coe
      ((A t).compression M.subtypeL).essentialNumericalRange =
        (A t).essentialNumericalRange) :
    let θ := sInf (Set.range fun t ↦
      Metric.infDist (d t) (frontier (A t).essentialNumericalRange))
    ∃ u : C(Set.Icc (0 : ℝ) 1, H),
      (∀ t, ‖u t‖ = 1) ∧
      (∀ t, ⟪u t, A t (u t)⟫_ℂ = d t) ∧
      (∀ t, ‖u t - v t‖ ≤ 12 * Real.sqrt (ε / θ)) ∧
      (∀ t, u t ∈ Submodule.span ℂ {v t} ⊔ M) :=
  exact_unit_diagonal_perturbation A d hd (sInf_infDist_frontier_le A d) hε hεθ v hv_unit
    hv_err M hM hWM

end UnitVectorPerturbations

/-! ### Continuous Orthonormal-Basis Diagonalization Theorems -/

section ContinuousOrthonormalDiagonals

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- Continuous orthonormal-basis diagonalization on a separable complex Hilbert space under an
explicit uniform positive lower bound `0 < θ ≤ infDist (d n t) (frontier W_e(A t))`, preserving
equicontinuity from `d` to `v`. -/
theorem continuous_orthonormal_diagonal_of_le_infDist
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (d : ℕ → C(Set.Icc (0 : ℝ) 1, ℂ))
    (hd : ∀ n t, d n t ∈ interior (A t).essentialNumericalRange)
    {θ : ℝ} (hθ_pos : 0 < θ)
    (hθ : ∀ n t, θ ≤ Metric.infDist (d n t) (frontier (A t).essentialNumericalRange)) :
    ∃ v : ℕ → C(Set.Icc (0 : ℝ) 1, H),
      (∀ t, Orthonormal ℂ (fun n ↦ v n t)) ∧
      (∀ t, (Submodule.span ℂ (Set.range fun n ↦ v n t)).topologicalClosure = ⊤) ∧
      (∃ b : Set.Icc (0 : ℝ) 1 → HilbertBasis ℕ ℂ H, ∀ t n, b t n = v n t) ∧
      (∀ n t, ⟪v n t, A t (v n t)⟫_ℂ = d n t) ∧
      (Equicontinuous (fun n t ↦ d n t) → Equicontinuous (fun n t ↦ v n t)) := by
  have hinf : ¬ FiniteDimensional ℂ H :=
    not_finiteDimensional_of_mem_interior_essentialNumericalRange
      (hd 0 ⟨0, le_rfl, zero_le_one⟩)
  have hd_le : ∀ n t, ‖d n t‖ ≤ ‖A t‖ := fun n t ↦
    (A t).norm_le_opNorm_of_mem_essentialNumericalRange (interior_subset (hd n t))
  obtain ⟨M, hM, hM_ortho, hWM⟩ := exists_orthogonal_subspaces_essentialNumericalRange_eq A
  exact continuous_orthonormal_diagonal_of_local hinf A d hd_le hθ_pos M hM hM_ortho
    (fun δ ↦ t5Modulus θ (fun s ↦ A.modulusOfContinuity s + δ s) (fun _ ↦ 0))
    (fun _ ↦ isModulusOfContinuity_t5Modulus _ _ _)
    (fun k {_} hδ_d N hN hN_codim ↦ by
      have : CompleteSpace (M k) := (hM k).completeSpace_coe
      exact realize_exact_1d_essentialNumericalRange A (d k) (hd k) hθ_pos (hθ k) (M k) (hM k)
        (hWM k) hδ_d N hN hN_codim)
    (fun k N hN hN_codim ↦ by
      have : CompleteSpace (M k) := (hM k).completeSpace_coe
      exact realize_approx_1d_essentialNumericalRange A (d k) (hd k) hθ_pos (hθ k) (M k) (hM k)
        (hWM k) N hN hN_codim)

/-- Non-stationary Herrero-type continuous orthonormal-basis diagonalization theorem: if every
`d n t` lies in `interior (A t).essentialNumericalRange` and the infimum of distances to
`frontier (A t).essentialNumericalRange` over `n : ℕ` and `t ∈ [0, 1]` is strictly positive, then
there exist continuous curves `v n : C(Set.Icc (0 : ℝ) 1, H)` forming an orthonormal basis of `H`
at every `t ∈ [0, 1]` with `⟪v n t, A t (v n t)⟫_ℂ = d n t`, and equicontinuity of `d` implies
equicontinuity of `v`. -/
theorem continuous_orthonormal_diagonal
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H)) (d : ℕ → C(Set.Icc (0 : ℝ) 1, ℂ))
    (hd : ∀ n t, d n t ∈ interior (A t).essentialNumericalRange)
    (hinf_pos : 0 < ⨅ (n : ℕ) (t : Set.Icc (0 : ℝ) 1),
      Metric.infDist (d n t) (frontier (A t).essentialNumericalRange)) :
    ∃ v : ℕ → C(Set.Icc (0 : ℝ) 1, H),
      (∀ t, Orthonormal ℂ (fun n ↦ v n t)) ∧
      (∀ t, (Submodule.span ℂ (Set.range fun n ↦ v n t)).topologicalClosure = ⊤) ∧
      (∃ b : Set.Icc (0 : ℝ) 1 → HilbertBasis ℕ ℂ H, ∀ t n, b t n = v n t) ∧
      (∀ n t, ⟪v n t, A t (v n t)⟫_ℂ = d n t) ∧
      (Equicontinuous (fun n t ↦ d n t) → Equicontinuous (fun n t ↦ v n t)) := by
  refine continuous_orthonormal_diagonal_of_le_infDist A d hd hinf_pos fun n t ↦ ?_
  have h1 : (⨅ (m : ℕ) (s : Set.Icc (0 : ℝ) 1),
      Metric.infDist (d m s) (frontier (A s).essentialNumericalRange)) ≤
      ⨅ s : Set.Icc (0 : ℝ) 1,
        Metric.infDist (d n s) (frontier (A s).essentialNumericalRange) :=
    ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact Real.iInf_nonneg fun _ ↦ Metric.infDist_nonneg⟩ n
  have h2 : (⨅ s : Set.Icc (0 : ℝ) 1,
      Metric.infDist (d n s) (frontier (A s).essentialNumericalRange)) ≤
      Metric.infDist (d n t) (frontier (A t).essentialNumericalRange) :=
    ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact Metric.infDist_nonneg⟩ t
  exact h1.trans h2

/-- Continuous `ℓ^∞`-valued orthonormal-basis diagonalization: if `d : C([0, 1], ℓ^∞(ℕ, ℂ))` and
`Metric.closedBall 0 (‖d t‖ + θ) ⊆ (A t).essentialNumericalRange` for all `t ∈ [0, 1]` with
`θ > 0`, then there exists `v : C([0, 1], ℓ^∞(ℕ, H))` whose coordinates at every `t` form an
orthonormal basis of `H` satisfying `⟪v t n, A t (v t n)⟫_ℂ = d t n`. -/
theorem continuous_lp_infty_orthonormal_diagonal
    (A : C(Set.Icc (0 : ℝ) 1, H →L[ℂ] H))
    (d : C(Set.Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ ℂ) ∞))
    {θ : ℝ} (hθ : 0 < θ)
    (hW : ∀ t, Metric.closedBall (0 : ℂ) (‖d t‖ + θ) ⊆ (A t).essentialNumericalRange) :
    ∃ v : C(Set.Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ H) ∞),
      (∀ t, Orthonormal ℂ (fun n ↦ v t n)) ∧
      (∀ t, (Submodule.span ℂ (Set.range fun n ↦ v t n)).topologicalClosure = ⊤) ∧
      (∀ n t, ⟪v t n, A t (v t n)⟫_ℂ = d t n) := by
  have hd_coord_lip : ∀ (n : ℕ) (t s : Set.Icc (0 : ℝ) 1),
      dist (d t n) (d s n) ≤ dist (d t) (d s) := fun n t s ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact lp.norm_apply_le_norm (by simp) (d t - d s) n
  let d_seq : ℕ → C(Set.Icc (0 : ℝ) 1, ℂ) := fun n ↦
    ⟨fun t ↦ d t n, continuous_iff_continuousAt.mpr fun t₀ ↦ by
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hstep⟩ := Metric.continuousAt_iff.mp d.continuous.continuousAt ε hε
      exact ⟨δ, hδ, fun {t} ht ↦ (hd_coord_lip n t t₀).trans_lt (hstep ht)⟩⟩
  have hball_sub : ∀ n t,
      Metric.closedBall (d_seq n t) θ ⊆ (A t).essentialNumericalRange := fun n t z hz ↦ by
    refine hW t ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hd_le : ‖d t n‖ ≤ ‖d t‖ := lp.norm_apply_le_norm (by simp) (d t) n
    have htri : ‖z‖ ≤ ‖z - d t n‖ + ‖d t n‖ := by
      simpa using norm_add_le (z - d t n) (d t n)
    change ‖z - d t n‖ ≤ θ at hz
    linarith
  have hd_int : ∀ n t, d_seq n t ∈ interior (A t).essentialNumericalRange := fun n t ↦
    interior_maximal (Metric.ball_subset_closedBall.trans (hball_sub n t))
      Metric.isOpen_ball (Metric.mem_ball_self hθ)
  have hd_dist : ∀ n t,
      θ ≤ Metric.infDist (d_seq n t) (frontier (A t).essentialNumericalRange) := fun n t ↦ by
    rw [← Convex.infDist_compl_eq_infDist_frontier (A t).isCompact_essentialNumericalRange
      (hd_int n t)]
    have hcompl_ne : (A t).essentialNumericalRangeᶜ.Nonempty := by
      refine ⟨((‖A t‖ + 1 : ℝ) : ℂ), fun hm ↦ ?_⟩
      have hle := (A t).norm_le_opNorm_of_mem_essentialNumericalRange hm
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
      linarith
    refine (Metric.le_infDist hcompl_ne).mpr fun w hw ↦ ?_
    by_contra hlt; push Not at hlt
    exact hw (hball_sub n t (Metric.mem_closedBall'.mpr hlt.le))
  have hd_equi : Equicontinuous (fun n t ↦ d_seq n t) := by
    refine equicontinuous_of_isEquicontinuousWith
      (δ := d.modulusOfContinuity) ⟨isModulusOfContinuity_modulusOfContinuity d, fun n t s ↦ ?_⟩
    exact (hd_coord_lip n t s).trans ((hasModulusOfContinuity_modulusOfContinuity d).dist_le t s)
  obtain ⟨w, hw_orth, hw_dense, -, hw_quad, hw_equi_imp⟩ :=
    continuous_orthonormal_diagonal_of_le_infDist A d_seq hd_int hθ hd_dist
  have hw_equi : Equicontinuous (fun n t ↦ w n t) := hw_equi_imp hd_equi
  let v_raw : Set.Icc (0 : ℝ) 1 → lp (fun _ : ℕ ↦ H) ∞ := fun t ↦
    ⟨fun n ↦ w n t, memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; exact ((hw_orth t).1 n).le⟩⟩
  have hv_cont : Continuous v_raw := by
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hstep⟩ := Metric.equicontinuousAt_iff.mp (hw_equi t₀) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
    rw [dist_eq_norm]
    refine (lp.norm_le_of_forall_le (half_pos hε).le fun n ↦ ?_).trans_lt (by linarith)
    change ‖w n t - w n t₀‖ ≤ ε / 2
    rw [← dist_eq_norm, dist_comm]
    exact (hstep t ht n).le
  exact ⟨⟨v_raw, hv_cont⟩, hw_orth, hw_dense, hw_quad⟩

end ContinuousOrthonormalDiagonals

/-! ### Intended-Domain Non-Vacuity Witness on `ℓ²(ℕ, ℂ)` -/

section Witness

local instance instSeparableSpace_l2_nat_diag :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := lp.separableSpace (by norm_num)

private lemma closedBall_two_subset_four_quadCycleL2 :
    Metric.closedBall (0 : ℂ) 2 ⊆
      ((4 : ℂ) • ContinuousLinearMap.quadCycleL2).essentialNumericalRange := by
  have hclosed_half : Metric.closedBall (0 : ℂ) (1 / 2) ⊆
      ContinuousLinearMap.quadCycleL2.essentialNumericalRange := by
    rw [← closure_ball (0 : ℂ) (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    exact closure_minimal ball_half_subset_quadCycleL2_essentialNumericalRange
      ContinuousLinearMap.quadCycleL2.isClosed_essentialNumericalRange
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [ContinuousLinearMap.essentialNumericalRange_smul]
  refine ⟨z / 4, hclosed_half ?_, by ring⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_ofNat]
  linarith

/-- Intended-domain non-vacuity witness on `lp (fun _ : ℕ ↦ ℂ) 2`: the operator family
`A(t) = 4 • quadCycleL2` admits a non-constant `ℓ^∞`-continuous orthonormal-basis diagonalization
realizing `d_n(t) = t * (-1)^n` for all `n : ℕ` and `t ∈ [0, 1]`. -/
theorem continuous_lp_infty_orthonormal_diagonal_quadCycleL2_witness :
    let H₂ := lp (fun _ : ℕ ↦ ℂ) 2
    let A : C(Set.Icc (0 : ℝ) 1, H₂ →L[ℂ] H₂) :=
      ContinuousMap.const _ ((4 : ℂ) • ContinuousLinearMap.quadCycleL2)
    let d₀ : lp (fun _ : ℕ ↦ ℂ) ∞ :=
      ⟨fun n ↦ (-1 : ℂ) ^ n, memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; simp⟩⟩
    let d : C(Set.Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ ℂ) ∞) :=
      ⟨fun t ↦ ((t : ℝ) : ℂ) • d₀,
        (Complex.ofRealCLM.continuous.comp continuous_subtype_val).smul continuous_const⟩
    (∀ t, Metric.closedBall (0 : ℂ) (‖d t‖ + 1) ⊆ (A t).essentialNumericalRange) ∧
      ∃ v : C(Set.Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ H₂) ∞),
        (∀ t, Orthonormal ℂ (fun n ↦ v t n)) ∧
        (∀ t, (Submodule.span ℂ (Set.range fun n ↦ v t n)).topologicalClosure = ⊤) ∧
        (∀ n t, ⟪v t n, A t (v t n)⟫_ℂ = ((t : ℝ) : ℂ) * (-1 : ℂ) ^ n) ∧
        v ⟨1, zero_le_one, le_rfl⟩ ≠ v ⟨0, le_rfl, zero_le_one⟩ := by
  let H₂ := lp (fun _ : ℕ ↦ ℂ) 2
  let A : C(Set.Icc (0 : ℝ) 1, H₂ →L[ℂ] H₂) :=
    ContinuousMap.const _ ((4 : ℂ) • ContinuousLinearMap.quadCycleL2)
  let d₀ : lp (fun _ : ℕ ↦ ℂ) ∞ :=
    ⟨fun n ↦ (-1 : ℂ) ^ n, memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; simp⟩⟩
  let d : C(Set.Icc (0 : ℝ) 1, lp (fun _ : ℕ ↦ ℂ) ∞) :=
    ⟨fun t ↦ ((t : ℝ) : ℂ) • d₀,
      (Complex.ofRealCLM.continuous.comp continuous_subtype_val).smul continuous_const⟩
  have hd₀_le : ‖d₀‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun n ↦ by simp [d₀]
  have hW : ∀ t, Metric.closedBall (0 : ℂ) (‖d t‖ + 1) ⊆ (A t).essentialNumericalRange :=
    fun t ↦ by
      have hdt_le : ‖d t‖ ≤ 1 := by
        change ‖((t : ℝ) : ℂ) • d₀‖ ≤ 1
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
        exact (mul_le_mul_of_nonneg_left hd₀_le t.2.1).trans (by linarith [t.2.2])
      exact (Metric.closedBall_subset_closedBall (by linarith)).trans
        closedBall_two_subset_four_quadCycleL2
  obtain ⟨v, hv_orth, hv_dense, hv_quad⟩ :=
    continuous_lp_infty_orthonormal_diagonal A d zero_lt_one hW
  refine ⟨hW, v, hv_orth, hv_dense, hv_quad, fun heq ↦ ?_⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have h1 := hv_quad 0 t₁
  have h0 := hv_quad 0 t₀
  have hv_eq0 : v t₁ 0 = v t₀ 0 := congrArg (fun x : lp (fun _ : ℕ ↦ H₂) ∞ ↦ x 0) heq
  have hA_eq : A t₁ = A t₀ := rfl
  rw [hv_eq0, hA_eq, h0] at h1
  have h00 : (d t₀) 0 = 0 := by
    have : d t₀ = 0 := (Complex.coe_smul (0 : ℝ) d₀).trans (zero_smul ℝ d₀)
    rw [this]; rfl
  have h10 : (d t₁) 0 = 1 := by
    have : d t₁ = d₀ := (Complex.coe_smul (1 : ℝ) d₀).trans (one_smul ℝ d₀)
    rw [this]; simp [d₀]
  rw [h00, h10] at h1
  exact zero_ne_one h1

end Witness

end Papers.arxiv_2512_15467
