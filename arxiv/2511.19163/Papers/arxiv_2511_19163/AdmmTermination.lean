module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanqin Nie, Kai Tu, Minglu Ye, Shuqin Sun,
   "A double iteratively reweighted algorithm for solving group sparse nonconvex optimization
   models", arXiv:2511.19163 (v1), https://arxiv.org/abs/2511.19163. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19163.SubproblemUpdates

/-!
# Finite-Step Subproblem Termination of Algorithm 2 and Global Well-Definedness of Algorithm 1

This module formalizes the final part of Section 3.1 ("Subproblem computation") of Wanqin Nie, Kai
Tu, Minglu Ye, and Shuqin Sun, *"A double iteratively reweighted algorithm for solving group sparse
nonconvex optimization models"*, `arXiv:2511.19163v1`, under standard Lean axioms. It proves global
primal–dual convergence of Algorithm 2, Theorem 1 on eventual satisfaction of the inexact
subproblem criteria (13)–(15) both under explicit semi-proximal positive semidefiniteness and
directly at the Remark 2 parameter `ρ = L̄ β`, constructs a genuine model counterexample
refuting literal Theorem 1 under `0 < ρ` alone without positive semidefiniteness, and establishes
global well-definedness of Algorithm 1 (`exists_isGirRun`).

## Source correspondence & errata

- Theorem 1 & Algorithm 1 existence (`\label{Theoremforsubproblemkkt}`, `main.tex:552-553,624-680`):
  `neg_smul_sub_girProxOp_mem_girOptimalitySet`, `tendsto_of_isGirAdmmRun_of_sigma_pos`,
  `tendsto_of_isGirAdmmRun`, `eventually_isGirSubproblemApprox_succ_of_sigma_pos`,
  `eventually_isGirSubproblemApprox_succ_of_isGirAdmmRun`,
  `eventually_isGirSubproblemApprox_of_isGirAdmmRun`,
  `eventually_isGirSubproblemApprox_of_isSigmaNonDegenerate`,
  `eventually_isGirSubproblemApprox_of_le_girSigma`,
  `eventually_isGirSubproblemApprox_of_rho_eq_barL_mul`,
  `eventually_isGirSubproblemApprox_of_rho_eq_barL_mul_of_isSigmaNonDegenerate`,
  `eventually_isGirSubproblemApprox_of_rho_eq_barL_mul_of_le_girSigma`,
  `exists_counterexample_theorem1_without_psd_of_le_sigma`,
  `exists_counterexample_theorem1_without_psd`, `exists_isGirRun`,
  `exists_isGirRun_of_isSigmaNonDegenerate`.
  *Erratum (`main.tex:580,624-627`)*: Algorithm 2 lists only `ρ > 0`, whereas convergence requires
  `ρ I - β A_k^T A_k ⪰ 0` (automatic at `ρ = L̄ β`); proved with explicit PSD and directly
  at `ρ = L̄ β`, and refuted under `0 < ρ` alone.
-/

public section

namespace Papers.arxiv_2511_19163

open Filter Set InnerProductSpace
open scoped Topology RealInnerProductSpace Matrix Pointwise

noncomputable section

variable {m n q : ℕ}

/-! ### Finite-step subproblem termination, non-PSD counterexample, and outer run existence -/

/-- Along any `IsGirAdmmRun` with `uAdmm l ∈ girBall φ A b σ xk`, `0 < β`, and `0 < ρ`, the vector
`-β A_k^T (u^{k,l+1} - u^{k,l}) - (ρ I - β A_k^T A_k)(x^{k,l+1} - x^{k,l})` belongs to
`girOptimalitySet ψ φ 𝒢 A b σ xk (xAdmm (l + 1)) (uAdmm (l + 1))`. -/
theorem neg_smul_sub_girProxOp_mem_girOptimalitySet {ψ φ : ℝ → ℝ} (hψ : IsPenaltyPsi ψ)
    {𝒢 : Fin q → Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {σ : ℝ} {xk : EuclideanSpace ℝ (Fin n)} (hσk : 0 ≤ girSigma φ A b σ xk) {β r ρ : ℝ}
    (hβ : 0 < β) (hρ : 0 < ρ) {xAdmm : ℕ → EuclideanSpace ℝ (Fin n)}
    {uAdmm zAdmm : ℕ → EuclideanSpace ℝ (Fin m)}
    (hrun : IsGirAdmmRun ψ φ 𝒢 A b σ xk β r ρ xAdmm uAdmm zAdmm)
    {l : ℕ} (hul : uAdmm l ∈ girBall φ A b σ xk) :
    -β • matVecLp (girMatrix φ A b xk)ᵀ (uAdmm (l + 1) - uAdmm l) -
        girProxOp φ A b xk β ρ (xAdmm (l + 1) - xAdmm l) ∈
      girOptimalitySet ψ φ 𝒢 A b σ xk (xAdmm (l + 1)) (uAdmm (l + 1)) := by
  obtain ⟨hx_min, hu_min, _⟩ := isGirAdmmRun_iff.mp hrun l
  simp_rw [girAugLag_stepX_eq_of_mem ψ φ 𝒢 A b σ xk β ρ hul (zAdmm l) (xAdmm l)] at hx_min
  have hQx : ∀ d, 0 ≤ ⟪d, (girProxOp φ A b xk β ρ +
      β • ((matVecLp (girMatrix φ A b xk)).adjoint.comp
        (matVecLp (girMatrix φ A b xk)))) d⟫_ℝ := fun d ↦
    if hd : d = 0 then by simp [hd] else (girProxOp_spd φ A b xk β hρ d hd).le
  have hQy : ∀ d, 0 ≤ ⟪d, ((0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) +
      β • ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).adjoint.comp
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))))) d⟫_ℝ := fun d ↦
    if hd : d = 0 then by simp [hd] else (neg_id_spd hβ d hd).le
  have hx_sub := (Optimization.isMinOn_spAdmmXObj_iff_mem_subdifferential
    (isProper_girAdmmF ψ 𝒢 xk) (convex_epigraph_girAdmmF hψ 𝒢 xk)
    (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) (girRhs φ A b xk) β
    (isSelfAdjoint_girProxOp φ A b xk β ρ) hQx (uAdmm l) (zAdmm l) (xAdmm l)
    (xAdmm (l + 1))).mp hx_min
  have hy_min' := (isMinOn_girAugLag_stepY_iff_spAdmmYObj ψ φ 𝒢 A b σ xk β
    (xAdmm (l + 1)) (uAdmm l) (zAdmm l) (uAdmm (l + 1))).mp hu_min
  rw [show Optimization.spAdmmYObj (girAdmmG φ A b σ xk) (matVecLp (girMatrix φ A b xk))
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) (girRhs φ A b xk) β 0
      (xAdmm (l + 1)) (zAdmm l) (uAdmm l) =
      Optimization.spAdmmXObj (girAdmmG φ A b σ xk)
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) (matVecLp (girMatrix φ A b xk))
        (girRhs φ A b xk) β 0 (xAdmm (l + 1)) (zAdmm l) (uAdmm l) from
    funext (Optimization.spAdmmYObj_eq_spAdmmXObj _ _ _ _ _ _ _ _ _)] at hy_min'
  have hy_sub := (Optimization.isMinOn_spAdmmXObj_iff_mem_subdifferential
    (isProper_girAdmmG hσk) (convex_epigraph_girAdmmG φ A b σ xk)
    (matVecLp (girMatrix φ A b xk)) (girRhs φ A b xk) β
    (IsSelfAdjoint.zero (R := EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))) hQy
    (xAdmm (l + 1)) (zAdmm l) (uAdmm l) (uAdmm (l + 1))).mp hy_min'
  rw [subdifferential_girAdmmF_eq hψ, matVecLp_adjoint] at hx_sub
  rw [subdifferential_girAdmmG_eq, map_neg, ContinuousLinearMap.adjoint_id] at hy_sub
  rw [girOptimalitySet_def]
  refine Set.mem_add.mpr ⟨_, hx_sub, _, ⟨_, hy_sub, rfl⟩, ?_⟩
  simp only [neg_apply, ContinuousLinearMap.id_apply, zero_apply, sub_zero, map_sub, map_neg,
    map_smul, map_add]
  module

private lemma continuous_girRetract_of_pos {φ : ℝ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} {xk : EuclideanSpace ℝ (Fin n)}
    (hσk : 0 < girSigma φ A b σ xk) : Continuous (girRetract φ A b σ xk) := by
  have hrad : 0 < Real.sqrt (girSigma φ A b σ xk) := Real.sqrt_pos.mpr hσk
  let r := fun x ↦ ‖matVecLp (girMatrix φ A b xk) x - girRhs φ A b xk‖
  let α := fun x ↦ Real.sqrt (girSigma φ A b σ xk) / max (Real.sqrt (girSigma φ A b σ xk)) (r x)
  have heq : girRetract φ A b σ xk = fun x ↦ (1 - α x) • pinvVec A b + α x • x := by
    ext x i; rw [girRetract_def]; split_ifs with hle
    · have hα1 : α x = 1 := by
        dsimp [α]; rw [max_eq_left (Real.le_sqrt_of_sq_le hle), div_self hrad.ne']
      simp [hα1]
    · have hr_gt : Real.sqrt (girSigma φ A b σ xk) < r x := by
        nlinarith [not_le.mp hle, Real.sq_sqrt hσk.le, Real.sqrt_nonneg (girSigma φ A b σ xk),
          norm_nonneg (matVecLp (girMatrix φ A b xk) x - girRhs φ A b xk)]
      have hα_eq : α x = Real.sqrt (girSigma φ A b σ xk) / r x := by
        dsimp [α]; rw [max_eq_right hr_gt.le]
      simp [hα_eq, r]
  rw [heq]
  have hα_cont : Continuous α :=
    continuous_const.div
      (continuous_const.max ((matVecLp (girMatrix φ A b xk)).continuous.sub continuous_const).norm)
      fun x ↦ (lt_of_lt_of_le hrad (le_max_left _ _)).ne'
  exact ((continuous_const.sub hα_cont).smul continuous_const).add (hα_cont.smul continuous_id)

/-- Global primal–dual convergence of the inner semi-proximal ADMM solver under `0 < girSigma`:
under `IsModelAssumption`, `IsGroupPartition`, `xk ∈ feasibleSet`, `0 < girSigma φ A b σ xk`,
`0 < β`, `r ∈ (0, (1 + √5) / 2)`, `0 < ρ`, and positive semidefiniteness of `girProxOp`, every
`IsGirAdmmRun` converges globally to a KKT triple `(xStar, uStar, zStar)` with vanishing increments
and optimal primal limit `xStar`. -/
theorem tendsto_of_isGirAdmmRun_of_sigma_pos {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢)
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ feasibleSet φ A b σ)
    (hσk : 0 < girSigma φ A b σ xk) {β r ρ : ℝ} (hβ : 0 < β)
    (hr : r ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2)) (hρ : 0 < ρ)
    (hpsd : ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪d, girProxOp φ A b xk β ρ d⟫_ℝ)
    {xAdmm : ℕ → EuclideanSpace ℝ (Fin n)} {uAdmm zAdmm : ℕ → EuclideanSpace ℝ (Fin m)}
    (hrun : IsGirAdmmRun ψ φ 𝒢 A b σ xk β r ρ xAdmm uAdmm zAdmm) :
    Tendsto (fun l ↦ xAdmm (l + 1) - xAdmm l) atTop (𝓝 0) ∧
      Tendsto (fun l ↦ uAdmm (l + 1) - uAdmm l) atTop (𝓝 0) ∧
      Tendsto (fun l ↦ zAdmm (l + 1) - zAdmm l) atTop (𝓝 0) ∧
      ∃ xStar uStar zStar,
        Optimization.IsSpAdmmKKT (girAdmmF ψ 𝒢 xk) (girAdmmG φ A b σ xk)
          (matVecLp (girMatrix φ A b xk)) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
          (girRhs φ A b xk) xStar uStar zStar ∧
        xStar ∈ girSubFeasibleSet φ A b σ xk ∧
        IsMinOn (weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢)
          (girSubFeasibleSet φ A b σ xk) xStar ∧
        Tendsto xAdmm atTop (𝓝 xStar) ∧ Tendsto uAdmm atTop (𝓝 uStar) ∧
        Tendsto zAdmm atTop (𝓝 zStar) := by
  have hrun' := isGirAdmmRun_iff.mp hrun
  have hsp := (isGirAdmmRun_iff_isSpAdmmRun hσk.le
    (mem_girBall_of_isMinOn_stepY hσk.le (hrun' 0).2.1)).mp
      (isGirAdmmRun_iff.mpr fun l ↦ hrun' (l + 1))
  obtain ⟨hdx1, hdu1, hdz1, _, xStar, uStar, zStar, hkkt, hx1, hu1_lim, hz1, _, _⟩ :=
    hsp.tendsto (isProper_girAdmmF ψ 𝒢 xk) (convex_epigraph_girAdmmF h.1 𝒢 xk)
      (lowerSemicontinuous_girAdmmF ψ 𝒢 xk) (isProper_girAdmmG hσk.le)
      (convex_epigraph_girAdmmG φ A b σ xk) (lowerSemicontinuous_girAdmmG φ A b σ xk)
      hβ hr.1 hr.2 (isSelfAdjoint_girProxOp φ A b xk β ρ) hpsd (girProxOp_spd φ A b xk β hρ)
      (IsSelfAdjoint.zero (R := EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
      (fun _ ↦ by simp) (neg_id_spd hβ)
      (exists_isSpAdmmKKT_girSubproblem_of_sigma_pos h h𝒢 hxk hσk)
  obtain ⟨hx_feas, hx_min⟩ := isMinOn_girSubFeasibleSet_of_isSpAdmmKKT hkkt
  exact ⟨(tendsto_add_atTop_iff_nat (f := fun l ↦ xAdmm (l + 1) - xAdmm l) 1).mp hdx1,
    (tendsto_add_atTop_iff_nat (f := fun l ↦ uAdmm (l + 1) - uAdmm l) 1).mp hdu1,
    (tendsto_add_atTop_iff_nat (f := fun l ↦ zAdmm (l + 1) - zAdmm l) 1).mp hdz1,
    xStar, uStar, zStar, hkkt, hx_feas, hx_min, (tendsto_add_atTop_iff_nat 1).mp hx1,
    (tendsto_add_atTop_iff_nat 1).mp hu1_lim, (tendsto_add_atTop_iff_nat 1).mp hz1⟩

/-- Global primal–dual convergence of the inner semi-proximal ADMM solver: under
`IsModelAssumption`, `IsGroupPartition`, `HoldsMFCQ`, `xk ∈ feasibleSet`, `0 < β`,
`r ∈ (0, (1 + √5) / 2)`, `0 < ρ`, and positive semidefiniteness of `girProxOp`, every `IsGirAdmmRun`
converges globally to a KKT triple `(xStar, uStar, zStar)` with vanishing increments and optimal
primal limit `xStar`. -/
theorem tendsto_of_isGirAdmmRun {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢) (hmfcq : HoldsMFCQ φ A b σ)
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ feasibleSet φ A b σ) {β r ρ : ℝ} (hβ : 0 < β)
    (hr : r ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2)) (hρ : 0 < ρ)
    (hpsd : ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪d, girProxOp φ A b xk β ρ d⟫_ℝ)
    {xAdmm : ℕ → EuclideanSpace ℝ (Fin n)} {uAdmm zAdmm : ℕ → EuclideanSpace ℝ (Fin m)}
    (hrun : IsGirAdmmRun ψ φ 𝒢 A b σ xk β r ρ xAdmm uAdmm zAdmm) :
    Tendsto (fun l ↦ xAdmm (l + 1) - xAdmm l) atTop (𝓝 0) ∧
      Tendsto (fun l ↦ uAdmm (l + 1) - uAdmm l) atTop (𝓝 0) ∧
      Tendsto (fun l ↦ zAdmm (l + 1) - zAdmm l) atTop (𝓝 0) ∧
      ∃ xStar uStar zStar,
        Optimization.IsSpAdmmKKT (girAdmmF ψ 𝒢 xk) (girAdmmG φ A b σ xk)
          (matVecLp (girMatrix φ A b xk)) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
          (girRhs φ A b xk) xStar uStar zStar ∧
        xStar ∈ girSubFeasibleSet φ A b σ xk ∧
        IsMinOn (weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢)
          (girSubFeasibleSet φ A b σ xk) xStar ∧
        Tendsto xAdmm atTop (𝓝 xStar) ∧ Tendsto uAdmm atTop (𝓝 uStar) ∧
        Tendsto zAdmm atTop (𝓝 zStar) :=
  tendsto_of_isGirAdmmRun_of_sigma_pos h h𝒢 hxk (girSigma_pos h hmfcq hxk) hβ hr hρ hpsd hrun

/-- Eventual satisfaction of `IsGirSubproblemApprox` along shifted inner iterates
`(xAdmm (l + 1), uAdmm (l + 1))` under `0 < girSigma φ A b σ xk`. -/
theorem eventually_isGirSubproblemApprox_succ_of_sigma_pos {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ)
    (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f)
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ feasibleSet φ A b σ)
    (hσk : 0 < girSigma φ A b σ xk) {β r ρ : ℝ} (hβ : 0 < β)
    (hr : r ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2)) (hρ : 0 < ρ)
    (hpsd : ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪d, girProxOp φ A b xk β ρ d⟫_ℝ)
    {εk μk : ℝ} (hεk : 0 < εk) (hμk : 0 < μk)
    {xAdmm : ℕ → EuclideanSpace ℝ (Fin n)} {uAdmm zAdmm : ℕ → EuclideanSpace ℝ (Fin m)}
    (hrun : IsGirAdmmRun ψ φ 𝒢 A b σ xk β r ρ xAdmm uAdmm zAdmm) :
    ∀ᶠ l in atTop,
      IsGirSubproblemApprox f ψ φ 𝒢 A b σ xk εk μk (xAdmm (l + 1)) (uAdmm (l + 1)) := by
  obtain ⟨hdx, hdu, hdz, xStar, _, _, _, hx_feas, hx_min, hx_lim, _, _⟩ :=
    tendsto_of_isGirAdmmRun_of_sigma_pos h h𝒢 hxk hσk hβ hr hρ hpsd hrun
  let ξ : ℕ → EuclideanSpace ℝ (Fin n) := fun l ↦
    -β • matVecLp (girMatrix φ A b xk)ᵀ (uAdmm (l + 1) - uAdmm l) -
      girProxOp φ A b xk β ρ (xAdmm (l + 1) - xAdmm l)
  have hξ_lim : Tendsto ξ atTop (𝓝 0) := by
    have t1 : Tendsto (fun l ↦ -β • matVecLp (girMatrix φ A b xk)ᵀ (uAdmm (l + 1) - uAdmm l))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero, smul_zero] using
        (((matVecLp (girMatrix φ A b xk)ᵀ).continuous.tendsto 0).comp hdu).const_smul (-β)
    have t2 : Tendsto (fun l ↦ girProxOp φ A b xk β ρ (xAdmm (l + 1) - xAdmm l)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using
        ((girProxOp φ A b xk β ρ).continuous.tendsto 0).comp hdx
    simpa only [sub_zero] using t1.sub t2
  have hbreg_lim : Tendsto (fun l ↦ bregmanDivergence f (ξ l) 0) atTop (𝓝 0) := by
    have hc := (hf.continuous_bregmanDivergence_left 0).tendsto 0
    rw [bregmanDivergence_self] at hc; exact hc.comp hξ_lim
  have hev1 : ∀ᶠ l in atTop,
      bregmanSetDist f (girOptimalitySet ψ φ 𝒢 A b σ xk (xAdmm (l + 1)) (uAdmm (l + 1))) 0 ≤
        (εk : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hbreg_lim.eventually (Iio_mem_nhds hεk)] with
      l hl1 hlt
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl1
    exact (bregmanSetDist_le_of_mem f (neg_smul_sub_girProxOp_mem_girOptimalitySet h.1 hσk.le hβ
      hρ hrun (mem_girBall_of_isMinOn_stepY hσk.le (isGirAdmmRun_iff.mp hrun k).2.1)) 0).trans
      (EReal.coe_le_coe_iff.mpr hlt.le)
  have hres_lim : Tendsto
      (fun l ↦ ‖matVecLp (girMatrix φ A b xk) (xAdmm (l + 1)) - girRhs φ A b xk - uAdmm (l + 1)‖)
      atTop (𝓝 0) := by
    have heq : (fun l ↦ matVecLp (girMatrix φ A b xk) (xAdmm (l + 1)) -
        girRhs φ A b xk - uAdmm (l + 1)) =
        fun l ↦ (-(r * β)⁻¹) • (zAdmm (l + 1) - zAdmm l) := funext fun l ↦ by
      have hsub : zAdmm (l + 1) - zAdmm l = (-(r * β)) •
          (matVecLp (girMatrix φ A b xk) (xAdmm (l + 1)) - girRhs φ A b xk - uAdmm (l + 1)) := by
        rw [(isGirAdmmRun_iff.mp hrun l).2.2, neg_smul]; abel
      rw [hsub, smul_smul, neg_mul_neg, inv_mul_cancel₀ (mul_ne_zero hr.1.ne' hβ.ne'), one_smul]
    rw [show (fun l ↦ ‖matVecLp (girMatrix φ A b xk) (xAdmm (l + 1)) -
        girRhs φ A b xk - uAdmm (l + 1)‖) =
        fun l ↦ ‖(-(r * β)⁻¹) • (zAdmm (l + 1) - zAdmm l)‖ from congrArg (norm ∘ ·) heq]
    simpa using (hdz.const_smul (-(r * β)⁻¹)).norm
  have hret_lim : Tendsto
      (fun l ↦ weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢 (girRetract φ A b σ xk (xAdmm (l + 1))))
      atTop (𝓝 (weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢 xStar)) := by
    have hlim := (((continuous_weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢).comp
      (continuous_girRetract_of_pos hσk)).tendsto xStar).comp
      ((tendsto_add_atTop_iff_nat 1).mpr hx_lim)
    rwa [Function.comp_apply, girRetract_of_mem hx_feas] at hlim
  have hlt_b : weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢 xStar <
      weightedGroupL1 (girOmega ψ 𝒢 xk) 𝒢 xk + μk :=
    lt_of_le_of_lt (hx_min (self_mem_girSubFeasibleSet hxk)) (lt_add_of_pos_right _ hμk)
  filter_upwards [hev1, hres_lim.eventually (Iio_mem_nhds hεk),
    hret_lim.eventually (Iio_mem_nhds hlt_b)] with l h1 h2 h3
  exact isGirSubproblemApprox_iff.mpr ⟨h1, h2.le, h3.le⟩

/-- Eventual satisfaction of `IsGirSubproblemApprox` along shifted inner iterates
`(xAdmm (l + 1), uAdmm (l + 1))` under `IsModelAssumption`, `IsGroupPartition`,
`IsBregmanGenerator`, `HoldsMFCQ`, `xk ∈ feasibleSet`, `0 < β`, `r ∈ (0, (1 + √5) / 2)`, `0 < ρ`,
and positive semidefiniteness of `girProxOp`. -/
theorem eventually_isGirSubproblemApprox_succ_of_isGirAdmmRun {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ)
    (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f) (hmfcq : HoldsMFCQ φ A b σ)
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ feasibleSet φ A b σ) {β r ρ : ℝ} (hβ : 0 < β)
    (hr : r ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2)) (hρ : 0 < ρ)
    (hpsd : ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪d, girProxOp φ A b xk β ρ d⟫_ℝ)
    {εk μk : ℝ} (hεk : 0 < εk) (hμk : 0 < μk)
    {xAdmm : ℕ → EuclideanSpace ℝ (Fin n)} {uAdmm zAdmm : ℕ → EuclideanSpace ℝ (Fin m)}
    (hrun : IsGirAdmmRun ψ φ 𝒢 A b σ xk β r ρ xAdmm uAdmm zAdmm) :
    ∀ᶠ l in atTop,
      IsGirSubproblemApprox f ψ φ 𝒢 A b σ xk εk μk (xAdmm (l + 1)) (uAdmm (l + 1)) :=
  eventually_isGirSubproblemApprox_succ_of_sigma_pos h h𝒢 hf hxk (girSigma_pos h hmfcq hxk)
    hβ hr hρ hpsd hεk hμk hrun

private lemma eventually_of_eventually_succ {P : ℕ → Prop} (h : ∀ᶠ l in atTop, P (l + 1)) :
    ∀ᶠ l in atTop, P l := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  refine Filter.eventually_atTop.mpr ⟨N + 1, fun l hl ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  exact hN k (by omega)

/-- Eventual satisfaction of `IsGirSubproblemApprox` along `(xAdmm l, uAdmm l)`: under
`IsModelAssumption`, `IsGroupPartition`, `IsBregmanGenerator`, `HoldsMFCQ`, `xk ∈ feasibleSet`,
`0 < β`, `r ∈ (0, (1 + √5) / 2)`, `0 < ρ`, and positive semidefiniteness of `girProxOp`,
`(xAdmm l, uAdmm l)` satisfies `IsGirSubproblemApprox` for all sufficiently large `l`. -/
theorem eventually_isGirSubproblemApprox_of_isGirAdmmRun {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ)
    (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f) (hmfcq : HoldsMFCQ φ A b σ)
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ feasibleSet φ A b σ) {β r ρ : ℝ} (hβ : 0 < β)
    (hr : r ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2)) (hρ : 0 < ρ)
    (hpsd : ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪d, girProxOp φ A b xk β ρ d⟫_ℝ)
    {εk μk : ℝ} (hεk : 0 < εk) (hμk : 0 < μk)
    {xAdmm : ℕ → EuclideanSpace ℝ (Fin n)} {uAdmm zAdmm : ℕ → EuclideanSpace ℝ (Fin m)}
    (hrun : IsGirAdmmRun ψ φ 𝒢 A b σ xk β r ρ xAdmm uAdmm zAdmm) :
    ∀ᶠ l in atTop, IsGirSubproblemApprox f ψ φ 𝒢 A b σ xk εk μk (xAdmm l) (uAdmm l) :=
  eventually_of_eventually_succ
    (eventually_isGirSubproblemApprox_succ_of_isGirAdmmRun h h𝒢 hf hmfcq hxk hβ hr hρ
      hpsd hεk hμk hrun)

/-- Eventual satisfaction of `IsGirSubproblemApprox` along `(xAdmm l, uAdmm l)` under
`IsSigmaNonDegenerate φ m σ`. -/
theorem eventually_isGirSubproblemApprox_of_isSigmaNonDegenerate {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ)
    (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f) (hσ : IsSigmaNonDegenerate φ m σ)
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ feasibleSet φ A b σ) {β r ρ : ℝ} (hβ : 0 < β)
    (hr : r ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2)) (hρ : 0 < ρ)
    (hpsd : ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪d, girProxOp φ A b xk β ρ d⟫_ℝ)
    {εk μk : ℝ} (hεk : 0 < εk) (hμk : 0 < μk)
    {xAdmm : ℕ → EuclideanSpace ℝ (Fin n)} {uAdmm zAdmm : ℕ → EuclideanSpace ℝ (Fin m)}
    (hrun : IsGirAdmmRun ψ φ 𝒢 A b σ xk β r ρ xAdmm uAdmm zAdmm) :
    ∀ᶠ l in atTop, IsGirSubproblemApprox f ψ φ 𝒢 A b σ xk εk μk (xAdmm l) (uAdmm l) :=
  eventually_isGirSubproblemApprox_of_isGirAdmmRun h h𝒢 hf
    (holdsMFCQ_of_isSigmaNonDegenerate h hσ) hxk hβ hr hρ hpsd hεk hμk hrun

/-- Eventual satisfaction of `IsGirSubproblemApprox` along `(xAdmm l, uAdmm l)` whenever
`0 < εk ≤ girSigma φ A b σ xk`, without requiring `HoldsMFCQ` or `IsSigmaNonDegenerate`. -/
theorem eventually_isGirSubproblemApprox_of_le_girSigma {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ)
    (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f)
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ feasibleSet φ A b σ) {β r ρ : ℝ} (hβ : 0 < β)
    (hr : r ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2)) (hρ : 0 < ρ)
    (hpsd : ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪d, girProxOp φ A b xk β ρ d⟫_ℝ)
    {εk μk : ℝ} (hεk : 0 < εk) (hεk_le : εk ≤ girSigma φ A b σ xk) (hμk : 0 < μk)
    {xAdmm : ℕ → EuclideanSpace ℝ (Fin n)} {uAdmm zAdmm : ℕ → EuclideanSpace ℝ (Fin m)}
    (hrun : IsGirAdmmRun ψ φ 𝒢 A b σ xk β r ρ xAdmm uAdmm zAdmm) :
    ∀ᶠ l in atTop, IsGirSubproblemApprox f ψ φ 𝒢 A b σ xk εk μk (xAdmm l) (uAdmm l) :=
  eventually_of_eventually_succ
    (eventually_isGirSubproblemApprox_succ_of_sigma_pos h h𝒢 hf hxk (lt_of_lt_of_le hεk hεk_le)
      hβ hr hρ hpsd hεk hμk hrun)

/-- Eventual satisfaction of `IsGirSubproblemApprox` at the spectral parameter `ρ = girBarL * β`,
where both `0 < ρ` and positive semidefiniteness of `girProxOp` hold automatically. -/
theorem eventually_isGirSubproblemApprox_of_rho_eq_barL_mul {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ} (h : IsModelAssumption ψ φ A b σ)
    (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f) (hmfcq : HoldsMFCQ φ A b σ)
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ feasibleSet φ A b σ) {β r : ℝ} (hβ : 0 < β)
    (hr : r ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2)) {εk μk : ℝ} (hεk : 0 < εk) (hμk : 0 < μk)
    {xAdmm : ℕ → EuclideanSpace ℝ (Fin n)} {uAdmm zAdmm : ℕ → EuclideanSpace ℝ (Fin m)}
    (hrun : IsGirAdmmRun ψ φ 𝒢 A b σ xk β r (girBarL φ A b xk * β) xAdmm uAdmm zAdmm) :
    ∀ᶠ l in atTop, IsGirSubproblemApprox f ψ φ 𝒢 A b σ xk εk μk (xAdmm l) (uAdmm l) :=
  eventually_isGirSubproblemApprox_of_isGirAdmmRun h h𝒢 hf hmfcq hxk hβ hr
    (girBarL_mul_pos h hxk hβ) (posSemidef_girProxOp_barL_mul h.2.1 A b xk hβ.le).2 hεk hμk hrun

/-- Eventual satisfaction of `IsGirSubproblemApprox` at `ρ = girBarL * β` under
`IsSigmaNonDegenerate φ m σ`. -/
theorem eventually_isGirSubproblemApprox_of_rho_eq_barL_mul_of_isSigmaNonDegenerate
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f)
    (hσ : IsSigmaNonDegenerate φ m σ) {xk : EuclideanSpace ℝ (Fin n)}
    (hxk : xk ∈ feasibleSet φ A b σ) {β r : ℝ} (hβ : 0 < β)
    (hr : r ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2)) {εk μk : ℝ} (hεk : 0 < εk) (hμk : 0 < μk)
    {xAdmm : ℕ → EuclideanSpace ℝ (Fin n)} {uAdmm zAdmm : ℕ → EuclideanSpace ℝ (Fin m)}
    (hrun : IsGirAdmmRun ψ φ 𝒢 A b σ xk β r (girBarL φ A b xk * β) xAdmm uAdmm zAdmm) :
    ∀ᶠ l in atTop, IsGirSubproblemApprox f ψ φ 𝒢 A b σ xk εk μk (xAdmm l) (uAdmm l) :=
  eventually_isGirSubproblemApprox_of_rho_eq_barL_mul h h𝒢 hf
    (holdsMFCQ_of_isSigmaNonDegenerate h hσ) hxk hβ hr hεk hμk hrun

/-- Eventual satisfaction of `IsGirSubproblemApprox` at `ρ = girBarL * β` whenever
`0 < εk ≤ girSigma φ A b σ xk`, without requiring `HoldsMFCQ` or `IsSigmaNonDegenerate`. -/
theorem eventually_isGirSubproblemApprox_of_rho_eq_barL_mul_of_le_girSigma
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ψ φ : ℝ → ℝ} {𝒢 : Fin q → Finset (Fin n)}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ : ℝ}
    (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢) (hf : IsBregmanGenerator f)
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ feasibleSet φ A b σ) {β r : ℝ} (hβ : 0 < β)
    (hr : r ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2))
    {εk μk : ℝ} (hεk : 0 < εk) (hεk_le : εk ≤ girSigma φ A b σ xk) (hμk : 0 < μk)
    {xAdmm : ℕ → EuclideanSpace ℝ (Fin n)} {uAdmm zAdmm : ℕ → EuclideanSpace ℝ (Fin m)}
    (hrun : IsGirAdmmRun ψ φ 𝒢 A b σ xk β r (girBarL φ A b xk * β) xAdmm uAdmm zAdmm) :
    ∀ᶠ l in atTop, IsGirSubproblemApprox f ψ φ 𝒢 A b σ xk εk μk (xAdmm l) (uAdmm l) :=
  eventually_isGirSubproblemApprox_of_le_girSigma h h𝒢 hf hxk hβ hr
    (girBarL_mul_pos h hxk hβ) (posSemidef_girProxOp_barL_mul h.2.1 A b xk hβ.le).2
    hεk hεk_le hμk hrun

private lemma one_mem_golden_Ioo : (1 : ℝ) ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2) :=
  ⟨zero_lt_one, by
    have : (1 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith⟩

/-- Counterexample showing that without positive semidefiniteness of `ρ I - β A_k^T A_k`, there
exist `m = n = q = 1` data satisfying `IsModelAssumption`, `IsGroupPartition`,
`IsSigmaNonDegenerate`, `xk ∈ feasibleSet`, `IsBregmanGenerator`, `0 < β`,
`r ∈ (0, (1 + √5) / 2)`, `0 < ρ < girBarL φ A b xk * β`, and
`0 < εk ≤ min (girSigma φ A b σ xk) (√(girSigma φ A b σ xk))`, together with an `IsGirAdmmRun`
trace that never satisfies `IsGirSubproblemApprox`. -/
theorem exists_counterexample_theorem1_without_psd_of_le_sigma :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (ψ φ : ℝ → ℝ) (𝒢 : Fin 1 → Finset (Fin 1))
      (A : Matrix (Fin 1) (Fin 1) ℝ) (b xk : EuclideanSpace ℝ (Fin 1))
      (σ β r ρ εk μk : ℝ) (xAdmm uAdmm zAdmm : ℕ → EuclideanSpace ℝ (Fin 1)),
      IsModelAssumption ψ φ A b σ ∧ IsGroupPartition 𝒢 ∧ IsBregmanGenerator f ∧
      IsSigmaNonDegenerate φ 1 σ ∧ xk ∈ feasibleSet φ A b σ ∧
      0 < β ∧ r ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2) ∧ 0 < ρ ∧ ρ < girBarL φ A b xk * β ∧
      0 < εk ∧ εk ≤ min (girSigma φ A b σ xk) (Real.sqrt (girSigma φ A b σ xk)) ∧ 0 < μk ∧
      IsGirAdmmRun ψ φ 𝒢 A b σ xk β r ρ xAdmm uAdmm zAdmm ∧
      ¬ (∀ᶠ l in atTop,
        IsGirSubproblemApprox f ψ φ 𝒢 A b σ xk εk μk (xAdmm l) (uAdmm l)) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(2 : ℝ)]
  let 𝒢 : Fin 1 → Finset (Fin 1) := fun _ ↦ Finset.univ
  obtain ⟨hmod, hσnd, hxk⟩ := modelAssumption_one_dim
  obtain ⟨hAk, hbk, hσk, hbarL⟩ := one_dim_gir_data b
  let ω : ℝ := girOmega (logPenalty 1) 𝒢 b 0
  obtain ⟨hω_pos, hω_le⟩ := girOmega_log_one_bounds b
  let s : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 ![t]
  let iter := girAdmmIter (logPenalty 1) linearLoss 𝒢 A b 1 b 1 1 (1 / 8) (s 100, s 0, s (-100))
  have hrun := isGirAdmmRun_girAdmmIter hmod.1 𝒢 A b 1 (by rw [hσk]; exact zero_le_one)
    zero_lt_one 1 (by norm_num : (0 : ℝ) < 1 / 8) (s 100, s 0, s (-100))
  have hrun' := isGirAdmmRun_iff.mp hrun
  have hu_bnd : ∀ u : EuclideanSpace ℝ (Fin 1), u ∈ girBall linearLoss A b 1 b →
      -1 ≤ u 0 ∧ u 0 ≤ 1 := fun u hu ↦ by
    rw [mem_girBall_iff, hσk, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at hu
    have hsq : (u 0) ^ 2 ≤ 1 := by simpa [Real.norm_eq_abs, sq_abs] using hu
    exact ⟨by nlinarith only [hsq], by nlinarith only [hsq]⟩
  have hinv : ∀ l : ℕ, 100 ≤ (-1 : ℝ) ^ l * (iter l).1 0 ∧
      100 ≤ -((-1 : ℝ) ^ l) * (iter l).2.2 0 ∧ (iter l).2.1 ∈ girBall linearLoss A b 1 b := by
    intro l; induction l with
    | zero =>
      dsimp only [iter]; rw [girAdmmIter_zero]
      refine ⟨by simp [s], by simp [s], ?_⟩
      rw [mem_girBall_iff, hσk, EuclideanSpace.norm_sq_eq]; simp [s]
    | succ l ih =>
      obtain ⟨hx_ih, hz_ih, hu_ih⟩ := ih
      obtain ⟨hu_lo, hu_hi⟩ := hu_bnd _ hu_ih
      have hu'_mem := mem_girBall_of_isMinOn_stepY (by rw [hσk]; exact zero_le_one) (hrun' l).2.1
      obtain ⟨hu'_lo, hu'_hi⟩ := hu_bnd _ hu'_mem
      let sig : ℝ := (-1 : ℝ) ^ l
      have hsig_sq : sig * sig = 1 := by
        dsimp [sig]; rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
      have hsig_le : -1 ≤ sig ∧ sig ≤ 1 :=
        abs_le.mp (by dsimp [sig]; rw [abs_pow, abs_neg, abs_one, one_pow])
      have hstepX := (isMinOn_girAdmmStepX_iff_groupBlock_ite hmod.1 singleton_isGroupPartition
        A b 1 b one_ne_zero (by norm_num : (0 : ℝ) < 1 / 8) (iter l).1 hu_ih (iter l).2.2
        (iter (l + 1)).1).mp (hrun' l).1 0
      let v := girAdmmCenter linearLoss A b b 1 (1 / 8) (iter l).1 (iter l).2.1 (iter l).2.2
      have hv0 : v 0 = -7 * (iter l).1 0 + 8 * (iter l).2.2 0 + 8 * (2 + (iter l).2.1 0) := by
        dsimp [v]; rw [girAdmmCenter_def, hAk, hbk, Matrix.transpose_one, matVecLp_one,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; ring
      have hmv_eq : (-sig) * v 0 = 7 * (sig * (iter l).1 0) + 8 * (-sig * (iter l).2.2 0) -
          sig * (8 * (2 + (iter l).2.1 0)) := by rw [hv0]; ring
      have hu_term : -24 ≤ -sig * (8 * (2 + (iter l).2.1 0)) := by
        nlinarith only [hsig_le.1, hsig_le.2, hu_lo, hu_hi]
      have hmv_pos : 1400 ≤ (-sig) * v 0 := by linarith only [hx_ih, hz_ih, hmv_eq, hu_term]
      have hnorm_v : ‖groupBlock 𝒢 0 v‖ = (-sig) * v 0 := by
        have hsq : ‖groupBlock 𝒢 0 v‖ ^ 2 = ((-sig) * v 0) ^ 2 := by
          rw [norm_groupBlock_singleton_sq v]; linear_combination -(v 0) ^ 2 * hsig_sq
        nlinarith only [hsq, norm_nonneg (groupBlock 𝒢 0 v), hmv_pos]
      have hle_v : girOmega (logPenalty 1) 𝒢 b 0 / (1 / 8 : ℝ) ≤ ‖groupBlock 𝒢 0 v‖ := by
        change ω / (1 / 8 : ℝ) ≤ _; rw [hnorm_v]; linarith only [hω_le, hmv_pos]
      have hstepX0 := congrArg (fun u : EuclideanSpace ℝ (𝒢 0) ↦ u ⟨0, Finset.mem_univ 0⟩) hstepX
      change (iter (l + 1)).1 0 = (if girOmega (logPenalty 1) 𝒢 b 0 / (1 / 8 : ℝ) ≤
          ‖groupBlock 𝒢 0 v‖ then (1 - girOmega (logPenalty 1) 𝒢 b 0 / (1 / 8 : ℝ) /
            ‖groupBlock 𝒢 0 v‖) • groupBlock 𝒢 0 v else 0) ⟨0, Finset.mem_univ 0⟩ at hstepX0
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hle_v h] at hstepX0
      simp only [PiLp.smul_apply, smul_eq_mul, groupBlock_apply] at hstepX0
      have hsig_ne : sig ≠ 0 := fun h ↦ by rw [h, zero_mul] at hsig_sq; norm_num at hsig_sq
      have hv0_ne : v 0 ≠ 0 := fun h ↦ by rw [h, mul_zero] at hmv_pos; linarith only [hmv_pos]
      have hx'_eq : (-sig) * (iter (l + 1)).1 0 = (-sig) * v 0 - 8 * ω := by
        rw [hstepX0, hnorm_v]
        change (-sig) * ((1 - ω / (1 / 8 : ℝ) / ((-sig) * v 0)) * v 0) = _
        field_simp [hsig_ne, hv0_ne]; ring
      have hz'_eq : (iter (l + 1)).2.2 0 =
          (iter l).2.2 0 - ((iter (l + 1)).1 0 - 2 - (iter (l + 1)).2.1 0) := by
        have hz := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) (hrun' l).2.2
        rw [hAk, hbk, matVecLp_one, ContinuousLinearMap.id_apply] at hz
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at hz
        linarith only [hz]
      have hsig_succ : (-1 : ℝ) ^ (l + 1) = -sig := by dsimp [sig]; rw [pow_succ]; ring
      refine ⟨by rw [hsig_succ]; linarith only [hx'_eq, hmv_pos, hω_le], ?_, hu'_mem⟩
      rw [hsig_succ, neg_neg]
      have hstep_z : sig * (iter (l + 1)).2.2 0 = (-sig) * (iter (l + 1)).1 0 -
          (-sig * (iter l).2.2 0) + sig * (2 + (iter (l + 1)).2.1 0) := by rw [hz'_eq]; ring
      have hu'_term : -3 ≤ sig * (2 + (iter (l + 1)).2.1 0) := by
        nlinarith only [hsig_le.1, hsig_le.2, hu'_lo, hu'_hi]
      linarith only [hx_ih, hz_ih, hmv_eq, hu_term, hx'_eq, hω_le, hstep_z, hu'_term]
  refine ⟨fun z ↦ ‖z‖ ^ 2, logPenalty 1, linearLoss, 𝒢, A, b, b, 1, 1, 1, 1 / 8, 1 / 2, 1,
    fun l ↦ (iter l).1, fun l ↦ (iter l).2.1, fun l ↦ (iter l).2.2,
    hmod, singleton_isGroupPartition, isBregmanGenerator_norm_sq, hσnd, hxk,
    zero_lt_one, one_mem_golden_Ioo, by norm_num, by rw [hbarL]; norm_num, by norm_num,
    by rw [hσk, Real.sqrt_one, min_self]; norm_num, zero_lt_one, hrun, ?_⟩
  intro hev
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have h2 := (isGirSubproblemApprox_iff.mp (hN N le_rfl)).2.1
  obtain ⟨hxN, _, huN⟩ := hinv N
  obtain ⟨huN_lo, huN_hi⟩ := hu_bnd _ huN
  have hsig_abs : |(-1 : ℝ) ^ N| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  have hsig_le : -1 ≤ (-1 : ℝ) ^ N ∧ (-1 : ℝ) ^ N ≤ 1 := abs_le.mp hsig_abs.le
  have hres0 : (matVecLp (girMatrix linearLoss A b b) (iter N).1 - girRhs linearLoss A b b -
      (iter N).2.1) 0 = (iter N).1 0 - 2 - (iter N).2.1 0 := by
    rw [hAk, hbk, matVecLp_one, ContinuousLinearMap.id_apply]; simp only [PiLp.sub_apply]; rfl
  have hnorm_ge : |((iter N).1 0 - 2 - (iter N).2.1 0)| ≤
      ‖matVecLp (girMatrix linearLoss A b b) (iter N).1 - girRhs linearLoss A b b -
        (iter N).2.1‖ := by
    rw [← hres0, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
      abs_abs]
  have hmul_le : (-1 : ℝ) ^ N * ((iter N).1 0 - 2 - (iter N).2.1 0) ≤
      |((iter N).1 0 - 2 - (iter N).2.1 0)| := by
    calc (-1 : ℝ) ^ N * ((iter N).1 0 - 2 - (iter N).2.1 0)
        ≤ |(-1 : ℝ) ^ N * ((iter N).1 0 - 2 - (iter N).2.1 0)| := le_abs_self _
      _ = |((iter N).1 0 - 2 - (iter N).2.1 0)| := by rw [abs_mul, hsig_abs, one_mul]
  have hterm : -3 ≤ -((-1 : ℝ) ^ N) * (2 + (iter N).2.1 0) := by
    nlinarith only [hsig_le.1, hsig_le.2, huN_lo, huN_hi]
  have hexp : (-1 : ℝ) ^ N * ((iter N).1 0 - 2 - (iter N).2.1 0) =
      (-1 : ℝ) ^ N * (iter N).1 0 + (-((-1 : ℝ) ^ N) * (2 + (iter N).2.1 0)) := by ring
  linarith only [h2, hnorm_ge, hmul_le, hexp, hxN, hterm]

/-- Counterexample showing that without positive semidefiniteness of `ρ I - β A_k^T A_k`, there
exist `m = n = q = 1` data satisfying `IsModelAssumption`, `IsGroupPartition`,
`IsSigmaNonDegenerate`, `xk ∈ feasibleSet`, `IsBregmanGenerator`, `0 < β`,
`r ∈ (0, (1 + √5) / 2)`, and `0 < ρ < girBarL φ A b xk * β`, together with an `IsGirAdmmRun` trace
that never satisfies `IsGirSubproblemApprox`. -/
theorem exists_counterexample_theorem1_without_psd :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (ψ φ : ℝ → ℝ) (𝒢 : Fin 1 → Finset (Fin 1))
      (A : Matrix (Fin 1) (Fin 1) ℝ) (b xk : EuclideanSpace ℝ (Fin 1))
      (σ β r ρ εk μk : ℝ) (xAdmm uAdmm zAdmm : ℕ → EuclideanSpace ℝ (Fin 1)),
      IsModelAssumption ψ φ A b σ ∧ IsGroupPartition 𝒢 ∧ IsBregmanGenerator f ∧
      IsSigmaNonDegenerate φ 1 σ ∧ xk ∈ feasibleSet φ A b σ ∧
      0 < β ∧ r ∈ Set.Ioo 0 ((1 + Real.sqrt 5) / 2) ∧ 0 < ρ ∧ ρ < girBarL φ A b xk * β ∧
      0 < εk ∧ 0 < μk ∧
      IsGirAdmmRun ψ φ 𝒢 A b σ xk β r ρ xAdmm uAdmm zAdmm ∧
      ¬ (∀ᶠ l in atTop,
        IsGirSubproblemApprox f ψ φ 𝒢 A b σ xk εk μk (xAdmm l) (uAdmm l)) := by
  obtain ⟨f, ψ, φ, 𝒢, A, b, xk, σ, β, r, ρ, εk, μk, xAdmm, uAdmm, zAdmm,
    hmod, h𝒢, hf, hσnd, hxk, hβ, hr, hρ_pos, hρ_lt, hεk, _, hμk, hrun, hnot⟩ :=
    exists_counterexample_theorem1_without_psd_of_le_sigma
  exact ⟨f, ψ, φ, 𝒢, A, b, xk, σ, β, r, ρ, εk, μk, xAdmm, uAdmm, zAdmm,
    hmod, h𝒢, hf, hσnd, hxk, hβ, hr, hρ_pos, hρ_lt, hεk, hμk, hrun, hnot⟩

/-- Global existence of an outer doubly iteratively reweighted execution trace `IsGirRun` under
`IsModelAssumption`, `IsGroupPartition`, `IsBregmanGenerator`, `HoldsMFCQ`, positive diminishing
`τSeq → 0`, and positive summable `μSeq`. -/
theorem exists_isGirRun {f : EuclideanSpace ℝ (Fin n) → ℝ} {ψ φ : ℝ → ℝ}
    {𝒢 : Fin q → Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {σ : ℝ} (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢)
    (hf : IsBregmanGenerator f) (hmfcq : HoldsMFCQ φ A b σ) {τSeq μSeq : ℕ → ℝ}
    (hτ_pos : ∀ k, 0 < τSeq k) (hτ_lim : Tendsto τSeq atTop (𝓝 0))
    (hμ_pos : ∀ k, 0 < μSeq k) (hμ_sum : Summable μSeq) :
    ∃ (εSeq : ℕ → ℝ) (xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n))
      (uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m)),
      IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq := by
  have hstep : ∀ (k : ℕ) (xk : {x : EuclideanSpace ℝ (Fin n) // x ∈ feasibleSet φ A b σ}),
      ∃ (εk : ℝ) (xTilde : EuclideanSpace ℝ (Fin n)) (uTilde : EuclideanSpace ℝ (Fin m)),
        0 < εk ∧
        εk ≤ min (girSigma φ A b σ xk.1) (min (Real.sqrt (girSigma φ A b σ xk.1)) (τSeq k)) ∧
        IsGirSubproblemApprox f ψ φ 𝒢 A b σ xk.1 εk (μSeq k) xTilde uTilde := by
    intro k ⟨xk, hxk⟩
    have hσk : 0 < girSigma φ A b σ xk := girSigma_pos h hmfcq hxk
    let εk : ℝ := min (girSigma φ A b σ xk) (min (Real.sqrt (girSigma φ A b σ xk)) (τSeq k))
    have hεk : 0 < εk := lt_min hσk (lt_min (Real.sqrt_pos.mpr hσk) (hτ_pos k))
    let ρ : ℝ := girBarL φ A b xk * 1
    have hrun := isGirAdmmRun_girAdmmIter h.1 𝒢 A b σ hσk.le zero_lt_one 1
      (girBarL_mul_pos h hxk zero_lt_one) (xk, 0, 0)
    obtain ⟨l, hl⟩ := (eventually_isGirSubproblemApprox_of_rho_eq_barL_mul h h𝒢 hf hmfcq hxk
      zero_lt_one one_mem_golden_Ioo hεk (hμ_pos k) hrun).exists
    exact ⟨εk, (girAdmmIter ψ φ 𝒢 A b σ xk 1 1 ρ (xk, 0, 0) l).1,
      (girAdmmIter ψ φ 𝒢 A b σ xk 1 1 ρ (xk, 0, 0) l).2.1, hεk, le_rfl, hl⟩
  choose εFn xTildeFn uTildeFn hεFn_pos hεFn_le hApproxFn using hstep
  let xSubSeq : ℕ → {x : EuclideanSpace ℝ (Fin n) // x ∈ feasibleSet φ A b σ} :=
    Nat.rec ⟨pinvVec A b, pinvVec_mem_feasibleSet h⟩ fun k xk ↦
      ⟨girRetract φ A b σ xk.1 (xTildeFn k xk), girRetract_mem_feasibleSet h xk.2 _⟩
  refine ⟨fun k ↦ εFn k (xSubSeq k), fun k ↦ (xSubSeq k).1,
    fun k ↦ match k with | 0 => 0 | k + 1 => xTildeFn k (xSubSeq k),
    fun k ↦ match k with | 0 => 0 | k + 1 => uTildeFn k (xSubSeq k),
    isGirRun_iff.mpr ⟨hτ_pos, hτ_lim, hμ_pos, hμ_sum, rfl, fun k ↦
      ⟨hεFn_pos k (xSubSeq k), hεFn_le k (xSubSeq k), hApproxFn k (xSubSeq k), rfl⟩⟩⟩

/-- Global existence of an `IsGirRun` execution trace under `IsSigmaNonDegenerate φ m σ`. -/
theorem exists_isGirRun_of_isSigmaNonDegenerate {f : EuclideanSpace ℝ (Fin n) → ℝ} {ψ φ : ℝ → ℝ}
    {𝒢 : Fin q → Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {σ : ℝ} (h : IsModelAssumption ψ φ A b σ) (h𝒢 : IsGroupPartition 𝒢)
    (hf : IsBregmanGenerator f) (hσ : IsSigmaNonDegenerate φ m σ) {τSeq μSeq : ℕ → ℝ}
    (hτ_pos : ∀ k, 0 < τSeq k) (hτ_lim : Tendsto τSeq atTop (𝓝 0))
    (hμ_pos : ∀ k, 0 < μSeq k) (hμ_sum : Summable μSeq) :
    ∃ (εSeq : ℕ → ℝ) (xSeq xTildeSeq : ℕ → EuclideanSpace ℝ (Fin n))
      (uTildeSeq : ℕ → EuclideanSpace ℝ (Fin m)),
      IsGirRun f ψ φ 𝒢 A b σ τSeq μSeq εSeq xSeq xTildeSeq uTildeSeq :=
  exists_isGirRun h h𝒢 hf (holdsMFCQ_of_isSigmaNonDegenerate h hσ) hτ_pos hτ_lim hμ_pos hμ_sum

end

end Papers.arxiv_2511_19163
