module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze,
   "A Quantitative Cramér-Wold Theorem for Zolotarev Distances", arXiv:2506.17745,
   https://arxiv.org/abs/2506.17745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17745.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Choose.Sum
import Papers.arxiv_2506_17745.Cutoff
import Papers.arxiv_2506_17745.ZolotarevSeminorm

/-!
# Section 5: Reduction to Compactly Supported Functions

Formalization of Section 5 (finiteness of the truncated Zolotarev semi-norm and Lemma 5.1) from
Sergey G. Bobkov and Friedrich Götze, *A Quantitative Cramér–Wold Theorem for Zolotarev
Distances* (`arXiv:2506.17745`).

## Main declarations

- `Papers.arxiv_2506_17745.hasFiniteMomentSM_of_le`,
  `Papers.arxiv_2506_17745.hasFiniteMomentSM_of_hasMomentBoundSM`: monotonicity of finite
  absolute moments for finite signed measures.
- `Papers.arxiv_2506_17745.zolotarevTruncESeminorm_le`,
  `Papers.arxiv_2506_17745.zolotarevTruncESeminorm_ne_top`,
  `Papers.arxiv_2506_17745.zolotarevTruncSeminorm_le`: total-variation bound and finiteness
  of the truncated Zolotarev semi-norm `‖s‖_{ζ_p(r)}`.
- `Papers.arxiv_2506_17745.truncConst`,
  `Papers.arxiv_2506_17745.lemma_5_1_compact_reduction_explicit`,
  `Papers.arxiv_2506_17745.lemma_5_1_compact_reduction`: Lemma 5.1 reducing `‖s‖_{ζ_p}` to
  `‖s‖_{ζ_p(r)}` plus a `q`-th moment tail term.

## Source correspondence

- `Cramer-Wold.for.Zolotarev.distance.4.tex`, Section 5
  (lines 828–959): eq. `(5.1)`–`(5.10)`, total-variation finiteness bound for `‖λ‖_{ζ_p(r)}`,
  and Lemma 5.1.
-/

public section

namespace Papers.arxiv_2506_17745

open scoped ENNReal NNReal MeasureTheory BigOperators Convolution Topology
open MeasureTheory Set Filter

/-! ### Moment monotonicity and finiteness of the truncated semi-norm -/

/-- A finite signed measure with finite `q`-th absolute moment has finite `p`-th absolute moment
for every `0 ≤ p ≤ q`. -/
theorem hasFiniteMomentSM_of_le {d : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    {s : SignedMeasure (EuclideanSpace ℝ (Fin d))} (hs : HasFiniteMomentSM q s) :
    HasFiniteMomentSM p s := by
  rw [hasFiniteMomentSM_iff] at hs ⊢
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr hp
  refine ((integrable_const (1 : ℝ)).add hs).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) p)]
  simp only [Pi.add_apply]
  by_cases hx : ‖x‖ ≤ 1
  · have h1 : ‖x‖ ^ p ≤ 1 := Real.rpow_le_one (norm_nonneg x) hx hp
    linarith [Real.rpow_nonneg (norm_nonneg x) q]
  · push Not at hx
    have h2 : ‖x‖ ^ p ≤ ‖x‖ ^ q := Real.rpow_le_rpow_of_exponent_le hx.le hpq
    linarith

/-- Any signed measure satisfying `HasMomentBoundSM q b s` has finite `p`-th moment for
`0 ≤ p ≤ q`. -/
theorem hasFiniteMomentSM_of_hasMomentBoundSM {d : ℕ} {p q b : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    {s : SignedMeasure (EuclideanSpace ℝ (Fin d))} (hs : HasMomentBoundSM q b s) :
    HasFiniteMomentSM p s :=
  hasFiniteMomentSM_of_le hp hpq ((hasMomentBoundSM_iff q b s).mp hs).1

/-- Extended-real total-variation upper bound on the truncated Zolotarev semi-norm
(`Cramer-Wold.for.Zolotarev.distance.4.tex:851-854`). -/
theorem zolotarevTruncESeminorm_le {d p : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    zolotarevTruncESeminorm p r s ≤
      ENNReal.ofReal ((r ^ p / (p.factorial : ℝ)) * (d : ℝ) ^ ((p : ℝ) / 2) * tvNorm s) := by
  rw [zolotarevTruncESeminorm_def]
  refine iSup₂_le fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
  rcases (isCompactTestFun_iff p r u).mp hu with ⟨hcd, hsupp, h0, hbpd⟩
  let M : ℝ := (r ^ p / (p.factorial : ℝ)) * (d : ℝ) ^ ((p : ℝ) / 2)
  have hM_nonneg : 0 ≤ M := by positivity
  have hbound : ∀ x : EuclideanSpace ℝ (Fin d), |u x| ≤ M := fun x ↦ by
    by_cases hx : r < ‖x‖
    · rw [hsupp x hx, abs_zero]; exact hM_nonneg
    · push Not at hx
      calc |u x|
          ≤ ((p.factorial : ℝ)⁻¹) * (d : ℝ) ^ ((p : ℝ) / 2) * ‖x‖ ^ p :=
            abs_apply_le_of_zeroJet hbpd h0 x
        _ ≤ ((p.factorial : ℝ)⁻¹) * (d : ℝ) ^ ((p : ℝ) / 2) * r ^ p := by
            gcongr
        _ = M := by simp only [M, div_eq_mul_inv]; ring
  have hint_u : Integrable u s.totalVariation :=
    (integrable_const M).mono' hcd.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hbound x)
  calc |signedIntegral s u|
      ≤ ∫ x, |u x| ∂s.totalVariation := abs_signedIntegral_le s hint_u
    _ ≤ ∫ _x, M ∂s.totalVariation :=
        integral_mono hint_u.abs (integrable_const M) hbound
    _ = M * tvNorm s := by rw [integral_const, smul_eq_mul, tvNorm_def, mul_comm]

/-- The extended-real truncated Zolotarev semi-norm is always finite for any finite signed
measure. -/
theorem zolotarevTruncESeminorm_ne_top {d p : ℕ} (r : ℝ)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    zolotarevTruncESeminorm p r s ≠ ⊤ := by
  by_cases hr : 0 ≤ r
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (zolotarevTruncESeminorm_le hr s)
  · push Not at hr
    have hzero : zolotarevTruncESeminorm p r s = 0 := by
      rw [zolotarevTruncESeminorm_def]
      refine le_antisymm (iSup₂_le fun u hu ↦ ?_) (bot_le)
      have hsupp := ((isCompactTestFun_iff p r u).mp hu).2.1
      have hu0 : u = fun _ ↦ (0 : ℝ) := funext fun x ↦ hsupp x (lt_of_lt_of_le hr (norm_nonneg x))
      rw [hu0, signedIntegral_zero_fun, abs_zero, ENNReal.ofReal_zero]
    rw [hzero]
    exact ENNReal.zero_ne_top

/-- Real-valued total-variation upper bound on the truncated Zolotarev semi-norm
(`Cramer-Wold.for.Zolotarev.distance.4.tex:851-854`). -/
theorem zolotarevTruncSeminorm_le {d p : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (s : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    zolotarevTruncSeminorm p r s ≤
      (r ^ p / (p.factorial : ℝ)) * (d : ℝ) ^ ((p : ℝ) / 2) * tvNorm s := by
  rw [zolotarevTruncSeminorm_def]
  have hnn : 0 ≤ (r ^ p / (p.factorial : ℝ)) * (d : ℝ) ^ ((p : ℝ) / 2) * tvNorm s := by
    have := tvNorm_nonneg s
    positivity
  exact ENNReal.toReal_le_of_le_ofReal hnn (zolotarevTruncESeminorm_le hr s)

/-! ### `C^∞` mollified radial cutoff `ψ_η` -/

private theorem eq_zero_of_multiIndexLen_zero {d : ℕ} {α : Fin d → ℕ}
    (h : multiIndexLen α = 0) : α = 0 := funext fun i ↦ by
  have hle : α i ≤ multiIndexLen α := by
    rw [multiIndexLen_def]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  simpa using Nat.eq_zero_of_le_zero (h ▸ hle)

private theorem exists_split_of_multiIndexLen_succ {d n : ℕ} {α : Fin d → ℕ}
    (h : multiIndexLen α = n + 1) :
    ∃ (i : Fin d) (β : Fin d → ℕ),
      α = Function.update (0 : Fin d → ℕ) i 1 + β ∧ multiIndexLen β = n := by
  classical
  have ⟨i, hi⟩ : ∃ i : Fin d, 0 < α i := by
    by_contra h0; push Not at h0
    have hz : multiIndexLen α = 0 := by
      rw [multiIndexLen_def]; exact Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h0 i)
    omega
  let ei : Fin d → ℕ := Function.update 0 i 1
  let β : Fin d → ℕ := Function.update α i (α i - 1)
  have heq : ei + β = α := funext fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [ei, β]; omega
    · simp [ei, β, hji]
  have hadd := multiIndexLen_add ei β; rw [heq, h, multiIndexLen_single] at hadd
  exact ⟨i, β, heq.symm, by omega⟩

private theorem partialDeriv_single_eq_fderiv {d : ℕ} (i : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (1 : ℕ) u)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv (Function.update (0 : Fin d → ℕ) i 1) u x =
      fderiv ℝ u x (EuclideanSpace.single i 1) := by
  classical
  simpa [iteratedFDeriv_one_apply] using (iteratedFDeriv_eq_partialDeriv_of_count
    (Function.update (0 : Fin d → ℕ) i 1) (multiIndexLen_single i 1) hu x (fun _ : Fin 1 ↦ i)
    fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, Ne.symm hji]).symm

private theorem partialDeriv_single_eq_deriv {d : ℕ} (i : Fin d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (1 : ℕ) u)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv (Function.update (0 : Fin d → ℕ) i 1) u x =
      deriv (fun t : ℝ ↦ u (x + t • EuclideanSpace.single i 1)) 0 := by
  rw [partialDeriv_single_eq_fderiv i hu x]
  have h1 : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • EuclideanSpace.single i 1) := by
    simpa using (hu.differentiable (by simp) x).hasFDerivAt
  exact (h1.comp_hasDerivAt 0 (by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add x)
    ).deriv.symm

private theorem partialDeriv_congr_nhds {d : ℕ} (α : Fin d → ℕ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h : u =ᶠ[𝓝 x] v) : partialDeriv α u x = partialDeriv α v x := by
  rw [partialDeriv_def, partialDeriv_def,
    (Filter.EventuallyEq.iteratedFDeriv h (𝕜 := ℝ) (multiIndexLen α)).eq_of_nhds]

private noncomputable def mollifyTrunc {d : ℕ} (ρ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x

private theorem mollifyTrunc_eq_integral {d : ℕ} (ρ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : mollifyTrunc ρ u x = ∫ y, ρ y * u (x - y) := by
  simp [mollifyTrunc, MeasureTheory.convolution_def]

private theorem partialDeriv_single_mollifyTrunc {d : ℕ} {ρ v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_cs : HasCompactSupport ρ)
    (hv : ContDiff ℝ (1 : ℕ) v) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv (Function.update (0 : Fin d → ℕ) i 1) (mollifyTrunc ρ v) x =
      mollifyTrunc ρ (partialDeriv (Function.update (0 : Fin d → ℕ) i 1) v) x := by
  have hm_cd : ContDiff ℝ (⊤ : ℕ∞) (mollifyTrunc ρ v) :=
    hρ_cs.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
      hρ_cd hv.continuous.locallyIntegrable
  rw [partialDeriv_single_eq_deriv i (hm_cd.of_le (by simp)) x]
  simp only [mollifyTrunc_eq_integral]
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t y ↦ ρ y * v (x + t • ei - y)
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t y ↦ ρ y * fderiv ℝ v (x + t • ei - y) ei
  obtain ⟨R, hR⟩ := (hρ_cs.isCompact).isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (1 + max R 0)).exists_bound_of_continuousOn
    ((hv.continuous_fderiv (by simp)).clm_apply continuous_const).norm.continuousOn
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ max M 0 * ‖ρ y‖
  have hF_cont : ∀ t : ℝ, Continuous (F t) := fun _ ↦
    hρ_cd.continuous.mul (hv.continuous.comp (continuous_const.sub continuous_id))
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := bound) (μ := volume) (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable)
    ((hF_cont 0).integrable_of_hasCompactSupport hρ_cs.mul_right)
    (hρ_cd.continuous.mul (((hv.continuous_fderiv (by simp)).comp
      (continuous_const.sub continuous_id)).clm_apply continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun y t ht ↦ by
      by_cases hy : y ∈ tsupport ρ
      · have hyR : ‖y‖ ≤ max R 0 :=
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy : ‖y‖ ≤ R).trans
            (le_max_left R 0)
        have hmem : x + t • ei - y ∈ Metric.closedBall x (1 + max R 0) := by
          rw [Metric.mem_closedBall, dist_eq_norm, show x + t • ei - y - x = t • ei - y by abel]
          have ht1 : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, show ‖ei‖ = 1 by simp [ei], mul_one]; linarith
        have hle := hM (x + t • ei - y) hmem; rw [norm_norm] at hle; rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hle.trans (le_max_left M 0)) (norm_nonneg _)
      · simp [F', bound, image_eq_zero_of_notMem_tsupport hy])
    ((hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs).norm.const_mul (max M 0))
    (ae_of_all _ fun y t _ ↦
      (((hv.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
        (by simpa using (((hasDerivAt_id t).smul_const ei).const_add x).sub_const y)).const_mul _)
  rw [hd.2.deriv]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    simp only [F', zero_smul, add_zero, ei, partialDeriv_single_eq_fderiv i hv])

private theorem partialDeriv_mollifyTrunc {d : ℕ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_cs : HasCompactSupport ρ) :
    ∀ (n : ℕ) (α : Fin d → ℕ), multiIndexLen α = n → ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ},
      ContDiff ℝ (n : ℕ) u → ∀ x : EuclideanSpace ℝ (Fin d),
        partialDeriv α (mollifyTrunc ρ u) x = mollifyTrunc ρ (partialDeriv α u) x := by
  intro n; induction n with
  | zero =>
    intro α hα u _ x; obtain rfl := eq_zero_of_multiIndexLen_zero hα
    rw [partialDeriv_zero_index,
      show partialDeriv 0 u = u from funext fun y ↦ partialDeriv_zero_index u y]
  | succ n ih =>
    intro α hα u hu x
    rcases exists_split_of_multiIndexLen_succ hα with ⟨i, β, hα_eq, hlenβ⟩
    let ei : Fin d → ℕ := Function.update 0 i 1
    have hm_cd : ContDiff ℝ (⊤ : ℕ∞) (mollifyTrunc ρ u) :=
      hρ_cs.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
        hρ_cd hu.continuous.locallyIntegrable
    rw [hα_eq, partialDeriv_add_index ei β (hm_cd.of_le (by simp)) x,
      show partialDeriv β (mollifyTrunc ρ u) = mollifyTrunc ρ (partialDeriv β u) from
        funext fun y ↦ ih β hlenβ (hu.of_le (by exact_mod_cast Nat.le_succ n)) y,
      partialDeriv_single_mollifyTrunc hρ_cd hρ_cs
        (contDiff_partialDeriv β (by simpa [hlenβ, Nat.add_comm] using hu) le_rfl) i x]
    simp only [mollifyTrunc_eq_integral]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    change ρ y * partialDeriv ei (partialDeriv β u) (x - y) = ρ y * partialDeriv (ei + β) u (x - y)
    rw [← partialDeriv_add_index ei β (by simpa [ei, multiIndexLen_single, hlenβ, Nat.add_comm]
      using hu : ContDiff ℝ ((multiIndexLen ei + multiIndexLen β : ℕ) : WithTop ℕ∞) u) (x - y)]

private noncomputable def mollifierBump (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  { rIn := η / 2
    rOut := η
    rIn_pos := half_pos hη
    rIn_lt_rOut := half_lt_self hη }

private noncomputable def smoothCutoff (d p : ℕ) {η : ℝ} (hη : 0 < η)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  mollifyTrunc ((mollifierBump d hη).normed volume)
    (fun z ↦ cutoffPsi d p ((1 + 2 * η) • z)) x

private noncomputable def innerRadius (η : ℝ) : ℝ :=
  (1 / 2 : ℝ) / (1 + 2 * η) - η

private theorem innerRadius_pos {η : ℝ} (hη0 : 0 < η) (hη8 : η < 1 / 8) :
    0 < innerRadius η := by
  rw [innerRadius, sub_pos, lt_div_iff₀ (by linarith)]
  nlinarith

private theorem contDiff_smoothCutoff (d p : ℕ) (hp : 1 ≤ p) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothCutoff d p hη) := by
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ cutoffPsi d p ((1 + 2 * η) • z)) :=
    ((contDiff_cutoffPsi d p hp).continuous).comp (continuous_const_smul (1 + 2 * η))
  exact (mollifierBump d hη).hasCompactSupport_normed.contDiff_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (mollifierBump d hη).contDiff_normed hcont.locallyIntegrable

private theorem smoothCutoff_mem_Icc (d p : ℕ) {η : ℝ} (hη : 0 < η)
    (x : EuclideanSpace ℝ (Fin d)) :
    smoothCutoff d p hη x ∈ Set.Icc (0 : ℝ) 1 := by
  let φ := mollifierBump d hη
  rw [smoothCutoff, mollifyTrunc_eq_integral]
  refine ⟨integral_nonneg fun y ↦ mul_nonneg (φ.nonneg_normed y) (cutoffPsi_mem_Icc d p _).1, ?_⟩
  refine (integral_mono_of_nonneg
    (ae_of_all _ fun y ↦ mul_nonneg (φ.nonneg_normed y) (cutoffPsi_mem_Icc d p _).1)
    φ.integrable_normed (ae_of_all _ fun y ↦ ?_)).trans_eq φ.integral_normed
  exact (mul_le_mul_of_nonneg_left (cutoffPsi_mem_Icc d p _).2 (φ.nonneg_normed y)).trans_eq
    (mul_one _)

private theorem smoothCutoff_eq_zero (d p : ℕ) {η : ℝ} (hη0 : 0 < η) (hη8 : η < 1 / 8)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 1 ≤ ‖x‖) :
    smoothCutoff d p hη0 x = 0 := by
  let φ := mollifierBump d hη0
  rw [smoothCutoff, mollifyTrunc_eq_integral]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
  change φ.normed volume y * cutoffPsi d p ((1 + 2 * η) • (x - y)) = 0
  by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) η
  · have hy' : ‖y‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hsub : 1 - η ≤ ‖x - y‖ := by
      have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
      linarith
    have hnorm : 1 ≤ ‖(1 + 2 * η) • (x - y)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith
    rw [cutoffPsi_eq_zero d p hnorm, mul_zero]
  · have hφ0 : φ.normed volume y = 0 := by
      rw [← Function.notMem_support, φ.support_normed_eq]
      exact hy
    rw [hφ0, zero_mul]

private theorem smoothCutoff_eq_one (d p : ℕ) {η : ℝ} (hη0 : 0 < η)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ innerRadius η) :
    smoothCutoff d p hη0 x = 1 := by
  let φ := mollifierBump d hη0
  rw [smoothCutoff, mollifyTrunc_eq_integral]
  have hcongr : ∀ y : EuclideanSpace ℝ (Fin d),
      φ.normed volume y * cutoffPsi d p ((1 + 2 * η) • (x - y)) = φ.normed volume y := fun y ↦ by
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) η
    · have hy' : ‖y‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have hnorm : ‖(1 + 2 * η) • (x - y)‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        have hsub : ‖x - y‖ ≤ (1 / 2 : ℝ) / (1 + 2 * η) := by
          have := norm_sub_le x y
          rw [innerRadius] at hx
          linarith
        calc (1 + 2 * η) * ‖x - y‖
            ≤ (1 + 2 * η) * ((1 / 2 : ℝ) / (1 + 2 * η)) :=
              mul_le_mul_of_nonneg_left hsub (by linarith)
          _ = 1 / 2 := mul_div_cancel₀ _ (by linarith)
      rw [cutoffPsi_eq_one d p hnorm, mul_one]
    · have hφ0 : φ.normed volume y = 0 := by
        rw [← Function.notMem_support, φ.support_normed_eq]
        exact hy
      rw [hφ0, zero_mul]
  change ∫ y, φ.normed volume y * cutoffPsi d p ((1 + 2 * η) • (x - y)) = 1
  rw [integral_congr_ae (ae_of_all _ hcongr)]
  exact φ.integral_normed

private theorem abs_partialDeriv_smoothCutoff_le {d p : ℕ} (hp : 1 ≤ p)
    {η : ℝ} (hη0 : 0 < η) (hη8 : η < 1 / 8)
    (γ : Fin d → ℕ) (hγ : multiIndexLen γ ≤ p) (x : EuclideanSpace ℝ (Fin d)) :
    |partialDeriv γ (smoothCutoff d p hη0) x| ≤ (256 : ℝ) ^ p * (p : ℝ) ^ (multiIndexLen γ) := by
  let φ := mollifierBump d hη0
  let a : ℝ := 1 + 2 * η
  have hcd_psi : ContDiff ℝ (multiIndexLen γ) (cutoffPsi d p) :=
    (contDiff_cutoffPsi d p hp).of_le (by exact_mod_cast hγ)
  have hcd_scaled : ContDiff ℝ (multiIndexLen γ)
      (fun z : EuclideanSpace ℝ (Fin d) ↦ cutoffPsi d p (a • z)) :=
    hcd_psi.comp (contDiff_id.const_smul a)
  change |partialDeriv γ (mollifyTrunc (φ.normed volume)
    (fun z ↦ cutoffPsi d p (a • z))) x| ≤ _
  rw [partialDeriv_mollifyTrunc φ.contDiff_normed φ.hasCompactSupport_normed
    (multiIndexLen γ) γ rfl hcd_scaled x, mollifyTrunc_eq_integral]
  have ha_le : a ^ (multiIndexLen γ) ≤ (2 : ℝ) ^ p := by
    calc a ^ (multiIndexLen γ)
        ≤ (2 : ℝ) ^ (multiIndexLen γ) := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) hγ
  have hbound : ∀ y : EuclideanSpace ℝ (Fin d),
      |φ.normed volume y * partialDeriv γ (fun z ↦ cutoffPsi d p (a • z)) (x - y)| ≤
        φ.normed volume y * ((256 : ℝ) ^ p * (p : ℝ) ^ (multiIndexLen γ)) := fun y ↦ by
    rw [abs_mul, abs_of_nonneg (φ.nonneg_normed y),
      partialDeriv_comp_smul γ a hcd_psi (x - y), abs_mul,
      abs_of_nonneg (pow_nonneg (by linarith) _)]
    refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed y)
    calc a ^ (multiIndexLen γ) * |partialDeriv γ (cutoffPsi d p) (a • (x - y))|
        ≤ (2 : ℝ) ^ p * ((128 : ℝ) ^ p * (p : ℝ) ^ (multiIndexLen γ)) :=
          mul_le_mul ha_le (abs_partialDeriv_cutoffPsi_le hp γ hγ _) (abs_nonneg _) (by positivity)
      _ = (256 : ℝ) ^ p * (p : ℝ) ^ (multiIndexLen γ) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
  refine (abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
      (φ.integrable_normed.mul_const _) (ae_of_all _ hbound))).trans_eq ?_
  rw [integral_mul_const, φ.integral_normed, one_mul]

/-! ### Combinatorial and derivative bounds for the truncated test function -/

private theorem sum_multiIndexChoose_eq_two_pow {d : ℕ} (α : Fin d → ℕ) :
    ∑ β ∈ multiIndexIic α, (multiIndexChoose α β : ℝ) = (2 : ℝ) ^ (multiIndexLen α) := by
  have hIic : multiIndexIic α = Fintype.piFinset (fun i : Fin d ↦ Finset.Iic (α i)) := by
    ext β; simp [Fintype.mem_piFinset]
  have hnat : ∑ β ∈ multiIndexIic α, multiIndexChoose α β = 2 ^ (multiIndexLen α) := by
    calc ∑ β ∈ multiIndexIic α, multiIndexChoose α β
        = ∑ β ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.Iic (α i)),
            ∏ i : Fin d, Nat.choose (α i) (β i) := by
          rw [hIic]
          exact Finset.sum_congr rfl fun β _ ↦ multiIndexChoose_def α β
      _ = ∏ i : Fin d, ∑ k ∈ Finset.Iic (α i), Nat.choose (α i) k :=
          (Finset.prod_univ_sum (t := fun i : Fin d ↦ Finset.Iic (α i))
            (f := fun i k ↦ Nat.choose (α i) k)).symm
      _ = ∏ i : Fin d, 2 ^ (α i) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← Nat.range_succ_eq_Iic, Nat.sum_range_choose]
      _ = 2 ^ (multiIndexLen α) := by
          rw [Finset.prod_pow_eq_pow_sum, multiIndexLen_def]
  exact_mod_cast hnat

private theorem pow_div_factorial_le_three_pow (p m : ℕ) :
    (p : ℝ) ^ m / (m.factorial : ℝ) ≤ (3 : ℝ) ^ p := by
  have hsingle : (p : ℝ) ^ m / (m.factorial : ℝ) ≤
      ∑ k ∈ Finset.range (m + 1), (p : ℝ) ^ k / (k.factorial : ℝ) :=
    Finset.single_le_sum (f := fun k : ℕ ↦ (p : ℝ) ^ k / (k.factorial : ℝ))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hexp : ∑ k ∈ Finset.range (m + 1), (p : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (p : ℝ) :=
    Real.sum_le_exp_of_nonneg (Nat.cast_nonneg p) (m + 1)
  have h3 : Real.exp (p : ℝ) ≤ (3 : ℝ) ^ p := by
    have he1 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    calc Real.exp (p : ℝ)
        = Real.exp ((p : ℕ) * (1 : ℝ)) := by simp
      _ = (Real.exp 1) ^ p := Real.exp_nat_mul 1 p
      _ ≤ (3 : ℝ) ^ p := pow_le_pow_left₀ (Real.exp_nonneg 1) he1 p
  exact (hsingle.trans hexp).trans h3

private theorem sum_abs_coord_le_sqrt_dim_mul_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin d, |x i|) ≤ (d : ℝ) ^ ((1 : ℝ) / 2) * ‖x‖ := by
  have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun i ↦ |x i|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hsq
  rw [show ∑ i : Fin d, (x i) ^ 2 = ‖x‖ ^ 2 by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]] at hsq
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg x), Real.sqrt_eq_rpow] at hsqrt
  simpa [one_div] using hsqrt

/-- Explicit universal constant `c = 2000` in the compact-reduction inequality of Lemma 5.1. -/
def truncConst : ℝ := 2000

theorem truncConst_def : truncConst = 2000 := by
  rw [truncConst]

theorem truncConst_pos : 0 < truncConst := by
  rw [truncConst_def]; norm_num

private theorem abs_partialDeriv_trunc_le {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    {r η : ℝ} (hr : 0 < r) (hη0 : 0 < η) (hη8 : η < 1 / 8)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hcd_u : ContDiff ℝ (⊤ : ℕ∞) u)
    (h0 : HasZeroJetAtZero p u) (hbpd : HasBoundedPartialDeriv p u)
    (α : Fin d → ℕ) (hα : multiIndexLen α = p) (x : EuclideanSpace ℝ (Fin d)) :
    |partialDeriv α (fun z ↦ u z * smoothCutoff d p hη0 (r⁻¹ • z)) x| ≤
      truncConst ^ p * (d : ℝ) ^ ((p : ℝ) / 2) := by
  let ψr : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ smoothCutoff d p hη0 (r⁻¹ • z)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) (smoothCutoff d p hη0) := contDiff_smoothCutoff d p hp hη0
  have hψr_cd : ContDiff ℝ (⊤ : ℕ∞) ψr := hψ_cd.comp (contDiff_id.const_smul r⁻¹)
  by_cases hxr : r < ‖x‖
  · have hzero : (fun z ↦ u z * ψr z) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hxr] with z hz
      have h1 : 1 ≤ ‖r⁻¹ • z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          inv_mul_eq_div, one_le_div hr]
        exact hz.le
      simp [ψr, smoothCutoff_eq_zero d p hη0 hη8 h1]
    rw [partialDeriv_congr_nhds α hzero, partialDeriv_zero_fun, abs_zero]
    have := truncConst_pos
    positivity
  · push Not at hxr
    rw [partialDeriv_mul_leibniz α (hcd_u.of_le (by simp)) (hψr_cd.of_le (by simp)) x]
    have hterm : ∀ β ∈ multiIndexIic α,
        |(multiIndexChoose α β : ℝ) * partialDeriv β u x * partialDeriv (α - β) ψr x| ≤
          (multiIndexChoose α β : ℝ) * ((256 : ℝ) ^ p * (3 : ℝ) ^ p * (d : ℝ) ^ ((p : ℝ) / 2)) := by
      intro β hβ
      have hβ_le : multiIndexLen β ≤ p := by
        rw [← hα, multiIndexLen_def, multiIndexLen_def]
        exact Finset.sum_le_sum fun i _ ↦ (mem_multiIndexIic_iff.mp hβ) i
      have hsub_len : multiIndexLen (α - β) = p - multiIndexLen β := by
        have hadd : (α - β) + β = α := funext fun i ↦ by
          have hi := (mem_multiIndexIic_iff.mp hβ) i
          simp only [Pi.add_apply, Pi.sub_apply]; omega
        have := multiIndexLen_add (α - β) β
        rw [hadd, hα] at this; omega
      set m : ℕ := p - multiIndexLen β
      have hdu : |partialDeriv β u x| ≤
          ((m.factorial : ℝ)⁻¹) * (d : ℝ) ^ ((m : ℝ) / 2) * r ^ m := by
        have h1 := lemma_2_2_partialDeriv_bound hbpd h0 β hβ_le x
        have hcs : (∑ i : Fin d, |x i|) ≤ (d : ℝ) ^ ((1 : ℝ) / 2) * r :=
          (sum_abs_coord_le_sqrt_dim_mul_norm x).trans
            (mul_le_mul_of_nonneg_left hxr (by positivity))
        have hpow : (∑ i : Fin d, |x i|) ^ m ≤ (d : ℝ) ^ ((m : ℝ) / 2) * r ^ m :=
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hcs m).trans_eq <| by
            rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ ((1 : ℝ) / 2)) m,
              ← Real.rpow_mul (Nat.cast_nonneg d)]; ring_nf
        exact (h1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))).trans_eq (by ring)
      have hd_le : (d : ℝ) ^ ((m : ℝ) / 2) ≤ (d : ℝ) ^ ((p : ℝ) / 2) := by
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) ?_
        have hmp : (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : m ≤ p)
        linarith
      have hdψ : |partialDeriv (α - β) ψr x| ≤
          (r⁻¹) ^ m * ((256 : ℝ) ^ p * (p : ℝ) ^ m) := by
        change |partialDeriv (α - β) (fun z ↦ smoothCutoff d p hη0 (r⁻¹ • z)) x| ≤ _
        rw [partialDeriv_comp_smul (α - β) r⁻¹ (hψ_cd.of_le (by simp)) x,
          hsub_len, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) m)]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr hr.le) m)
        simpa only [hsub_len] using
          abs_partialDeriv_smoothCutoff_le hp hη0 hη8 (α - β) (by omega) (r⁻¹ • x)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hpow_fact := pow_div_factorial_le_three_pow p m
      calc |partialDeriv β u x| * |partialDeriv (α - β) ψr x|
          ≤ (((m.factorial : ℝ)⁻¹) * (d : ℝ) ^ ((m : ℝ) / 2) * r ^ m) *
              ((r⁻¹) ^ m * ((256 : ℝ) ^ p * (p : ℝ) ^ m)) :=
            mul_le_mul hdu hdψ (abs_nonneg _) (by positivity)
        _ = (256 : ℝ) ^ p * ((p : ℝ) ^ m / (m.factorial : ℝ)) *
              (d : ℝ) ^ ((m : ℝ) / 2) * (r * r⁻¹) ^ m := by
            rw [mul_pow, div_eq_mul_inv]; ring
        _ = (256 : ℝ) ^ p * ((p : ℝ) ^ m / (m.factorial : ℝ)) * (d : ℝ) ^ ((m : ℝ) / 2) := by
            rw [mul_inv_cancel₀ hr.ne', one_pow, mul_one]
        _ ≤ (256 : ℝ) ^ p * (3 : ℝ) ^ p * (d : ℝ) ^ ((p : ℝ) / 2) := by gcongr
    calc |∑ β ∈ multiIndexIic α,
            (multiIndexChoose α β : ℝ) * partialDeriv β u x * partialDeriv (α - β) ψr x|
        ≤ ∑ β ∈ multiIndexIic α,
            |(multiIndexChoose α β : ℝ) * partialDeriv β u x * partialDeriv (α - β) ψr x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ β ∈ multiIndexIic α,
            (multiIndexChoose α β : ℝ) *
              ((256 : ℝ) ^ p * (3 : ℝ) ^ p * (d : ℝ) ^ ((p : ℝ) / 2)) :=
          Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ p * ((256 : ℝ) ^ p * (3 : ℝ) ^ p * (d : ℝ) ^ ((p : ℝ) / 2)) := by
          rw [← Finset.sum_mul, sum_multiIndexChoose_eq_two_pow, hα]
      _ = (1536 : ℝ) ^ p * (d : ℝ) ^ ((p : ℝ) / 2) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]; norm_num
      _ ≤ truncConst ^ p * (d : ℝ) ^ ((p : ℝ) / 2) := by
          rw [truncConst_def]; gcongr; norm_num

private theorem abs_signedIntegral_le_of_eta {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    {q b r η : ℝ} (hq : (p : ℝ) < q) (hr : 0 < r) (hη0 : 0 < η) (hη8 : η < 1 / 8)
    {s : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hmom : HasMomentBoundSM q b s)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hcd_u : ContDiff ℝ (⊤ : ℕ∞) u)
    (h0 : HasZeroJetAtZero p u) (hbpd : HasBoundedPartialDeriv p u) :
    |signedIntegral s u| ≤
      truncConst ^ p * (d : ℝ) ^ ((p : ℝ) / 2) * zolotarevTruncSeminorm p r s +
        ((p.factorial : ℝ)⁻¹) * (d : ℝ) ^ ((p : ℝ) / 2) *
          (1 / (innerRadius η * r)) ^ (q - p) * b ^ q := by
  let ur : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ u z * smoothCutoff d p hη0 (r⁻¹ • z)
  let C : ℝ := truncConst ^ p * (d : ℝ) ^ ((p : ℝ) / 2)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hC_pos : 0 < C := by have := truncConst_pos; positivity
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) (smoothCutoff d p hη0) := contDiff_smoothCutoff d p hp hη0
  have hur_cd : ContDiff ℝ (⊤ : ℕ∞) ur :=
    hcd_u.mul (hψ_cd.comp (contDiff_id.const_smul r⁻¹))
  have hv_compact : IsCompactTestFun p r (fun z ↦ C⁻¹ * ur z) := by
    rw [isCompactTestFun_iff]
    refine ⟨contDiff_const.mul hur_cd, fun x hx ↦ ?_, ?_, ?_⟩
    · have h1 : 1 ≤ ‖r⁻¹ • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          inv_mul_eq_div, one_le_div hr]
        exact hx.le
      simp [ur, smoothCutoff_eq_zero d p hη0 hη8 h1]
    · rw [hasZeroJetAtZero_iff]
      intro α hα
      have heq0 : ur =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin d))] u := by
        have hrad_pos : 0 < innerRadius η * r := mul_pos (innerRadius_pos hη0 hη8) hr
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
          (by simpa using hrad_pos : ‖(0 : EuclideanSpace ℝ (Fin d))‖ < innerRadius η * r)]
          with z hz
        have hzr : ‖r⁻¹ • z‖ ≤ innerRadius η := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
            inv_mul_eq_div, div_le_iff₀ hr]
          exact hz.le
        simp [ur, smoothCutoff_eq_one d p hη0 hzr]
      rw [partialDeriv_const_mul α C⁻¹ (hur_cd.of_le (by simp)) 0,
        partialDeriv_congr_nhds α heq0, (hasZeroJetAtZero_iff p u).mp h0 α hα, mul_zero]
    · rw [hasBoundedPartialDeriv_iff]
      refine ⟨(contDiff_const.mul hur_cd).of_le (by simp), fun α hα x ↦ ?_⟩
      rw [partialDeriv_const_mul α C⁻¹ (hur_cd.of_le (by simp)) x, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hC_pos.le)]
      exact (mul_le_mul_of_nonneg_left
        (abs_partialDeriv_trunc_le hd hp hr hη0 hη8 hcd_u h0 hbpd α hα x)
        (inv_nonneg.mpr hC_pos.le)).trans_eq (inv_mul_cancel₀ hC_pos.ne')
  have hur_bound : |signedIntegral s ur| ≤ C * zolotarevTruncSeminorm p r s := by
    have hle_e : ENNReal.ofReal |signedIntegral s (fun z ↦ C⁻¹ * ur z)| ≤
        zolotarevTruncESeminorm p r s := by
      rw [zolotarevTruncESeminorm_def]
      exact le_iSup₂_of_le (fun z ↦ C⁻¹ * ur z) hv_compact le_rfl
    have hle_r : |signedIntegral s (fun z ↦ C⁻¹ * ur z)| ≤ zolotarevTruncSeminorm p r s := by
      rw [zolotarevTruncSeminorm_def, ← ENNReal.toReal_ofReal (abs_nonneg _)]
      exact ENNReal.toReal_mono (zolotarevTruncESeminorm_ne_top r s) hle_e
    rw [signedIntegral_const_mul, abs_mul, abs_of_pos (inv_pos.mpr hC_pos)] at hle_r
    calc |signedIntegral s ur|
        = C * (C⁻¹ * |signedIntegral s ur|) := by
          rw [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul]
      _ ≤ C * zolotarevTruncSeminorm p r s := mul_le_mul_of_nonneg_left hle_r hC_pos.le
  have hs_p : HasFiniteMomentSM (p : ℝ) s :=
    hasFiniteMomentSM_of_hasMomentBoundSM (Nat.cast_nonneg p) hq.le hmom
  have hu_int : Integrable u s.totalVariation := integrable_of_hasBoundedPartialDeriv hbpd hs_p
  have hur_int : Integrable ur s.totalVariation :=
    hu_int.norm.mono' hur_cd.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have hmem := smoothCutoff_mem_Icc d p hη0 (r⁻¹ • x)
      rw [abs_of_nonneg hmem.1]
      exact (mul_le_mul_of_nonneg_left hmem.2 (abs_nonneg _)).trans_eq (mul_one _))
  have hmom' := (hasMomentBoundSM_iff q b s).mp hmom
  have hs_q : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q) s.totalVariation :=
    (hasFiniteMomentSM_iff q s).mp hmom'.1
  let K : ℝ := ((p.factorial : ℝ)⁻¹) * (d : ℝ) ^ ((p : ℝ) / 2) *
    (1 / (innerRadius η * r)) ^ (q - p)
  have hrad_pos : 0 < innerRadius η * r := mul_pos (innerRadius_pos hη0 hη8) hr
  have hK_nonneg : 0 ≤ K := by positivity
  have hdiff_pt : ∀ x : EuclideanSpace ℝ (Fin d), |u x - ur x| ≤ K * ‖x‖ ^ q := fun x ↦ by
    by_cases hx : ‖x‖ ≤ innerRadius η * r
    · have hzr : ‖r⁻¹ • x‖ ≤ innerRadius η := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          inv_mul_eq_div, div_le_iff₀ hr]
        exact hx
      have h0eq : u x - ur x = 0 := by simp [ur, smoothCutoff_eq_one d p hη0 hzr]
      rw [h0eq, abs_zero]
      exact mul_nonneg hK_nonneg (Real.rpow_nonneg (norm_nonneg x) q)
    · push Not at hx
      have hmem := smoothCutoff_mem_Icc d p hη0 (r⁻¹ • x)
      have hdiff_le : |u x - ur x| ≤ |u x| := by
        rw [show u x - ur x = (1 - smoothCutoff d p hη0 (r⁻¹ • x)) * u x by simp [ur]; ring,
          abs_mul, abs_of_nonneg (by linarith [hmem.2])]
        exact (mul_le_mul_of_nonneg_right (by linarith [hmem.1]) (abs_nonneg _)).trans_eq
          (one_mul _)
      have hqp : 0 < q - (p : ℝ) := sub_pos.mpr hq
      have hnorm_pos : 0 < ‖x‖ := lt_trans hrad_pos hx
      have hpow_le : ‖x‖ ^ p ≤ (1 / (innerRadius η * r)) ^ (q - p) * ‖x‖ ^ q := by
        have hstep : (innerRadius η * r) ^ (q - p) * ‖x‖ ^ (p : ℝ) ≤ ‖x‖ ^ q := by
          calc (innerRadius η * r) ^ (q - p) * ‖x‖ ^ (p : ℝ)
              ≤ ‖x‖ ^ (q - p) * ‖x‖ ^ (p : ℝ) := by
                gcongr
            _ = ‖x‖ ^ q := by
                rw [← Real.rpow_add hnorm_pos, sub_add_cancel]
        rw [← Real.rpow_natCast ‖x‖ p, one_div, Real.inv_rpow hrad_pos.le]
        have hpos_rpow : 0 < (innerRadius η * r) ^ (q - p) := Real.rpow_pos_of_pos hrad_pos _
        calc ‖x‖ ^ (p : ℝ)
            = ((innerRadius η * r) ^ (q - p))⁻¹ *
                ((innerRadius η * r) ^ (q - p) * ‖x‖ ^ (p : ℝ)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hpos_rpow.ne', one_mul]
          _ ≤ ((innerRadius η * r) ^ (q - p))⁻¹ * ‖x‖ ^ q :=
              mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hpos_rpow.le)
      calc |u x - ur x|
          ≤ |u x| := hdiff_le
        _ ≤ ((p.factorial : ℝ)⁻¹) * (d : ℝ) ^ ((p : ℝ) / 2) * ‖x‖ ^ p :=
            abs_apply_le_of_zeroJet hbpd h0 x
        _ ≤ ((p.factorial : ℝ)⁻¹) * (d : ℝ) ^ ((p : ℝ) / 2) *
              ((1 / (innerRadius η * r)) ^ (q - p) * ‖x‖ ^ q) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = K * ‖x‖ ^ q := by simp only [K]; ring
  have htail : |signedIntegral s u - signedIntegral s ur| ≤ K * b ^ q := by
    rw [← signedIntegral_sub s hu_int hur_int]
    calc |signedIntegral s (fun x ↦ u x - ur x)|
        ≤ ∫ x, |u x - ur x| ∂s.totalVariation := abs_signedIntegral_le s (hu_int.sub hur_int)
      _ ≤ ∫ x, K * ‖x‖ ^ q ∂s.totalVariation :=
          integral_mono (hu_int.sub hur_int).abs (hs_q.const_mul K) hdiff_pt
      _ = K * ∫ x, ‖x‖ ^ q ∂s.totalVariation := integral_const_mul K _
      _ ≤ K * b ^ q := mul_le_mul_of_nonneg_left hmom'.2 hK_nonneg
  have htri : |signedIntegral s u| ≤
      |signedIntegral s ur| + |signedIntegral s u - signedIntegral s ur| := by
    simpa [add_comm] using
      abs_add_le (signedIntegral s ur) (signedIntegral s u - signedIntegral s ur)
  linarith

/-! ### Lemma 5.1: Reduction to compactly supported test functions -/

/-- **Lemma 5.1** (`Cramer-Wold.for.Zolotarev.distance.4.tex:859-865`, explicit constant form):
under vanishing moments up to order `p - 1` and a `q`-th absolute moment bound `∫ ‖x‖^q d|s| ≤ b^q`
(`q > p`), the Zolotarev semi-norm `‖s‖_{ζ_p}` is bounded by `truncConst^p d^{p/2} ‖s‖_{ζ_p(r)}`
plus `(p!)⁻¹ d^{p/2} (2 / r)^{q - p} b^q`. -/
theorem lemma_5_1_compact_reduction_explicit {d p : ℕ} (hp : 1 ≤ p) {q b r : ℝ}
    (hq : (p : ℝ) < q) (hb : 0 ≤ b) (hr : 0 < r)
    {s : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hzm : HasZeroMomentsUpTo p s) (hmom : HasMomentBoundSM q b s) :
    zolotarevSeminorm p s ≤
      truncConst ^ p * (d : ℝ) ^ ((p : ℝ) / 2) * zolotarevTruncSeminorm p r s +
        ((p.factorial : ℝ)⁻¹) * (d : ℝ) ^ ((p : ℝ) / 2) * (2 / r) ^ (q - p) * b ^ q := by
  have hs_p : HasFiniteMomentSM (p : ℝ) s :=
    hasFiniteMomentSM_of_hasMomentBoundSM (Nat.cast_nonneg p) hq.le hmom
  have hrhs_nn : 0 ≤ truncConst ^ p * (d : ℝ) ^ ((p : ℝ) / 2) * zolotarevTruncSeminorm p r s +
      ((p.factorial : ℝ)⁻¹) * (d : ℝ) ^ ((p : ℝ) / 2) * (2 / r) ^ (q - p) * b ^ q := by
    have := truncConst_pos
    have := zolotarevTruncSeminorm_nonneg p r s
    have := Real.rpow_nonneg hb q
    positivity
  by_cases hd0 : d = 0
  · subst hd0
    have hzero : zolotarevESeminorm p s = 0 := by
      rw [lemma_2_1_zolotarevESeminorm_eq_iSup_smooth_zeroJet hp hs_p hzm]
      refine le_antisymm (iSup₂_le fun u ⟨_, h0, _⟩ ↦ ?_) bot_le
      have hu0 : u = fun _ ↦ (0 : ℝ) := funext fun x ↦ by
        rw [Subsingleton.elim x (0 : EuclideanSpace ℝ (Fin 0))]
        have h00 := (hasZeroJetAtZero_iff p u).mp h0 0
          (by rw [multiIndexLen_zero]; exact Nat.zero_le _)
        rwa [partialDeriv_zero_index] at h00
      rw [hu0, signedIntegral_zero_fun, abs_zero, ENNReal.ofReal_zero]
    rw [zolotarevSeminorm_def, hzero, ENNReal.toReal_zero]
    exact hrhs_nn
  · have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    rw [zolotarevSeminorm_def]
    refine ENNReal.toReal_le_of_le_ofReal hrhs_nn ?_
    rw [lemma_2_1_zolotarevESeminorm_eq_iSup_smooth_zeroJet hp hs_p hzm]
    refine iSup₂_le fun u ⟨hcd_u, h0, hbpd⟩ ↦ ENNReal.ofReal_le_ofReal ?_
    let η : ℕ → ℝ := fun n ↦ 1 / (16 * ((n : ℝ) + 1))
    have hη_pos : ∀ n : ℕ, 0 < η n := fun n ↦ by dsimp only [η]; positivity
    have hη_lt : ∀ n : ℕ, η n < 1 / 8 := fun n ↦ by
      dsimp only [η]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hη_t : Tendsto η atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [η, one_div, mul_inv] using h1.mul_const ((16 : ℝ)⁻¹)
    have hρ_t : Tendsto (fun n : ℕ ↦ innerRadius (η n)) atTop (𝓝 (1 / 2 : ℝ)) := by
      have hden : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 2 * η n) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hη_t.const_mul 2)
      have hdiv : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) / (1 + 2 * η n)) atTop (𝓝 (1 / 2 : ℝ)) := by
        simpa [div_eq_mul_inv] using (hden.inv₀ one_ne_zero).const_mul (1 / 2 : ℝ)
      simpa [innerRadius] using hdiv.sub hη_t
    have hinv_t : Tendsto (fun n : ℕ ↦ 1 / (innerRadius (η n) * r)) atTop (𝓝 (2 / r)) := by
      have hmul : Tendsto (fun n : ℕ ↦ innerRadius (η n) * r) atTop (𝓝 ((1 / 2 : ℝ) * r)) :=
        hρ_t.mul_const r
      have hne : (1 / 2 : ℝ) * r ≠ 0 := by positivity
      have hdiv : Tendsto (fun n : ℕ ↦ 1 / (innerRadius (η n) * r)) atTop
          (𝓝 (1 / ((1 / 2 : ℝ) * r))) := by
        simpa [one_div] using hmul.inv₀ hne
      have heq : (1 : ℝ) / ((1 / 2 : ℝ) * r) = 2 / r := by field_simp [hr.ne']
      rwa [heq] at hdiv
    have hrpow_t : Tendsto (fun n : ℕ ↦ (1 / (innerRadius (η n) * r)) ^ (q - p)) atTop
        (𝓝 ((2 / r) ^ (q - p))) :=
      hinv_t.rpow_const (Or.inl (div_pos two_pos hr).ne')
    have hrhs_t : Tendsto (fun n : ℕ ↦
        truncConst ^ p * (d : ℝ) ^ ((p : ℝ) / 2) * zolotarevTruncSeminorm p r s +
          ((p.factorial : ℝ)⁻¹) * (d : ℝ) ^ ((p : ℝ) / 2) *
            (1 / (innerRadius (η n) * r)) ^ (q - p) * b ^ q) atTop
        (𝓝 (truncConst ^ p * (d : ℝ) ^ ((p : ℝ) / 2) * zolotarevTruncSeminorm p r s +
          ((p.factorial : ℝ)⁻¹) * (d : ℝ) ^ ((p : ℝ) / 2) * (2 / r) ^ (q - p) * b ^ q)) :=
      tendsto_const_nhds.add ((hrpow_t.const_mul _).mul_const (b ^ q))
    exact ge_of_tendsto hrhs_t (Eventually.of_forall fun n ↦
      abs_signedIntegral_le_of_eta hd hp hq hr (hη_pos n) (hη_lt n) hmom hcd_u h0 hbpd)

/-- **Lemma 5.1** (`Cramer-Wold.for.Zolotarev.distance.4.tex:859-865`, eq. `(5.4)`):
there exists an absolute constant `c > 0` such that for every signed measure `s` with zero
mixed moments up to order `p - 1` and `∫ ‖x‖^q d|s| ≤ b^q` (`q > p`, `b ≥ 0`), and every `r > 0`,
`‖s‖_{ζ_p} ≤ c^p d^{p/2} ‖s‖_{ζ_p(r)} + (p!)⁻¹ d^{p/2} (2 / r)^{q - p} b^q`. -/
theorem lemma_5_1_compact_reduction :
    ∃ c : ℝ, 0 < c ∧ ∀ {d p : ℕ}, 1 ≤ p → ∀ {q b r : ℝ}, (p : ℝ) < q → 0 ≤ b → 0 < r →
      ∀ {s : SignedMeasure (EuclideanSpace ℝ (Fin d))},
        HasZeroMomentsUpTo p s → HasMomentBoundSM q b s →
        zolotarevSeminorm p s ≤
          c ^ p * (d : ℝ) ^ ((p : ℝ) / 2) * zolotarevTruncSeminorm p r s +
            ((p.factorial : ℝ)⁻¹) * (d : ℝ) ^ ((p : ℝ) / 2) * (2 / r) ^ (q - p) * b ^ q :=
  ⟨truncConst, truncConst_pos, fun {_ _} hp {_ _ _} hq hb hr {_} hzm hmom ↦
    lemma_5_1_compact_reduction_explicit hp hq hb hr hzm hmom⟩

end Papers.arxiv_2506_17745
