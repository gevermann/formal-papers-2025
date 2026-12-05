module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Thomas Madden, Yang Zheng,
   "An accelerated proximal bundle method for convex optimization", arXiv:2512.04523 (v2),
   https://arxiv.org/abs/2512.04523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04523.Basic

/-!
# Smooth Inexact Subgradient Bridge (`arXiv:2512.04523v2`)

Inexact subgradient interpretations of proximal bundle trial points and `ProxDescent` outputs,
smoothness-controlled $\varepsilon$-subgradient closeness, and the algebraic parameter-regime
bridge establishing the A-HPE inexactness condition for enlarged proximal step sizes from Section
4.2 and Appendices A.2–A.4 of Feng-Yi Liao, Thomas Madden, and Yang Zheng, *An accelerated
proximal bundle method for convex optimization* (`arXiv:2512.04523v2`).

## Main declarations

* `Papers.«arxiv-2512.04523».bundle_step_inexact_subdiff`:
  general inexact subdifferential representation of every bundle subproblem iterate
  (`prop:inexact-subgrad`).
* `Papers.«arxiv-2512.04523».prox_bundle_step_inexact_subdiff`,
  `Papers.«arxiv-2512.04523».prox_bundle_first_step_inexact_subdiff`,
  `Papers.«arxiv-2512.04523».prox_bundle_inexact_subdiff_of_step_le`,
  `Papers.«arxiv-2512.04523».proxDescent_single_step_inexact_subdiff`:
  smoothness-based step-size inexactness bounds and single-step A-HPE inexactness condition
  (`prop:inexact-subgrad`, `eq:A-HPE-condition`).
* `Papers.«arxiv-2512.04523».proxDescent_inexact_ppm_interp`:
  inexact proximal point interpretation of a `ProxDescent` output (`prop:inexact-ppm-interp`,
  `eq:inexact-iterate`).
* `Papers.«arxiv-2512.04523».norm_grad_sub_sq_le_two_mul_of_mem_realEpsSubdiff`,
  `Papers.«arxiv-2512.04523».norm_grad_sub_le_sqrt_two_mul_of_mem_realEpsSubdiff`:
  smoothness bound on the distance between the true gradient and an $\varepsilon$-subgradient
  (`lem:inexact-subgrad-closeness`).
* `Papers.«arxiv-2512.04523».smoothness_parameter_bound`:
  elementary algebraic verification of the smoothness parameter inequality
  (`eq:smoothness-parameter-bound`).
* `Papers.«arxiv-2512.04523».proxDescent_inexact_subdiff_of_smooth`:
  A-HPE inexactness guarantee for `ProxDescent` on $M$-smooth objectives under
  $\rho \ge M / c$ and $\beta \in [(c + 2\sqrt{c} + 2) / (c + 2\sqrt{c} + 3), 1)$
  (`lemma:smooth-epsilon-bound`, `eq:A-HPE-condition`).

## Source correspondence

Read against `main.tex` (`arXiv:2512.04523v2`):

* `\label{prop:inexact-subgrad}`: `bundle_step_inexact_subdiff`,
  `prox_bundle_step_inexact_subdiff`, `prox_bundle_first_step_inexact_subdiff`,
  `prox_bundle_inexact_subdiff_of_step_le`, `proxDescent_single_step_inexact_subdiff`.
* `\label{prop:inexact-ppm-interp}`, `\label{eq:inexact-iterate}`:
  `proxDescent_inexact_ppm_interp`.
* `\label{lem:inexact-subgrad-closeness}`:
  `norm_grad_sub_sq_le_two_mul_of_mem_realEpsSubdiff`,
  `norm_grad_sub_le_sqrt_two_mul_of_mem_realEpsSubdiff`.
* `\label{eq:smoothness-parameter-bound}`: `smoothness_parameter_bound`.
* `\label{lemma:smooth-epsilon-bound}`: `proxDescent_inexact_subdiff_of_smooth`.
-/

public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_04523

section InexactSubdiffBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inexact subdifferential representation at every inner bundle iteration
(`prop:inexact-subgrad`): for any convex lower model sequence `IsBundleModelSeq f ρ yₖ z fModel`
with `0 < ρ`, setting `gTilde = ρ • (yₖ - z (j + 1))` and
`epsTilde = f (z (j + 1)) - fModel j (z (j + 1))` yields `z (j + 1) = yₖ - ρ⁻¹ • gTilde`,
`0 ≤ epsTilde`, and `gTilde ∈ realEpsSubdiff f epsTilde (z (j + 1))`. -/
theorem bundle_step_inexact_subdiff {f : E → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {yₖ : E} {z : ℕ → E} {fModel : ℕ → E → ℝ}
    (hbm : IsBundleModelSeq f ρ yₖ z fModel) (j : ℕ) :
    let gTilde := ρ • (yₖ - z (j + 1))
    let epsTilde := f (z (j + 1)) - fModel j (z (j + 1))
    z (j + 1) = yₖ - ρ⁻¹ • gTilde ∧
    0 ≤ epsTilde ∧
    gTilde ∈ realEpsSubdiff f epsTilde (z (j + 1)) := by
  dsimp only
  set z₁ := z (j + 1)
  set gTilde := ρ • (yₖ - z₁)
  set epsTilde := f z₁ - fModel j z₁
  have hz_eq : z₁ = yₖ - ρ⁻¹ • gTilde := by
    simp only [gTilde, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul, sub_sub_self]
  have heps_nonneg : 0 ≤ epsTilde := sub_nonneg.2 (hbm.lower_approx j z₁)
  have hg_mem : gTilde ∈ realEpsSubdiff f epsTilde z₁ := by
    rw [mem_realEpsSubdiff_iff]
    intro y
    have hg_model : gTilde ∈ realSubdiff (fModel j) z₁ :=
      (isProxSubproblemMinimizer_iff_mem_realSubdiff (hbm.model_convex j) hρ).mp (hbm.trial_min j)
    have h1 := mem_realSubdiff_iff.mp hg_model y
    have h2 := hbm.lower_approx j y
    simp only [epsTilde]
    linarith
  exact ⟨hz_eq, heps_nonneg, hg_mem⟩

/-- Smoothness-refined inexact subdifferential bound at every inner bundle iteration
(`prop:inexact-subgrad`, `eq:A-HPE-condition`): for convex `M`-smooth `f` and `0 < ρ` with
`M ≤ ρ`, `vTilde = ρ • (yₖ - z (j + 1))` belongs to `realEpsSubdiff f epsTilde (z (j + 1))` with
`epsTilde = f (z (j + 1)) - fModel j (z (j + 1))`, `z (j + 1) = yₖ - ρ⁻¹ • vTilde`, and
`0 ≤ epsTilde ≤ (M / 2) * ‖z (j + 1) - z j‖ ^ 2`. -/
theorem prox_bundle_step_inexact_subdiff {f : E → ℝ} {g : E → E} {M ρ : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hρ : 0 < ρ) (hMρ : M ≤ ρ)
    {yₖ : E} {z : ℕ → E} {fModel : ℕ → E → ℝ}
    (hbm : IsBundleModelSeq f ρ yₖ z fModel) (j : ℕ) :
    let vTilde := ρ • (yₖ - z (j + 1))
    let epsTilde := f (z (j + 1)) - fModel j (z (j + 1))
    z (j + 1) = yₖ - ρ⁻¹ • vTilde ∧
    0 ≤ epsTilde ∧
    vTilde ∈ realEpsSubdiff f epsTilde (z (j + 1)) ∧
    epsTilde ≤ M / 2 * ‖z (j + 1) - z j‖ ^ 2 ∧
    2 * epsTilde ≤ ρ * ‖z (j + 1) - z j‖ ^ 2 := by
  dsimp only
  have hbase := bundle_step_inexact_subdiff hρ hbm j
  set z₁ := z (j + 1)
  set epsTilde := f z₁ - fModel j z₁
  obtain ⟨vj, hvj, hsubj⟩ := hbm.subgrad_lower j
  have hvj_eq : vj = g (z j) :=
    (mem_realSubdiff_iff_eq_grad_of_hasLipschitzGrad hconv hsmooth).mp hvj
  have hlow := hsubj z₁
  rw [hvj_eq] at hlow
  have hup := hsmooth.apply_le_add_inner_add_div_norm_sq (z j) z₁
  have heps_M : epsTilde ≤ M / 2 * ‖z₁ - z j‖ ^ 2 := by
    simp only [epsTilde]
    linarith
  have heps_ρ : 2 * epsTilde ≤ ρ * ‖z₁ - z j‖ ^ 2 := by
    have hM_le : M / 2 * ‖z₁ - z j‖ ^ 2 ≤ ρ / 2 * ‖z₁ - z j‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hMρ (by norm_num)) (sq_nonneg _)
    linarith
  exact ⟨hbase.1, hbase.2.1, hbase.2.2, heps_M, heps_ρ⟩

/-- At `j = 0` (`z 0 = yₖ`), the inexactness `epsTilde = f (z 1) - fModel 0 (z 1)` satisfies
`2 * epsTilde ≤ ρ * ‖z 1 - yₖ‖ ^ 2` (`prop:inexact-subgrad`, `eq:A-HPE-condition`). -/
theorem prox_bundle_first_step_inexact_subdiff {f : E → ℝ} {g : E → E} {M ρ : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hρ : 0 < ρ) (hMρ : M ≤ ρ)
    {yₖ : E} {z : ℕ → E} {fModel : ℕ → E → ℝ}
    (hbm : IsBundleModelSeq f ρ yₖ z fModel) :
    let vTilde := ρ • (yₖ - z 1)
    let epsTilde := f (z 1) - fModel 0 (z 1)
    z 1 = yₖ - ρ⁻¹ • vTilde ∧
    0 ≤ epsTilde ∧
    vTilde ∈ realEpsSubdiff f epsTilde (z 1) ∧
    2 * epsTilde ≤ ρ * ‖z 1 - yₖ‖ ^ 2 := by
  have h := prox_bundle_step_inexact_subdiff hconv hsmooth hρ hMρ hbm 0
  rw [hbm.init_eq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- Whenever `‖z (j + 1) - z j‖ ≤ ‖z (j + 1) - yₖ‖`, the `j`-th bundle trial point satisfies the
A-HPE inexactness condition `2 * epsTilde ≤ ρ * ‖z (j + 1) - yₖ‖ ^ 2` (`prop:inexact-subgrad`,
`eq:A-HPE-condition`). -/
theorem prox_bundle_inexact_subdiff_of_step_le {f : E → ℝ} {g : E → E} {M ρ : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hρ : 0 < ρ) (hMρ : M ≤ ρ)
    {yₖ : E} {z : ℕ → E} {fModel : ℕ → E → ℝ}
    (hbm : IsBundleModelSeq f ρ yₖ z fModel) (j : ℕ)
    (hstep : ‖z (j + 1) - z j‖ ≤ ‖z (j + 1) - yₖ‖) :
    let vTilde := ρ • (yₖ - z (j + 1))
    let epsTilde := f (z (j + 1)) - fModel j (z (j + 1))
    z (j + 1) = yₖ - ρ⁻¹ • vTilde ∧
    0 ≤ epsTilde ∧
    vTilde ∈ realEpsSubdiff f epsTilde (z (j + 1)) ∧
    2 * epsTilde ≤ ρ * ‖z (j + 1) - yₖ‖ ^ 2 := by
  have h := prox_bundle_step_inexact_subdiff hconv hsmooth hρ hMρ hbm j
  have hsq : ‖z (j + 1) - z j‖ ^ 2 ≤ ‖z (j + 1) - yₖ‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hstep 2
  have hmul : ρ * ‖z (j + 1) - z j‖ ^ 2 ≤ ρ * ‖z (j + 1) - yₖ‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hρ.le
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.trans hmul⟩

/-- When `ProxDescent(yₖ, β, ρ)` terminates in one step (`numNullSteps = 0`) with `M ≤ ρ`,
`xNext` satisfies the A-HPE inexactness condition (`prop:inexact-subgrad`,
`eq:A-HPE-condition`). -/
theorem proxDescent_single_step_inexact_subdiff {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hρ : 0 < ρ) (hMρ : M ≤ ρ) {yₖ xNext : E}
    (hout : IsProxDescentOutput f β ρ yₖ xNext 0) :
    ∃ (eps : ℝ) (v : E),
      0 ≤ eps ∧ v ∈ realEpsSubdiff f eps xNext ∧
      xNext = yₖ - ρ⁻¹ • v ∧ 2 * eps ≤ ρ * ‖xNext - yₖ‖ ^ 2 := by
  obtain ⟨z, fModel, hbm, _, _, hxNext⟩ := hout
  have h := prox_bundle_first_step_inexact_subdiff hconv hsmooth hρ hMρ hbm
  refine ⟨f (z 1) - fModel 0 (z 1), ρ • (yₖ - z 1), h.2.1, ?_, ?_, ?_⟩
  · rw [hxNext]
    exact h.2.2.1
  · rw [hxNext]
    exact h.1
  · rw [hxNext]
    exact h.2.2.2

/-- Inexact proximal point interpretation of a `ProxDescent` output (`prop:inexact-ppm-interp`,
`eq:inexact-iterate`): whenever `0 < β` and `0 < ρ`, any output `xNext` of `ProxDescent(yₖ, β, ρ)`
admits `0 ≤ eps` and `v ∈ realEpsSubdiff f eps xNext` such that `xNext = yₖ - ρ⁻¹ • v` and
`eps ≤ ((1 - β) / β) * (f yₖ - f xNext)`. -/
theorem proxDescent_inexact_ppm_interp {f : E → ℝ} {β ρ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    {yₖ xNext : E} {numNullSteps : ℕ}
    (hout : IsProxDescentOutput f β ρ yₖ xNext numNullSteps) :
    ∃ (eps : ℝ) (v : E),
      0 ≤ eps ∧ v ∈ realEpsSubdiff f eps xNext ∧
      xNext = yₖ - ρ⁻¹ • v ∧ eps ≤ (1 - β) / β * (f yₖ - f xNext) := by
  obtain ⟨z, fModel, hbm, _, htest, hxNext⟩ := hout
  have hstep := bundle_step_inexact_subdiff hρ hbm numNullSteps
  rw [← hxNext] at hstep htest
  refine ⟨f xNext - fModel numNullSteps xNext, ρ • (yₖ - xNext),
    hstep.2.1, hstep.2.2, hstep.1, ?_⟩
  rw [satisfiesDescentTest_iff] at htest
  have hmul : β * (f xNext - fModel numNullSteps xNext) ≤ (1 - β) * (f yₖ - f xNext) := by
    linarith
  have hdiv := (le_div_iff₀ hβ).mpr (by linarith : (f xNext - fModel numNullSteps xNext) * β ≤
    (1 - β) * (f yₖ - f xNext))
  rw [div_mul_eq_mul_div]
  exact hdiv

/-- Squared gradient-to-inexact-subgradient distance bound (`lem:inexact-subgrad-closeness`):
if `f` has `M`-Lipschitz gradient `g` and `v ∈ realEpsSubdiff f ε x`, then
`‖g x - v‖ ^ 2 ≤ 2 * M * ε`. -/
theorem norm_grad_sub_sq_le_two_mul_of_mem_realEpsSubdiff {f : E → ℝ} {g : E → E} {M ε : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad M f g) {x v : E} (hv : v ∈ realEpsSubdiff f ε x) :
    ‖g x - v‖ ^ 2 ≤ 2 * M * ε := by
  set d : E := g x - v
  have hstep : ∀ t : ℝ, t * ‖d‖ ^ 2 - M / 2 * t ^ 2 * ‖d‖ ^ 2 ≤ ε := by
    intro t
    set y : E := x - t • d
    have hlow := mem_realEpsSubdiff_iff.mp hv y
    have hup := hsmooth.apply_le_add_inner_add_div_norm_sq x y
    have hyx : y - x = -(t • d) := by
      dsimp only [y]
      abel
    have hnorm_y : ‖y - x‖ ^ 2 = t ^ 2 * ‖d‖ ^ 2 := by
      rw [hyx, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hinner_diff : ⟪g x, y - x⟫ - ⟪v, y - x⟫ = -t * ‖d‖ ^ 2 := by
      rw [← inner_sub_left, hyx, inner_neg_right, real_inner_smul_right,
        show ⟪g x - v, d⟫ = ‖d‖ ^ 2 from real_inner_self_eq_norm_sq d]
      ring
    rw [hnorm_y] at hup
    linarith
  rcases eq_or_lt_of_le hsmooth.nonneg with hM0 | hMpos
  · rw [← hM0, mul_zero, zero_mul]
    by_contra hlt
    push Not at hlt
    have hspec := hstep ((ε + 1) / ‖d‖ ^ 2)
    rw [← hM0, zero_div, zero_mul, zero_mul, sub_zero, div_mul_cancel₀ _ hlt.ne'] at hspec
    linarith
  · have hspec := hstep M⁻¹
    have hcoeff : M⁻¹ * ‖d‖ ^ 2 - M / 2 * (M⁻¹) ^ 2 * ‖d‖ ^ 2 = ‖d‖ ^ 2 / (2 * M) := by
      field_simp [hMpos.ne']
      ring
    rw [hcoeff] at hspec
    have h2M : 0 < 2 * M := by linarith
    linarith [(div_le_iff₀ h2M).mp hspec]

/-- Gradient-to-inexact-subgradient closeness (`lem:inexact-subgrad-closeness`): if `f` has
`M`-Lipschitz gradient `g` and `v ∈ realEpsSubdiff f ε x`, then
`‖g x - v‖ ≤ Real.sqrt (2 * M * ε)`. -/
theorem norm_grad_sub_le_sqrt_two_mul_of_mem_realEpsSubdiff {f : E → ℝ} {g : E → E} {M ε : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad M f g) {x v : E} (hv : v ∈ realEpsSubdiff f ε x) :
    ‖g x - v‖ ≤ Real.sqrt (2 * M * ε) :=
  Real.le_sqrt_of_sq_le (norm_grad_sub_sq_le_two_mul_of_mem_realEpsSubdiff hsmooth hv)

end InexactSubdiffBridge

section ParameterBoundAndSmoothBridge

/-- Algebraic smoothness parameter inequality (`eq:smoothness-parameter-bound`): for `0 ≤ M`,
`0 < c`, `0 < ρ` with `M / c ≤ ρ`, and
`(c + 2 * √c + 2) / (c + 2 * √c + 3) ≤ β < 1`, setting `b = (1 - β) / β` satisfies
`b ^ 2 * (M + b⁻¹ * (ρ + M / 2) + √(M ^ 2 + 2 * M * b⁻¹ * (ρ + M / 2))) ≤ ρ / 2`. -/
theorem smoothness_parameter_bound {M c ρ β : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hρ : 0 < ρ)
    (hMρ : M / c ≤ ρ)
    (hβ_lo : (c + 2 * Real.sqrt c + 2) / (c + 2 * Real.sqrt c + 3) ≤ β)
    (hβ_hi : β < 1) :
    let b := (1 - β) / β
    b ^ 2 * (M + b⁻¹ * (ρ + M / 2) + Real.sqrt (M ^ 2 + 2 * M * b⁻¹ * (ρ + M / 2))) ≤ ρ / 2 := by
  dsimp only
  set s : ℝ := Real.sqrt c
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc
  have hs_sq : s ^ 2 = c := Real.sq_sqrt hc.le
  set d : ℝ := c + 2 * s + 2
  have hd_pos : 0 < d := by positivity
  have hd1_pos : 0 < d + 1 := by linarith
  have hβ_lo' : d / (d + 1) ≤ β := by
    have h3 : c + 2 * Real.sqrt c + 3 = d + 1 := by dsimp only [d, s]; ring
    simpa only [d, s, h3] using hβ_lo
  have hβ_pos : 0 < β := lt_of_lt_of_le (div_pos hd_pos hd1_pos) hβ_lo'
  set b : ℝ := (1 - β) / β
  have hb_pos : 0 < b := div_pos (sub_pos.mpr hβ_hi) hβ_pos
  have hb_le : b ≤ d⁻¹ := by
    have h1 : d ≤ β * (d + 1) := (div_le_iff₀ hd1_pos).mp hβ_lo'
    have h2 : (1 - β) * d ≤ β := by linarith
    have h3 : b * d ≤ 1 := by
      rw [show b * d = (1 - β) * d / β by dsimp only [b]; ring]
      exact (div_le_one hβ_pos).mpr h2
    rw [← one_div]
    exact (le_div_iff₀ hd_pos).mpr h3
  have hM_le : M ≤ s ^ 2 * ρ := by
    rw [hs_sq]
    exact (div_le_iff₀ hc).mp hMρ |>.trans_eq (mul_comm ρ c)
  have hlhs_eq :
      b ^ 2 * (M + b⁻¹ * (ρ + M / 2) + Real.sqrt (M ^ 2 + 2 * M * b⁻¹ * (ρ + M / 2))) =
        b ^ 2 * M + b * (ρ + M / 2) +
          Real.sqrt (b ^ 4 * M ^ 2 + 2 * b ^ 3 * M * (ρ + M / 2)) := by
    have hsqrt_mul :
        b ^ 2 * Real.sqrt (M ^ 2 + 2 * M * b⁻¹ * (ρ + M / 2)) =
          Real.sqrt (b ^ 4 * M ^ 2 + 2 * b ^ 3 * M * (ρ + M / 2)) := by
      have h1 : b ^ 2 = Real.sqrt (b ^ 4) := by
        rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg b)]
      rw [h1, ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hb_pos.ne']
    have hmid : b ^ 2 * (b⁻¹ * (ρ + M / 2)) = b * (ρ + M / 2) := by
      field_simp [hb_pos.ne']
    calc
      b ^ 2 * (M + b⁻¹ * (ρ + M / 2) + Real.sqrt (M ^ 2 + 2 * M * b⁻¹ * (ρ + M / 2)))
          = b ^ 2 * M + b ^ 2 * (b⁻¹ * (ρ + M / 2)) +
              b ^ 2 * Real.sqrt (M ^ 2 + 2 * M * b⁻¹ * (ρ + M / 2)) := by ring
      _ = b ^ 2 * M + b * (ρ + M / 2) +
            Real.sqrt (b ^ 4 * M ^ 2 + 2 * b ^ 3 * M * (ρ + M / 2)) := by
          rw [hmid, hsqrt_mul]
  rw [hlhs_eq]
  have hterm1 : b ^ 2 * M ≤ (d⁻¹) ^ 2 * (s ^ 2 * ρ) := by
    gcongr
  have hterm2 : b * (ρ + M / 2) ≤ d⁻¹ * (ρ + s ^ 2 * ρ / 2) := by
    gcongr
  have hrad_le :
      b ^ 4 * M ^ 2 + 2 * b ^ 3 * M * (ρ + M / 2) ≤
        (d⁻¹) ^ 4 * (s ^ 2 * ρ) ^ 2 + 2 * (d⁻¹) ^ 3 * (s ^ 2 * ρ) * (ρ + s ^ 2 * ρ / 2) := by
    gcongr
  have hterm3 :
      Real.sqrt (b ^ 4 * M ^ 2 + 2 * b ^ 3 * M * (ρ + M / 2)) ≤
        (d⁻¹) ^ 2 * ρ * s * (s ^ 2 + s + 2) := by
    have hrad_sq :
        (d⁻¹) ^ 4 * (s ^ 2 * ρ) ^ 2 + 2 * (d⁻¹) ^ 3 * (s ^ 2 * ρ) * (ρ + s ^ 2 * ρ / 2) =
          ((d⁻¹) ^ 2 * ρ * s * (s ^ 2 + s + 2)) ^ 2 := by
      have hd_eq : d = s ^ 2 + 2 * s + 2 := by dsimp only [d]; rw [hs_sq]
      field_simp [hd_pos.ne']
      rw [hd_eq]
      ring
    calc
      Real.sqrt (b ^ 4 * M ^ 2 + 2 * b ^ 3 * M * (ρ + M / 2))
          ≤ Real.sqrt (((d⁻¹) ^ 2 * ρ * s * (s ^ 2 + s + 2)) ^ 2) := by
            rw [← hrad_sq]
            exact Real.sqrt_le_sqrt hrad_le
      _ = (d⁻¹) ^ 2 * ρ * s * (s ^ 2 + s + 2) := Real.sqrt_sq (by positivity)
  have hsum_eq :
      (d⁻¹) ^ 2 * (s ^ 2 * ρ) + d⁻¹ * (ρ + s ^ 2 * ρ / 2) +
          (d⁻¹) ^ 2 * ρ * s * (s ^ 2 + s + 2) = ρ / 2 := by
    have hd_eq : d = s ^ 2 + 2 * s + 2 := by dsimp only [d]; rw [hs_sq]
    field_simp [hd_pos.ne']
    rw [hd_eq]
    ring
  linarith

private theorem sq_le_of_sq_le_linear_add {t A C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hquad : t ^ 2 ≤ A * t + C) :
    t ^ 2 ≤ A ^ 2 / 2 + C + A * Real.sqrt (C + A ^ 2 / 4) := by
  have hcomp : (t - A / 2) ^ 2 ≤ C + A ^ 2 / 4 := by linarith
  have ht_le : t ≤ A / 2 + Real.sqrt (C + A ^ 2 / 4) := by
    have h1 := Real.le_sqrt_of_sq_le hcomp
    linarith
  have hsq := pow_le_pow_left₀ ht ht_le 2
  have hrad_nn : 0 ≤ C + A ^ 2 / 4 := by positivity
  have hexp :
      (A / 2 + Real.sqrt (C + A ^ 2 / 4)) ^ 2 =
        A ^ 2 / 2 + C + A * Real.sqrt (C + A ^ 2 / 4) := by
    have hsq_sqrt : Real.sqrt (C + A ^ 2 / 4) ^ 2 = C + A ^ 2 / 4 := Real.sq_sqrt hrad_nn
    nlinarith
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A-HPE inexactness guarantee for `ProxDescent` on `M`-smooth objectives
(`lemma:smooth-epsilon-bound`, `eq:A-HPE-condition`): under `hsmooth : HasLipschitzGrad M f g`,
`0 < c`, `0 < ρ` with `M / c ≤ ρ`, and `(c + 2 * √c + 2) / (c + 2 * √c + 3) ≤ β < 1`, any
output `xNext` of `ProxDescent(yₖ, β, ρ)` satisfies `xNext = yₖ - ρ⁻¹ • v`,
`v ∈ realEpsSubdiff f eps xNext`, `0 ≤ eps`, and `2 * eps ≤ ρ * ‖xNext - yₖ‖ ^ 2`. -/
theorem proxDescent_inexact_subdiff_of_smooth {f : E → ℝ} {g : E → E} {M c ρ β : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad M f g) (hc : 0 < c) (hρ : 0 < ρ)
    (hMρ : M / c ≤ ρ)
    (hβ_lo : (c + 2 * Real.sqrt c + 2) / (c + 2 * Real.sqrt c + 3) ≤ β)
    (hβ_hi : β < 1) {yₖ xNext : E} {numNullSteps : ℕ}
    (hout : IsProxDescentOutput f β ρ yₖ xNext numNullSteps) :
    ∃ (eps : ℝ) (v : E),
      0 ≤ eps ∧ v ∈ realEpsSubdiff f eps xNext ∧
      xNext = yₖ - ρ⁻¹ • v ∧ 2 * eps ≤ ρ * ‖xNext - yₖ‖ ^ 2 := by
  have hd_pos : 0 < c + 2 * Real.sqrt c + 2 := by positivity
  have hβ_pos : 0 < β := lt_of_lt_of_le (div_pos hd_pos (by linarith)) hβ_lo
  obtain ⟨eps, v, heps0, hv, hxNext, heps_le⟩ :=
    proxDescent_inexact_ppm_interp hβ_pos hρ hout
  refine ⟨eps, v, heps0, hv, hxNext, ?_⟩
  set b : ℝ := (1 - β) / β
  have hb_pos : 0 < b := div_pos (sub_pos.mpr hβ_hi) hβ_pos
  set epsHat : ℝ := b * (f yₖ - f xNext)
  have hepsHat_nn : 0 ≤ epsHat := le_trans heps0 heps_le
  set r : ℝ := ‖xNext - yₖ‖
  have hr_nn : 0 ≤ r := norm_nonneg _
  have hv_eq : v = ρ • (yₖ - xNext) := by
    rw [hxNext, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  have hdiff_le :
      f yₖ - f xNext ≤
        Real.sqrt (2 * M * epsHat) * r + (ρ + M / 2) * r ^ 2 := by
    have hup := hsmooth.apply_le_add_inner_add_div_norm_sq xNext yₖ
    have hnorm_symm : ‖yₖ - xNext‖ = r := norm_sub_rev yₖ xNext
    have hinner_split :
        ⟪g xNext, yₖ - xNext⟫ = ⟪g xNext - v, yₖ - xNext⟫ + ⟪v, yₖ - xNext⟫ := by
      rw [inner_sub_left]
      ring
    have hinner_v : ⟪v, yₖ - xNext⟫ = ρ * r ^ 2 := by
      rw [hv_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm_symm]
    have hgrad_close : ‖g xNext - v‖ ≤ Real.sqrt (2 * M * epsHat) := by
      have h1 := norm_grad_sub_le_sqrt_two_mul_of_mem_realEpsSubdiff hsmooth hv
      have h2 : 2 * M * eps ≤ 2 * M * epsHat :=
        mul_le_mul_of_nonneg_left heps_le (by linarith [hsmooth.nonneg])
      exact h1.trans (Real.sqrt_le_sqrt h2)
    have hcs : ⟪g xNext - v, yₖ - xNext⟫ ≤ Real.sqrt (2 * M * epsHat) * r := by
      calc
        ⟪g xNext - v, yₖ - xNext⟫ ≤ ‖g xNext - v‖ * ‖yₖ - xNext‖ := real_inner_le_norm _ _
        _ = ‖g xNext - v‖ * r := by rw [hnorm_symm]
        _ ≤ Real.sqrt (2 * M * epsHat) * r := mul_le_mul_of_nonneg_right hgrad_close hr_nn
    rw [hnorm_symm, hinner_split, hinner_v] at hup
    linarith
  set t : ℝ := Real.sqrt epsHat
  set A : ℝ := b * Real.sqrt (2 * M) * r
  set C : ℝ := b * (ρ + M / 2) * r ^ 2
  have hquad : t ^ 2 ≤ A * t + C := by
    have ht_sq : t ^ 2 = epsHat := Real.sq_sqrt hepsHat_nn
    have hsqrt_split : Real.sqrt (2 * M * epsHat) = Real.sqrt (2 * M) * t :=
      Real.sqrt_mul (by linarith [hsmooth.nonneg]) epsHat
    have hmul := mul_le_mul_of_nonneg_left hdiff_le hb_pos.le
    rw [hsqrt_split] at hmul
    rw [ht_sq]
    dsimp only [epsHat, A, C]
    linarith
  have hM_nn : 0 ≤ M := hsmooth.nonneg
  have hbound_quad := sq_le_of_sq_le_linear_add (Real.sqrt_nonneg _) (by positivity) hquad
  rw [Real.sq_sqrt hepsHat_nn] at hbound_quad
  have hident :
      A ^ 2 / 2 + C + A * Real.sqrt (C + A ^ 2 / 4) =
        b ^ 2 * (M + b⁻¹ * (ρ + M / 2) + Real.sqrt (M ^ 2 + 2 * M * b⁻¹ * (ρ + M / 2))) *
          r ^ 2 := by
    have hA_sq : A ^ 2 = b ^ 2 * (2 * M) * r ^ 2 := by
      dsimp only [A]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
    have hC_eq : C = b ^ 2 * (b⁻¹ * (ρ + M / 2)) * r ^ 2 := by
      dsimp only [C]
      field_simp [hb_pos.ne']
    have hA_sqrt :
        A * Real.sqrt (C + A ^ 2 / 4) =
          b ^ 2 * Real.sqrt (M ^ 2 + 2 * M * b⁻¹ * (ρ + M / 2)) * r ^ 2 := by
      have hA_nn : 0 ≤ A := by positivity
      have h1 : A = Real.sqrt (A ^ 2) := (Real.sqrt_sq hA_nn).symm
      conv_lhs => lhs; rw [h1]
      rw [← Real.sqrt_mul (sq_nonneg A)]
      have hrad :
          A ^ 2 * (C + A ^ 2 / 4) =
            (b ^ 2 * r ^ 2) ^ 2 * (M ^ 2 + 2 * M * b⁻¹ * (ρ + M / 2)) := by
        rw [hA_sq]
        dsimp only [C]
        field_simp [hb_pos.ne']
        ring
      rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    rw [hA_sqrt, hA_sq, hC_eq]
    ring
  rw [hident] at hbound_quad
  have hparam := smoothness_parameter_bound hM_nn hc hρ hMρ hβ_lo hβ_hi
  dsimp only at hparam
  have hepsHat_le : epsHat ≤ ρ / 2 * r ^ 2 :=
    hbound_quad.trans (mul_le_mul_of_nonneg_right hparam (sq_nonneg r))
  linarith

end ParameterBoundAndSmoothBridge

end Papers.arxiv_2512_04523
