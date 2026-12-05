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
# Proximal Bundle Subproblem Monotonicity and Inner-Loop Termination

Formalization of Section 2.2 and the inner-loop termination portion of Lemma 1
(`lemma:descent-step`) from Feng-Yi Liao, Thomas Madden, and Yang Zheng, *An accelerated proximal
bundle method for convex optimization* (`arXiv:2512.04523v2`):
* Monotonicity and upper bounds ($\eta_j \le \eta^* \le f(y_k)$) of the proximal bundle
  subproblem values $\eta_j = \min_y \{\tilde{f}_j(y) + \frac{\rho}{2}\|y - y_k\|^2\}$
  (Section 2.2), including lower-boundedness of the proximal regularized objective for convex
  $M$-smooth functions (`bddBelow_proxReg_of_convexOn_hasLipschitzGrad`,
  `bundleSubproblemVal_le_proxReg_inf_of_hasLipschitzGrad`), and
* Sharp and relaxed finite inner-loop termination bounds
  $\frac{4(M+\rho)^2}{(1-\beta)\rho^2} + 2 \le \frac{16(M+\rho)^3}{(1-\beta)^2 \rho^3}$ of
  `ProxDescent` (`alg:Proxi-descent-subproblem`, `lemma:descent-step`, Díaz and Grimmer 2023),
  along with constructive existence (`exists_proxDescentOutput_of_hasLipschitzGrad`).

## Main declarations

* `Papers.«arxiv-2512.04523».bundleSubproblemVal_step_increase`,
  `Papers.«arxiv-2512.04523».bundleSubproblemVal_succ_le`,
  `Papers.«arxiv-2512.04523».bundleSubproblemVal_mono`,
  `Papers.«arxiv-2512.04523».bundleSubproblemVal_le`,
  `Papers.«arxiv-2512.04523».bundleSubproblemVal_le_proxReg_inf`,
  `Papers.«arxiv-2512.04523».bddBelow_proxReg_of_convexOn_hasLipschitzGrad`,
  `Papers.«arxiv-2512.04523».bundleSubproblemVal_le_proxReg_inf_of_hasLipschitzGrad`,
  `Papers.«arxiv-2512.04523».bundleSubproblemVal_le_self`:
  monotonicity and upper bounds $\eta_j \le \eta^* \le f(y_k)$ of the proximal bundle subproblem
  value $\eta_j$.
* `Papers.«arxiv-2512.04523».bundle_initial_gap_le`,
  `Papers.«arxiv-2512.04523».bundle_residual_grad_sq_le`,
  `Papers.«arxiv-2512.04523».bundle_null_step_contraction`,
  `Papers.«arxiv-2512.04523».bundle_null_steps_add_one_le_sharp`,
  `Papers.«arxiv-2512.04523».bundle_null_steps_add_one_le`,
  `Papers.«arxiv-2512.04523».bundle_null_steps_le`,
  `Papers.«arxiv-2512.04523».proxDescentOutput_inner_iters_le`,
  `Papers.«arxiv-2512.04523».proxDescentOutput_inner_iters_le_sharp`,
  `Papers.«arxiv-2512.04523».bundleModelSeq_terminates`,
  `Papers.«arxiv-2512.04523».exists_proxDescentOutput_of_hasLipschitzGrad`:
  Díaz–Grimmer inner-loop termination bounds ($\le \frac{4(M+\rho)^2}{(1-\beta)\rho^2} + 2$ and
  $\le \frac{16(M+\rho)^3}{(1-\beta)^2\rho^3}$) and constructive existence of `ProxDescent`
  outputs (`lemma:descent-step`).

## Source correspondence

Read against `main.tex` (`arXiv:2512.04523v2`):

* Section 2.2 (`main.tex:217`) $\eta_j$ monotonicity and upper bounds
  $\eta_j \le \eta^* \le f(y_k)$:
  `bundleSubproblemVal_step_increase`, `bundleSubproblemVal_succ_le`, `bundleSubproblemVal_mono`,
  `bundleSubproblemVal_le`, `bundleSubproblemVal_le_proxReg_inf`,
  `bddBelow_proxReg_of_convexOn_hasLipschitzGrad`,
  `bundleSubproblemVal_le_proxReg_inf_of_hasLipschitzGrad`, `bundleSubproblemVal_le_self`.
* `\label{lemma:descent-step}` (inner loop), `\label{alg:Proxi-descent-subproblem}`:
  `bundle_initial_gap_le`, `bundle_residual_grad_sq_le`, `bundle_null_step_contraction`,
  `bundle_null_steps_add_one_le_sharp`, `bundle_null_steps_add_one_le`, `bundle_null_steps_le`,
  `proxDescentOutput_inner_iters_le`, `proxDescentOutput_inner_iters_le_sharp`,
  `bundleModelSeq_terminates`, `exists_proxDescentOutput_of_hasLipschitzGrad`.
-/

public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_04523

section SubproblemMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Stepwise increase of subproblem values along a bundle model sequence (Section 2.2):
`η_j + (ρ / 2) * ‖z (j + 2) - z (j + 1)‖ ^ 2 ≤ η_{j + 1}`. -/
theorem bundleSubproblemVal_step_increase {f : E → ℝ} {ρ : ℝ} {yₖ : E} {z : ℕ → E}
    {fModel : ℕ → E → ℝ} (hbm : IsBundleModelSeq f ρ yₖ z fModel) (j : ℕ) :
    bundleSubproblemVal fModel ρ yₖ z j + ρ / 2 * ‖z (j + 2) - z (j + 1)‖ ^ 2 ≤
      bundleSubproblemVal fModel ρ yₖ z (j + 1) := by
  have hagg := hbm.agg_lower j (z (j + 2))
  have hnorm := norm_sub_sq_expand (z (j + 2)) (z (j + 1)) yₖ
  have hinner : ⟪ρ • (yₖ - z (j + 1)), z (j + 2) - z (j + 1)⟫ =
      -ρ * ⟪z (j + 1) - yₖ, z (j + 2) - z (j + 1)⟫ := by
    have hneg : yₖ - z (j + 1) = -(z (j + 1) - yₖ) := by abel
    rw [hneg, smul_neg, inner_neg_left, real_inner_smul_left]
    ring
  have hhalf : ρ / 2 * ‖z (j + 2) - yₖ‖ ^ 2 =
      ρ / 2 * ‖z (j + 2) - z (j + 1)‖ ^ 2 +
        ρ * ⟪z (j + 1) - yₖ, z (j + 2) - z (j + 1)⟫ +
        ρ / 2 * ‖z (j + 1) - yₖ‖ ^ 2 := by
    rw [hnorm]
    ring
  have hj2 : j + 1 + 1 = j + 2 := rfl
  simp only [bundleSubproblemVal_def, hj2]
  linarith

/-- Monotonicity `η_j ≤ η_{j + 1}` for `0 ≤ ρ` (Section 2.2). -/
theorem bundleSubproblemVal_succ_le {f : E → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) {yₖ : E} {z : ℕ → E}
    {fModel : ℕ → E → ℝ} (hbm : IsBundleModelSeq f ρ yₖ z fModel) (j : ℕ) :
    bundleSubproblemVal fModel ρ yₖ z j ≤ bundleSubproblemVal fModel ρ yₖ z (j + 1) := by
  have hinc := bundleSubproblemVal_step_increase hbm j
  have hnonneg : 0 ≤ ρ / 2 * ‖z (j + 2) - z (j + 1)‖ ^ 2 := by positivity
  linarith

/-- Monotonicity `η_i ≤ η_j` for all `i ≤ j` when `0 ≤ ρ`. -/
theorem bundleSubproblemVal_mono {f : E → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) {yₖ : E} {z : ℕ → E}
    {fModel : ℕ → E → ℝ} (hbm : IsBundleModelSeq f ρ yₖ z fModel) {i j : ℕ} (hij : i ≤ j) :
    bundleSubproblemVal fModel ρ yₖ z i ≤ bundleSubproblemVal fModel ρ yₖ z j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (bundleSubproblemVal_succ_le hρ hbm _)

/-- Upper bound `η_j ≤ f y + (ρ / 2) * ‖y - yₖ‖ ^ 2` for every `y : E` (Section 2.2). -/
theorem bundleSubproblemVal_le {f : E → ℝ} {ρ : ℝ} {yₖ : E} {z : ℕ → E}
    {fModel : ℕ → E → ℝ} (hbm : IsBundleModelSeq f ρ yₖ z fModel) (j : ℕ) (y : E) :
    bundleSubproblemVal fModel ρ yₖ z j ≤ f y + ρ / 2 * ‖y - yₖ‖ ^ 2 := by
  have hmin := isProxSubproblemMinimizer_iff.mp (hbm.trial_min j) y
  have hlow := hbm.lower_approx j y
  simp only [bundleSubproblemVal_def]
  linarith

/-- Upper bound `η_j ≤ η* = inf_y {f y + (ρ / 2) * ‖y - yₖ‖ ^ 2}` (`main.tex:217`, Section 2.2). -/
theorem bundleSubproblemVal_le_proxReg_inf {f : E → ℝ} {ρ : ℝ} {yₖ : E} {z : ℕ → E}
    {fModel : ℕ → E → ℝ} (hbm : IsBundleModelSeq f ρ yₖ z fModel)
    (hbdd : BddBelow (range fun y : E ↦ f y + ρ / 2 * ‖y - yₖ‖ ^ 2)) (j : ℕ) :
    bundleSubproblemVal fModel ρ yₖ z j ≤ sInf (range fun y : E ↦ f y + ρ / 2 * ‖y - yₖ‖ ^ 2) := by
  have hne : (range fun y : E ↦ f y + ρ / 2 * ‖y - yₖ‖ ^ 2).Nonempty :=
    ⟨f yₖ + ρ / 2 * ‖yₖ - yₖ‖ ^ 2, yₖ, rfl⟩
  refine (le_csInf_iff hbdd hne).mpr ?_
  rintro _ ⟨y, rfl⟩
  exact bundleSubproblemVal_le hbm j y

/-- Lower-boundedness of the proximal regularized objective `y ↦ f y + (ρ / 2) * ‖y - yₖ‖ ^ 2`
for any convex `M`-smooth function `f` with gradient `g` and `0 < ρ`. -/
theorem bddBelow_proxReg_of_convexOn_hasLipschitzGrad {f : E → ℝ} {g : E → E} {M ρ : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g) (hρ : 0 < ρ)
    (yₖ : E) :
    BddBelow (range fun y : E ↦ f y + ρ / 2 * ‖y - yₖ‖ ^ 2) := by
  refine ⟨f yₖ - ‖g yₖ‖ ^ 2 / (2 * ρ), ?_⟩
  rintro _ ⟨y, rfl⟩
  have hsub := mem_realSubdiff_iff.mp (grad_mem_realSubdiff_of_convexOn hconv hsmooth yₖ) y
  have hcs : -‖g yₖ‖ * ‖y - yₖ‖ ≤ ⟪g yₖ, y - yₖ⟫ := by
    have h1 := abs_real_inner_le_norm (g yₖ) (y - yₖ)
    linarith [(abs_le.mp h1).1]
  have hsq : 0 ≤ ρ / 2 * (‖y - yₖ‖ - ‖g yₖ‖ / ρ) ^ 2 := by positivity
  have hexp : ρ / 2 * (‖y - yₖ‖ - ‖g yₖ‖ / ρ) ^ 2 =
      ρ / 2 * ‖y - yₖ‖ ^ 2 - ‖g yₖ‖ * ‖y - yₖ‖ + ‖g yₖ‖ ^ 2 / (2 * ρ) := by
    field_simp [hρ.ne']
    ring
  linarith

/-- Upper bound `η_j ≤ η* = inf_y {f y + (ρ / 2) * ‖y - yₖ‖ ^ 2}` for convex `M`-smooth `f`
and `0 < ρ` (Section 2.2). -/
theorem bundleSubproblemVal_le_proxReg_inf_of_hasLipschitzGrad {f : E → ℝ} {g : E → E} {M ρ : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g) (hρ : 0 < ρ)
    {yₖ : E} {z : ℕ → E} {fModel : ℕ → E → ℝ}
    (hbm : IsBundleModelSeq f ρ yₖ z fModel) (j : ℕ) :
    bundleSubproblemVal fModel ρ yₖ z j ≤ sInf (range fun y : E ↦ f y + ρ / 2 * ‖y - yₖ‖ ^ 2) :=
  bundleSubproblemVal_le_proxReg_inf hbm
    (bddBelow_proxReg_of_convexOn_hasLipschitzGrad hconv hsmooth hρ yₖ) j

/-- Upper bound `η_j ≤ f yₖ` at the center point `yₖ`. -/
theorem bundleSubproblemVal_le_self {f : E → ℝ} {ρ : ℝ} {yₖ : E} {z : ℕ → E}
    {fModel : ℕ → E → ℝ} (hbm : IsBundleModelSeq f ρ yₖ z fModel) (j : ℕ) :
    bundleSubproblemVal fModel ρ yₖ z j ≤ f yₖ := by
  simpa using bundleSubproblemVal_le hbm j yₖ

end SubproblemMonotonicity

section InnerLoopTermination

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Initial subproblem gap bound (`lemma:descent-step`, Díaz and Grimmer 2023): for convex
`M`-smooth `f` with gradient `g` and `0 < ρ`, `f yₖ - η 0 ≤ ((M + ρ) / ρ) * (f yₖ - η j)`. -/
theorem bundle_initial_gap_le {f : E → ℝ} {g : E → E} {M ρ : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g) (hρ : 0 < ρ)
    {yₖ : E} {z : ℕ → E} {fModel : ℕ → E → ℝ}
    (hbm : IsBundleModelSeq f ρ yₖ z fModel) (j : ℕ) :
    f yₖ - bundleSubproblemVal fModel ρ yₖ z 0 ≤
      (M + ρ) / ρ * (f yₖ - bundleSubproblemVal fModel ρ yₖ z j) := by
  have hM : 0 ≤ M := hsmooth.nonneg
  have hMρ : 0 < M + ρ := by linarith
  have hgrad_sq : ‖g yₖ‖ ^ 2 ≤ 2 * (M + ρ) * (f yₖ - bundleSubproblemVal fModel ρ yₖ z j) := by
    let y := yₖ - (M + ρ)⁻¹ • g yₖ
    have hdiff : y - yₖ = -((M + ρ)⁻¹ • g yₖ) := sub_sub_cancel_left yₖ ((M + ρ)⁻¹ • g yₖ)
    have hupper := hsmooth.apply_le_add_inner_add_div_norm_sq yₖ y
    have hval := bundleSubproblemVal_le hbm j y
    have hinner : ⟪g yₖ, y - yₖ⟫ = -(M + ρ)⁻¹ * ‖g yₖ‖ ^ 2 := by
      rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have hnorm : ‖y - yₖ‖ ^ 2 = ((M + ρ)⁻¹) ^ 2 * ‖g yₖ‖ ^ 2 := by
      rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hMρ.le), mul_pow]
    rw [hinner, hnorm] at hupper
    rw [hnorm] at hval
    have hquad : -(M + ρ)⁻¹ * ‖g yₖ‖ ^ 2 + M / 2 * (((M + ρ)⁻¹) ^ 2 * ‖g yₖ‖ ^ 2) +
        ρ / 2 * (((M + ρ)⁻¹) ^ 2 * ‖g yₖ‖ ^ 2) = -(2 * (M + ρ))⁻¹ * ‖g yₖ‖ ^ 2 := by
      field_simp [hMρ.ne']
      ring
    have hcomb : bundleSubproblemVal fModel ρ yₖ z j ≤
        f yₖ - (2 * (M + ρ))⁻¹ * ‖g yₖ‖ ^ 2 := by
      linarith
    have hmul : 2 * (M + ρ) * ((2 * (M + ρ))⁻¹ * ‖g yₖ‖ ^ 2) = ‖g yₖ‖ ^ 2 := by
      field_simp [hMρ.ne']
    nlinarith
  have hinit_gap : f yₖ - bundleSubproblemVal fModel ρ yₖ z 0 ≤ (2 * ρ)⁻¹ * ‖g yₖ‖ ^ 2 := by
    obtain ⟨v₀, hv₀, hsub₀⟩ := hbm.subgrad_lower 0
    have hv₀_eq : v₀ = g yₖ := by
      have hv' : v₀ ∈ realSubdiff f yₖ := hbm.init_eq ▸ hv₀
      exact (mem_realSubdiff_iff_eq_grad_of_hasLipschitzGrad hconv hsmooth).mp hv'
    have hlow := hsub₀ (z 1)
    rw [hbm.init_eq, hv₀_eq] at hlow
    have hsq_nonneg : 0 ≤ ρ / 2 * ‖(z 1 - yₖ) + ρ⁻¹ • g yₖ‖ ^ 2 := by positivity
    have hexp : ‖(z 1 - yₖ) + ρ⁻¹ • g yₖ‖ ^ 2 =
        ‖z 1 - yₖ‖ ^ 2 + 2 * ρ⁻¹ * ⟪g yₖ, z 1 - yₖ⟫ + (ρ⁻¹) ^ 2 * ‖g yₖ‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le),
        real_inner_smul_right, real_inner_comm]
      ring
    rw [hexp] at hsq_nonneg
    have hcancel : ρ / 2 * (‖z 1 - yₖ‖ ^ 2 + 2 * ρ⁻¹ * ⟪g yₖ, z 1 - yₖ⟫ + (ρ⁻¹) ^ 2 * ‖g yₖ‖ ^ 2) =
        ρ / 2 * ‖z 1 - yₖ‖ ^ 2 + ⟪g yₖ, z 1 - yₖ⟫ + (2 * ρ)⁻¹ * ‖g yₖ‖ ^ 2 := by
      field_simp [hρ.ne']
    rw [hcancel] at hsq_nonneg
    simp only [bundleSubproblemVal_def]
    linarith
  have hmul_pos : 0 < 2 * ρ := by linarith
  have hstep : (2 * ρ)⁻¹ * ‖g yₖ‖ ^ 2 ≤
      (2 * ρ)⁻¹ * (2 * (M + ρ) * (f yₖ - bundleSubproblemVal fModel ρ yₖ z j)) :=
    mul_le_mul_of_nonneg_left hgrad_sq (inv_nonneg.2 hmul_pos.le)
  have hsimp : (2 * ρ)⁻¹ * (2 * (M + ρ) * (f yₖ - bundleSubproblemVal fModel ρ yₖ z j)) =
      (M + ρ) / ρ * (f yₖ - bundleSubproblemVal fModel ρ yₖ z j) := by
    field_simp [hρ.ne']
  linarith

/-- Residual optimality bound at trial point `z (j + 1)`:
`‖g (z (j + 1)) - ρ • (yₖ - z (j + 1))‖ ^ 2 ≤ 2 * (M + ρ) * (f (z (j + 1)) - fModel j (z (j + 1)))`.
-/
theorem bundle_residual_grad_sq_le {f : E → ℝ} {g : E → E} {M ρ : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad M f g) (hρ : 0 < ρ)
    {yₖ : E} {z : ℕ → E} {fModel : ℕ → E → ℝ}
    (hbm : IsBundleModelSeq f ρ yₖ z fModel) (j : ℕ) :
    ‖g (z (j + 1)) - ρ • (yₖ - z (j + 1))‖ ^ 2 ≤
      2 * (M + ρ) * (f (z (j + 1)) - fModel j (z (j + 1))) := by
  have hM : 0 ≤ M := hsmooth.nonneg
  have hMρ : 0 < M + ρ := by linarith
  set z₁ := z (j + 1)
  set s₁ := ρ • (yₖ - z₁)
  set r := g z₁ - s₁
  have hs₁ : s₁ ∈ realSubdiff (fModel j) z₁ :=
    (isProxSubproblemMinimizer_iff_mem_realSubdiff (hbm.model_convex j) hρ).mp (hbm.trial_min j)
  let y := z₁ - (M + ρ)⁻¹ • r
  have hdiff : y - z₁ = -((M + ρ)⁻¹ • r) := sub_sub_cancel_left z₁ ((M + ρ)⁻¹ • r)
  have hsub := mem_realSubdiff_iff.mp hs₁ y
  have hlow := hbm.lower_approx j y
  have hupper := hsmooth.apply_le_add_inner_add_div_norm_sq z₁ y
  have hinner : ⟪r, y - z₁⟫ = -(M + ρ)⁻¹ * ‖r‖ ^ 2 := by
    rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hinner_split : ⟪r, y - z₁⟫ = ⟪g z₁, y - z₁⟫ - ⟪s₁, y - z₁⟫ := by
    simp only [r, inner_sub_left]
  rw [hinner_split] at hinner
  have hnorm : ‖y - z₁‖ ^ 2 = ((M + ρ)⁻¹) ^ 2 * ‖r‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hMρ.le), mul_pow]
  have hM_le : M / 2 * ‖y - z₁‖ ^ 2 ≤ (M + ρ) / 2 * ‖y - z₁‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [hnorm] at hupper hM_le
  have hquad : (M + ρ)⁻¹ * ‖r‖ ^ 2 - (M + ρ) / 2 * (((M + ρ)⁻¹) ^ 2 * ‖r‖ ^ 2) =
      (2 * (M + ρ))⁻¹ * ‖r‖ ^ 2 := by
    field_simp [hMρ.ne']
    ring
  have hbound : (2 * (M + ρ))⁻¹ * ‖r‖ ^ 2 ≤ f z₁ - fModel j z₁ := by
    linarith
  have hmul : 2 * (M + ρ) * ((2 * (M + ρ))⁻¹ * ‖r‖ ^ 2) = ‖r‖ ^ 2 := by
    field_simp [hMρ.ne']
  nlinarith

/-- One-step geometric contraction of `f yₖ - η j` across any null step `j`
(`¬ SatisfiesDescentTest f (fModel j) β yₖ (z (j + 1))`). -/
theorem bundle_null_step_contraction {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hρ : 0 < ρ) (hβ : β < 1)
    {yₖ : E} {z : ℕ → E} {fModel : ℕ → E → ℝ}
    (hbm : IsBundleModelSeq f ρ yₖ z fModel) (j : ℕ)
    (hnull : ¬ SatisfiesDescentTest f (fModel j) β yₖ (z (j + 1))) :
    f yₖ - bundleSubproblemVal fModel ρ yₖ z (j + 1) ≤
      (1 - (1 - β) * ρ / (4 * (M + ρ))) * (f yₖ - bundleSubproblemVal fModel ρ yₖ z j) := by
  have hM : 0 ≤ M := hsmooth.nonneg
  have hMρ : 0 < M + ρ := by linarith
  have h1β : 0 < 1 - β := sub_pos.2 hβ
  set z₁ := z (j + 1)
  set z₂ := z (j + 2)
  set d := z₂ - z₁
  set r := g z₁ - ρ • (yₖ - z₁)
  set gap := f z₁ - fModel j z₁
  -- 1. Model gap lower bound from failure of the descent test
  rw [satisfiesDescentTest_iff, not_le] at hnull
  have hval_ge : fModel j z₁ ≤ bundleSubproblemVal fModel ρ yₖ z j := by
    simp only [bundleSubproblemVal_def]
    have : 0 ≤ ρ / 2 * ‖z₁ - yₖ‖ ^ 2 := by positivity
    linarith
  have hgap_ge : (1 - β) * (f yₖ - bundleSubproblemVal fModel ρ yₖ z j) ≤ gap := by
    have : (1 - β) * (f yₖ - fModel j z₁) ≤ gap := by
      simp only [gap]
      nlinarith
    nlinarith
  -- 2. Subproblem progress using subgradient lower bound at z₁ and three-point identity
  obtain ⟨v₁, hv₁, hsub₁⟩ := hbm.subgrad_lower (j + 1)
  have hv₁_eq : v₁ = g z₁ :=
    (mem_realSubdiff_iff_eq_grad_of_hasLipschitzGrad hconv hsmooth).mp hv₁
  have hlow₁ := hsub₁ z₂
  rw [hv₁_eq] at hlow₁
  have hnorm := norm_sub_sq_expand z₂ z₁ yₖ
  have hinner_r : ⟪r, d⟫ = ⟪g z₁, d⟫ + ρ * ⟪z₁ - yₖ, d⟫ := by
    have hneg : yₖ - z₁ = -(z₁ - yₖ) := by abel
    simp only [r, d, inner_sub_left, hneg, smul_neg, inner_neg_left, real_inner_smul_left]
    ring
  have hprog1 : gap + ⟪r, d⟫ + ρ / 2 * ‖d‖ ^ 2 ≤
      bundleSubproblemVal fModel ρ yₖ z (j + 1) - bundleSubproblemVal fModel ρ yₖ z j := by
    have hhalf : ρ / 2 * ‖z₂ - yₖ‖ ^ 2 =
        ρ / 2 * ‖d‖ ^ 2 + ρ * ⟪z₁ - yₖ, d⟫ + ρ / 2 * ‖z₁ - yₖ‖ ^ 2 := by
      rw [hnorm]
      ring
    have hj2 : j + 1 + 1 = j + 2 := rfl
    simp only [bundleSubproblemVal_def, hj2]
    dsimp only [z₁, z₂, d, gap] at hlow₁ hhalf hinner_r ⊢
    linarith
  have hprog2 : ρ / 2 * ‖d‖ ^ 2 ≤
      bundleSubproblemVal fModel ρ yₖ z (j + 1) - bundleSubproblemVal fModel ρ yₖ z j := by
    linarith [bundleSubproblemVal_step_increase hbm j]
  -- 3. Convex combination with lam = ρ / (2 * (M + ρ)) and Young's inequality
  set lam := ρ / (2 * (M + ρ))
  have hlam_pos : 0 < lam := div_pos hρ (by linarith)
  have hlam_lt_one : lam < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hyoung : 0 ≤ (2 * ρ)⁻¹ * lam ^ 2 * ‖r‖ ^ 2 + ⟪lam • r, d⟫ + ρ / 2 * ‖d‖ ^ 2 := by
    have hsq : 0 ≤ ρ / 2 * ‖d + ρ⁻¹ • (lam • r)‖ ^ 2 := by positivity
    have hexp : ‖d + ρ⁻¹ • (lam • r)‖ ^ 2 =
        ‖d‖ ^ 2 + 2 * ρ⁻¹ * ⟪lam • r, d⟫ + (ρ⁻¹) ^ 2 * ‖lam • r‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le),
        real_inner_smul_right, real_inner_comm]
      ring
    have hnorm_lam : ‖lam • r‖ ^ 2 = lam ^ 2 * ‖r‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hlam_pos.le, mul_pow]
    rw [hexp, hnorm_lam] at hsq
    have hcancel : ρ / 2 * (‖d‖ ^ 2 + 2 * ρ⁻¹ * ⟪lam • r, d⟫ + (ρ⁻¹) ^ 2 * (lam ^ 2 * ‖r‖ ^ 2)) =
        (2 * ρ)⁻¹ * lam ^ 2 * ‖r‖ ^ 2 + ⟪lam • r, d⟫ + ρ / 2 * ‖d‖ ^ 2 := by
      field_simp [hρ.ne']
      ring
    linarith
  have hr_sq := bundle_residual_grad_sq_le hsmooth hρ hbm j
  have hr_bound : (2 * ρ)⁻¹ * lam ^ 2 * ‖r‖ ^ 2 ≤ lam / 2 * gap := by
    have h1 : (2 * ρ)⁻¹ * lam ^ 2 * ‖r‖ ^ 2 ≤
        (2 * ρ)⁻¹ * lam ^ 2 * (2 * (M + ρ) * gap) :=
      mul_le_mul_of_nonneg_left hr_sq (by positivity)
    have h2 : (2 * ρ)⁻¹ * lam ^ 2 * (2 * (M + ρ) * gap) = lam / 2 * gap := by
      simp only [lam]
      field_simp [hρ.ne', hMρ.ne']
    linarith
  have hcomb : lam * (gap + ⟪r, d⟫ + ρ / 2 * ‖d‖ ^ 2) + (1 - lam) * (ρ / 2 * ‖d‖ ^ 2) ≤
      bundleSubproblemVal fModel ρ yₖ z (j + 1) - bundleSubproblemVal fModel ρ yₖ z j := by
    have h1 := mul_le_mul_of_nonneg_left hprog1 hlam_pos.le
    have h2 := mul_le_mul_of_nonneg_left hprog2 (sub_nonneg.2 hlam_lt_one.le)
    linarith
  have hinner_lam : ⟪lam • r, d⟫ = lam * ⟪r, d⟫ := real_inner_smul_left r d lam
  have hinc_gap : lam / 2 * gap ≤
      bundleSubproblemVal fModel ρ yₖ z (j + 1) - bundleSubproblemVal fModel ρ yₖ z j := by
    linarith
  have hinc_final : (1 - β) * ρ / (4 * (M + ρ)) * (f yₖ - bundleSubproblemVal fModel ρ yₖ z j) ≤
      bundleSubproblemVal fModel ρ yₖ z (j + 1) - bundleSubproblemVal fModel ρ yₖ z j := by
    have h1 : lam / 2 * ((1 - β) * (f yₖ - bundleSubproblemVal fModel ρ yₖ z j)) ≤ lam / 2 * gap :=
      mul_le_mul_of_nonneg_left hgap_ge (by positivity)
    have h2 : lam / 2 * ((1 - β) * (f yₖ - bundleSubproblemVal fModel ρ yₖ z j)) =
        (1 - β) * ρ / (4 * (M + ρ)) * (f yₖ - bundleSubproblemVal fModel ρ yₖ z j) := by
      simp only [lam]
      field_simp [hρ.ne', hMρ.ne']
      ring
    linarith
  linarith

private lemma one_sub_pow_mul_one_add_le_one {q : ℝ} (hq1 : q ≤ 1) (m : ℕ) :
    (1 - q) ^ m * (1 + (m : ℝ) * q) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (1 - q) * (1 + ((m + 1 : ℕ) : ℝ) * q) ≤ 1 + (m : ℝ) * q := by
      push_cast
      nlinarith [sq_nonneg q]
    calc (1 - q) ^ (m + 1) * (1 + ((m + 1 : ℕ) : ℝ) * q)
        = (1 - q) ^ m * ((1 - q) * (1 + ((m + 1 : ℕ) : ℝ) * q)) := by ring
      _ ≤ (1 - q) ^ m * (1 + (m : ℝ) * q) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg (sub_nonneg.2 hq1) m)
      _ ≤ 1 := ih

/-- Sharp inner-loop iteration count bound (`lemma:descent-step`, Díaz and Grimmer 2023): if
`f` is convex and `M`-smooth with gradient `g`, `β ∈ (0, 1)`, and `0 < ρ`, then any run of `J`
consecutive null steps satisfies
`((J + 1 : ℕ) : ℝ) ≤ 4 * (M + ρ) ^ 2 / ((1 - β) * ρ ^ 2) + 2`. -/
theorem bundle_null_steps_add_one_le_sharp {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    {yₖ : E} {z : ℕ → E} {fModel : ℕ → E → ℝ}
    (hbm : IsBundleModelSeq f ρ yₖ z fModel) (J : ℕ)
    (hnull : ∀ j < J, ¬ SatisfiesDescentTest f (fModel j) β yₖ (z (j + 1))) :
    ((J + 1 : ℕ) : ℝ) ≤ 4 * (M + ρ) ^ 2 / ((1 - β) * ρ ^ 2) + 2 := by
  have hM : 0 ≤ M := hsmooth.nonneg
  have hMρ : 0 < M + ρ := by linarith
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  cases J with
  | zero =>
    have h0 : 0 ≤ 4 * (M + ρ) ^ 2 / ((1 - β) * ρ ^ 2) := by positivity
    push_cast
    linarith
  | succ m =>
    set q := (1 - β) * ρ / (4 * (M + ρ))
    have hq_pos : 0 < q := div_pos (mul_pos h1β hρ) (by linarith)
    have hq_le_one : q ≤ 1 := by
      rw [div_le_one (by linarith)]
      have hle : (1 - β) * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
      linarith
    have hgeom : ∀ j ≤ m, f yₖ - bundleSubproblemVal fModel ρ yₖ z j ≤
        (1 - q) ^ j * (f yₖ - bundleSubproblemVal fModel ρ yₖ z 0) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep := bundle_null_step_contraction hconv hsmooth hρ hβ1 hbm j
          (hnull j (by omega))
        have hih := ih (Nat.le_of_succ_le hj)
        calc f yₖ - bundleSubproblemVal fModel ρ yₖ z (j + 1)
            ≤ (1 - q) * (f yₖ - bundleSubproblemVal fModel ρ yₖ z j) := hstep
          _ ≤ (1 - q) * ((1 - q) ^ j * (f yₖ - bundleSubproblemVal fModel ρ yₖ z 0)) :=
              mul_le_mul_of_nonneg_left hih (sub_nonneg.2 hq_le_one)
          _ = (1 - q) ^ (j + 1) * (f yₖ - bundleSubproblemVal fModel ρ yₖ z 0) := by ring
    have hgap_m_pos : 0 < f yₖ - bundleSubproblemVal fModel ρ yₖ z m := by
      have hge := sub_nonneg.2 (bundleSubproblemVal_le_self hbm m)
      refine lt_of_le_of_ne hge (fun heq ↦ ?_)
      have heq' : bundleSubproblemVal fModel ρ yₖ z m = f yₖ := by linarith
      have hyk_min : IsProxSubproblemMinimizer (fModel m) ρ yₖ yₖ := by
        rw [isProxSubproblemMinimizer_iff]
        intro y
        have h1 := isProxSubproblemMinimizer_iff.mp (hbm.trial_min m) y
        have h2 := hbm.lower_approx m yₖ
        simp only [bundleSubproblemVal_def] at heq'
        simp only [sub_self, norm_zero, sq, mul_zero, add_zero]
        linarith
      have hzy : z (m + 1) = yₖ :=
        (hbm.trial_min m).unique (hbm.model_convex m) hρ hyk_min
      apply hnull m (Nat.lt_succ_self m)
      rw [satisfiesDescentTest_iff, hzy, sub_self]
      have hnonpos : f yₖ - fModel m yₖ ≤ 0 := by
        have h2 := hbm.lower_approx m yₖ
        simp only [bundleSubproblemVal_def, hzy, sub_self, norm_zero, sq, mul_zero,
          add_zero] at heq'
        linarith
      nlinarith
    have h1 := hgeom m le_rfl
    have h2 := bundle_initial_gap_le hconv hsmooth hρ hbm m
    have h3 : (1 - q) ^ m * (f yₖ - bundleSubproblemVal fModel ρ yₖ z 0) ≤
        (1 - q) ^ m * ((M + ρ) / ρ * (f yₖ - bundleSubproblemVal fModel ρ yₖ z m)) :=
      mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.2 hq_le_one) m)
    have hprod : 1 ≤ (1 - q) ^ m * ((M + ρ) / ρ) := by
      nlinarith
    have hbern := one_sub_pow_mul_one_add_le_one hq_le_one m
    have hmq_le : 1 + (m : ℝ) * q ≤ (M + ρ) / ρ := by
      have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 1 + (m : ℝ) * q)
      have hmul2 := mul_le_mul_of_nonneg_right hbern (by positivity : 0 ≤ (M + ρ) / ρ)
      linarith
    have hm_le : (m : ℝ) ≤ 4 * (M + ρ) ^ 2 / ((1 - β) * ρ ^ 2) := by
      have hmq : (m : ℝ) * q ≤ (M + ρ) / ρ := by linarith
      have hdiv : (m : ℝ) ≤ ((M + ρ) / ρ) / q := (le_div_iff₀ hq_pos).2 hmq
      have heq : ((M + ρ) / ρ) / q = 4 * (M + ρ) ^ 2 / ((1 - β) * ρ ^ 2) := by
        simp only [q]
        field_simp [hρ.ne', h1β.ne', hMρ.ne']
      linarith
    push_cast
    linarith

/-- Total inner-loop iteration count bound (`lemma:descent-step`, Díaz and Grimmer 2023): if `f` is
convex and `M`-smooth with gradient `g`, `β ∈ (0, 1)`, and `0 < ρ`, then any run of `J`
consecutive null steps satisfies `((J + 1 : ℕ) : ℝ) ≤ 16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)`. -/
theorem bundle_null_steps_add_one_le {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    {yₖ : E} {z : ℕ → E} {fModel : ℕ → E → ℝ}
    (hbm : IsBundleModelSeq f ρ yₖ z fModel) (J : ℕ)
    (hnull : ∀ j < J, ¬ SatisfiesDescentTest f (fModel j) β yₖ (z (j + 1))) :
    ((J + 1 : ℕ) : ℝ) ≤ 16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) := by
  have hM : 0 ≤ M := hsmooth.nonneg
  have hMρ : 0 < M + ρ := by linarith
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  have h1β_lt : 1 - β < 1 := by linarith
  have hratio1 : 1 ≤ (M + ρ) / ρ := (one_le_div hρ).2 (by linarith)
  have hratio2 : 1 ≤ 1 / (1 - β) := (one_le_div h1β).2 h1β_lt.le
  have hterm1 : 4 * (M + ρ) ^ 2 / ((1 - β) * ρ ^ 2) ≤
      4 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) := by
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul hratio1 hratio2 zero_le_one (by positivity))
      (by positivity : 0 ≤ 4 * (M + ρ) ^ 2 / ((1 - β) * ρ ^ 2))
    have heq : 4 * (M + ρ) ^ 2 / ((1 - β) * ρ ^ 2) * ((M + ρ) / ρ * (1 / (1 - β))) =
        4 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) := by
      field_simp [hρ.ne', h1β.ne', hMρ.ne']
    linarith
  have hterm2 : (1 : ℝ) ≤ (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) := by
    rw [one_le_div (by positivity)]
    have hcube1 : ρ ^ 3 ≤ (M + ρ) ^ 3 := pow_le_pow_left₀ hρ.le (by linarith) 3
    have hsq2 : (1 - β) ^ 2 ≤ 1 := by nlinarith
    nlinarith [pow_pos hρ 3]
  have hbound16 : 4 * (M + ρ) ^ 2 / ((1 - β) * ρ ^ 2) + 2 ≤
      16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) := by
    have hnonneg : 0 ≤ (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) := by positivity
    have h4 : 4 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) =
        4 * ((M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) := by ring
    have h16 : 16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) =
        16 * ((M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) := by ring
    linarith
  exact (bundle_null_steps_add_one_le_sharp hconv hsmooth hβ0 hβ1 hρ hbm J hnull).trans hbound16

/-- Finite null-step count bound `(J : ℝ) ≤ 16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)`. -/
theorem bundle_null_steps_le {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    {yₖ : E} {z : ℕ → E} {fModel : ℕ → E → ℝ}
    (hbm : IsBundleModelSeq f ρ yₖ z fModel) (J : ℕ)
    (hnull : ∀ j < J, ¬ SatisfiesDescentTest f (fModel j) β yₖ (z (j + 1))) :
    (J : ℝ) ≤ 16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) := by
  have h := bundle_null_steps_add_one_le hconv hsmooth hβ0 hβ1 hρ hbm J hnull
  push_cast at h
  linarith

/-- Total inner-loop iteration count (`numNullSteps + 1`) of `ProxDescent(yₖ, β, ρ)`
(`alg:Proxi-descent-subproblem`) is bounded by `16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)`
(`lemma:descent-step`). -/
theorem proxDescentOutput_inner_iters_le {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    {yₖ xNext : E} {numNullSteps : ℕ}
    (hout : IsProxDescentOutput f β ρ yₖ xNext numNullSteps) :
    ((numNullSteps + 1 : ℕ) : ℝ) ≤ 16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) := by
  obtain ⟨z, fModel, hbm, hnull, _, _⟩ := hout
  exact bundle_null_steps_add_one_le hconv hsmooth hβ0 hβ1 hρ hbm numNullSteps hnull

/-- Sharp inner-loop iteration count (`numNullSteps + 1`) of `ProxDescent(yₖ, β, ρ)`
(`alg:Proxi-descent-subproblem`) is bounded by `4 * (M + ρ) ^ 2 / ((1 - β) * ρ ^ 2) + 2`
(`lemma:descent-step`). -/
theorem proxDescentOutput_inner_iters_le_sharp {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    {yₖ xNext : E} {numNullSteps : ℕ}
    (hout : IsProxDescentOutput f β ρ yₖ xNext numNullSteps) :
    ((numNullSteps + 1 : ℕ) : ℝ) ≤ 4 * (M + ρ) ^ 2 / ((1 - β) * ρ ^ 2) + 2 := by
  obtain ⟨z, fModel, hbm, hnull, _, _⟩ := hout
  exact bundle_null_steps_add_one_le_sharp hconv hsmooth hβ0 hβ1 hρ hbm numNullSteps hnull

/-- Finite inner-loop termination for any bundle model sequence (`lemma:descent-step`, Díaz and
Grimmer 2023): for convex `M`-smooth `f` with gradient `g`, `0 < β < 1`, `0 < ρ`, and any
`IsBundleModelSeq f ρ yₖ z fModel`, there exists `J : ℕ` with
`J + 1 ≤ 16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)` such that steps `0..J - 1` fail the descent test
and step `J` satisfies it. -/
theorem bundleModelSeq_terminates {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    {yₖ : E} {z : ℕ → E} {fModel : ℕ → E → ℝ}
    (hbm : IsBundleModelSeq f ρ yₖ z fModel) :
    ∃ J : ℕ, ((J + 1 : ℕ) : ℝ) ≤ 16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) ∧
      (∀ j < J, ¬ SatisfiesDescentTest f (fModel j) β yₖ (z (j + 1))) ∧
      SatisfiesDescentTest f (fModel J) β yₖ (z (J + 1)) := by
  classical
  have hex : ∃ n : ℕ, SatisfiesDescentTest f (fModel n) β yₖ (z (n + 1)) := by
    by_contra hall
    set C := 16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)
    have hb := bundle_null_steps_add_one_le hconv hsmooth hβ0 hβ1 hρ hbm (⌈C⌉₊ + 1)
      (fun j _ h ↦ hall ⟨j, h⟩)
    have hceil : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
    push_cast at hb
    linarith
  let J := Nat.find hex
  have hnull : ∀ j < J, ¬ SatisfiesDescentTest f (fModel j) β yₖ (z (j + 1)) :=
    fun j hj ↦ Nat.find_min hex hj
  exact ⟨J, bundle_null_steps_add_one_le hconv hsmooth hβ0 hβ1 hρ hbm J hnull,
    hnull, Nat.find_spec hex⟩

/-- Existence of a terminating `ProxDescent(yₖ, β, ρ)` output (`lemma:descent-step`). -/
theorem exists_proxDescentOutput_of_hasLipschitzGrad {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ) (yₖ : E) :
    ∃ (xNext : E) (numNullSteps : ℕ), IsProxDescentOutput f β ρ yₖ xNext numNullSteps := by
  obtain ⟨z, fModel, hbm, _⟩ := exists_bundleModelSeq_of_hasLipschitzGrad hconv hsmooth hρ yₖ
  obtain ⟨J, _, hnull, hdesc⟩ := bundleModelSeq_terminates hconv hsmooth hβ0 hβ1 hρ hbm
  exact ⟨z (J + 1), J, z, fModel, hbm, hnull, hdesc, rfl⟩

end InnerLoopTermination

end Papers.arxiv_2512_04523
