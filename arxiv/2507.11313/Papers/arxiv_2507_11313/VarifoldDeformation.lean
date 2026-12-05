module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elodie Maignant, Tim Conrad, Christoph von
   Tycowicz, "Tree inference with varifold distances", arXiv:2507.11313 (v1),
   https://arxiv.org/abs/2507.11313. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2507_11313.OrientedVarifold
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Robustness of Varifold Distances under Ambient Diffeomorphic Deformations

This module formalizes Property (ii) and Equation (7) of Section 3 of Maignant, Conrad, and von
Tycowicz (*Tree inference with varifold distances*, arXiv:2507.11313v1):
$$
  d_{W^\ast}(X, \phi \cdot Y)^2 \to d_{W^\ast}(X, Y)^2
  \quad\text{as}\quad \|\phi - \mathrm{id}\|_\infty \to 0,\; \|d\phi - I\|_F \to 0,
$$
where $\|d\phi - I\|_F$ is the Frobenius norm (`Matrix.Norms.Frobenius`) of the difference
between the Jacobian matrix of $\phi$ and the identity matrix $I$.

## Main declarations

* `Papers.arxiv_2507_11313.jacobianMatrix`: Jacobian matrix $d\phi(x) \in \mathbb{R}^{n \times n}$
  of a smooth ambient map $\phi : \mathbb{R}^n \to \mathbb{R}^n$ in the standard orthonormal basis.
* `Papers.arxiv_2507_11313.tendsto_varifoldInner_of_tendstoUniformlyOn`: Continuity of
  $\langle \mu_{\gamma_1}, \mu_{\gamma_2} \rangle_{W^\ast}$ under $C^1$-uniform convergence.
* `Papers.arxiv_2507_11313.tendsto_varifoldDistSq_of_tendstoUniformlyOn`,
  `Papers.arxiv_2507_11313.tendsto_varifoldDist_of_tendstoUniformlyOn`: Continuity of
  $d_{W^\ast}^2$ and $d_{W^\ast}$ under $C^1$-uniform deformations of the second curve.
* `Papers.arxiv_2507_11313.tendsto_varifoldDistSq_compMap`,
  `Papers.arxiv_2507_11313.tendsto_varifoldDistSq_compDiffeo`,
  `Papers.arxiv_2507_11313.tendsto_varifoldDist_compDiffeo`: Equation (7), robustness under
  ambient smooth/diffeomorphic deformations $\phi \cdot Y$ as $\|\phi - \mathrm{id}\|_\infty \to 0$
  and $\|d\phi - I\|_F \to 0$ uniformly on $Y$.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

public section

namespace Papers.arxiv_2507_11313

variable {n : ℕ}

/-! ### 1. $C^1$-Uniform Continuity of Varifold Inner Product and Distance -/

private noncomputable def defIntegrand (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) (s u : ℝ) : ℝ :=
  gaussianKernel σx (γ₁.toFun s) (γ₂.toFun u) *
    gaussianKernel σt (γ₁.unitTangentAtParam s) (γ₂.unitTangentAtParam u) *
    (γ₁.speed s * γ₂.speed u)

private theorem defIntegrand_nonneg (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) (s u : ℝ) :
    0 ≤ defIntegrand σx σt γ₁ γ₂ s u :=
  mul_nonneg
    (mul_nonneg (RKHS.gaussianKernel_pos _ _ _).le (RKHS.gaussianKernel_pos _ _ _).le)
    (mul_nonneg (γ₁.speed_nonneg s) (γ₂.speed_nonneg u))

private theorem continuousOn_gaussian_comp {X : Type*} [TopologicalSpace X]
    (σ : ℝ) {f g : X → EuclideanSpace ℝ (Fin n)} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ gaussianKernel σ (f x) (g x)) s := by
  have heq : (fun x ↦ gaussianKernel σ (f x) (g x)) =
      fun x ↦ Real.exp (- ‖f x - g x‖ ^ 2 / σ ^ 2) := by
    ext x; exact gaussianKernel_eq_exp_neg_div σ (f x) (g x)
  rw [heq]
  exact Real.continuous_exp.comp_continuousOn (((hf.sub hg).norm.pow 2).neg.div_const (σ ^ 2))

private theorem tendsto_gaussian_comp {ι : Type*} {l : Filter ι}
    (σ : ℝ) {f g : ι → EuclideanSpace ℝ (Fin n)} {x y : EuclideanSpace ℝ (Fin n)}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun m ↦ gaussianKernel σ (f m) (g m)) l (𝓝 (gaussianKernel σ x y)) := by
  have heq : (fun m ↦ gaussianKernel σ (f m) (g m)) =
      fun m ↦ Real.exp (- ‖f m - g m‖ ^ 2 / σ ^ 2) := by
    ext m; exact gaussianKernel_eq_exp_neg_div σ (f m) (g m)
  rw [heq, gaussianKernel_eq_exp_neg_div]
  exact (Real.continuous_exp.tendsto _).comp ((((hf.sub hg).norm.pow 2).neg).div_const (σ ^ 2))

private theorem continuousOn_defIntegrand_uncurry (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) :
    ContinuousOn (Function.uncurry (defIntegrand σx σt γ₁ γ₂))
      (Set.Icc γ₁.a γ₁.b ×ˢ Set.Icc γ₂.a γ₂.b) := by
  unfold Function.uncurry defIntegrand
  refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
  · exact continuousOn_gaussian_comp σx
      (γ₁.continuous_toFun.comp continuous_fst).continuousOn
      (γ₂.continuous_toFun.comp continuous_snd).continuousOn
  · exact continuousOn_gaussian_comp σt
      (γ₁.continuousOn_unitTangentAtParam.comp continuousOn_fst (fun _ hp ↦ hp.1))
      (γ₂.continuousOn_unitTangentAtParam.comp continuousOn_snd (fun _ hp ↦ hp.2))
  · exact ((γ₁.continuous_speed.comp continuous_fst).mul
      (γ₂.continuous_speed.comp continuous_snd)).continuousOn

private theorem continuousOn_defIntegrand_right (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) (s : ℝ) :
    ContinuousOn (defIntegrand σx σt γ₁ γ₂ s) (Set.Icc γ₂.a γ₂.b) := by
  unfold defIntegrand
  refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
  · exact continuousOn_gaussian_comp σx continuousOn_const γ₂.continuous_toFun.continuousOn
  · exact continuousOn_gaussian_comp σt continuousOn_const γ₂.continuousOn_unitTangentAtParam
  · exact continuousOn_const.mul γ₂.continuous_speed.continuousOn

private theorem intervalIntegrable_defIntegrand_right (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) (s : ℝ) {c d : ℝ}
    (hc : c ∈ Set.Icc γ₂.a γ₂.b) (hd : d ∈ Set.Icc γ₂.a γ₂.b) :
    IntervalIntegrable (defIntegrand σx σt γ₁ γ₂ s) volume c d :=
  ((continuousOn_defIntegrand_right σx σt γ₁ γ₂ s).mono
    (Set.uIcc_subset_Icc hc hd)).intervalIntegrable

private theorem intervalIntegrable_inner_defIntegrand (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ ∈ Set.Icc γ₁.a γ₁.b) (hb₁ : b₁ ∈ Set.Icc γ₁.a γ₁.b)
    (ha₂ : a₂ ∈ Set.Icc γ₂.a γ₂.b) (hb₂ : b₂ ∈ Set.Icc γ₂.a γ₂.b) :
    IntervalIntegrable (fun s ↦ ∫ u in a₂..b₂, defIntegrand σx σt γ₁ γ₂ s u)
      volume a₁ b₁ := by
  rw [intervalIntegrable_iff]
  have hint : IntegrableOn (Function.uncurry (defIntegrand σx σt γ₁ γ₂))
      (Set.Icc γ₁.a γ₁.b ×ˢ Set.Icc γ₂.a γ₂.b) volume :=
    (continuousOn_defIntegrand_uncurry σx σt γ₁ γ₂).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hprod : Integrable (Function.uncurry (defIntegrand σx σt γ₁ γ₂))
      ((volume.restrict (Set.uIoc a₁ b₁)).prod (volume.restrict (Set.uIoc a₂ b₂))) := by
    rw [Measure.prod_restrict]
    exact hint.mono_set (Set.prod_mono
      (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha₁ hb₁))
      (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha₂ hb₂)))
  have hleft := hprod.integral_prod_left
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact hleft.smul (if a₂ ≤ b₂ then (1 : ℝ) else -1)

private theorem tendstoUniformlyOn_const_fn {ι X Y : Type*} [PseudoMetricSpace Y]
    {l : Filter ι} (f : X → Y) (s : Set X) :
    TendstoUniformlyOn (fun _ : ι ↦ f) f l s :=
  Metric.tendstoUniformlyOn_iff.mpr (fun ε hε ↦
    Eventually.of_forall (fun _ _ _ ↦ by simpa using hε))

/-- Continuity of the varifold inner product under $C^1$-uniform convergence of curves on their
parameter intervals. -/
theorem tendsto_varifoldInner_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) (γ₁_m γ₂_m : ι → SmoothRegularCurve n)
    (ha₁ : ∀ m, (γ₁_m m).a = γ₁.a) (hb₁ : ∀ m, (γ₁_m m).b = γ₁.b)
    (ha₂ : ∀ m, (γ₂_m m).a = γ₂.a) (hb₂ : ∀ m, (γ₂_m m).b = γ₂.b)
    (h₁_pos : TendstoUniformlyOn (fun m ↦ (γ₁_m m).toFun) γ₁.toFun l (Set.Icc γ₁.a γ₁.b))
    (h₁_deriv : TendstoUniformlyOn (fun m ↦ deriv (γ₁_m m).toFun) (deriv γ₁.toFun) l
      (Set.Icc γ₁.a γ₁.b))
    (h₂_pos : TendstoUniformlyOn (fun m ↦ (γ₂_m m).toFun) γ₂.toFun l (Set.Icc γ₂.a γ₂.b))
    (h₂_deriv : TendstoUniformlyOn (fun m ↦ deriv (γ₂_m m).toFun) (deriv γ₂.toFun) l
      (Set.Icc γ₂.a γ₂.b)) :
    Tendsto (fun m ↦ varifoldInner σx σt (γ₁_m m) (γ₂_m m)) l
      (𝓝 (varifoldInner σx σt γ₁ γ₂)) := by
  have h₁_speed_bound : ∀ᶠ m in l, ∀ s ∈ Set.Icc γ₁.a γ₁.b,
      (γ₁_m m).speed s ≤ γ₁.speed s + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h₁_deriv 1 zero_lt_one] with m hm s hs
    have hlt : ‖deriv (γ₁_m m).toFun s - deriv γ₁.toFun s‖ < 1 := by
      simpa [dist_eq_norm, norm_sub_rev] using hm s hs
    have htri := norm_le_insert' (deriv (γ₁_m m).toFun s) (deriv γ₁.toFun s)
    rw [SmoothRegularCurve.speed_def, SmoothRegularCurve.speed_def]; linarith
  have h₂_speed_bound : ∀ᶠ m in l, ∀ u ∈ Set.Icc γ₂.a γ₂.b,
      (γ₂_m m).speed u ≤ γ₂.speed u + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h₂_deriv 1 zero_lt_one] with m hm u hu
    have hlt : ‖deriv (γ₂_m m).toFun u - deriv γ₂.toFun u‖ < 1 := by
      simpa [dist_eq_norm, norm_sub_rev] using hm u hu
    have htri := norm_le_insert' (deriv (γ₂_m m).toFun u) (deriv γ₂.toFun u)
    rw [SmoothRegularCurve.speed_def, SmoothRegularCurve.speed_def]; linarith
  have h_ptwise : ∀ s ∈ Set.Icc γ₁.a γ₁.b, ∀ u ∈ Set.Icc γ₂.a γ₂.b,
      Tendsto (fun m ↦ defIntegrand σx σt (γ₁_m m) (γ₂_m m) s u) l
        (𝓝 (defIntegrand σx σt γ₁ γ₂ s u)) := by
    intro s hs u hu
    have h1p := h₁_pos.tendsto_at hs
    have h2p := h₂_pos.tendsto_at hu
    have h1d := h₁_deriv.tendsto_at hs
    have h2d := h₂_deriv.tendsto_at hu
    have h1sp : Tendsto (fun m ↦ (γ₁_m m).speed s) l (𝓝 (γ₁.speed s)) := by
      simp_rw [SmoothRegularCurve.speed_def]; exact h1d.norm
    have h2sp : Tendsto (fun m ↦ (γ₂_m m).speed u) l (𝓝 (γ₂.speed u)) := by
      simp_rw [SmoothRegularCurve.speed_def]; exact h2d.norm
    have h1t : Tendsto (fun m ↦ (γ₁_m m).unitTangentAtParam s) l
        (𝓝 (γ₁.unitTangentAtParam s)) := by
      simp_rw [SmoothRegularCurve.unitTangentAtParam_def]
      exact (h1sp.inv₀ (γ₁.speed_ne_zero hs)).smul h1d
    have h2t : Tendsto (fun m ↦ (γ₂_m m).unitTangentAtParam u) l
        (𝓝 (γ₂.unitTangentAtParam u)) := by
      simp_rw [SmoothRegularCurve.unitTangentAtParam_def]
      exact (h2sp.inv₀ (γ₂.speed_ne_zero hu)).smul h2d
    unfold defIntegrand
    exact ((tendsto_gaussian_comp σx h1p h2p).mul
      (tendsto_gaussian_comp σt h1t h2t)).mul (h1sp.mul h2sp)
  have h_inner_tendsto : ∀ s ∈ Set.Icc γ₁.a γ₁.b,
      Tendsto (fun m ↦ ∫ u in γ₂.a..γ₂.b, defIntegrand σx σt (γ₁_m m) (γ₂_m m) s u) l
        (𝓝 (∫ u in γ₂.a..γ₂.b, defIntegrand σx σt γ₁ γ₂ s u)) := by
    intro s hs
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ (γ₁.speed s + 1) * (γ₂.speed u + 1)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall (fun m ↦ ?_)
      have hcont := continuousOn_defIntegrand_right σx σt (γ₁_m m) (γ₂_m m) s
      rw [ha₂ m, hb₂ m] at hcont
      exact (hcont.mono (Set.uIoc_subset_uIcc.trans
        (by rw [Set.uIcc_of_le γ₂.hab]))).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [h₁_speed_bound, h₂_speed_bound] with m hm₁ hm₂
      refine Eventually.of_forall (fun u hu ↦ ?_)
      have hu_Icc : u ∈ Set.Icc γ₂.a γ₂.b :=
        (Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le γ₂.hab])) hu
      rw [Real.norm_eq_abs, abs_of_nonneg (defIntegrand_nonneg σx σt (γ₁_m m) (γ₂_m m) s u)]
      have h1 : defIntegrand σx σt (γ₁_m m) (γ₂_m m) s u ≤
          (γ₁_m m).speed s * (γ₂_m m).speed u := by
        unfold defIntegrand
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right
            (mul_le_mul (RKHS.gaussianKernel_le_one _ _ _) (RKHS.gaussianKernel_le_one _ _ _)
              (RKHS.gaussianKernel_pos _ _ _).le zero_le_one)
            (mul_nonneg ((γ₁_m m).speed_nonneg s) ((γ₂_m m).speed_nonneg u))
      exact h1.trans (mul_le_mul (hm₁ s hs) (hm₂ u hu_Icc)
        ((γ₂_m m).speed_nonneg u) (add_nonneg (γ₁.speed_nonneg s) zero_le_one))
    · exact ((γ₂.continuous_speed.add continuous_const).const_mul _).intervalIntegrable _ _
    · exact Eventually.of_forall (fun u hu ↦ h_ptwise s hs u
        ((Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le γ₂.hab])) hu))
  have h_eq_fn : (fun m ↦ varifoldInner σx σt (γ₁_m m) (γ₂_m m)) =
      (fun m ↦ ∫ s in γ₁.a..γ₁.b, ∫ u in γ₂.a..γ₂.b,
        defIntegrand σx σt (γ₁_m m) (γ₂_m m) s u) := by
    ext m; rw [varifoldInner_def, ha₁ m, hb₁ m, ha₂ m, hb₂ m]; rfl
  rw [h_eq_fn, varifoldInner_def]
  let C₂ : ℝ := ∫ u in γ₂.a..γ₂.b, (γ₂.speed u + 1)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun s ↦ (γ₁.speed s + 1) * C₂) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall (fun m ↦ ?_)
    have hint := intervalIntegrable_inner_defIntegrand σx σt (γ₁_m m) (γ₂_m m)
      (γ₁_m m).left_mem_Icc (γ₁_m m).right_mem_Icc
      (γ₂_m m).left_mem_Icc (γ₂_m m).right_mem_Icc
    rw [ha₁ m, hb₁ m, ha₂ m, hb₂ m] at hint
    exact (intervalIntegrable_iff.mp hint).aestronglyMeasurable
  · filter_upwards [h₁_speed_bound, h₂_speed_bound] with m hm₁ hm₂
    refine Eventually.of_forall (fun s hs ↦ ?_)
    have hs_Icc : s ∈ Set.Icc γ₁.a γ₁.b :=
      (Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le γ₁.hab])) hs
    have hnonneg : 0 ≤ ∫ u in γ₂.a..γ₂.b, defIntegrand σx σt (γ₁_m m) (γ₂_m m) s u :=
      intervalIntegral.integral_nonneg γ₂.hab
        (fun u _ ↦ defIntegrand_nonneg σx σt (γ₁_m m) (γ₂_m m) s u)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hmono : (∫ u in γ₂.a..γ₂.b, defIntegrand σx σt (γ₁_m m) (γ₂_m m) s u) ≤
        ∫ u in γ₂.a..γ₂.b, (γ₁.speed s + 1) * (γ₂.speed u + 1) := by
      have hint_m := intervalIntegrable_defIntegrand_right σx σt (γ₁_m m) (γ₂_m m) s
        (γ₂_m m).left_mem_Icc (γ₂_m m).right_mem_Icc
      rw [ha₂ m, hb₂ m] at hint_m
      refine intervalIntegral.integral_mono_on γ₂.hab hint_m
        (((γ₂.continuous_speed.add continuous_const).const_mul _).intervalIntegrable _ _)
        (fun u hu ↦ ?_)
      have h1 : defIntegrand σx σt (γ₁_m m) (γ₂_m m) s u ≤
          (γ₁_m m).speed s * (γ₂_m m).speed u := by
        unfold defIntegrand
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right
            (mul_le_mul (RKHS.gaussianKernel_le_one _ _ _) (RKHS.gaussianKernel_le_one _ _ _)
              (RKHS.gaussianKernel_pos _ _ _).le zero_le_one)
            (mul_nonneg ((γ₁_m m).speed_nonneg s) ((γ₂_m m).speed_nonneg u))
      exact h1.trans (mul_le_mul (hm₁ s hs_Icc) (hm₂ u hu)
        ((γ₂_m m).speed_nonneg u) (add_nonneg (γ₁.speed_nonneg s) zero_le_one))
    rwa [intervalIntegral.integral_const_mul] at hmono
  · exact ((γ₁.continuous_speed.add continuous_const).mul continuous_const).intervalIntegrable _ _
  · exact Eventually.of_forall (fun s hs ↦ h_inner_tendsto s
      ((Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le γ₁.hab])) hs))

/-- Robustness of the squared varifold distance under $C^1$-uniform deformations of the second
curve. -/
theorem tendsto_varifoldDistSq_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) (γ₂_m : ι → SmoothRegularCurve n)
    (ha₂ : ∀ m, (γ₂_m m).a = γ₂.a) (hb₂ : ∀ m, (γ₂_m m).b = γ₂.b)
    (h₂_pos : TendstoUniformlyOn (fun m ↦ (γ₂_m m).toFun) γ₂.toFun l (Set.Icc γ₂.a γ₂.b))
    (h₂_deriv : TendstoUniformlyOn (fun m ↦ deriv (γ₂_m m).toFun) (deriv γ₂.toFun) l
      (Set.Icc γ₂.a γ₂.b)) :
    Tendsto (fun m ↦ varifoldDistSq σx σt γ₁ (γ₂_m m)) l
      (𝓝 (varifoldDistSq σx σt γ₁ γ₂)) := by
  have h_inner : Tendsto (fun m ↦ varifoldInner σx σt γ₁ (γ₂_m m)) l
      (𝓝 (varifoldInner σx σt γ₁ γ₂)) :=
    tendsto_varifoldInner_of_tendstoUniformlyOn σx σt γ₁ γ₂ (fun _ ↦ γ₁) γ₂_m
      (fun _ ↦ rfl) (fun _ ↦ rfl) ha₂ hb₂
      (tendstoUniformlyOn_const_fn _ _) (tendstoUniformlyOn_const_fn _ _) h₂_pos h₂_deriv
  have h_norm : Tendsto (fun m ↦ varifoldNormSq σx σt (γ₂_m m)) l
      (𝓝 (varifoldNormSq σx σt γ₂)) := by
    simp_rw [varifoldNormSq_def]
    exact tendsto_varifoldInner_of_tendstoUniformlyOn σx σt γ₂ γ₂ γ₂_m γ₂_m
      ha₂ hb₂ ha₂ hb₂ h₂_pos h₂_deriv h₂_pos h₂_deriv
  simp_rw [varifoldDistSq_def]
  exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul h_inner)).add h_norm

/-- Robustness of the varifold distance under $C^1$-uniform deformations of the second curve. -/
theorem tendsto_varifoldDist_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n) (γ₂_m : ι → SmoothRegularCurve n)
    (ha₂ : ∀ m, (γ₂_m m).a = γ₂.a) (hb₂ : ∀ m, (γ₂_m m).b = γ₂.b)
    (h₂_pos : TendstoUniformlyOn (fun m ↦ (γ₂_m m).toFun) γ₂.toFun l (Set.Icc γ₂.a γ₂.b))
    (h₂_deriv : TendstoUniformlyOn (fun m ↦ deriv (γ₂_m m).toFun) (deriv γ₂.toFun) l
      (Set.Icc γ₂.a γ₂.b)) :
    Tendsto (fun m ↦ varifoldDist σx σt γ₁ (γ₂_m m)) l
      (𝓝 (varifoldDist σx σt γ₁ γ₂)) := by
  simp_rw [varifoldDist_def]
  exact (Real.continuous_sqrt.tendsto _).comp
    (tendsto_varifoldDistSq_of_tendstoUniformlyOn σx σt γ₁ γ₂ γ₂_m ha₂ hb₂ h₂_pos h₂_deriv)

/-! ### 2. Ambient Diffeomorphic Deformations and Equation (7) -/

/-- Jacobian matrix $d\phi(x) \in \mathbb{R}^{n \times n}$ of an ambient map
$\phi : \mathbb{R}^n \to \mathbb{R}^n$ in the standard orthonormal basis of $\mathbb{R}^n$. -/
noncomputable def jacobianMatrix
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (fderiv ℝ φ x).toLinearMap

theorem jacobianMatrix_def
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix φ x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (fderiv ℝ φ x).toLinearMap := by rfl

private theorem norm_linearMap_apply_le_frobenius_norm
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖L v‖ ≤
      ‖LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L‖ * ‖v‖ := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let A : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b b L
  have hmul : Matrix.mulVec A (b.repr v) = b.repr (L v) := LinearMap.toMatrix_mulVec_repr b b L v
  have hcoord : ∀ i : Fin n, (L v).ofLp i = ∑ j : Fin n, A i j * v.ofLp j := by
    intro i
    have hi := congrFun hmul i
    simpa [b, Matrix.mulVec, dotProduct] using hi.symm
  have hsq_le : ‖L v‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hA_sq : ‖A‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
      rw [Matrix.frobenius_norm_def]
      have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ (2 : ℝ) :=
        Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ by positivity))
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
      norm_num
    rw [hA_sq, Finset.sum_mul]
    refine Finset.sum_le_sum (fun i _ ↦ ?_)
    rw [Real.norm_eq_abs, sq_abs, hcoord i]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun j ↦ A i j) (fun j ↦ v.ofLp j)
    refine hcs.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (L v), mul_nonneg (norm_nonneg A) (norm_nonneg v)]

private theorem tendstoUniformlyOn_fderiv_curve {ι : Type*} {l : Filter ι}
    (γ : SmoothRegularCurve n)
    (φ : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hφ_jac : TendstoUniformlyOn (fun m x ↦ ‖jacobianMatrix (φ m) x - 1‖)
      (fun _ ↦ (0 : ℝ)) l γ.imageSet) :
    TendstoUniformlyOn (fun m s ↦ fderiv ℝ (φ m) (γ.toFun s) (deriv γ.toFun s))
      (deriv γ.toFun) l (Set.Icc γ.a γ.b) := by
  obtain ⟨_, M, hm_pos, hmM, hM⟩ := γ.exists_speed_bounds
  have hM_pos : 0 < M := lt_of_lt_of_le hm_pos hmM
  rw [Metric.tendstoUniformlyOn_iff] at hφ_jac ⊢
  intro ε hε
  filter_upwards [hφ_jac (ε / M) (div_pos hε hM_pos)] with m hm s hs
  rw [dist_eq_norm, norm_sub_rev]
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (fderiv ℝ (φ m) (γ.toFun s)).toLinearMap - LinearMap.id
  have hL_apply : fderiv ℝ (φ m) (γ.toFun s) (deriv γ.toFun s) - deriv γ.toFun s =
      L (deriv γ.toFun s) := rfl
  have hL_mat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L =
      jacobianMatrix (φ m) (γ.toFun s) - 1 := by
    dsimp only [L]
    rw [map_sub, LinearMap.toMatrix_id, jacobianMatrix_def]
  have hbound := norm_linearMap_apply_le_frobenius_norm L (deriv γ.toFun s)
  rw [hL_mat] at hbound
  have hjac_lt : ‖jacobianMatrix (φ m) (γ.toFun s) - 1‖ < ε / M := by
    have h0 := hm (γ.toFun s) (γ.toFun_mem_imageSet hs)
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using h0
  have hsp_le : ‖deriv γ.toFun s‖ ≤ M := by
    rw [← SmoothRegularCurve.speed_def]; exact (hM s hs).2
  rw [hL_apply]
  calc
    ‖L (deriv γ.toFun s)‖
      ≤ ‖jacobianMatrix (φ m) (γ.toFun s) - 1‖ * ‖deriv γ.toFun s‖ := hbound
    _ ≤ ‖jacobianMatrix (φ m) (γ.toFun s) - 1‖ * M :=
        mul_le_mul_of_nonneg_left hsp_le (norm_nonneg _)
    _ < (ε / M) * M := mul_lt_mul_of_pos_right hjac_lt hM_pos
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

/-- Equation (7) for smooth ambient deformations: for any family of smooth maps
$\phi_m : \mathbb{R}^n \to \mathbb{R}^n$ that are regular and injective along $Y = \gamma_2$, if
$\|\phi_m - \mathrm{id}\|_\infty \to 0$ and $\|d\phi_m - I\|_F \to 0$ uniformly on $Y$, then
$d_{W^\ast}(X, \phi_m \cdot Y)^2 \to d_{W^\ast}(X, Y)^2$. -/
theorem tendsto_varifoldDistSq_compMap {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n)
    (φ : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hφ_smooth : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (φ m))
    (hφ_reg : ∀ m, ∀ s ∈ Set.Icc γ₂.a γ₂.b,
      fderiv ℝ (φ m) (γ₂.toFun s) (deriv γ₂.toFun s) ≠ 0)
    (hφ_inj : ∀ m, Set.InjOn (φ m) γ₂.imageSet)
    (hφ_pos : TendstoUniformlyOn φ id l γ₂.imageSet)
    (hφ_jac : TendstoUniformlyOn (fun m x ↦ ‖jacobianMatrix (φ m) x - 1‖)
      (fun _ ↦ (0 : ℝ)) l γ₂.imageSet) :
    Tendsto
      (fun m ↦ varifoldDistSq σx σt γ₁
        (γ₂.compMap (φ m) (hφ_smooth m) (hφ_reg m) (hφ_inj m)))
      l (𝓝 (varifoldDistSq σx σt γ₁ γ₂)) := by
  let γ₂_m : ι → SmoothRegularCurve n :=
    fun m ↦ γ₂.compMap (φ m) (hφ_smooth m) (hφ_reg m) (hφ_inj m)
  refine tendsto_varifoldDistSq_of_tendstoUniformlyOn σx σt γ₁ γ₂ γ₂_m
    (fun m ↦ γ₂.compMap_a _ _ _ _) (fun m ↦ γ₂.compMap_b _ _ _ _) ?_ ?_
  · rw [Metric.tendstoUniformlyOn_iff] at hφ_pos ⊢
    intro ε hε
    filter_upwards [hφ_pos ε hε] with m hm s hs
    simpa [γ₂_m] using hm (γ₂.toFun s) (γ₂.toFun_mem_imageSet hs)
  · have hder := tendstoUniformlyOn_fderiv_curve γ₂ φ hφ_jac
    refine hder.congr ?_
    exact Eventually.of_forall (fun m s _ ↦ (γ₂.deriv_compMap_toFun _ _ _ _ s).symm)

/-- Equation (7) for global $C^\infty$ diffeomorphisms $\phi_m : \mathbb{R}^n \to \mathbb{R}^n$:
$d_{W^\ast}(X, \phi_m \cdot Y)^2 \to d_{W^\ast}(X, Y)^2$ as $\|\phi_m - \mathrm{id}\|_\infty \to 0$
and $\|d\phi_m - I\|_F \to 0$ uniformly on $Y$. -/
theorem tendsto_varifoldDistSq_compDiffeo {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n)
    (φ ψ : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hφ : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (φ m))
    (hψ : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (ψ m))
    (hψφ : ∀ m x, ψ m (φ m x) = x)
    (hφ_pos : TendstoUniformlyOn φ id l γ₂.imageSet)
    (hφ_jac : TendstoUniformlyOn (fun m x ↦ ‖jacobianMatrix (φ m) x - 1‖)
      (fun _ ↦ (0 : ℝ)) l γ₂.imageSet) :
    Tendsto
      (fun m ↦ varifoldDistSq σx σt γ₁ (γ₂.compDiffeo (φ m) (ψ m) (hφ m) (hψ m) (hψφ m)))
      l (𝓝 (varifoldDistSq σx σt γ₁ γ₂)) := by
  let γ₂_m : ι → SmoothRegularCurve n :=
    fun m ↦ γ₂.compDiffeo (φ m) (ψ m) (hφ m) (hψ m) (hψφ m)
  refine tendsto_varifoldDistSq_of_tendstoUniformlyOn σx σt γ₁ γ₂ γ₂_m
    (fun m ↦ γ₂.compDiffeo_a _ _ _ _ _) (fun m ↦ γ₂.compDiffeo_b _ _ _ _ _) ?_ ?_
  · rw [Metric.tendstoUniformlyOn_iff] at hφ_pos ⊢
    intro ε hε
    filter_upwards [hφ_pos ε hε] with m hm s hs
    simpa [γ₂_m] using hm (γ₂.toFun s) (γ₂.toFun_mem_imageSet hs)
  · have hder := tendstoUniformlyOn_fderiv_curve γ₂ φ hφ_jac
    refine hder.congr ?_
    exact Eventually.of_forall (fun m s _ ↦ (γ₂.deriv_compDiffeo_toFun _ _ _ _ _ s).symm)

/-- Equation (7) for the unsquared varifold distance $d_{W^\ast}(X, \phi_m \cdot Y)$ under
ambient $C^\infty$ diffeomorphic deformations. -/
theorem tendsto_varifoldDist_compDiffeo {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] (σx σt : ℝ)
    (γ₁ γ₂ : SmoothRegularCurve n)
    (φ ψ : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hφ : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (φ m))
    (hψ : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (ψ m))
    (hψφ : ∀ m x, ψ m (φ m x) = x)
    (hφ_pos : TendstoUniformlyOn φ id l γ₂.imageSet)
    (hφ_jac : TendstoUniformlyOn (fun m x ↦ ‖jacobianMatrix (φ m) x - 1‖)
      (fun _ ↦ (0 : ℝ)) l γ₂.imageSet) :
    Tendsto
      (fun m ↦ varifoldDist σx σt γ₁ (γ₂.compDiffeo (φ m) (ψ m) (hφ m) (hψ m) (hψφ m)))
      l (𝓝 (varifoldDist σx σt γ₁ γ₂)) := by
  simp_rw [varifoldDist_def]
  exact (Real.continuous_sqrt.tendsto _).comp
    (tendsto_varifoldDistSq_compDiffeo σx σt γ₁ γ₂ φ ψ hφ hψ hψφ hφ_pos hφ_jac)

end Papers.arxiv_2507_11313
