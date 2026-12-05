module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Christian Rohde, "Numerical
   approximations to statistical conservation laws for scalar hyperbolic equations",
   arXiv:2509.05039, https://arxiv.org/abs/2509.05039. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05039.PositivityBreakdown

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Stochastic Fokker–Planck Positivity Breakdown

Formalization of Remark 3.4 (, lines 359–366 of Section 3) of Qian Huang and
Christian Rohde, *Numerical approximations to statistical conservation laws for scalar hyperbolic
equations* (`arXiv:2509.05039`, `SPP_scalar.tex`).

## Main declarations

* `rem_pos_st_criterion`: general $d$-dimensional $C^3$ criterion showing that when $\partial_v F$
  attains a zero local minimum at $(0, x_0, v_0)$ and $\langle g''(v_0), \nabla_x G(x_0, v_0)
  \rangle > \frac{1}{2} \sigma(x_0)^2 \partial_v^3 G(x_0, v_0)$, the density turns strictly
  negative near $(x_0, v_0)$ for small $t > 0$.
* `GSt1D`, `rem_pos_st_inviscid_witness`: explicit $C^\infty$ initial CDF witness and inviscid
  ($\sigma = 0$) transport instantiation.
* `rem_pos_st_pos_diffusivity_witness`: explicit global $C^\infty$ positive-diffusivity
  ($\sigma = 1 / 4 > 0$, 1D Burgers flux $g(v) = v^2 / 2$) solution witness of `rem:pos_st`.

## Source correspondence & notes

* `SPP_scalar.tex`, Section 3 (, lines 359–366).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_05039

open Filter MeasureTheory Set ProbabilityTheory TauCeti.PDE
open scoped Topology ContDiff

/-! ### 0. Local Calculus Helpers -/

private lemma contDiff_one_deriv' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ContDiff ℝ 2 g) : ContDiff ℝ 1 (deriv g) :=
  (contDiff_succ_iff_deriv.mp (by simpa only [one_add_one_eq_two] using
    (hg : ContDiff ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) g))).2.2

private lemma contDiffAt_one_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {v : ℝ} (hg : ContDiffAt ℝ 2 g v) : ContDiffAt ℝ 1 (deriv g) v :=
  hg.derivWithin (m := 1) (by norm_num)

private lemma hasDerivAt_clm_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : ℝ → E →L[ℝ] F} {L' : E →L[ℝ] F} {t : ℝ}
    (hL : HasDerivAt L L' t) (u : E) : HasDerivAt (fun s ↦ L s u) (L' u) t :=
  (ContinuousLinearMap.apply ℝ F u).hasFDerivAt.comp_hasDerivAt t hL

private lemma tendsto_clm_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : Type*} {l : Filter α}
    {L : α → E →L[ℝ] F} {L₀ : E →L[ℝ] F} (hL : Tendsto L l (𝓝 L₀)) (u : E) :
    Tendsto (fun a ↦ L a u) l (𝓝 (L₀ u)) :=
  ((ContinuousLinearMap.apply ℝ F u).continuous.tendsto L₀).comp hL

private lemma deriv_nonneg_iff_mono {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    (∀ v, 0 ≤ deriv f v) ↔ Monotone f :=
  ⟨monotone_of_deriv_nonneg hf, fun hm v ↦ ge_of_tendsto ((hf v).hasDerivAt.tendsto_slope
    |>.mono_left (nhdsWithin_mono v fun _ (h : _ ∈ Ioi v) ↦ h.ne')) (by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ∈ Ioi v)
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hm hw.le)) (sub_pos.mpr hw).le)⟩

private lemma fderiv3_dt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℝ → X → ℝ → ℝ} {t : ℝ} {x : X} {v : ℝ}
    (hF : DifferentiableAt ℝ (fun q : ℝ × (X × ℝ) ↦ F q.1 q.2.1 q.2.2) (t, (x, v))) :
    fderiv ℝ (fun q : ℝ × (X × ℝ) ↦ F q.1 q.2.1 q.2.2) (t, (x, v)) (1, (0, 0)) =
      deriv (fun u ↦ F u x v) t :=
  (hF.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t (x, v)))).deriv.symm

private lemma fderiv3_dx {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℝ → X → ℝ → ℝ} {t : ℝ} {x : X} {v : ℝ}
    (hF : DifferentiableAt ℝ (fun q : ℝ × (X × ℝ) ↦ F q.1 q.2.1 q.2.2) (t, (x, v))) (u : X) :
    fderiv ℝ (fun q : ℝ × (X × ℝ) ↦ F q.1 q.2.1 q.2.2) (t, (x, v)) (0, (u, 0)) =
      fderiv ℝ (fun y ↦ F t y v) x u := by
  have hd : HasFDerivAt (fun y : X ↦ (t, (y, v)))
      ((ContinuousLinearMap.inr ℝ ℝ (X × ℝ)).comp (ContinuousLinearMap.inl ℝ X ℝ)) x :=
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) v x))).congr_fderiv
      (by ext w <;> rfl)
  have hcomp := hF.hasFDerivAt.comp x hd
  simpa [Function.comp_def] using
    congrArg (fun L : X →L[ℝ] ℝ ↦ L u) (hcomp.unique hcomp.differentiableAt.hasFDerivAt)

/-! ### 1. Stochastic Fokker–Planck Zero-Viscosity Breakdown (`rem:pos_st`) -/

section StochasticFokkerPlanckBreakdown

/-- **Remark (, lines 359–366)**: for any $C^3$ solution $F(t, x, v)$ of the
zero-$\epsilon$ Fokker–Planck equation  (`m = 0`), if $f = \partial_v F$ has
a local minimum $(x_0, v_0)$ at $t = 0$ with $f(0, x_0, v_0) = 0$ and
$\langle g''(v_0), \nabla_x G(x_0, v_0) \rangle > \frac{1}{2} \sigma(x_0)^2
\partial_v^2(\partial_v G)(x_0, v_0)$, then $\partial_t f(0, x_0, v_0) < 0$ and $f(t, \cdot)$
becomes negative near $(x_0, v_0)$ for small $t > 0$. -/
theorem rem_pos_st_criterion {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {v₀ : ℝ}
    (hT : 0 < T) (hg : ContDiffAt ℝ 2 g v₀)
    (hF : ContDiffAt ℝ 3 (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦ F q.1 q.2.1 q.2.2)
      (0, (x₀, v₀)))
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x v,
      deriv (fun s ↦ F s x v) t + fderiv ℝ (fun y ↦ F t y v) x (deriv g v) =
        (1 / 2) * σ x ^ 2 * deriv (deriv (fun w ↦ F t x w)) v)
    (hf0 : deriv (fun w ↦ F 0 x₀ w) v₀ = 0)
    (hmin : IsLocalMin (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ deriv (fun w ↦ F 0 p.1 w) p.2)
      (x₀, v₀))
    (hineq : (1 / 2) * σ x₀ ^ 2 * deriv (deriv (fun w ↦ deriv (fun u ↦ F 0 x₀ u) w)) v₀ <
      fderiv ℝ (fun y ↦ F 0 y v₀) x₀ (deriv (deriv g) v₀)) :
    let f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun t x v ↦ deriv (fun w ↦ F t x w) v
    deriv (fun s ↦ f s x₀ v₀) 0 < 0 ∧
      ∃ t₁ ∈ Ioo 0 T, ∀ t ∈ Ioo 0 t₁,
        f t x₀ v₀ < 0 ∧ ∀ᶠ p in 𝓝 (x₀, v₀), f t p.1 p.2 < 0 := by
  intro f
  let U := ℝ × (EuclideanSpace ℝ (Fin d) × ℝ)
  let H : U → ℝ := fun q ↦ F q.1 q.2.1 q.2.2
  let q₀ : U := (0, (x₀, v₀))
  let e_t : U := (1, (0, 0)); let e_v : U := (0, (0, 1))
  let e_x : EuclideanSpace ℝ (Fin d) →L[ℝ] U :=
    (ContinuousLinearMap.inr ℝ ℝ _).comp (ContinuousLinearMap.inl ℝ _ ℝ)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hF.eventually (by simp))
  let δ : ℝ := min T δ₁; have hδ : 0 < δ := lt_min hT hδ₁
  have hH_q : ∀ {q : U}, dist q q₀ < δ → ContDiffAt ℝ 3 H q := fun hq ↦
    hball₁ (hq.trans_le (min_le_right _ _))
  have hf_eq : ∀ {q : U}, dist q q₀ < δ → f q.1 q.2.1 q.2.2 = fderiv ℝ H q e_v := fun {q} hq ↦ by
    simpa [H, f, e_v, Function.comp_def] using
      (((hH_q hq).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.2.2
        (HasDerivAt.prodMk (hasDerivAt_const q.2.2 q.1)
          (HasDerivAt.prodMk (hasDerivAt_const q.2.2 q.2.1) (hasDerivAt_id _)))).deriv
  have hd2v_eq : ∀ {q : U}, dist q q₀ < δ →
      deriv (deriv (fun w ↦ F q.1 q.2.1 w)) q.2.2 = fderiv ℝ (fderiv ℝ H) q e_v e_v := by
    intro q hq
    have hev : ∀ᶠ w in 𝓝 q.2.2, deriv (fun u ↦ F q.1 q.2.1 u) w =
        fderiv ℝ H (q.1, (q.2.1, w)) e_v := by
      filter_upwards [Metric.ball_mem_nhds q.2.2 (sub_pos.mpr hq)] with w hw
      have hd1 : dist (q.1, (q.2.1, w)) q < δ - dist q q₀ := by
        simp only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        simpa [Real.dist_eq] using hw
      exact hf_eq ((dist_triangle (q.1, (q.2.1, w)) q q₀).trans_lt (by linarith))
    rw [Filter.EventuallyEq.deriv_eq hev]
    have hD1_q : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) q) (q.1, (q.2.1, q.2.2)) :=
      (((hH_q hq).fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have hD1_w := hD1_q.comp_hasDerivAt q.2.2 (HasDerivAt.prodMk
      (hasDerivAt_const q.2.2 q.1) (HasDerivAt.prodMk (hasDerivAt_const q.2.2 q.2.1)
        (hasDerivAt_id q.2.2)))
    exact (hasDerivAt_clm_eval hD1_w e_v).deriv
  have hg'_at : ContDiffAt ℝ 1 (deriv g) v₀ := contDiffAt_one_deriv hg
  have hdiff_pde : ∀ t ∈ Ioo 0 δ,
      fderiv ℝ (fderiv ℝ H) (t, (x₀, v₀)) e_v e_t +
        (fderiv ℝ (fderiv ℝ H) (t, (x₀, v₀)) e_v (e_x (deriv g v₀)) +
          fderiv ℝ H (t, (x₀, v₀)) (e_x (deriv (deriv g) v₀))) =
      (1 / 2) * σ x₀ ^ 2 * fderiv ℝ (fderiv ℝ (fderiv ℝ H)) (t, (x₀, v₀)) e_v e_v e_v := by
    intro t ht
    have hqt : dist (t, (x₀, v₀)) q₀ < δ := by
      simpa [q₀, Prod.dist_eq, Real.dist_eq, abs_of_pos ht.1] using ⟨ht.2, hδ⟩
    have hD1_t := (hH_q hqt).fderiv_right (m := 2) (by norm_num)
    have hgw_t : HasDerivAt (fun w ↦ (t, (x₀, w))) e_v v₀ :=
      HasDerivAt.prodMk (hasDerivAt_const v₀ t)
        (HasDerivAt.prodMk (hasDerivAt_const v₀ x₀) (hasDerivAt_id v₀))
    have hD1_w := (hD1_t.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt v₀ hgw_t
    have hD2_w := ((hD1_t.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      |>.hasFDerivAt.comp_hasDerivAt v₀ hgw_t)
    have hL_d : HasDerivAt
        (fun w ↦ fderiv ℝ H (t, (x₀, w)) e_t + fderiv ℝ H (t, (x₀, w)) (e_x (deriv g w)))
        (fderiv ℝ (fderiv ℝ H) (t, (x₀, v₀)) e_v e_t +
          (fderiv ℝ (fderiv ℝ H) (t, (x₀, v₀)) e_v (e_x (deriv g v₀)) +
            fderiv ℝ H (t, (x₀, v₀)) (e_x (deriv (deriv g) v₀)))) v₀ :=
      (hasDerivAt_clm_eval hD1_w e_t).add (hD1_w.clm_apply
        (e_x.hasFDerivAt.comp_hasDerivAt v₀
          (hg'_at.differentiableAt (by norm_num)).hasDerivAt))
    have hev_eq : (fun w ↦ (1 / 2) * σ x₀ ^ 2 * fderiv ℝ (fderiv ℝ H) (t, (x₀, w)) e_v e_v)
        =ᶠ[𝓝 v₀] fun w ↦
          fderiv ℝ H (t, (x₀, w)) e_t + fderiv ℝ H (t, (x₀, w)) (e_x (deriv g w)) := by
      filter_upwards [Metric.ball_mem_nhds v₀ (sub_pos.mpr ht.2)] with w hw
      have hw_lt : dist (t, (x₀, w)) q₀ < δ := by
        dsimp only [q₀]
        rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        have : |w - v₀| < δ - t := by simpa [Real.dist_eq] using hw
        exact max_lt (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2)
          (by rw [Real.dist_eq]; linarith [ht.1])
      have hdiff_w := (hH_q hw_lt).differentiableAt (by norm_num)
      have hp := hpde t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ x₀ w
      rw [← fderiv3_dt hdiff_w, ← fderiv3_dx hdiff_w (deriv g w), hd2v_eq hw_lt] at hp
      exact hp.symm
    exact (hL_d.congr_of_eventuallyEq hev_eq).unique
      ((hasDerivAt_clm_eval (hasDerivAt_clm_eval hD2_w e_v) e_v).const_mul ((1 / 2) * σ x₀ ^ 2))
  have hD1_0 := hF.fderiv_right (m := 2) (by norm_num)
  have hD2_0 := hD1_0.fderiv_right (m := 1) (by norm_num)
  have hpath0 : Tendsto (fun t : ℝ ↦ (t, (x₀, v₀))) (𝓝[>] 0) (𝓝 q₀) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have hid0 : fderiv ℝ (fderiv ℝ H) q₀ e_v e_t +
      (fderiv ℝ (fderiv ℝ H) q₀ e_v (e_x (deriv g v₀)) +
        fderiv ℝ H q₀ (e_x (deriv (deriv g) v₀))) =
      (1 / 2) * σ x₀ ^ 2 * fderiv ℝ (fderiv ℝ (fderiv ℝ H)) q₀ e_v e_v e_v := by
    have hL := ((tendsto_clm_eval (tendsto_clm_eval (hD2_0.continuousAt.tendsto.comp hpath0) e_v)
      e_t).add ((tendsto_clm_eval (tendsto_clm_eval (hD2_0.continuousAt.tendsto.comp hpath0) e_v)
      (e_x (deriv g v₀))).add
      (tendsto_clm_eval (hD1_0.continuousAt.tendsto.comp hpath0) (e_x (deriv (deriv g) v₀)))))
    have hR := (tendsto_const_nhds (x := (1 / 2) * σ x₀ ^ 2)).mul (tendsto_clm_eval
      (tendsto_clm_eval (tendsto_clm_eval
        (((hD2_0.fderiv_right (m := 0) (by norm_num)).continuousAt).tendsto.comp hpath0) e_v) e_v)
      e_v)
    exact tendsto_nhds_unique (hL.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht; exact hdiff_pde t ht)) hR
  have hsymm := hF.isSymmSndFDerivAt (by norm_num)
  have hf_diff0 : HasDerivAt (fun s ↦ f s x₀ v₀) (fderiv ℝ (fderiv ℝ H) q₀ e_v e_t) 0 := by
    have hev : (fun s ↦ f s x₀ v₀) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ fderiv ℝ H (s, (x₀, v₀)) e_v := by
      filter_upwards [Metric.ball_mem_nhds 0 hδ] with s hs
      have hds : dist (s, (x₀, v₀)) q₀ < δ := by
        dsimp only [q₀]
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        simpa [Metric.mem_ball] using hs
      exact hf_eq hds
    have hD1_s := (hD1_0.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (x₀, v₀)))
    exact ((hasDerivAt_clm_eval hD1_s e_v).congr_deriv (hsymm e_t e_v)).congr_of_eventuallyEq hev
  have hdx_f0 : fderiv ℝ (fderiv ℝ H) q₀ e_v (e_x (deriv g v₀)) = 0 := by
    have hhev : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f 0 p.1 p.2)
        =ᶠ[𝓝 (x₀, v₀)] fun p ↦ fderiv ℝ H (0, p) e_v := by
      filter_upwards [Metric.ball_mem_nhds (x₀, v₀) hδ] with p hp
      have hdp : dist (0, p) q₀ < δ := by
        dsimp only [q₀]
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact Metric.mem_ball.mp hp
      exact hf_eq hdp
    have hfd1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fderiv ℝ H (0, p) e_v)
        (((fderiv ℝ (fderiv ℝ H) q₀).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ))).flip e_v)
        (x₀, v₀) := by
      simpa [Function.comp_def, q₀] using
        ((hD1_0.differentiableAt (by norm_num)).hasFDerivAt.comp (x₀, v₀)
          (hasFDerivAt_prodMk_right (0 : ℝ) (x₀, v₀))).clm_apply
          (hasFDerivAt_const e_v (x₀, v₀))
    have h0 := congrArg (fun L : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ ↦ L (deriv g v₀, 0))
      ((Filter.EventuallyEq.fderiv_eq hhev).symm.trans hmin.fderiv_eq_zero)
    have hinr : (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ)) (deriv g v₀, 0) =
        e_x (deriv g v₀) := rfl
    rw [hfd1.fderiv, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, hinr,
      hsymm (e_x (deriv g v₀)) e_v, zero_apply] at h0
    exact h0
  have hd3v : deriv (deriv (fun w ↦ deriv (fun u ↦ F 0 x₀ u) w)) v₀ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ H)) q₀ e_v e_v e_v := by
    have hev2 : ∀ᶠ w in 𝓝 v₀, deriv (fun w ↦ deriv (fun u ↦ F 0 x₀ u) w) w =
        fderiv ℝ (fderiv ℝ H) (0, (x₀, w)) e_v e_v := by
      filter_upwards [Metric.ball_mem_nhds v₀ hδ] with w hw
      have hdw : dist (0, (x₀, w)) q₀ < δ := by
        dsimp only [q₀]
        rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_eq_right dist_nonneg,
          max_eq_right dist_nonneg]
        exact Metric.mem_ball.mp hw
      exact hd2v_eq hdw
    rw [Filter.EventuallyEq.deriv_eq hev2]
    have hD2_w := (hD2_0.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt v₀
      (HasDerivAt.prodMk (hasDerivAt_const v₀ (0 : ℝ))
        (HasDerivAt.prodMk (hasDerivAt_const v₀ x₀) (hasDerivAt_id v₀)))
    exact (hasDerivAt_clm_eval (hasDerivAt_clm_eval hD2_w e_v) e_v).deriv
  have hd_t0 : deriv (fun s ↦ f s x₀ v₀) 0 < 0 := by
    rw [hf_diff0.deriv]
    rw [← fderiv3_dx (hF.differentiableAt (by norm_num)) (deriv (deriv g) v₀), hd3v] at hineq
    have heq_ex : fderiv ℝ H q₀ (e_x (deriv (deriv g) v₀)) =
        fderiv ℝ (fun q : U ↦ F q.1 q.2.1 q.2.2) (0, (x₀, v₀)) (0, (deriv (deriv g) v₀, 0)) := by
      simp [H, q₀, e_x]
    linarith [hdx_f0, hid0, heq_ex]
  have hneg_ev : ∀ᶠ t in 𝓝[>] 0, f t x₀ v₀ < 0 := by
    have hlt := (hf_diff0.tendsto_slope.mono_left
      (nhdsWithin_mono 0 fun _ (h : _ ∈ Ioi (0 : ℝ)) ↦ h.ne')).eventually
      (Iio_mem_nhds (hf_diff0.deriv ▸ hd_t0))
    filter_upwards [self_mem_nhdsWithin, hlt] with t (ht : t ∈ Ioi (0 : ℝ)) hslope
    rw [slope_def_field, sub_zero, div_lt_iff₀ ht, zero_mul] at hslope
    linarith [hf0]
  obtain ⟨t₁, ht₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Filter.inter_mem hneg_ev (Ioo_mem_nhdsGT hδ))
  have ht₁_le : t₁ ≤ δ := by
    by_contra hlt; push Not at hlt
    exact (lt_irrefl δ) (hsub ⟨hδ, hlt⟩).2.2
  refine ⟨hd_t0, t₁ / 2, ⟨half_pos ht₁,
    (half_lt_self ht₁).trans_le (ht₁_le.trans (min_le_left _ _))⟩, fun t ht ↦ ?_⟩
  have ht' : t ∈ Ioo 0 t₁ := ⟨ht.1, ht.2.trans (half_lt_self ht₁)⟩
  have hqt : dist (t, (x₀, v₀)) q₀ < δ := by
    simpa [q₀, Prod.dist_eq, Real.dist_eq, abs_of_pos ht.1] using ⟨(hsub ht').2.2, hδ⟩
  have hf_cont_t : ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f t p.1 p.2) (x₀, v₀) := by
    have hev : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f t p.1 p.2)
        =ᶠ[𝓝 (x₀, v₀)] fun p ↦ fderiv ℝ H (t, p) e_v := by
      filter_upwards [Metric.ball_mem_nhds (x₀, v₀) hδ] with p hp
      have htp : dist (t, p) q₀ < δ := by
        dsimp only [q₀]
        rw [Prod.dist_eq]
        exact max_lt (by simpa [Real.dist_eq, abs_of_pos ht.1] using (hsub ht').2.2)
          (by simpa [Metric.mem_ball] using hp)
      exact hf_eq htp
    exact ((((hH_q hqt).fderiv_right (m := 2) (by norm_num)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).clm_apply
      continuousAt_const).congr_of_eventuallyEq hev
  exact ⟨(hsub ht').1, hf_cont_t.eventually (Iio_mem_nhds (hsub ht').1)⟩

/-- Smooth ($C^\infty$) explicit initial CDF witness `G_st(x, v)` (`rem:pos_st`) with
$\partial_v G_{st}(x, 0) = 0$, $\partial_v^3 G_{st}(0, 0) = 0$, and $\partial_x G_{st}(0, 0) > 0$.
-/
@[expose] def GSt1D (x v : ℝ) : ℝ :=
  (1 / 2 - Real.sin x / 4) * cdf (gaussianReal 0 1) (v ^ 5 - 1) +
    (1 / 2 + Real.sin x / 4) * cdf (gaussianReal 0 1) (v ^ 5 + 1)

/-- `GSt1D` is $C^\infty$, a valid CDF for every $x$, and instantiates `rem_pos_st_criterion`
with $\partial_v G_{st} \ge 0$, $\partial_v G_{st}(0, 0) = \partial_v^3 G_{st}(0, 0) = 0$, and
$\partial_x G_{st}(0, 0) > 0$. -/
theorem rem_pos_st_inviscid_witness {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hg'' : 0 < deriv (deriv g) 0) :
    ContDiff ℝ ∞ (Function.uncurry GSt1D) ∧
      (∀ x, IsCdf (GSt1D x)) ∧
      (∀ x, deriv (fun w ↦ GSt1D x w) 0 = 0) ∧
      (∀ x v, 0 ≤ deriv (fun w ↦ GSt1D x w) v) ∧
      IsLocalMin (fun p : ℝ × ℝ ↦ deriv (fun w ↦ GSt1D p.1 w) p.2) (0, 0) ∧
      deriv (deriv (fun w ↦ deriv (fun u ↦ GSt1D 0 u) w)) 0 = 0 ∧
      0 < deriv (fun y ↦ GSt1D y 0) 0 ∧
      (∀ σ : ℝ → ℝ, (1 / 2) * σ 0 ^ 2 *
          deriv (deriv (fun w ↦ deriv (fun u ↦ GSt1D 0 u) w)) 0 <
        deriv (deriv g) 0 * deriv (fun y ↦ GSt1D y 0) 0) ∧
      ∃ t₁ > 0, ∀ t ∈ Ioo 0 t₁,
        deriv (fun w ↦ invCharCDF1D g (Function.uncurry GSt1D) t 0 w) 0 < 0 := by
  have hΦ_cd : ContDiff ℝ ∞ (cdf (gaussianReal 0 1)) :=
    TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero
  have hG_cd : ContDiff ℝ ∞ (Function.uncurry GSt1D) := by
    unfold Function.uncurry GSt1D; fun_prop
  have hpow_bot : Tendsto (fun v : ℝ ↦ v ^ 5) atBot atBot :=
    Filter.tendsto_atBot_atBot.mpr fun b ↦ ⟨min b (-1), fun v hv ↦ by
      have hb : v ≤ b := hv.trans (min_le_left _ _)
      have h1 : v ≤ -1 := hv.trans (min_le_right _ _)
      have h2 : 1 ≤ v ^ 2 := by nlinarith
      have h4 : 1 ≤ (v ^ 2) ^ 2 := by nlinarith
      rw [show v ^ 5 = v * (v ^ 2) ^ 2 by ring]; nlinarith⟩
  have hcdf_x : ∀ x, IsCdf (GSt1D x) := fun x ↦ by
    have ha : 0 ≤ 1 / 2 - Real.sin x / 4 := by linarith [Real.sin_le_one x]
    have hb : 0 ≤ 1 / 2 + Real.sin x / 4 := by linarith [Real.neg_one_le_sin x]
    have hpow : Monotone (fun v : ℝ ↦ v ^ 5) := (Odd.strictMono_pow (by decide : Odd 5)).monotone
    refine ⟨fun u v huv ↦ add_le_add
        (mul_le_mul_of_nonneg_left
          (monotone_cdf _ (by linarith [show u ^ 5 ≤ v ^ 5 from hpow huv])) ha)
        (mul_le_mul_of_nonneg_left
          (monotone_cdf _ (by linarith [show u ^ 5 ≤ v ^ 5 from hpow huv])) hb),
      fun v ↦ (hG_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousWithinAt,
      by
        have hbot1 : Tendsto (fun v : ℝ ↦ (1 / 2 - Real.sin x / 4) *
            cdf (gaussianReal 0 1) (v ^ 5 - 1)) atBot (𝓝 ((1 / 2 - Real.sin x / 4) * 0)) :=
          tendsto_const_nhds.mul ((tendsto_cdf_atBot (gaussianReal 0 1)).comp
            (tendsto_atBot_add_const_right _ (-1) hpow_bot))
        have hbot2 : Tendsto (fun v : ℝ ↦ (1 / 2 + Real.sin x / 4) *
            cdf (gaussianReal 0 1) (v ^ 5 + 1)) atBot (𝓝 ((1 / 2 + Real.sin x / 4) * 0)) :=
          tendsto_const_nhds.mul ((tendsto_cdf_atBot (gaussianReal 0 1)).comp
            (tendsto_atBot_add_const_right _ 1 hpow_bot))
        have hsum := hbot1.add hbot2
        rw [show (1 / 2 - Real.sin x / 4) * 0 + (1 / 2 + Real.sin x / 4) * 0 = 0 by ring] at hsum
        exact hsum,
      by
        have htop1 : Tendsto (fun v : ℝ ↦ (1 / 2 - Real.sin x / 4) *
            cdf (gaussianReal 0 1) (v ^ 5 - 1)) atTop (𝓝 ((1 / 2 - Real.sin x / 4) * 1)) :=
          tendsto_const_nhds.mul ((tendsto_cdf_atTop (gaussianReal 0 1)).comp
            (tendsto_atTop_add_const_right _ (-1) (tendsto_pow_atTop (by decide : 5 ≠ 0))))
        have htop2 : Tendsto (fun v : ℝ ↦ (1 / 2 + Real.sin x / 4) *
            cdf (gaussianReal 0 1) (v ^ 5 + 1)) atTop (𝓝 ((1 / 2 + Real.sin x / 4) * 1)) :=
          tendsto_const_nhds.mul ((tendsto_cdf_atTop (gaussianReal 0 1)).comp
            (tendsto_atTop_add_const_right _ 1 (tendsto_pow_atTop (by decide : 5 ≠ 0))))
        have hsum := htop1.add htop2
        rw [show (1 / 2 - Real.sin x / 4) * 1 + (1 / 2 + Real.sin x / 4) * 1 = 1 by ring] at hsum
        exact hsum⟩
  let R : ℝ → ℝ → ℝ := fun x w ↦
    (1 / 2 - Real.sin x / 4) * gaussianPDFReal 0 1 (w ^ 5 - 1) +
      (1 / 2 + Real.sin x / 4) * gaussianPDFReal 0 1 (w ^ 5 + 1)
  have hdv_eq : ∀ x v, deriv (fun w ↦ GSt1D x w) v = 5 * v ^ 4 * R x v := fun x v ↦
    ((((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (v ^ 5 - 1)).comp v
      ((hasDerivAt_pow 5 v).sub_const 1)).const_mul (1 / 2 - Real.sin x / 4)).add
      (((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (v ^ 5 + 1)).comp v
        ((hasDerivAt_pow 5 v).add_const 1)).const_mul (1 / 2 + Real.sin x / 4))
      |>.congr_deriv (by dsimp [R]; ring)).deriv
  have hdv_0 : ∀ x, deriv (fun w ↦ GSt1D x w) 0 = 0 := fun x ↦ by simp [hdv_eq]
  have hdv_nn : ∀ x v, 0 ≤ deriv (fun w ↦ GSt1D x w) v := fun x v ↦ by
    rw [hdv_eq]
    have ha : 0 ≤ 1 / 2 - Real.sin x / 4 := by linarith [Real.sin_le_one x]
    have hb : 0 ≤ 1 / 2 + Real.sin x / 4 := by linarith [Real.neg_one_le_sin x]
    have h4 : 0 ≤ v ^ 4 := by positivity
    have hR : 0 ≤ R x v := add_nonneg (mul_nonneg ha (gaussianPDFReal_nonneg 0 1 _))
      (mul_nonneg hb (gaussianPDFReal_nonneg 0 1 _))
    positivity
  have hR0_cd : ContDiff ℝ 2 (R 0) := by
    have heq : R 0 = fun w ↦ (1 / 2) * gaussianPDFReal 0 1 (w ^ 5 - 1) +
        (1 / 2) * gaussianPDFReal 0 1 (w ^ 5 + 1) := by ext w; simp [R]
    rw [heq]; simp_rw [TauCeti.Probability.gaussianPDFReal_zero_one]; fun_prop
  have hd3v_0 : deriv (deriv (fun w ↦ deriv (fun u ↦ GSt1D 0 u) w)) 0 = 0 := by
    have h1 : (fun w ↦ deriv (fun u ↦ GSt1D 0 u) w) = fun w ↦ w ^ 4 * (5 * R 0 w) :=
      funext fun w ↦ by rw [hdv_eq]; ring
    have h2 : deriv (fun w ↦ w ^ 4 * (5 * R 0 w)) = fun w ↦ w ^ 3 * (4 * (5 * R 0 w) +
        w * deriv (fun z ↦ 5 * R 0 z) w) := funext fun w ↦
      (((hasDerivAt_pow 4 w).mul
        ((contDiff_const.mul hR0_cd).differentiable (by simp) w).hasDerivAt)
        |>.congr_deriv (by ring)).deriv
    have hT_diff : DifferentiableAt ℝ (fun w ↦ 4 * (5 * R 0 w) +
        w * deriv (fun z ↦ 5 * R 0 z) w) 0 :=
      (((contDiff_const.mul hR0_cd).differentiable (by simp) 0).const_mul 4).add
        (differentiableAt_id.mul
          ((contDiff_one_deriv' (contDiff_const.mul hR0_cd)).differentiable (by simp) 0))
    rw [show deriv (deriv (fun w ↦ deriv (fun u ↦ GSt1D 0 u) w)) 0 =
      deriv (deriv (fun w ↦ w ^ 4 * (5 * R 0 w))) 0 by rw [h1], h2]
    change deriv ((fun x : ℝ ↦ x ^ 3) *
      fun w ↦ 4 * (5 * R 0 w) + w * deriv (fun z ↦ 5 * R 0 z) w) 0 = 0
    rw [((hasDerivAt_pow 3 (0 : ℝ)).mul hT_diff.hasDerivAt).deriv]; simp
  have hdx_eq : ∀ y, deriv (fun z ↦ GSt1D z 0) y =
      (Real.cos y / 4) * (cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (-1)) := fun y ↦ by
    have hd := (((hasDerivAt_const y (1 / 2)).sub ((Real.hasDerivAt_sin y).div_const 4)).mul_const
      (cdf (gaussianReal 0 1) ((0 : ℝ) ^ 5 - 1))).add
      (((hasDerivAt_const y (1 / 2)).add ((Real.hasDerivAt_sin y).div_const 4)).mul_const
        (cdf (gaussianReal 0 1) ((0 : ℝ) ^ 5 + 1)))
    change deriv (((fun z : ℝ ↦ ((fun _ : ℝ ↦ (1 / 2 : ℝ)) - fun w ↦ Real.sin w / 4) z *
        cdf (gaussianReal 0 1) ((0 : ℝ) ^ 5 - 1)) +
      fun z : ℝ ↦ ((fun _ : ℝ ↦ (1 / 2 : ℝ)) + fun w ↦ Real.sin w / 4) z *
        cdf (gaussianReal 0 1) ((0 : ℝ) ^ 5 + 1))) y = _
    rw [hd.deriv]; norm_num; ring
  have hdx_0 : 0 < deriv (fun y ↦ GSt1D y 0) 0 := by
    rw [hdx_eq 0, Real.cos_zero]
    linarith [TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
      (by norm_num : (-1 : ℝ) < 1)]
  have h_pos_t : ∃ t₁ > 0, ∀ t ∈ Ioo 0 t₁,
      deriv (fun w ↦ invCharCDF1D g (Function.uncurry GSt1D) t 0 w) 0 < 0 := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (((by rw [funext hdx_eq]; fun_prop :
      Continuous fun y ↦ deriv (fun z ↦ GSt1D z 0) y).tendsto 0).eventually (Ioi_mem_nhds hdx_0))
    refine ⟨δ / (|deriv g 0| + 1), by positivity, fun t ht ↦ ?_⟩
    rw [(hasDerivAt_invCharCDF1D_vel hg (hG_cd.differentiable (by simp)) t 0 0).deriv]
    dsimp only [Function.uncurry]
    rw [hdv_0 (0 - t * deriv g 0), add_zero]
    have hmem : 0 - t * deriv g 0 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos ht.1]
      have h1 : t * |deriv g 0| ≤ (δ / (|deriv g 0| + 1)) * |deriv g 0| :=
        mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg _)
      have h2 : (δ / (|deriv g 0| + 1)) * |deriv g 0| < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    have hmul : 0 < t * deriv (deriv g) 0 * deriv (fun y ↦ GSt1D y 0) (0 - t * deriv g 0) :=
      mul_pos (mul_pos ht.1 hg'') (hball hmem)
    linarith [show -t * deriv (deriv g) 0 * deriv (fun y ↦ GSt1D y 0) (0 - t * deriv g 0) =
      -(t * deriv (deriv g) 0 * deriv (fun y ↦ GSt1D y 0) (0 - t * deriv g 0)) by ring]
  exact ⟨hG_cd, hcdf_x, hdv_0, hdv_nn, Filter.Eventually.of_forall fun p ↦ by
    change deriv (fun w ↦ GSt1D 0 w) 0 ≤ deriv (fun w ↦ GSt1D p.1 w) p.2
    rw [hdv_0 0]; exact hdv_nn p.1 p.2,
    hd3v_0, hdx_0, fun σ ↦ by rw [hd3v_0]; linarith [mul_pos hg'' hdx_0], h_pos_t⟩

private def pdSH (t : ℝ) : ℝ := 1 + 2 * (1 / 16) * t
private def pdD (t : ℝ) : ℝ := 1 + 4 * (1 / 16) * t

private def pdH (t v : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (Real.sqrt 2 * v / Real.sqrt (pdSH t)) -
    v / (Real.sqrt Real.pi * pdSH t * Real.sqrt (pdSH t)) * Real.exp (-(v ^ 2) / pdSH t)

private def pdW₀ (t v : ℝ) : ℂ :=
  ((Real.sqrt (pdD t))⁻¹ : ℝ) * Complex.exp
    ((-(1 / 16 : ℝ) * t ^ 3 * (1 + (1 / 16 : ℝ) * t) / (6 * pdD t) : ℝ) -
      Complex.I * ((t * (1 + 2 * (1 / 16) * t) / pdD t : ℝ) : ℂ) * v -
      ((2 / pdD t : ℝ) : ℂ) * v ^ 2)

private def pdQ (t v : ℝ) : ℂ :=
  ((1 + 2 * (1 / 16) * t / pdD t - (1 / 16 : ℝ) ^ 2 * t ^ 4 / (2 * pdD t ^ 2) : ℝ) : ℂ) +
    (-Complex.I * ((2 * (1 / 16) * t ^ 2 / pdD t ^ 2 : ℝ) : ℂ)) * v +
    ((2 / pdD t ^ 2 : ℝ) : ℂ) * v ^ 2

private def pdF (t x v : ℝ) : ℝ :=
  pdH t v + (1 / 10 : ℝ) * Complex.im (Complex.exp (Complex.I * x) * (pdQ t v * pdW₀ t v))

private lemma pdSH_pos {t : ℝ} (ht : -4 < t) : 0 < pdSH t := by unfold pdSH; linarith
private lemma pdD_pos {t : ℝ} (ht : -4 < t) : 0 < pdD t := by unfold pdD; linarith

private lemma pdH_v_deriv {t : ℝ} (ht : -4 < t) (v : ℝ) :
    HasDerivAt (pdH t)
      (((Real.sqrt Real.pi * Real.sqrt (pdSH t))⁻¹ -
        (Real.sqrt Real.pi * pdSH t * Real.sqrt (pdSH t))⁻¹ +
        2 * v ^ 2 / (Real.sqrt Real.pi * pdSH t ^ 2 * Real.sqrt (pdSH t))) *
        Real.exp (-(v ^ 2) / pdSH t)) v := by
  set s := pdSH t; have hs : 0 < s := pdSH_pos ht
  have h1 := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
    (Real.sqrt 2 * v / Real.sqrt s)).comp v
    (((hasDerivAt_id v).const_mul (Real.sqrt 2)).div_const (Real.sqrt s))
  rw [TauCeti.Probability.gaussianPDFReal_zero_one] at h1
  have h2 := ((hasDerivAt_id v).div_const (Real.sqrt Real.pi * s * Real.sqrt s)).mul
    (((hasDerivAt_pow 2 v).neg.div_const s).exp)
  have harg : -((Real.sqrt 2 * v / Real.sqrt s) ^ 2 / 2) = -(v ^ 2) / s := by
    field_simp [hs.ne']; rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt hs.le]; ring
  refine (h1.sub h2).congr_deriv ?_
  dsimp only [Pi.neg_apply, id_eq]; rw [harg, Real.sqrt_mul zero_le_two]
  field_simp [hs.ne']; ring

private lemma pdH_pde {t : ℝ} (ht : -4 < t) (v : ℝ) :
    HasDerivAt (fun τ ↦ pdH τ v) ((1 / 32 : ℝ) * deriv (deriv (fun w ↦ pdH t w)) v) t ∧
      DifferentiableAt ℝ (deriv (fun w ↦ pdH t w)) v := by
  set s := pdSH t; have hs : 0 < s := pdSH_pos ht; have hsqs : Real.sqrt s ^ 2 = s :=
    Real.sq_sqrt hs.le
  have hdSH : HasDerivAt pdSH (1 / 8) t := by
    unfold pdSH; exact (((hasDerivAt_id t).const_mul _).const_add 1).congr_deriv (by norm_num)
  have hsqrt := ((Real.hasDerivAt_sqrt hs.ne').comp t hdSH).congr_deriv (by ring :
    1 / (2 * Real.sqrt s) * (1 / 8) = 1 / (16 * Real.sqrt s))
  have harg_d := ((hasDerivAt_const t (Real.sqrt 2 * v)).div hsqrt
    (Real.sqrt_pos.mpr hs).ne').congr_deriv
    (show (0 * Real.sqrt s - Real.sqrt 2 * v * (1 / (16 * Real.sqrt s))) / Real.sqrt s ^ 2 =
        -(Real.sqrt 2 * v) / (16 * s * Real.sqrt s) by
      rw [hsqs]; field_simp [hs.ne']; ring)
  have h1 := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
    (Real.sqrt 2 * v / Real.sqrt s)).comp t harg_d
  rw [TauCeti.Probability.gaussianPDFReal_zero_one] at h1
  have hden := ((hdSH.const_mul (Real.sqrt Real.pi)).mul hsqrt).congr_deriv
    (show Real.sqrt Real.pi * (1 / 8) * Real.sqrt s +
          Real.sqrt Real.pi * s * (1 / (16 * Real.sqrt s)) =
        3 / 16 * Real.sqrt Real.pi * Real.sqrt s by
      field_simp [hs.ne']; rw [hsqs]; ring)
  have hexp := (((hasDerivAt_const t (-(v ^ 2))).div hdSH hs.ne').exp).congr_deriv
    (show Real.exp (-(v ^ 2) / s) * ((0 * s - -(v ^ 2) * (1 / 8)) / s ^ 2) =
        v ^ 2 / (8 * s ^ 2) * Real.exp (-(v ^ 2) / s) by ring)
  have harg : -((Real.sqrt 2 * v / Real.sqrt s) ^ 2 / 2) = -(v ^ 2) / s := by
    field_simp [hs.ne']; rw [Real.sq_sqrt zero_le_two, hsqs]; ring
  have hdt := (h1.sub (((hasDerivAt_const t v).div hden (by
      dsimp only [Pi.mul_apply, Function.comp_def]; positivity)).mul hexp)).congr_deriv
    (show (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((Real.sqrt 2 * v / Real.sqrt s) ^ 2 / 2)) *
          (-(Real.sqrt 2 * v) / (16 * s * Real.sqrt s)) -
        ((0 * (Real.sqrt Real.pi * s * Real.sqrt s) -
            v * (3 / 16 * Real.sqrt Real.pi * Real.sqrt s)) /
            (Real.sqrt Real.pi * s * Real.sqrt s) ^ 2 * Real.exp (-(v ^ 2) / s) +
          v / (Real.sqrt Real.pi * s * Real.sqrt s) *
            (v ^ 2 / (8 * s ^ 2) * Real.exp (-(v ^ 2) / s))) =
        (-v / (16 * Real.sqrt Real.pi * s * Real.sqrt s) +
          3 * v / (16 * Real.sqrt Real.pi * s ^ 2 * Real.sqrt s) -
          v ^ 3 / (8 * Real.sqrt Real.pi * s ^ 3 * Real.sqrt s)) * Real.exp (-(v ^ 2) / s) by
      rw [harg, Real.sqrt_mul zero_le_two]; field_simp [hs.ne']; ring)
  have hne_s : pdSH t ≠ 0 := hs.ne'
  have hv_fun : deriv (fun w ↦ pdH t w) = _ := funext fun w ↦ (pdH_v_deriv ht w).deriv
  have hdvv : HasDerivAt (deriv (fun w ↦ pdH t w))
      ((-2 * v / (Real.sqrt Real.pi * s * Real.sqrt s) +
        6 * v / (Real.sqrt Real.pi * s ^ 2 * Real.sqrt s) -
        4 * v ^ 3 / (Real.sqrt Real.pi * s ^ 3 * Real.sqrt s)) * Real.exp (-(v ^ 2) / s)) v := by
    rw [hv_fun]
    exact (((hasDerivAt_const v ((Real.sqrt Real.pi * Real.sqrt (pdSH t))⁻¹ -
          (Real.sqrt Real.pi * pdSH t * Real.sqrt (pdSH t))⁻¹)).add
        (((hasDerivAt_pow 2 v).const_mul 2).div_const
          (Real.sqrt Real.pi * pdSH t ^ 2 * Real.sqrt (pdSH t)))).mul
      (((hasDerivAt_pow 2 v).neg.div_const (pdSH t)).exp)).congr_deriv (by
        dsimp only [Pi.neg_apply, Pi.add_apply, s]; field_simp [hne_s]; ring)
  refine ⟨?_, hdvv.differentiableAt⟩
  rw [hdvv.deriv]
  exact hdt.congr_deriv (by field_simp [hs.ne']; ring)

private lemma pdW_pde {t : ℝ} (ht : -4 < t) (v : ℝ) :
    let W : ℝ → ℝ → ℂ := fun τ w ↦ pdQ τ w * pdW₀ τ w
    ∃ Wt Wvv : ℂ, HasDerivAt (fun τ ↦ W τ v) Wt t ∧
      (∀ w, DifferentiableAt ℝ (fun u ↦ W t u) w) ∧
      HasDerivAt (fun w ↦ deriv (fun u ↦ W t u) w) Wvv v ∧
      Wt + Complex.I * (v : ℂ) * W t v = ((1 / 32 : ℝ) : ℂ) * Wvv := by
  intro W; set d := pdD t; have hd : 0 < d := pdD_pos ht
  have hne : pdD t ≠ 0 := hd.ne'
  set dc : ℂ := (d : ℂ); have hdc : dc ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  set aC : ℂ := ((-(1 / 16 : ℝ) * t ^ 3 * (1 + (1 / 16 : ℝ) * t) / (6 * d) : ℝ) : ℂ)
  set bC : ℂ := ((t * (1 + 2 * (1 / 16) * t) / d : ℝ) : ℂ); set cC : ℂ := ((2 / d : ℝ) : ℂ)
  set q0C : ℂ := ((1 + 2 * (1 / 16) * t / d - (1 / 16 : ℝ) ^ 2 * t ^ 4 / (2 * d ^ 2) : ℝ) : ℂ)
  set q1C : ℂ := -Complex.I * ((2 * (1 / 16) * t ^ 2 / d ^ 2 : ℝ) : ℂ)
  set q2C : ℂ := ((2 / d ^ 2 : ℝ) : ℂ)
  have hdD : HasDerivAt pdD (1 / 4) t := by
    unfold pdD; exact (((hasDerivAt_id t).const_mul _).const_add 1).congr_deriv (by norm_num)
  have hsqD := (((Real.hasDerivAt_sqrt hd.ne').comp t hdD).inv
    (Real.sqrt_pos.mpr hd).ne').congr_deriv
    (show -(1 / (2 * Real.sqrt (pdD t)) * (1 / 4)) / Real.sqrt (pdD t) ^ 2 =
        -(1 / (8 * d)) * (Real.sqrt d)⁻¹ by
      dsimp only [d]; rw [Real.sq_sqrt hd.le]; field_simp [hne]; ring)
  have hA : HasDerivAt (fun τ ↦ -(1 / 16 : ℝ) * τ ^ 3 * (1 + (1 / 16 : ℝ) * τ) / (6 * pdD τ))
      (-(t ^ 2 * (1 + t / 8) ^ 2 / (32 * d ^ 2))) t :=
    ((((hasDerivAt_pow 3 t).const_mul (-(1 / 16 : ℝ))).mul
      (((hasDerivAt_id t).const_mul (1 / 16 : ℝ)).const_add 1)).div (hdD.const_mul 6)
      (by positivity)).congr_deriv (by
        dsimp only [Pi.mul_apply, id_eq, d, pdD]; field_simp [hne]; ring)
  have hb : HasDerivAt (fun τ ↦ τ * (1 + 2 * (1 / 16 : ℝ) * τ) / pdD τ)
      ((1 + t / 4 + t ^ 2 / 32) / d ^ 2) t :=
    (((hasDerivAt_id t).mul
      (((hasDerivAt_id t).const_mul (2 * (1 / 16 : ℝ))).const_add 1)).div hdD hd.ne').congr_deriv
      (by dsimp only [Pi.mul_apply, id_eq, d, pdD]; field_simp [hne]; ring)
  have hc : HasDerivAt (fun τ ↦ (2 : ℝ) / pdD τ) (-(1 / 2) / d ^ 2) t :=
    ((hasDerivAt_const t 2).div hdD hd.ne').congr_deriv (by dsimp only [d]; ring)
  have hE_t : HasDerivAt
      (fun τ ↦ ((-(1 / 16 : ℝ) * τ ^ 3 * (1 + (1 / 16 : ℝ) * τ) / (6 * pdD τ) : ℝ) : ℂ) -
        Complex.I * ((τ * (1 + 2 * (1 / 16) * τ) / pdD τ : ℝ) : ℂ) * v -
        ((2 / pdD τ : ℝ) : ℂ) * v ^ 2)
      (((-(t ^ 2 * (1 + t / 8) ^ 2 / (32 * d ^ 2)) : ℝ) : ℂ) -
        Complex.I * (((1 + t / 4 + t ^ 2 / 32) / d ^ 2 : ℝ) : ℂ) * v -
        ((-(1 / 2) / d ^ 2 : ℝ) : ℂ) * v ^ 2) t :=
    ((hA.ofReal_comp.sub ((hb.ofReal_comp.const_mul Complex.I).mul_const (v : ℂ))).sub
      (hc.ofReal_comp.mul_const ((v : ℂ) ^ 2)))
  have hW0_t : HasDerivAt (fun τ ↦ pdW₀ τ v)
      ((-(1 / (8 * dc)) + ((-(t ^ 2 * (1 + t / 8) ^ 2 / (32 * d ^ 2)) : ℝ) : ℂ) -
        Complex.I * (((1 + t / 4 + t ^ 2 / 32) / d ^ 2 : ℝ) : ℂ) * v -
        ((-(1 / 2) / d ^ 2 : ℝ) : ℂ) * v ^ 2) * pdW₀ t v) t :=
    (hsqD.ofReal_comp.mul hE_t.cexp).congr_deriv (by
      dsimp only [Function.comp_def, Pi.inv_apply, dc, d]; unfold pdW₀; push_cast; ring)
  have hq0 : HasDerivAt (fun τ ↦ 1 + 2 * (1 / 16 : ℝ) * τ / pdD τ -
        (1 / 16 : ℝ) ^ 2 * τ ^ 4 / (2 * pdD τ ^ 2))
      (1 / (8 * d ^ 2) - t ^ 3 * (1 + t / 8) / (128 * d ^ 3)) t :=
    (((((hasDerivAt_id t).const_mul (2 * (1 / 16 : ℝ))).div hdD hd.ne').const_add 1).sub
      (((hasDerivAt_pow 4 t).const_mul ((1 / 16 : ℝ) ^ 2)).div
        ((hdD.pow 2).const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hd.ne')))).congr_deriv
      (by dsimp only [Pi.pow_apply, id_eq, d]; field_simp [hne]; dsimp only [pdD]; ring)
  have hq1 : HasDerivAt (fun τ ↦ 2 * (1 / 16 : ℝ) * τ ^ 2 / pdD τ ^ 2) (t / (4 * d ^ 3)) t :=
    (((hasDerivAt_pow 2 t).const_mul (2 * (1 / 16 : ℝ))).div (hdD.pow 2)
      (pow_ne_zero 2 hd.ne')).congr_deriv
      (by dsimp only [Pi.pow_apply, d]; field_simp [hne]; dsimp only [pdD]; ring)
  have hq2 : HasDerivAt (fun τ ↦ (2 : ℝ) / pdD τ ^ 2) (-(1 : ℝ) / d ^ 3) t :=
    ((hasDerivAt_const t 2).div (hdD.pow 2) (pow_ne_zero 2 hd.ne')).congr_deriv
      (by dsimp only [Pi.pow_apply, d]; field_simp [hne]; ring)
  have hQ_t := (hq0.ofReal_comp.add
    ((hq1.ofReal_comp.const_mul (-Complex.I)).mul_const (v : ℂ))).add
    (hq2.ofReal_comp.mul_const ((v : ℂ) ^ 2))
  have hW0_v : ∀ w : ℝ, HasDerivAt (fun u ↦ pdW₀ t u)
      ((-Complex.I * bC - 2 * cC * w) * pdW₀ t w) w := fun w ↦ by
    have hE := ((hasDerivAt_const w aC).sub ((hasDerivAt_const w (Complex.I * bC)).mul
      (hasDerivAt_id w).ofReal_comp)).sub ((hasDerivAt_const w cC).mul
      ((hasDerivAt_id w).ofReal_comp.pow 2))
    refine ((hasDerivAt_const w (((Real.sqrt d)⁻¹ : ℝ) : ℂ)).mul hE.cexp).congr_deriv ?_
    change 0 * _ + ((Real.sqrt d)⁻¹ : ℝ) * (Complex.exp _ * _) = _
    unfold pdW₀; dsimp only [aC, bC, cC, d]; simp; ring
  have hQ_v : ∀ w : ℝ, HasDerivAt (fun u ↦ pdQ t u) (q1C + 2 * q2C * w) w := fun w ↦
    (((hasDerivAt_const w q0C).add ((hasDerivAt_const w q1C).mul
      (hasDerivAt_id w).ofReal_comp)).add ((hasDerivAt_const w q2C).mul
      ((hasDerivAt_id w).ofReal_comp.pow 2))).congr_deriv (by
        change 0 + (0 * _ + q1C * _) + (0 * _ + q2C * _) = _; simp; ring)
  have hWv : ∀ w : ℝ, HasDerivAt (fun u ↦ W t u)
      (((q1C + 2 * q2C * w) + pdQ t w * (-Complex.I * bC - 2 * cC * w)) * pdW₀ t w) w :=
    fun w ↦ ((hQ_v w).mul (hW0_v w)).congr_deriv (by ring)
  have hW_fun : deriv (fun u ↦ W t u) = _ := funext fun w ↦ (hWv w).deriv
  have hP1 : HasDerivAt
      (fun w : ℝ ↦ (q1C + 2 * q2C * w) + pdQ t w * (-Complex.I * bC - 2 * cC * w))
      (2 * q2C + (q1C + 2 * q2C * v) * (-Complex.I * bC - 2 * cC * v) +
        pdQ t v * (-2 * cC)) v :=
    (((hasDerivAt_const v q1C).add ((hasDerivAt_const v (2 * q2C)).mul
      (hasDerivAt_id v).ofReal_comp)).add ((hQ_v v).mul ((hasDerivAt_const v (-Complex.I * bC)).sub
        ((hasDerivAt_const v (2 * cC)).mul (hasDerivAt_id v).ofReal_comp)))).congr_deriv (by
          simp; ring)
  have hWvv : HasDerivAt (fun w ↦ deriv (fun u ↦ W t u) w)
      ((2 * q2C + (q1C + 2 * q2C * v) * (-Complex.I * bC - 2 * cC * v) +
          pdQ t v * (-2 * cC)) * pdW₀ t v +
        ((q1C + 2 * q2C * v) + pdQ t v * (-Complex.I * bC - 2 * cC * v)) *
          ((-Complex.I * bC - 2 * cC * v) * pdW₀ t v)) v := by
    rw [hW_fun]; exact hP1.mul (hW0_v v)
  refine ⟨_, _, hQ_t.mul hW0_t, fun w ↦ (hWv w).differentiableAt, hWvv, ?_⟩
  rw [← sub_eq_zero, show W t v = pdQ t v * pdW₀ t v from rfl]
  dsimp only [Pi.add_apply]
  unfold pdQ
  dsimp only [bC, cC, q1C, q2C, dc, d]
  have hdc' : (pdD t : ℂ) ≠ 0 := hdc
  push_cast
  field_simp [hdc']
  dsimp only [pdD]
  push_cast
  ring_nf
  simp only [Complex.I_sq, show Complex.I ^ 3 = -Complex.I from by
    rw [pow_succ, Complex.I_sq]; ring]
  ring

private lemma pdF_contDiffOn :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ pdF q.1 q.2.1 q.2.2) (Ioi (-4) ×ˢ univ) := by
  let S : Set (ℝ × ℝ × ℝ) := Ioi (-4) ×ˢ univ
  have ofR : ∀ {f : ℝ × ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ f S →
      ContDiffOn ℝ ∞ (fun q ↦ (f q : ℂ)) S := fun hf ↦ Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have hq1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ q.1) S := (by fun_prop : ContDiff ℝ ∞ _).contDiffOn
  have hqx : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ q.2.1) S :=
    (by fun_prop : ContDiff ℝ ∞ _).contDiffOn
  have hqv : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ q.2.2) S :=
    (by fun_prop : ContDiff ℝ ∞ _).contDiffOn
  have hsH_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ pdSH q.1) S := by
    unfold pdSH; exact contDiffOn_const.add (contDiffOn_const.mul hq1)
  have hD_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ pdD q.1) S := by
    unfold pdD; exact contDiffOn_const.add (contDiffOn_const.mul hq1)
  have hsH_ne : ∀ q ∈ S, pdSH q.1 ≠ 0 := fun q hq ↦ (pdSH_pos hq.1).ne'
  have hD_ne : ∀ q ∈ S, pdD q.1 ≠ 0 := fun q hq ↦ (pdD_pos hq.1).ne'
  have hsH := hsH_cd.sqrt hsH_ne
  have hD := hD_cd.sqrt hD_ne
  have hH1 := (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero).comp_contDiffOn
    (((contDiffOn_const (c := Real.sqrt 2)).mul hqv).div hsH
      fun q hq ↦ (Real.sqrt_pos.mpr (pdSH_pos hq.1)).ne')
  have hH2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦
      q.2.2 / (Real.sqrt Real.pi * pdSH q.1 * Real.sqrt (pdSH q.1)) *
        Real.exp (-(q.2.2 ^ 2) / pdSH q.1)) S :=
    (hqv.div ((contDiffOn_const.mul hsH_cd).mul hsH) fun q hq ↦ by
        have := pdSH_pos hq.1; positivity).mul
      (((hqv.pow 2).neg.div hsH_cd hsH_ne).exp)
  have hA : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦
      -(1 / 16 : ℝ) * q.1 ^ 3 * (1 + (1 / 16 : ℝ) * q.1) / (6 * pdD q.1)) S :=
    (((contDiffOn_const.mul (hq1.pow 3)).mul
      (contDiffOn_const.add (contDiffOn_const.mul hq1))).div
      (contDiffOn_const.mul hD_cd) fun q hq ↦ mul_ne_zero (by norm_num) (hD_ne q hq))
  have hb : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦
      q.1 * (1 + 2 * (1 / 16 : ℝ) * q.1) / pdD q.1) S :=
    ((hq1.mul (contDiffOn_const.add (contDiffOn_const.mul hq1))).div hD_cd hD_ne)
  have hc : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ (2 : ℝ) / pdD q.1) S :=
    contDiffOn_const.div hD_cd hD_ne
  have hW0 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ pdW₀ q.1 q.2.2) S :=
    (ofR (hD.inv fun q hq ↦ (Real.sqrt_pos.mpr (pdD_pos hq.1)).ne')).mul
      (((ofR hA).sub (((contDiffOn_const (c := Complex.I)).mul (ofR hb)).mul (ofR hqv))).sub
        ((ofR hc).mul ((ofR hqv).pow 2))).cexp
  have hq0 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦
      1 + 2 * (1 / 16 : ℝ) * q.1 / pdD q.1 -
        (1 / 16 : ℝ) ^ 2 * q.1 ^ 4 / (2 * pdD q.1 ^ 2)) S :=
    (contDiffOn_const.add ((contDiffOn_const.mul hq1).div hD_cd hD_ne)).sub
      ((contDiffOn_const.mul (hq1.pow 4)).div (contDiffOn_const.mul (hD_cd.pow 2))
        fun q hq ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hD_ne q hq)))
  have hq1_c : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦
      2 * (1 / 16 : ℝ) * q.1 ^ 2 / pdD q.1 ^ 2) S :=
    (contDiffOn_const.mul (hq1.pow 2)).div (hD_cd.pow 2) fun q hq ↦ pow_ne_zero 2 (hD_ne q hq)
  have hq2_c : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ (2 : ℝ) / pdD q.1 ^ 2) S :=
    contDiffOn_const.div (hD_cd.pow 2) fun q hq ↦ pow_ne_zero 2 (hD_ne q hq)
  have hQ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ pdQ q.1 q.2.2) S :=
    ((ofR hq0).add (((contDiffOn_const (c := -Complex.I)).mul (ofR hq1_c)).mul (ofR hqv))).add
      ((ofR hq2_c).mul ((ofR hqv).pow 2))
  exact (hH1.sub hH2).add ((contDiffOn_const (c := (1 / 10 : ℝ))).mul
    (Complex.imCLM.contDiff.comp_contDiffOn
      ((((contDiffOn_const (c := Complex.I)).mul (ofR hqx)).cexp).mul (hQ.mul hW0))))

private lemma pdF_pde {t : ℝ} (ht : -4 < t) (x v : ℝ) :
    deriv (fun s ↦ pdF s x v) t + deriv (fun y ↦ pdF t y v) x * deriv burgersFlux v =
      (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 2 * deriv (deriv (fun w ↦ pdF t x w)) v := by
  obtain ⟨Wt, Wvv, hWt, hWdiff, hWvv, hWpde⟩ := pdW_pde ht v
  let e : ℂ := Complex.exp (Complex.I * x)
  have hGt : HasDerivAt (fun s ↦ Complex.im (e * (pdQ s v * pdW₀ s v)))
      (Complex.im (e * Wt)) t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hWt.const_mul e)
  have hGx_c : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * ↑y) * (pdQ t v * pdW₀ t v))
      (Complex.I * e * (pdQ t v * pdW₀ t v)) x :=
    ((((hasDerivAt_id x).ofReal_comp.const_mul Complex.I).cexp.mul_const
      (pdQ t v * pdW₀ t v)).congr_deriv (by
        dsimp only [id_eq, e]; simp only [Complex.ofReal_one, mul_one]; ring))
  have hGx : HasDerivAt
      (fun y : ℝ ↦ Complex.im (Complex.exp (Complex.I * ↑y) * (pdQ t v * pdW₀ t v)))
      (Complex.im (Complex.I * e * (pdQ t v * pdW₀ t v))) x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hGx_c
  have hGv : ∀ w, HasDerivAt (fun u ↦ Complex.im (e * (pdQ t u * pdW₀ t u)))
      (Complex.im (e * deriv (fun u ↦ pdQ t u * pdW₀ t u) w)) w := fun w ↦
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt w ((hWdiff w).hasDerivAt.const_mul e)
  have hGvv := Complex.imCLM.hasFDerivAt.comp_hasDerivAt v (hWvv.const_mul e)
  change HasDerivAt (fun w ↦ Complex.im (e * deriv (fun u ↦ pdQ t u * pdW₀ t u) w))
    (Complex.im (e * Wvv)) v at hGvv
  rw [show (fun w ↦ Complex.im (e * deriv (fun u ↦ pdQ t u * pdW₀ t u) w)) =
      fun w ↦ deriv (fun u ↦ Complex.im (e * (pdQ t u * pdW₀ t u))) w from
    funext fun w ↦ (hGv w).deriv.symm] at hGvv
  obtain ⟨hHt, hHvv⟩ := pdH_pde ht v
  have hFt : HasDerivAt (fun s ↦ pdF s x v)
      (1 / 32 * deriv (deriv fun w ↦ pdH t w) v + (1 / 10 : ℝ) * Complex.im (e * Wt)) t :=
    hHt.add (hGt.const_mul (1 / 10 : ℝ))
  have hFx : HasDerivAt (fun y ↦ pdF t y v)
      (0 + (1 / 10 : ℝ) * Complex.im (Complex.I * e * (pdQ t v * pdW₀ t v))) x :=
    (hasDerivAt_const x (pdH t v)).add (hGx.const_mul (1 / 10 : ℝ))
  have hFv_fun : deriv (fun w ↦ pdF t x w) = fun w ↦ deriv (fun u ↦ pdH t u) w +
      (1 / 10 : ℝ) * deriv (fun u ↦ Complex.im (e * (pdQ t u * pdW₀ t u))) w := funext fun w ↦
    ((pdH_v_deriv ht w).differentiableAt.hasDerivAt.add
      ((hGv w).differentiableAt.hasDerivAt.const_mul (1 / 10 : ℝ))).deriv
  have hFvv : HasDerivAt (deriv (fun w ↦ pdF t x w))
      (deriv (deriv (fun w ↦ pdH t w)) v + (1 / 10 : ℝ) * Complex.im (e * Wvv)) v := by
    rw [hFv_fun]; exact hHvv.hasDerivAt.add (hGvv.const_mul (1 / 10 : ℝ))
  rw [hFt.deriv, hFx.deriv, hFvv.deriv, deriv_burgersFlux]
  have him : Complex.im (e * Wt) + Complex.im (Complex.I * e * (pdQ t v * pdW₀ t v)) * v -
      (1 / 32 : ℝ) * Complex.im (e * Wvv) = 0 := by
    have hlin : Complex.im (e * Wt) + Complex.im (Complex.I * e * (pdQ t v * pdW₀ t v)) * v -
        (1 / 32 : ℝ) * Complex.im (e * Wvv) = Complex.im (e * (Wt + Complex.I * (v : ℂ) *
          (pdQ t v * pdW₀ t v) - ((1 / 32 : ℝ) : ℂ) * Wvv)) := by
      have h1 : e * (Wt + Complex.I * (v : ℂ) * (pdQ t v * pdW₀ t v) - ((1 / 32 : ℝ) : ℂ) * Wvv) =
          e * Wt + (v : ℂ) * (Complex.I * e * (pdQ t v * pdW₀ t v)) -
            ((1 / 32 : ℝ) : ℂ) * (e * Wvv) := by ring
      rw [h1, Complex.sub_im, Complex.add_im, Complex.mul_im (v : ℂ),
        Complex.mul_im ((1 / 32 : ℝ) : ℂ)]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
    rw [hlin, hWpde, sub_self, mul_zero, Complex.zero_im]
  linarith

private lemma pdF_zero_props :
    (∀ x v, deriv (fun w ↦ pdF 0 x w) v = v ^ 2 * Real.exp (-(v ^ 2)) *
        (2 / Real.sqrt Real.pi - (4 / 5) * Real.sin x * v * Real.exp (-(v ^ 2)))) ∧
      (∀ x v, 0 ≤ deriv (fun w ↦ pdF 0 x w) v) ∧ (∀ x, IsCdf (pdF 0 x)) ∧
      deriv (deriv (fun w ↦ deriv (fun u ↦ pdF 0 0 u) w)) 0 = 4 / Real.sqrt Real.pi ∧
      deriv (fun y ↦ pdF 0 y 0) 0 = 1 / 10 := by
  have h0_eq : ∀ x v, pdF 0 x v =
      pdH 0 v + (1 / 10 : ℝ) * Real.sin x * ((1 + 2 * v ^ 2) * Real.exp (-(2 * v ^ 2))) := by
    intro x v
    have hD0 : pdD 0 = 1 := by unfold pdD; norm_num
    have hW0 : pdW₀ 0 v = ((Real.exp (-(2 * v ^ 2)) : ℝ) : ℂ) := by
      unfold pdW₀; rw [hD0]
      have harg : (((-(1 / 16 : ℝ) * (0 : ℝ) ^ 3 * (1 + (1 / 16 : ℝ) * 0) / (6 * 1) : ℝ) : ℂ) -
            Complex.I * (((0 : ℝ) * (1 + 2 * (1 / 16 : ℝ) * 0) / 1 : ℝ) : ℂ) * v -
            ((2 / 1 : ℝ) : ℂ) * v ^ 2) = ((-(2 * v ^ 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, Complex.ofReal_exp]; norm_num
    have hQ0 : pdQ 0 v = ((1 + 2 * v ^ 2 : ℝ) : ℂ) := by
      unfold pdQ; rw [hD0]; push_cast; ring
    unfold pdF; rw [hW0, hQ0]
    simp only [Complex.mul_im, Complex.exp_im, Complex.exp_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, Real.exp_zero, one_mul,
      add_zero, sub_zero, zero_add]
    ring
  have hdv : ∀ x v, HasDerivAt (pdF 0 x) (v ^ 2 * Real.exp (-(v ^ 2)) *
      (2 / Real.sqrt Real.pi - (4 / 5) * Real.sin x * v * Real.exp (-(v ^ 2)))) v := fun x v ↦ by
    rw [funext (h0_eq x)]
    have hH0 := (pdH_v_deriv (by norm_num : (-4 : ℝ) < 0) v).congr_deriv (by
      unfold pdSH; norm_num :
      _ = 2 * v ^ 2 / Real.sqrt Real.pi * Real.exp (-(v ^ 2)))
    have hG0 := ((((hasDerivAt_pow 2 v).const_mul 2).const_add 1).mul
      (((hasDerivAt_pow 2 v).const_mul 2).neg.exp)).congr_deriv (by
        dsimp only [Pi.neg_apply]; ring :
        _ = (-8 * v ^ 3) * Real.exp (-(2 * v ^ 2)))
    refine (hH0.add (hG0.const_mul ((1 / 10 : ℝ) * Real.sin x))).congr_deriv ?_
    rw [show -(2 * v ^ 2) = -(v ^ 2) + -(v ^ 2) by ring, Real.exp_add]; ring
  have hnn : ∀ x v, 0 ≤ deriv (fun w ↦ pdF 0 x w) v := fun x v ↦ by
    rw [(hdv x v).deriv]
    have hbd : |v * Real.exp (-(v ^ 2))| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      have h1 : 2 * |v| ≤ v ^ 2 + 1 := by rw [← sq_abs]; nlinarith [sq_nonneg (|v| - 1)]
      linarith [Real.add_one_le_exp (v ^ 2)]
    have hsin : |(4 / 5 : ℝ) * Real.sin x * (v * Real.exp (-(v ^ 2)))| ≤ 2 / 5 := by
      calc _ = (4 / 5 : ℝ) * |Real.sin x| * |v * Real.exp (-(v ^ 2))| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
        _ ≤ (4 / 5) * 1 * (1 / 2) := by gcongr; exact Real.abs_sin_le_one x
        _ = 2 / 5 := by norm_num
    have hpi : Real.sqrt Real.pi ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by linarith [Real.pi_le_four]⟩
    have hge : (2 / 5 : ℝ) ≤ 2 / Real.sqrt Real.pi := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]; nlinarith
    have hfac : 0 ≤ 2 / Real.sqrt Real.pi - (4 / 5) * Real.sin x * v * Real.exp (-(v ^ 2)) := by
      linarith [(abs_le.mp hsin).2]
    positivity
  have hcdf : ∀ x, IsCdf (pdF 0 x) := fun x ↦ by
    have hsq_top : Tendsto (fun v : ℝ ↦ v ^ 2) atTop atTop := tendsto_pow_atTop (by decide : 2 ≠ 0)
    have hsq_bot : Tendsto (fun v : ℝ ↦ v ^ 2) atBot atTop :=
      Filter.tendsto_atBot_atTop.mpr fun b ↦ ⟨-Real.sqrt (max b 0), fun v hv ↦ by
        have : Real.sqrt (max b 0) ≤ -v := by linarith
        nlinarith [Real.sq_sqrt (le_max_right b 0), le_max_left b 0,
          Real.sqrt_nonneg (max b 0)]⟩
    have hu1 : Tendsto (fun u : ℝ ↦ (u + 1) * Real.exp (-u)) atTop (𝓝 0) := by
      simpa [add_mul] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
        Real.tendsto_exp_neg_atTop_nhds_zero
    have hvexp : ∀ {l : Filter ℝ}, Tendsto (fun v : ℝ ↦ v ^ 2) l atTop →
        Tendsto (fun v : ℝ ↦ v * Real.exp (-(v ^ 2))) l (𝓝 0) := fun hl ↦
      squeeze_zero_norm (fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right
          (by dsimp only; rw [← sq_abs v]; nlinarith [sq_nonneg (|v| - 1 / 2)])
          (Real.exp_pos _).le)
        (hu1.comp hl)
    have h2exp : ∀ {l : Filter ℝ}, Tendsto (fun v : ℝ ↦ v ^ 2) l atTop →
        Tendsto (fun v : ℝ ↦ (1 + 2 * v ^ 2) * Real.exp (-(2 * v ^ 2))) l (𝓝 0) := fun hl ↦ by
      have h2x : Tendsto (fun v : ℝ ↦ 2 * v ^ 2) _ atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) hl
      exact (hu1.comp h2x).congr fun v ↦ by dsimp only [Function.comp_def]; ring_nf
    refine ⟨(deriv_nonneg_iff_mono fun w ↦ (hdv x w).differentiableAt).mp (hnn x),
      fun v ↦ (hdv x v).continuousAt.continuousWithinAt, ?_, ?_⟩
    · have hΦ := (tendsto_cdf_atBot (gaussianReal 0 1)).comp
        (Filter.Tendsto.const_mul_atBot (Real.sqrt_pos.mpr zero_lt_two) tendsto_id)
      have hsub := ((hΦ.sub ((hvexp hsq_bot).div_const (Real.sqrt Real.pi))).add
        ((h2exp hsq_bot).const_mul ((1 / 10 : ℝ) * Real.sin x)))
      have heq : pdF 0 x = fun v ↦ cdf (gaussianReal 0 1) (Real.sqrt 2 * v) -
          v * Real.exp (-(v ^ 2)) / Real.sqrt Real.pi +
          1 / 10 * Real.sin x * ((1 + 2 * v ^ 2) * Real.exp (-(2 * v ^ 2))) := funext fun v ↦ by
        rw [h0_eq x v]; unfold pdH pdSH; norm_num; ring
      rw [heq]; simpa using hsub
    · have hΦ := (tendsto_cdf_atTop (gaussianReal 0 1)).comp
        (Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr zero_lt_two) tendsto_id)
      have hsub := ((hΦ.sub ((hvexp hsq_top).div_const (Real.sqrt Real.pi))).add
        ((h2exp hsq_top).const_mul ((1 / 10 : ℝ) * Real.sin x)))
      have heq : pdF 0 x = fun v ↦ cdf (gaussianReal 0 1) (Real.sqrt 2 * v) -
          v * Real.exp (-(v ^ 2)) / Real.sqrt Real.pi +
          1 / 10 * Real.sin x * ((1 + 2 * v ^ 2) * Real.exp (-(2 * v ^ 2))) := funext fun v ↦ by
        rw [h0_eq x v]; unfold pdH pdSH; norm_num; ring
      rw [heq]; simpa using hsub
  have hd3 : deriv (deriv (fun w ↦ deriv (fun u ↦ pdF 0 0 u) w)) 0 = 4 / Real.sqrt Real.pi := by
    have h1 : deriv (fun u ↦ pdF 0 0 u) = fun w ↦ w ^ 2 * (2 / Real.sqrt Real.pi *
        Real.exp (-(w ^ 2))) := funext fun w ↦ by rw [(hdv 0 w).deriv]; simp; ring
    have h2 : deriv (fun w ↦ w ^ 2 * (2 / Real.sqrt Real.pi * Real.exp (-(w ^ 2)))) = fun w ↦
        w * (2 * (2 / Real.sqrt Real.pi * Real.exp (-(w ^ 2))) -
          4 / Real.sqrt Real.pi * w ^ 2 * Real.exp (-(w ^ 2))) := funext fun w ↦
      (((hasDerivAt_pow 2 w).mul (((hasDerivAt_pow 2 w).neg.exp).const_mul
        (2 / Real.sqrt Real.pi))).congr_deriv (by
          dsimp only [Pi.neg_apply]; ring)).deriv
    rw [h1, h2]
    exact (((hasDerivAt_id 0).mul ((by fun_prop :
      DifferentiableAt ℝ (fun w ↦ 2 * (2 / Real.sqrt Real.pi * Real.exp (-(w ^ 2))) -
        4 / Real.sqrt Real.pi * w ^ 2 * Real.exp (-(w ^ 2))) 0).hasDerivAt)).congr_deriv (by
          simp; ring)).deriv
  have hdx0 : deriv (fun y ↦ pdF 0 y 0) 0 = 1 / 10 := by
    rw [funext fun y ↦ h0_eq y 0]
    exact (((hasDerivAt_const 0 (pdH 0 0)).add
      (((Real.hasDerivAt_sin 0).const_mul (1 / 10)).mul_const
        ((1 + 2 * (0 : ℝ) ^ 2) * Real.exp (-(2 * (0 : ℝ) ^ 2))))).congr_deriv (by simp)).deriv
  exact ⟨fun x v ↦ (hdv x v).deriv, hnn, hcdf, hd3, hdx0⟩

/-- **Positive-diffusivity witness (, Remark 3.4)**: for 1D Burgers flux
$g(v) = v^2 / 2$ and constant noise $\sigma = 1 / 4 > 0$ ($\kappa = 1 / 16$), the explicit
global $C^\infty$ solution $F(t, x, v)$ on $[0, T] \times \mathbb{R}^2$ satisfies
`IsCdf (F 0 x)` for all $x$, solves $\partial_t F + v \partial_x F = \frac{1}{2} \sigma^2
\partial_v^2 F$ globally, and satisfies `rem_pos_st_criterion` at $(0, 0)$ so $f = \partial_v F$
immediately turns negative near $(0, 0)$ for small $t > 0$. -/
theorem rem_pos_st_pos_diffusivity_witness {T : ℝ} (hT : 0 < T) :
    let κ : ℝ := 1 / 16
    let sH : ℝ → ℝ := fun t ↦ 1 + 2 * κ * t
    let H : ℝ → ℝ → ℝ := fun t v ↦
      cdf (gaussianReal 0 1) (Real.sqrt 2 * v / Real.sqrt (sH t)) -
        v / (Real.sqrt Real.pi * sH t * Real.sqrt (sH t)) * Real.exp (-(v ^ 2) / sH t)
    let D : ℝ → ℝ := fun t ↦ 1 + 4 * κ * t
    let W₀ : ℝ → ℝ → ℂ := fun t v ↦
      ((Real.sqrt (D t))⁻¹ : ℝ) * Complex.exp
        ((-κ * t ^ 3 * (1 + κ * t) / (6 * D t) : ℝ) -
          Complex.I * ((t * (1 + 2 * κ * t) / D t : ℝ) : ℂ) * v -
          ((2 / D t : ℝ) : ℂ) * v ^ 2)
    let Q : ℝ → ℝ → ℂ := fun t v ↦
      ((1 + 2 * κ * t / D t - κ ^ 2 * t ^ 4 / (2 * D t ^ 2) : ℝ) : ℂ) +
        (-Complex.I * ((2 * κ * t ^ 2 / D t ^ 2 : ℝ) : ℂ)) * v +
        ((2 / D t ^ 2 : ℝ) : ℂ) * v ^ 2
    let W : ℝ → ℝ → ℂ := fun t v ↦ Q t v * W₀ t v
    let F : ℝ → ℝ → ℝ → ℝ := fun t x v ↦
      H t v + (1 / 10 : ℝ) * Complex.im (Complex.exp (Complex.I * x) * W t v)
    let f : ℝ → ℝ → ℝ → ℝ := fun t x v ↦ deriv (fun w ↦ F t x w) v
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) (Ioi (-4) ×ˢ univ) ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) (0, (0, 0)) ∧
      (∀ x, IsCdf (F 0 x)) ∧
      (∀ t ∈ Ioo 0 T, ∀ x v,
        deriv (fun s ↦ F s x v) t + deriv (fun y ↦ F t y v) x * deriv burgersFlux v =
          (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 2 * deriv (deriv (fun w ↦ F t x w)) v) ∧
      f 0 0 0 = 0 ∧
      IsLocalMin (fun p : ℝ × ℝ ↦ f 0 p.1 p.2) (0, 0) ∧
      deriv (fun s ↦ f s 0 0) 0 < 0 ∧
      ∃ t₁ ∈ Ioo 0 T, ∀ t ∈ Ioo 0 t₁,
        f t 0 0 < 0 ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), f t p.1 p.2 < 0 := by
  intro κ sH H D W₀ Q W F f
  have hF_eq : F = pdF := rfl
  have hf_eq : f = fun t x v ↦ deriv (fun w ↦ pdF t x w) v := rfl
  rw [hF_eq, hf_eq]
  obtain ⟨hdv, hnn, hcdf, hd3, hdx0⟩ := pdF_zero_props
  have hF_cd3 : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ pdF q.1 q.2.1 q.2.2) (0, (0, 0)) :=
    (pdF_contDiffOn.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      ⟨by norm_num, mem_univ _⟩)).of_le (by norm_num)
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
  let embed : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  let g₁ : ℝ → EuclideanSpace ℝ (Fin 1) := fun v ↦ embed (burgersFlux v)
  let F₁ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun t x v ↦ pdF t (proj0 x) v
  have hg_cd : ContDiff ℝ 2 burgersFlux := by rw [funext burgersFlux_apply]; fun_prop
  have hg₁ : ContDiff ℝ 2 g₁ := embed.contDiff.comp hg_cd
  have hg₁' : ∀ v, deriv g₁ v = embed (deriv burgersFlux v) := fun v ↦
    (embed.hasFDerivAt.comp_hasDerivAt v
      ((hg_cd.differentiable (by simp) v).hasDerivAt)).deriv
  have hg₁'' : deriv (deriv g₁) 0 = embed 1 := by
    rw [funext hg₁', funext deriv_burgersFlux]
    exact (embed.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).deriv
  have hF₁_cd : ContDiffAt ℝ 3 (fun q : ℝ × (EuclideanSpace ℝ (Fin 1) × ℝ) ↦ F₁ q.1 q.2.1 q.2.2)
      (0, (0, 0)) := by
    let map : (ℝ × (EuclideanSpace ℝ (Fin 1) × ℝ)) →L[ℝ] ℝ × (ℝ × ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).prodMap (proj0.prodMap (ContinuousLinearMap.id ℝ ℝ))
    exact hF_cd3.comp (0, ((0 : EuclideanSpace ℝ (Fin 1)), (0 : ℝ))) map.contDiff.contDiffAt
  have hpdF_y : ∀ t x v : ℝ, HasDerivAt (fun y ↦ pdF t y v)
      ((1 / 10 : ℝ) * Complex.im (Complex.I * Complex.exp (Complex.I * x) * (pdQ t v * pdW₀ t v)))
      x := fun t x v ↦ by
    have hGx_c : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * ↑y) * (pdQ t v * pdW₀ t v))
        (Complex.I * Complex.exp (Complex.I * ↑x) * (pdQ t v * pdW₀ t v)) x :=
      ((((hasDerivAt_id x).ofReal_comp.const_mul Complex.I).cexp.mul_const
        (pdQ t v * pdW₀ t v)).congr_deriv (by
          dsimp only [id_eq]; simp only [Complex.ofReal_one, mul_one]; ring))
    have hGx : HasDerivAt
        (fun y : ℝ ↦ Complex.im (Complex.exp (Complex.I * ↑y) * (pdQ t v * pdW₀ t v)))
        (Complex.im (Complex.I * Complex.exp (Complex.I * ↑x) * (pdQ t v * pdW₀ t v))) x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hGx_c
    exact ((hasDerivAt_const x (pdH t v)).add (hGx.const_mul (1 / 10 : ℝ))).congr_deriv
      (zero_add _)
  have hF₁_pde : ∀ t ∈ Ioo 0 T, ∀ (x : EuclideanSpace ℝ (Fin 1)) (v : ℝ),
      deriv (fun s ↦ F₁ s x v) t + fderiv ℝ (fun y ↦ F₁ t y v) x (deriv g₁ v) =
        (1 / 2) * (1 / 4 : ℝ) ^ 2 * deriv (deriv (fun w ↦ F₁ t x w)) v := fun t ht x v ↦ by
    have hp := pdF_pde (by linarith [ht.1] : -4 < t) (proj0 x) v
    have hfd : fderiv ℝ (fun y ↦ F₁ t y v) x (deriv g₁ v) =
        deriv (fun y ↦ pdF t y v) (proj0 x) * deriv burgersFlux v := by
      have hc := ((hpdF_y t (proj0 x) v).comp_hasFDerivAt x proj0.hasFDerivAt).fderiv
      rw [show (fun y ↦ F₁ t y v) = (fun y ↦ pdF t y v) ∘ proj0 from rfl, hc,
        ← (hpdF_y t (proj0 x) v).deriv]
      simp [hg₁', embed, proj0]
    rwa [hfd]
  have hineq : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 2 *
      deriv (deriv (fun w ↦ deriv (fun u ↦ F₁ 0 0 u) w)) 0 <
      fderiv ℝ (fun y ↦ F₁ 0 y 0) 0 (deriv (deriv g₁) 0) := by
    have hfd : fderiv ℝ (fun y ↦ F₁ 0 y 0) 0 (deriv (deriv g₁) 0) = 1 / 10 := by
      have hc := ((hpdF_y 0 0 0).comp_hasFDerivAt 0 proj0.hasFDerivAt).fderiv
      rw [show (fun y ↦ F₁ 0 y 0) = (fun y ↦ pdF 0 y 0) ∘ proj0 from rfl, hc,
        ← (hpdF_y 0 0 0).deriv, hg₁'', hdx0]
      simp [embed, proj0]
    rw [show (fun u ↦ F₁ 0 0 u) = fun u ↦ pdF 0 0 u from by ext u; simp [F₁], hd3, hfd]
    have h8pi : (10 : ℝ) < 8 * Real.sqrt Real.pi := by
      rw [← sq_lt_sq₀ (by norm_num) (by positivity), mul_pow, Real.sq_sqrt Real.pi_pos.le]
      linarith [Real.two_le_pi]
    rw [show (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 2 * (4 / Real.sqrt Real.pi) =
      (8 * Real.sqrt Real.pi)⁻¹ by ring, show (1 / 10 : ℝ) = (10 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) h8pi
  obtain ⟨hdt_neg, t₁, ht₁, hneg⟩ := rem_pos_st_criterion hT (hg₁.contDiffAt) hF₁_cd hF₁_pde
    (by simp [F₁, hdv 0 0])
    (Filter.Eventually.of_forall fun p ↦ by
      change deriv (fun w ↦ pdF 0 0 w) 0 ≤ deriv (fun w ↦ pdF 0 (proj0 p.1) w) p.2
      rw [hdv 0 0]; simpa using hnn (proj0 p.1) p.2) hineq
  refine ⟨pdF_contDiffOn, hF_cd3, hcdf, fun t ht x v ↦ pdF_pde (by linarith [ht.1]) x v,
    by dsimp only; rw [hdv 0 0]; simp, Filter.Eventually.of_forall fun p ↦ by
      change deriv (fun w ↦ pdF 0 0 w) 0 ≤ deriv (fun w ↦ pdF 0 p.1 w) p.2
      rw [hdv 0 0]; simpa using hnn p.1 p.2,
    by simpa [F₁, proj0] using hdt_neg, t₁, ht₁, fun t ht ↦ ?_⟩
  obtain ⟨h0, hev⟩ := hneg t ht
  refine ⟨by simpa [F₁, proj0] using h0, ?_⟩
  have htend : Tendsto (fun p : ℝ × ℝ ↦ (embed p.1, p.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) :=
    (embed.continuous.prodMap continuous_id).tendsto (0, 0) |>.trans (by simp)
  filter_upwards [htend.eventually hev] with p hp
  simpa [F₁, proj0, embed] using hp

end StochasticFokkerPlanckBreakdown

end Papers.arxiv_2509_05039

end
