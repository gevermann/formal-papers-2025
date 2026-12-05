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

public import Papers.arxiv_2509_05039.StochasticPositivityBreakdown

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Time-Dependent Drift Realizability Analysis

Formalization of the purely time-dependent drift $m = m(t)$ realizability identity, exact
characteristic solution, strictly convex flux counterexample ( (iii)),
and spatial monotonicity characterization (Remark at `lines 432–434`, Section 3) of Qian Huang
and Christian Rohde, *Numerical approximations to statistical conservation laws for scalar
hyperbolic equations* (`arXiv:2509.05039`, `SPP_scalar.tex`).

## Main declarations

* `Papers.arxiv_2509_05039.charVel1D`, `Papers.arxiv_2509_05039.charPos1D`,
  `Papers.arxiv_2509_05039.timeDriftSol`: exact 1D backward velocity and spatial
  characteristics and characteristic solution
  for purely time-dependent drift $m = m(t)$.
* `Papers.arxiv_2509_05039.isScalarCDFTransportOn_timeDriftSol`,
  `Papers.arxiv_2509_05039.eq_timeDriftSol_of_isScalarCDFTransportOn`: existence and uniqueness
  of classical transport PDE solutions `IsScalarCDFTransportOn` for $m = m(t)$.
* `Papers.arxiv_2509_05039.hasDerivAt_timeDrift_vel`: exact velocity derivative identity
   for `timeDriftSol`.
* `Papers.arxiv_2509_05039.prop_special_iii_counterexample`: breakdown of CDF preservation
  for any strictly convex $C^2$ flux $g$ ($g'' > 0$) and purely time-dependent drift $m = m(t)$
  with initial datum `GSt1D` ( (iii)).
* `Papers.arxiv_2509_05039.remark_timeDrift_iff`: spatial monotonicity characterization for
  velocity monotonicity preservation when $m = m(t)$ and $g'' > 0$ (`lines 432–434`).

## Source correspondence

* `SPP_scalar.tex`, Section 3 (,
   (iii) and lines 417–435).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_05039

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology

/-! ### 0. Shared Calculus Helpers -/

private lemma contDiff_one_deriv'' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ContDiff ℝ 2 g) : ContDiff ℝ 1 (deriv g) :=
  (contDiff_succ_iff_deriv.mp (by simpa only [one_add_one_eq_two] using
    (hg : ContDiff ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) g))).2.2

private lemma deriv_nonneg_iff_mono' {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    (∀ v, 0 ≤ deriv f v) ↔ Monotone f :=
  ⟨monotone_of_deriv_nonneg hf, fun hm v ↦ ge_of_tendsto ((hf v).hasDerivAt.tendsto_slope
    |>.mono_left (nhdsWithin_mono v fun _ (h : _ ∈ Ioi v) ↦ h.ne')) (by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ∈ Ioi v)
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hm hw.le)) (sub_pos.mpr hw).le)⟩

private lemma fderiv_prod_fst_one' {G : ℝ × ℝ → ℝ} {x v : ℝ} (hG : DifferentiableAt ℝ G (x, v)) :
    fderiv ℝ G (x, v) (1, 0) = deriv (fun y ↦ G (y, v)) x := by
  simpa [Function.comp_def] using ((hG.hasFDerivAt.comp_hasDerivAt x
    (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x v))).deriv).symm

private lemma fderiv_prod_snd_one' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X × ℝ → ℝ} {x : X} {v : ℝ} (hG : DifferentiableAt ℝ G (x, v)) :
    fderiv ℝ G (x, v) (0, 1) = deriv (fun w ↦ G (x, w)) v := by
  simpa [Function.comp_def] using ((hG.hasFDerivAt.comp_hasDerivAt v
    (HasDerivAt.prodMk (hasDerivAt_const v x) (hasDerivAt_id v))).deriv).symm

private lemma fderiv3_dt' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℝ → X → ℝ → ℝ} {t : ℝ} {x : X} {v : ℝ}
    (hF : DifferentiableAt ℝ (fun q : ℝ × (X × ℝ) ↦ F q.1 q.2.1 q.2.2) (t, (x, v))) :
    fderiv ℝ (fun q : ℝ × (X × ℝ) ↦ F q.1 q.2.1 q.2.2) (t, (x, v)) (1, (0, 0)) =
      deriv (fun u ↦ F u x v) t :=
  (hF.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t (x, v)))).deriv.symm

private lemma fderiv3_dx' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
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

/-! ### 1. Purely Time-Dependent Drift Realizability (`prop:special` (iii)) -/

section TimeDriftRealizability

/-- Exact backward velocity characteristic $V(\tau; t, v) = v - \int_\tau^t m(s)\,ds$ for
purely time-dependent drift $m = m(t)$ (`eq:charc_de`). -/
@[expose] def charVel1D (m : ℝ → ℝ) (t v τ : ℝ) : ℝ :=
  v - ∫ s in τ..t, m s

lemma charVel1D_def (m : ℝ → ℝ) (t v : ℝ) :
    charVel1D m t v = fun τ ↦ v - ∫ s in τ..t, m s := rfl

@[grind =]
lemma charVel1D_apply (m : ℝ → ℝ) (t v τ : ℝ) :
    charVel1D m t v τ = v - ∫ s in τ..t, m s := rfl

/-- Exact backward spatial characteristic $X(\tau; t, x, v) = x - \int_\tau^t g'(V(s))\,ds$ for
purely time-dependent drift $m = m(t)$ (`eq:charc_de`). -/
@[expose] def charPos1D (g : ℝ → ℝ) (m : ℝ → ℝ) (t x v τ : ℝ) : ℝ :=
  x - ∫ s in τ..t, deriv g (charVel1D m t v s)

lemma charPos1D_def (g : ℝ → ℝ) (m : ℝ → ℝ) (t x v : ℝ) :
    charPos1D g m t x v = fun τ ↦ x - ∫ s in τ..t, deriv g (charVel1D m t v s) := rfl

@[grind =]
lemma charPos1D_apply (g : ℝ → ℝ) (m : ℝ → ℝ) (t x v τ : ℝ) :
    charPos1D g m t x v τ = x - ∫ s in τ..t, deriv g (charVel1D m t v s) := rfl

/-- Exact characteristic solution $F(t, x, v) = G(X(0; t, x, v), V(0; t, v))$ (`eq:F_char_sol`)
when $m = m(t)$. -/
@[expose] def timeDriftSol (g : ℝ → ℝ) (m : ℝ → ℝ) (G : ℝ × ℝ → ℝ) (t x v : ℝ) : ℝ :=
  G (charPos1D g m t x v 0, charVel1D m t v 0)

lemma timeDriftSol_def (g : ℝ → ℝ) (m : ℝ → ℝ) (G : ℝ × ℝ → ℝ) (t x : ℝ) :
    timeDriftSol g m G t x = fun v ↦ G (charPos1D g m t x v 0, charVel1D m t v 0) := rfl

@[grind =]
lemma timeDriftSol_apply (g : ℝ → ℝ) (m : ℝ → ℝ) (G : ℝ × ℝ → ℝ) (t x v : ℝ) :
    timeDriftSol g m G t x v = G (charPos1D g m t x v 0, charVel1D m t v 0) := rfl

/-- `timeDriftSol g m G` solves `IsScalarCDFTransportOn g (fun τ _ ↦ m τ) G T`. -/
theorem isScalarCDFTransportOn_timeDriftSol {g : ℝ → ℝ} {m : ℝ → ℝ} {G : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hm : Continuous m) (hG : Differentiable ℝ G) (T : ℝ) :
    IsScalarCDFTransportOn g (fun τ _ ↦ m τ) G T (timeDriftSol g m G) := by
  have hg'_cd : ContDiff ℝ 1 (deriv g) := contDiff_one_deriv'' hg
  have hg''_c : Continuous (deriv (deriv g)) := hg'_cd.continuous_deriv le_rfl
  let M_int : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, m s
  have hM_d : ∀ t, HasDerivAt M_int (m t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hm.intervalIntegrable _ _)
      (hm.stronglyMeasurableAtFilter _ _) hm.continuousAt
  have hM_c : Continuous M_int := continuous_iff_continuousAt.mpr fun s ↦ (hM_d s).continuousAt
  have hV_eq : ∀ t v τ, charVel1D m t v τ = v - M_int t + M_int τ := fun t v τ ↦ by
    dsimp [charVel1D, M_int]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hm.intervalIntegrable 0 τ) (hm.intervalIntegrable τ t)]
    ring
  let Φ : ℝ → ℝ → ℝ := fun t w ↦ ∫ s in (0 : ℝ)..t, deriv g (w + M_int s)
  have hX_eq : ∀ t x v, charPos1D g m t x v 0 = x - Φ t (v - M_int t) := fun t x v ↦ by
    dsimp [charPos1D, Φ]; congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ congrArg (deriv g) (hV_eq t v s)
  have hψ_c : Continuous (fun q : ℝ × ℝ ↦ deriv g (q.2 + M_int q.1)) :=
    hg'_cd.continuous.comp (continuous_snd.add (hM_c.comp continuous_fst))
  have hΦ_d : ∀ t w, HasFDerivAt (Function.uncurry Φ)
      ((deriv g (w + M_int t)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∫ s in (0 : ℝ)..t, deriv (deriv g) (w + M_int s)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (t, w) := fun t w ↦ by
    obtain ⟨_, _, hmax⟩ := (isCompact_Icc (a := min (0 : ℝ) t) (b := max (0 : ℝ) t)).prod
      (isCompact_Icc (a := w - 1) (b := w + 1)) |>.exists_isMaxOn
      ⟨(t, w), ⟨min_le_right 0 t, le_max_right 0 t⟩, ⟨by linarith, by linarith⟩⟩
      (hg''_c.comp (continuous_snd.add (hM_c.comp continuous_fst))).norm.continuousOn
    have hd2 : HasDerivAt (fun z ↦ Φ t z) (∫ s in (0 : ℝ)..t, deriv (deriv g) (w + M_int s)) w :=
      (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Ioo_mem_nhds (by linarith : w - 1 < w) (by linarith : w < w + 1))
        (Eventually.of_forall fun z ↦
          (hψ_c.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
        ((hψ_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
        (hg''_c.comp (continuous_const.add hM_c)).aestronglyMeasurable
        (Eventually.of_forall fun s hs z hz ↦
          hmax (a := (s, z)) ⟨uIoc_subset_uIcc hs, ⟨hz.1.le, hz.2.le⟩⟩)
        intervalIntegrable_const
        (Eventually.of_forall fun s _ z _ ↦ by
          simpa [Function.comp_def] using
            ((hg'_cd.differentiable (by simp) _).hasDerivAt).comp z
              ((hasDerivAt_id z).add_const (M_int s)))).2
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]; refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.mem_nhds_iff.mp
      ((Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd2.hasFDerivAt)
        (half_pos hc)))
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp
      (hψ_c.continuousAt (x := (t, w))) (c / 2) (half_pos hc)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (lt_min hδ₁ hδ₂)] with ⟨h, k⟩ hhk
    rw [Metric.mem_ball, dist_zero_right] at hhk
    have hh : |h| ≤ ‖(h, k)‖ := by simp [Real.norm_eq_abs]
    have hk : |k| ≤ ‖(h, k)‖ := by simp [Real.norm_eq_abs]
    have h1 : ‖Φ t (w + k) - Φ t w - (ContinuousLinearMap.toSpanSingleton ℝ
        (∫ s in (0 : ℝ)..t, deriv (deriv g) (w + M_int s))) k‖ ≤ c / 2 * ‖k‖ :=
      hb₁ (show k ∈ Metric.ball (0 : ℝ) δ₁ by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith [lt_min_iff.mp hhk])
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm k] at h1
    have hψ_w : ∀ z, Continuous fun s ↦ deriv g (z + M_int s) := fun z ↦
      hg'_cd.continuous.comp (continuous_const.add hM_c)
    have hsplit : Φ (t + h) (w + k) - Φ t w =
        (Φ t (w + k) - Φ t w) + ∫ s in t..(t + h), deriv g (w + k + M_int s) := by
      dsimp only [Φ]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hψ_w (w + k)).intervalIntegrable 0 t)
        ((hψ_w (w + k)).intervalIntegrable t (t + h))]
      ring
    have h2 : ‖∫ s in t..(t + h), (deriv g (w + k + M_int s) - deriv g (w + M_int t))‖ ≤
        (c / 2) * |h| := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c / 2)
        fun s hs ↦ ?_).trans (by simp [mul_comm])
      have hs_abs : |s - t| ≤ |h| := by
        rcases le_total t (t + h) with hh0 | hh0
        · rw [uIoc_of_le hh0] at hs
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le), abs_of_nonneg (by linarith)]
          linarith [hs.2]
        · rw [uIoc_of_ge hh0] at hs
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (by linarith)]
          linarith [hs.1]
      have hdist : dist (s, w + k) (t, w) < δ₂ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        dsimp only
        rw [add_sub_cancel_left]
        exact max_lt (by linarith [lt_min_iff.mp hhk]) (by linarith [lt_min_iff.mp hhk])
      have hb2_s := (hb₂ hdist).le
      rw [Real.dist_eq] at hb2_s
      dsimp only at hb2_s
      rw [Real.norm_eq_abs]
      exact hb2_s
    have hsub_eq : ∫ s in t..(t + h), (deriv g (w + k + M_int s) - deriv g (w + M_int t)) =
        (∫ s in t..(t + h), deriv g (w + k + M_int s)) - deriv g (w + M_int t) * h := by
      rw [intervalIntegral.integral_sub (f := fun s ↦ deriv g (w + k + M_int s))
        ((hψ_w (w + k)).intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm]
    have htri : |Φ t (w + k) - Φ t w + (∫ s in t..(t + h), deriv g (w + k + M_int s)) -
        (deriv g (w + M_int t) * h + (∫ s in (0 : ℝ)..t, deriv (deriv g) (w + M_int s)) * k)| ≤
        |Φ t (w + k) - Φ t w - (∫ s in (0 : ℝ)..t, deriv (deriv g) (w + M_int s)) * k| +
        ‖∫ s in t..(t + h), (deriv g (w + k + M_int s) - deriv g (w + M_int t))‖ := by
      rw [hsub_eq, Real.norm_eq_abs]
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        abs_add_le (Φ t (w + k) - Φ t w - (∫ s in (0 : ℝ)..t, deriv (deriv g) (w + M_int s)) * k)
          ((∫ s in t..(t + h), deriv g (w + k + M_int s)) - deriv g (w + M_int t) * h)
    simp only [Prod.mk_add_mk, Function.uncurry_apply_pair, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Real.norm_eq_abs]
    rw [hsplit]
    linarith [htri, h1, h2, mul_le_mul_of_nonneg_left hh (half_pos hc).le,
      mul_le_mul_of_nonneg_left hk (half_pos hc).le]
  have hF_diff : Differentiable ℝ
      (fun r : ℝ × (ℝ × ℝ) ↦ timeDriftSol g m G r.1 r.2.1 r.2.2) := fun ⟨t, x, v⟩ ↦ by
    have hM_diff : Differentiable ℝ M_int := fun s ↦ (hM_d s).differentiableAt
    have harg1 : DifferentiableAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ r.2.2 - M_int r.1) (t, (x, v)) :=
      (differentiable_snd.comp differentiable_snd (t, (x, v))).sub
        (hM_diff.comp differentiable_fst (t, (x, v)))
    exact ((hG _).comp (t, (x, v)) (DifferentiableAt.prodMk
      ((differentiable_fst.comp differentiable_snd (t, (x, v))).sub
        ((hΦ_d t (v - M_int t)).differentiableAt.comp (t, (x, v))
          ((differentiable_fst (𝕜 := ℝ) (t, (x, v))).prodMk harg1))) harg1)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by
        dsimp only; rw [timeDriftSol_apply, hX_eq, charVel1D_apply]; rfl)
  refine ⟨fun x v ↦ by simp [timeDriftSol_apply, charPos1D_apply, charVel1D_apply],
    hF_diff.continuous.continuousOn, fun t _ x v ↦ ⟨hF_diff _, ?_⟩⟩
  let u₀ := v - M_int t; let p₀ := (x - Φ t u₀, u₀)
  have hd_u_t : HasDerivAt (fun r ↦ v - M_int r) (-m t) t :=
    ((hasDerivAt_const t v).sub (hM_d t)).congr_deriv (by ring)
  have hd_Φ_t : HasDerivAt (fun r ↦ Φ r (v - M_int r))
      (deriv g v + (∫ s in (0 : ℝ)..t, deriv (deriv g) (u₀ + M_int s)) * (-m t)) t := by
    refine ((hΦ_d t u₀).comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_id t) hd_u_t)).congr_deriv ?_
    simp [u₀, smul_eq_mul]
  have hd_F_t : HasDerivAt (fun r ↦ G (x - Φ r (v - M_int r), v - M_int r))
      (fderiv ℝ G p₀ (-deriv g v + (∫ s in (0 : ℝ)..t, deriv (deriv g) (u₀ + M_int s)) * m t,
        -m t)) t := by
    have hc := (hG p₀).hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk ((hasDerivAt_const t x).sub hd_Φ_t) hd_u_t)
    exact hc.congr_deriv (congrArg (fderiv ℝ G p₀) (by ext <;> simp [u₀]; ring))
  have hd_F_x : HasDerivAt (fun y ↦ G (y - Φ t u₀, u₀)) (fderiv ℝ G p₀ (1, 0)) x := by
    have hc := (hG p₀).hasFDerivAt.comp_hasDerivAt x
      (HasDerivAt.prodMk ((hasDerivAt_id x).sub_const (Φ t u₀)) (hasDerivAt_const x u₀))
    exact hc.congr_deriv (congrArg (fderiv ℝ G p₀) (by ext <;> simp))
  have hd_F_v : HasDerivAt (fun w ↦ G (x - Φ t (w - M_int t), w - M_int t))
      (fderiv ℝ G p₀ (-(∫ s in (0 : ℝ)..t, deriv (deriv g) (u₀ + M_int s)), 1)) v := by
    have hd_Φ_v : HasDerivAt (fun w ↦ Φ t (w - M_int t))
        (∫ s in (0 : ℝ)..t, deriv (deriv g) (u₀ + M_int s)) v := by
      refine ((hΦ_d t u₀).comp_hasDerivAt v (HasDerivAt.prodMk (hasDerivAt_const v t)
        ((hasDerivAt_id v).sub_const (M_int t)))).congr_deriv ?_
      simp [u₀, smul_eq_mul]
    have hc := (hG p₀).hasFDerivAt.comp_hasDerivAt v
      (HasDerivAt.prodMk ((hasDerivAt_const v x).sub hd_Φ_v)
        ((hasDerivAt_id v).sub_const (M_int t)))
    exact hc.congr_deriv (congrArg (fderiv ℝ G p₀) (by ext <;> simp))
  have hvec : (-deriv g v + (∫ s in (0 : ℝ)..t, deriv (deriv g) (u₀ + M_int s)) * m t, -m t) +
      deriv g v • ((1 : ℝ), (0 : ℝ)) +
      m t • (-(∫ s in (0 : ℝ)..t, deriv (deriv g) (u₀ + M_int s)), (1 : ℝ)) = 0 := by
    ext <;> simp; ring
  rw [show (fun r ↦ timeDriftSol g m G r x v) =
      fun r ↦ G (x - Φ r (v - M_int r), v - M_int r) from
      funext fun r ↦ by rw [timeDriftSol_apply, hX_eq, charVel1D_apply],
    show (fun y ↦ timeDriftSol g m G t y v) = fun y ↦ G (y - Φ t u₀, u₀) from
      funext fun y ↦ by rw [timeDriftSol_apply, hX_eq, charVel1D_apply],
    show (fun w ↦ timeDriftSol g m G t x w) =
      fun w ↦ G (x - Φ t (w - M_int t), w - M_int t) from
      funext fun w ↦ by rw [timeDriftSol_apply, hX_eq, charVel1D_apply],
    hd_F_t.deriv, hd_F_x.deriv, hd_F_v.deriv,
    show (fun τ _ ↦ m τ) t (x, v) = m t from rfl,
    show deriv g v * fderiv ℝ G p₀ (1, 0) = fderiv ℝ G p₀ (deriv g v • ((1 : ℝ), (0 : ℝ))) from
      by rw [map_smul, smul_eq_mul],
    show m t * fderiv ℝ G p₀ (-(∫ s in (0 : ℝ)..t, deriv (deriv g) (u₀ + M_int s)), 1) =
      fderiv ℝ G p₀ (m t • (-(∫ s in (0 : ℝ)..t, deriv (deriv g) (u₀ + M_int s)), (1 : ℝ))) from
      by rw [map_smul, smul_eq_mul],
    ← map_add, ← map_add, hvec, map_zero]

/-- Uniqueness for 1D solutions with purely time-dependent drift $m = m(t)$. -/
theorem eq_timeDriftSol_of_isScalarCDFTransportOn {g : ℝ → ℝ} {m : ℝ → ℝ} {G : ℝ × ℝ → ℝ}
    {T : ℝ} {F : ℝ → ℝ → ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hm : Continuous m)
    (hF : IsScalarCDFTransportOn g (fun τ _ ↦ m τ) G T F)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x v : ℝ) :
    F t x v = timeDriftSol g m G t x v := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [hF.1 x v, timeDriftSol_apply, charPos1D_apply, charVel1D_apply]
  have hg'_c : Continuous (deriv g) := (contDiff_one_deriv'' hg).continuous
  let V : ℝ → ℝ := charVel1D m t v
  have hV_d : ∀ τ, HasDerivAt V (m τ) τ := fun τ ↦
    ((hasDerivAt_const τ v).sub (intervalIntegral.integral_hasDerivAt_left
      (hm.intervalIntegrable _ _) (hm.stronglyMeasurableAtFilter _ _)
      hm.continuousAt)).congr_deriv (by ring)
  have hV_c : Continuous V := continuous_iff_continuousAt.mpr fun τ ↦ (hV_d τ).continuousAt
  let X : ℝ → ℝ := charPos1D g m t x v
  have hX_d : ∀ τ, HasDerivAt X (deriv g (V τ)) τ := fun τ ↦
    ((hasDerivAt_const τ x).sub (intervalIntegral.integral_hasDerivAt_left
      ((hg'_c.comp hV_c).intervalIntegrable _ _)
      ((hg'_c.comp hV_c).stronglyMeasurableAtFilter _ _)
      ((hg'_c.comp hV_c).continuousAt))).congr_deriv (by simp [Function.comp_apply])
  have hX_c : Continuous X := continuous_iff_continuousAt.mpr fun τ ↦ (hX_d τ).continuousAt
  let φ : ℝ → ℝ := fun τ ↦ F τ (X τ) (V τ)
  have hφ_cont : ContinuousOn φ (Icc 0 t) :=
    hF.2.1.comp (by fun_prop : Continuous fun τ : ℝ ↦ (τ, (X τ, V τ))).continuousOn
      fun τ hτ ↦ ⟨⟨hτ.1, hτ.2.trans ht.2⟩, mem_univ _⟩
  have hφ_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt φ 0 τ := fun τ hτ ↦ by
    obtain ⟨hdiff, hpde⟩ := hF.2.2 τ ⟨hτ.1, hτ.2.trans_le ht.2⟩ (X τ) (V τ)
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt τ
      (HasDerivAt.prodMk (hasDerivAt_id τ) (HasDerivAt.prodMk (hX_d τ) (hV_d τ)))
    have hdx_1 : fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.1 q.2.2) (τ, (X τ, V τ)) (0, (1, 0)) =
        deriv (fun y ↦ F τ y (V τ)) (X τ) := by
      simpa using fderiv3_dx' hdiff (1 : ℝ)
    have hdv : fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.1 q.2.2) (τ, (X τ, V τ)) (0, (0, 1)) =
        deriv (fun w ↦ F τ (X τ) w) (V τ) := by
      simpa [Function.comp_def] using (hdiff.hasFDerivAt.comp_hasDerivAt (V τ)
        (HasDerivAt.prodMk (hasDerivAt_const (V τ) τ)
          (HasDerivAt.prodMk (hasDerivAt_const (V τ) (X τ)) (hasDerivAt_id (V τ))))).deriv.symm
    have hvec : ((1 : ℝ), (deriv g (V τ), m τ)) =
        ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) + deriv g (V τ) • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) +
          m τ • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by ext <;> simp
    refine hcomp.congr_deriv ?_
    rw [hvec, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      fderiv3_dt' hdiff, hdx_1, hdv]; exact hpde
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) ht_pos hφ_cont hφ_deriv
  have hzero : (φ t - φ 0) / (t - 0) = 0 := hslope.symm
  rw [div_eq_zero_iff] at hzero
  have heq : φ t = φ 0 := by linarith [hzero.resolve_right (sub_ne_zero.mpr ht_pos.ne')]
  dsimp only [φ] at heq
  rw [show X t = x by simp [X, charPos1D_apply], show V t = v by simp [V, charVel1D_apply],
    hF.1 (X 0) (V 0)] at heq
  exact heq

/-- Velocity derivative of `timeDriftSol`:
$\partial_v F(t, x, v) = \partial_v G(X(0), V(0)) - \partial_x G(X(0), V(0))
\int_0^t g''(V(\tau))\,d\tau$. -/
theorem hasDerivAt_timeDrift_vel {g : ℝ → ℝ} {m : ℝ → ℝ} {G : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hm : Continuous m) (hG : Differentiable ℝ G) (t x v : ℝ) :
    let X₀ := charPos1D g m t x v 0
    let V₀ := charVel1D m t v 0
    HasDerivAt (fun w ↦ timeDriftSol g m G t x w)
      (deriv (fun w ↦ G (X₀, w)) V₀ -
        deriv (fun y ↦ G (y, V₀)) X₀ * ∫ τ in (0 : ℝ)..t, deriv (deriv g) (charVel1D m t v τ))
      v := by
  intro X₀ V₀
  have hg'_cd : ContDiff ℝ 1 (deriv g) := contDiff_one_deriv'' hg
  have hg''_c : Continuous (deriv (deriv g)) := hg'_cd.continuous_deriv le_rfl
  have hV_c : Continuous (fun τ ↦ ∫ s in τ..t, m s) := by
    rw [show (fun τ ↦ ∫ s in τ..t, m s) = fun τ ↦ -∫ s in t..τ, m s from
      funext fun τ ↦ intervalIntegral.integral_symm t τ]
    exact (intervalIntegral.continuous_primitive (fun a b ↦ hm.intervalIntegrable a b) t).neg
  obtain ⟨_, _, hmax⟩ := (isCompact_Icc (a := min (0 : ℝ) t) (b := max (0 : ℝ) t)).prod
    (isCompact_Icc (a := v - 1) (b := v + 1)) |>.exists_isMaxOn
    ⟨(0, v), ⟨min_le_left 0 t, le_max_left 0 t⟩, ⟨by linarith, by linarith⟩⟩
    (hg''_c.comp (continuous_snd.sub (hV_c.comp continuous_fst))).norm.continuousOn
  have hd_int : HasDerivAt (fun w ↦ ∫ τ in (0 : ℝ)..t, deriv g (charVel1D m t w τ))
      (∫ τ in (0 : ℝ)..t, deriv (deriv g) (charVel1D m t v τ)) v :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Ioo_mem_nhds (by linarith : v - 1 < v) (by linarith : v < v + 1))
      (Eventually.of_forall fun w ↦
        (hg'_cd.continuous.comp (continuous_const.sub hV_c)).aestronglyMeasurable)
      ((hg'_cd.continuous.comp (continuous_const.sub hV_c)).intervalIntegrable _ _)
      (hg''_c.comp (continuous_const.sub hV_c)).aestronglyMeasurable
      (Eventually.of_forall fun τ hτ w hw ↦
        hmax (a := (τ, w)) ⟨uIoc_subset_uIcc hτ, ⟨hw.1.le, hw.2.le⟩⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun τ _ w _ ↦ by
        simpa [Function.comp_def] using
          ((hg'_cd.differentiable (by simp) _).hasDerivAt).comp w
            ((hasDerivAt_id w).sub_const (∫ s in τ..t, m s)))).2
  have hpair : (0 - ∫ τ in (0 : ℝ)..t, deriv (deriv g) (charVel1D m t v τ), (1 : ℝ)) =
      (-∫ τ in (0 : ℝ)..t, deriv (deriv g) (charVel1D m t v τ)) • ((1 : ℝ), (0 : ℝ)) +
        ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  refine ((hG (X₀, V₀)).hasFDerivAt.comp_hasDerivAt v (HasDerivAt.prodMk
    ((hasDerivAt_const v x).sub hd_int)
    ((hasDerivAt_id v).sub_const (∫ s in (0 : ℝ)..t, m s)))).congr_deriv ?_
  rw [hpair, map_add, map_smul, smul_eq_mul, fderiv_prod_fst_one' (hG (X₀, V₀)),
    fderiv_prod_snd_one' (hG (X₀, V₀))]; ring

/-- **Proposition ( (iii))**: for purely time-dependent $m = m(t)$ and any
strictly convex flux $g \in C^2$ ($g'' > 0$), taking $G = G_{st}$ (`GSt1D`) produces a valid
initial CDF whose solution `timeDriftSol g m (Function.uncurry GSt1D)` fails to be a CDF for
every $t > 0$. -/
theorem prop_special_iii_counterexample {g : ℝ → ℝ} {m : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hg'' : ∀ w, 0 < deriv (deriv g) w) (hm : Continuous m)
    {t : ℝ} (ht : 0 < t) :
    let G : ℝ × ℝ → ℝ := Function.uncurry GSt1D
    let v : ℝ := ∫ s in (0 : ℝ)..t, m s
    let x : ℝ := ∫ s in (0 : ℝ)..t, deriv g (charVel1D m t v s)
    (∀ y, IsCdf (GSt1D y)) ∧
      deriv (fun w ↦ timeDriftSol g m G t x w) v < 0 ∧
      ¬ Monotone (timeDriftSol g m G t x) ∧
      ¬ IsCdf (timeDriftSol g m G t x) := by
  intro G v x
  obtain ⟨hG_cd, hcdf_x, hdv_0, _, _, _, hdx_0, _, _⟩ := rem_pos_st_inviscid_witness hg (hg'' 0)
  have hd := (hasDerivAt_timeDrift_vel hg hm (hG_cd.differentiable (by simp)) t x v).deriv
  rw [show charPos1D g m t x v 0 = 0 by simp [x, charPos1D_apply],
    show charVel1D m t v 0 = 0 by simp [v, charVel1D_apply]] at hd
  simp only [Function.uncurry_apply_pair] at hd
  have hV_c : Continuous (fun τ ↦ charVel1D m t v τ) := by
    rw [show (fun τ ↦ charVel1D m t v τ) = fun τ ↦ v + ∫ s in t..τ, m s from
      funext fun τ ↦ by dsimp [charVel1D]; rw [intervalIntegral.integral_symm t τ]; ring]
    exact continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b ↦ hm.intervalIntegrable a b) t)
  have hint_pos : 0 < ∫ τ in (0 : ℝ)..t, deriv (deriv g) (charVel1D m t v τ) :=
    intervalIntegral.integral_pos ht
      ((((contDiff_one_deriv'' hg).continuous_deriv le_rfl).comp hV_c).continuousOn)
      (fun τ _ ↦ (hg'' _).le) ⟨0, ⟨le_rfl, ht.le⟩, hg'' _⟩
  have hneg : deriv (fun w ↦ timeDriftSol g m G t x w) v < 0 := by
    rw [hd, hdv_0 0, zero_sub]; exact neg_lt_zero.mpr (mul_pos hdx_0 hint_pos)
  have hnot_mono : ¬ Monotone (timeDriftSol g m G t x) := fun hm_f ↦
    hneg.not_ge ((deriv_nonneg_iff_mono' (fun w ↦
      (hasDerivAt_timeDrift_vel hg hm (hG_cd.differentiable (by simp)) t x w).differentiableAt)).mpr
      hm_f v)
  exact ⟨hcdf_x, hneg, hnot_mono, fun hcdf ↦ hnot_mono hcdf.monotone⟩

/-- **Remark (`lines 432–434`)**: for $d = 1$, $m = m(t)$, and $g \in C^2$ with $g'' > 0$,
`timeDriftSol g m G` preserves monotonicity in $v$ for all $(t, x)$ if $x \mapsto G(x, v)$ is
non-increasing for all $v$, and conversely if $\inf_v g'' > 0$ or $m \in L^1([0, \infty))$. -/
theorem remark_timeDrift_iff {g : ℝ → ℝ} {m : ℝ → ℝ} {G : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hg'' : ∀ w, 0 < deriv (deriv g) w) (hm : Continuous m)
    (hG : Differentiable ℝ G) (hGv : ∀ x v, 0 ≤ deriv (fun w ↦ G (x, w)) v) :
    ((∀ v, Antitone (fun x ↦ G (x, v))) → ∀ t ≥ 0, ∀ x, Monotone (timeDriftSol g m G t x)) ∧
      (((∃ δ > 0, ∀ w, δ ≤ deriv (deriv g) w) ∨ IntegrableOn m (Ici 0)) →
        (∀ t ≥ 0, ∀ x, Monotone (timeDriftSol g m G t x)) →
        ∀ v, Antitone (fun x ↦ G (x, v))) := by
  have hg''_c : Continuous (deriv (deriv g)) :=
    (contDiff_one_deriv'' hg).continuous_deriv le_rfl
  have hd_neg_G : ∀ x v, deriv (fun y ↦ -G (y, v)) x = -deriv (fun y ↦ G (y, v)) x := fun _ _ ↦
    deriv.fun_neg
  have hdiff_neg_G : ∀ v, Differentiable ℝ (fun y ↦ -G (y, v)) := fun v y ↦
    ((hG (y, v)).comp y
      (DifferentiableAt.prodMk differentiableAt_id (differentiableAt_const v))).neg
  refine ⟨fun hant t ht x ↦ (deriv_nonneg_iff_mono' (fun w ↦
      (hasDerivAt_timeDrift_vel hg hm hG t x w).differentiableAt)).mp fun v ↦ ?_,
    fun hcond hmono ↦ ?_⟩
  · rw [(hasDerivAt_timeDrift_vel hg hm hG t x v).deriv]
    let X₀ := charPos1D g m t x v 0; let V₀ := charVel1D m t v 0
    have hd_neg := (deriv_nonneg_iff_mono' (hdiff_neg_G V₀)).mpr
      (fun a b hab ↦ neg_le_neg (hant V₀ hab)) X₀
    rw [hd_neg_G] at hd_neg
    have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, deriv (deriv g) (charVel1D m t v τ) :=
      intervalIntegral.integral_nonneg ht fun τ _ ↦ (hg'' _).le
    have hdx_le : deriv (fun y ↦ G (y, V₀)) X₀ ≤ 0 := by linarith
    nlinarith [hGv X₀ V₀, mul_nonpos_of_nonpos_of_nonneg hdx_le hint_nn]
  · by_contra hnot_ant; push Not at hnot_ant
    obtain ⟨v₀, hnot_v₀⟩ := hnot_ant
    have hnot_all : ¬ ∀ x, 0 ≤ deriv (fun y ↦ -G (y, v₀)) x := fun hall ↦ hnot_v₀ fun a b hab ↦
      neg_le_neg_iff.mp ((deriv_nonneg_iff_mono' (hdiff_neg_G v₀)).mp hall hab)
    push Not at hnot_all; obtain ⟨x₀, hx₀_neg⟩ := hnot_all
    rw [hd_neg_G] at hx₀_neg
    have hx₀_pos : 0 < deriv (fun y ↦ G (y, v₀)) x₀ := by linarith
    let V_fn : ℝ → ℝ := fun τ ↦ v₀ + ∫ s in (0 : ℝ)..τ, m s
    have hV_fn_c : Continuous V_fn := continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b ↦ hm.intervalIntegrable a b) 0)
    let B : ℝ := deriv (fun w ↦ G (x₀, w)) v₀ / deriv (fun y ↦ G (y, v₀)) x₀
    have hB_bound : ∀ t > 0, ∫ τ in (0 : ℝ)..t, deriv (deriv g) (V_fn τ) ≤ B := fun t ht ↦ by
      let vt := V_fn t
      let xt := x₀ + ∫ s in (0 : ℝ)..t, deriv g (charVel1D m t vt s)
      have hcharV : ∀ τ, charVel1D m t vt τ = V_fn τ := fun τ ↦ by
        dsimp [charVel1D, vt, V_fn]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hm.intervalIntegrable 0 τ) (hm.intervalIntegrable τ t)]; ring
      have hd_nn := (deriv_nonneg_iff_mono' (fun w ↦
        (hasDerivAt_timeDrift_vel hg hm hG t xt w).differentiableAt)).mpr (hmono t ht.le xt) vt
      rw [(hasDerivAt_timeDrift_vel hg hm hG t xt vt).deriv,
        show charPos1D g m t xt vt 0 = x₀ by simp [xt, charPos1D_apply],
        show charVel1D m t vt 0 = v₀ by rw [hcharV]; simp [V_fn],
        intervalIntegral.integral_congr fun τ _ ↦ by rw [hcharV]] at hd_nn
      rw [le_div_iff₀ hx₀_pos, mul_comm]; linarith
    obtain ⟨δ, hδ, hδ_τ⟩ : ∃ δ > 0, ∀ τ ≥ 0, δ ≤ deriv (deriv g) (V_fn τ) := by
      rcases hcond with ⟨δ, hδ, hδ_all⟩ | hm_int
      · exact ⟨δ, hδ, fun τ _ ↦ hδ_all _⟩
      · let M_m : ℝ := ∫ s in Ici (0 : ℝ), ‖m s‖
        have hMm : 0 ≤ M_m := setIntegral_nonneg measurableSet_Ici fun _ _ ↦ norm_nonneg _
        obtain ⟨w_min, _, hw_min⟩ :=
          (isCompact_Icc (a := v₀ - M_m) (b := v₀ + M_m)).exists_isMinOn
            ⟨v₀, ⟨by linarith, by linarith⟩⟩ hg''_c.continuousOn
        refine ⟨deriv (deriv g) w_min, hg'' w_min, fun τ hτ ↦ hw_min ?_⟩
        have hnorm : |∫ s in (0 : ℝ)..τ, m s| ≤ M_m := by
          rw [← Real.norm_eq_abs, intervalIntegral.integral_of_le hτ]
          exact (norm_integral_le_integral_norm _).trans
            (setIntegral_mono_set hm_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Filter.Eventually.of_forall fun _ h ↦ h.1.le))
        obtain ⟨h1, h2⟩ := abs_le.mp hnorm
        exact ⟨by dsimp [V_fn]; linarith, by dsimp [V_fn]; linarith⟩
    let t := max 1 ((B + 1) / δ)
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hint_ge : δ * t ≤ ∫ τ in (0 : ℝ)..t, deriv (deriv g) (V_fn τ) := by
      have hmono_int := intervalIntegral.integral_mono_on (μ := volume) ht.le
        intervalIntegrable_const ((hg''_c.comp hV_fn_c).intervalIntegrable 0 t)
        fun τ hτ ↦ hδ_τ τ hτ.1
      simpa [mul_comm] using hmono_int
    have hB1 : B + 1 ≤ δ * t := by
      have hle : (B + 1) / δ ≤ t := le_max_right _ _; rwa [div_le_iff₀ hδ, mul_comm] at hle
    linarith [hB_bound t ht]

end TimeDriftRealizability

end Papers.arxiv_2509_05039

end
