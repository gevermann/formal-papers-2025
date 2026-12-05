module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.07134/README.md.
-/

public import Papers.arxiv_2503_07134.StandardArrow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Standard Optimal Control Examples: Maintenance (`1-5`) and Advertising (`1-6`)
Formalizes Sections 1.5 (`1-5-Instandhaltung.tex`) and 1.6 (`1-6-Werbestrategien.tex`) of Nico
Tauchnitz's *Optimal control problems with free right end point* (`arXiv:2503.07134v1`) under
standard Lean axioms, plus the `1-6-Werbestrategien.tex:61` refutation and sharp repair. -/

public section
namespace Papers.arxiv_2503_07134
open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

section Helpers
private lemma hd_exp (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul a).exp
private lemma pwDeriv_eq_of_hasDerivAt {f : ℝ → ℝ} {b t d : ℝ} (ht : t ≤ b)
    (h : HasDerivAt f d t) : pwDeriv f b t = d := by
  rcases ht.eq_or_lt with rfl | hlt
  · rw [pwDeriv_of_ge le_rfl]; exact h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t)
  · rw [pwDeriv_of_lt hlt]; exact h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)
private lemma c1_of_affine_ode {p b : ℝ → ℝ} {a : ℝ} (hb : Continuous b)
    (hp : ∀ t : ℝ, HasDerivAt p (a * p t + b t) t) : ContDiff ℝ 1 p :=
  contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hp t).differentiableAt,
    (show deriv p = fun t ↦ a * p t + b t from funext fun t ↦ (hp t).deriv) ▸
      (continuous_const.mul (continuous_iff_continuousAt.mpr
        fun t ↦ (hp t).continuousAt)).add hb⟩
private lemma concaveOn_derivWithin_subgradient {S : ℝ → ℝ} (hSc : ContDiffOn ℝ 1 S (Ici 0))
    (hS : ConcaveOn ℝ (Ici 0) S) : (∀ x ∈ Ici 0, ∀ z ∈ Ici 0,
      S z - S x ≤ derivWithin S (Ici 0) x * (z - x)) ∧
    AntitoneOn (derivWithin S (Ici 0)) (Ici 0) :=
  let hd := hSc.differentiableOn one_ne_zero
  ⟨fun x hx z hz ↦ (lt_trichotomy x z).elim
    (fun h ↦ by rw [← div_le_iff₀ (sub_pos.mpr h), ← slope_def_field]
                exact hS.slope_le_derivWithin hx hz h (hd x hx))
    (Or.elim · (fun h ↦ h ▸ by simp) fun h ↦ by
      have hs := hS.derivWithin_le_slope hz hx h (hd x hx)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs; linarith),
    hS.antitoneOn_derivWithin hd⟩
private abbrev DecreasingMarginalSpec (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Ioi 0) ∧ StrictAntiOn g (Ioi 0) ∧ (∀ u ∈ Ioi 0, 0 < g u) ∧
    Tendsto g (𝓝[>] 0) atTop ∧ Tendsto g atTop (𝓝 0)
private noncomputable abbrev mInv (g : ℝ → ℝ) (y : ℝ) : ℝ := sSup {u : ℝ | 0 < u ∧ y ≤ g u}
private lemma mInv_spec {g : ℝ → ℝ} (hg : DecreasingMarginalSpec g) {y : ℝ} (hy : 0 < y) :
    0 < mInv g y ∧ g (mInv g y) = y ∧ ∀ u ∈ Ioi 0, g u = y → mInv g y = u := by
  obtain ⟨hc, ha, _, h0, hi⟩ := hg
  obtain ⟨δ, hδ, hδg⟩ := Metric.mem_nhdsWithin_iff.mp (h0.eventually (eventually_gt_atTop y))
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hi.eventually (eventually_lt_nhds hy))
  obtain ⟨u₀, hu₀m, hu₀e⟩ := intermediate_value_Icc' ((lt_add_one (δ / 2)).trans_le
    (le_max_right b _)).le (hc.mono fun u hu ↦ (half_pos hδ).trans_le hu.1)
    ⟨(hb _ (le_max_left _ _)).le, (hδg ⟨by
      simpa [Metric.mem_ball, Real.norm_of_nonneg (half_pos hδ).le] using half_lt_self hδ,
      half_pos hδ⟩).le⟩
  have hu₀ := (half_pos hδ).trans_le hu₀m.1
  have hs : mInv g y = u₀ := by
    rw [mInv, show {u : ℝ | 0 < u ∧ y ≤ g u} = Ioc 0 u₀ from Set.ext fun u ↦ ⟨fun ⟨hp, hle⟩ ↦
      ⟨hp, by_contra fun h ↦ ((ha hu₀ hp (lt_of_not_ge h)).trans_eq hu₀e).not_ge hle⟩,
      fun ⟨hp, hle⟩ ↦ ⟨hp, hle.eq_or_lt.elim (fun h ↦ h ▸ hu₀e.ge)
        fun h ↦ hu₀e ▸ (ha hp hu₀ h).le⟩⟩, csSup_Ioc hu₀]
  refine ⟨hs ▸ hu₀, hs ▸ hu₀e, fun u hup hue ↦ hs.trans ?_⟩
  rcases lt_trichotomy u₀ u with h | rfl | h
  exacts [((ha hu₀ hup h).ne (hue.trans hu₀e.symm)).elim, rfl,
    ((ha hup hu₀ h).ne (hu₀e.trans hue.symm)).elim]
private lemma mInv_props {g : ℝ → ℝ} (hg : DecreasingMarginalSpec g) :
    StrictAntiOn (mInv g) (Ioi 0) ∧ ContinuousOn (mInv g) (Ioi 0) ∧
    Tendsto (mInv g) atTop (𝓝 0) := by
  have ha := hg.2.1; have hp := hg.2.2.1
  have hinv u (hu : 0 < u) : mInv g (g u) = u := (mInv_spec hg (hp u hu)).2.2 u hu rfl
  have hanti : StrictAntiOn (mInv g) (Ioi 0) := fun y₁ hy₁ y₂ hy₂ _ ↦ by
    obtain ⟨hu₁, h1, _⟩ := mInv_spec hg hy₁; obtain ⟨hu₂, h2, _⟩ := mInv_spec hg hy₂
    by_contra hle; rcases (not_lt.mp hle).eq_or_lt with e | hgt
    exacts [by rw [e, h2] at h1; linarith, by linarith [ha hu₁ hu₂ hgt]]
  refine ⟨hanti, Metric.continuousOn_iff.mpr fun y₀ hy₀ ε hε ↦ ?_, Metric.tendsto_atTop.mpr ?_⟩
  · obtain ⟨u₀, hu₀e, _⟩ := mInv_spec hg hy₀
    let u₁ := max (mInv g y₀ / 2) (mInv g y₀ - ε / 2); let u₂ := mInv g y₀ + ε / 2
    have hu₁ : 0 < u₁ := lt_max_of_lt_left (half_pos u₀); have hu₂ := add_pos u₀ (half_pos hε)
    refine ⟨min (g u₁ - y₀) (y₀ - g u₂), lt_min (sub_pos.mpr (hu₀e ▸ ha hu₁ u₀
      (max_lt (half_lt_self u₀) (by linarith)))) (sub_pos.mpr (hu₀e ▸ ha u₀ hu₂
      (lt_add_of_pos_right _ (half_pos hε)))), fun y hy hd ↦ ?_⟩
    have h1 : mInv g y < u₂ := hinv u₂ hu₂ ▸ hanti (hp u₂ hu₂) hy
      (by linarith [(abs_lt.mp hd).1, min_le_right (g u₁ - y₀) (y₀ - g u₂)])
    have h2 : u₁ < mInv g y := hinv u₁ hu₁ ▸ hanti hy (hp u₁ hu₁)
      (by linarith [(abs_lt.mp hd).2, min_le_left (g u₁ - y₀) (y₀ - g u₂)])
    rw [Real.dist_eq, abs_lt]; dsimp only [u₁, u₂] at h1 h2
    exact ⟨by linarith [le_max_right (mInv g y₀ / 2) (mInv g y₀ - ε / 2)], by linarith⟩
  · intro ε hε; refine ⟨g (ε / 2) + 1, fun y hy ↦ ?_⟩
    have hyp : 0 < y := by linarith [hp (ε / 2) (half_pos hε)]
    have hlt := hinv (ε / 2) (half_pos hε) ▸ hanti (hp _ (half_pos hε)) hyp (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_pos (mInv_spec hg hyp).1]; linarith
private lemma discounted_marginal_max_u {F : ℝ → ℝ} (hFc : ContinuousOn F (Ici 0))
    (hFd : ∀ u ∈ Ioi 0, HasDerivAt F (deriv F u) u) (hFanti : StrictAntiOn (deriv F) (Ioi 0))
    {α ϱ t p uStar : ℝ} (hp : 0 < p) (huStar : 0 < uStar)
    (hder : deriv F uStar = Real.exp (-(ϱ - α) * t) / p) {u : ℝ} (hu : 0 ≤ u) :
    p * Real.exp (-α * t) * F u - Real.exp (-ϱ * t) * u ≤
      p * Real.exp (-α * t) * F uStar - Real.exp (-ϱ * t) * uStar := by
  have hpos w (hw : 0 < w) : F w - deriv F uStar * w ≤ F uStar - deriv F uStar * uStar := by
    rcases lt_trichotomy w uStar with h | rfl | h
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope F (deriv F) h
        (hFc.mono fun _ hz ↦ hw.le.trans hz.1) fun _ hz ↦ hFd _ (hw.trans hz.1)
      rw [eq_div_iff (sub_pos.mpr h).ne'] at hsl; nlinarith [hFanti (hw.trans hc.1) huStar hc.2]
    · exact le_rfl
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope F (deriv F) h
        (hFc.mono fun _ hz ↦ huStar.le.trans hz.1) fun _ hz ↦ hFd _ (huStar.trans hz.1)
      rw [eq_div_iff (sub_pos.mpr h).ne'] at hsl; nlinarith [hFanti huStar (huStar.trans hc.1) hc.1]
  have hmax := hu.eq_or_lt.elim (fun h ↦ h ▸ le_of_tendsto (((hFc 0 self_mem_Ici).sub
    (continuous_const.mul continuous_id).continuousWithinAt).tendsto.mono_left
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)) (eventually_nhdsWithin_of_forall hpos)) (hpos u)
  have hmul := mul_le_mul_of_nonneg_left (hder ▸ hmax) (mul_pos hp (Real.exp_pos (-α * t))).le
  have hring (v : ℝ) : p * Real.exp (-α * t) * (Real.exp (-(ϱ - α) * t) / p * v) =
      Real.exp (-ϱ * t) * v := by
    rw [← mul_assoc]; congr 1; field_simp [hp.ne']; rw [← Real.exp_add]; ring_nf
  simpa only [mul_sub, hring] using hmul
private lemma nonneg_of_deriv_pos {F : ℝ → ℝ} (hFc : ContinuousOn F (Ici 0)) (hF0 : F 0 = 0)
    (hFd : ∀ u ∈ Ioi 0, HasDerivAt F (deriv F u) u) (hFpos : ∀ u ∈ Ioi 0, 0 < deriv F u)
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ F u ∧ (0 < u → 0 < F u) := by
  rcases hu.eq_or_lt with rfl | hpos
  · exact ⟨hF0.ge, fun h ↦ (lt_irrefl 0 h).elim⟩
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope F (deriv F) hpos (hFc.mono fun _ h ↦ h.1)
      fun _ h ↦ hFd _ h.1
    rw [hF0, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hsl
    have hp : 0 < F u := by nlinarith [hFpos c hc.1]
    exact ⟨hp.le, fun _ ↦ hp⟩
private lemma linear_forcing_ode_sol {c T x₀ : ℝ} {b : ℝ → ℝ} (hT : 0 < T)
    (hb : ContinuousOn b (Icc 0 T)) :
    let x : ℝ → ℝ := fun t ↦ Real.exp (-c * t) * (x₀ + ∫ s in (0 : ℝ)..t, Real.exp (c * s) * b s)
    TauCeti.IsPiecewiseC1On x 0 T ∧ x 0 = x₀ ∧ (∀ t ∈ Icc 0 T, pwDeriv x T t = b t - c * x t) := by
  intro x; let cl (s : ℝ) : ℝ := min (max s 0) T
  have hcl s (hs : s ∈ Icc 0 T) : cl s = s := by simp [cl, max_eq_left hs.1, min_eq_left hs.2]
  let b₁ (s : ℝ) : ℝ := b (cl s)
  have hb₁ : Continuous b₁ := hb.comp_continuous ((continuous_id.max continuous_const).min
    continuous_const) fun s ↦ ⟨le_min (le_max_right _ _) hT.le, min_le_right _ _⟩
  let x₁ (t : ℝ) : ℝ := Real.exp (-c * t) * (x₀ + ∫ s in (0 : ℝ)..t, Real.exp (c * s) * b₁ s)
  have hx₁ t : HasDerivAt x₁ (b₁ t - c * x₁ t) t := by
    convert (hd_exp (-c) t).mul (((by fun_prop : Continuous fun s ↦
      Real.exp (c * s) * b₁ s).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x₀) using 1
    simp only [x₁]; rw [← mul_assoc (Real.exp (-c * t)),
      show Real.exp (-c * t) * Real.exp (c * t) = 1 by rw [← Real.exp_add]; simp, one_mul]; ring
  have heq : EqOn x x₁ (Icc 0 T) := fun t ht ↦ by
    dsimp only [x, x₁]; congr 2; exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; simp only [b₁, hcl s ⟨hs.1, hs.2.trans ht.2⟩]
  refine ⟨(TauCeti.IsPiecewiseC1On.of_contDiffOn (c1_of_affine_ode (a := -c) hb₁ fun t ↦ by
      simpa [sub_eq_add_neg, add_comm] using hx₁ t).contDiffOn).congr (uIcc_of_le hT.le ▸ heq),
    by simp [x], fun t ht ↦ ?_⟩
  rw [pwDeriv_congr hT heq ht, pwDeriv_eq_of_hasDerivAt ht.2 (hx₁ t), heq ht]; simp [b₁, hcl t ht]
private lemma discounted_affine_arrow {T x₀ ϱ E α k c θ r : ℝ} {F S₀ : ℝ → ℝ} {V : Set ℝ}
    {P : StandardControlProblem ℝ ℝ} {xStar uStar p : ℝ → ℝ} (hT : 0 < T) (hr : 0 < r)
    (ht0 : P.t₀ = 0) (ht1 : P.t₁ = T) (hx0 : P.x₀ = x₀) (hU : P.U = Ici 0)
    (hf_eq : ∀ t x u, P.f t x u = -(Real.exp (-ϱ * t) * (E * x - u)))
    (hφ_eq : ∀ t x u, P.φ t x u = Real.exp (-α * t) * F (max u 0) + k - c * x)
    (hS_eq : ∀ x, P.S x = -(Real.exp (-ϱ * T) * S₀ x)) (hFc : ContinuousOn F (Ici 0))
    (hu_cont : ContinuousOn uStar (Icc 0 T)) (hu_nn : ∀ t ∈ Icc 0 T, 0 ≤ uStar t)
    (hx_eq : xStar = fun t ↦ Real.exp (-c * t) * (x₀ + ∫ s in (0 : ℝ)..t,
      Real.exp (c * s) * (Real.exp (-α * s) * F (uStar s) + k)))
    (hp_der : ∀ t : ℝ, HasDerivAt p (c * p t - E * Real.exp (-ϱ * t)) t)
    (hp_T : p T = Real.exp (-ϱ * T) * θ) (hS_c1 : ContDiffAt ℝ 1 S₀ (xStar T))
    (hS_der : HasDerivAt S₀ θ (xStar T)) (hball : Metric.ball (xStar T) r ⊆ V)
    (hS_conv : ConcaveOn ℝ V S₀) (hS_sub : ∀ z ∈ V, S₀ z - S₀ (xStar T) ≤ θ * (z - xStar T))
    (hadm_V : ∀ x u, P.IsAdmissible x u → x T ∈ V) (hmax_u : ∀ t ∈ Icc 0 T, ∀ u ≥ (0 : ℝ),
      p t * Real.exp (-α * t) * F u - Real.exp (-ϱ * t) * u ≤
        p t * Real.exp (-α * t) * F (uStar t) - Real.exp (-ϱ * t) * uStar t) :
    P.IsAdmissible xStar uStar ∧ TauCeti.IsPiecewiseC1On p 0 T ∧ p T = -gradient P.S (xStar T) ∧
    (∀ t ∈ Icc 0 T, pwDeriv p T t = -gradient
      (fun y ↦ standardPontryagin P.φ P.f t y (uStar t) (p t)) (xStar t)) ∧
    (∀ t ∈ Icc 0 T, ∀ u ∈ P.U, standardPontryagin P.φ P.f t (xStar t) u (p t) ≤
      standardPontryagin P.φ P.f t (xStar t) (uStar t) (p t)) ∧
    P.IsStrongLocalMin xStar uStar ∧ P.IsGlobalMin xStar uStar := by
  obtain ⟨hx_pc1, hx_zero, hx_pw⟩ := linear_forcing_ode_sol (x₀ := x₀) (b := fun t ↦
    Real.exp (-α * t) * F (uStar t) + k) hT (((Real.continuous_exp.comp (continuous_const.mul
      continuous_id)).continuousOn.mul (hFc.comp hu_cont hu_nn)).add continuousOn_const)
  rw [← hx_eq] at hx_pc1 hx_zero hx_pw
  have hadm : P.IsAdmissible xStar uStar := (P.isAdmissible_iff _ _).mpr ⟨ht0 ▸ ht1 ▸ hT,
    ht0 ▸ ht1 ▸ hx_pc1, ht0 ▸ ht1 ▸ isPiecewiseContinuousOn_of_continuousOn hu_cont,
    fun t ht ↦ hU ▸ hu_nn t (ht0 ▸ ht1 ▸ ht), ht0 ▸ hx0 ▸ hx_zero, fun t ht ↦ by
      rw [ht1, hx_pw t (ht0 ▸ ht1 ▸ ht), hφ_eq, max_eq_left (hu_nn t (ht0 ▸ ht1 ▸ ht))]⟩
  have hadm' := (P.isAdmissible_iff _ _).mp hadm; rw [ht0, ht1] at hadm'
  have hp_pc1 : TauCeti.IsPiecewiseC1On p 0 T := TauCeti.IsPiecewiseC1On.of_contDiffOn
    (c1_of_affine_ode (a := c) (by fun_prop : Continuous fun t ↦ -(E * Real.exp (-ϱ * t)))
      fun t ↦ by simpa [sub_eq_add_neg, add_comm] using hp_der t).contDiffOn
  have hH t x u : standardPontryagin P.φ P.f t x u (p t) = (Real.exp (-ϱ * t) * E - c * p t) * x +
      (p t * (Real.exp (-α * t) * F (max u 0) + k) - Real.exp (-ϱ * t) * u) := by
    simp only [standardPontryagin_apply, hf_eq, hφ_eq, RCLike.inner_apply, conj_trivial]; ring
  have hp_trans : p T = -gradient P.S (xStar T) := by
    rw [hp_T, (funext hS_eq ▸ (hS_der.const_mul (Real.exp (-ϱ * T))).neg :
      HasDerivAt P.S (-(Real.exp (-ϱ * T) * θ)) (xStar T)).hasGradientAt.gradient]; simp
  have hp_pw t (ht : t ∈ Icc 0 T) : pwDeriv p T t = -gradient
      (fun y ↦ standardPontryagin P.φ P.f t y (uStar t) (p t)) (xStar t) := by
    have hd : HasDerivAt (fun y ↦ standardPontryagin P.φ P.f t y (uStar t) (p t))
        (Real.exp (-ϱ * t) * E - c * p t) (xStar t) := (funext fun y ↦ hH t y (uStar t)) ▸ by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id (xStar t)).const_mul (Real.exp (-ϱ * t) * E - c * p t)).add_const _
    rw [pwDeriv_eq_of_hasDerivAt ht.2 (hp_der t), hd.hasGradientAt.gradient]; simp; ring
  have hmax_all t (ht : t ∈ Icc 0 T) (x : ℝ) u (hu : u ∈ P.U) : standardPontryagin P.φ P.f t x u
      (p t) ≤ standardPontryagin P.φ P.f t x (uStar t) (p t) := by
    rw [hU] at hu; simp only [hH, max_eq_left hu, max_eq_left (hu_nn t ht)]
    linarith [hmax_u t ht u hu]
  have hf_c : Continuous fun q : ℝ × ℝ × ℝ ↦ P.f q.1 q.2.1 q.2.2 := by simp_rw [hf_eq]; fun_prop
  have hφ_c : Continuous fun q : ℝ × ℝ × ℝ ↦ P.φ q.1 q.2.1 q.2.2 := by
    simp_rw [hφ_eq]; exact (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      (hFc.comp_continuous (continuous_snd.snd.max continuous_const) fun _ ↦
        le_max_right _ _)).add continuous_const).sub (continuous_const.mul continuous_snd.fst)
  have hfd (g : ℝ → ℝ) (a b x : ℝ) (hg : ∀ y, g y = a * y + b) :
      fderiv ℝ g x = a • ContinuousLinearMap.id ℝ ℝ := by
    rw [(funext hg ▸ by simpa using ((hasDerivAt_id x).const_mul a).add_const b :
      HasDerivAt g a x).hasFDerivAt.fderiv]; ext; simp [mul_comm]
  have hreg : P.IsLipRegularWith xStar r := by
    refine (P.isLipRegularWith_iff _ _).mpr ⟨hr, hf_c.continuousOn, hφ_c.continuousOn,
      fun _ _ _ _ _ ↦ ⟨by simp_rw [hf_eq]; fun_prop, by simp_rw [hφ_eq]; fun_prop⟩, ?_, ?_, ?_⟩
    · simp_rw [fun q : ℝ × ℝ × ℝ ↦ hfd (fun y ↦ P.f q.1 y q.2.2) (-(Real.exp (-ϱ * q.1) * E))
        (Real.exp (-ϱ * q.1) * q.2.2) q.2.1 (fun y ↦ by rw [hf_eq]; ring)]; fun_prop
    · simp_rw [fun q : ℝ × ℝ × ℝ ↦ hfd (fun y ↦ P.φ q.1 y q.2.2) (-c) (Real.exp (-α * q.1) *
        F (max q.2.2 0) + k) q.2.1 (fun y ↦ by rw [hφ_eq]; ring)]; exact continuousOn_const
    · rw [show P.S = fun x ↦ -(Real.exp (-ϱ * T) * S₀ x) from funext hS_eq, ht1]
      exact (contDiffAt_const.mul hS_c1).neg
  have hconc t (ht : t ∈ Icc P.t₀ P.t₁) :
      ConcaveOn ℝ (Metric.ball (xStar t) r) (fun x ↦ standardHamiltonian P t x (p t)) := by
    have ht' : t ∈ Icc 0 T := ht0 ▸ ht1 ▸ ht
    have hH_eq x : standardHamiltonian P t x (p t) = (Real.exp (-ϱ * t) * E - c * p t) * x +
        (p t * (Real.exp (-α * t) * F (uStar t) + k) - Real.exp (-ϱ * t) * uStar t) := by
      rw [standardHamiltonian_apply, csSup_eq_of_forall_le_of_forall_lt_exists_gt
        ⟨_, mem_image_of_mem _ (hadm'.2.2.2.1 ht')⟩ (fun _ ⟨u, hu, h⟩ ↦ h ▸ hmax_all t ht' x u hu)
        fun _ hw ↦ ⟨_, mem_image_of_mem _ (hadm'.2.2.2.1 ht'), hw⟩]
      simp only [hH, max_eq_left (hu_nn t ht')]
    exact ⟨convex_ball _ _, fun _ _ _ _ _ _ _ _ h ↦ le_of_eq (by
      simp only [hH_eq, smul_eq_mul]; linear_combination
        (p t * (Real.exp (-α * t) * F (uStar t) + k) - Real.exp (-ϱ * t) * uStar t) * h)⟩
  have hloc := (arrow_sufficient_condition hadm hreg (ht0 ▸ ht1 ▸ hp_pc1) (fun t ht x _ ↦
      ⟨standardPontryagin P.φ P.f t x (uStar t) (p t), fun _ ⟨u, hu, hu'⟩ ↦
        hu' ▸ hmax_all t (ht0 ▸ ht1 ▸ ht) x u hu⟩)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact ht1 ▸ hp_pw t (ht0 ▸ ht1 ▸ ht)) (ht1 ▸ hp_trans)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hmax_all t (ht0 ▸ ht1 ▸ ht) (xStar t)) hconc
    (neg_concaveOn_iff.mp (((hS_conv.subset (ht1 ▸ hball) (convex_ball _ _)).smul
      (Real.exp_pos (-ϱ * T)).le).congr fun x _ ↦ by simp [hS_eq, smul_eq_mul]))).2
  refine ⟨hadm, hp_pc1, hp_trans, hp_pw, fun t ht ↦ hmax_all t ht (xStar t), hloc,
    (P.isGlobalMin_iff _ _).mpr ⟨hadm, fun x u hx ↦ ?_⟩⟩
  have hx' := (P.isAdmissible_iff _ _).mp hx; rw [ht0, ht1] at hx'
  have hS : P.S (xStar T) - P.S (x T) ≤ p T * (x T - xStar T) := by
    rw [hS_eq, hS_eq, hp_T]
    linarith [mul_le_mul_of_nonneg_left (hS_sub (x T) (hadm_V x u hx)) (Real.exp_pos (-ϱ * T)).le]
  have hpc_sub := hx'.2.1.sub hadm'.2.1
  have hibp := intervalIntegral_inner_pwDeriv_eq_sub hp_pc1 hpc_sub hT.le
  simp only [RCLike.inner_apply, conj_trivial, hx'.2.2.2.2.1, hadm'.2.2.2.2.1, sub_self, zero_mul,
    sub_zero] at hibp
  let pc (g : ℝ → ℝ) (hg : ContinuousOn g (uIcc 0 T)) :=
    isPiecewiseContinuousOn_of_continuousOn (uIcc_of_le hT.le ▸ hg)
  have hfp {y v} (hy : P.IsAdmissible y v) :
      IntervalIntegrable (fun t ↦ P.f t (y t) (v t)) volume 0 T := by
    have hy' := (P.isAdmissible_iff _ _).mp hy; rw [ht0, ht1] at hy'
    exact (((isPiecewiseContinuousOn_of_continuousOn continuousOn_id).prodMk
      ((pc y hy'.2.1.continuousOn).prodMk hy'.2.2.1)).comp_continuous hf_c).intervalIntegrable hT.le
  have hint := intervalIntegral.integral_mono_on hT.le ((((pc _ hpc_sub.continuousOn).smul
    (isPiecewiseContinuousOn_pwDeriv hp_pc1 hT.le)).add ((isPiecewiseContinuousOn_pwDeriv hpc_sub
    hT.le).smul (pc p hp_pc1.continuousOn))).intervalIntegrable hT.le) ((hfp hx).sub (hfp hadm))
    fun t ht ↦ by
      rw [pwDeriv_sub_of_isPiecewiseC1On hT hx'.2.1 hadm'.2.1 ht, hx'.2.2.2.2.2 t ht,
        hadm'.2.2.2.2.2 t ht, pwDeriv_eq_of_hasDerivAt ht.2 (hp_der t)]
      have hux := hx'.2.2.2.1 ht; rw [hU] at hux
      simp only [smul_eq_mul, hf_eq, hφ_eq, max_eq_left hux, max_eq_left (hu_nn t ht)]
      linarith [hmax_u t ht (u t) hux]
  simp only [smul_eq_mul] at hint
  rw [hibp, intervalIntegral.integral_sub (hfp hx) (hfp hadm)] at hint
  simp only [StandardControlProblem.objective_apply, ht0, ht1] at *; linarith
end Helpers

section Maintenance
/-- Maintenance efficiency conditions (`1-5-Instandhaltung.tex:26`). -/
def IsMaintenanceEfficiency (C : ℝ → ℝ) : Prop := ContinuousOn C (Ici 0) ∧ C 0 = 0 ∧
  Tendsto C atTop atTop ∧ ContDiffOn ℝ 2 C (Ioi 0) ∧ (∀ u ∈ Ioi 0, 0 < deriv C u) ∧
  (∀ u ∈ Ioi 0, deriv (deriv C) u < 0) ∧ Tendsto (deriv C) (𝓝[>] 0) atTop ∧
  Tendsto (deriv C) atTop (𝓝 0)
@[simp, grind =] lemma isMaintenanceEfficiency_iff (C : ℝ → ℝ) : IsMaintenanceEfficiency C ↔
    ContinuousOn C (Ici 0) ∧ C 0 = 0 ∧ Tendsto C atTop atTop ∧ ContDiffOn ℝ 2 C (Ioi 0) ∧
    (∀ u ∈ Ioi 0, 0 < deriv C u) ∧ (∀ u ∈ Ioi 0, deriv (deriv C) u < 0) ∧
    Tendsto (deriv C) (𝓝[>] 0) atTop ∧ Tendsto (deriv C) atTop (𝓝 0) := by rfl
private lemma isMaintenanceEfficiency_spec {C : ℝ → ℝ} (hC : IsMaintenanceEfficiency C) :
    DecreasingMarginalSpec (deriv C) ∧ (∀ u ∈ Ioi 0, HasDerivAt C (deriv C u) u) := by
  obtain ⟨_, _, _, hC2, hpos, hneg, h0, hinf⟩ := (isMaintenanceEfficiency_iff C).mp hC
  have hd1 := ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mp hC2).2.2
  exact ⟨⟨hd1.continuousOn, strictAntiOn_of_deriv_neg (convex_Ioi 0) hd1.continuousOn
    (by simpa [isOpen_Ioi.interior_eq] using hneg), hpos, h0, hinf⟩, fun u hu ↦
    ((hC2.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt⟩
/-- `C(u) = u^σ` (`σ ∈ (0, 1)`) satisfies `IsMaintenanceEfficiency`
(`1-5-Instandhaltung.tex:27`). -/
theorem rpow_isMaintenanceEfficiency {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    IsMaintenanceEfficiency (fun u : ℝ ↦ u ^ σ) := by
  rw [isMaintenanceEfficiency_iff]
  have hder u (hu : u ∈ Ioi 0) : deriv (fun v : ℝ ↦ v ^ σ) u = σ * u ^ (σ - 1) :=
    (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).deriv
  refine ⟨(continuous_id.rpow_const fun _ ↦ Or.inr hσ0.le).continuousOn,
    Real.zero_rpow hσ0.ne', tendsto_rpow_atTop hσ0,
    contDiffOn_id.rpow_const_of_ne fun u (h : 0 < u) ↦ h.ne',
    fun u (h : 0 < u) ↦ by rw [hder u h]; exact mul_pos hσ0 (Real.rpow_pos_of_pos h _),
    fun u (hu : u ∈ Ioi 0) ↦ by
      rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) hder),
        ((Real.hasDerivAt_rpow_const (Or.inl hu.ne')).const_mul σ).deriv]
      exact mul_neg_of_pos_of_neg hσ0 (mul_neg_of_neg_of_pos (sub_neg.mpr hσ1)
        (Real.rpow_pos_of_pos hu _)),
    ((tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hσ1)).const_mul_atTop hσ0).congr'
      (eventually_nhdsWithin_of_forall fun u (h : 0 < u) ↦ (hder u h).symm), by
    simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr hσ1)).const_mul σ).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun u h ↦ by rw [hder u h, neg_sub])⟩
/-- Maintenance management problem (`1-5-Instandhaltung.tex`, `(Instand)`). -/
noncomputable def maintenanceProblem (T x₀ ϱ δ α E W : ℝ) (C : ℝ → ℝ) :
    StandardControlProblem ℝ ℝ where
  t₀ := 0; t₁ := T; x₀ := x₀; U := Ici 0; f := fun t x u ↦ -(Real.exp (-ϱ * t) * (E * x - u))
  φ := fun t x u ↦ Real.exp (-α * t) * C (max u 0) - δ * x
  S := fun x ↦ -(Real.exp (-ϱ * T) * W * x)
section
variable (T x₀ ϱ δ α E W : ℝ) (C : ℝ → ℝ)
lemma maintenanceProblem_def : maintenanceProblem T x₀ ϱ δ α E W C = ⟨0, T, x₀, Ici 0,
    (fun t x u ↦ -(Real.exp (-ϱ * t) * (E * x - u))),
    (fun t x u ↦ Real.exp (-α * t) * C (max u 0) - δ * x),
    (fun x ↦ -(Real.exp (-ϱ * T) * W * x))⟩ := by rfl
@[simp] lemma maintenanceProblem_t₀ : (maintenanceProblem T x₀ ϱ δ α E W C).t₀ = 0 := by rfl
@[simp] lemma maintenanceProblem_t₁ : (maintenanceProblem T x₀ ϱ δ α E W C).t₁ = T := by rfl
@[simp] lemma maintenanceProblem_x₀ : (maintenanceProblem T x₀ ϱ δ α E W C).x₀ = x₀ := by rfl
@[simp] lemma maintenanceProblem_U : (maintenanceProblem T x₀ ϱ δ α E W C).U = Ici 0 := by rfl
@[simp] lemma maintenanceProblem_f (t x u : ℝ) : (maintenanceProblem T x₀ ϱ δ α E W C).f t x u =
    -(Real.exp (-ϱ * t) * (E * x - u)) := by rfl
@[simp] lemma maintenanceProblem_φ (t x u : ℝ) : (maintenanceProblem T x₀ ϱ δ α E W C).φ t x u =
    Real.exp (-α * t) * C (max u 0) - δ * x := by rfl
@[simp] lemma maintenanceProblem_S (x : ℝ) : (maintenanceProblem T x₀ ϱ δ α E W C).S x =
    -(Real.exp (-ϱ * T) * W * x) := by rfl
end
/-- Explicit adjoint `p(t)` for the maintenance problem (`1-5-Instandhaltung.tex:56`). -/
noncomputable def maintenanceAdjoint (T ϱ δ E W t : ℝ) : ℝ :=
  W * Real.exp (-(ϱ + δ) * T) * Real.exp (δ * t) +
    (E / (ϱ + δ)) * (Real.exp (-ϱ * t) - Real.exp (-(ϱ + δ) * T) * Real.exp (δ * t))
lemma maintenanceAdjoint_def (T ϱ δ E W : ℝ) : maintenanceAdjoint T ϱ δ E W = fun t ↦
    W * Real.exp (-(ϱ + δ) * T) * Real.exp (δ * t) +
      (E / (ϱ + δ)) * (Real.exp (-ϱ * t) - Real.exp (-(ϱ + δ) * T) * Real.exp (δ * t)) := by rfl
@[simp, grind =] lemma maintenanceAdjoint_apply (T ϱ δ E W t : ℝ) :
    maintenanceAdjoint T ϱ δ E W t = W * Real.exp (-(ϱ + δ) * T) * Real.exp (δ * t) +
      (E / (ϱ + δ)) * (Real.exp (-ϱ * t) - Real.exp (-(ϱ + δ) * T) * Real.exp (δ * t)) := by rfl
/-- `maintenanceAdjoint` solves `p'(t) = δ p(t) - E e^{-ϱ t}`, `p(T) = W e^{-ϱ T}`
(`1-5-Instandhaltung.tex:54`). -/
theorem maintenanceAdjoint_ode {T ϱ δ E W : ℝ} (hϱδ : ϱ + δ ≠ 0) :
    (∀ t : ℝ, HasDerivAt (maintenanceAdjoint T ϱ δ E W)
      (δ * maintenanceAdjoint T ϱ δ E W t - E * Real.exp (-ϱ * t)) t) ∧
    maintenanceAdjoint T ϱ δ E W T = W * Real.exp (-ϱ * T) :=
  ⟨fun t ↦ by
    rw [maintenanceAdjoint_def]; convert ((hd_exp δ t).const_mul (W * Real.exp (-(ϱ + δ) * T))).add
      (((hd_exp (-ϱ) t).sub ((hd_exp δ t).const_mul (Real.exp (-(ϱ + δ) * T)))).const_mul
        (E / (ϱ + δ))) using 1; field_simp [hϱδ]; ring, by
    simp only [maintenanceAdjoint_apply, mul_assoc W, ← Real.exp_add]
    rw [show -(ϱ + δ) * T + δ * T = -ϱ * T from by ring, sub_self, mul_zero, add_zero]⟩
/-- Positivity of `maintenanceAdjoint` on `[0, T]` and `1-5-Instandhaltung.tex:58-60`. -/
theorem maintenanceAdjoint_pos {T ϱ δ E W : ℝ} (hϱ : 0 < ϱ) (hδ : 0 < δ) (hE : 0 < E)
    (hW : 0 < W) {t : ℝ} (htT : t ≤ T) : 0 < maintenanceAdjoint T ϱ δ E W t ∧
    (t < T → Real.exp (-ϱ * t) - Real.exp (-ϱ * T) < Real.exp (-ϱ * t) -
      Real.exp (-(ϱ + δ) * T) * Real.exp (δ * t) ∧ 0 < Real.exp (-ϱ * t) - Real.exp (-ϱ * T)) := by
  have hexp : Real.exp (-(ϱ + δ) * T) * Real.exp (δ * t) =
      Real.exp (-ϱ * T) * Real.exp (-δ * (T - t)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have h1 := Real.exp_le_one_iff.mpr (by nlinarith : -δ * (T - t) ≤ 0)
  have h2 := Real.exp_le_exp.mpr (by nlinarith : -ϱ * T ≤ -ϱ * t)
  have hnn : 0 ≤ Real.exp (-ϱ * t) - Real.exp (-(ϱ + δ) * T) * Real.exp (δ * t) := by
    rw [hexp]; nlinarith [Real.exp_pos (-ϱ * T)]
  refine ⟨by rw [maintenanceAdjoint_apply]; linarith [show 0 < W * Real.exp (-(ϱ + δ) * T) *
      Real.exp (δ * t) by positivity, mul_nonneg (show 0 ≤ E / (ϱ + δ) by positivity) hnn],
    fun hlt ↦ ?_⟩
  have := Real.exp_lt_one_iff.mpr (by nlinarith : -δ * (T - t) < 0)
  rw [hexp]; exact ⟨by nlinarith [Real.exp_pos (-ϱ * T)],
    sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith : -ϱ * T < -ϱ * t))⟩
/-- Shadow-price value at `t = 0` and horizon integrals (`1-5-Instandhaltung.tex:62-66`). -/
theorem maintenanceAdjoint_shadow_price {T ϱ δ E W : ℝ} (hϱ : 0 < ϱ) (hδ : 0 < δ)
    (hWlt : W < E / (ϱ + δ)) : maintenanceAdjoint T ϱ δ E W 0 =
      W * Real.exp (-(ϱ + δ) * T) + (E / (ϱ + δ)) * (1 - Real.exp (-(ϱ + δ) * T)) ∧
    maintenanceAdjoint T ϱ δ E W 0 < E / (ϱ + δ) ∧ (∫ t in (0 : ℝ)..T, E * Real.exp (-(ϱ + δ) * t))
      = (E / (ϱ + δ)) * (1 - Real.exp (-(ϱ + δ) * T)) ∧ Tendsto
      (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, E * Real.exp (-(ϱ + δ) * t)) atTop (𝓝 (E / (ϱ + δ))) := by
  have hϱδ := add_pos hϱ hδ
  have hp0 : maintenanceAdjoint T ϱ δ E W 0 =
      W * Real.exp (-(ϱ + δ) * T) + (E / (ϱ + δ)) * (1 - Real.exp (-(ϱ + δ) * T)) := by simp
  have hint (R : ℝ) : (∫ t in (0 : ℝ)..R, E * Real.exp (-(ϱ + δ) * t)) =
      (E / (ϱ + δ)) * (1 - Real.exp (-(ϱ + δ) * R)) := by
    have hd t (_ : t ∈ uIcc (0 : ℝ) R) : HasDerivAt (fun s ↦ -(E / (ϱ + δ)) *
        Real.exp (-(ϱ + δ) * s)) (E * Real.exp (-(ϱ + δ) * t)) t := by
      convert (hd_exp (-(ϱ + δ)) t).const_mul (-(E / (ϱ + δ))) using 1; field_simp [hϱδ.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero]; ring
  have hlim : Tendsto (fun R : ℝ ↦ (E / (ϱ + δ)) * (1 - Real.exp (-(ϱ + δ) * R)))
      atTop (𝓝 ((E / (ϱ + δ)) * (1 - 0))) := tendsto_const_nhds.mul (tendsto_const_nhds.sub
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hϱδ))))
  rw [sub_zero, mul_one] at hlim
  exact ⟨hp0, by rw [hp0]; nlinarith [Real.exp_pos (-(ϱ + δ) * T)], hint T,
    hlim.congr fun R ↦ (hint R).symm⟩
/-- Optimal maintenance control `u_*(t)` (`1-5-Instandhaltung.tex:51`). -/
noncomputable def maintenanceUStar (T ϱ δ α E W : ℝ) (C : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup {u : ℝ | 0 < u ∧ Real.exp (-(ϱ - α) * t) / maintenanceAdjoint T ϱ δ E W t ≤ deriv C u}
lemma maintenanceUStar_def (T ϱ δ α E W : ℝ) (C : ℝ → ℝ) : maintenanceUStar T ϱ δ α E W C =
    fun t ↦ sSup {u : ℝ | 0 < u ∧
      Real.exp (-(ϱ - α) * t) / maintenanceAdjoint T ϱ δ E W t ≤ deriv C u} := by rfl
@[simp, grind =] lemma maintenanceUStar_apply (T ϱ δ α E W : ℝ) (C : ℝ → ℝ) (t : ℝ) :
    maintenanceUStar T ϱ δ α E W C t = sSup {u : ℝ | 0 < u ∧
      Real.exp (-(ϱ - α) * t) / maintenanceAdjoint T ϱ δ E W t ≤ deriv C u} := by rfl
/-- Optimal state trajectory `x_*(t)` solving `x' = e^{-α t} C(u_*(t)) - δ x`, `x_*(0) = x₀`. -/
noncomputable def maintenanceXStar (T x₀ ϱ δ α E W : ℝ) (C : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-δ * t) * (x₀ + ∫ s in (0 : ℝ)..t,
    Real.exp (δ * s) * (Real.exp (-α * s) * C (maintenanceUStar T ϱ δ α E W C s)))
lemma maintenanceXStar_def (T x₀ ϱ δ α E W : ℝ) (C : ℝ → ℝ) : maintenanceXStar T x₀ ϱ δ α E W C =
    fun t ↦ Real.exp (-δ * t) * (x₀ + ∫ s in (0 : ℝ)..t, Real.exp (δ * s) * (Real.exp (-α * s) *
      C (maintenanceUStar T ϱ δ α E W C s))) := by rfl
@[simp, grind =] lemma maintenanceXStar_apply (T x₀ ϱ δ α E W : ℝ) (C : ℝ → ℝ) (t : ℝ) :
    maintenanceXStar T x₀ ϱ δ α E W C t = Real.exp (-δ * t) * (x₀ + ∫ s in (0 : ℝ)..t,
      Real.exp (δ * s) * (Real.exp (-α * s) * C (maintenanceUStar T ϱ δ α E W C s))) := by rfl
/-- Positivity, implicit optimality equation, and continuity of `maintenanceUStar` on `[0, T]`. -/
theorem maintenanceUStar_props {T ϱ δ α E W : ℝ} {C : ℝ → ℝ} (hϱ : 0 < ϱ) (hδ : 0 < δ)
    (hE : 0 < E) (hW : 0 < W) (hC : IsMaintenanceEfficiency C) :
    let uStar := maintenanceUStar T ϱ δ α E W C; let p := maintenanceAdjoint T ϱ δ E W
    (∀ t ∈ Icc 0 T, 0 < uStar t) ∧ (∀ t ∈ Icc 0 T, deriv C (uStar t) =
      Real.exp (-(ϱ - α) * t) / p t ∧ p t = Real.exp (-(ϱ - α) * t) / deriv C (uStar t)) ∧
    ContinuousOn uStar (Icc 0 T) := by
  intro uStar p; obtain ⟨hspec, _⟩ := isMaintenanceEfficiency_spec hC
  have hp_pos t (ht : t ∈ Icc 0 T) : 0 < p t := (maintenanceAdjoint_pos hϱ hδ hE hW ht.2).1
  have hr_pos t (ht : t ∈ Icc 0 T) := div_pos (Real.exp_pos (-(ϱ - α) * t)) (hp_pos t ht)
  have heq t (ht : t ∈ Icc 0 T) : 0 < uStar t ∧ deriv C (uStar t) = Real.exp (-(ϱ - α) * t) / p t :=
    ⟨(mInv_spec hspec (hr_pos t ht)).1, (mInv_spec hspec (hr_pos t ht)).2.1⟩
  have hp_cont : Continuous p := by simp only [p, maintenanceAdjoint_def]; fun_prop
  exact ⟨fun t ht ↦ (heq t ht).1, fun t ht ↦ ⟨(heq t ht).2,
      by rw [(heq t ht).2, div_div_cancel₀ (Real.exp_pos _).ne']⟩,
    (mInv_props hspec).2.1.comp ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn.div hp_cont.continuousOn
      fun t ht ↦ (hp_pos t ht).ne') hr_pos⟩
/-- **Maintenance management optimality (`1-5-Instandhaltung.tex`)**. -/
theorem maintenance_pmp_and_arrow_optimality {T x₀ ϱ δ α E W : ℝ} {C : ℝ → ℝ} (hT : 0 < T)
    (hx₀ : 0 < x₀) (hϱ : 0 < ϱ) (hδ : 0 < δ) (_hα : 0 < α) (hE : 0 < E) (hW : 0 < W)
    (hWlt : W < E / (ϱ + δ)) (hC : IsMaintenanceEfficiency C) :
    let P := maintenanceProblem T x₀ ϱ δ α E W C; let xStar := maintenanceXStar T x₀ ϱ δ α E W C
    let uStar := maintenanceUStar T ϱ δ α E W C; let p := maintenanceAdjoint T ϱ δ E W
    P.IsAdmissible xStar uStar ∧ (∀ t ∈ Icc 0 T, 0 < xStar t ∧ 0 < uStar t) ∧
    TauCeti.IsPiecewiseC1On p 0 T ∧ p 0 < E / (ϱ + δ) ∧ p T = -gradient P.S (xStar T) ∧
    (∀ t ∈ Icc 0 T, pwDeriv p T t =
      -gradient (fun y ↦ standardPontryagin P.φ P.f t y (uStar t) (p t)) (xStar t)) ∧
    (∀ t ∈ Icc 0 T, ∀ u ∈ P.U, standardPontryagin P.φ P.f t (xStar t) u (p t) ≤
        standardPontryagin P.φ P.f t (xStar t) (uStar t) (p t)) ∧
    P.IsGlobalMin xStar uStar ∧ P.IsStrongLocalMin xStar uStar := by
  intro P xStar uStar p; obtain ⟨hspec, hdiffC⟩ := isMaintenanceEfficiency_spec hC
  obtain ⟨hu_pos, hu_eq, hu_cont⟩ := maintenanceUStar_props hϱ hδ hE hW hC
  obtain ⟨hCc, hC0, _⟩ := (isMaintenanceEfficiency_iff C).mp hC
  have hx_pos t (ht : t ∈ Icc 0 T) : 0 < xStar t := mul_pos (Real.exp_pos _)
    (add_pos_of_pos_of_nonneg hx₀ (intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (nonneg_of_deriv_pos hCc hC0
        hdiffC hspec.2.2.1 (hu_pos s ⟨hs.1, hs.2.trans ht.2⟩).le).1)))
  obtain ⟨hp_der, hp_term⟩ := maintenanceAdjoint_ode (T := T) (E := E) (W := W) (add_pos hϱ hδ).ne'
  obtain ⟨hadm, hp_pc1, hp_trans, hp_pw, hmax_pt, hloc, hglob⟩ := discounted_affine_arrow
    (x₀ := x₀) (E := E) (α := α) (k := 0) (c := δ) (θ := W) (r := 1) (F := C) (S₀ := fun x ↦ W * x)
    (V := univ) (P := P) (xStar := xStar) hT one_pos rfl rfl rfl rfl (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ by dsimp only [P]; simp only [maintenanceProblem_φ]; ring)
    (fun _ ↦ by dsimp only [P]; simp only [maintenanceProblem_S]; ring) hCc hu_cont
    (fun t ht ↦ (hu_pos t ht).le) (funext fun t ↦ by simp [xStar, maintenanceXStar_apply])
    hp_der (by rw [hp_term, mul_comm]) (contDiff_const.mul contDiff_id).contDiffAt
    (by simpa using (hasDerivAt_id (xStar T)).const_mul W) (subset_univ _)
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq (by simp only [smul_eq_mul]; ring)⟩
    (fun _ _ ↦ le_of_eq (by ring)) (fun _ _ _ ↦ mem_univ _) fun t ht u hu ↦
      discounted_marginal_max_u hCc hdiffC hspec.2.1 (maintenanceAdjoint_pos hϱ hδ hE hW ht.2).1
        (hu_pos t ht) (hu_eq t ht).1 hu
  exact ⟨hadm, fun t ht ↦ ⟨hx_pos t ht, hu_pos t ht⟩, hp_pc1,
    (maintenanceAdjoint_shadow_price hϱ hδ hWlt).2.1, hp_trans, hp_pw, hmax_pt, hglob, hloc⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `maintenance_pmp_and_arrow_optimality`
with `T = 1`, `x₀ = 1`, `ϱ = 1`, `δ = 1`, `α = 1`, `E = 4`, `W = 1`, and `C(u) = u ^ (1 / 2)`. -/
theorem maintenance_nonvacuity :
    let C : ℝ → ℝ := fun u ↦ u ^ (1 / 2 : ℝ)
    let P := maintenanceProblem 1 1 1 1 1 4 1 C
    let xStar := maintenanceXStar 1 1 1 1 1 4 1 C
    let uStar := maintenanceUStar 1 1 1 1 4 1 C
    let p := maintenanceAdjoint 1 1 1 4 1
    IsMaintenanceEfficiency C ∧ P.IsAdmissible xStar uStar ∧
    (∀ t ∈ Icc 0 1, 0 < xStar t ∧ 0 < uStar t) ∧ TauCeti.IsPiecewiseC1On p 0 1 ∧
    p 0 < (4 : ℝ) / (1 + 1) ∧ p 1 = -gradient P.S (xStar 1) ∧
    (∀ t ∈ Icc 0 1, pwDeriv p 1 t =
      -gradient (fun y ↦ standardPontryagin P.φ P.f t y (uStar t) (p t)) (xStar t)) ∧
    (∀ t ∈ Icc 0 1, ∀ u ∈ P.U, standardPontryagin P.φ P.f t (xStar t) u (p t) ≤
      standardPontryagin P.φ P.f t (xStar t) (uStar t) (p t)) ∧
    P.IsGlobalMin xStar uStar ∧ P.IsStrongLocalMin xStar uStar :=
  let hC := rpow_isMaintenanceEfficiency (σ := 1 / 2) (by norm_num) (by norm_num)
  ⟨hC, maintenance_pmp_and_arrow_optimality (T := 1) (x₀ := 1) (ϱ := 1) (δ := 1) (α := 1)
    (E := 4) (W := 1) one_pos one_pos one_pos one_pos one_pos (by norm_num) one_pos
    (by norm_num) hC⟩
end Maintenance

section Advertising
/-- Advertising effectiveness conditions (`1-6-Werbestrategien.tex:14-15`). -/
def IsAdvertisingEffectiveness (μ : ℝ → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧ ContinuousOn μ (Ici 0) ∧ μ 0 = 0 ∧ Tendsto μ atTop (𝓝 γ) ∧ ContDiffOn ℝ 1 μ (Ioi 0) ∧
  (∀ u ∈ Ioi 0, 0 < deriv μ u) ∧ StrictAntiOn (deriv μ) (Ioi 0) ∧
  Tendsto (deriv μ) (𝓝[>] 0) atTop ∧ Tendsto (deriv μ) atTop (𝓝 0)
@[simp, grind =] lemma isAdvertisingEffectiveness_iff (μ : ℝ → ℝ) (γ : ℝ) :
    IsAdvertisingEffectiveness μ γ ↔ 0 < γ ∧ ContinuousOn μ (Ici 0) ∧ μ 0 = 0 ∧
      Tendsto μ atTop (𝓝 γ) ∧ ContDiffOn ℝ 1 μ (Ioi 0) ∧ (∀ u ∈ Ioi 0, 0 < deriv μ u) ∧
      StrictAntiOn (deriv μ) (Ioi 0) ∧ Tendsto (deriv μ) (𝓝[>] 0) atTop ∧
      Tendsto (deriv μ) atTop (𝓝 0) := by rfl

private lemma isAdvertisingEffectiveness_spec {μ : ℝ → ℝ} {γ : ℝ}
    (hμ : IsAdvertisingEffectiveness μ γ) : DecreasingMarginalSpec (deriv μ) ∧
    (∀ u ∈ Ioi 0, HasDerivAt μ (deriv μ u) u) ∧
    (∀ u ≥ (0 : ℝ), 0 ≤ μ u ∧ μ u < γ ∧ (0 < u → 0 < μ u)) := by
  obtain ⟨_, hμc, hμ0, hμinf, hμ1, hpos, hanti, h0, hinf⟩ :=
    (isAdvertisingEffectiveness_iff μ γ).mp hμ
  have hd u (hu : u ∈ Ioi 0) : HasDerivAt μ (deriv μ u) u :=
    ((hμ1.differentiableOn one_ne_zero u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have hm : StrictMonoOn μ (Ici 0) := fun a ha b _ hab ↦ by
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope μ (deriv μ) hab
      (hμc.mono fun z hz ↦ ha.trans hz.1) fun z hz ↦ hd z (lt_of_le_of_lt ha hz.1)
    rw [eq_div_iff (sub_pos.mpr hab).ne'] at hsl; nlinarith [hpos c (lt_of_le_of_lt ha hc.1)]
  refine ⟨⟨hμ1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl, hanti, hpos, h0, hinf⟩, hd,
    fun u hu ↦ ?_⟩
  obtain ⟨hnn, hp⟩ := nonneg_of_deriv_pos hμc hμ0 hd hpos hu
  exact ⟨hnn, (hm hu (mem_Ici.mpr (by linarith)) (lt_add_one u)).trans_le (ge_of_tendsto hμinf
    ((eventually_ge_atTop (u + 1)).mono fun z hz ↦ hm.monotoneOn
      (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hz)), hp⟩

/-- `μ_σ(u) = γ u^σ / (1 + u^σ)` (`σ ∈ (0, 1)`, `γ > 0`) satisfies
`IsAdvertisingEffectiveness μ_σ γ` (`1-6-Werbestrategien.tex:16-17`). -/
theorem rpow_isAdvertisingEffectiveness {γ σ : ℝ} (hγ : 0 < γ) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    IsAdvertisingEffectiveness (fun u : ℝ ↦ γ * (u ^ σ / (1 + u ^ σ))) γ := by
  rw [isAdvertisingEffectiveness_iff]
  have hden : ∀ u : ℝ, 0 ≤ u → 0 < 1 + u ^ σ := fun u hu ↦ by linarith [Real.rpow_nonneg hu σ]
  have hder u (hu : u ∈ Ioi 0) : deriv (fun v : ℝ ↦ γ * (v ^ σ / (1 + v ^ σ))) u =
      γ * σ * u ^ (σ - 1) / (1 + u ^ σ) ^ 2 := by
    have hp := Real.hasDerivAt_rpow_const (p := σ) (Or.inl hu.ne')
    convert ((hp.div (hp.const_add 1) (hden u hu.le).ne').const_mul γ).deriv using 1
    field_simp [(hden u hu.le).ne']; ring
  refine ⟨hγ, continuousOn_const.mul (((continuous_id.rpow_const fun _ ↦
    Or.inr hσ0.le).continuousOn).div (continuousOn_const.add (continuous_id.rpow_const fun _ ↦
    Or.inr hσ0.le).continuousOn) fun u hu ↦ (hden u hu).ne'), by simp [Real.zero_rpow hσ0.ne'],
    ?_, contDiffOn_const.mul ((contDiffOn_id.rpow_const_of_ne fun u (h : 0 < u) ↦ h.ne').div
    (contDiffOn_const.add (contDiffOn_id.rpow_const_of_ne fun u (h : 0 < u) ↦ h.ne'))
    fun u (h : 0 < u) ↦ (hden u h.le).ne'), fun u (h : 0 < u) ↦ by rw [hder u h]; positivity,
    fun u (hu : 0 < u) v (hv : 0 < v) huv ↦ ?_, ?_, ?_⟩
  · have ht : Tendsto (fun u : ℝ ↦ γ * (1 / (u ^ (-σ) + 1))) atTop (𝓝 (γ * (1 / (0 + 1)))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.div
        ((tendsto_rpow_neg_atTop hσ0).add tendsto_const_nhds) (by norm_num))
    simpa using ht.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by
      rw [Real.rpow_neg hu.le]; field_simp [(Real.rpow_pos_of_pos hu σ).ne'])
  · rw [hder u hu, hder v hv, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 := Real.rpow_lt_rpow_of_neg hu huv (sub_neg.mpr hσ1)
    have h2 : (1 + u ^ σ) ^ 2 < (1 + v ^ σ) ^ 2 := by
      have := Real.rpow_lt_rpow hu.le huv hσ0
      nlinarith [Real.rpow_pos_of_pos hu σ, Real.rpow_pos_of_pos hv σ]
    gcongr
  · refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_neg_nhdsGT_zero
      (sub_neg.mpr hσ1)).const_mul_atTop (by positivity : 0 < γ * σ / 4))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    rw [hder u hu.1, show γ * σ / 4 * u ^ (σ - 1) = γ * σ * u ^ (σ - 1) / 4 by ring]
    have := Real.rpow_lt_one hu.1.le hu.2 hσ0
    exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hγ.le hσ0.le)
      (Real.rpow_nonneg hu.1.le _)) (pow_pos (hden u hu.1.le) 2)
      (by nlinarith [Real.rpow_nonneg hu.1.le σ])
  · have htop : Tendsto (fun u : ℝ ↦ γ * σ * u ^ (σ - 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr hσ1)).const_mul (γ * σ)).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun u _ ↦ by rw [neg_sub])
    exact squeeze_zero' ((eventually_gt_atTop (0 : ℝ)).mono fun u (h : 0 < u) ↦ by
        rw [hder u h]; positivity)
      ((eventually_gt_atTop (0 : ℝ)).mono fun u (h : 0 < u) ↦ by
        rw [hder u h]; exact div_le_self (mul_nonneg (mul_nonneg hγ.le hσ0.le)
          (Real.rpow_nonneg h.le _)) (by nlinarith [Real.rpow_nonneg h.le σ])) htop

/-- Concave `C¹` salvage-value conditions (`1-6-Werbestrategien.tex:12`). -/
def IsAdvertisingSalvage (S : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 S (Ici 0) ∧ ConcaveOn ℝ (Ici 0) S ∧ S 0 = 0 ∧
  ∀ x ∈ Ici 0, 0 < derivWithin S (Ici 0) x
@[simp, grind =] lemma isAdvertisingSalvage_iff (S : ℝ → ℝ) : IsAdvertisingSalvage S ↔
    ContDiffOn ℝ 1 S (Ici 0) ∧ ConcaveOn ℝ (Ici 0) S ∧ S 0 = 0 ∧
    ∀ x ∈ Ici 0, 0 < derivWithin S (Ici 0) x := by rfl

/-- `S(x) = log (1 + x)` satisfies `IsAdvertisingSalvage` (smooth strictly increasing strictly
concave salvage value with `S(0) = 0`). -/
theorem log_one_add_isAdvertisingSalvage :
    IsAdvertisingSalvage (fun x : ℝ ↦ Real.log (1 + x)) := by
  rw [isAdvertisingSalvage_iff]
  have hpos : ∀ x ∈ Ici (0 : ℝ), 0 < 1 + x := fun x (hx : 0 ≤ x) ↦ by linarith
  refine ⟨(contDiffOn_const.add contDiffOn_id).log fun x hx ↦ (hpos x hx).ne', ?_, by simp,
    fun x hx ↦ ?_⟩
  · simpa [Function.comp_def, FunLike.coe_add, add_comm] using
      (strictConcaveOn_log_Ioi.concaveOn.comp_affineMap
        (AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (1 : ℝ))).subset (s := Ici 0)
        (fun x (hx : 0 ≤ x) ↦ by simpa [FunLike.coe_add] using show 0 < x + 1 by linarith)
        (convex_Ici 0)
  · have hd : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) ((1 + x)⁻¹ * 1) x :=
      (Real.hasDerivAt_log (hpos x hx).ne').comp x ((hasDerivAt_id x).const_add 1)
    rw [mul_one] at hd
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)]
    exact inv_pos.mpr (hpos x hx)

/-- Optimal advertising control problem (`1-6-Werbestrategien.tex`, `(WerbungDGL1)-(WerbungDGL3)`).
-/
noncomputable def advertisingProblem (T x₀ ϱ α δ π : ℝ) (μ S : ℝ → ℝ) :
    StandardControlProblem ℝ ℝ where
  t₀ := 0; t₁ := T; x₀ := x₀; U := Ici 0; f := fun t x u ↦ -(Real.exp (-ϱ * t) * (π * x - u))
  φ := fun _ x u ↦ -(α + δ) * x + δ * x₀ + μ (max u 0); S := fun x ↦ -(Real.exp (-ϱ * T) * S x)
section
variable (T x₀ ϱ α δ π : ℝ) (μ S : ℝ → ℝ)
lemma advertisingProblem_def : advertisingProblem T x₀ ϱ α δ π μ S = ⟨0, T, x₀, Ici 0,
    (fun t x u ↦ -(Real.exp (-ϱ * t) * (π * x - u))),
    (fun _ x u ↦ -(α + δ) * x + δ * x₀ + μ (max u 0)),
    (fun x ↦ -(Real.exp (-ϱ * T) * S x))⟩ := by rfl
@[simp] lemma advertisingProblem_t₀ : (advertisingProblem T x₀ ϱ α δ π μ S).t₀ = 0 := by rfl
@[simp] lemma advertisingProblem_t₁ : (advertisingProblem T x₀ ϱ α δ π μ S).t₁ = T := by rfl
@[simp] lemma advertisingProblem_x₀ : (advertisingProblem T x₀ ϱ α δ π μ S).x₀ = x₀ := by rfl
@[simp] lemma advertisingProblem_U : (advertisingProblem T x₀ ϱ α δ π μ S).U = Ici 0 := by rfl
@[simp] lemma advertisingProblem_f (t x u : ℝ) : (advertisingProblem T x₀ ϱ α δ π μ S).f t x u =
    -(Real.exp (-ϱ * t) * (π * x - u)) := by rfl
@[simp] lemma advertisingProblem_φ (t x u : ℝ) : (advertisingProblem T x₀ ϱ α δ π μ S).φ t x u =
    -(α + δ) * x + δ * x₀ + μ (max u 0) := by rfl
@[simp] lemma advertisingProblem_S (x : ℝ) : (advertisingProblem T x₀ ϱ α δ π μ S).S x =
    -(Real.exp (-ϱ * T) * S x) := by rfl
end

/-- Zero-control awareness trajectory (`1-6-Werbestrategien.tex:26`, `WerbungDGL4`). -/
noncomputable def advertisingZeroControlState (x₀ α δ t : ℝ) : ℝ :=
  (α / (α + δ)) * x₀ * Real.exp (-(α + δ) * t) + (δ / (α + δ)) * x₀
lemma advertisingZeroControlState_def (x₀ α δ : ℝ) : advertisingZeroControlState x₀ α δ =
    fun t ↦ (α / (α + δ)) * x₀ * Real.exp (-(α + δ) * t) + (δ / (α + δ)) * x₀ := by rfl
@[simp, grind =] lemma advertisingZeroControlState_apply (x₀ α δ t : ℝ) :
    advertisingZeroControlState x₀ α δ t =
      (α / (α + δ)) * x₀ * Real.exp (-(α + δ) * t) + (δ / (α + δ)) * x₀ := by rfl

/-- Zero-control ODE solution (`WerbungDGL4`), Ebbinghaus (`δ = 0`), and `α = 0` special cases
(`1-6-Werbestrategien.tex:19-34`). -/
theorem advertising_zero_control_ode {x₀ α δ t : ℝ} (hαδ : α + δ ≠ 0) :
    HasDerivAt (advertisingZeroControlState x₀ α δ)
      (-(α + δ) * advertisingZeroControlState x₀ α δ t + δ * x₀) t ∧
    advertisingZeroControlState x₀ α δ 0 = x₀ ∧
    (α = 0 → advertisingZeroControlState x₀ α δ t = x₀) ∧
    (δ = 0 → advertisingZeroControlState x₀ α δ t = x₀ * Real.exp (-α * t)) := by
  refine ⟨?_, by simp [advertisingZeroControlState_apply]; field_simp [hαδ],
    fun h ↦ by subst h; simp; field_simp [show δ ≠ 0 by simpa using hαδ],
    fun h ↦ by subst h; simp; field_simp [show α ≠ 0 by simpa using hαδ]⟩
  rw [advertisingZeroControlState_def]
  convert ((hd_exp (-(α + δ)) t).const_mul ((α / (α + δ)) * x₀)).add_const
    ((δ / (α + δ)) * x₀) using 1; field_simp [hαδ]; ring

/-- Unlimited fascination limit `δ → ∞` (`1-6-Werbestrategien.tex:35-36`). -/
theorem advertising_zero_control_tendsto_delta {x₀ α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) :
    Tendsto (fun δ : ℝ ↦ advertisingZeroControlState x₀ α δ t) atTop (𝓝 x₀) := by
  have hd : Tendsto (fun δ : ℝ ↦ α / (α + δ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop α tendsto_id)
  have h1 : Tendsto (fun δ : ℝ ↦ (α / (α + δ)) * x₀ * Real.exp (-(α + δ) * t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (f := fun δ : ℝ ↦ (α / (α + δ)) * x₀ * Real.exp (-(α + δ) * t)) ?_
      (by simpa only [zero_mul, norm_zero] using (hd.mul (tendsto_const_nhds (x := x₀))).norm)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ (hδ : 0 < δ)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg hα hδ.le)) ht))
  have h2 : Tendsto (fun δ : ℝ ↦ (δ / (α + δ)) * x₀) atTop (𝓝 ((1 - 0) * x₀)) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hd).mul (tendsto_const_nhds (x := x₀))).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun δ (hδ : 0 < δ) ↦ by
        field_simp [show α + δ ≠ 0 by linarith]; ring)
  rw [sub_zero, one_mul] at h2; simpa [advertisingZeroControlState_def] using h1.add h2

/-- Every admissible trajectory of `advertisingProblem` stays in `[0, 1]`
(`1-6-Werbestrategien.tex:2,10,15`). -/
theorem advertising_admissible_state_bounds {T x₀ ϱ α δ π γ : ℝ} {μ S : ℝ → ℝ}
    (hx₀ : x₀ ∈ Icc 0 1) (_hα : 0 < α) (hδ : 0 < δ) (hγα : γ ≤ α)
    (hμ : IsAdvertisingEffectiveness μ γ) {x u : ℝ → ℝ}
    (hadm : (advertisingProblem T x₀ ϱ α δ π μ S).IsAdmissible x u) :
    ∀ t ∈ Icc 0 T, x t ∈ Icc 0 1 := by
  obtain ⟨hT, hx_pc1, hu_pc, hu_mem, hx0, hx_ode⟩ :=
    (advertisingProblem T x₀ ϱ α δ π μ S |>.isAdmissible_iff x u).mp hadm
  simp only [advertisingProblem_t₀, advertisingProblem_t₁, advertisingProblem_U,
    advertisingProblem_x₀] at hT hx_pc1 hu_pc hu_mem hx0 hx_ode
  obtain ⟨_, _, hμ_bd⟩ := isAdvertisingEffectiveness_spec hμ
  have hμc := (isAdvertisingEffectiveness_iff μ γ).mp hμ |>.2.1
  let e : ℝ → ℝ := fun s ↦ Real.exp ((α + δ) * s)
  have he_pc1 : TauCeti.IsPiecewiseC1On e 0 T :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_const.mul contDiff_id).exp.contDiffOn
  intro t ht
  have hint_z : e t * x t - x₀ = ∫ s in (0 : ℝ)..t, e s * (δ * x₀ + μ (u s)) := by
    rw [show e t * x t - x₀ = ⟪e t, x t⟫_ℝ - ⟪e 0, x 0⟫_ℝ by simp [e, hx0, mul_comm],
      ← intervalIntegral_inner_pwDeriv_eq_sub_of_mem he_pc1 hx_pc1 hT.le
        (left_mem_Icc.mpr hT.le) ht]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hode := hx_ode s hsT
    simp only [advertisingProblem_φ, max_eq_left (show 0 ≤ u s from hu_mem hsT)] at hode
    rw [pwDeriv_eq_of_hasDerivAt hsT.2 (hd_exp (α + δ) s), hode]
    simp only [RCLike.inner_apply, conj_trivial, e]; ring
  have hint_hi : IntervalIntegrable (fun s ↦ (α + δ) * e s) volume 0 t := (continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hint_mid : IntervalIntegrable (fun s ↦ e s * (δ * x₀ + μ (u s))) volume 0 t :=
    ((isPiecewiseContinuousOn_of_continuousOn (Real.continuous_exp.comp (continuous_const.mul
      continuous_id)).continuousOn).smul (hu_pc.comp_continuousOn_of_isClosed
      (continuousOn_const.add hμc) isClosed_Ici hu_mem)).intervalIntegrable hT.le |>.mono_set
      (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT.le ▸ ht))
  have hlo : 0 ≤ e t * x t - x₀ := hint_z ▸ intervalIntegral.integral_nonneg ht.1 fun s hs ↦
    mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg hδ.le hx₀.1)
      (hμ_bd (u s) (hu_mem ⟨hs.1, hs.2.trans ht.2⟩)).1)
  have hhi : e t * x t - x₀ ≤ e t - 1 := by
    have hmono := intervalIntegral.integral_mono_on ht.1 hint_mid hint_hi fun s hs ↦ by
      have hμs := (hμ_bd (u s) (hu_mem ⟨hs.1, hs.2.trans ht.2⟩)).2.1
      exact (mul_le_mul_of_nonneg_left (by nlinarith [hx₀.2]) (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)
    have hftc : ∫ s in (0 : ℝ)..t, (α + δ) * e s = e t - 1 := by
      simpa [e] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd_exp (α + δ) s)
        hint_hi
    linarith [hint_z, hftc]
  have he_pos : 0 < e t := Real.exp_pos _
  exact ⟨nonneg_of_mul_nonneg_right (by linarith [hx₀.1] : 0 ≤ e t * x t) he_pos,
    (mul_le_iff_le_one_right he_pos).mp (by nlinarith [hx₀.2])⟩

/-- Zero-salvage adjoint (`1-6-Werbestrategien.tex:45-46`, `WerbungDGL6`). -/
noncomputable def advertisingZeroScrapAdjoint (T ϱ α δ π t : ℝ) : ℝ :=
  -(π * Real.exp (-ϱ * T) / (α + δ + ϱ)) * Real.exp ((α + δ) * (t - T)) +
    π * Real.exp (-ϱ * t) / (α + δ + ϱ)
lemma advertisingZeroScrapAdjoint_def (T ϱ α δ π : ℝ) :
    advertisingZeroScrapAdjoint T ϱ α δ π = fun t ↦ -(π * Real.exp (-ϱ * T) / (α + δ + ϱ)) *
      Real.exp ((α + δ) * (t - T)) + π * Real.exp (-ϱ * t) / (α + δ + ϱ) := by rfl
@[simp, grind =] lemma advertisingZeroScrapAdjoint_apply (T ϱ α δ π t : ℝ) :
    advertisingZeroScrapAdjoint T ϱ α δ π t = -(π * Real.exp (-ϱ * T) / (α + δ + ϱ)) *
      Real.exp ((α + δ) * (t - T)) + π * Real.exp (-ϱ * t) / (α + δ + ϱ) := by rfl

/-- Marginal threshold `ψ(t)` (`1-6-Werbestrategien.tex:55`, `WerbungDGL8`). -/
noncomputable def advertisingPsi (T α δ π ϱ t : ℝ) : ℝ :=
  (α + δ + ϱ) / (π * (1 - Real.exp ((α + δ + ϱ) * (t - T))))
lemma advertisingPsi_def (T α δ π ϱ : ℝ) : advertisingPsi T α δ π ϱ =
    fun t ↦ (α + δ + ϱ) / (π * (1 - Real.exp ((α + δ + ϱ) * (t - T)))) := by rfl
@[simp, grind =] lemma advertisingPsi_apply (T α δ π ϱ t : ℝ) : advertisingPsi T α δ π ϱ t =
    (α + δ + ϱ) / (π * (1 - Real.exp ((α + δ + ϱ) * (t - T)))) := by rfl

/-- Optimal zero-salvage advertising control `u_*(t)` (`1-6-Werbestrategien.tex:55-61`). -/
noncomputable def advertisingZeroScrapUStar (T ϱ α δ π : ℝ) (μ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < T then sSup {u : ℝ | 0 < u ∧ advertisingPsi T α δ π ϱ t ≤ deriv μ u} else 0
lemma advertisingZeroScrapUStar_def (T ϱ α δ π : ℝ) (μ : ℝ → ℝ) :
    advertisingZeroScrapUStar T ϱ α δ π μ = fun t ↦
      if t < T then sSup {u : ℝ | 0 < u ∧ advertisingPsi T α δ π ϱ t ≤ deriv μ u} else 0 := by rfl
@[simp, grind =] lemma advertisingZeroScrapUStar_apply (T ϱ α δ π : ℝ) (μ : ℝ → ℝ) (t : ℝ) :
    advertisingZeroScrapUStar T ϱ α δ π μ t =
      if t < T then sSup {u : ℝ | 0 < u ∧ advertisingPsi T α δ π ϱ t ≤ deriv μ u} else 0 := by rfl

/-- Optimal zero-salvage state trajectory `x_*(t)`. -/
noncomputable def advertisingZeroScrapXStar (T x₀ ϱ α δ π : ℝ) (μ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(α + δ) * t) * (x₀ + ∫ s in (0 : ℝ)..t, Real.exp ((α + δ) * s) *
    (δ * x₀ + μ (advertisingZeroScrapUStar T ϱ α δ π μ s)))
lemma advertisingZeroScrapXStar_def (T x₀ ϱ α δ π : ℝ) (μ : ℝ → ℝ) :
    advertisingZeroScrapXStar T x₀ ϱ α δ π μ = fun t ↦ Real.exp (-(α + δ) * t) * (x₀ +
      ∫ s in (0 : ℝ)..t, Real.exp ((α + δ) * s) *
        (δ * x₀ + μ (advertisingZeroScrapUStar T ϱ α δ π μ s))) := by rfl
@[simp, grind =] lemma advertisingZeroScrapXStar_apply (T x₀ ϱ α δ π : ℝ) (μ : ℝ → ℝ) (t : ℝ) :
    advertisingZeroScrapXStar T x₀ ϱ α δ π μ t = Real.exp (-(α + δ) * t) * (x₀ +
      ∫ s in (0 : ℝ)..t, Real.exp ((α + δ) * s) *
        (δ * x₀ + μ (advertisingZeroScrapUStar T ϱ α δ π μ s))) := by rfl

/-- Salvage-value adjoint `p(t)` (`1-6-Werbestrategien.tex:73-74`, `WerbungDGL10`). -/
noncomputable def advertisingSalvageAdjoint (T ϱ α δ π θ t : ℝ) : ℝ :=
  (Real.exp (-ϱ * T) * θ - π * Real.exp (-ϱ * T) / (α + δ + ϱ)) *
    Real.exp ((α + δ) * (t - T)) + π * Real.exp (-ϱ * t) / (α + δ + ϱ)
lemma advertisingSalvageAdjoint_def (T ϱ α δ π θ : ℝ) : advertisingSalvageAdjoint T ϱ α δ π θ =
    fun t ↦ (Real.exp (-ϱ * T) * θ - π * Real.exp (-ϱ * T) / (α + δ + ϱ)) *
      Real.exp ((α + δ) * (t - T)) + π * Real.exp (-ϱ * t) / (α + δ + ϱ) := by rfl
@[simp, grind =] lemma advertisingSalvageAdjoint_apply (T ϱ α δ π θ t : ℝ) :
    advertisingSalvageAdjoint T ϱ α δ π θ t =
      (Real.exp (-ϱ * T) * θ - π * Real.exp (-ϱ * T) / (α + δ + ϱ)) *
        Real.exp ((α + δ) * (t - T)) + π * Real.exp (-ϱ * t) / (α + δ + ϱ) := by rfl

/-- Salvage-value control `u_θ(t)` (`1-6-Werbestrategien.tex:76-79`). -/
noncomputable def advertisingSalvageU (T ϱ α δ π θ : ℝ) (μ : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup {u : ℝ | 0 < u ∧
    1 / (advertisingSalvageAdjoint T ϱ α δ π θ t * Real.exp (ϱ * t)) ≤ deriv μ u}
lemma advertisingSalvageU_def (T ϱ α δ π θ : ℝ) (μ : ℝ → ℝ) :
    advertisingSalvageU T ϱ α δ π θ μ = fun t ↦ sSup {u : ℝ | 0 < u ∧
      1 / (advertisingSalvageAdjoint T ϱ α δ π θ t * Real.exp (ϱ * t)) ≤ deriv μ u} := by rfl
@[simp, grind =] lemma advertisingSalvageU_apply (T ϱ α δ π θ : ℝ) (μ : ℝ → ℝ) (t : ℝ) :
    advertisingSalvageU T ϱ α δ π θ μ t = sSup {u : ℝ | 0 < u ∧
      1 / (advertisingSalvageAdjoint T ϱ α δ π θ t * Real.exp (ϱ * t)) ≤ deriv μ u} := by rfl

/-- Salvage-value state trajectory `x_θ(t)` driven by `u_θ`. -/
noncomputable def advertisingSalvageX (T x₀ ϱ α δ π θ : ℝ) (μ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(α + δ) * t) * (x₀ + ∫ s in (0 : ℝ)..t, Real.exp ((α + δ) * s) *
    (δ * x₀ + μ (advertisingSalvageU T ϱ α δ π θ μ s)))
lemma advertisingSalvageX_def (T x₀ ϱ α δ π θ : ℝ) (μ : ℝ → ℝ) :
    advertisingSalvageX T x₀ ϱ α δ π θ μ = fun t ↦ Real.exp (-(α + δ) * t) * (x₀ +
      ∫ s in (0 : ℝ)..t, Real.exp ((α + δ) * s) *
        (δ * x₀ + μ (advertisingSalvageU T ϱ α δ π θ μ s))) := by rfl
@[simp, grind =] lemma advertisingSalvageX_apply (T x₀ ϱ α δ π θ : ℝ) (μ : ℝ → ℝ) (t : ℝ) :
    advertisingSalvageX T x₀ ϱ α δ π θ μ t = Real.exp (-(α + δ) * t) * (x₀ +
      ∫ s in (0 : ℝ)..t, Real.exp ((α + δ) * s) *
        (δ * x₀ + μ (advertisingSalvageU T ϱ α δ π θ μ s))) := by rfl

private lemma advertisingAdjoint_ode_mul {T ϱ α δ π θ : ℝ} (hsum : α + δ + ϱ ≠ 0) :
    let p := advertisingSalvageAdjoint T ϱ α δ π θ
    (∀ t : ℝ, HasDerivAt p ((α + δ) * p t - π * Real.exp (-ϱ * t)) t) ∧
    p T = Real.exp (-ϱ * T) * θ ∧ (∀ t : ℝ, p t * Real.exp (ϱ * t) =
      π / (α + δ + ϱ) * (1 - Real.exp ((α + δ + ϱ) * (t - T))) +
        θ * Real.exp ((α + δ + ϱ) * (t - T))) := by
  intro p
  have hp_eq : p = fun s ↦ (Real.exp (-ϱ * T) * θ - π * Real.exp (-ϱ * T) / (α + δ + ϱ)) *
      Real.exp ((α + δ) * (s - T)) + π / (α + δ + ϱ) * Real.exp (-ϱ * s) :=
    funext fun s ↦ by simp only [p, advertisingSalvageAdjoint_apply]; ring
  refine ⟨fun t ↦ ?_, by simp [p], fun t ↦ ?_⟩
  · have h1 : HasDerivAt (fun s ↦ Real.exp ((α + δ) * (s - T)))
        ((α + δ) * Real.exp ((α + δ) * (t - T))) t := by
      simpa [mul_comm] using (((hasDerivAt_id t).sub_const T).const_mul (α + δ)).exp
    rw [hp_eq]
    convert (h1.const_mul _).add ((hd_exp (-ϱ) t).const_mul _) using 1; field_simp [hsum]; ring
  · have h1 : Real.exp (-ϱ * T) * Real.exp ((α + δ) * (t - T)) * Real.exp (ϱ * t) =
        Real.exp ((α + δ + ϱ) * (t - T)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have h2 : Real.exp (-ϱ * t) * Real.exp (ϱ * t) = 1 := by rw [← Real.exp_add]; simp
    simp only [p, advertisingSalvageAdjoint_apply]
    linear_combination (θ - π / (α + δ + ϱ)) * h1 + (π / (α + δ + ϱ)) * h2

/-- Properties of `advertisingZeroScrapAdjoint`, `advertisingPsi`, and `advertisingZeroScrapUStar`
(`1-6-Werbestrategien.tex:40-61`), giving the true range `[0, u_*(0)]`. -/
theorem advertisingZeroScrap_props {T ϱ α δ π γ : ℝ} {μ : ℝ → ℝ} (hT : 0 < T) (hϱ : 0 < ϱ)
    (hα : 0 < α) (hδ : 0 < δ) (hπ : 0 < π) (hμ : IsAdvertisingEffectiveness μ γ) :
    let p := advertisingZeroScrapAdjoint T ϱ α δ π
    let ψ := advertisingPsi T α δ π ϱ; let uStar := advertisingZeroScrapUStar T ϱ α δ π μ
    (∀ t : ℝ, HasDerivAt p ((α + δ) * p t - π * Real.exp (-ϱ * t)) t) ∧ p T = 0 ∧
    (∀ t < T, 0 < p t ∧ ψ t = 1 / (p t * Real.exp (ϱ * t)) ∧ 0 < ψ t) ∧
    StrictMonoOn ψ (Ico 0 T) ∧ Tendsto ψ (𝓝[<] T) atTop ∧
    ContinuousOn uStar (Icc 0 T) ∧ StrictAntiOn uStar (Icc 0 T) ∧ uStar T = 0 ∧
    (∀ t ∈ Ico 0 T, 0 < uStar t ∧ deriv μ (uStar t) = ψ t) ∧
    uStar '' Icc 0 T = Icc 0 (uStar 0) := by
  intro p ψ uStar; obtain ⟨hspec, _, _⟩ := isAdvertisingEffectiveness_spec hμ
  have hsum : 0 < α + δ + ϱ := by linarith
  have heq0 : p = advertisingSalvageAdjoint T ϱ α δ π 0 := by ext t; simp [p]
  obtain ⟨hp_der, hp_T0, hpe_eq⟩ := advertisingAdjoint_ode_mul (T := T) (θ := 0) hsum.ne'
  rw [← heq0] at hp_der hp_T0 hpe_eq; simp only [mul_zero, zero_mul, add_zero] at hp_T0 hpe_eq
  have hp_lt t (ht : t < T) : 0 < p t ∧ ψ t = 1 / (p t * Real.exp (ϱ * t)) ∧ 0 < ψ t := by
    have hexp := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hsum (sub_neg.mpr ht))
    have hpe : 0 < p t * Real.exp (ϱ * t) := by rw [hpe_eq t]; positivity
    have hψ_eq : ψ t = 1 / (p t * Real.exp (ϱ * t)) := by
      dsimp only [ψ]; rw [advertisingPsi_apply, hpe_eq t]
      field_simp [hsum.ne', hπ.ne', (sub_pos.mpr hexp).ne']
    exact ⟨pos_of_mul_pos_left hpe (Real.exp_pos _).le, hψ_eq,
      div_pos hsum (mul_pos hπ (sub_pos.mpr hexp))⟩
  have hψ_mono : StrictMonoOn ψ (Ico 0 T) := fun s _ t ht hst ↦ div_lt_div_of_pos_left hsum
    (mul_pos hπ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hsum
      (sub_neg.mpr ht.2))))) (mul_lt_mul_of_pos_left (sub_lt_sub_left (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_left (sub_lt_sub_right hst T) hsum)) 1) hπ)
  have hψ_lim : Tendsto ψ (𝓝[<] T) atTop := by
    have hden : Tendsto (fun t ↦ π * (1 - Real.exp ((α + δ + ϱ) * (t - T)))) (𝓝[<] T) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using (by fun_prop : ContinuousAt (fun t ↦
          π * (1 - Real.exp ((α + δ + ϱ) * (t - T)))) T).tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht : t < T) ↦ mul_pos hπ (sub_pos.mpr
          (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hsum (sub_neg.mpr ht))))⟩
    exact ((tendsto_inv_nhdsGT_zero.comp hden).const_mul_atTop hsum).congr
      fun t ↦ by simp [ψ, div_eq_mul_inv]
  have hu_T : uStar T = 0 := by simp [uStar]
  have hu_lt t (ht : t ∈ Ico 0 T) : 0 < uStar t ∧ deriv μ (uStar t) = ψ t := by
    have hsp := mInv_spec hspec (hp_lt t ht.2).2.2
    simp only [uStar, ψ, advertisingZeroScrapUStar_apply, ite_eq_left ht.2]; exact ⟨hsp.1, hsp.2.1⟩
  have hu_anti : StrictAntiOn uStar (Icc 0 T) := fun s hs t ht hst ↦ by
    rcases ht.2.eq_or_lt with heq | htT
    · rw [heq, hu_T]; exact (hu_lt s ⟨hs.1, hst.trans_eq heq⟩).1
    · have hsT : s < T := hst.trans htT
      simp only [uStar, advertisingZeroScrapUStar_apply, ite_eq_left hsT, ite_eq_left htT]
      exact (mInv_props hspec).1 (hp_lt s hsT).2.2 (hp_lt t htT).2.2
        (hψ_mono ⟨hs.1, hsT⟩ ⟨ht.1, htT⟩ hst)
  have hψ_cont : ContinuousOn ψ (Ico 0 T) := continuousOn_const.div (by fun_prop) fun t ht ↦
    mul_ne_zero hπ.ne' (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_pos_of_neg hsum (sub_neg.mpr ht.2)))).ne'
  have hu_cont : ContinuousOn uStar (Icc 0 T) := fun t ht ↦ by
    rcases ht.2.eq_or_lt with heq | htT
    · rw [heq, continuousWithinAt_Icc_iff_Iic hT, ← insert_Iio, continuousWithinAt_insert_self,
        ContinuousWithinAt, hu_T]
      exact ((mInv_props hspec).2.2.comp hψ_lim).congr'
        (eventually_nhdsWithin_of_forall fun s (hs : s < T) ↦ by simp [uStar, ψ, ite_eq_left hs])
    · refine (((mInv_props hspec).2.1.comp hψ_cont fun t ht ↦ (hp_lt t ht.2).2.2).congr
        (fun s hs ↦ by simp [uStar, ψ, ite_eq_left hs.2]) t ⟨ht.1, htT⟩).mono_of_mem_nhdsWithin ?_
      rw [show Ico 0 T = Icc 0 T ∩ Iio T from Set.ext fun x ↦ ⟨fun h ↦ ⟨⟨h.1, h.2.le⟩, h.2⟩,
        fun h ↦ ⟨h.1.1, h.2⟩⟩]; exact inter_mem_nhdsWithin _ (Iio_mem_nhds htT)
  refine ⟨hp_der, hp_T0, hp_lt, hψ_mono, hψ_lim, hu_cont, hu_anti, hu_T, hu_lt, Subset.antisymm
    (fun _ ⟨t, ht, htx⟩ ↦ htx ▸ ⟨hu_T ▸ hu_anti.antitoneOn ht (right_mem_Icc.mpr hT.le) ht.2,
      hu_anti.antitoneOn (left_mem_Icc.mpr hT.le) ht ht.1⟩)
    (hu_T ▸ intermediate_value_Icc' hT.le hu_cont)⟩

/-- **Zero-salvage advertising optimality (`1-6-Werbestrategien.tex:38-61`)**. -/
theorem advertisingZeroScrap_pmp_and_arrow_optimality {T x₀ ϱ α δ π γ : ℝ} {μ : ℝ → ℝ}
    (hT : 0 < T) (hx₀ : x₀ ∈ Icc 0 1) (hϱ : 0 < ϱ) (hα : 0 < α) (hδ : 0 < δ) (hπ : 0 < π)
    (hγα : γ ≤ α) (hμ : IsAdvertisingEffectiveness μ γ) :
    let P := advertisingProblem T x₀ ϱ α δ π μ (fun _ ↦ 0)
    let xStar := advertisingZeroScrapXStar T x₀ ϱ α δ π μ
    let uStar := advertisingZeroScrapUStar T ϱ α δ π μ
    let p := advertisingZeroScrapAdjoint T ϱ α δ π
    P.IsAdmissible xStar uStar ∧ (∀ t ∈ Icc 0 T, xStar t ∈ Icc 0 1) ∧
    TauCeti.IsPiecewiseC1On p 0 T ∧ p T = -gradient P.S (xStar T) ∧
    (∀ t ∈ Icc 0 T, pwDeriv p T t = -gradient
      (fun y ↦ standardPontryagin P.φ P.f t y (uStar t) (p t)) (xStar t)) ∧
    (∀ t ∈ Icc 0 T, ∀ u ∈ P.U, standardPontryagin P.φ P.f t (xStar t) u (p t) ≤
      standardPontryagin P.φ P.f t (xStar t) (uStar t) (p t)) ∧
    P.IsGlobalMin xStar uStar ∧ P.IsStrongLocalMin xStar uStar := by
  intro P xStar uStar p
  obtain ⟨_, hdiffμ, _⟩ := isAdvertisingEffectiveness_spec hμ
  obtain ⟨_, hμc, _, _, _, _, hanti, _, _⟩ := (isAdvertisingEffectiveness_iff μ γ).mp hμ
  obtain ⟨hp_der, hp_T, hp_lt, _, _, hu_cont, hu_anti, hu_T, hu_lt, _⟩ :=
    advertisingZeroScrap_props hT hϱ hα hδ hπ hμ
  obtain ⟨hadm, hp_pc1, hp_trans, hp_pw, hmax, hloc, hglob⟩ := discounted_affine_arrow
    (x₀ := x₀) (E := π) (α := 0) (k := δ * x₀) (c := α + δ) (θ := 0) (r := 1) (F := μ)
    (S₀ := fun _ ↦ 0) (V := univ) (P := P) (xStar := xStar) hT one_pos rfl rfl rfl rfl
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ by
      dsimp only [P]; simp only [advertisingProblem_φ, neg_zero, zero_mul, Real.exp_zero, one_mul]
      ring)
    (fun _ ↦ by dsimp only [P]; simp only [advertisingProblem_S]) hμc hu_cont
    (fun t ht ↦ hu_T ▸ hu_anti.antitoneOn ht (right_mem_Icc.mpr hT.le) ht.2)
    (funext fun t ↦ by simp [xStar, advertisingZeroScrapXStar_apply, add_comm])
    hp_der (hp_T.trans (by simp)) contDiffAt_const (hasDerivAt_const _ _) (subset_univ _)
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩ (fun _ _ ↦ by simp) (fun _ _ _ ↦ mem_univ _)
    fun t ht u hw ↦ ht.2.eq_or_lt.elim (fun h ↦ by
      simpa [h, hp_T, hu_T] using mul_nonneg (Real.exp_pos _).le hw) fun htT ↦ by
      have hsub : deriv μ (uStar t) = Real.exp (-(ϱ - 0) * t) / p t := by
        dsimp only [p]
        rw [(hu_lt t ⟨ht.1, htT⟩).2, (hp_lt t htT).2.1, sub_zero,
          show -ϱ * t = -(ϱ * t) by ring, Real.exp_neg]; field_simp [(hp_lt t htT).1.ne']
      exact discounted_marginal_max_u hμc hdiffμ hanti (hp_lt t htT).1
        (hu_lt t ⟨ht.1, htT⟩).1 hsub hw
  exact ⟨hadm, advertising_admissible_state_bounds hx₀ hα hδ hγα hμ hadm, hp_pc1, hp_trans,
    hp_pw, hmax, hglob, hloc⟩

/-- **Refutation and sharp repair of `1-6-Werbestrategien.tex:61`**:
`1-6-Werbestrategien.tex:61` asserts `u_*(t) ∈ [0, 1)` on `[0, T]`, which is false whenever
`ψ(0) < μ'(1)`. We exhibit an explicit globally optimal witness with `1 < u_*(0)`, prove such
`π > 0` exists for every valid `(T, x₀, ϱ, α, δ, γ, μ)`, and give the sharp range `[0, u_*(0)]`. -/
theorem advertisingZeroScrap_l61_erratum :
    (let μ₀ : ℝ → ℝ := fun u ↦ 1 * (u ^ (1 / 2 : ℝ) / (1 + u ^ (1 / 2 : ℝ)))
     let P₀ := advertisingProblem 1 (1 / 2) 1 1 1 50 μ₀ (fun _ ↦ 0)
     let x₀ := advertisingZeroScrapXStar 1 (1 / 2) 1 1 1 50 μ₀
     let u₀ := advertisingZeroScrapUStar 1 1 1 1 50 μ₀
     IsAdvertisingEffectiveness μ₀ 1 ∧ P₀.IsGlobalMin x₀ u₀ ∧ 1 < u₀ 0 ∧
       ¬ (∀ t ∈ Icc 0 1, u₀ t ∈ Ico 0 1)) ∧
    (∀ {T x₀ ϱ α δ γ : ℝ} {μ : ℝ → ℝ}, 0 < T → x₀ ∈ Icc 0 1 → 0 < ϱ → 0 < α → 0 < δ → γ ≤ α →
      IsAdvertisingEffectiveness μ γ →
      ∃ π > 0, (advertisingProblem T x₀ ϱ α δ π μ (fun _ ↦ 0)).IsGlobalMin
          (advertisingZeroScrapXStar T x₀ ϱ α δ π μ) (advertisingZeroScrapUStar T ϱ α δ π μ) ∧
        1 < advertisingZeroScrapUStar T ϱ α δ π μ 0 ∧
        ¬ (∀ t ∈ Icc 0 T, advertisingZeroScrapUStar T ϱ α δ π μ t ∈ Ico 0 1)) ∧
    (∀ {T ϱ α δ π γ : ℝ} {μ : ℝ → ℝ}, 0 < T → 0 < ϱ → 0 < α → 0 < δ → 0 < π →
      IsAdvertisingEffectiveness μ γ → advertisingZeroScrapUStar T ϱ α δ π μ '' Icc 0 T =
        Icc 0 (advertisingZeroScrapUStar T ϱ α δ π μ 0)) := by
  have hgt {T ϱ α δ π γ : ℝ} {μ : ℝ → ℝ} (hT : 0 < T) (hϱ : 0 < ϱ) (hα : 0 < α) (hδ : 0 < δ)
      (hπ : 0 < π) (hμ : IsAdvertisingEffectiveness μ γ) (hlt : advertisingPsi T α δ π ϱ 0 <
        deriv μ 1) : 1 < advertisingZeroScrapUStar T ϱ α δ π μ 0 ∧
      ¬ (∀ t ∈ Icc 0 T, advertisingZeroScrapUStar T ϱ α δ π μ t ∈ Ico 0 1) := by
    obtain ⟨hspec, _, _⟩ := isAdvertisingEffectiveness_spec hμ
    have hψ_pos := (advertisingZeroScrap_props hT hϱ hα hδ hπ hμ).2.2.1 0 hT |>.2.2
    have hu_gt : 1 < advertisingZeroScrapUStar T ϱ α δ π μ 0 := by
      rw [advertisingZeroScrapUStar_apply, ite_eq_left hT]
      exact ((mInv_spec hspec (hψ_pos.trans hlt)).2.2 1 one_pos rfl).symm ▸
        (mInv_props hspec).1 hψ_pos (hψ_pos.trans hlt) hlt
    exact ⟨hu_gt, fun h ↦ (h 0 (left_mem_Icc.mpr hT.le)).2.not_ge hu_gt.le⟩
  refine ⟨?_, ?_, fun hT hϱ hα hδ hπ hμ ↦
    (advertisingZeroScrap_props hT hϱ hα hδ hπ hμ).2.2.2.2.2.2.2.2.2⟩
  · intro μ₀ P₀ x₀ u₀
    have hμ₀ :=
      rpow_isAdvertisingEffectiveness (γ := 1) (σ := 1 / 2) one_pos (by norm_num) (by norm_num)
    have hder1 : deriv μ₀ 1 = 1 / 8 := by
      have hp : HasDerivAt (fun v : ℝ ↦ v ^ (1 / 2 : ℝ)) (1 / 2) 1 := by
        simpa using Real.hasDerivAt_rpow_const (x := 1) (p := 1 / 2) (Or.inl one_ne_zero)
      simpa [μ₀] using (((hp.div (hp.const_add 1) (by norm_num)).const_mul (1 : ℝ)).deriv).trans
        (by norm_num)
    have hinv : Real.exp (-3) < 1 / 4 := by
      have : (4 : ℝ) < Real.exp 3 := by
        linarith [Real.add_one_lt_exp (show (3 : ℝ) ≠ 0 by norm_num)]
      rw [Real.exp_neg]; exact (inv_lt_comm₀ (by positivity) (by positivity)).mp (by linarith)
    have hψ0_lt : advertisingPsi 1 1 1 50 1 0 < deriv μ₀ 1 := by
      rw [advertisingPsi_apply, hder1, show (1 + 1 + 1 : ℝ) * (0 - 1) = -3 by norm_num]
      exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
    have hg := hgt one_pos one_pos one_pos one_pos (by norm_num) hμ₀ hψ0_lt
    exact ⟨hμ₀, (advertisingZeroScrap_pmp_and_arrow_optimality (x₀ := 1 / 2) one_pos (by norm_num)
      one_pos one_pos one_pos (by norm_num) le_rfl hμ₀).2.2.2.2.2.2.1, hg.1, hg.2⟩
  · intro T x₀ ϱ α δ γ μ hT hx₀ hϱ hα hδ hγα hμ
    obtain ⟨hspec, _, _⟩ := isAdvertisingEffectiveness_spec hμ
    have hd : 0 < 1 - Real.exp ((α + δ + ϱ) * (0 - T)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have hd1 : 0 < deriv μ 1 := hspec.2.2.1 1 one_pos
    let π := 2 * (α + δ + ϱ) / (deriv μ 1 * (1 - Real.exp ((α + δ + ϱ) * (0 - T))))
    have hπ : 0 < π := by positivity
    have hψ_lt : advertisingPsi T α δ π ϱ 0 < deriv μ 1 := by
      have heq : advertisingPsi T α δ π ϱ 0 = deriv μ 1 / 2 := by
        simp only [advertisingPsi_apply, π]
        field_simp [hd1.ne', hd.ne', (by linarith : α + δ + ϱ ≠ 0)]
      exact heq ▸ half_lt_self hd1
    have hg := hgt hT hϱ hα hδ hπ hμ hψ_lt
    exact ⟨π, hπ, (advertisingZeroScrap_pmp_and_arrow_optimality hT hx₀ hϱ hα hδ hπ hγα
      hμ).2.2.2.2.2.2.1, hg.1, hg.2⟩

private lemma advertisingSalvage_pair_props {T x₀ ϱ α δ π γ θ : ℝ} {μ S : ℝ → ℝ}
    (hT : 0 < T) (hx₀ : x₀ ∈ Icc 0 1) (hϱ : 0 < ϱ) (hα : 0 < α) (hδ : 0 < δ) (hπ : 0 < π)
    (hγα : γ ≤ α) (hμ : IsAdvertisingEffectiveness μ γ) (hθ : 0 < θ) :
    let P := advertisingProblem T x₀ ϱ α δ π μ S; let p := advertisingSalvageAdjoint T ϱ α δ π θ
    let u := advertisingSalvageU T ϱ α δ π θ μ; let x := advertisingSalvageX T x₀ ϱ α δ π θ μ
    (∀ t : ℝ, HasDerivAt p ((α + δ) * p t - π * Real.exp (-ϱ * t)) t) ∧
    p T = Real.exp (-ϱ * T) * θ ∧
    (∀ t ≤ T, min (π / (α + δ + ϱ)) θ ≤ p t * Real.exp (ϱ * t) ∧ 0 < p t) ∧
    ContinuousOn u (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, 0 < u t ∧ deriv μ (u t) = 1 / (p t * Real.exp (ϱ * t))) ∧
    P.IsAdmissible x u ∧ (∀ t ∈ Icc 0 T, x t ∈ Icc 0 1) ∧ 0 < x T := by
  intro P p u x; obtain ⟨hspec, _, hμ_bd⟩ := isAdvertisingEffectiveness_spec hμ
  have hμc := (isAdvertisingEffectiveness_iff μ γ).mp hμ |>.2.1
  have hsum : 0 < α + δ + ϱ := by linarith
  obtain ⟨hp_der, hp_T, hpe_eq⟩ := advertisingAdjoint_ode_mul (T := T) (θ := θ) hsum.ne'
  have hpe_lb t (ht : t ≤ T) : min (π / (α + δ + ϱ)) θ ≤ p t * Real.exp (ϱ * t) ∧ 0 < p t := by
    have he1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hsum.le (sub_nonpos.mpr ht))
    have he0 : 0 < Real.exp ((α + δ + ϱ) * (t - T)) := Real.exp_pos _
    have hlb : min (π / (α + δ + ϱ)) θ ≤ p t * Real.exp (ϱ * t) := by
      rw [hpe_eq t]
      nlinarith [min_le_left (π / (α + δ + ϱ)) θ, min_le_right (π / (α + δ + ϱ)) θ]
    exact ⟨hlb, pos_of_mul_pos_left ((lt_min (div_pos hπ hsum) hθ).trans_le hlb)
      (Real.exp_pos _).le⟩
  have hr_pos t (ht : t ∈ Icc 0 T) : 0 < 1 / (p t * Real.exp (ϱ * t)) :=
    div_pos one_pos (mul_pos (hpe_lb t ht.2).2 (Real.exp_pos _))
  have hp_cont : Continuous p := by simp only [p, advertisingSalvageAdjoint_def]; fun_prop
  have hu_cont : ContinuousOn u (Icc 0 T) := (mInv_props hspec).2.1.comp (continuousOn_const.div
    (hp_cont.continuousOn.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn)
    fun t ht ↦ (mul_pos (hpe_lb t ht.2).2 (Real.exp_pos _)).ne') hr_pos
  have hu_eq t (ht : t ∈ Icc 0 T) : 0 < u t ∧ deriv μ (u t) = 1 / (p t * Real.exp (ϱ * t)) :=
    ⟨(mInv_spec hspec (hr_pos t ht)).1, (mInv_spec hspec (hr_pos t ht)).2.1⟩
  have hb_cont : ContinuousOn (fun t ↦ δ * x₀ + μ (u t)) (Icc 0 T) :=
    continuousOn_const.add (hμc.comp hu_cont fun t ht ↦ (hu_eq t ht).1.le)
  obtain ⟨hx_pc1, hx_zero, hx_pw⟩ := linear_forcing_ode_sol (x₀ := x₀)
    (b := fun t ↦ δ * x₀ + μ (u t)) hT hb_cont
  rw [← advertisingSalvageX_def T x₀ ϱ α δ π θ μ] at hx_pc1 hx_zero hx_pw
  have hadm : P.IsAdmissible x u := (P.isAdmissible_iff _ _).mpr ⟨hT, hx_pc1,
    isPiecewiseContinuousOn_of_continuousOn hu_cont, fun t ht ↦ (hu_eq t ht).1.le, hx_zero,
    fun t ht ↦ by
      simp only [P, advertisingProblem_t₁, advertisingProblem_φ]
      rw [hx_pw t ht, max_eq_left (hu_eq t ht).1.le]; ring⟩
  have hpos_s s (hs : s ∈ Icc 0 T) : 0 < Real.exp ((α + δ) * s) * (δ * x₀ + μ (u s)) :=
    mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos (mul_nonneg hδ.le hx₀.1)
      ((hμ_bd (u s) (hu_eq s hs).1.le).2.2 (hu_eq s hs).1))
  have hint_pos : 0 < ∫ s in (0 : ℝ)..T, Real.exp ((α + δ) * s) * (δ * x₀ + μ (u s)) :=
    intervalIntegral.integral_pos hT ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn.mul hb_cont)
      (fun s hs ↦ (hpos_s s (Ioc_subset_Icc_self hs)).le)
      ⟨T / 2, ⟨by linarith, by linarith⟩, hpos_s (T / 2) ⟨by linarith, by linarith⟩⟩
  exact ⟨hp_der, hp_T, hpe_lb, hu_cont, hu_eq, hadm,
    advertising_admissible_state_bounds hx₀ hα hδ hγα hμ hadm,
    mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos hx₀.1 hint_pos)⟩

/-- Existence of a fixed point `θ = S'(x_θ(T)) ∈ [S'(1), S'(0)]` for the salvage-value model
(`1-6-Werbestrategien.tex:66-81`). -/
theorem advertisingSalvage_exists_fixedPoint {T x₀ ϱ α δ π γ : ℝ} {μ S : ℝ → ℝ}
    (hT : 0 < T) (hx₀ : x₀ ∈ Icc 0 1) (hϱ : 0 < ϱ) (hα : 0 < α) (hδ : 0 < δ) (hπ : 0 < π)
    (hγα : γ ≤ α) (hμ : IsAdvertisingEffectiveness μ γ) (hS : IsAdvertisingSalvage S) :
    ∃ θ ∈ Icc (derivWithin S (Ici 0) 1) (derivWithin S (Ici 0) 0),
      0 < θ ∧ advertisingSalvageX T x₀ ϱ α δ π θ μ T ∈ Ioc 0 1 ∧
      deriv S (advertisingSalvageX T x₀ ϱ α δ π θ μ T) = θ := by
  obtain ⟨hspec, _, _⟩ := isAdvertisingEffectiveness_spec hμ
  have hμc := (isAdvertisingEffectiveness_iff μ γ).mp hμ |>.2.1
  rw [isAdvertisingSalvage_iff] at hS; obtain ⟨hSc, hSconv, _, hSpos⟩ := hS
  obtain ⟨_, hSanti⟩ := concaveOn_derivWithin_subgradient hSc hSconv
  let a : ℝ := derivWithin S (Ici 0) 1; let b : ℝ := derivWithin S (Ici 0) 0
  have ha : 0 < a := hSpos 1 (by norm_num)
  have hab : a ≤ b :=
    hSanti (by norm_num : (0 : ℝ) ∈ Ici 0) (by norm_num : (1 : ℝ) ∈ Ici 0) zero_le_one
  have hden_pos q (hq : q ∈ Icc a b ×ˢ Icc 0 T) :
      0 < advertisingSalvageAdjoint T ϱ α δ π q.1 q.2 * Real.exp (ϱ * q.2) :=
    (lt_min (div_pos hπ (by linarith)) (ha.trans_le hq.1.1)).trans_le
      ((advertisingSalvage_pair_props (S := S) hT hx₀ hϱ hα hδ hπ hγα hμ
        (ha.trans_le hq.1.1)).2.2.1 q.2 hq.2.2).1
  have hu_joint : ContinuousOn (fun q : ℝ × ℝ ↦ advertisingSalvageU T ϱ α δ π q.1 μ q.2)
      (Icc a b ×ˢ Icc 0 T) := (mInv_props hspec).2.1.comp (continuousOn_const.div
    (by simp_rw [advertisingSalvageAdjoint_apply]; fun_prop) fun q hq ↦ (hden_pos q hq).ne')
    fun q hq ↦ div_pos one_pos (hden_pos q hq)
  let g : ℝ × ℝ → ℝ := fun q ↦ Real.exp ((α + δ) * q.2) *
    (δ * x₀ + μ (advertisingSalvageU T ϱ α δ π q.1 μ q.2))
  have hg_cont : ContinuousOn g (Icc a b ×ˢ Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul
      (continuousOn_const.add (hμc.comp hu_joint fun q hq ↦
        (mInv_spec hspec (div_pos one_pos (hden_pos q hq))).1.le))
  let clθ (θ : ℝ) : ℝ := min (max θ a) b; let cls (s : ℝ) : ℝ := min (max s 0) T
  have hg₁ : Continuous (fun q : ℝ × ℝ ↦ g (clθ q.1, cls q.2)) := hg_cont.comp_continuous
    (((continuous_fst.max continuous_const).min continuous_const).prodMk
      ((continuous_snd.max continuous_const).min continuous_const)) fun q ↦
      ⟨⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩,
       ⟨le_min (le_max_right _ _) hT.le, min_le_right _ _⟩⟩
  have hi : Continuous fun θ ↦ ∫ s in (0 : ℝ)..T, g (clθ θ, cls s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ s ↦ g (clθ θ, cls s)) hg₁ 0 T
  have hx_cont : ContinuousOn (fun θ ↦ advertisingSalvageX T x₀ ϱ α δ π θ μ T) (Icc a b) :=
    ((continuousOn_const (c := Real.exp (-(α + δ) * T))).mul
      ((continuousOn_const (c := x₀)).add hi.continuousOn)).congr fun θ hθ ↦ by
      simp only [advertisingSalvageX_apply]; congr 2
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hT.le] at hs
        simp [g, clθ, cls, max_eq_left hθ.1, min_eq_left hθ.2, max_eq_left hs.1, min_eq_left hs.2]
  have hmem θ (hθ : θ ∈ Icc a b) : advertisingSalvageX T x₀ ϱ α δ π θ μ T ∈ Ioc 0 1 :=
    let pr := advertisingSalvage_pair_props (S := S) hT hx₀ hϱ hα hδ hπ hγα hμ (ha.trans_le hθ.1)
    ⟨pr.2.2.2.2.2.2.2, (pr.2.2.2.2.2.2.1 T (right_mem_Icc.mpr hT.le)).2⟩
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc' hab (((hSc.continuousOn_derivWithin
      (uniqueDiffOn_Ici 0) le_rfl).comp hx_cont fun θ hθ ↦ (hmem θ hθ).1.le).sub continuousOn_id)
    ⟨sub_nonpos.mpr (hSanti (by norm_num : (0 : ℝ) ∈ Ici 0)
      (hmem b ⟨hab, le_rfl⟩).1.le (hmem b ⟨hab, le_rfl⟩).1.le),
     sub_nonneg.mpr (hSanti (hmem a ⟨le_rfl, hab⟩).1.le
      (by norm_num : (1 : ℝ) ∈ Ici 0) (hmem a ⟨le_rfl, hab⟩).2)⟩
  have hxT := hmem θ hθ_mem
  have hder : deriv S (advertisingSalvageX T x₀ ϱ α δ π θ μ T) =
      derivWithin S (Ici 0) (advertisingSalvageX T x₀ ϱ α δ π θ μ T) :=
    ((hSc.contDiffAt (Ici_mem_nhds hxT.1)).differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt
      |>.derivWithin (uniqueDiffOn_Ici 0 _ hxT.1.le) |>.symm
  exact ⟨θ, hθ_mem, ha.trans_le hθ_mem.1, hxT, hder.trans (sub_eq_zero.mp hθ_eq)⟩

/-- **Salvage-value advertising optimality (`1-6-Werbestrategien.tex:62-84`)**. -/
theorem advertisingSalvage_pmp_and_arrow_optimality {T x₀ ϱ α δ π γ θ : ℝ} {μ S : ℝ → ℝ}
    (hT : 0 < T) (hx₀ : x₀ ∈ Icc 0 1) (hϱ : 0 < ϱ) (hα : 0 < α) (hδ : 0 < δ) (hπ : 0 < π)
    (hγα : γ ≤ α) (hμ : IsAdvertisingEffectiveness μ γ) (hS : IsAdvertisingSalvage S)
    (hθ : 0 < θ) (hfp : deriv S (advertisingSalvageX T x₀ ϱ α δ π θ μ T) = θ) :
    let P := advertisingProblem T x₀ ϱ α δ π μ S; let xStar := advertisingSalvageX T x₀ ϱ α δ π θ μ
    let uStar := advertisingSalvageU T ϱ α δ π θ μ; let p := advertisingSalvageAdjoint T ϱ α δ π θ
    P.IsAdmissible xStar uStar ∧ (∀ t ∈ Icc 0 T, xStar t ∈ Icc 0 1) ∧ 0 < xStar T ∧
    ContinuousOn uStar (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, 0 < uStar t ∧ deriv μ (uStar t) = 1 / (p t * Real.exp (ϱ * t))) ∧
    (0 < uStar T ∧ deriv μ (uStar T) = 1 / deriv S (xStar T)) ∧
    TauCeti.IsPiecewiseC1On p 0 T ∧ p T = -gradient P.S (xStar T) ∧
    (∀ t ∈ Icc 0 T, pwDeriv p T t = -gradient
      (fun y ↦ standardPontryagin P.φ P.f t y (uStar t) (p t)) (xStar t)) ∧
    (∀ t ∈ Icc 0 T, ∀ u ∈ P.U, standardPontryagin P.φ P.f t (xStar t) u (p t) ≤
      standardPontryagin P.φ P.f t (xStar t) (uStar t) (p t)) ∧
    P.IsStrongLocalMin xStar uStar ∧ P.IsGlobalMin xStar uStar := by
  intro P xStar uStar p
  obtain ⟨_, hdiffμ, _⟩ := isAdvertisingEffectiveness_spec hμ
  obtain ⟨_, hμc, _, _, _, _, hanti, _, _⟩ := (isAdvertisingEffectiveness_iff μ γ).mp hμ
  rw [isAdvertisingSalvage_iff] at hS; obtain ⟨hSc, hSconv, _, _⟩ := hS
  obtain ⟨hp_der, hp_T, hpe_lb, hu_cont, hu_eq, _, _, hxT_pos⟩ :=
    advertisingSalvage_pair_props (S := S) hT hx₀ hϱ hα hδ hπ hγα hμ hθ
  have huT := hu_eq T (right_mem_Icc.mpr hT.le)
  have hderT : deriv μ (uStar T) = 1 / deriv S (xStar T) := by
    rw [huT.2, hp_T, hfp, mul_assoc, mul_comm θ, ← mul_assoc, ← Real.exp_add]; simp
  have hS_c1_S : ContDiffAt ℝ 1 S (xStar T) := hSc.contDiffAt (Ici_mem_nhds hxT_pos)
  have hS_der : HasDerivAt S θ (xStar T) := hfp ▸ (hS_c1_S.differentiableAt one_ne_zero).hasDerivAt
  obtain ⟨hadm, hp_pc1, hp_trans, hp_pw, hmax, hloc, hglob⟩ := discounted_affine_arrow
    (x₀ := x₀) (E := π) (α := 0) (k := δ * x₀) (c := α + δ) (θ := θ) (r := xStar T) (F := μ)
    (S₀ := S) (V := Ici 0) (P := P) (xStar := xStar) hT hxT_pos rfl rfl rfl rfl
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ by
      dsimp only [P]; simp only [advertisingProblem_φ, neg_zero, zero_mul, Real.exp_zero, one_mul]
      ring)
    (fun _ ↦ by dsimp only [P]; simp only [advertisingProblem_S]) hμc hu_cont
    (fun t ht ↦ (hu_eq t ht).1.le)
    (funext fun t ↦ by simp [xStar, advertisingSalvageX_apply, add_comm]) hp_der hp_T hS_c1_S
    hS_der (fun y hy ↦ by rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy; change 0 ≤ y; linarith)
    hSconv (fun z hz ↦ by
      have hsub := (concaveOn_derivWithin_subgradient hSc hSconv).1 (xStar T) hxT_pos.le z hz
      rwa [hS_der.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 _ hxT_pos.le)] at hsub)
    (fun _ _ hx ↦ (advertising_admissible_state_bounds hx₀ hα hδ hγα hμ hx T
      (right_mem_Icc.mpr hT.le)).1) fun t ht _ hw ↦ by
        have hsub : deriv μ (uStar t) = Real.exp (-(ϱ - 0) * t) / p t := by
          dsimp only [p]
          rw [(hu_eq t ht).2, sub_zero, show -ϱ * t = -(ϱ * t) by ring, Real.exp_neg]
          field_simp [(hpe_lb t ht.2).2.ne']
        exact discounted_marginal_max_u hμc hdiffμ hanti (hpe_lb t ht.2).2
          (hu_eq t ht).1 hsub hw
  exact ⟨hadm, advertising_admissible_state_bounds hx₀ hα hδ hγα hμ hadm, hxT_pos, hu_cont,
    hu_eq, ⟨huT.1, hderT⟩, hp_pc1, hp_trans, hp_pw, hmax, hloc, hglob⟩

/-- Combined existential optimality for the salvage-value advertising problem
(`1-6-Werbestrategien.tex:62-84`), eliminating the fixed-point parameter `θ` via
`advertisingSalvage_exists_fixedPoint` and `advertisingSalvage_pmp_and_arrow_optimality`. -/
theorem advertisingSalvage_exists_optimal {T x₀ ϱ α δ π γ : ℝ} {μ S : ℝ → ℝ}
    (hT : 0 < T) (hx₀ : x₀ ∈ Icc 0 1) (hϱ : 0 < ϱ) (hα : 0 < α) (hδ : 0 < δ) (hπ : 0 < π)
    (hγα : γ ≤ α) (hμ : IsAdvertisingEffectiveness μ γ) (hS : IsAdvertisingSalvage S) :
    ∃ θ : ℝ, 0 < θ ∧ deriv S (advertisingSalvageX T x₀ ϱ α δ π θ μ T) = θ ∧
      (advertisingProblem T x₀ ϱ α δ π μ S).IsAdmissible
        (advertisingSalvageX T x₀ ϱ α δ π θ μ) (advertisingSalvageU T ϱ α δ π θ μ) ∧
      (∀ t ∈ Icc 0 T, advertisingSalvageX T x₀ ϱ α δ π θ μ t ∈ Icc 0 1) ∧
      0 < advertisingSalvageX T x₀ ϱ α δ π θ μ T ∧
      ContinuousOn (advertisingSalvageU T ϱ α δ π θ μ) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, 0 < advertisingSalvageU T ϱ α δ π θ μ t ∧
        deriv μ (advertisingSalvageU T ϱ α δ π θ μ t) =
          1 / (advertisingSalvageAdjoint T ϱ α δ π θ t * Real.exp (ϱ * t))) ∧
      (0 < advertisingSalvageU T ϱ α δ π θ μ T ∧
        deriv μ (advertisingSalvageU T ϱ α δ π θ μ T) =
          1 / deriv S (advertisingSalvageX T x₀ ϱ α δ π θ μ T)) ∧
      (advertisingProblem T x₀ ϱ α δ π μ S).IsStrongLocalMin
        (advertisingSalvageX T x₀ ϱ α δ π θ μ) (advertisingSalvageU T ϱ α δ π θ μ) ∧
      (advertisingProblem T x₀ ϱ α δ π μ S).IsGlobalMin
        (advertisingSalvageX T x₀ ϱ α δ π θ μ) (advertisingSalvageU T ϱ α δ π θ μ) := by
  obtain ⟨θ, _, hθ, _, hfp⟩ :=
    advertisingSalvage_exists_fixedPoint (S := S) hT hx₀ hϱ hα hδ hπ hγα hμ hS
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _, _, _, h11, h12⟩ :=
    advertisingSalvage_pmp_and_arrow_optimality hT hx₀ hϱ hα hδ hπ hγα hμ hS hθ hfp
  exact ⟨θ, hθ, hfp, h1, h2, h3, h4, h5, h6, h11, h12⟩

/-- Unconditional non-degenerate joint-hypothesis witness for
`advertisingSalvage_exists_fixedPoint`, `advertisingSalvage_exists_optimal`, and
`advertisingSalvage_pmp_and_arrow_optimality` with `T = 1`, `x₀ = 1 / 2`, `ϱ = 1`, `α = 1`,
`δ = 1`, `π = 1`, `γ = 1`, `μ(u) = u ^ (1 / 2) / (1 + u ^ (1 / 2))`, and
`S(x) = log (1 + x)`. -/
theorem advertisingSalvage_nonvacuity :
    let μ : ℝ → ℝ := fun u ↦ 1 * (u ^ (1 / 2 : ℝ) / (1 + u ^ (1 / 2 : ℝ)))
    let S : ℝ → ℝ := fun x ↦ Real.log (1 + x)
    IsAdvertisingEffectiveness μ 1 ∧ IsAdvertisingSalvage S ∧
    (∃ θ ∈ Icc (derivWithin S (Ici 0) 1) (derivWithin S (Ici 0) 0),
      0 < θ ∧ advertisingSalvageX 1 (1 / 2) 1 1 1 1 θ μ 1 ∈ Ioc 0 1 ∧
      deriv S (advertisingSalvageX 1 (1 / 2) 1 1 1 1 θ μ 1) = θ) ∧
    (∃ θ : ℝ, 0 < θ ∧ deriv S (advertisingSalvageX 1 (1 / 2) 1 1 1 1 θ μ 1) = θ ∧
      (advertisingProblem 1 (1 / 2) 1 1 1 1 μ S).IsGlobalMin
        (advertisingSalvageX 1 (1 / 2) 1 1 1 1 θ μ)
        (advertisingSalvageU 1 1 1 1 1 θ μ) ∧
      (advertisingProblem 1 (1 / 2) 1 1 1 1 μ S).IsStrongLocalMin
        (advertisingSalvageX 1 (1 / 2) 1 1 1 1 θ μ)
        (advertisingSalvageU 1 1 1 1 1 θ μ)) := by
  have hμ :=
    rpow_isAdvertisingEffectiveness (γ := 1) (σ := 1 / 2) one_pos (by norm_num) (by norm_num)
  have hS := log_one_add_isAdvertisingSalvage
  have hx₀ : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨θ, hθ, hfp, _, _, _, _, _, _, hloc, hglob⟩ :=
    advertisingSalvage_exists_optimal (S := _) one_pos hx₀ one_pos one_pos one_pos one_pos
      le_rfl hμ hS
  exact ⟨hμ, hS,
    advertisingSalvage_exists_fixedPoint (S := _) one_pos hx₀ one_pos one_pos one_pos one_pos
      le_rfl hμ hS,
    ⟨θ, hθ, hfp, hglob, hloc⟩⟩
end Advertising
end Papers.arxiv_2503_07134
