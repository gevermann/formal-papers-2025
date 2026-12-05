module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Puntini, "Instability of the
   halocline at the North Pole", arXiv:2509.21378 (v3), https://arxiv.org/abs/2509.21378.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2509_21378.VorticityAndMeans

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Implicit Depth Coordinate and Mean Eulerian Velocities

Formalizes the Eulerian mean-flow analysis originally presented in Subsection 2.5
(`\eqref{eulerian}`–`main.tex:688`) of `arXiv:2509.21378v1` (condensed out of
`new2.tex` in `arXiv:2509.21378v3`) for the exact three-layer
flow fields of Christian Puntini, *"Instability of the halocline at the North Pole"*.

## Main declarations
* `HaloclineWaveParams.depthRelation`, `HaloclineWaveParams.existsUnique_depthProfile`,
  `HaloclineWaveParams.implicitDepth`, `HaloclineWaveParams.hasDerivAt_implicitDepth_phase` —
  implicit depth coordinate $S(z_0, \Theta)$ solving `\eqref{4.11 d0}` on the non-degenerate
  domain above the wave crest.
* `HaloclineWaveParams.eulerianHorizontalMap`, `HaloclineWaveParams.eulerianLabelMap`,
  `HaloclineWaveParams.hasDerivAt_eulerianHorizontalMap`,
  `HaloclineWaveParams.eulerianPeriodAvg_eq_wavelengthAvg`,
  `HaloclineWaveParams.eulerianTimeAvg_eq_wavelengthAvg`,
  `HaloclineWaveParams.eulerianSpatialAvg_eq_wavelengthAvg`,
  `HaloclineWaveParams.upperMap_eulerianLabel` — invertible fixed-depth Eulerian slice map
  $q \mapsto x(q, 0, S(z_0, k q), 0)$ and change of variables from fixed-$x$ time-averaging or
  fixed-$t$ spatial wavelength-averaging to Lagrangian averaging over $q \in [0, L]$.
* `HaloclineWaveParams.eulerianMean_halocline`, `HaloclineWaveParams.eulerianMean_upper`,
  `HaloclineWaveParams.eulerianTimeAvg_halocline`, `HaloclineWaveParams.eulerianTimeAvg_upper`,
  `HaloclineWaveParams.eulerianSpatialAvg_upper` — mean Eulerian velocities at fixed depth $z_0$
  in $\mathscr{H}(t)$ and $\mathscr{M}(t)$ (`\eqref{eulerian}`, `main.tex:686`).

## Source correspondence
* Retained from `main.tex` (`arXiv:2509.21378v1`), Subsection 2.5
  (valid unconditionally for the shared `v1`/`v3` flows `haloclineMap` and `upperMap`):
  - `\eqref{4.11 d0}`: `depthRelation`, `existsUnique_depthProfile`, `implicitDepth`,
    `hasDerivAt_implicitDepth_phase`.
  - `\eqref{eulerian}`: `eulerianTimeAvg_eq_wavelengthAvg`, `eulerianMean_halocline`,
    `eulerianTimeAvg_halocline`.
  - `main.tex:686`: `eulerianMean_upper`, `eulerianTimeAvg_upper`, `eulerianSpatialAvg_upper`,
    `upperMap_eulerianLabel`.

## Source notes
None in the Eulerian mean-flow statements formalized here.
-/

public noncomputable section
namespace Papers.arxiv_2509_21378
namespace HaloclineWaveParams

/-! ### 1. Implicit depth coordinate $S(z_0, \Theta)$ and Eulerian mean velocities
(`\eqref{eulerian}`–`main.tex:688`) -/

/-- Vertical coordinate function $s \mapsto -d_0 + s - a e^{-ms}\cos\Theta$. -/
def depthRelation (p : HaloclineWaveParams) (Θ s : ℝ) : ℝ :=
  -p.d₀ + s - p.a * Real.exp (-p.m * s) * Real.cos Θ

lemma depthRelation_def (p : HaloclineWaveParams) (Θ s : ℝ) :
    p.depthRelation Θ s = -p.d₀ + s - p.a * Real.exp (-p.m * s) * Real.cos Θ := by rfl

/-- Derivative of `depthRelation Θ` with respect to $s$. -/
theorem hasDerivAt_depthRelation_s (p : HaloclineWaveParams) (Θ s : ℝ) :
    HasDerivAt (p.depthRelation Θ) (1 + p.m * p.a * Real.exp (-p.m * s) * Real.cos Θ) s := by
  have hfn : p.depthRelation Θ = fun s' ↦ -p.d₀ + s' - p.a * Real.exp (-p.m * s') * Real.cos Θ := by
    ext s'; exact p.depthRelation_def Θ s'
  rw [hfn]
  have he := hasDerivAt_exp_neg_m p.m s
  refine (((hasDerivAt_id s).const_add (-p.d₀)).sub
    ((he.const_mul p.a).mul_const (Real.cos Θ))).congr_deriv ?_
  ring

/-- Non-degeneracy $\Delta(s) > 0$ implies $1 + m a e^{-ms}\cos\Theta > 0$
for every phase $\Theta$. -/
theorem one_add_steepness_cos_pos (p : HaloclineWaveParams) {s : ℝ}
    (hs : p.IsNondegenerate s) (Θ : ℝ) :
    0 < 1 + p.m * p.a * Real.exp (-p.m * s) * Real.cos Θ := by
  have hlt := (p.isNondegenerate_iff_steepness_lt_one s).mp hs
  have hpos : 0 < p.m * p.a * Real.exp (-p.m * s) :=
    mul_pos (mul_pos p.hm p.ha) (Real.exp_pos _)
  have hcos : -1 ≤ Real.cos Θ := Real.neg_one_le_cos Θ
  nlinarith

/-- Non-degeneracy $\Delta(s) > 0$ is upward-closed in $s$. -/
theorem isNondegenerate_mono (p : HaloclineWaveParams) {s₀ s : ℝ}
    (hs₀ : p.IsNondegenerate s₀) (hle : s₀ ≤ s) :
    p.IsNondegenerate s := by
  rw [isNondegenerate_iff_steepness_lt_one] at hs₀ ⊢
  have hexp : Real.exp (-p.m * s) ≤ Real.exp (-p.m * s₀) :=
    Real.exp_le_exp.mpr (by nlinarith [p.hm])
  have hma : 0 ≤ p.m * p.a := le_of_lt (mul_pos p.hm p.ha)
  nlinarith

/-- On $[s_0, \infty)$ with $\Delta(s_0) > 0$, `depthRelation Θ` is strictly increasing. -/
theorem depthRelation_strictMonoOn (p : HaloclineWaveParams) {s₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀) (Θ : ℝ) :
    StrictMonoOn (p.depthRelation Θ) (Set.Ici s₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici s₀)
    (fun s _ ↦ (p.hasDerivAt_depthRelation_s Θ s).continuousAt.continuousWithinAt) ?_
  intro s hs
  rw [interior_Ici, Set.mem_Ioi] at hs
  rw [(p.hasDerivAt_depthRelation_s Θ s).deriv]
  exact p.one_add_steepness_cos_pos (p.isNondegenerate_mono hs₀ (le_of_lt hs)) Θ

/-- Existence and uniqueness of the implicit depth coordinate $s = S(z_0, \Theta) \ge s_0$
solving $z_0 = -d_0 + s - a e^{-ms}\cos\Theta$ above the wave crest
$z_0 \ge -d_0 + s_0 + a e^{-m s_0}$. -/
theorem existsUnique_depthProfile (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀) (Θ : ℝ) :
    ∃! s : ℝ, s₀ ≤ s ∧ p.depthRelation Θ s = z₀ := by
  set s_hi := max s₀ (z₀ + p.d₀ + p.a * Real.exp (-p.m * s₀))
  have hle : s₀ ≤ s_hi := le_max_left _ _
  have hcont : ContinuousOn (p.depthRelation Θ) (Set.Icc s₀ s_hi) :=
    fun s _ ↦ (p.hasDerivAt_depthRelation_s Θ s).continuousAt.continuousWithinAt
  have h_low : p.depthRelation Θ s₀ ≤ z₀ := by
    rw [depthRelation_def]
    have hae : 0 ≤ p.a * Real.exp (-p.m * s₀) := mul_nonneg (le_of_lt p.ha) (Real.exp_nonneg _)
    have hcos : -1 ≤ Real.cos Θ := Real.neg_one_le_cos Θ
    nlinarith
  have h_high : z₀ ≤ p.depthRelation Θ s_hi := by
    rw [depthRelation_def]
    have hexp : Real.exp (-p.m * s_hi) ≤ Real.exp (-p.m * s₀) :=
      Real.exp_le_exp.mpr (by nlinarith [p.hm, hle])
    have hcos : Real.cos Θ ≤ 1 := Real.cos_le_one Θ
    have hs1 : z₀ + p.d₀ + p.a * Real.exp (-p.m * s₀) ≤ s_hi := le_max_right _ _
    have hae_le : p.a * Real.exp (-p.m * s_hi) ≤ p.a * Real.exp (-p.m * s₀) :=
      mul_le_mul_of_nonneg_left hexp (le_of_lt p.ha)
    have hae_nonneg : 0 ≤ p.a * Real.exp (-p.m * s_hi) :=
      mul_nonneg (le_of_lt p.ha) (Real.exp_nonneg _)
    nlinarith
  obtain ⟨s, hs_mem, hs⟩ := intermediate_value_Icc hle hcont ⟨h_low, h_high⟩
  refine ⟨s, ⟨hs_mem.1, hs⟩, ?_⟩
  rintro s' ⟨hs'0, hs'⟩
  exact (p.depthRelation_strictMonoOn hs₀ Θ).injOn hs'0 hs_mem.1 (hs'.trans hs.symm)

/-- Implicit depth coordinate $s = S(z_0, \Theta)$ solving
$z_0 = -d_0 + s - a e^{-ms}\cos\Theta$. -/
def implicitDepth (p : HaloclineWaveParams) (s₀ z₀ Θ : ℝ) : ℝ :=
  by
    classical
    exact if h : ∃ s : ℝ, s₀ ≤ s ∧ p.depthRelation Θ s = z₀ then
      Classical.choose h
    else
      s₀

theorem implicitDepth_spec (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀) (Θ : ℝ) :
    s₀ ≤ p.implicitDepth s₀ z₀ Θ ∧ p.depthRelation Θ (p.implicitDepth s₀ z₀ Θ) = z₀ := by
  have hex := (p.existsUnique_depthProfile hs₀ hz₀ Θ).exists
  unfold implicitDepth
  split_ifs
  exact Classical.choose_spec hex

theorem implicitDepth_isNondegenerate (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀) (Θ : ℝ) :
    p.IsNondegenerate (p.implicitDepth s₀ z₀ Θ) :=
  p.isNondegenerate_mono hs₀ (p.implicitDepth_spec hs₀ hz₀ Θ).1

theorem implicitDepth_periodic (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀) (Θ : ℝ) :
    p.implicitDepth s₀ z₀ (Θ + 2 * Real.pi) = p.implicitDepth s₀ z₀ Θ := by
  have h1 := p.implicitDepth_spec hs₀ hz₀ (Θ + 2 * Real.pi)
  have h2 : p.depthRelation Θ (p.implicitDepth s₀ z₀ (Θ + 2 * Real.pi)) = z₀ := by
    have heq := h1.2
    rw [depthRelation_def, Real.cos_add_two_pi, ← depthRelation_def] at heq
    exact heq
  exact (p.existsUnique_depthProfile hs₀ hz₀ Θ).unique ⟨h1.1, h2⟩
    (p.implicitDepth_spec hs₀ hz₀ Θ)

private lemma continuous_depthRelation_phase (p : HaloclineWaveParams) (s : ℝ) :
    Continuous (fun Θ ↦ p.depthRelation Θ s) := by
  have hfn : (fun Θ ↦ p.depthRelation Θ s) =
      fun Θ ↦ -p.d₀ + s - p.a * Real.exp (-p.m * s) * Real.cos Θ := by
    ext Θ; exact p.depthRelation_def Θ s
  rw [hfn]
  fun_prop

private lemma continuous_implicitDepth (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀) :
    Continuous (p.implicitDepth s₀ z₀) := by
  rw [Metric.continuous_iff]
  intro Θ ε hε
  set S := p.implicitDepth s₀ z₀
  set s := S Θ
  have hs_spec := p.implicitDepth_spec hs₀ hz₀ Θ
  have hmono := p.depthRelation_strictMonoOn hs₀
  by_cases heq : s = s₀
  · set s₂ := s₀ + ε / 2
    have hs₀_lt : s₀ < s₂ := by dsimp [s₂]; linarith
    have hz_lt : z₀ < p.depthRelation Θ s₂ := by
      rw [← hs_spec.2]
      change p.depthRelation Θ s < p.depthRelation Θ s₂
      rw [heq]
      exact (hmono Θ) le_rfl (le_of_lt hs₀_lt) hs₀_lt
    have hcont₂ := (p.continuous_depthRelation_phase s₂).continuousAt (x := Θ)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont₂ (p.depthRelation Θ s₂ - z₀)
      (sub_pos.mpr hz_lt)
    refine ⟨δ, hδ, fun Θ' hΘ' ↦ ?_⟩
    have hspec' := p.implicitDepth_spec hs₀ hz₀ Θ'
    have hdist₂ : |p.depthRelation Θ' s₂ - p.depthRelation Θ s₂| < p.depthRelation Θ s₂ - z₀ :=
      hball hΘ'
    have hlt₂ : p.depthRelation Θ' (S Θ') < p.depthRelation Θ' s₂ := by
      rw [hspec'.2]
      linarith [(abs_lt.mp hdist₂).1]
    have hs'_lt : S Θ' < s₂ := by
      by_contra hge
      push Not at hge
      exact not_lt.mpr ((hmono Θ').monotoneOn (le_of_lt hs₀_lt) hspec'.1 hge) hlt₂
    dsimp [s₂] at hs'_lt
    rw [Real.dist_eq, heq, abs_lt]
    constructor <;> linarith [hspec'.1]
  · have hs₀_lt_s : s₀ < s := lt_of_le_of_ne hs_spec.1 (Ne.symm heq)
    set s₁ := max s₀ (s - ε / 2)
    set s₂ := s + ε / 2
    have hs₁_ge : s₀ ≤ s₁ := le_max_left _ _
    have hs₁_lt : s₁ < s := max_lt hs₀_lt_s (by linarith)
    have hs₂_gt : s < s₂ := by dsimp [s₂]; linarith
    have hz_gt₁ : p.depthRelation Θ s₁ < z₀ := by
      rw [← hs_spec.2]
      exact (hmono Θ) hs₁_ge hs_spec.1 hs₁_lt
    have hz_lt₂ : z₀ < p.depthRelation Θ s₂ := by
      rw [← hs_spec.2]
      exact (hmono Θ) hs_spec.1 (le_of_lt (lt_trans hs₀_lt_s hs₂_gt)) hs₂_gt
    have hcont₁ := (p.continuous_depthRelation_phase s₁).continuousAt (x := Θ)
    have hcont₂ := (p.continuous_depthRelation_phase s₂).continuousAt (x := Θ)
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hcont₁ (z₀ - p.depthRelation Θ s₁)
      (sub_pos.mpr hz_gt₁)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hcont₂ (p.depthRelation Θ s₂ - z₀)
      (sub_pos.mpr hz_lt₂)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun Θ' hΘ' ↦ ?_⟩
    have hspec' := p.implicitDepth_spec hs₀ hz₀ Θ'
    have h1 : p.depthRelation Θ' s₁ < p.depthRelation Θ' (S Θ') := by
      rw [hspec'.2]
      have := (abs_lt.mp (hball₁ (lt_of_lt_of_le hΘ' (min_le_left _ _)))).2
      linarith
    have h2 : p.depthRelation Θ' (S Θ') < p.depthRelation Θ' s₂ := by
      rw [hspec'.2]
      have := (abs_lt.mp (hball₂ (lt_of_lt_of_le hΘ' (min_le_right _ _)))).1
      linarith
    have hs₁_lt' : s₁ < S Θ' := by
      by_contra hle
      push Not at hle
      exact not_lt.mpr ((hmono Θ').monotoneOn hspec'.1 hs₁_ge hle) h1
    have hs₂_gt' : S Θ' < s₂ := by
      by_contra hge
      push Not at hge
      exact not_lt.mpr ((hmono Θ').monotoneOn
        (le_of_lt (lt_trans hs₀_lt_s hs₂_gt)) hspec'.1 hge) h2
    have hs₁_ge2 : s - ε / 2 ≤ s₁ := le_max_right _ _
    dsimp [s₂] at hs₂_gt'
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- Implicit derivative of $S(z_0, \Theta)$ with respect to $\Theta$:
$\frac{\partial S}{\partial \Theta} =
-\frac{a e^{-mS} \sin\Theta}{1 + m a e^{-mS}\cos\Theta}$. -/
theorem hasDerivAt_implicitDepth_phase (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀) (Θ : ℝ) :
    HasDerivAt (p.implicitDepth s₀ z₀)
      (-(p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ Θ) * Real.sin Θ) /
        (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ Θ) * Real.cos Θ))
      Θ := by
  set S := p.implicitDepth s₀ z₀
  set s := S Θ
  set g_exp : ℝ → ℝ :=
    Function.update (slope (fun x ↦ Real.exp (-p.m * x)) s) s (-p.m * Real.exp (-p.m * s))
  have hg_exp_eq : ∀ u : ℝ, Real.exp (-p.m * u) - Real.exp (-p.m * s) = g_exp u * (u - s) := by
    intro u
    by_cases hu : u = s
    · subst hu; simp
    · simp only [g_exp, Function.update_of_ne hu, slope_def_field]
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hu)]
  have hg_exp_cont : ContinuousAt g_exp s :=
    continuousAt_update_same.mpr (hasDerivAt_exp_neg_m p.m s).tendsto_slope
  have hS_cont : ContinuousAt S Θ := (p.continuous_implicitDepth hs₀ hz₀).continuousAt
  set denom : ℝ → ℝ := fun Θ' ↦ 1 - p.a * g_exp (S Θ') * Real.cos Θ'
  have hdenom_cont : ContinuousAt denom Θ := by
    dsimp [denom]
    fun_prop
  set D := 1 + p.m * p.a * Real.exp (-p.m * s) * Real.cos Θ
  have hdenom_at : denom Θ = D := by
    dsimp [denom, g_exp, s, D]
    simp only [Function.update_self]
    ring
  have hD_pos : 0 < D :=
    p.one_add_steepness_cos_pos (p.implicitDepth_isNondegenerate hs₀ hz₀ Θ) Θ
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hslope_eq : ∀ᶠ Θ' in nhdsWithin Θ {Θ}ᶜ,
      slope S Θ Θ' = (p.a * Real.exp (-p.m * s) * slope Real.cos Θ Θ') / denom Θ' := by
    have hev_ne : ∀ᶠ Θ' in nhdsWithin Θ {Θ}ᶜ, Θ' ≠ Θ := eventually_nhdsWithin_of_forall fun _ h ↦ h
    have hev_den : ∀ᶠ Θ' in nhdsWithin Θ {Θ}ᶜ, denom Θ' ≠ 0 := by
      have : ∀ᶠ Θ' in nhds Θ, denom Θ' ≠ 0 := hdenom_cont.eventually_ne (hdenom_at ▸ hD_ne)
      exact eventually_nhdsWithin_of_eventually_nhds this
    filter_upwards [hev_ne, hev_den] with Θ' hΘ' hden'
    have hrel' := (p.implicitDepth_spec hs₀ hz₀ Θ').2
    have hrel := (p.implicitDepth_spec hs₀ hz₀ Θ).2
    rw [depthRelation_def] at hrel' hrel
    have hdiff : denom Θ' * (S Θ' - s) =
        p.a * Real.exp (-p.m * s) * (Real.cos Θ' - Real.cos Θ) := by
      have hsub : (-p.d₀ + S Θ' - p.a * Real.exp (-p.m * S Θ') * Real.cos Θ') -
          (-p.d₀ + s - p.a * Real.exp (-p.m * s) * Real.cos Θ) = 0 := by linarith
      have hexp' := hg_exp_eq (S Θ')
      dsimp [denom]
      linear_combination hsub + p.a * Real.cos Θ' * hexp'
    rw [slope_def_field, slope_def_field]
    apply mul_right_cancel₀ (mul_ne_zero hden' (sub_ne_zero.mpr hΘ'))
    calc (S Θ' - s) / (Θ' - Θ) * (denom Θ' * (Θ' - Θ))
        = denom Θ' * ((S Θ' - s) / (Θ' - Θ) * (Θ' - Θ)) := by ring
      _ = denom Θ' * (S Θ' - s) := by rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hΘ')]
      _ = p.a * Real.exp (-p.m * s) * (Real.cos Θ' - Real.cos Θ) := hdiff
      _ = p.a * Real.exp (-p.m * s) * ((Real.cos Θ' - Real.cos Θ) / (Θ' - Θ) * (Θ' - Θ)) := by
          rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hΘ')]
      _ = (p.a * Real.exp (-p.m * s) * ((Real.cos Θ' - Real.cos Θ) / (Θ' - Θ)) / denom Θ' *
            denom Θ') * (Θ' - Θ) := by rw [div_mul_cancel₀ _ hden']; ring
      _ = p.a * Real.exp (-p.m * s) * ((Real.cos Θ' - Real.cos Θ) / (Θ' - Θ)) / denom Θ' *
            (denom Θ' * (Θ' - Θ)) := by ring
  rw [hasDerivAt_iff_tendsto_slope]
  refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hslope_eq) ?_
  have hcos_tend : Filter.Tendsto (slope Real.cos Θ) (nhdsWithin Θ {Θ}ᶜ) (nhds (-Real.sin Θ)) :=
    (Real.hasDerivAt_cos Θ).tendsto_slope
  have hden_tend : Filter.Tendsto denom (nhdsWithin Θ {Θ}ᶜ) (nhds D) :=
    hdenom_at ▸ hdenom_cont.continuousWithinAt
  have hlim : Filter.Tendsto
      (fun x ↦ p.a * Real.exp (-p.m * s) * slope Real.cos Θ x / denom x)
      (nhdsWithin Θ {Θ}ᶜ) (nhds (p.a * Real.exp (-p.m * s) * (-Real.sin Θ) / D)) :=
    (tendsto_const_nhds.mul hcos_tend).div hden_tend hD_ne
  convert hlim using 2
  ring

/-- Derivative of the horizontal Eulerian map $q \mapsto x(q, 0, S(z_0, k q), 0)$ along a constant
depth slice $z = z_0$ at $t = 0$:
$\frac{dx}{dq} = \frac{1 - m^2 a^2 e^{-2mS}}{1 + m a e^{-mS}\cos(kq)}$. -/
theorem hasDerivAt_eulerianHorizontalMap (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀) (q : ℝ) :
    HasDerivAt (fun q' ↦ p.haloclineMap q' 0 (p.implicitDepth s₀ z₀ (p.k * q')) 0 0)
      (p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
        (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
          Real.cos (p.k * q)))
      q := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  set S_q : ℝ → ℝ := fun q' ↦ p.implicitDepth s₀ z₀ (p.k * q')
  have hkq : HasDerivAt (fun q' ↦ p.k * q') p.k q := by
    simpa using (hasDerivAt_id q).const_mul p.k
  have hSq : HasDerivAt S_q
      (-(p.k * p.a * Real.exp (-p.m * S_q q) * Real.sin (p.k * q)) /
        (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) q := by
    refine ((p.hasDerivAt_implicitDepth_phase hs₀ hz₀ (p.k * q)).comp q hkq).congr_deriv ?_
    ring
  have hexp : HasDerivAt (fun q' ↦ Real.exp (-p.m * S_q q'))
      (-p.m * Real.exp (-p.m * S_q q) *
        (-(p.k * p.a * Real.exp (-p.m * S_q q) * Real.sin (p.k * q)) /
          (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q)))) q :=
    (hasDerivAt_exp_neg_m p.m (S_q q)).comp q hSq
  have hfn : (fun q' ↦ p.haloclineMap q' 0 (p.implicitDepth s₀ z₀ (p.k * q')) 0 0) =
      fun q' ↦ q' - p.b * Real.exp (-p.m * S_q q') * Real.sin (p.k * q') := by
    ext q'
    dsimp [S_q]
    rw [haloclineMap_zero, phase_def]
    ring_nf
  rw [hfn]
  have hprod := (hexp.const_mul p.b).mul hkq.sin
  refine ((hasDerivAt_id q).sub hprod).congr_deriv ?_
  set s := S_q q
  set D := 1 + p.m * p.a * Real.exp (-p.m * s) * Real.cos (p.k * q)
  have hD : D ≠ 0 :=
    ne_of_gt (p.one_add_steepness_cos_pos (p.implicitDepth_isNondegenerate hs₀ hz₀ (p.k * q)) _)
  have htrig := Real.sin_sq_add_cos_sq (p.k * q)
  have hexp2 : Real.exp (-2 * p.m * s) = Real.exp (-p.m * s) ^ 2 := by
    rw [show -2 * p.m * s = (-p.m * s) + (-p.m * s) by ring, Real.exp_add, sq]
  rw [jacobianDet_def, hexp2]
  have hb := p.b_mul_k_eq
  apply mul_right_cancel₀ hD
  calc (1 - (p.b * (-p.m * Real.exp (-p.m * s) *
          (-(p.k * p.a * Real.exp (-p.m * s) * Real.sin (p.k * q)) / D)) * Real.sin (p.k * q) +
        p.b * Real.exp (-p.m * s) * (Real.cos (p.k * q) * p.k))) * D
      = D - p.m * (p.b * p.k) * p.a * Real.exp (-p.m * s) ^ 2 * Real.sin (p.k * q) ^ 2 / D * D -
          (p.b * p.k) * Real.exp (-p.m * s) * Real.cos (p.k * q) * D := by ring
    _ = D - p.m * (p.m * p.a) * p.a * Real.exp (-p.m * s) ^ 2 * Real.sin (p.k * q) ^ 2 -
          (p.m * p.a) * Real.exp (-p.m * s) * Real.cos (p.k * q) * D := by
        rw [div_mul_cancel₀ _ hD, hb]
    _ = 1 - p.m ^ 2 * p.a ^ 2 * Real.exp (-p.m * s) ^ 2 := by
        dsimp [D]
        linear_combination -p.m ^ 2 * p.a ^ 2 * Real.exp (-p.m * s) ^ 2 * htrig
    _ = (1 - p.m ^ 2 * p.a ^ 2 * Real.exp (-p.m * s) ^ 2) / D * D := by
        rw [div_mul_cancel₀ _ hD]

/-- Mean Eulerian velocity in the halocline layer $\mathscr{H}(t)$ at a fixed depth $z_0$
(written as the wavelength-averaged flux along $z = z_0$ at $t = 0$ via $x'(q)\,dq$). -/
theorem eulerianMean_halocline (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀) (i : Fin 3) :
    (p.wavelength)⁻¹ * ∫ q in (0 : ℝ)..p.wavelength,
      p.haloclineVelocity q (p.implicitDepth s₀ z₀ (p.k * q)) 0 i *
        (p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
          (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
            Real.cos (p.k * q))) =
    match i with
      | 0 => -(p.m ^ 2 * p.a ^ 2 * p.c / p.wavelength) *
          ∫ q in (0 : ℝ)..p.wavelength,
            Real.exp (-2 * p.m * p.implicitDepth s₀ z₀ (p.k * q))
      | 1 => (p.f * p.m * p.a / (p.k * p.wavelength)) *
          ∫ q in (0 : ℝ)..p.wavelength,
            Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) * Real.sin (p.k * q) *
              (p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
                (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
                  Real.cos (p.k * q)))
      | 2 => -(p.k * p.c * p.a / p.wavelength) *
          ∫ q in (0 : ℝ)..p.wavelength,
            Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) * Real.sin (p.k * q) *
              (p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
                (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
                  Real.cos (p.k * q))) := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  set S_q : ℝ → ℝ := fun q' ↦ p.implicitDepth s₀ z₀ (p.k * q')
  have hS_cont : Continuous S_q :=
    (p.continuous_implicitDepth hs₀ hz₀).comp (continuous_const.mul continuous_id)
  have hD_pos : ∀ q : ℝ, 0 < 1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q) :=
    fun q ↦ p.one_add_steepness_cos_pos
      (p.implicitDepth_isNondegenerate hs₀ hz₀ (p.k * q)) (p.k * q)
  have hD_ne : ∀ q : ℝ, 1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q) ≠ 0 :=
    fun q ↦ ne_of_gt (hD_pos q)
  fin_cases i
  · change p.wavelength⁻¹ * ∫ q in (0 : ℝ)..p.wavelength,
        p.haloclineVelocity q (S_q q) 0 0 *
          (p.jacobianDet (S_q q) /
            (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) =
      -(p.m ^ 2 * p.a ^ 2 * p.c / p.wavelength) *
        ∫ q in (0 : ℝ)..p.wavelength, Real.exp (-2 * p.m * S_q q)
    set F : ℝ → ℝ :=
      fun q' ↦ (p.m * p.a * p.c / p.k) * Real.exp (-p.m * S_q q') * Real.sin (p.k * q')
    have hkq : ∀ q : ℝ, HasDerivAt (fun q' ↦ p.k * q') p.k q := fun q ↦ by
      simpa using (hasDerivAt_id q).const_mul p.k
    have hSq : ∀ q : ℝ, HasDerivAt S_q
        (-(p.k * p.a * Real.exp (-p.m * S_q q) * Real.sin (p.k * q)) /
          (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) q := fun q ↦ by
      refine ((p.hasDerivAt_implicitDepth_phase hs₀ hz₀ (p.k * q)).comp q (hkq q)).congr_deriv ?_
      ring
    have hF_deriv : ∀ q : ℝ, HasDerivAt F
        (p.haloclineVelocity q (S_q q) 0 0 *
          (p.jacobianDet (S_q q) /
            (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) +
          p.m ^ 2 * p.a ^ 2 * p.c * Real.exp (-2 * p.m * S_q q)) q := by
      intro q
      have hexp := (hasDerivAt_exp_neg_m p.m (S_q q)).comp q (hSq q)
      have hprod := (hexp.const_mul (p.m * p.a * p.c / p.k)).mul (hkq q).sin
      refine hprod.congr_deriv ?_
      rw [haloclineVelocity_zero, phase_def, jacobianDet_def]
      set s := S_q q
      set D := 1 + p.m * p.a * Real.exp (-p.m * s) * Real.cos (p.k * q)
      have hD := hD_ne q
      have hb := p.b_mul_k_eq
      have htrig := Real.sin_sq_add_cos_sq (p.k * q)
      have hexp2 : Real.exp (-2 * p.m * s) = Real.exp (-p.m * s) ^ 2 := by
        rw [show -2 * p.m * s = (-p.m * s) + (-p.m * s) by ring, Real.exp_add, sq]
      have hphase : p.k * (q - p.c * 0) = p.k * q := by ring
      rw [hphase, hexp2]
      apply mul_right_cancel₀ (mul_ne_zero hk hD)
      have hcancel_k : p.m * p.a * p.c / p.k * p.k = p.m * p.a * p.c := div_mul_cancel₀ _ hk
      calc (p.m * p.a * p.c / p.k *
              (-p.m * Real.exp (-p.m * s) *
                (-(p.k * p.a * Real.exp (-p.m * s) * Real.sin (p.k * q)) / D)) *
              Real.sin (p.k * q) +
            p.m * p.a * p.c / p.k * Real.exp (-p.m * s) * (Real.cos (p.k * q) * p.k)) *
            (p.k * D)
        _ = (p.m * p.a * p.c / p.k * p.k) * p.m * p.a * p.k * Real.exp (-p.m * s) ^ 2 *
              Real.sin (p.k * q) ^ 2 * (D / D) +
            (p.m * p.a * p.c / p.k * p.k) * Real.exp (-p.m * s) * Real.cos (p.k * q) * p.k * D := by
            ring
        _ = p.m ^ 2 * p.a ^ 2 * p.c * p.k * Real.exp (-p.m * s) ^ 2 * Real.sin (p.k * q) ^ 2 +
              p.m * p.a * p.c * Real.exp (-p.m * s) * Real.cos (p.k * q) * p.k * D := by
            rw [hcancel_k, div_self hD]; ring
        _ = (p.b * p.k) * p.c * Real.exp (-p.m * s) * Real.cos (p.k * q) *
              (1 - p.m ^ 2 * p.a ^ 2 * Real.exp (-p.m * s) ^ 2) * p.k +
            p.m ^ 2 * p.a ^ 2 * p.c * Real.exp (-p.m * s) ^ 2 * p.k * D := by
            rw [hb]; dsimp [D]
            linear_combination
              p.m ^ 2 * p.a ^ 2 * p.c * p.k * Real.exp (-p.m * s) ^ 2 * htrig
        _ = (p.k * p.c * p.b * Real.exp (-p.m * s) * Real.cos (p.k * q) *
              ((1 - p.m ^ 2 * p.a ^ 2 * Real.exp (-p.m * s) ^ 2) / D * D) +
            p.m ^ 2 * p.a ^ 2 * p.c * Real.exp (-p.m * s) ^ 2 * D) * p.k := by
            rw [div_mul_cancel₀ _ hD]; ring
        _ = (p.k * p.c * p.b * Real.exp (-p.m * s) * Real.cos (p.k * q) *
              ((1 - p.m ^ 2 * p.a ^ 2 * Real.exp (-p.m * s) ^ 2) / D) +
            p.m ^ 2 * p.a ^ 2 * p.c * Real.exp (-p.m * s) ^ 2) * (p.k * D) := by ring
    have hint1 : IntervalIntegrable (fun q ↦
        p.haloclineVelocity q (S_q q) 0 0 *
          (p.jacobianDet (S_q q) /
            (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))))
        MeasureTheory.volume 0 p.wavelength := by
      refine Continuous.intervalIntegrable ?_ 0 p.wavelength
      simp only [haloclineVelocity_zero, phase_def, jacobianDet_def]
      have : ∀ q, 1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q) ≠ 0 := hD_ne
      fun_prop (disch := assumption)
    have hint2 : IntervalIntegrable (fun q ↦
        p.m ^ 2 * p.a ^ 2 * p.c * Real.exp (-2 * p.m * S_q q))
        MeasureTheory.volume 0 p.wavelength := by
      refine Continuous.intervalIntegrable ?_ 0 p.wavelength
      fun_prop
    have hint_F : IntervalIntegrable (fun q ↦
        p.haloclineVelocity q (S_q q) 0 0 *
          (p.jacobianDet (S_q q) /
            (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) +
          p.m ^ 2 * p.a ^ 2 * p.c * Real.exp (-2 * p.m * S_q q))
        MeasureTheory.volume 0 p.wavelength :=
      hint1.add hint2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun q _ ↦ hF_deriv q) hint_F
    have hF_zero : F p.wavelength - F 0 = 0 := by
      dsimp [F]
      have hkl : p.k * p.wavelength = 2 * Real.pi := by
        rw [wavelength_def]; exact mul_div_cancel₀ _ hk
      simp [hkl]
    rw [hF_zero] at hftc
    rw [intervalIntegral.integral_add hint1 hint2] at hftc
    have hint2_pull : ∫ q in (0 : ℝ)..p.wavelength,
        p.m ^ 2 * p.a ^ 2 * p.c * Real.exp (-2 * p.m * S_q q) =
        (p.m ^ 2 * p.a ^ 2 * p.c) *
          ∫ q in (0 : ℝ)..p.wavelength, Real.exp (-2 * p.m * S_q q) :=
      intervalIntegral.integral_const_mul _ _
    have hmain : ∫ q in (0 : ℝ)..p.wavelength,
        p.haloclineVelocity q (S_q q) 0 0 *
          (p.jacobianDet (S_q q) /
            (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) =
        -(p.m ^ 2 * p.a ^ 2 * p.c) *
          ∫ q in (0 : ℝ)..p.wavelength, Real.exp (-2 * p.m * S_q q) := by
      linarith [hftc, hint2_pull]
    rw [hmain]
    ring
  · change p.wavelength⁻¹ * ∫ q in (0 : ℝ)..p.wavelength,
        p.haloclineVelocity q (S_q q) 0 1 *
          (p.jacobianDet (S_q q) /
            (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) =
      (p.f * p.m * p.a / (p.k * p.wavelength)) *
        ∫ q in (0 : ℝ)..p.wavelength,
          Real.exp (-p.m * S_q q) * Real.sin (p.k * q) *
            (p.jacobianDet (S_q q) /
              (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q)))
    have hcongr : ∀ q, p.haloclineVelocity q (S_q q) 0 1 *
        (p.jacobianDet (S_q q) /
          (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) =
        (p.f * p.m * p.a / p.k) *
          (Real.exp (-p.m * S_q q) * Real.sin (p.k * q) *
            (p.jacobianDet (S_q q) /
              (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q)))) := by
      intro q
      rw [haloclineVelocity_one, phase_def]
      have hphase : p.k * (q - p.c * 0) = p.k * q := by ring
      rw [hphase]
      have hd := p.d_mul_k_mul_c_eq
      apply mul_right_cancel₀ hk
      calc -p.k * p.c * p.d * Real.exp (-p.m * S_q q) * Real.sin (p.k * q) *
            (p.jacobianDet (S_q q) /
              (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) * p.k
          = -(p.d * p.k * p.c) * Real.exp (-p.m * S_q q) * Real.sin (p.k * q) *
              (p.jacobianDet (S_q q) /
                (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) * p.k := by ring
        _ = (p.f * p.m * p.a / p.k * p.k) *
              (Real.exp (-p.m * S_q q) * Real.sin (p.k * q) *
                (p.jacobianDet (S_q q) /
                  (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q)))) := by
            rw [hd]; ring
        _ = p.f * p.m * p.a / p.k *
              (Real.exp (-p.m * S_q q) * Real.sin (p.k * q) *
                (p.jacobianDet (S_q q) /
                  (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q)))) * p.k := by ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const_mul]
    ring
  · change p.wavelength⁻¹ * ∫ q in (0 : ℝ)..p.wavelength,
        p.haloclineVelocity q (S_q q) 0 2 *
          (p.jacobianDet (S_q q) /
            (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) =
      -(p.k * p.c * p.a / p.wavelength) *
        ∫ q in (0 : ℝ)..p.wavelength,
          Real.exp (-p.m * S_q q) * Real.sin (p.k * q) *
            (p.jacobianDet (S_q q) /
              (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q)))
    have hcongr : ∀ q, p.haloclineVelocity q (S_q q) 0 2 *
        (p.jacobianDet (S_q q) /
          (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) =
        -(p.k * p.c * p.a) *
          (Real.exp (-p.m * S_q q) * Real.sin (p.k * q) *
            (p.jacobianDet (S_q q) /
              (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q)))) := by
      intro q
      rw [haloclineVelocity_two, phase_def]
      have hphase : p.k * (q - p.c * 0) = p.k * q := by ring
      rw [hphase]; ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const_mul]
    ring

/-- Mean Eulerian velocity in the upper layer $\mathscr{M}(t)$ at a fixed depth $z_0$: the
horizontal $x$-component acquires the additional mean current term
$-\frac{\csf_0}{L} \int_0^L \frac{1 - m^2 a^2 e^{-2mS}}{1 + m a e^{-mS}\cos\Theta}\,dq$,
while the $y$- and $z$-components agree with the halocline mean integrals. -/
theorem eulerianMean_upper (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀) (i : Fin 3) :
    (p.wavelength)⁻¹ * ∫ q in (0 : ℝ)..p.wavelength,
      p.upperVelocity q (p.implicitDepth s₀ z₀ (p.k * q)) 0 i *
        (p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
          (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
            Real.cos (p.k * q))) =
    match i with
      | 0 => -(p.m ^ 2 * p.a ^ 2 * p.c / p.wavelength) *
          (∫ q in (0 : ℝ)..p.wavelength,
            Real.exp (-2 * p.m * p.implicitDepth s₀ z₀ (p.k * q))) -
          (p.c₀ / p.wavelength) *
          ∫ q in (0 : ℝ)..p.wavelength,
            p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
              (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
                Real.cos (p.k * q))
      | 1 => (p.f * p.m * p.a / (p.k * p.wavelength)) *
          ∫ q in (0 : ℝ)..p.wavelength,
            Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) * Real.sin (p.k * q) *
              (p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
                (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
                  Real.cos (p.k * q)))
      | 2 => -(p.k * p.c * p.a / p.wavelength) *
          ∫ q in (0 : ℝ)..p.wavelength,
            Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) * Real.sin (p.k * q) *
              (p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
                (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
                  Real.cos (p.k * q))) := by
  set S_q : ℝ → ℝ := fun q' ↦ p.implicitDepth s₀ z₀ (p.k * q')
  have hS_cont : Continuous S_q :=
    (p.continuous_implicitDepth hs₀ hz₀).comp (continuous_const.mul continuous_id)
  have hD_ne : ∀ q : ℝ, 1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q) ≠ 0 :=
    fun q ↦ ne_of_gt
      (p.one_add_steepness_cos_pos (p.implicitDepth_isNondegenerate hs₀ hz₀ (p.k * q)) (p.k * q))
  fin_cases i
  · change p.wavelength⁻¹ * ∫ q in (0 : ℝ)..p.wavelength,
        p.upperVelocity q (S_q q) 0 0 *
          (p.jacobianDet (S_q q) /
            (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) =
      -(p.m ^ 2 * p.a ^ 2 * p.c / p.wavelength) *
        (∫ q in (0 : ℝ)..p.wavelength, Real.exp (-2 * p.m * S_q q)) -
      (p.c₀ / p.wavelength) *
        ∫ q in (0 : ℝ)..p.wavelength,
          p.jacobianDet (S_q q) /
            (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))
    have hsplit : ∀ q, p.upperVelocity q (S_q q) 0 0 *
        (p.jacobianDet (S_q q) /
          (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) =
        p.haloclineVelocity q (S_q q) 0 0 *
          (p.jacobianDet (S_q q) /
            (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) +
        (-p.c₀) *
          (p.jacobianDet (S_q q) /
            (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) := by
      intro q
      rw [upperVelocity_zero, haloclineVelocity_zero]
      ring
    simp_rw [hsplit]
    have hint1 : IntervalIntegrable (fun q ↦
        p.haloclineVelocity q (S_q q) 0 0 *
          (p.jacobianDet (S_q q) /
            (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))))
        MeasureTheory.volume 0 p.wavelength := by
      refine Continuous.intervalIntegrable ?_ 0 p.wavelength
      simp only [haloclineVelocity_zero, phase_def, jacobianDet_def]
      have : ∀ q, 1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q) ≠ 0 := hD_ne
      fun_prop (disch := assumption)
    have hint2 : IntervalIntegrable (fun q ↦
        (-p.c₀) *
          (p.jacobianDet (S_q q) /
            (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))))
        MeasureTheory.volume 0 p.wavelength := by
      refine Continuous.intervalIntegrable ?_ 0 p.wavelength
      simp only [jacobianDet_def]
      have : ∀ q, 1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q) ≠ 0 := hD_ne
      fun_prop (disch := assumption)
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
    have h0 : p.wavelength⁻¹ *
        ∫ q in (0 : ℝ)..p.wavelength,
          p.haloclineVelocity q (S_q q) 0 0 *
            (p.jacobianDet (S_q q) /
              (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) =
        -(p.m ^ 2 * p.a ^ 2 * p.c / p.wavelength) *
          ∫ q in (0 : ℝ)..p.wavelength, Real.exp (-2 * p.m * S_q q) :=
      p.eulerianMean_halocline hs₀ hz₀ 0
    calc p.wavelength⁻¹ *
          ((∫ q in (0 : ℝ)..p.wavelength,
              p.haloclineVelocity q (S_q q) 0 0 *
                (p.jacobianDet (S_q q) /
                  (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q)))) +
            -p.c₀ *
              ∫ q in (0 : ℝ)..p.wavelength,
                p.jacobianDet (S_q q) /
                  (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q)))
        = (p.wavelength⁻¹ *
            ∫ q in (0 : ℝ)..p.wavelength,
              p.haloclineVelocity q (S_q q) 0 0 *
                (p.jacobianDet (S_q q) /
                  (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q)))) -
          (p.c₀ / p.wavelength) *
            ∫ q in (0 : ℝ)..p.wavelength,
              p.jacobianDet (S_q q) /
                (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q)) := by ring
      _ = -(p.m ^ 2 * p.a ^ 2 * p.c / p.wavelength) *
            (∫ q in (0 : ℝ)..p.wavelength, Real.exp (-2 * p.m * S_q q)) -
          (p.c₀ / p.wavelength) *
            ∫ q in (0 : ℝ)..p.wavelength,
              p.jacobianDet (S_q q) /
                (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q)) := by
          rw [h0]
  · have h1 : p.wavelength⁻¹ * ∫ q in (0 : ℝ)..p.wavelength,
        p.upperVelocity q (S_q q) 0 1 *
          (p.jacobianDet (S_q q) /
            (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) =
      (p.f * p.m * p.a / (p.k * p.wavelength)) *
        ∫ q in (0 : ℝ)..p.wavelength,
          Real.exp (-p.m * S_q q) * Real.sin (p.k * q) *
            (p.jacobianDet (S_q q) /
              (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) := by
      simp only [upperVelocity_one, ← haloclineVelocity_one]
      exact p.eulerianMean_halocline hs₀ hz₀ 1
    exact h1
  · have h2 : p.wavelength⁻¹ * ∫ q in (0 : ℝ)..p.wavelength,
        p.upperVelocity q (S_q q) 0 2 *
          (p.jacobianDet (S_q q) /
            (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) =
      -(p.k * p.c * p.a / p.wavelength) *
        ∫ q in (0 : ℝ)..p.wavelength,
          Real.exp (-p.m * S_q q) * Real.sin (p.k * q) *
            (p.jacobianDet (S_q q) /
              (1 + p.m * p.a * Real.exp (-p.m * S_q q) * Real.cos (p.k * q))) := by
      simp only [upperVelocity_two, ← haloclineVelocity_two]
      exact p.eulerianMean_halocline hs₀ hz₀ 2
    exact h2

/-- Horizontal Eulerian slice coordinate $x_E(q) = q - b e^{-m S(z_0, k q)} \sin(k q)$ at $t = 0$
along a constant depth slice $z = z_0$. -/
def eulerianHorizontalMap (p : HaloclineWaveParams) (s₀ z₀ q : ℝ) : ℝ :=
  p.haloclineMap q 0 (p.implicitDepth s₀ z₀ (p.k * q)) 0 0

lemma eulerianHorizontalMap_def (p : HaloclineWaveParams) (s₀ z₀ q : ℝ) :
    p.eulerianHorizontalMap s₀ z₀ q =
      p.haloclineMap q 0 (p.implicitDepth s₀ z₀ (p.k * q)) 0 0 := by rfl

theorem eulerianHorizontalMap_add_wavelength (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀) (q : ℝ) :
    p.eulerianHorizontalMap s₀ z₀ (q + p.wavelength) =
      p.eulerianHorizontalMap s₀ z₀ q + p.wavelength := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hkl : p.k * (q + p.wavelength) = p.k * q + 2 * Real.pi := by
    rw [wavelength_def, mul_add, mul_div_cancel₀ _ hk]
  have hS : p.implicitDepth s₀ z₀ (p.k * (q + p.wavelength)) =
      p.implicitDepth s₀ z₀ (p.k * q) := by
    rw [hkl, p.implicitDepth_periodic hs₀ hz₀ (p.k * q)]
  rw [eulerianHorizontalMap_def, eulerianHorizontalMap_def, haloclineMap_zero, haloclineMap_zero,
    hS, phase_def, phase_def]
  have hph : p.k * (q + p.wavelength - p.c * 0) = p.k * (q - p.c * 0) + 2 * Real.pi := by
    rw [wavelength_def]
    calc p.k * (q + 2 * Real.pi / p.k - p.c * 0)
        = p.k * (q - p.c * 0) + p.k * (2 * Real.pi / p.k) := by ring
      _ = p.k * (q - p.c * 0) + 2 * Real.pi := by rw [mul_div_cancel₀ _ hk]
  rw [hph, Real.sin_add_two_pi]
  ring

theorem eulerianHorizontalMap_strictMono (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀) :
    StrictMono (p.eulerianHorizontalMap s₀ z₀) := by
  refine strictMono_of_deriv_pos fun q ↦ ?_
  have hd : HasDerivAt (p.eulerianHorizontalMap s₀ z₀)
      (p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
        (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
          Real.cos (p.k * q))) q :=
    p.hasDerivAt_eulerianHorizontalMap hs₀ hz₀ q
  rw [hd.deriv]
  exact div_pos ((isNondegenerate_iff _ _).mp (p.implicitDepth_isNondegenerate hs₀ hz₀ (p.k * q)))
    (p.one_add_steepness_cos_pos (p.implicitDepth_isNondegenerate hs₀ hz₀ (p.k * q)) (p.k * q))

theorem eulerianHorizontalMap_surjective (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀) :
    Function.Surjective (p.eulerianHorizontalMap s₀ z₀) := by
  intro y
  set M : ℝ := |p.b| * Real.exp (-p.m * s₀)
  have hM : 0 ≤ M := mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
  have hbound : ∀ q : ℝ, |p.eulerianHorizontalMap s₀ z₀ q - q| ≤ M := by
    intro q
    rw [eulerianHorizontalMap_def, haloclineMap_zero]
    have hS : s₀ ≤ p.implicitDepth s₀ z₀ (p.k * q) :=
      (p.implicitDepth_spec hs₀ hz₀ (p.k * q)).1
    have hexp : Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) ≤ Real.exp (-p.m * s₀) :=
      Real.exp_le_exp.mpr (by nlinarith [p.hm])
    have hsin : |Real.sin (p.phase q 0)| ≤ 1 := Real.abs_sin_le_one _
    have hdiff : q - p.b * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
        Real.sin (p.phase q 0) - q =
        -(p.b * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) * Real.sin (p.phase q 0)) := by
      ring
    rw [hdiff, abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |p.b| * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) * |Real.sin (p.phase q 0)|
        ≤ |p.b| * Real.exp (-p.m * s₀) * 1 := by
          gcongr
      _ = M := mul_one _
  set q₁ := y - M - 1
  set q₂ := y + M + 1
  have hle : q₁ ≤ q₂ := by dsimp [q₁, q₂]; linarith
  have hcont : ContinuousOn (p.eulerianHorizontalMap s₀ z₀) (Set.Icc q₁ q₂) :=
    (fun q _ ↦ (p.hasDerivAt_eulerianHorizontalMap hs₀ hz₀ q).continuousAt.continuousWithinAt)
  have h1 : p.eulerianHorizontalMap s₀ z₀ q₁ ≤ y := by
    have := (abs_le.mp (hbound q₁)).2
    dsimp [q₁] at this ⊢; linarith
  have h2 : y ≤ p.eulerianHorizontalMap s₀ z₀ q₂ := by
    have := (abs_le.mp (hbound q₂)).1
    dsimp [q₂] at this ⊢; linarith
  obtain ⟨q, _, hq⟩ := intermediate_value_Icc hle hcont ⟨h1, h2⟩
  exact ⟨q, hq⟩

/-- Inverse Eulerian-to-Lagrangian horizontal label map $q_E(x)$ solving
$x_E(q_E(x)) = x$ at fixed depth $z_0$. -/
def eulerianLabelMap (p : HaloclineWaveParams) (s₀ z₀ x : ℝ) : ℝ :=
  by
    classical
    exact if h : ∃ q : ℝ, p.eulerianHorizontalMap s₀ z₀ q = x then
      Classical.choose h
    else
      0

theorem eulerianHorizontalMap_eulerianLabelMap (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀) (x : ℝ) :
    p.eulerianHorizontalMap s₀ z₀ (p.eulerianLabelMap s₀ z₀ x) = x := by
  have hex := p.eulerianHorizontalMap_surjective hs₀ hz₀ x
  unfold eulerianLabelMap
  split_ifs
  exact Classical.choose_spec hex

theorem eulerianLabelMap_eulerianHorizontalMap (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀) (q : ℝ) :
    p.eulerianLabelMap s₀ z₀ (p.eulerianHorizontalMap s₀ z₀ q) = q :=
  (p.eulerianHorizontalMap_strictMono hs₀ hz₀).injective
    (p.eulerianHorizontalMap_eulerianLabelMap hs₀ hz₀ _)

private lemma continuous_eulerianLabelMap (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀) :
    Continuous (p.eulerianLabelMap s₀ z₀) := by
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (p.eulerianHorizontalMap s₀ z₀)
    (p.eulerianHorizontalMap_strictMono hs₀ hz₀) (p.eulerianHorizontalMap_surjective hs₀ hz₀)
  have he : (e.symm : ℝ → ℝ) = p.eulerianLabelMap s₀ z₀ := by
    ext x
    apply (p.eulerianHorizontalMap_strictMono hs₀ hz₀).injective
    have h1 : e (e.symm x) = x := e.apply_symm_apply x
    exact h1.trans (p.eulerianHorizontalMap_eulerianLabelMap hs₀ hz₀ x).symm
  rw [← he]
  exact e.symm.continuous

/-- Change of variables from Eulerian time-averaging over one shifted wave period $T_v = L / v$
at fixed position $x$ to Lagrangian wavelength-averaging over $q \in [0, L]$. -/
theorem eulerianPeriodAvg_eq_wavelengthAvg (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀)
    {F : ℝ → ℝ} (hF_cont : Continuous F) (hF_per : Function.Periodic F p.wavelength)
    {v : ℝ} (hv : v ≠ 0) (x : ℝ) :
    (p.wavelength / v)⁻¹ * ∫ t in (0 : ℝ)..(p.wavelength / v),
      F (p.eulerianLabelMap s₀ z₀ (x - v * t)) =
    (p.wavelength)⁻¹ * ∫ q in (0 : ℝ)..p.wavelength,
      F q * (p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
        (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
          Real.cos (p.k * q))) := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  let xE' : ℝ → ℝ := fun q ↦
    p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
      (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
        Real.cos (p.k * q))
  let φ : ℝ → ℝ := fun q ↦ (x - p.eulerianHorizontalMap s₀ z₀ q) / v
  have hxE_deriv : ∀ q, HasDerivAt (p.eulerianHorizontalMap s₀ z₀) (xE' q) q :=
    fun q ↦ p.hasDerivAt_eulerianHorizontalMap hs₀ hz₀ q
  have hφ_deriv : ∀ q, HasDerivAt φ (-xE' q / v) q := fun q ↦ by
    have h1 := ((hxE_deriv q).const_sub x).div_const v
    simpa [φ] using h1
  have hS_cont : Continuous (fun q ↦ p.implicitDepth s₀ z₀ (p.k * q)) :=
    (p.continuous_implicitDepth hs₀ hz₀).comp (continuous_const.mul continuous_id)
  have hD_ne : ∀ q : ℝ, 1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
      Real.cos (p.k * q) ≠ 0 :=
    fun q ↦ ne_of_gt
      (p.one_add_steepness_cos_pos (p.implicitDepth_isNondegenerate hs₀ hz₀ (p.k * q)) (p.k * q))
  have hxE'_cont : Continuous xE' := by
    dsimp [xE']
    simp only [jacobianDet_def]
    fun_prop (disch := assumption)
  have hφ'_cont : Continuous (fun q ↦ -xE' q / v) := (hxE'_cont.neg).div_const v
  let g : ℝ → ℝ := fun t ↦ F (p.eulerianLabelMap s₀ z₀ (x - v * t))
  have hg_cont : Continuous g :=
    hF_cont.comp ((p.continuous_eulerianLabelMap hs₀ hz₀).comp
      (continuous_const.sub (continuous_const.mul continuous_id)))
  set q₀ : ℝ := p.eulerianLabelMap s₀ z₀ x
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (fun q _ ↦ hφ_deriv q) hφ'_cont.continuousOn hg_cont (a := q₀ - p.wavelength) (b := q₀)
  have hφ_lo : φ (q₀ - p.wavelength) = p.wavelength / v := by
    have hadd := p.eulerianHorizontalMap_add_wavelength hs₀ hz₀ (q₀ - p.wavelength)
    have hq0 : p.eulerianHorizontalMap s₀ z₀ q₀ = x :=
      p.eulerianHorizontalMap_eulerianLabelMap hs₀ hz₀ x
    rw [sub_add_cancel, hq0] at hadd
    have hdiff : p.eulerianHorizontalMap s₀ z₀ (q₀ - p.wavelength) = x - p.wavelength := by
      linarith
    dsimp [φ]
    rw [hdiff]
    ring
  have hφ_hi : φ q₀ = 0 := by
    dsimp [φ]
    rw [p.eulerianHorizontalMap_eulerianLabelMap hs₀ hz₀ x, sub_self, zero_div]
  have hlhs_congr : ∀ q, g (φ q) * (-xE' q / v) = (-v⁻¹) * (F q * xE' q) := by
    intro q
    have harg : x - v * φ q = p.eulerianHorizontalMap s₀ z₀ q := by
      dsimp [φ]
      rw [mul_div_cancel₀ _ hv]
      ring
    dsimp [g]
    rw [harg, p.eulerianLabelMap_eulerianHorizontalMap hs₀ hz₀ q]
    ring
  simp_rw [Function.comp_apply, hlhs_congr] at hsub
  have hrhs_symm :
      ∫ t in (p.wavelength / v)..0, g t = -∫ t in (0 : ℝ)..(p.wavelength / v), g t :=
    intervalIntegral.integral_symm 0 (p.wavelength / v)
  rw [intervalIntegral.integral_const_mul, hφ_lo, hφ_hi, hrhs_symm] at hsub
  have hxE'_per : Function.Periodic xE' p.wavelength := by
    intro q
    have hkl : p.k * (q + p.wavelength) = p.k * q + 2 * Real.pi := by
      rw [wavelength_def, mul_add, mul_div_cancel₀ _ hk]
    dsimp [xE']
    rw [hkl, p.implicitDepth_periodic hs₀ hz₀ (p.k * q), Real.cos_add_two_pi]
  have hprod_per : Function.Periodic (fun q ↦ F q * xE' q) p.wavelength :=
    fun q ↦ by dsimp; rw [hF_per q, hxE'_per q]
  have hper_int : ∫ q in (q₀ - p.wavelength)..q₀, F q * xE' q =
      ∫ q in (0 : ℝ)..p.wavelength, F q * xE' q := by
    have heq := hprod_per.intervalIntegral_add_eq (q₀ - p.wavelength) 0
    simpa [sub_add_cancel, zero_add] using heq
  rw [hper_int] at hsub
  have htime_eq : ∫ t in (0 : ℝ)..(p.wavelength / v), g t =
      v⁻¹ * ∫ q in (0 : ℝ)..p.wavelength, F q * xE' q := by
    linarith
  rw [htime_eq]
  calc (p.wavelength / v)⁻¹ * (v⁻¹ * ∫ q in (0 : ℝ)..p.wavelength, F q * xE' q)
      = (v * v⁻¹) * p.wavelength⁻¹ * ∫ q in (0 : ℝ)..p.wavelength, F q * xE' q := by
          rw [inv_div]; ring
    _ = p.wavelength⁻¹ * ∫ q in (0 : ℝ)..p.wavelength, F q * xE' q := by
        rw [mul_inv_cancel₀ hv, one_mul]

/-- Change of variables from Eulerian time-averaging over one wave period $T = L/\csf$ at fixed
position $x$ to Lagrangian wavelength-averaging over $q \in [0, L]$. -/
theorem eulerianTimeAvg_eq_wavelengthAvg (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀)
    {F : ℝ → ℝ} (hF_cont : Continuous F) (hF_per : Function.Periodic F p.wavelength)
    (x : ℝ) :
    (p.wavePeriod)⁻¹ * ∫ t in (0 : ℝ)..p.wavePeriod,
      F (p.eulerianLabelMap s₀ z₀ (x - p.c * t)) =
    (p.wavelength)⁻¹ * ∫ q in (0 : ℝ)..p.wavelength,
      F q * (p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
        (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
          Real.cos (p.k * q))) := by
  rw [wavePeriod_def]
  exact p.eulerianPeriodAvg_eq_wavelengthAvg hs₀ hz₀ hF_cont hF_per p.hc x

/-- Change of variables from spatial wavelength-averaging over $x \in [x_0, x_0 + L]$ at fixed
shift (e.g. $(\csf - \csf_0) t$) to Lagrangian wavelength-averaging over $q \in [0, L]$. -/
theorem eulerianSpatialAvg_eq_wavelengthAvg (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀)
    {F : ℝ → ℝ} (hF_cont : Continuous F) (hF_per : Function.Periodic F p.wavelength)
    (x₀ shift : ℝ) :
    (p.wavelength)⁻¹ * ∫ x in x₀..(x₀ + p.wavelength),
      F (p.eulerianLabelMap s₀ z₀ (x - shift)) =
    (p.wavelength)⁻¹ * ∫ q in (0 : ℝ)..p.wavelength,
      F q * (p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
        (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
          Real.cos (p.k * q))) := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  let xE' : ℝ → ℝ := fun q ↦
    p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
      (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
        Real.cos (p.k * q))
  let φ : ℝ → ℝ := fun q ↦ p.eulerianHorizontalMap s₀ z₀ q + shift
  have hφ_deriv : ∀ q, HasDerivAt φ (xE' q) q := fun q ↦
    (p.hasDerivAt_eulerianHorizontalMap hs₀ hz₀ q).add_const shift
  have hS_cont : Continuous (fun q ↦ p.implicitDepth s₀ z₀ (p.k * q)) :=
    (p.continuous_implicitDepth hs₀ hz₀).comp (continuous_const.mul continuous_id)
  have hD_ne : ∀ q : ℝ, 1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
      Real.cos (p.k * q) ≠ 0 :=
    fun q ↦ ne_of_gt
      (p.one_add_steepness_cos_pos (p.implicitDepth_isNondegenerate hs₀ hz₀ (p.k * q)) (p.k * q))
  have hxE'_cont : Continuous xE' := by
    dsimp [xE']
    simp only [jacobianDet_def]
    fun_prop (disch := assumption)
  let g : ℝ → ℝ := fun x ↦ F (p.eulerianLabelMap s₀ z₀ (x - shift))
  have hg_cont : Continuous g :=
    hF_cont.comp ((p.continuous_eulerianLabelMap hs₀ hz₀).comp (continuous_id.sub continuous_const))
  set q₀ : ℝ := p.eulerianLabelMap s₀ z₀ (x₀ - shift)
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (fun q _ ↦ hφ_deriv q) hxE'_cont.continuousOn hg_cont (a := q₀) (b := q₀ + p.wavelength)
  have hφ_lo : φ q₀ = x₀ := by
    dsimp [φ, q₀]
    rw [p.eulerianHorizontalMap_eulerianLabelMap hs₀ hz₀]
    ring
  have hφ_hi : φ (q₀ + p.wavelength) = x₀ + p.wavelength := by
    dsimp [φ, q₀]
    rw [p.eulerianHorizontalMap_add_wavelength hs₀ hz₀,
      p.eulerianHorizontalMap_eulerianLabelMap hs₀ hz₀]
    ring
  have hlhs_congr : ∀ q, g (φ q) * xE' q = F q * xE' q := fun q ↦ by
    dsimp [g, φ]
    rw [add_sub_cancel_right, p.eulerianLabelMap_eulerianHorizontalMap hs₀ hz₀ q]
  simp_rw [Function.comp_apply, hlhs_congr] at hsub
  rw [hφ_lo, hφ_hi] at hsub
  have hxE'_per : Function.Periodic xE' p.wavelength := by
    intro q
    have hkl : p.k * (q + p.wavelength) = p.k * q + 2 * Real.pi := by
      rw [wavelength_def, mul_add, mul_div_cancel₀ _ hk]
    dsimp [xE']
    rw [hkl, p.implicitDepth_periodic hs₀ hz₀ (p.k * q), Real.cos_add_two_pi]
  have hprod_per : Function.Periodic (fun q ↦ F q * xE' q) p.wavelength :=
    fun q ↦ by dsimp; rw [hF_per q, hxE'_per q]
  have hper_int : ∫ q in q₀..(q₀ + p.wavelength), F q * xE' q =
      ∫ q in (0 : ℝ)..p.wavelength, F q * xE' q :=
    by simpa only [zero_add] using hprod_per.intervalIntegral_add_eq q₀ 0
  rw [hper_int] at hsub
  rw [hsub]

/-- Exact Eulerian-to-Lagrangian correspondence in the upper layer $\mathscr{M}(t)$: at fixed
$(x, z_0, t)$, the drifting label $\tilde{q} = q_E(x - (\csf - \csf_0) t)$, shifted label
$q = \tilde{q} + \csf t$, and implicit depth $s = S(z_0, k\tilde{q})$ map under `upperMap` to
$(x, \cdot, z_0)$ and give `upperVelocity q s t i = upperVelocity q̃ s 0 i`. -/
theorem upperMap_eulerianLabel (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀) (x r t : ℝ) :
    let q_tilde := p.eulerianLabelMap s₀ z₀ (x - (p.c - p.c₀) * t)
    let q := q_tilde + p.c * t
    let s := p.implicitDepth s₀ z₀ (p.k * q_tilde)
    p.upperMap q r s t 0 = x ∧ p.upperMap q r s t 2 = z₀ ∧
      ∀ i, p.upperVelocity q s t i = p.upperVelocity q_tilde s 0 i := by
  dsimp only
  set q_tilde := p.eulerianLabelMap s₀ z₀ (x - (p.c - p.c₀) * t)
  set q := q_tilde + p.c * t
  set s := p.implicitDepth s₀ z₀ (p.k * q_tilde)
  have hph : p.phase q t = p.k * q_tilde := by rw [phase_def]; dsimp [q]; ring
  have hph0 : p.phase q_tilde 0 = p.k * q_tilde := by rw [phase_def]; ring
  refine ⟨?_, ?_, ?_⟩
  · have hxE := p.eulerianHorizontalMap_eulerianLabelMap hs₀ hz₀ (x - (p.c - p.c₀) * t)
    rw [eulerianHorizontalMap_def, haloclineMap_zero, hph0] at hxE
    rw [upperMap_zero, hph]
    change q_tilde + p.c * t - p.b * Real.exp (-p.m * s) * Real.sin (p.k * q_tilde) - p.c₀ * t = x
    linarith
  · have hz := (p.implicitDepth_spec hs₀ hz₀ (p.k * q_tilde)).2
    rw [depthRelation_def] at hz
    rw [upperMap_two, hph]
    exact hz
  · intro i
    fin_cases i <;> simp [upperVelocity_zero, upperVelocity_one, upperVelocity_two, hph, hph0]

/-- Full time-averaged Eulerian mean velocity in $\mathscr{H}(t)$:
$\frac{1}{T}\int_0^T U_E(t)\,dt$ equals the explicit wavelength integrals. -/
theorem eulerianTimeAvg_halocline (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀) (x : ℝ) (i : Fin 3) :
    (p.wavePeriod)⁻¹ * ∫ t in (0 : ℝ)..p.wavePeriod,
      p.haloclineVelocity (p.eulerianLabelMap s₀ z₀ (x - p.c * t))
        (p.implicitDepth s₀ z₀ (p.k * p.eulerianLabelMap s₀ z₀ (x - p.c * t))) 0 i =
    match i with
      | 0 => -(p.m ^ 2 * p.a ^ 2 * p.c / p.wavelength) *
          ∫ q in (0 : ℝ)..p.wavelength,
            Real.exp (-2 * p.m * p.implicitDepth s₀ z₀ (p.k * q))
      | 1 => (p.f * p.m * p.a / (p.k * p.wavelength)) *
          ∫ q in (0 : ℝ)..p.wavelength,
            Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) * Real.sin (p.k * q) *
              (p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
                (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
                  Real.cos (p.k * q)))
      | 2 => -(p.k * p.c * p.a / p.wavelength) *
          ∫ q in (0 : ℝ)..p.wavelength,
            Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) * Real.sin (p.k * q) *
              (p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
                (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
                  Real.cos (p.k * q))) := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  let F : ℝ → ℝ := fun q ↦ p.haloclineVelocity q (p.implicitDepth s₀ z₀ (p.k * q)) 0 i
  have hS_cont : Continuous (fun q ↦ p.implicitDepth s₀ z₀ (p.k * q)) :=
    (p.continuous_implicitDepth hs₀ hz₀).comp (continuous_const.mul continuous_id)
  have hF_cont : Continuous F := by
    dsimp [F]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, haloclineVelocity_zero,
        haloclineVelocity_one, haloclineVelocity_two, phase_def] <;>
      fun_prop
  have hF_per : Function.Periodic F p.wavelength := fun q ↦ by
    have hkl : p.k * (q + p.wavelength) = p.k * q + 2 * Real.pi := by
      rw [wavelength_def, mul_add, mul_div_cancel₀ _ hk]
    have hph : p.phase (q + p.wavelength) 0 = p.phase q 0 + 2 * Real.pi := by
      rw [phase_def, phase_def]
      calc p.k * (q + p.wavelength - p.c * 0)
          = p.k * (q - p.c * 0) + p.k * p.wavelength := by ring
        _ = p.k * (q - p.c * 0) + 2 * Real.pi := by
            rw [wavelength_def, mul_div_cancel₀ _ hk]
    dsimp [F]
    rw [hkl, p.implicitDepth_periodic hs₀ hz₀ (p.k * q)]
    fin_cases i <;> simp [hph]
  rw [p.eulerianTimeAvg_eq_wavelengthAvg hs₀ hz₀ hF_cont hF_per x]
  exact p.eulerianMean_halocline hs₀ hz₀ i

private lemma upperEulerianSlice_continuous_and_periodic (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀) (i : Fin 3) :
    let F : ℝ → ℝ := fun q ↦ p.upperVelocity q (p.implicitDepth s₀ z₀ (p.k * q)) 0 i
    Continuous F ∧ Function.Periodic F p.wavelength := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hS_cont : Continuous (fun q ↦ p.implicitDepth s₀ z₀ (p.k * q)) :=
    (p.continuous_implicitDepth hs₀ hz₀).comp (continuous_const.mul continuous_id)
  refine ⟨?_, fun q ↦ ?_⟩
  · fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, upperVelocity_zero, upperVelocity_one,
        upperVelocity_two, phase_def] <;>
      fun_prop
  · have hkl : p.k * (q + p.wavelength) = p.k * q + 2 * Real.pi := by
      rw [wavelength_def, mul_add, mul_div_cancel₀ _ hk]
    have hph : p.phase (q + p.wavelength) 0 = p.phase q 0 + 2 * Real.pi := by
      rw [phase_def, phase_def]
      calc p.k * (q + p.wavelength - p.c * 0)
          = p.k * (q - p.c * 0) + p.k * p.wavelength := by ring
        _ = p.k * (q - p.c * 0) + 2 * Real.pi := by
            rw [wavelength_def, mul_div_cancel₀ _ hk]
    dsimp only
    rw [hkl, p.implicitDepth_periodic hs₀ hz₀ (p.k * q)]
    fin_cases i <;> simp [hph]

/-- Full time-averaged Eulerian mean velocity in $\mathscr{M}(t)$ at fixed Eulerian coordinate $x$
over the Doppler-shifted period $T_D = L / (\csf - \csf_0)$ when $\csf - \csf_0 \neq 0$. -/
theorem eulerianTimeAvg_upper (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀)
    (hcdiff : p.c - p.c₀ ≠ 0) (x : ℝ) (i : Fin 3) :
    (p.wavelength / (p.c - p.c₀))⁻¹ * ∫ t in (0 : ℝ)..(p.wavelength / (p.c - p.c₀)),
      p.upperVelocity (p.eulerianLabelMap s₀ z₀ (x - (p.c - p.c₀) * t))
        (p.implicitDepth s₀ z₀ (p.k * p.eulerianLabelMap s₀ z₀ (x - (p.c - p.c₀) * t))) 0 i =
    match i with
      | 0 => -(p.m ^ 2 * p.a ^ 2 * p.c / p.wavelength) *
          (∫ q in (0 : ℝ)..p.wavelength,
            Real.exp (-2 * p.m * p.implicitDepth s₀ z₀ (p.k * q))) -
          (p.c₀ / p.wavelength) *
          ∫ q in (0 : ℝ)..p.wavelength,
            p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
              (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
                Real.cos (p.k * q))
      | 1 => (p.f * p.m * p.a / (p.k * p.wavelength)) *
          ∫ q in (0 : ℝ)..p.wavelength,
            Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) * Real.sin (p.k * q) *
              (p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
                (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
                  Real.cos (p.k * q)))
      | 2 => -(p.k * p.c * p.a / p.wavelength) *
          ∫ q in (0 : ℝ)..p.wavelength,
            Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) * Real.sin (p.k * q) *
              (p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
                (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
                  Real.cos (p.k * q))) := by
  obtain ⟨hF_cont, hF_per⟩ := p.upperEulerianSlice_continuous_and_periodic hs₀ hz₀ i
  rw [p.eulerianPeriodAvg_eq_wavelengthAvg hs₀ hz₀ hF_cont hF_per hcdiff x]
  exact p.eulerianMean_upper hs₀ hz₀ i

/-- Unconditional spatial wavelength-averaged Eulerian velocity in $\mathscr{M}(t)$ over
$x \in [x_0, x_0 + L]$ at arbitrary fixed $t \in \mathbb{R}$ (valid even when $\csf = \csf_0$). -/
theorem eulerianSpatialAvg_upper (p : HaloclineWaveParams) {s₀ z₀ : ℝ}
    (hs₀ : p.IsNondegenerate s₀)
    (hz₀ : -p.d₀ + s₀ + p.a * Real.exp (-p.m * s₀) ≤ z₀) (x₀ t : ℝ) (i : Fin 3) :
    (p.wavelength)⁻¹ * ∫ x in x₀..(x₀ + p.wavelength),
      p.upperVelocity (p.eulerianLabelMap s₀ z₀ (x - (p.c - p.c₀) * t))
        (p.implicitDepth s₀ z₀ (p.k * p.eulerianLabelMap s₀ z₀ (x - (p.c - p.c₀) * t))) 0 i =
    match i with
      | 0 => -(p.m ^ 2 * p.a ^ 2 * p.c / p.wavelength) *
          (∫ q in (0 : ℝ)..p.wavelength,
            Real.exp (-2 * p.m * p.implicitDepth s₀ z₀ (p.k * q))) -
          (p.c₀ / p.wavelength) *
          ∫ q in (0 : ℝ)..p.wavelength,
            p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
              (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
                Real.cos (p.k * q))
      | 1 => (p.f * p.m * p.a / (p.k * p.wavelength)) *
          ∫ q in (0 : ℝ)..p.wavelength,
            Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) * Real.sin (p.k * q) *
              (p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
                (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
                  Real.cos (p.k * q)))
      | 2 => -(p.k * p.c * p.a / p.wavelength) *
          ∫ q in (0 : ℝ)..p.wavelength,
            Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) * Real.sin (p.k * q) *
              (p.jacobianDet (p.implicitDepth s₀ z₀ (p.k * q)) /
                (1 + p.m * p.a * Real.exp (-p.m * p.implicitDepth s₀ z₀ (p.k * q)) *
                  Real.cos (p.k * q))) := by
  obtain ⟨hF_cont, hF_per⟩ := p.upperEulerianSlice_continuous_and_periodic hs₀ hz₀ i
  rw [p.eulerianSpatialAvg_eq_wavelengthAvg hs₀ hz₀ hF_cont hF_per x₀ ((p.c - p.c₀) * t)]
  exact p.eulerianMean_upper hs₀ hz₀ i

end HaloclineWaveParams
end Papers.arxiv_2509_21378
