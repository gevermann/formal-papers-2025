module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Akbarian, "Beyond the stability",
   arXiv:2507.04718, https://arxiv.org/abs/2507.04718v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.ODE.NonautonomousStability
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Nonautonomous Lyapunov Stability with Integrable Positive Overshoot

Formalizes Section 1 (`report.tex`, lines 34–87) of Majid Akbarian, *Beyond the stability*,
`arXiv:2507.04718v1` (2025), under standard Lean axioms.

Theorems 1 and 2 of `arXiv:2507.04718v1` relax pointwise nonpositivity of the orbital derivative
$\dot{V}(t, x)$ by allowing positive excursions bounded above by $\max\{W^*(t, x), 0\}$, provided
the accumulated positive overshoot along trajectories starting at $(t_0, x_0)$ is bounded by a
continuous function $M(x_0)$ vanishing at the origin.

## Main declarations

- `Papers.arxiv_2507_04718.isNonautUniformlyStable_of_overshoot`: overshoot Lyapunov uniform
  stability on proper normed spaces (`[ProperSpace E]`), its improper-integral variant
  `isNonautUniformlyStable_of_overshoot_improper`, and Euclidean specialization
  `theorem1_uniformlyStable`.
- `Papers.arxiv_2507_04718.isNonautUniformlyAsymptoticallyStable_of_overshoot` and
  `Papers.arxiv_2507_04718.isNonautGloballyUniformlyAsymptoticallyStable_of_overshoot`:
  overshoot uniform asymptotic stability and global uniform asymptotic stability on proper normed
  spaces, with Euclidean specializations `theorem2_uniformlyAsymptoticallyStable` and
  `theorem2_globallyUniformlyAsymptoticallyStable`.
- `Papers.arxiv_2507_04718.not_isNonautUniformlyStable_overshoot_positive_M0`: smooth
  counterexample $f(t, x) = (1 - \|x\|^2) x$ on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`) with
  constant $M(x_0) = \frac{1}{2}$ satisfying all printed hypotheses of Theorem 1 except
  $M(0) = 0$, while the origin is unstable.
- `Papers.arxiv_2507_04718.isNonautGloballyUniformlyAsymptoticallyStable_transientGrowthField`:
  non-degenerate witness $f(t, x) = (3 e^{-t} - 1) x$ with $\dot{V}(0, x) > 0$ for $x \neq 0$.

## Source correspondence

- System `(equ.2)` and stability definitions `(equ.3)`–`(equ.5)` (`report.tex:34-64`):
  `ODE.IsNonautLocalSol`, `ODE.IsNonautGlobalSol`, `ODE.IsNonautUniformlyStable`,
  `ODE.IsNonautUniformlyAsymptoticallyStable`, and
  `ODE.IsNonautGloballyUniformlyAsymptoticallyStable`.
- Theorem 1 (`report.tex:68-81`, `\label{equ.6}`–`\label{equ.8}`):
  `isNonautUniformlyStable_of_overshoot`, `isNonautUniformlyStable_of_overshoot_improper`, and
  `theorem1_uniformlyStable`.
- Theorem 2 (`report.tex:82-86`):
  `isNonautUniformlyAsymptoticallyStable_of_overshoot`,
  `isNonautGloballyUniformlyAsymptoticallyStable_of_overshoot`,
  `theorem2_uniformlyAsymptoticallyStable`, and
  `theorem2_globallyUniformlyAsymptoticallyStable`.

## Formalization Notes

- **Errata 1 (`M(0) = 0` and lower limit `t₀` in `(equ.7)`)**: Theorem 1 (`report.tex:72-76`)
  states that $M(x_0)$ is bounded and continuous on $D$ without $M(0) = 0$, and writes
  $\int_0^\infty$ in `(equ.7)` for trajectories starting at $t_0 \ge 0$ (harmonized to
  $\int_{t_0}^\infty$ in `report.tex:134, 151, 200`). Omitting $M(0) = 0$ fails on every
  nontrivial `EuclideanSpace ℝ (Fin n)` (`not_isNonautUniformlyStable_overshoot_positive_M0`).
-/

public section

namespace Papers.arxiv_2507_04718

open ODE Filter Function MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

/-! ### 1. Overshoot Lyapunov Uniform Stability (Theorem 1) -/

section Helpers

private lemma norm_lt_of_ne_on_Icc {E : Type*} [SeminormedAddCommGroup E]
    {x : ℝ → E} {t₀ t₁ r : ℝ} (hx : ContinuousOn x (Icc t₀ t₁))
    (h0 : ‖x t₀‖ < r) (hne : ∀ s ∈ Icc t₀ t₁, ‖x s‖ ≠ r)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) : ‖x t‖ < r := by
  by_contra hge
  have hmem : r ∈ Icc ‖x t₀‖ ‖x t‖ := ⟨h0.le, not_lt.mp hge⟩
  obtain ⟨s, hs, hsr⟩ :=
    intermediate_value_Icc ht.1 (hx.norm.mono (Icc_subset_Icc_right ht.2)) hmem
  exact hne s ⟨hs.1, hs.2.trans ht.2⟩ hsr

private lemma intervalIntegrable_max_overshoot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E → E} {D : Set E} {Wstar : ℝ → E → ℝ}
    {t₀ t₁ : ℝ} {x₀ : E} {x : ℝ → E}
    (hWstar_cont : ContinuousOn (Function.uncurry Wstar) (Ici 0 ×ˢ D))
    (hx : IsNonautLocalSol f D t₀ t₁ x₀ x) :
    IntervalIntegrable (fun τ ↦ max (Wstar τ (x τ)) 0) volume t₀ t₁ := by
  have hmaps : MapsTo (fun τ ↦ (τ, x τ)) (Icc t₀ t₁) (Ici 0 ×ˢ D) :=
    fun τ hτ ↦ ⟨hx.nonneg_t₀.trans hτ.1, hx.mem_domain hτ⟩
  have hcont : ContinuousOn (fun τ ↦ Wstar τ (x τ)) (Icc t₀ t₁) :=
    hWstar_cont.comp (continuousOn_id.prodMk hx.continuousOn) hmaps
  exact (hcont.sup continuousOn_const).intervalIntegrable_of_Icc hx.le_t₁

private lemma finite_integral_le_of_improper_overshoot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E → E} {D : Set E} {Wstar : ℝ → E → ℝ} {M : E → ℝ}
    (hf_lip : IsLocallyLipschitzInState f D)
    (h_glob : ∀ t₀ ≥ 0, ∀ x₀ ∈ D, ∃ x, IsNonautGlobalSol f D t₀ x₀ x)
    (hWstar_improper : ∀ t₀ ≥ 0, ∀ x₀ ∈ D, ∀ x, IsNonautGlobalSol f D t₀ x₀ x →
      IntegrableOn (fun τ ↦ max (Wstar τ (x τ)) 0) (Ici t₀) ∧
        ∫ τ in Ici t₀, max (Wstar τ (x τ)) 0 ≤ M x₀)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : t₀ ≤ t₁) {x₀ : E} (hx₀ : x₀ ∈ D)
    {x : ℝ → E} (hx : IsNonautLocalSol f D t₀ t₁ x₀ x) :
    ∫ τ in t₀..t₁, max (Wstar τ (x τ)) 0 ≤ M x₀ := by
  obtain ⟨y, hy⟩ := h_glob t₀ ht₀ x₀ hx₀
  obtain ⟨hy_int, hy_le⟩ := hWstar_improper t₀ ht₀ x₀ hx₀ y hy
  have heq : EqOn x y (Icc t₀ t₁) := hx.eqOn (hy.localSol ht₁) hf_lip
  have hcongr : EqOn (fun τ ↦ max (Wstar τ (x τ)) 0)
      (fun τ ↦ max (Wstar τ (y τ)) 0) (uIcc t₀ t₁) := by
    rw [uIcc_of_le ht₁]; exact fun τ hτ ↦ by simp only [heq hτ]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_of_le ht₁]
  exact (setIntegral_mono_set hy_int (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
    (Filter.Eventually.of_forall fun _ (hτ : _ ∈ Ioc t₀ t₁) ↦ hτ.1.le)).trans hy_le

private lemma lyapunov_upper_bound_of_overshoot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E → E} {D : Set E}
    {V Wstar : ℝ → E → ℝ} {V₁ V₂ M : E → ℝ}
    (hD : IsOpen D) (hf_pc : IsPiecewiseContinuousInTime f D)
    (hf_lip : IsLocallyLipschitzInState f D)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ D))
    (hV_lo : ∀ t ≥ 0, ∀ x ∈ D, V₁ x ≤ V t x) (hV_hi : ∀ t ≥ 0, ∀ x ∈ D, V t x ≤ V₂ x)
    (hWstar_cont : ContinuousOn (Function.uncurry Wstar) (Ici 0 ×ˢ D))
    (hWstar_int : ∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ x₀ ∈ D, ∀ x, IsNonautLocalSol f D t₀ t₁ x₀ x →
      ∫ τ in t₀..t₁, max (Wstar τ (x τ)) 0 ≤ M x₀)
    (h_dissip : ∀ t ≥ 0, ∀ x ∈ D, lyapunovDeriv V f t x - max (Wstar t x) 0 ≤ 0)
    {t₀ t₁ : ℝ} {x₀ : E} {x : ℝ → E} (hx : IsNonautLocalSol f D t₀ t₁ x₀ x)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    V₁ (x t) ≤ V₂ x₀ + M x₀ := by
  have hx_sub : IsNonautLocalSol f D t₀ t x₀ x := hx.init_eq ▸ hx.restrict le_rfl ht.1 ht.2
  obtain ⟨hint_V, hftc⟩ := lyapunov_sub_eq_intervalIntegral hD hV hf_pc hf_lip hx_sub
  have hint_W := intervalIntegrable_max_overshoot hWstar_cont hx_sub
  have hmono : ∫ τ in t₀..t, lyapunovDeriv V f τ (x τ) ≤ ∫ τ in t₀..t, max (Wstar τ (x τ)) 0 :=
    intervalIntegral.integral_mono_on ht.1 hint_V hint_W fun τ hτ ↦
      sub_nonpos.mp (h_dissip τ (hx.nonneg_t₀.trans hτ.1) (x τ) (hx_sub.mem_domain hτ))
  have hx₀D : x₀ ∈ D := hx.init_eq ▸ hx.mem_domain (left_mem_Icc.mpr hx.le_t₁)
  have hW_le := hWstar_int t₀ hx.nonneg_t₀ t ht.1 x₀ hx₀D x hx_sub
  have hlo := hV_lo t (hx.nonneg_t₀.trans ht.1) (x t) (hx.mem_domain ht)
  have hhi := hV_hi t₀ hx.nonneg_t₀ x₀ hx₀D
  have hinit : V t₀ (x t₀) = V t₀ x₀ := by rw [hx.init_eq]
  linarith

private lemma exists_radius_of_tendsto_cobounded {E : Type*} [NormedAddCommGroup E]
    {V₁ : E → ℝ} (hV₁_rad : Tendsto V₁ (Bornology.cobounded E) atTop) (A : ℝ) :
    ∃ R > 0, ∀ z : E, R ≤ ‖z‖ → A ≤ V₁ z := by
  have hcob : {z : E | A ≤ V₁ z} ∈ Bornology.cobounded E := (tendsto_atTop.mp hV₁_rad) A
  obtain ⟨R₀, -, hR₀⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hcob
  refine ⟨max R₀ 0 + 1, by positivity, fun z hz ↦ ?_⟩
  have hz' : R₀ ≤ ‖z‖ := by linarith [le_max_left R₀ 0]
  exact hR₀ hz'

end Helpers

section ProperSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **Overshoot Lyapunov Uniform Stability**: if $V_1(x) \le V(t, x) \le V_2(x)$, the orbital
derivative satisfies $\dot{V}(t, x) - \max(W^*(t, x), 0) \le 0$ on $[0, \infty) \times D$, and
finite-horizon integrals of $\max(W^*(\tau, x(\tau)), 0)$ along local solutions starting at
$(t_0, x_0)$ are bounded by a function $M(x_0)$ continuous on $D$ with $M(0) = 0$, then the
origin is uniformly stable on $D$. -/
theorem isNonautUniformlyStable_of_overshoot
    {f : ℝ → E → E} {D : Set E} {V Wstar : ℝ → E → ℝ} {V₁ V₂ M : E → ℝ}
    (hD : IsOpen D) (h0D : (0 : E) ∈ D) (hf0 : ∀ t ≥ 0, f t 0 = 0)
    (hf_pc : IsPiecewiseContinuousInTime f D) (hf_lip : IsLocallyLipschitzInState f D)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ D))
    (hV₁_cont : ContinuousOn V₁ D) (hV₁_pd : IsPositiveDefiniteOn V₁ D)
    (hV₂_cont : ContinuousOn V₂ D) (hV₂_pd : IsPositiveDefiniteOn V₂ D)
    (hV_lo : ∀ t ≥ 0, ∀ x ∈ D, V₁ x ≤ V t x) (hV_hi : ∀ t ≥ 0, ∀ x ∈ D, V t x ≤ V₂ x)
    (hWstar_cont : ContinuousOn (Function.uncurry Wstar) (Ici 0 ×ˢ D))
    (hM_cont : ContinuousOn M D) (hM_zero : M 0 = 0)
    (hWstar_int : ∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ x₀ ∈ D, ∀ x, IsNonautLocalSol f D t₀ t₁ x₀ x →
      ∫ τ in t₀..t₁, max (Wstar τ (x τ)) 0 ≤ M x₀)
    (h_dissip : ∀ t ≥ 0, ∀ x ∈ D, lyapunovDeriv V f t x - max (Wstar t x) 0 ≤ 0) :
    IsNonautUniformlyStable f D := by
  rw [isNonautUniformlyStable_iff]
  refine ⟨h0D, hf0, fun ε hε ↦ ?_⟩
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hD 0 h0D
  let r : ℝ := min (ε / 2) (R / 2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos hR_pos)
  have hr_lt_ε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hball : closedBall (0 : E) r ⊆ D := fun y hy ↦ hR_sub <| mem_ball_zero_iff.mpr <|
    (mem_closedBall_zero_iff.mp hy).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hR_pos))
  obtain ⟨γ, hγ_pos, hγ_shell⟩ := hV₁_pd.exists_pos_le_on_shell hV₁_cont hr hball
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    ((hV₂_cont.add hM_cont).continuousAt (hD.mem_nhds h0D)) γ hγ_pos
  let δ : ℝ := min r δ₁
  have hne_r : ∀ {t₀ t₁ : ℝ} {x₀ : E} {x : ℝ → E}, ‖x₀‖ < δ →
      IsNonautLocalSol f D t₀ t₁ x₀ x → ∀ s ∈ Icc t₀ t₁, ‖x s‖ ≠ r := by
    intro t₀ t₁ x₀ x hx₀δ hx s hs heq
    have hVt := lyapunov_upper_bound_of_overshoot hD hf_pc hf_lip hV hV_lo hV_hi hWstar_cont
      hWstar_int h_dissip hx hs
    have hd : dist (V₂ x₀ + M x₀) (V₂ 0 + M 0) < γ :=
      @hδ₁ x₀ (by simpa [dist_zero_right] using hx₀δ.trans_le (min_le_right _ _))
    rw [Real.dist_eq, hV₂_pd.map_zero, hM_zero, add_zero, sub_zero] at hd
    exact not_lt_of_ge (hγ_shell (x s) heq.ge heq.le) (hVt.trans_lt ((le_abs_self _).trans_lt hd))
  refine ⟨δ, lt_min hr hδ₁_pos, fun t₀ ht₀ x₀ hx₀D hx₀δ ↦
    exists_isNonautGlobalSol_of_trapped_closedBall hf_pc hf_lip hr hball ht₀
      (hx₀δ.trans_le (min_le_left _ _))
      (fun t₁ _ x hx hle t ht ↦ (hle t ht).lt_of_ne (hne_r hx₀δ hx t ht)),
    fun t₀ _ t₁ _ x₀ _ x hx hx₀δ t ht ↦
      (norm_lt_of_ne_on_Icc hx.continuousOn (hx.init_eq.symm ▸ hx₀δ.trans_le (min_le_left _ _))
        (hne_r hx₀δ hx) ht).trans hr_lt_ε⟩

/-- **Improper-integral Overshoot Lyapunov Uniform Stability**: when global solutions exist on
$[t_0, \infty)$ and $\int_{t_0}^\infty \max(W^*(\tau, x(\tau)), 0)\, d\tau \le M(x_0)$ holds
along global solutions with $M(0) = 0$, the origin is uniformly stable on $D$. -/
theorem isNonautUniformlyStable_of_overshoot_improper
    {f : ℝ → E → E} {D : Set E} {V Wstar : ℝ → E → ℝ} {V₁ V₂ M : E → ℝ}
    (hD : IsOpen D) (h0D : (0 : E) ∈ D) (hf0 : ∀ t ≥ 0, f t 0 = 0)
    (hf_pc : IsPiecewiseContinuousInTime f D) (hf_lip : IsLocallyLipschitzInState f D)
    (h_glob : ∀ t₀ ≥ 0, ∀ x₀ ∈ D, ∃ x, IsNonautGlobalSol f D t₀ x₀ x)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ D))
    (hV₁_cont : ContinuousOn V₁ D) (hV₁_pd : IsPositiveDefiniteOn V₁ D)
    (hV₂_cont : ContinuousOn V₂ D) (hV₂_pd : IsPositiveDefiniteOn V₂ D)
    (hV_lo : ∀ t ≥ 0, ∀ x ∈ D, V₁ x ≤ V t x) (hV_hi : ∀ t ≥ 0, ∀ x ∈ D, V t x ≤ V₂ x)
    (hWstar_cont : ContinuousOn (Function.uncurry Wstar) (Ici 0 ×ˢ D))
    (hM_cont : ContinuousOn M D) (hM_zero : M 0 = 0)
    (hWstar_improper : ∀ t₀ ≥ 0, ∀ x₀ ∈ D, ∀ x, IsNonautGlobalSol f D t₀ x₀ x →
      IntegrableOn (fun τ ↦ max (Wstar τ (x τ)) 0) (Ici t₀) ∧
        ∫ τ in Ici t₀, max (Wstar τ (x τ)) 0 ≤ M x₀)
    (h_dissip : ∀ t ≥ 0, ∀ x ∈ D, lyapunovDeriv V f t x - max (Wstar t x) 0 ≤ 0) :
    IsNonautUniformlyStable f D :=
  isNonautUniformlyStable_of_overshoot hD h0D hf0 hf_pc hf_lip hV hV₁_cont hV₁_pd hV₂_cont hV₂_pd
    hV_lo hV_hi hWstar_cont hM_cont hM_zero
    (fun _ ht₀ _ ht₁ _ hx₀ _ hx ↦
      finite_integral_le_of_improper_overshoot hf_lip h_glob hWstar_improper ht₀ ht₁ hx₀ hx)
    h_dissip

/-! ### 2. Overshoot Uniform Asymptotic & Global Uniform Asymptotic Stability (Theorem 2) -/

private lemma exists_hit_small_ball_of_overshoot_strict_dissip
    {f : ℝ → E → E} {D : Set E} {V Wstar : ℝ → E → ℝ} {V₁ V₂ V₃ M : E → ℝ}
    (hD : IsOpen D) (hf_pc : IsPiecewiseContinuousInTime f D)
    (hf_lip : IsLocallyLipschitzInState f D)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ D)) (hV₁_pd : IsPositiveDefiniteOn V₁ D)
    (hV_lo : ∀ t ≥ 0, ∀ x ∈ D, V₁ x ≤ V t x) (hV_hi : ∀ t ≥ 0, ∀ x ∈ D, V t x ≤ V₂ x)
    (hWstar_cont : ContinuousOn (Function.uncurry Wstar) (Ici 0 ×ˢ D))
    (hWstar_int : ∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ x₀ ∈ D, ∀ x, IsNonautLocalSol f D t₀ t₁ x₀ x →
      ∫ τ in t₀..t₁, max (Wstar τ (x τ)) 0 ≤ M x₀)
    (h_dissip : ∀ t ≥ 0, ∀ x ∈ D, lyapunovDeriv V f t x - max (Wstar t x) 0 ≤ -V₃ x)
    {δ_η r_b B₀ γ₃ t₀ : ℝ} {x₀ : E} {x : ℝ → E}
    (hγ₃_pos : 0 < γ₃) (hB₀_nonneg : 0 ≤ B₀) (ht₀ : 0 ≤ t₀) (hx₀D : x₀ ∈ D)
    (hVM_le : V₂ x₀ + M x₀ ≤ B₀) (hγ₃_shell : ∀ y, δ_η ≤ ‖y‖ → ‖y‖ ≤ r_b → γ₃ ≤ V₃ y)
    (hx : IsNonautGlobalSol f D t₀ x₀ x)
    (hx_norm : ∀ τ ∈ Icc t₀ (t₀ + (B₀ / γ₃ + 1)), ‖x τ‖ ≤ r_b) :
    ∃ s ∈ Icc t₀ (t₀ + (B₀ / γ₃ + 1)), ‖x s‖ < δ_η := by
  let T : ℝ := B₀ / γ₃ + 1
  have hT_pos : 0 < T := by positivity
  by_contra hno
  push Not at hno
  have hx_loc : IsNonautLocalSol f D t₀ (t₀ + T) x₀ x := hx.localSol (by linarith)
  obtain ⟨hint_V, hftc⟩ := lyapunov_sub_eq_intervalIntegral hD hV hf_pc hf_lip hx_loc
  have hint_W := intervalIntegrable_max_overshoot hWstar_cont hx_loc
  have hint_rhs : IntervalIntegrable (fun τ ↦ max (Wstar τ (x τ)) 0 - γ₃) volume t₀ (t₀ + T) :=
    hint_W.sub intervalIntegrable_const
  have hmono : ∫ τ in t₀..(t₀ + T), lyapunovDeriv V f τ (x τ) ≤
      ∫ τ in t₀..(t₀ + T), (max (Wstar τ (x τ)) 0 - γ₃) := by
    refine intervalIntegral.integral_mono_on (by linarith) hint_V hint_rhs fun τ hτ ↦ ?_
    linarith [h_dissip τ (ht₀.trans hτ.1) (x τ) (hx_loc.mem_domain hτ),
      hγ₃_shell (x τ) (hno τ hτ) (hx_norm τ hτ)]
  rw [intervalIntegral.integral_sub hint_W intervalIntegrable_const,
    intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hmono
  have hW_le := hWstar_int t₀ ht₀ (t₀ + T) (by linarith) x₀ hx₀D x hx_loc
  have hV_nonneg : 0 ≤ V (t₀ + T) (x (t₀ + T)) :=
    (hV₁_pd.nonneg (hx_loc.mem_domain (right_mem_Icc.mpr (by linarith)))).trans
      (hV_lo (t₀ + T) (by linarith) (x (t₀ + T))
        (hx_loc.mem_domain (right_mem_Icc.mpr (by linarith))))
  have hV0_le : V t₀ (x t₀) ≤ V₂ x₀ := hx_loc.init_eq ▸ hV_hi t₀ ht₀ x₀ hx₀D
  have hprod : T * γ₃ = B₀ + γ₃ := by dsimp only [T]; field_simp [hγ₃_pos.ne']
  linarith

/-- **Overshoot Lyapunov Uniform Asymptotic Stability**: strengthening the dissipation condition
to $\dot{V}(t, x) - \max(W^*(t, x), 0) \le -V_3(x)$ for a continuous positive definite function
$V_3$ on $D$ yields uniform asymptotic stability of the origin on $D$. -/
theorem isNonautUniformlyAsymptoticallyStable_of_overshoot
    {f : ℝ → E → E} {D : Set E} {V Wstar : ℝ → E → ℝ} {V₁ V₂ V₃ M : E → ℝ}
    (hD : IsOpen D) (h0D : (0 : E) ∈ D) (hf0 : ∀ t ≥ 0, f t 0 = 0)
    (hf_pc : IsPiecewiseContinuousInTime f D) (hf_lip : IsLocallyLipschitzInState f D)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ D))
    (hV₁_cont : ContinuousOn V₁ D) (hV₁_pd : IsPositiveDefiniteOn V₁ D)
    (hV₂_cont : ContinuousOn V₂ D) (hV₂_pd : IsPositiveDefiniteOn V₂ D)
    (hV₃_cont : ContinuousOn V₃ D) (hV₃_pd : IsPositiveDefiniteOn V₃ D)
    (hV_lo : ∀ t ≥ 0, ∀ x ∈ D, V₁ x ≤ V t x) (hV_hi : ∀ t ≥ 0, ∀ x ∈ D, V t x ≤ V₂ x)
    (hWstar_cont : ContinuousOn (Function.uncurry Wstar) (Ici 0 ×ˢ D))
    (hM_cont : ContinuousOn M D) (hM_zero : M 0 = 0)
    (hWstar_int : ∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ x₀ ∈ D, ∀ x, IsNonautLocalSol f D t₀ t₁ x₀ x →
      ∫ τ in t₀..t₁, max (Wstar τ (x τ)) 0 ≤ M x₀)
    (h_dissip : ∀ t ≥ 0, ∀ x ∈ D, lyapunovDeriv V f t x - max (Wstar t x) 0 ≤ -V₃ x) :
    IsNonautUniformlyAsymptoticallyStable f D := by
  have hstab : IsNonautUniformlyStable f D :=
    isNonautUniformlyStable_of_overshoot hD h0D hf0 hf_pc hf_lip hV hV₁_cont hV₁_pd hV₂_cont
      hV₂_pd hV_lo hV_hi hWstar_cont hM_cont hM_zero hWstar_int fun t ht x hx ↦
        (h_dissip t ht x hx).trans (neg_nonpos.mpr (hV₃_pd.nonneg hx))
  rw [isNonautUniformlyAsymptoticallyStable_iff]
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hD 0 h0D
  let r₀ : ℝ := R / 2
  have hr₀_pos : 0 < r₀ := half_pos hR_pos
  have hball₀ : closedBall (0 : E) r₀ ⊆ D := fun y hy ↦ hR_sub <| mem_ball_zero_iff.mpr <|
    (mem_closedBall_zero_iff.mp hy).trans_lt (half_lt_self hR_pos)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_glob, hδ₀_stay⟩ :=
    (isNonautUniformlyStable_iff.mp hstab).2.2 r₀ hr₀_pos
  let c : ℝ := min δ₀ r₀
  obtain ⟨B_raw, hB_raw⟩ := (isCompact_closedBall (0 : E) r₀).exists_bound_of_continuousOn
    ((hV₂_cont.add hM_cont).mono hball₀)
  let B₀ : ℝ := max B_raw 0
  refine ⟨hstab, c, lt_min hδ₀_pos hr₀_pos, fun t₀ ht₀ x₀ hx₀D hx₀c ↦
    hδ₀_glob t₀ ht₀ x₀ hx₀D (hx₀c.trans_le (min_le_left _ _)), fun η hη ↦ ?_⟩
  obtain ⟨δ_η, hδη_pos, _, hδη_stay⟩ := (isNonautUniformlyStable_iff.mp hstab).2.2 η hη
  obtain ⟨γ₃, hγ₃_pos, hγ₃_shell⟩ := hV₃_pd.exists_pos_le_on_shell hV₃_cont hδη_pos hball₀
  let T : ℝ := B₀ / γ₃ + 1
  refine ⟨T, by positivity, fun t₀ ht₀ x₀ hx₀D x hx hx₀c t ht ↦ ?_⟩
  have hx₀_ball : x₀ ∈ closedBall (0 : E) r₀ :=
    mem_closedBall_zero_iff.mpr (hx₀c.le.trans (min_le_right _ _))
  have hVM_le : V₂ x₀ + M x₀ ≤ B₀ := (le_abs_self _).trans
    ((Real.norm_eq_abs _ ▸ hB_raw x₀ hx₀_ball).trans (le_max_left _ _))
  have hx_norm : ∀ τ ∈ Icc t₀ (t₀ + T), ‖x τ‖ ≤ r₀ := fun τ hτ ↦
    (hδ₀_stay t₀ ht₀ (t₀ + T) (by linarith [hτ.1, hτ.2]) x₀ hx₀D x
      (hx.localSol (by linarith [hτ.1, hτ.2])) (hx₀c.trans_le (min_le_left _ _)) τ hτ).le
  obtain ⟨s, hs, hxs_lt⟩ := exists_hit_small_ball_of_overshoot_strict_dissip hD hf_pc hf_lip hV
    hV₁_pd hV_lo hV_hi hWstar_cont hWstar_int h_dissip hγ₃_pos (le_max_right _ _) ht₀ hx₀D
    hVM_le hγ₃_shell hx hx_norm
  have hst : s ≤ t := hs.2.trans ht
  have hx_rest : IsNonautLocalSol f D s t (x s) x := (hx.restart hs.1).localSol hst
  exact hδη_stay s (ht₀.trans hs.1) t hst (x s)
    (hx_rest.mem_domain (left_mem_Icc.mpr hst)) x hx_rest hxs_lt t (right_mem_Icc.mpr hst)

/-- **Improper-integral Overshoot Uniform Asymptotic Stability**: when global solutions exist on
$[t_0, \infty)$ and $\int_{t_0}^\infty \max(W^*(\tau, x(\tau)), 0)\, d\tau \le M(x_0)$ holds
along global solutions with $M(0) = 0$, strengthening the dissipation inequality to
$\dot{V}(t, x) - \max(W^*(t, x), 0) \le -V_3(x)$ yields uniform asymptotic stability on $D$. -/
theorem isNonautUniformlyAsymptoticallyStable_of_overshoot_improper
    {f : ℝ → E → E} {D : Set E} {V Wstar : ℝ → E → ℝ} {V₁ V₂ V₃ M : E → ℝ}
    (hD : IsOpen D) (h0D : (0 : E) ∈ D) (hf0 : ∀ t ≥ 0, f t 0 = 0)
    (hf_pc : IsPiecewiseContinuousInTime f D) (hf_lip : IsLocallyLipschitzInState f D)
    (h_glob : ∀ t₀ ≥ 0, ∀ x₀ ∈ D, ∃ x, IsNonautGlobalSol f D t₀ x₀ x)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ D))
    (hV₁_cont : ContinuousOn V₁ D) (hV₁_pd : IsPositiveDefiniteOn V₁ D)
    (hV₂_cont : ContinuousOn V₂ D) (hV₂_pd : IsPositiveDefiniteOn V₂ D)
    (hV₃_cont : ContinuousOn V₃ D) (hV₃_pd : IsPositiveDefiniteOn V₃ D)
    (hV_lo : ∀ t ≥ 0, ∀ x ∈ D, V₁ x ≤ V t x) (hV_hi : ∀ t ≥ 0, ∀ x ∈ D, V t x ≤ V₂ x)
    (hWstar_cont : ContinuousOn (Function.uncurry Wstar) (Ici 0 ×ˢ D))
    (hM_cont : ContinuousOn M D) (hM_zero : M 0 = 0)
    (hWstar_improper : ∀ t₀ ≥ 0, ∀ x₀ ∈ D, ∀ x, IsNonautGlobalSol f D t₀ x₀ x →
      IntegrableOn (fun τ ↦ max (Wstar τ (x τ)) 0) (Ici t₀) ∧
        ∫ τ in Ici t₀, max (Wstar τ (x τ)) 0 ≤ M x₀)
    (h_dissip : ∀ t ≥ 0, ∀ x ∈ D, lyapunovDeriv V f t x - max (Wstar t x) 0 ≤ -V₃ x) :
    IsNonautUniformlyAsymptoticallyStable f D :=
  isNonautUniformlyAsymptoticallyStable_of_overshoot hD h0D hf0 hf_pc hf_lip hV hV₁_cont hV₁_pd
    hV₂_cont hV₂_pd hV₃_cont hV₃_pd hV_lo hV_hi hWstar_cont hM_cont hM_zero
    (fun _ ht₀ _ ht₁ _ hx₀ _ hx ↦
      finite_integral_le_of_improper_overshoot hf_lip h_glob hWstar_improper ht₀ ht₁ hx₀ hx)
    h_dissip

/-- **Overshoot Lyapunov Global Uniform Asymptotic Stability**: when $D = \mathrm{univ}$ and
$V_1$ is radially unbounded (`Tendsto V₁ (Bornology.cobounded E) atTop`), the conditions of the
overshoot asymptotic stability theorem imply global uniform asymptotic stability
(`ODE.IsNonautGloballyUniformlyAsymptoticallyStable`). -/
theorem isNonautGloballyUniformlyAsymptoticallyStable_of_overshoot
    {f : ℝ → E → E} {V Wstar : ℝ → E → ℝ} {V₁ V₂ V₃ M : E → ℝ}
    (hf0 : ∀ t ≥ 0, f t 0 = 0)
    (hf_pc : IsPiecewiseContinuousInTime f univ) (hf_lip : IsLocallyLipschitzInState f univ)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ univ))
    (hV₁_cont : ContinuousOn V₁ univ) (hV₁_pd : IsPositiveDefiniteOn V₁ univ)
    (hV₁_rad : Tendsto V₁ (Bornology.cobounded E) atTop)
    (hV₂_cont : ContinuousOn V₂ univ) (hV₂_pd : IsPositiveDefiniteOn V₂ univ)
    (hV₃_cont : ContinuousOn V₃ univ) (hV₃_pd : IsPositiveDefiniteOn V₃ univ)
    (hV_lo : ∀ t ≥ 0, ∀ x, V₁ x ≤ V t x) (hV_hi : ∀ t ≥ 0, ∀ x, V t x ≤ V₂ x)
    (hWstar_cont : ContinuousOn (Function.uncurry Wstar) (Ici 0 ×ˢ univ))
    (hM_cont : ContinuousOn M univ) (hM_zero : M 0 = 0)
    (hWstar_int : ∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ x₀ x, IsNonautLocalSol f univ t₀ t₁ x₀ x →
      ∫ τ in t₀..t₁, max (Wstar τ (x τ)) 0 ≤ M x₀)
    (h_dissip : ∀ t ≥ 0, ∀ x, lyapunovDeriv V f t x - max (Wstar t x) 0 ≤ -V₃ x) :
    IsNonautGloballyUniformlyAsymptoticallyStable f := by
  have hV_lo' : ∀ t ≥ 0, ∀ x ∈ (univ : Set E), V₁ x ≤ V t x := fun t ht x _ ↦ hV_lo t ht x
  have hV_hi' : ∀ t ≥ 0, ∀ x ∈ (univ : Set E), V t x ≤ V₂ x := fun t ht x _ ↦ hV_hi t ht x
  have hWstar_int' : ∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ x₀ ∈ (univ : Set E), ∀ x,
      IsNonautLocalSol f univ t₀ t₁ x₀ x → ∫ τ in t₀..t₁, max (Wstar τ (x τ)) 0 ≤ M x₀ :=
    fun t₀ ht₀ t₁ ht₁ x₀ _ x hx ↦ hWstar_int t₀ ht₀ t₁ ht₁ x₀ x hx
  have h_dissip0 : ∀ t ≥ 0, ∀ x ∈ (univ : Set E),
      lyapunovDeriv V f t x - max (Wstar t x) 0 ≤ 0 := fun t ht x hx ↦
    (h_dissip t ht x).trans (neg_nonpos.mpr (hV₃_pd.nonneg hx))
  have hstab : IsNonautUniformlyStable f univ :=
    isNonautUniformlyStable_of_overshoot isOpen_univ (mem_univ 0) hf0 hf_pc hf_lip hV hV₁_cont
      hV₁_pd hV₂_cont hV₂_pd hV_lo' hV_hi' hWstar_cont hM_cont hM_zero hWstar_int' h_dissip0
  have hball_escape : ∀ c > 0, ∃ r_c, c < r_c ∧ ∃ B_c, 0 ≤ B_c ∧
      (∀ y ∈ closedBall (0 : E) c, V₂ y + M y ≤ B_c) ∧
      (∀ (t₀ : ℝ), 0 ≤ t₀ → ∀ x₀ : E, ‖x₀‖ ≤ c → ∃ x, IsNonautGlobalSol f univ t₀ x₀ x) ∧
      ∀ (t₀ t₁ : ℝ), 0 ≤ t₀ → t₀ ≤ t₁ → ∀ (x₀ : E) (x : ℝ → E),
        IsNonautLocalSol f univ t₀ t₁ x₀ x → ‖x₀‖ ≤ c → ∀ t ∈ Icc t₀ t₁, ‖x t‖ < r_c := by
    intro c hc
    obtain ⟨B_raw, hB_raw⟩ := (isCompact_closedBall (0 : E) c).exists_bound_of_continuousOn
      ((hV₂_cont.add hM_cont).mono (subset_univ _))
    let B_c : ℝ := max B_raw 0
    have hVM_le : ∀ y ∈ closedBall (0 : E) c, V₂ y + M y ≤ B_c := fun y hy ↦
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hB_raw y hy).trans (le_max_left _ _))
    obtain ⟨R₁, _, hR₁⟩ := exists_radius_of_tendsto_cobounded hV₁_rad (B_c + 1)
    let r_c : ℝ := max R₁ (c + 1)
    have hrc_gt : c < r_c := (lt_add_one c).trans_le (le_max_right _ _)
    have hrc_pos : 0 < r_c := hc.trans hrc_gt
    have hne_rc : ∀ {t₀ t₁ : ℝ} {x₀ : E} {x : ℝ → E}, ‖x₀‖ ≤ c →
        IsNonautLocalSol f univ t₀ t₁ x₀ x → ∀ s ∈ Icc t₀ t₁, ‖x s‖ ≠ r_c := by
      intro t₀ t₁ x₀ x hx₀c hx s hs heq
      have hVt := lyapunov_upper_bound_of_overshoot isOpen_univ hf_pc hf_lip hV hV_lo' hV_hi'
        hWstar_cont hWstar_int' h_dissip0 hx hs
      have hV_lt : V₁ (x s) < B_c + 1 :=
        hVt.trans_lt ((hVM_le x₀ (mem_closedBall_zero_iff.mpr hx₀c)).trans_lt (lt_add_one B_c))
      exact not_lt_of_ge (hR₁ (x s) ((le_max_left R₁ (c + 1)).trans heq.symm.le)) hV_lt
    refine ⟨r_c, hrc_gt, B_c, le_max_right _ _, hVM_le, fun t₀ ht₀ x₀ hx₀c ↦
      exists_isNonautGlobalSol_of_trapped_closedBall hf_pc hf_lip hrc_pos (subset_univ _) ht₀
        (hx₀c.trans_lt hrc_gt)
        (fun t₁ _ x hx hle t ht ↦ (hle t ht).lt_of_ne (hne_rc hx₀c hx t ht)),
      fun t₀ t₁ _ _ x₀ x hx hx₀c t ht ↦
        norm_lt_of_ne_on_Icc hx.continuousOn (hx.init_eq.symm ▸ hx₀c.trans_lt hrc_gt)
          (hne_rc hx₀c hx) ht⟩
  have hglob_all : ∀ (t₀ : ℝ), 0 ≤ t₀ → ∀ x₀ : E, ∃ x, IsNonautGlobalSol f univ t₀ x₀ x := by
    intro t₀ ht₀ x₀
    obtain ⟨_, _, _, _, _, hglob, _⟩ := hball_escape (‖x₀‖ + 1) (by positivity)
    exact hglob t₀ ht₀ x₀ (by linarith)
  let P : ℝ → ℝ → Prop := fun ε d ↦ 0 < d ∧ ∀ (t₀ t₁ : ℝ), 0 ≤ t₀ → t₀ ≤ t₁ →
    ∀ (x₀ : E) (x : ℝ → E), IsNonautLocalSol f univ t₀ t₁ x₀ x → ‖x₀‖ < d →
      ∀ t ∈ Icc t₀ t₁, ‖x t‖ < ε
  let S : ℝ → Set ℝ := fun ε ↦ {d : ℝ | d ≤ max ε 0 ∧ P ε d}
  let δ : ℝ → ℝ := fun ε ↦ sSup (S ε)
  have hS_bdd : ∀ ε : ℝ, BddAbove (S ε) := fun ε ↦ ⟨max ε 0, fun _ hd ↦ hd.1⟩
  have hS_ne : ∀ {ε : ℝ}, 0 < ε → (S ε).Nonempty := by
    intro ε hε
    obtain ⟨d₀, hd₀_pos, _, hd₀_stay⟩ := (isNonautUniformlyStable_iff.mp hstab).2.2 ε hε
    refine ⟨min d₀ ε, (min_le_right _ _).trans (le_max_left _ _), lt_min hd₀_pos hε,
      fun t₀ t₁ ht₀ ht₁ x₀ x hx hx₀ ↦
        hd₀_stay t₀ ht₀ t₁ ht₁ x₀ (mem_univ x₀) x hx (hx₀.trans_le (min_le_left _ _))⟩
  have hδ_top : Tendsto δ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    let c : ℝ := max b 1
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
    obtain ⟨r_c, hrc_gt, _, _, _, _, hrc_stay⟩ := hball_escape c hc_pos
    refine ⟨r_c, fun ε hε ↦ ?_⟩
    have hc_mem : c ∈ S ε := ⟨(hrc_gt.le.trans hε).trans (le_max_left _ _), hc_pos,
      fun t₀ t₁ ht₀ ht₁ x₀ x hx hx₀ t ht ↦
        (hrc_stay t₀ t₁ ht₀ ht₁ x₀ x hx hx₀.le t ht).trans_le hε⟩
    exact (le_max_left b 1).trans (le_csSup (hS_bdd ε) hc_mem)
  rw [isNonautGloballyUniformlyAsymptoticallyStable_iff]
  refine ⟨hstab, ⟨δ, hδ_top, fun ε hε ↦ ?_⟩, fun η hη c hc ↦ ?_⟩
  · obtain ⟨d₁, hd₁_mem⟩ := hS_ne hε
    refine ⟨hd₁_mem.2.1.trans_le (le_csSup (hS_bdd ε) hd₁_mem),
      fun t₀ ht₀ x₀ _ ↦ hglob_all t₀ ht₀ x₀, fun t₀ ht₀ t₁ ht₁ x₀ x hx hx₀ t ht ↦ ?_⟩
    obtain ⟨d, hd_mem, hlt_d⟩ := (lt_csSup_iff (hS_bdd ε) (hS_ne hε)).mp hx₀
    exact hd_mem.2.2 t₀ t₁ ht₀ ht₁ x₀ x hx hlt_d t ht
  · obtain ⟨r_c, hrc_gt, B_c, hBc_nonneg, hVM_le, _, hrc_stay⟩ := hball_escape c hc
    obtain ⟨δ_η, hδη_pos, _, hδη_stay⟩ := (isNonautUniformlyStable_iff.mp hstab).2.2 η hη
    obtain ⟨γ₃, hγ₃_pos, hγ₃_shell⟩ :=
      hV₃_pd.exists_pos_le_on_shell hV₃_cont hδη_pos (subset_univ (closedBall (0 : E) r_c))
    let T : ℝ := B_c / γ₃ + 1
    refine ⟨T, by positivity, fun t₀ ht₀ x₀ x hx hx₀c t ht ↦ ?_⟩
    have hx_norm : ∀ τ ∈ Icc t₀ (t₀ + T), ‖x τ‖ ≤ r_c := fun τ hτ ↦
      (hrc_stay t₀ (t₀ + T) ht₀ (by linarith [hτ.1, hτ.2]) x₀ x
        (hx.localSol (by linarith [hτ.1, hτ.2])) hx₀c.le τ hτ).le
    obtain ⟨s, hs, hxs_lt⟩ := exists_hit_small_ball_of_overshoot_strict_dissip isOpen_univ hf_pc
      hf_lip hV hV₁_pd hV_lo' hV_hi' hWstar_cont hWstar_int'
      (fun t ht x _ ↦ h_dissip t ht x) hγ₃_pos hBc_nonneg ht₀ (mem_univ x₀)
      (hVM_le x₀ (mem_closedBall_zero_iff.mpr hx₀c.le)) hγ₃_shell hx hx_norm
    have hst : s ≤ t := hs.2.trans ht
    have hx_rest : IsNonautLocalSol f univ s t (x s) x := (hx.restart hs.1).localSol hst
    exact hδη_stay s (ht₀.trans hs.1) t hst (x s) (mem_univ _) x hx_rest hxs_lt t
      (right_mem_Icc.mpr hst)

end ProperSpace

/-! ### 3. Specializations to `EuclideanSpace ℝ (Fin n)` -/

section EuclideanSpecializations

/-- Specialization of overshoot Lyapunov uniform stability to `EuclideanSpace ℝ (Fin n)`. -/
theorem theorem1_uniformlyStable {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V Wstar : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {V₁ V₂ M : EuclideanSpace ℝ (Fin n) → ℝ}
    (hD : IsOpen D) (h0D : (0 : EuclideanSpace ℝ (Fin n)) ∈ D) (hf0 : ∀ t ≥ 0, f t 0 = 0)
    (hf_pc : IsPiecewiseContinuousInTime f D) (hf_lip : IsLocallyLipschitzInState f D)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ D))
    (hV₁_cont : ContinuousOn V₁ D) (hV₁_pd : IsPositiveDefiniteOn V₁ D)
    (hV₂_cont : ContinuousOn V₂ D) (hV₂_pd : IsPositiveDefiniteOn V₂ D)
    (hV_lo : ∀ t ≥ 0, ∀ x ∈ D, V₁ x ≤ V t x) (hV_hi : ∀ t ≥ 0, ∀ x ∈ D, V t x ≤ V₂ x)
    (hWstar_cont : ContinuousOn (Function.uncurry Wstar) (Ici 0 ×ˢ D))
    (hM_cont : ContinuousOn M D) (hM_zero : M 0 = 0)
    (hWstar_int : ∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ x₀ ∈ D, ∀ x, IsNonautLocalSol f D t₀ t₁ x₀ x →
      ∫ τ in t₀..t₁, max (Wstar τ (x τ)) 0 ≤ M x₀)
    (h_dissip : ∀ t ≥ 0, ∀ x ∈ D, lyapunovDeriv V f t x - max (Wstar t x) 0 ≤ 0) :
    IsNonautUniformlyStable f D :=
  isNonautUniformlyStable_of_overshoot hD h0D hf0 hf_pc hf_lip hV hV₁_cont hV₁_pd hV₂_cont hV₂_pd
    hV_lo hV_hi hWstar_cont hM_cont hM_zero hWstar_int h_dissip

/-- Specialization of overshoot uniform asymptotic stability to `EuclideanSpace ℝ (Fin n)`. -/
theorem theorem2_uniformlyAsymptoticallyStable {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V Wstar : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {V₁ V₂ V₃ M : EuclideanSpace ℝ (Fin n) → ℝ}
    (hD : IsOpen D) (h0D : (0 : EuclideanSpace ℝ (Fin n)) ∈ D) (hf0 : ∀ t ≥ 0, f t 0 = 0)
    (hf_pc : IsPiecewiseContinuousInTime f D) (hf_lip : IsLocallyLipschitzInState f D)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ D))
    (hV₁_cont : ContinuousOn V₁ D) (hV₁_pd : IsPositiveDefiniteOn V₁ D)
    (hV₂_cont : ContinuousOn V₂ D) (hV₂_pd : IsPositiveDefiniteOn V₂ D)
    (hV₃_cont : ContinuousOn V₃ D) (hV₃_pd : IsPositiveDefiniteOn V₃ D)
    (hV_lo : ∀ t ≥ 0, ∀ x ∈ D, V₁ x ≤ V t x) (hV_hi : ∀ t ≥ 0, ∀ x ∈ D, V t x ≤ V₂ x)
    (hWstar_cont : ContinuousOn (Function.uncurry Wstar) (Ici 0 ×ˢ D))
    (hM_cont : ContinuousOn M D) (hM_zero : M 0 = 0)
    (hWstar_int : ∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ x₀ ∈ D, ∀ x, IsNonautLocalSol f D t₀ t₁ x₀ x →
      ∫ τ in t₀..t₁, max (Wstar τ (x τ)) 0 ≤ M x₀)
    (h_dissip : ∀ t ≥ 0, ∀ x ∈ D, lyapunovDeriv V f t x - max (Wstar t x) 0 ≤ -V₃ x) :
    IsNonautUniformlyAsymptoticallyStable f D :=
  isNonautUniformlyAsymptoticallyStable_of_overshoot hD h0D hf0 hf_pc hf_lip hV hV₁_cont hV₁_pd
    hV₂_cont hV₂_pd hV₃_cont hV₃_pd hV_lo hV_hi hWstar_cont hM_cont hM_zero hWstar_int h_dissip

/-- Specialization of overshoot global uniform asymptotic stability to
`EuclideanSpace ℝ (Fin n)`. -/
theorem theorem2_globallyUniformlyAsymptoticallyStable {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V Wstar : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {V₁ V₂ V₃ M : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf0 : ∀ t ≥ 0, f t 0 = 0)
    (hf_pc : IsPiecewiseContinuousInTime f univ) (hf_lip : IsLocallyLipschitzInState f univ)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ univ))
    (hV₁_cont : ContinuousOn V₁ univ) (hV₁_pd : IsPositiveDefiniteOn V₁ univ)
    (hV₁_rad : Tendsto V₁ (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop)
    (hV₂_cont : ContinuousOn V₂ univ) (hV₂_pd : IsPositiveDefiniteOn V₂ univ)
    (hV₃_cont : ContinuousOn V₃ univ) (hV₃_pd : IsPositiveDefiniteOn V₃ univ)
    (hV_lo : ∀ t ≥ 0, ∀ x, V₁ x ≤ V t x) (hV_hi : ∀ t ≥ 0, ∀ x, V t x ≤ V₂ x)
    (hWstar_cont : ContinuousOn (Function.uncurry Wstar) (Ici 0 ×ˢ univ))
    (hM_cont : ContinuousOn M univ) (hM_zero : M 0 = 0)
    (hWstar_int : ∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ x₀ x, IsNonautLocalSol f univ t₀ t₁ x₀ x →
      ∫ τ in t₀..t₁, max (Wstar τ (x τ)) 0 ≤ M x₀)
    (h_dissip : ∀ t ≥ 0, ∀ x, lyapunovDeriv V f t x - max (Wstar t x) 0 ≤ -V₃ x) :
    IsNonautGloballyUniformlyAsymptoticallyStable f :=
  isNonautGloballyUniformlyAsymptoticallyStable_of_overshoot hf0 hf_pc hf_lip hV hV₁_cont hV₁_pd
    hV₁_rad hV₂_cont hV₂_pd hV₃_cont hV₃_pd hV_lo hV_hi hWstar_cont hM_cont hM_zero hWstar_int
    h_dissip

end EuclideanSpecializations

/-! ### 4. Counterexample for `M(0) > 0` & Non-Degenerate Positive Witness -/

section CounterexampleAndWitness

/-- Standard quadratic Lyapunov energy $\frac{1}{2}\|x\|^2$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def halfNormSq (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

theorem halfNormSq_def (n : ℕ) :
    halfNormSq n = fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

@[simp, grind =]
theorem halfNormSq_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    halfNormSq n x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

private lemma hasFDerivAt_halfNormSq (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (halfNormSq n) (innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ x) x := by
    simpa only [sub_zero] using TauCeti.hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin n)) x
  exact (hsq.const_mul (1 / 2 : ℝ)).congr_fderiv (by
    ext v; simp [two_smul]; ring)

private lemma lyapunovDeriv_halfNormSq (n : ℕ)
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lyapunovDeriv (fun _ ↦ halfNormSq n) f t x = inner ℝ x (f t x) := by
  rw [lyapunovDeriv_const_time, (hasFDerivAt_halfNormSq n x).fderiv, innerSL_apply_apply]

private lemma contDiff_halfNormSq (n : ℕ) : ContDiff ℝ 1 (halfNormSq n) := by
  rw [halfNormSq_def]
  exact contDiff_const.mul (contDiff_id.norm_sq ℝ)

private lemma isPositiveDefiniteOn_halfNormSq (n : ℕ) (D : Set (EuclideanSpace ℝ (Fin n))) :
    IsPositiveDefiniteOn (halfNormSq n) D := by
  rw [isPositiveDefiniteOn_iff]
  exact ⟨by simp, fun x _ hne ↦ mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hne))⟩

private lemma tendsto_halfNormSq_cobounded (n : ℕ) :
    Tendsto (halfNormSq n) (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop := by
  rw [halfNormSq_def]
  exact Tendsto.const_mul_atTop (by norm_num)
    ((tendsto_pow_atTop (by norm_num)).comp tendsto_norm_cobounded_atTop)

/-- Smooth cubic-saturated repulsive vector field $f(t, x) = (1 - \|x\|^2) x$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def cubicRepulsionField (n : ℕ) (_t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 - ‖x‖ ^ 2) • x

theorem cubicRepulsionField_def (n : ℕ) :
    cubicRepulsionField n = fun (_t : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦ (1 - ‖x‖ ^ 2) • x := by
  rfl

@[simp, grind =]
theorem cubicRepulsionField_apply (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cubicRepulsionField n t x = (1 - ‖x‖ ^ 2) • x := by rfl

/-- Overshoot function $W^*(t, x) = (1 - \|x\|^2)\|x\|^2$ associated with `cubicRepulsionField`
and `halfNormSq`. -/
noncomputable def cubicRepulsionOvershoot (n : ℕ) (_t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - ‖x‖ ^ 2) * ‖x‖ ^ 2

theorem cubicRepulsionOvershoot_def (n : ℕ) :
    cubicRepulsionOvershoot n =
      fun (_t : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦ (1 - ‖x‖ ^ 2) * ‖x‖ ^ 2 := by rfl

@[simp, grind =]
theorem cubicRepulsionOvershoot_apply (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cubicRepulsionOvershoot n t x = (1 - ‖x‖ ^ 2) * ‖x‖ ^ 2 := by rfl

private lemma lyapunovDeriv_cubicRepulsionField (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lyapunovDeriv (fun _ ↦ halfNormSq n) (cubicRepulsionField n) t x =
      cubicRepulsionOvershoot n t x := by
  rw [lyapunovDeriv_halfNormSq, cubicRepulsionField_apply, cubicRepulsionOvershoot_apply,
    real_inner_smul_right, real_inner_self_eq_norm_sq]

private noncomputable def cubicRepulsionDenom (n : ℕ) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  1 + ‖x₀‖ ^ 2 * (Real.exp (2 * (t - t₀)) - 1)

private noncomputable def cubicRepulsionScale (n : ℕ) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  Real.exp (t - t₀) / Real.sqrt (cubicRepulsionDenom n t₀ x₀ t)

private noncomputable def cubicRepulsionSol (n : ℕ) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  cubicRepulsionScale n t₀ x₀ t • x₀

private lemma cubicRepulsionDenom_ge_one {n : ℕ} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (x₀ : EuclideanSpace ℝ (Fin n)) : 1 ≤ cubicRepulsionDenom n t₀ x₀ t := by
  have hexp : 1 ≤ Real.exp (2 * (t - t₀)) := Real.one_le_exp (by linarith)
  have hnonneg : 0 ≤ ‖x₀‖ ^ 2 * (Real.exp (2 * (t - t₀)) - 1) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hexp)
  unfold cubicRepulsionDenom
  linarith

private lemma norm_sq_cubicRepulsionSol {n : ℕ} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ‖cubicRepulsionSol n t₀ x₀ t‖ ^ 2 =
      ‖x₀‖ ^ 2 * Real.exp (2 * (t - t₀)) / cubicRepulsionDenom n t₀ x₀ t := by
  have hD : 0 ≤ cubicRepulsionDenom n t₀ x₀ t :=
    zero_le_one.trans (cubicRepulsionDenom_ge_one ht x₀)
  unfold cubicRepulsionSol cubicRepulsionScale
  rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_div, div_pow, sq_abs, sq_abs, Real.sq_sqrt hD,
    ← Real.exp_nat_mul, Nat.cast_ofNat]
  set E2 := Real.exp (2 * (t - t₀))
  ring

private lemma one_sub_norm_sq_cubicRepulsionSol {n : ℕ} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    1 - ‖cubicRepulsionSol n t₀ x₀ t‖ ^ 2 =
      (1 - ‖x₀‖ ^ 2) / cubicRepulsionDenom n t₀ x₀ t := by
  have hD_ne : cubicRepulsionDenom n t₀ x₀ t ≠ 0 :=
    (zero_lt_one.trans_le (cubicRepulsionDenom_ge_one ht x₀)).ne'
  rw [norm_sq_cubicRepulsionSol ht x₀]
  unfold cubicRepulsionDenom at hD_ne ⊢
  set E2 := Real.exp (2 * (t - t₀))
  field_simp [hD_ne]
  ring

private lemma hasDerivAt_cubicRepulsionSol {n : ℕ} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (cubicRepulsionSol n t₀ x₀)
      (cubicRepulsionField n t (cubicRepulsionSol n t₀ x₀ t)) t := by
  have hD_pos : 0 < cubicRepulsionDenom n t₀ x₀ t :=
    zero_lt_one.trans_le (cubicRepulsionDenom_ge_one ht x₀)
  have hsqrt_pos : 0 < Real.sqrt (cubicRepulsionDenom n t₀ x₀ t) := Real.sqrt_pos.mpr hD_pos
  have hexp1 : HasDerivAt (fun s ↦ Real.exp (s - t₀)) (Real.exp (t - t₀)) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).exp
  have hexp2 : HasDerivAt (fun s ↦ Real.exp (2 * (s - t₀)))
      (2 * Real.exp (2 * (t - t₀))) t := by
    have hlin : HasDerivAt (fun s ↦ 2 * (s - t₀)) 2 t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul 2
    simpa only [mul_comm] using hlin.exp
  have hD_deriv : HasDerivAt (cubicRepulsionDenom n t₀ x₀)
      (2 * ‖x₀‖ ^ 2 * Real.exp (2 * (t - t₀))) t := by
    unfold cubicRepulsionDenom
    have hsub := (hexp2.sub_const 1).const_mul (‖x₀‖ ^ 2)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hsub.const_add 1
  have hsqrt_deriv : HasDerivAt (fun s ↦ Real.sqrt (cubicRepulsionDenom n t₀ x₀ s))
      (‖x₀‖ ^ 2 * Real.exp (2 * (t - t₀)) / Real.sqrt (cubicRepulsionDenom n t₀ x₀ t)) t :=
    (hD_deriv.sqrt hD_pos.ne').congr_deriv (by field_simp [hsqrt_pos.ne'])
  have hscale_deriv : HasDerivAt (cubicRepulsionScale n t₀ x₀)
      ((1 - ‖cubicRepulsionSol n t₀ x₀ t‖ ^ 2) * cubicRepulsionScale n t₀ x₀ t) t := by
    refine (hexp1.div hsqrt_deriv hsqrt_pos.ne').congr_deriv ?_
    rw [one_sub_norm_sq_cubicRepulsionSol ht x₀]
    unfold cubicRepulsionScale
    have hsq : Real.sqrt (cubicRepulsionDenom n t₀ x₀ t) ^ 2 =
        cubicRepulsionDenom n t₀ x₀ t := Real.sq_sqrt hD_pos.le
    have hdef : cubicRepulsionDenom n t₀ x₀ t =
        1 + ‖x₀‖ ^ 2 * (Real.exp (2 * (t - t₀)) - 1) := rfl
    set D := cubicRepulsionDenom n t₀ x₀ t
    set S := Real.sqrt D
    set E1 := Real.exp (t - t₀)
    set E2 := Real.exp (2 * (t - t₀))
    field_simp [hD_pos.ne', hsqrt_pos.ne']
    rw [hsq, hdef]
    ring
  exact (hscale_deriv.smul_const x₀).congr_deriv
    (by rw [cubicRepulsionField_apply, cubicRepulsionSol, smul_smul])

private lemma isNonautGlobalSol_cubicRepulsionSol (n : ℕ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsNonautGlobalSol (cubicRepulsionField n) univ t₀ x₀ (cubicRepulsionSol n t₀ x₀) := by
  rw [isNonautGlobalSol_iff]
  refine ⟨ht₀, fun t₁ ht₁ ↦ isNonautLocalSol_of_hasDerivAt ht₀ ht₁ ?_
    (fun _ _ ↦ mem_univ _) (fun t ht ↦ hasDerivAt_cubicRepulsionSol ht.1 x₀) ?_⟩
  · unfold cubicRepulsionSol cubicRepulsionScale cubicRepulsionDenom; simp
  · have hcont_D : ContinuousOn (cubicRepulsionDenom n t₀ x₀) (Icc t₀ t₁) := by
      unfold cubicRepulsionDenom; fun_prop
    have hcont_scale : ContinuousOn (cubicRepulsionScale n t₀ x₀) (Icc t₀ t₁) :=
      ContinuousOn.div (by fun_prop) hcont_D.sqrt fun t ht ↦
        (Real.sqrt_pos.mpr (zero_lt_one.trans_le (cubicRepulsionDenom_ge_one ht.1 x₀))).ne'
    have hcont_sol : ContinuousOn (cubicRepulsionSol n t₀ x₀) (Icc t₀ t₁) :=
      hcont_scale.smul continuousOn_const
    have hcont_f : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 - ‖y‖ ^ 2) • y) :=
      (continuous_const.sub (continuous_norm.pow 2)).smul continuous_id
    exact (hcont_f.comp_continuousOn hcont_sol).intervalIntegrable_of_Icc ht₁

private lemma contDiff_uncurry_cubicRepulsionField (n : ℕ) :
    ContDiff ℝ 1 (Function.uncurry (cubicRepulsionField n)) := by
  have heq : Function.uncurry (cubicRepulsionField n) =
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (1 - ‖p.2‖ ^ 2) • p.2 := by rfl
  rw [heq]
  exact (contDiff_const.sub (contDiff_snd.norm_sq ℝ)).smul contDiff_snd

private lemma integral_max_cubicRepulsionOvershoot_le_half {n : ℕ}
    {t₀ t₁ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsNonautLocalSol (cubicRepulsionField n) univ t₀ t₁ x₀ x) :
    ∫ τ in t₀..t₁, max (cubicRepulsionOvershoot n τ (x τ)) 0 ≤ 1 / 2 := by
  have hcf := contDiff_uncurry_cubicRepulsionField n
  have hlip : IsLocallyLipschitzInState (cubicRepulsionField n) univ :=
    IsLocallyLipschitzInState.of_contDiffOn isOpen_univ hcf.contDiffOn
  have hpc : IsPiecewiseContinuousInTime (cubicRepulsionField n) univ :=
    IsPiecewiseContinuousInTime.of_continuousOn hcf.continuous.continuousOn
  have heq : EqOn x (cubicRepulsionSol n t₀ x₀) (Icc t₀ t₁) :=
    hx.eqOn ((isNonautGlobalSol_cubicRepulsionSol n hx.nonneg_t₀ x₀).localSol hx.le_t₁) hlip
  by_cases hx₀ : ‖x₀‖ ≤ 1
  · have hsq₀ : ‖x₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x₀]
    have hnonneg : ∀ τ ∈ Icc t₀ t₁, 0 ≤ cubicRepulsionOvershoot n τ (x τ) := fun τ hτ ↦ by
      rw [heq hτ, cubicRepulsionOvershoot_apply, one_sub_norm_sq_cubicRepulsionSol hτ.1 x₀]
      exact mul_nonneg (div_nonneg (by linarith)
        (zero_le_one.trans (cubicRepulsionDenom_ge_one hτ.1 x₀))) (sq_nonneg _)
    have hcongr : EqOn (fun τ ↦ max (cubicRepulsionOvershoot n τ (x τ)) 0)
        (fun τ ↦ lyapunovDeriv (fun _ ↦ halfNormSq n) (cubicRepulsionField n) τ (x τ))
        (uIcc t₀ t₁) := by
      rw [uIcc_of_le hx.le_t₁]
      intro τ hτ
      dsimp only
      rw [max_eq_left (hnonneg τ hτ), lyapunovDeriv_cubicRepulsionField]
    have hV : ContDiffOn ℝ 1 (Function.uncurry fun (_ : ℝ) ↦ halfNormSq n) (Ici 0 ×ˢ univ) :=
      ((contDiff_halfNormSq n).comp contDiff_snd).contDiffOn
    obtain ⟨_, hftc⟩ := lyapunov_sub_eq_intervalIntegral isOpen_univ hV hpc hlip hx
    rw [intervalIntegral.integral_congr hcongr, ← hftc, hx.init_eq]
    have hxt₁ : ‖x t₁‖ ^ 2 ≤ 1 := by
      have hsub := one_sub_norm_sq_cubicRepulsionSol hx.le_t₁ x₀
      have hge : 0 ≤ (1 - ‖x₀‖ ^ 2) / cubicRepulsionDenom n t₀ x₀ t₁ :=
        div_nonneg (by linarith) (zero_le_one.trans (cubicRepulsionDenom_ge_one hx.le_t₁ x₀))
      rw [heq (right_mem_Icc.mpr hx.le_t₁)]
      linarith
    simp only [halfNormSq_apply]
    nlinarith [sq_nonneg ‖x₀‖]
  · push Not at hx₀
    have hsq₀ : 1 < ‖x₀‖ ^ 2 := by nlinarith
    have hzero : EqOn (fun τ ↦ max (cubicRepulsionOvershoot n τ (x τ)) 0)
        (fun _ ↦ (0 : ℝ)) (uIcc t₀ t₁) := by
      rw [uIcc_of_le hx.le_t₁]
      intro τ hτ
      dsimp only
      refine max_eq_right ?_
      rw [heq hτ, cubicRepulsionOvershoot_apply, one_sub_norm_sq_cubicRepulsionSol hτ.1 x₀]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (zero_le_one.trans (cubicRepulsionDenom_ge_one hτ.1 x₀))) (sq_nonneg _)
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    norm_num

private lemma integrableOn_and_integral_max_cubicRepulsionOvershoot_Ici_le_half {n : ℕ}
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsNonautGlobalSol (cubicRepulsionField n) univ t₀ x₀ x) :
    IntegrableOn (fun τ ↦ max (cubicRepulsionOvershoot n τ (x τ)) 0) (Ici t₀) ∧
      ∫ τ in Ici t₀, max (cubicRepulsionOvershoot n τ (x τ)) 0 ≤ 1 / 2 := by
  let g : ℝ → ℝ := fun τ ↦ max (cubicRepulsionOvershoot n τ (x τ)) 0
  have hW_cont : ContinuousOn (Function.uncurry (cubicRepulsionOvershoot n)) (Ici 0 ×ˢ univ) := by
    have heq : Function.uncurry (cubicRepulsionOvershoot n) =
        fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (1 - ‖p.2‖ ^ 2) * ‖p.2‖ ^ 2 := by rfl
    rw [heq]; fun_prop
  let b : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ)
  have hb : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_left atTop t₀ tendsto_natCast_atTop_atTop
  have hfi : ∀ k : ℕ, IntegrableOn g (Ioc t₀ (b k)) volume := fun k ↦ by
    have hk : t₀ ≤ b k := by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hk).mp
      (intervalIntegrable_max_overshoot hW_cont (hx.localSol hk))
  have hnorm_le : ∀ᶠ k : ℕ in atTop, (∫ τ in t₀..b k, ‖g τ‖) ≤ 1 / 2 := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have hk : t₀ ≤ b k := by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hcongr : EqOn (fun τ ↦ ‖g τ‖) g (uIcc t₀ (b k)) := by
      rw [uIcc_of_le hk]
      exact fun τ _ ↦ Real.norm_of_nonneg (le_max_right _ _)
    rw [intervalIntegral.integral_congr hcongr]
    exact integral_max_cubicRepulsionOvershoot_le_half (hx.localSol hk)
  have hint_Ioi : IntegrableOn g (Ioi t₀) volume :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded (1 / 2) t₀ hfi hb hnorm_le
  have htend := intervalIntegral_tendsto_integral_Ioi t₀ hint_Ioi hb
  have hval_Ioi : ∫ τ in Ioi t₀, g τ ≤ 1 / 2 :=
    le_of_tendsto htend <| Filter.Eventually.of_forall fun k ↦
      integral_max_cubicRepulsionOvershoot_le_half
        (hx.localSol (by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) k]))
  exact ⟨hint_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm,
    (integral_Ici_eq_integral_Ioi (f := g)).trans_le hval_Ioi⟩

/-- **Counterexample for positive $M(0)$**: on any nontrivial `EuclideanSpace ℝ (Fin n)`
(`[NeZero n]`) with $D = \mathrm{univ}$, the smooth system `cubicRepulsionField n`, quadratic
energy `halfNormSq n`, overshoot `cubicRepulsionOvershoot n`, and constant bounded continuous
function $M(x_0) = \frac{1}{2}$ satisfy all printed hypotheses of the overshoot stability
criterion (in both finite-horizon and improper-integral forms on $[t_0, \infty)$) except
$M(0) = 0$, yet the origin is not uniformly stable. -/
theorem not_isNonautUniformlyStable_overshoot_positive_M0 (n : ℕ) [NeZero n] :
    let f := cubicRepulsionField n
    let V : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ halfNormSq n
    let Wstar := cubicRepulsionOvershoot n
    let M : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ (1 / 2 : ℝ)
    (∀ t ≥ 0, f t 0 = 0) ∧ IsPiecewiseContinuousInTime f univ ∧ IsLocallyLipschitzInState f univ ∧
    (∀ t₀ ≥ 0, ∀ x₀, ∃ x, IsNonautGlobalSol f univ t₀ x₀ x) ∧
    ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ univ) ∧ ContinuousOn (halfNormSq n) univ ∧
    IsPositiveDefiniteOn (halfNormSq n) univ ∧
    Tendsto (halfNormSq n) (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop ∧
    ContinuousOn (Function.uncurry Wstar) (Ici 0 ×ˢ univ) ∧ (∀ t ≥ 0, Wstar t 0 = 0) ∧
    ContinuousOn M univ ∧ (∀ x, |M x| ≤ 1 / 2) ∧
    (∀ t₀ ≥ 0, ∀ x₀ x, IsNonautGlobalSol f univ t₀ x₀ x →
      IntegrableOn (fun τ ↦ max (Wstar τ (x τ)) 0) (Ici t₀) ∧
        ∫ τ in Ici t₀, max (Wstar τ (x τ)) 0 ≤ M x₀) ∧
    (∀ t₀ ≥ 0, ∀ t₁ ≥ t₀, ∀ x₀ x, IsNonautLocalSol f univ t₀ t₁ x₀ x →
      ∫ τ in t₀..t₁, max (Wstar τ (x τ)) 0 ≤ M x₀) ∧
    (∀ t ≥ 0, ∀ x, lyapunovDeriv V f t x - max (Wstar t x) 0 ≤ 0) ∧
    ¬ IsNonautUniformlyStable f univ := by
  dsimp only
  have hcf := contDiff_uncurry_cubicRepulsionField n
  have hW_cont : ContinuousOn (Function.uncurry (cubicRepulsionOvershoot n)) (Ici 0 ×ˢ univ) := by
    have heq : Function.uncurry (cubicRepulsionOvershoot n) =
        fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (1 - ‖p.2‖ ^ 2) * ‖p.2‖ ^ 2 := by rfl
    rw [heq]; fun_prop
  refine ⟨fun _ _ ↦ by simp,
    IsPiecewiseContinuousInTime.of_continuousOn hcf.continuous.continuousOn,
    IsLocallyLipschitzInState.of_contDiffOn isOpen_univ hcf.contDiffOn,
    fun _ ht₀ x₀ ↦ ⟨cubicRepulsionSol n _ x₀, isNonautGlobalSol_cubicRepulsionSol n ht₀ x₀⟩,
    ((contDiff_halfNormSq n).comp contDiff_snd).contDiffOn,
    (contDiff_halfNormSq n).continuous.continuousOn,
    isPositiveDefiniteOn_halfNormSq n univ, tendsto_halfNormSq_cobounded n, hW_cont,
    fun _ _ ↦ by simp, continuousOn_const, fun _ ↦ by norm_num,
    fun _ _ _ _ hx ↦ integrableOn_and_integral_max_cubicRepulsionOvershoot_Ici_le_half hx,
    fun _ _ _ _ _ _ hx ↦ integral_max_cubicRepulsionOvershoot_le_half hx,
    fun t _ x ↦ by rw [lyapunovDeriv_cubicRepulsionField]; exact sub_nonpos.mpr (le_max_left _ _),
    ?_⟩
  intro hstab
  obtain ⟨δ, hδ_pos, _, hstay⟩ := (isNonautUniformlyStable_iff.mp hstab).2.2 (1 / 2) (by norm_num)
  let r₀ : ℝ := min (δ / 2) (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ_pos) (by norm_num)
  have hr₀_le : r₀ ≤ 1 / 2 := min_le_right _ _
  have hr₀_lt_δ : r₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let x₀ : EuclideanSpace ℝ (Fin n) := r₀ • e₀
  have hx₀_norm : ‖x₀‖ = r₀ := by
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hr₀_pos.le]
  let t₁ : ℝ := Real.log (2 / r₀)
  have ht₁_nonneg : 0 ≤ t₁ := Real.log_nonneg ((le_div_iff₀ hr₀_pos).mpr (by linarith))
  have hsol := (isNonautGlobalSol_cubicRepulsionSol n le_rfl x₀).localSol ht₁_nonneg
  have hlt : ‖cubicRepulsionSol n 0 x₀ t₁‖ < 1 / 2 :=
    hstay 0 le_rfl t₁ ht₁_nonneg x₀ (mem_univ x₀) _ hsol (hx₀_norm.symm ▸ hr₀_lt_δ)
      t₁ (right_mem_Icc.mpr ht₁_nonneg)
  have hsq_lt : ‖cubicRepulsionSol n 0 x₀ t₁‖ ^ 2 < 1 / 4 := by
    nlinarith [norm_nonneg (cubicRepulsionSol n 0 x₀ t₁)]
  have hexp_t₁ : Real.exp (2 * (t₁ - 0)) = 4 / r₀ ^ 2 := by
    rw [sub_zero, show (2 : ℝ) * t₁ = t₁ + t₁ by ring, Real.exp_add]
    dsimp only [t₁]
    rw [Real.exp_log (div_pos zero_lt_two hr₀_pos)]; ring
  have hden_pos : 0 < 5 - r₀ ^ 2 := by nlinarith
  have hsq_val : ‖cubicRepulsionSol n 0 x₀ t₁‖ ^ 2 = 4 / (5 - r₀ ^ 2) := by
    rw [norm_sq_cubicRepulsionSol ht₁_nonneg x₀]
    unfold cubicRepulsionDenom
    rw [hx₀_norm, hexp_t₁]
    have hnum : r₀ ^ 2 * (4 / r₀ ^ 2) = 4 := by field_simp
    have hden : 1 + r₀ ^ 2 * (4 / r₀ ^ 2 - 1) = 5 - r₀ ^ 2 := by field_simp; ring
    rw [hnum, hden]
  rw [hsq_val, div_lt_iff₀ hden_pos] at hsq_lt
  nlinarith

/-- Nonautonomous linear system $f(t, x) = (3 e^{-t} - 1) x$ on `EuclideanSpace ℝ (Fin n)`
exhibiting genuine transient growth at $t = 0$ followed by uniform exponential decay. -/
noncomputable def transientGrowthField (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (3 * Real.exp (-t) - 1) • x

theorem transientGrowthField_def (n : ℕ) :
    transientGrowthField n =
      fun (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦ (3 * Real.exp (-t) - 1) • x := by rfl

@[simp, grind =]
theorem transientGrowthField_apply (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    transientGrowthField n t x = (3 * Real.exp (-t) - 1) • x := by rfl

/-- Integrable overshoot rate $W^*(t, x) = 3 e^{-t} \|x\|^2$ associated with
`transientGrowthField` and `halfNormSq`. -/
noncomputable def transientGrowthOvershoot (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  3 * Real.exp (-t) * ‖x‖ ^ 2

theorem transientGrowthOvershoot_def (n : ℕ) :
    transientGrowthOvershoot n =
      fun (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦ 3 * Real.exp (-t) * ‖x‖ ^ 2 := by rfl

@[simp, grind =]
theorem transientGrowthOvershoot_apply (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    transientGrowthOvershoot n t x = 3 * Real.exp (-t) * ‖x‖ ^ 2 := by rfl

/-- At $t = 0$, the orbital derivative of `halfNormSq n` along `transientGrowthField n` is
strictly positive at every nonzero state, so `halfNormSq n` is not a classical decreasing
Lyapunov function. -/
theorem lyapunovDeriv_transientGrowthField_zero_pos {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < lyapunovDeriv (fun _ ↦ halfNormSq n) (transientGrowthField n) 0 x := by
  rw [lyapunovDeriv_halfNormSq, transientGrowthField_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq, neg_zero, Real.exp_zero]
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  linarith

private noncomputable def transientGrowthPhase (t₀ t : ℝ) : ℝ :=
  3 * (Real.exp (-t₀) - Real.exp (-t)) - (t - t₀)

private lemma isNonautLocalSol_transientGrowthField (n : ℕ) {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₀ ≤ t₁) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsNonautLocalSol (transientGrowthField n) univ t₀ t₁ x₀
      (fun t ↦ Real.exp (transientGrowthPhase t₀ t) • x₀) := by
  have hderiv : ∀ t, HasDerivAt (fun s ↦ Real.exp (transientGrowthPhase t₀ s) • x₀)
      (transientGrowthField n t (Real.exp (transientGrowthPhase t₀ t) • x₀)) t := fun t ↦ by
    have h2 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [mul_comm] using (hasDerivAt_id t).neg.exp
    have h3 : HasDerivAt (transientGrowthPhase t₀) (3 * Real.exp (-t) - 1) t := by
      unfold transientGrowthPhase
      have ha := ((hasDerivAt_const t (Real.exp (-t₀))).sub h2).const_mul 3
      exact (ha.sub ((hasDerivAt_id t).sub_const t₀)).congr_deriv (by ring)
    exact (h3.exp.smul_const x₀).congr_deriv
      (by rw [transientGrowthField_apply, smul_smul, mul_comm])
  refine isNonautLocalSol_of_hasDerivAt ht₀ ht₁
    (by unfold transientGrowthPhase; simp)
    (fun _ _ ↦ mem_univ _) (fun t _ ↦ hderiv t) ?_
  have hcont : Continuous fun t ↦
      transientGrowthField n t (Real.exp (transientGrowthPhase t₀ t) • x₀) := by
    unfold transientGrowthPhase
    simp only [transientGrowthField_apply]
    fun_prop
  exact hcont.continuousOn.intervalIntegrable_of_Icc ht₁

private lemma contDiff_uncurry_transientGrowthField (n : ℕ) :
    ContDiff ℝ 1 (Function.uncurry (transientGrowthField n)) := by
  have heq : Function.uncurry (transientGrowthField n) =
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (3 * Real.exp (-p.1) - 1) • p.2 := by rfl
  rw [heq]
  exact ((contDiff_const.mul contDiff_fst.neg.exp).sub contDiff_const).smul contDiff_snd

/-- **Positive intended-domain witness**: `transientGrowthField n` is globally uniformly
asymptotically stable on `EuclideanSpace ℝ (Fin n)` by direct application of
`theorem2_globallyUniformlyAsymptoticallyStable`, despite `lyapunovDeriv > 0` near $t = 0$. -/
theorem isNonautGloballyUniformlyAsymptoticallyStable_transientGrowthField (n : ℕ) :
    IsNonautGloballyUniformlyAsymptoticallyStable (transientGrowthField n) := by
  have hcf := contDiff_uncurry_transientGrowthField n
  have hlip : IsLocallyLipschitzInState (transientGrowthField n) univ :=
    IsLocallyLipschitzInState.of_contDiffOn isOpen_univ hcf.contDiffOn
  have hpc : IsPiecewiseContinuousInTime (transientGrowthField n) univ :=
    IsPiecewiseContinuousInTime.of_continuousOn hcf.continuous.continuousOn
  have hV : ContDiffOn ℝ 1 (Function.uncurry fun (_ : ℝ) ↦ halfNormSq n) (Ici 0 ×ˢ univ) :=
    ((contDiff_halfNormSq n).comp contDiff_snd).contDiffOn
  have hW_cont : ContinuousOn (Function.uncurry (transientGrowthOvershoot n))
      (Ici 0 ×ˢ univ) := by
    have heq : Function.uncurry (transientGrowthOvershoot n) =
        fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ 3 * Real.exp (-p.1) * ‖p.2‖ ^ 2 := by rfl
    rw [heq]; fun_prop
  refine theorem2_globallyUniformlyAsymptoticallyStable
    (V := fun _ ↦ halfNormSq n) (Wstar := transientGrowthOvershoot n)
    (V₁ := halfNormSq n) (V₂ := halfNormSq n)
    (V₃ := fun x ↦ ‖x‖ ^ 2) (M := fun x₀ ↦ 3 * Real.exp 6 * ‖x₀‖ ^ 2)
    (fun _ _ ↦ by simp) hpc hlip hV
    (contDiff_halfNormSq n).continuous.continuousOn (isPositiveDefiniteOn_halfNormSq n univ)
    (tendsto_halfNormSq_cobounded n)
    (contDiff_halfNormSq n).continuous.continuousOn (isPositiveDefiniteOn_halfNormSq n univ)
    (continuous_norm.pow 2).continuousOn
    (by
      rw [isPositiveDefiniteOn_iff]
      exact ⟨by simp, fun x _ hne ↦ sq_pos_of_pos (norm_pos_iff.mpr hne)⟩)
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) hW_cont (by fun_prop) (by simp) ?_ ?_
  · intro t₀ ht₀ t₁ ht₁ x₀ x hx
    have heq : EqOn x (fun t ↦ Real.exp (transientGrowthPhase t₀ t) • x₀) (Icc t₀ t₁) :=
      hx.eqOn (isNonautLocalSol_transientGrowthField n ht₀ ht₁ x₀) hlip
    have hint_lhs := intervalIntegrable_max_overshoot hW_cont hx
    have hint_rhs : IntervalIntegrable
        (fun τ ↦ 3 * Real.exp (-τ) * (Real.exp 6 * ‖x₀‖ ^ 2)) volume t₀ t₁ :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc ht₁
    have hmono : ∫ τ in t₀..t₁, max (transientGrowthOvershoot n τ (x τ)) 0 ≤
        ∫ τ in t₀..t₁, 3 * Real.exp (-τ) * (Real.exp 6 * ‖x₀‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on ht₁ hint_lhs hint_rhs fun τ hτ ↦ ?_
      have hphase : 2 * transientGrowthPhase t₀ τ ≤ 6 := by
        unfold transientGrowthPhase
        linarith [Real.exp_le_one_iff.mpr (show -t₀ ≤ 0 by linarith), Real.exp_nonneg (-τ), hτ.1]
      have hnorm_sq : ‖x τ‖ ^ 2 ≤ Real.exp 6 * ‖x₀‖ ^ 2 := by
        rw [heq hτ, norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_nonneg _),
          ← Real.exp_nat_mul, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hphase) (sq_nonneg _)
      have hW_nonneg : 0 ≤ transientGrowthOvershoot n τ (x τ) := by
        rw [transientGrowthOvershoot_apply]; positivity
      rw [max_eq_left hW_nonneg, transientGrowthOvershoot_apply]
      exact mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
    have hantideriv : ∀ τ, HasDerivAt (fun s ↦ -3 * Real.exp 6 * ‖x₀‖ ^ 2 * Real.exp (-s))
        (3 * Real.exp (-τ) * (Real.exp 6 * ‖x₀‖ ^ 2)) τ := fun τ ↦ by
      have h1 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-τ)) τ := by
        simpa [mul_comm] using (hasDerivAt_id τ).neg.exp
      exact (h1.const_mul (-3 * Real.exp 6 * ‖x₀‖ ^ 2)).congr_deriv (by ring)
    have hval : ∫ τ in t₀..t₁, 3 * Real.exp (-τ) * (Real.exp 6 * ‖x₀‖ ^ 2) =
        3 * Real.exp 6 * ‖x₀‖ ^ 2 * (Real.exp (-t₀) - Real.exp (-t₁)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁
        (Continuous.continuousOn (by fun_prop)) (fun τ _ ↦ hantideriv τ) hint_rhs]
      ring
    rw [hval] at hmono
    have hdiff_le : Real.exp (-t₀) - Real.exp (-t₁) ≤ 1 := by
      linarith [Real.exp_le_one_iff.mpr (show -t₀ ≤ 0 by linarith), Real.exp_nonneg (-t₁)]
    exact hmono.trans (mul_le_of_le_one_right (by positivity) hdiff_le)
  · intro t _ x
    have hW_nonneg : 0 ≤ transientGrowthOvershoot n t x := by
      rw [transientGrowthOvershoot_apply]; positivity
    rw [lyapunovDeriv_halfNormSq, transientGrowthField_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, max_eq_left hW_nonneg, transientGrowthOvershoot_apply]
    ring_nf
    exact le_rfl

/-- Uniform stability of `transientGrowthField n` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isNonautUniformlyStable_transientGrowthField (n : ℕ) :
    IsNonautUniformlyStable (transientGrowthField n) univ :=
  (isNonautGloballyUniformlyAsymptoticallyStable_iff.mp
    (isNonautGloballyUniformlyAsymptoticallyStable_transientGrowthField n)).1

end CounterexampleAndWitness

end Papers.arxiv_2507_04718
