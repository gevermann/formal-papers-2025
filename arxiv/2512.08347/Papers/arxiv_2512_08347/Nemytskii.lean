module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biagio Ricceri, "A constrained
   approximation theorem for integral functionals on $L^p$", arXiv:2512.08347,
   https://arxiv.org/abs/2512.08347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.VectorMeasure.Lyapunov
public import Papers.arxiv_2512_08347.Defs

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Nemytskii Continuity and Absence of Global Extrema on $L^p(T, E)$

This module establishes the first two analytic ingredients for Theorem 1 of Biagio Ricceri's
*A constrained approximation theorem for integral functionals on $L^p$* (`arXiv:2512.08347`):

1. **Nemytskii $L^p$-integrability and norm continuity**
   (`Papers.«arxiv-2512.08347».caratheodory_mem_caratheodoryIntegrableClass_of_bound`,
   `Papers.«arxiv-2512.08347».continuous_integralFunctional_of_bound`,
   `Papers.«arxiv-2512.08347».tendsto_integralFunctional_of_pointwise`):
   any Carathéodory integrand $g : T \times E \to \mathbb{R}$ dominated by
   $M(t) + c\lVert x \rVert^p$ with $M \in L^1(T)$ and $c \ge 0$ lies in
   $\mathcal{A}(T \times E)$ and induces a norm-continuous integral functional $J_g$ on
   $L^p(T, E)$, and pointwise convergence $f_n \to f$ under a uniform bound implies
   $J_{f_n}(u) \to J_f(u)$ for every $u \in L^p(T, E)$.
2. **Absence of global extrema on $L^p(T, E)$**
   (`Papers.«arxiv-2512.08347».hasNoGlobalExtrema_integralFunctional`):
   using a countable dense sequence in the separable Banach space $E$ together with
   $\sigma$-finite exhaustion, every $v \in L^p(T, E)$ admits strict lower and upper
   perturbations on a positive finite-measure subset of $D_f$.

## Source correspondence

- `approx.tex` (lines 67–102):
  - Nemytskii continuity and pointwise convergence:
    `Papers.«arxiv-2512.08347».continuous_integralFunctional_of_bound`,
    `Papers.«arxiv-2512.08347».tendsto_integralFunctional_of_pointwise`
  - Absence of global extrema of $J_f$:
    `Papers.«arxiv-2512.08347».hasNoGlobalExtrema_integralFunctional`
-/

@[expose] public section

namespace Papers.arxiv_2512_08347

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Nemytskii $L^p$-Integrability, Continuity, and Pointwise Convergence -/

section NemytskiiContinuity

private lemma one_le_real_of_fact {p : ℝ} [hp : Fact (1 ≤ ENNReal.ofReal p)] : 1 ≤ p := by
  by_contra hlt
  have hlt1 : p < 1 := lt_of_not_ge hlt
  have hlt_enn : ENNReal.ofReal p < 1 := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt1
  exact hlt_enn.not_ge hp.out

private lemma ennreal_ofReal_ne_zero {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    ENNReal.ofReal p ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le one_le_real_of_fact)).ne'

private lemma toReal_ennreal_ofReal {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    (ENNReal.ofReal p).toReal = p :=
  ENNReal.toReal_ofReal (zero_le_one.trans one_le_real_of_fact)

private lemma integrable_norm_rpow_of_lp {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (u : Lp E (ENNReal.ofReal p) μ) :
    Integrable (fun t ↦ ‖u t‖ ^ p) μ := by
  have h1 := (Lp.memLp u).norm_rpow ennreal_ofReal_ne_zero ENNReal.ofReal_ne_top
  rw [toReal_ennreal_ofReal, memLp_one_iff_integrable] at h1
  exact h1

private lemma integral_norm_rpow_eq_norm_rpow {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (u : Lp E (ENNReal.ofReal p) μ) :
    ∫ t, ‖u t‖ ^ p ∂μ = ‖u‖ ^ p := by
  have hp1 : 1 ≤ p := one_le_real_of_fact
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hnorm : ‖u‖ = (∫ t, ‖u t‖ ^ p ∂μ) ^ (1 / p) := by
    rw [Lp.norm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal ennreal_ofReal_ne_zero ENNReal.ofReal_ne_top
        (Lp.aestronglyMeasurable u),
      toReal_ennreal_ofReal, ← ENNReal.toReal_rpow, ← integral_toReal]
    · simp [← ENNReal.toReal_rpow, one_div]
    · simp_rw [← ofReal_norm]
      borelize E
      fun_prop
    · exact .of_forall fun t ↦ ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp)
  have hint_nn : 0 ≤ ∫ t, ‖u t‖ ^ p ∂μ :=
    integral_nonneg fun t ↦ Real.rpow_nonneg (norm_nonneg (u t)) p
  rw [hnorm, ← Real.rpow_mul hint_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]

private lemma integral_le_of_fatou_nonneg {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {h_seq : ℕ → T → ℝ} {h_lim : T → ℝ}
    (hint : ∀ n, Integrable (h_seq n) μ) (hint_lim : Integrable h_lim μ)
    (hnn : ∀ n, 0 ≤ᵐ[μ] h_seq n)
    (hae : ∀ᵐ t ∂μ, Tendsto (fun n ↦ h_seq n t) atTop (𝓝 (h_lim t)))
    {C : ℝ} (hC : ∀ n, ∫ t, h_seq n t ∂μ ≤ C) :
    ∫ t, h_lim t ∂μ ≤ C := by
  have h_enn_lim : ENNReal.ofReal (∫ t, h_lim t ∂μ) = ∫⁻ t, ENNReal.ofReal (h_lim t) ∂μ := by
    have hnn_lim : 0 ≤ᵐ[μ] h_lim := by
      filter_upwards [hae, ae_all_iff.mpr hnn] with t ht hn
      exact ge_of_tendsto ht (Eventually.of_forall fun n ↦ hn n)
    exact ofReal_integral_eq_lintegral_ofReal hint_lim hnn_lim
  have h_enn_seq : ∀ n, ENNReal.ofReal (∫ t, h_seq n t ∂μ) =
      ∫⁻ t, ENNReal.ofReal (h_seq n t) ∂μ :=
    fun n ↦ ofReal_integral_eq_lintegral_ofReal (hint n) (hnn n)
  have h_fatou : ∫⁻ t, ENNReal.ofReal (h_lim t) ∂μ ≤
      liminf (fun n ↦ ∫⁻ t, ENNReal.ofReal (h_seq n t) ∂μ) atTop := by
    have hliminf : (fun t ↦ ENNReal.ofReal (h_lim t)) =ᵐ[μ]
        fun t ↦ liminf (fun n ↦ ENNReal.ofReal (h_seq n t)) atTop := by
      filter_upwards [hae] with t ht
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht).liminf_eq.symm
    rw [lintegral_congr_ae hliminf]
    exact lintegral_liminf_le' fun n ↦ (hint n).aemeasurable.ennreal_ofReal
  have h_le_enn : ENNReal.ofReal (∫ t, h_lim t ∂μ) ≤ ENNReal.ofReal C := by
    rw [h_enn_lim]
    refine h_fatou.trans ?_
    simp_rw [← h_enn_seq]
    exact liminf_le_of_frequently_le (Frequently.of_forall fun n ↦ ENNReal.ofReal_le_ofReal (hC n))
  by_cases hC0 : 0 ≤ C
  · exact (ENNReal.ofReal_le_ofReal_iff hC0).mp h_le_enn
  · have h0 : (0 : ℝ) ≤ ∫ t, h_seq 0 t ∂μ := integral_nonneg_of_ae (hnn 0)
    linarith [hC 0]

private lemma tendsto_integral_of_generalized_dct {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {h_seq : ℕ → T → ℝ} {h_lim : T → ℝ} {G_seq : ℕ → T → ℝ} {G_lim : T → ℝ}
    (hh_int : ∀ n, Integrable (h_seq n) μ) (hh_lim_int : Integrable h_lim μ)
    (hG_int : ∀ n, Integrable (G_seq n) μ) (hG_lim_int : Integrable G_lim μ)
    (h_dom : ∀ n, ∀ᵐ t ∂μ, |h_seq n t| ≤ G_seq n t)
    (hh_ae : ∀ᵐ t ∂μ, Tendsto (fun n ↦ h_seq n t) atTop (𝓝 (h_lim t)))
    (hG_ae : ∀ᵐ t ∂μ, Tendsto (fun n ↦ G_seq n t) atTop (𝓝 (G_lim t)))
    (hG_tend : Tendsto (fun n ↦ ∫ t, G_seq n t ∂μ) atTop (𝓝 (∫ t, G_lim t ∂μ))) :
    Tendsto (fun n ↦ ∫ t, h_seq n t ∂μ) atTop (𝓝 (∫ t, h_lim t ∂μ)) := by
  by_contra hnot
  rw [not_tendsto_iff_exists_frequently_notMem] at hnot
  obtain ⟨s, hs_nhds, hfreq⟩ := hnot
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hs_nhds
  obtain ⟨φ, hφ_mono, hφ_nmem⟩ := extraction_of_frequently_atTop hfreq
  have hφ_far : ∀ m, ¬ (∫ t, h_seq (φ m) t ∂μ ∈ Metric.ball (∫ t, h_lim t ∂μ) ε) :=
    fun m hm ↦ hφ_nmem m (hball hm)
  have h_split : (∀ m, ∫ t, h_lim t ∂μ + ε ≤ ∫ t, h_seq (φ m) t ∂μ) ∨
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ((∀ m, ∫ t, h_lim t ∂μ + ε ≤ ∫ t, h_seq (φ (ψ m)) t ∂μ) ∨
         (∀ m, ∫ t, h_seq (φ (ψ m)) t ∂μ ≤ ∫ t, h_lim t ∂μ - ε)) := by
    by_cases h_hi : ∃ᶠ m in atTop, ∫ t, h_lim t ∂μ + ε ≤ ∫ t, h_seq (φ m) t ∂μ
    · obtain ⟨ψ, hψ, hψ_hi⟩ := extraction_of_frequently_atTop h_hi
      exact Or.inr ⟨ψ, hψ, Or.inl hψ_hi⟩
    · rw [Filter.not_frequently] at h_hi
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp h_hi
      refine Or.inr ⟨fun m ↦ m + M₀, strictMono_id.add_const M₀, Or.inr fun m ↦ ?_⟩
      have hm_far := hφ_far (m + M₀)
      rw [Metric.mem_ball, Real.dist_eq, not_lt] at hm_far
      have hm_not : ¬ (∫ t, h_lim t ∂μ + ε ≤ ∫ t, h_seq (φ (m + M₀)) t ∂μ) :=
        hM₀ (m + M₀) (Nat.le_add_left M₀ m)
      rcases abs_cases (∫ t, h_seq (φ (m + M₀)) t ∂μ - ∫ t, h_lim t ∂μ) with
        ⟨_, hpos⟩ | ⟨_, hneg⟩
      · exact False.elim (hm_not (by linarith))
      · linarith
  obtain ⟨ψ, hψ_mono, hψ_case⟩ : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((∀ m, ∫ t, h_lim t ∂μ + ε ≤ ∫ t, h_seq (ψ m) t ∂μ) ∨
       (∀ m, ∫ t, h_seq (ψ m) t ∂μ ≤ ∫ t, h_lim t ∂μ - ε)) := by
    rcases h_split with h1 | ⟨ψ, hψ_mono, hcase⟩
    · exact ⟨φ, hφ_mono, Or.inl h1⟩
    · exact ⟨φ ∘ ψ, hφ_mono.comp hψ_mono, hcase⟩
  have hG_sub : Tendsto (fun m ↦ ∫ t, G_seq (ψ m) t ∂μ) atTop (𝓝 (∫ t, G_lim t ∂μ)) :=
    hG_tend.comp (StrictMono.tendsto_atTop hψ_mono)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    (hG_sub.eventually (Metric.ball_mem_nhds _ (half_pos hε_pos)))
  rcases hψ_case with h_ge | h_le
  · let u_seq : ℕ → T → ℝ := fun m t ↦ G_seq (ψ (m + M₁)) t - h_seq (ψ (m + M₁)) t
    let u_lim : T → ℝ := fun t ↦ G_lim t - h_lim t
    have hu_le : ∫ t, u_lim t ∂μ ≤ ∫ t, u_lim t ∂μ - ε / 2 := by
      refine integral_le_of_fatou_nonneg (h_seq := u_seq) (h_lim := u_lim)
        (fun m ↦ (hG_int (ψ (m + M₁))).sub (hh_int (ψ (m + M₁))))
        (hG_lim_int.sub hh_lim_int)
        (fun m ↦ (h_dom (ψ (m + M₁))).mono fun t ht ↦ sub_nonneg.mpr ((le_abs_self _).trans ht))
        ?_ (fun m ↦ ?_)
      · filter_upwards [hG_ae, hh_ae] with t hGt hht
        exact (hGt.sub hht).comp
          ((StrictMono.tendsto_atTop hψ_mono).comp (tendsto_add_atTop_nat M₁))
      · rw [integral_sub (hG_int _) (hh_int _), integral_sub hG_lim_int hh_lim_int]
        have hG_close : ∫ t, G_seq (ψ (m + M₁)) t ∂μ < ∫ t, G_lim t ∂μ + ε / 2 := by
          have hb := hM₁ (m + M₁) (Nat.le_add_left M₁ m)
          rw [Real.dist_eq] at hb
          linarith [(abs_lt.mp hb).2]
        have hh_lb := h_ge (m + M₁)
        linarith
    linarith
  · let u_seq : ℕ → T → ℝ := fun m t ↦ G_seq (ψ (m + M₁)) t + h_seq (ψ (m + M₁)) t
    let u_lim : T → ℝ := fun t ↦ G_lim t + h_lim t
    have hu_le : ∫ t, u_lim t ∂μ ≤ ∫ t, u_lim t ∂μ - ε / 2 := by
      refine integral_le_of_fatou_nonneg (h_seq := u_seq) (h_lim := u_lim)
        (fun m ↦ (hG_int (ψ (m + M₁))).add (hh_int (ψ (m + M₁))))
        (hG_lim_int.add hh_lim_int)
        (fun m ↦ by
          filter_upwards [h_dom (ψ (m + M₁))] with t ht
          have := (abs_le.mp ht).1
          rw [Pi.zero_apply]
          dsimp only [u_seq]
          linarith)
        ?_ (fun m ↦ ?_)
      · filter_upwards [hG_ae, hh_ae] with t hGt hht
        exact (hGt.add hht).comp
          ((StrictMono.tendsto_atTop hψ_mono).comp (tendsto_add_atTop_nat M₁))
      · rw [integral_add (hG_int _) (hh_int _), integral_add hG_lim_int hh_lim_int]
        have hG_close : ∫ t, G_seq (ψ (m + M₁)) t ∂μ < ∫ t, G_lim t ∂μ + ε / 2 := by
          have hb := hM₁ (m + M₁) (Nat.le_add_left M₁ m)
          rw [Real.dist_eq] at hb
          linarith [(abs_lt.mp hb).2]
        have hh_ub := h_le (m + M₁)
        linarith
    linarith

/-- Any Carathéodory integrand $g : T \times E \to \mathbb{R}$ satisfying
$|g(t, x)| \le M(t) + c\lVert x \rVert^p$ for $\mu$-a.e. $t \in T$ and all $x \in E$
with $M \in L^1(T)$ belongs to `caratheodoryIntegrableClass μ p E`. -/
theorem caratheodory_mem_caratheodoryIntegrableClass_of_bound {T E : Type*} [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup E] {p : ℝ} (hp : 1 ≤ p)
    {g : T → E → ℝ} (hg : IsCaratheodoryIntegrand g) {M : T → ℝ} (hM : Integrable M μ)
    {c : ℝ} (hbound : ∀ᵐ t ∂μ, ∀ x : E, |g t x| ≤ M t + c * ‖x‖ ^ p) :
    g ∈ caratheodoryIntegrableClass μ p E := by
  have _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
  refine ⟨hg, fun u ↦ ?_⟩
  have hdom : Integrable (fun t ↦ M t + c * ‖u t‖ ^ p) μ :=
    hM.add ((integrable_norm_rpow_of_lp u).const_mul c)
  refine hg.integrable_comp_of_bound (Lp.aestronglyMeasurable u) hdom ?_
  filter_upwards [hbound] with t ht
  exact ht (u t)

/-- If $g : T \times E \to \mathbb{R}$ is a Carathéodory integrand satisfying
$|g(t, x)| \le M(t) + c\lVert x \rVert^p$ for $\mu$-a.e. $t \in T$ and all $x \in E$
with $M \in L^1(T)$, then $J_g$ is continuous on $L^p(T, E)$. -/
theorem continuous_integralFunctional_of_bound {T E : Type*} [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup E] {p : ℝ} (hp : 1 ≤ p)
    {g : T → E → ℝ} (hg : IsCaratheodoryIntegrand g)
    {M : T → ℝ} (hM : Integrable M μ) {c : ℝ}
    (hbound : ∀ᵐ t ∂μ, ∀ x : E, |g t x| ≤ M t + c * ‖x‖ ^ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
    Continuous (integralFunctional μ p g) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
  rw [continuous_iff_seqContinuous]
  intro u_seq u hu_lim
  refine tendsto_of_subseq_tendsto fun φ hφ_mono ↦ ?_
  have hu_sub : Tendsto (u_seq ∘ φ) atTop (𝓝 u) := hu_lim.comp hφ_mono
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hu_sub).exists_seq_tendsto_ae
  refine ⟨ψ, ?_⟩
  let v : ℕ → Lp E (ENNReal.ofReal p) μ := fun m ↦ u_seq (φ (ψ m))
  have hv_lim : Tendsto v atTop (𝓝 u) := hu_sub.comp (StrictMono.tendsto_atTop hψ_mono)
  have hg_mem := caratheodory_mem_caratheodoryIntegrableClass_of_bound hp hg hM hbound
  refine tendsto_integral_of_generalized_dct
    (fun m ↦ hg_mem.2 (v m)) (hg_mem.2 u)
    (fun m ↦ hM.add ((integrable_norm_rpow_of_lp (v m)).const_mul c))
    (hM.add ((integrable_norm_rpow_of_lp u).const_mul c))
    (fun m ↦ hbound.mono fun t ht ↦ ht (v m t))
    ?_ ?_ ?_
  · filter_upwards [hψ_ae] with t ht
    exact (hg.continuous_snd t).continuousAt.tendsto.comp ht
  · filter_upwards [hψ_ae] with t ht
    have hrpow : Continuous (fun r : ℝ ↦ r ^ p) :=
      Real.continuous_rpow_const (zero_le_one.trans hp)
    exact tendsto_const_nhds.add
      ((hrpow.continuousAt.tendsto.comp (continuous_norm.continuousAt.tendsto.comp ht)).const_mul c)
  · simp only [Pi.add_apply]
    have h_int_eq : ∀ w : Lp E (ENNReal.ofReal p) μ,
        ∫ t, (M t + c * ‖w t‖ ^ p) ∂μ = ∫ t, M t ∂μ + c * ‖w‖ ^ p := fun w ↦ by
      rw [integral_add hM ((integrable_norm_rpow_of_lp w).const_mul c), integral_const_mul,
        integral_norm_rpow_eq_norm_rpow w]
    have h_seq_eq : (fun m ↦ ∫ t, (M t + c * ‖v m t‖ ^ p) ∂μ) =
        fun m ↦ ∫ t, M t ∂μ + c * ‖v m‖ ^ p := funext fun m ↦ h_int_eq (v m)
    rw [h_seq_eq, h_int_eq u]
    have hrpow : Continuous (fun r : ℝ ↦ r ^ p) :=
      Real.continuous_rpow_const (zero_le_one.trans hp)
    exact tendsto_const_nhds.add
      ((hrpow.continuousAt.tendsto.comp
        (continuous_norm.continuousAt.tendsto.comp hv_lim)).const_mul c)

/-- Pointwise convergence $f_n(t, x) \to f(t, x)$ under a uniform domination
$|f_n(t, x)| \le M(t) + c\lVert x \rVert^p$ implies $J_{f_n}(u) \to J_f(u)$ for every
$u \in L^p(T, E)$. -/
theorem tendsto_integralFunctional_of_pointwise {T E : Type*} [MeasurableSpace T]
    {μ : Measure T} [NormedAddCommGroup E] {p : ℝ} (hp : 1 ≤ p)
    {f_seq : ℕ → T → E → ℝ} (hf_seq : ∀ n, IsCaratheodoryIntegrand (f_seq n))
    {f : T → E → ℝ}
    {M : T → ℝ} (hM : Integrable M μ) {c : ℝ}
    (hbound : ∀ n, ∀ᵐ t ∂μ, ∀ x : E, |f_seq n t x| ≤ M t + c * ‖x‖ ^ p)
    (hlim : ∀ t : T, ∀ x : E, Tendsto (fun n ↦ f_seq n t x) atTop (𝓝 (f t x)))
    (u : Lp E (ENNReal.ofReal p) μ) :
    Tendsto (fun n ↦ integralFunctional μ p (f_seq n) u) atTop
      (𝓝 (integralFunctional μ p f u)) := by
  have _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
  let bound : T → ℝ := fun t ↦ M t + c * ‖u t‖ ^ p
  have h_bound_int : Integrable bound μ :=
    hM.add ((integrable_norm_rpow_of_lp u).const_mul c)
  refine tendsto_integral_of_dominated_convergence bound
    (fun n ↦ (hf_seq n).aestronglyMeasurable_comp_of_forall (Lp.aestronglyMeasurable u))
    h_bound_int (fun n ↦ ?_) ?_
  · filter_upwards [hbound n] with t ht
    simpa only [Real.norm_eq_abs] using ht (u t)
  · exact Eventually.of_forall fun t ↦ hlim t (u t)

end NemytskiiContinuity

/-! ### 2. Absence of Global Extrema of $J_f$ on $L^p(T, E)$ -/

section NoGlobalExtrema

private noncomputable def lpPiece {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] {p : ℝ} (B : Set T) (hB : MeasurableSet B)
    (z : Lp E (ENNReal.ofReal p) μ) : Lp E (ENNReal.ofReal p) μ :=
  ((Lp.memLp z).indicator hB.nullMeasurableSet).toLp (B.indicator z)

private lemma lpPiece_coeFn {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] {p : ℝ} (B : Set T) (hB : MeasurableSet B)
    (z : Lp E (ENNReal.ofReal p) μ) :
    (lpPiece B hB z : T → E) =ᵐ[μ] B.indicator z :=
  MemLp.coeFn_toLp _

private lemma measurable_caratheodory_comp_stronglyMeasurable {T E : Type*} [MeasurableSpace T]
    [NormedAddCommGroup E] {f : T → E → ℝ} (hf : IsCaratheodoryIntegrand f) {v₀ : T → E}
    (hv₀ : StronglyMeasurable v₀) :
    Measurable (fun t ↦ f t (v₀ t)) := by
  refine measurable_of_tendsto_metrizable (f := fun m t ↦ f t (hv₀.approx m t))
    (fun m ↦ ?_) (tendsto_pi_nhds.mpr fun t ↦
      (hf.continuous_snd t).continuousAt.tendsto.comp (hv₀.tendsto_approx t))
  have h_eq : (fun t ↦ f t (hv₀.approx m t)) =
      fun t ↦ ∑ x ∈ (hv₀.approx m).range,
        ((hv₀.approx m) ⁻¹' {x}).indicator (fun s ↦ f s x) t := by
    ext t
    rw [Finset.sum_eq_single (hv₀.approx m t)]
    · simp
    · intro x _ hne
      simp [hne.symm]
    · intro hnot
      exact False.elim (hnot ((hv₀.approx m).mem_range_self t))
  rw [h_eq]
  exact Finset.measurable_sum _ fun x _ ↦
    (hf.measurable_fst x).indicator ((hv₀.approx m).measurableSet_fiber x)

private lemma measurable_bounded_natFind {T : Type*} [MeasurableSpace T]
    (B : ℕ → Set T) (hB : ∀ k, MeasurableSet (B k)) (n₀ : ℕ) :
    Measurable (fun t ↦ by
      classical
      exact if h : ∃ k ≤ n₀, t ∈ B k then Nat.find h else 0) := by
  classical
  refine measurable_to_countable' fun j ↦ ?_
  let k_fn : T → ℕ := fun t ↦ if h : ∃ k ≤ n₀, t ∈ B k then Nat.find h else 0
  change MeasurableSet (k_fn ⁻¹' {j})
  by_cases hj0 : j = 0
  · subst hj0
    have heq : k_fn ⁻¹' {0} = {t | ¬ ∃ k ≤ n₀, t ∈ B k} ∪ B 0 := by
      ext t
      simp only [k_fn, mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq]
      split_ifs with h
      · refine ⟨fun h0 ↦ Or.inr ?_, fun h0 ↦ ?_⟩
        · have hsp := (Nat.find_spec h).2
          rwa [h0] at hsp
        · rcases h0 with hno | hb0
          · exact False.elim (hno h)
          · rw [Nat.find_eq_zero]
            exact ⟨Nat.zero_le n₀, hb0⟩
      · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ rfl⟩
    rw [heq]
    have hnot_meas : MeasurableSet {t | ¬ ∃ k ≤ n₀, t ∈ B k} := by
      have hcomp : {t | ¬ ∃ k ≤ n₀, t ∈ B k} = (⋃ k ≤ n₀, B k)ᶜ := by
        ext t
        simp
      rw [hcomp]
      exact (MeasurableSet.biUnion (to_countable _) fun k _ ↦ hB k).compl
    exact hnot_meas.union (hB 0)
  · have heq : k_fn ⁻¹' {j} = if hjn : j ≤ n₀ then B j ∩ ⋂ i < j, (B i)ᶜ else ∅ := by
      ext t
      split_ifs with hjn
      · simp only [k_fn, mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff]
        split_ifs with hex
        · constructor
          · intro hfind
            have hsp := (Nat.find_spec hex).2
            rw [hfind] at hsp
            refine ⟨hsp, fun i hij hiB ↦ ?_⟩
            rw [← hfind] at hij
            exact Nat.find_min hex hij ⟨hij.le.trans (hfind ▸ hjn), hiB⟩
          · rintro ⟨hjB, hmin⟩
            have hle : Nat.find hex ≤ j := Nat.find_le ⟨hjn, hjB⟩
            rcases lt_or_eq_of_le hle with hlt | heq'
            · exact False.elim (hmin _ hlt (Nat.find_spec hex).2)
            · exact heq'
        · exact ⟨fun h0 ↦ False.elim (hj0 h0.symm), fun ⟨hjB, _⟩ ↦
            False.elim (hex ⟨j, hjn, hjB⟩)⟩
      · simp only [k_fn, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        split_ifs with hex
        · intro hfind
          have hle := (Nat.find_spec hex).1
          rw [hfind] at hle
          exact hjn hle
        · exact fun h0 ↦ hj0 h0.symm
    rw [heq]
    split_ifs
    · exact (hB j).inter
        (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ (hB i).compl)
    · exact MeasurableSet.empty

private lemma exists_memLp_perturbation_lt_and_gt {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [SigmaFinite μ] [NormedAddCommGroup E] [TopologicalSpace.SeparableSpace E]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {f : T → E → ℝ} (hf : IsCaratheodoryIntegrand f)
    {M : T → ℝ} (hM : Integrable M μ)
    (hbound : ∀ᵐ t ∂μ, ∀ x : E, |f t x| ≤ M t)
    (hD : 0 < μ (noGlobalExtremaSet f))
    (v : Lp E (ENNReal.ofReal p) μ) :
    (∃ w₁ : Lp E (ENNReal.ofReal p) μ,
      integralFunctional μ p f w₁ < integralFunctional μ p f v) ∧
    (∃ w₂ : Lp E (ENNReal.ofReal p) μ,
      integralFunctional μ p f v < integralFunctional μ p f w₂) := by
  classical
  have hf_mem : f ∈ caratheodoryIntegrableClass μ p E :=
    caratheodory_mem_caratheodoryIntegrableClass_of_bound (c := 0) one_le_real_of_fact hf hM
      (hbound.mono fun t ht x ↦ (ht x).trans (by simp))
  let v₀ : T → E := (Lp.aestronglyMeasurable v).mk v
  have hv₀_meas : StronglyMeasurable v₀ := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk
  have hv₀_ae : v₀ =ᵐ[μ] v := (Lp.aestronglyMeasurable v).ae_eq_mk.symm
  have hfv₀_meas : Measurable (fun t ↦ f t (v₀ t)) :=
    measurable_caratheodory_comp_stronglyMeasurable hf hv₀_meas
  let d : ℕ → E := TopologicalSpace.denseSeq E
  have hd_dense : DenseRange d := TopologicalSpace.denseRange_denseSeq E
  let B : ℕ → Set T := fun k ↦ {t : T | f t (d k) < f t (v₀ t)}
  let C : ℕ → Set T := fun k ↦ {t : T | f t (v₀ t) < f t (d k)}
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
    measurableSet_lt (hf.measurable_fst (d k)) hfv₀_meas
  have hC_meas : ∀ k, MeasurableSet (C k) := fun k ↦
    measurableSet_lt hfv₀_meas (hf.measurable_fst (d k))
  let D₀ : Set T := (⋃ k : ℕ, B k) ∩ (⋃ k : ℕ, C k)
  have hD₀_meas : MeasurableSet D₀ :=
    (MeasurableSet.iUnion hB_meas).inter (MeasurableSet.iUnion hC_meas)
  have hD₀_pos : 0 < μ D₀ := by
    let N_ae : Set T := {t : T | v₀ t ≠ v t}
    have hN_null : μ N_ae = 0 := ae_iff.mp hv₀_ae
    have h_sub : noGlobalExtremaSet f ⊆ D₀ ∪ N_ae := by
      intro t htD
      by_cases htN : t ∈ N_ae
      · exact Or.inr htN
      · refine Or.inl ⟨?_, ?_⟩
        · obtain ⟨⟨x₀, hx₀⟩, _⟩ :=
            (hasNoGlobalExtrema_iff_forall_exists_lt_and_gt (f t)).mp htD (v₀ t)
          have hopen : IsOpen {x : E | f t x < f t (v₀ t)} :=
            (isOpen_gt' (f t (v₀ t))).preimage (hf.continuous_snd t)
          obtain ⟨k, hk⟩ := hd_dense.exists_mem_open hopen ⟨x₀, hx₀⟩
          exact mem_iUnion.mpr ⟨k, hk⟩
        · obtain ⟨_, ⟨x₁, hx₁⟩⟩ :=
            (hasNoGlobalExtrema_iff_forall_exists_lt_and_gt (f t)).mp htD (v₀ t)
          have hopen : IsOpen {x : E | f t (v₀ t) < f t x} :=
            (isOpen_lt' (f t (v₀ t))).preimage (hf.continuous_snd t)
          obtain ⟨k, hk⟩ := hd_dense.exists_mem_open hopen ⟨x₁, hx₁⟩
          exact mem_iUnion.mpr ⟨k, hk⟩
    have hle : μ (noGlobalExtremaSet f) ≤ μ D₀ := by
      calc μ (noGlobalExtremaSet f) ≤ μ (D₀ ∪ N_ae) := measure_mono h_sub
        _ ≤ μ D₀ + μ N_ae := measure_union_le D₀ N_ae
        _ = μ D₀ := by rw [hN_null, add_zero]
    exact hD.trans_le hle
  let T_seq : ℕ → Set T := MeasureTheory.spanningSets μ
  let B_le : ℕ → Set T := fun n ↦ ⋃ k ≤ n, B k
  let C_le : ℕ → Set T := fun n ↦ ⋃ k ≤ n, C k
  let A_pair : ℕ × ℕ → Set T := fun ⟨m, n⟩ ↦ D₀ ∩ T_seq m ∩ B_le n ∩ C_le n
  have hD₀_union : D₀ = ⋃ p : ℕ × ℕ, A_pair p := by
    ext t
    simp only [A_pair, B_le, C_le, D₀, mem_iUnion, mem_inter_iff, Prod.exists]
    constructor
    · rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
      have htU : t ∈ ⋃ m, T_seq m := by rw [iUnion_spanningSets μ]; trivial
      obtain ⟨m, hm⟩ := mem_iUnion.mp htU
      exact ⟨m, max k₁ k₂, ⟨⟨⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩, hm⟩, ⟨k₁, le_max_left k₁ k₂, hk₁⟩⟩,
        ⟨k₂, le_max_right k₁ k₂, hk₂⟩⟩
    · rintro ⟨m, n, ⟨⟨htD₀, _⟩, _⟩, _⟩
      exact htD₀
  have hex_pair : ∃ p : ℕ × ℕ, 0 < μ (A_pair p) := by
    by_contra hno
    push Not at hno
    have h0 : μ D₀ = 0 := by
      rw [hD₀_union]
      exact measure_iUnion_null fun p ↦ nonpos_iff_eq_zero.mp (hno p)
    exact hD₀_pos.ne' h0
  obtain ⟨⟨m₀, n₀⟩, hA_pos⟩ := hex_pair
  let A : Set T := A_pair (m₀, n₀)
  have hB_le_meas : MeasurableSet (B_le n₀) :=
    MeasurableSet.biUnion (to_countable _) fun k _ ↦ hB_meas k
  have hC_le_meas : MeasurableSet (C_le n₀) :=
    MeasurableSet.biUnion (to_countable _) fun k _ ↦ hC_meas k
  have hA_meas : MeasurableSet A :=
    ((hD₀_meas.inter (measurableSet_spanningSets μ m₀)).inter hB_le_meas).inter hC_le_meas
  have hA_fin : μ A < ⊤ :=
    (measure_mono (inter_subset_left.trans (inter_subset_left.trans inter_subset_right))).trans_lt
      (measure_spanningSets_lt_top μ m₀)
  let k₁ : T → ℕ := fun t ↦ if h : ∃ k ≤ n₀, t ∈ B k then Nat.find h else 0
  let k₂ : T → ℕ := fun t ↦ if h : ∃ k ≤ n₀, t ∈ C k then Nat.find h else 0
  have hk₁_spec : ∀ t ∈ A, f t (d (k₁ t)) < f t (v₀ t) := fun t htA ↦ by
    have htB : ∃ k ≤ n₀, t ∈ B k := by
      simpa [A, A_pair, B_le] using htA.1.2
    dsimp only [k₁]
    rw [dite_eq_left htB]
    exact (Nat.find_spec htB).2
  have hk₂_spec : ∀ t ∈ A, f t (v₀ t) < f t (d (k₂ t)) := fun t htA ↦ by
    have htC : ∃ k ≤ n₀, t ∈ C k := by
      simpa [A, A_pair, C_le] using htA.2
    dsimp only [k₂]
    rw [dite_eq_left htC]
    exact (Nat.find_spec htC).2
  let S₁ : ℕ → Set T := fun j ↦ A ∩ {t : T | k₁ t = j}
  let S₂ : ℕ → Set T := fun j ↦ A ∩ {t : T | k₂ t = j}
  have hk₁_meas : Measurable k₁ := measurable_bounded_natFind B hB_meas n₀
  have hk₂_meas : Measurable k₂ := measurable_bounded_natFind C hC_meas n₀
  have hS₁_meas : ∀ j, MeasurableSet (S₁ j) := fun j ↦
    hA_meas.inter (hk₁_meas (measurableSet_singleton j))
  have hS₂_meas : ∀ j, MeasurableSet (S₂ j) := fun j ↦
    hA_meas.inter (hk₂_meas (measurableSet_singleton j))
  have hS₁_fin : ∀ j, μ (S₁ j) ≠ ⊤ := fun j ↦
    ((measure_mono inter_subset_left).trans_lt hA_fin).ne
  have hS₂_fin : ∀ j, μ (S₂ j) ≠ ⊤ := fun j ↦
    ((measure_mono inter_subset_left).trans_lt hA_fin).ne
  let w₁ : Lp E (ENNReal.ofReal p) μ :=
    lpPiece Aᶜ hA_meas.compl v +
      ∑ j ∈ Finset.range (n₀ + 1),
        indicatorConstLp (ENNReal.ofReal p) (hS₁_meas j) (hS₁_fin j) (d j)
  let w₂ : Lp E (ENNReal.ofReal p) μ :=
    lpPiece Aᶜ hA_meas.compl v +
      ∑ j ∈ Finset.range (n₀ + 1),
        indicatorConstLp (ENNReal.ofReal p) (hS₂_meas j) (hS₂_fin j) (d j)
  have hw₁_ae : ∀ᵐ t ∂μ, w₁ t = if t ∈ A then d (k₁ t) else v₀ t := by
    have hsum_coe : (⇑(∑ j ∈ Finset.range (n₀ + 1),
        indicatorConstLp (ENNReal.ofReal p) (hS₁_meas j) (hS₁_fin j) (d j)) : T → E) =ᵐ[μ]
        fun t ↦ ∑ j ∈ Finset.range (n₀ + 1), (S₁ j).indicator (fun _ ↦ d j) t := by
      induction (Finset.range (n₀ + 1)) using Finset.induction_on with
      | empty =>
          have h0 : (⇑(0 : Lp E (ENNReal.ofReal p) μ) : T → E) =ᵐ[μ] 0 :=
            Lp.coeFn_zero E (ENNReal.ofReal p) μ
          filter_upwards [h0] with t ht
          rw [Finset.sum_empty, Finset.sum_empty, ht, Pi.zero_apply]
      | @insert a s has ih =>
          rw [Finset.sum_insert has]
          filter_upwards [
            indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hS₁_meas a) (hμs := hS₁_fin a)
              (c := d a),
            Lp.coeFn_add (indicatorConstLp (ENNReal.ofReal p) (hS₁_meas a) (hS₁_fin a) (d a)) _,
            ih] with t ha hadd hs
          rw [hadd, Pi.add_apply, ha, hs, Finset.sum_insert has]
    filter_upwards [Lp.coeFn_add (lpPiece Aᶜ hA_meas.compl v) _,
      lpPiece_coeFn Aᶜ hA_meas.compl v, hsum_coe, hv₀_ae] with t hadd hAc hsum hv_eq
    rw [hadd, Pi.add_apply, hAc, hsum]
    by_cases htA : t ∈ A
    · have htAc : t ∉ Aᶜ := notMem_compl_iff.mpr htA
      have hk_le : k₁ t ≤ n₀ := by
        have htB : ∃ k ≤ n₀, t ∈ B k := by simpa [A, A_pair, B_le] using htA.1.2
        dsimp only [k₁]
        rw [dite_eq_left htB]
        exact (Nat.find_spec htB).1
      have h_single : (∑ j ∈ Finset.range (n₀ + 1), (S₁ j).indicator (fun _ ↦ d j) t) =
          d (k₁ t) := by
        rw [Finset.sum_eq_single (k₁ t)]
        · have htS : t ∈ S₁ (k₁ t) := ⟨htA, rfl⟩
          simp [htS]
        · intro j _ hne
          have hnot : t ∉ S₁ j := fun ⟨_, hkj⟩ ↦ hne hkj.symm
          simp [hnot]
        · intro hnot
          exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)))
      simp [htA, htAc, h_single]
    · have htAc : t ∈ Aᶜ := htA
      have h_zero : (∑ j ∈ Finset.range (n₀ + 1), (S₁ j).indicator (fun _ ↦ d j) t) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hnot : t ∉ S₁ j := fun ⟨htA', _⟩ ↦ htA htA'
          simp [hnot]
      simp [htA, htAc, h_zero, hv_eq]
  have hw₂_ae : ∀ᵐ t ∂μ, w₂ t = if t ∈ A then d (k₂ t) else v₀ t := by
    have hsum_coe : (⇑(∑ j ∈ Finset.range (n₀ + 1),
        indicatorConstLp (ENNReal.ofReal p) (hS₂_meas j) (hS₂_fin j) (d j)) : T → E) =ᵐ[μ]
        fun t ↦ ∑ j ∈ Finset.range (n₀ + 1), (S₂ j).indicator (fun _ ↦ d j) t := by
      induction (Finset.range (n₀ + 1)) using Finset.induction_on with
      | empty =>
          have h0 : (⇑(0 : Lp E (ENNReal.ofReal p) μ) : T → E) =ᵐ[μ] 0 :=
            Lp.coeFn_zero E (ENNReal.ofReal p) μ
          filter_upwards [h0] with t ht
          rw [Finset.sum_empty, Finset.sum_empty, ht, Pi.zero_apply]
      | @insert a s has ih =>
          rw [Finset.sum_insert has]
          filter_upwards [
            indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hS₂_meas a) (hμs := hS₂_fin a)
              (c := d a),
            Lp.coeFn_add (indicatorConstLp (ENNReal.ofReal p) (hS₂_meas a) (hS₂_fin a) (d a)) _,
            ih] with t ha hadd hs
          rw [hadd, Pi.add_apply, ha, hs, Finset.sum_insert has]
    filter_upwards [Lp.coeFn_add (lpPiece Aᶜ hA_meas.compl v) _,
      lpPiece_coeFn Aᶜ hA_meas.compl v, hsum_coe, hv₀_ae] with t hadd hAc hsum hv_eq
    rw [hadd, Pi.add_apply, hAc, hsum]
    by_cases htA : t ∈ A
    · have htAc : t ∉ Aᶜ := notMem_compl_iff.mpr htA
      have hk_le : k₂ t ≤ n₀ := by
        have htC : ∃ k ≤ n₀, t ∈ C k := by simpa [A, A_pair, C_le] using htA.2
        dsimp only [k₂]
        rw [dite_eq_left htC]
        exact (Nat.find_spec htC).1
      have h_single : (∑ j ∈ Finset.range (n₀ + 1), (S₂ j).indicator (fun _ ↦ d j) t) =
          d (k₂ t) := by
        rw [Finset.sum_eq_single (k₂ t)]
        · have htS : t ∈ S₂ (k₂ t) := ⟨htA, rfl⟩
          simp [htS]
        · intro j _ hne
          have hnot : t ∉ S₂ j := fun ⟨_, hkj⟩ ↦ hne hkj.symm
          simp [hnot]
        · intro hnot
          exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)))
      simp [htA, htAc, h_single]
    · have htAc : t ∈ Aᶜ := htA
      have h_zero : (∑ j ∈ Finset.range (n₀ + 1), (S₂ j).indicator (fun _ ↦ d j) t) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hnot : t ∉ S₂ j := fun ⟨htA', _⟩ ↦ htA htA'
          simp [hnot]
      simp [htA, htAc, h_zero, hv_eq]
  refine ⟨⟨w₁, ?_⟩, ⟨w₂, ?_⟩⟩
  · have h_le_ae : (fun t ↦ f t (w₁ t)) ≤ᵐ[μ] fun t ↦ f t (v t) := by
      filter_upwards [hw₁_ae, hv₀_ae] with t hw1 hv0
      rw [hw1, ← hv0]
      split_ifs with htA
      · exact (hk₁_spec t htA).le
      · exact le_rfl
    have h_ne_ae : ¬ ((fun t ↦ f t (w₁ t)) =ᵐ[μ] fun t ↦ f t (v t)) := by
      intro hae
      have hnull : μ {t : T | f t (w₁ t) ≠ f t (v t)} = 0 := ae_iff.mp hae
      have h_sub : A ⊆ {t : T | f t (w₁ t) ≠ f t (v t)} ∪
          ({t : T | w₁ t ≠ if t ∈ A then d (k₁ t) else v₀ t} ∪ {t : T | v₀ t ≠ v t}) := by
        intro t htA
        by_cases h1 : w₁ t = if t ∈ A then d (k₁ t) else v₀ t
        · by_cases h2 : v₀ t = v t
          · refine Or.inl ?_
            simp only [mem_ofPred_eq, ne_eq]
            rw [h1, ite_eq_left htA, ← h2]
            exact (hk₁_spec t htA).ne
          · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl h1)
      have hle0 : μ A ≤ 0 := by
        calc μ A ≤ μ ({t : T | f t (w₁ t) ≠ f t (v t)} ∪
              ({t : T | w₁ t ≠ if t ∈ A then d (k₁ t) else v₀ t} ∪ {t : T | v₀ t ≠ v t})) :=
              measure_mono h_sub
          _ ≤ μ {t : T | f t (w₁ t) ≠ f t (v t)} +
              (μ {t : T | w₁ t ≠ if t ∈ A then d (k₁ t) else v₀ t} + μ {t : T | v₀ t ≠ v t}) := by
              refine (measure_union_le _ _).trans ?_
              gcongr
              exact measure_union_le _ _
          _ = 0 := by
              rw [hnull, ae_iff.mp hw₁_ae, ae_iff.mp hv₀_ae, add_zero, add_zero]
      exact hA_pos.not_ge hle0
    refine lt_of_le_of_ne (integral_mono_ae (hf_mem.2 w₁) (hf_mem.2 v) h_le_ae) fun heq ↦
      h_ne_ae ?_
    simp only [integralFunctional_apply] at heq
    have h0 : ∫ t, (f t (v t) - f t (w₁ t)) ∂μ = 0 := by
      rw [integral_sub (hf_mem.2 v) (hf_mem.2 w₁), heq, sub_self]
    have hae0 : (fun t ↦ f t (v t) - f t (w₁ t)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (h_le_ae.mono fun t ht ↦ sub_nonneg.mpr ht)
        ((hf_mem.2 v).sub (hf_mem.2 w₁))).mp h0
    exact hae0.mono fun t ht ↦ (sub_eq_zero.mp ht).symm
  · have h_le_ae : (fun t ↦ f t (v t)) ≤ᵐ[μ] fun t ↦ f t (w₂ t) := by
      filter_upwards [hw₂_ae, hv₀_ae] with t hw2 hv0
      rw [hw2, ← hv0]
      split_ifs with htA
      · exact (hk₂_spec t htA).le
      · exact le_rfl
    have h_ne_ae : ¬ ((fun t ↦ f t (v t)) =ᵐ[μ] fun t ↦ f t (w₂ t)) := by
      intro hae
      have hnull : μ {t : T | f t (v t) ≠ f t (w₂ t)} = 0 := ae_iff.mp hae
      have h_sub : A ⊆ {t : T | f t (v t) ≠ f t (w₂ t)} ∪
          ({t : T | w₂ t ≠ if t ∈ A then d (k₂ t) else v₀ t} ∪ {t : T | v₀ t ≠ v t}) := by
        intro t htA
        by_cases h1 : w₂ t = if t ∈ A then d (k₂ t) else v₀ t
        · by_cases h2 : v₀ t = v t
          · refine Or.inl ?_
            simp only [mem_ofPred_eq, ne_eq]
            rw [h1, ite_eq_left htA, ← h2]
            exact (hk₂_spec t htA).ne
          · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl h1)
      have hle0 : μ A ≤ 0 := by
        calc μ A ≤ μ ({t : T | f t (v t) ≠ f t (w₂ t)} ∪
              ({t : T | w₂ t ≠ if t ∈ A then d (k₂ t) else v₀ t} ∪ {t : T | v₀ t ≠ v t})) :=
              measure_mono h_sub
          _ ≤ μ {t : T | f t (v t) ≠ f t (w₂ t)} +
              (μ {t : T | w₂ t ≠ if t ∈ A then d (k₂ t) else v₀ t} + μ {t : T | v₀ t ≠ v t}) := by
              refine (measure_union_le _ _).trans ?_
              gcongr
              exact measure_union_le _ _
          _ = 0 := by
              rw [hnull, ae_iff.mp hw₂_ae, ae_iff.mp hv₀_ae, add_zero, add_zero]
      exact hA_pos.not_ge hle0
    refine lt_of_le_of_ne (integral_mono_ae (hf_mem.2 v) (hf_mem.2 w₂) h_le_ae) fun heq ↦
      h_ne_ae ?_
    simp only [integralFunctional_apply] at heq
    have h0 : ∫ t, (f t (w₂ t) - f t (v t)) ∂μ = 0 := by
      rw [integral_sub (hf_mem.2 w₂) (hf_mem.2 v), heq, sub_self]
    have hae0 : (fun t ↦ f t (w₂ t) - f t (v t)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (h_le_ae.mono fun t ht ↦ sub_nonneg.mpr ht)
        ((hf_mem.2 w₂).sub (hf_mem.2 v))).mp h0
    exact hae0.mono fun t ht ↦ (sub_eq_zero.mp ht).symm

/-- Under the hypotheses of Theorem 1, the integral functional $J_f$ has no global extrema on
$L^p(T, E)$ (`HasNoGlobalExtrema (integralFunctional μ p f)`). -/
theorem hasNoGlobalExtrema_integralFunctional {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [SigmaFinite μ] [NormedAddCommGroup E] [TopologicalSpace.SeparableSpace E]
    {p : ℝ} (hp : 1 ≤ p) {f : T → E → ℝ} (hf : IsCaratheodoryIntegrand f)
    {M : T → ℝ} (hM : Integrable M μ)
    (hbound : ∀ᵐ t ∂μ, ∀ x : E, |f t x| ≤ M t)
    (hD : 0 < μ (noGlobalExtremaSet f)) :
    HasNoGlobalExtrema (integralFunctional μ p f) := by
  have _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
  rw [hasNoGlobalExtrema_iff_forall_exists_lt_and_gt]
  exact fun v ↦ exists_memLp_perturbation_lt_and_gt hf hM hbound hD v

end NoGlobalExtrema

end Papers.arxiv_2512_08347
