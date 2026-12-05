module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław M. S. Halkiewicz, "Compatibility
   and Exclusivity of Loss Functions under Statistical Optimality", arXiv:2507.12447v5,
   https://arxiv.org/abs/2507.12447. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2507_12447.Exclusivity
public import Papers.arxiv_2507_12447.QuantileLoss
public import Papers.arxiv_2507_12447.Setup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Quantile Exclusivity, Theorem 3.1, and Boundary Counterexamples

Formalization of Section 3.1 (Assumption 1, Theorem 3.1, lines 189--236) and the Section 4.1
two-point non-transitivity counterexample (lines 449--458) of Halkiewicz (`arXiv:2507.12447v5`,
`metrika-manuscript.tex`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2507_12447.IsPosteriorQuantileRegular`: Assumption 1
  posterior regularity together with measurability of $x \mapsto F_x(r)$.
- `Papers.arxiv_2507_12447.posteriorQuantileRule`: the measurable posterior $\tau$-quantile rule
  $\delta_\tau(x) = q_x(\tau)$.
- `Papers.arxiv_2507_12447.GPLQuantileIntegrableSpace`: the integrable quantile score class
  $\mathscr{L}_{\mathrm{q}}^\Pi$, with check-loss membership and bounded-$\arctan$ nonemptiness
  on every level $\tau \in (0, 1)$.
- `Papers.arxiv_2507_12447.thm_quantile_levels`: Theorem 3.1, proving
  singleton posterior Bayes optimality, separation, total and realizable exclusivity partitioning,
  and coincidence of level sets with fibres of $L \mapsto \mathcal{O}_\Pi(L)$.
- `Papers.arxiv_2507_12447.assumption_posterior_counterexample`: the mixed-law counterexample
  $\frac{1}{2}\delta_0 + \frac{1}{2}\mathrm{Unif}[1, 2]$ (line 194).
- `Papers.arxiv_2507_12447.exp_mixture_quantile_example`: the standard exponential mixture
  example for $(\tau_0, \tau_1) = (1/4, 3/4)$ (line 232).
- `Papers.arxiv_2507_12447.two_point_nontransitivity_counterexample`: the Section 4.1 two-point
  law $Q = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ showing non-transitivity of compatibility
  (lines 449--458).
- `Papers.arxiv_2507_12447.exists_quantile_levels_witness`: unconditional non-vacuity witness
  instantiating Theorem 3.1 on a concrete nontrivial model.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_12447

/-! ### Posterior regularity (`\label{ass:posterior}`) and quantile rules -/

section PosteriorQuantiles

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Θ : Set ℝ}

/-- Assumption 1 (`\label{ass:posterior}`): for $P_X$-a.e.\ $x$, the posterior law
$(\Pi_x)_* \iota$ on $\mathbb{R}$ is regular (`IsRegularQuantileLaw`), and the posterior
distribution functions $x \mapsto F_x(r)$ are measurable for all $r \in \mathbb{R}$. -/
def IsPosteriorQuantileRegular (P_X : Measure 𝒳) (π_post : 𝒳 → Measure Θ) : Prop :=
  (∀ᵐ x ∂P_X, IsRegularQuantileLaw ((π_post x).map Subtype.val)) ∧
    ∀ r : ℝ, Measurable (fun x : 𝒳 ↦ (ProbabilityTheory.cdf ((π_post x).map Subtype.val) r : ℝ))

theorem isPosteriorQuantileRegular_def (P_X : Measure 𝒳) (π_post : 𝒳 → Measure Θ) :
    IsPosteriorQuantileRegular P_X π_post ↔
      (∀ᵐ x ∂P_X, IsRegularQuantileLaw ((π_post x).map Subtype.val)) ∧
        ∀ r : ℝ, Measurable
          (fun x : 𝒳 ↦ (ProbabilityTheory.cdf ((π_post x).map Subtype.val) r : ℝ)) := by
  unfold IsPosteriorQuantileRegular; rfl

theorem isPosteriorQuantileRegular_iff {P_X : Measure 𝒳} {π_post : 𝒳 → Measure Θ} :
    IsPosteriorQuantileRegular P_X π_post ↔
      (∀ᵐ x ∂P_X, IsRegularQuantileLaw ((π_post x).map Subtype.val)) ∧
        ∀ r : ℝ, Measurable
          (fun x : 𝒳 ↦ (ProbabilityTheory.cdf ((π_post x).map Subtype.val) r : ℝ)) := by
  unfold IsPosteriorQuantileRegular; rfl

theorem IsPosteriorQuantileRegular.ae_regular {P_X : Measure 𝒳} {π_post : 𝒳 → Measure Θ}
    (hreg : IsPosteriorQuantileRegular P_X π_post) :
    ∀ᵐ x ∂P_X, IsRegularQuantileLaw ((π_post x).map Subtype.val) :=
  (isPosteriorQuantileRegular_iff.mp hreg).1

theorem IsPosteriorQuantileRegular.measurable_cdf {P_X : Measure 𝒳} {π_post : 𝒳 → Measure Θ}
    (hreg : IsPosteriorQuantileRegular P_X π_post) (r : ℝ) :
    Measurable (fun x : 𝒳 ↦ (ProbabilityTheory.cdf ((π_post x).map Subtype.val) r : ℝ)) :=
  (isPosteriorQuantileRegular_iff.mp hreg).2 r

/-- Measurability of the generalized inverse $x \mapsto q_x(\tau)$ from measurability of
$x \mapsto F_x(r)$ for every $r \in \mathbb{R}$ (`line 216`). -/
theorem measurable_posteriorQuantile (π_post : 𝒳 → Measure Θ)
    (hmeas : ∀ r : ℝ,
      Measurable (fun x : 𝒳 ↦ (ProbabilityTheory.cdf ((π_post x).map Subtype.val) r : ℝ)))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Measurable (fun x : 𝒳 ↦ ((π_post x).map Subtype.val).quantile τ) := by
  refine measurable_of_Iic fun r ↦ ?_
  have hset : (fun x : 𝒳 ↦ ((π_post x).map Subtype.val).quantile τ) ⁻¹' Set.Iic r =
      {x : 𝒳 | τ ≤ ProbabilityTheory.cdf ((π_post x).map Subtype.val) r} := by
    ext x; exact MeasureTheory.Measure.quantile_le_iff ((π_post x).map Subtype.val) hτ0 hτ1
  rw [hset]; exact measurableSet_le measurable_const (hmeas r)

/-- The posterior $\tau$-quantile rule $\delta_\tau(x) := q_x(\tau)$ for $\tau \in (0, 1)$
(defaulting to $0$ outside $(0, 1)$), packaged as a `DecisionRule 𝒳 ℝ` (`\label{thm:quantile}`). -/
noncomputable def posteriorQuantileRule (π_post : 𝒳 → Measure Θ)
    (hmeas : ∀ r : ℝ,
      Measurable (fun x : 𝒳 ↦ (ProbabilityTheory.cdf ((π_post x).map Subtype.val) r : ℝ)))
    (τ : ℝ) : DecisionRule 𝒳 ℝ where
  toFun x := if 0 < τ ∧ τ < 1 then ((π_post x).map Subtype.val).quantile τ else 0
  measurable_toFun := by
    by_cases hτ : 0 < τ ∧ τ < 1
    · simp only [hτ, and_self, ↓reduceIte]
      exact measurable_posteriorQuantile π_post hmeas hτ.1 hτ.2
    · simp only [hτ, ↓reduceIte]; exact measurable_const

theorem posteriorQuantileRule_def (π_post : 𝒳 → Measure Θ)
    (hmeas : ∀ r : ℝ,
      Measurable (fun x : 𝒳 ↦ (ProbabilityTheory.cdf ((π_post x).map Subtype.val) r : ℝ)))
    (τ : ℝ) (x : 𝒳) :
    posteriorQuantileRule π_post hmeas τ x =
      if 0 < τ ∧ τ < 1 then ((π_post x).map Subtype.val).quantile τ else 0 := by
  unfold posteriorQuantileRule; rfl

@[simp]
theorem posteriorQuantileRule_apply_of_mem_Ioo (π_post : 𝒳 → Measure Θ)
    (hmeas : ∀ r : ℝ,
      Measurable (fun x : 𝒳 ↦ (ProbabilityTheory.cdf ((π_post x).map Subtype.val) r : ℝ)))
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (x : 𝒳) :
    posteriorQuantileRule π_post hmeas τ x = ((π_post x).map Subtype.val).quantile τ := by
  rw [posteriorQuantileRule_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hτ.1, hτ.2⟩ h]

/-- Under Assumption 1 and $P_X \neq 0$, distinct quantile levels $\tau \neq \tau'$ in $(0, 1)$
yield distinct $P_X$-a.e.\ quantile rules (`lines 216--218`). -/
theorem posteriorQuantileRule_toAE_ne_of_ne {P_X : Measure 𝒳} {π_post : 𝒳 → Measure Θ}
    (hPX : P_X ≠ 0) (hreg : IsPosteriorQuantileRegular P_X π_post)
    {τ τ' : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hτ' : τ' ∈ Set.Ioo (0 : ℝ) 1) (hne : τ ≠ τ') :
    (posteriorQuantileRule π_post hreg.measurable_cdf τ).toAE P_X ≠
      (posteriorQuantileRule π_post hreg.measurable_cdf τ').toAE P_X := by
  intro heq
  have hae := DecisionRule.toAE_eq_iff.mp heq
  have hboth : ∀ᵐ x ∂P_X, False := by
    filter_upwards [hreg.ae_regular, hae] with x hx_reg hx_eq
    rw [posteriorQuantileRule_apply_of_mem_Ioo π_post hreg.measurable_cdf hτ x,
      posteriorQuantileRule_apply_of_mem_Ioo π_post hreg.measurable_cdf hτ' x] at hx_eq
    exact hx_reg.quantile_ne_of_ne hτ hτ' hne hx_eq
  have : NeBot (ae P_X) := ae_neBot.mpr hPX
  exact hboth.exists.choose_spec

/-! ### Integrable quantile score class $\mathscr{L}_{\mathrm{q}}^\Pi$ -/

/-- The integrable subclass $\mathscr{L}_{\mathrm{q}}^\Pi \subseteq \mathscr{L}_{\mathrm{q}}$ of
generalized piecewise linear quantile scores satisfying
$\mathbb{E}[|g(\theta)| + h(\theta) \mid X = x] < \infty$ for $P_X$-a.e.\ $x$
(`\label{thm:quantile}`). -/
def GPLQuantileIntegrableSpace (P_X : Measure 𝒳) (π_post : 𝒳 → Measure Θ) : Set (Loss Θ ℝ) :=
  {L | ∃ (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) (g : ℝ → ℝ) (hg_cont : Continuous g)
    (hg_mono : StrictMono g) (h : Θ → ℝ) (hh_meas : Measurable h) (hh_nn : ∀ θ, 0 ≤ h θ),
    L = gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn ∧
      ∀ᵐ x ∂P_X, Integrable (fun θ : Θ ↦ |g θ.1| + h θ) (π_post x)}

theorem mem_gplQuantileIntegrableSpace_iff {P_X : Measure 𝒳} {π_post : 𝒳 → Measure Θ}
    {L : Loss Θ ℝ} :
    L ∈ GPLQuantileIntegrableSpace P_X π_post ↔
      ∃ (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) (g : ℝ → ℝ) (hg_cont : Continuous g)
        (hg_mono : StrictMono g) (h : Θ → ℝ) (hh_meas : Measurable h) (hh_nn : ∀ θ, 0 ≤ h θ),
        L = gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn ∧
          ∀ᵐ x ∂P_X, Integrable (fun θ : Θ ↦ |g θ.1| + h θ) (π_post x) := by
  unfold GPLQuantileIntegrableSpace; rfl

theorem gplQuantileIntegrableSpace_subset_gplQuantileSpace (P_X : Measure 𝒳)
    (π_post : 𝒳 → Measure Θ) :
    GPLQuantileIntegrableSpace P_X π_post ⊆ GPLQuantileSpace Θ := by
  rintro L ⟨τ, hτ0, hτ1, g, hg_cont, hg_mono, h, hh_meas, hh_nn, rfl, _⟩
  exact gplQuantileScore_mem_gplQuantileSpace Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn

/-- For the check loss $\rho_\tau$, membership in $\mathscr{L}_{\mathrm{q}}^\Pi$ reduces to
$\mathbb{E}[|\theta| \mid X = x] < \infty$ for $P_X$-a.e.\ $x$ (`line 199`). -/
theorem quantileCheckLoss_mem_gplQuantileIntegrableSpace {P_X : Measure 𝒳}
    {π_post : 𝒳 → Measure Θ} {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hint : ∀ᵐ x ∂P_X, Integrable (fun θ : Θ ↦ |(θ : ℝ)|) (π_post x)) :
    quantileCheckLoss Θ τ hτ0 hτ1 ∈ GPLQuantileIntegrableSpace P_X π_post := by
  refine ⟨τ, hτ0, hτ1, id, continuous_id, strictMono_id, fun _ ↦ 0, measurable_const,
    fun _ ↦ le_rfl, quantileCheckLoss_def Θ τ hτ0 hτ1, ?_⟩
  filter_upwards [hint] with x hx; simpa only [id_eq, add_zero] using hx

/-- Under Assumption 1, every quantile level $\tau \in (0, 1)$ is inhabited in
$\mathcal{L}_\tau \cap \mathscr{L}_{\mathrm{q}}^\Pi$ via the bounded strictly increasing
transformation $g = \arctan$ with $h = 0$, without any extra moment assumptions. -/
theorem arctanQuantileScore_mem_gplQuantileClass_inter_integrable {P_X : Measure 𝒳}
    {π_post : 𝒳 → Measure Θ} (hreg : IsPosteriorQuantileRegular P_X π_post)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    gplQuantileScore Θ τ hτ0 hτ1 Real.arctan Real.continuous_arctan
        (fun _ _ h ↦ Real.arctan_lt_arctan_iff.mpr h) (fun _ ↦ 0) measurable_const
        (fun _ ↦ le_rfl) ∈
      GPLQuantileClass Θ τ ∩ GPLQuantileIntegrableSpace P_X π_post := by
  refine ⟨gplQuantileScore_mem_gplQuantileClass Θ τ hτ0 hτ1 Real.arctan Real.continuous_arctan
    (fun _ _ h ↦ Real.arctan_lt_arctan_iff.mpr h) (fun _ ↦ 0) measurable_const (fun _ ↦ le_rfl),
    τ, hτ0, hτ1, Real.arctan, Real.continuous_arctan, fun _ _ h ↦ Real.arctan_lt_arctan_iff.mpr h,
    fun _ ↦ 0, measurable_const, fun _ ↦ le_rfl, rfl, ?_⟩
  filter_upwards [hreg.ae_regular] with x hx_reg
  have hprob_map : IsProbabilityMeasure ((π_post x).map Subtype.val) := hx_reg.isProbabilityMeasure
  have hprob_x : IsProbabilityMeasure (π_post x) := ⟨by
    rw [← Set.preimage_univ (f := (Subtype.val : Θ → ℝ)),
      ← Measure.map_apply measurable_subtype_coe MeasurableSet.univ]; exact measure_univ⟩
  refine Integrable.mono' (integrable_const (Real.pi / 2))
    (((Real.continuous_arctan.abs.measurable.comp measurable_subtype_coe).add
      measurable_const).aestronglyMeasurable) (Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_eq_abs, add_zero, abs_abs, abs_le]
  exact ⟨(Real.neg_pi_div_two_lt_arctan θ.1).le, (Real.arctan_lt_pi_div_two θ.1).le⟩

theorem gplLevel_image_gplQuantileIntegrableSpace {P_X : Measure 𝒳} {π_post : 𝒳 → Measure Θ}
    (hnt : Nontrivial Θ) (hreg : IsPosteriorQuantileRegular P_X π_post) :
    gplLevel Θ '' GPLQuantileIntegrableSpace P_X π_post = Set.Ioo (0 : ℝ) 1 := by
  ext τ
  refine ⟨fun ⟨L, hL, hEq⟩ ↦ hEq ▸ gplLevel_mem_Ioo
    (gplQuantileIntegrableSpace_subset_gplQuantileSpace P_X π_post hL), fun hτ ↦ ?_⟩
  exact ⟨_, (arctanQuantileScore_mem_gplQuantileClass_inter_integrable hreg hτ.1 hτ.2).2,
    gplLevel_gplQuantileScore hnt τ hτ.1 hτ.2 Real.arctan Real.continuous_arctan
      (fun _ _ h ↦ Real.arctan_lt_arctan_iff.mpr h) (fun _ ↦ 0) measurable_const (fun _ ↦ le_rfl)⟩

theorem gplQuantileClass_inter_eq_levelSet {P_X : Measure 𝒳} {π_post : 𝒳 → Measure Θ}
    (hnt : Nontrivial Θ) (τ : ℝ) :
    GPLQuantileClass Θ τ ∩ GPLQuantileIntegrableSpace P_X π_post =
      {L ∈ GPLQuantileIntegrableSpace P_X π_post | gplLevel Θ L = τ} := by
  ext L
  exact ⟨fun ⟨hLτ, hLint⟩ ↦ ⟨hLint, (gplLevel_eq_iff hnt
      (gplQuantileIntegrableSpace_subset_gplQuantileSpace P_X π_post hLint)).mpr hLτ⟩,
    fun ⟨hLint, hEq⟩ ↦ ⟨(gplLevel_eq_iff hnt
      (gplQuantileIntegrableSpace_subset_gplQuantileSpace P_X π_post hLint)).mp hEq, hLint⟩⟩

/-! ### Theorem 3.1: Quantile levels -/

/-- Under Assumption 1, every integrable generalized piecewise linear quantile score
$L \in \mathscr{L}_{\mathrm{q}}^\Pi$ has singleton posterior Bayes optimal set
$\mathcal{O}_\Pi(L) = \{\delta_{\tau(L)}\}$ (`\label{thm:quantile}`). -/
theorem posteriorBayesOptimality_eq_singleton_gpl {P_X : Measure 𝒳} {π_post : 𝒳 → Measure Θ}
    {D : Set (DecisionRuleAE P_X ℝ)} (hnt : Nontrivial Θ)
    (hreg : IsPosteriorQuantileRegular P_X π_post)
    (hD : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      (posteriorQuantileRule π_post hreg.measurable_cdf τ).toAE P_X ∈ D)
    {L : Loss Θ ℝ} (hL : L ∈ GPLQuantileIntegrableSpace P_X π_post) :
    posteriorBayesOptimality P_X π_post D L =
      {(posteriorQuantileRule π_post hreg.measurable_cdf (gplLevel Θ L)).toAE P_X} := by
  obtain ⟨τ, hτ0, hτ1, g, hg_cont, hg_mono, h, hh_meas, hh_nn, rfl, hint⟩ :=
    mem_gplQuantileIntegrableSpace_iff.mp hL
  rw [gplLevel_gplQuantileScore hnt τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn]
  set δτ := posteriorQuantileRule π_post hreg.measurable_cdf τ
  ext d
  refine DecisionRuleAE.inductionOn d fun δ ↦ ?_
  rw [Set.mem_singleton_iff]
  constructor
  · rw [toAE_mem_posteriorBayesOptimality_iff]
    rintro ⟨_, hmin⟩
    rw [DecisionRule.toAE_eq_iff]
    filter_upwards [hreg.ae_regular, hint, hmin] with x hx_reg hx_int hx_min
    rw [posteriorQuantileRule_apply_of_mem_Ioo π_post hreg.measurable_cdf ⟨hτ0, hτ1⟩ x]
    by_contra hne
    have hlt := hx_reg.lintegral_gplQuantileScore_lt hτ0 hτ1 hg_cont hg_mono hh_meas hh_nn
      hx_int hne
    have hle := hx_min (((π_post x).map Subtype.val).quantile τ)
    rw [posteriorRisk_def, posteriorRisk_def] at hle
    exact (not_le_of_gt hlt) hle
  · intro heq
    rw [heq, toAE_mem_posteriorBayesOptimality_iff]
    refine ⟨hD τ ⟨hτ0, hτ1⟩, ?_⟩
    filter_upwards [hreg.ae_regular, hint] with x hx_reg hx_int a
    rw [posteriorRisk_def, posteriorRisk_def,
      posteriorQuantileRule_apply_of_mem_Ioo π_post hreg.measurable_cdf ⟨hτ0, hτ1⟩ x]
    by_cases ha : a = ((π_post x).map Subtype.val).quantile τ
    · rw [ha]
    · exact (hx_reg.lintegral_gplQuantileScore_lt hτ0 hτ1 hg_cont hg_mono hh_meas hh_nn
        hx_int ha).le

/-- Separation condition `(S)` for $\tau$ on $\mathscr{L}_{\mathrm{q}}^\Pi$: losses with distinct
quantile levels have disjoint posterior Bayes optimal sets (`\label{thm:quantile}`). -/
theorem disjoint_posteriorBayesOptimality_of_gplLevel_ne {P_X : Measure 𝒳}
    {π_post : 𝒳 → Measure Θ} {D : Set (DecisionRuleAE P_X ℝ)} (hnt : Nontrivial Θ)
    (hPX : P_X ≠ 0) (hreg : IsPosteriorQuantileRegular P_X π_post)
    (hD : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      (posteriorQuantileRule π_post hreg.measurable_cdf τ).toAE P_X ∈ D)
    {L L' : Loss Θ ℝ} (hL : L ∈ GPLQuantileIntegrableSpace P_X π_post)
    (hL' : L' ∈ GPLQuantileIntegrableSpace P_X π_post)
    (hne : gplLevel Θ L ≠ gplLevel Θ L') :
    Disjoint (posteriorBayesOptimality P_X π_post D L)
      (posteriorBayesOptimality P_X π_post D L') := by
  rw [posteriorBayesOptimality_eq_singleton_gpl hnt hreg hD hL,
    posteriorBayesOptimality_eq_singleton_gpl hnt hreg hD hL', Set.disjoint_singleton]
  exact posteriorQuantileRule_toAE_ne_of_ne hPX hreg
    (gplLevel_mem_Ioo (gplQuantileIntegrableSpace_subset_gplQuantileSpace P_X π_post hL))
    (gplLevel_mem_Ioo (gplQuantileIntegrableSpace_subset_gplQuantileSpace P_X π_post hL')) hne

/-- **Theorem 3.1 (Quantile levels)**: under Assumption 1, $P_X \neq 0$,
nontrivial $\Theta$, and $\delta_\tau \in \mathscr{D}$ for all $\tau \in (0, 1)$,
(i) $\mathcal{O}_\Pi(L) = \{\delta_{\tau(L)}\}$ for every $L \in \mathscr{L}_{\mathrm{q}}^\Pi$;
(ii) separation `(S)` holds for $\tau$ on $\mathscr{L}_{\mathrm{q}}^\Pi$;
(iii) the level sets $\mathcal{L}_\tau \cap \mathscr{L}_{\mathrm{q}}^\Pi$, $\tau \in (0, 1)$, form
a total and realizable exclusivity partition of $\mathscr{L}_{\mathrm{q}}^\Pi$; and
(iv) each level set coincides with the corresponding fibre of $L \mapsto \mathcal{O}_\Pi(L)$. -/
theorem thm_quantile_levels {P_X : Measure 𝒳} {π_post : 𝒳 → Measure Θ}
    {D : Set (DecisionRuleAE P_X ℝ)} (hnt : Nontrivial Θ) (hPX : P_X ≠ 0)
    (hreg : IsPosteriorQuantileRegular P_X π_post)
    (hD : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      (posteriorQuantileRule π_post hreg.measurable_cdf τ).toAE P_X ∈ D) :
    (∀ L ∈ GPLQuantileIntegrableSpace P_X π_post,
      posteriorBayesOptimality P_X π_post D L =
        {(posteriorQuantileRule π_post hreg.measurable_cdf (gplLevel Θ L)).toAE P_X}) ∧
    (∀ L ∈ GPLQuantileIntegrableSpace P_X π_post,
      ∀ L' ∈ GPLQuantileIntegrableSpace P_X π_post,
      gplLevel Θ L ≠ gplLevel Θ L' →
      Disjoint (posteriorBayesOptimality P_X π_post D L)
        (posteriorBayesOptimality P_X π_post D L')) ∧
    IsTotalExclusivityPartition (posteriorBayesOptimality P_X π_post D)
      (GPLQuantileIntegrableSpace P_X π_post)
      (fun τ : Set.Ioo (0 : ℝ) 1 ↦
        GPLQuantileClass Θ τ.1 ∩ GPLQuantileIntegrableSpace P_X π_post) ∧
    IsRealizableExclusivityPartition (posteriorBayesOptimality P_X π_post D)
      (GPLQuantileIntegrableSpace P_X π_post)
      (fun τ : Set.Ioo (0 : ℝ) 1 ↦
        GPLQuantileClass Θ τ.1 ∩ GPLQuantileIntegrableSpace P_X π_post) ∧
    (∀ L₀ ∈ GPLQuantileIntegrableSpace P_X π_post,
      GPLQuantileClass Θ (gplLevel Θ L₀) ∩ GPLQuantileIntegrableSpace P_X π_post =
        {L ∈ GPLQuantileIntegrableSpace P_X π_post |
          posteriorBayesOptimality P_X π_post D L =
            posteriorBayesOptimality P_X π_post D L₀}) := by
  have hsing : ∀ L ∈ GPLQuantileIntegrableSpace P_X π_post,
      posteriorBayesOptimality P_X π_post D L =
        {(posteriorQuantileRule π_post hreg.measurable_cdf (gplLevel Θ L)).toAE P_X} :=
    fun L hL ↦ posteriorBayesOptimality_eq_singleton_gpl hnt hreg hD hL
  have hS : ∀ L ∈ GPLQuantileIntegrableSpace P_X π_post,
      ∀ L' ∈ GPLQuantileIntegrableSpace P_X π_post,
      gplLevel Θ L ≠ gplLevel Θ L' →
      Disjoint (posteriorBayesOptimality P_X π_post D L)
        (posteriorBayesOptimality P_X π_post D L') :=
    fun L hL L' hL' hne ↦
      disjoint_posteriorBayesOptimality_of_gplLevel_ne hnt hPX hreg hD hL hL' hne
  have hpart : IsExclusivityPartition (posteriorBayesOptimality P_X π_post D)
      (GPLQuantileIntegrableSpace P_X π_post)
      (fun τ : Set.Ioo (0 : ℝ) 1 ↦
        GPLQuantileClass Θ τ.1 ∩ GPLQuantileIntegrableSpace P_X π_post) := by
    rw [isExclusivityPartition_iff]
    refine ⟨fun τ ↦ isExclusivityRegion_iff.mpr
      ⟨Set.inter_subset_right, fun δ L hL hδ L' hL' hδ' ↦ ?_⟩,
      fun τ₁ τ₂ hne ↦ (disjoint_gplQuantileClass hnt (Subtype.coe_ne_coe.mpr hne)).mono
        Set.inter_subset_left Set.inter_subset_left⟩
    have hL_eq := (gplLevel_eq_iff hnt
      (gplQuantileIntegrableSpace_subset_gplQuantileSpace P_X π_post hL.2)).mpr hL.1
    have hL'_ne : gplLevel Θ L ≠ gplLevel Θ L' := fun heq ↦ hL'.2
      ⟨(gplLevel_eq_iff hnt
        (gplQuantileIntegrableSpace_subset_gplQuantileSpace P_X π_post hL'.1)).mp
        (heq.symm.trans hL_eq), hL'.1⟩
    exact Set.disjoint_left.mp (hS L hL.2 L' hL'.1 hL'_ne) hδ hδ'
  refine ⟨hsing, hS, isTotalExclusivityPartition_iff.mpr ⟨hpart, Subset.antisymm
      (iUnion_subset fun _ ↦ Set.inter_subset_right) fun L hL ↦ ?_⟩,
    isRealizableExclusivityPartition_iff.mpr ⟨hpart, fun τ ↦ ?_⟩, fun L₀ hL₀ ↦ ?_⟩
  · have hLsp := gplQuantileIntegrableSpace_subset_gplQuantileSpace P_X π_post hL
    exact mem_iUnion.mpr ⟨⟨gplLevel Θ L, gplLevel_mem_Ioo hLsp⟩,
      mem_gplQuantileClass_gplLevel hLsp, hL⟩
  · have hmem := arctanQuantileScore_mem_gplQuantileClass_inter_integrable hreg τ.2.1 τ.2.2
    refine ⟨_, hmem, ?_⟩
    rw [hsing _ hmem.2]
    exact Set.singleton_nonempty _
  · rw [gplQuantileClass_inter_eq_levelSet hnt (gplLevel Θ L₀)]
    exact preimage_eq_fibre_of_completeInvariant hS
      ⟨fun τ ↦ (posteriorQuantileRule π_post hreg.measurable_cdf τ).toAE P_X, hsing⟩ hL₀

end PosteriorQuantiles

/-! ### Private embedding and singleton-minimizer helpers -/

private noncomputable def univEmb : ℝ → (Set.univ : Set ℝ) := fun t ↦ ⟨t, Set.mem_univ t⟩

private theorem measurable_univEmb : Measurable univEmb := measurable_id.subtype_mk

private theorem map_univEmb_val (μ : Measure ℝ) : (μ.map univEmb).map Subtype.val = μ := by
  rw [Measure.map_map measurable_subtype_coe measurable_univEmb]; exact Measure.map_id

private theorem lintegral_map_univEmb (μ : Measure ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ θ : (Set.univ : Set ℝ), f θ.1 ∂(μ.map univEmb) = ∫⁻ t : ℝ, f t ∂μ :=
  lintegral_map (hf.comp measurable_subtype_coe) measurable_univEmb

private theorem fixedLawBayesOptimality_eq_singleton_of_lt {Θ : Set ℝ} {Q : Measure Θ}
    {L : Loss Θ ℝ} {a₀ : ℝ}
    (hlt : ∀ a : ℝ, a ≠ a₀ →
      (∫⁻ θ, ENNReal.ofReal (L θ a₀) ∂Q) < ∫⁻ θ, ENNReal.ofReal (L θ a) ∂Q) :
    fixedLawBayesOptimality Q Set.univ L = {a₀} := by
  ext a
  rw [mem_fixedLawBayesOptimality_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hmin⟩ ↦ by_contra fun ha ↦ (not_le_of_gt (hlt a ha)) (hmin a₀ (Set.mem_univ a₀)),
    ?_⟩
  rintro rfl
  refine ⟨Set.mem_univ a, fun a' _ ↦ ?_⟩
  by_cases ha' : a' = a
  · rw [ha']
  · exact (hlt a' ha').le

/-! ### Assumption 1 counterexample (`line 194`) -/

/-- **Assumption 1 counterexample (`line 194`)**: for the mixed posterior law
$Q = \frac{1}{2}\delta_0 + \frac{1}{2}\mathrm{Unif}[1, 2]$, every quantile level
$\tau \in (0, 1/2)$ has unique Bayes optimal act $0$, so all levels in $(0, 1/2)$ are pairwise
compatible. -/
theorem assumption_posterior_counterexample :
    ∃ Q : Measure (Set.univ : Set ℝ), IsProbabilityMeasure Q ∧
      (∀ (τ : ℝ) (hτ0 : 0 < τ) (hτ_half : τ < 1 / 2),
        fixedLawBayesOptimality Q Set.univ
          (quantileCheckLoss Set.univ τ hτ0 (hτ_half.trans (by norm_num))) = {0}) ∧
      (∀ (τ₁ τ₂ : ℝ) (hτ₁0 : 0 < τ₁) (hτ₁_half : τ₁ < 1 / 2)
        (hτ₂0 : 0 < τ₂) (hτ₂_half : τ₂ < 1 / 2),
        IsCompatible (fixedLawBayesOptimality Q Set.univ)
          (quantileCheckLoss Set.univ τ₁ hτ₁0 (hτ₁_half.trans (by norm_num)))
          (quantileCheckLoss Set.univ τ₂ hτ₂0 (hτ₂_half.trans (by norm_num)))) := by
  let μ_mix : Measure ℝ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (1 : ℝ) 2)
  have hvol12 : volume (Set.Icc (1 : ℝ) 2) = 1 := by rw [Real.volume_Icc]; norm_num
  have hprob_μ : IsProbabilityMeasure μ_mix := ⟨by
    simp only [μ_mix, add_apply, smul_apply, smul_eq_mul, measure_univ,
      Measure.restrict_apply_univ, hvol12, mul_one]; exact ENNReal.add_halves 1⟩
  let Q : Measure (Set.univ : Set ℝ) := μ_mix.map univEmb
  have hprob_Q : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff measurable_univEmb.aemeasurable).mpr hprob_μ
  have hint_id : Integrable id μ_mix := by
    have hdir0 : Integrable id (Measure.dirac (0 : ℝ)) :=
      ⟨aestronglyMeasurable_id, by
        simp only [HasFiniteIntegral, id_eq]
        rw [lintegral_dirac' (0 : ℝ) continuous_eNorm.measurable]; simp⟩
    exact (hdir0.smul_measure (by simp)).add_measure
      ((continuousOn_id.integrableOn_Icc).smul_measure (by simp))
  have hIio0 : μ_mix.real (Set.Iio (0 : ℝ)) = 0 := by
    have hempty : Set.Iio (0 : ℝ) ∩ Set.Icc (1 : ℝ) 2 = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro h1 h2; linarith
    simp [measureReal_def, μ_mix, Measure.restrict_apply measurableSet_Iio, hempty]
  have hcdf0 : ProbabilityTheory.cdf μ_mix 0 = 1 / 2 := by
    have hempty : Set.Iic (0 : ℝ) ∩ Set.Icc (1 : ℝ) 2 = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro h1 h2; linarith
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def]
    simp [μ_mix, Measure.restrict_apply measurableSet_Iic, hempty]
  have hopt : ∀ (τ : ℝ) (hτ0 : 0 < τ) (hτ_half : τ < 1 / 2),
      fixedLawBayesOptimality Q Set.univ
        (quantileCheckLoss Set.univ τ hτ0 (hτ_half.trans (by norm_num))) = {0} := by
    intro τ hτ0 hτ_half
    have hτ1 : τ < 1 := hτ_half.trans (by norm_num)
    refine fixedLawBayesOptimality_eq_singleton_of_lt fun a ha ↦ ?_
    have h0_int := integrable_checkLoss_sub μ_mix hint_id hτ0.le hτ1.le 0
    have ha_int := integrable_checkLoss_sub μ_mix hint_id hτ0.le hτ1.le a
    have hlt_zero : ∫ θ : ℝ, checkLoss τ (θ - 0) ∂μ_mix <
        ∫ θ : ℝ, checkLoss τ (θ - a) ∂μ_mix := by
      suffices hpos : 0 < ∫ θ : ℝ, (checkLoss τ (θ - a) -
          checkLoss τ (θ - 0)) ∂μ_mix by
        rw [integral_sub ha_int h0_int] at hpos; linarith
      rcases lt_or_gt_of_ne ha with hneg | hpos_a
      · have hbound : Integrable (fun θ : ℝ ↦
            (0 - a) * (τ - (Set.Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) θ)) μ_mix :=
          ((integrable_const τ).sub
            ((integrable_indicator_iff measurableSet_Iio).mpr integrableOn_const)).const_mul _
        calc (0 : ℝ) < (0 - a) * (τ - μ_mix.real (Set.Iio 0)) := by
              rw [hIio0, sub_zero]; exact mul_pos (by linarith) hτ0
          _ = ∫ θ : ℝ, (0 - a) *
                (τ - (Set.Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) θ) ∂μ_mix := by
              rw [integral_const_mul, integral_sub (integrable_const τ)
                ((integrable_indicator_iff measurableSet_Iio).mpr integrableOn_const),
                integral_const, probReal_univ, integral_indicator measurableSet_Iio,
                setIntegral_const, smul_eq_mul, smul_eq_mul, one_mul, mul_one]
          _ ≤ ∫ θ : ℝ, (checkLoss τ (θ - a) -
                checkLoss τ (θ - 0)) ∂μ_mix :=
              integral_mono hbound (ha_int.sub h0_int) fun _ ↦
                checkLoss_sub_checkLoss_ge_of_le hneg.le
      · have hbound : Integrable (fun θ : ℝ ↦
            (a - 0) * ((Set.Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) θ - τ)) μ_mix :=
          (((integrable_indicator_iff measurableSet_Iic).mpr integrableOn_const).sub
            (integrable_const τ)).const_mul _
        calc (0 : ℝ) < (a - 0) * (ProbabilityTheory.cdf μ_mix 0 - τ) := by
              rw [hcdf0]; exact mul_pos (by linarith) (by linarith)
          _ = ∫ θ : ℝ, (a - 0) *
                ((Set.Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) θ - τ) ∂μ_mix := by
              rw [integral_const_mul, integral_sub
                ((integrable_indicator_iff measurableSet_Iic).mpr integrableOn_const)
                (integrable_const τ), integral_indicator measurableSet_Iic, setIntegral_const,
                integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, mul_one, one_mul,
                ProbabilityTheory.cdf_eq_real]
          _ ≤ ∫ θ : ℝ, (checkLoss τ (θ - a) -
                checkLoss τ (θ - 0)) ∂μ_mix :=
              integral_mono hbound (ha_int.sub h0_int) fun _ ↦
                checkLoss_sub_checkLoss_ge_of_ge hpos_a.le
    have hm : ∀ b : ℝ, Measurable (fun t : ℝ ↦ ENNReal.ofReal (checkLoss τ (t - b))) :=
      fun _ ↦ ((continuous_checkLoss τ).measurable.comp
        (measurable_id.sub measurable_const)).ennreal_ofReal
    simp only [quantileCheckLoss_apply]
    rw [lintegral_map_univEmb μ_mix (hm 0), lintegral_map_univEmb μ_mix (hm a),
      ← ofReal_integral_eq_lintegral_ofReal h0_int
        (Eventually.of_forall fun _ ↦ checkLoss_nonneg ⟨hτ0.le, hτ1.le⟩ _),
      ← ofReal_integral_eq_lintegral_ofReal ha_int
        (Eventually.of_forall fun _ ↦ checkLoss_nonneg ⟨hτ0.le, hτ1.le⟩ _)]
    have hpos_a : 0 < ∫ θ : ℝ, checkLoss τ (θ - a) ∂μ_mix := by
      have hnn : 0 ≤ ∫ θ : ℝ, checkLoss τ (θ - 0) ∂μ_mix :=
        integral_nonneg fun _ ↦ checkLoss_nonneg ⟨hτ0.le, hτ1.le⟩ _
      linarith
    exact (ENNReal.ofReal_lt_ofReal_iff hpos_a).mpr hlt_zero
  refine ⟨Q, hprob_Q, hopt, fun τ₁ τ₂ hτ₁0 hτ₁h hτ₂0 hτ₂h ↦ ?_⟩
  rw [isCompatible_iff, hopt τ₁ hτ₁0 hτ₁h, hopt τ₂ hτ₂0 hτ₂h, Set.inter_self]
  exact Set.singleton_nonempty 0

/-! ### Exponential predictive law mixture example (`line 232`) -/

private theorem expMeasure_one_compl_Ici :
    (ProbabilityTheory.expMeasure 1) (Set.Ici (0 : ℝ))ᶜ = 0 := by
  have hset : (Set.Ici (0 : ℝ))ᶜ = {x : ℝ | ¬ (0 ≤ x)} := rfl
  rw [hset, ← ae_iff]
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx; exact hx.le

private theorem cdf_expMeasure_one_eq (x : ℝ) :
    ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) x = 1 - Real.exp (-max x 0) := by
  rw [ProbabilityTheory.cdf_expMeasure_eq zero_lt_one]
  split_ifs with hx
  · rw [max_eq_left hx, one_mul]
  · rw [max_eq_right (not_le.mp hx).le, neg_zero, Real.exp_zero, sub_self]

/-- The standard exponential distribution $\mathrm{Exp}(1)$ satisfies Assumption 1
(`IsRegularQuantileLaw`) on $S = [0, \infty)$. -/
theorem isRegularQuantileLaw_expMeasure_one :
    IsRegularQuantileLaw (ProbabilityTheory.expMeasure 1) := by
  refine isRegularQuantileLaw_iff.mpr ⟨ProbabilityTheory.isProbabilityMeasure_expMeasure
    zero_lt_one, Set.Ici 0, Set.ordConnected_Ici, expMeasure_one_compl_Ici, ?_, ?_⟩
  · have hfun : ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) =
        fun x : ℝ ↦ 1 - Real.exp (-max x 0) := funext cdf_expMeasure_one_eq
    rw [hfun]
    exact continuous_const.sub (Real.continuous_exp.comp (continuous_id.max continuous_const).neg)
  · intro x hx y hy hxy
    rw [cdf_expMeasure_one_eq x, cdf_expMeasure_one_eq y, max_eq_left hx, max_eq_left hy]
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg hxy)]

/-- Exact quantile formula for the standard exponential law:
$q_\tau(\mathrm{Exp}(1)) = \log(1 / (1 - \tau))$ for $\tau \in (0, 1)$. -/
theorem quantile_expMeasure_one {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    (ProbabilityTheory.expMeasure 1).quantile τ = Real.log (1 / (1 - τ)) := by
  have hreg := isRegularQuantileLaw_expMeasure_one
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hlog_nn : 0 ≤ Real.log (1 / (1 - τ)) :=
    Real.log_nonneg ((one_le_div h1τ).mpr (by linarith [hτ.1]))
  have hcdf_val : ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1)
      (Real.log (1 / (1 - τ))) = τ := by
    rw [cdf_expMeasure_one_eq, max_eq_left hlog_nn, Real.exp_neg,
      Real.exp_log (div_pos zero_lt_one h1τ), one_div, inv_inv]; ring
  have hq_mem := hreg.quantile_mem Set.ordConnected_Ici expMeasure_one_compl_Ici hτ
  have hmono : StrictMonoOn (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1))
      (Set.Ici (0 : ℝ)) := fun x hx y hy hxy ↦ by
    rw [cdf_expMeasure_one_eq x, cdf_expMeasure_one_eq y, max_eq_left hx, max_eq_left hy]
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg hxy)]
  exact hmono.injOn hq_mem hlog_nn ((hreg.cdf_quantile_eq hτ).trans hcdf_val.symm)

/-- **Standard exponential mixture example (`line 232`)**: for the standard exponential predictive
law $\mathrm{Exp}(1)$ and $(\tau_0, \tau_1) = (1/4, 3/4)$, the equally weighted mixture
$\frac{1}{2}\rho_{1/4} + \frac{1}{2}\rho_{3/4}$ equals $\rho_{1/2}$ and has unique Bayes optimal
act $\log 2$, which differs from the average of the endpoint quantiles
$\frac{1}{2}(q(1/4) + q(3/4)) = \frac{1}{2}(\log(4/3) + \log 4)$. -/
theorem exp_mixture_quantile_example :
    let Q : Measure (Set.univ : Set ℝ) :=
      (ProbabilityTheory.expMeasure 1).map (fun t : ℝ ↦ ⟨t, Set.mem_univ t⟩)
    let L₀ := quantileCheckLoss Set.univ (1 / 4) (by norm_num) (by norm_num)
    let L₁ := quantileCheckLoss Set.univ (3 / 4) (by norm_num) (by norm_num)
    let Lhalf := quantileCheckLoss Set.univ (1 / 2) (by norm_num) (by norm_num)
    L₀.convexComb (1 / 2) (by norm_num) (by norm_num) L₁ = Lhalf ∧
      fixedLawBayesOptimality Q Set.univ (L₀.convexComb (1 / 2) (by norm_num) (by norm_num) L₁) =
        {Real.log 2} ∧
      (ProbabilityTheory.expMeasure 1).quantile (1 / 4) = Real.log (4 / 3) ∧
      (ProbabilityTheory.expMeasure 1).quantile (3 / 4) = Real.log 4 ∧
      Real.log 2 ≠
        ((ProbabilityTheory.expMeasure 1).quantile (1 / 4) +
          (ProbabilityTheory.expMeasure 1).quantile (3 / 4)) / 2 := by
  intro Q L₀ L₁ Lhalf
  have hQ_eq : Q = (ProbabilityTheory.expMeasure 1).map univEmb := rfl
  have hmix : L₀.convexComb (1 / 2) (by norm_num) (by norm_num) L₁ = Lhalf := by
    ext θ a; simp only [L₀, L₁, Lhalf, Loss.convexComb_apply, quantileCheckLoss_apply]
    rcases le_or_gt ((θ : ℝ) - a) 0 with hle | hgt
    · rw [checkLoss_of_nonpos hle, checkLoss_of_nonpos hle,
        checkLoss_of_nonpos hle]; ring
    · rw [checkLoss_of_nonneg hgt.le, checkLoss_of_nonneg hgt.le,
        checkLoss_of_nonneg hgt.le]; ring
  have hq25 : (ProbabilityTheory.expMeasure 1).quantile (1 / 4) = Real.log (4 / 3) := by
    rw [quantile_expMeasure_one ⟨by norm_num, by norm_num⟩]; norm_num
  have hq50 : (ProbabilityTheory.expMeasure 1).quantile (1 / 2) = Real.log 2 := by
    rw [quantile_expMeasure_one ⟨by norm_num, by norm_num⟩]; norm_num
  have hq75 : (ProbabilityTheory.expMeasure 1).quantile (3 / 4) = Real.log 4 := by
    rw [quantile_expMeasure_one ⟨by norm_num, by norm_num⟩]; norm_num
  have hQ_map : Q.map Subtype.val = ProbabilityTheory.expMeasure 1 := by
    rw [hQ_eq]; exact map_univEmb_val _
  have hregQ : IsRegularQuantileLaw (Q.map Subtype.val) := by
    rw [hQ_map]; exact isRegularQuantileLaw_expMeasure_one
  have hintQ : Integrable (fun θ : (Set.univ : Set ℝ) ↦ |(θ : ℝ)| + 0) Q := by
    have habs : Integrable (fun t : ℝ ↦ |t|) (ProbabilityTheory.expMeasure 1) := by
      simpa only [pow_one, Real.norm_eq_abs] using
        (TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1).norm
    have hcomp : Integrable (fun θ : (Set.univ : Set ℝ) ↦ |(θ : ℝ)|) Q := by
      rw [hQ_eq]
      exact (integrable_map_measure (g := fun θ : (Set.univ : Set ℝ) ↦ |(θ : ℝ)|)
        (continuous_abs.measurable.comp measurable_subtype_coe).aestronglyMeasurable
        measurable_univEmb.aemeasurable).mpr habs
    simpa only [add_zero] using hcomp
  have hopt : fixedLawBayesOptimality Q Set.univ Lhalf = {Real.log 2} := by
    have hqQ : (Q.map Subtype.val).quantile (1 / 2) = Real.log 2 := by rw [hQ_map]; exact hq50
    refine fixedLawBayesOptimality_eq_singleton_of_lt fun a ha ↦ ?_
    have hlt := hregQ.lintegral_gplQuantileScore_lt (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (g := id) continuous_id strictMono_id (h := fun _ ↦ 0)
      measurable_const (fun _ ↦ le_rfl) hintQ (by rwa [hqQ])
    rwa [← quantileCheckLoss_def, hqQ] at hlt
  have hne_avg : Real.log 2 ≠
      ((ProbabilityTheory.expMeasure 1).quantile (1 / 4) +
        (ProbabilityTheory.expMeasure 1).quantile (3 / 4)) / 2 := by
    rw [hq25, hq75]; intro heq
    have hexp := congrArg Real.exp (show 2 * Real.log 2 = Real.log (4 / 3) + Real.log 4 by linarith)
    rw [show (2 : ℝ) * Real.log 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add, Real.exp_add,
      Real.exp_log (by norm_num), Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)] at hexp
    norm_num at hexp
  exact ⟨hmix, hmix ▸ hopt, hq25, hq75, hne_avg⟩

/-! ### Section 4.1 two-point non-transitivity counterexample (`lines 449--458`) -/

/-- The symmetric two-point law $Q = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ on
$\Theta = \mathbb{R}$ (`line 450`). -/
noncomputable def twoPointLaw : Measure (Set.univ : Set ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac ⟨0, Set.mem_univ 0⟩ +
    (1 / 2 : ℝ≥0∞) • Measure.dirac ⟨1, Set.mem_univ 1⟩

theorem isProbabilityMeasure_twoPointLaw : IsProbabilityMeasure twoPointLaw := ⟨by
  simp only [twoPointLaw, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1⟩

private theorem lintegral_twoPointLaw_checkLoss {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (a : ℝ) :
    ∫⁻ θ : (Set.univ : Set ℝ), ENNReal.ofReal (quantileCheckLoss Set.univ τ hτ0 hτ1 θ a)
        ∂twoPointLaw =
      ENNReal.ofReal ((1 / 2 : ℝ) *
        (checkLoss τ (-a) + checkLoss τ (1 - a))) := by
  have hm := ((quantileCheckLoss Set.univ τ hτ0 hτ1).measurable_fst_eval a).ennreal_ofReal
  rw [twoPointLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hm, lintegral_dirac' _ hm]
  simp only [quantileCheckLoss_apply, zero_sub, smul_eq_mul]
  rw [← mul_add, ← ENNReal.ofReal_add (checkLoss_nonneg ⟨hτ0.le, hτ1.le⟩ _)
      (checkLoss_nonneg ⟨hτ0.le, hτ1.le⟩ _),
    show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private theorem twoPoint_risk_eval {τ : ℝ} (a : ℝ) :
    (0 ≤ a ∧ a ≤ 1 → (1 / 2 : ℝ) *
        (checkLoss τ (-a) + checkLoss τ (1 - a)) =
        (1 / 2 : ℝ) * (τ + a * (1 - 2 * τ))) ∧
    (a < 0 → (1 / 2 : ℝ) *
        (checkLoss τ (-a) + checkLoss τ (1 - a)) =
        (1 / 2 : ℝ) * (τ - 2 * τ * a)) ∧
    (1 < a → (1 / 2 : ℝ) *
        (checkLoss τ (-a) + checkLoss τ (1 - a)) =
        (1 / 2 : ℝ) * ((1 - τ) * (2 * a - 1))) :=
  ⟨fun ⟨h0, h1⟩ ↦ by
      rw [checkLoss_of_nonpos (by linarith),
        checkLoss_of_nonneg (by linarith)]
      ring,
   fun h0 ↦ by
      rw [checkLoss_of_nonneg (by linarith),
        checkLoss_of_nonneg (by linarith)]
      ring,
   fun h1 ↦ by
      rw [checkLoss_of_nonpos (by linarith),
        checkLoss_of_nonpos (by linarith)]
      ring⟩

/-- For $Q = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ and $\tau \in (0, 1/2)$,
$\mathcal{O}_Q(\rho_\tau) = \{0\}$ (`line 452`). -/
theorem fixedLawBayesOptimality_twoPointLaw_lt {τ : ℝ} (hτ0 : 0 < τ) (hτ_half : τ < 1 / 2) :
    fixedLawBayesOptimality twoPointLaw Set.univ
      (quantileCheckLoss Set.univ τ hτ0 (hτ_half.trans (by norm_num))) = {0} := by
  have hτ1 : τ < 1 := hτ_half.trans (by norm_num)
  refine fixedLawBayesOptimality_eq_singleton_of_lt fun a ha ↦ ?_
  rw [lintegral_twoPointLaw_checkLoss, lintegral_twoPointLaw_checkLoss]
  have hf_lt : (1 / 2 : ℝ) * (checkLoss τ (-0) + checkLoss τ (1 - 0)) <
      (1 / 2 : ℝ) * (checkLoss τ (-a) + checkLoss τ (1 - a)) := by
    rw [(twoPoint_risk_eval (τ := τ) 0).1 ⟨le_rfl, zero_le_one⟩]
    rcases lt_or_ge a 0 with hneg | hnn
    · rw [(twoPoint_risk_eval (τ := τ) a).2.1 hneg]; nlinarith
    · rcases le_or_gt a 1 with hle1 | hgt1
      · rw [(twoPoint_risk_eval (τ := τ) a).1 ⟨hnn, hle1⟩]
        have : 0 < a := lt_of_le_of_ne hnn (Ne.symm ha); nlinarith
      · rw [(twoPoint_risk_eval (τ := τ) a).2.2 hgt1]; nlinarith
  have hpos_a : 0 < (1 / 2 : ℝ) *
      (checkLoss τ (-a) + checkLoss τ (1 - a)) := by
    have hnn0 : 0 ≤ (1 / 2 : ℝ) * (checkLoss τ (-0) + checkLoss τ (1 - 0)) :=
      mul_nonneg (by norm_num) (add_nonneg (checkLoss_nonneg ⟨hτ0.le, hτ1.le⟩ _)
        (checkLoss_nonneg ⟨hτ0.le, hτ1.le⟩ _))
    linarith
  exact (ENNReal.ofReal_lt_ofReal_iff hpos_a).mpr hf_lt

/-- For $Q = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ and $\tau = 1/2$,
$\mathcal{O}_Q(\rho_{1/2}) = [0, 1]$ (`line 452`). -/
theorem fixedLawBayesOptimality_twoPointLaw_half :
    fixedLawBayesOptimality twoPointLaw Set.univ
      (quantileCheckLoss Set.univ (1 / 2) (by norm_num) (by norm_num)) = Set.Icc (0 : ℝ) 1 := by
  have hval : ∀ a ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) *
      (checkLoss (1 / 2) (-a) + checkLoss (1 / 2) (1 - a)) = 1 / 4 :=
    fun a ha ↦ by rw [(twoPoint_risk_eval (τ := 1 / 2) a).1 ha]; ring
  have hgt : ∀ a ∉ Set.Icc (0 : ℝ) 1, (1 / 4 : ℝ) < (1 / 2 : ℝ) *
      (checkLoss (1 / 2) (-a) + checkLoss (1 / 2) (1 - a)) := by
    intro a ha
    rcases lt_or_ge a 0 with hneg | hnn
    · rw [(twoPoint_risk_eval (τ := 1 / 2) a).2.1 hneg]; linarith
    · have hgt1 : 1 < a := not_le.mp fun h ↦ ha ⟨hnn, h⟩
      rw [(twoPoint_risk_eval (τ := 1 / 2) a).2.2 hgt1]; linarith
  ext a; rw [mem_fixedLawBayesOptimality_iff]
  refine ⟨fun ⟨_, hmin⟩ ↦ by_contra fun ha ↦ ?_, fun ha ↦ ⟨Set.mem_univ a, fun a' _ ↦ ?_⟩⟩
  · have hle := hmin 0 (Set.mem_univ 0)
    rw [lintegral_twoPointLaw_checkLoss, lintegral_twoPointLaw_checkLoss,
      hval 0 ⟨le_rfl, zero_le_one⟩] at hle
    exact (not_le_of_gt (hgt a ha)) ((ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle)
  · rw [lintegral_twoPointLaw_checkLoss, lintegral_twoPointLaw_checkLoss, hval a ha]
    by_cases ha' : a' ∈ Set.Icc (0 : ℝ) 1
    · rw [hval a' ha']
    · exact ENNReal.ofReal_le_ofReal (hgt a' ha').le

/-- For $Q = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ and $\tau \in (1/2, 1)$,
$\mathcal{O}_Q(\rho_\tau) = \{1\}$ (`line 453`). -/
theorem fixedLawBayesOptimality_twoPointLaw_gt {τ : ℝ} (hτ_half : 1 / 2 < τ) (hτ1 : τ < 1) :
    fixedLawBayesOptimality twoPointLaw Set.univ
      (quantileCheckLoss Set.univ τ (lt_trans (by norm_num) hτ_half) hτ1) = {1} := by
  have hτ0 : 0 < τ := lt_trans (by norm_num) hτ_half
  refine fixedLawBayesOptimality_eq_singleton_of_lt fun a ha ↦ ?_
  rw [lintegral_twoPointLaw_checkLoss, lintegral_twoPointLaw_checkLoss]
  have hf_lt : (1 / 2 : ℝ) * (checkLoss τ (-1) + checkLoss τ (1 - 1)) <
      (1 / 2 : ℝ) * (checkLoss τ (-a) + checkLoss τ (1 - a)) := by
    rw [(twoPoint_risk_eval (τ := τ) 1).1 ⟨zero_le_one, le_rfl⟩]
    rcases lt_or_ge a 0 with hneg | hnn
    · rw [(twoPoint_risk_eval (τ := τ) a).2.1 hneg]; nlinarith
    · rcases le_or_gt a 1 with hle1 | hgt1
      · rw [(twoPoint_risk_eval (τ := τ) a).1 ⟨hnn, hle1⟩]
        have : a < 1 := lt_of_le_of_ne hle1 ha; nlinarith
      · rw [(twoPoint_risk_eval (τ := τ) a).2.2 hgt1]; nlinarith
  have hpos_a : 0 < (1 / 2 : ℝ) *
      (checkLoss τ (-a) + checkLoss τ (1 - a)) := by
    have hnn1 : 0 ≤ (1 / 2 : ℝ) * (checkLoss τ (-1) + checkLoss τ (1 - 1)) :=
      mul_nonneg (by norm_num) (add_nonneg (checkLoss_nonneg ⟨hτ0.le, hτ1.le⟩ _)
        (checkLoss_nonneg ⟨hτ0.le, hτ1.le⟩ _))
    linarith
  exact (ENNReal.ofReal_lt_ofReal_iff hpos_a).mpr hf_lt

/-- **Section 4.1 two-point non-transitivity counterexample (`lines 449--458`)**: under
$Q = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$, $\mathcal{O}_Q(\rho_{1/4}) = \{0\}$,
$\mathcal{O}_Q(\rho_{1/2}) = [0, 1]$, and $\mathcal{O}_Q(\rho_{3/4}) = \{1\}$. Consequently
$\rho_{1/4}$ and $\rho_{3/4}$ are incompatible, both are compatible with $\rho_{1/2}$, and all
three lie in the same compatibility component of $G_{\mathcal{O}_Q}(\mathscr{L}_{\mathrm{q}})$. -/
theorem two_point_nontransitivity_counterexample :
    let O := fixedLawBayesOptimality twoPointLaw Set.univ
    let L₁ := quantileCheckLoss Set.univ (1 / 4) (by norm_num) (by norm_num)
    let L₂ := quantileCheckLoss Set.univ (1 / 2) (by norm_num) (by norm_num)
    let L₃ := quantileCheckLoss Set.univ (3 / 4) (by norm_num) (by norm_num)
    O L₁ = {0} ∧ O L₂ = Set.Icc (0 : ℝ) 1 ∧ O L₃ = {1} ∧
      ¬ IsCompatible O L₁ L₃ ∧ IsCompatible O L₁ L₂ ∧ IsCompatible O L₂ L₃ ∧
      ∃ c : (compatibilityGraph O (GPLQuantileSpace Set.univ)).ConnectedComponent,
        L₁ ∈ componentSet O (GPLQuantileSpace Set.univ) c ∧
        L₂ ∈ componentSet O (GPLQuantileSpace Set.univ) c ∧
        L₃ ∈ componentSet O (GPLQuantileSpace Set.univ) c := by
  intro O L₁ L₂ L₃
  have h1 : O L₁ = {0} := fixedLawBayesOptimality_twoPointLaw_lt (by norm_num) (by norm_num)
  have h2 : O L₂ = Set.Icc (0 : ℝ) 1 := fixedLawBayesOptimality_twoPointLaw_half
  have h3 : O L₃ = {1} := fixedLawBayesOptimality_twoPointLaw_gt (by norm_num) (by norm_num)
  have hnot13 : ¬ IsCompatible O L₁ L₃ := by
    rw [isCompatible_iff, h1, h3]; rintro ⟨a, ha0, ha1⟩
    rw [Set.mem_singleton_iff] at ha0 ha1; linarith
  have h12 : IsCompatible O L₁ L₂ := by
    rw [isCompatible_iff, h1, h2]; exact ⟨0, Set.mem_singleton 0, le_rfl, zero_le_one⟩
  have h23 : IsCompatible O L₂ L₃ := by
    rw [isCompatible_iff, h2, h3]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, Set.mem_singleton 1⟩
  have hnt : Nontrivial (Set.univ : Set ℝ) :=
    ⟨⟨⟨0, trivial⟩, ⟨1, trivial⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
  have hM1 := quantileCheckLoss_mem_gplQuantileSpace Set.univ (1 / 4) (by norm_num) (by norm_num)
  have hM2 := quantileCheckLoss_mem_gplQuantileSpace Set.univ (1 / 2) (by norm_num) (by norm_num)
  have hM3 := quantileCheckLoss_mem_gplQuantileSpace Set.univ (3 / 4) (by norm_num) (by norm_num)
  have hne12 : (⟨L₁, hM1⟩ : ↥(GPLQuantileSpace Set.univ)) ≠ ⟨L₂, hM2⟩ := fun h ↦ by
    have hlv := congrArg (fun u : ↥(GPLQuantileSpace Set.univ) ↦ gplLevel Set.univ u.1) h
    simp only [L₁, L₂, gplLevel_quantileCheckLoss hnt] at hlv; norm_num at hlv
  have hne23 : (⟨L₂, hM2⟩ : ↥(GPLQuantileSpace Set.univ)) ≠ ⟨L₃, hM3⟩ := fun h ↦ by
    have hlv := congrArg (fun u : ↥(GPLQuantileSpace Set.univ) ↦ gplLevel Set.univ u.1) h
    simp only [L₂, L₃, gplLevel_quantileCheckLoss hnt] at hlv; norm_num at hlv
  have hadj12 : (compatibilityGraph O (GPLQuantileSpace Set.univ)).Adj ⟨L₁, hM1⟩ ⟨L₂, hM2⟩ :=
    compatibilityGraph_adj.mpr ⟨hne12, isCompatible_iff.mp h12⟩
  have hadj23 : (compatibilityGraph O (GPLQuantileSpace Set.univ)).Adj ⟨L₂, hM2⟩ ⟨L₃, hM3⟩ :=
    compatibilityGraph_adj.mpr ⟨hne23, isCompatible_iff.mp h23⟩
  let c := (compatibilityGraph O (GPLQuantileSpace Set.univ)).connectedComponentMk ⟨L₂, hM2⟩
  exact ⟨h1, h2, h3, hnot13, h12, h23, c,
    mem_componentSet_iff.mpr
      ⟨hM1, SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj12⟩,
    mem_componentSet_iff.mpr ⟨hM2, rfl⟩,
    mem_componentSet_iff.mpr
      ⟨hM3, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj23).symm⟩⟩

/-! ### Unconditional non-vacuity witness for Theorem 3.1 -/

private theorem cdf_uniform_Icc_shift (x r : ℝ) :
    ProbabilityTheory.cdf (volume.restrict (Set.Icc x (x + 1))) r = max (min (r - x) 1) 0 := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc x (x + 1))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic r ∩ Set.Icc x (x + 1) = Set.Icc x (min r (x + 1)) := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]; tauto
  rw [hinter, Real.volume_Icc, ENNReal.toReal_ofReal',
    show min r (x + 1) - x = min (r - x) 1 by rw [← min_sub_sub_right]; ring_nf]

private theorem isRegularQuantileLaw_uniform_Icc_shift (x : ℝ) :
    IsRegularQuantileLaw (volume.restrict (Set.Icc x (x + 1))) := by
  refine isRegularQuantileLaw_iff.mpr
    ⟨⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩, Set.Icc x (x + 1),
      Set.ordConnected_Icc,
      by rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty],
      ?_, ?_⟩
  · have hfun : ProbabilityTheory.cdf (volume.restrict (Set.Icc x (x + 1))) =
        fun r : ℝ ↦ max (min (r - x) 1) 0 := funext (cdf_uniform_Icc_shift x)
    rw [hfun]
    exact ((continuous_id.sub continuous_const).min continuous_const).max continuous_const
  · intro u hu v hv huv
    rw [cdf_uniform_Icc_shift x u, cdf_uniform_Icc_shift x v,
      min_eq_left (by linarith [hu.2]), max_eq_left (by linarith [hu.1]),
      min_eq_left (by linarith [hv.2]), max_eq_left (by linarith [hv.1])]
    linarith

/-- Unconditional non-vacuity witness instantiating Theorem 3.1 (`thm_quantile_levels`) on the
nontrivial location-shift uniform posterior family $\Pi_x = \mathrm{Unif}[x, x + 1]$ over
$\mathcal{X} = \mathbb{R}$, $P_X = \mathrm{Unif}[0, 1]$, $\Theta = \mathbb{R}$, and
$\mathscr{D} = \mathrm{Set.univ}$. -/
theorem exists_quantile_levels_witness :
    ∃ (P_X : Measure ℝ) (π_post : ℝ → Measure (Set.univ : Set ℝ))
      (D : Set (DecisionRuleAE P_X ℝ)) (hreg : IsPosteriorQuantileRegular P_X π_post),
      Nontrivial (Set.univ : Set ℝ) ∧ IsProbabilityMeasure P_X ∧
      (∀ τ ∈ Set.Ioo (0 : ℝ) 1,
        (posteriorQuantileRule π_post hreg.measurable_cdf τ).toAE P_X ∈ D) ∧
      (∀ L ∈ GPLQuantileIntegrableSpace P_X π_post,
        posteriorBayesOptimality P_X π_post D L =
          {(posteriorQuantileRule π_post hreg.measurable_cdf (gplLevel Set.univ L)).toAE P_X}) ∧
      IsTotalExclusivityPartition (posteriorBayesOptimality P_X π_post D)
        (GPLQuantileIntegrableSpace P_X π_post)
        (fun τ : Set.Ioo (0 : ℝ) 1 ↦
          GPLQuantileClass Set.univ τ.1 ∩ GPLQuantileIntegrableSpace P_X π_post) ∧
      IsRealizableExclusivityPartition (posteriorBayesOptimality P_X π_post D)
        (GPLQuantileIntegrableSpace P_X π_post)
        (fun τ : Set.Ioo (0 : ℝ) 1 ↦
          GPLQuantileClass Set.univ τ.1 ∩ GPLQuantileIntegrableSpace P_X π_post) := by
  let P_X : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hPX_prob : IsProbabilityMeasure P_X :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  let π_post : ℝ → Measure (Set.univ : Set ℝ) :=
    fun x ↦ (volume.restrict (Set.Icc x (x + 1))).map univEmb
  have hreg : IsPosteriorQuantileRegular P_X π_post := by
    rw [isPosteriorQuantileRegular_iff]
    refine ⟨Eventually.of_forall fun x ↦ ?_, fun r ↦ ?_⟩
    · rw [show (π_post x).map Subtype.val = volume.restrict (Set.Icc x (x + 1)) from
        map_univEmb_val _]
      exact isRegularQuantileLaw_uniform_Icc_shift x
    · have hfun : (fun x : ℝ ↦ (ProbabilityTheory.cdf ((π_post x).map Subtype.val) r : ℝ)) =
          fun x : ℝ ↦ max (min (r - x) 1) 0 := funext fun x ↦ by
        rw [show (π_post x).map Subtype.val = volume.restrict (Set.Icc x (x + 1)) from
          map_univEmb_val _, cdf_uniform_Icc_shift x r]
      rw [hfun]
      exact (((continuous_const.sub continuous_id).min continuous_const).max
        continuous_const).measurable
  have hnt : Nontrivial (Set.univ : Set ℝ) :=
    ⟨⟨⟨0, trivial⟩, ⟨1, trivial⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
  have hD : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      (posteriorQuantileRule π_post hreg.measurable_cdf τ).toAE P_X ∈
        (Set.univ : Set (DecisionRuleAE P_X ℝ)) :=
    fun _ _ ↦ Set.mem_univ _
  obtain ⟨hsing, _, htot, hreal, _⟩ :=
    thm_quantile_levels hnt (IsProbabilityMeasure.ne_zero P_X) hreg hD
  exact ⟨P_X, π_post, Set.univ, hreg, hnt, hPX_prob, hD, hsing, htot, hreal⟩

end Papers.arxiv_2507_12447
