module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Majka, El-Mahdi El-Mhamdi, "The
   Strong, Weak and Benign Goodhart's law. An independence-free and paradigm-agnostic
   formalisation", arXiv:2505.23445 (v2), https://arxiv.org/abs/2505.23445v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Distributions.Exponential.Support
public import TauCeti.Probability.Distributions.Gaussian.Support

import TauCeti.Probability.ConditionalProbability

/-!
# Formal Model and Goodhart–Strathern Regimes

This module formalizes Section 3 (`sec:model`, `model.tex`) and Table 1 (`tab:Def`,
`model.tex:10-23`) of Majka and El-Mhamdi, *The Strong, Weak and Benign Goodhart's law. An
independence-free and paradigm-agnostic formalisation* (`arXiv:2505.23445v2`).

## Main declarations

* `Papers.arxiv_2505_23445.leftEndpoint`, `Papers.arxiv_2505_23445.rightEndpoint`,
  `Papers.arxiv_2505_23445.rightEndpointLeftFilter`: lower and upper support endpoints
  $\underline{\mathfrak{S}}_\mu = \inf \mathfrak{S}(\mu)$ and
  $\overline{\mathfrak{S}}_\mu = \sup \mathfrak{S}(\mu)$ of a Borel measure on $\mathbb{R}$,
  together with characterization lemmas (`leftEndpoint_def`, `coe_le_leftEndpoint_iff`,
  `leftEndpoint_eq_coe_of_support`, `leftEndpoint_eq_bot_of_forall_exists_lt`,
  `rightEndpoint_def`, `coe_lt_rightEndpoint_iff`, `rightEndpoint_le_coe_iff`,
  `rightEndpoint_eq_top_iff`, `rightEndpoint_eq_sSup_support`,
  `rightEndpointLeftFilter_of_eq_top`, `leftEndpoint_gaussianReal_of_ne_zero`,
  `rightEndpoint_gaussianReal_of_ne_zero`, `leftEndpoint_expMeasure`, `rightEndpoint_expMeasure`).
* `Papers.arxiv_2505_23445.condMeasureAbove`, `Papers.arxiv_2505_23445.condExpAbove`,
  `Papers.arxiv_2505_23445.condVarAbove`, `Papers.arxiv_2505_23445.condCovAbove`,
  `Papers.arxiv_2505_23445.condCorrAbove`: conditional measure, expectation, variance,
  covariance, and Pearson correlation on the event $\{M > m\}$, with evaluation API lemmas.
* `Papers.arxiv_2505_23445.NoGoodhart`, `Papers.arxiv_2505_23445.BenignGoodhart`,
  `Papers.arxiv_2505_23445.WeakGoodhart`, `Papers.arxiv_2505_23445.StrongGoodhart`:
  formal predicates corresponding to the four rows of Table 1, together
  with unfolding `_iff` lemmas and basic implication/separation results.

## Source correspondence

* `model.tex`:
  - `model.tex:6` ($\overline{\mathfrak{S}}_X$, $\underline{\mathfrak{S}}_X$):
    `leftEndpoint`, `rightEndpoint`, `rightEndpointLeftFilter`.
  - `model.tex:10-23`: `NoGoodhart`, `BenignGoodhart`, `WeakGoodhart`,
    `StrongGoodhart`.

## Formalization notes

* `model.tex:6` contains a minor reversal typo writing `G = M + \xi` when introducing the model,
  whereas the rest of the paper (`results.tex:9, 52, 141, 165`, `appendix.tex:152, 679, 719`)
  consistently uses `M = G + \xi`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Topology ProbabilityTheory NNReal

namespace Papers.arxiv_2505_23445

section Endpoints

/-- The lower support endpoint $\underline{\mathfrak{S}}_\mu = \inf \mathfrak{S}(\mu)$ in
`EReal` of a Borel measure `μ` on `ℝ`, defined via its topological support `μ.support`. -/
def leftEndpoint (μ : Measure ℝ) : EReal :=
  sInf ((fun x : ℝ ↦ (x : EReal)) '' μ.support)

/-- Definitional unfolding of `leftEndpoint`. -/
theorem leftEndpoint_def (μ : Measure ℝ) :
    leftEndpoint μ = sInf ((fun x : ℝ ↦ (x : EReal)) '' μ.support) := by
  rfl

/-- Characterization of `(x : EReal) ≤ leftEndpoint μ`: every point in `μ.support` is `≥ x`. -/
theorem coe_le_leftEndpoint_iff {μ : Measure ℝ} {x : ℝ} :
    (x : EReal) ≤ leftEndpoint μ ↔ ∀ y ∈ μ.support, x ≤ y := by
  rw [leftEndpoint_def, le_sInf_iff]
  constructor
  · intro h y hy
    exact EReal.coe_le_coe_iff.mp (h (y : EReal) ⟨y, hy, rfl⟩)
  · rintro h _ ⟨y, hy, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (h y hy)

/-- `leftEndpoint μ = (c : EReal)` when `c ∈ μ.support` and `c` is a lower bound of
`μ.support`. -/
theorem leftEndpoint_eq_coe_of_support {μ : Measure ℝ} {c : ℝ}
    (hc : c ∈ μ.support) (hmin : ∀ y ∈ μ.support, c ≤ y) :
    leftEndpoint μ = (c : EReal) := by
  refine le_antisymm ?_ (coe_le_leftEndpoint_iff.mpr hmin)
  rw [leftEndpoint_def]
  exact sInf_le ⟨c, hc, rfl⟩

/-- If for every `x : ℝ` there exists `y ∈ μ.support` with `y < x`, then `leftEndpoint μ = ⊥`. -/
theorem leftEndpoint_eq_bot_of_forall_exists_lt {μ : Measure ℝ}
    (h : ∀ x : ℝ, ∃ y ∈ μ.support, y < x) :
    leftEndpoint μ = ⊥ := by
  induction hz : leftEndpoint μ using EReal.rec with
  | bot => rfl
  | coe x =>
    obtain ⟨y, hy, hyx⟩ := h x
    have hmem : (y : EReal) ∈ (fun u : ℝ ↦ (u : EReal)) '' μ.support := ⟨y, hy, rfl⟩
    have hle : leftEndpoint μ ≤ (y : EReal) := by
      rw [leftEndpoint_def]
      exact sInf_le hmem
    rw [hz, EReal.coe_le_coe_iff] at hle
    exact False.elim (not_le.mpr hyx hle)
  | top =>
    obtain ⟨y, hy, _⟩ := h 0
    have hmem : (y : EReal) ∈ (fun u : ℝ ↦ (u : EReal)) '' μ.support := ⟨y, hy, rfl⟩
    have hle : leftEndpoint μ ≤ (y : EReal) := by
      rw [leftEndpoint_def]
      exact sInf_le hmem
    rw [hz] at hle
    exact False.elim (not_lt.mpr hle (EReal.coe_lt_top y))

/-- The upper support endpoint $\overline{\mathfrak{S}}_\mu$ in `EReal` of a Borel measure `μ`
on `ℝ`, defined as `sup {(x : EReal) | cdf μ x < 1}` (agreeing with `sup 𝔖(μ)` for every
probability measure). -/
def rightEndpoint (μ : Measure ℝ) : EReal :=
  sSup ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | cdf μ x < 1})

/-- Definitional unfolding of `rightEndpoint`. -/
theorem rightEndpoint_def (μ : Measure ℝ) :
    rightEndpoint μ = sSup ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | cdf μ x < 1}) := by
  rfl

/-- Left-neighborhood filter approaching `rightEndpoint μ` strictly from below. -/
def rightEndpointLeftFilter (μ : Measure ℝ) : Filter ℝ :=
  comap ((↑) : ℝ → EReal) (𝓝[<] (rightEndpoint μ))

/-- Definitional unfolding of `rightEndpointLeftFilter`. -/
theorem rightEndpointLeftFilter_def (μ : Measure ℝ) :
    rightEndpointLeftFilter μ = comap ((↑) : ℝ → EReal) (𝓝[<] (rightEndpoint μ)) := by
  rfl

/-- For every Borel measure `μ` on `ℝ`, `⊥ < rightEndpoint μ`. -/
theorem bot_lt_rightEndpoint (μ : Measure ℝ) : ⊥ < rightEndpoint μ := by
  obtain ⟨x, hx⟩ := ((tendsto_cdf_atBot μ).eventually (eventually_lt_nhds (zero_lt_one' ℝ))).exists
  exact lt_sSup_iff.mpr ⟨(x : EReal), ⟨x, hx, rfl⟩, EReal.bot_lt_coe x⟩

/-- For every Borel measure `μ` on `ℝ`, `(x : EReal) < rightEndpoint μ ↔ cdf μ x < 1`. -/
theorem coe_lt_rightEndpoint_iff (μ : Measure ℝ) {x : ℝ} :
    (x : EReal) < rightEndpoint μ ↔ cdf μ x < 1 := by
  rw [rightEndpoint_def, lt_sSup_iff]
  refine ⟨fun ⟨_, ⟨y, hy, rfl⟩, hxy⟩ ↦
      (monotone_cdf μ (EReal.coe_lt_coe_iff.mp hxy).le).trans_lt hy, fun hx ↦ ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (((cdf μ).right_continuous x).eventually (Iio_mem_nhds hx))
  refine ⟨((x + δ / 2 : ℝ) : EReal),
    ⟨x + δ / 2, hsub ⟨?_, le_add_of_nonneg_right (half_pos hδ).le⟩, rfl⟩,
    EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
  linarith

/-- For every Borel measure `μ` on `ℝ`, `rightEndpoint μ ≤ (x : EReal) ↔ cdf μ x = 1`. -/
theorem rightEndpoint_le_coe_iff (μ : Measure ℝ) {x : ℝ} :
    rightEndpoint μ ≤ (x : EReal) ↔ cdf μ x = 1 := by
  rw [← not_lt, coe_lt_rightEndpoint_iff]
  exact ⟨fun h ↦ le_antisymm (cdf_le_one μ x) (not_lt.mp h), fun h ↦ by linarith⟩

/-- For every Borel measure `μ` on `ℝ`, `rightEndpoint μ = ⊤ ↔ ∀ x : ℝ, cdf μ x < 1`. -/
theorem rightEndpoint_eq_top_iff (μ : Measure ℝ) :
    rightEndpoint μ = ⊤ ↔ ∀ x : ℝ, cdf μ x < 1 := by
  refine ⟨fun htop x ↦ (coe_lt_rightEndpoint_iff μ).mp (htop ▸ EReal.coe_lt_top x), fun hlt ↦ ?_⟩
  rw [eq_top_iff]
  refine le_of_forall_lt fun b hb ↦ ?_
  cases b with
  | bot => exact bot_lt_rightEndpoint μ
  | coe x => exact (coe_lt_rightEndpoint_iff μ).mpr (hlt x)
  | top => exact (lt_irrefl _ hb).elim

/-- Characterization of a finite right endpoint `rightEndpoint μ = (c : EReal)`. -/
theorem rightEndpoint_eq_coe_of_cdf {μ : Measure ℝ} {c : ℝ} (hc : cdf μ c = 1)
    (hlt : ∀ x < c, cdf μ x < 1) : rightEndpoint μ = (c : EReal) := by
  refine le_antisymm ((rightEndpoint_le_coe_iff μ).mpr hc) (le_of_forall_lt fun z hz ↦ ?_)
  rcases eq_or_ne z ⊥ with rfl | hbot
  · exact bot_lt_rightEndpoint μ
  · lift z to ℝ using ⟨(hz.trans_le le_top).ne, hbot⟩ with x
    exact (coe_lt_rightEndpoint_iff μ).mpr (hlt x (EReal.coe_lt_coe_iff.mp hz))

/-- When `rightEndpoint μ = ⊤`, `rightEndpointLeftFilter μ` coincides with `Filter.atTop`. -/
theorem rightEndpointLeftFilter_of_eq_top {μ : Measure ℝ} (h : rightEndpoint μ = ⊤) :
    rightEndpointLeftFilter μ = atTop := by
  rw [rightEndpointLeftFilter_def, h]
  have hlt : 𝓝[<] (⊤ : EReal) = 𝓝[≠] (⊤ : EReal) := by
    congr 1; ext z; simp [lt_top_iff_ne_top]
  rw [hlt, EReal.nhdsWithin_top, comap_map EReal.coe_injective]

/-- When `rightEndpoint μ = (x₀ : EReal)` is finite, `rightEndpointLeftFilter μ = 𝓝[<] x₀`. -/
theorem rightEndpointLeftFilter_of_eq_coe {μ : Measure ℝ} {x₀ : ℝ}
    (h : rightEndpoint μ = (x₀ : EReal)) :
    rightEndpointLeftFilter μ = 𝓝[<] x₀ := by
  rw [rightEndpointLeftFilter_def, h, nhdsWithin, nhdsWithin, comap_inf, comap_principal,
    EReal.nhds_coe, comap_map EReal.coe_injective, EReal.preimage_coe_Iio]

/-- For every Borel measure `μ` on `ℝ`, `rightEndpointLeftFilter μ` is nontrivial (`NeBot`). -/
instance neBot_rightEndpointLeftFilter (μ : Measure ℝ) : (rightEndpointLeftFilter μ).NeBot := by
  rcases eq_or_ne (rightEndpoint μ) ⊤ with htop | hntop
  · rw [rightEndpointLeftFilter_of_eq_top htop]; infer_instance
  · lift rightEndpoint μ to ℝ using ⟨hntop, (bot_lt_rightEndpoint μ).ne'⟩ with x₀ hx₀
    rw [rightEndpointLeftFilter_of_eq_coe hx₀.symm]; infer_instance

/-- For every Borel measure `μ` on `ℝ`, `rightEndpointLeftFilter μ` is countably generated. -/
instance isCountablyGenerated_rightEndpointLeftFilter (μ : Measure ℝ) :
    (rightEndpointLeftFilter μ).IsCountablyGenerated := by
  rcases eq_or_ne (rightEndpoint μ) ⊤ with htop | hntop
  · rw [rightEndpointLeftFilter_of_eq_top htop]; infer_instance
  · lift rightEndpoint μ to ℝ using ⟨hntop, (bot_lt_rightEndpoint μ).ne'⟩ with x₀ hx₀
    rw [rightEndpointLeftFilter_of_eq_coe hx₀.symm]; infer_instance

/-- Along `rightEndpointLeftFilter μ`, `cdf μ t < 1` holds eventually. -/
theorem eventually_cdf_lt_one_rightEndpointLeftFilter (μ : Measure ℝ) :
    ∀ᶠ t in rightEndpointLeftFilter μ, cdf μ t < 1 := by
  rw [rightEndpointLeftFilter_def, eventually_comap]
  filter_upwards [self_mem_nhdsWithin] with z hz t rfl
  exact (coe_lt_rightEndpoint_iff μ).mp hz

/-- For any `x₀` strictly below `rightEndpoint μ`, `x₀ < t` holds eventually along
`rightEndpointLeftFilter μ`. -/
theorem eventually_gt_rightEndpointLeftFilter {μ : Measure ℝ} {x₀ : ℝ}
    (hx₀ : (x₀ : EReal) < rightEndpoint μ) :
    ∀ᶠ t in rightEndpointLeftFilter μ, x₀ < t := by
  rw [rightEndpointLeftFilter_def, eventually_comap]
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx₀)] with z hz t rfl
  exact EReal.coe_lt_coe_iff.mp hz

/-- For any Borel probability measure `μ` on `ℝ`, `rightEndpoint μ` agrees with
the topological-support supremum $\overline{\mathfrak{S}}_\mu = \sup \mathfrak{S}(\mu)$. -/
theorem rightEndpoint_eq_sSup_support (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    rightEndpoint μ = sSup ((fun x : ℝ ↦ (x : EReal)) '' μ.support) := by
  have hsupp_ne : μ.support.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hmem : (∅ : Set ℝ) ∈ ae μ := hne ▸ μ.support_mem_ae
    rw [mem_ae_iff, compl_empty, measure_univ] at hmem
    exact one_ne_zero hmem
  have hle_iff : ∀ c : ℝ,
      sSup ((fun x : ℝ ↦ (x : EReal)) '' μ.support) ≤ (c : EReal) ↔
        rightEndpoint μ ≤ (c : EReal) := by
    intro c
    rw [sSup_le_iff, rightEndpoint_le_coe_iff]
    constructor
    · intro h
      refine Measure.cdf_eq_one_of_ae_le μ ?_
      filter_upwards [μ.support_mem_ae] with y hy
      exact EReal.coe_le_coe_iff.mp (h (y : EReal) ⟨y, hy, rfl⟩)
    · intro hcdf b hb
      rcases hb with ⟨y, hy, rfl⟩
      rw [EReal.coe_le_coe_iff]
      by_contra! hcy
      exact absurd (Measure.cdf_lt_one_of_mem_support_of_lt μ hy hcy) (by linarith)
  obtain ⟨y₀, hy₀⟩ := hsupp_ne
  have hbot_sup : (⊥ : EReal) < sSup ((fun x : ℝ ↦ (x : EReal)) '' μ.support) :=
    (EReal.bot_lt_coe y₀).trans_le
      (le_sSup (show (y₀ : EReal) ∈ (fun x : ℝ ↦ (x : EReal)) '' μ.support from ⟨y₀, hy₀, rfl⟩))
  have hbot_re : (⊥ : EReal) < rightEndpoint μ := bot_lt_rightEndpoint μ
  refine le_antisymm ?_ ?_
  · induction hsp : sSup ((fun x : ℝ ↦ (x : EReal)) '' μ.support) using EReal.rec with
    | bot => exact False.elim ((hsp ▸ hbot_sup).false)
    | coe c => exact (hle_iff c).mp (le_of_eq hsp)
    | top => exact le_top
  · induction hre : rightEndpoint μ using EReal.rec with
    | bot => exact False.elim ((hre ▸ hbot_re).false)
    | coe c => exact (hle_iff c).mpr (le_of_eq hre)
    | top => exact le_top

/-- For a Borel measure `μ` on `ℝ` with `rightEndpoint μ = ⊤`, `rightEndpointLeftFilter μ`
equals `Filter.atTop`. -/
theorem rightEndpointLeftFilter_eq_atTop {μ : Measure ℝ} (h : rightEndpoint μ = ⊤) :
    rightEndpointLeftFilter μ = atTop :=
  rightEndpointLeftFilter_of_eq_top h

end Endpoints

section ConditionalStats

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The conditional probability measure `P[| {ω | m < M ω}]` on the optimization event
`M > m`. -/
def condMeasureAbove (P : Measure Ω) (M : Ω → ℝ) (m : ℝ) : Measure Ω :=
  cond P {ω | m < M ω}

/-- Definitional unfolding of `condMeasureAbove`. -/
theorem condMeasureAbove_def (P : Measure Ω) (M : Ω → ℝ) (m : ℝ) :
    condMeasureAbove P M m = cond P {ω | m < M ω} := by
  rfl

/-- When `{ω | m < M ω}` is measurable and has nonzero `P`-measure under a finite measure `P`,
`condMeasureAbove P M m` is a probability measure. -/
theorem isProbabilityMeasure_condMeasureAbove {P : Measure Ω} [IsFiniteMeasure P]
    {M : Ω → ℝ} {m : ℝ} (hm : P {ω | m < M ω} ≠ 0) :
    IsProbabilityMeasure (condMeasureAbove P M m) := by
  rw [condMeasureAbove_def]
  exact cond_isProbabilityMeasure hm

/-- Conditional expectation `E_P[X | M > m]` defined as the Bochner integral against
`cond P {ω | m < M ω}`. -/
def condExpAbove (P : Measure Ω) (X M : Ω → ℝ) (m : ℝ) : ℝ :=
  ∫ ω, X ω ∂condMeasureAbove P M m

/-- Definitional unfolding of `condExpAbove`. -/
theorem condExpAbove_def (P : Measure Ω) (X M : Ω → ℝ) (m : ℝ) :
    condExpAbove P X M m = ∫ ω, X ω ∂cond P {ω | m < M ω} := by
  rfl

/-- Formula expressing `condExpAbove` via `condMeasureAbove`. -/
theorem condExpAbove_eq_integral (P : Measure Ω) (X M : Ω → ℝ) (m : ℝ) :
    condExpAbove P X M m = ∫ ω, X ω ∂condMeasureAbove P M m := by
  rw [condExpAbove_def, condMeasureAbove_def]

/-- Linearity of `condExpAbove` in the observable when both observables are integrable under the
conditional measure. -/
theorem condExpAbove_add {P : Measure Ω} {X Y M : Ω → ℝ} {m : ℝ}
    (hX : Integrable X (condMeasureAbove P M m))
    (hY : Integrable Y (condMeasureAbove P M m)) :
    condExpAbove P (fun ω ↦ X ω + Y ω) M m =
      condExpAbove P X M m + condExpAbove P Y M m := by
  simp only [condExpAbove_eq_integral]
  exact integral_add hX hY

/-- Scalar homogeneity of `condExpAbove`. -/
theorem condExpAbove_const_mul (P : Measure Ω) (c : ℝ) (X M : Ω → ℝ) (m : ℝ) :
    condExpAbove P (fun ω ↦ c * X ω) M m = c * condExpAbove P X M m := by
  simp only [condExpAbove_eq_integral]
  exact integral_const_mul c X

/-- Rewriting `P.real {ω | m < M ω} * condExpAbove P X M m` as a set integral over
`{ω | m < M ω}`. -/
theorem measureReal_mul_condExpAbove {P : Measure Ω} [IsFiniteMeasure P]
    (X M : Ω → ℝ) (m : ℝ) :
    P.real {ω | m < M ω} * condExpAbove P X M m =
      ∫ ω in {ω | m < M ω}, X ω ∂P := by
  rw [condExpAbove_def]
  exact Measure.toNNReal_smul_integral_cond_eq_setIntegral P {ω | m < M ω} X
    (measure_ne_top P _)

/-- Conditional variance `Var_P(X | M > m)`. -/
def condVarAbove (P : Measure Ω) (X M : Ω → ℝ) (m : ℝ) : ℝ :=
  Var[X; condMeasureAbove P M m]

/-- Definitional unfolding of `condVarAbove`. -/
theorem condVarAbove_def (P : Measure Ω) (X M : Ω → ℝ) (m : ℝ) :
    condVarAbove P X M m = Var[X; cond P {ω | m < M ω}] := by
  rfl

/-- Conditional covariance `Cov_P(X, Y | M > m)`. -/
def condCovAbove (P : Measure Ω) (X Y M : Ω → ℝ) (m : ℝ) : ℝ :=
  cov[X, Y; condMeasureAbove P M m]

/-- Definitional unfolding of `condCovAbove`. -/
theorem condCovAbove_def (P : Measure Ω) (X Y M : Ω → ℝ) (m : ℝ) :
    condCovAbove P X Y M m = cov[X, Y; cond P {ω | m < M ω}] := by
  rfl

/-- Conditional Pearson correlation `Corr_P(X, Y | M > m)`. -/
def condCorrAbove (P : Measure Ω) (X Y M : Ω → ℝ) (m : ℝ) : ℝ :=
  pearsonCorr X Y (condMeasureAbove P M m)

/-- Definitional unfolding of `condCorrAbove`. -/
theorem condCorrAbove_def (P : Measure Ω) (X Y M : Ω → ℝ) (m : ℝ) :
    condCorrAbove P X Y M m = pearsonCorr X Y (cond P {ω | m < M ω}) := by
  rfl

/-- Ratio formula `condCorrAbove P X Y M m = condCovAbove P X Y M m /
(√(condVarAbove P X M m) * √(condVarAbove P Y M m))`. -/
theorem condCorrAbove_eq_div (P : Measure Ω) (X Y M : Ω → ℝ) (m : ℝ) :
    condCorrAbove P X Y M m =
      condCovAbove P X Y M m /
        (√(condVarAbove P X M m) * √(condVarAbove P Y M m)) := by
  rw [condCorrAbove_def, pearsonCorr_def, condCovAbove_def, condVarAbove_def,
    condVarAbove_def]

/-- `|condCorrAbove P X Y M m| ≤ 1` whenever both observables are square-integrable under the
conditional measure `condMeasureAbove P M m`. -/
theorem abs_condCorrAbove_le_one {P : Measure Ω} {X Y M : Ω → ℝ} {m : ℝ}
    (hX : MemLp X 2 (condMeasureAbove P M m))
    (hY : MemLp Y 2 (condMeasureAbove P M m)) :
    |condCorrAbove P X Y M m| ≤ 1 := by
  have _ : IsFiniteMeasure (condMeasureAbove P M m) := by
    rw [condMeasureAbove_def]
    infer_instance
  rw [condCorrAbove_def, ← condMeasureAbove_def]
  exact abs_pearsonCorr_le_one hX hY

end ConditionalStats

section GoodhartRegimes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **No Goodhart's law** (Table 1,  in `model.tex:14`): there exists a threshold
`m₀` in the support of `M` strictly below `rightEndpoint (P.map M)` such that
`Corr(G, M | M > m) > 0` holds for all `m` with `m₀ < m` and
`(m : EReal) < rightEndpoint (P.map M)`, and `E[G | M > m]` converges in `EReal` to
`rightEndpoint (P.map G)` as `m` approaches `rightEndpoint (P.map M)` from below. -/
def NoGoodhart (P : Measure Ω) (G M : Ω → ℝ) : Prop :=
  (∃ m₀ ∈ (P.map M).support, (m₀ : EReal) < rightEndpoint (P.map M) ∧
      ∀ m : ℝ, m₀ < m → (m : EReal) < rightEndpoint (P.map M) →
        0 < condCorrAbove P G M M m) ∧
    Tendsto (fun m ↦ (condExpAbove P G M m : EReal))
      (rightEndpointLeftFilter (P.map M)) (𝓝 (rightEndpoint (P.map G)))

/-- Unfolding characterization of `NoGoodhart`. -/
@[simp, grind =]
theorem noGoodhart_iff {P : Measure Ω} {G M : Ω → ℝ} :
    NoGoodhart P G M ↔
      (∃ m₀ ∈ (P.map M).support, (m₀ : EReal) < rightEndpoint (P.map M) ∧
          ∀ m : ℝ, m₀ < m → (m : EReal) < rightEndpoint (P.map M) →
            0 < condCorrAbove P G M M m) ∧
        Tendsto (fun m ↦ (condExpAbove P G M m : EReal))
          (rightEndpointLeftFilter (P.map M)) (𝓝 (rightEndpoint (P.map G))) :=
  Iff.rfl

/-- Characterization of `NoGoodhart` when `rightEndpoint (P.map M) = ⊤`. -/
theorem noGoodhart_iff_of_rightEndpoint_eq_top {P : Measure Ω} {G M : Ω → ℝ}
    (hMtop : rightEndpoint (P.map M) = ⊤) :
    NoGoodhart P G M ↔
      (∃ m₀ ∈ (P.map M).support, ∀ m : ℝ, m₀ < m → 0 < condCorrAbove P G M M m) ∧
        Tendsto (fun m ↦ (condExpAbove P G M m : EReal))
          atTop (𝓝 (rightEndpoint (P.map G))) := by
  rw [noGoodhart_iff, rightEndpointLeftFilter_of_eq_top hMtop, hMtop]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨m₀, hm₀, _, hall⟩
    exact ⟨m₀, hm₀, fun m hm ↦ hall m hm (EReal.coe_lt_top m)⟩
  · rintro ⟨m₀, hm₀, hall⟩
    exact ⟨m₀, hm₀, EReal.coe_lt_top m₀, fun m hm _ ↦ hall m hm⟩

/-- **Benign Goodhart's law** (Table 1,  in `model.tex:15-16`): as `m` approaches
`rightEndpoint (P.map M)` from below, `Corr(G, M | M > m) → 0` while `E[G | M > m]` still
converges in `EReal` to the upper support endpoint `rightEndpoint (P.map G)`. -/
def BenignGoodhart (P : Measure Ω) (G M : Ω → ℝ) : Prop :=
  Tendsto (fun m ↦ condCorrAbove P G M M m) (rightEndpointLeftFilter (P.map M)) (𝓝 0) ∧
    Tendsto (fun m ↦ (condExpAbove P G M m : EReal))
      (rightEndpointLeftFilter (P.map M)) (𝓝 (rightEndpoint (P.map G)))

/-- Unfolding characterization of `BenignGoodhart`. -/
@[simp, grind =]
theorem benignGoodhart_iff {P : Measure Ω} {G M : Ω → ℝ} :
    BenignGoodhart P G M ↔
      Tendsto (fun m ↦ condCorrAbove P G M M m) (rightEndpointLeftFilter (P.map M)) (𝓝 0) ∧
        Tendsto (fun m ↦ (condExpAbove P G M m : EReal))
          (rightEndpointLeftFilter (P.map M)) (𝓝 (rightEndpoint (P.map G))) :=
  Iff.rfl

/-- **Weak Goodhart's law** (Table 1,  in `model.tex:17-18`): there exist
`l ∈ (P.map G).support` strictly below `rightEndpoint (P.map G)` and `m₀ ∈ (P.map M).support`
strictly below `rightEndpoint (P.map M)` such that `E[G | M > m] < l` for all `m` with `m₀ < m`
and `(m : EReal) < rightEndpoint (P.map M)`. -/
def WeakGoodhart (P : Measure Ω) (G M : Ω → ℝ) : Prop :=
  ∃ l ∈ (P.map G).support, (l : EReal) < rightEndpoint (P.map G) ∧
    ∃ m₀ ∈ (P.map M).support, (m₀ : EReal) < rightEndpoint (P.map M) ∧
      ∀ m : ℝ, m₀ < m → (m : EReal) < rightEndpoint (P.map M) → condExpAbove P G M m < l

/-- Unfolding characterization of `WeakGoodhart`. -/
@[simp, grind =]
theorem weakGoodhart_iff {P : Measure Ω} {G M : Ω → ℝ} :
    WeakGoodhart P G M ↔
      ∃ l ∈ (P.map G).support, (l : EReal) < rightEndpoint (P.map G) ∧
        ∃ m₀ ∈ (P.map M).support, (m₀ : EReal) < rightEndpoint (P.map M) ∧
          ∀ m : ℝ, m₀ < m → (m : EReal) < rightEndpoint (P.map M) → condExpAbove P G M m < l :=
  Iff.rfl

/-- Characterization of `WeakGoodhart` when `rightEndpoint (P.map M) = ⊤`. -/
theorem weakGoodhart_iff_of_rightEndpoint_eq_top {P : Measure Ω} {G M : Ω → ℝ}
    (hMtop : rightEndpoint (P.map M) = ⊤) :
    WeakGoodhart P G M ↔
      ∃ l ∈ (P.map G).support, (l : EReal) < rightEndpoint (P.map G) ∧
        ∃ m₀ ∈ (P.map M).support, ∀ m : ℝ, m₀ < m → condExpAbove P G M m < l := by
  rw [weakGoodhart_iff, hMtop]
  refine exists_congr fun l ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨m₀, hm₀, _, hall⟩
    exact ⟨m₀, hm₀, fun m hm ↦ hall m hm (EReal.coe_lt_top m)⟩
  · rintro ⟨m₀, hm₀, hall⟩
    exact ⟨m₀, hm₀, EReal.coe_lt_top m₀, fun m hm _ ↦ hall m hm⟩

/-- **Strong Goodhart's law** (Table 1,  in `model.tex:19`): as `m` approaches
`rightEndpoint (P.map M)` from below, `E[G | M > m]` converges in `EReal` to the lower support
endpoint `leftEndpoint (P.map G)`. -/
def StrongGoodhart (P : Measure Ω) (G M : Ω → ℝ) : Prop :=
  Tendsto (fun m ↦ (condExpAbove P G M m : EReal))
    (rightEndpointLeftFilter (P.map M)) (𝓝 (leftEndpoint (P.map G)))

/-- Unfolding characterization of `StrongGoodhart`. -/
@[simp, grind =]
theorem strongGoodhart_iff {P : Measure Ω} {G M : Ω → ℝ} :
    StrongGoodhart P G M ↔
      Tendsto (fun m ↦ (condExpAbove P G M m : EReal))
        (rightEndpointLeftFilter (P.map M)) (𝓝 (leftEndpoint (P.map G))) :=
  Iff.rfl

private lemma exists_mem_support_ge_of_rightEndpoint_eq_top {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h : rightEndpoint μ = ⊤) (R : ℝ) :
    ∃ m₀ ∈ μ.support, R ≤ m₀ := by
  by_contra! hlt
  have hcdf : cdf μ R = 1 := by
    refine Measure.cdf_eq_one_of_ae_le μ ?_
    filter_upwards [μ.support_mem_ae] with y hy
    exact (hlt y hy).le
  have hle := (rightEndpoint_le_coe_iff μ).mpr hcdf
  rw [h] at hle
  exact absurd (EReal.coe_lt_top R) (not_lt.mpr hle)

/-- `StrongGoodhart` implies `WeakGoodhart` whenever `P.map M` is a probability measure with
`rightEndpoint (P.map M) = ⊤` and there exists `l ∈ (P.map G).support` strictly between
`leftEndpoint (P.map G)` and `rightEndpoint (P.map G)`. -/
theorem StrongGoodhart.weakGoodhart_of_rightEndpoint_eq_top {P : Measure Ω} {G M : Ω → ℝ}
    [IsProbabilityMeasure (P.map M)] (hs : StrongGoodhart P G M)
    (hMtop : rightEndpoint (P.map M) = ⊤) {l : ℝ} (hl_supp : l ∈ (P.map G).support)
    (hl_gt : leftEndpoint (P.map G) < (l : EReal))
    (hl_lt : (l : EReal) < rightEndpoint (P.map G)) :
    WeakGoodhart P G M := by
  rw [weakGoodhart_iff_of_rightEndpoint_eq_top hMtop]
  rw [strongGoodhart_iff, rightEndpointLeftFilter_of_eq_top hMtop] at hs
  have hev : ∀ᶠ m : ℝ in atTop, (condExpAbove P G M m : EReal) < (l : EReal) :=
    hs.eventually (Iio_mem_nhds hl_gt)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hev
  obtain ⟨m₀, hm₀, hm₀R⟩ := exists_mem_support_ge_of_rightEndpoint_eq_top hMtop R
  refine ⟨l, hl_supp, hl_lt, m₀, hm₀, fun m hm ↦ ?_⟩
  exact EReal.coe_lt_coe_iff.mp (hR m (hm₀R.trans hm.le))

/-- `BenignGoodhart` implies `¬ WeakGoodhart` when `rightEndpoint (P.map G) = ⊤`: conditional
expectation cannot stay bounded below `l` while tending to `+∞` along
`rightEndpointLeftFilter (P.map M)`. -/
theorem BenignGoodhart.not_weakGoodhart_of_rightEndpoint_eq_top {P : Measure Ω} {G M : Ω → ℝ}
    (hb : BenignGoodhart P G M) (hGtop : rightEndpoint (P.map G) = ⊤) :
    ¬ WeakGoodhart P G M := by
  intro hw
  rw [benignGoodhart_iff, hGtop] at hb
  rw [weakGoodhart_iff] at hw
  obtain ⟨l, _, _, m₀, _, hm₀_lt, hm₀⟩ := hw
  have hev₁ : ∀ᶠ m : ℝ in rightEndpointLeftFilter (P.map M),
      (l : EReal) < (condExpAbove P G M m : EReal) :=
    hb.2.eventually (Ioi_mem_nhds (EReal.coe_lt_top l))
  have hev₂ : ∀ᶠ m : ℝ in rightEndpointLeftFilter (P.map M), m₀ < m :=
    eventually_gt_rightEndpointLeftFilter hm₀_lt
  have hev₃ : ∀ᶠ m : ℝ in rightEndpointLeftFilter (P.map M),
      (m : EReal) < rightEndpoint (P.map M) := by
    filter_upwards [eventually_cdf_lt_one_rightEndpointLeftFilter (P.map M)] with m hm
    exact (coe_lt_rightEndpoint_iff (P.map M)).mpr hm
  obtain ⟨m, hm₁, hm₂, hm₃⟩ := (hev₁.and (hev₂.and hev₃)).exists
  have hlt := hm₀ m hm₂ hm₃
  exact not_lt.mpr (EReal.coe_lt_coe_iff.mp hm₁).le hlt

end GoodhartRegimes

section StandardEndpoints

/-- A nondegenerate Gaussian law `gaussianReal m v` (`v ≠ 0`) has `leftEndpoint = ⊥`. -/
theorem leftEndpoint_gaussianReal_of_ne_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    leftEndpoint (gaussianReal m v) = ⊥ := by
  refine leftEndpoint_eq_bot_of_forall_exists_lt fun x ↦ ⟨x - 1, ?_, by linarith⟩
  simp [support_gaussianReal, hv]

/-- A nondegenerate Gaussian law `gaussianReal m v` (`v ≠ 0`) has `rightEndpoint = ⊤`. -/
theorem rightEndpoint_gaussianReal_of_ne_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    rightEndpoint (gaussianReal m v) = ⊤ :=
  (rightEndpoint_eq_top_iff _).mpr fun x ↦ cdf_gaussianReal_lt_one m hv x

/-- A positive-rate exponential law `expMeasure r` has `leftEndpoint = 0`. -/
theorem leftEndpoint_expMeasure {r : ℝ} (hr : 0 < r) :
    leftEndpoint (expMeasure r) = (0 : EReal) := by
  refine leftEndpoint_eq_coe_of_support ?_ fun y hy ↦ ?_
  · rw [support_expMeasure hr]
    exact le_rfl
  · rw [support_expMeasure hr] at hy
    exact hy

/-- A positive-rate exponential law `expMeasure r` has `rightEndpoint = ⊤`. -/
theorem rightEndpoint_expMeasure {r : ℝ} (hr : 0 < r) :
    rightEndpoint (expMeasure r) = ⊤ :=
  (rightEndpoint_eq_top_iff _).mpr fun x ↦ cdf_expMeasure_lt_one hr x

/-- Benchmark witness for `NoGoodhart`: when the proxy equals the goal without discrepancy
(`G = M = id`) under `expMeasure 1`, `NoGoodhart (expMeasure 1) id id` holds. -/
theorem noGoodhart_id_expMeasure : NoGoodhart (expMeasure 1) id id := by
  have hpos1 : (0 : ℝ) < 1 := zero_lt_one
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure hpos1
  have hmap : (expMeasure 1).map (id : ℝ → ℝ) = expMeasure 1 := Measure.map_id
  have htop : rightEndpoint ((expMeasure 1).map (id : ℝ → ℝ)) = ⊤ := by
    rw [hmap]
    exact rightEndpoint_expMeasure hpos1
  rw [noGoodhart_iff_of_rightEndpoint_eq_top htop, hmap, rightEndpoint_expMeasure hpos1]
  refine ⟨⟨0, ?_, fun m hm ↦ ?_⟩, ?_⟩
  · rw [support_expMeasure hpos1]
    exact le_rfl
  · have hshift : (cond (expMeasure 1) (Ioi m)).map (fun x ↦ x - m) = expMeasure 1 :=
      map_sub_cond_expMeasure hpos1 hm.le
    have _ : IsProbabilityMeasure (cond (expMeasure 1) (Ioi m)) := by
      refine cond_isProbabilityMeasure ?_
      rw [measure_Ioi_expMeasure hpos1]
      simp only [hm.le, ↓reduceIte, one_mul, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    have haemeas : AEMeasurable (fun x : ℝ ↦ x - m) (cond (expMeasure 1) (Ioi m)) := by fun_prop
    have hmem : MemLp (id : ℝ → ℝ) 2 (cond (expMeasure 1) (Ioi m)) := by
      have hmem_sub : MemLp (fun x : ℝ ↦ x - m) 2 (cond (expMeasure 1) (Ioi m)) := by
        have h1 : MemLp (id : ℝ → ℝ) 2 ((cond (expMeasure 1) (Ioi m)).map (fun x ↦ x - m)) := by
          rw [hshift]
          exact memLp_id_expMeasure hpos1
        exact (memLp_map_measure_iff h1.aestronglyMeasurable haemeas).mp h1
      have hconst : MemLp (fun _ : ℝ ↦ m) 2 (cond (expMeasure 1) (Ioi m)) := memLp_const m
      have hsum := hmem_sub.add hconst
      have heq : (fun x : ℝ ↦ x - m) + (fun _ : ℝ ↦ m) = (id : ℝ → ℝ) := by
        ext x; simp
      rwa [heq] at hsum
    have hvar_pos : 0 < Var[id; cond (expMeasure 1) (Ioi m)] := by
      have hvar_sub : Var[fun x : ℝ ↦ x - m; cond (expMeasure 1) (Ioi m)] = 1 := by
        have h1 : Var[id; (cond (expMeasure 1) (Ioi m)).map (fun x ↦ x - m)] = 1 := by
          rw [hshift, variance_id_expMeasure hpos1]
          norm_num
        rw [variance_map aemeasurable_id haemeas] at h1
        exact h1
      have hvar_eq : Var[fun x : ℝ ↦ x + (-m); cond (expMeasure 1) (Ioi m)] =
          Var[id; cond (expMeasure 1) (Ioi m)] :=
        variance_add_const hmem.aestronglyMeasurable (-m)
      have hsub_eq : (fun x : ℝ ↦ x - m) = fun x : ℝ ↦ x + (-m) := by
        ext x; ring
      rw [hsub_eq, hvar_eq] at hvar_sub
      linarith
    rw [condCorrAbove_def, show {ω : ℝ | m < id ω} = Ioi m from rfl,
      pearsonCorr_self hmem hvar_pos]
    exact zero_lt_one
  · refine EReal.tendsto_nhds_top_iff_real.mpr fun B ↦ ?_
    refine eventually_atTop.mpr ⟨max 0 B, fun m hm ↦ ?_⟩
    have hm0 : 0 ≤ m := (le_max_left 0 B).trans hm
    have hmB : B ≤ m := (le_max_right 0 B).trans hm
    have hshift : (cond (expMeasure 1) (Ioi m)).map (fun x ↦ x - m) = expMeasure 1 :=
      map_sub_cond_expMeasure hpos1 hm0
    have _ : IsProbabilityMeasure (cond (expMeasure 1) (Ioi m)) := by
      refine cond_isProbabilityMeasure ?_
      rw [measure_Ioi_expMeasure hpos1]
      simp only [hm0, ↓reduceIte, one_mul, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    have haemeas : AEMeasurable (fun x : ℝ ↦ x - m) (cond (expMeasure 1) (Ioi m)) := by fun_prop
    have hint_sub : Integrable (fun x : ℝ ↦ x - m) (cond (expMeasure 1) (Ioi m)) := by
      have h1 : Integrable (id : ℝ → ℝ) ((cond (expMeasure 1) (Ioi m)).map (fun x ↦ x - m)) := by
        rw [hshift]
        exact (memLp_id_expMeasure hpos1).integrable one_le_two
      exact (integrable_map_measure h1.aestronglyMeasurable haemeas).mp h1
    have hmean_sub : ∫ x, (x - m) ∂cond (expMeasure 1) (Ioi m) = 1 := by
      have h1 : ∫ x, x ∂((cond (expMeasure 1) (Ioi m)).map (fun x ↦ x - m)) = 1 := by
        rw [hshift, integral_id_expMeasure hpos1, inv_one]
      exact (integral_map haemeas aestronglyMeasurable_id).symm.trans h1
    have hmean : condExpAbove (expMeasure 1) id id m = m + 1 := by
      rw [condExpAbove_def, show {ω : ℝ | m < id ω} = Ioi m from rfl]
      rw [show (∫ ω, id ω ∂cond (expMeasure 1) (Ioi m)) =
          ∫ x, ((x - m) + m) ∂cond (expMeasure 1) (Ioi m) by simp,
        integral_add hint_sub (integrable_const m), hmean_sub, integral_const,
        probReal_univ, one_smul, add_comm]
    rw [hmean, EReal.coe_lt_coe_iff]
    linarith

end StandardEndpoints

end Papers.arxiv_2505_23445

end
