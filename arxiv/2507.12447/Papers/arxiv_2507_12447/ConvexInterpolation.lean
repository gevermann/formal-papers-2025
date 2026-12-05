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

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2507_12447.Exclusivity
public import Papers.arxiv_2507_12447.Setup
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.IntermediateValue

/-!
# Convex Interpolation of Loss Functions

Section 4.3 (`\label{subsec:convexity}`, Assumption 3 `\label{ass:endpoints}`, Theorem 4
`\label{thm:convexity}`, and the Section 4.3 remarks and counterexamples) of Halkiewicz
(`arXiv:2507.12447v5`, `metrika-manuscript.tex`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): `bayesObj`, `interpSegment`,
`IsRegularInterpolationEndpoints`, `interpMin`, continuity `continuousOn_interpMin`, uncountable
image `uncountable_image_interpMin`, singleton fixed-law Bayes optimality and compatibility
components on the segment (`fixedLawBayesOptimality_interpSegment`,
`uncountable_compatibilityComponents_interpSegment`, `not_countable_optimal_acts_interpSegment`),
unconditional non-vacuity witness `exists_convex_interpolation_witness`, non-injectivity example
`convex_interpolation_not_injective_example`, and non-uniqueness collapse example
`convex_interpolation_without_uniqueness_collapses`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Cardinal

namespace Papers.arxiv_2507_12447

/-! ### Fixed-law expected loss, convex segment, and Assumption 3 (`\label{ass:endpoints}`) -/

section FixedLawObjective

variable {Θ E : Type*} [MeasurableSpace Θ] [MeasurableSpace E] [TopologicalSpace E]

/-- Fixed-law Bayes objective $B_L(a) := \int_\Theta L(\theta, a)\, Q(d\theta)$
(`\label{subsec:convexity}`). -/
noncomputable def bayesObj (Q : Measure Θ) (L : Loss Θ E) (a : E) : ℝ :=
  ∫ θ, L θ a ∂Q

theorem bayesObj_def (Q : Measure Θ) (L : Loss Θ E) (a : E) :
    bayesObj Q L a = ∫ θ, L θ a ∂Q := by
  unfold bayesObj; rfl

theorem bayesObj_nonneg (Q : Measure Θ) (L : Loss Θ E) (a : E) :
    0 ≤ bayesObj Q L a := by
  rw [bayesObj_def]
  exact integral_nonneg fun θ ↦ L.nonneg θ a

theorem integrable_convexComb {Q : Measure Θ} {L₀ L₁ : Loss Θ E} {a : E}
    (h₀ : Integrable (fun θ ↦ L₀ θ a) Q) (h₁ : Integrable (fun θ ↦ L₁ θ a) Q)
    (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    Integrable (fun θ ↦ Loss.convexComb α hα₀ hα₁ L₀ L₁ θ a) Q := by
  have hfun : (fun θ ↦ Loss.convexComb α hα₀ hα₁ L₀ L₁ θ a) =
      fun θ ↦ (1 - α) * L₀ θ a + α * L₁ θ a := by
    ext θ; simp only [Loss.convexComb_apply]
  rw [hfun]
  exact (h₀.const_mul (1 - α)).add (h₁.const_mul α)

theorem bayesObj_convexComb {Q : Measure Θ} {L₀ L₁ : Loss Θ E} {a : E}
    (h₀ : Integrable (fun θ ↦ L₀ θ a) Q) (h₁ : Integrable (fun θ ↦ L₁ θ a) Q)
    (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    bayesObj Q (Loss.convexComb α hα₀ hα₁ L₀ L₁) a =
      (1 - α) * bayesObj Q L₀ a + α * bayesObj Q L₁ a := by
  rw [bayesObj_def, bayesObj_def, bayesObj_def]
  have hfun : (fun θ ↦ Loss.convexComb α hα₀ hα₁ L₀ L₁ θ a) =
      fun θ ↦ (1 - α) * L₀ θ a + α * L₁ θ a := by
    ext θ; simp only [Loss.convexComb_apply]
  rw [hfun, integral_add (h₀.const_mul (1 - α)) (h₁.const_mul α),
    integral_const_mul, integral_const_mul]

theorem mem_fixedLawBayesOptimality_iff_isMinOn {Q : Measure Θ} {S : Set E}
    {L : Loss Θ E} (hint : ∀ a ∈ S, Integrable (fun θ ↦ L θ a) Q) {a : E} :
    a ∈ fixedLawBayesOptimality Q S L ↔ a ∈ S ∧ IsMinOn (bayesObj Q L) S a := by
  rw [mem_fixedLawBayesOptimality_iff, isMinOn_iff]
  refine and_congr_right fun ha ↦ forall₂_congr fun a' ha' ↦ ?_
  have hl : (∫⁻ θ, ENNReal.ofReal (L θ a) ∂Q) = ENNReal.ofReal (bayesObj Q L a) := by
    rw [bayesObj_def, ofReal_integral_eq_lintegral_ofReal (hint a ha)
      (Filter.Eventually.of_forall fun θ ↦ L.nonneg θ a)]
  have hr : (∫⁻ θ, ENNReal.ofReal (L θ a') ∂Q) = ENNReal.ofReal (bayesObj Q L a') := by
    rw [bayesObj_def, ofReal_integral_eq_lintegral_ofReal (hint a' ha')
      (Filter.Eventually.of_forall fun θ ↦ L.nonneg θ a')]
  rw [hl, hr, ENNReal.ofReal_le_ofReal_iff (bayesObj_nonneg Q L a')]

/-- The convex interpolation segment $\mathcal{S} := \{L_\alpha : \alpha \in [0, 1]\}$ joining
$L_0$ and $L_1$ (`\label{thm:convexity}`). -/
def interpSegment (L₀ L₁ : Loss Θ E) : Set (Loss Θ E) :=
  {L | ∃ (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1), L = Loss.convexComb α hα₀ hα₁ L₀ L₁}

@[simp]
theorem mem_interpSegment_iff {L₀ L₁ L : Loss Θ E} :
    L ∈ interpSegment L₀ L₁ ↔
      ∃ (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1), L = Loss.convexComb α hα₀ hα₁ L₀ L₁ := by
  unfold interpSegment; rfl

private theorem convexComb_zero_eq (L₀ L₁ : Loss Θ E) :
    Loss.convexComb 0 le_rfl zero_le_one L₀ L₁ = L₀ := by
  ext θ a
  simp

private theorem convexComb_one_eq (L₀ L₁ : Loss Θ E) :
    Loss.convexComb 1 zero_le_one le_rfl L₀ L₁ = L₁ := by
  ext θ a
  simp

end FixedLawObjective

/-- Assumption 3 (`\label{ass:endpoints}`, Regular endpoint risks): on a closed nonempty action
set $\mathcal{A}$ in a finite-dimensional normed space $E$, the endpoint objectives $B_{L_0}$ and
$B_{L_1}$ are finite, continuous, and coercive on $\mathcal{A}$, every convex combination
$L_\alpha = (1-\alpha)L_0 + \alpha L_1$ ($\alpha \in [0, 1]$) has a unique minimizer on
$\mathcal{A}$, and the endpoint minimizers are distinct. -/
structure IsRegularInterpolationEndpoints {Θ E : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Q : Measure Θ) (𝒜 : Set E) (L₀ L₁ : Loss Θ E) : Prop where
  closed_act : IsClosed 𝒜
  nonempty_act : 𝒜.Nonempty
  integrable_left : ∀ a ∈ 𝒜, Integrable (fun θ ↦ L₀ θ a) Q
  integrable_right : ∀ a ∈ 𝒜, Integrable (fun θ ↦ L₁ θ a) Q
  continuousOn_left : ContinuousOn (bayesObj Q L₀) 𝒜
  continuousOn_right : ContinuousOn (bayesObj Q L₁) 𝒜
  coercive_left : ∀ M : ℝ, ∃ R : ℝ, ∀ a ∈ 𝒜, R ≤ ‖a‖ → M ≤ bayesObj Q L₀ a
  coercive_right : ∀ M : ℝ, ∃ R : ℝ, ∀ a ∈ 𝒜, R ≤ ‖a‖ → M ≤ bayesObj Q L₁ a
  unique_min : ∀ (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1),
    ∃! a : E, a ∈ 𝒜 ∧ IsMinOn (bayesObj Q (Loss.convexComb α hα₀ hα₁ L₀ L₁)) 𝒜 a
  distinct_endpoints : ∀ a₀ ∈ 𝒜, IsMinOn (bayesObj Q L₀) 𝒜 a₀ →
    ∀ a₁ ∈ 𝒜, IsMinOn (bayesObj Q L₁) 𝒜 a₁ → a₀ ≠ a₁

/-! ### Unique minimizer path $a^*(\alpha)$, continuity, and Theorem 4 (`\label{thm:convexity}`) -/

section ConvexInterpolationTheorem

variable {Θ E : Type*} [MeasurableSpace Θ]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {Q : Measure Θ} {𝒜 : Set E} {L₀ L₁ : Loss Θ E}

/-- The unique Bayes act path $a^* : \mathbb{R} \to E$ induced by Assumption 3 on $[0, 1]$
(`0` outside $[0, 1]$). -/
noncomputable def interpMin (h : IsRegularInterpolationEndpoints Q 𝒜 L₀ L₁) (α : ℝ) : E :=
  if hα : α ∈ Set.Icc (0 : ℝ) 1 then
    (h.unique_min α hα.1 hα.2).choose
  else
    0

theorem interpMin_mem (h : IsRegularInterpolationEndpoints Q 𝒜 L₀ L₁)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : interpMin h α ∈ 𝒜 := by
  unfold interpMin
  split_ifs
  exact (h.unique_min α hα.1 hα.2).choose_spec.1.1

theorem interpMin_isMinOn (h : IsRegularInterpolationEndpoints Q 𝒜 L₀ L₁)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    IsMinOn (bayesObj Q (Loss.convexComb α hα₀ hα₁ L₀ L₁)) 𝒜 (interpMin h α) := by
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα₀, hα₁⟩
  unfold interpMin
  split_ifs
  exact (h.unique_min α hα₀ hα₁).choose_spec.1.2

theorem eq_interpMin_of_isMinOn (h : IsRegularInterpolationEndpoints Q 𝒜 L₀ L₁)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {a : E} (ha : a ∈ 𝒜)
    (hmin : IsMinOn (bayesObj Q (Loss.convexComb α hα₀ hα₁ L₀ L₁)) 𝒜 a) :
    a = interpMin h α := by
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα₀, hα₁⟩
  unfold interpMin
  split_ifs
  exact (h.unique_min α hα₀ hα₁).choose_spec.2 a ⟨ha, hmin⟩

theorem interpMin_zero_ne_one (h : IsRegularInterpolationEndpoints Q 𝒜 L₀ L₁) :
    interpMin h 0 ≠ interpMin h 1 := by
  have hmem0 : interpMin h 0 ∈ 𝒜 := interpMin_mem h ⟨le_rfl, zero_le_one⟩
  have hmem1 : interpMin h 1 ∈ 𝒜 := interpMin_mem h ⟨zero_le_one, le_rfl⟩
  have hmin0 : IsMinOn (bayesObj Q L₀) 𝒜 (interpMin h 0) := by
    simpa only [convexComb_zero_eq] using interpMin_isMinOn h le_rfl zero_le_one
  have hmin1 : IsMinOn (bayesObj Q L₁) 𝒜 (interpMin h 1) := by
    simpa only [convexComb_one_eq] using interpMin_isMinOn h zero_le_one le_rfl
  exact h.distinct_endpoints (interpMin h 0) hmem0 hmin0 (interpMin h 1) hmem1 hmin1

private theorem inf_comap_neBot_of_mapClusterPt {X Y : Type*} [TopologicalSpace X]
    {F : Filter Y} {u : Y → X} {x : X} (hx : MapClusterPt x F u) :
    NeBot (F ⊓ Filter.comap u (𝓝 x)) := by
  have hne : NeBot (𝓝 x ⊓ Filter.map u F) := ClusterPt.neBot hx
  refine Filter.neBot_iff.mpr fun hbot ↦ ?_
  have hempty : (∅ : Set Y) ∈ F ⊓ Filter.comap u (𝓝 x) := hbot ▸ Filter.empty_mem_iff_bot.mpr rfl
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_inf_iff.mp hempty
  obtain ⟨w, hw, hwt⟩ := Filter.mem_comap.mp ht
  have hs_compl : s ⊆ u ⁻¹' wᶜ := fun y hy hwy ↦ by
    have hmem : y ∈ s ∩ t := ⟨hy, hwt hwy⟩
    rw [← hst] at hmem
    exact hmem
  have hwc : wᶜ ∈ Filter.map u F := Filter.mem_map.mpr (Filter.mem_of_superset hs hs_compl)
  have hempty' : (∅ : Set X) ∈ 𝓝 x ⊓ Filter.map u F :=
    Filter.mem_inf_iff.mpr ⟨w, hw, wᶜ, hwc, (Set.inter_compl_self w).symm⟩
  exact hne.ne (Filter.empty_mem_iff_bot.mp hempty')

/-- Continuity of the Bayes act curve $\alpha \mapsto a^*(\alpha)$ on $[0, 1]$
(`\label{thm:convexity}`). -/
theorem continuousOn_interpMin (h : IsRegularInterpolationEndpoints Q 𝒜 L₀ L₁) :
    ContinuousOn (interpMin h) (Set.Icc (0 : ℝ) 1) := by
  let aStar := interpMin h
  let a₀ : E := aStar 0
  have ha₀ : a₀ ∈ 𝒜 := interpMin_mem h ⟨le_rfl, zero_le_one⟩
  let M₀ : ℝ := max (bayesObj Q L₀ a₀) (bayesObj Q L₁ a₀)
  let M : ℝ := M₀ + 1
  obtain ⟨R₀, hR₀⟩ := h.coercive_left M
  obtain ⟨R₁, hR₁⟩ := h.coercive_right M
  let R : ℝ := max (max R₀ R₁) 0
  have hbounded : ∀ α ∈ Set.Icc (0 : ℝ) 1, aStar α ∈ 𝒜 ∩ Metric.closedBall (0 : E) R := by
    intro α hα
    refine ⟨interpMin_mem h hα, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    have hgt : R < ‖aStar α‖ := lt_of_not_ge hlt
    have hR0_le : R₀ ≤ ‖aStar α‖ :=
      le_trans (le_trans (le_max_left R₀ R₁) (le_max_left _ 0)) hgt.le
    have hR1_le : R₁ ≤ ‖aStar α‖ :=
      le_trans (le_trans (le_max_right R₀ R₁) (le_max_left _ 0)) hgt.le
    have hM0 : M ≤ bayesObj Q L₀ (aStar α) := hR₀ (aStar α) (interpMin_mem h hα) hR0_le
    have hM1 : M ≤ bayesObj Q L₁ (aStar α) := hR₁ (aStar α) (interpMin_mem h hα) hR1_le
    have h1m : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
    have hmin_ge : M ≤ bayesObj Q (Loss.convexComb α hα.1 hα.2 L₀ L₁) (aStar α) := by
      rw [bayesObj_convexComb (h.integrable_left _ (interpMin_mem h hα))
        (h.integrable_right _ (interpMin_mem h hα))]
      have hw0 : (1 - α) * M ≤ (1 - α) * bayesObj Q L₀ (aStar α) :=
        mul_le_mul_of_nonneg_left hM0 h1m
      have hw1 : α * M ≤ α * bayesObj Q L₁ (aStar α) :=
        mul_le_mul_of_nonneg_left hM1 hα.1
      have hm_eq : (1 - α) * M + α * M = M := by ring
      dsimp only [aStar] at hw0 hw1 ⊢
      linarith
    have hmin_le : bayesObj Q (Loss.convexComb α hα.1 hα.2 L₀ L₁) (aStar α) ≤
        bayesObj Q (Loss.convexComb α hα.1 hα.2 L₀ L₁) a₀ :=
      (isMinOn_iff.mp (interpMin_isMinOn h hα.1 hα.2)) a₀ ha₀
    have ha0_le : bayesObj Q (Loss.convexComb α hα.1 hα.2 L₀ L₁) a₀ ≤ M₀ := by
      rw [bayesObj_convexComb (h.integrable_left a₀ ha₀) (h.integrable_right a₀ ha₀)]
      have hl : (1 - α) * bayesObj Q L₀ a₀ ≤ (1 - α) * M₀ :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) h1m
      have hr : α * bayesObj Q L₁ a₀ ≤ α * M₀ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hα.1
      have hm0_eq : (1 - α) * M₀ + α * M₀ = M₀ := by ring
      linarith
    linarith [show M = M₀ + 1 from rfl]
  have hproper : ProperSpace E := FiniteDimensional.proper ℝ E
  have hK : IsCompact (𝒜 ∩ Metric.closedBall (0 : E) R) :=
    (isCompact_closedBall (0 : E) R).inter_left h.closed_act
  let Bfun : ℝ × E → ℝ := fun p ↦ (1 - p.1) * bayesObj Q L₀ p.2 + p.1 * bayesObj Q L₁ p.2
  have hBcont : ContinuousOn Bfun (Set.univ ×ˢ 𝒜) := by
    have hf₀ : ContinuousOn (fun p : ℝ × E ↦ bayesObj Q L₀ p.2) (Set.univ ×ˢ 𝒜) :=
      h.continuousOn_left.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    have hf₁ : ContinuousOn (fun p : ℝ × E ↦ bayesObj Q L₁ p.2) (Set.univ ×ˢ 𝒜) :=
      h.continuousOn_right.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
    exact ((continuous_const.sub continuous_fst).continuousOn.mul hf₀).add
      (continuous_fst.continuousOn.mul hf₁)
  intro α₀ hα₀
  refine hK.tendsto_nhds_of_unique_mapClusterPt
    (eventually_nhdsWithin_of_forall fun α hα ↦ hbounded α hα) ?_
  intro b hbK hcl
  have hb𝒜 : b ∈ 𝒜 := hbK.1
  let 𝒰 : Filter ℝ := 𝓝[Set.Icc (0 : ℝ) 1] α₀ ⊓ Filter.comap aStar (𝓝 b)
  have h𝒰_ne : NeBot 𝒰 := inf_comap_neBot_of_mapClusterPt hcl
  have h𝒰_Icc : ∀ᶠ α in 𝒰, α ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.mem_inf_of_left self_mem_nhdsWithin
  have h𝒰_α : Tendsto (fun α : ℝ ↦ α) 𝒰 (𝓝 α₀) :=
    tendsto_id.mono_left (inf_le_left.trans nhdsWithin_le_nhds)
  have h𝒰_a : Tendsto aStar 𝒰 (𝓝 b) := tendsto_comap.mono_left inf_le_right
  have h𝒰_pair : Tendsto (fun α ↦ (α, aStar α)) 𝒰 (𝓝[(Set.univ ×ˢ 𝒜)] (α₀, b)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h𝒰_α.prodMk_nhds h𝒰_a, ?_⟩
    filter_upwards [h𝒰_Icc] with α hα
    exact ⟨Set.mem_univ α, interpMin_mem h hα⟩
  have hB_lhs : Tendsto (fun α ↦ Bfun (α, aStar α)) 𝒰 (𝓝 (Bfun (α₀, b))) :=
    (hBcont (α₀, b) ⟨Set.mem_univ α₀, hb𝒜⟩).tendsto.comp h𝒰_pair
  refine eq_interpMin_of_isMinOn h hα₀.1 hα₀.2 hb𝒜 (isMinOn_iff.mpr fun a ha ↦ ?_)
  have hB_rhs : Tendsto (fun α ↦ Bfun (α, a)) 𝒰 (𝓝 (Bfun (α₀, a))) :=
    (hBcont (α₀, a) ⟨Set.mem_univ α₀, ha⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨h𝒰_α.prodMk_nhds tendsto_const_nhds,
        Eventually.of_forall fun α ↦ ⟨Set.mem_univ α, ha⟩⟩)
  have hle_ev : ∀ᶠ α in 𝒰, Bfun (α, aStar α) ≤ Bfun (α, a) := by
    filter_upwards [h𝒰_Icc] with α hα
    have hmin_α := (isMinOn_iff.mp (interpMin_isMinOn h hα.1 hα.2)) a ha
    rwa [bayesObj_convexComb (h.integrable_left _ (interpMin_mem h hα))
      (h.integrable_right _ (interpMin_mem h hα)),
      bayesObj_convexComb (h.integrable_left a ha) (h.integrable_right a ha)] at hmin_α
  have hle_lim : Bfun (α₀, b) ≤ Bfun (α₀, a) := le_of_tendsto_of_tendsto hB_lhs hB_rhs hle_ev
  simpa only [bayesObj_convexComb (h.integrable_left b hb𝒜) (h.integrable_right b hb𝒜),
    bayesObj_convexComb (h.integrable_left a ha) (h.integrable_right a ha)] using hle_lim

private theorem not_countable_Icc_of_lt {x y : ℝ} (hxy : x < y) :
    ¬ (Set.Icc x y).Countable := by
  intro hc
  have hle : #(Set.Icc x y) ≤ ℵ₀ := Set.Countable.le_aleph0 hc
  rw [Cardinal.mk_Icc_real hxy] at hle
  exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hle

/-- The image $a^*([0, 1])$ is uncountable (`\label{thm:convexity}`). -/
theorem uncountable_image_interpMin (h : IsRegularInterpolationEndpoints Q 𝒜 L₀ L₁) :
    ¬ (interpMin h '' Set.Icc (0 : ℝ) 1).Countable := by
  have hne : interpMin h 1 - interpMin h 0 ≠ 0 :=
    sub_ne_zero.mpr (interpMin_zero_ne_one h).symm
  obtain ⟨ℓ, _, hℓ⟩ :=
    exists_dual_vector ℝ (interpMin h 1 - interpMin h 0) (norm_ne_zero_iff.mpr hne)
  have hlt : ℓ (interpMin h 0) < ℓ (interpMin h 1) := by
    have hpos : 0 < ℓ (interpMin h 1 - interpMin h 0) := by
      rw [hℓ]
      exact norm_pos_iff.mpr hne
    rw [map_sub] at hpos
    linarith
  have hcont : ContinuousOn (fun α ↦ ℓ (interpMin h α)) (Set.Icc (0 : ℝ) 1) :=
    ℓ.continuous.comp_continuousOn (continuousOn_interpMin h)
  have hivt : Set.Icc (ℓ (interpMin h 0)) (ℓ (interpMin h 1)) ⊆
      (fun α ↦ ℓ (interpMin h α)) '' Set.Icc (0 : ℝ) 1 :=
    intermediate_value_Icc zero_le_one hcont
  intro hc
  have himg : ((fun α ↦ ℓ (interpMin h α)) '' Set.Icc (0 : ℝ) 1).Countable := by
    rw [show (fun α ↦ ℓ (interpMin h α)) '' Set.Icc (0 : ℝ) 1 =
        ℓ '' (interpMin h '' Set.Icc (0 : ℝ) 1) from (Set.image_image _ _ _).symm]
    exact hc.image ℓ
  exact not_countable_Icc_of_lt hlt (himg.mono hivt)

/-- Fixed-law Bayes optimality is singleton-valued on the interpolation segment
(`\label{thm:convexity}`): $\mathcal{O}_Q(L_\alpha) = \{a^*(\alpha)\}$ for $\alpha \in [0, 1]$. -/
theorem fixedLawBayesOptimality_interpSegment (h : IsRegularInterpolationEndpoints Q 𝒜 L₀ L₁)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    fixedLawBayesOptimality Q 𝒜 (Loss.convexComb α hα₀ hα₁ L₀ L₁) = {interpMin h α} := by
  have hint : ∀ a ∈ 𝒜, Integrable (fun θ ↦ Loss.convexComb α hα₀ hα₁ L₀ L₁ θ a) Q :=
    fun a ha ↦ integrable_convexComb (h.integrable_left a ha) (h.integrable_right a ha) α hα₀ hα₁
  ext a
  rw [mem_fixedLawBayesOptimality_iff_isMinOn hint, Set.mem_singleton_iff]
  exact ⟨fun ⟨ha, hmin⟩ ↦ eq_interpMin_of_isMinOn h hα₀ hα₁ ha hmin,
    fun heq ↦ heq ▸ ⟨interpMin_mem h ⟨hα₀, hα₁⟩, interpMin_isMinOn h hα₀ hα₁⟩⟩

/-- On $\mathcal{S} = \{L_\alpha : \alpha \in [0, 1]\}$, $\mathcal{O}_Q$ is singleton-valued
(`\label{thm:convexity}`). -/
theorem fixedLawBayesOptimality_interpSegment_mem (h : IsRegularInterpolationEndpoints Q 𝒜 L₀ L₁)
    {L : Loss Θ E} (hL : L ∈ interpSegment L₀ L₁) :
    ∃ a : E, fixedLawBayesOptimality Q 𝒜 L = {a} := by
  rcases mem_interpSegment_iff.mp hL with ⟨α, hα₀, hα₁, rfl⟩
  exact ⟨interpMin h α, fixedLawBayesOptimality_interpSegment h hα₀ hα₁⟩

/-- The compatibility components of $\mathcal{S}$ under $\mathcal{O}_Q$ coincide with the
$\mathcal{O}_Q$-fibres and with the $a^*$-fibres $\{L_\alpha : a^*(\alpha) = a\}$
(`\label{thm:convexity}`). -/
theorem compatibilityComponents_interpSegment (h : IsRegularInterpolationEndpoints Q 𝒜 L₀ L₁) :
    (∀ u v : ↥(interpSegment L₀ L₁),
        (compatibilityGraph (fixedLawBayesOptimality Q 𝒜) (interpSegment L₀ L₁)).Reachable u v ↔
          fixedLawBayesOptimality Q 𝒜 u.1 = fixedLawBayesOptimality Q 𝒜 v.1) ∧
      (∀ c L', L' ∈ componentSet (fixedLawBayesOptimality Q 𝒜) (interpSegment L₀ L₁) c →
        componentSet (fixedLawBayesOptimality Q 𝒜) (interpSegment L₀ L₁) c =
          {L ∈ interpSegment L₀ L₁ |
            fixedLawBayesOptimality Q 𝒜 L = fixedLawBayesOptimality Q 𝒜 L'}) :=
  compatibilityComponents_eq_fibres_of_singleton fun _ hL ↦
    fixedLawBayesOptimality_interpSegment_mem h hL

theorem componentSet_interpSegment_eq_fibre (h : IsRegularInterpolationEndpoints Q 𝒜 L₀ L₁)
    (c : (compatibilityGraph (fixedLawBayesOptimality Q 𝒜)
      (interpSegment L₀ L₁)).ConnectedComponent) :
    ∃ a ∈ interpMin h '' Set.Icc (0 : ℝ) 1,
      componentSet (fixedLawBayesOptimality Q 𝒜) (interpSegment L₀ L₁) c =
        {L | ∃ (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1),
          L = Loss.convexComb α hα₀ hα₁ L₀ L₁ ∧ interpMin h α = a} := by
  obtain ⟨L', hL'⟩ := componentSet_nonempty c
  have hL'_seg : L' ∈ interpSegment L₀ L₁ := componentSet_subset c hL'
  rcases mem_interpSegment_iff.mp hL'_seg with ⟨α', hα'₀, hα'₁, rfl⟩
  refine ⟨interpMin h α', ⟨α', ⟨hα'₀, hα'₁⟩, rfl⟩, ?_⟩
  rw [(compatibilityComponents_interpSegment h).2 c _ hL',
    fixedLawBayesOptimality_interpSegment h hα'₀ hα'₁]
  ext L
  simp only [Set.mem_ofPred_eq, mem_interpSegment_iff]
  constructor
  · rintro ⟨⟨α, hα₀, hα₁, rfl⟩, hopt⟩
    rw [fixedLawBayesOptimality_interpSegment h hα₀ hα₁] at hopt
    exact ⟨α, hα₀, hα₁, rfl, Set.singleton_eq_singleton_iff.mp hopt⟩
  · rintro ⟨α, hα₀, hα₁, rfl, ha⟩
    refine ⟨⟨α, hα₀, hα₁, rfl⟩, ?_⟩
    rw [fixedLawBayesOptimality_interpSegment h hα₀ hα₁, ha]

/-- The compatibility partition of the interpolation segment $\mathcal{S}$ has uncountably many
classes (`\label{thm:convexity}`). -/
theorem uncountable_compatibilityComponents_interpSegment
    (h : IsRegularInterpolationEndpoints Q 𝒜 L₀ L₁) :
    ¬ Countable (compatibilityGraph (fixedLawBayesOptimality Q 𝒜)
      (interpSegment L₀ L₁)).ConnectedComponent := by
  let O := fixedLawBayesOptimality Q 𝒜
  let S := interpSegment L₀ L₁
  let G := compatibilityGraph O S
  intro hc
  let f : ↥(interpMin h '' Set.Icc (0 : ℝ) 1) → G.ConnectedComponent := fun y ↦
    let α := y.2.choose
    have hα : α ∈ Set.Icc (0 : ℝ) 1 := y.2.choose_spec.1
    G.connectedComponentMk ⟨Loss.convexComb α hα.1 hα.2 L₀ L₁,
      mem_interpSegment_iff.mpr ⟨α, hα.1, hα.2, rfl⟩⟩
  have hf_inj : Function.Injective f := by
    intro y₁ y₂ heq
    have hreach : G.Reachable
        ⟨Loss.convexComb y₁.2.choose y₁.2.choose_spec.1.1 y₁.2.choose_spec.1.2 L₀ L₁,
          mem_interpSegment_iff.mpr ⟨y₁.2.choose, _, _, rfl⟩⟩
        ⟨Loss.convexComb y₂.2.choose y₂.2.choose_spec.1.1 y₂.2.choose_spec.1.2 L₀ L₁,
          mem_interpSegment_iff.mpr ⟨y₂.2.choose, _, _, rfl⟩⟩ :=
      SimpleGraph.ConnectedComponent.exact heq
    have hOeq := (compatibilityComponents_interpSegment h).1 _ _ |>.mp hreach
    dsimp only [O] at hOeq
    rw [fixedLawBayesOptimality_interpSegment h _ _, fixedLawBayesOptimality_interpSegment h _ _,
      y₁.2.choose_spec.2, y₂.2.choose_spec.2] at hOeq
    exact Subtype.ext (Set.singleton_eq_singleton_iff.mp hOeq)
  have hcnt_sub : Countable ↥(interpMin h '' Set.Icc (0 : ℝ) 1) := hf_inj.countable
  exact uncountable_image_interpMin h (Set.countable_coe_iff.mp hcnt_sub)

/-- No countable set of actions contains an $\mathcal{O}_Q$-optimal act for every $L_\alpha$
($\alpha \in [0, 1]$) (`\label{thm:convexity}`). -/
theorem not_countable_optimal_acts_interpSegment
    (h : IsRegularInterpolationEndpoints Q 𝒜 L₀ L₁)
    (T : Set E)
    (hT : ∀ (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1),
      ∃ a ∈ T, a ∈ fixedLawBayesOptimality Q 𝒜 (Loss.convexComb α hα₀ hα₁ L₀ L₁)) :
    ¬ T.Countable := by
  intro hc
  have hsub : interpMin h '' Set.Icc (0 : ℝ) 1 ⊆ T := by
    rintro _ ⟨α, hα, rfl⟩
    obtain ⟨a, haT, haopt⟩ := hT α hα.1 hα.2
    rw [fixedLawBayesOptimality_interpSegment h hα.1 hα.2, Set.mem_singleton_iff] at haopt
    rwa [← haopt]
  exact uncountable_image_interpMin h (hc.mono hsub)

/-- Combined statement of Theorem 4 (`\label{thm:convexity}`). -/
theorem thm_convex_interpolation (h : IsRegularInterpolationEndpoints Q 𝒜 L₀ L₁) :
    ContinuousOn (interpMin h) (Set.Icc (0 : ℝ) 1) ∧
      ¬ (interpMin h '' Set.Icc (0 : ℝ) 1).Countable ∧
      (∀ (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1),
        fixedLawBayesOptimality Q 𝒜 (Loss.convexComb α hα₀ hα₁ L₀ L₁) = {interpMin h α}) ∧
      IsTotalExclusivityPartition (fixedLawBayesOptimality Q 𝒜) (interpSegment L₀ L₁)
        (componentSet (fixedLawBayesOptimality Q 𝒜) (interpSegment L₀ L₁)) ∧
      (∀ c, ∃ a ∈ interpMin h '' Set.Icc (0 : ℝ) 1,
        componentSet (fixedLawBayesOptimality Q 𝒜) (interpSegment L₀ L₁) c =
          {L | ∃ (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1),
            L = Loss.convexComb α hα₀ hα₁ L₀ L₁ ∧ interpMin h α = a}) ∧
      ¬ Countable (compatibilityGraph (fixedLawBayesOptimality Q 𝒜)
        (interpSegment L₀ L₁)).ConnectedComponent ∧
      ∀ T : Set E, (∀ (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1),
        ∃ a ∈ T, a ∈ fixedLawBayesOptimality Q 𝒜 (Loss.convexComb α hα₀ hα₁ L₀ L₁)) →
        ¬ T.Countable :=
  ⟨continuousOn_interpMin h, uncountable_image_interpMin h,
    fun _ hα₀ hα₁ ↦ fixedLawBayesOptimality_interpSegment h hα₀ hα₁,
    compatibilityComponents_isTotalExclusivityPartition _ _,
    fun c ↦ componentSet_interpSegment_eq_fibre h c,
    uncountable_compatibilityComponents_interpSegment h,
    fun T hT ↦ not_countable_optimal_acts_interpSegment h T hT⟩

end ConvexInterpolationTheorem

/-! ### Non-vacuity witness and Section 4.3 counterexamples -/

private theorem bayesObj_dirac_zero (L : Loss ℝ ℝ) (a : ℝ) :
    bayesObj (Measure.dirac (0 : ℝ)) L a = L 0 a := by
  rw [bayesObj_def, integral_dirac]

private theorem integrable_dirac_zero (L : Loss ℝ ℝ) (a : ℝ) :
    Integrable (fun θ : ℝ ↦ L θ a) (Measure.dirac (0 : ℝ)) := by
  refine integrable_dirac ?_
  simp

private theorem coercive_sq_sub_one {L : Loss ℝ ℝ}
    (hB : bayesObj (Measure.dirac (0 : ℝ)) L = fun a : ℝ ↦ (a - 1) ^ 2) :
    ∀ M : ℝ, ∃ R : ℝ, ∀ a ∈ (Set.univ : Set ℝ), R ≤ ‖a‖ → M ≤ bayesObj (Measure.dirac 0) L a := by
  intro M
  refine ⟨max M 0 + 2, fun a _ ha ↦ ?_⟩
  rw [hB]
  have hnorm : max M 0 + 2 ≤ |a| := by simpa [Real.norm_eq_abs] using ha
  have htri : |a| ≤ |a - 1| + 1 := by simpa [sub_zero] using abs_sub_le a 1 0
  have hsub : max M 0 + 1 ≤ |a - 1| := by linarith
  have h1 : 1 ≤ |a - 1| := by linarith [le_max_right M 0]
  have hM : M ≤ |a - 1| := by linarith [le_max_left M 0]
  nlinarith [sq_abs (a - 1)]

/-- Unconditional non-vacuity witness for Assumption 3 (`\label{ass:endpoints}`) and Theorem 4
(`\label{thm:convexity}`): $E = \mathbb{R}$, $\mathcal{A} = \mathbb{R}$, $Q = \delta_0$,
$L_0(\theta, a) = a^2$, $L_1(\theta, a) = (a - 1)^2$, giving $a^*(\alpha) = \alpha$. -/
theorem exists_convex_interpolation_witness :
    ∃ (L₀ L₁ : Loss ℝ ℝ)
      (h : IsRegularInterpolationEndpoints (Measure.dirac (0 : ℝ)) Set.univ L₀ L₁),
      (∀ θ a : ℝ, L₀ θ a = a ^ 2) ∧
      (∀ θ a : ℝ, L₁ θ a = (a - 1) ^ 2) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, interpMin h α = α) := by
  let L₀ : Loss ℝ ℝ :=
    { toFun := fun _ a ↦ a ^ 2
      measurable_toFun := (continuous_snd.pow 2).measurable
      nonneg := fun _ _ ↦ sq_nonneg _
      continuous_snd := fun _ ↦ continuous_id.pow 2 }
  let L₁ : Loss ℝ ℝ :=
    { toFun := fun _ a ↦ (a - 1) ^ 2
      measurable_toFun := ((continuous_snd.sub continuous_const).pow 2).measurable
      nonneg := fun _ _ ↦ sq_nonneg _
      continuous_snd := fun _ ↦ (continuous_id.sub continuous_const).pow 2 }
  let Q : Measure ℝ := Measure.dirac 0
  have hB₀ : bayesObj Q L₀ = fun a : ℝ ↦ a ^ 2 :=
    funext fun a ↦ bayesObj_dirac_zero L₀ a
  have hB₁ : bayesObj Q L₁ = fun a : ℝ ↦ (a - 1) ^ 2 :=
    funext fun a ↦ bayesObj_dirac_zero L₁ a
  have hmin_eq : ∀ (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (a : ℝ),
      bayesObj Q (Loss.convexComb α hα₀ hα₁ L₀ L₁) a = (a - α) ^ 2 + α * (1 - α) := by
    intro α hα₀ hα₁ a
    rw [bayesObj_convexComb (integrable_dirac_zero L₀ a) (integrable_dirac_zero L₁ a), hB₀, hB₁]
    ring
  have huniq : ∀ (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1),
      ∃! a : ℝ, a ∈ (Set.univ : Set ℝ) ∧
        IsMinOn (bayesObj Q (Loss.convexComb α hα₀ hα₁ L₀ L₁)) Set.univ a := by
    intro α hα₀ hα₁
    refine ⟨α, ⟨Set.mem_univ _, isMinOn_iff.mpr fun a _ ↦ ?_⟩, ?_⟩
    · rw [hmin_eq α hα₀ hα₁, hmin_eq α hα₀ hα₁]
      nlinarith [sq_nonneg (a - α)]
    · rintro a ⟨_, ha⟩
      have hle := (isMinOn_iff.mp ha) α (Set.mem_univ α)
      rw [hmin_eq α hα₀ hα₁, hmin_eq α hα₀ hα₁] at hle
      have hsq : (a - α) ^ 2 = 0 := by nlinarith [sq_nonneg (a - α)]
      linarith [sq_eq_zero_iff.mp hsq]
  have hcoerc₀ : ∀ M : ℝ, ∃ R : ℝ, ∀ a ∈ (Set.univ : Set ℝ), R ≤ ‖a‖ → M ≤ bayesObj Q L₀ a := by
    intro M
    refine ⟨max M 1, fun a _ ha ↦ ?_⟩
    rw [hB₀]
    have ha1 : 1 ≤ |a| := le_trans (le_max_right M 1) (by simpa [Real.norm_eq_abs] using ha)
    have haM : M ≤ |a| := le_trans (le_max_left M 1) (by simpa [Real.norm_eq_abs] using ha)
    nlinarith [sq_abs a]
  have hdist : ∀ a₀ ∈ (Set.univ : Set ℝ), IsMinOn (bayesObj Q L₀) Set.univ a₀ →
      ∀ a₁ ∈ (Set.univ : Set ℝ), IsMinOn (bayesObj Q L₁) Set.univ a₁ → a₀ ≠ a₁ := by
    intro a₀ _ h₀ a₁ _ h₁
    have h0eq : a₀ = 0 := by
      have := (isMinOn_iff.mp h₀) 0 (Set.mem_univ 0)
      rw [hB₀] at this
      have hsq : a₀ ^ 2 = 0 := by nlinarith [sq_nonneg a₀]
      exact sq_eq_zero_iff.mp hsq
    have h1eq : a₁ = 1 := by
      have := (isMinOn_iff.mp h₁) 1 (Set.mem_univ 1)
      rw [hB₁] at this
      have hsq : (a₁ - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (a₁ - 1)]
      linarith [sq_eq_zero_iff.mp hsq]
    rw [h0eq, h1eq]
    norm_num
  let h : IsRegularInterpolationEndpoints Q Set.univ L₀ L₁ :=
    { closed_act := isClosed_univ
      nonempty_act := Set.univ_nonempty
      integrable_left := fun a _ ↦ integrable_dirac_zero L₀ a
      integrable_right := fun a _ ↦ integrable_dirac_zero L₁ a
      continuousOn_left := by rw [hB₀]; exact (continuous_id.pow 2).continuousOn
      continuousOn_right := by
        rw [hB₁]; exact ((continuous_id.sub continuous_const).pow 2).continuousOn
      coercive_left := hcoerc₀
      coercive_right := coercive_sq_sub_one hB₁
      unique_min := huniq
      distinct_endpoints := hdist }
  refine ⟨L₀, L₁, h, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun α hα ↦ ?_⟩
  refine (eq_interpMin_of_isMinOn h hα.1 hα.2 (Set.mem_univ α) (isMinOn_iff.mpr fun a _ ↦ ?_)).symm
  rw [hmin_eq α hα.1 hα.2, hmin_eq α hα.1 hα.2]
  nlinarith [sq_nonneg (a - α)]

/-- Section 4.3 remark (`metrika-manuscript.tex` lines 583--586): Assumption 3 does not imply
injectivity of $\alpha \mapsto a^*(\alpha)$. For $Q = \delta_0$, $L_0(\theta, a) = |a|$, and
$L_1(\theta, a) = (a - 1)^2$, Assumption 3 holds and $a^*(\alpha) = 0$ for all
$\alpha \in [0, 1/3]$. -/
theorem convex_interpolation_not_injective_example :
    ∃ (L₀ L₁ : Loss ℝ ℝ)
      (h : IsRegularInterpolationEndpoints (Measure.dirac (0 : ℝ)) Set.univ L₀ L₁),
      (∀ θ a : ℝ, L₀ θ a = |a|) ∧
      (∀ θ a : ℝ, L₁ θ a = (a - 1) ^ 2) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) (1 / 3), interpMin h α = 0) ∧
      ¬ Set.InjOn (interpMin h) (Set.Icc (0 : ℝ) 1) := by
  let L₀ : Loss ℝ ℝ :=
    { toFun := fun _ a ↦ |a|
      measurable_toFun := (continuous_abs.comp continuous_snd).measurable
      nonneg := fun _ _ ↦ abs_nonneg _
      continuous_snd := fun _ ↦ continuous_abs }
  let L₁ : Loss ℝ ℝ :=
    { toFun := fun _ a ↦ (a - 1) ^ 2
      measurable_toFun := ((continuous_snd.sub continuous_const).pow 2).measurable
      nonneg := fun _ _ ↦ sq_nonneg _
      continuous_snd := fun _ ↦ (continuous_id.sub continuous_const).pow 2 }
  let Q : Measure ℝ := Measure.dirac 0
  have hB₀ : bayesObj Q L₀ = fun a : ℝ ↦ |a| :=
    funext fun a ↦ bayesObj_dirac_zero L₀ a
  have hB₁ : bayesObj Q L₁ = fun a : ℝ ↦ (a - 1) ^ 2 :=
    funext fun a ↦ bayesObj_dirac_zero L₁ a
  have hBα : ∀ (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (a : ℝ),
      bayesObj Q (Loss.convexComb α hα₀ hα₁ L₀ L₁) a = (1 - α) * |a| + α * (a - 1) ^ 2 := by
    intro α hα₀ hα₁ a
    rw [bayesObj_convexComb (integrable_dirac_zero L₀ a) (integrable_dirac_zero L₁ a), hB₀, hB₁]
  have hmin0_le13 : ∀ (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1 / 3),
      IsMinOn (bayesObj Q (Loss.convexComb α hα₀ (by linarith) L₀ L₁)) Set.univ 0 := by
    intro α hα₀ hα₁
    have hα_le1 : α ≤ 1 := by linarith
    refine isMinOn_iff.mpr fun a _ ↦ ?_
    rw [hBα α hα₀ hα_le1 0, hBα α hα₀ hα_le1 a, abs_zero]
    have h13 : 2 * α ≤ 1 - α := by linarith
    have hmul : 2 * α * a ≤ (1 - α) * |a| := by
      have h2 : 2 * α * a ≤ 2 * α * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) (by linarith)
      have h3 : 2 * α * |a| ≤ (1 - α) * |a| := mul_le_mul_of_nonneg_right h13 (abs_nonneg a)
      linarith
    nlinarith [sq_nonneg a]
  have hmin_le13 : ∀ (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1 / 3),
      ∃! a : ℝ, a ∈ (Set.univ : Set ℝ) ∧
        IsMinOn (bayesObj Q (Loss.convexComb α hα₀ (by linarith) L₀ L₁)) Set.univ a := by
    intro α hα₀ hα₁
    have hα_le1 : α ≤ 1 := by linarith
    refine ⟨0, ⟨Set.mem_univ _, hmin0_le13 α hα₀ hα₁⟩, ?_⟩
    · rintro a ⟨_, ha⟩
      have hle := (isMinOn_iff.mp ha) 0 (Set.mem_univ 0)
      rw [hBα α hα₀ hα_le1 a, hBα α hα₀ hα_le1 0, abs_zero] at hle
      by_cases hαz : α = 0
      · subst hαz
        have habs : |a| = 0 := by linarith [abs_nonneg a]
        exact abs_eq_zero.mp habs
      · have hpos : 0 < α := lt_of_le_of_ne hα₀ (Ne.symm hαz)
        have h13 : 2 * α ≤ 1 - α := by linarith
        have hmul : 2 * α * a ≤ (1 - α) * |a| := by
          have h2 : 2 * α * a ≤ 2 * α * |a| :=
            mul_le_mul_of_nonneg_left (le_abs_self a) (by linarith)
          have h3 : 2 * α * |a| ≤ (1 - α) * |a| := mul_le_mul_of_nonneg_right h13 (abs_nonneg a)
          linarith
        have hsq : α * a ^ 2 ≤ 0 := by nlinarith
        have hle0 : a ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq hpos
        exact sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg a))
  have huniq : ∀ (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1),
      ∃! a : ℝ, a ∈ (Set.univ : Set ℝ) ∧
        IsMinOn (bayesObj Q (Loss.convexComb α hα₀ hα₁ L₀ L₁)) Set.univ a := by
    intro α hα₀ hα₁
    by_cases hle13 : α ≤ 1 / 3
    · exact hmin_le13 α hα₀ hle13
    · push Not at hle13
      let c : ℝ := (3 * α - 1) / (2 * α)
      have hα_pos : 0 < α := by linarith
      have hc_pos : 0 < c := div_pos (by linarith) (by linarith)
      have hc_eq : 2 * α * c = 3 * α - 1 := mul_div_cancel₀ _ (by linarith)
      have hc_le : (1 - α) * c + α * (c - 1) ^ 2 ≤ α := by
        have h0 : (1 - α) * c + α * (c - 1) ^ 2 - α =
            -(α * c ^ 2) + c * (2 * α * c - (3 * α - 1)) := by ring
        rw [hc_eq] at h0
        have hsq : 0 ≤ α * c ^ 2 := mul_nonneg hα₀ (sq_nonneg c)
        linarith
      refine ⟨c, ⟨Set.mem_univ _, isMinOn_iff.mpr fun a _ ↦ ?_⟩, ?_⟩
      · rw [hBα α hα₀ hα₁ c, hBα α hα₀ hα₁ a, abs_of_pos hc_pos]
        by_cases ha0 : 0 ≤ a
        · rw [abs_of_nonneg ha0]
          have hdiff : (1 - α) * a + α * (a - 1) ^ 2 -
              ((1 - α) * c + α * (c - 1) ^ 2) = α * (a - c) ^ 2 := by
            calc (1 - α) * a + α * (a - 1) ^ 2 - ((1 - α) * c + α * (c - 1) ^ 2)
                = α * (a - c) ^ 2 + (a - c) * (2 * α * c - (3 * α - 1)) := by ring
              _ = α * (a - c) ^ 2 := by rw [hc_eq]; ring
          have hsq : 0 ≤ α * (a - c) ^ 2 := mul_nonneg hα₀ (sq_nonneg (a - c))
          linarith
        · have ha_neg : a < 0 := lt_of_not_ge ha0
          rw [abs_of_neg ha_neg]
          have h1m : 0 ≤ (1 - α) * (-a) := mul_nonneg (sub_nonneg.mpr hα₁) (by linarith)
          have h2m : 0 < α * (-a) := mul_pos hα_pos (by linarith)
          have h3m : 0 ≤ α * a ^ 2 := mul_nonneg hα₀ (sq_nonneg a)
          have hid : (1 - α) * (-a) + α * (a - 1) ^ 2 =
              α + (1 - α) * (-a) + α * a ^ 2 + 2 * (α * (-a)) := by ring
          linarith
      · rintro a ⟨_, ha⟩
        have hle := (isMinOn_iff.mp ha) c (Set.mem_univ c)
        rw [hBα α hα₀ hα₁ a, hBα α hα₀ hα₁ c, abs_of_pos hc_pos] at hle
        by_cases ha0 : 0 ≤ a
        · rw [abs_of_nonneg ha0] at hle
          have hdiff : (1 - α) * a + α * (a - 1) ^ 2 -
              ((1 - α) * c + α * (c - 1) ^ 2) = α * (a - c) ^ 2 := by
            calc (1 - α) * a + α * (a - 1) ^ 2 - ((1 - α) * c + α * (c - 1) ^ 2)
                = α * (a - c) ^ 2 + (a - c) * (2 * α * c - (3 * α - 1)) := by ring
              _ = α * (a - c) ^ 2 := by rw [hc_eq]; ring
          have hsq : α * (a - c) ^ 2 ≤ 0 := by linarith
          have hle0 : (a - c) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq hα_pos
          have ha_c : (a - c) ^ 2 = 0 := le_antisymm hle0 (sq_nonneg (a - c))
          linarith [sq_eq_zero_iff.mp ha_c]
        · have ha_neg : a < 0 := lt_of_not_ge ha0
          rw [abs_of_neg ha_neg] at hle
          have h1m : 0 ≤ (1 - α) * (-a) := mul_nonneg (sub_nonneg.mpr hα₁) (by linarith)
          have h2m : 0 < α * (-a) := mul_pos hα_pos (by linarith)
          have h3m : 0 ≤ α * a ^ 2 := mul_nonneg hα₀ (sq_nonneg a)
          have hid : (1 - α) * (-a) + α * (a - 1) ^ 2 =
              α + (1 - α) * (-a) + α * a ^ 2 + 2 * (α * (-a)) := by ring
          linarith
  have hcoerc₀ : ∀ M : ℝ, ∃ R : ℝ, ∀ a ∈ (Set.univ : Set ℝ), R ≤ ‖a‖ → M ≤ bayesObj Q L₀ a := by
    intro M
    refine ⟨M, fun a _ ha ↦ ?_⟩
    rw [hB₀]
    simpa [Real.norm_eq_abs] using ha
  have hdist : ∀ a₀ ∈ (Set.univ : Set ℝ), IsMinOn (bayesObj Q L₀) Set.univ a₀ →
      ∀ a₁ ∈ (Set.univ : Set ℝ), IsMinOn (bayesObj Q L₁) Set.univ a₁ → a₀ ≠ a₁ := by
    intro a₀ _ h₀ a₁ _ h₁
    have h0eq : a₀ = 0 := by
      have h0le := (isMinOn_iff.mp h₀) 0 (Set.mem_univ 0)
      rw [hB₀] at h0le
      dsimp only at h0le
      rw [abs_zero] at h0le
      exact abs_eq_zero.mp (le_antisymm h0le (abs_nonneg a₀))
    have h1eq : a₁ = 1 := by
      have := (isMinOn_iff.mp h₁) 1 (Set.mem_univ 1)
      rw [hB₁] at this
      have hsq : (a₁ - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (a₁ - 1)]
      linarith [sq_eq_zero_iff.mp hsq]
    rw [h0eq, h1eq]
    norm_num
  let h : IsRegularInterpolationEndpoints Q Set.univ L₀ L₁ :=
    { closed_act := isClosed_univ
      nonempty_act := Set.univ_nonempty
      integrable_left := fun a _ ↦ integrable_dirac_zero L₀ a
      integrable_right := fun a _ ↦ integrable_dirac_zero L₁ a
      continuousOn_left := by rw [hB₀]; exact continuous_abs.continuousOn
      continuousOn_right := by
        rw [hB₁]; exact ((continuous_id.sub continuous_const).pow 2).continuousOn
      coercive_left := hcoerc₀
      coercive_right := coercive_sq_sub_one hB₁
      unique_min := huniq
      distinct_endpoints := hdist }
  have hzero : ∀ α ∈ Set.Icc (0 : ℝ) (1 / 3), interpMin h α = 0 := fun α hα ↦
    (eq_interpMin_of_isMinOn h hα.1 (by linarith [hα.2]) (Set.mem_univ 0)
      (hmin0_le13 α hα.1 hα.2)).symm
  refine ⟨L₀, L₁, h, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hzero, fun hinj ↦ ?_⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h13_mem : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have heq : interpMin h 0 = interpMin h (1 / 3) := by
    rw [hzero 0 ⟨le_rfl, by norm_num⟩, hzero (1 / 3) ⟨by norm_num, le_rfl⟩]
  have h0eq : (0 : ℝ) = 1 / 3 := hinj h0_mem h13_mem heq
  norm_num at h0eq

/-- Section 4.3 remark (`metrika-manuscript.tex` lines 600--602): Assumption 3(ii) (uniqueness)
cannot be dropped. For $Q = \delta_0$, $L_0(\theta, a) = |\theta - a|$, and
$L_1(\theta, a) = |\theta + 1 - a|$, the endpoint optimal sets are singletons $\{0\} \neq \{1\}$,
yet at $\alpha = 1/2$ the optimal set is $[0, 1]$ and the entire segment $\mathcal{S}$ forms a
single compatibility component. -/
theorem convex_interpolation_without_uniqueness_collapses :
    ∃ (L₀ L₁ : Loss ℝ ℝ),
      (∀ θ a : ℝ, L₀ θ a = |θ - a|) ∧
      (∀ θ a : ℝ, L₁ θ a = |θ + 1 - a|) ∧
      fixedLawBayesOptimality (Measure.dirac (0 : ℝ)) Set.univ L₀ = {0} ∧
      fixedLawBayesOptimality (Measure.dirac (0 : ℝ)) Set.univ L₁ = {1} ∧
      fixedLawBayesOptimality (Measure.dirac (0 : ℝ)) Set.univ
        (Loss.convexComb (1 / 2) (by norm_num) (by norm_num) L₀ L₁) = Set.Icc 0 1 ∧
      Subsingleton (compatibilityGraph
        (fixedLawBayesOptimality (Measure.dirac (0 : ℝ)) Set.univ)
        (interpSegment L₀ L₁)).ConnectedComponent ∧
      ∃ c : (compatibilityGraph
        (fixedLawBayesOptimality (Measure.dirac (0 : ℝ)) Set.univ)
        (interpSegment L₀ L₁)).ConnectedComponent,
        componentSet (fixedLawBayesOptimality (Measure.dirac (0 : ℝ)) Set.univ)
          (interpSegment L₀ L₁) c = interpSegment L₀ L₁ := by
  let L₀ : Loss ℝ ℝ :=
    { toFun := fun θ a ↦ |θ - a|
      measurable_toFun := (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
      nonneg := fun _ _ ↦ abs_nonneg _
      continuous_snd := fun _ ↦ continuous_abs.comp (continuous_const.sub continuous_id) }
  let L₁ : Loss ℝ ℝ :=
    { toFun := fun θ a ↦ |θ + 1 - a|
      measurable_toFun :=
        continuous_abs.measurable.comp ((measurable_fst.add_const 1).sub measurable_snd)
      nonneg := fun _ _ ↦ abs_nonneg _
      continuous_snd := fun _ ↦
        continuous_abs.comp ((continuous_const.add continuous_const).sub continuous_id) }
  let Q : Measure ℝ := Measure.dirac 0
  have hB₀ : ∀ a : ℝ, bayesObj Q L₀ a = |a| := fun a ↦ by
    rw [bayesObj_dirac_zero]; simp [L₀]
  have hB₁ : ∀ a : ℝ, bayesObj Q L₁ a = |1 - a| := fun a ↦ by
    rw [bayesObj_dirac_zero]; simp [L₁]
  have hBα : ∀ (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (a : ℝ),
      bayesObj Q (Loss.convexComb α hα₀ hα₁ L₀ L₁) a = (1 - α) * |a| + α * |1 - a| := by
    intro α hα₀ hα₁ a
    rw [bayesObj_convexComb (integrable_dirac_zero L₀ a) (integrable_dirac_zero L₁ a),
      hB₀ a, hB₁ a]
  have hint : ∀ (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (a : ℝ),
      Integrable (fun θ ↦ Loss.convexComb α hα₀ hα₁ L₀ L₁ θ a) Q :=
    fun α hα₀ hα₁ a ↦ integrable_dirac_zero _ a
  have hopt_left : ∀ (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1 / 2),
      0 ∈ fixedLawBayesOptimality Q Set.univ (Loss.convexComb α hα₀ (by linarith) L₀ L₁) := by
    intro α hα₀ hα₁
    have hα_le1 : α ≤ 1 := by linarith
    rw [mem_fixedLawBayesOptimality_iff_isMinOn (fun a _ ↦ hint α hα₀ hα_le1 a)]
    refine ⟨Set.mem_univ _, isMinOn_iff.mpr fun a _ ↦ ?_⟩
    rw [hBα α hα₀ hα_le1 0, hBα α hα₀ hα_le1 a, abs_zero, sub_zero, abs_one]
    have htri : 1 ≤ |a| + |1 - a| := by linarith [le_abs_self a, le_abs_self (1 - a)]
    have h2α : 0 ≤ 1 - 2 * α := by linarith
    nlinarith [abs_nonneg a, abs_nonneg (1 - a)]
  have hopt_right : ∀ (α : ℝ) (hα₀ : 1 / 2 ≤ α) (hα₁ : α ≤ 1),
      1 ∈ fixedLawBayesOptimality Q Set.univ (Loss.convexComb α (by linarith) hα₁ L₀ L₁) := by
    intro α hα₀ hα₁
    have hα_ge0 : 0 ≤ α := by linarith
    rw [mem_fixedLawBayesOptimality_iff_isMinOn (fun a _ ↦ hint α hα_ge0 hα₁ a)]
    refine ⟨Set.mem_univ _, isMinOn_iff.mpr fun a _ ↦ ?_⟩
    rw [hBα α hα_ge0 hα₁ 1, hBα α hα_ge0 hα₁ a, abs_one, sub_self, abs_zero]
    have htri : 1 ≤ |a| + |1 - a| := by linarith [le_abs_self a, le_abs_self (1 - a)]
    have h2α : 0 ≤ 2 * α - 1 := by linarith
    nlinarith [abs_nonneg a, abs_nonneg (1 - a)]
  have hopt₀ : fixedLawBayesOptimality Q Set.univ L₀ = {0} := by
    ext a
    rw [mem_fixedLawBayesOptimality_iff_isMinOn (fun x _ ↦ integrable_dirac_zero L₀ x),
      Set.mem_singleton_iff, isMinOn_iff]
    refine ⟨fun ⟨_, ha⟩ ↦ ?_, ?_⟩
    · have := ha 0 (Set.mem_univ 0)
      rw [hB₀ a, hB₀ 0, abs_zero] at this
      exact abs_eq_zero.mp (le_antisymm this (abs_nonneg a))
    · rintro rfl
      refine ⟨Set.mem_univ _, fun x _ ↦ ?_⟩
      rw [hB₀ 0, hB₀ x, abs_zero]
      exact abs_nonneg x
  have hopt₁ : fixedLawBayesOptimality Q Set.univ L₁ = {1} := by
    ext a
    rw [mem_fixedLawBayesOptimality_iff_isMinOn (fun x _ ↦ integrable_dirac_zero L₁ x),
      Set.mem_singleton_iff, isMinOn_iff]
    refine ⟨fun ⟨_, ha⟩ ↦ ?_, ?_⟩
    · have := ha 1 (Set.mem_univ 1)
      rw [hB₁ a, hB₁ 1, sub_self, abs_zero] at this
      have hz : 1 - a = 0 := abs_eq_zero.mp (le_antisymm this (abs_nonneg (1 - a)))
      linarith
    · rintro rfl
      refine ⟨Set.mem_univ _, fun x _ ↦ ?_⟩
      rw [hB₁ 1, hB₁ x, sub_self, abs_zero]
      exact abs_nonneg (1 - x)
  have hopt_half : fixedLawBayesOptimality Q Set.univ
      (Loss.convexComb (1 / 2) (by norm_num) (by norm_num) L₀ L₁) = Set.Icc 0 1 := by
    ext a
    rw [mem_fixedLawBayesOptimality_iff_isMinOn
        (fun x _ ↦ hint (1 / 2) (by norm_num) (by norm_num) x),
      isMinOn_iff, Set.mem_Icc]
    refine ⟨fun ⟨_, ha⟩ ↦ ?_, fun ha ↦ ⟨Set.mem_univ _, fun x _ ↦ ?_⟩⟩
    · have h0 := ha 0 (Set.mem_univ 0)
      rw [hBα (1 / 2) (by norm_num) (by norm_num) a,
        hBα (1 / 2) (by norm_num) (by norm_num) 0, abs_zero, sub_zero, abs_one] at h0
      have hsum : |a| + |1 - a| ≤ 1 := by linarith
      constructor
      · by_contra hlt
        have hlt0 : a < 0 := lt_of_not_ge hlt
        rw [abs_of_neg hlt0, abs_of_pos (by linarith)] at hsum
        linarith
      · by_contra hgt
        have hgt1 : 1 < a := lt_of_not_ge hgt
        rw [abs_of_pos (by linarith), abs_of_neg (by linarith)] at hsum
        linarith
    · rw [hBα (1 / 2) (by norm_num) (by norm_num) a,
        hBα (1 / 2) (by norm_num) (by norm_num) x, abs_of_nonneg ha.1,
        abs_of_nonneg (sub_nonneg.mpr ha.2)]
      have htri : 1 ≤ |x| + |1 - x| := by linarith [le_abs_self x, le_abs_self (1 - x)]
      linarith
  let O : OptimalityOperator (Loss ℝ ℝ) ℝ := fixedLawBayesOptimality Q (Set.univ : Set ℝ)
  let S := interpSegment L₀ L₁
  let G := compatibilityGraph O S
  let Lmid : Loss ℝ ℝ := Loss.convexComb (1 / 2) (by norm_num) (by norm_num) L₀ L₁
  let vmid : ↥S := ⟨Lmid, mem_interpSegment_iff.mpr ⟨1 / 2, by norm_num, by norm_num, rfl⟩⟩
  have hreach_mid : ∀ u : ↥S, G.Reachable u vmid := by
    intro u
    by_cases hum : u = vmid
    · subst hum; exact SimpleGraph.Reachable.refl _
    · rcases mem_interpSegment_iff.mp u.2 with ⟨α, hα₀, hα₁, hu⟩
      refine SimpleGraph.Adj.reachable (compatibilityGraph_adj.mpr ⟨hum, ?_⟩)
      by_cases hle : α ≤ 1 / 2
      · refine ⟨0, ?_, ?_⟩
        · simpa only [hu, O] using hopt_left α hα₀ hle
        · have : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
          simpa only [O, vmid, Lmid, hopt_half] using this
      · refine ⟨1, ?_, ?_⟩
        · simpa only [hu, O] using hopt_right α (le_of_not_ge hle) hα₁
        · have : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
          simpa only [O, vmid, Lmid, hopt_half] using this
  have hsub : Subsingleton G.ConnectedComponent := by
    refine ⟨fun c₁ c₂ ↦ ?_⟩
    induction c₁ using SimpleGraph.ConnectedComponent.ind with
    | _ u =>
      induction c₂ using SimpleGraph.ConnectedComponent.ind with
      | _ v =>
        exact SimpleGraph.ConnectedComponent.sound ((hreach_mid u).trans (hreach_mid v).symm)
  have hcomp_eq : componentSet O S (G.connectedComponentMk vmid) = S := by
    ext L
    simp only [mem_componentSet_iff]
    exact ⟨fun ⟨hL, _⟩ ↦ hL, fun hL ↦ ⟨hL, SimpleGraph.ConnectedComponent.sound (hreach_mid ⟨L,
      hL⟩)⟩⟩
  exact ⟨L₀, L₁, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hopt₀, hopt₁, hopt_half, hsub,
    G.connectedComponentMk vmid, hcomp_eq⟩

end Papers.arxiv_2507_12447
