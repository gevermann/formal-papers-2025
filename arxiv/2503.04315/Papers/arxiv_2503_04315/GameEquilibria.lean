module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuang Liu, Yihan Wang, Yifan Zhu, Yibo
   Miao, Xiao-Shan Gao, "Provable Robust Overfitting Mitigation in Wasserstein Distributionally
   Robust Optimization", arXiv:2503.04315 (v1), https://arxiv.org/abs/2503.04315v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04315.Defs

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.Optimization.Minimax.SionMinimax
import PaperLib.Topology.FixedPoint.ProbabilityMeasure
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous

/-!
# Game-Theoretic Equilibria and Minimax Duality for SR-WDRO (`arXiv:2503.04315v1`)

This module formalizes the compactness, attainment, Stackelberg equilibrium, and minimax / Nash
equilibrium theory of Section 4.3 and Appendix A.4 of Liu–Wang–Zhu–Miao–Gao, *Provable Robust
Overfitting Mitigation in Wasserstein Distributionally Robust Optimization*
(`arXiv:2503.04315v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_04315.upperSemicontinuous_integral_probabilityMeasure`,
  `Papers.arxiv_2503_04315.lowerSemicontinuousOn_integral_of_lossAssumption`: weak upper
  semicontinuity of expectations of lower-bounded upper semicontinuous integrands on compact
  spaces and parameter lower semicontinuity via Fatou's lemma under `LossAssumption`.
- `Papers.arxiv_2503_04315.example_lossAssumption_quadratic`: joint intended-domain
  inhabitation witness for `LossAssumption`, convexity, compactness, and ambiguity nonemptiness.
- `Papers.arxiv_2503_04315.isCompact_ambiguitySet`,
  `Papers.arxiv_2503_04315.exists_isMaxOn_srWdroLoss`: weak compactness of `ambiguitySet` and
  inner-supremum attainment for `srWdroLoss`.
- `Papers.arxiv_2503_04315.lowerSemicontinuousOn_srWdroLoss`,
  `Papers.arxiv_2503_04315.stackelberg_equilibrium_exists`: lower semicontinuity of `srWdroLoss`
  and existence of a Stackelberg equilibrium on compact parameter sets.
- `Papers.arxiv_2503_04315.convex_ambiguitySet_toMeasure`,
  `Papers.arxiv_2503_04315.minimax_theorem`,
  `Papers.arxiv_2503_04315.nash_equilibrium_exists`: $\mathbb{R}_{\ge 0}$-convexity of
  `ambiguitySet`, noncompact--compact Sion minimax equality with adversary attainment, and
  saddle-point / zero-sum Nash equilibrium existence on compact convex parameter sets.

## Source correspondence

- `main.tex:403-411`: Assumption 8 (, `LossAssumption` in `Defs.lean`),
  witnessed by `example_lossAssumption_quadratic`.
- `main.tex:416-419`, `1299-1324`: Proposition 9 (,
  `isCompact_ambiguitySet`, `exists_isMaxOn_srWdroLoss`).
- `main.tex:425-429`, `1327-1343`: Theorem 10 (,
  `lowerSemicontinuousOn_srWdroLoss`, `stackelberg_equilibrium_exists`).
- `main.tex:435-442`, `1354-1376`: Theorem 11 (,
  `convex_ambiguitySet_toMeasure`, `minimax_theorem`, `nash_equilibrium_exists`).
-/

public section

namespace Papers.arxiv_2503_04315

open Filter MeasureTheory InformationTheory Metric Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

section Semicontinuity

/-- Expectation against a Borel probability measure of a lower-bounded upper semicontinuous real
function on a compact pseudometric space is upper semicontinuous for the topology of weak
convergence. -/
theorem upperSemicontinuous_integral_probabilityMeasure
    {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {f : Z → ℝ} (hf : UpperSemicontinuous f) (hbdd : BddBelow (Set.range f)) :
    UpperSemicontinuous (fun μ : ProbabilityMeasure Z ↦ ∫ z, f z ∂(μ : Measure Z)) := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd_above : BddAbove (Set.range f) := by
    simpa only [Set.image_univ] using
      UpperSemicontinuousOn.bddAbove_of_isCompact isCompact_univ
        (hf.upperSemicontinuousOn Set.univ)
  obtain ⟨M, hM⟩ := hbdd_above
  have hint : ∀ μ : ProbabilityMeasure Z, Integrable f (μ : Measure Z) := fun μ ↦
    Integrable.of_mem_Icc m M hf.measurable.aemeasurable
      (.of_forall fun z ↦ ⟨hm ⟨z, rfl⟩, hM ⟨z, rfl⟩⟩)
  have hle : ∀ μ : ProbabilityMeasure Z, ∫ z, f z ∂(μ : Measure Z) ≤ M := fun μ ↦ by
    calc ∫ z, f z ∂(μ : Measure Z)
        ≤ ∫ _ : Z, M ∂(μ : Measure Z) :=
          integral_mono (hint μ) (integrable_const M) (fun z ↦ hM ⟨z, rfl⟩)
      _ = M := by simp
  let g : Z → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (M - f z)
  have hg_lsc : LowerSemicontinuous g := by
    have hsub : LowerSemicontinuous (fun z ↦ M - f z) := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro c
      have hpre : (fun z ↦ M - f z) ⁻¹' Set.Ioi c = f ⁻¹' Set.Iio (M - c) := by
        ext z; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]; exact lt_sub_comm
      rw [hpre]
      exact hf.isOpen_preimage (M - c)
    exact ENNReal.continuous_ofReal.comp_lowerSemicontinuous hsub
      (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)
  have hI_lsc :
      LowerSemicontinuous (fun μ : ProbabilityMeasure Z ↦ ∫⁻ z, g z ∂(μ : Measure Z)) :=
    TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure hg_lsc
  have hlint_eq : ∀ μ : ProbabilityMeasure Z,
      ∫⁻ z, g z ∂(μ : Measure Z) = ENNReal.ofReal (M - ∫ z, f z ∂(μ : Measure Z)) := by
    intro μ
    have h1 : ∫ z, M - f z ∂(μ : Measure Z) = M - ∫ z, f z ∂(μ : Measure Z) := by
      rw [integral_sub (integrable_const M) (hint μ), integral_const]; simp
    have h2 := ofReal_integral_eq_lintegral_ofReal ((integrable_const M).sub (hint μ))
      (.of_forall fun z ↦ sub_nonneg.mpr (hM ⟨z, rfl⟩))
    simpa only [g, Pi.sub_apply, h1] using h2.symm
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro c
  by_cases hMc : M < c
  · have hpre : (fun μ : ProbabilityMeasure Z ↦ ∫ z, f z ∂(μ : Measure Z)) ⁻¹' Set.Iio c =
        Set.univ := by
      ext μ
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_univ, iff_true]
      exact (hle μ).trans_lt hMc
    rw [hpre]
    exact isOpen_univ
  · push Not at hMc
    have hpre : (fun μ : ProbabilityMeasure Z ↦ ∫ z, f z ∂(μ : Measure Z)) ⁻¹' Set.Iio c =
        (fun μ : ProbabilityMeasure Z ↦ ∫⁻ z, g z ∂(μ : Measure Z)) ⁻¹'
          Set.Ioi (ENNReal.ofReal (M - c)) := by
      ext μ
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, hlint_eq μ]
      constructor
      · exact fun hlt ↦
          (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr (hlt.trans_le hMc))).mpr (by linarith)
      · intro hlt
        by_contra! hge
        exact not_lt_of_ge (ENNReal.ofReal_le_ofReal (by linarith)) hlt
    rw [hpre]
    exact hI_lsc.isOpen_preimage (ENNReal.ofReal (M - c))

/-- Under `LossAssumption` on a first-countable parameter space $\Theta$ and compact data space
$\mathcal{Z}$, the expected loss $\theta \mapsto \mathbb{E}_{\mathcal{D}'}[L(\theta, z)]$ is
lower semicontinuous on $\Theta_0$ for every probability measure $\mathcal{D}'$. -/
theorem lowerSemicontinuousOn_integral_of_lossAssumption
    {Θ Z : Type*} [TopologicalSpace Θ] [FirstCountableTopology Θ]
    [PseudoMetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {Θ₀ : Set Θ} {p : ℝ≥0} {L : Θ → Z → ℝ}
    (hL : LossAssumption Θ₀ p L) (D' : ProbabilityMeasure Z) :
    LowerSemicontinuousOn (fun θ ↦ ∫ z, L θ z ∂(D' : Measure Z)) Θ₀ := by
  classical
  intro θ₀ hθ₀ b hb
  rcases lt_or_ge b 0 with hb_neg | hb_nonneg
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact hb_neg.trans_le (integral_nonneg fun z ↦ hL.nonneg θ hθ z)
  · let f : Θ → Z → ℝ≥0∞ := fun θ z ↦ if θ ∈ Θ₀ then ENNReal.ofReal (L θ z) else 0
    have hf_meas : ∀ θ : Θ, Measurable (f θ) := fun θ ↦ by
      by_cases hθ : θ ∈ Θ₀
      · simp only [f, hθ, ↓reduceIte]; exact (hL.usc_snd θ hθ).measurable.ennreal_ofReal
      · simp only [f, hθ, ↓reduceIte]; exact measurable_const
    have hI_eq : ∀ θ ∈ Θ₀,
        ∫⁻ z, f θ z ∂(D' : Measure Z) = ENNReal.ofReal (∫ z, L θ z ∂(D' : Measure Z)) := by
      intro θ hθ
      have hfun : f θ = fun z ↦ ENNReal.ofReal (L θ z) := funext fun z ↦ by simp [f, hθ]
      rw [hfun, ← ofReal_integral_eq_lintegral_ofReal (hL.integrable hθ (D' : Measure Z))
        (.of_forall (hL.nonneg θ hθ))]
    have hpt : ∀ z : Z, ENNReal.ofReal (L θ₀ z) ≤ liminf (fun θ ↦ f θ z) (𝓝[Θ₀] θ₀) := by
      intro z
      have hle : ENNReal.ofReal (L θ₀ z) ≤
          liminf (fun θ ↦ ENNReal.ofReal (L θ z)) (𝓝[Θ₀] θ₀) :=
        lowerSemicontinuousWithinAt_iff_le_liminf.mp <|
          ENNReal.continuous_ofReal.continuousAt.comp_lowerSemicontinuousWithinAt
            (hL.lsc_fst z θ₀ hθ₀) (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)
      have hev : (fun θ ↦ ENNReal.ofReal (L θ z)) =ᶠ[𝓝[Θ₀] θ₀] fun θ ↦ f θ z := by
        filter_upwards [self_mem_nhdsWithin] with θ hθ
        simp [f, hθ]
      rwa [liminf_congr hev] at hle
    have hfatou : ENNReal.ofReal (∫ z, L θ₀ z ∂(D' : Measure Z)) ≤
        liminf (fun θ ↦ ∫⁻ z, f θ z ∂(D' : Measure Z)) (𝓝[Θ₀] θ₀) := by
      calc ENNReal.ofReal (∫ z, L θ₀ z ∂(D' : Measure Z))
          = ∫⁻ z, f θ₀ z ∂(D' : Measure Z) := (hI_eq θ₀ hθ₀).symm
        _ = ∫⁻ z, ENNReal.ofReal (L θ₀ z) ∂(D' : Measure Z) :=
            lintegral_congr fun z ↦ by simp [f, hθ₀]
        _ ≤ ∫⁻ z, liminf (fun θ ↦ f θ z) (𝓝[Θ₀] θ₀) ∂(D' : Measure Z) := lintegral_mono hpt
        _ ≤ liminf (fun θ ↦ ∫⁻ z, f θ z ∂(D' : Measure Z)) (𝓝[Θ₀] θ₀) :=
            MeasureTheory.lintegral_liminf_le hf_meas
    have hlt_enn : ENNReal.ofReal b <
        liminf (fun θ ↦ ∫⁻ z, f θ z ∂(D' : Measure Z)) (𝓝[Θ₀] θ₀) :=
      ((ENNReal.ofReal_lt_ofReal_iff (hb_nonneg.trans_lt hb)).mpr hb).trans_le hfatou
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt_enn, self_mem_nhdsWithin] with
      θ hltθ hθ
    rw [hI_eq θ hθ] at hltθ
    by_contra! hle
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hltθ

/-- Concrete intended-domain inhabitation witness for `LossAssumption`, convexity, compactness,
and ambiguity-set nonemptiness: quadratic loss $L(\theta, z) = (\theta - z)^2$ on
$\Theta_0 = [-1, 1] \subseteq \mathbb{R}$ and $\mathcal{Z} = [0, 1]$ with $p = 2$. -/
theorem example_lossAssumption_quadratic :
    let Θ₀ : Set ℝ := Set.Icc (-1 : ℝ) 1
    let Z := Set.Icc (0 : ℝ) 1
    let p : ℝ≥0 := 2
    let L : ℝ → Z → ℝ := fun θ z ↦ (θ - (z : ℝ)) ^ 2
    let D₀ : ProbabilityMeasure Z :=
      ⟨Measure.dirac ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, Measure.dirac.isProbabilityMeasure⟩
    LossAssumption Θ₀ p L ∧ Θ₀.Nonempty ∧ IsCompact Θ₀ ∧ Convex ℝ Θ₀ ∧
      (∀ z : Z, ConvexOn ℝ Θ₀ (fun θ ↦ L θ z)) ∧
      (ambiguitySet p (1 : ℝ≥0) (1 : ℝ≥0) D₀).Nonempty := by
  dsimp only
  have hconv_set : Convex ℝ (Set.Icc (-1 : ℝ) 1) := convex_Icc (-1 : ℝ) 1
  have hL : LossAssumption (Set.Icc (-1 : ℝ) 1) (2 : ℝ≥0)
      (fun θ (z : Set.Icc (0 : ℝ) 1) ↦ (θ - (z : ℝ)) ^ 2) := by
    refine ⟨fun _ _ _ ↦ sq_nonneg _, fun θ _ ↦ ?_, fun z ↦ ?_, fun θ hθ ↦ ?_⟩
    · exact (by fun_prop : Continuous fun z : Set.Icc (0 : ℝ) 1 ↦
        (θ - (z : ℝ)) ^ 2).upperSemicontinuous
    · exact (by fun_prop : Continuous fun θ : ℝ ↦
        (θ - (z : ℝ)) ^ 2).continuousOn.lowerSemicontinuousOn
    · refine ⟨4, by norm_num, ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, 1, by norm_num,
        by norm_num, fun z ↦ ?_⟩
      have hsq : (θ - (z : ℝ)) ^ 2 ≤ 4 := by
        have h1 : |θ - (z : ℝ)| ≤ 2 := by
          rw [abs_le]
          constructor <;> linarith [hθ.1, hθ.2, z.2.1, z.2.2]
        nlinarith [abs_nonneg (θ - (z : ℝ)), sq_abs (θ - (z : ℝ))]
      have hd : 0 ≤ dist z ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ ^ (1 : ℝ) := by positivity
      linarith
  refine ⟨hL, ⟨0, by norm_num⟩, isCompact_Icc, hconv_set, fun z ↦ ?_, ?_⟩
  · refine ⟨hconv_set, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have ha1 : 1 - a = b := by linarith
    have hlin : a * x + b * y - (z : ℝ) = a * (x - (z : ℝ)) + b * (y - (z : ℝ)) := by
      calc a * x + b * y - (z : ℝ)
          = a * x + b * y - (a + b) * (z : ℝ) := by rw [hab, one_mul]
        _ = a * (x - (z : ℝ)) + b * (y - (z : ℝ)) := by ring
    simp only [smul_eq_mul]
    have hdiff : a * (x - (z : ℝ)) ^ 2 + b * (y - (z : ℝ)) ^ 2 -
        (a * (x - (z : ℝ)) + b * (y - (z : ℝ))) ^ 2 =
        a * b * ((x - (z : ℝ)) - (y - (z : ℝ))) ^ 2 := by
      rw [← ha1]; ring
    have hnonneg : 0 ≤ a * b * ((x - (z : ℝ)) - (y - (z : ℝ))) ^ 2 := by positivity
    rw [hlin]
    linarith
  · exact ambiguitySet_nonempty measurable_edist (2 : ℝ≥0) 1 1 _

end Semicontinuity

section AmbiguityCompactness

/-- The SR-WDRO ambiguity set `ambiguitySet p ε γ D₀` is compact in `ProbabilityMeasure Z` for
the weak topology when `Z` is a compact Borel metric space. -/
theorem isCompact_ambiguitySet
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (p ε γ : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    IsCompact (ambiguitySet p ε γ D₀) := by
  let S : Set (ProbabilityMeasure Z × ProbabilityMeasure Z) :=
    {q | TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure q.1.toMeasure ≤ ε ∧
      klDiv (q.1 : Measure Z) (q.2 : Measure Z) ≤ γ}
  have hS_eq : ambiguitySet p ε γ D₀ = Prod.snd '' S := by
    ext D'
    simp only [mem_ambiguitySet_iff, Set.mem_image, Prod.exists]
    exact ⟨fun ⟨D'', hW, hK⟩ ↦ ⟨D'', D', ⟨hW, hK⟩, rfl⟩,
      fun ⟨D'', _, ⟨hW, hK⟩, rfl⟩ ↦ ⟨D'', hW, hK⟩⟩
  have hS₁ : IsClosed {q : ProbabilityMeasure Z × ProbabilityMeasure Z |
      TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure q.1.toMeasure ≤ ε} :=
    ((TauCeti.lowerSemicontinuous_wassersteinEDist (X := Z) (p : ℝ≥0∞)).comp
      (continuous_const.prodMk continuous_fst)).isClosed_preimage (ε : ℝ≥0∞)
  have hS₂ : IsClosed {q : ProbabilityMeasure Z × ProbabilityMeasure Z |
      klDiv (q.1 : Measure Z) (q.2 : Measure Z) ≤ γ} :=
    (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure (α := Z)).isClosed_preimage (γ : ℝ≥0∞)
  rw [hS_eq]
  exact (hS₁.inter hS₂).isCompact.image continuous_snd

/-- Under `LossAssumption` on a compact Borel pseudometric space, the expected losses over
`ambiguitySet` are bounded above for every $\theta \in \Theta_0$. -/
theorem bddAbove_integral_ambiguitySet
    {Θ Z : Type*} [TopologicalSpace Θ]
    [PseudoMetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {Θ₀ : Set Θ} {p : ℝ≥0} {L : Θ → Z → ℝ}
    (hL : LossAssumption Θ₀ p L) {θ : Θ} (hθ : θ ∈ Θ₀)
    (ε γ : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    BddAbove ((fun μ : ProbabilityMeasure Z ↦ ∫ z, L θ z ∂(μ : Measure Z)) ''
      ambiguitySet p ε γ D₀) := by
  obtain ⟨M, hM⟩ := hL.bddAbove_range hθ
  refine ⟨M, ?_⟩
  rintro _ ⟨μ, _, rfl⟩
  calc ∫ z, L θ z ∂(μ : Measure Z)
      ≤ ∫ _ : Z, M ∂(μ : Measure Z) :=
        integral_mono (hL.integrable hθ (μ : Measure Z)) (integrable_const M)
          (fun z ↦ hM ⟨z, rfl⟩)
    _ = M := by simp

/-- Inner maximization attainment: under `LossAssumption`, for any $\theta \in \Theta_0$ the
supremum `srWdroLoss p ε γ (L θ) D₀` is finite and attained by some
$\mathcal{D}' \in \mathcal{U}(\mathcal{D}_0)$. -/
theorem exists_isMaxOn_srWdroLoss
    {Θ Z : Type*} [TopologicalSpace Θ]
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {Θ₀ : Set Θ} {p : ℝ≥0} {L : Θ → Z → ℝ}
    (hL : LossAssumption Θ₀ p L) {θ : Θ} (hθ : θ ∈ Θ₀)
    (ε γ : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    ∃ D' ∈ ambiguitySet p ε γ D₀,
      IsMaxOn (fun μ : ProbabilityMeasure Z ↦ ∫ z, L θ z ∂(μ : Measure Z))
        (ambiguitySet p ε γ D₀) D' ∧
      ∫ z, L θ z ∂(D' : Measure Z) = srWdroLoss p ε γ (L θ) D₀ := by
  have hne : (ambiguitySet p ε γ D₀).Nonempty :=
    ambiguitySet_nonempty measurable_edist p ε γ D₀
  have husc : UpperSemicontinuous (fun μ : ProbabilityMeasure Z ↦
      ∫ z, L θ z ∂(μ : Measure Z)) :=
    upperSemicontinuous_integral_probabilityMeasure (hL.usc_snd θ hθ)
      ⟨0, Set.forall_mem_range.2 (hL.nonneg θ hθ)⟩
  obtain ⟨D', hmem, hmax⟩ :=
    (husc.upperSemicontinuousOn _).exists_isMaxOn hne (isCompact_ambiguitySet p ε γ D₀)
  refine ⟨D', hmem, hmax, le_antisymm
    (integral_le_srWdroLoss (bddAbove_integral_ambiguitySet hL hθ ε γ D₀) hmem) ?_⟩
  exact srWdroLoss_le hne fun μ hμ ↦ hmax hμ

end AmbiguityCompactness

section StackelbergEquilibrium

/-- Lower semicontinuity of the statistically robust loss $\theta \mapsto
\mathcal{L}_{\varepsilon, \gamma}(\theta, \mathcal{D}_0)$ on $\Theta_0$ under `LossAssumption`
in a first-countable parameter space. -/
theorem lowerSemicontinuousOn_srWdroLoss
    {Θ Z : Type*} [TopologicalSpace Θ] [FirstCountableTopology Θ]
    [PseudoMetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {Θ₀ : Set Θ} {p : ℝ≥0} {L : Θ → Z → ℝ}
    (hL : LossAssumption Θ₀ p L) (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (ε γ : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    LowerSemicontinuousOn (fun θ ↦ srWdroLoss p ε γ (L θ) D₀) Θ₀ := by
  have hne : (ambiguitySet p ε γ D₀).Nonempty := ambiguitySet_nonempty hd p ε γ D₀
  let U := ambiguitySet p ε γ D₀
  have hU_nonempty : Nonempty U := hne.to_subtype
  have hbdd_sup : ∀ θ ∈ Θ₀,
      BddAbove (Set.range fun D' : U ↦ ∫ z, L θ z ∂(D'.1 : Measure Z)) := by
    intro θ hθ
    obtain ⟨M, hM⟩ := bddAbove_integral_ambiguitySet hL hθ ε γ D₀
    exact ⟨M, by rintro _ ⟨D', rfl⟩; exact hM ⟨D'.1, D'.2, rfl⟩⟩
  have hlsc_iSup : LowerSemicontinuousOn
      (fun θ ↦ ⨆ D' : U, ∫ z, L θ z ∂(D'.1 : Measure Z)) Θ₀ :=
    lowerSemicontinuousOn_ciSup hbdd_sup fun D' ↦
      lowerSemicontinuousOn_integral_of_lossAssumption hL D'.1
  have hcongr : ∀ θ ∈ Θ₀,
      (⨆ D' : U, ∫ z, L θ z ∂(D'.1 : Measure Z)) = srWdroLoss p ε γ (L θ) D₀ := by
    intro θ hθ
    rw [srWdroLoss_def]
    have hbdd := bddAbove_integral_ambiguitySet hL hθ ε γ D₀
    refine le_antisymm (ciSup_le fun D' ↦ le_csSup hbdd ⟨D'.1, D'.2, rfl⟩) ?_
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨D', hD', rfl⟩
    exact le_ciSup (hbdd_sup θ hθ) ⟨D', hD'⟩
  intro θ hθ
  exact LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hlsc_iSup θ hθ) hθ
    (Filter.mem_of_superset self_mem_nhdsWithin fun θ' hθ' ↦ hcongr θ' hθ')

/-- Existence of a Stackelberg equilibrium $(\theta^*, \mathcal{D}'^*)$ for the SR-WDRO zero-sum
game when $\Theta_0$ is nonempty and compact in a first-countable space. -/
theorem stackelberg_equilibrium_exists
    {Θ Z : Type*} [TopologicalSpace Θ] [FirstCountableTopology Θ]
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {Θ₀ : Set Θ} {p : ℝ≥0} {L : Θ → Z → ℝ}
    (hΘ₀_ne : Θ₀.Nonempty) (hΘ₀_comp : IsCompact Θ₀)
    (hL : LossAssumption Θ₀ p L) (ε γ : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    ∃ θStar ∈ Θ₀, ∃ DStar ∈ ambiguitySet p ε γ D₀,
      IsStackelbergEquilibriumOn Θ₀ (ambiguitySet p ε γ D₀)
        (fun θ D' ↦ ∫ z, L θ z ∂(D' : Measure Z)) θStar DStar ∧
      ∫ z, L θStar z ∂(DStar : Measure Z) = srWdroLoss p ε γ (L θStar) D₀ ∧
      IsMinOn (fun θ ↦ srWdroLoss p ε γ (L θ) D₀) Θ₀ θStar := by
  have hlsc : LowerSemicontinuousOn (fun θ ↦ srWdroLoss p ε γ (L θ) D₀) Θ₀ :=
    lowerSemicontinuousOn_srWdroLoss hL measurable_edist ε γ D₀
  obtain ⟨θStar, hθStar, hmin⟩ := hlsc.exists_isMinOn hΘ₀_ne hΘ₀_comp
  obtain ⟨DStar, hDStar, hmax, hval⟩ := exists_isMaxOn_srWdroLoss hL hθStar ε γ D₀
  have hne : (ambiguitySet p ε γ D₀).Nonempty :=
    ambiguitySet_nonempty measurable_edist p ε γ D₀
  refine ⟨θStar, hθStar, DStar, hDStar, ?_, hval, hmin⟩
  rw [isStackelbergEquilibriumOn_iff]
  refine ⟨hθStar, mem_bestResponse_iff.mpr ⟨hDStar, hmax⟩, fun θ' hθ' D'' hD'' ↦ ?_⟩
  rcases mem_bestResponse_iff.mp hD'' with ⟨hD''_mem, hD''_max⟩
  have hval' : ∫ z, L θ' z ∂(D'' : Measure Z) = srWdroLoss p ε γ (L θ') D₀ :=
    le_antisymm (integral_le_srWdroLoss (bddAbove_integral_ambiguitySet hL hθ' ε γ D₀) hD''_mem)
      (srWdroLoss_le hne fun μ hμ ↦ hD''_max hμ)
  rw [hval, hval']
  exact hmin hθ'

end StackelbergEquilibrium

section MinimaxAndNash

private lemma isProbabilityMeasure_nnreal_mix {Z : Type*} [MeasurableSpace Z]
    (D₁ D₂ : ProbabilityMeasure Z) {a b : ℝ≥0} (hab : a + b = 1) :
    IsProbabilityMeasure (a • (D₁ : Measure Z) + b • (D₂ : Measure Z)) :=
  ⟨by simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
    ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩

private lemma convex_wassersteinBall_toMeasure
    {Z : Type*} [PseudoEMetricSpace Z] [MeasurableSpace Z]
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    {p ε : ℝ≥0} {D₀ D₁'' D₂'' : ProbabilityMeasure Z}
    (h₁ : TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure D₁''.toMeasure ≤ ε)
    (h₂ : TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure D₂''.toMeasure ≤ ε)
    {a b : ℝ≥0} (hab : a + b = 1) :
    let D'' : ProbabilityMeasure Z :=
      ⟨a • (D₁'' : Measure Z) + b • (D₂'' : Measure Z),
        isProbabilityMeasure_nnreal_mix D₁'' D₂'' hab⟩
    TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure D''.toMeasure ≤ ε := by
  intro D''
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [ENNReal.coe_zero]
    rw [TauCeti.wassersteinEDist_exponent_zero hd
      ⟨D₀.toMeasure.prod D''.toMeasure, TauCeti.isCoupling_prod D₀.toMeasure D''.toMeasure⟩]
    exact zero_le
  · have hp_enn0 : (p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hp0
    have hp_top : (p : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    have hp_pos : 0 < (p : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hp0)
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    obtain ⟨π₁, hπ₁, hnorm₁⟩ := TauCeti.wassersteinEDist_lt_iff.mp (h₁.trans_lt hr)
    obtain ⟨π₂, hπ₂, hnorm₂⟩ := TauCeti.wassersteinEDist_lt_iff.mp (h₂.trans_lt hr)
    let π : Measure (Z × Z) := (a : ℝ≥0∞) • π₁ + (b : ℝ≥0∞) • π₂
    have hπ : TauCeti.IsCoupling π D₀.toMeasure D''.toMeasure := by
      have hleft : (a : ℝ≥0∞) • D₀.toMeasure + (b : ℝ≥0∞) • D₀.toMeasure = D₀.toMeasure := by
        rw [← add_smul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_smul]
      simpa only [hleft, show (a : ℝ≥0∞) • D₁''.toMeasure + (b : ℝ≥0∞) • D₂''.toMeasure =
        D''.toMeasure from rfl] using (hπ₁.smul (a : ℝ≥0∞)).add (hπ₂.smul (b : ℝ≥0∞))
    have hpow : ∀ {π' : Measure (Z × Z)},
        eLpNorm (fun z : Z × Z ↦ edist z.1 z.2) (p : ℝ≥0∞) π' < r →
        ∫⁻ z, edist z.1 z.2 ^ (p : ℝ) ∂π' ≤ r ^ (p : ℝ) := fun hnorm ↦ by
      simpa only [ENNReal.coe_toReal] using
        (TauCeti.eLpNorm_rpow_eq_lintegral hp_enn0 hp_top hd.aemeasurable).symm.trans_le
          (ENNReal.rpow_le_rpow hnorm.le hp_pos.le)
    have hpow_mix : TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure D''.toMeasure ^ (p : ℝ) ≤
        r ^ (p : ℝ) := by
      calc TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure D''.toMeasure ^ (p : ℝ)
          ≤ ∫⁻ z, edist z.1 z.2 ^ (p : ℝ) ∂π := by
            simpa only [ENNReal.coe_toReal] using
              TauCeti.wassersteinEDist_rpow_le_lintegral hd hp_enn0 hp_top hπ
        _ = (a : ℝ≥0∞) * ∫⁻ z, edist z.1 z.2 ^ (p : ℝ) ∂π₁ +
              (b : ℝ≥0∞) * ∫⁻ z, edist z.1 z.2 ^ (p : ℝ) ∂π₂ := by
            simp only [π, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
        _ ≤ (a : ℝ≥0∞) * r ^ (p : ℝ) + (b : ℝ≥0∞) * r ^ (p : ℝ) := by
            gcongr; exacts [hpow hnorm₁, hpow hnorm₂]
        _ = r ^ (p : ℝ) := by
            rw [← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]
    have hroot :
        (TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure D''.toMeasure ^ (p : ℝ)) ^
          (1 / (p : ℝ)) ≤ (r ^ (p : ℝ)) ^ (1 / (p : ℝ)) :=
      ENNReal.rpow_le_rpow hpow_mix (by positivity)
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne',
      ENNReal.rpow_one, ENNReal.rpow_one] at hroot

/-- The underlying `Measure` image of `ambiguitySet p ε γ D₀` is $\mathbb{R}_{\ge 0}$-convex. -/
theorem convex_ambiguitySet_toMeasure
    {Z : Type*} [PseudoEMetricSpace Z] [MeasurableSpace Z]
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (p ε γ : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure Z → Measure Z) '' ambiguitySet p ε γ D₀) := by
  rintro _ ⟨D₁', hD₁', rfl⟩ _ ⟨D₂', hD₂', rfl⟩ a b _ _ hab
  rcases mem_ambiguitySet_iff.mp hD₁' with ⟨D₁'', hW₁, hK₁⟩
  rcases mem_ambiguitySet_iff.mp hD₂' with ⟨D₂'', hW₂, hK₂⟩
  let D'' : ProbabilityMeasure Z :=
    ⟨a • (D₁'' : Measure Z) + b • (D₂'' : Measure Z),
      isProbabilityMeasure_nnreal_mix D₁'' D₂'' hab⟩
  let D' : ProbabilityMeasure Z :=
    ⟨a • (D₁' : Measure Z) + b • (D₂' : Measure Z),
      isProbabilityMeasure_nnreal_mix D₁' D₂' hab⟩
  have hW : TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure D''.toMeasure ≤ ε :=
    convex_wassersteinBall_toMeasure hd hW₁ hW₂ hab
  have hK : klDiv (D'' : Measure Z) (D' : Measure Z) ≤ γ := by
    calc klDiv (a • (D₁'' : Measure Z) + b • (D₂'' : Measure Z))
            (a • (D₁' : Measure Z) + b • (D₂' : Measure Z))
        ≤ (a : ℝ≥0∞) * klDiv (D₁'' : Measure Z) (D₁' : Measure Z) +
            (b : ℝ≥0∞) * klDiv (D₂'' : Measure Z) (D₂' : Measure Z) :=
          InformationTheory.klDiv_smul_add_smul_le_add hab
      _ ≤ (a : ℝ≥0∞) * (γ : ℝ≥0∞) + (b : ℝ≥0∞) * (γ : ℝ≥0∞) := by gcongr
      _ = (γ : ℝ≥0∞) := by rw [← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]
  exact ⟨D', mem_ambiguitySet_iff.mpr ⟨D'', hW, hK⟩, rfl⟩

/-- Noncompact--compact minimax theorem (without assuming compactness of $\Theta_0$): under
`LossAssumption` and convexity of $L(\cdot, z)$ on nonempty $\Theta_0 \subseteq E$, the maximin
and minimax values coincide and the adversary's outer maximum is attained at some
$\mathcal{D}^* \in \mathcal{U}(\mathcal{D}_0)$. -/
theorem minimax_theorem
    {E Z : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FirstCountableTopology E]
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {Θ₀ : Set E} {p : ℝ≥0} {L : E → Z → ℝ}
    (hΘ₀_ne : Θ₀.Nonempty) (hL : LossAssumption Θ₀ p L)
    (hL_conv : ∀ z : Z, ConvexOn ℝ Θ₀ (fun θ ↦ L θ z))
    (ε γ : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    ∃ DStar ∈ ambiguitySet p ε γ D₀,
      sInf ((fun θ ↦ ∫ z, L θ z ∂(DStar : Measure Z)) '' Θ₀) =
        GameTheory.minimaxValue Θ₀ (ambiguitySet p ε γ D₀)
          (fun θ D' ↦ ∫ z, L θ z ∂(D' : Measure Z)) ∧
      GameTheory.maximinValue Θ₀ (ambiguitySet p ε γ D₀)
        (fun θ D' ↦ ∫ z, L θ z ∂(D' : Measure Z)) =
        GameTheory.minimaxValue Θ₀ (ambiguitySet p ε γ D₀)
          (fun θ D' ↦ ∫ z, L θ z ∂(D' : Measure Z)) := by
  classical
  let _ : Nonempty (ProbabilityMeasure Z) := ⟨D₀⟩
  let U : Set (ProbabilityMeasure Z) := ambiguitySet p ε γ D₀
  have hU_ne : U.Nonempty := ambiguitySet_nonempty measurable_edist p ε γ D₀
  have hU_comp : IsCompact U := isCompact_ambiguitySet p ε γ D₀
  have hU_conv : Convex ℝ≥0 (((↑) : ProbabilityMeasure Z → Measure Z) '' U) :=
    convex_ambiguitySet_toMeasure measurable_edist p ε γ D₀
  let ι : ProbabilityMeasure Z → WeakDual ℝ (Z →ᵇ ℝ) :=
    ProbabilityMeasure.toWeakDualBCF (Ω := Z)
  let inv : WeakDual ℝ (Z →ᵇ ℝ) → ProbabilityMeasure Z := Function.invFun ι
  have hinv : ∀ D' : ProbabilityMeasure Z, inv (ι D') = D' :=
    Function.leftInverse_invFun (injective_toWeakDualBCF (Ω := Z))
  let Y : Set (WeakDual ℝ (Z →ᵇ ℝ)) := ι '' U
  let K : E → ProbabilityMeasure Z → ℝ := fun θ D' ↦ ∫ z, L θ z ∂(D' : Measure Z)
  let K' : E → WeakDual ℝ (Z →ᵇ ℝ) → ℝ := fun θ w ↦ K θ (inv w)
  have hK'_eq : ∀ θ (D' : ProbabilityMeasure Z), K' θ (ι D') = K θ D' := fun θ D' ↦ by
    simp only [K', hinv D']
  have hY_ne : Y.Nonempty := hU_ne.image ι
  have hY_comp : IsCompact Y := hU_comp.image continuous_toWeakDualBCF
  have hY_conv : Convex ℝ Y := convex_image_toWeakDualBCF_of_convex_toMeasure hU_conv
  have hbdd_below : ∀ w ∈ Y, BddBelow ((fun θ ↦ K' θ w) '' Θ₀) := by
    rintro w ⟨D', _, rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    dsimp only; rw [hK'_eq θ D']
    exact integral_nonneg fun z ↦ hL.nonneg θ hθ z
  have hlsc : ∀ w ∈ Y, LowerSemicontinuousOn (fun θ ↦ K' θ w) Θ₀ := by
    rintro w ⟨D', _, rfl⟩
    rw [show (fun θ ↦ K' θ (ι D')) = fun θ ↦ ∫ z, L θ z ∂(D' : Measure Z) from
      funext fun θ ↦ hK'_eq θ D']
    exact lowerSemicontinuousOn_integral_of_lossAssumption hL D'
  have hqconv : ∀ w ∈ Y, QuasiconvexOn ℝ Θ₀ (fun θ ↦ K' θ w) := by
    rintro w ⟨D', _, rfl⟩
    have hΘ₀_conv : Convex ℝ Θ₀ := (hL_conv D₀.nonempty.some).1
    refine ConvexOn.quasiconvexOn ⟨hΘ₀_conv, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ ?_⟩
    dsimp only; rw [hK'_eq (a • θ₁ + b • θ₂) D', hK'_eq θ₁ D', hK'_eq θ₂ D']
    have hint₁ := hL.integrable hθ₁ (D' : Measure Z)
    have hint₂ := hL.integrable hθ₂ (D' : Measure Z)
    have hintm := hL.integrable (hΘ₀_conv hθ₁ hθ₂ ha hb hab) (D' : Measure Z)
    calc ∫ z, L (a • θ₁ + b • θ₂) z ∂(D' : Measure Z)
        ≤ ∫ z, (a * L θ₁ z + b * L θ₂ z) ∂(D' : Measure Z) := by
          refine integral_mono hintm ((hint₁.const_mul a).add (hint₂.const_mul b)) fun z ↦ ?_
          simpa only [smul_eq_mul] using (hL_conv z).2 hθ₁ hθ₂ ha hb hab
      _ = a • ∫ z, L θ₁ z ∂(D' : Measure Z) + b • ∫ z, L θ₂ z ∂(D' : Measure Z) := by
          rw [integral_add (hint₁.const_mul a) (hint₂.const_mul b),
            integral_const_mul, integral_const_mul]
          simp [smul_eq_mul]
  have husc : ∀ θ ∈ Θ₀, UpperSemicontinuousOn (fun w ↦ K' θ w) Y := by
    intro θ hθ
    rw [upperSemicontinuousOn_iff_preimage_Ici]
    intro c
    have husc_K : UpperSemicontinuous (fun D' : ProbabilityMeasure Z ↦ K θ D') :=
      upperSemicontinuous_integral_probabilityMeasure (hL.usc_snd θ hθ)
        ⟨0, Set.forall_mem_range.2 (hL.nonneg θ hθ)⟩
    have himg_closed :
        IsClosed (ι '' (U ∩ (fun D' : ProbabilityMeasure Z ↦ K θ D') ⁻¹' Set.Ici c)) :=
      ((hU_comp.inter_right (husc_K.isClosed_preimage c)).image
        continuous_toWeakDualBCF).isClosed
    refine ⟨ι '' (U ∩ (fun D' : ProbabilityMeasure Z ↦ K θ D') ⁻¹' Set.Ici c), himg_closed, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_image, Y]
    constructor
    · rintro ⟨⟨D', hD', rfl⟩, hc⟩
      rw [hK'_eq θ D'] at hc
      exact ⟨⟨D', hD', rfl⟩, D', ⟨hD', hc⟩, rfl⟩
    · rintro ⟨⟨D', hD', rfl⟩, D'', ⟨_, hK''⟩, hιeq⟩
      have hDeq : D'' = D' := injective_toWeakDualBCF hιeq
      subst hDeq
      exact ⟨⟨D'', hD', rfl⟩, by rwa [hK'_eq θ D'']⟩
  have hqconc : ∀ θ ∈ Θ₀, QuasiconcaveOn ℝ Y (fun w ↦ K' θ w) := by
    intro θ hθ
    refine ConcaveOn.quasiconcaveOn ⟨hY_conv, ?_⟩
    rintro _ ⟨D₁', hD₁', rfl⟩ _ ⟨D₂', hD₂', rfl⟩ a b ha hb hab
    let a' : ℝ≥0 := ⟨a, ha⟩
    let b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := Subtype.ext hab
    have hmem : a' • (D₁' : Measure Z) + b' • (D₂' : Measure Z) ∈
        ((↑) : ProbabilityMeasure Z → Measure Z) '' U :=
      hU_conv ⟨D₁', hD₁', rfl⟩ ⟨D₂', hD₂', rfl⟩ zero_le zero_le hab'
    rcases hmem with ⟨D', _, hD'_eq⟩
    have hdual_eq : ι D' = a • ι D₁' + b • ι D₂' := by
      refine WeakDual.toStrongDual.injective ?_
      ext f
      simp only [map_add, map_smul, WeakDual.toStrongDual_apply,
        add_apply, smul_apply, smul_eq_mul, ProbabilityMeasure.toWeakDualBCF_apply, ι]
      have hint₁ : Integrable (fun z ↦ f z) (a' • (D₁' : Measure Z)) :=
        (BoundedContinuousFunction.integrable (D₁' : Measure Z) f).smul_measure
          ENNReal.coe_ne_top
      have hint₂ : Integrable (fun z ↦ f z) (b' • (D₂' : Measure Z)) :=
        (BoundedContinuousFunction.integrable (D₂' : Measure Z) f).smul_measure
          ENNReal.coe_ne_top
      rw [hD'_eq, integral_add_measure hint₁ hint₂,
        integral_smul_nnreal_measure, integral_smul_nnreal_measure]
      rfl
    dsimp only; rw [← hdual_eq, hK'_eq θ D', hK'_eq θ D₁', hK'_eq θ D₂']
    have hK_eq : K θ D' = a • K θ D₁' + b • K θ D₂' := by
      simp only [K, hD'_eq]
      have hint₁ : Integrable (L θ) (a' • (D₁' : Measure Z)) :=
        (hL.integrable hθ (D₁' : Measure Z)).smul_measure ENNReal.coe_ne_top
      have hint₂ : Integrable (L θ) (b' • (D₂' : Measure Z)) :=
        (hL.integrable hθ (D₂' : Measure Z)).smul_measure ENNReal.coe_ne_top
      rw [integral_add_measure hint₁ hint₂,
        integral_smul_nnreal_measure, integral_smul_nnreal_measure]
      rfl
    exact hK_eq.ge
  obtain ⟨wStar, ⟨DStar, hDStar, rfl⟩, hsInf_eq, hminmax_eq⟩ :=
    Optimization.exists_sInf_eq_minimaxValue_of_quasiconvexOn
      hΘ₀_ne hY_ne hY_comp hbdd_below hlsc hqconv husc hqconc
  have himg_col : ∀ D' : ProbabilityMeasure Z,
      ((fun θ ↦ K' θ (ι D')) '' Θ₀) = (fun θ ↦ K θ D') '' Θ₀ := fun D' ↦ by
    ext r; simp only [Set.mem_image, hK'_eq]
  have himg_row : ∀ θ : E, ((fun w ↦ K' θ w) '' Y) = (fun D' ↦ K θ D') '' U := fun θ ↦ by
    ext r; simp only [Set.mem_image, Y]
    constructor
    · rintro ⟨w, ⟨D', hD', rfl⟩, rfl⟩; exact ⟨D', hD', (hK'_eq θ D').symm⟩
    · rintro ⟨D', hD', rfl⟩; exact ⟨ι D', ⟨D', hD', rfl⟩, hK'_eq θ D'⟩
  have hminimax_eq : GameTheory.minimaxValue Θ₀ Y K' = GameTheory.minimaxValue Θ₀ U K := by
    simp only [GameTheory.minimaxValue_def, himg_row]
  have hmaximin_eq : GameTheory.maximinValue Θ₀ Y K' = GameTheory.maximinValue Θ₀ U K := by
    rw [GameTheory.maximinValue_def, GameTheory.maximinValue_def]
    congr 1; ext r; simp only [Set.mem_image, Y]
    constructor
    · rintro ⟨w, ⟨D', hD', rfl⟩, rfl⟩; exact ⟨D', hD', by rw [himg_col D']⟩
    · rintro ⟨D', hD', rfl⟩; exact ⟨ι D', ⟨D', hD', rfl⟩, by rw [himg_col D']⟩
  refine ⟨DStar, hDStar, ?_, ?_⟩
  · rw [← himg_col DStar, hsInf_eq, hminimax_eq]
  · rw [← hmaximin_eq, ← hminimax_eq, hminmax_eq]

universe u

/-- Existence of a zero-sum Nash equilibrium (saddle point) $(\theta^*, \mathcal{D}^*)$ and
minimax value attainment when $\Theta_0$ is additionally compact. -/
theorem nash_equilibrium_exists
    {E Z : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FirstCountableTopology E]
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {Θ₀ : Set E} {p : ℝ≥0} {L : E → Z → ℝ}
    (hΘ₀_ne : Θ₀.Nonempty) (hΘ₀_comp : IsCompact Θ₀)
    (hL : LossAssumption Θ₀ p L)
    (hL_conv : ∀ z : Z, ConvexOn ℝ Θ₀ (fun θ ↦ L θ z))
    (ε γ : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    ∃ θStar ∈ Θ₀, ∃ DStar ∈ ambiguitySet p ε γ D₀,
      IsZeroSumNashEquilibriumOn Θ₀ (ambiguitySet p ε γ D₀)
        (fun θ D' ↦ ∫ z, L θ z ∂(D' : Measure Z)) θStar DStar ∧
      GameTheory.maximinValue Θ₀ (ambiguitySet p ε γ D₀)
        (fun θ D' ↦ ∫ z, L θ z ∂(D' : Measure Z)) =
        GameTheory.minimaxValue Θ₀ (ambiguitySet p ε γ D₀)
          (fun θ D' ↦ ∫ z, L θ z ∂(D' : Measure Z)) ∧
      ∫ z, L θStar z ∂(DStar : Measure Z) =
        GameTheory.minimaxValue Θ₀ (ambiguitySet p ε γ D₀)
          (fun θ D' ↦ ∫ z, L θ z ∂(D' : Measure Z)) := by
  let U : Set (ProbabilityMeasure Z) := ambiguitySet p ε γ D₀
  let K : E → ProbabilityMeasure Z → ℝ := fun θ D' ↦ ∫ z, L θ z ∂(D' : Measure Z)
  have hne : U.Nonempty := ambiguitySet_nonempty measurable_edist p ε γ D₀
  obtain ⟨DStar, hDStar, hDStar_inf, hminmax⟩ :=
    minimax_theorem hΘ₀_ne hL hL_conv ε γ D₀
  obtain ⟨θStar, hθStar, _, _, -, -, hmin⟩ :=
    stackelberg_equilibrium_exists hΘ₀_ne hΘ₀_comp hL ε γ D₀
  have hsr_eq : ∀ θ ∈ Θ₀,
      srWdroLoss p ε γ (L θ) D₀ = sSup ((fun D' ↦ K θ D') '' U) := fun θ _ ↦
    srWdroLoss_def p ε γ (L θ) D₀
  have hminimax_att : srWdroLoss p ε γ (L θStar) D₀ = GameTheory.minimaxValue Θ₀ U K := by
    rw [GameTheory.minimaxValue_def]
    refine le_antisymm ?_ ?_
    · refine le_csInf (hΘ₀_ne.image _) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      dsimp only; rw [← hsr_eq θ hθ]
      exact hmin hθ
    · exact csInf_le (⟨0, by
        rintro _ ⟨θ, hθ, rfl⟩
        obtain ⟨D₀', hD₀'⟩ := hne
        exact (integral_nonneg fun z ↦ hL.nonneg θ hθ z).trans
          (le_csSup (bddAbove_integral_ambiguitySet hL hθ ε γ D₀) ⟨D₀', hD₀', rfl⟩)⟩)
        ⟨θStar, hθStar, (hsr_eq θStar hθStar).symm⟩
  have hbdd_DStar : BddBelow ((fun θ ↦ K θ DStar) '' Θ₀) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact integral_nonneg fun z ↦ hL.nonneg θ hθ z
  have hsaddle : IsSaddlePointOn Θ₀ U K θStar DStar := fun θ hθ D' hD' ↦ by
    calc K θStar D'
        ≤ srWdroLoss p ε γ (L θStar) D₀ :=
          integral_le_srWdroLoss (bddAbove_integral_ambiguitySet hL hθStar ε γ D₀) hD'
      _ = GameTheory.minimaxValue Θ₀ U K := hminimax_att
      _ = sInf ((fun θ' ↦ K θ' DStar) '' Θ₀) := hDStar_inf.symm
      _ ≤ K θ DStar := csInf_le hbdd_DStar ⟨θ, hθ, rfl⟩
  have hval_eq : K θStar DStar = GameTheory.minimaxValue Θ₀ U K := by
    refine le_antisymm ?_ ?_
    · exact (integral_le_srWdroLoss (bddAbove_integral_ambiguitySet hL hθStar ε γ D₀)
        hDStar).trans_eq hminimax_att
    · exact hDStar_inf.symm.trans_le (csInf_le hbdd_DStar ⟨θStar, hθStar, rfl⟩)
  exact ⟨θStar, hθStar, DStar, hDStar,
    isZeroSumNashEquilibriumOn_iff_isSaddlePointOn.mpr ⟨hθStar, hDStar, hsaddle⟩,
    hminmax, hval_eq⟩

end MinimaxAndNash

end Papers.arxiv_2503_04315
