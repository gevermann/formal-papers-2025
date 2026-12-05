module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander C. Hille, Rainey Lyons, Adrian
   Muntean, "Invariance properties of the solution operator for measure-valued semilinear
   transport equations", arXiv:2501.18026v1, https://arxiv.org/abs/2501.18026. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18026.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Counterexamples and Joint Non-Vacuity Witnesses for `arXiv:2501.18026v1`

Formalizes compiling counterexamples to three literal statements in Hille, Lyons, and Muntean
(`arXiv:2501.18026v1`), together with a joint non-vacuity witness across both Euclidean space
$\mathbb{R}$ and the flat torus $\mathbb{T}$:

1. `disproof_uniqueness_under_pointwise_A2` (and `disproof_prop2_4_pointwise_A2_fails_uniqueness`):
   shows that literal pointwise `(A2)` (`SatisfiesA2Pointwise`, `main.tex:300-303`) does not yield
   uniqueness of mild solutions (nor does Proposition 2.4 under pointwise `(A2)`/`(A2')`).
2. `disproof_prop2_5_ii_initial_ball_lipschitz`: shows that the literal local Lipschitz quantifier
   in Proposition 2.5(ii) (`main.tex:408-412`) over initial TV balls `‖νᵢ‖_TV ≤ R` without a
   trajectory bound fails even for an admissible reaction with global existence `T* = ∞`.
3. `disproof_lemma4_2_eq_2_6_minus_sign`: shows that the minus sign in the upper bound of
   Lemma 4.2 eq. (24) (citing Ambrosio–Crippa eq. (2.6); `main.tex:620`) fails on `ℝ` for a
   positive-divergence bounded Lipschitz velocity field.
4. `nonvacuity_witness_euclidean_and_torus`: exhibits nonzero `(v, p, F, ν)` on both `.euclidean`
   and `.torus` (`d = 1`) jointly satisfying `(V1)`–`(V3)`, `(A1)`–`(A3)`, `(A2')`–`(A3')`,
   shifted positivity, `(A4_p)`, and $L^1_+ \cap L^p_+$ regularity.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_18026

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

section Helpers

private theorem norm_euclidean1_eq_abs (x : EuclideanDomain 1) : ‖x‖ = |x.ofLp 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Finset.univ_unique, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private theorem dist_domain1_eq_abs (x y : DomainType 1 .euclidean) :
    dist x y = |(x : EuclideanDomain 1).ofLp 0 - (y : EuclideanDomain 1).ofLp 0| := by
  rw [dist_eq_norm]
  exact norm_euclidean1_eq_abs ((x : EuclideanDomain 1) - y)

private theorem abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  simp only [max_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]

private theorem abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  simp only [min_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]

private def zeroVel1D : ℝ≥0 → DomainType 1 .euclidean → EuclideanDomain 1 := fun _ _ ↦ 0

private theorem isAdmissibleVelocity_zeroVel1D : IsAdmissibleVelocity zeroVel1D :=
  isAdmissibleVelocity_of_v3 ⟨fun _ ↦ 0, continuous_const, fun _ _ ↦ rfl⟩

private theorem velocitySupNorm_zeroVel1D (t : ℝ≥0) : velocitySupNorm zeroVel1D t = 0 := by
  rw [velocitySupNorm_eq_norm_toBCF zeroVel1D isAdmissibleVelocity_zeroVel1D t]
  have h0 :
      (velocityToBL zeroVel1D isAdmissibleVelocity_zeroVel1D t).toBoundedContinuousFunction =
        0 := by
    ext1 x; exact (velocityToBL_apply zeroVel1D isAdmissibleVelocity_zeroVel1D t x).trans rfl
  rw [h0, norm_zero]

private theorem flowMarkov_zeroVel1D (s t : ℝ) :
    flowMarkov zeroVel1D isAdmissibleVelocity_zeroVel1D s t =
      ContinuousLinearMap.id ℝ (FortetMourierMeasure (DomainType 1 .euclidean)) := by
  have hfl : ∀ x : DomainType 1 .euclidean,
      velocityFlow zeroVel1D isAdmissibleVelocity_zeroVel1D s t x = x := fun x ↦ by
    have hdist := dist_velocityFlow_self_any_le isAdmissibleVelocity_zeroVel1D s t x
    have hint : ∫ τ in min s t..max s t, velocitySupNorm zeroVel1D τ.toNNReal = 0 := by
      simp [velocitySupNorm_zeroVel1D]
    rw [hint] at hdist
    exact dist_le_zero.mp hdist
  ext1 μ
  refine FortetMourierMeasure.ext_of_forall_measurableSet fun A hA ↦ ?_
  rw [ContinuousLinearMap.id_apply, flowMarkov_apply, FortetMourierMeasure.map_apply
    (lipschitzWith_velocityFlow_any isAdmissibleVelocity_zeroVel1D s t).continuous.measurable μ hA]
  congr 1; ext x; simp only [Set.mem_preimage]; rw [hfl]

private theorem measureBochnerIntegral_Ioc_smul_dirac {d : ℕ} {k : DomainKind}
    (x₀ : DomainType d k) {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hg : ContinuousOn g (Set.Icc 0 t)) :
    measureBochnerIntegral (volume.restrict (Set.Ioc 0 t))
        (fun s ↦ g s • FortetMourierMeasure.dirac x₀) =
      (∫ s in (0 : ℝ)..t, g s) • FortetMourierMeasure.dirac x₀ := by
  have hcont : ContinuousOn (fun s ↦ g s • FortetMourierMeasure.dirac x₀) (Set.Icc 0 t) :=
    hg.smul continuousOn_const
  have hmeas := aestronglyMeasurable_toCompletion_of_continuousOn_Icc hcont
  obtain ⟨M, -, hM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr ht⟩
    (continuous_abs.comp_continuousOn hg)
  have hint : Integrable (fun s ↦ (g s • FortetMourierMeasure.dirac x₀).tvNorm)
      (volume.restrict (Set.Ioc 0 t)) :=
    integrable_tvNorm_of_continuousOn_Icc_bdd hcont fun s hs ↦ by
      rw [FortetMourierMeasure.tvNorm_smul, FortetMourierMeasure.tvNorm_dirac, mul_one]
      exact hM (Set.Ioc_subset_Icc_self hs)
  refine (eq_measureBochnerIntegral_of_toCompletionₗᵢ_eq (volume.restrict (Set.Ioc 0 t))
    hmeas hint ?_).symm
  have heq : (fun s ↦ FortetMourierMeasure.toCompletionₗᵢ (g s • FortetMourierMeasure.dirac x₀)) =
      fun s ↦ g s • FortetMourierMeasure.toCompletionₗᵢ (FortetMourierMeasure.dirac x₀) := by
    ext s; rw [map_smul]
  rw [map_smul, heq, integral_smul_const, ← intervalIntegral.integral_of_le ht]

end Helpers

section Counterexample1

private def ce1TestOne : BoundedLipschitzMap (DomainType 1 .euclidean) ℝ :=
  BoundedLipschitzMap.const (DomainType 1 .euclidean) 1

private def ce1Coeff (t : ℝ≥0) (μ : FortetMourierMeasure (DomainType 1 .euclidean)) : ℝ :=
  if (t : ℝ) ≤ 0 then 0
  else 2 * min (t : ℝ) 1 * max 0 (1 - |μ.integral ce1TestOne / (t : ℝ) ^ 2 - 1|)

private lemma ce1Coeff_nonneg (t : ℝ≥0)
    (μ : FortetMourierMeasure (DomainType 1 .euclidean)) : 0 ≤ ce1Coeff t μ := by
  dsimp only [ce1Coeff]; split_ifs <;> positivity

private lemma ce1Coeff_le_two_min (t : ℝ≥0)
    (μ : FortetMourierMeasure (DomainType 1 .euclidean)) :
    ce1Coeff t μ ≤ 2 * min (t : ℝ) 1 := by
  dsimp only [ce1Coeff]; split_ifs with ht
  · exact mul_nonneg zero_le_two (le_min t.coe_nonneg zero_le_one)
  · exact mul_le_of_le_one_right (mul_nonneg zero_le_two (le_min t.coe_nonneg zero_le_one))
      (max_le zero_le_one (sub_le_self 1 (abs_nonneg _)))

private lemma continuous_ce1Coeff : Continuous (Function.uncurry ce1Coeff) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, μ₀⟩
  rcases eq_or_lt_of_le t₀.coe_nonneg with ht0 | ht0
  · obtain rfl : t₀ = 0 := NNReal.coe_injective ht0.symm
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / 3, by positivity, fun {p} hdist ↦ ?_⟩
    have ht_real : (p.1 : ℝ) < ε / 3 := by
      simpa [NNReal.dist_eq, Real.dist_eq, abs_of_nonneg p.1.coe_nonneg] using
        (le_max_left _ _).trans_lt hdist
    have hce0 : ce1Coeff 0 μ₀ = 0 := by simp [ce1Coeff]
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, hce0, Real.dist_eq, sub_zero,
      abs_of_nonneg (ce1Coeff_nonneg p.1 p.2)]
    linarith [ce1Coeff_le_two_min p.1 p.2, min_le_left (p.1 : ℝ) 1]
  · let g : ℝ≥0 × FortetMourierMeasure (DomainType 1 .euclidean) → ℝ := fun p ↦
      2 * min (p.1 : ℝ) 1 * max 0 (1 - |p.2.integral ce1TestOne / (p.1 : ℝ) ^ 2 - 1|)
    have hg_cont : ContinuousAt g (t₀, μ₀) := by
      have hi := FortetMourierMeasure.continuous_integral_boundedLipschitz ce1TestOne
      have hsq : ((t₀ : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 ht0.ne'
      dsimp only [g]; fun_prop (disch := exact hsq)
    refine hg_cont.congr ?_
    filter_upwards [(NNReal.continuous_coe.comp continuous_fst).continuousAt.eventually
      (lt_mem_nhds ht0)] with ⟨t, μ⟩ ht
    have hcoe : (0 : ℝ) < t := ht
    simp [g, ce1Coeff, hcoe.not_ge]

private def ce1Reaction :
    ℝ≥0 → FortetMourierMeasure (DomainType 1 .euclidean) →
      FortetMourierMeasure (DomainType 1 .euclidean) :=
  fun t μ ↦ ce1Coeff t μ • FortetMourierMeasure.dirac 0

private theorem ce1Reaction_nonneg (t : ℝ≥0)
    (μ : FortetMourierMeasure (DomainType 1 .euclidean)) : 0 ≤ ce1Reaction t μ :=
  FortetMourierMeasure.smul_nonneg (ce1Coeff_nonneg t μ) (FortetMourierMeasure.ofMeasure_nonneg _)

private theorem ce1Reaction_isPointwiseAdmissible :
    IsPointwiseAdmissibleReaction ce1Reaction := by
  refine ⟨?_, ?_, ?_⟩
  · rw [satisfiesA1_iff]; exact continuous_ce1Coeff.smul continuous_const
  · rw [satisfiesA2Pointwise_iff]
    intro t R hR
    by_cases ht : (t : ℝ) ≤ 0
    · exact ⟨1, zero_lt_one, fun μ₁ μ₂ _ _ ↦ by simp [ce1Reaction, ce1Coeff, ht]⟩
    · have ht_pos : (0 : ℝ) < t := lt_of_not_ge ht
      refine ⟨2 / (t : ℝ) ^ 2 + 1, by positivity, fun μ₁ μ₂ _ _ ↦ ?_⟩
      rw [ce1Reaction, ce1Reaction, ← sub_smul, norm_smul, FortetMourierMeasure.norm_dirac,
        mul_one, Real.norm_eq_abs]
      have h1 : |2 * min (t : ℝ) 1| ≤ 2 := by
        rw [abs_of_nonneg (mul_nonneg zero_le_two (le_min t.coe_nonneg zero_le_one))]
        linarith [min_le_right (t : ℝ) 1]
      have hdiff_i : |μ₁.integral ce1TestOne / (t : ℝ) ^ 2 -
          μ₂.integral ce1TestOne / (t : ℝ) ^ 2| ≤ ‖μ₁ - μ₂‖ / (t : ℝ) ^ 2 := by
        rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos ht_pos),
          ← FortetMourierMeasure.integral_sub_boundedLipschitz]
        have hnorm1 : ‖ce1TestOne‖ = 1 := by simp [ce1TestOne]
        gcongr; simpa [hnorm1] using
          FortetMourierMeasure.abs_integral_boundedLipschitz_le (μ₁ - μ₂) ce1TestOne
      have hdiff_c : |ce1Coeff t μ₁ - ce1Coeff t μ₂| ≤ 2 * (‖μ₁ - μ₂‖ / (t : ℝ) ^ 2) := by
        simp only [ce1Coeff, ht, ↓reduceIte, ← mul_sub, abs_mul (2 * min (t : ℝ) 1)]
        refine mul_le_mul h1 ((abs_max_sub_max_le 0 _ _).trans ?_) (abs_nonneg _) zero_le_two
        rw [show (1 - |μ₁.integral ce1TestOne / (t : ℝ) ^ 2 - 1|) -
            (1 - |μ₂.integral ce1TestOne / (t : ℝ) ^ 2 - 1|) =
            -(|μ₁.integral ce1TestOne / (t : ℝ) ^ 2 - 1| -
              |μ₂.integral ce1TestOne / (t : ℝ) ^ 2 - 1|) by ring, abs_neg]
        exact (abs_abs_sub_abs_le_abs_sub _ _).trans
          (by rw [sub_sub_sub_cancel_right]; exact hdiff_i)
      exact (hdiff_c.trans_eq
        (show 2 * (‖μ₁ - μ₂‖ / (t : ℝ) ^ 2) = (2 / (t : ℝ) ^ 2) * ‖μ₁ - μ₂‖ by ring)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · rw [satisfiesA3_iff]
    exact fun R hR ↦ ⟨2, zero_lt_two, fun t μ _ ↦ by
      rw [ce1Reaction, FortetMourierMeasure.tvNorm_smul, FortetMourierMeasure.tvNorm_dirac, mul_one,
        abs_of_nonneg (ce1Coeff_nonneg t μ)]
      exact (ce1Coeff_le_two_min t μ).trans (by linarith [min_le_right (t : ℝ) 1])⟩

private def ce1Sol1 : ℝ → FortetMourierMeasure (DomainType 1 .euclidean) := fun _ ↦ 0

private def ce1Sol2 : ℝ → FortetMourierMeasure (DomainType 1 .euclidean) :=
  fun t ↦ (t ^ 2) • FortetMourierMeasure.dirac 0

private lemma ce1Sol1_isMildSolution :
    IsMildSolutionOn zeroVel1D isAdmissibleVelocity_zeroVel1D ce1Reaction 0 1 0 ce1Sol1 := by
  refine ⟨continuousOn_const, rfl, ⟨0, fun t _ ↦ by simp [ce1Sol1]⟩, fun t ht ↦ ?_⟩
  rw [flowMarkov_zeroVel1D, ContinuousLinearMap.id_apply, zero_add]
  have hcongr : measureBochnerIntegral (volume.restrict (Set.Ioc 0 t))
      (fun s ↦ flowMarkov zeroVel1D isAdmissibleVelocity_zeroVel1D s t
        (ce1Reaction s.toNNReal (ce1Sol1 s))) =
      measureBochnerIntegral (volume.restrict (Set.Ioc 0 t)) (fun _ ↦ 0) := by
    refine measureBochnerIntegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [flowMarkov_zeroVel1D, ContinuousLinearMap.id_apply]
    simp [ce1Reaction, ce1Coeff, ce1Sol1, Real.coe_toNNReal s hs.1.le, hs.1.not_ge]
  rw [hcongr, measureBochnerIntegral_zero]; rfl

private lemma ce1Sol2_isMildSolution :
    IsMildSolutionOn zeroVel1D isAdmissibleVelocity_zeroVel1D ce1Reaction 0 1 0 ce1Sol2 := by
  refine ⟨((continuous_pow 2).smul continuous_const).continuousOn, by simp [ce1Sol2],
    ⟨1, fun t ht ↦ by
      rw [ce1Sol2, FortetMourierMeasure.tvNorm_smul, FortetMourierMeasure.tvNorm_dirac, mul_one,
        abs_of_nonneg (sq_nonneg t)]
      nlinarith [ht.1, ht.2]⟩, fun t ht ↦ ?_⟩
  rw [flowMarkov_zeroVel1D, ContinuousLinearMap.id_apply, zero_add]
  have hcongr : measureBochnerIntegral (volume.restrict (Set.Ioc 0 t))
      (fun s ↦ flowMarkov zeroVel1D isAdmissibleVelocity_zeroVel1D s t
        (ce1Reaction s.toNNReal (ce1Sol2 s))) =
      measureBochnerIntegral (volume.restrict (Set.Ioc 0 t))
        (fun s ↦ (2 * s) • FortetMourierMeasure.dirac 0) := by
    refine measureBochnerIntegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hint_s : (ce1Sol2 s).integral ce1TestOne = s ^ 2 := by
      rw [ce1Sol2, FortetMourierMeasure.integral_smul_boundedLipschitz,
        FortetMourierMeasure.integral_dirac ce1TestOne.continuous.measurable]
      simp [ce1TestOne]
    rw [flowMarkov_zeroVel1D, ContinuousLinearMap.id_apply]
    simp [ce1Reaction, ce1Coeff, Real.coe_toNNReal s hs.1.le, hs.1.not_ge, hint_s, hs.1.ne',
      min_eq_left (hs.2.trans ht.2)]
  rw [hcongr, measureBochnerIntegral_Ioc_smul_dirac (0 : DomainType 1 .euclidean) ht.1
    (g := fun s : ℝ ↦ 2 * s) (by fun_prop)]
  have hint2 : ∫ s in (0 : ℝ)..t, 2 * s = t ^ 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (f := fun s : ℝ ↦ s ^ 2) (f' := fun s : ℝ ↦ 2 * s)
      (fun s _ ↦ by simpa using (hasDerivAt_pow 2 s))
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
    linarith
  rw [hint2]; rfl

private lemma ce1Sol1_ne_ce1Sol2 : ce1Sol1 1 ≠ ce1Sol2 1 := by
  intro h; have hn := congrArg norm h; simp [ce1Sol1, ce1Sol2] at hn

/-- **Source-Note Counterexample 1**: literal pointwise `(A2)` (`SatisfiesA2Pointwise`,
`main.tex:300-303`) does not guarantee uniqueness of mild solutions (`lem:uniqueness mild solutions`
/ `prop:well-posedness`), even on `d = 1`, `.euclidean`, with `v = 0`, `ν = 0`, and
`t₀ = 0 < 1 = T`. -/
theorem disproof_uniqueness_under_pointwise_A2 :
    ¬ (∀ (d : ℕ) (k : DomainKind), 1 ≤ d →
      ∀ (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
        (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) →
          FortetMourierMeasure (DomainType d k)),
        IsPointwiseAdmissibleReaction f →
        ∀ (t₀ T : ℝ), 0 ≤ t₀ → t₀ < T →
          ∀ (ν : FortetMourierMeasure (DomainType d k))
            (μ₁ μ₂ : ℝ → FortetMourierMeasure (DomainType d k)),
            IsMildSolutionOn v hv f t₀ T ν μ₁ →
            IsMildSolutionOn v hv f t₀ T ν μ₂ →
            ∀ t ∈ Set.Icc t₀ T, μ₁ t = μ₂ t) := fun h ↦
  ce1Sol1_ne_ce1Sol2 <| h 1 .euclidean le_rfl zeroVel1D isAdmissibleVelocity_zeroVel1D
    ce1Reaction ce1Reaction_isPointwiseAdmissible 0 1 le_rfl zero_lt_one 0 ce1Sol1 ce1Sol2
    ce1Sol1_isMildSolution ce1Sol2_isMildSolution 1 ⟨zero_le_one, le_rfl⟩

/-- **Source-Note Counterexample 1 (Prop. 2.4 variant)**: taking `p = ce1Reaction` (`0 ≤ p`) and
`F = 0` yields `specificReaction p F = ce1Reaction`, so Proposition 2.4 with pointwise `(A2)` /
`(A2')` likewise fails to guarantee uniqueness of mild solutions. -/
theorem disproof_prop2_4_pointwise_A2_fails_uniqueness :
    ¬ (∀ (d : ℕ) (k : DomainKind), 1 ≤ d →
      ∀ (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
        (p : ℝ≥0 → FortetMourierMeasure (DomainType d k) →
          FortetMourierMeasure (DomainType d k))
        (F : ℝ≥0 → FortetMourierMeasure (DomainType d k) →
          BoundedLipschitzMap (DomainType d k) ℝ),
        IsPointwiseAdmissibleReaction p → (∀ t μ, 0 ≤ p t μ) →
        Continuous (Function.uncurry F) → SatisfiesA2PrimePointwise F → SatisfiesA3Prime F →
        ∀ (t₀ T : ℝ), 0 ≤ t₀ → t₀ < T →
          ∀ (ν : FortetMourierMeasure (DomainType d k))
            (μ₁ μ₂ : ℝ → FortetMourierMeasure (DomainType d k)),
            IsMildSolutionOn v hv (specificReaction p F) t₀ T ν μ₁ →
            IsMildSolutionOn v hv (specificReaction p F) t₀ T ν μ₂ →
            ∀ t ∈ Set.Icc t₀ T, μ₁ t = μ₂ t) := by
  intro h
  let F₀ : ℝ≥0 → FortetMourierMeasure (DomainType 1 .euclidean) →
      BoundedLipschitzMap (DomainType 1 .euclidean) ℝ := fun _ _ ↦ 0
  have hspec : specificReaction ce1Reaction F₀ = ce1Reaction := by
    funext t μ
    have h0 : FortetMourierMeasure.withDensityBoundedCLM
        (0 : BoundedLipschitzMap (DomainType 1 .euclidean) ℝ) = 0 :=
      norm_le_zero_iff.mp <| by
        simpa using FortetMourierMeasure.opNorm_withDensityBoundedCLM_le
          (0 : BoundedLipschitzMap (DomainType 1 .euclidean) ℝ)
    rw [specificReaction_apply, h0]; simp
  have hm1 : IsMildSolutionOn zeroVel1D isAdmissibleVelocity_zeroVel1D
      (specificReaction ce1Reaction F₀) 0 1 0 ce1Sol1 := by
    rw [hspec]; exact ce1Sol1_isMildSolution
  have hm2 : IsMildSolutionOn zeroVel1D isAdmissibleVelocity_zeroVel1D
      (specificReaction ce1Reaction F₀) 0 1 0 ce1Sol2 := by
    rw [hspec]; exact ce1Sol2_isMildSolution
  exact ce1Sol1_ne_ce1Sol2 <| h 1 .euclidean le_rfl zeroVel1D isAdmissibleVelocity_zeroVel1D
    ce1Reaction F₀ ce1Reaction_isPointwiseAdmissible ce1Reaction_nonneg continuous_const
    (fun _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ ↦ by simp [F₀]⟩)
    (fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ by simp [F₀]⟩)
    0 1 le_rfl zero_lt_one 0 ce1Sol1 ce1Sol2 hm1 hm2 1 ⟨zero_le_one, le_rfl⟩

end Counterexample1

section Counterexample2

private def ce2Pt0 : DomainType 1 .euclidean := 0

private def ce2Pt1 : DomainType 1 .euclidean := WithLp.toLp 2 fun _ ↦ (1 : ℝ)

private lemma dist_ce2Pt1_ce2Pt0 : dist ce2Pt1 ce2Pt0 = 1 := by
  rw [dist_domain1_eq_abs]
  change |(ce2Pt1 : EuclideanDomain 1).ofLp 0 - (0 : EuclideanDomain 1).ofLp 0| = 1
  simp [ce2Pt1]

private def ce2Psi0 : BoundedLipschitzMap (DomainType 1 .euclidean) ℝ :=
  BoundedLipschitzMap.cutoffBall ce2Pt0 0

private def ce2Psi1 : BoundedLipschitzMap (DomainType 1 .euclidean) ℝ :=
  BoundedLipschitzMap.cutoffBall ce2Pt1 0

private lemma norm_ce2Psi0_le_one : ‖ce2Psi0‖ ≤ 1 := BoundedLipschitzMap.norm_cutoffBall_le_one _ 0
private lemma norm_ce2Psi1_le_one : ‖ce2Psi1‖ ≤ 1 := BoundedLipschitzMap.norm_cutoffBall_le_one _ 0

private lemma ce2Psi0_pt0 : ce2Psi0 ce2Pt0 = 1 :=
  BoundedLipschitzMap.cutoffBall_eq_one_of_mem_closedBall _ 0 (Metric.mem_closedBall_self le_rfl)

private lemma ce2Psi1_pt1 : ce2Psi1 ce2Pt1 = 1 :=
  BoundedLipschitzMap.cutoffBall_eq_one_of_mem_closedBall _ 0 (Metric.mem_closedBall_self le_rfl)

private lemma ce2Psi0_pt1 : ce2Psi0 ce2Pt1 = 0 := by
  refine BoundedLipschitzMap.cutoffBall_eq_zero_of_notMem_ball ce2Pt0 0 ?_
  rw [Metric.mem_ball, dist_ce2Pt1_ce2Pt0]; norm_num

private lemma ce2Psi1_pt0 : ce2Psi1 ce2Pt0 = 0 := by
  refine BoundedLipschitzMap.cutoffBall_eq_zero_of_notMem_ball ce2Pt1 0 ?_
  rw [Metric.mem_ball, dist_comm, dist_ce2Pt1_ce2Pt0]; norm_num

private def ce2X (μ : FortetMourierMeasure (DomainType 1 .euclidean)) : ℝ :=
  max 0 (μ.integral ce2Psi0)

private def ce2Y (μ : FortetMourierMeasure (DomainType 1 .euclidean)) : ℝ :=
  μ.integral ce2Psi1

private def ce2Coeff (μ : FortetMourierMeasure (DomainType 1 .euclidean)) : ℝ :=
  2 * (1 + ce2X μ) ^ 2 / (1 + (ce2X μ * ce2Y μ) ^ 2)

private lemma ce2Coeff_nonneg (μ : FortetMourierMeasure (DomainType 1 .euclidean)) :
    0 ≤ ce2Coeff μ := by dsimp only [ce2Coeff]; positivity

private def ce2Reaction :
    ℝ≥0 → FortetMourierMeasure (DomainType 1 .euclidean) →
      FortetMourierMeasure (DomainType 1 .euclidean) :=
  fun _ μ ↦ ce2Coeff μ • FortetMourierMeasure.dirac ce2Pt0

private lemma abs_integral_le_tvNorm_of_norm_le_one
    {ψ : BoundedLipschitzMap (DomainType 1 .euclidean) ℝ} (hψ : ‖ψ‖ ≤ 1)
    (μ : FortetMourierMeasure (DomainType 1 .euclidean)) : |μ.integral ψ| ≤ μ.tvNorm :=
  (FortetMourierMeasure.abs_integral_boundedLipschitz_le μ ψ).trans
    ((mul_le_of_le_one_right (norm_nonneg μ) hψ).trans (FortetMourierMeasure.norm_le_tvNorm μ))

private lemma ce2X_le_of_tvNorm_le {R : ℝ} (hR : 0 ≤ R)
    {μ : FortetMourierMeasure (DomainType 1 .euclidean)} (hμ : μ.tvNorm ≤ R) : ce2X μ ≤ R :=
  max_le hR
    ((le_abs_self _).trans ((abs_integral_le_tvNorm_of_norm_le_one norm_ce2Psi0_le_one μ).trans
      hμ))

private lemma continuous_ce2Coeff : Continuous ce2Coeff := by
  have hX : Continuous ce2X := continuous_const.max
    (FortetMourierMeasure.continuous_integral_boundedLipschitz ce2Psi0)
  have hY : Continuous ce2Y := FortetMourierMeasure.continuous_integral_boundedLipschitz ce2Psi1
  change Continuous fun μ ↦ 2 * (1 + ce2X μ) ^ 2 / (1 + (ce2X μ * ce2Y μ) ^ 2)
  exact Continuous.div (by fun_prop) (by fun_prop) fun μ ↦ by positivity

private lemma ce2Reaction_isAdmissible : IsAdmissibleReaction ce2Reaction := by
  refine ⟨?_, ?_, ?_⟩
  · rw [satisfiesA1_iff]; exact (continuous_ce2Coeff.comp continuous_snd).smul continuous_const
  · rw [satisfiesA2_iff]
    refine fun _ R hR ↦ ⟨2 * ((2 + 2 * R) * (1 + R ^ 4) + (1 + R) ^ 2 * (4 * R ^ 3)) + 1,
      by positivity, fun _ _ μ₁ μ₂ hμ₁ hμ₂ ↦ ?_⟩
    rw [ce2Reaction, ce2Reaction, ← sub_smul, norm_smul, FortetMourierMeasure.norm_dirac, mul_one,
      Real.norm_eq_abs]
    have hX1_nn : 0 ≤ ce2X μ₁ := le_max_left _ _
    have hX2_nn : 0 ≤ ce2X μ₂ := le_max_left _ _
    have hX1_le : ce2X μ₁ ≤ R := ce2X_le_of_tvNorm_le hR.le hμ₁
    have hX2_le : ce2X μ₂ ≤ R := ce2X_le_of_tvNorm_le hR.le hμ₂
    have hY1_le : |ce2Y μ₁| ≤ R :=
      (abs_integral_le_tvNorm_of_norm_le_one norm_ce2Psi1_le_one μ₁).trans hμ₁
    have hY2_le : |ce2Y μ₂| ≤ R :=
      (abs_integral_le_tvNorm_of_norm_le_one norm_ce2Psi1_le_one μ₂).trans hμ₂
    have hdiffX : |ce2X μ₁ - ce2X μ₂| ≤ ‖μ₁ - μ₂‖ := by
      refine (abs_max_sub_max_le 0 _ _).trans ?_
      rw [← FortetMourierMeasure.integral_sub_boundedLipschitz]
      exact (FortetMourierMeasure.abs_integral_boundedLipschitz_le (μ₁ - μ₂) ce2Psi0).trans
        (mul_le_of_le_one_right (norm_nonneg _) norm_ce2Psi0_le_one)
    have hdiffY : |ce2Y μ₁ - ce2Y μ₂| ≤ ‖μ₁ - μ₂‖ := by
      rw [ce2Y, ce2Y, ← FortetMourierMeasure.integral_sub_boundedLipschitz]
      exact (FortetMourierMeasure.abs_integral_boundedLipschitz_le (μ₁ - μ₂) ce2Psi1).trans
        (mul_le_of_le_one_right (norm_nonneg _) norm_ce2Psi1_le_one)
    let N₁ := (1 + ce2X μ₁) ^ 2; let N₂ := (1 + ce2X μ₂) ^ 2
    let D₁ := 1 + (ce2X μ₁ * ce2Y μ₁) ^ 2; let D₂ := 1 + (ce2X μ₂ * ce2Y μ₂) ^ 2
    have hD1 : 1 ≤ D₁ := le_add_of_nonneg_right (sq_nonneg _)
    have hD2 : 1 ≤ D₂ := le_add_of_nonneg_right (sq_nonneg _)
    have hD2_le : |D₂| ≤ 1 + R ^ 4 := by
      rw [abs_of_pos (by linarith)]
      have hX2_sq : ce2X μ₂ ^ 2 ≤ R ^ 2 := by nlinarith
      have hY2_sq : ce2Y μ₂ ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp hY2_le]
      have hsq : (ce2X μ₂ * ce2Y μ₂) ^ 2 ≤ R ^ 4 :=
        (show (ce2X μ₂ * ce2Y μ₂) ^ 2 = ce2X μ₂ ^ 2 * ce2Y μ₂ ^ 2 by ring).trans_le
          ((mul_le_mul hX2_sq hY2_sq (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring))
      linarith
    have hN2_le : |N₂| ≤ (1 + R) ^ 2 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
    have hN_diff : |N₁ - N₂| ≤ (2 + 2 * R) * ‖μ₁ - μ₂‖ := by
      rw [show N₁ - N₂ = (ce2X μ₁ - ce2X μ₂) * (2 + ce2X μ₁ + ce2X μ₂) by dsimp [N₁, N₂]; ring,
        abs_mul, abs_of_nonneg (show 0 ≤ 2 + ce2X μ₁ + ce2X μ₂ by linarith)]
      exact (mul_le_mul hdiffX (show 2 + ce2X μ₁ + ce2X μ₂ ≤ 2 + 2 * R by linarith)
        (by linarith) (norm_nonneg _)).trans_eq (mul_comm _ _)
    have hD_diff : |D₂ - D₁| ≤ 4 * R ^ 3 * ‖μ₁ - μ₂‖ := by
      have hxy1 : |ce2X μ₁ * ce2Y μ₁| ≤ R ^ 2 := by
        rw [abs_mul, abs_of_nonneg hX1_nn, sq]; exact mul_le_mul hX1_le hY1_le (abs_nonneg _) hR.le
      have hxy2 : |ce2X μ₂ * ce2Y μ₂| ≤ R ^ 2 := by
        rw [abs_mul, abs_of_nonneg hX2_nn, sq]; exact mul_le_mul hX2_le hY2_le (abs_nonneg _) hR.le
      have hsum : |ce2X μ₂ * ce2Y μ₂ + ce2X μ₁ * ce2Y μ₁| ≤ 2 * R ^ 2 :=
        (abs_add_le _ _).trans (by linarith)
      have hpd : |ce2X μ₂ * ce2Y μ₂ - ce2X μ₁ * ce2Y μ₁| ≤ 2 * R * ‖μ₁ - μ₂‖ := by
        rw [show ce2X μ₂ * ce2Y μ₂ - ce2X μ₁ * ce2Y μ₁ =
            (ce2X μ₂ - ce2X μ₁) * ce2Y μ₂ + ce2X μ₁ * (ce2Y μ₂ - ce2Y μ₁) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_sub_comm (ce2X μ₂), abs_of_nonneg hX1_nn, abs_sub_comm (ce2Y μ₂)]
        linarith [mul_le_mul hdiffX hY2_le (abs_nonneg _) (norm_nonneg _),
          mul_le_mul hX1_le hdiffY (abs_nonneg _) hR.le]
      rw [show D₂ - D₁ = (ce2X μ₂ * ce2Y μ₂ + ce2X μ₁ * ce2Y μ₁) *
          (ce2X μ₂ * ce2Y μ₂ - ce2X μ₁ * ce2Y μ₁) by dsimp [D₁, D₂]; ring, abs_mul]
      exact (mul_le_mul hsum hpd (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [show ce2Coeff μ₁ - ce2Coeff μ₂ =
        2 * (((N₁ - N₂) * D₂ + N₂ * (D₂ - D₁)) / (D₁ * D₂)) by
          dsimp [ce2Coeff, N₁, N₂, D₁, D₂]; field_simp [show D₁ ≠ 0 by linarith,
            show D₂ ≠ 0 by linarith]; ring,
      abs_mul, abs_of_pos zero_lt_two, abs_div, abs_of_pos (show 0 < D₁ * D₂ by nlinarith)]
    have hnum : |(N₁ - N₂) * D₂ + N₂ * (D₂ - D₁)| ≤
        ((2 + 2 * R) * (1 + R ^ 4) + (1 + R) ^ 2 * (4 * R ^ 3)) * ‖μ₁ - μ₂‖ := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      linarith [mul_le_mul hN_diff hD2_le (abs_nonneg _) (by positivity),
        mul_le_mul hN2_le hD_diff (abs_nonneg _) (by positivity)]
    have hdiv := (div_le_self (abs_nonneg ((N₁ - N₂) * D₂ + N₂ * (D₂ - D₁)))
      (show 1 ≤ D₁ * D₂ by nlinarith)).trans hnum
    linarith [norm_nonneg (μ₁ - μ₂)]
  · rw [satisfiesA3_iff]
    refine fun R hR ↦ ⟨2 * (1 + R) ^ 2, by positivity, fun _ μ hμ ↦ ?_⟩
    rw [ce2Reaction, FortetMourierMeasure.tvNorm_smul, FortetMourierMeasure.tvNorm_dirac, mul_one,
      abs_of_nonneg (ce2Coeff_nonneg μ)]
    have hX_nn : 0 ≤ ce2X μ := le_max_left _ _
    have hX_le : ce2X μ ≤ R := ce2X_le_of_tvNorm_le hR.le hμ
    exact (div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _))).trans (by nlinarith)

private def ce2OdeRhs (y x : ℝ) : ℝ :=
  2 * (1 + max 0 x) ^ 2 / (1 + (max 0 x * y) ^ 2)

private lemma ce2OdeRhs_pos (y x : ℝ) : 0 < ce2OdeRhs y x := by
  dsimp only [ce2OdeRhs]
  have h1 : 0 < 1 + max 0 x := by linarith [le_max_left (0 : ℝ) x]
  positivity

private lemma lipschitzWith_ce2OdeRhs {y : ℝ} (hy : 0 < y) :
    ∃ K : ℝ≥0, LipschitzWith K (ce2OdeRhs y) := by
  let L : ℝ := 2 * (2 + |1 - y ^ 2| / y + 1 / 2)
  refine ⟨⟨L, by positivity⟩, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  let u₁ : ℝ := max 0 x₁; let u₂ : ℝ := max 0 x₂
  have hu₁ : 0 ≤ u₁ := le_max_left _ _; have hu₂ : 0 ≤ u₂ := le_max_left _ _
  let D₁ : ℝ := 1 + (u₁ * y) ^ 2; let D₂ : ℝ := 1 + (u₂ * y) ^ 2
  have hD1 : 1 ≤ D₁ := le_add_of_nonneg_right (sq_nonneg _)
  have hD2 : 1 ≤ D₂ := le_add_of_nonneg_right (sq_nonneg _)
  have hD_pos : 0 < D₁ * D₂ := by nlinarith
  have h_am1 : 2 * y * u₁ ≤ D₁ := by dsimp [D₁]; nlinarith [sq_nonneg (1 - u₁ * y)]
  have h_am2 : 2 * y * u₂ ≤ D₂ := by dsimp [D₂]; nlinarith [sq_nonneg (1 - u₂ * y)]
  have hterm : |2 + (1 - y ^ 2) * (u₁ + u₂) - 2 * y ^ 2 * u₁ * u₂| / (D₁ * D₂) ≤
      2 + |1 - y ^ 2| / y + 1 / 2 := by
    have h2 : |2 + (1 - y ^ 2) * (u₁ + u₂)| ≤ 2 + |1 - y ^ 2| * (u₁ + u₂) :=
      (abs_add_le _ _).trans (by rw [abs_of_pos zero_lt_two, abs_mul,
        abs_of_nonneg (add_nonneg hu₁ hu₂)])
    have h3 : |2 * y ^ 2 * u₁ * u₂| = 2 * (y * u₁) * (y * u₂) := by
      rw [abs_of_nonneg (by positivity)]; ring
    have htri : |2 + (1 - y ^ 2) * (u₁ + u₂) - 2 * y ^ 2 * u₁ * u₂| ≤
        2 + |1 - y ^ 2| * u₁ + |1 - y ^ 2| * u₂ + 2 * (y * u₁) * (y * u₂) := by
      linarith [abs_sub (2 + (1 - y ^ 2) * (u₁ + u₂)) (2 * y ^ 2 * u₁ * u₂)]
    rw [div_le_iff₀ hD_pos]
    have h1 : (2 : ℝ) ≤ 2 * (D₁ * D₂) := by nlinarith
    have h_u1 : u₁ ≤ D₁ / (2 * y) * D₂ :=
      ((le_div_iff₀ (by positivity)).mpr (by linarith)).trans
        (le_mul_of_one_le_right (by positivity) hD2)
    have h_u2 : u₂ ≤ D₂ / (2 * y) * D₁ :=
      ((le_div_iff₀ (by positivity)).mpr (by linarith)).trans
        (le_mul_of_one_le_right (by positivity) hD1)
    have h4 : 2 * (y * u₁) * (y * u₂) ≤ 2 * (D₁ / 2) * (D₂ / 2) := by gcongr <;> linarith
    calc |2 + (1 - y ^ 2) * (u₁ + u₂) - 2 * y ^ 2 * u₁ * u₂|
        ≤ 2 * (D₁ * D₂) + |1 - y ^ 2| * (D₁ / (2 * y) * D₂) +
            |1 - y ^ 2| * (D₂ / (2 * y) * D₁) + 2 * (D₁ / 2) * (D₂ / 2) := by
          nlinarith [abs_nonneg (1 - y ^ 2)]
      _ = (2 + |1 - y ^ 2| / y + 1 / 2) * (D₁ * D₂) := by field_simp [hy.ne']; ring
  rw [show ce2OdeRhs y x₁ - ce2OdeRhs y x₂ =
      2 * ((u₁ - u₂) * (2 + (1 - y ^ 2) * (u₁ + u₂) - 2 * y ^ 2 * u₁ * u₂) / (D₁ * D₂)) by
        dsimp [ce2OdeRhs, u₁, u₂, D₁, D₂]; field_simp [show D₁ ≠ 0 by positivity,
          show D₂ ≠ 0 by positivity]; ring,
    abs_mul, abs_of_pos zero_lt_two, abs_div, abs_mul, abs_of_pos hD_pos, mul_div_assoc]
  have hm := mul_le_mul (abs_max_sub_max_le 0 x₁ x₂) hterm
    (div_nonneg (abs_nonneg _) hD_pos.le) (abs_nonneg _)
  change 2 * (|u₁ - u₂| * (|2 + (1 - y ^ 2) * (u₁ + u₂) - 2 * y ^ 2 * u₁ * u₂| / (D₁ * D₂))) ≤
    L * |x₁ - x₂|
  dsimp only [L]; linarith

private def ce2XSol {y : ℝ} (hy : 0 < y) : ℝ → ℝ :=
  ODE.globalSolution (ce2OdeRhs y) (lipschitzWith_ce2OdeRhs hy).choose_spec 0

private lemma ce2XSol_zero {y : ℝ} (hy : 0 < y) : ce2XSol hy 0 = 0 := ODE.globalSolution_zero _ _ 0

private lemma hasDerivAt_ce2XSol {y : ℝ} (hy : 0 < y) (t : ℝ) :
    HasDerivAt (ce2XSol hy) (ce2OdeRhs y (ce2XSol hy t)) t :=
  ODE.hasDerivAt_globalSolution _ _ 0 t

private lemma strictMono_ce2XSol {y : ℝ} (hy : 0 < y) : StrictMono (ce2XSol hy) :=
  strictMono_of_deriv_pos fun t ↦ by rw [(hasDerivAt_ce2XSol hy t).deriv]; exact ce2OdeRhs_pos y _

private lemma ce2XSol_nonneg {y : ℝ} (hy : 0 < y) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ce2XSol hy t := by
  simpa [ce2XSol_zero hy] using (strictMono_ce2XSol hy).monotone ht

private def ce2MeasureSol {y : ℝ} (hy : 0 < y) (t : ℝ) :
    FortetMourierMeasure (DomainType 1 .euclidean) :=
  y • FortetMourierMeasure.dirac ce2Pt1 + ce2XSol hy t • FortetMourierMeasure.dirac ce2Pt0

private lemma ce2MeasureSol_integral {y : ℝ} (hy : 0 < y) (t : ℝ)
    (ψ : BoundedLipschitzMap (DomainType 1 .euclidean) ℝ) :
    (ce2MeasureSol hy t).integral ψ = y * ψ ce2Pt1 + ce2XSol hy t * ψ ce2Pt0 := by
  rw [ce2MeasureSol, FortetMourierMeasure.integral_add_boundedLipschitz,
    FortetMourierMeasure.integral_smul_boundedLipschitz,
    FortetMourierMeasure.integral_smul_boundedLipschitz,
    FortetMourierMeasure.integral_dirac ψ.continuous.measurable,
    FortetMourierMeasure.integral_dirac ψ.continuous.measurable]

private lemma ce2MeasureSol_isMildSolution {y : ℝ} (hy : 0 < y) {T : ℝ} :
    IsMildSolutionOn zeroVel1D isAdmissibleVelocity_zeroVel1D ce2Reaction 0 T
      (y • FortetMourierMeasure.dirac ce2Pt1) (ce2MeasureSol hy) := by
  have hx_cont : Continuous (ce2XSol hy) := ODE.continuous_globalSolution_apply _ _ 0
  refine ⟨(continuous_const.add (hx_cont.smul continuous_const)).continuousOn,
    by simp [ce2MeasureSol, ce2XSol_zero hy], ⟨y + ce2XSol hy T, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · have htx_nn : 0 ≤ ce2XSol hy t := ce2XSol_nonneg hy ht.1
    refine (FortetMourierMeasure.tvNorm_add_le _ _).trans ?_
    simp only [FortetMourierMeasure.tvNorm_smul, FortetMourierMeasure.tvNorm_dirac, mul_one,
      abs_of_pos hy, abs_of_nonneg htx_nn]
    linarith [(strictMono_ce2XSol hy).monotone ht.2]
  · rw [flowMarkov_zeroVel1D, ContinuousLinearMap.id_apply]
    have hcongr : measureBochnerIntegral (volume.restrict (Set.Ioc 0 t))
        (fun s ↦ flowMarkov zeroVel1D isAdmissibleVelocity_zeroVel1D s t
          (ce2Reaction s.toNNReal (ce2MeasureSol hy s))) =
        measureBochnerIntegral (volume.restrict (Set.Ioc 0 t))
          (fun s ↦ ce2OdeRhs y (ce2XSol hy s) • FortetMourierMeasure.dirac ce2Pt0) := by
      refine measureBochnerIntegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hint0 : (ce2MeasureSol hy s).integral ce2Psi0 = ce2XSol hy s := by
        rw [ce2MeasureSol_integral, ce2Psi0_pt1, ce2Psi0_pt0]; ring
      have hint1 : (ce2MeasureSol hy s).integral ce2Psi1 = y := by
        rw [ce2MeasureSol_integral, ce2Psi1_pt1, ce2Psi1_pt0]; ring
      rw [flowMarkov_zeroVel1D, ContinuousLinearMap.id_apply]
      simp [ce2Reaction, ce2Coeff, ce2X, ce2Y, hint0, hint1,
        max_eq_right (ce2XSol_nonneg hy hs.1.le), ce2OdeRhs]
    have hg_cont : Continuous fun s ↦ ce2OdeRhs y (ce2XSol hy s) :=
      (lipschitzWith_ce2OdeRhs hy).choose_spec.continuous.comp hx_cont
    rw [hcongr, measureBochnerIntegral_Ioc_smul_dirac ce2Pt0 ht.1 hg_cont.continuousOn]
    have hint : ∫ s in (0 : ℝ)..t, ce2OdeRhs y (ce2XSol hy s) = ce2XSol hy t := by
      simpa [ce2XSol_zero hy] using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0)
        (b := t) (f := ce2XSol hy) (f' := fun s ↦ ce2OdeRhs y (ce2XSol hy s))
        (fun s _ ↦ hasDerivAt_ce2XSol hy s) (hg_cont.intervalIntegrable 0 t)
    rw [hint]; rfl

private lemma ce2_mildSolution_tvNorm_le {T : ℝ}
    {μ : ℝ → FortetMourierMeasure (DomainType 1 .euclidean)}
    (hm : IsMildSolutionOn zeroVel1D isAdmissibleVelocity_zeroVel1D ce2Reaction 0 T
      (FortetMourierMeasure.dirac ce2Pt1) μ) :
    ∀ t ∈ Set.Icc 0 T, (μ t).tvNorm ≤ 1 + 4 * t := by
  have hrep : ∀ t ∈ Set.Icc 0 T, μ t = FortetMourierMeasure.dirac ce2Pt1 +
      (∫ s in (0 : ℝ)..t, ce2Coeff (μ s)) • FortetMourierMeasure.dirac ce2Pt0 := fun t ht ↦ by
    have heq := hm.2.2.2 t ht
    rw [flowMarkov_zeroVel1D, ContinuousLinearMap.id_apply] at heq
    have hcongr : measureBochnerIntegral (volume.restrict (Set.Ioc 0 t))
        (fun s ↦ flowMarkov zeroVel1D isAdmissibleVelocity_zeroVel1D s t
          (ce2Reaction s.toNNReal (μ s))) =
        measureBochnerIntegral (volume.restrict (Set.Ioc 0 t))
          (fun s ↦ ce2Coeff (μ s) • FortetMourierMeasure.dirac ce2Pt0) := by
      refine measureBochnerIntegral_congr_ae ?_
      filter_upwards with s; rw [flowMarkov_zeroVel1D, ContinuousLinearMap.id_apply]; rfl
    rw [heq, hcongr, measureBochnerIntegral_Ioc_smul_dirac ce2Pt0 ht.1
      (g := fun s ↦ ce2Coeff (μ s))
      (continuous_ce2Coeff.comp_continuousOn (hm.1.mono (Set.Icc_subset_Icc_right ht.2)))]
  have hcoeff_le : ∀ s ∈ Set.Icc 0 T, ce2Coeff (μ s) ≤ 4 := fun s hs ↦ by
    have hY : ce2Y (μ s) = 1 := by
      rw [ce2Y, hrep s hs, FortetMourierMeasure.integral_add_boundedLipschitz,
        FortetMourierMeasure.integral_smul_boundedLipschitz,
        FortetMourierMeasure.integral_dirac ce2Psi1.continuous.measurable,
        FortetMourierMeasure.integral_dirac ce2Psi1.continuous.measurable,
        ce2Psi1_pt1, ce2Psi1_pt0, mul_zero, add_zero]
    rw [ce2Coeff, hY, mul_one, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (ce2X (μ s) - 1)]
  intro t ht
  have hint_int : IntervalIntegrable (fun s ↦ ce2Coeff (μ s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (((continuous_ce2Coeff.comp_continuousOn
        (hm.1.mono (Set.Icc_subset_Icc_right ht.2))).integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self)
  have hint_le : ∫ s in (0 : ℝ)..t, ce2Coeff (μ s) ≤ 4 * t :=
    (intervalIntegral.integral_mono_on ht.1 hint_int intervalIntegrable_const
      fun s hs ↦ hcoeff_le s ⟨hs.1, hs.2.trans ht.2⟩).trans_eq (by simp [smul_eq_mul, mul_comm])
  rw [hrep t ht]
  refine (FortetMourierMeasure.tvNorm_add_le _ _).trans ?_
  rw [FortetMourierMeasure.tvNorm_dirac, FortetMourierMeasure.tvNorm_smul,
    FortetMourierMeasure.tvNorm_dirac, mul_one, abs_of_nonneg
      (intervalIntegral.integral_nonneg ht.1 fun s _ ↦ ce2Coeff_nonneg _)]
  linarith

private lemma one_div_le_ce2XSol_one {ε : ℝ} (hε : 0 < ε) : 1 / ε ≤ ce2XSol hε 1 := by
  by_contra hlt; push Not at hlt
  let h : ℝ → ℝ := fun t ↦ -(1 + ce2XSol hε t)⁻¹ - t
  have hpos1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 + ce2XSol hε t := fun t ht ↦ by
    linarith [ce2XSol_nonneg hε ht.1]
  have h_mono : MonotoneOn h (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      ((ContinuousOn.neg (ContinuousOn.inv₀ (continuousOn_const.add
        (ODE.continuous_globalSolution_apply _ _ 0).continuousOn)
        fun t ht ↦ (hpos1 t ht).ne')).sub continuousOn_id)
      (f' := fun t ↦ (1 + ce2XSol hε t) ^ (-2 : ℤ) * ce2OdeRhs ε (ce2XSol hε t) - 1)
      (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [interior_Icc] at ht
      have h2 := ((hasDerivAt_ce2XSol hε t).const_add 1).inv (hpos1 t (Ioo_subset_Icc_self ht)).ne'
      exact ((h2.neg.sub (hasDerivAt_id t)).congr_deriv
        (by rw [zpow_neg, zpow_two]; ring)).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have ht_icc := Ioo_subset_Icc_self ht
      have hxt_lt : ce2XSol hε t < 1 / ε := ((strictMono_ce2XSol hε).monotone ht_icc.2).trans_lt hlt
      have heps_sq : (ce2XSol hε t * ε) ^ 2 ≤ 1 := by
        have h1 : ce2XSol hε t * ε < 1 := (lt_div_iff₀ hε).mp hxt_lt
        nlinarith [mul_nonneg (ce2XSol_nonneg hε ht_icc.1) hε.le]
      have hrhs_ge : (1 + ce2XSol hε t) ^ 2 ≤ ce2OdeRhs ε (ce2XSol hε t) := by
        dsimp [ce2OdeRhs]
        rw [max_eq_right (ce2XSol_nonneg hε ht_icc.1), le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (1 + ce2XSol hε t)]
      have hpow : (1 + ce2XSol hε t) ^ (-2 : ℤ) * (1 + ce2XSol hε t) ^ 2 = 1 := by
        rw [← zpow_natCast (1 + ce2XSol hε t) 2, ← zpow_add₀ (hpos1 t ht_icc).ne']; norm_num
      linarith [mul_le_mul_of_nonneg_left hrhs_ge (zpow_nonneg (hpos1 t ht_icc).le (-2))]
  have h01 := h_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h1_neg : -(1 + ce2XSol hε 1)⁻¹ < 0 :=
    neg_neg_iff_pos.mpr (inv_pos.mpr (hpos1 1 ⟨zero_le_one, le_rfl⟩))
  dsimp [h] at h01; rw [ce2XSol_zero hε] at h01; linarith

private lemma inv_sq_le_ce2XSol_two {ε : ℝ} (hε : 0 < ε) : 1 / ε ^ 2 ≤ ce2XSol hε 2 := by
  let h : ℝ → ℝ := fun t ↦ ce2XSol hε t - (1 / ε ^ 2) * (t - 1)
  have h_mono : MonotoneOn h (Set.Icc 1 2) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 2)
      (((ODE.continuous_globalSolution_apply _ _ 0).sub
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn)
      (f' := fun t ↦ ce2OdeRhs ε (ce2XSol hε t) - 1 / ε ^ 2)
      (fun t _ ↦ ((hasDerivAt_ce2XSol hε t).sub
        ((((hasDerivAt_id t).sub_const 1).const_mul (1 / ε ^ 2)).congr_deriv
          (by ring))).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_icc := Ioo_subset_Icc_self ht
    have hx_ge : 1 / ε ≤ ce2XSol hε t :=
      (one_div_le_ce2XSol_one hε).trans ((strictMono_ce2XSol hε).monotone ht_icc.1)
    have hεx_sq : 1 ≤ (ce2XSol hε t * ε) ^ 2 := by
      have : 1 ≤ ce2XSol hε t * ε := (div_le_iff₀ hε).mp hx_ge; nlinarith
    have hx_nn : 0 ≤ ce2XSol hε t := ce2XSol_nonneg hε (zero_le_one.trans ht_icc.1)
    have hrhs_ge : 1 / ε ^ 2 ≤ ce2OdeRhs ε (ce2XSol hε t) := by
      dsimp [ce2OdeRhs]
      rw [max_eq_right hx_nn, div_le_div_iff₀ (sq_pos_of_pos hε) (by positivity), one_mul]
      nlinarith [sq_nonneg (ce2XSol hε t), sq_pos_of_pos hε]
    linarith
  have h12 := h_mono ⟨le_rfl, one_le_two⟩ ⟨one_le_two, le_rfl⟩ one_le_two
  have h1 : 0 ≤ ce2XSol hε 1 := ce2XSol_nonneg hε zero_le_one
  dsimp [h] at h12; linarith

private lemma ce2XSol_ten_mul_two_le {ε : ℝ} (hε : 0 < ε) :
    ce2XSol (mul_pos (by norm_num : (0 : ℝ) < 10) hε) 2 ≤ 8 + 2 / (25 * ε ^ 2) := by
  let y := 10 * ε; have hy : 0 < y := mul_pos (by norm_num) hε
  let M : ℝ := 4 + 1 / (25 * ε ^ 2)
  let h : ℝ → ℝ := fun t ↦ M * t - ce2XSol hy t
  have h_mono : MonotoneOn h (Set.Icc 0 2) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 2)
      (((continuous_const.mul continuous_id).sub
        (ODE.continuous_globalSolution_apply _ _ 0)).continuousOn)
      (fun t _ ↦ ((by simpa using (hasDerivAt_id t).const_mul M :
        HasDerivAt (fun u : ℝ ↦ M * u) M t).sub (hasDerivAt_ce2XSol hy t)).hasDerivWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hx_nn : 0 ≤ ce2XSol hy t := ce2XSol_nonneg hy ht.1.le
    have hrhs_le : ce2OdeRhs y (ce2XSol hy t) ≤ M := by
      dsimp [ce2OdeRhs, M]
      rw [max_eq_right hx_nn, div_le_iff₀ (by positivity),
        show (ce2XSol hy t * y) ^ 2 = 100 * ε ^ 2 * (ce2XSol hy t) ^ 2 by dsimp [y]; ring]
      have h2x : (1 + ce2XSol hy t) ^ 2 ≤ 2 * (1 + (ce2XSol hy t) ^ 2) := by
        nlinarith [sq_nonneg (ce2XSol hy t - 1)]
      have hmul : (1 / (25 * ε ^ 2)) * (100 * ε ^ 2) = 4 := by field_simp [hε.ne']; ring
      have hcross : 4 * (ce2XSol hy t) ^ 2 ≤
          (4 + 1 / (25 * ε ^ 2)) * (100 * ε ^ 2 * (ce2XSol hy t) ^ 2) + 1 / (25 * ε ^ 2) := by
        nlinarith [sq_nonneg (ce2XSol hy t), sq_nonneg ε,
          show (0 : ℝ) ≤ 4 * (100 * ε ^ 2 * (ce2XSol hy t) ^ 2) by positivity,
          show (0 : ℝ) ≤ 1 / (25 * ε ^ 2) by positivity]
      nlinarith
    linarith
  have h02 := h_mono ⟨le_rfl, zero_le_two⟩ ⟨zero_le_two, le_rfl⟩ zero_le_two
  dsimp [h, M] at h02; rw [ce2XSol_zero hy] at h02
  linarith [show (4 + 1 / (25 * ε ^ 2)) * 2 = 8 + 2 / (25 * ε ^ 2) by ring]

/-- **Erratum Counterexample 2**: literal Proposition 2.5(ii) (`main.tex:408-412`) quantifying over
all mild solutions in an initial TV ball `‖νᵢ‖_TV ≤ R` without a uniform trajectory TV bound fails,
even for `d = 1`, `.euclidean`, `v = 0`, `ν = dirac 1` with global solution `T* = ∞`, and
`T = 2`. -/
theorem disproof_prop2_5_ii_initial_ball_lipschitz :
    ¬ (∀ (d : ℕ) (k : DomainKind), 1 ≤ d →
      ∀ (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
        (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) →
          FortetMourierMeasure (DomainType d k)),
        IsAdmissibleReaction f →
        ∀ (t₀ : ℝ), 0 ≤ t₀ → ∀ (ν : FortetMourierMeasure (DomainType d k)),
          ∃ (Tstar : ℝ≥0∞) (μ : ℝ → FortetMourierMeasure (DomainType d k)),
            IsMildSolutionOnIco v hv f t₀ Tstar ν μ ∧
            (Tstar = ⊤ ∨
              Filter.Tendsto (fun t ↦ (μ t).tvNorm) (𝓝[<] Tstar.toReal) Filter.atTop) ∧
            ∀ T : ℝ, t₀ < T → ENNReal.ofReal T < Tstar →
              ∃ R : ℝ, 0 < R ∧ ∃ ω : ℝ, 0 ≤ ω ∧
                ∀ (ν₁ ν₂ : FortetMourierMeasure (DomainType d k))
                  (μ₁ μ₂ : ℝ → FortetMourierMeasure (DomainType d k)),
                  ν₁.tvNorm ≤ R → ν₂.tvNorm ≤ R →
                  IsMildSolutionOn v hv f t₀ T ν₁ μ₁ →
                  IsMildSolutionOn v hv f t₀ T ν₂ μ₂ →
                  ∀ t ∈ Set.Icc t₀ T, ‖μ₁ t - μ₂ t‖ ≤ Real.exp (ω * t) * ‖ν₁ - ν₂‖) := by
  intro h
  obtain ⟨Tstar, μ_ref, hm_ref, hblow, hlip⟩ := h 1 .euclidean le_rfl zeroVel1D
    isAdmissibleVelocity_zeroVel1D ce2Reaction ce2Reaction_isAdmissible 0 le_rfl
    (FortetMourierMeasure.dirac ce2Pt1)
  have hT_top : Tstar = ⊤ := by
    by_contra hT_ne_top
    have h0_lt : (0 : ℝ≥0∞) < Tstar := by simpa using hm_ref.1
    have hTr_pos : 0 < Tstar.toReal := ENNReal.toReal_pos h0_lt.ne' hT_ne_top
    obtain ⟨δ, _, hδ_b⟩ := Metric.mem_nhdsWithin_iff.mp
      ((Filter.tendsto_atTop.mp (hblow.resolve_left hT_ne_top)) (2 + 4 * Tstar.toReal))
    let t := max (Tstar.toReal / 2) (Tstar.toReal - δ / 2)
    have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hTr_pos) (le_max_left _ _)
    have ht_lt : t < Tstar.toReal := max_lt (half_lt_self hTr_pos) (by linarith)
    have hge : 2 + 4 * Tstar.toReal ≤ (μ_ref t).tvNorm := hδ_b ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt), neg_sub]
      linarith [le_max_right (Tstar.toReal / 2) (Tstar.toReal - δ / 2)], ht_lt⟩
    have ht_ofReal : ENNReal.ofReal t < Tstar := by
      rw [← ENNReal.ofReal_toReal hT_ne_top]; exact (ENNReal.ofReal_lt_ofReal_iff hTr_pos).mpr ht_lt
    linarith [ce2_mildSolution_tvNorm_le (hm_ref.2 t ht_pos ht_ofReal) t ⟨ht_pos.le, le_rfl⟩]
  obtain ⟨R, hR, ω, _, hbound⟩ := hlip 2 zero_lt_two (by rw [hT_top]; exact ENNReal.ofReal_lt_top)
  let ε : ℝ := min (1 / 100) (min (R / 20) (Real.exp (-(2 * ω)) / 20))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε_100 : ε ≤ 1 / 100 := min_le_left _ _
  have hε_R : ε ≤ R / 20 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_exp : ε ≤ Real.exp (-(2 * ω)) / 20 := (min_le_right _ _).trans (min_le_right _ _)
  have h10ε : 0 < 10 * ε := mul_pos (by norm_num) hε
  let ν₁ := ε • FortetMourierMeasure.dirac ce2Pt1
  let ν₂ := (10 * ε) • FortetMourierMeasure.dirac ce2Pt1
  have hν₁_tv : ν₁.tvNorm ≤ R := by
    rw [FortetMourierMeasure.tvNorm_smul, FortetMourierMeasure.tvNorm_dirac, mul_one, abs_of_pos hε]
    linarith
  have hν₂_tv : ν₂.tvNorm ≤ R := by
    rw [FortetMourierMeasure.tvNorm_smul, FortetMourierMeasure.tvNorm_dirac, mul_one,
      abs_of_pos h10ε]
    linarith
  have h2 := hbound ν₁ ν₂ (ce2MeasureSol hε) (ce2MeasureSol h10ε) hν₁_tv hν₂_tv
    (ce2MeasureSol_isMildSolution hε) (ce2MeasureSol_isMildSolution h10ε) 2 ⟨zero_le_two, le_rfl⟩
  have h_lhs : ‖ce2MeasureSol hε 2 - ce2MeasureSol h10ε 2‖ ≥ 9192 := by
    have htest : |(ce2MeasureSol hε 2 - ce2MeasureSol h10ε 2).integral ce2Psi0| ≤
        ‖ce2MeasureSol hε 2 - ce2MeasureSol h10ε 2‖ :=
      (FortetMourierMeasure.abs_integral_boundedLipschitz_le _ ce2Psi0).trans
        (mul_le_of_le_one_right (norm_nonneg _) norm_ce2Psi0_le_one)
    have hev : (ce2MeasureSol hε 2 - ce2MeasureSol h10ε 2).integral ce2Psi0 =
        ce2XSol hε 2 - ce2XSol h10ε 2 := by
      rw [FortetMourierMeasure.integral_sub_boundedLipschitz, ce2MeasureSol_integral,
        ce2MeasureSol_integral, ce2Psi0_pt1, ce2Psi0_pt0]; ring
    rw [hev] at htest
    have hinv_sq : 10000 ≤ 1 / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε)]; nlinarith [sq_le_sq' (by linarith) hε_100]
    have h3 := ce2XSol_ten_mul_two_le hε
    rw [show 2 / (25 * ε ^ 2) = (2 / 25) * (1 / ε ^ 2) by ring] at h3
    linarith [inv_sq_le_ce2XSol_two hε, le_abs_self (ce2XSol hε 2 - ce2XSol h10ε 2)]
  have h_rhs : Real.exp (ω * 2) * ‖ν₁ - ν₂‖ < 1 := by
    have hν_norm : ‖ν₁ - ν₂‖ = 9 * ε := by
      dsimp [ν₁, ν₂]
      rw [← sub_smul, norm_smul, FortetMourierMeasure.norm_dirac, mul_one, Real.norm_eq_abs,
        show ε - 10 * ε = -(9 * ε) by ring, abs_neg, abs_of_pos (mul_pos (by norm_num) hε)]
    have hexp_mul : Real.exp (ω * 2) * ε ≤ 1 / 20 := by
      have h1 := mul_le_mul_of_nonneg_left hε_exp (Real.exp_pos (ω * 2)).le
      have h2' : Real.exp (ω * 2) * (Real.exp (-(2 * ω)) / 20) = 1 / 20 := by
        rw [← mul_div_assoc, ← Real.exp_add, show ω * 2 + -(2 * ω) = 0 by ring, Real.exp_zero]
      linarith
    rw [hν_norm]; linarith
  linarith

end Counterexample2

section Counterexample3

private def ce3Clamp (r : ℝ) : ℝ := max (-2) (min 2 r)

private lemma ce3Clamp_abs_le (r : ℝ) : |ce3Clamp r| ≤ 2 := by
  rw [ce3Clamp, abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma ce3Clamp_eq_self {r : ℝ} (hr : |r| ≤ 2) : ce3Clamp r = r := by
  have h := abs_le.mp hr; simp [ce3Clamp, min_eq_right h.2, max_eq_right h.1]

private def ce3Vel : ℝ≥0 → DomainType 1 .euclidean → EuclideanDomain 1 :=
  fun _ x ↦ WithLp.toLp 2 fun _ ↦ ce3Clamp (x.ofLp 0)

private lemma lipschitzWith_ce3Vel (t : ℝ≥0) : LipschitzWith 1 (ce3Vel t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_domain1_eq_abs]
    change dist (ce3Vel t x) (ce3Vel t y) ≤
      |(x : EuclideanDomain 1).ofLp 0 - (y : EuclideanDomain 1).ofLp 0|
    rw [dist_eq_norm, norm_euclidean1_eq_abs, PiLp.sub_apply]
    exact (abs_max_sub_max_le (-2) _ _).trans (abs_min_sub_min_le 2 _ _)

private lemma ce3Vel_isAdmissible : IsAdmissibleVelocity ce3Vel :=
  let V0 : BoundedLipschitzMap (DomainType 1 .euclidean) (EuclideanDomain 1) :=
    BoundedLipschitzMap.ofLipschitzBound (ce3Vel 0) (lipschitzWith_ce3Vel 0) 2
      fun x ↦ by rw [norm_euclidean1_eq_abs]; exact ce3Clamp_abs_le (x.ofLp 0)
  isAdmissibleVelocity_of_v3 ⟨fun _ ↦ V0, continuous_const, fun _ _ ↦ rfl⟩

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 4 := by
    rw [show (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 by rw [sq, ← Real.exp_add]; norm_num]
    exact Real.exp_one_lt_three.trans (by norm_num)
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma velocityLiftFlow_ce3Vel_on_ball {x : EuclideanDomain 1} (hx_norm : ‖x‖ < 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    velocityLiftFlow ce3Vel ce3Vel_isAdmissible 0 t x = Real.exp t • x := by
  let f : ℝ → EuclideanDomain 1 := fun u ↦ velocityLiftFlow ce3Vel ce3Vel_isAdmissible 0 u x
  let g : ℝ → EuclideanDomain 1 := fun u ↦ Real.exp u • x
  have h_eq_ce3 : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), velocityLift ce3Vel u (g u) = g u := fun u hu ↦ by
    have hnorm_g : ‖g u‖ ≤ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul (Real.exp_le_exp.mpr hu.2) hx_norm.le (norm_nonneg _)
        (Real.exp_pos _).le).trans (by linarith [exp_half_lt_two])
    have habs_g : |(g u).ofLp 0| ≤ 2 := by rwa [← norm_euclidean1_eq_abs]
    ext i; fin_cases i; simp [velocityLift_apply, ce3Vel, ce3Clamp_eq_self habs_g]
  have hLip : ∀ u ∈ Set.Ico (0 : ℝ) (1 / 2),
      LipschitzOnWith 1 (velocityLift ce3Vel u) Set.univ := fun u _ ↦ by
    have hcomp : velocityLift ce3Vel u = ce3Vel u.toNNReal ∘ domainMk 1 .euclidean :=
      funext fun y ↦ velocityLift_apply ce3Vel u y
    rw [hcomp, show (1 : ℝ≥0) = 1 * 1 by norm_num]
    exact ((lipschitzWith_ce3Vel u.toNNReal).comp
      (lipschitzWith_one_domainMk 1 .euclidean)).lipschitzOnWith
  exact ODE_solution_unique_of_mem_Icc_right (v := velocityLift ce3Vel) (s := fun _ ↦ Set.univ)
    hLip
    ((continuous_velocityLiftFlow ce3Vel_isAdmissible).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)).continuousOn
    (fun u _ ↦ (hasDerivAt_velocityLiftFlow ce3Vel_isAdmissible 0 u x).hasDerivWithinAt)
    (fun _ _ ↦ trivial) (Real.continuous_exp.smul continuous_const).continuousOn
    (fun u hu ↦ ((Real.hasDerivAt_exp u).smul_const x |>.congr_deriv
      (by simpa using (h_eq_ce3 u (Ico_subset_Icc_self hu)).symm)).hasDerivWithinAt)
    (fun _ _ ↦ trivial) (by simp [velocityLiftFlow_self]) ht

/-- **Source-Note Counterexample 3**: the minus sign in the upper bound of Lemma 4.2 eq. (24)
(citing Ambrosio–Crippa eq. (2.6); `main.tex:620`), `det DΦ^v_{s,t}(x) ≤ exp(-∫_s^t ‖[div
v_τ]⁺‖_∞ dτ)`,
is false in general. -/
theorem disproof_lemma4_2_eq_2_6_minus_sign :
    ¬ (∀ (d : ℕ) (k : DomainKind), 1 ≤ d →
      ∀ (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
        (s t : ℝ), 0 ≤ s → s ≤ t →
        ∀ᵐ x ∂domainLebesgue d k,
          Real.exp (-∫ τ in s..t, velocityDivNegNorm v τ.toNNReal) ≤
            domainFDerivDet v hv s t x ∧
          domainFDerivDet v hv s t x ≤
            Real.exp (-∫ τ in s..t, velocityDivPosNorm v τ.toNNReal)) := by
  intro h
  have hae := h 1 .euclidean le_rfl ce3Vel ce3Vel_isAdmissible 0 (1 / 2) le_rfl (by norm_num)
  have hball_pos :
      0 < domainLebesgue 1 .euclidean (Metric.ball (0 : DomainType 1 .euclidean) 1) := by
    rw [domainLebesgue_euclidean]
    exact Metric.measure_ball_pos (volume : Measure (EuclideanDomain 1)) 0 zero_lt_one
  let S : Set (DomainType 1 .euclidean) :=
    {x | domainFDerivDet ce3Vel ce3Vel_isAdmissible 0 (1 / 2) x ≤
      Real.exp (-∫ τ in (0 : ℝ)..(1 / 2), velocityDivPosNorm ce3Vel τ.toNNReal)}
  have hnonempty : (Metric.ball (0 : DomainType 1 .euclidean) 1 ∩ S).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : Metric.ball (0 : DomainType 1 .euclidean) 1 ⊆ {x | x ∉ S} :=
      fun x hx hle ↦ by
        have hx_mem : x ∈ Metric.ball (0 : DomainType 1 .euclidean) 1 ∩ S := ⟨hx, hle⟩
        rw [hempty] at hx_mem; exact hx_mem
    exact hball_pos.ne' (measure_mono_null hsub (ae_iff.mp (hae.mono fun _ hx ↦ hx.2)))
  rcases hnonempty with ⟨x, hx_ball, hle⟩
  change domainFDerivDet ce3Vel ce3Vel_isAdmissible 0 (1 / 2) x ≤
    Real.exp (-∫ τ in (0 : ℝ)..(1 / 2), velocityDivPosNorm ce3Vel τ.toNNReal) at hle
  let x₀ : EuclideanDomain 1 := x
  have hx₀_ball : x₀ ∈ Metric.ball (0 : EuclideanDomain 1) 1 := hx_ball
  have hev_eq : velocityLiftFlow ce3Vel ce3Vel_isAdmissible 0 (1 / 2) =ᶠ[𝓝 x₀]
      fun y : EuclideanDomain 1 ↦ Real.exp (1 / 2 : ℝ) • y := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx₀_ball] with y hy
    have hy_norm : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
    exact velocityLiftFlow_ce3Vel_on_ball hy_norm ⟨by norm_num, le_rfl⟩
  have hfderiv : fderiv ℝ (velocityLiftFlow ce3Vel ce3Vel_isAdmissible 0 (1 / 2)) x₀ =
      Real.exp (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanDomain 1) :=
    (((hasFDerivAt_id x₀).const_smul
      (Real.exp (1 / 2 : ℝ))).congr_of_eventuallyEq hev_eq).fderiv
  have hdet : domainFDerivDet ce3Vel ce3Vel_isAdmissible 0 (1 / 2) x = Real.exp (1 / 2 : ℝ) := by
    rw [domainFDerivDet_euclidean]
    change (fderiv ℝ (velocityLiftFlow ce3Vel ce3Vel_isAdmissible 0 (1 / 2)) x₀).det = _
    rw [hfderiv]
    change LinearMap.det (Real.exp (1 / 2 : ℝ) • LinearMap.id) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin, pow_one]
  have hrhs_le : Real.exp (-∫ τ in (0 : ℝ)..(1 / 2), velocityDivPosNorm ce3Vel τ.toNNReal) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact intervalIntegral.integral_nonneg (by norm_num) fun τ _ ↦
      velocityDivPosNorm_nonneg ce3Vel τ.toNNReal
  have hlhs_gt : (1 : ℝ) < Real.exp (1 / 2 : ℝ) := by simp
  linarith

end Counterexample3

section NonVacuity

private def nvVel (k : DomainKind) : ℝ≥0 → DomainType 1 k → EuclideanDomain 1 :=
  fun _ _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)

private lemma nvVel_ne_zero (k : DomainKind) : nvVel k ≠ 0 := by
  intro h
  have h0 := congrArg (fun u : ℝ≥0 → DomainType 1 k → EuclideanDomain 1 ↦ (u 0 0).ofLp 0) h
  simp [nvVel] at h0

private lemma nvVel_isAdmissible (k : DomainKind) : IsAdmissibleVelocity (nvVel k) :=
  isAdmissibleVelocity_of_v3 ⟨fun _ ↦ BoundedLipschitzMap.const _ (WithLp.toLp 2 fun _ ↦ 1),
    continuous_const, fun _ _ ↦ rfl⟩

private def nvUnitBall : Set (DomainType 1 .euclidean) := Metric.closedBall 0 1

private lemma measurableSet_nvUnitBall : MeasurableSet nvUnitBall :=
  Metric.isClosed_closedBall.measurableSet

private lemma domainLebesgue_nvUnitBall_ne_top :
    domainLebesgue 1 .euclidean nvUnitBall ≠ ∞ := by
  change (volume : Measure (EuclideanDomain 1)) (Metric.closedBall 0 1) ≠ ∞
  exact (isCompact_closedBall (0 : EuclideanDomain 1) 1).measure_lt_top.ne

private lemma domainLebesgue_nvUnitBall_pos :
    0 < domainLebesgue 1 .euclidean nvUnitBall := by
  change 0 < (volume : Measure (EuclideanDomain 1)) (Metric.closedBall 0 1)
  exact (Metric.measure_ball_pos (volume : Measure (EuclideanDomain 1)) 0 zero_lt_one).trans_le
    (measure_mono Metric.ball_subset_closedBall)

private def nvDensity : (k : DomainKind) → DomainType 1 k → ℝ
  | .euclidean => Set.indicator nvUnitBall (fun _ ↦ (1 : ℝ))
  | .torus => fun _ ↦ (1 : ℝ)

private lemma nvDensity_memLpNonneg (k : DomainKind) (pExp : ℝ≥0∞) :
    MemLpNonneg (domainLebesgue 1 k) pExp (nvDensity k) := by
  cases k with
  | euclidean =>
    refine ⟨?_, ?_, ?_⟩
    · rw [nvDensity, integrable_indicator_iff measurableSet_nvUnitBall]
      exact integrableOn_const domainLebesgue_nvUnitBall_ne_top
    · rw [nvDensity]
      exact memLp_indicator_const pExp measurableSet_nvUnitBall.nullMeasurableSet 1
        (Or.inr domainLebesgue_nvUnitBall_ne_top)
    · exact Filter.Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  | torus =>
    refine ⟨integrable_const 1, memLp_const 1, Filter.Eventually.of_forall fun _ ↦ zero_le_one⟩

private def nvMeasure (k : DomainKind) : FortetMourierMeasure (DomainType 1 k) :=
  FortetMourierMeasure.ofFiniteMeasure
    (densityFiniteMeasure (domainLebesgue 1 k) (nvDensity k)
      (nvDensity_memLpNonneg k 1).integrable (nvDensity_memLpNonneg k 1).ae_nonneg)

private lemma nvMeasure_ne_zero (k : DomainKind) : nvMeasure k ≠ 0 := by
  cases k with
  | euclidean =>
    intro h0
    have hval := congrArg (fun μ : FortetMourierMeasure (DomainType 1 .euclidean) ↦
      μ nvUnitBall) h0
    rw [nvMeasure, FortetMourierMeasure.ofFiniteMeasure_apply _ measurableSet_nvUnitBall,
      densityFiniteMeasure_measureReal_apply _ _ _ _ measurableSet_nvUnitBall,
      FortetMourierMeasure.zero_apply] at hval
    have hset : ∫ x in nvUnitBall, nvDensity .euclidean x ∂domainLebesgue 1 .euclidean =
        (domainLebesgue 1 .euclidean).real nvUnitBall := by
      rw [nvDensity, setIntegral_congr_fun measurableSet_nvUnitBall
          (fun x hx ↦ Set.indicator_of_mem hx _),
        setIntegral_const, smul_eq_mul, mul_one]
    rw [hset] at hval
    have hpos : 0 < (domainLebesgue 1 .euclidean).real nvUnitBall :=
      ENNReal.toReal_pos domainLebesgue_nvUnitBall_pos.ne' domainLebesgue_nvUnitBall_ne_top
    linarith
  | torus =>
    intro h0
    have htv := congrArg FortetMourierMeasure.tvNorm h0
    rw [nvMeasure, FortetMourierMeasure.tvNorm_ofFiniteMeasure, densityFiniteMeasure_toMeasure,
      FortetMourierMeasure.tvNorm_zero, measureReal_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, nvDensity] at htv
    have h1 :
        (∫⁻ _ : DomainType 1 .torus, ENNReal.ofReal (1 : ℝ) ∂domainLebesgue 1 .torus) = 1 := by
      simp only [ENNReal.ofReal_one, lintegral_const, one_mul, measure_univ]
    rw [h1] at htv; norm_num at htv

private def nvProd (k : DomainKind) :
    ℝ≥0 → FortetMourierMeasure (DomainType 1 k) → FortetMourierMeasure (DomainType 1 k) :=
  fun _ μ ↦ (1 + (μ.integral (BoundedLipschitzMap.const _ 1)) ^ 2)⁻¹ • nvMeasure k

private def nvRate (k : DomainKind) :
    ℝ≥0 → FortetMourierMeasure (DomainType 1 k) → BoundedLipschitzMap (DomainType 1 k) ℝ :=
  fun _ _ ↦ BoundedLipschitzMap.const (DomainType 1 k) (-1)

private lemma inv_one_add_sq_sub_le (a b : ℝ) : |(1 + a ^ 2)⁻¹ - (1 + b ^ 2)⁻¹| ≤ |a - b| := by
  have h1 : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have h2 : (0 : ℝ) < 1 + b ^ 2 := by positivity
  rw [show (1 + a ^ 2)⁻¹ - (1 + b ^ 2)⁻¹ = (b - a) * (a + b) / ((1 + a ^ 2) * (1 + b ^ 2))
    by field_simp [h1.ne', h2.ne']; ring, abs_div, abs_mul, abs_of_pos (mul_pos h1 h2),
    abs_sub_comm b a]
  have ha : |a| / (1 + a ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h1 zero_lt_two]; nlinarith [sq_abs a, sq_nonneg (|a| - 1)]
  have hb : |b| / (1 + b ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h2 zero_lt_two]; nlinarith [sq_abs b, sq_nonneg (|b| - 1)]
  have hfrac : |a + b| / ((1 + a ^ 2) * (1 + b ^ 2)) ≤ 1 := by
    have hs : |a + b| / ((1 + a ^ 2) * (1 + b ^ 2)) ≤
        (|a| / (1 + a ^ 2)) * (1 / (1 + b ^ 2)) + (1 / (1 + a ^ 2)) * (|b| / (1 + b ^ 2)) := by
      rw [show (|a| / (1 + a ^ 2)) * (1 / (1 + b ^ 2)) + (1 / (1 + a ^ 2)) * (|b| / (1 + b ^ 2)) =
          (|a| + |b|) / ((1 + a ^ 2) * (1 + b ^ 2)) by field_simp [h1.ne', h2.ne']]
      exact div_le_div_of_nonneg_right (abs_add_le a b) (mul_pos h1 h2).le
    have hb1 : 1 / (1 + b ^ 2) ≤ 1 := div_le_one_of_le₀ (by linarith [sq_nonneg b]) h2.le
    have ha1 : 1 / (1 + a ^ 2) ≤ 1 := div_le_one_of_le₀ (by linarith [sq_nonneg a]) h1.le
    linarith [mul_le_mul ha hb1 (by positivity) (by positivity),
      mul_le_mul ha1 hb (by positivity) (by positivity)]
  simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hfrac (abs_nonneg (a - b))

private lemma nvProd_nonneg (k : DomainKind) (t : ℝ≥0)
    (μ : FortetMourierMeasure (DomainType 1 k)) : 0 ≤ nvProd k t μ :=
  FortetMourierMeasure.smul_nonneg (by positivity) (FortetMourierMeasure.ofFiniteMeasure_nonneg _)

private lemma nvProd_isAdmissible (k : DomainKind) : IsAdmissibleReaction (nvProd k) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [satisfiesA1_iff]
    have hc : Continuous fun μ : FortetMourierMeasure (DomainType 1 k) ↦
        (1 + (μ.integral (BoundedLipschitzMap.const _ 1)) ^ 2)⁻¹ :=
      Continuous.inv₀ (continuous_const.add
        ((FortetMourierMeasure.continuous_integral_boundedLipschitz _).pow 2))
        fun _ ↦ by positivity
    exact (hc.comp continuous_snd).smul continuous_const
  · rw [satisfiesA2_iff]
    refine fun _ _ _ ↦ ⟨‖nvMeasure k‖ + 1, by positivity, fun _ _ μ₁ μ₂ _ _ ↦ ?_⟩
    rw [nvProd, nvProd, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have hdiff : |(1 + (μ₁.integral (BoundedLipschitzMap.const _ 1)) ^ 2)⁻¹ -
        (1 + (μ₂.integral (BoundedLipschitzMap.const _ 1)) ^ 2)⁻¹| ≤ ‖μ₁ - μ₂‖ := by
      refine (inv_one_add_sq_sub_le _ _).trans ?_
      rw [← FortetMourierMeasure.integral_sub_boundedLipschitz]
      simpa using FortetMourierMeasure.abs_integral_boundedLipschitz_le (μ₁ - μ₂)
        (BoundedLipschitzMap.const _ 1)
    exact (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)).trans
      (by nlinarith [norm_nonneg (μ₁ - μ₂)])
  · rw [satisfiesA3_iff]
    refine fun _ _ ↦ ⟨(nvMeasure k).tvNorm + 1, by linarith [(nvMeasure k).tvNorm_nonneg],
      fun _ μ _ ↦ ?_⟩
    rw [nvProd, FortetMourierMeasure.tvNorm_smul,
      abs_of_pos (by positivity : 0 < (1 + (μ.integral (BoundedLipschitzMap.const _ 1)) ^ 2)⁻¹)]
    have hle1 : (1 + (μ.integral (BoundedLipschitzMap.const _ 1)) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
    nlinarith [(nvMeasure k).tvNorm_nonneg]

private lemma withDensityBoundedCLM_const_apply {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (c : ℝ) (μ : FortetMourierMeasure X) :
    FortetMourierMeasure.withDensityBoundedCLM (BoundedLipschitzMap.const X c) μ = c • μ := by
  refine sub_eq_zero.mp (FortetMourierMeasure.eq_zero_of_forall_integral_boundedLipschitz_eq_zero
    fun f ↦ ?_)
  rw [FortetMourierMeasure.integral_sub_boundedLipschitz,
    FortetMourierMeasure.withDensityBoundedCLM_apply,
    FortetMourierMeasure.integral_withDensityBounded
      (BoundedLipschitzMap.const X c).continuous.measurable
      ⟨‖BoundedLipschitzMap.const X c‖, fun x ↦ (BoundedLipschitzMap.const X c).norm_apply_le x⟩
      μ f.continuous.measurable ⟨‖f‖, fun x ↦ f.norm_apply_le x⟩,
    FortetMourierMeasure.integral_smul_boundedLipschitz]
  simp only [BoundedLipschitzMap.const_apply]
  rw [μ.integral_smul_right c f, sub_self]

private lemma specificReaction_nv_eq (k : DomainKind) (t : ℝ≥0)
    (μ : FortetMourierMeasure (DomainType 1 k)) :
    specificReaction (nvProd k) (nvRate k) t μ = nvProd k t μ - μ := by
  rw [specificReaction_apply, nvRate, withDensityBoundedCLM_const_apply, neg_one_smul,
    sub_eq_add_neg]

private lemma measureLpENorm_specific_nv_le (k : DomainKind) {pExp : ℝ≥0∞} (hp : 1 ≤ pExp)
    (t : ℝ≥0) (μ : FortetMourierMeasure (DomainType 1 k)) :
    measureLpENorm 1 k pExp (specificReaction (nvProd k) (nvRate k) t μ) ≤
      measureLpENorm 1 k pExp (nvMeasure k) + measureLpENorm 1 k pExp μ := by
  rw [specificReaction_nv_eq, sub_eq_add_neg]
  have hc_le : ‖(1 + (μ.integral (BoundedLipschitzMap.const _ 1)) ^ 2)⁻¹‖ₑ ≤ 1 := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (by positivity :
      0 < (1 + (μ.integral (BoundedLipschitzMap.const _ 1)) ^ 2)⁻¹)]
    exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))
  have h2 := (measureLpENorm_smul_le pExp
    (1 + (μ.integral (BoundedLipschitzMap.const _ 1)) ^ 2)⁻¹ (nvMeasure k)).trans
    ((mul_le_mul_of_nonneg_right hc_le bot_le).trans_eq (one_mul _))
  have h3 : measureLpENorm 1 k pExp (-μ) ≤ measureLpENorm 1 k pExp μ := by
    simpa using measureLpENorm_smul_le pExp (-1 : ℝ) μ
  exact (measureLpENorm_add_le hp (nvProd k t μ) (-μ)).trans (add_le_add h2 h3)

/-- **Joint Non-Vacuity Witness**: for both `k = .euclidean` and `k = .torus` (`d = 1`) and every
$1 \le p \le \infty$, there exists a nontrivial tuple `(v, p, F, ν)` with `v ≠ 0`, `ν ≠ 0` jointly
satisfying `(V1)`–`(V3)`, `(A1)`–`(A3)`, `(A2')`–`(A3')`, boundedness of `F`, shifted positivity,
`(A4_p)`, and $L^1_+ \cap L^p_+$ regularity. -/
theorem nonvacuity_witness_euclidean_and_torus (k : DomainKind) {pExp : ℝ≥0∞} (hp : 1 ≤ pExp) :
    ∃ (v : ℝ≥0 → DomainType 1 k → EuclideanDomain 1) (_ : IsAdmissibleVelocity v)
      (p : ℝ≥0 → FortetMourierMeasure (DomainType 1 k) → FortetMourierMeasure (DomainType 1 k))
      (F : ℝ≥0 → FortetMourierMeasure (DomainType 1 k) →
        BoundedLipschitzMap (DomainType 1 k) ℝ)
      (ν : FortetMourierMeasure (DomainType 1 k)),
      v ≠ 0 ∧ IsAdmissibleReaction p ∧ (∀ t μ, 0 ≤ p t μ) ∧
      Continuous (Function.uncurry F) ∧ SatisfiesA2Prime F ∧ SatisfiesA3Prime F ∧
      IsAdmissibleReaction (specificReaction p F) ∧
      SatisfiesBoundedRateAll k F ∧ SatisfiesBoundedRateNonneg k F ∧
      SatisfiesShiftedPositivity k (specificReaction p F) ∧
      SatisfiesA4p 1 k (specificReaction p F) pExp ∧ IsAcNonnegLp 1 k pExp ν ∧ ν ≠ 0 := by
  refine ⟨nvVel k, nvVel_isAdmissible k, nvProd k, nvRate k, nvMeasure k, nvVel_ne_zero k,
    nvProd_isAdmissible k, nvProd_nonneg k, continuous_const,
    fun _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ _ ↦ by simp [nvRate]⟩,
    fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ by simp [nvRate]⟩, ?_,
    fun _ _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ ↦ by simp [nvRate]⟩,
    fun _ _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ by simp [nvRate]⟩,
    fun _ _ _ _ ↦ ⟨1, fun t _ μ _ ↦ by
      rw [specificReaction_nv_eq, one_smul, sub_add_cancel]; exact nvProd_nonneg k t μ⟩,
    ?_, ⟨nvDensity k, nvDensity_memLpNonneg k pExp, rfl⟩, nvMeasure_ne_zero k⟩
  · have hp_adm := nvProd_isAdmissible k
    refine ⟨?_, ?_, ?_⟩
    · rw [satisfiesA1_iff, show Function.uncurry (specificReaction (nvProd k) (nvRate k)) =
          fun p ↦ nvProd k p.1 p.2 - p.2 from funext fun p ↦ specificReaction_nv_eq k p.1 p.2]
      exact hp_adm.1.sub continuous_snd
    · rw [satisfiesA2_iff]; refine fun T R hR ↦ ?_
      obtain ⟨L, hL, hLp⟩ := hp_adm.2.1 T R hR
      refine ⟨L + 1, by linarith, fun t ht μ₁ μ₂ h1 h2 ↦ ?_⟩
      rw [specificReaction_nv_eq, specificReaction_nv_eq, show (nvProd k t μ₁ - μ₁) -
        (nvProd k t μ₂ - μ₂) = (nvProd k t μ₁ - nvProd k t μ₂) - (μ₁ - μ₂) by abel]
      exact (norm_sub_le _ _).trans (by nlinarith [hLp t ht μ₁ μ₂ h1 h2])
    · rw [satisfiesA3_iff]; refine fun R hR ↦ ?_
      obtain ⟨C, hC, hCp⟩ := hp_adm.2.2 R hR
      refine ⟨C + R, by positivity, fun t μ hμ ↦ ?_⟩
      rw [specificReaction_nv_eq, sub_eq_add_neg]
      exact (FortetMourierMeasure.tvNorm_add_le _ _).trans
        (by rw [FortetMourierMeasure.tvNorm_neg]; exact add_le_add (hCp t μ hμ) hμ)
  · have hnv_lt : measureLpENorm 1 k pExp (nvMeasure k) < ⊤ := measureLpENorm_lt_top_iff.mpr
      (isAcSignedLp_of_isAcNonnegLp ⟨nvDensity k, nvDensity_memLpNonneg k pExp, rfl⟩)
    let B₀ : ℝ := (measureLpENorm 1 k pExp (nvMeasure k)).toReal
    rw [satisfiesA4p_iff]
    refine ⟨fun t μ hμ ↦ measureLpENorm_lt_top_iff.mp
        ((measureLpENorm_specific_nv_le k hp t μ).trans_lt
          (ENNReal.add_lt_top.mpr ⟨hnv_lt, measureLpENorm_lt_top_iff.mpr hμ⟩)),
      fun _ _ r _ hr ↦ ⟨B₀ + r, by positivity, fun s _ _ μ hμ hnorm ↦ ?_⟩⟩
    exact (measureLpENorm_specific_nv_le k hp s μ).trans
      ((add_le_add (ENNReal.ofReal_toReal hnv_lt.ne).symm.le hnorm).trans_eq
        (ENNReal.ofReal_add ENNReal.toReal_nonneg hr.le).symm)

end NonVacuity

end Papers.arxiv_2501_18026

end
