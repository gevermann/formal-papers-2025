module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson Melchor Hernandez, Davide
   Pastorello, Giacomo De Palma, "Mean-field limit from general mixtures of experts to quantum
   neural networks", arXiv:2501.14660v1, https://arxiv.org/abs/2501.14660, DOI:
   https://doi.org/10.1007/s11005-026-02065-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14660.MeanFieldDynamics
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.MeasureTheory.Integral.Cosh

/-!
# Well-Posedness of the Torus McKean–Vlasov, Continuity, and Particle Equations

This module establishes global existence and uniqueness on `[0, T]` for strong solutions to the
deterministic McKean–Vlasov equation on the `d`-dimensional `2π`-periodic `ℓ¹` torus, weak
solutions to the associated nonlinear continuity equation, and strong solutions to the
interacting `N`-particle system under a globally Lipschitz drift for `arXiv:2501.14660v1`.
All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_14660.IsMcKeanStrongSolution.unique`
* `Papers.arxiv_2501_14660.IsMcKeanStrongSolution.isNonlinearContinuitySolution`
* `Papers.arxiv_2501_14660.exists_mcKeanFlow`
* `Papers.arxiv_2501_14660.exists_unique_isMcKeanStrongSolution`
* `Papers.arxiv_2501_14660.IsNonlinearContinuitySolution.unique`
* `Papers.arxiv_2501_14660.exists_unique_isNonlinearContinuitySolution`
* `Papers.arxiv_2501_14660.IsParticleSystemStrongSolution.unique`
* `Papers.arxiv_2501_14660.exists_particleSystemFlow`
* `Papers.arxiv_2501_14660.exists_unique_isParticleSystemStrongSolution`

## Source correspondence

* Section 2.3, Theorem 2.1 (`wellpod`, equations `FKP`, `MKV`, `Lipschitz`):
  `IsMcKeanStrongSolution.unique`, `exists_mcKeanFlow`, `exists_unique_isMcKeanStrongSolution`,
  `IsMcKeanStrongSolution.isNonlinearContinuitySolution`,
  `IsNonlinearContinuitySolution.unique`, `exists_unique_isNonlinearContinuitySolution`.
* Section 2.3, Corollary 2.1 (`wellpodsyst`, equation `particleN`):
  `IsParticleSystemStrongSolution.unique`, `exists_particleSystemFlow`,
  `exists_unique_isParticleSystemStrongSolution`.
-/

public section

namespace Papers.arxiv_2501_14660

open MeasureTheory ProbabilityTheory Topology Filter Set
open scoped ENNReal NNReal BoundedContinuousFunction Convolution Interval

/-! ### Shared Picard, clamp, Wasserstein, and torus-lift helpers -/

private theorem IsGloballyLipschitzDrift.mono {d : ℕ}
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C K : ℝ}
    (hb : IsGloballyLipschitzDrift b C) (hCK : C ≤ K) : IsGloballyLipschitzDrift b K :=
  isGloballyLipschitzDrift_iff.mpr fun x y μ ν ↦ (isGloballyLipschitzDrift_iff.mp hb x y μ ν).trans
    <| mul_le_mul_of_nonneg_right hCK (add_nonneg (norm_nonneg _) (wassersteinDist_nonneg 2 μ ν))

private def clampIcc (a b x : ℝ) : ℝ := max a (min b x)

private theorem continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem lipschitzWith_clampIcc {a b : ℝ} (h : a ≤ b) : LipschitzWith 1 (clampIcc a b) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [clampIcc, Subtype.dist_eq, Set.coe_projIcc] using
      (LipschitzWith.projIcc h).dist_le_mul x y

private theorem clampIcc_mem {a b : ℝ} (h : a ≤ b) (x : ℝ) : clampIcc a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

private theorem clampIcc_id {a b x : ℝ} (hx : x ∈ Icc a b) : clampIcc a b x = x := by
  simp [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

private noncomputable def picardBound (d : ℕ) (K : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (2 * (d : ℝ) * Real.pi) * (2 * K * t) ^ k / (k.factorial : ℝ)

private theorem picardBound_nonneg {d : ℕ} {K t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ picardBound d K k t := by dsimp [picardBound]; positivity

private theorem norm_toTorus_integral_picard {d : ℕ} {K t : ℝ} (ht : 0 ≤ t)
    (f : ℝ → TangentL1 d) {k : ℕ} (hf_le : ∀ s ∈ Ioc 0 t, ‖f s‖ ≤ 2 * K * picardBound d K k s) :
    ‖toTorus d (∫ s in (0 : ℝ)..t, f s)‖ ≤ picardBound d K (k + 1) t := by
  have hint : ∫ s in (0 : ℝ)..t, (2 * K * picardBound d K k s) = picardBound d K (k + 1) t := by
    have hrew : (fun s : ℝ ↦ 2 * K * picardBound d K k s) = fun s ↦
        ((2 * (d : ℝ) * Real.pi) * (2 * K) ^ (k + 1) / (k.factorial : ℝ)) * s ^ k := by
      ext s; dsimp [picardBound]; rw [mul_pow]; ring
    have hfac : ((k + 1).factorial : ℝ) = (k.factorial : ℝ) * ((k : ℝ) + 1) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
      sub_zero]; dsimp [picardBound]; rw [hfac, mul_pow]; field_simp; ring
  have hc : Continuous (fun s ↦ 2 * K * picardBound d K k s) := by unfold picardBound; fun_prop
  exact (norm_toTorus_le _).trans <| (intervalIntegral.norm_integral_le_of_norm_le ht
    (Eventually.of_forall hf_le) (hc.intervalIntegrable 0 t)).trans_eq hint

private theorem eq_zero_of_le_picardBound {d : ℕ} {K t x : ℝ} (hx : 0 ≤ x)
    (hle : ∀ k, x ≤ picardBound d K k t) : x = 0 := by
  have htend := (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * K * t)).const_mul
    (2 * (d : ℝ) * Real.pi)
  rw [mul_zero] at htend
  exact le_antisymm (ge_of_tendsto (htend.congr fun k ↦ by dsimp [picardBound]; ring)
    (Eventually.of_forall hle)) hx

private theorem wassersteinDist_two_le_of_forall_dist_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {F G : Ω → Torus d}
    {μ ν : ProbabilityMeasure (Torus d)} (hF : Measurable F) (hG : Measurable G)
    (hF_law : HasLaw F (μ : Measure (Torus d)) P) (hG_law : HasLaw G (ν : Measure (Torus d)) P)
    {B : ℝ} (hB0 : 0 ≤ B) (hFG : ∀ ω, dist (F ω) (G ω) ≤ B) :
    wassersteinDist 2 μ ν ≤ B := by
  have hint : Integrable (fun ω ↦ dist (F ω) (G ω) ^ 2) P := Integrable.of_bound
    ((continuous_dist.measurable.comp (hF.prodMk hG)).pow_const 2).aestronglyMeasurable
    (B ^ 2) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ dist_nonneg (hFG ω) 2)
  have hle : ∫ ω, dist (F ω) (G ω) ^ 2 ∂P ≤ B ^ 2 := (integral_mono hint (integrable_const (B ^ 2))
    fun ω ↦ pow_le_pow_left₀ dist_nonneg (hFG ω) 2).trans_eq (by simp)
  exact (Real.le_sqrt_of_sq_le ((wassersteinDist_two_sq_le_of_hasLaw P hF hG hF_law hG_law).trans
    hle)).trans_eq (Real.sqrt_sq hB0)

private theorem wassersteinDist_map_le {d : ℕ} (μ₀ : ProbabilityMeasure (Torus d))
    {f g : Torus d → Torus d} (hf : Measurable f) (hg : Measurable g)
    {B : ℝ} (hB0 : 0 ≤ B) (hfg : ∀ x, dist (f x) (g x) ≤ B) :
    wassersteinDist 2
      ⟨(μ₀ : Measure (Torus d)).map f,
        (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance⟩
      ⟨(μ₀ : Measure (Torus d)).map g,
        (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance⟩ ≤ B :=
  wassersteinDist_two_le_of_forall_dist_le (μ₀ : Measure (Torus d)) hf hg
    ⟨hf.aemeasurable, rfl⟩ ⟨hg.aemeasurable, rfl⟩ hB0 hfg

private theorem toTorus_toLp_update_two_pi {d : ℕ} (x : Fin d → ℝ) (k : Fin d) :
    toTorus d (WithLp.toLp 1 (Function.update x k (x k + 2 * Real.pi))) =
      toTorus d (WithLp.toLp 1 x) := by
  ext j; by_cases hjk : j = k <;> simp [toTorus_apply, hjk]

private theorem toTorus_toLp_equivIco {d : ℕ} (θ : Torus d) :
    toTorus d (WithLp.toLp 1 fun k ↦ (AddCircle.equivIco (2 * Real.pi) 0 (θ k) : ℝ)) = θ := by
  ext k; simp [toTorus_apply, AddCircle.coe_equivIco]

private noncomputable def localLift {d : ℕ} (θ₀ θ : Torus d) (k : Fin d) : ℝ :=
  (AddCircle.equivIco (2 * Real.pi)
    ((AddCircle.equivIco (2 * Real.pi) 0 (θ₀ k) : ℝ) - Real.pi) (θ k) : ℝ)

private theorem localLift_coe {d : ℕ} (θ₀ θ : Torus d) (k : Fin d) :
    ((localLift θ₀ θ k : ℝ) : AddCircle (2 * Real.pi)) = θ k :=
  AddCircle.coe_equivIco

private theorem continuousAt_localLift {d : ℕ} (θ₀ : Torus d) : ContinuousAt (localLift θ₀) θ₀ := by
  refine continuousAt_pi.mpr fun k ↦ ?_
  let ak : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (θ₀ k) : ℝ) - Real.pi
  have hne : θ₀ k ≠ (ak : AddCircle (2 * Real.pi)) := fun heq ↦ by
    have hdiff : θ₀ k - (ak : AddCircle (2 * Real.pi)) = (Real.pi : AddCircle (2 * Real.pi)) := by
      rw [← AddCircle.coe_equivIco (p := 2 * Real.pi) (a := 0) (y := θ₀ k),
        ← QuotientAddGroup.mk_sub]; congr 1; dsimp [ak]; ring
    rw [heq, sub_self] at hdiff; have hhalf := AddCircle.norm_half_period_eq (2 * Real.pi)
    rw [mul_div_cancel_left₀ _ two_ne_zero, abs_of_pos Real.two_pi_pos,
      mul_div_cancel_left₀ _ two_ne_zero, ← congr_arg norm hdiff, norm_zero] at hhalf
    linarith [Real.pi_pos]
  exact continuous_subtype_val.continuousAt.comp <| ContinuousAt.comp
    (AddCircle.continuousAt_equivIco (2 * Real.pi) ak hne)
    ((continuous_apply k).comp (PiLp.continuous_ofLp 1 _)).continuousAt

/-! ### McKean–Vlasov uniqueness and deterministic Picard flow -/

/-- Pathwise and marginal-law uniqueness on `[0, T]` for strong solutions to the torus
McKean–Vlasov equation with globally Lipschitz drift. -/
theorem IsMcKeanStrongSolution.unique {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C T : ℝ}
    (hT : 0 ≤ T) (hb : IsGloballyLipschitzDrift b C)
    {θ₀ : Ω → Torus d} {θ₁ θ₂ : ℝ → Ω → Torus d} {μ₁ μ₂ : ℝ → ProbabilityMeasure (Torus d)}
    (h₁ : IsMcKeanStrongSolution P b T θ₀ θ₁ μ₁) (h₂ : IsMcKeanStrongSolution P b T θ₀ θ₂ μ₂) :
    ∀ t ∈ Icc 0 T, θ₁ t = θ₂ t ∧ μ₁ t = μ₂ t := by
  let K : ℝ := max C 0; have hK : 0 ≤ K := le_max_right C 0
  have hbK := isGloballyLipschitzDrift_iff.mp (hb.mono (le_max_left C 0))
  have hind : ∀ k : ℕ, ∀ t ∈ Icc 0 T, (∀ ω, ‖θ₁ t ω - θ₂ t ω‖ ≤ picardBound d K k t) ∧
      wassersteinDist 2 (μ₁ t) (μ₂ t) ≤ picardBound d K k t := fun k ↦ by
    induction k with
    | zero =>
      intro t _; simp only [picardBound, pow_zero, mul_one, Nat.factorial_zero,
        Nat.cast_one, div_one]
      exact ⟨fun ω ↦ by rw [← dist_eq_norm]; exact dist_torus_le _ _,
        wassersteinDist_le_diam one_le_two ENNReal.ofNat_ne_top _ _⟩
    | succ k ih =>
      intro t ht
      have htraj : ∀ ω, ‖θ₁ t ω - θ₂ t ω‖ ≤ picardBound d K (k + 1) t := fun ω ↦ by
        have hi : ∀ (θ : ℝ → Ω → Torus d) (μ : ℝ → ProbabilityMeasure (Torus d)),
            IsMcKeanStrongSolution P b T θ₀ θ μ →
            IntervalIntegrable (fun s ↦ b (θ s ω, μ s)) volume 0 t := fun θ μ h ↦
          ((hb.continuous.comp_continuousOn ((h.continuousOn_traj ω).prodMk
            h.continuousOn_measure)).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
            ht.1
        have hsub : θ₁ t ω - θ₂ t ω = toTorus d (∫ s in (0 : ℝ)..t,
            (b (θ₁ s ω, μ₁ s) - b (θ₂ s ω, μ₂ s))) := by
          rw [h₁.integral_eq hT hb ω ht, h₂.integral_eq hT hb ω ht, add_sub_add_left_eq_sub,
            ← map_sub, intervalIntegral.integral_sub (hi θ₁ μ₁ h₁) (hi θ₂ μ₂ h₂)]
        rw [hsub]; refine norm_toTorus_integral_picard ht.1 _ fun s hs ↦ ?_
        have hih := ih s ⟨hs.1.le, hs.2.trans ht.2⟩
        exact (hbK _ _ _ _).trans <|
          (mul_le_mul_of_nonneg_left (add_le_add (hih.1 ω) hih.2) hK).trans_eq (by ring)
      exact ⟨htraj, wassersteinDist_two_le_of_forall_dist_le P (h₁.measurable_state t ht)
        (h₂.measurable_state t ht) ⟨(h₁.measurable_state t ht).aemeasurable, (h₁.law_eq t ht).symm⟩
        ⟨(h₂.measurable_state t ht).aemeasurable, (h₂.law_eq t ht).symm⟩
        (picardBound_nonneg hK ht.1 (k + 1)) fun ω ↦ by rw [dist_eq_norm]; exact htraj ω⟩
  intro t ht
  exact ⟨funext fun ω ↦ sub_eq_zero.mp <| norm_eq_zero.mp <|
      eq_zero_of_le_picardBound (norm_nonneg _) fun k ↦ (hind k t ht).1 ω,
    (wassersteinDist_eq_zero_iff two_ne_zero _ _).mp <|
      eq_zero_of_le_picardBound (wassersteinDist_nonneg 2 _ _) fun k ↦ (hind k t ht).2⟩

private theorem isMcKeanStrongSolution_of_flow {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C T : ℝ}
    (hT : 0 ≤ T) (hb : IsGloballyLipschitzDrift b C)
    {μ₀ : ProbabilityMeasure (Torus d)} {Ψ : ℝ → Torus d → Torus d}
    {μ : ℝ → ProbabilityMeasure (Torus d)}
    (hΨ_cont : Continuous (Function.uncurry Ψ)) (hΨ_zero : ∀ x, Ψ 0 x = x)
    (hμ_map : ∀ t ∈ Icc 0 T, (μ t : Measure (Torus d)) = (μ₀ : Measure (Torus d)).map (Ψ t))
    (hΨ_int : ∀ t ∈ Icc 0 T, ∀ x, Ψ t x = x + toTorus d (∫ s in (0 : ℝ)..t, b (Ψ s x, μ s)))
    {θ₀ : Ω → Torus d} (hθ₀ : Measurable θ₀) (hlaw : HasLaw θ₀ (μ₀ : Measure (Torus d)) P) :
    IsMcKeanStrongSolution P b T θ₀ (fun t ω ↦ Ψ t (θ₀ ω)) μ := by
  rw [isMcKeanStrongSolution_iff_integral_eq P hT hb]
  refine ⟨funext fun ω ↦ hΨ_zero (θ₀ ω),
    fun t _ ↦ (hΨ_cont.comp (Continuous.prodMk_right t)).measurable.comp hθ₀, fun t ht ↦ ?_,
    fun ω ↦ (hΨ_cont.comp (continuous_id.prodMk continuous_const)).continuousOn,
    fun ω t ht ↦ hΨ_int t ht (θ₀ ω)⟩
  have hΨt : Measurable (Ψ t) := (hΨ_cont.comp (Continuous.prodMk_right t)).measurable
  rw [hμ_map t ht, ← hlaw.map_eq, Measure.map_map hΨt hθ₀]; rfl

private theorem exists_mcKeanFlow_data {d : ℕ}
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C T : ℝ}
    (hb : IsGloballyLipschitzDrift b C) (hT : 0 ≤ T) (μ₀ : ProbabilityMeasure (Torus d)) :
    ∃ (Ψ : ℝ → Torus d → Torus d) (μ : ℝ → ProbabilityMeasure (Torus d)),
      Continuous (Function.uncurry Ψ) ∧ (∀ x, Ψ 0 x = x) ∧ μ 0 = μ₀ ∧
      (∀ t, (μ t : Measure (Torus d)) = (μ₀ : Measure (Torus d)).map (Ψ t)) ∧
      (∀ t ∈ Icc 0 T, ∀ x : Torus d,
        Ψ t x = x + toTorus d (∫ s in (0 : ℝ)..t, b (Ψ s x, μ s))) := by
  let K : ℝ := max C 0; have hK : 0 ≤ K := le_max_right C 0
  have hbK := isGloballyLipschitzDrift_iff.mp (hb.mono (le_max_left C 0))
  let pushLaw : C(ℝ × Torus d, Torus d) → ℝ → ProbabilityMeasure (Torus d) := fun Φ t ↦
    ⟨(μ₀ : Measure (Torus d)).map (fun x ↦ Φ (t, x)), (Measure.isProbabilityMeasure_map_iff
      (Φ.continuous.comp (Continuous.prodMk_right t)).measurable.aemeasurable).mpr inferInstance⟩
  have hpush_cont : ∀ Φ : C(ℝ × Torus d, Torus d), Continuous (pushLaw Φ) := fun Φ ↦
    continuous_iff_continuousAt.mpr fun t₀ ↦ by
      rw [ContinuousAt, tendsto_probabilityMeasure_iff_tendsto_wassersteinDist one_le_two
        ENNReal.ofNat_ne_top, Metric.tendsto_nhds]; intro ε hε
      obtain ⟨δ, hδ, hΦu⟩ := Metric.uniformContinuousOn_iff.mp
        (((isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod
          isCompact_univ).uniformContinuousOn_of_continuous Φ.continuous.continuousOn)
        (ε / 2) (half_pos hε)
      filter_upwards [Ioo_mem_nhds (sub_lt_self t₀ (lt_min one_pos hδ))
        (lt_add_of_pos_right t₀ (lt_min one_pos hδ))] with s hs
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (wassersteinDist_nonneg 2 _ _)]
      exact (wassersteinDist_map_le μ₀ (Φ.continuous.comp (Continuous.prodMk_right s)).measurable
        (Φ.continuous.comp (Continuous.prodMk_right t₀)).measurable (half_pos hε).le fun x ↦
          (hΦu (s, x) ⟨⟨by linarith [hs.1, min_le_left 1 δ], by linarith [hs.2, min_le_left 1 δ]⟩,
            mem_univ _⟩ (t₀, x) ⟨⟨by linarith, by linarith⟩, mem_univ _⟩ <| by
              simpa [Prod.dist_eq, Real.dist_eq, abs_lt] using
                ⟨by linarith [hs.1, min_le_right 1 δ],
                  by linarith [hs.2, min_le_right 1 δ]⟩).le).trans_lt (half_lt_self hε)
  let step : C(ℝ × Torus d, Torus d) → C(ℝ × Torus d, Torus d) := fun Φ ↦
    ⟨fun p ↦ p.2 + toTorus d (∫ s in (0 : ℝ)..clampIcc 0 T p.1, b (Φ (s, p.2), pushLaw Φ s)),
      continuous_snd.add <| (continuous_toTorus d).comp <|
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (f := fun (p : ℝ × Torus d) (s : ℝ) ↦ b (Φ (s, p.2), pushLaw Φ s))
          (hb.continuous.comp ((Φ.continuous.comp (continuous_snd.prodMk
            (continuous_snd.comp continuous_fst))).prodMk ((hpush_cont Φ).comp continuous_snd)))
          ((continuous_clampIcc 0 T).comp continuous_fst)⟩
  let seq : ℕ → C(ℝ × Torus d, Torus d) := fun k ↦ step^[k] ⟨Prod.snd, continuous_snd⟩
  have hseq_succ : ∀ k, seq (k + 1) = step (seq k) := fun k ↦ Function.iterate_succ_apply' step k _
  have hseq_clamp : ∀ k t x, seq k (t, x) = seq k (clampIcc 0 T t, x) := fun k ↦ by
    induction k with
    | zero => intro _ _; rfl
    | succ k _ => intro t x; simp [hseq_succ, step, clampIcc_id (clampIcc_mem hT t)]
  have hseq_zero : ∀ k x, seq k (0, x) = x := fun k x ↦ by
    cases k with | zero => rfl | succ k => simp [hseq_succ, step, clampIcc_id ⟨le_rfl, hT⟩]
  have hind : ∀ k : ℕ, ∀ t ∈ Icc 0 T,
      (∀ x, ‖seq (k + 1) (t, x) - seq k (t, x)‖ ≤ picardBound d K k t) ∧
        wassersteinDist 2 (pushLaw (seq (k + 1)) t) (pushLaw (seq k) t) ≤
          picardBound d K k t := fun k ↦ by
    induction k with
    | zero =>
      intro t _; simp only [picardBound, pow_zero, mul_one, Nat.factorial_zero,
        Nat.cast_one, div_one]
      exact ⟨fun _ ↦ by rw [← dist_eq_norm]; exact dist_torus_le _ _,
        wassersteinDist_le_diam one_le_two ENNReal.ofNat_ne_top _ _⟩
    | succ k ih =>
      intro t ht
      have htraj : ∀ x, ‖seq (k + 2) (t, x) - seq (k + 1) (t, x)‖ ≤
          picardBound d K (k + 1) t := fun x ↦ by
        have hc_i : ∀ m, IntervalIntegrable
            (fun s ↦ b (seq m (s, x), pushLaw (seq m) s)) volume 0 t := fun m ↦
          (hb.continuous.comp (((seq m).continuous.comp (continuous_id.prodMk
            continuous_const)).prodMk (hpush_cont (seq m)))).intervalIntegrable 0 t
        have hsub : seq (k + 2) (t, x) - seq (k + 1) (t, x) = toTorus d (∫ s in (0 : ℝ)..t,
            (b (seq (k + 1) (s, x), pushLaw (seq (k + 1)) s) -
              b (seq k (s, x), pushLaw (seq k) s))) := by
          have h1 : seq (k + 2) (t, x) = x + toTorus d (∫ s in (0 : ℝ)..t,
              b (seq (k + 1) (s, x), pushLaw (seq (k + 1)) s)) := by
            simp [show k + 2 = (k + 1) + 1 from rfl, hseq_succ, step, clampIcc_id ht]
          have h2 : seq (k + 1) (t, x) = x + toTorus d (∫ s in (0 : ℝ)..t,
              b (seq k (s, x), pushLaw (seq k) s)) := by
            simp [hseq_succ, step, clampIcc_id ht]
          rw [h1, h2, add_sub_add_left_eq_sub, ← map_sub,
            intervalIntegral.integral_sub (hc_i (k + 1)) (hc_i k)]
        rw [hsub]; refine norm_toTorus_integral_picard ht.1 _ fun s hs ↦ ?_
        have hih := ih s ⟨hs.1.le, hs.2.trans ht.2⟩
        exact (hbK _ _ _ _).trans <|
          (mul_le_mul_of_nonneg_left (add_le_add (hih.1 x) hih.2) hK).trans_eq (by ring)
      exact ⟨htraj, wassersteinDist_map_le μ₀
        ((seq (k + 2)).continuous.comp (Continuous.prodMk_right t)).measurable
        ((seq (k + 1)).continuous.comp (Continuous.prodMk_right t)).measurable
        (picardBound_nonneg hK ht.1 (k + 1)) fun x ↦ by rw [dist_eq_norm]; exact htraj x⟩
  have hcomp_torus : CompleteSpace (Torus d) :=
    completeSpace_of_isComplete_univ isCompact_univ.isComplete
  have hsum : Summable (fun k ↦ picardBound d K k T) :=
    ((Real.summable_pow_div_factorial (2 * K * T)).mul_left (2 * (d : ℝ) * Real.pi)).congr
      fun k ↦ by dsimp [picardBound]; ring
  let Ψ_unc : ℝ × Torus d → Torus d := fun p ↦ seq 0 p + ∑' k : ℕ, (seq (k + 1) p - seq k p)
  have htend_unif : TendstoUniformly (fun N p ↦ seq N p) Ψ_unc atTop := by
    have htsum := tendstoUniformly_tsum_nat (f := fun k p ↦ seq (k + 1) p - seq k p) hsum
      fun k p ↦ by
        rw [hseq_clamp (k + 1) p.1 p.2, hseq_clamp k p.1 p.2]
        refine ((hind k (clampIcc 0 T p.1) (clampIcc_mem hT p.1)).1 p.2).trans ?_
        dsimp [picardBound]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (by positivity) (clampIcc_mem hT p.1).1)
            (mul_le_mul_of_nonneg_left (clampIcc_mem hT p.1).2 (by positivity)) k)
          (by positivity)) (by positivity)
    rw [Metric.tendstoUniformly_iff] at htsum ⊢; intro ε hε
    filter_upwards [htsum ε hε] with N hN p
    have htel : ∀ M, seq 0 p + ∑ k ∈ Finset.range M, (seq (k + 1) p - seq k p) = seq M p :=
      fun M ↦ by
        induction M with
        | zero => simp
        | succ M ihM => rw [Finset.sum_range_succ, ← add_assoc, ihM, add_sub_cancel]
    simpa [Ψ_unc, dist_eq_norm, ← htel N, add_sub_add_left_eq_sub] using hN p
  have hΨ_cont : Continuous Ψ_unc :=
    htend_unif.continuous (Eventually.frequently <| Eventually.of_forall fun N ↦ (seq N).continuous)
  let Ψ_map : C(ℝ × Torus d, Torus d) := ⟨Ψ_unc, hΨ_cont⟩
  let Ψ : ℝ → Torus d → Torus d := fun t x ↦ Ψ_unc (t, x)
  let μ : ℝ → ProbabilityMeasure (Torus d) := pushLaw Ψ_map
  have hΨ_zero : ∀ x, Ψ 0 x = x := fun x ↦
    tendsto_nhds_unique ((htend_unif.tendsto_at (0, x)).congr fun N ↦ hseq_zero N x)
      tendsto_const_nhds
  have hμ_zero : μ 0 = μ₀ := ProbabilityMeasure.toMeasure_injective <| by
    change (μ₀ : Measure (Torus d)).map (Ψ 0) = (μ₀ : Measure (Torus d))
    rw [show Ψ 0 = id from funext hΨ_zero, Measure.map_id]
  have hW_unif : TendstoUniformly (fun N s ↦ wassersteinDist 2 (pushLaw (seq N) s) (μ s))
      (fun _ ↦ (0 : ℝ)) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp htend_unif (ε / 2) (half_pos hε)] with N hN s
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (wassersteinDist_nonneg 2 _ _)]
    exact (wassersteinDist_map_le μ₀
      ((seq N).continuous.comp (Continuous.prodMk_right s)).measurable
      (Ψ_map.continuous.comp (Continuous.prodMk_right s)).measurable
      (half_pos hε).le fun x ↦ by rw [dist_comm]; exact (hN (s, x)).le).trans_lt
      (half_lt_self hε)
  refine ⟨Ψ, μ, hΨ_cont, hΨ_zero, hμ_zero, fun _ ↦ rfl, fun t ht x ↦ ?_⟩
  have hint_lim : Tendsto (fun N ↦ ∫ s in (0 : ℝ)..t, b (seq N (s, x), pushLaw (seq N) s))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, b (Ψ s x, μ s))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let δ : ℝ := ε / (2 * ((2 * K + 1) * (T + 1))); have hδ : 0 < δ := by positivity
    filter_upwards [Metric.tendstoUniformly_iff.mp htend_unif δ hδ,
      Metric.tendstoUniformly_iff.mp hW_unif δ hδ] with N hN_x hN_W
    have hc : ∀ Φ : C(ℝ × Torus d, Torus d),
        IntervalIntegrable (fun s ↦ b (Φ (s, x), pushLaw Φ s)) volume 0 t := fun Φ ↦
      (hb.continuous.comp ((Φ.continuous.comp (continuous_id.prodMk continuous_const)).prodMk
        (hpush_cont Φ))).intervalIntegrable 0 t
    have hsub : (∫ s in (0 : ℝ)..t, b (seq N (s, x), pushLaw (seq N) s)) -
        ∫ s in (0 : ℝ)..t, b (Ψ s x, μ s) =
        ∫ s in (0 : ℝ)..t, (b (seq N (s, x), pushLaw (seq N) s) - b (Ψ s x, μ s)) :=
      (intervalIntegral.integral_sub (hc (seq N)) (hc Ψ_map)).symm
    rw [dist_eq_norm, hsub]
    have hnorm_le : ‖∫ s in (0 : ℝ)..t,
        (b (seq N (s, x), pushLaw (seq N) s) - b (Ψ s x, μ s))‖ ≤ (2 * K * δ) * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ by
        have hx_le : ‖seq N (s, x) - Ψ s x‖ ≤ δ := by
          rw [← dist_eq_norm, dist_comm]; exact (hN_x (s, x)).le
        have hW_le : wassersteinDist 2 (pushLaw (seq N) s) (μ s) ≤ δ := by
          have h := (hN_W s).le
          rwa [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (wassersteinDist_nonneg 2 _ _)] at h
        exact (hbK _ _ _ _).trans <|
          (mul_le_mul_of_nonneg_left (add_le_add hx_le hW_le) hK).trans_eq (by ring)
    refine hnorm_le.trans_lt ((?_: (2 * K * δ) * |t - 0| ≤ ε / 2).trans_lt (half_lt_self hε))
    rw [sub_zero, abs_of_nonneg ht.1]
    calc (2 * K * δ) * t = (2 * K * t) * δ := by ring
      _ ≤ ((2 * K + 1) * (T + 1)) * δ :=
        mul_le_mul_of_nonneg_right (by nlinarith [ht.1, ht.2]) hδ.le
      _ = ε / 2 := by dsimp [δ]; field_simp
  exact tendsto_nhds_unique ((htend_unif.tendsto_at (t, x)).comp (tendsto_add_atTop_nat 1))
    ((tendsto_const_nhds.add (((continuous_toTorus d).tendsto _).comp hint_lim)).congr
      fun N ↦ by simp [hseq_succ, step, clampIcc_id ht])

/-! ### Weak nonlinear continuity equation: existence and uniqueness -/

/-- The marginal law curve of any strong McKean–Vlasov solution on `[0, T]` with globally
Lipschitz drift solves the weak nonlinear continuity equation on `[0, T]`. -/
theorem IsMcKeanStrongSolution.isNonlinearContinuitySolution {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C T : ℝ}
    (hT : 0 ≤ T) (hb : IsGloballyLipschitzDrift b C)
    {θ₀ : Ω → Torus d} {θ : ℝ → Ω → Torus d}
    {μ₀ : ProbabilityMeasure (Torus d)} {μ : ℝ → ProbabilityMeasure (Torus d)}
    (h : IsMcKeanStrongSolution P b T θ₀ θ μ) (hμ₀ : μ 0 = μ₀) :
    IsNonlinearContinuitySolution b T μ₀ μ := by
  obtain ⟨Ψ, ν, hΨ_cont, hΨ_zero, _, hν_map, hΨ_int⟩ := exists_mcKeanFlow_data hb hT μ₀
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hθ₀_meas : Measurable θ₀ := h.init ▸ h.measurable_state 0 h0_mem
  have hμ_eq_ν : ∀ s ∈ Icc 0 T, μ s = ν s := fun s hs ↦
    (h.unique hT hb (isMcKeanStrongSolution_of_flow P hT hb hΨ_cont hΨ_zero (fun t _ ↦ hν_map t)
      hΨ_int hθ₀_meas ⟨hθ₀_meas.aemeasurable, by rw [← hμ₀, h.law_eq 0 h0_mem, h.init]⟩) s hs).2
  have hν_sol : IsMcKeanStrongSolution (μ₀ : Measure (Torus d)) b T id Ψ ν :=
    isMcKeanStrongSolution_of_flow (μ₀ : Measure (Torus d)) hT hb hΨ_cont hΨ_zero
      (fun t _ ↦ hν_map t) hΨ_int measurable_id ⟨measurable_id.aemeasurable, Measure.map_id⟩
  refine ⟨hμ₀, h.continuousOn_measure, fun φ hφ hper t ht ↦ ?_⟩
  let w : Torus d → ℝ → TangentL1 d := fun x u ↦ b (Ψ (clampIcc 0 T u) x, ν (clampIcc 0 T u))
  have hw_cont : ∀ x, Continuous (w x) := fun x ↦
    hb.continuous.comp ((hΨ_cont.comp ((continuous_clampIcc 0 T).prodMk continuous_const)).prodMk
      (hν_sol.continuousOn_measure.comp_continuous (continuous_clampIcc 0 T) (clampIcc_mem hT)))
  let cle := PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin d ↦ ℝ)
  let Y : ℝ → Torus d → (Fin d → ℝ) := fun u x ↦ cle (liftMinNorm x + ∫ s in (0 : ℝ)..u, w x s)
  have hY_deriv : ∀ x u, HasDerivAt (fun r ↦ Y r x) (WithLp.ofLp (w x u)) u := fun x u ↦
    cle.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u
      ((intervalIntegral.integral_hasDerivAt_right ((hw_cont x).intervalIntegrable 0 u)
        (hw_cont x).aestronglyMeasurable.stronglyMeasurableAtFilter
        (hw_cont x).continuousAt).const_add (liftMinNorm x))
  have hY_proj : ∀ u ∈ Icc 0 T, ∀ x, toTorus d (WithLp.toLp 1 (Y u x)) = Ψ u x := fun u hu x ↦ by
    have hcongr : (∫ s in (0 : ℝ)..u, w x s) = ∫ s in (0 : ℝ)..u, b (Ψ s x, ν s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hu.1] at hs; simp [w, clampIcc_id ⟨hs.1, hs.2.trans hu.2⟩]
    change toTorus d (liftMinNorm x + ∫ s in (0 : ℝ)..u, w x s) = Ψ u x
    rw [hcongr, map_add, toTorus_liftMinNorm, ← hΨ_int u hu x]
  have hpath : ∀ x : Torus d, liftPeriodicToTorus (fun y ↦ φ (t, y)) (Ψ t x) -
      liftPeriodicToTorus (fun y ↦ φ (0, y)) x =
      ∫ s in (0 : ℝ)..t, torusContinuityGen b φ ν (clampIcc 0 T s) (Ψ s x) := fun x ↦ by
    have hg'_cont : Continuous (fun u ↦ fderiv ℝ φ (u, Y u x) (1, WithLp.ofLp (w x u))) :=
      isBoundedBilinearMap_apply.continuous.comp
        (((hφ.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk
          (continuous_iff_continuousAt.mpr fun u ↦ (hY_deriv x u).continuousAt))).prodMk
          (continuous_const.prodMk ((PiLp.continuous_ofLp 1 _).comp (hw_cont x))))
    have hftc : ∫ u in (0 : ℝ)..t, fderiv ℝ φ (u, Y u x) (1, WithLp.ofLp (w x u)) =
        φ (t, Y t x) - φ (0, Y 0 x) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ (hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt u
          ((hasDerivAt_id u).prodMk (hY_deriv x u))) (hg'_cont.intervalIntegrable 0 t)
    have hlhs_0 : liftPeriodicToTorus (fun y ↦ φ (0, y)) x = φ (0, Y 0 x) := by
      conv_lhs => rw [← hΨ_zero x, ← hY_proj 0 h0_mem x]
      exact (hper 0).liftPeriodicToTorus_toTorus _
    rw [← hY_proj t ht x, (hper t).liftPeriodicToTorus_toTorus, hlhs_0]
    change φ (t, Y t x) - φ (0, Y 0 x) = _; rw [← hftc]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs; have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    rw [clampIcc_id hsT, show w x s = b (Ψ s x, ν s) by simp [w, clampIcc_id hsT],
      ← hY_proj s hsT x, torusContinuityGen_toTorus b hper ν s (WithLp.toLp 1 (Y s x)),
      fderiv_time_space_eq_deriv_add_sum_coordPartial (hφ.differentiable one_ne_zero _)]
  have hgen_cont : Continuous (fun q : ℝ × Torus d ↦
      torusContinuityGen b φ ν (clampIcc 0 T q.1) q.2) := by
    rw [continuous_iff_continuousAt]; rintro ⟨r₀, θ₀⟩
    let F : ℝ × Torus d × TangentL1 d → ℝ := fun p ↦
      fderiv ℝ φ (p.1, localLift θ₀ p.2.1) (1, WithLp.ofLp p.2.2)
    have hper_fd : ∀ s (v : TangentL1 d),
        IsTwoPiPeriodic (fun x ↦ fderiv ℝ φ (s, x) (1, WithLp.ofLp v)) := fun s v ↦
      isTwoPiPeriodic_iff.mpr fun x k ↦ by
        rw [fderiv_time_space_eq_deriv_add_sum_coordPartial (hφ.differentiable one_ne_zero _),
          fderiv_time_space_eq_deriv_add_sum_coordPartial (hφ.differentiable one_ne_zero _)]
        have ht : (fun r ↦ φ (r, Function.update x k (x k + 2 * Real.pi))) = fun r ↦ φ (r, x) :=
          funext fun r ↦ isTwoPiPeriodic_iff.mp (hper r) x k
        simp only [ht, add_right_inj]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [isTwoPiPeriodic_iff.mp ((hper s).coordPartial j) x k]
    have hF_eq : (fun q : ℝ × Torus d ↦ torusContinuityGen b φ ν (clampIcc 0 T q.1) q.2) =
        fun q ↦ F (clampIcc 0 T q.1, q.2, b (q.2, ν (clampIcc 0 T q.1))) := funext fun q ↦ by
      rw [torusContinuityGen_eq_fderiv_lift b (hφ.differentiable one_ne_zero),
        liftPeriodicToTorus_apply]
      exact (hper_fd _ _).eq_of_coe_addCircle_eq fun k ↦ by
        rw [AddCircle.coe_equivIco, localLift_coe]
    rw [hF_eq]
    have hF_at : ContinuousAt F (clampIcc 0 T r₀, θ₀, b (θ₀, ν (clampIcc 0 T r₀))) :=
      isBoundedBilinearMap_apply.continuous.continuousAt.comp
        (((hφ.continuous_fderiv one_ne_zero).continuousAt.comp (continuousAt_fst.prodMk
          ((continuousAt_localLift θ₀).comp_of_eq (continuous_fst.comp continuous_snd).continuousAt
            rfl))).prodMk (continuousAt_const.prodMk
          ((PiLp.continuous_ofLp 1 _).comp (continuous_snd.comp continuous_snd)).continuousAt))
    have harg_at : ContinuousAt
        (fun q : ℝ × Torus d ↦ (clampIcc 0 T q.1, q.2, b (q.2, ν (clampIcc 0 T q.1))))
        (r₀, θ₀) :=
      ((continuous_clampIcc 0 T).continuousAt.comp continuousAt_fst).prodMk
        (continuousAt_snd.prodMk (hb.continuous.continuousAt.comp (continuousAt_snd.prodMk
          ((hν_sol.continuousOn_measure.comp_continuous (continuous_clampIcc 0 T)
            (clampIcc_mem hT)).continuousAt.comp continuousAt_fst))))
    exact hF_at.comp_of_eq harg_at rfl
  obtain ⟨Gmax, hGmax⟩ := (isCompact_Icc (a := 0) (b := T)).prod isCompact_univ
    |>.exists_bound_of_continuousOn hgen_cont.continuousOn
  have hfin_uIoc : IsFiniteMeasure (volume.restrict (Ι 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, Set.uIoc]; exact measure_Ioc_lt_top⟩
  have hF_int : Integrable (Function.uncurry fun s x ↦
      torusContinuityGen b φ ν (clampIcc 0 T s) (Ψ s x))
      ((volume.restrict (Ι 0 t)).prod (μ₀ : Measure (Torus d))) :=
    Integrable.of_bound
      (hgen_cont.comp (continuous_fst.prodMk hΨ_cont)).measurable.aestronglyMeasurable
      Gmax (Eventually.of_forall fun q ↦ by
        have h := hGmax (clampIcc 0 T q.1, Ψ q.1 q.2) ⟨clampIcc_mem hT q.1, mem_univ _⟩
        change ‖torusContinuityGen b φ ν (clampIcc 0 T q.1) (Ψ q.1 q.2)‖ ≤ Gmax
        rwa [clampIcc_id (clampIcc_mem hT q.1)] at h)
  have hct : ∀ r, Continuous (liftPeriodicToTorus (fun y ↦ φ (r, y))) := fun r ↦
    (hper r).continuous_liftPeriodicToTorus
      (hφ.continuous.comp (continuous_const.prodMk continuous_id))
  have hlhs_eq : ∫ θ, liftPeriodicToTorus (fun x ↦ φ (t, x)) θ ∂(μ t : Measure (Torus d)) -
        ∫ θ, liftPeriodicToTorus (fun x ↦ φ (0, x)) θ ∂(μ₀ : Measure (Torus d)) =
      ∫ x, (liftPeriodicToTorus (fun y ↦ φ (t, y)) (Ψ t x) -
        liftPeriodicToTorus (fun y ↦ φ (0, y)) x) ∂(μ₀ : Measure (Torus d)) := by
    have hΨt_aem : AEMeasurable (Ψ t) (μ₀ : Measure (Torus d)) :=
      (hΨ_cont.comp (Continuous.prodMk_right t)).measurable.aemeasurable
    rw [hμ_eq_ν t ht, hν_map t, integral_map hΨt_aem (hct t).aestronglyMeasurable]
    exact (integral_sub (((hct t).comp (hΨ_cont.comp (Continuous.prodMk_right t)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hct 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  rw [hlhs_eq]; simp_rw [hpath]; rw [← MeasureTheory.intervalIntegral_integral_swap hF_int]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs; have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hcs : Continuous (torusContinuityGen b φ ν s) :=
    (hgen_cont.comp (Continuous.prodMk_right s)).congr fun θ ↦ by simp [clampIcc_id hsT]
  have heq_gen : ∫ θ, torusContinuityGen b φ μ s θ ∂(μ s : Measure (Torus d)) =
      ∫ θ, torusContinuityGen b φ ν s θ ∂(μ s : Measure (Torus d)) :=
    integral_congr_ae (Eventually.of_forall fun θ ↦ by
      simp [torusContinuityGen_apply, hμ_eq_ν s hsT])
  have hΨs_aem : AEMeasurable (Ψ s) (μ₀ : Measure (Torus d)) :=
    (hΨ_cont.comp (Continuous.prodMk_right s)).measurable.aemeasurable
  rw [clampIcc_id hsT, heq_gen, hμ_eq_ν s hsT, hν_map s,
    integral_map hΨs_aem hcs.aestronglyMeasurable]

/-- Existence of a deterministic jointly continuous McKean flow on `[0, T]` whose marginal law
solves the nonlinear continuity equation and pushes forward any `μ₀`-distributed initial state to a
strong McKean–Vlasov solution. -/
theorem exists_mcKeanFlow {d : ℕ}
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C T : ℝ}
    (_hC : 0 < C) (hb : IsGloballyLipschitzDrift b C) (hT : 0 < T)
    (μ₀ : ProbabilityMeasure (Torus d)) :
    ∃ (Ψ : ℝ → Torus d → Torus d) (μ : ℝ → ProbabilityMeasure (Torus d)),
      Continuous (Function.uncurry Ψ) ∧ (∀ x, Ψ 0 x = x) ∧
      IsNonlinearContinuitySolution b T μ₀ μ ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {θ₀ : Ω → Torus d}, Measurable θ₀ → HasLaw θ₀ (μ₀ : Measure (Torus d)) P →
        IsMcKeanStrongSolution P b T θ₀ (fun t ω ↦ Ψ t (θ₀ ω)) μ) := by
  obtain ⟨Ψ, μ, hΨ_cont, hΨ_zero, hμ_zero, hμ_map, hΨ_int⟩ := exists_mcKeanFlow_data hb hT.le μ₀
  have hsol_id : IsMcKeanStrongSolution (μ₀ : Measure (Torus d)) b T id Ψ μ :=
    isMcKeanStrongSolution_of_flow (μ₀ : Measure (Torus d)) hT.le hb hΨ_cont hΨ_zero
      (fun t _ ↦ hμ_map t) hΨ_int measurable_id ⟨measurable_id.aemeasurable, Measure.map_id⟩
  exact ⟨Ψ, μ, hΨ_cont, hΨ_zero, hsol_id.isNonlinearContinuitySolution hT.le hb hμ_zero,
    fun {Ω} _ P _ {θ₀} hθ₀ hlaw ↦ isMcKeanStrongSolution_of_flow P hT.le hb hΨ_cont hΨ_zero
      (fun t _ ↦ hμ_map t) hΨ_int hθ₀ hlaw⟩

/-- Existence and uniqueness on `[0, T]` of strong solutions to the torus McKean–Vlasov equation
with globally Lipschitz drift. -/
theorem exists_unique_isMcKeanStrongSolution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C T : ℝ}
    (hC : 0 < C) (hb : IsGloballyLipschitzDrift b C) (hT : 0 < T)
    {θ₀ : Ω → Torus d} (hθ₀ : Measurable θ₀) :
    ∃ (θ : ℝ → Ω → Torus d) (μ : ℝ → ProbabilityMeasure (Torus d)),
      IsMcKeanStrongSolution P b T θ₀ θ μ ∧
      ∀ θ' μ', IsMcKeanStrongSolution P b T θ₀ θ' μ' →
        ∀ t ∈ Icc 0 T, θ' t = θ t ∧ μ' t = μ t := by
  let μ₀ : ProbabilityMeasure (Torus d) :=
    ⟨P.map θ₀, (Measure.isProbabilityMeasure_map_iff hθ₀.aemeasurable).mpr inferInstance⟩
  obtain ⟨Ψ, μ, _, _, _, hΨ_sol⟩ := exists_mcKeanFlow hC hb hT μ₀
  have hsol := hΨ_sol P hθ₀ ⟨hθ₀.aemeasurable, rfl⟩
  exact ⟨fun t ω ↦ Ψ t (θ₀ ω), μ, hsol, fun θ' μ' hsol' ↦ hsol'.unique hT.le hb hsol⟩

/-! ### Characteristic-flow mollification and uniqueness for the continuity equation -/

private theorem abs_fderiv_convolution_left_apply_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G] {m : Measure G} [SFinite m]
    [m.IsAddLeftInvariant] [m.IsNegInvariant] {ρ u : G → ℝ}
    (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y ∂m = 1) (hu : LocallyIntegrable u m) {x dir : G} {c : ℝ}
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ Function.support ρ,
      |u (x - z + s • dir) - u (x - z)| ≤ s * c) :
    |fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, m] u) x dir| ≤ c := by
  have hup := hρc.fderiv_convolution_left_apply_le hρ hρ0 hρ1 hu (x := x) (d := dir) (c := c) <|
    h.mono fun s hs z hz ↦ by linarith [le_abs_self (u (x - z + s • dir) - u (x - z)), hs z hz]
  have hneg := hρc.fderiv_convolution_left_apply_le hρ hρ0 hρ1 hu.neg (x := x) (d := dir)
    (c := c) <| h.mono fun s hs z hz ↦ by
      simp only [Pi.neg_apply]; linarith [neg_le_abs (u (x - z + s • dir) - u (x - z)), hs z hz]
  rw [show ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, m] (-u) =
      -(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, m] u) by
    ext y; simp [convolution_def, integral_neg], fderiv_neg, neg_apply] at hneg
  exact abs_le.mpr ⟨by linarith, hup⟩

private theorem norm_intervalIntegral_shift_le_cosh {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k C s : ℝ} (hk : k ≠ 0) (hC : 0 ≤ C) {F : ℝ → E} (t : ℝ)
    (hF : ∀ r, ‖F r‖ ≤ C * Real.cosh (k * (r - s))) :
    ‖∫ r in s..t, F r‖ ≤ C * Real.cosh (k * (t - s)) / |k| := by
  have hshift : ∫ r in s..t, F r = ∫ q in (0 : ℝ)..(t - s), F (q + s) := by
    rw [intervalIntegral.integral_comp_add_right F s, zero_add, sub_add_cancel]
  rw [hshift]
  exact TauCeti.norm_intervalIntegral_le_cosh hk hC (t - s)
    (.of_forall fun q ↦ by simpa [add_sub_cancel_right] using hF (q + s))

private theorem exists_global_nonautoFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℝ → E → E} {L : ℝ≥0} {V : ℝ}
    (hv_cont : Continuous (Function.uncurry v)) (hv_lip : ∀ r, LipschitzWith L (v r))
    (hV0 : 0 ≤ V) (hv_bound : ∀ r x, ‖v r x‖ ≤ V) :
    ∃ Φ : ℝ → ℝ → E → E,
      (∀ s t x, Φ s t x = x + ∫ r in s..t, v r (Φ s r x)) ∧
      (∀ s t x, HasDerivAt (fun u ↦ Φ s u x) (v t (Φ s t x)) t) ∧
      (∀ {γ : ℝ → E} {s t : ℝ}, (∀ u, HasDerivAt γ (v u (γ u)) u) → γ t = Φ s t (γ s)) ∧
      (∀ s t x, dist (Φ s t x) x ≤ |t - s| * V) ∧
      (∀ s t x y, dist (Φ s t x) (Φ s t y) ≤ Real.exp ((L : ℝ) * |t - s|) * dist x y) ∧
      Continuous (fun p : (ℝ × ℝ) × E ↦ Φ p.1.1 p.1.2 p.2) := by
  let k : ℝ := (L : ℝ) + 1; have hk : 0 < k := by positivity
  let curv : ℝ → E → (ℝ →ᵇ E) → ℝ → E := fun s x u t ↦ x + Real.cosh (2 * k * (t - s)) • u t
  let pmap : ℝ → E → (ℝ →ᵇ E) → ℝ → E := fun s x u t ↦
    (Real.cosh (2 * k * (t - s)))⁻¹ • ∫ r in s..t, v r (curv s x u r)
  have hcurv_cont : ∀ s x (u : ℝ →ᵇ E), Continuous (curv s x u) := fun s x u ↦
    continuous_const.add ((Real.continuous_cosh.comp (by fun_prop)).smul u.continuous)
  have hmap_cont : ∀ s x (u : ℝ →ᵇ E), Continuous (pmap s x u) := fun s x u ↦
    (Continuous.inv₀ (by fun_prop) fun _ ↦ (Real.cosh_pos _).ne').smul
      (intervalIntegral.continuous_primitive (fun a b ↦
        (hv_cont.comp (continuous_id.prodMk (hcurv_cont s x u))).intervalIntegrable a b) s)
  have hmap_bd : ∀ s x (u : ℝ →ᵇ E) t, ‖pmap s x u t‖ ≤ V / (2 * k) := fun s x u t ↦ by
    have hc : (0 : ℝ) < Real.cosh (2 * k * (t - s)) := Real.cosh_pos _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc]
    exact ((norm_intervalIntegral_shift_le_cosh (k := 2 * k) (by positivity) hV0 t fun r ↦
      (hv_bound r _).trans (le_mul_of_one_le_right hV0 (Real.one_le_cosh _))).trans_eq
        (by rw [abs_of_pos (by positivity)])).trans_eq (by field_simp)
  let Tmap (s : ℝ) (x : E) (u : ℝ →ᵇ E) : ℝ →ᵇ E :=
    BoundedContinuousFunction.ofNormedAddCommGroup (pmap s x u) (hmap_cont s x u)
      (V / (2 * k)) (hmap_bd s x u)
  have hT_contr : ∀ s x, ContractingWith (1 / 2 : ℝ≥0) (Tmap s x) := fun s x ↦ by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num,
      BoundedContinuousFunction.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
    intro t; have hc : (0 : ℝ) < Real.cosh (2 * k * (t - s)) := Real.cosh_pos _
    have hi : ∀ u : ℝ →ᵇ E, IntervalIntegrable (fun r ↦ v r (curv s x u r)) volume s t :=
      fun u ↦ (hv_cont.comp (continuous_id.prodMk (hcurv_cont s x u))).intervalIntegrable s t
    have hint := norm_intervalIntegral_shift_le_cosh (k := 2 * k) (by positivity)
      (mul_nonneg hk.le dist_nonneg) t (F := fun r ↦
        v r (curv s x u₁ r) - v r (curv s x u₂ r)) fun r ↦ by
      have hsub : curv s x u₁ r - curv s x u₂ r = Real.cosh (2 * k * (r - s)) • (u₁ r - u₂ r) := by
        simp [curv, smul_sub]
      rw [← dist_eq_norm]; refine ((hv_lip r).dist_le_mul _ _).trans ?_
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _),
        ← dist_eq_norm]
      have hle : (L : ℝ) ≤ k := by linarith
      calc (L : ℝ) * (Real.cosh (2 * k * (r - s)) * dist (u₁ r) (u₂ r))
          ≤ k * (Real.cosh (2 * k * (r - s)) * dist u₁ u₂) := by
            gcongr; exact u₁.dist_coe_le_dist r
        _ = (k * dist u₁ u₂) * Real.cosh (2 * k * (r - s)) := by ring
    rw [intervalIntegral.integral_sub (hi u₁) (hi u₂), abs_of_pos (by positivity)] at hint
    rw [dist_eq_norm]; change ‖pmap s x u₁ t - pmap s x u₂ t‖ ≤ 1 / 2 * dist u₁ u₂
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc]
    exact hint.trans_eq (by field_simp)
  let Φ : ℝ → ℝ → E → E := fun s t x ↦ curv s x ((hT_contr s x).fixedPoint (Tmap s x)) t
  have hΦ_int : ∀ s t x, Φ s t x = x + ∫ r in s..t, v r (Φ s r x) := fun s t x ↦ by
    have hfix := congrArg (fun w : ℝ →ᵇ E ↦ w t) ((hT_contr s x).fixedPoint_isFixedPt)
    change pmap s x ((hT_contr s x).fixedPoint (Tmap s x)) t =
      ((hT_contr s x).fixedPoint (Tmap s x)) t at hfix
    dsimp [Φ, curv]; rw [← hfix]; dsimp [pmap]
    rw [smul_inv_smul₀ (Real.cosh_pos (2 * k * (t - s))).ne']
  have hΦ_self : ∀ s x, Φ s s x = x := fun s x ↦ by
    rw [hΦ_int, intervalIntegral.integral_same, add_zero]
  have hΦ_deriv : ∀ s t x, HasDerivAt (fun u ↦ Φ s u x) (v t (Φ s t x)) t := fun s t x ↦ by
    have hct : Continuous (fun r ↦ v r (Φ s r x)) :=
      hv_cont.comp (continuous_id.prodMk (hcurv_cont s x _))
    exact ((intervalIntegral.integral_hasDerivAt_right (hct.intervalIntegrable s t)
      (hct.stronglyMeasurableAtFilter _ _) hct.continuousAt).const_add x).congr_of_eventuallyEq
        (.of_forall fun u ↦ hΦ_int s u x)
  have hΦ_uniq : ∀ {γ : ℝ → E} {s t : ℝ},
      (∀ u, HasDerivAt γ (v u (γ u)) u) → γ t = Φ s t (γ s) := fun {γ s t} hγ ↦
    congrFun (ODE_solution_unique_univ (v := v) (s := fun _ ↦ univ) (t₀ := s)
      (fun u ↦ (hv_lip u).lipschitzOnWith) (fun u ↦ ⟨hγ u, trivial⟩)
      (fun u ↦ ⟨hΦ_deriv s u (γ s), trivial⟩) (hΦ_self s (γ s)).symm) t
  have hΦ_disp : ∀ s t x, dist (Φ s t x) x ≤ |t - s| * V := fun s t x ↦ by
    rw [dist_eq_norm, hΦ_int, add_sub_cancel_left, mul_comm]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ ↦ hv_bound _ _
  have hΦ_lip : ∀ s t x y,
      dist (Φ s t x) (Φ s t y) ≤ Real.exp ((L : ℝ) * |t - s|) * dist x y := fun s t x y ↦ by
    have hfwd : ∀ (w : ℝ → E → E) (hw : ∀ r, LipschitzWith L (w r))
        {Ψ : ℝ → ℝ → E → E} (hΨ0 : ∀ a z, Ψ a a z = z)
        (hΨd : ∀ a r z, HasDerivAt (fun u ↦ Ψ a u z) (w r (Ψ a r z)) r)
        {a b : ℝ} (hab : a ≤ b) (z₁ z₂ : E),
        dist (Ψ a b z₁) (Ψ a b z₂) ≤ Real.exp ((L : ℝ) * (b - a)) * dist z₁ z₂ :=
      fun w hw Ψ hΨ0 hΨd a b hab z₁ z₂ ↦ by
        rw [mul_comm]; exact dist_le_of_trajectories_ODE hw
          (continuous_iff_continuousAt.mpr fun r ↦ (hΨd a r z₁).continuousAt).continuousOn
          (fun r _ ↦ (hΨd a r z₁).hasDerivWithinAt)
          (continuous_iff_continuousAt.mpr fun r ↦ (hΨd a r z₂).continuousAt).continuousOn
          (fun r _ ↦ (hΨd a r z₂).hasDerivWithinAt) (by simp [hΨ0]) b ⟨hab, le_rfl⟩
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hfwd v hv_lip hΦ_self hΦ_deriv hst x y
    · have hΨ'd : ∀ a r z, HasDerivAt (fun u ↦ Φ (-a) (-u) z) (-v (-r) (Φ (-a) (-r) z)) r :=
        fun a r z ↦ by
          simpa [Function.comp_def, neg_one_smul] using
            (hΦ_deriv (-a) (-r) z).scomp r (hasDerivAt_id r).neg
      rw [abs_of_nonpos (sub_nonpos.mpr hts)]
      simpa [neg_neg, show (-t) - (-s) = -(t - s) by ring] using
        hfwd (fun u z ↦ -v (-u) z) (fun u ↦ (hv_lip (-u)).neg)
          (fun a z ↦ hΦ_self (-a) z) hΨ'd (neg_le_neg hts) x y
  have hΦ_cont : Continuous (fun p : (ℝ × ℝ) × E ↦ Φ p.1.1 p.1.2 p.2) := by
    rw [continuous_iff_continuousAt]; rintro ⟨⟨s₀, t₀⟩, x₀⟩
    have hc : Continuous (fun p : (ℝ × ℝ) × E ↦
        Real.exp ((L : ℝ) * |p.1.2 - s₀|) * (|s₀ - p.1.1| * V + dist p.2 x₀)) := by fun_prop
    refine ((hcurv_cont s₀ x₀ _).continuousAt.comp
      (continuous_snd.comp continuous_fst).continuousAt).congr_dist
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ ?_)
        (by simpa using (hc.continuousAt (x := ((s₀, t₀), x₀))).tendsto))
    rw [dist_comm, hΦ_uniq (fun u ↦ hΦ_deriv p.1.1 u p.2) (s := s₀)]
    exact (hΦ_lip s₀ p.1.2 _ x₀).trans <| mul_le_mul_of_nonneg_left
      ((dist_triangle _ p.2 _).trans (add_le_add (hΦ_disp p.1.1 s₀ p.2) le_rfl))
      (Real.exp_pos _).le
  exact ⟨Φ, hΦ_int, hΦ_deriv, @hΦ_uniq, hΦ_disp, hΦ_lip, hΦ_cont⟩

private theorem tendsto_integral_liftPeriodic {d : ℕ} {μ : Measure (Torus d)}
    [IsFiniteMeasure μ] {F : ℕ → (Fin d → ℝ) → ℝ} {L : Torus d → ℝ} {M : ℝ}
    (hper : ∀ n, IsTwoPiPeriodic (F n)) (hcont : ∀ n, Continuous (F n))
    (hbd : ∀ n x, ‖F n x‖ ≤ M)
    (hlim : ∀ θ, Tendsto (fun n ↦ F n fun k ↦ (AddCircle.equivIco (2 * Real.pi) 0 (θ k) : ℝ))
      atTop (𝓝 (L θ))) :
    Tendsto (fun n ↦ ∫ θ, liftPeriodicToTorus (F n) θ ∂μ) atTop (𝓝 (∫ θ, L θ ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun n ↦ ((hper n).measurable_liftPeriodicToTorus (hcont n)).aestronglyMeasurable)
    (integrable_const M)
    (fun n ↦ ae_of_all _ fun θ ↦ by rw [liftPeriodicToTorus_apply]; exact hbd n _)
    (ae_of_all _ fun θ ↦ by simpa only [liftPeriodicToTorus_apply] using hlim θ)

/-- Uniqueness on `[0, T]` of weak solutions to the nonlinear continuity equation on the torus
with globally Lipschitz drift. -/
theorem IsNonlinearContinuitySolution.unique {d : ℕ}
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C T : ℝ}
    (hT : 0 ≤ T) (hb : IsGloballyLipschitzDrift b C)
    {μ₀ : ProbabilityMeasure (Torus d)}
    {μ₁ μ₂ : ℝ → ProbabilityMeasure (Torus d)}
    (h₁ : IsNonlinearContinuitySolution b T μ₀ μ₁)
    (h₂ : IsNonlinearContinuitySolution b T μ₀ μ₂) :
    ∀ t ∈ Icc 0 T, μ₁ t = μ₂ t := by
  let K : ℝ := max C 0; have hK : 0 ≤ K := le_max_right C 0
  have hbK := isGloballyLipschitzDrift_iff.mp (hb.mono (le_max_left C 0))
  let L : ℝ≥0 := ⟨K * (d : ℝ), by positivity⟩
  let V : ℝ := ‖b (0, uniformTorusMeasure d)‖ + 3 * K * (d : ℝ) * Real.pi
  have hV0 : 0 ≤ V := by positivity
  have toL1_lip : LipschitzWith ⟨(d : ℝ), Nat.cast_nonneg d⟩
      (fun x : Fin d → ℝ ↦ toTorus d (WithLp.toLp 1 x)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]; refine (norm_toTorus_le _).trans ?_
      change ‖WithLp.toLp 1 (x - y)‖ ≤ (d : ℝ) * ‖x - y‖; rw [PiLp.norm_eq_of_L1]
      exact (Finset.sum_le_sum fun k _ ↦ norm_le_pi_norm (x - y) k).trans_eq (by simp)
  have h_push : ∀ {ν : ℝ → ProbabilityMeasure (Torus d)},
      IsNonlinearContinuitySolution b T μ₀ ν →
      ∃ Ψ : ℝ → Torus d → Torus d,
        IsMcKeanStrongSolution (μ₀ : Measure (Torus d)) b T id Ψ ν := fun {ν} hν ↦ by
    let cT : ℝ → ℝ := clampIcc 0 T
    let v : ℝ → (Fin d → ℝ) → (Fin d → ℝ) := fun r x ↦
      WithLp.ofLp (b (toTorus d (WithLp.toLp 1 x), ν (cT r)))
    have hv_def : ∀ r ∈ Icc 0 T, ∀ x : Fin d → ℝ,
        v r x = WithLp.ofLp (b (toTorus d (WithLp.toLp 1 x), ν r)) := fun r hr x ↦ by
      simp [v, cT, clampIcc_id hr]
    have hv_cont : Continuous (Function.uncurry v) :=
      (PiLp.continuous_ofLp 1 _).comp <| hb.continuous.comp
        ((toL1_lip.continuous.comp continuous_snd).prodMk
          ((hν.continuousOn_measure.comp_continuous (continuous_clampIcc 0 T)
            (clampIcc_mem hT)).comp continuous_fst))
    have hnorm_v : ∀ r₁ x₁ r₂ x₂, ‖v r₁ x₁ - v r₂ x₂‖ ≤
        K * ((d : ℝ) * dist x₁ x₂ + wassersteinDist 2 (ν (cT r₁)) (ν (cT r₂))) :=
      fun r₁ x₁ r₂ x₂ ↦ by
        have h1 : ‖v r₁ x₁ - v r₂ x₂‖ ≤ ‖b (toTorus d (WithLp.toLp 1 x₁), ν (cT r₁)) -
              b (toTorus d (WithLp.toLp 1 x₂), ν (cT r₂))‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k ↦ by
            simpa [v] using PiLp.norm_apply_le (b (toTorus d (WithLp.toLp 1 x₁), ν (cT r₁)) -
              b (toTorus d (WithLp.toLp 1 x₂), ν (cT r₂))) k
        refine h1.trans <| (hbK _ _ _ _).trans ?_; rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (add_le_add (toL1_lip.dist_le_mul x₁ x₂) le_rfl) hK
    have hv_lip : ∀ r, LipschitzWith L (v r) := fun r ↦
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm]; exact (hnorm_v r x r y).trans_eq (by
          change K * ((d : ℝ) * dist x y + wassersteinDist 2 (ν (cT r)) (ν (cT r))) =
            (K * (d : ℝ)) * dist x y; rw [wassersteinDist_self, add_zero, mul_assoc])
    have hv_uc : UniformContinuous (Function.uncurry v) := by
      have hW_uc := Metric.uniformContinuousOn_iff.mp
        (uniformContinuousOn_wassersteinDist_of_continuousOn
          one_le_two ENNReal.ofNat_ne_top hν.continuousOn_measure)
      rw [Metric.uniformContinuous_iff]; intro ε hε
      obtain ⟨δW, hδW, hW⟩ := hW_uc (ε / (3 * (K + 1))) (by positivity)
      let δ : ℝ := min δW (ε / (3 * ((K + 1) * ((d : ℝ) + 1)))); have hδ : 0 < δ := by positivity
      refine ⟨δ, hδ, fun p q hpq ↦ ?_⟩
      have hW_le : wassersteinDist 2 (ν (cT p.1)) (ν (cT q.1)) ≤ ε / (3 * (K + 1)) := by
        have hc_dist : dist (cT p.1, cT p.1) (cT p.1, cT q.1) < δW := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨(dist_self (cT p.1)).symm ▸ hδW, ((lipschitzWith_clampIcc hT).dist_le_mul
            p.1 q.1).trans_lt (by
              simpa using (le_max_left _ _ |>.trans_lt hpq).trans_le (min_le_left _ _))⟩
        have hw := hW (cT p.1, cT p.1) ⟨clampIcc_mem hT p.1, clampIcc_mem hT p.1⟩
          (cT p.1, cT q.1) ⟨clampIcc_mem hT p.1, clampIcc_mem hT q.1⟩ hc_dist
        rw [wassersteinDist_self, Real.dist_eq, zero_sub, abs_neg,
          abs_of_nonneg (wassersteinDist_nonneg 2 _ _)] at hw; exact hw.le
      have hx_le : K * ((d : ℝ) * dist p.2 q.2) ≤ ε / 3 :=
        calc K * ((d : ℝ) * dist p.2 q.2) = (K * (d : ℝ)) * dist p.2 q.2 := by ring
          _ ≤ (K + 1) * ((d : ℝ) + 1) * (ε / (3 * ((K + 1) * ((d : ℝ) + 1)))) :=
            mul_le_mul (by nlinarith) (((le_max_right _ _).trans_lt hpq).le.trans
              (min_le_right _ _)) dist_nonneg (by positivity)
          _ = ε / 3 := by field_simp
      have hw_le : K * wassersteinDist 2 (ν (cT p.1)) (ν (cT q.1)) ≤ ε / 3 :=
        calc K * wassersteinDist 2 (ν (cT p.1)) (ν (cT q.1)) ≤ (K + 1) * (ε / (3 * (K + 1))) :=
              mul_le_mul (by linarith) hW_le (wassersteinDist_nonneg 2 _ _) (by positivity)
          _ = ε / 3 := by field_simp
      rw [dist_eq_norm]; change ‖v p.1 p.2 - v q.1 q.2‖ < ε
      exact (hnorm_v p.1 p.2 q.1 q.2).trans_lt (by rw [mul_add]; linarith)
    have hv_bound : ∀ r x, ‖v r x‖ ≤ V := fun r x ↦
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k ↦ by
        simpa [v] using PiLp.norm_apply_le (b (toTorus d (WithLp.toLp 1 x), ν (cT r))) k).trans
        (norm_drift_le_of_isGloballyLipschitzDrift (hb.mono (le_max_left C 0)) hK _ _)
    obtain ⟨Φ, hΦ_int, hΦ_deriv, hΦ_uniq, hΦ_disp, hΦ_lip, hΦ_cont⟩ :=
      exists_global_nonautoFlow hv_cont hv_lip hV0 hv_bound
    have hΦ_comp : ∀ r s t x, Φ s t (Φ r s x) = Φ r t x := fun r s t x ↦
      (hΦ_uniq (fun u ↦ hΦ_deriv r u x)).symm
    have hΦ_per : ∀ s t x (k : Fin d), Φ s t (Function.update x k (x k + 2 * Real.pi)) =
        Function.update (Φ s t x) k (Φ s t x k + 2 * Real.pi) := fun s t x k ↦ by
      let ek : Fin d → ℝ := Pi.single k (2 * Real.pi)
      have hupd : ∀ z : Fin d → ℝ, Function.update z k (z k + 2 * Real.pi) = z + ek := fun z ↦ by
        ext j; by_cases hjk : j = k <;> simp [ek, hjk]
      rw [hupd x, hupd (Φ s t x)]
      have hγ : ∀ u, HasDerivAt (fun r ↦ Φ s r x + ek) (v u (Φ s u x + ek)) u := fun u ↦ by
        have hv_eq : v u (Φ s u x + ek) = v u (Φ s u x) := by
          rw [← hupd (Φ s u x)]; simp [v, toTorus_toLp_update_two_pi]
        rw [hv_eq]; exact (hΦ_deriv s u x).add_const ek
      have h0 : Φ s s x + ek = x + ek := by rw [hΦ_int, intervalIntegral.integral_same, add_zero]
      exact (h0 ▸ (hΦ_uniq hγ (s := s) (t := t))).symm
    let Ψ : ℝ → Torus d → Torus d := fun t θ ↦
      toTorus d (WithLp.toLp 1 (Φ 0 t (WithLp.ofLp (liftMinNorm θ))))
    have hΦ_mod : ∀ t, IsTwoPiPeriodic (fun z ↦ toTorus d (WithLp.toLp 1 (Φ 0 t z))) := fun t ↦
      isTwoPiPeriodic_iff.mpr fun z k ↦ by rw [hΦ_per 0 t z k, toTorus_toLp_update_two_pi]
    have hΨ_cont : Continuous (Function.uncurry Ψ) := by
      rw [continuous_iff_continuousAt]; rintro ⟨t₀, θ₀⟩
      have hloc_eq : Function.uncurry Ψ = fun p : ℝ × Torus d ↦
          toTorus d (WithLp.toLp 1 (Φ 0 p.1 (localLift θ₀ p.2))) := funext fun p ↦
        (hΦ_mod p.1).eq_of_coe_addCircle_eq fun k ↦ by
          rw [localLift_coe, ← toTorus_apply, toTorus_liftMinNorm]
      rw [hloc_eq]
      exact ContinuousAt.comp (g := fun x : Fin d → ℝ ↦ toTorus d (WithLp.toLp 1 x))
        (f := fun p : ℝ × Torus d ↦ Φ 0 p.1 (localLift θ₀ p.2))
        (toL1_lip.continuous.continuousAt (x := Φ 0 t₀ (localLift θ₀ θ₀)))
        (ContinuousAt.comp (g := fun p : (ℝ × ℝ) × (Fin d → ℝ) ↦ Φ p.1.1 p.1.2 p.2)
          (f := fun p : ℝ × Torus d ↦ ((0, p.1), localLift θ₀ p.2))
          (hΦ_cont.continuousAt (x := ((0, t₀), localLift θ₀ θ₀)))
          (((continuousAt_const (y := (0 : ℝ))).prodMk continuousAt_fst).prodMk
            (ContinuousAt.comp_of_eq (continuousAt_localLift θ₀) continuousAt_snd rfl)))
    have hΨ_zero : ∀ θ, Ψ 0 θ = θ := fun θ ↦ by
      dsimp [Ψ]; rw [hΦ_int, intervalIntegral.integral_same, add_zero]; exact toTorus_liftMinNorm θ
    have hΨ_toTorus : ∀ t (x : Fin d → ℝ),
        Ψ t (toTorus d (WithLp.toLp 1 x)) = toTorus d (WithLp.toLp 1 (Φ 0 t x)) := fun t x ↦
      (hΦ_mod t).eq_of_coe_addCircle_eq fun k ↦ by simp [toTorus_apply, AddCircle.coe_equivIco]
    have hint_lift : ∀ t ∈ Icc 0 T, ∀ {g : (Fin d → ℝ) → ℝ}, IsTwoPiPeriodic g →
        ∀ {Kg : ℝ≥0}, LipschitzWith Kg g → ∀ {M : ℝ}, (∀ x, ‖g x‖ ≤ M) →
        ∫ θ, liftPeriodicToTorus g θ ∂(ν t : Measure (Torus d)) =
          ∫ θ, liftPeriodicToTorus (fun x ↦ g (Φ 0 t x)) θ ∂(μ₀ : Measure (Torus d)) :=
      fun t ht {g} hg_per {Kg} hg_lip {M} hg_bd ↦ by
        let m : Measure (ℝ × (Fin d → ℝ)) := Measure.addHaar
        let u : ℝ × (Fin d → ℝ) → ℝ := fun q ↦ g (Φ q.1 t q.2)
        have hu_cont : Continuous u := hg_lip.continuous.comp
          (hΦ_cont.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
        let β : ℕ → ContDiffBump (0 : ℝ × (Fin d → ℝ)) :=
          fun n ↦ ContDiffBump.shrinking (by norm_num : (0 : ℝ) < 1 / 4) n
        have hrOut : Tendsto (fun n ↦ (β n).rOut) atTop (𝓝 0) :=
          ContDiffBump.tendsto_rOut_shrinking (by norm_num : (0 : ℝ) < 1 / 4)
        let un : ℕ → ℝ × (Fin d → ℝ) → ℝ := fun n ↦
          (β n).normed m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, m] u
        have hun_cd : ∀ n, ContDiff ℝ 1 (un n) := fun n ↦
          (β n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
            (β n).contDiff_normed hu_cont.locallyIntegrable
        have hun_per : ∀ n r, IsTwoPiPeriodic (fun x ↦ un n (r, x)) := fun n r ↦
          isTwoPiPeriodic_iff.mpr fun x k ↦ by
            simp only [un, convolution_def]
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            have hsub1 : ((r, Function.update x k (x k + 2 * Real.pi)) - z).1 = r - z.1 := rfl
            have hsub2 : ((r, Function.update x k (x k + 2 * Real.pi)) - z).2 =
                Function.update (x - z.2) k ((x - z.2) k + 2 * Real.pi) := by
              ext j; by_cases hjk : j = k <;> simp [hjk]; ring
            dsimp only [u]; rw [hsub1, hsub2, hΦ_per, isTwoPiPeriodic_iff.mp hg_per]; rfl
        have hun_M : ∀ n q, ‖un n q‖ ≤ M := fun n q ↦
          ContDiffBump.norm_normed_convolution_le (β n) (fun _ ↦ hg_bd _) q
        have hun_lim : ∀ q, Tendsto (fun n ↦ un n q) atTop (𝓝 (u q)) := fun q ↦
          ContDiffBump.convolution_tendsto_right_of_continuous hrOut hu_cont q
        let CLip : ℝ := (Kg : ℝ) * Real.exp ((L : ℝ) * (T + 2))
        have hgrad_unif : ∀ {η : ℝ}, 0 < η → ∀ᶠ n in atTop, ∀ r ∈ Ioo 0 T, ∀ x : Fin d → ℝ,
            |fderiv ℝ (un n) (r, x) (1, v r x)| ≤ CLip * η := fun {η} hη ↦ by
          obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuous_iff.mp hv_uc η hη
          let δ₀ : ℝ := min (1 / 2) (ρ / (2 * (V + 2))); have hδ₀ : 0 < δ₀ := by positivity
          filter_upwards [hrOut.eventually (gt_mem_nhds hδ₀)] with n hn r hr x
          refine abs_fderiv_convolution_left_apply_le (β n).hasCompactSupport_normed
            (β n).contDiff_normed (β n).nonneg_normed (β n).integral_normed
            hu_cont.locallyIntegrable ?_
          filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ z hz
          rw [(β n).support_normed_eq, mem_ball_zero_iff] at hz
          have h_half : ρ / (2 * (V + 2)) ≤ ρ / 2 :=
            div_le_div_of_nonneg_left hρ_pos.le (by norm_num) (by linarith [hV0])
          have hz_lt : ‖z‖ < ρ / (2 * (V + 2)) := hz.trans (hn.trans_le (min_le_right _ _))
          have hδ_lt : δ < ρ / (2 * (V + 2)) := hδ.2.trans_le (min_le_right _ _)
          set r' : ℝ := r - z.1; set x' : Fin d → ℝ := x - z.2
          have hstep_err : dist (x' + δ • v r x) (Φ r' (r' + δ) x') ≤ δ * η := by
            have hcont_vΦ : Continuous (fun σ ↦ v σ (Φ r' σ x')) := hv_cont.comp
              (continuous_id.prodMk (continuous_iff_continuousAt.mpr fun σ ↦
                (hΦ_deriv r' σ x').continuousAt))
            have hsub : (x' + δ • v r x) - Φ r' (r' + δ) x' =
                ∫ σ in r'..(r' + δ), (v r x - v σ (Φ r' σ x')) := by
              rw [intervalIntegral.integral_sub intervalIntegrable_const
                  (hcont_vΦ.intervalIntegrable r' (r' + δ)), intervalIntegral.integral_const,
                add_sub_cancel_left, ← add_sub_cancel_left x'
                  (∫ σ in r'..(r' + δ), v σ (Φ r' σ x')), ← hΦ_int]; abel
            rw [dist_eq_norm, hsub]; refine (intervalIntegral.norm_integral_le_of_norm_le_const
              fun σ hσ ↦ ?_).trans_eq (by rw [add_sub_cancel_left, abs_of_pos hδ.1, mul_comm])
            rw [uIoc_of_le (by linarith [hδ.1])] at hσ
            have hsr : |σ - r'| ≤ δ := by
              rw [abs_of_nonneg (sub_nonneg.mpr hσ.1.le)]; linarith [hσ.2]
            have hdist_time : dist r σ < ρ := by
              rw [Real.dist_eq, show r - σ = z.1 - (σ - r') by simp [r']; ring]
              calc |z.1 - (σ - r')| ≤ |z.1| + |σ - r'| := abs_sub _ _
                _ < ρ / 2 + ρ / 2 := add_lt_add
                  ((norm_fst_le z).trans_lt hz_lt |>.trans_le h_half)
                  (hsr.trans_lt (hδ_lt.trans_le h_half))
                _ = ρ := add_halves ρ
            have hdist_space : dist x (Φ r' σ x') < ρ := by
              have h2 : δ * V < ρ / 2 := (mul_le_mul_of_nonneg_right hδ_lt.le hV0).trans_lt <| by
                rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
              calc dist x (Φ r' σ x') ≤ dist x x' + dist x' (Φ r' σ x') := dist_triangle _ _ _
                _ = ‖z.2‖ + dist (Φ r' σ x') x' := by
                  rw [dist_eq_norm, show x - x' = z.2 by simp [x'], dist_comm]
                _ < ρ / 2 + ρ / 2 := add_lt_add
                  ((norm_snd_le z).trans_lt hz_lt |>.trans_le h_half)
                  (((hΦ_disp r' σ x').trans (mul_le_mul_of_nonneg_right hsr hV0)).trans_lt h2)
                _ = ρ := add_halves ρ
            have hprod_dist : dist (r, x) (σ, Φ r' σ x') < ρ := by
              rw [Prod.dist_eq, max_lt_iff]; exact ⟨hdist_time, hdist_space⟩
            rw [← dist_eq_norm]; exact (hρ hprod_dist).le
          have htime : |t - (r' + δ)| ≤ T + 2 := by
            have hz1 : |z.1| < 1 / 2 :=
              (norm_fst_le z).trans_lt (hz.trans (hn.trans_le (min_le_left _ _)))
            have hδ1 : δ < 1 / 2 := hδ.2.trans_le (min_le_left _ _)
            exact abs_le.mpr ⟨by linarith [ht.1, hr.2, (abs_lt.mp hz1).1],
              by linarith [ht.2, hr.1, (abs_lt.mp hz1).2, hδ.1]⟩
          have hpt1 : (r, x) - z + δ • (1, v r x) = (r' + δ, x' + δ • v r x) := by
            ext <;> simp [r', x']
          have hpt2 : (r, x) - z = (r', x') := by ext <;> simp [r', x']
          rw [hpt1, hpt2]
          change |g (Φ (r' + δ) t (x' + δ • v r x)) - g (Φ r' t x')| ≤ δ * (CLip * η)
          rw [← hΦ_comp r' (r' + δ) t x', ← Real.dist_eq]
          exact (hg_lip.dist_le_mul _ _).trans <|
            (mul_le_mul_of_nonneg_left (hΦ_lip (r' + δ) t _ _) Kg.coe_nonneg).trans <|
            (mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left htime L.coe_nonneg)) hstep_err
              dist_nonneg (Real.exp_pos _).le) Kg.coe_nonneg).trans_eq (by simp [CLip]; ring)
        have hlhs_t := tendsto_integral_liftPeriodic (μ := (ν t : Measure (Torus d)))
          (fun n ↦ hun_per n t) (fun n ↦ (hun_cd n).continuous.comp (Continuous.prodMk_right t))
          (fun n _ ↦ hun_M n _) fun θ ↦ by
            have h := hun_lim (t, fun k ↦ (AddCircle.equivIco (2 * Real.pi) 0 (θ k) : ℝ))
            dsimp only [u] at h
            rwa [hΦ_int t t, intervalIntegral.integral_same, add_zero,
              ← liftPeriodicToTorus_apply g] at h
        have hlhs_0 := tendsto_integral_liftPeriodic (μ := (μ₀ : Measure (Torus d)))
          (L := fun θ ↦ liftPeriodicToTorus (fun x ↦ g (Φ 0 t x)) θ)
          (fun n ↦ hun_per n 0) (fun n ↦ (hun_cd n).continuous.comp (Continuous.prodMk_right 0))
          (fun n _ ↦ hun_M n _) fun θ ↦ by
            simpa only [u, liftPeriodicToTorus_apply] using
              hun_lim (0, fun k ↦ (AddCircle.equivIco (2 * Real.pi) 0 (θ k) : ℝ))
        have hrhs : Tendsto (fun n ↦ ∫ r in (0 : ℝ)..t,
            ∫ θ, torusContinuityGen b (un n) ν r θ ∂(ν r : Measure (Torus d))) atTop (𝓝 0) := by
          rw [Metric.tendsto_nhds]; intro ε hε
          have hT0 : 0 ≤ T := ht.1.trans ht.2
          have hCLip : 0 ≤ CLip := by dsimp [CLip]; positivity
          let η : ℝ := ε / (2 * ((CLip + 1) * (T + 1))); have hη : 0 < η := by positivity
          filter_upwards [hgrad_unif hη] with n hn
          rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
          have hnull : ({0, T} : Set ℝ)ᶜ ∈ ae volume := by
            rw [mem_ae_iff, compl_compl]; exact (Set.toFinite {0, T}).measure_zero volume
          have hae : ∀ᵐ r ∂volume, r ∈ uIoc 0 t → ‖∫ θ, torusContinuityGen b (un n) ν r θ
              ∂(ν r : Measure (Torus d))‖ ≤ CLip * η := by
            filter_upwards [hnull] with r hr_not hr_mem
            have hr_cc : r ∈ Icc 0 T := by
              rw [uIoc_of_le ht.1] at hr_mem; exact ⟨hr_mem.1.le, hr_mem.2.trans ht.2⟩
            have hr_oo : r ∈ Ioo 0 T := ⟨lt_of_le_of_ne hr_cc.1 fun h0 ↦ hr_not (by simp [h0.symm]),
              lt_of_le_of_ne hr_cc.2 fun hT' ↦ hr_not (by simp [hT'])⟩
            refine (MeasureTheory.norm_integral_le_of_norm_le_const (ae_of_all _ fun θ ↦ ?_))
              |>.trans_eq (by rw [MeasureTheory.probReal_univ, mul_one])
            have hv_eq : WithLp.ofLp (b (θ, ν r)) =
                v r (fun k ↦ (AddCircle.equivIco (2 * Real.pi) 0 (θ k) : ℝ)) := by
              rw [hv_def r hr_cc, toTorus_toLp_equivIco]
            rw [torusContinuityGen_eq_fderiv_lift b ((hun_cd n).differentiable one_ne_zero) ν r θ,
              liftPeriodicToTorus_apply, hv_eq]; exact hn r hr_oo _
          have hle : ‖∫ r in (0 : ℝ)..t, ∫ θ, torusContinuityGen b (un n) ν r θ
              ∂(ν r : Measure (Torus d))‖ ≤ ε / 2 := by
            refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae hae).trans ?_
            rw [sub_zero, abs_of_nonneg ht.1]
            calc (CLip * η) * t = (CLip * t) * η := by ring
              _ ≤ ((CLip + 1) * (T + 1)) * η :=
                mul_le_mul_of_nonneg_right (by nlinarith [ht.1, ht.2, hCLip]) hη.le
              _ = ε / 2 := by dsimp [η]; field_simp
          exact hle.trans_lt (half_lt_self hε)
        linarith [tendsto_nhds_unique ((hlhs_t.sub hlhs_0).congr fun n ↦
          hν.weak_eq (un n) (hun_cd n) (hun_per n) t ht) hrhs]
    have hν_map : ∀ t ∈ Icc 0 T, (ν t : Measure (Torus d)) = (μ₀ : Measure (Torus d)).map (Ψ t) :=
      fun t ht ↦ by
        have hΨt_meas : Measurable (Ψ t) := (hΨ_cont.comp (Continuous.prodMk_right t)).measurable
        have : IsProbabilityMeasure ((μ₀ : Measure (Torus d)).map (Ψ t)) :=
          (Measure.isProbabilityMeasure_map_iff hΨt_meas.aemeasurable).mpr inferInstance
        refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ ↦ ?_
        let g₀ : (Fin d → ℝ) → ℝ := fun x ↦ ψ (toTorus d (WithLp.toLp 1 x))
        have hg₀_cont : Continuous g₀ := ψ.continuous.comp toL1_lip.continuous
        have hg₀_M : ∀ x, ‖g₀ x‖ ≤ ‖ψ‖ := fun x ↦ ψ.norm_coe_le_norm _
        let mₓ : Measure (Fin d → ℝ) := Measure.addHaar
        let ρ : ℕ → ContDiffBump (0 : Fin d → ℝ) := fun n ↦ ContDiffBump.shrinking one_pos n
        let gn : ℕ → (Fin d → ℝ) → ℝ := fun n ↦
          (ρ n).normed mₓ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mₓ] g₀
        have hgn_cd : ∀ n, ContDiff ℝ 1 (gn n) := fun n ↦
          (ρ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
            (ρ n).contDiff_normed hg₀_cont.locallyIntegrable
        have hgn_per : ∀ n, IsTwoPiPeriodic (gn n) := fun n ↦ isTwoPiPeriodic_iff.mpr fun x k ↦ by
          simp only [gn, convolution_def]
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          have hsub : Function.update x k (x k + 2 * Real.pi) - z =
              Function.update (x - z) k ((x - z) k + 2 * Real.pi) := by
            ext j; by_cases hjk : j = k <;> simp [hjk]; ring
          dsimp only [g₀]; rw [hsub, toTorus_toLp_update_two_pi]
        have hgn_M : ∀ n x, ‖gn n x‖ ≤ ‖ψ‖ := fun n x ↦
          ContDiffBump.norm_normed_convolution_le (ρ n) hg₀_M x
        have hgn_lim : ∀ x, Tendsto (fun n ↦ gn n x) atTop (𝓝 (g₀ x)) := fun x ↦
          ContDiffBump.convolution_tendsto_right_of_continuous
            (ContDiffBump.tendsto_rOut_shrinking one_pos) hg₀_cont x
        have hlim1 := tendsto_integral_liftPeriodic (μ := (ν t : Measure (Torus d))) hgn_per
          (fun n ↦ (hgn_cd n).continuous) hgn_M fun θ ↦ by
            have h := hgn_lim fun k ↦ (AddCircle.equivIco (2 * Real.pi) 0 (θ k) : ℝ)
            simpa only [g₀, toTorus_toLp_equivIco] using h
        have hlim2 := tendsto_integral_liftPeriodic (μ := (μ₀ : Measure (Torus d)))
          (F := fun n x ↦ gn n (Φ 0 t x)) (L := fun θ ↦ ψ (Ψ t θ))
          (fun n ↦ isTwoPiPeriodic_iff.mpr fun x k ↦ by
            rw [hΦ_per 0 t x k]; exact isTwoPiPeriodic_iff.mp (hgn_per n) _ k)
          (fun n ↦ (hgn_cd n).continuous.comp (hΦ_cont.comp ((continuous_const.prodMk
            continuous_const).prodMk continuous_id)))
          (fun n _ ↦ hgn_M n _) fun θ ↦ by
            have h := hgn_lim
              (Φ 0 t fun k ↦ (AddCircle.equivIco (2 * Real.pi) 0 (θ k) : ℝ))
            dsimp only [g₀] at h; rwa [← hΨ_toTorus, toTorus_toLp_equivIco] at h
        rw [integral_map hΨt_meas.aemeasurable ψ.continuous.aestronglyMeasurable]
        exact tendsto_nhds_unique (hlim1.congr fun n ↦ hint_lift t ht (hgn_per n)
          ((ρ n).hasCompactSupport_normed.lipschitzWith_convolution_left
            (ρ n).contDiff_normed hg₀_cont.locallyIntegrable hg₀_M) (hgn_M n)) hlim2
    have hΨ_int : ∀ t ∈ Icc 0 T, ∀ θ,
        Ψ t θ = θ + toTorus d (∫ s in (0 : ℝ)..t, b (Ψ s θ, ν s)) := fun t ht θ ↦ by
      let x₀ : Fin d → ℝ := WithLp.ofLp (liftMinNorm θ)
      have hc_v : Continuous (fun s ↦ v s (Φ 0 s x₀)) := hv_cont.comp (continuous_id.prodMk
        (hΦ_cont.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)))
      have hcomm : WithLp.toLp 1 (∫ s in (0 : ℝ)..t, v s (Φ 0 s x₀)) =
          ∫ s in (0 : ℝ)..t, WithLp.toLp 1 (v s (Φ 0 s x₀)) :=
        ((PiLp.continuousLinearEquiv 1 ℝ
          (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.intervalIntegral_comp_comm
          (hc_v.intervalIntegrable 0 t)).symm
      have h_int_eq : ∫ s in (0 : ℝ)..t, b (Ψ s θ, ν s) =
          WithLp.toLp 1 (∫ s in (0 : ℝ)..t, v s (Φ 0 s x₀)) := by
        rw [hcomm]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le ht.1] at hs
        rw [hv_def s ⟨hs.1, hs.2.trans ht.2⟩, ← hΨ_toTorus s x₀]; dsimp only [x₀]
        rw [toTorus_liftMinNorm]
      dsimp only [Ψ]; rw [hΦ_int 0 t x₀, WithLp.toLp_add, map_add, toTorus_liftMinNorm, h_int_eq]
    exact ⟨Ψ, isMcKeanStrongSolution_of_flow (μ₀ : Measure (Torus d)) hT hb hΨ_cont hΨ_zero
      hν_map hΨ_int measurable_id ⟨measurable_id.aemeasurable, Measure.map_id⟩⟩
  obtain ⟨Ψ₁, hsol₁⟩ := h_push h₁; obtain ⟨Ψ₂, hsol₂⟩ := h_push h₂
  exact fun t ht ↦ (hsol₁.unique hT hb hsol₂ t ht).2

/-- Existence and uniqueness on `[0, T]` of weak solutions to the nonlinear continuity equation on
the torus with globally Lipschitz drift. -/
theorem exists_unique_isNonlinearContinuitySolution {d : ℕ}
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C T : ℝ}
    (hC : 0 < C) (hb : IsGloballyLipschitzDrift b C) (hT : 0 < T)
    (μ₀ : ProbabilityMeasure (Torus d)) :
    ∃ μ : ℝ → ProbabilityMeasure (Torus d), IsNonlinearContinuitySolution b T μ₀ μ ∧
      ∀ μ', IsNonlinearContinuitySolution b T μ₀ μ' → ∀ t ∈ Icc 0 T, μ' t = μ t := by
  obtain ⟨_, μ, _, _, hμ, _⟩ := exists_mcKeanFlow.{0} hC hb hT μ₀
  exact ⟨μ, hμ, fun μ' hμ' ↦ hμ'.unique hT.le hb hμ⟩

/-! ### Interacting `N`-particle system well-posedness -/

private theorem wassersteinDist_empiricalTorusMeasure_le_pi_norm {d N : ℕ} [NeZero N]
    (Θ Ξ : Fin N → Torus d) :
    wassersteinDist 2 (empiricalTorusMeasure Θ) (empiricalTorusMeasure Ξ) ≤ ‖Θ - Ξ‖ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum_le : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖Θ i - Ξ i‖ ^ 2 ≤ ‖Θ - Ξ‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (Θ - Ξ) i) 2) (by positivity)).trans_eq
      (by simp [Finset.sum_const, Fintype.card_fin, hN_ne])
  exact (Real.le_sqrt_of_sq_le ((wassersteinDist_sq_empiricalTorusMeasure_le Θ Ξ).trans
    hsum_le)).trans_eq (Real.sqrt_sq (norm_nonneg _))

/-- Pathwise uniqueness on `[0, T]` for strong solutions to the interacting `N`-particle system
with globally Lipschitz drift. -/
theorem IsParticleSystemStrongSolution.unique {d N : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω]
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C T : ℝ}
    (hT : 0 ≤ T) (hb : IsGloballyLipschitzDrift b C)
    {Θ₀ : Ω → Fin N → Torus d} {Θ₁ Θ₂ : ℝ → Ω → Fin N → Torus d}
    (h₁ : IsParticleSystemStrongSolution b T Θ₀ Θ₁)
    (h₂ : IsParticleSystemStrongSolution b T Θ₀ Θ₂) :
    ∀ t ∈ Icc 0 T, Θ₁ t = Θ₂ t := by
  let K : ℝ := max C 0; have hK : 0 ≤ K := le_max_right C 0
  have hbK := isGloballyLipschitzDrift_iff.mp (hb.mono (le_max_left C 0))
  have hind : ∀ (ω : Ω) (k : ℕ), ∀ t ∈ Icc 0 T, ‖Θ₁ t ω - Θ₂ t ω‖ ≤ picardBound d K k t :=
    fun ω k ↦ by
      induction k with
      | zero =>
        intro t _; simp only [picardBound, pow_zero, mul_one, Nat.factorial_zero,
          Nat.cast_one, div_one]
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
        change ‖Θ₁ t ω i - Θ₂ t ω i‖ ≤ _; rw [← dist_eq_norm]; exact dist_torus_le _ _
      | succ k ih =>
        intro t ht
        refine (pi_norm_le_iff_of_nonneg (picardBound_nonneg hK ht.1 (k + 1))).mpr fun i ↦ ?_
        change ‖Θ₁ t ω i - Θ₂ t ω i‖ ≤ _
        have hi : ∀ Θ : ℝ → Ω → Fin N → Torus d, IsParticleSystemStrongSolution b T Θ₀ Θ →
            IntervalIntegrable (fun s ↦ b (Θ s ω i, empiricalTorusMeasure (Θ s ω))) volume 0 t :=
          fun Θ h ↦ ((hb.continuous.comp_continuousOn ((h.continuousOn_traj ω i).prodMk
            ((continuous_empiricalTorusMeasure d N).comp_continuousOn
              (continuousOn_pi.mpr fun j ↦ h.continuousOn_traj ω j)))).mono
            (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
        have hsub : Θ₁ t ω i - Θ₂ t ω i = toTorus d (∫ s in (0 : ℝ)..t,
            (b (Θ₁ s ω i, empiricalTorusMeasure (Θ₁ s ω)) -
              b (Θ₂ s ω i, empiricalTorusMeasure (Θ₂ s ω)))) := by
          rw [h₁.integral_eq hT hb ω i ht, h₂.integral_eq hT hb ω i ht, add_sub_add_left_eq_sub,
            ← map_sub, intervalIntegral.integral_sub (hi Θ₁ h₁) (hi Θ₂ h₂)]
        rw [hsub]; refine norm_toTorus_integral_picard ht.1 _ fun s hs ↦ ?_
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        exact (hbK _ _ _ _).trans <| (mul_le_mul_of_nonneg_left
          (add_le_add ((norm_le_pi_norm (Θ₁ s ω - Θ₂ s ω) i).trans (ih s hsT))
            ((wassersteinDist_empiricalTorusMeasure_le_pi_norm _ _).trans (ih s hsT))) hK).trans_eq
          (by ring)
  intro t ht; ext ω i
  rw [sub_eq_zero.mp <| norm_eq_zero.mp <|
    eq_zero_of_le_picardBound (norm_nonneg _) fun k ↦ hind ω k t ht]

/-- Existence of a deterministic, jointly continuous, permutation-equivariant `N`-particle flow
map on the torus that pushes forward any measurable initial configuration to a strong solution on
`[0, T]`. -/
theorem exists_particleSystemFlow {d N : ℕ} [NeZero N]
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C T : ℝ}
    (_hC : 0 < C) (hb : IsGloballyLipschitzDrift b C) (hT : 0 < T) :
    ∃ Φ : ℝ → (Fin N → Torus d) → (Fin N → Torus d),
      Continuous (Function.uncurry Φ) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ (σ : Equiv.Perm (Fin N)) (t : ℝ) (x : Fin N → Torus d), Φ t (x ∘ σ) = Φ t x ∘ σ) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {Θ₀ : Ω → Fin N → Torus d},
        Measurable Θ₀ → IsParticleSystemStrongSolution b T Θ₀ (fun t ω ↦ Φ t (Θ₀ ω))) := by
  let K : ℝ := max C 0; have hK : 0 ≤ K := le_max_right C 0
  have hbK := isGloballyLipschitzDrift_iff.mp (hb.mono (le_max_left C 0))
  let V : (Fin N → TangentL1 d) → (Fin N → TangentL1 d) :=
    fun X i ↦ b (toTorus d (X i), empiricalTorusMeasure (fun j ↦ toTorus d (X j)))
  let LV : ℝ≥0 := ⟨2 * K, by positivity⟩
  have hV_lip : LipschitzWith LV V := LipschitzWith.of_dist_le_mul fun X Y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    change ‖V X i - V Y i‖ ≤ 2 * K * ‖X - Y‖
    have hproj : ‖(fun j ↦ toTorus d (X j)) - (fun j ↦ toTorus d (Y j))‖ ≤ ‖X - Y‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
        change ‖toTorus d (X j) - toTorus d (Y j)‖ ≤ ‖X - Y‖
        rw [← map_sub]; exact (norm_toTorus_le _).trans (norm_le_pi_norm (X - Y) j)
    have hXi : ‖toTorus d (X i) - toTorus d (Y i)‖ ≤ ‖X - Y‖ := by
      rw [← map_sub]; exact (norm_toTorus_le _).trans (norm_le_pi_norm (X - Y) i)
    exact (hbK _ _ _ _).trans <| (mul_le_mul_of_nonneg_left
      (add_le_add hXi ((wassersteinDist_empiricalTorusMeasure_le_pi_norm _ _).trans hproj))
      hK).trans_eq (by ring)
  have hshift_eq : ∀ (X Y : Fin N → TangentL1 d), (∀ j, toTorus d (X j) = toTorus d (Y j)) →
      ∀ t, ODE.globalSolution V hV_lip Y t = ODE.globalSolution V hV_lip X t + (Y - X) := by
    intro X Y hXY
    let γ : ℝ → Fin N → TangentL1 d := fun t ↦ ODE.globalSolution V hV_lip X t + (Y - X)
    have hγ_deriv : ∀ t, HasDerivAt γ (V (γ t)) t := fun t ↦ by
      have hV_eq : V (γ t) = V (ODE.globalSolution V hV_lip X t) := by
        ext i; dsimp [V, γ]
        have hproj : (fun j ↦ toTorus d (ODE.globalSolution V hV_lip X t j + (Y j - X j))) =
            fun j ↦ toTorus d (ODE.globalSolution V hV_lip X t j) := funext fun j ↦ by
          rw [map_add, map_sub, ← hXY j, sub_self, add_zero]
        rw [congr_fun hproj i, hproj]
      rw [hV_eq]; exact (ODE.hasDerivAt_globalSolution V hV_lip X t).add_const (Y - X)
    have heq := ODE.eq_globalSolution V hV_lip hγ_deriv
    have hγ0 : γ 0 = Y := by dsimp [γ]; rw [ODE.globalSolution_zero, add_sub_cancel]
    rw [hγ0] at heq; exact fun t ↦ (congr_fun heq t).symm
  let Φ : ℝ → (Fin N → Torus d) → (Fin N → Torus d) :=
    fun t x i ↦ toTorus d (ODE.globalSolution V hV_lip (fun j ↦ liftMinNorm (x j)) t i)
  have hΦ_lift : ∀ (X : Fin N → TangentL1 d) (t : ℝ) (i : Fin N),
      Φ t (fun j ↦ toTorus d (X j)) i = toTorus d (ODE.globalSolution V hV_lip X t i) :=
    fun X t i ↦ by
      dsimp [Φ]; rw [hshift_eq X (fun j ↦ liftMinNorm (toTorus d (X j)))
        (fun j ↦ (toTorus_liftMinNorm _).symm) t]; simp [map_add, map_sub]
  have hΦ_cont : Continuous (Function.uncurry Φ) := by
    rw [continuous_iff_continuousAt]; intro p₀
    let locLift : (Fin N → Torus d) → (Fin N → TangentL1 d) :=
      fun x j ↦ WithLp.toLp 1 (localLift (p₀.2 j) (x j))
    have hloc_proj : ∀ x, (fun j ↦ toTorus d (locLift x j)) = x := fun x ↦ by
      ext j k; simp [locLift, toTorus_apply, localLift_coe]
    rw [show Function.uncurry Φ = fun p : ℝ × (Fin N → Torus d) ↦
        fun i ↦ toTorus d (ODE.globalSolution V hV_lip (locLift p.2) p.1 i) from
      funext fun p ↦ funext fun i ↦ by
        change Φ p.1 p.2 i = _; conv_lhs => rw [← hloc_proj p.2]; exact hΦ_lift _ _ _]
    have hloc_cont : ContinuousAt locLift p₀.2 := continuousAt_pi.mpr fun j ↦
      (PiLp.continuous_toLp 1 _).continuousAt.comp
        ((continuousAt_localLift (p₀.2 j)).comp_of_eq (continuous_apply j).continuousAt rfl)
    exact continuousAt_pi.mpr fun i ↦ (continuous_toTorus d).continuousAt.comp
      ((continuous_apply i).continuousAt.comp
        ((ODE.continuous_globalSolution V hV_lip).continuousAt.comp
          (continuousAt_fst.prodMk (hloc_cont.comp continuousAt_snd))))
  have hΦ_zero : ∀ x, Φ 0 x = x := fun x ↦ funext fun i ↦ by
    dsimp [Φ]; rw [ODE.globalSolution_zero, toTorus_liftMinNorm]
  have hΦ_perm : ∀ (σ : Equiv.Perm (Fin N)) (t : ℝ) (x : Fin N → Torus d),
      Φ t (x ∘ σ) = Φ t x ∘ σ := fun σ t x ↦ by
    let X : Fin N → TangentL1 d := fun j ↦ liftMinNorm (x j)
    let γ : ℝ → Fin N → TangentL1 d := fun u ↦ ODE.globalSolution V hV_lip X u ∘ σ
    have hemp_perm : ∀ y : Fin N → Torus d,
        empiricalTorusMeasure (y ∘ σ) = empiricalTorusMeasure y := fun y ↦
      ProbabilityMeasure.toMeasure_injective <| by
        rw [empiricalTorusMeasure_toMeasure, empiricalTorusMeasure_toMeasure]
        exact Equiv.sum_comp σ fun j ↦ ((N : ℝ≥0∞)⁻¹) • Measure.dirac (y j)
    have hγ_deriv : ∀ u, HasDerivAt γ (V (γ u)) u := fun u ↦ by
      have hV_perm : V (γ u) = V (ODE.globalSolution V hV_lip X u) ∘ σ := by
        ext i; dsimp [V, γ]
        rw [show (fun j ↦ toTorus d (ODE.globalSolution V hV_lip X u (σ j))) =
          (fun j ↦ toTorus d (ODE.globalSolution V hV_lip X u j)) ∘ σ from rfl, hemp_perm]
      rw [hV_perm, hasDerivAt_pi]
      exact fun i ↦ (hasDerivAt_pi.mp (ODE.hasDerivAt_globalSolution V hV_lip X u)) (σ i)
    have heq := ODE.eq_globalSolution V hV_lip hγ_deriv
    have hγ0 : γ 0 = fun j ↦ liftMinNorm (x (σ j)) := by
      dsimp [γ, X]; rw [ODE.globalSolution_zero]; rfl
    rw [hγ0] at heq; exact funext fun i ↦ by dsimp [Φ]; rw [← congr_fun heq t]; rfl
  refine ⟨Φ, hΦ_cont, hΦ_zero, hΦ_perm, fun {Ω} _ {Θ₀} hΘ₀ ↦ ?_⟩
  rw [isParticleSystemStrongSolution_iff_integral_eq hT.le hb]
  refine ⟨funext fun ω ↦ hΦ_zero (Θ₀ ω),
    fun t _ ↦ (hΦ_cont.comp (Continuous.prodMk_right t)).measurable.comp hΘ₀,
    fun ω i ↦ ((continuous_apply i).comp
      (hΦ_cont.comp (continuous_id.prodMk continuous_const))).continuousOn,
    fun ω i t _ ↦ ?_⟩
  let X₀ : Fin N → TangentL1 d := fun j ↦ liftMinNorm (Θ₀ ω j)
  have hc : Continuous (fun s ↦ V (ODE.globalSolution V hV_lip X₀ s)) :=
    hV_lip.continuous.comp (ODE.continuous_globalSolution_apply V hV_lip X₀)
  have hcomm : (∫ s in (0 : ℝ)..t, V (ODE.globalSolution V hV_lip X₀ s) ∂volume) i =
      ∫ s in (0 : ℝ)..t, V (ODE.globalSolution V hV_lip X₀ s) i ∂volume :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ TangentL1 d)
      i).intervalIntegral_comp_comm (hc.intervalIntegrable 0 t)).symm
  change toTorus d (ODE.globalSolution V hV_lip X₀ t i) = _
  rw [congr_fun (ODE.globalSolution_eq_integral V hV_lip X₀ t) i, Pi.add_apply, map_add,
    toTorus_liftMinNorm, hcomm]

/-- Existence and pathwise uniqueness on `[0, T]` of strong solutions to the interacting
`N`-particle system on the torus with globally Lipschitz drift. -/
theorem exists_unique_isParticleSystemStrongSolution {d N : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω]
    {b : Torus d × ProbabilityMeasure (Torus d) → TangentL1 d} {C T : ℝ}
    (hC : 0 < C) (hb : IsGloballyLipschitzDrift b C) (hT : 0 < T)
    {Θ₀ : Ω → Fin N → Torus d} (hΘ₀ : Measurable Θ₀) :
    ∃ Θ : ℝ → Ω → Fin N → Torus d, IsParticleSystemStrongSolution b T Θ₀ Θ ∧
      ∀ Θ', IsParticleSystemStrongSolution b T Θ₀ Θ' → ∀ t ∈ Icc 0 T, Θ' t = Θ t := by
  obtain ⟨Φ, _, _, _, hΦ_sol⟩ := exists_particleSystemFlow hC hb hT (N := N)
  exact ⟨fun t ω ↦ Φ t (Θ₀ ω), hΦ_sol hΘ₀, fun Θ' hΘ' ↦ hΘ'.unique hT.le hb (hΦ_sol hΘ₀)⟩

end Papers.arxiv_2501_14660
