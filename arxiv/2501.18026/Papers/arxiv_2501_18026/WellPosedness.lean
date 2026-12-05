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

public import Papers.arxiv_2501_18026.FlowSemigroup
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Well-Posedness of Mild Solutions

Formalizes Section 2.3 of Hille, Lyons, and Muntean (`arXiv:2501.18026v1`): uniqueness and
sharp Grönwall continuous dependence of mild solutions (Lemma 2.5), restriction and concatenation
of mild solutions, completeness of the Picard space
$C_{\nu,\delta}(I_\tau, \mathcal{M}(\Omega)_{\mathrm{FM}})$, the Picard operator
$\Psi_{t_0,\tau}$ with its total-variation and self-mapping bounds (Lemma 2.6), local Banach
fixed-point existence with uniform convergence of Picard iterates (Remark 2.9), and maximal mild
solutions with the blow-up alternative and sharp continuous dependence
(Proposition 2.7 / 2.5), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_18026

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ## Section 1: Grönwall Estimate, Uniqueness, Restriction, and Gluing (Lemma 2.5) -/

private theorem integral_gronwall_Icc {a b A K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_le : ∀ t ∈ Set.Icc a b, u t ≤ A + K * ∫ s in a..t, u s) :
    ∀ t ∈ Set.Icc a b, u t ≤ A * Real.exp (K * (t - a)) := by
  let clamp : ℝ → ℝ := fun s ↦ max a (min s b)
  have hclamp_mem : ∀ s, clamp s ∈ Set.Icc a b := fun s ↦
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hclamp_eq : ∀ s ∈ Set.Icc a b, clamp s = s := fun s hs ↦ by
    simp only [clamp, min_eq_left hs.2, max_eq_right hs.1]
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  let u' : ℝ → ℝ := u ∘ clamp
  have hu'_cont : Continuous u' := hu_cont.comp_continuous hclamp_cont hclamp_mem
  have hint_eq : ∀ t ∈ Set.Icc a b, ∫ s in a..t, u' s = ∫ s in a..t, u s := fun t ht ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs
      exact congrArg u (hclamp_eq s ⟨hs.1, hs.2.trans ht.2⟩)
  let G : ℝ → ℝ := fun t ↦ ∫ s in a..t, u' s
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (u' t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hu'_cont.intervalIntegrable a t)
      (hu'_cont.stronglyMeasurableAtFilter _ _) hu'_cont.continuousAt
  let H : ℝ → ℝ := fun t ↦ Real.exp (-K * (t - a)) * (A + K * G t)
  have hH_deriv : ∀ t : ℝ, HasDerivAt H
      (Real.exp (-K * (t - a)) * (K * (u' t - (A + K * G t)))) t := fun t ↦ by
    have h1 : HasDerivAt (fun x ↦ Real.exp (-K * (x - a)))
        (Real.exp (-K * (t - a)) * (-K)) t := by
      simpa using (((hasDerivAt_id t).sub_const a).const_mul (-K)).exp
    have h2 : HasDerivAt (fun x ↦ A + K * G x) (K * u' t) t := by
      simpa using ((hG_deriv t).const_mul K).const_add A
    exact (h1.mul h2).congr_deriv (by ring)
  have hH_anti : AntitoneOn H (Set.Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (continuous_iff_continuousAt.mpr fun t ↦ (hH_deriv t).continuousAt).continuousOn
      (fun t _ ↦ (hH_deriv t).hasDerivWithinAt) fun t ht ↦ by
        have ht' : t ∈ Set.Icc a b := interior_subset ht
        have hdiff : u' t - (A + K * G t) ≤ 0 := by
          have hu'_eq : u' t = u t := congrArg u (hclamp_eq t ht')
          dsimp only [G]
          rw [hu'_eq, hint_eq t ht']
          linarith [hu_le t ht']
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (mul_nonpos_of_nonneg_of_nonpos hK hdiff)
  intro t ht
  have hH_le : H t ≤ H a := hH_anti (Set.left_mem_Icc.mpr hab) ht ht.1
  have hHa : H a = A := by simp [H, G]
  rw [hHa] at hH_le
  have hAG : A + K * ∫ s in a..t, u s ≤ A * Real.exp (K * (t - a)) := by
    have hmul := mul_le_mul_of_nonneg_left hH_le (Real.exp_pos (K * (t - a))).le
    have hexp : Real.exp (K * (t - a)) * Real.exp (-K * (t - a)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    dsimp only [H] at hmul
    rw [← mul_assoc, hexp, one_mul] at hmul
    rw [← hint_eq t ht]
    simpa [G, mul_comm] using hmul
  exact (hu_le t ht).trans hAG

private theorem velocityFlowLipBound_eq_exp_sub {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (t₀ : ℝ) {s t : ℝ} (hst : s ≤ t) :
    velocityFlowLipBound v s t =
      Real.exp ((∫ τ in t₀..t, velocityLipConst v τ.toNNReal) -
        (∫ τ in t₀..s, velocityLipConst v τ.toNNReal)) := by
  have hcont : Continuous fun τ : ℝ ↦ velocityLipConst v τ.toNNReal :=
    (continuous_velocityLipConst v hv).comp continuous_real_toNNReal
  rw [← velocityFlowLipBoundAny_of_le v hst, velocityFlowLipBoundAny_def]
  dsimp only
  rw [min_eq_left hst, max_eq_right hst,
    intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable t₀ t)
      (hcont.intervalIntegrable t₀ s)]

private theorem velocityFlowLipBound_mono {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {a s t b : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    velocityFlowLipBound v s t ≤ velocityFlowLipBound v a b := by
  have hcont : Continuous fun τ : ℝ ↦ velocityLipConst v τ.toNNReal :=
    (continuous_velocityLipConst v hv).comp continuous_real_toNNReal
  rw [← velocityFlowLipBoundAny_of_le v hst,
    ← velocityFlowLipBoundAny_of_le v (has.trans (hst.trans htb)),
    velocityFlowLipBoundAny_def]
  dsimp only
  rw [min_eq_left hst, max_eq_right hst,
    min_eq_left (has.trans (hst.trans htb)), max_eq_right (has.trans (hst.trans htb)),
    Real.exp_le_exp]
  exact intervalIntegral.integral_mono_interval has hst htb
    (Eventually.of_forall fun τ ↦ velocityLipConst_nonneg v hv τ.toNNReal)
    (hcont.intervalIntegrable a b)

private theorem continuous_flowMarkov_comp {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {α : Type*} [TopologicalSpace α] {s t : α → ℝ}
    {σ : α → FortetMourierMeasure (DomainType d k)}
    (hs : Continuous s) (ht : Continuous t) (hσ : Continuous σ) :
    Continuous (fun z ↦ flowMarkov v hv (s z) (t z) (σ z)) :=
  continuousOn_univ.mp
    (continuousOn_flowMarkov_comp hv hs.continuousOn ht.continuousOn hσ.continuousOn)

private theorem continuousOn_reaction_comp {d : ℕ} {k : DomainKind}
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf1 : SatisfiesA1 f) {a b : ℝ} {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ_cont : ContinuousOn μ (Set.Icc a b)) :
    ContinuousOn (fun s ↦ f s.toNNReal (μ s)) (Set.Icc a b) :=
  hf1.comp_continuousOn (continuous_real_toNNReal.continuousOn.prodMk hμ_cont)

private theorem continuousOn_flowMarkov_reaction {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf1 : SatisfiesA1 f) {a b : ℝ} (t : ℝ) {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ_cont : ContinuousOn μ (Set.Icc a b)) :
    ContinuousOn (fun s ↦ flowMarkov v hv s t (f s.toNNReal (μ s))) (Set.Icc a b) :=
  continuousOn_flowMarkov_comp hv continuousOn_id continuousOn_const
    (continuousOn_reaction_comp hf1 hμ_cont)

private theorem aestronglyMeasurable_flowMarkov_reaction {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf1 : SatisfiesA1 f) {a t : ℝ} {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ_cont : ContinuousOn μ (Set.Icc a t)) :
    AEStronglyMeasurable
      (fun s ↦ FortetMourierMeasure.toCompletionₗᵢ (flowMarkov v hv s t (f s.toNNReal (μ s))))
      (volume.restrict (Set.Ioc a t)) :=
  aestronglyMeasurable_toCompletion_of_continuousOn_Icc
    (continuousOn_flowMarkov_reaction hv hf1 t hμ_cont)

private theorem integrable_tvNorm_flowMarkov_reaction {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf1 : SatisfiesA1 f) (hf3 : SatisfiesA3 f) {a t R : ℝ}
    {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ_cont : ContinuousOn μ (Set.Icc a t))
    (hμ_bdd : ∀ s ∈ Set.Icc a t, (μ s).tvNorm ≤ R) :
    Integrable (fun s ↦ (flowMarkov v hv s t (f s.toNNReal (μ s))).tvNorm)
      (volume.restrict (Set.Ioc a t)) :=
  integrable_tvNorm_of_continuousOn_Icc_bdd (continuousOn_flowMarkov_reaction hv hf1 t hμ_cont)
    fun s hs ↦ by
      rw [tvNorm_flowMarkov_eq]
      exact tvNorm_le_reactionTVBound hf3 (hμ_bdd s (Set.Ioc_subset_Icc_self hs))

/-- **Lemma 2.5 / Proposition 2.7(ii) (Sharp Grönwall continuous dependence)**: for any interval
`[t₀, T]` and uniform trajectory total-variation bound `R`, there exists `ω ≥ 0` (depending only
on `v`, `f`, `t₀`, `T`, and `R`) such that any two mild solutions `μ₁, μ₂` on `[t₀, T]` with TV
norms bounded by `R` satisfy `‖μ₁ t - μ₂ t‖ ≤ exp (ω * (t - t₀)) * ‖ν₁ - ν₂‖` on `[t₀, T]`. -/
theorem mildSolution_fmNorm_sub_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) {t₀ T R : ℝ} (ht₀T : t₀ ≤ T) :
    ∃ ω : ℝ, 0 ≤ ω ∧
      ∀ {ν₁ ν₂ : FortetMourierMeasure (DomainType d k)}
        {μ₁ μ₂ : ℝ → FortetMourierMeasure (DomainType d k)},
        IsMildSolutionOn v hv f t₀ T ν₁ μ₁ →
        IsMildSolutionOn v hv f t₀ T ν₂ μ₂ →
        (∀ t ∈ Set.Icc t₀ T, (μ₁ t).tvNorm ≤ R ∧ (μ₂ t).tvNorm ≤ R) →
        ∀ t ∈ Set.Icc t₀ T, ‖μ₁ t - μ₂ t‖ ≤ Real.exp (ω * (t - t₀)) * ‖ν₁ - ν₂‖ := by
  have hcont_L : Continuous fun τ : ℝ ↦ velocityLipConst v τ.toNNReal :=
    (continuous_velocityLipConst v hv).comp continuous_real_toNNReal
  have hbdd_L : BddAbove ((fun τ : ℝ ↦ velocityLipConst v τ.toNNReal) '' Set.Icc t₀ T) :=
    (isCompact_Icc.image hcont_L).bddAbove
  let V_L : ℝ := max (sSup ((fun τ : ℝ ↦ velocityLipConst v τ.toNNReal) '' Set.Icc t₀ T)) 0
  have hV_L_nn : 0 ≤ V_L := le_max_right _ _
  have hV_L_ge : ∀ τ ∈ Set.Icc t₀ T, velocityLipConst v τ.toNNReal ≤ V_L := fun τ hτ ↦
    (le_csSup hbdd_L ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
  obtain ⟨L_f, hLf_pos, hLf⟩ := hf.2.1 T.toNNReal (max R 1)
    (lt_of_lt_of_le zero_lt_one (le_max_right R 1))
  refine ⟨V_L + L_f, by positivity, fun {ν₁ ν₂ μ₁ μ₂} h₁ h₂ hR ↦ ?_⟩
  let I : ℝ → ℝ := fun r ↦ ∫ τ in t₀..r, velocityLipConst v τ.toNNReal
  have hI_cont : Continuous I :=
    intervalIntegral.continuous_primitive (fun a b ↦ hcont_L.intervalIntegrable a b) t₀
  let w : ℝ → ℝ := fun t ↦ Real.exp (-I t) * ‖μ₁ t - μ₂ t‖
  have hw_cont : ContinuousOn w (Set.Icc t₀ T) :=
    (Real.continuous_exp.comp hI_cont.neg).continuousOn.mul (h₁.1.sub h₂.1).norm
  have hw_le : ∀ t ∈ Set.Icc t₀ T, w t ≤ ‖ν₁ - ν₂‖ + L_f * ∫ s in t₀..t, w s := fun t ht ↦ by
    have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc_right ht.2
    have hdiff_eq : μ₁ t - μ₂ t = flowMarkov v hv t₀ t (ν₁ - ν₂) +
        (measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
            (fun s ↦ flowMarkov v hv s t (f s.toNNReal (μ₁ s))) -
          measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
            (fun s ↦ flowMarkov v hv s t (f s.toNNReal (μ₂ s)))) := by
      rw [h₁.2.2.2 t ht, h₂.2.2.2 t ht, map_sub]; abel
    have hterm1 : ‖flowMarkov v hv t₀ t (ν₁ - ν₂)‖ ≤ Real.exp (I t) * ‖ν₁ - ν₂‖ := by
      have h := norm_flowMarkov_le v hv ht.1 (ν₁ - ν₂)
      rwa [velocityFlowLipBound_eq_exp_sub hv t₀ ht.1, intervalIntegral.integral_same,
        sub_zero] at h
    have hterm2 : ‖measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
            (fun s ↦ flowMarkov v hv s t (f s.toNNReal (μ₁ s))) -
          measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
            (fun s ↦ flowMarkov v hv s t (f s.toNNReal (μ₂ s)))‖ ≤
        Real.exp (I t) * (L_f * ∫ s in t₀..t, w s) := by
      have h1 := norm_measureBochnerIntegral_sub_le (volume.restrict (Set.Ioc t₀ t))
        (aestronglyMeasurable_flowMarkov_reaction hv hf.1 (h₁.1.mono hsub))
        (integrable_tvNorm_flowMarkov_reaction hv hf.1 hf.2.2 (h₁.1.mono hsub)
          fun s hs ↦ (hR s (hsub hs)).1)
        (aestronglyMeasurable_flowMarkov_reaction hv hf.1 (h₂.1.mono hsub))
        (integrable_tvNorm_flowMarkov_reaction hv hf.1 hf.2.2 (h₂.1.mono hsub)
          fun s hs ↦ (hR s (hsub hs)).2)
      have hint_lhs : IntegrableOn
          (fun s ↦ ‖flowMarkov v hv s t (f s.toNNReal (μ₁ s)) -
            flowMarkov v hv s t (f s.toNNReal (μ₂ s))‖) (Set.Ioc t₀ t) volume :=
        (ContinuousOn.integrableOn_Icc (μ := volume)
          (((continuousOn_flowMarkov_reaction hv hf.1 t (h₁.1.mono hsub)).sub
            (continuousOn_flowMarkov_reaction hv hf.1 t (h₂.1.mono hsub))).norm)).mono_set
          Set.Ioc_subset_Icc_self
      have hint_rhs : IntegrableOn (fun s ↦ Real.exp (I t) * (L_f * w s))
          (Set.Ioc t₀ t) volume :=
        ((continuousOn_const.mul (continuousOn_const.mul
          (hw_cont.mono hsub))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun s hs ↦ by
        have hsT : s ∈ Set.Icc t₀ T := hsub (Set.Ioc_subset_Icc_self hs)
        have hle_t : s ≤ t := hs.2
        rw [← map_sub]
        calc ‖flowMarkov v hv s t (f s.toNNReal (μ₁ s) - f s.toNNReal (μ₂ s))‖
            ≤ velocityFlowLipBound v s t * ‖f s.toNNReal (μ₁ s) - f s.toNNReal (μ₂ s)‖ :=
              norm_flowMarkov_le v hv hle_t _
          _ ≤ velocityFlowLipBound v s t * (L_f * ‖μ₁ s - μ₂ s‖) :=
              mul_le_mul_of_nonneg_left (hLf s.toNNReal (Real.toNNReal_mono hsT.2) (μ₁ s) (μ₂ s)
                ((hR s hsT).1.trans (le_max_left R 1)) ((hR s hsT).2.trans (le_max_left R 1)))
                (velocityFlowLipBound_pos v s t).le
          _ = Real.exp (I t) * (L_f * w s) := by
              rw [velocityFlowLipBound_eq_exp_sub hv t₀ hle_t, sub_eq_add_neg, Real.exp_add]
              dsimp only [I, w]; ring
      refine h1.trans (hmono.trans_eq ?_)
      rw [← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hnorm : ‖μ₁ t - μ₂ t‖ ≤ Real.exp (I t) * (‖ν₁ - ν₂‖ + L_f * ∫ s in t₀..t, w s) := by
      rw [hdiff_eq]
      exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
    have hmul := mul_le_mul_of_nonneg_left hnorm (Real.exp_pos (-I t)).le
    have hexp : Real.exp (-I t) * Real.exp (I t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    dsimp only [w]
    rwa [← mul_assoc, hexp, one_mul] at hmul
  have hw_gron := integral_gronwall_Icc ht₀T hLf_pos.le hw_cont hw_le
  intro t ht
  have hIt_le : I t ≤ V_L * (t - t₀) := by
    have h1 := intervalIntegral.integral_mono_on ht.1 (hcont_L.intervalIntegrable t₀ t)
      (intervalIntegrable_const (μ := volume)) fun τ hτ ↦ hV_L_ge τ ⟨hτ.1, hτ.2.trans ht.2⟩
    simpa [I, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
  have hmul := mul_le_mul_of_nonneg_left (hw_gron t ht) (Real.exp_pos (I t)).le
  have hexp : Real.exp (I t) * Real.exp (-I t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  dsimp only [w] at hmul
  rw [← mul_assoc, hexp, one_mul] at hmul
  refine hmul.trans ?_
  calc Real.exp (I t) * (‖ν₁ - ν₂‖ * Real.exp (L_f * (t - t₀)))
      = Real.exp (I t + L_f * (t - t₀)) * ‖ν₁ - ν₂‖ := by rw [Real.exp_add]; ring
    _ ≤ Real.exp ((V_L + L_f) * (t - t₀)) * ‖ν₁ - ν₂‖ := by
        gcongr; linarith

/-- Corollary of `mildSolution_fmNorm_sub_le` giving the `exp (ω * t)` bound for `0 ≤ t₀`. -/
theorem mildSolution_fmNorm_sub_le_exp_mul {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) {t₀ T R : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) :
    ∃ ω : ℝ, 0 ≤ ω ∧
      ∀ {ν₁ ν₂ : FortetMourierMeasure (DomainType d k)}
        {μ₁ μ₂ : ℝ → FortetMourierMeasure (DomainType d k)},
        IsMildSolutionOn v hv f t₀ T ν₁ μ₁ →
        IsMildSolutionOn v hv f t₀ T ν₂ μ₂ →
        (∀ t ∈ Set.Icc t₀ T, (μ₁ t).tvNorm ≤ R ∧ (μ₂ t).tvNorm ≤ R) →
        ∀ t ∈ Set.Icc t₀ T, ‖μ₁ t - μ₂ t‖ ≤ Real.exp (ω * t) * ‖ν₁ - ν₂‖ := by
  obtain ⟨ω, hω, hbound⟩ := mildSolution_fmNorm_sub_le hv hf (R := R) ht₀T
  refine ⟨ω, hω, fun h₁ h₂ hR t ht ↦ (hbound h₁ h₂ hR t ht).trans ?_⟩
  gcongr; linarith

/-- **Lemma 2.5 (`lem:uniqueness mild solutions`)**: two mild solutions on `[t₀, T]` with the same
initial condition `ν` coincide on `[t₀, T]`. -/
theorem mildSolution_unique {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) {t₀ T : ℝ} {ν : FortetMourierMeasure (DomainType d k)}
    {μ₁ μ₂ : ℝ → FortetMourierMeasure (DomainType d k)}
    (h₁ : IsMildSolutionOn v hv f t₀ T ν μ₁) (h₂ : IsMildSolutionOn v hv f t₀ T ν μ₂) :
    ∀ t ∈ Set.Icc t₀ T, μ₁ t = μ₂ t := by
  intro t ht
  obtain ⟨R₁, hR₁⟩ := h₁.2.2.1
  obtain ⟨R₂, hR₂⟩ := h₂.2.2.1
  obtain ⟨ω, _, hbound⟩ := mildSolution_fmNorm_sub_le hv hf (R := max R₁ R₂) (ht.1.trans ht.2)
  have h0 : ‖μ₁ t - μ₂ t‖ ≤ 0 := by
    simpa using hbound h₁ h₂
      (fun s hs ↦ ⟨(hR₁ s hs).trans (le_max_left _ _), (hR₂ s hs).trans (le_max_right _ _)⟩) t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- Congruence of `IsMildSolutionOn` under agreement on `[t₀, T]`. -/
theorem mildSolutionOn_congr {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {ν : FortetMourierMeasure (DomainType d k)}
    {μ₁ μ₂ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ₁ : IsMildSolutionOn v hv f t₀ T ν μ₁) (heq : Set.EqOn μ₁ μ₂ (Set.Icc t₀ T)) :
    IsMildSolutionOn v hv f t₀ T ν μ₂ := by
  refine ⟨hμ₁.1.congr fun t ht ↦ (heq ht).symm, ?_, ?_, fun t ht ↦ ?_⟩
  · rw [← heq (Set.left_mem_Icc.mpr ht₀T), hμ₁.2.1]
  · obtain ⟨R, hR⟩ := hμ₁.2.2.1
    exact ⟨R, fun t ht ↦ by rw [← heq ht]; exact hR t ht⟩
  · rw [← heq ht, hμ₁.2.2.2 t ht]
    congr 1
    refine measureBochnerIntegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [heq ⟨hs.1.le, hs.2.trans ht.2⟩]

/-- Restricting a mild solution on `[t₀, T]` to a subinterval `[t₁, t₂] ⊆ [t₀, T]` yields a mild
solution on `[t₁, t₂]` with initial condition `μ t₁`. -/
theorem mildSolutionOn_restrict {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) {t₀ t₁ t₂ T : ℝ}
    (ht₀₁ : t₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T)
    {ν : FortetMourierMeasure (DomainType d k)}
    {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ : IsMildSolutionOn v hv f t₀ T ν μ) :
    IsMildSolutionOn v hv f t₁ t₂ (μ t₁) μ := by
  have hsub : Set.Icc t₁ t₂ ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc ht₀₁ ht₂T
  obtain ⟨R, hR⟩ := hμ.2.2.1
  refine ⟨hμ.1.mono hsub, rfl, ⟨R, fun t ht ↦ hR t (hsub ht)⟩, fun t ht ↦ ?_⟩
  have htT : t ∈ Set.Icc t₀ T := hsub ht
  have ht₁T : t₁ ∈ Set.Icc t₀ T := ⟨ht₀₁, ht₁₂.trans ht₂T⟩
  have hsub_t₁ : Set.Icc t₀ t₁ ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc_right ht₁T.2
  have hsub_t : Set.Icc t₀ t ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc_right htT.2
  have hclm : flowMarkov v hv t₁ t
      (measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t₁))
        (fun s ↦ flowMarkov v hv s t₁ (f s.toNNReal (μ s)))) =
      measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t₁))
        (fun s ↦ flowMarkov v hv s t (f s.toNNReal (μ s))) := by
    rw [measureBochnerIntegral_apply_of_clm' (volume.restrict (Set.Ioc t₀ t₁))
      (flowMarkov v hv t₁ t)
      (aestronglyMeasurable_flowMarkov_reaction hv hf.1 (hμ.1.mono hsub_t₁))
      (integrable_tvNorm_flowMarkov_reaction hv hf.1 hf.2.2 (hμ.1.mono hsub_t₁)
        fun s hs ↦ hR s (hsub_t₁ hs))]
    exact measureBochnerIntegral_congr fun s ↦ flowMarkov_comp_apply v hv s t₁ t _
  have hsplit := measureBochnerIntegral_Ioc_add (volume : Measure ℝ) ht₀₁ ht.1
    (aestronglyMeasurable_flowMarkov_reaction hv hf.1 (hμ.1.mono hsub_t))
    (integrable_tvNorm_flowMarkov_reaction hv hf.1 hf.2.2 (hμ.1.mono hsub_t)
      fun s hs ↦ hR s (hsub_t hs))
  rw [hμ.2.2.2 t htT, hsplit, hμ.2.2.2 t₁ ht₁T, map_add, flowMarkov_comp_apply, hclm, add_assoc]

/-- Concatenating (gluing) two mild solutions on `[t₀, t₁]` and `[t₁, t₂]` with matching value at
`t₁` yields a mild solution on `[t₀, t₂]`. -/
theorem mildSolutionOn_concat {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) {t₀ t₁ t₂ : ℝ} (ht₀₁ : t₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    {ν : FortetMourierMeasure (DomainType d k)}
    {μ₁ μ₂ : ℝ → FortetMourierMeasure (DomainType d k)}
    (h₁ : IsMildSolutionOn v hv f t₀ t₁ ν μ₁)
    (h₂ : IsMildSolutionOn v hv f t₁ t₂ (μ₁ t₁) μ₂) :
    IsMildSolutionOn v hv f t₀ t₂ ν (fun t ↦ if t ≤ t₁ then μ₁ t else μ₂ t) := by
  let μ : ℝ → FortetMourierMeasure (DomainType d k) := fun t ↦ if t ≤ t₁ then μ₁ t else μ₂ t
  change IsMildSolutionOn v hv f t₀ t₂ ν μ
  have heq₁ : Set.EqOn μ₁ μ (Set.Icc t₀ t₁) := fun s hs ↦ by simp [μ, hs.2]
  have heq₂ : Set.EqOn μ₂ μ (Set.Icc t₁ t₂) := fun s hs ↦ by
    dsimp only [μ]; split_ifs with hle
    · rw [le_antisymm hle hs.1, h₂.2.1]
    · rfl
  have hμ₁ : IsMildSolutionOn v hv f t₀ t₁ ν μ := mildSolutionOn_congr hv ht₀₁ h₁ heq₁
  have hμ₂ : IsMildSolutionOn v hv f t₁ t₂ (μ t₁) μ := by
    have h := mildSolutionOn_congr hv ht₁₂ h₂ heq₂
    rwa [heq₁ (Set.right_mem_Icc.mpr ht₀₁)] at h
  have hcont : ContinuousOn μ (Set.Icc t₀ t₂) := by
    rw [← Set.Icc_union_Icc_eq_Icc ht₀₁ ht₁₂]
    exact hμ₁.1.union_of_isClosed hμ₂.1 isClosed_Icc isClosed_Icc
  obtain ⟨R₁, hR₁⟩ := hμ₁.2.2.1
  obtain ⟨R₂, hR₂⟩ := hμ₂.2.2.1
  have hbdd : ∀ t ∈ Set.Icc t₀ t₂, (μ t).tvNorm ≤ max R₁ R₂ := fun t ht ↦ by
    rcases le_total t t₁ with hle | hge
    · exact (hR₁ t ⟨ht.1, hle⟩).trans (le_max_left _ _)
    · exact (hR₂ t ⟨hge, ht.2⟩).trans (le_max_right _ _)
  refine ⟨hcont, hμ₁.2.1, ⟨max R₁ R₂, hbdd⟩, fun t ht ↦ ?_⟩
  rcases le_total t t₁ with hle | hge
  · exact hμ₁.2.2.2 t ⟨ht.1, hle⟩
  · have hsub_t₁ : Set.Icc t₀ t₁ ⊆ Set.Icc t₀ t₂ := Set.Icc_subset_Icc_right ht₁₂
    have hsub_t : Set.Icc t₀ t ⊆ Set.Icc t₀ t₂ := Set.Icc_subset_Icc_right ht.2
    have hclm : flowMarkov v hv t₁ t
        (measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t₁))
          (fun s ↦ flowMarkov v hv s t₁ (f s.toNNReal (μ s)))) =
        measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t₁))
          (fun s ↦ flowMarkov v hv s t (f s.toNNReal (μ s))) := by
      rw [measureBochnerIntegral_apply_of_clm' (volume.restrict (Set.Ioc t₀ t₁))
        (flowMarkov v hv t₁ t)
        (aestronglyMeasurable_flowMarkov_reaction hv hf.1 (hcont.mono hsub_t₁))
        (integrable_tvNorm_flowMarkov_reaction hv hf.1 hf.2.2 (hcont.mono hsub_t₁)
          fun s hs ↦ hbdd s (hsub_t₁ hs))]
      exact measureBochnerIntegral_congr fun s ↦ flowMarkov_comp_apply v hv s t₁ t _
    have hsplit := measureBochnerIntegral_Ioc_add (volume : Measure ℝ) ht₀₁ hge
      (aestronglyMeasurable_flowMarkov_reaction hv hf.1 (hcont.mono hsub_t))
      (integrable_tvNorm_flowMarkov_reaction hv hf.1 hf.2.2 (hcont.mono hsub_t)
        fun s hs ↦ hbdd s (hsub_t hs))
    rw [hμ₂.2.2.2 t ⟨hge, ht.2⟩, hμ₁.2.2.2 t₁ (Set.right_mem_Icc.mpr ht₀₁), map_add,
      flowMarkov_comp_apply, hclm, hsplit, add_assoc]

/-! ## Section 2: Picard Operator, Lemma 2.6, Contraction, and Remark 2.9 -/

/-- Completeness of the Picard space $C_{\nu,\delta}(I_\tau, \mathcal{M}(\Omega)_{\mathrm{FM}})$
in the uniform Fortet–Mourier metric, via Proposition 2.1 (`isComplete_tvBall`). -/
theorem isComplete_picardBall {d : ℕ} {k : DomainKind} (t₀ τ : ℝ) (htau : 0 ≤ τ)
    (ν : FortetMourierMeasure (DomainType d k)) (δ : ℝ) :
    IsComplete (picardBall t₀ τ htau ν δ) := by
  rw [← completeSpace_coe_iff_isComplete]
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ t : Set.Icc t₀ (t₀ + τ),
      ∃ y : FortetMourierMeasure (DomainType d k),
        y.tvNorm ≤ ν.tvNorm + δ ∧ Tendsto (fun n ↦ (u n).1 t) atTop (𝓝 y) := fun t ↦ by
    have hc : CauchySeq (fun n ↦ (u n).1 t) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun m hm n hn ↦
        (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt (hN m hm n hn)⟩
    exact isComplete_tvBall (DomainType d k) (ν.tvNorm + δ) (map (fun n ↦ (u n).1 t) atTop) hc
      (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall fun n ↦ (u n).2.2 t)))
  choose g hg_tv hg_lim using hpt
  have hunif : TendstoUniformly (fun n (t : Set.Icc t₀ (t₀ + τ)) ↦ (u n).1 t) g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
    refine eventually_atTop.mpr ⟨N, fun n hn t ↦ ?_⟩
    have hle : dist (g t) ((u n).1 t) ≤ ε / 2 := by
      have hdist_lim :
          Tendsto (fun m ↦ dist ((u m).1 t) ((u n).1 t)) atTop (𝓝 (dist (g t) ((u n).1 t))) :=
        (hg_lim t).dist tendsto_const_nhds
      refine le_of_tendsto hdist_lim (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
      exact ((BoundedContinuousFunction.dist_coe_le_dist t).trans_lt (hN m hm n hn)).le
    exact hle.trans_lt (half_lt_self hε)
  have hg_cont : Continuous g :=
    hunif.continuous (Eventually.of_forall fun n ↦ (u n).1.continuous).frequently
  let g_bcf : Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k) :=
    BoundedContinuousFunction.mkOfCompact ⟨g, hg_cont⟩
  have hg_t0 : g_bcf ⟨t₀, Set.left_mem_Icc.mpr (by linarith)⟩ = ν := by
    have hconst :
        Tendsto (fun n ↦ (u n).1 ⟨t₀, Set.left_mem_Icc.mpr (by linarith)⟩) atTop (𝓝 ν) :=
      tendsto_const_nhds.congr fun n ↦ ((u n).2.1).symm
    exact tendsto_nhds_unique (hg_lim ⟨t₀, Set.left_mem_Icc.mpr (by linarith)⟩) hconst
  have hg_mem : g_bcf ∈ picardBall t₀ τ htau ν δ := ⟨hg_t0, hg_tv⟩
  refine ⟨⟨g_bcf, hg_mem⟩, tendsto_subtype_rng.mpr ?_⟩
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr hunif

/-- Clamped continuous extension of `μ : Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure Ω` to `ℝ`. -/
@[expose] def picardExtend {d : ℕ} {k : DomainKind} {t₀ τ : ℝ} (htau : 0 ≤ τ)
    (μ : Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k)) (s : ℝ) :
    FortetMourierMeasure (DomainType d k) :=
  μ ⟨max t₀ (min s (t₀ + τ)), ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩⟩

/-- Definitional equality for `picardExtend`. -/
theorem picardExtend_def {d : ℕ} {k : DomainKind} {t₀ τ : ℝ} (htau : 0 ≤ τ)
    (μ : Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k)) :
    picardExtend htau μ = fun s ↦
      μ ⟨max t₀ (min s (t₀ + τ)), ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩⟩ :=
  rfl

/-- Evaluation of `picardExtend` inside the interval `[t₀, t₀ + τ]`. -/
@[simp]
theorem picardExtend_of_mem {d : ℕ} {k : DomainKind} {t₀ τ : ℝ} (htau : 0 ≤ τ)
    (μ : Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k))
    {s : ℝ} (hs : s ∈ Set.Icc t₀ (t₀ + τ)) :
    picardExtend htau μ s = μ ⟨s, hs⟩ := by
  dsimp only [picardExtend]
  congr 1; ext; simp [min_eq_left hs.2, max_eq_right hs.1]

/-- Global continuity of the clamped extension `picardExtend htau μ`. -/
theorem continuous_picardExtend {d : ℕ} {k : DomainKind} {t₀ τ : ℝ} (htau : 0 ≤ τ)
    (μ : Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k)) :
    Continuous (picardExtend htau μ) :=
  μ.continuous.comp ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _)

/-- Initial Picard iterate `t ↦ P^v_{t₀,t} ν` on `[t₀, t₀ + τ]`. -/
def picardInit {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (t₀ τ : ℝ) (ν : FortetMourierMeasure (DomainType d k)) :
    Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k) :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun t ↦ flowMarkov v hv t₀ t.1 ν,
      continuous_flowMarkov_comp hv continuous_const continuous_subtype_val continuous_const⟩

/-- Evaluation of the initial Picard iterate `picardInit`. -/
@[simp]
theorem picardInit_apply {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (t₀ τ : ℝ) (ν : FortetMourierMeasure (DomainType d k)) (t : Set.Icc t₀ (t₀ + τ)) :
    picardInit v hv t₀ τ ν t = flowMarkov v hv t₀ t.1 ν := by
  rw [picardInit]; rfl

/-- The initial Picard iterate lies in `picardBall t₀ τ htau ν δ` for any `0 ≤ δ`. -/
theorem picardInit_mem_picardBall {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (t₀ τ : ℝ) (htau : 0 ≤ τ) (ν : FortetMourierMeasure (DomainType d k))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    picardInit v hv t₀ τ ν ∈ picardBall t₀ τ htau ν δ := by
  refine ⟨by rw [picardInit_apply, flowMarkov_self, ContinuousLinearMap.id_apply], fun t ↦ ?_⟩
  rw [picardInit_apply, tvNorm_flowMarkov_eq]
  linarith

/-- Continuity of `picardKernel` evaluated on `picardExtend htau μ` whenever `μ` has uniformly
bounded total variation. -/
theorem continuous_picardKernel_picardExtend {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) {t₀ τ : ℝ} (htau : 0 ≤ τ)
    (ν : FortetMourierMeasure (DomainType d k))
    {μ : Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k)}
    {R : ℝ} (hR : ∀ t : Set.Icc t₀ (t₀ + τ), (μ t).tvNorm ≤ R) :
    Continuous fun t : Set.Icc t₀ (t₀ + τ) ↦
      picardKernel v hv f t₀ ν (picardExtend htau μ) t.1 := by
  have hflow : Continuous fun t : Set.Icc t₀ (t₀ + τ) ↦ flowMarkov v hv t₀ t.1 ν :=
    continuous_flowMarkov_comp hv continuous_const continuous_subtype_val continuous_const
  have hσ_cont : ContinuousOn (fun s ↦ f s.toNNReal (picardExtend htau μ s))
      (Set.Icc t₀ (t₀ + τ)) :=
    continuousOn_reaction_comp hf.1 (continuous_picardExtend htau μ).continuousOn
  have hσ_bdd : ∀ s ∈ Set.Icc t₀ (t₀ + τ),
      (f s.toNNReal (picardExtend htau μ s)).tvNorm ≤ reactionTVBound f hf.2.2 R := fun s hs ↦ by
    rw [picardExtend_of_mem htau μ hs]
    exact tvNorm_le_reactionTVBound hf.2.2 (hR ⟨s, hs⟩)
  have hint := (continuousOn_measureBochnerIntegral_flowMarkov hv hσ_cont hσ_bdd).comp_continuous
    continuous_subtype_val fun t ↦ t.2
  exact hflow.add hint

/-- The Picard iteration operator $\Psi_{t_0,\tau}$ on
`Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k)`, defined via `picardKernel` on the
clamped extension `picardExtend` (and totalized to `0` off curves where the kernel is continuous).
-/
def picardOp {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k))
    (t₀ τ : ℝ) (htau : 0 ≤ τ) (ν : FortetMourierMeasure (DomainType d k))
    (μ : Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k)) :
    Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k) :=
  @dite _ (Continuous fun t : Set.Icc t₀ (t₀ + τ) ↦
      picardKernel v hv f t₀ ν (picardExtend htau μ) t.1)
    (Classical.propDecidable _)
    (fun h ↦ BoundedContinuousFunction.mkOfCompact ⟨_, h⟩)
    (fun _ ↦ 0)

/-- Definitional equality for `picardOp`. -/
theorem picardOp_def {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k))
    (t₀ τ : ℝ) (htau : 0 ≤ τ) (ν : FortetMourierMeasure (DomainType d k))
    (μ : Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k)) :
    picardOp v hv f t₀ τ htau ν μ =
      @dite _ (Continuous fun t : Set.Icc t₀ (t₀ + τ) ↦
          picardKernel v hv f t₀ ν (picardExtend htau μ) t.1)
        (Classical.propDecidable _)
        (fun h ↦ BoundedContinuousFunction.mkOfCompact ⟨_, h⟩)
        (fun _ ↦ 0) := by
  rw [picardOp]

/-- Evaluation of `picardOp` whenever the Picard kernel is continuous on `[t₀, t₀ + τ]`. -/
@[simp]
theorem picardOp_apply {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k))
    (t₀ τ : ℝ) (htau : 0 ≤ τ) (ν : FortetMourierMeasure (DomainType d k))
    (μ : Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k))
    (hcont : Continuous fun t : Set.Icc t₀ (t₀ + τ) ↦
      picardKernel v hv f t₀ ν (picardExtend htau μ) t.1)
    (t : Set.Icc t₀ (t₀ + τ)) :
    picardOp v hv f t₀ τ htau ν μ t = picardKernel v hv f t₀ ν (picardExtend htau μ) t.1 := by
  classical
  rw [picardOp_def]
  split_ifs
  rfl

/-- Evaluation of `picardOp` on curves inside `picardBall t₀ τ htau ν δ`. -/
theorem picardOp_apply_of_mem_picardBall {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) {t₀ τ : ℝ} (htau : 0 ≤ τ)
    {ν : FortetMourierMeasure (DomainType d k)} {δ : ℝ}
    {μ : Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k)}
    (hμ : μ ∈ picardBall t₀ τ htau ν δ) (t : Set.Icc t₀ (t₀ + τ)) :
    picardOp v hv f t₀ τ htau ν μ t = picardKernel v hv f t₀ ν (picardExtend htau μ) t.1 :=
  picardOp_apply v hv f t₀ τ htau ν μ
    (continuous_picardKernel_picardExtend hv hf htau ν hμ.2) t

/-- **Lemma 2.6 (i)**: total-variation norm bound for the Picard operator on `picardBall`. -/
theorem picardOp_tvNorm_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) {t₀ τ : ℝ} (htau : 0 ≤ τ)
    {ν : FortetMourierMeasure (DomainType d k)} {δ : ℝ}
    {μ : Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k)}
    (hμ : μ ∈ picardBall t₀ τ htau ν δ) (t : Set.Icc t₀ (t₀ + τ)) :
    (picardOp v hv f t₀ τ htau ν μ t).tvNorm ≤
      ν.tvNorm + reactionTVBound f hf.2.2 (ν.tvNorm + δ) * (t.1 - t₀) := by
  rw [picardOp_apply_of_mem_picardBall hv hf htau hμ t, picardKernel_def]
  have hσ_cont : ContinuousOn (fun s ↦ f s.toNNReal (picardExtend htau μ s))
      (Set.Icc t₀ (t₀ + τ)) :=
    continuousOn_reaction_comp hf.1 (continuous_picardExtend htau μ).continuousOn
  have hσ_bdd : ∀ s ∈ Set.Icc t₀ (t₀ + τ),
      (f s.toNNReal (picardExtend htau μ s)).tvNorm ≤
        reactionTVBound f hf.2.2 (ν.tvNorm + δ) := fun s hs ↦ by
    rw [picardExtend_of_mem htau μ hs]
    exact tvNorm_le_reactionTVBound hf.2.2 (hμ.2 ⟨s, hs⟩)
  refine (FortetMourierMeasure.tvNorm_add_le _ _).trans ?_
  rw [tvNorm_flowMarkov_eq]
  exact add_le_add le_rfl (tvNorm_measureBochnerIntegral_flowMarkov_le hv hσ_cont hσ_bdd t.2)

/-- **Lemma 2.6 (ii)**: self-mapping property of `picardOp` on `picardBall` whenever
`τ ≤ δ / reactionTVBound f hf.2.2 (R + δ)` and `ν.tvNorm ≤ R`. -/
theorem picardOp_mapsTo_picardBall {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) {t₀ τ R δ : ℝ} (htau : 0 ≤ τ)
    (hτ_le : τ ≤ δ / reactionTVBound f hf.2.2 (R + δ))
    {ν : FortetMourierMeasure (DomainType d k)} (hν : ν.tvNorm ≤ R) :
    MapsTo (picardOp v hv f t₀ τ htau ν)
      (picardBall t₀ τ htau ν δ) (picardBall t₀ τ htau ν δ) := by
  intro μ hμ
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [picardOp_apply_of_mem_picardBall hv hf htau hμ, picardKernel_def, flowMarkov_self,
      ContinuousLinearMap.id_apply, measureBochnerIntegral_restrict_eq_zero_of_le volume le_rfl,
      add_zero]
  · have hCpos : 0 < reactionTVBound f hf.2.2 (R + δ) := reactionTVBound_pos hf.2.2 (R + δ)
    have hCmono : reactionTVBound f hf.2.2 (ν.tvNorm + δ) ≤ reactionTVBound f hf.2.2 (R + δ) :=
      reactionTVBound_monotone hf.2.2 (by linarith)
    have hdt : t.1 - t₀ ≤ τ := by linarith [t.2.2]
    have hprod : reactionTVBound f hf.2.2 (R + δ) * τ ≤ δ := by
      have h := mul_le_mul_of_nonneg_left hτ_le hCpos.le
      rwa [mul_div_cancel₀ _ hCpos.ne'] at h
    calc (picardOp v hv f t₀ τ htau ν μ t).tvNorm
        ≤ ν.tvNorm + reactionTVBound f hf.2.2 (ν.tvNorm + δ) * (t.1 - t₀) :=
          picardOp_tvNorm_le hv hf htau hμ t
      _ ≤ ν.tvNorm + reactionTVBound f hf.2.2 (R + δ) * τ := by
          have h1 : 0 ≤ t.1 - t₀ := sub_nonneg.mpr t.2.1
          have h2 : 0 ≤ reactionTVBound f hf.2.2 (ν.tvNorm + δ) :=
            (reactionTVBound_pos hf.2.2 _).le
          gcongr
      _ ≤ ν.tvNorm + δ := by linarith

private theorem exists_picardOp_contracting_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) {t₀ T₀ R δ τ_cap : ℝ}
    (hδ : 0 < δ) (hcap : 0 < τ_cap) :
    ∃ τ : ℝ, ∃ htau : 0 < τ, τ ≤ τ_cap ∧ ∃ K : ℝ≥0, K < 1 ∧
      ∀ t₁ ∈ Set.Icc t₀ T₀, ∀ ν : FortetMourierMeasure (DomainType d k), ν.tvNorm ≤ R →
        ∃ hmap : MapsTo (picardOp v hv f t₁ τ htau.le ν)
            (picardBall t₁ τ htau.le ν δ) (picardBall t₁ τ htau.le ν δ),
          ContractingWith K (hmap.restrict (picardOp v hv f t₁ τ htau.le ν)
            (picardBall t₁ τ htau.le ν δ) (picardBall t₁ τ htau.le ν δ)) := by
  let L_v : ℝ := velocityFlowLipBound v t₀ (T₀ + τ_cap)
  have hLv_pos : 0 < L_v := velocityFlowLipBound_pos v t₀ (T₀ + τ_cap)
  obtain ⟨L_f, hLf_pos, hLf⟩ := hf.2.1 (T₀ + τ_cap).toNNReal (max (R + δ) 1)
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hC_pos : 0 < reactionTVBound f hf.2.2 (R + δ) := reactionTVBound_pos hf.2.2 (R + δ)
  let τ : ℝ := min (min τ_cap (δ / reactionTVBound f hf.2.2 (R + δ))) (1 / (2 * L_v * L_f))
  have htau : 0 < τ := by positivity
  have htau_le_cap : τ ≤ τ_cap := (min_le_left _ _).trans (min_le_left _ _)
  have htau_le_div : τ ≤ δ / reactionTVBound f hf.2.2 (R + δ) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have htau_le_lip : τ ≤ 1 / (2 * L_v * L_f) := min_le_right _ _
  have hhalf_lt : (⟨1 / 2, by norm_num⟩ : ℝ≥0) < 1 := by
    exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨τ, htau, htau_le_cap, ⟨1 / 2, by norm_num⟩, hhalf_lt, fun t₁ ht₁ ν hν ↦ ?_⟩
  have hmap := picardOp_mapsTo_picardBall hv hf (t₀ := t₁) htau.le htau_le_div hν
  refine ⟨hmap, ⟨hhalf_lt, LipschitzWith.of_dist_le_mul fun μ₁ μ₂ ↦ ?_⟩⟩
  change dist (picardOp v hv f t₁ τ htau.le ν μ₁.1) (picardOp v hv f t₁ τ htau.le ν μ₂.1) ≤
    (1 / 2 : ℝ) * dist μ₁.1 μ₂.1
  refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun t ↦ ?_
  rw [dist_eq_norm, picardOp_apply_of_mem_picardBall hv hf htau.le μ₁.2 t,
    picardOp_apply_of_mem_picardBall hv hf htau.le μ₂.2 t, picardKernel_def, picardKernel_def,
    add_sub_add_left_eq_sub]
  have h1 := norm_measureBochnerIntegral_sub_le (volume.restrict (Set.Ioc t₁ t.1))
    (aestronglyMeasurable_flowMarkov_reaction hv hf.1
      (continuous_picardExtend htau.le μ₁.1).continuousOn)
    (integrable_tvNorm_flowMarkov_reaction hv hf.1 hf.2.2
      (continuous_picardExtend htau.le μ₁.1).continuousOn
      (R := ν.tvNorm + δ) fun s hs ↦ by
        have hsI : s ∈ Set.Icc t₁ (t₁ + τ) := ⟨hs.1, hs.2.trans t.2.2⟩
        rw [picardExtend_of_mem htau.le μ₁.1 hsI]; exact μ₁.2.2 ⟨s, hsI⟩)
    (aestronglyMeasurable_flowMarkov_reaction hv hf.1
      (continuous_picardExtend htau.le μ₂.1).continuousOn)
    (integrable_tvNorm_flowMarkov_reaction hv hf.1 hf.2.2
      (continuous_picardExtend htau.le μ₂.1).continuousOn
      (R := ν.tvNorm + δ) fun s hs ↦ by
        have hsI : s ∈ Set.Icc t₁ (t₁ + τ) := ⟨hs.1, hs.2.trans t.2.2⟩
        rw [picardExtend_of_mem htau.le μ₂.1 hsI]; exact μ₂.2.2 ⟨s, hsI⟩)
  have hint_lhs : IntegrableOn
      (fun s ↦ ‖flowMarkov v hv s t.1 (f s.toNNReal (picardExtend htau.le μ₁.1 s)) -
        flowMarkov v hv s t.1 (f s.toNNReal (picardExtend htau.le μ₂.1 s))‖)
      (Set.Ioc t₁ t.1) volume :=
    (ContinuousOn.integrableOn_Icc (μ := volume)
      (((continuousOn_flowMarkov_reaction hv hf.1 t.1
          (continuous_picardExtend htau.le μ₁.1).continuousOn).sub
        (continuousOn_flowMarkov_reaction hv hf.1 t.1
          (continuous_picardExtend htau.le μ₂.1).continuousOn)).norm)).mono_set
      Set.Ioc_subset_Icc_self
  have hmono := setIntegral_mono_on hint_lhs
    (integrableOn_const (C := L_v * L_f * dist μ₁.1 μ₂.1) measure_Ioc_lt_top.ne)
    measurableSet_Ioc fun s hs ↦ by
      have hsI : s ∈ Set.Icc t₁ (t₁ + τ) := ⟨hs.1.le, hs.2.trans t.2.2⟩
      have hst_end : t.1 ≤ T₀ + τ_cap := by linarith [t.2.2, ht₁.2, htau_le_cap]
      rw [← map_sub, picardExtend_of_mem htau.le μ₁.1 hsI, picardExtend_of_mem htau.le μ₂.1 hsI]
      calc ‖flowMarkov v hv s t.1 (f s.toNNReal (μ₁.1 ⟨s, hsI⟩) - f s.toNNReal (μ₂.1 ⟨s, hsI⟩))‖
          ≤ velocityFlowLipBound v s t.1 *
              ‖f s.toNNReal (μ₁.1 ⟨s, hsI⟩) - f s.toNNReal (μ₂.1 ⟨s, hsI⟩)‖ :=
            norm_flowMarkov_le v hv hs.2 _
        _ ≤ L_v * (L_f * ‖μ₁.1 ⟨s, hsI⟩ - μ₂.1 ⟨s, hsI⟩‖) :=
            mul_le_mul (velocityFlowLipBound_mono hv (ht₁.1.trans hs.1.le) hs.2 hst_end)
              (hLf s.toNNReal (Real.toNNReal_mono (hs.2.trans hst_end)) _ _
                ((μ₁.2.2 ⟨s, hsI⟩).trans ((by linarith : ν.tvNorm + δ ≤ R + δ).trans
                  (le_max_left _ _)))
                ((μ₂.2.2 ⟨s, hsI⟩).trans ((by linarith : ν.tvNorm + δ ≤ R + δ).trans
                  (le_max_left _ _))))
              (norm_nonneg _) hLv_pos.le
        _ ≤ L_v * (L_f * dist μ₁.1 μ₂.1) := by
            have hpt : ‖μ₁.1 ⟨s, hsI⟩ - μ₂.1 ⟨s, hsI⟩‖ ≤ dist μ₁.1 μ₂.1 := by
              rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist _
            gcongr
        _ = L_v * L_f * dist μ₁.1 μ₂.1 := by ring
  have hdt : t.1 - t₁ ≤ τ := by linarith [t.2.2]
  have hcoef : L_v * L_f * τ ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left htau_le_lip (mul_pos hLv_pos hLf_pos).le
    have hne : 2 * L_v * L_f ≠ 0 := by positivity
    exact h.trans_eq (by field_simp [hne])
  refine h1.trans (hmono.trans ?_)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le t.2.1]
  calc (t.1 - t₁) * (L_v * L_f * dist μ₁.1 μ₂.1)
      ≤ τ * (L_v * L_f * dist μ₁.1 μ₂.1) := by gcongr
    _ = (L_v * L_f * τ) * dist μ₁.1 μ₂.1 := by ring
    _ ≤ (1 / 2 : ℝ) * dist μ₁.1 μ₂.1 := mul_le_mul_of_nonneg_right hcoef dist_nonneg

/-- Uniform local contraction theorem: on any compact time window `[t₀, T₀]` and TV ball radius
`R` (with `δ > 0`), there exist a uniform step size `τ > 0` and contraction constant `K < 1` such
that for all `t₁ ∈ [t₀, T₀]` and all `ν` with `ν.tvNorm ≤ R`, `picardOp` maps
`picardBall t₁ τ _ ν δ` into itself and is `ContractingWith K` on `picardBall t₁ τ _ ν δ`. -/
theorem exists_picardOp_contracting {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) {t₀ T₀ R δ : ℝ} (hδ : 0 < δ) :
    ∃ τ : ℝ, ∃ htau : 0 < τ, ∃ K : ℝ≥0, K < 1 ∧
      ∀ t₁ ∈ Set.Icc t₀ T₀, ∀ ν : FortetMourierMeasure (DomainType d k), ν.tvNorm ≤ R →
        ∃ hmap : MapsTo (picardOp v hv f t₁ τ htau.le ν)
            (picardBall t₁ τ htau.le ν δ) (picardBall t₁ τ htau.le ν δ),
          ContractingWith K (hmap.restrict (picardOp v hv f t₁ τ htau.le ν)
            (picardBall t₁ τ htau.le ν δ) (picardBall t₁ τ htau.le ν δ)) :=
  let ⟨τ, htau, _, K, hK, h⟩ :=
    exists_picardOp_contracting_le hv hf (t₀ := t₀) (T₀ := T₀) (R := R) hδ zero_lt_one
  ⟨τ, htau, K, hK, h⟩

/-- Fixed points of `picardOp` in `picardBall` extend to mild solutions on `[t₀, t₀ + τ]`. -/
theorem isMildSolutionOn_picardExtend_of_isFixedPt {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) {t₀ τ : ℝ} (htau : 0 ≤ τ)
    {ν : FortetMourierMeasure (DomainType d k)} {δ : ℝ}
    {μ : Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k)}
    (hμ : μ ∈ picardBall t₀ τ htau ν δ)
    (hfix : IsFixedPt (picardOp v hv f t₀ τ htau ν) μ) :
    IsMildSolutionOn v hv f t₀ (t₀ + τ) ν (picardExtend htau μ) := by
  refine ⟨(continuous_picardExtend htau μ).continuousOn, ?_,
    ⟨ν.tvNorm + δ, fun t ht ↦ by rw [picardExtend_of_mem htau μ ht]; exact hμ.2 ⟨t, ht⟩⟩,
    fun t ht ↦ ?_⟩
  · rw [picardExtend_of_mem htau μ (Set.left_mem_Icc.mpr (by linarith))]; exact hμ.1
  · rw [picardExtend_of_mem htau μ ht]
    conv_lhs => rw [← hfix.eq, picardOp_apply_of_mem_picardBall hv hf htau hμ ⟨t, ht⟩]
    rw [picardKernel_def]

/-- **Banach fixed-point existence on `[t₀, t₀ + τ]`**: whenever `picardOp` maps `picardBall` into
itself and is `ContractingWith K` thereon (with `0 ≤ δ`), there exists a unique fixed point in
`picardBall`, yielding a mild solution on `[t₀, t₀ + τ]` which is the uniform limit in FM-norm of
the Picard iterates starting from `t ↦ P^v_{t₀,t} ν`. -/
theorem existsUnique_mildSolutionOn_picard {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) {t₀ τ : ℝ} (htau : 0 ≤ τ)
    {ν : FortetMourierMeasure (DomainType d k)} {δ : ℝ} (hδ : 0 ≤ δ) {K : ℝ≥0}
    (hmap : MapsTo (picardOp v hv f t₀ τ htau ν)
      (picardBall t₀ τ htau ν δ) (picardBall t₀ τ htau ν δ))
    (hcontr : ContractingWith K (hmap.restrict (picardOp v hv f t₀ τ htau ν)
      (picardBall t₀ τ htau ν δ) (picardBall t₀ τ htau ν δ))) :
    ∃ μ_fp ∈ picardBall t₀ τ htau ν δ,
      IsFixedPt (picardOp v hv f t₀ τ htau ν) μ_fp ∧
      IsMildSolutionOn v hv f t₀ (t₀ + τ) ν (picardExtend htau μ_fp) ∧
      Tendsto (fun n ↦ (picardOp v hv f t₀ τ htau ν)^[n] (picardInit v hv t₀ τ ν))
        atTop (𝓝 μ_fp) ∧
      ∀ μ' : ℝ → FortetMourierMeasure (DomainType d k),
        IsMildSolutionOn v hv f t₀ (t₀ + τ) ν μ' →
          ∀ t ∈ Set.Icc t₀ (t₀ + τ), μ' t = picardExtend htau μ_fp t := by
  let x₀ := picardInit v hv t₀ τ ν
  have hx₀ : x₀ ∈ picardBall t₀ τ htau ν δ := picardInit_mem_picardBall v hv t₀ τ htau ν hδ
  have hsc : IsComplete (picardBall t₀ τ htau ν δ) := isComplete_picardBall t₀ τ htau ν δ
  let μ_fp := hcontr.efixedPoint' (picardOp v hv f t₀ τ htau ν) hsc hmap x₀ hx₀ (edist_ne_top _ _)
  have hmem : μ_fp ∈ picardBall t₀ τ htau ν δ :=
    hcontr.efixedPoint_mem' hsc hmap hx₀ (edist_ne_top _ _)
  have hfix : IsFixedPt (picardOp v hv f t₀ τ htau ν) μ_fp :=
    hcontr.efixedPoint_isFixedPt' hsc hmap hx₀ (edist_ne_top _ _)
  have hmild : IsMildSolutionOn v hv f t₀ (t₀ + τ) ν (picardExtend htau μ_fp) :=
    isMildSolutionOn_picardExtend_of_isFixedPt hv hf htau hmem hfix
  have htend : Tendsto (fun n ↦ (picardOp v hv f t₀ τ htau ν)^[n] x₀) atTop (𝓝 μ_fp) :=
    hcontr.tendsto_iterate_efixedPoint' hsc hmap hx₀ (edist_ne_top _ _)
  exact ⟨μ_fp, hmem, hfix, hmild, htend, fun μ' hμ' ↦ mildSolution_unique hv hf hμ' hmild⟩

/-- **Remark 2.9 (`rem:solution locally Picard iteration`)**: on any contraction interval
`[t₀, t₀ + τ]`, the Picard iterates starting from `μ⁽⁰⁾_t = P^v_{t₀,t} ν` converge uniformly in
the Fortet–Mourier norm on `[t₀, t₀ + τ]` to the mild solution `μ`. -/
theorem tendsto_picardIterate_mildSolution {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) {t₀ τ : ℝ} (htau : 0 ≤ τ)
    {ν : FortetMourierMeasure (DomainType d k)} {δ : ℝ} (hδ : 0 ≤ δ) {K : ℝ≥0}
    (hmap : MapsTo (picardOp v hv f t₀ τ htau ν)
      (picardBall t₀ τ htau ν δ) (picardBall t₀ τ htau ν δ))
    (hcontr : ContractingWith K (hmap.restrict (picardOp v hv f t₀ τ htau ν)
      (picardBall t₀ τ htau ν δ) (picardBall t₀ τ htau ν δ)))
    {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ : IsMildSolutionOn v hv f t₀ (t₀ + τ) ν μ) :
    TendstoUniformlyOn
      (fun n t ↦ picardExtend htau
        ((picardOp v hv f t₀ τ htau ν)^[n] (picardInit v hv t₀ τ ν)) t)
      μ atTop (Set.Icc t₀ (t₀ + τ)) := by
  obtain ⟨μ_fp, -, -, -, htend, huniq⟩ :=
    existsUnique_mildSolutionOn_picard hv hf htau hδ hmap hcontr
  have hunif := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp htend
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hunif ε hε] with n hn t ht
  rw [huniq μ hμ t ht, picardExtend_of_mem htau μ_fp ht, picardExtend_of_mem htau _ ht]
  exact hn ⟨t, ht⟩

/-- Local existence of a mild solution on `[t₀, t₀ + τ]` for some `τ > 0` from any initial
datum `ν`. -/
theorem exists_local_mildSolutionOn {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) (t₀ : ℝ) (ν : FortetMourierMeasure (DomainType d k)) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ μ : ℝ → FortetMourierMeasure (DomainType d k),
      IsMildSolutionOn v hv f t₀ (t₀ + τ) ν μ := by
  obtain ⟨τ, htau, K, -, h⟩ :=
    exists_picardOp_contracting hv hf (t₀ := t₀) (T₀ := t₀) (R := ν.tvNorm) (δ := 1) zero_lt_one
  obtain ⟨hmap, hcontr⟩ := h t₀ (Set.left_mem_Icc.mpr le_rfl) ν le_rfl
  obtain ⟨μ_fp, -, -, hmild, -, -⟩ :=
    existsUnique_mildSolutionOn_picard hv hf htau.le zero_le_one hmap hcontr
  exact ⟨τ, htau, picardExtend htau.le μ_fp, hmild⟩

/-! ## Section 3: Maximal Mild Solutions and Blow-Up Alternative (Proposition 2.7 / 2.5) -/

/-- **Proposition 2.7 / 2.5 (`Well-posedness`)**: for admissible velocity `v` and reaction `f`,
any `t₀ ≥ 0`, and any initial measure `ν`, there exists a maximal existence time `Tstar : ℝ≥0∞`
(`ENNReal.ofReal t₀ < Tstar`) and a unique maximal mild solution `μ` on `[t₀, Tstar)` such that:
- every mild solution on a closed interval `[t₀, T]` (`t₀ < T`) satisfies
  `ENNReal.ofReal T < Tstar` and agrees with `μ` on `[t₀, T]`;
- **(i) Blow-up alternative**: either `Tstar = ⊤` or `(μ t).tvNorm → +∞` as `t ↑ Tstar.toReal`;
- **(ii) Sharp continuous dependence**: on every compact `[t₀, T]` (`t₀ < T < Tstar`) and uniform
  trajectory TV bound `R > 0`, there exists `ω ≥ 0` such that any two mild solutions on `[t₀, T]`
  with trajectory TV norm `≤ R` satisfy `‖μ₁ t - μ₂ t‖ ≤ exp (ω * (t - t₀)) * ‖ν₁ - ν₂‖ ≤
  exp (ω * t) * ‖ν₁ - ν₂‖`. -/
theorem existsUnique_maximal_mildSolution {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (ν : FortetMourierMeasure (DomainType d k)) :
    ∃ Tstar : ℝ≥0∞, ∃ μ : ℝ → FortetMourierMeasure (DomainType d k),
      IsMildSolutionOnIco v hv f t₀ Tstar ν μ ∧
      (∀ T : ℝ, ∀ μ' : ℝ → FortetMourierMeasure (DomainType d k),
        t₀ < T → IsMildSolutionOn v hv f t₀ T ν μ' →
          ENNReal.ofReal T < Tstar ∧ ∀ t ∈ Set.Icc t₀ T, μ' t = μ t) ∧
      (Tstar = ⊤ ∨
        Filter.Tendsto (fun t ↦ (μ t).tvNorm) (𝓝[<] Tstar.toReal) Filter.atTop) ∧
      (∀ T : ℝ, t₀ < T → ENNReal.ofReal T < Tstar → ∀ R : ℝ, 0 < R →
        ∃ ω : ℝ, 0 ≤ ω ∧
          ∀ {ν₁ ν₂ : FortetMourierMeasure (DomainType d k)}
            {μ₁ μ₂ : ℝ → FortetMourierMeasure (DomainType d k)},
            IsMildSolutionOn v hv f t₀ T ν₁ μ₁ →
            IsMildSolutionOn v hv f t₀ T ν₂ μ₂ →
            (∀ t ∈ Set.Icc t₀ T, (μ₁ t).tvNorm ≤ R ∧ (μ₂ t).tvNorm ≤ R) →
            ∀ t ∈ Set.Icc t₀ T,
              ‖μ₁ t - μ₂ t‖ ≤ Real.exp (ω * (t - t₀)) * ‖ν₁ - ν₂‖ ∧
              ‖μ₁ t - μ₂ t‖ ≤ Real.exp (ω * t) * ‖ν₁ - ν₂‖) := by
  classical
  let S : Set ℝ := {T : ℝ | t₀ < T ∧ ∃ μT : ℝ → FortetMourierMeasure (DomainType d k),
    IsMildSolutionOn v hv f t₀ T ν μT}
  let Tstar : ℝ≥0∞ := ⨆ T ∈ S, ENNReal.ofReal T
  have hS_nonempty : S.Nonempty := by
    obtain ⟨τ, hτ, μ₀, hμ₀⟩ := exists_local_mildSolutionOn hv hf t₀ ν
    exact ⟨t₀ + τ, by linarith, μ₀, hμ₀⟩
  have hTstar_gt_t₀ : ENNReal.ofReal t₀ < Tstar := by
    obtain ⟨T, hT⟩ := hS_nonempty
    have hTpos : 0 < T := lt_of_le_of_lt ht₀ hT.1
    exact ((ENNReal.ofReal_lt_ofReal_iff hTpos).mpr hT.1).trans_le
      (le_iSup₂ (f := fun T (_ : T ∈ S) ↦ ENNReal.ofReal T) T hT)
  have hS_lt_Tstar : ∀ T ∈ S, ENNReal.ofReal T < Tstar := fun T hT ↦ by
    obtain ⟨hTgt, μT, hμT⟩ := hT
    obtain ⟨τ, hτ, μ_ext, hμ_ext⟩ := exists_local_mildSolutionOn hv hf T (μT T)
    have hmem : T + τ ∈ S :=
      ⟨by linarith, _, mildSolutionOn_concat hv hf hTgt.le (by linarith) hμT hμ_ext⟩
    have hpos : 0 < T + τ := by linarith
    exact ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)).trans_le
      (le_iSup₂ (f := fun T' (_ : T' ∈ S) ↦ ENNReal.ofReal T') (T + τ) hmem)
  have hmem_S_of_lt : ∀ T : ℝ, t₀ < T → ENNReal.ofReal T < Tstar → T ∈ S := fun T hTgt hTlt ↦ by
    rcases lt_iSup_iff.mp hTlt with ⟨T', hlt'⟩
    rcases lt_iSup_iff.mp hlt' with ⟨hT', hlt'⟩
    have hTT' : T < T' := by
      by_contra hle; push Not at hle
      exact (ENNReal.ofReal_le_ofReal hle).not_gt hlt'
    obtain ⟨_, μT', hμT'⟩ := hT'
    exact ⟨hTgt, μT', by
      simpa only [hμT'.2.1] using mildSolutionOn_restrict hv hf le_rfl hTgt.le hTT'.le hμT'⟩
  let μ : ℝ → FortetMourierMeasure (DomainType d k) := fun t ↦
    if h : ∃ T' ∈ S, t ∈ Set.Icc t₀ T' then h.choose_spec.1.2.choose t else ν
  have hμ_agree : ∀ {T : ℝ} {μ' : ℝ → FortetMourierMeasure (DomainType d k)},
      t₀ < T → IsMildSolutionOn v hv f t₀ T ν μ' →
        ∀ t ∈ Set.Icc t₀ T, μ' t = μ t := fun {T μ'} hTgt hμ' t ht ↦ by
    have hex : ∃ T' ∈ S, t ∈ Set.Icc t₀ T' := ⟨T, ⟨hTgt, μ', hμ'⟩, ht⟩
    dsimp only [μ]
    split_ifs
    let T' := hex.choose
    have hT'S : T' ∈ S := hex.choose_spec.1
    have htT' : t ∈ Set.Icc t₀ T' := hex.choose_spec.2
    have hμT' : IsMildSolutionOn v hv f t₀ T' ν hT'S.2.choose := hT'S.2.choose_spec
    have hm_le : t₀ ≤ min T T' := le_min hTgt.le hT'S.1.le
    have hr1 : IsMildSolutionOn v hv f t₀ (min T T') ν μ' := by
      simpa only [hμ'.2.1] using mildSolutionOn_restrict hv hf le_rfl hm_le (min_le_left T T') hμ'
    have hr2 : IsMildSolutionOn v hv f t₀ (min T T') ν hT'S.2.choose := by
      simpa only [hμT'.2.1] using
        mildSolutionOn_restrict hv hf le_rfl hm_le (min_le_right T T') hμT'
    exact mildSolution_unique hv hf hr1 hr2 t ⟨ht.1, le_min ht.2 htT'.2⟩
  have hIco : IsMildSolutionOnIco v hv f t₀ Tstar ν μ := by
    refine ⟨hTstar_gt_t₀, fun T hTgt hTlt ↦ ?_⟩
    obtain ⟨_, μT, hμT⟩ := hmem_S_of_lt T hTgt hTlt
    exact mildSolutionOn_congr hv hTgt.le hμT (hμ_agree hTgt hμT)
  have hmax : ∀ T : ℝ, ∀ μ' : ℝ → FortetMourierMeasure (DomainType d k),
      t₀ < T → IsMildSolutionOn v hv f t₀ T ν μ' →
        ENNReal.ofReal T < Tstar ∧ ∀ t ∈ Set.Icc t₀ T, μ' t = μ t := fun T μ' hTgt hμ' ↦
    ⟨hS_lt_Tstar T ⟨hTgt, μ', hμ'⟩, hμ_agree hTgt hμ'⟩
  have hblow : Tstar = ⊤ ∨
      Filter.Tendsto (fun t ↦ (μ t).tvNorm) (𝓝[<] Tstar.toReal) Filter.atTop := by
    by_cases htop : Tstar = ⊤
    · exact Or.inl htop
    right
    by_contra hnot
    rw [Filter.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨R₀, hR₀⟩ := hnot
    let R : ℝ := max R₀ 1
    let T₀ : ℝ := Tstar.toReal
    have hTstar_eq : ENNReal.ofReal T₀ = Tstar := ENNReal.ofReal_toReal htop
    have ht₀_lt_T₀ : t₀ < T₀ := by
      by_contra hle; push Not at hle
      exact (ENNReal.ofReal_le_ofReal hle).not_gt (hTstar_eq.symm ▸ hTstar_gt_t₀)
    obtain ⟨τ, hτ, K, -, hcontr⟩ :=
      exists_picardOp_contracting hv hf (t₀ := t₀) (T₀ := T₀) (R := R) (δ := 1) zero_lt_one
    have hmem_nhds : Set.Ioo (max t₀ (T₀ - τ / 2)) T₀ ∈ 𝓝[<] T₀ :=
      Ioo_mem_nhdsLT (max_lt ht₀_lt_T₀ (by linarith))
    obtain ⟨t₁, htv₁, ht₁⟩ := (hR₀.and_eventually hmem_nhds).exists
    have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_lt (le_max_left _ _) ht₁.1
    have ht₁_lt_T₀ : t₁ < T₀ := ht₁.2
    have ht₁_gt : T₀ - τ / 2 < t₁ := lt_of_le_of_lt (le_max_right _ _) ht₁.1
    have ht₁_lt_Tstar : ENNReal.ofReal t₁ < Tstar := by
      rw [← hTstar_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ht₀ ht₀_lt_T₀)).mpr ht₁_lt_T₀
    have hμ_t₁ : IsMildSolutionOn v hv f t₀ t₁ ν μ := hIco.2 t₁ ht₀_lt_t₁ ht₁_lt_Tstar
    obtain ⟨hmap, hc⟩ := hcontr t₁ ⟨ht₀_lt_t₁.le, ht₁_lt_T₀.le⟩ (μ t₁)
      (htv₁.le.trans (le_max_left R₀ 1))
    obtain ⟨μ_fp, -, -, hμ_ext, -, -⟩ :=
      existsUnique_mildSolutionOn_picard hv hf hτ.le zero_le_one hmap hc
    have hglued := mildSolutionOn_concat hv hf ht₀_lt_t₁.le (by linarith) hμ_t₁ hμ_ext
    have hlt_Tstar := (hmax (t₁ + τ) _ (by linarith) hglued).1
    have hT₀_lt : T₀ < t₁ + τ := by linarith
    have hgt_Tstar : Tstar < ENNReal.ofReal (t₁ + τ) := by
      rw [← hTstar_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hT₀_lt
    exact lt_asymm hlt_Tstar hgt_Tstar
  refine ⟨Tstar, μ, hIco, hmax, hblow, fun T hTgt _ R _ ↦ ?_⟩
  obtain ⟨ω, hω, hbound⟩ := mildSolution_fmNorm_sub_le hv hf (R := R) hTgt.le
  refine ⟨ω, hω, fun h₁ h₂ hR t ht ↦ ⟨hbound h₁ h₂ hR t ht, (hbound h₁ h₂ hR t ht).trans ?_⟩⟩
  gcongr; linarith

/-- **Remark 2.9 (local Picard representation along a maximal mild solution)**: at every time `t'`
in the domain of a maximal mild solution `μ` on `[t₀, Tstar)` and every `δ > 0`, there exists
`τ > 0` with `ENNReal.ofReal (t' + τ) < Tstar` such that the Picard iterates starting from
`t ↦ P^v_{t',t} (μ t')` converge uniformly in Fortet–Mourier norm on `[t', t' + τ]` to `μ`. -/
theorem exists_picardIterate_of_isMildSolutionOnIco {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {Tstar : ℝ≥0∞}
    {ν : FortetMourierMeasure (DomainType d k)} {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ : IsMildSolutionOnIco v hv f t₀ Tstar ν μ)
    {t' δ : ℝ} (ht'₁ : t₀ ≤ t') (ht'₂ : ENNReal.ofReal t' < Tstar) (hδ : 0 < δ) :
    ∃ τ : ℝ, ∃ htau : 0 < τ, ENNReal.ofReal (t' + τ) < Tstar ∧
      TendstoUniformlyOn
        (fun n t ↦ picardExtend htau.le
          ((picardOp v hv f t' τ htau.le (μ t'))^[n] (picardInit v hv t' τ (μ t'))) t)
        μ atTop (Set.Icc t' (t' + τ)) := by
  obtain ⟨T₁, hT₁_gt, hT₁_lt⟩ : ∃ T₁ : ℝ, t' < T₁ ∧ ENNReal.ofReal T₁ < Tstar := by
    rcases eq_or_ne Tstar ⊤ with rfl | htop
    · exact ⟨t' + 1, by linarith, ENNReal.ofReal_lt_top⟩
    · have ht'_lt : t' < Tstar.toReal := by
        by_contra hle; push Not at hle
        exact (ENNReal.ofReal_le_ofReal hle).not_gt ((ENNReal.ofReal_toReal htop).symm ▸ ht'₂)
      have hT_pos : 0 < Tstar.toReal := by linarith
      refine ⟨(t' + Tstar.toReal) / 2, by linarith, ?_⟩
      conv_rhs => rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr (by linarith)
  obtain ⟨τ, htau, htau_le, K, -, hcontr⟩ :=
    exists_picardOp_contracting_le hv hf (t₀ := t') (T₀ := t') (R := (μ t').tvNorm)
      hδ (half_pos (sub_pos.mpr hT₁_gt))
  have hT_lt : ENNReal.ofReal (t' + τ) < Tstar :=
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)).trans hT₁_lt
  obtain ⟨hmap, hc⟩ := hcontr t' (Set.left_mem_Icc.mpr le_rfl) (μ t') le_rfl
  have hmild_sub : IsMildSolutionOn v hv f t' (t' + τ) (μ t') μ :=
    mildSolutionOn_restrict hv hf ht'₁ (by linarith) le_rfl
      (hμ.2 (t' + τ) (by linarith) hT_lt)
  exact ⟨τ, htau, hT_lt,
    tendsto_picardIterate_mildSolution hv hf htau.le hδ.le hmap hc hmild_sub⟩

end Papers.arxiv_2501_18026

end
