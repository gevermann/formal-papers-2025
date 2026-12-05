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

import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Equivalence of Mild Solutions by Operator Dilation and Local Contractive Partitions

Formalizes the operator-dilation equivalence for mild solutions of semilinear measure transport,
its scalar specialization, the $B$-dilated Picard operator on bounded continuous measure paths,
and the existence of contractive equidistant subinterval partitions matching a reference mild
solution, under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_18026

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

section AuxiliaryHelpers

private theorem norm_clm_pow_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E) (j : ℕ) (x : E) : ‖(B ^ j) x‖ ≤ ‖B‖ ^ j * ‖x‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, pow_succ']
    exact (B.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left ih (norm_nonneg B)).trans_eq (mul_assoc _ _ _).symm)

private theorem flowMarkov_commute_opExp_neg {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k)}
    {t₀ T s t : ℝ} (hcomm : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T →
      (flowMarkov v hv s t).comp B = B.comp (flowMarkov v hv s t))
    (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ≤ T) (r : ℝ) :
    (flowMarkov v hv s t).comp (FortetMourierMeasure.opExp (-B) r) =
      (FortetMourierMeasure.opExp (-B) r).comp (flowMarkov v hv s t) :=
  FortetMourierMeasure.opExp_commute_op (-B) (flowMarkov v hv s t)
    (by rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, hcomm s t hs hst ht]) r

private theorem continuousOn_opExp_comp {X α : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace α] {A : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X}
    {r : α → ℝ} {μ : α → FortetMourierMeasure X} {s : Set α}
    (hr : ContinuousOn r s) (hμ : ContinuousOn μ s) :
    ContinuousOn (fun x ↦ FortetMourierMeasure.opExp A (r x) (μ x)) s :=
  (FortetMourierMeasure.continuous_opExp_uncurry A).comp_continuousOn (hr.prodMk hμ)

private theorem opNorm_opExp_neg_sub_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X)
    {s t : ℝ} (L : ℝ) (hst : s ≤ t) (htL : t - s ≤ L) :
    ‖FortetMourierMeasure.opExp (-B) (t - s)‖ ≤ Real.exp (L * ‖B‖) :=
  (FortetMourierMeasure.opNorm_opExp_le (-B) (t - s)).trans <| by
    rw [norm_neg, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right htL (norm_nonneg B))

private theorem tvNorm_opExp_neg_sub_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (B : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X)
    {s t : ℝ} (L : ℝ) (hst : s ≤ t) (htL : t - s ≤ L) (μ : FortetMourierMeasure X) :
    (FortetMourierMeasure.opExp (-B) (t - s) μ).tvNorm ≤
      Real.exp (L * ‖FortetMourierMeasure.toRadonCLM (-B)‖) * μ.tvNorm :=
  (FortetMourierMeasure.tvNorm_opExp_le (-B) (t - s) μ).trans <| by
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right htL (norm_nonneg _))) μ.tvNorm_nonneg

private theorem norm_opExp_sub_self_le {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (A : FortetMourierMeasure X →L[ℝ] FortetMourierMeasure X) (h : ℝ)
    (μ : FortetMourierMeasure X) :
    ‖FortetMourierMeasure.opExp A h μ - μ‖ ≤ |h| * ‖A‖ * Real.exp (|h| * ‖A‖) * ‖μ‖ := by
  have hbound : ∀ u ∈ Set.uIcc 0 h,
      ‖A (FortetMourierMeasure.opExp A u μ)‖ ≤ ‖A‖ * Real.exp (|h| * ‖A‖) * ‖μ‖ := fun u hu ↦ by
    have hu_abs : |u| ≤ |h| := by
      rcases Set.mem_uIcc.mp hu with ⟨h0u, huh⟩ | ⟨hhu, hu0⟩
      · rwa [abs_of_nonneg h0u, abs_of_nonneg (h0u.trans huh)]
      · rw [abs_of_nonpos hu0, abs_of_nonpos (hhu.trans hu0)]; linarith
    refine (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ((FortetMourierMeasure.opExp A u
      |>.le_opNorm μ).trans (mul_le_mul_of_nonneg_right ((FortetMourierMeasure.opNorm_opExp_le A
      u).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu_abs (norm_nonneg A))))
      (norm_nonneg μ))) (norm_nonneg A)).trans_eq (by ring))
  have hmv := (convex_uIcc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (FortetMourierMeasure.hasDerivAt_opExp A μ u).hasDerivWithinAt)
    hbound Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [FortetMourierMeasure.opExp_zero, ContinuousLinearMap.id_apply, sub_zero,
    Real.norm_eq_abs] at hmv
  exact hmv.trans_eq (by ring)

private theorem integral_Ioc_sub_pow_div_factorial {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    ∫ s in Set.Ioc a b, (b - s) ^ n / (n.factorial : ℝ) =
      (b - a) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hF : ∀ s ∈ Set.uIcc a b, HasDerivAt
      (fun s ↦ -((b - s) ^ (n + 1) / ((n + 1).factorial : ℝ)))
      ((b - s) ^ n / (n.factorial : ℝ)) s := fun s _ ↦ by
    have h2 : HasDerivAt (fun x : ℝ ↦ (b - x) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (b - s) ^ n * (-1)) s :=
      (hasDerivAt_pow (n + 1) (b - s)).comp s ((hasDerivAt_id s).const_sub b)
    refine ((h2.div_const _).neg).congr_deriv ?_
    rw [Nat.factorial_succ]; push_cast
    rw [mul_neg, mul_one, neg_div, neg_neg, mul_div_mul_left _ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((((continuous_const.sub continuous_id).pow n).div_const _).intervalIntegrable a b)

private theorem continuousOn_reaction_comp {d : ℕ} {k : DomainKind}
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) {a b : ℝ} {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ : ContinuousOn μ (Set.Icc a b)) : ContinuousOn (fun s ↦ f s.toNNReal (μ s)) (Set.Icc a b) :=
  hf.1.comp_continuousOn (continuous_real_toNNReal.continuousOn.prodMk hμ)

private theorem continuousOn_reaction_add_clm {d : ℕ} {k : DomainKind}
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f)
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    {a b : ℝ} {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ : ContinuousOn μ (Set.Icc a b)) :
    ContinuousOn (fun s ↦ f s.toNNReal (μ s) + B (μ s)) (Set.Icc a b) :=
  (continuousOn_reaction_comp hf hμ).add (B.continuous.comp_continuousOn hμ)

private theorem tvNorm_reaction_add_clm_le {d : ℕ} {k : DomainKind}
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f)
    {B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k)}
    {C_B R₀ s : ℝ} (hCB0 : 0 ≤ C_B) (hCB : ∀ m, (B m).tvNorm ≤ C_B * m.tvNorm)
    {m : FortetMourierMeasure (DomainType d k)} (hm : m.tvNorm ≤ R₀) :
    (f s.toNNReal m + B m).tvNorm ≤ reactionTVBound f hf.2.2 R₀ + C_B * R₀ :=
  (FortetMourierMeasure.tvNorm_add_le _ _).trans (add_le_add (tvNorm_le_reactionTVBound hf.2.2 hm)
    ((hCB m).trans (mul_le_mul_of_nonneg_left hm hCB0)))

private theorem continuousOn_dilated_integrand {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    {a b : ℝ} (t : ℝ) {σ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hσ : ContinuousOn σ (Set.Icc a b)) :
    ContinuousOn (fun s ↦ FortetMourierMeasure.opExp (-B) (t - s) (flowMarkov v hv s t (σ s)))
      (Set.Icc a b) :=
  continuousOn_opExp_comp (continuousOn_const.sub continuousOn_id)
    (continuousOn_flowMarkov_comp hv continuousOn_id continuousOn_const hσ)

private theorem integrable_tvNorm_dilated_integrand {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    {a b M t : ℝ} {σ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hσ_cont : ContinuousOn σ (Set.Icc a b))
    (hσ_bdd : ∀ s ∈ Set.Icc a b, (σ s).tvNorm ≤ M) (ht : t ∈ Set.Icc a b) :
    Integrable
      (fun s ↦ (FortetMourierMeasure.opExp (-B) (t - s) (flowMarkov v hv s t (σ s))).tvNorm)
      (volume.restrict (Set.Ioc a t)) := by
  refine integrable_tvNorm_of_continuousOn_Icc_bdd
    (M := Real.exp ((b - a) * ‖FortetMourierMeasure.toRadonCLM (-B)‖) * max M 0)
    (continuousOn_dilated_integrand hv B t (hσ_cont.mono (Set.Icc_subset_Icc le_rfl ht.2)))
    fun s hs ↦ ?_
  refine (tvNorm_opExp_neg_sub_le B (b - a) hs.2 (by linarith [hs.1, ht.2]) _).trans ?_
  rw [tvNorm_flowMarkov_eq]
  exact mul_le_mul_of_nonneg_left ((hσ_bdd s ⟨hs.1.le, hs.2.trans ht.2⟩).trans (le_max_left M 0))
    (Real.exp_pos _).le

private theorem aestronglyMeasurable_dilated_integrand {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    {a b t : ℝ} {σ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hσ_cont : ContinuousOn σ (Set.Icc a b)) (ht : t ∈ Set.Icc a b) :
    AEStronglyMeasurable (fun s ↦ FortetMourierMeasure.toCompletionₗᵢ
        (FortetMourierMeasure.opExp (-B) (t - s) (flowMarkov v hv s t (σ s))))
      (volume.restrict (Set.Ioc a t)) :=
  aestronglyMeasurable_toCompletion_of_continuousOn_Icc
    (continuousOn_dilated_integrand hv B t (hσ_cont.mono (Set.Icc_subset_Icc le_rfl ht.2)))

private theorem integrable_norm_sub_measureBochner {S S' : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace S'] (ν : Measure S')
    {f₁ f₂ : S' → FortetMourierMeasure S}
    (hm₁ : AEStronglyMeasurable (fun s ↦ FortetMourierMeasure.toCompletionₗᵢ (f₁ s)) ν)
    (hi₁ : Integrable (fun s ↦ (f₁ s).tvNorm) ν)
    (hm₂ : AEStronglyMeasurable (fun s ↦ FortetMourierMeasure.toCompletionₗᵢ (f₂ s)) ν)
    (hi₂ : Integrable (fun s ↦ (f₂ s).tvNorm) ν) : Integrable (fun s ↦ ‖f₁ s - f₂ s‖) ν :=
  ((integrable_norm_of_integrable_tvNorm _ hm₁ hi₁).add
    (integrable_norm_of_integrable_tvNorm _ hm₂ hi₂)).mono'
    ((hm₁.sub hm₂).norm.congr (Eventually.of_forall fun s ↦ by
      dsimp only [Pi.sub_apply]; rw [← map_sub, FortetMourierMeasure.toCompletionₗᵢ.norm_map]))
    (Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact norm_sub_le _ _)

private theorem measureBochnerIntegral_scalar_smul_props {S : Type*} [MetricSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {a b M : ℝ} {φ : ℝ → ℝ} {h : ℝ → FortetMourierMeasure S}
    (hφ : ContinuousOn φ (Set.Icc a b)) (hh_cont : ContinuousOn h (Set.Icc a b))
    (hh_bdd : ∀ s ∈ Set.Icc a b, (h s).tvNorm ≤ M) :
    AEStronglyMeasurable (fun s ↦ FortetMourierMeasure.toCompletionₗᵢ (φ s • h s))
      (volume.restrict (Set.Ioc a b)) ∧
    Integrable (fun s ↦ (φ s • h s).tvNorm) (volume.restrict (Set.Ioc a b)) := by
  have hcont : ContinuousOn (fun s ↦ φ s • h s) (Set.Icc a b) := hφ.smul hh_cont
  refine ⟨aestronglyMeasurable_toCompletion_of_continuousOn_Icc hcont, ?_⟩
  rcases lt_or_ge b a with hba | _
  · rw [Set.Ioc_eq_empty (not_lt.mpr hba.le), Measure.restrict_empty]; exact integrable_zero_measure
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  refine integrable_tvNorm_of_continuousOn_Icc_bdd hcont (M := max C 0 * max M 0) fun s hs ↦ ?_
  have hscc := Set.Ioc_subset_Icc_self hs
  rw [FortetMourierMeasure.tvNorm_smul]
  exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hC s hscc : |φ s| ≤ C).trans
    (le_max_left C 0)) ((hh_bdd s hscc).trans (le_max_left M 0)) (h s).tvNorm_nonneg
    (le_max_right C 0)

private theorem tvNorm_measureBochnerIntegral_Ioc_le {S : Type*} [MetricSpace S]
    [CompleteSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {a b M t : ℝ} {h : ℝ → FortetMourierMeasure S}
    (hh_cont : ContinuousOn h (Set.Icc a b)) (hh_bdd : ∀ s ∈ Set.Icc a b, (h s).tvNorm ≤ M)
    (ht : t ∈ Set.Icc a b) :
    (measureBochnerIntegral (volume.restrict (Set.Ioc a t)) h).tvNorm ≤ max M 0 * (b - a) := by
  have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl ht.2
  have hi := integrable_tvNorm_of_continuousOn_Icc_bdd (hh_cont.mono hsub)
    fun s hs ↦ hh_bdd s (hsub (Set.Ioc_subset_Icc_self hs))
  refine (tvNorm_measureBochnerIntegral_le _ _).trans ((setIntegral_mono_on (g := fun _ ↦ max M 0)
    hi (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
    fun s hs ↦ (hh_bdd s (hsub (Set.Ioc_subset_Icc_self hs))).trans (le_max_left M 0)).trans ?_)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht.1, mul_comm]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (le_max_right M 0)

private theorem velocityFlowLipBound_mono {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    {a b s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
    velocityFlowLipBound v s t ≤ velocityFlowLipBound v a b := by
  have hab : a ≤ b := hs.1.trans (hst.trans ht.2)
  rw [← velocityFlowLipBoundAny_of_le v hst, ← velocityFlowLipBoundAny_of_le v hab,
    velocityFlowLipBoundAny_def, Real.exp_le_exp, min_eq_left hst, max_eq_right hst,
    min_eq_left hab, max_eq_right hab]
  exact intervalIntegral.integral_mono_interval hs.1 hst ht.2
    (Eventually.of_forall fun τ ↦ velocityLipConst_nonneg v hv τ.toNNReal)
    (((continuous_velocityLipConst v hv).comp continuous_real_toNNReal).intervalIntegrable a b)

end AuxiliaryHelpers

/-! ## Section 1: Continuity of the Dilated Duhamel Integral -/

/-- Continuity on `[a, b]` of the $B$-dilated Duhamel Bochner integral
`t ↦ ∫_{Ioc a t} opExp (-B) (t - s) (flowMarkov v hv s t (σ s)) ds`. -/
theorem continuousOn_measureBochnerIntegral_dilated {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    {a b M : ℝ} {σ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hσ_cont : ContinuousOn σ (Set.Icc a b))
    (hσ_bdd : ∀ s ∈ Set.Icc a b, (σ s).tvNorm ≤ M) :
    ContinuousOn (fun t ↦ measureBochnerIntegral (volume.restrict (Set.Ioc a t))
      (fun s ↦ FortetMourierMeasure.opExp (-B) (t - s) (flowMarkov v hv s t (σ s))))
      (Set.Icc a b) := by
  rcases lt_or_ge b a with hba | _
  · rw [Set.Icc_eq_empty (not_le.mpr hba)]; exact continuousOn_empty _
  have hbdd_S : BddAbove ((fun r : ℝ ↦ velocitySupNorm v r.toNNReal) '' Set.Icc a b) :=
    (isCompact_Icc.image ((continuous_velocitySupNorm v hv).comp
      continuous_real_toNNReal)).bddAbove
  let V_sup : ℝ := max (sSup ((fun r : ℝ ↦ velocitySupNorm v r.toNNReal) '' Set.Icc a b)) 0
  have hV_sup : ∀ r ∈ Set.Icc a b, velocitySupNorm v r.toNNReal ≤ V_sup := fun r hr ↦
    (le_csSup hbdd_S ⟨r, hr, rfl⟩).trans (le_max_left _ _)
  let M₀ : ℝ := max M 0; let E_op : ℝ := Real.exp ((b - a) * ‖B‖)
  let C₁ : ℝ := E_op * (‖B‖ * E_op * M₀ + V_sup * M₀); let K_lip : ℝ := (b - a) * C₁ + E_op * M₀
  let F : ℝ → ℝ → FortetMourierMeasure (DomainType d k) := fun t s ↦
    FortetMourierMeasure.opExp (-B) (t - s) (flowMarkov v hv s t (σ s))
  let I : ℝ → FortetMourierMeasure (DomainType d k) := fun t ↦
    measureBochnerIntegral (volume.restrict (Set.Ioc a t)) (F t)
  have hlip_le : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b → t₁ ≤ t₂ →
      ‖I t₂ - I t₁‖ ≤ K_lip * |t₂ - t₁| := fun {t₁ t₂} ht₁ ht₂ ht₁₂ ↦ by
    have hm₂ := aestronglyMeasurable_dilated_integrand hv B hσ_cont ht₂
    have hi₂ := integrable_tvNorm_dilated_integrand hv B hσ_cont hσ_bdd ht₂
    have hm₁ := aestronglyMeasurable_dilated_integrand hv B hσ_cont ht₁
    have hi₁ := integrable_tvNorm_dilated_integrand hv B hσ_cont hσ_bdd ht₁
    have hsm := hm₂.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht₁₂) le_rfl)
    have hsi := hi₂.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht₁₂) le_rfl)
    have hfm_le : ∀ {s t : ℝ}, s ∈ Set.Icc a b → ‖flowMarkov v hv s t (σ s)‖ ≤ M₀ := fun hs ↦
      ((FortetMourierMeasure.norm_le_tvNorm _).trans_eq (tvNorm_flowMarkov_eq _ _ _ _ _)).trans
        ((hσ_bdd _ hs).trans (le_max_left M 0))
    have hpt1 : ∀ s ∈ Set.Ioc a t₁, ‖F t₂ s - F t₁ s‖ ≤ C₁ * |t₂ - t₁| := fun s hs ↦ by
      have hsab : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.trans ht₁.2⟩
      have hdecomp : F t₂ s - F t₁ s = FortetMourierMeasure.opExp (-B) (t₁ - s)
          ((FortetMourierMeasure.opExp (-B) (t₂ - t₁) (flowMarkov v hv s t₂ (σ s)) -
            flowMarkov v hv s t₂ (σ s)) +
            (flowMarkov v hv s t₂ (σ s) - flowMarkov v hv s t₁ (σ s))) := by
        simp only [F, show t₂ - s = (t₁ - s) + (t₂ - t₁) by ring,
          FortetMourierMeasure.opExp_add, ContinuousLinearMap.comp_apply, map_add, map_sub]; abel
      have hA : ‖FortetMourierMeasure.opExp (-B) (t₂ - t₁) (flowMarkov v hv s t₂ (σ s)) -
            flowMarkov v hv s t₂ (σ s)‖ ≤ |t₂ - t₁| * ‖B‖ * E_op * M₀ := by
        have h := norm_opExp_sub_self_le (-B) (t₂ - t₁) (flowMarkov v hv s t₂ (σ s))
        rw [norm_neg] at h
        have ht₂₁ : |t₂ - t₁| ≤ b - a := by
          rw [abs_of_nonneg (sub_nonneg.mpr ht₁₂)]; linarith [ht₁.1, ht₂.2]
        exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right ht₂₁ (norm_nonneg B))) (by positivity))
          (hfm_le hsab) (norm_nonneg _) (by positivity))
      have hB : ‖flowMarkov v hv s t₂ (σ s) - flowMarkov v hv s t₁ (σ s)‖ ≤
          V_sup * M₀ * |t₂ - t₁| := by
        rw [← flowMarkov_comp_apply v hv s t₁ t₂ (σ s)]
        have h1 := norm_flowMarkov_sub_self_le hv t₁ t₂ (flowMarkov v hv s t₁ (σ s))
        rw [tvNorm_flowMarkov_eq] at h1
        have hint_sup : ∫ τ in min t₁ t₂..max t₁ t₂, velocitySupNorm v τ.toNNReal ≤
            V_sup * |t₂ - t₁| :=
          (intervalIntegral.integral_mono_on min_le_max (((continuous_velocitySupNorm v hv).comp
            continuous_real_toNNReal).intervalIntegrable _ _) intervalIntegrable_const fun τ hτ ↦
            hV_sup τ (Set.Icc_subset_Icc (le_min ht₁.1 ht₂.1) (max_le ht₁.2 ht₂.2) hτ)).trans_eq
            (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm, max_sub_min_eq_abs,
              abs_sub_comm])
        exact (h1.trans (mul_le_mul_of_nonneg_right hint_sup (σ s).tvNorm_nonneg)).trans
          ((mul_le_mul_of_nonneg_left ((hσ_bdd s hsab).trans (le_max_left M 0))
            (by positivity)).trans_eq (by ring))
      rw [hdecomp]
      refine ((FortetMourierMeasure.opExp (-B) (t₁ - s)).le_opNorm _).trans
        ((mul_le_mul (opNorm_opExp_neg_sub_le B (b - a) hs.2 (by linarith [hs.1, ht₁.2]))
          ((norm_add_le _ _).trans (add_le_add hA hB)) (norm_nonneg _)
          (Real.exp_pos _).le).trans_eq (by simp only [C₁]; ring))
    have hterm1 : ‖measureBochnerIntegral (volume.restrict (Set.Ioc a t₁)) (F t₂) - I t₁‖ ≤
        (b - a) * C₁ * |t₂ - t₁| := by
      refine (norm_measureBochnerIntegral_sub_le _ hsm hsi hm₁ hi₁).trans
        ((setIntegral_mono_on (g := fun _ ↦ C₁ * |t₂ - t₁|)
          (integrable_norm_sub_measureBochner (volume.restrict (Set.Ioc a t₁)) hsm hsi hm₁ hi₁)
          (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc hpt1).trans ?_)
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht₁.1]
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_right ht₁.2 a) (by positivity)).trans_eq
        (by ring)
    have hterm2 : ‖measureBochnerIntegral (volume.restrict (Set.Ioc t₁ t₂)) (F t₂)‖ ≤
        E_op * M₀ * |t₂ - t₁| := by
      refine (norm_measureBochnerIntegral_le _ _).trans ((setIntegral_mono_on
        (g := fun _ ↦ E_op * M₀) ((integrable_norm_of_integrable_tvNorm _ hm₂ hi₂).mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Ioc_left ht₁.1) le_rfl))
        (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun s hs ↦ ?_).trans_eq ?_)
      · have hsab : s ∈ Set.Icc a b := ⟨ht₁.1.trans hs.1.le, hs.2.trans ht₂.2⟩
        exact ((FortetMourierMeasure.opExp (-B) (t₂ - s)).le_opNorm _).trans
          (mul_le_mul (opNorm_opExp_neg_sub_le B (b - a) hs.2 (by linarith [hsab.1, ht₂.2]))
            (hfm_le hsab) (norm_nonneg _) (Real.exp_pos _).le)
      · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht₁₂,
          abs_of_nonneg (sub_nonneg.mpr ht₁₂), mul_comm]
    rw [show I t₂ - I t₁ = (measureBochnerIntegral (volume.restrict (Set.Ioc a t₁)) (F t₂) - I t₁) +
        measureBochnerIntegral (volume.restrict (Set.Ioc t₁ t₂)) (F t₂) from by
      change measureBochnerIntegral (volume.restrict (Set.Ioc a t₂)) (F t₂) - I t₁ = _
      rw [measureBochnerIntegral_Ioc_add (volume : Measure ℝ) ht₁.1 ht₁₂ hm₂ hi₂]; abel]
    exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by simp only [K_lip]; ring))
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨K_lip, by positivity⟩)
    fun t₁ ht₁ t₂ ht₂ ↦ ?_).continuousOn
  rw [dist_eq_norm, Real.dist_eq]; change ‖I t₁ - I t₂‖ ≤ K_lip * |t₁ - t₂|
  rcases le_total t₁ t₂ with h | h
  · rw [norm_sub_rev, abs_sub_comm]; exact hlip_le ht₁ ht₂ h
  · exact hlip_le ht₂ ht₁ h

section FubiniAndEquivalence

private theorem measureBochnerIntegral_Ioc_continuousOn_of_bdd {S : Type*} [MetricSpace S]
    [CompleteSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {a b M : ℝ} {h : ℝ → FortetMourierMeasure S}
    (hh_cont : ContinuousOn h (Set.Icc a b)) (hh_bdd : ∀ s ∈ Set.Icc a b, (h s).tvNorm ≤ M) :
    ContinuousOn (fun t ↦ measureBochnerIntegral (volume.restrict (Set.Ioc a t)) h)
      (Set.Icc a b) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨max M 0, le_max_right M 0⟩)
    fun t₁ ht₁ t₂ ht₂ ↦ ?_).continuousOn
  have hle : ∀ {u₁ u₂ : ℝ}, u₁ ∈ Set.Icc a b → u₂ ∈ Set.Icc a b → u₁ ≤ u₂ →
      ‖measureBochnerIntegral (volume.restrict (Set.Ioc a u₂)) h -
        measureBochnerIntegral (volume.restrict (Set.Ioc a u₁)) h‖ ≤ max M 0 * |u₂ - u₁| :=
    fun {u₁ u₂} hu₁ hu₂ hu₁₂ ↦ by
      have hm := aestronglyMeasurable_toCompletion_of_continuousOn_Icc
        (hh_cont.mono (Set.Icc_subset_Icc le_rfl hu₂.2))
      have hi := integrable_tvNorm_of_continuousOn_Icc_bdd
        (hh_cont.mono (Set.Icc_subset_Icc le_rfl hu₂.2)) fun s hs ↦
          hh_bdd s ⟨hs.1.le, hs.2.trans hu₂.2⟩
      rw [measureBochnerIntegral_Ioc_add (volume : Measure ℝ) hu₁.1 hu₁₂ hm hi, add_sub_cancel_left]
      exact (norm_measureBochnerIntegral_le _ _).trans ((setIntegral_mono_on (g := fun _ ↦ max M 0)
        ((integrable_norm_of_integrable_tvNorm _ hm hi).mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Ioc_left hu₁.1) le_rfl))
        (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun s hs ↦
          (FortetMourierMeasure.norm_le_tvNorm _).trans
            ((hh_bdd s ⟨hu₁.1.trans hs.1.le, hs.2.trans hu₂.2⟩).trans (le_max_left M 0))).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hu₁₂,
          abs_of_nonneg (sub_nonneg.mpr hu₁₂), mul_comm]))
  rw [dist_eq_norm, Real.dist_eq]
  rcases le_total t₁ t₂ with h12 | h21
  · rw [norm_sub_rev, abs_sub_comm]; exact hle ht₁ ht₂ h12
  · exact hle ht₂ ht₁ h21

private theorem measureBochnerIntegral_iterated_Ioc {d : ℕ} {k : DomainKind}
    {t₀ t M : ℝ} (ht : t₀ ≤ t) (n : ℕ) {h : ℝ → FortetMourierMeasure (DomainType d k)}
    (hh_cont : ContinuousOn h (Set.Icc t₀ t)) (hh_bdd : ∀ s ∈ Set.Icc t₀ t, (h s).tvNorm ≤ M) :
    measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
        (fun s ↦ ((t - s) ^ n / (n.factorial : ℝ)) •
          measureBochnerIntegral (volume.restrict (Set.Ioc t₀ s)) h) =
      measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
        (fun σ ↦ ((t - σ) ^ (n + 1) / ((n + 1).factorial : ℝ)) • h σ) := by
  let c : ℝ → ℝ := fun s ↦ (t - s) ^ n / (n.factorial : ℝ)
  have hc_cont : Continuous c := ((continuous_const.sub continuous_id).pow n).div_const _
  have hc_bdd : ∀ s ∈ Set.Icc t₀ t, |c s| ≤ (t - t₀) ^ n / (n.factorial : ℝ) := fun s hs ↦ by
    dsimp [c]
    rw [abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) _) (Nat.cast_nonneg _))]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hs.2) (sub_le_sub_left hs.1 t) n) (Nat.cast_nonneg _)
  have hL_props := measureBochnerIntegral_scalar_smul_props hc_cont.continuousOn
    (measureBochnerIntegral_Ioc_continuousOn_of_bdd hh_cont hh_bdd)
    fun s hs ↦ tvNorm_measureBochnerIntegral_Ioc_le hh_cont hh_bdd hs
  have hR_props := measureBochnerIntegral_scalar_smul_props
    (φ := fun s ↦ (t - s) ^ (n + 1) / ((n + 1).factorial : ℝ))
    (((continuous_const.sub continuous_id).pow (n + 1)).div_const _).continuousOn hh_cont hh_bdd
  apply FortetMourierMeasure.toCompletionₗᵢ.injective
  rw [toCompletionₗᵢ_measureBochnerIntegral _ hL_props.1 hL_props.2,
    toCompletionₗᵢ_measureBochnerIntegral _ hR_props.1 hR_props.2]
  let μ : Measure ℝ := volume.restrict (Set.Ioc t₀ t)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let g := fun σ ↦ FortetMourierMeasure.toCompletionₗᵢ (h σ)
  let H := fun s σ ↦ if σ ≤ s then c s • g σ else 0
  have hH_aem : AEStronglyMeasurable (Function.uncurry H) (μ.prod μ) := by
    rw [show Function.uncurry H = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p : ℝ × ℝ ↦ c p.1 • g p.2)
      from by ext ⟨s, σ⟩; simp [H, Set.indicator_apply]]
    exact ((hc_cont.comp continuous_fst).aestronglyMeasurable.smul
      ((aestronglyMeasurable_toCompletion_of_continuousOn_Icc hh_cont).comp_snd (μ := μ))
      ).indicator (isClosed_le continuous_snd continuous_fst).measurableSet
  have hH_int : Integrable (Function.uncurry H) (μ.prod μ) := by
    refine Integrable.of_bound hH_aem (((t - t₀) ^ n / (n.factorial : ℝ)) * max M 0) ?_
    rw [show μ.prod μ = (volume.prod volume).restrict (Set.Ioc t₀ t ×ˢ Set.Ioc t₀ t) from by
      simp [μ, Measure.prod_restrict]]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with ⟨s, σ⟩ hmem
    dsimp [H]; split_ifs
    · rw [norm_smul, Real.norm_eq_abs, FortetMourierMeasure.toCompletionₗᵢ.norm_map]
      exact mul_le_mul (hc_bdd s (Set.Ioc_subset_Icc_self hmem.1))
        ((FortetMourierMeasure.norm_le_tvNorm _).trans
          ((hh_bdd σ (Set.Ioc_subset_Icc_self hmem.2)).trans (le_max_left M 0)))
        (norm_nonneg _) (div_nonneg (pow_nonneg (sub_nonneg.mpr ht) _) (Nat.cast_nonneg _))
    · simp only [norm_zero]
      exact mul_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr ht) _) (Nat.cast_nonneg _))
        (le_max_right M 0)
  have hL_rew : ∫ s, FortetMourierMeasure.toCompletionₗᵢ
      (c s • measureBochnerIntegral (volume.restrict (Set.Ioc t₀ s)) h) ∂μ =
      ∫ s, ∫ σ, H s σ ∂μ ∂μ := by
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    dsimp only [μ]
    rw [map_smul, toCompletionₗᵢ_measureBochnerIntegral _
        (aestronglyMeasurable_toCompletion_of_continuousOn_Icc
          (hh_cont.mono (Set.Icc_subset_Icc le_rfl hs.2)))
        (integrable_tvNorm_of_continuousOn_Icc_bdd
          (hh_cont.mono (Set.Icc_subset_Icc le_rfl hs.2)) fun σ hσ ↦
            hh_bdd σ ⟨hσ.1.le, hσ.2.trans hs.2⟩), ← integral_smul,
      show (fun σ ↦ H s σ) = (Set.Iic s).indicator (fun σ ↦ c s • g σ) from by
        ext σ; simp [H, Set.indicator_apply],
      setIntegral_indicator measurableSet_Iic,
      show Set.Ioc t₀ t ∩ Set.Iic s = Set.Ioc t₀ s from by
        ext x; exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hs.2⟩, h2⟩⟩,
      integral_smul]
  have hR_rew : ∫ σ, ∫ s, H s σ ∂μ ∂μ = ∫ σ, FortetMourierMeasure.toCompletionₗᵢ
      (((t - σ) ^ (n + 1) / ((n + 1).factorial : ℝ)) • h σ) ∂μ := by
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦ ?_)
    dsimp only [μ]
    rw [show (fun s ↦ H s σ) = (Set.Ici σ).indicator (fun s ↦ c s • g σ) from by
        ext s; simp [H, Set.indicator_apply],
      setIntegral_indicator measurableSet_Ici,
      show Set.Ioc t₀ t ∩ Set.Ici σ = Set.Icc σ t from by
        ext s; exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨hσ.1.trans_le h1, h3⟩, h1⟩⟩,
      integral_Icc_eq_integral_Ioc, integral_smul_const,
      integral_Ioc_sub_pow_div_factorial hσ.2 n, map_smul]
  rw [hL_rew, MeasureTheory.integral_integral_swap hH_int, hR_rew]

private theorem measureBochnerIntegral_add_clm_pull {d : ℕ} {k : DomainKind}
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    (E : ℝ → FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    {t₀ t M₁ M₂ : ℝ} {h₁ h₂ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hE_cont : ContinuousOn (fun s ↦ E s (h₁ s)) (Set.Icc t₀ t))
    (hE_bdd : ∀ s ∈ Set.Icc t₀ t, (E s (h₁ s)).tvNorm ≤ M₁)
    (hEh_cont : ContinuousOn (fun s ↦ E s (h₂ s)) (Set.Icc t₀ t))
    (hEh_bdd : ∀ s ∈ Set.Icc t₀ t, (E s (h₂ s)).tvNorm ≤ M₂)
    (hcomm : ∀ s ∈ Set.Ioc t₀ t, (E s).comp B = B.comp (E s)) :
    measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
        (fun s ↦ E s (h₁ s + B (h₂ s))) =
      measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t)) (fun s ↦ E s (h₁ s)) +
        B (measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t)) (fun s ↦ E s (h₂ s))) := by
  obtain ⟨C_B, hCB0, hCB⟩ := exists_tvNorm_bound_of_clm B
  have hm1 := aestronglyMeasurable_toCompletion_of_continuousOn_Icc hE_cont
  have hi1 := integrable_tvNorm_of_continuousOn_Icc_bdd hE_cont
    fun s hs ↦ hE_bdd s (Set.Ioc_subset_Icc_self hs)
  have hm_h := aestronglyMeasurable_toCompletion_of_continuousOn_Icc hEh_cont
  have hi_h := integrable_tvNorm_of_continuousOn_Icc_bdd hEh_cont
    fun s hs ↦ hEh_bdd s (Set.Ioc_subset_Icc_self hs)
  have hc2 : ContinuousOn (fun s ↦ B (E s (h₂ s))) (Set.Icc t₀ t) :=
    B.continuous.comp_continuousOn hEh_cont
  have hm2 := aestronglyMeasurable_toCompletion_of_continuousOn_Icc hc2
  have hi2 := integrable_tvNorm_of_continuousOn_Icc_bdd hc2 (M := C_B * max M₂ 0) fun s hs ↦
    (hCB _).trans (mul_le_mul_of_nonneg_left
      ((hEh_bdd s (Set.Ioc_subset_Icc_self hs)).trans (le_max_left M₂ 0)) hCB0)
  rw [measureBochnerIntegral_apply_of_clm' _ B hm_h hi_h,
    ← measureBochnerIntegral_add _ hm1 hi1 hm2 hi2]
  refine measureBochnerIntegral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  have h := DFunLike.congr_fun (hcomm s hs) (h₂ s)
  simp only [ContinuousLinearMap.comp_apply] at h
  dsimp only; rw [map_add, h]

private theorem tendsto_pow_smul_opExp_integral {d : ℕ} {k : DomainKind}
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    {t₀ t M : ℝ} (ht : t₀ ≤ t) (c : ℝ) {h : ℝ → FortetMourierMeasure (DomainType d k)}
    (hh_cont : ContinuousOn h (Set.Icc t₀ t)) (hh_bdd : ∀ s ∈ Set.Icc t₀ t, (h s).tvNorm ≤ M) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
        measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
          (fun s ↦ (c ^ j * (t - s) ^ j / (j.factorial : ℝ)) • (B ^ j) (h s)))
      atTop (𝓝 (measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
        (fun s ↦ FortetMourierMeasure.opExp B (c * (t - s)) (h s)))) := by
  let M₀ : ℝ := max M 0
  obtain ⟨C_B, hCB0, hCB⟩ := exists_tvNorm_bound_of_clm B
  have hBpow_tv : ∀ (j : ℕ) (μ : FortetMourierMeasure (DomainType d k)),
      ((B ^ j) μ).tvNorm ≤ C_B ^ j * μ.tvNorm := fun j ↦ by
    induction j with
    | zero => intro μ; simp
    | succ j ih =>
      intro μ; rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, pow_succ]
      exact (ih _).trans
        ((mul_le_mul_of_nonneg_left (hCB μ) (pow_nonneg hCB0 j)).trans_eq (by ring))
  have hsum_props : ∀ j : ℕ,
      AEStronglyMeasurable (fun s ↦ FortetMourierMeasure.toCompletionₗᵢ
        ((c ^ j * (t - s) ^ j / (j.factorial : ℝ)) • (B ^ j) (h s)))
        (volume.restrict (Set.Ioc t₀ t)) ∧
      Integrable (fun s ↦ ((c ^ j * (t - s) ^ j / (j.factorial : ℝ)) • (B ^ j) (h s)).tvNorm)
        (volume.restrict (Set.Ioc t₀ t)) := fun j ↦
    measureBochnerIntegral_scalar_smul_props
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow j)).div_const _).continuousOn
      ((B ^ j).continuous.comp_continuousOn hh_cont) fun s hs ↦ (hBpow_tv j (h s)).trans
        (mul_le_mul_of_nonneg_left ((hh_bdd s hs).trans (le_max_left M 0)) (pow_nonneg hCB0 j))
  have hlim_cont : ContinuousOn
      (fun s ↦ FortetMourierMeasure.opExp B (c * (t - s)) (h s)) (Set.Icc t₀ t) :=
    continuousOn_opExp_comp (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
      hh_cont
  have hlim_meas := aestronglyMeasurable_toCompletion_of_continuousOn_Icc hlim_cont
  have hlim_int : Integrable (fun s ↦ (FortetMourierMeasure.opExp B (c * (t - s)) (h s)).tvNorm)
      (volume.restrict (Set.Ioc t₀ t)) :=
    integrable_tvNorm_of_continuousOn_Icc_bdd
      (M := Real.exp (|c| * (t - t₀) * ‖FortetMourierMeasure.toRadonCLM B‖) * M₀)
      hlim_cont fun s hs ↦ by
        have hcc := Set.Ioc_subset_Icc_self hs
        have hts : |c * (t - s)| ≤ |c| * (t - t₀) := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hcc.2)]
          exact mul_le_mul_of_nonneg_left (sub_le_sub_left hcc.1 t) (abs_nonneg c)
        exact (FortetMourierMeasure.tvNorm_opExp_le B (c * (t - s)) (h s)).trans (mul_le_mul
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hts (norm_nonneg _)))
          ((hh_bdd s hcc).trans (le_max_left M 0)) (h s).tvNorm_nonneg (Real.exp_pos _).le)
  let F : ℕ → ℝ → FortetMourierCompletion (DomainType d k) := fun N s ↦
    FortetMourierMeasure.toCompletionₗᵢ
      (∑ j ∈ Finset.range N, (c ^ j * (t - s) ^ j / (j.factorial : ℝ)) • (B ^ j) (h s))
  have hbound : ∀ N : ℕ, ∀ᵐ s ∂(volume.restrict (Set.Ioc t₀ t)),
      ‖F N s‖ ≤ M₀ * Real.exp (|c| * (t - t₀) * ‖B‖) := fun N ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hcc := Set.Ioc_subset_Icc_self hs
    simp only [F, FortetMourierMeasure.toCompletionₗᵢ.norm_map]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun j ↦ M₀ * ((|c| * (t - t₀) * ‖B‖) ^ j / (j.factorial : ℝ))) fun j _ ↦ ?_).trans ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow,
        abs_of_nonneg (a := (j.factorial : ℝ)) (Nat.cast_nonneg _)]
      have hts : |t - s| ≤ t - t₀ := by rw [abs_of_nonneg (sub_nonneg.mpr hcc.2)]; linarith [hcc.1]
      have hpow : |c| ^ j * |t - s| ^ j / (j.factorial : ℝ) ≤
          |c| ^ j * (t - t₀) ^ j / (j.factorial : ℝ) := by gcongr
      have hB : ‖(B ^ j) (h s)‖ ≤ ‖B‖ ^ j * M₀ := (norm_clm_pow_apply_le B j (h s)).trans
        (mul_le_mul_of_nonneg_left ((FortetMourierMeasure.norm_le_tvNorm _).trans
          ((hh_bdd s hcc).trans (le_max_left M 0))) (pow_nonneg (norm_nonneg B) j))
      exact (mul_le_mul hpow hB (norm_nonneg _) (by positivity)).trans_eq
        (by rw [mul_pow, mul_pow]; ring)
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) N)
        (le_max_right M 0)
  have hpt : ∀ᵐ s ∂(volume.restrict (Set.Ioc t₀ t)), Tendsto (fun N : ℕ ↦ F N s) atTop
      (𝓝 (FortetMourierMeasure.toCompletionₗᵢ
        (FortetMourierMeasure.opExp B (c * (t - s)) (h s)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
    refine ((FortetMourierMeasure.toCompletionₗᵢ.continuous.tendsto _).comp
      (FortetMourierMeasure.tendsto_partialSum_opExp B (c * (t - s)) (h s))).congr fun N ↦ ?_
    simp only [Function.comp_def, F]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [smul_pow, smul_apply, smul_smul, mul_pow]; congr 1; ring
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc t₀ t)) := ⟨by simp⟩
  have hdct := tendsto_integral_of_dominated_convergence
    (fun _ ↦ M₀ * Real.exp (|c| * (t - t₀) * ‖B‖))
    (fun N ↦ by simp only [F, map_sum]; exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      (hsum_props j).1) (integrable_const _) hbound hpt
  rw [← toCompletionₗᵢ_measureBochnerIntegral _ hlim_meas hlim_int] at hdct
  rw [(FortetMourierMeasure.toCompletionₗᵢ
    (X := DomainType d k)).isometry.isEmbedding.tendsto_nhds_iff]
  refine hdct.congr fun N ↦ ?_
  simp only [F, Function.comp_apply, map_sum, MeasureTheory.integral_finsetSum (Finset.range N)
    fun j _ ↦ integrable_toCompletion_of_integrable_tvNorm _ (hsum_props j).1 (hsum_props j).2]
  exact Finset.sum_congr rfl fun j _ ↦
    (toCompletionₗᵢ_measureBochnerIntegral _ (hsum_props j).1 (hsum_props j).2).symm

private theorem tendsto_opExp_rem_zero {d : ℕ} {k : DomainKind}
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    {t₀ t M : ℝ} (ht : t₀ ≤ t) {h : ℝ → FortetMourierMeasure (DomainType d k)}
    (hh_cont : ContinuousOn h (Set.Icc t₀ t)) (hh_bdd : ∀ s ∈ Set.Icc t₀ t, (h s).tvNorm ≤ M) :
    Tendsto (fun n : ℕ ↦ (B ^ (n + 1)) (measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
        (fun s ↦ ((t - s) ^ n / (n.factorial : ℝ)) • h s))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  let M₀ : ℝ := max M 0
  have hnorm_le : ∀ n : ℕ, ‖(B ^ (n + 1)) (measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
        (fun s ↦ ((t - s) ^ n / (n.factorial : ℝ)) • h s))‖ ≤
      M₀ * ((‖B‖ * (t - t₀)) ^ (n + 1) / ((n + 1).factorial : ℝ)) := fun n ↦ by
    have hp := measureBochnerIntegral_scalar_smul_props
      (φ := fun s ↦ (t - s) ^ n / (n.factorial : ℝ))
      (((continuous_const.sub continuous_id).pow n).div_const _).continuousOn hh_cont hh_bdd
    have hnorm_int : ‖measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
          (fun s ↦ ((t - s) ^ n / (n.factorial : ℝ)) • h s)‖ ≤
        M₀ * ((t - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
      refine (norm_measureBochnerIntegral_le _ _).trans ((setIntegral_mono_on
        (g := fun s ↦ M₀ * ((t - s) ^ n / (n.factorial : ℝ)))
        (integrable_norm_of_integrable_tvNorm _ hp.1 hp.2)
        ((by continuity : Continuous fun s : ℝ ↦
          M₀ * ((t - s) ^ n / (n.factorial : ℝ))).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self) measurableSet_Ioc fun s hs ↦ ?_).trans_eq ?_)
      · have hcc := Set.Ioc_subset_Icc_self hs
        have hnn : 0 ≤ (t - s) ^ n / (n.factorial : ℝ) :=
          div_nonneg (pow_nonneg (sub_nonneg.mpr hcc.2) _) (Nat.cast_nonneg _)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn]
        exact (mul_le_mul_of_nonneg_left ((FortetMourierMeasure.norm_le_tvNorm _).trans
          ((hh_bdd s hcc).trans (le_max_left M 0))) hnn).trans_eq (mul_comm _ _)
      · rw [MeasureTheory.integral_const_mul, integral_Ioc_sub_pow_div_factorial ht n]
    exact (norm_clm_pow_apply_le B (n + 1) _).trans
      ((mul_le_mul_of_nonneg_left hnorm_int (pow_nonneg (norm_nonneg B) _)).trans_eq
        (by rw [mul_pow]; ring))
  have hmul : Tendsto (fun n : ℕ ↦ M₀ * ((‖B‖ * (t - t₀)) ^ (n + 1) / ((n + 1).factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using tendsto_const_nhds.mul
      ((Real.summable_pow_div_factorial (‖B‖ * (t - t₀))).tendsto_atTop_zero.comp
        (tendsto_add_atTop_nat 1))
  intro ε hε; obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hmul) ε hε
  exact ⟨N, fun n hn ↦ by
    have hn' := hN n hn; rw [dist_zero_right] at hn' ⊢
    exact (hnorm_le n).trans_lt (hn'.trans_le' (le_abs_self _))⟩

private theorem duhamel_opExp_limit {d : ℕ} {k : DomainKind}
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    (E : ℝ → ℝ → FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    {t₀ T M_g R₀ K_E : ℝ} (α : ℝ) (hα : |α| ≤ 1)
    {ν : FortetMourierMeasure (DomainType d k)}
    {g μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hE_comp : ∀ σ s t, t₀ ≤ σ → σ ≤ s → s ≤ t → t ≤ T → ∀ m, E s t (E σ s m) = E σ t m)
    (hE_comm : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → (E s t).comp B = B.comp (E s t))
    (hE_cont : ∀ {t : ℝ} {h : ℝ → FortetMourierMeasure (DomainType d k)},
      t ∈ Set.Icc t₀ T → ContinuousOn h (Set.Icc t₀ t) →
      ContinuousOn (fun σ ↦ E σ t (h σ)) (Set.Icc t₀ t))
    (hKE0 : 0 ≤ K_E)
    (hE_tv : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → ∀ m, (E s t m).tvNorm ≤ K_E * m.tvNorm)
    (hg_cont : ContinuousOn g (Set.Icc t₀ T)) (hg_bdd : ∀ s ∈ Set.Icc t₀ T, (g s).tvNorm ≤ M_g)
    (hμ_cont : ContinuousOn μ (Set.Icc t₀ T)) (hμ_bdd : ∀ s ∈ Set.Icc t₀ T, (μ s).tvNorm ≤ R₀)
    (hsplit : ∀ s ∈ Set.Icc t₀ T, μ s = E t₀ s ν +
      measureBochnerIntegral (volume.restrict (Set.Ioc t₀ s)) (fun σ ↦ E σ s (g σ)) +
      α • B (measureBochnerIntegral (volume.restrict (Set.Ioc t₀ s)) (fun σ ↦ E σ s (μ σ)))) :
    ∀ t ∈ Set.Icc t₀ T,
      μ t = FortetMourierMeasure.opExp B (α * (t - t₀)) (E t₀ t ν) +
        measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
          (fun s ↦ FortetMourierMeasure.opExp B (α * (t - s)) (E s t (g s))) := by
  obtain ⟨C_B, hCB0, hCB⟩ := exists_tvNorm_bound_of_clm B
  have hE_props : ∀ {t : ℝ} {h : ℝ → FortetMourierMeasure (DomainType d k)} {M : ℝ},
      t ∈ Set.Icc t₀ T → ContinuousOn h (Set.Icc t₀ t) → (∀ σ ∈ Set.Icc t₀ t, (h σ).tvNorm ≤ M) →
      ContinuousOn (fun σ ↦ E σ t (h σ)) (Set.Icc t₀ t) ∧
        ∀ σ ∈ Set.Icc t₀ t, (E σ t (h σ)).tvNorm ≤ K_E * max M 0 := fun {t h M} ht hhc hhb ↦
    ⟨hE_cont ht hhc, fun σ hσ ↦ (hE_tv σ t hσ.1 hσ.2 ht.2 (h σ)).trans
      (mul_le_mul_of_nonneg_left ((hhb σ hσ).trans (le_max_left M 0)) hKE0)⟩
  have hcomp_E : ∀ {s t : ℝ} {h : ℝ → FortetMourierMeasure (DomainType d k)} {M : ℝ},
      s ∈ Set.Icc t₀ T → t ∈ Set.Icc t₀ T → s ≤ t → ContinuousOn h (Set.Icc t₀ s) →
      (∀ σ ∈ Set.Icc t₀ s, (h σ).tvNorm ≤ M) →
      E s t (measureBochnerIntegral (volume.restrict (Set.Ioc t₀ s)) fun σ ↦ E σ s (h σ)) =
        measureBochnerIntegral (volume.restrict (Set.Ioc t₀ s)) fun σ ↦ E σ t (h σ) := by
    intro s t h M hs_cc ht_cc hst hhc hhb
    obtain ⟨hc, hb⟩ := hE_props hs_cc hhc hhb
    rw [measureBochnerIntegral_apply_of_clm' _ (E s t)
      (aestronglyMeasurable_toCompletion_of_continuousOn_Icc hc)
      (integrable_tvNorm_of_continuousOn_Icc_bdd hc fun σ hσ ↦ hb σ (Set.Ioc_subset_Icc_self hσ))]
    exact measureBochnerIntegral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun σ hσ ↦
      hE_comp σ s t hσ.1.le hσ.2 hst ht_cc.2 (h σ))
  have hiter : ∀ n : ℕ, ∀ t ∈ Set.Icc t₀ T,
      μ t = (∑ j ∈ Finset.range (n + 1),
          ((α ^ j * (t - t₀) ^ j / (j.factorial : ℝ)) • (B ^ j) (E t₀ t ν) +
            (B ^ j) (measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
              (fun s ↦ (α ^ j * (t - s) ^ j / (j.factorial : ℝ)) • E s t (g s))))) +
        α ^ (n + 1) • (B ^ (n + 1)) (measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
          (fun s ↦ ((t - s) ^ n / (n.factorial : ℝ)) • E s t (μ s))) := fun n ↦ by
    induction n with
    | zero =>
      intro t ht
      simpa only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one, one_smul, one_apply_eq_self] using hsplit t ht
    | succ n ih =>
      intro t ht
      have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc le_rfl ht.2
      obtain ⟨hFg_c, hFg_b⟩ := hE_props ht (hg_cont.mono hsub) fun σ hσ ↦ hg_bdd σ (hsub hσ)
      obtain ⟨hFμ_c, hFμ_b⟩ := hE_props ht (hμ_cont.mono hsub) fun σ hσ ↦ hμ_bdd σ (hsub hσ)
      let F_g := fun σ ↦ E σ t (g σ); let F_μ := fun σ ↦ E σ t (μ σ)
      let J_g := fun s ↦ measureBochnerIntegral (volume.restrict (Set.Ioc t₀ s)) F_g
      let J_μ := fun s ↦ measureBochnerIntegral (volume.restrict (Set.Ioc t₀ s)) F_μ
      have hc_cont : Continuous fun s ↦ (t - s) ^ n / (n.factorial : ℝ) :=
        ((continuous_const.sub continuous_id).pow n).div_const _
      have h1_p := measureBochnerIntegral_scalar_smul_props (a := t₀) (b := t) hc_cont.continuousOn
        (continuousOn_const (c := E t₀ t ν)) (fun _ _ ↦ le_rfl)
      have h2_p := measureBochnerIntegral_scalar_smul_props hc_cont.continuousOn
        (measureBochnerIntegral_Ioc_continuousOn_of_bdd hFg_c hFg_b)
        (fun s hs ↦ tvNorm_measureBochnerIntegral_Ioc_le hFg_c hFg_b hs)
      have hJμ_cont := measureBochnerIntegral_Ioc_continuousOn_of_bdd hFμ_c hFμ_b
      have h3_p := measureBochnerIntegral_scalar_smul_props hc_cont.continuousOn
        (h := fun s ↦ α • B (J_μ s)) ((B.continuous.comp_continuousOn hJμ_cont).const_smul α)
        fun s hs ↦ by
          rw [FortetMourierMeasure.tvNorm_smul]
          exact mul_le_mul_of_nonneg_left ((hCB _).trans (mul_le_mul_of_nonneg_left
            (tvNorm_measureBochnerIntegral_Ioc_le hFμ_c hFμ_b hs) hCB0)) (abs_nonneg α)
      have h12_m : AEStronglyMeasurable (fun s ↦ FortetMourierMeasure.toCompletionₗᵢ
          (((t - s) ^ n / (n.factorial : ℝ)) • E t₀ t ν +
            ((t - s) ^ n / (n.factorial : ℝ)) • J_g s)) (volume.restrict (Set.Ioc t₀ t)) := by
        simp_rw [map_add]; exact h1_p.1.add h2_p.1
      have h12_i : Integrable (fun s ↦ (((t - s) ^ n / (n.factorial : ℝ)) • E t₀ t ν +
          ((t - s) ^ n / (n.factorial : ℝ)) • J_g s).tvNorm) (volume.restrict (Set.Ioc t₀ t)) :=
        (h1_p.2.add h2_p.2).mono' (aestronglyMeasurable_tvNorm_of_aestronglyMeasurable_toCompletion
          h12_m) (Eventually.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (FortetMourierMeasure.tvNorm_nonneg _)]
            exact FortetMourierMeasure.tvNorm_add_le _ _)
      have hcongr : measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
            (fun s ↦ ((t - s) ^ n / (n.factorial : ℝ)) • F_μ s) =
          measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
            (fun s ↦ ((t - s) ^ n / (n.factorial : ℝ)) • E t₀ t ν +
              ((t - s) ^ n / (n.factorial : ℝ)) • J_g s +
              ((t - s) ^ n / (n.factorial : ℝ)) • (α • B (J_μ s))) := by
        refine measureBochnerIntegral_congr_ae
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
        have hs_cc : s ∈ Set.Icc t₀ T := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hs_sub : Set.Icc t₀ s ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc le_rfl hs_cc.2
        dsimp only [F_μ]
        rw [hsplit s hs_cc, map_add, map_add, map_smul,
          hE_comp t₀ s t le_rfl hs.1.le hs.2 ht.2 ν,
          hcomp_E hs_cc ht hs.2 (hg_cont.mono hs_sub) (fun σ hσ ↦ hg_bdd σ (hs_sub hσ)),
          ← ContinuousLinearMap.comp_apply, hE_comm s t hs.1.le hs.2 ht.2,
          ContinuousLinearMap.comp_apply,
          hcomp_E hs_cc ht hs.2 (hμ_cont.mono hs_sub) (fun σ hσ ↦ hμ_bdd σ (hs_sub hσ)),
          smul_add, smul_add]
      have hT1 : measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
            (fun s ↦ ((t - s) ^ n / (n.factorial : ℝ)) • E t₀ t ν) =
          ((t - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ)) • E t₀ t ν := by
        apply FortetMourierMeasure.toCompletionₗᵢ.injective
        rw [toCompletionₗᵢ_measureBochnerIntegral _ h1_p.1 h1_p.2]; simp_rw [map_smul]
        rw [integral_smul_const, integral_Ioc_sub_pow_div_factorial ht.1 n]
      have hT3 : measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
            (fun s ↦ ((t - s) ^ n / (n.factorial : ℝ)) • (α • B (J_μ s))) =
          α • B (measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
            (fun σ ↦ ((t - σ) ^ (n + 1) / ((n + 1).factorial : ℝ)) • F_μ σ)) := by
        have hpJ := measureBochnerIntegral_scalar_smul_props hc_cont.continuousOn hJμ_cont
          (fun s hs ↦ tvNorm_measureBochnerIntegral_Ioc_le hFμ_c hFμ_b hs)
        rw [show (fun s ↦ ((t - s) ^ n / (n.factorial : ℝ)) • (α • B (J_μ s))) =
            fun s ↦ (α • B) (((t - s) ^ n / (n.factorial : ℝ)) • J_μ s) from funext fun s ↦ by
              rw [map_smul, smul_apply],
          ← measureBochnerIntegral_apply_of_clm' _ (α • B) hpJ.1 hpJ.2, smul_apply,
          measureBochnerIntegral_iterated_Ioc ht.1 n hFμ_c hFμ_b]
      rw [ih t ht, hcongr, measureBochnerIntegral_add _ h12_m h12_i h3_p.1 h3_p.2,
        measureBochnerIntegral_add _ h1_p.1 h1_p.2 h2_p.1 h2_p.2, hT1,
        measureBochnerIntegral_iterated_Ioc ht.1 n hFg_c hFg_b, hT3]
      simp only [map_add, map_smul, smul_add]
      have hpull_g : α ^ (n + 1) • (B ^ (n + 1)) (measureBochnerIntegral
            (volume.restrict (Set.Ioc t₀ t))
            (fun s ↦ ((t - s) ^ (n + 1) / ((n + 1).factorial : ℝ)) • F_g s)) =
          (B ^ (n + 1)) (measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
            (fun s ↦ (α ^ (n + 1) * (t - s) ^ (n + 1) / ((n + 1).factorial : ℝ)) • F_g s)) := by
        rw [← map_smul, ← measureBochnerIntegral_smul]
        congr 1; exact measureBochnerIntegral_congr fun s ↦ by rw [smul_smul]; congr 1; ring
      have hrem : α ^ (n + 1) • α • (B ^ (n + 1)) (B (measureBochnerIntegral
            (volume.restrict (Set.Ioc t₀ t))
            (fun σ ↦ ((t - σ) ^ (n + 1) / ((n + 1).factorial : ℝ)) • F_μ σ))) =
          α ^ (n + 2) • (B ^ (n + 2)) (measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
            (fun σ ↦ ((t - σ) ^ (n + 1) / ((n + 1).factorial : ℝ)) • F_μ σ)) := by
        rw [smul_smul, ← pow_succ]; rfl
      rw [hpull_g, hrem, smul_smul,
        show α ^ (n + 1) * ((t - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ)) =
          α ^ (n + 1) * (t - t₀) ^ (n + 1) / ((n + 1).factorial : ℝ) from by ring,
        Finset.sum_range_succ _ (n + 1)]
      dsimp only [F_g, F_μ]; abel
  intro t ht
  have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc le_rfl ht.2
  obtain ⟨hFg_c, hFg_b⟩ := hE_props ht (hg_cont.mono hsub) fun σ hσ ↦ hg_bdd σ (hsub hσ)
  obtain ⟨hFμ_c, hFμ_b⟩ := hE_props ht (hμ_cont.mono hsub) fun σ hσ ↦ hμ_bdd σ (hsub hσ)
  have h1 := ((FortetMourierMeasure.tendsto_partialSum_opExp B (α * (t - t₀))
    (E t₀ t ν)).comp (tendsto_add_atTop_nat 1)).congr (f₂ := fun n ↦ ∑ j ∈ Finset.range (n + 1),
      (α ^ j * (t - t₀) ^ j / (j.factorial : ℝ)) • (B ^ j) (E t₀ t ν))
    fun n ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [smul_pow, smul_apply, smul_smul, mul_pow]; congr 1; ring
  have h2 := ((tendsto_pow_smul_opExp_integral B ht.1 α hFg_c hFg_b).comp
    (tendsto_add_atTop_nat 1)).congr (f₂ := fun n ↦ ∑ j ∈ Finset.range (n + 1),
      (B ^ j) (measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
        (fun s ↦ (α ^ j * (t - s) ^ j / (j.factorial : ℝ)) • E s t (g s))))
    fun n ↦ Finset.sum_congr rfl fun j _ ↦ by
      have hp := measureBochnerIntegral_scalar_smul_props
        (φ := fun s ↦ α ^ j * (t - s) ^ j / (j.factorial : ℝ))
        ((continuous_const.mul ((continuous_const.sub continuous_id).pow j)).div_const _
          ).continuousOn hFg_c hFg_b
      rw [measureBochnerIntegral_apply_of_clm' _ (B ^ j) hp.1 hp.2]
      exact measureBochnerIntegral_congr fun s ↦ by rw [map_smul]
  have h3 : Tendsto (fun n : ℕ ↦ α ^ (n + 1) • (B ^ (n + 1))
        (measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
          (fun s ↦ ((t - s) ^ n / (n.factorial : ℝ)) • E s t (μ s)))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_opExp_rem_zero B ht.1 hFμ_c hFμ_b) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn' := hN n hn; rw [dist_zero_right] at hn' ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg α) hα)).trans_lt hn'
  have hsum := (h1.add h2).add h3
  simp only [← Finset.sum_add_distrib, add_zero] at hsum
  exact tendsto_nhds_unique tendsto_const_nhds (hsum.congr fun n ↦ (hiter n t ht).symm)

end FubiniAndEquivalence

/-! ## Section 2: Equivalent Dilated Formulation -/

/-- Equivalence between mild solutions and the $B$-dilated Duhamel variation-of-constants
equation on `[t₀, T]` whenever `B` commutes with `flowMarkov v hv s t` for all
`t₀ ≤ s ≤ t ≤ T`. -/
theorem isMildSolutionOn_iff_dilated {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f)
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    (hcomm : ∀ s t : ℝ, t₀ ≤ s → s ≤ t → t ≤ T →
      (flowMarkov v hv s t).comp B = B.comp (flowMarkov v hv s t))
    {ν : FortetMourierMeasure (DomainType d k)} {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ_cont : ContinuousOn μ (Set.Icc t₀ T))
    (hμ_tv : ∃ R : ℝ, ∀ t ∈ Set.Icc t₀ T, (μ t).tvNorm ≤ R) :
    IsMildSolutionOn v hv f t₀ T ν μ ↔
      ∀ t ∈ Set.Icc t₀ T, μ t = dilatedPicardKernel v hv f B t₀ ν μ t := by
  obtain ⟨R, hR⟩ := hμ_tv; obtain ⟨C_B, hCB0, hCB⟩ := exists_tvNorm_bound_of_clm B
  let R₀ : ℝ := max R 0
  have hμ_bdd : ∀ s ∈ Set.Icc t₀ T, (μ s).tvNorm ≤ R₀ :=
    fun s hs ↦ (hR s hs).trans (le_max_left _ 0)
  have hf_cont := continuousOn_reaction_comp hf hμ_cont
  have hf_bdd : ∀ s ∈ Set.Icc t₀ T, (f s.toNNReal (μ s)).tvNorm ≤ reactionTVBound f hf.2.2 R₀ :=
    fun s hs ↦ tvNorm_le_reactionTVBound hf.2.2 (hμ_bdd s hs)
  refine ⟨fun hμ t ht ↦ ?_, fun h_dil ↦ ?_⟩
  · have hlim := duhamel_opExp_limit B (flowMarkov v hv) (α := -1) (by norm_num) (ν := ν)
      (g := fun s ↦ f s.toNNReal (μ s) + B (μ s)) (M_g := reactionTVBound f hf.2.2 R₀ + C_B * R₀)
      (R₀ := R₀) (K_E := 1) (fun _ _ _ _ _ _ _ m ↦ flowMarkov_comp_apply _ _ _ _ _ m) hcomm
      (fun _ hhc ↦ continuousOn_flowMarkov_comp hv continuousOn_id continuousOn_const hhc)
      zero_le_one (fun _ _ _ _ _ m ↦ by rw [tvNorm_flowMarkov_eq, one_mul])
      (continuousOn_reaction_add_clm hf B hμ_cont)
      (fun s hs ↦ tvNorm_reaction_add_clm_le hf hCB0 hCB (hμ_bdd s hs)) hμ_cont hμ_bdd
      (fun s hs ↦ by
        have hsub : Set.Icc t₀ s ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc le_rfl hs.2
        have hadd := measureBochnerIntegral_add_clm_pull B (fun σ ↦ flowMarkov v hv σ s)
          (M₁ := reactionTVBound f hf.2.2 R₀) (M₂ := R₀)
          (continuousOn_flowMarkov_comp hv continuousOn_id continuousOn_const (hf_cont.mono hsub))
          (fun σ hσ ↦ by rw [tvNorm_flowMarkov_eq]; exact hf_bdd σ (hsub hσ))
          (continuousOn_flowMarkov_comp hv continuousOn_id continuousOn_const (hμ_cont.mono hsub))
          (fun σ hσ ↦ by rw [tvNorm_flowMarkov_eq]; exact hμ_bdd σ (hsub hσ))
          (fun σ hσ ↦ hcomm σ s hσ.1.le hσ.2 hs.2)
        rw [hadd, hμ.2.2.2 s hs, neg_one_smul]; abel) t ht
    rw [hlim, dilatedPicardKernel_def]; simp only [neg_one_mul, ← FortetMourierMeasure.opExp_neg_op]
  · have hinit : μ t₀ = ν := by
      simpa only [dilatedPicardKernel_def, sub_self, FortetMourierMeasure.opExp_zero,
        flowMarkov_self, ContinuousLinearMap.id_apply,
        measureBochnerIntegral_restrict_eq_zero_of_le _ le_rfl, add_zero] using
          h_dil t₀ (Set.left_mem_Icc.mpr ht₀T)
    refine ⟨hμ_cont, hinit, ⟨R, hR⟩, fun t ht ↦ ?_⟩
    let E_tv : ℝ := Real.exp (max (T - t₀) 0 * ‖FortetMourierMeasure.toRadonCLM (-B)‖)
    let E : ℝ → ℝ → FortetMourierMeasure (DomainType d k) →L[ℝ]
        FortetMourierMeasure (DomainType d k) :=
      fun s t ↦ (FortetMourierMeasure.opExp (-B) (t - s)).comp (flowMarkov v hv s t)
    have hE_comm : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → (E s t).comp B = B.comp (E s t) :=
      fun s t hs hst ht ↦ by
        dsimp only [E]
        rw [ContinuousLinearMap.comp_assoc, hcomm s t hs hst ht, ← ContinuousLinearMap.comp_assoc,
          ← FortetMourierMeasure.opExp_commute_op (-B) B (by simp) (t - s),
          ContinuousLinearMap.comp_assoc]
    have hE_tv : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → ∀ m, (E s t m).tvNorm ≤ E_tv * m.tvNorm :=
      fun s t hs hst ht m ↦ by
        simp only [E, ContinuousLinearMap.comp_apply]
        exact (tvNorm_opExp_neg_sub_le B (max (T - t₀) 0) hst
          ((sub_le_sub ht hs).trans (le_max_left _ 0)) _).trans_eq (by rw [tvNorm_flowMarkov_eq])
    have hlim := duhamel_opExp_limit B E (α := 1) (by norm_num) (ν := ν)
      (g := fun s ↦ f s.toNNReal (μ s)) (M_g := reactionTVBound f hf.2.2 R₀)
      (R₀ := R₀) (K_E := E_tv)
      (fun σ s t hσ hσs hst ht m ↦ by
        simp only [E, ContinuousLinearMap.comp_apply]
        have hc := DFunLike.congr_fun
          (flowMarkov_commute_opExp_neg hv hcomm (hσ.trans hσs) hst ht (s - σ))
          (flowMarkov v hv σ s m)
        simp only [ContinuousLinearMap.comp_apply] at hc
        rw [hc, ← ContinuousLinearMap.comp_apply, ← FortetMourierMeasure.opExp_add,
          show (t - s) + (s - σ) = t - σ by ring, flowMarkov_comp_apply])
      hE_comm (fun {t h} _ hhc ↦ continuousOn_dilated_integrand hv B t hhc) (Real.exp_pos _).le
      hE_tv hf_cont hf_bdd hμ_cont hμ_bdd
      (fun s hs ↦ by
        have hsub : Set.Icc t₀ s ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc le_rfl hs.2
        have hadd := measureBochnerIntegral_add_clm_pull B (fun σ ↦ E σ s)
          (M₁ := E_tv * max (reactionTVBound f hf.2.2 R₀) 0) (M₂ := E_tv * R₀)
          (continuousOn_dilated_integrand hv B s (hf_cont.mono hsub))
          (fun σ hσ ↦ (hE_tv σ s (hsub hσ).1 hσ.2 hs.2 _).trans (mul_le_mul_of_nonneg_left
            ((hf_bdd σ (hsub hσ)).trans (le_max_left _ 0)) (Real.exp_pos _).le))
          (continuousOn_dilated_integrand hv B s (hμ_cont.mono hsub))
          (fun σ hσ ↦ (hE_tv σ s (hsub hσ).1 hσ.2 hs.2 _).trans (mul_le_mul_of_nonneg_left
            (hμ_bdd σ (hsub hσ)) (Real.exp_pos _).le))
          (fun σ hσ ↦ hE_comm σ s hσ.1.le hσ.2 hs.2)
        rw [one_smul, add_assoc, ← hadd]
        simpa only [dilatedPicardKernel_def, E, ContinuousLinearMap.comp_apply] using h_dil s hs)
      t ht
    have hcancel : ∀ (r : ℝ) (m : FortetMourierMeasure (DomainType d k)),
        FortetMourierMeasure.opExp B (1 * r) (FortetMourierMeasure.opExp (-B) r m) = m :=
      fun r m ↦ by
        rw [one_mul, FortetMourierMeasure.opExp_neg_op, ← ContinuousLinearMap.comp_apply,
          ← FortetMourierMeasure.opExp_add, add_neg_cancel, FortetMourierMeasure.opExp_zero,
          ContinuousLinearMap.id_apply]
    rw [hlim]; simp only [E, ContinuousLinearMap.comp_apply, hcancel]

/-- Scalar dilation identity for mild solutions corresponding to `B = c • id`. -/
theorem isMildSolutionOn_scalar_dilated {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) (c : ℝ) {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    {ν : FortetMourierMeasure (DomainType d k)}
    {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ : IsMildSolutionOn v hv f t₀ T ν μ) :
    ∀ t ∈ Set.Icc t₀ T,
      μ t = Real.exp (-c * (t - t₀)) • flowMarkov v hv t₀ t ν +
        measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
          (fun s ↦ Real.exp (-c * (t - s)) •
            flowMarkov v hv s t (f s.toNNReal (μ s) + c • μ s)) := by
  let B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k) :=
    c • ContinuousLinearMap.id ℝ (FortetMourierMeasure (DomainType d k))
  have hcomm : ∀ s t : ℝ, t₀ ≤ s → s ≤ t → t ≤ T →
      (flowMarkov v hv s t).comp B = B.comp (flowMarkov v hv s t) := fun _ _ _ _ _ ↦ by
    ext1 m; simp [B]
  intro t ht
  have ht' := (isMildSolutionOn_iff_dilated hv hf B ht₀T hcomm hμ.1 hμ.2.2.1).mp hμ t ht
  simp only [dilatedPicardKernel_def, B, ← neg_smul, FortetMourierMeasure.opExp_smul_id,
    smul_apply, ContinuousLinearMap.id_apply] at ht'
  refine ht'.trans ?_
  rw [mul_comm (t - t₀) (-c)]
  congr 1; exact measureBochnerIntegral_congr fun s ↦ by rw [mul_comm (t - s) (-c)]

/-! ## Section 3: The $B$-Dilated Picard Operator and Contractive Partitions -/

/-- The $B$-dilated Picard operator on `Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure Ω`. -/
def dilatedPicardOp {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (hv : IsAdmissibleVelocity v)
    (f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k))
    (hf : IsAdmissibleReaction f)
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    (t₀ τ : ℝ) (htau : 0 ≤ τ)
    (μ : Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k)) :
    Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k) :=
  @dite _ (∃ R : ℝ, ∀ s : Set.Icc t₀ (t₀ + τ), (μ s).tvNorm ≤ R) (Classical.propDecidable _)
    (fun hR ↦ BoundedContinuousFunction.mkOfCompact ⟨fun t : Set.Icc t₀ (t₀ + τ) ↦
      dilatedPicardKernel v hv f B t₀ (μ ⟨t₀, Set.left_mem_Icc.mpr (by linarith)⟩)
        (fun s ↦ μ (Set.projIcc t₀ (t₀ + τ) (by linarith) s)) t.1, by
      let μ_ext := fun s ↦ μ (Set.projIcc t₀ (t₀ + τ) (by linarith) s)
      obtain ⟨R, hR⟩ := hR; obtain ⟨C_B, hCB0, hCB⟩ := exists_tvNorm_bound_of_clm B
      have hσ_cont := continuousOn_reaction_add_clm hf B
        ((μ.continuous.comp (continuous_projIcc (h := by linarith))).continuousOn
          (s := Set.Icc t₀ (t₀ + τ)))
      have hσ_bdd : ∀ s ∈ Set.Icc t₀ (t₀ + τ), (f s.toNNReal (μ_ext s) + B (μ_ext s)).tvNorm ≤
          reactionTVBound f hf.2.2 (max R 0) + C_B * max R 0 := fun s _ ↦
        tvNorm_reaction_add_clm_le hf hCB0 hCB
          ((hR (Set.projIcc t₀ (t₀ + τ) (by linarith) s)).trans (le_max_left R 0))
      have hhom : ContinuousOn (fun t ↦ FortetMourierMeasure.opExp (-B) (t - t₀)
          (flowMarkov v hv t₀ t (μ ⟨t₀, Set.left_mem_Icc.mpr (by linarith)⟩)))
          (Set.Icc t₀ (t₀ + τ)) :=
        continuousOn_opExp_comp (continuousOn_id.sub continuousOn_const)
          ((continuous_flowMarkov_apply hv t₀).comp
            (continuous_id.prodMk continuous_const)).continuousOn
      exact (hhom.add (continuousOn_measureBochnerIntegral_dilated hv B hσ_cont
        hσ_bdd)).domRestrict⟩) (fun _ ↦ 0)

/-- Pointwise formula for `dilatedPicardOp` on total-variation-bounded measure paths. -/
theorem dilatedPicardOp_apply {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f)
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    {t₀ τ : ℝ} (htau : 0 ≤ τ)
    {μ : Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k)}
    (hR : ∃ R : ℝ, ∀ s : Set.Icc t₀ (t₀ + τ), (μ s).tvNorm ≤ R) (t : Set.Icc t₀ (t₀ + τ)) :
    dilatedPicardOp v hv f hf B t₀ τ htau μ t =
      dilatedPicardKernel v hv f B t₀ (μ ⟨t₀, Set.left_mem_Icc.mpr (by linarith)⟩)
        (fun s ↦ μ (Set.projIcc t₀ (t₀ + τ) (by linarith) s)) t.1 := by
  simp only [dilatedPicardOp, dite_eq_left hR, BoundedContinuousFunction.mkOfCompact_apply,
    ContinuousMap.coe_mk]

/-- Pointwise formula for `dilatedPicardOp` on paths belonging to `picardBall`. -/
theorem dilatedPicardOp_apply_of_mem_picardBall {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f)
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    {t₀ τ : ℝ} (htau : 0 ≤ τ) {ν : FortetMourierMeasure (DomainType d k)} {δ : ℝ}
    {μ : Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k)}
    (hμ : μ ∈ picardBall t₀ τ htau ν δ) (t : Set.Icc t₀ (t₀ + τ)) :
    dilatedPicardOp v hv f hf B t₀ τ htau μ t = dilatedPicardKernel v hv f B t₀ ν
      (fun s ↦ μ (Set.projIcc t₀ (t₀ + τ) (by linarith) s)) t.1 := by
  rw [dilatedPicardOp_apply hv hf B htau ⟨ν.tvNorm + δ, hμ.2⟩ t, hμ.1]

/-- Any path without a uniform total-variation bound is mapped to `0` by `dilatedPicardOp`. -/
theorem dilatedPicardOp_eq_zero_of_not_tvBounded {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f)
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    {t₀ τ : ℝ} (htau : 0 ≤ τ)
    {μ : Set.Icc t₀ (t₀ + τ) →ᵇ FortetMourierMeasure (DomainType d k)}
    (hR : ¬ ∃ R : ℝ, ∀ s : Set.Icc t₀ (t₀ + τ), (μ s).tvNorm ≤ R) :
    dilatedPicardOp v hv f hf B t₀ τ htau μ = 0 := by
  simp only [dilatedPicardOp, dite_eq_right hR]

/-- Any fixed point of `dilatedPicardOp` on `[t₁, t₁ + τ]` (`0 < τ`) extends via
`Set.projIcc` to a mild solution on `[t₁, t₁ + τ]`. -/
theorem isMildSolutionOn_of_eq_dilatedPicardOp {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f)
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    {t₁ τ : ℝ} (htau : 0 < τ)
    (hcomm : ∀ s t : ℝ, t₁ ≤ s → s ≤ t → t ≤ t₁ + τ →
      (flowMarkov v hv s t).comp B = B.comp (flowMarkov v hv s t))
    {ν₁ : FortetMourierMeasure (DomainType d k)}
    {μ : Set.Icc t₁ (t₁ + τ) →ᵇ FortetMourierMeasure (DomainType d k)}
    (hinit : μ ⟨t₁, Set.left_mem_Icc.mpr (by linarith)⟩ = ν₁)
    (hfix : dilatedPicardOp v hv f hf B t₁ τ htau.le μ = μ) :
    IsMildSolutionOn v hv f t₁ (t₁ + τ) ν₁
      (fun s ↦ μ (Set.projIcc t₁ (t₁ + τ) (by linarith) s)) := by
  classical
  have hR : ∃ R : ℝ, ∀ s : Set.Icc t₁ (t₁ + τ), (μ s).tvNorm ≤ R := by
    by_contra hno
    rw [dilatedPicardOp_eq_zero_of_not_tvBounded hv hf B htau.le hno] at hfix
    exact hno ⟨0, fun s ↦ by rw [← hfix]; simp⟩
  refine (isMildSolutionOn_iff_dilated hv hf B (by linarith) hcomm
    (μ.continuous.comp continuous_projIcc).continuousOn ⟨hR.choose, fun s _ ↦ hR.choose_spec _⟩
    ).mpr fun t ht ↦ ?_
  have hpt := congrArg (fun φ : Set.Icc t₁ (t₁ + τ) →ᵇ FortetMourierMeasure (DomainType d k) ↦
    φ ⟨t, ht⟩) hfix.symm
  rw [dilatedPicardOp_apply hv hf B htau.le hR ⟨t, ht⟩, hinit] at hpt
  simpa only [Function.comp_def, Set.projIcc_of_mem (by linarith : t₁ ≤ t₁ + τ) ht] using hpt

section ContractivePartitionHelpers

private theorem isMildSolutionOn_subinterval_aux {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) {t₁ T₁ t₂ T₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) (hT₂₁ : T₂ ≤ T₁)
    {ν : FortetMourierMeasure (DomainType d k)} {μ : ℝ → FortetMourierMeasure (DomainType d k)}
    (hμ : IsMildSolutionOn v hv f t₁ T₁ ν μ) : IsMildSolutionOn v hv f t₂ T₂ (μ t₂) μ := by
  obtain ⟨hcont, _, ⟨R, htv⟩, heq⟩ := hμ
  have hsub : Set.Icc t₂ T₂ ⊆ Set.Icc t₁ T₁ := Set.Icc_subset_Icc ht₁₂ hT₂₁
  refine ⟨hcont.mono hsub, rfl, ⟨R, fun t ht ↦ htv t (hsub ht)⟩, fun t ht ↦ ?_⟩
  have ht_cc := hsub ht; have ht₂_cc : t₂ ∈ Set.Icc t₁ T₁ := ⟨ht₁₂, ht.1.trans (ht.2.trans hT₂₁)⟩
  have hsub_t := Set.Icc_subset_Icc (le_refl t₁) ht_cc.2
  have hsub_t₂ := Set.Icc_subset_Icc (le_refl t₁) ht₂_cc.2
  have hf_c := continuousOn_reaction_comp hf hcont
  have hm_t := aestronglyMeasurable_flowMarkov_of_continuousOn hv (hf_c.mono hsub_t)
  have hi_t := integrable_tvNorm_flowMarkov_of_continuousOn hv (hf_c.mono hsub_t) fun s hs ↦
    tvNorm_le_reactionTVBound hf.2.2 ((htv s (hsub_t hs)).trans (le_max_left R 0))
  have hm_t₂ := aestronglyMeasurable_flowMarkov_of_continuousOn hv (hf_c.mono hsub_t₂)
  have hi_t₂ := integrable_tvNorm_flowMarkov_of_continuousOn hv (hf_c.mono hsub_t₂) fun s hs ↦
    tvNorm_le_reactionTVBound hf.2.2 ((htv s (hsub_t₂ hs)).trans (le_max_left R 0))
  have hpush : flowMarkov v hv t₂ t (μ t₂) = flowMarkov v hv t₁ t ν +
      measureBochnerIntegral (volume.restrict (Set.Ioc t₁ t₂))
        (fun s ↦ flowMarkov v hv s t (f s.toNNReal (μ s))) := by
    rw [heq t₂ ht₂_cc, map_add, flowMarkov_comp_apply,
      measureBochnerIntegral_apply_of_clm' _ (flowMarkov v hv t₂ t) hm_t₂ hi_t₂]
    congr 1; exact measureBochnerIntegral_congr fun s ↦ flowMarkov_comp_apply v hv s t₂ t _
  rw [heq t ht_cc, measureBochnerIntegral_Ioc_add (volume : Measure ℝ) ht₁₂ ht.1 hm_t hi_t,
    hpush, add_assoc]

private theorem isMildSolutionOn_unique_aux {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f) {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    {ν : FortetMourierMeasure (DomainType d k)} {μ₁ μ₂ : ℝ → FortetMourierMeasure (DomainType d k)}
    (h₁ : IsMildSolutionOn v hv f t₀ T ν μ₁) (h₂ : IsMildSolutionOn v hv f t₀ T ν μ₂) :
    ∀ t ∈ Set.Icc t₀ T, μ₁ t = μ₂ t := by
  obtain ⟨hc₁, hi₁, ⟨R₁, hR₁⟩, heq₁⟩ := h₁; obtain ⟨hc₂, hi₂, ⟨R₂, hR₂⟩, heq₂⟩ := h₂
  rcases eq_or_lt_of_le ht₀T with rfl | _
  · intro t ht; have hteq : t = t₀ := le_antisymm ht.2 ht.1; subst hteq; rw [hi₁, hi₂]
  let R := max (max R₁ R₂) 1
  obtain ⟨L_f, hLf_pos, hLf⟩ := hf.2.1 T.toNNReal R (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  let L_v : ℝ := velocityFlowLipBound v t₀ T; let T' : ℝ := T - t₀
  let h : ℝ → ℝ := fun r ↦ ‖μ₁ (t₀ + r) - μ₂ (t₀ + r)‖
  have hshift_map : MapsTo (fun r ↦ t₀ + r) (Set.Icc 0 T') (Set.Icc t₀ T) :=
    fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hh_cont : ContinuousOn h (Set.Icc 0 T') :=
    ((hc₁.comp (continuous_const.add continuous_id).continuousOn hshift_map).sub
      (hc₂.comp (continuous_const.add continuous_id).continuousOn hshift_map)).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh_cont
  have hineq : ∀ r ∈ Set.Ioc 0 T', h r ≤ 0 + (L_v * L_f) * ∫ u in Set.Ioo 0 r, h u := fun r hr ↦ by
    let t := t₀ + r
    have ht_cc : t ∈ Set.Icc t₀ T := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc le_rfl ht_cc.2
    have hfc₁ := (continuousOn_reaction_comp hf hc₁).mono hsub
    have hfc₂ := (continuousOn_reaction_comp hf hc₂).mono hsub
    have hm₁ := aestronglyMeasurable_flowMarkov_of_continuousOn hv hfc₁
    have hi₁' := integrable_tvNorm_flowMarkov_of_continuousOn hv hfc₁ fun s hs ↦
      tvNorm_le_reactionTVBound hf.2.2
        ((hR₁ s (hsub hs)).trans ((le_max_left R₁ R₂).trans (le_max_left _ 1)))
    have hm₂ := aestronglyMeasurable_flowMarkov_of_continuousOn hv hfc₂
    have hi₂' := integrable_tvNorm_flowMarkov_of_continuousOn hv hfc₂ fun s hs ↦
      tvNorm_le_reactionTVBound hf.2.2
        ((hR₂ s (hsub hs)).trans ((le_max_right R₁ R₂).trans (le_max_left _ 1)))
    have hpt : ∀ s ∈ Set.Ioc t₀ t,
        ‖flowMarkov v hv s t (f s.toNNReal (μ₁ s)) - flowMarkov v hv s t (f s.toNNReal (μ₂ s))‖ ≤
          (L_v * L_f) * ‖μ₁ s - μ₂ s‖ := fun s hs ↦ by
      have hs_cc : s ∈ Set.Icc t₀ T := ⟨hs.1.le, hs.2.trans ht_cc.2⟩
      rw [← map_sub]
      refine ((norm_flowMarkov_le v hv hs.2 _).trans (mul_le_mul
        (velocityFlowLipBound_mono v hv hs_cc ht_cc hs.2)
        (hLf s.toNNReal (Real.toNNReal_le_toNNReal hs_cc.2) (μ₁ s) (μ₂ s)
          ((hR₁ s hs_cc).trans ((le_max_left R₁ R₂).trans (le_max_left _ 1)))
          ((hR₂ s hs_cc).trans ((le_max_right R₁ R₂).trans (le_max_left _ 1))))
        (norm_nonneg _) (velocityFlowLipBound_pos v t₀ T).le)).trans_eq (by ring)
    have hshift : ∫ s in Set.Ioc t₀ (t₀ + r), ‖μ₁ s - μ₂ s‖ = ∫ u in Set.Ioo 0 r, h u := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.1.le,
        ← intervalIntegral.integral_of_le (by linarith [hr.1] : t₀ ≤ t₀ + r),
        show (∫ u in (0 : ℝ)..r, h u) = ∫ s in (t₀ + 0)..(t₀ + r), ‖μ₁ s - μ₂ s‖ from
          intervalIntegral.integral_comp_add_left (fun s ↦ ‖μ₁ s - μ₂ s‖) t₀, add_zero]
    have hdiff : μ₁ t - μ₂ t = measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
        (fun s ↦ flowMarkov v hv s t (f s.toNNReal (μ₁ s))) -
      measureBochnerIntegral (volume.restrict (Set.Ioc t₀ t))
        (fun s ↦ flowMarkov v hv s t (f s.toNNReal (μ₂ s))) := by
      rw [heq₁ t ht_cc, heq₂ t ht_cc]; abel
    rw [zero_add, ← hshift, ← MeasureTheory.integral_const_mul]
    exact (show h r = ‖μ₁ t - μ₂ t‖ from rfl).symm ▸ hdiff ▸
      ((norm_measureBochnerIntegral_sub_le _ hm₁ hi₁' hm₂ hi₂').trans
        (setIntegral_mono_on (integrable_norm_sub_measureBochner (volume.restrict (Set.Ioc t₀ t))
          hm₁ hi₁' hm₂ hi₂') ((((hc₁.sub hc₂).mono hsub).norm.const_mul
          (L_v * L_f)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc hpt))
  have hgron := ProbabilityTheory.gronwall_linear_Ioc (T := T') (C₀ := 0) (K := L_v * L_f) (M := M)
    le_rfl (mul_nonneg (velocityFlowLipBound_pos v t₀ T).le hLf_pos.le)
    ((hh_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (fun _ _ ↦ norm_nonneg _)
    (fun r hr ↦ (le_abs_self (h r)).trans
      (by simpa [Real.norm_eq_abs] using hM r (Set.Ioc_subset_Icc_self hr))) hineq
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hlt_t
  · rw [hi₁, hi₂]
  have h0 := hgron (t - t₀) ⟨sub_pos.mpr hlt_t, sub_le_sub_right ht.2 t₀⟩
  rw [zero_mul] at h0; exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa [h] using h0))

private theorem isComplete_picardBall_aux {d : ℕ} {k : DomainKind}
    (t₀ τ : ℝ) (htau : 0 ≤ τ) (ν : FortetMourierMeasure (DomainType d k)) (δ : ℝ) :
    IsComplete (picardBall t₀ τ htau ν δ) := by
  rw [← completeSpace_coe_iff_isComplete]
  refine Metric.complete_of_cauchySeq_tendsto fun u hu_cau ↦ ?_
  have hu_cau' : CauchySeq (fun n ↦ (u n).1) := hu_cau.map uniformContinuous_subtype_val
  have hball : ∀ t : Set.Icc t₀ (t₀ + τ), ∃ μt ∈ {m : FortetMourierMeasure (DomainType d k) |
      m.tvNorm ≤ ν.tvNorm + δ}, Tendsto (fun n ↦ (u n).1 t) atTop (𝓝 μt) := fun t ↦
    isComplete_tvBall (DomainType d k) (ν.tvNorm + δ) (map (fun n ↦ (u n).1 t) atTop)
      (Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_cau' ε hε
        exact ⟨N, fun m hm n hn ↦
          (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt (hN m hm n hn)⟩)
      (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall fun n ↦ (u n).2.2 t)))
  choose μ_star hμ_tv hμ_tend using hball
  have h_unif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t : Set.Icc t₀ (t₀ + τ),
      dist ((u n).1 t) (μ_star t) ≤ ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_cau' ε hε
    exact ⟨N, fun n hn t ↦ le_of_tendsto (tendsto_const_nhds.dist (hμ_tend t))
      (eventually_atTop.mpr ⟨N, fun m hm ↦ (BoundedContinuousFunction.dist_coe_le_dist t).trans
        (hN n hn m hm).le⟩)⟩
  have hcont : Continuous μ_star := Metric.continuous_iff.mpr fun t ε hε ↦ by
    obtain ⟨N, hN⟩ := h_unif (ε / 3) (by positivity)
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp
      (((u N).1).continuous.continuousAt (x := t)) (ε / 3) (by positivity)
    refine ⟨η, hη, fun {s} hs ↦ ?_⟩
    have d1 := hN N le_rfl s; have d2 := hη_ball hs; have d3 := hN N le_rfl t
    calc dist (μ_star s) (μ_star t)
        ≤ dist (μ_star s) ((u N).1 s) + dist ((u N).1 s) ((u N).1 t) +
            dist ((u N).1 t) (μ_star t) := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by rw [dist_comm (μ_star s)]; linarith
      _ = ε := by ring
  let μ_bcf := BoundedContinuousFunction.mkOfCompact ⟨μ_star, hcont⟩
  have hμ_bcf_mem : μ_bcf ∈ picardBall t₀ τ htau ν δ := ⟨by
    have ht0 := hμ_tend ⟨t₀, Set.left_mem_Icc.mpr (by linarith)⟩
    rw [show (fun n ↦ (u n).1 ⟨t₀, Set.left_mem_Icc.mpr (by linarith)⟩) = fun _ ↦ ν from
      funext fun n ↦ (u n).2.1] at ht0
    exact (tendsto_nhds_unique tendsto_const_nhds ht0).symm, fun t ↦ hμ_tv t⟩
  refine ⟨⟨μ_bcf, hμ_bcf_mem⟩, tendsto_subtype_rng.mpr (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)⟩
  obtain ⟨N, hN⟩ := h_unif (ε / 2) (half_pos hε)
  exact ⟨N, fun n hn ↦ ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr fun t ↦
    hN n hn t).trans_lt (half_lt_self hε)⟩

private theorem dilatedPicardOp_mapsTo_picardBall {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f)
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    {tj τ' r r' C_B : ℝ} (hτ' : 0 ≤ τ') (hr' : 0 ≤ r') (hCB0 : 0 ≤ C_B)
    (hCB : ∀ m, (B m).tvNorm ≤ C_B * m.tvNorm)
    {νj : FortetMourierMeasure (DomainType d k)} (hνj : νj.tvNorm ≤ r)
    (hφ₁ : Real.exp (τ' * ‖FortetMourierMeasure.toRadonCLM (-B)‖) *
      (r + τ' * (reactionTVBound f hf.2.2 r' + C_B * r')) ≤ r') :
    Set.MapsTo (dilatedPicardOp v hv f hf B tj τ' hτ')
      (picardBall tj τ' hτ' νj (r' - νj.tvNorm)) (picardBall tj τ' hτ' νj (r' - νj.tvNorm)) :=
  fun μ hμ ↦ ⟨by
    rw [dilatedPicardOp_apply_of_mem_picardBall hv hf B hτ' hμ]; simp [dilatedPicardKernel_def],
    fun t ↦ by
      rw [dilatedPicardOp_apply_of_mem_picardBall hv hf B hτ' hμ, dilatedPicardKernel_def]
      have h_ext : ∀ s : ℝ, (μ (Set.projIcc tj (tj + τ') (by linarith) s)).tvNorm ≤ r' :=
        fun s ↦ by simpa only [add_sub_cancel] using hμ.2 (Set.projIcc tj (tj + τ') (by linarith) s)
      have hhom : (FortetMourierMeasure.opExp (-B) (t.1 - tj) (flowMarkov v hv tj t.1 νj)).tvNorm ≤
          Real.exp (τ' * ‖FortetMourierMeasure.toRadonCLM (-B)‖) * r :=
        (tvNorm_opExp_neg_sub_le B τ' t.2.1 (by linarith [t.2.2]) _).trans (by
          rw [tvNorm_flowMarkov_eq]; exact mul_le_mul_of_nonneg_left hνj (Real.exp_pos _).le)
      have hint := integrable_tvNorm_dilated_integrand hv B (continuousOn_reaction_add_clm hf B
          (μ.continuous.comp (continuous_projIcc (h := by linarith))).continuousOn)
        (fun s _ ↦ tvNorm_reaction_add_clm_le hf hCB0 hCB (h_ext s)) t.2
      have hint_tv : (measureBochnerIntegral (volume.restrict (Set.Ioc tj t.1))
            (fun s ↦ FortetMourierMeasure.opExp (-B) (t.1 - s)
              (flowMarkov v hv s t.1 (f s.toNNReal (μ (Set.projIcc tj (tj + τ') (by linarith) s)) +
                B (μ (Set.projIcc tj (tj + τ') (by linarith) s)))))).tvNorm ≤
          τ' * (Real.exp (τ' * ‖FortetMourierMeasure.toRadonCLM (-B)‖) *
            (reactionTVBound f hf.2.2 r' + C_B * r')) :=
        (tvNorm_measureBochnerIntegral_le _ _).trans ((setIntegral_mono_on
          (g := fun _ ↦ Real.exp (τ' * ‖FortetMourierMeasure.toRadonCLM (-B)‖) *
            (reactionTVBound f hf.2.2 r' + C_B * r')) hint
          (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun s hs ↦
            (tvNorm_opExp_neg_sub_le B τ' hs.2 (by linarith [hs.1, t.2.2]) _).trans (by
              rw [tvNorm_flowMarkov_eq]
              exact mul_le_mul_of_nonneg_left (tvNorm_reaction_add_clm_le hf hCB0 hCB (h_ext s))
                (Real.exp_pos _).le)).trans (by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le t.2.1]
          exact mul_le_mul_of_nonneg_right (by linarith [t.2.2])
            (mul_nonneg (Real.exp_pos _).le (add_nonneg (reactionTVBound_pos hf.2.2 r').le
              (mul_nonneg hCB0 hr')))))
      exact ((FortetMourierMeasure.tvNorm_add_le _ _).trans (add_le_add hhom hint_tv)).trans
        (hφ₁.trans_eq' (by ring)) |>.trans_eq (by ring)⟩

private theorem dilatedPicardOp_contracting_picardBall {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f)
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    {t₁ τ₁ tj τ' r' L_f C_B : ℝ} (hτ' : 0 ≤ τ') (hsub : Set.Icc tj (tj + τ') ⊆ Set.Icc t₁ (t₁ + τ₁))
    (hLf_pos : 0 < L_f) (hLf : ∀ t ≤ (t₁ + τ₁).toNNReal, ∀ μ₁ μ₂,
      μ₁.tvNorm ≤ r' → μ₂.tvNorm ≤ r' → ‖f t μ₁ - f t μ₂‖ ≤ L_f * ‖μ₁ - μ₂‖)
    (hCB0 : 0 ≤ C_B) (hCB : ∀ m, (B m).tvNorm ≤ C_B * m.tvNorm)
    {νj : FortetMourierMeasure (DomainType d k)}
    (hmap : Set.MapsTo (dilatedPicardOp v hv f hf B tj τ' hτ')
      (picardBall tj τ' hτ' νj (r' - νj.tvNorm)) (picardBall tj τ' hτ' νj (r' - νj.tvNorm)))
    (hφ₂ : Real.exp (τ' * ‖B‖) * velocityFlowLipBound v t₁ (t₁ + τ₁) * (L_f + ‖B‖) * τ' ≤ 1 / 2) :
    ContractingWith (1 / 2 : ℝ≥0) (hmap.restrict (dilatedPicardOp v hv f hf B tj τ' hτ')
      (picardBall tj τ' hτ' νj (r' - νj.tvNorm)) (picardBall tj τ' hτ' νj (r' - νj.tvNorm))) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun μ₁ μ₂ ↦ ?_⟩
  change dist (dilatedPicardOp v hv f hf B tj τ' hτ' μ₁.1)
      (dilatedPicardOp v hv f hf B tj τ' hτ' μ₂.1) ≤ (1 / 2 : ℝ) * dist μ₁.1 μ₂.1
  refine (BoundedContinuousFunction.dist_le (mul_nonneg (by norm_num) dist_nonneg)).mpr fun t ↦ ?_
  rw [dilatedPicardOp_apply_of_mem_picardBall hv hf B hτ' μ₁.2 t,
    dilatedPicardOp_apply_of_mem_picardBall hv hf B hτ' μ₂.2 t,
    dilatedPicardKernel_def, dilatedPicardKernel_def, dist_eq_norm, add_sub_add_left_eq_sub]
  let L_v := velocityFlowLipBound v t₁ (t₁ + τ₁)
  let μ₁_ext := fun s ↦ μ₁.1 (Set.projIcc tj (tj + τ') (by linarith) s)
  let μ₂_ext := fun s ↦ μ₂.1 (Set.projIcc tj (tj + τ') (by linarith) s)
  have htv₁ : ∀ s, (μ₁_ext s).tvNorm ≤ r' := fun s ↦ by simpa only [add_sub_cancel] using μ₁.2.2 _
  have htv₂ : ∀ s, (μ₂_ext s).tvNorm ≤ r' := fun s ↦ by simpa only [add_sub_cancel] using μ₂.2.2 _
  have hc₁ : ContinuousOn (fun s ↦ f s.toNNReal (μ₁_ext s) + B (μ₁_ext s)) (Set.Icc tj (tj + τ')) :=
    continuousOn_reaction_add_clm hf B
      (μ₁.1.continuous.comp (continuous_projIcc (h := by linarith))).continuousOn
  have hc₂ : ContinuousOn (fun s ↦ f s.toNNReal (μ₂_ext s) + B (μ₂_ext s)) (Set.Icc tj (tj + τ')) :=
    continuousOn_reaction_add_clm hf B
      (μ₂.1.continuous.comp (continuous_projIcc (h := by linarith))).continuousOn
  have hm₁ := aestronglyMeasurable_dilated_integrand hv B hc₁ t.2
  have hi₁ := integrable_tvNorm_dilated_integrand hv B hc₁
    (fun s _ ↦ tvNorm_reaction_add_clm_le hf hCB0 hCB (htv₁ s)) t.2
  have hm₂ := aestronglyMeasurable_dilated_integrand hv B hc₂ t.2
  have hi₂ := integrable_tvNorm_dilated_integrand hv B hc₂
    (fun s _ ↦ tvNorm_reaction_add_clm_le hf hCB0 hCB (htv₂ s)) t.2
  refine (norm_measureBochnerIntegral_sub_le _ hm₁ hi₁ hm₂ hi₂).trans ?_
  have hpt : ∀ s ∈ Set.Ioc tj t.1,
      ‖FortetMourierMeasure.opExp (-B) (t.1 - s)
          (flowMarkov v hv s t.1 (f s.toNNReal (μ₁_ext s) + B (μ₁_ext s))) -
        FortetMourierMeasure.opExp (-B) (t.1 - s)
          (flowMarkov v hv s t.1 (f s.toNNReal (μ₂_ext s) + B (μ₂_ext s)))‖ ≤
        Real.exp (τ' * ‖B‖) * L_v * (L_f + ‖B‖) * dist μ₁.1 μ₂.1 := fun s hs ↦ by
    rw [← map_sub, ← map_sub]
    have hs_cc : s ∈ Set.Icc t₁ (t₁ + τ₁) := hsub ⟨hs.1.le, hs.2.trans t.2.2⟩
    have hfm : ‖flowMarkov v hv s t.1‖ ≤ L_v :=
      (opNorm_flowMarkov_le v hv hs.2).trans (velocityFlowLipBound_mono v hv hs_cc (hsub t.2) hs.2)
    have hdiff_s : ‖(f s.toNNReal (μ₁_ext s) + B (μ₁_ext s)) -
          (f s.toNNReal (μ₂_ext s) + B (μ₂_ext s))‖ ≤ (L_f + ‖B‖) * dist μ₁.1 μ₂.1 := by
      rw [show (f s.toNNReal (μ₁_ext s) + B (μ₁_ext s)) - (f s.toNNReal (μ₂_ext s) + B (μ₂_ext s)) =
          (f s.toNNReal (μ₁_ext s) - f s.toNNReal (μ₂_ext s)) + B (μ₁_ext s - μ₂_ext s) by
            rw [map_sub]; abel]
      refine ((norm_add_le _ _).trans (add_le_add (hLf s.toNNReal (Real.toNNReal_le_toNNReal
        hs_cc.2) _ _ (htv₁ s) (htv₂ s)) (B.le_opNorm _))).trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_left (by
        rw [← dist_eq_norm]; exact BoundedContinuousFunction.dist_coe_le_dist _)
        (add_nonneg hLf_pos.le (norm_nonneg B))
    refine ((FortetMourierMeasure.opExp (-B) (t.1 - s)).le_opNorm _).trans
      ((mul_le_mul (opNorm_opExp_neg_sub_le B τ' hs.2 (by linarith [hs.1, t.2.2]))
        (((flowMarkov v hv s t.1).le_opNorm _).trans (mul_le_mul hfm hdiff_s (norm_nonneg _)
          (velocityFlowLipBound_pos v t₁ (t₁ + τ₁)).le))
        (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring))
  refine (setIntegral_mono_on
    (g := fun _ ↦ Real.exp (τ' * ‖B‖) * L_v * (L_f + ‖B‖) * dist μ₁.1 μ₂.1)
    (integrable_norm_sub_measureBochner (volume.restrict (Set.Ioc tj t.1)) hm₁ hi₁ hm₂ hi₂)
    (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc hpt).trans ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le t.2.1, mul_comm]
  exact ((mul_le_mul_of_nonneg_left (by linarith [t.2.2] : t.1 - tj ≤ τ')
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (velocityFlowLipBound_pos v t₁ (t₁ + τ₁)).le) (add_nonneg hLf_pos.le (norm_nonneg B)))
      dist_nonneg)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right hφ₂ dist_nonneg)

end ContractivePartitionHelpers

/-- Existence of an equidistant partition `t₁ = t'₀ < ... < t'ₙ = t₁ + τ₁` of width
`τ' = τ₁ / N` such that on every subinterval `[t'ⱼ, t'ⱼ₊₁]`, `dilatedPicardOp` maps
`picardBall (t'ⱼ) τ' _ (μstar (t'ⱼ)) (r' - (μstar (t'ⱼ)).tvNorm)` into itself, is a strict
contraction there (`ContractingWith K`, `K < 1`), and its unique fixed point in that ball agrees
with `μstar` everywhere on `[t'ⱼ, t'ⱼ₊₁]`. -/
theorem dilatedPicardOp_contractive_partition {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {f : ℝ≥0 → FortetMourierMeasure (DomainType d k) → FortetMourierMeasure (DomainType d k)}
    (hf : IsAdmissibleReaction f)
    (B : FortetMourierMeasure (DomainType d k) →L[ℝ] FortetMourierMeasure (DomainType d k))
    {t₀ T t₁ τ₁ δ r' : ℝ} {ν₀ : FortetMourierMeasure (DomainType d k)}
    {μstar : ℝ → FortetMourierMeasure (DomainType d k)}
    (ht₁ : t₀ ≤ t₁) (hτ₁ : 0 < τ₁) (ht₁T : t₁ + τ₁ ≤ T)
    (hcomm : ∀ s t : ℝ, t₀ ≤ s → s ≤ t → t ≤ T →
      (flowMarkov v hv s t).comp B = B.comp (flowMarkov v hv s t))
    (hδ : 0 < δ) (hμstar : IsMildSolutionOn v hv f t₁ (t₁ + τ₁) ν₀ μstar)
    (hμstar_ball : ∀ t ∈ Set.Icc t₁ (t₁ + τ₁), (μstar t).tvNorm ≤ ν₀.tvNorm + δ)
    (hr' : ν₀.tvNorm + δ < r') :
    ∃ (N : ℕ) (K : ℝ≥0), 0 < N ∧ K < 1 ∧
      ∀ j : ℕ, j < N →
        let τ' := τ₁ / (N : ℝ)
        let hτ' : 0 ≤ τ' := div_nonneg hτ₁.le (Nat.cast_nonneg N)
        let tj := t₁ + (j : ℝ) * τ'
        let νj := μstar tj
        let δj := r' - νj.tvNorm
        0 < δj ∧
        ∃ (hmap : Set.MapsTo (dilatedPicardOp v hv f hf B tj τ' hτ')
            (picardBall tj τ' hτ' νj δj) (picardBall tj τ' hτ' νj δj)),
          ContractingWith K (hmap.restrict (dilatedPicardOp v hv f hf B tj τ' hτ')
            (picardBall tj τ' hτ' νj δj) (picardBall tj τ' hτ' νj δj)) ∧
          ∃ μj ∈ picardBall tj τ' hτ' νj δj,
            Function.IsFixedPt (dilatedPicardOp v hv f hf B tj τ' hτ') μj ∧
            (∀ μ' ∈ picardBall tj τ' hτ' νj δj,
              Function.IsFixedPt (dilatedPicardOp v hv f hf B tj τ' hτ') μ' → μ' = μj) ∧
            (∀ t : Set.Icc tj (tj + τ'), μj t = μstar t.1) ∧
            μj ⟨tj + τ', Set.right_mem_Icc.mpr (le_add_of_nonneg_right hτ')⟩ =
              μstar (t₁ + ((j + 1 : ℕ) : ℝ) * τ') := by
  let r : ℝ := ν₀.tvNorm + δ
  have hr'_pos : 0 < r' := (add_pos_of_nonneg_of_pos ν₀.tvNorm_nonneg hδ).trans hr'
  obtain ⟨L_f, hLf_pos, hLf⟩ := hf.2.1 (t₁ + τ₁).toNNReal r' hr'_pos
  obtain ⟨C_B, hCB0, hCB⟩ := exists_tvNorm_bound_of_clm B
  let φ₁ : ℝ → ℝ := fun τ' ↦ Real.exp (τ' * ‖FortetMourierMeasure.toRadonCLM (-B)‖) *
    (r + τ' * (reactionTVBound f hf.2.2 r' + C_B * r'))
  let φ₂ : ℝ → ℝ := fun τ' ↦
    Real.exp (τ' * ‖B‖) * velocityFlowLipBound v t₁ (t₁ + τ₁) * (L_f + ‖B‖) * τ'
  have hφ₁_cont : Continuous φ₁ :=
    (Real.continuous_exp.comp (continuous_id.mul continuous_const)).mul
      (continuous_const.add (continuous_id.mul continuous_const))
  have hφ₂_cont : Continuous φ₂ := (((Real.continuous_exp.comp
    (continuous_id.mul continuous_const)).mul continuous_const).mul continuous_const).mul
    continuous_id
  have hdiv : Tendsto (fun m : ℕ ↦ τ₁ / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (((by simpa [φ₁, Function.comp_def] using
    (hφ₁_cont.continuousAt (x := 0)).tendsto.comp hdiv) :
      Tendsto (fun m : ℕ ↦ φ₁ (τ₁ / ((m : ℝ) + 1))) atTop (𝓝 r)) (Iio_mem_nhds hr'))
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp (((by simpa [φ₂, Function.comp_def] using
    (hφ₂_cont.continuousAt (x := 0)).tendsto.comp hdiv) :
      Tendsto (fun m : ℕ ↦ φ₂ (τ₁ / ((m : ℝ) + 1))) atTop (𝓝 0))
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let N : ℕ := max m₁ m₂ + 1; have hN_pos : 0 < N := Nat.succ_pos _
  have hm_φ₁ : φ₁ (τ₁ / (N : ℝ)) ≤ r' := by
    have h := hm₁ (max m₁ m₂) (le_max_left _ _); push_cast [N] at h ⊢; exact h.le
  have hm_φ₂ : φ₂ (τ₁ / (N : ℝ)) ≤ 1 / 2 := by
    have h := hm₂ (max m₁ m₂) (le_max_right _ _); push_cast [N] at h ⊢; exact h.le
  refine ⟨N, (1 / 2 : ℝ≥0), hN_pos, by norm_num, fun j hj ↦ ?_⟩
  let τ' : ℝ := τ₁ / (N : ℝ); have hτ'_pos : 0 < τ' := div_pos hτ₁ (Nat.cast_pos.mpr hN_pos)
  have hτ'_nn : 0 ≤ τ' := hτ'_pos.le
  let tj : ℝ := t₁ + (j : ℝ) * τ'; let νj := μstar tj; let δj : ℝ := r' - νj.tvNorm
  have htj_ge : t₁ ≤ tj := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hτ'_nn)
  have htj_end : tj + τ' ≤ t₁ + τ₁ := by
    have hjn : ((j : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hj
    calc tj + τ' = t₁ + ((j : ℝ) + 1) * τ' := by dsimp [tj]; ring
      _ ≤ t₁ + (N : ℝ) * τ' := add_le_add le_rfl (mul_le_mul_of_nonneg_right hjn hτ'_nn)
      _ = t₁ + τ₁ := by simp only [τ']; rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_pos.ne')]
  have htj_mem : tj ∈ Set.Icc t₁ (t₁ + τ₁) := ⟨htj_ge, by linarith⟩
  have hδj_pos : 0 < δj := sub_pos.mpr ((hμstar_ball tj htj_mem).trans_lt hr')
  have hmap := dilatedPicardOp_mapsTo_picardBall hv hf B (tj := tj) hτ'_nn hr'_pos.le hCB0 hCB
    (hμstar_ball tj htj_mem) hm_φ₁
  have hcontract := dilatedPicardOp_contracting_picardBall hv hf B hτ'_nn
    (Set.Icc_subset_Icc htj_ge htj_end) hLf_pos hLf hCB0 hCB hmap hm_φ₂
  let μ_init := BoundedContinuousFunction.const (Set.Icc tj (tj + τ')) νj
  have hμ_init_mem : μ_init ∈ picardBall tj τ' hτ'_nn νj δj :=
    ⟨rfl, fun _ ↦ le_add_of_nonneg_right hδj_pos.le⟩
  obtain ⟨μj, hμj_mem, hμj_fix, _, _⟩ := hcontract.exists_fixedPoint'
    (isComplete_picardBall_aux tj τ' hτ'_nn νj δj) hmap hμ_init_mem
    (edist_ne_top μ_init (dilatedPicardOp v hv f hf B tj τ' hτ'_nn μ_init))
  have hμj_uniq : ∀ μ' ∈ picardBall tj τ' hτ'_nn νj δj,
      Function.IsFixedPt (dilatedPicardOp v hv f hf B tj τ' hτ'_nn) μ' → μ' = μj :=
    fun μ' hμ'_mem hμ'_fix ↦ congrArg Subtype.val (hcontract.fixedPoint_unique'
      (x := ⟨μ', hμ'_mem⟩) (y := ⟨μj, hμj_mem⟩) (Subtype.ext hμ'_fix) (Subtype.ext hμj_fix))
  have hμj_mild := isMildSolutionOn_of_eq_dilatedPicardOp hv hf B hτ'_pos
    (fun s t hs hst ht ↦ hcomm s t (ht₁.trans (htj_ge.trans hs)) hst
      ((ht.trans htj_end).trans ht₁T)) hμj_mem.1 hμj_fix
  have hμ_eq := isMildSolutionOn_unique_aux hv hf (by linarith)
    hμj_mild (isMildSolutionOn_subinterval_aux hv hf htj_ge htj_end hμstar)
  have h_agree : ∀ t : Set.Icc tj (tj + τ'), μj t = μstar t.1 := fun t ↦ by
    simpa only [Set.projIcc_of_mem (by linarith : tj ≤ tj + τ') t.2] using hμ_eq t.1 t.2
  refine ⟨hδj_pos, hmap, hcontract, μj, hμj_mem, hμj_fix, hμj_uniq, h_agree, ?_⟩
  rw [h_agree ⟨tj + τ', Set.right_mem_Icc.mpr (by linarith)⟩]; congr 1; dsimp [tj]; push_cast; ring

end Papers.arxiv_2501_18026

end
