module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliezer da Silva, Arto Klami, Diego
   Mesquita, Iñigo Urteaga, "On the Identifiability of Tensor Ranks via Prior Predictive
   Matching", arXiv:2510.14523 (v2), https://arxiv.org/abs/2510.14523. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14523.TensorTrainRepairs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Tensor Train Concrete Witness, Errata Disproofs, and Joint Non-Vacuity

Constructs a parameterized finite `StandardBorelSpace` probability model satisfying `IsTTPrior`
and `IsCondObsTensor` and proves:

* Standard-Lean-axioms disproofs of every erroneous TT claim from Section 4.2, Appendix A.3, and
  Appendix B.1 of `arXiv:2510.14523v2` (`disproof_lem_TT_monomials`, `disproof_eq_TT_int_id1`,
  `disproof_thm_TT_interior_estimator`, `disproof_eq_TT_right_id1_and_id2`,
  `disproof_thm_TT_boundary_estimators_m3`, `disproof_appB_m3_r2`,
  `disproof_appB_m4_r2_and_r3`).
* Joint non-vacuity witness at `M = 4`, `r = ![2, 3, 2]` (`tt_joint_nonvacuity_witness`),
  verifying that the left boundary, sharp interior repair, right boundary, and universal
  mean-plus-covariance estimators all recover `(2, 3, 2)`.
-/

public section

namespace Papers.arxiv_2510_14523

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

section TTWitnessAndDisproofs

private noncomputable def ttwBoolCoin : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count
private lemma isProb_ttwBoolCoin : IsProbabilityMeasure ttwBoolCoin := ⟨by
  rw [ttwBoolCoin, smul_apply, smul_eq_mul, Measure.count_univ]
  norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
private lemma integral_ttwBoolCoin (f : Bool → ℝ) :
    ∫ b, f b ∂ttwBoolCoin = (f false + f true) / 2 := by
  rw [ttwBoolCoin, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    integral_fintype (μ := Measure.count) (Integrable.of_finite (f := f))]
  simp [smul_eq_mul]; ring

private abbrev TTWIdx {M : ℕ} (N : Fin M → ℕ) (r : Fin (M - 1) → ℕ) : Type :=
  Σ p : Fin M, TTCoreIdx r N p
private abbrev TTWOmega1 {M : ℕ} (N : Fin M → ℕ) (r : Fin (M - 1) → ℕ) : Type :=
  TTWIdx N r → Bool
private abbrev TTWOmega2 {M : ℕ} (N : Fin M → ℕ) : Type := TensorIndex N → Bool
private abbrev TTWOmega {M : ℕ} (N : Fin M → ℕ) (r : Fin (M - 1) → ℕ) : Type :=
  TTWOmega1 N r × TTWOmega2 N

private noncomputable def ttwP1 {M : ℕ} (N : Fin M → ℕ) (r : Fin (M - 1) → ℕ) :
    Measure (TTWOmega1 N r) := let _ := isProb_ttwBoolCoin; Measure.pi fun _ ↦ ttwBoolCoin
private noncomputable def ttwP2 {M : ℕ} (N : Fin M → ℕ) : Measure (TTWOmega2 N) :=
  let _ := isProb_ttwBoolCoin; Measure.pi fun _ ↦ ttwBoolCoin
private noncomputable def ttwP {M : ℕ} (N : Fin M → ℕ) (r : Fin (M - 1) → ℕ) :
    Measure (TTWOmega N r) := (ttwP1 N r).prod (ttwP2 N)
private lemma isProb_ttwP1 {M : ℕ} (N : Fin M → ℕ) (r : Fin (M - 1) → ℕ) :
    IsProbabilityMeasure (ttwP1 N r) :=
  @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ fun _ ↦ isProb_ttwBoolCoin
private lemma isProb_ttwP2 {M : ℕ} (N : Fin M → ℕ) : IsProbabilityMeasure (ttwP2 N) :=
  @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ fun _ ↦ isProb_ttwBoolCoin
private lemma isProb_ttwP {M : ℕ} (N : Fin M → ℕ) (r : Fin (M - 1) → ℕ) :
    IsProbabilityMeasure (ttwP N r) :=
  @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ (isProb_ttwP1 N r) (isProb_ttwP2 N)

private noncomputable def ttwTheta {M : ℕ} (N : Fin M → ℕ) (r : Fin (M - 1) → ℕ)
    (p : Fin M) (a : TTCoreIdx r N p) (ω : TTWOmega N r) : ℝ := cond (ω.1 ⟨p, a⟩) 2 1
private noncomputable def ttwEta0 {M : ℕ} (N : Fin M → ℕ) (r : Fin (M - 1) → ℕ)
    (i : TensorIndex N) (ω₁ : TTWOmega1 N r) : ℝ :=
  ∑ β : TTBondTuple r, ∏ p : Fin M, cond (ω₁ ⟨p, ttIdxMap r N p i β⟩) (2 : ℝ) 1
private noncomputable def ttwNoise (b : Bool) : ℝ := cond b (1 / 2 : ℝ) (-(1 / 2 : ℝ))
private noncomputable def ttwY {M : ℕ} (N : Fin M → ℕ) (r : Fin (M - 1) → ℕ)
    (i : TensorIndex N) (ω : TTWOmega N r) : ℝ := ttRate (ttwTheta N r) i ω + ttwNoise (ω.2 i)

private lemma ttRate_ttwTheta {M : ℕ} (N : Fin M → ℕ) (r : Fin (M - 1) → ℕ)
    (i : TensorIndex N) (ω : TTWOmega N r) :
    ttRate (ttwTheta N r) i ω = ttwEta0 N r i ω.1 := by
  rw [ttRate_eq_rateOfFactors, rateOfFactors_def]; rfl

private lemma isTTPrior_ttw {M : ℕ} (N : Fin M → ℕ) (r : Fin (M - 1) → ℕ) :
    let _ : IsProbabilityMeasure (ttwP N r) := isProb_ttwP N r
    IsTTPrior (ttwP N r) N r (ttwTheta N r) (fun _ ↦ 3 / 2) (fun _ ↦ 1 / 4) := by
  have _ := isProb_ttwBoolCoin; have _ := isProb_ttwP1 N r; have _ := isProb_ttwP2 N
  have _ := isProb_ttwP N r
  have hind1 : iIndepFun (fun (x : TTWIdx N r) (ω₁ : TTWOmega1 N r) ↦ cond (ω₁ x) (2 : ℝ) 1)
      (ttwP1 N r) :=
    iIndepFun_pi (X := fun _ b ↦ cond b (2 : ℝ) 1) (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hmean : ∀ p a, ∫ ω, ttwTheta N r p a ω ∂(ttwP N r) = 3 / 2 := fun p a ↦ by
    rw [ttwP, integral_prod _ Integrable.of_finite]
    have hf : (fun ω₁ : TTWOmega1 N r ↦ ∫ ω₂ : TTWOmega2 N, ttwTheta N r p a (ω₁, ω₂) ∂(ttwP2 N)) =
        fun ω₁ ↦ cond (ω₁ ⟨p, a⟩) (2 : ℝ) 1 := by ext ω₁; simp [ttwTheta]
    rw [hf, ttwP1, integral_comp_eval (μ := fun _ : TTWIdx N r ↦ ttwBoolCoin)
      (f := fun b : Bool ↦ cond b (2 : ℝ) 1) Measurable.of_discrete.aestronglyMeasurable,
      integral_ttwBoolCoin]; norm_num
  refine ⟨fun _ _ ↦ Measurable.of_discrete, fun _ _ ↦ MemLp.of_discrete, ?_, hmean, ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets; rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind1
    have hpre : ∀ pa, (fun ω : TTWOmega N r ↦ ttwTheta N r pa.1 pa.2 ω) ⁻¹' sets pa =
        Prod.fst ⁻¹' ((fun ω₁ : TTWOmega1 N r ↦ cond (ω₁ pa) (2 : ℝ) 1) ⁻¹' sets pa) :=
      fun _ ↦ rfl
    simp_rw [hpre, ← Set.preimage_iInter₂]
    rw [ttwP, measurePreserving_fst.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
      hind1 S (sets := sets) hsets]
    exact Finset.prod_congr rfl fun _ _ ↦
      (measurePreserving_fst.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet).symm
  · intro p a
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hmean p a, ttwP,
      integral_prod _ Integrable.of_finite]
    have hinner : (fun ω₁ : TTWOmega1 N r ↦
        ∫ ω₂ : TTWOmega2 N, (ttwTheta N r p a (ω₁, ω₂) - 3 / 2) ^ 2 ∂(ttwP2 N)) =
        fun ω₁ ↦ (cond (ω₁ ⟨p, a⟩) (2 : ℝ) 1 - 3 / 2) ^ 2 := by
      ext ω₁; simp only [ttwTheta]; rw [integral_const]; simp
    rw [hinner, ttwP1, integral_comp_eval (μ := fun _ : TTWIdx N r ↦ ttwBoolCoin)
      (f := fun b : Bool ↦ (cond b (2 : ℝ) 1 - 3 / 2) ^ 2)
      Measurable.of_discrete.aestronglyMeasurable, integral_ttwBoolCoin]; norm_num

private lemma ae_eq_condExp_ttwSlice {M : ℕ} (N : Fin M → ℕ) (r : Fin (M - 1) → ℕ)
    (hm : rateSigmaAlg (ttRate (ttwTheta N r)) ≤ (inferInstance : MeasurableSpace (TTWOmega N r)))
    {f : TTWOmega N r → ℝ} (g₁ : TTWOmega1 N r → ℝ)
    (hgm : AEStronglyMeasurable[rateSigmaAlg (ttRate (ttwTheta N r))]
      (fun ω : TTWOmega N r ↦ g₁ ω.1) (ttwP N r))
    (hslice : ∀ ω₁ : TTWOmega1 N r, ∫ ω₂ : TTWOmega2 N, f (ω₁, ω₂) ∂(ttwP2 N) = g₁ ω₁) :
    (fun ω : TTWOmega N r ↦ g₁ ω.1) =ᵐ[ttwP N r]
      (ttwP N r)[f | rateSigmaAlg (ttRate (ttwTheta N r))] := by
  have _ := isProb_ttwBoolCoin; have _ := isProb_ttwP1 N r; have _ := isProb_ttwP2 N
  have _ := isProb_ttwP N r
  refine ae_eq_condExp_of_forall_setIntegral_eq hm Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite) ?_ hgm
  intro s hs _; rw [rateSigmaAlg_def] at hs; rcases hs with ⟨B, _, rfl⟩
  let s₁ : Set (TTWOmega1 N r) := (fun ω₁ i ↦ ttwEta0 N r i ω₁) ⁻¹' B
  have hs_eq : (fun ω : TTWOmega N r ↦ fun i ↦ ttRate (ttwTheta N r) i ω) ⁻¹' B =
      s₁ ×ˢ Set.univ := by ext ⟨ω₁, ω₂⟩; simp [s₁, ttRate_ttwTheta N r _ (ω₁, ω₂)]
  rw [hs_eq, ttwP, setIntegral_prod _ Integrable.of_finite.integrableOn,
    setIntegral_prod _ Integrable.of_finite.integrableOn]
  refine setIntegral_congr_fun MeasurableSet.of_discrete fun ω₁ _ ↦ ?_
  rw [setIntegral_univ, setIntegral_univ, hslice ω₁]; simp

private lemma isCondObsTensor_ttw {M : ℕ} (N : Fin M → ℕ) (r : Fin (M - 1) → ℕ) :
    let _ : IsProbabilityMeasure (ttwP N r) := isProb_ttwP N r
    IsCondObsTensor (ttwP N r) (ttRate (ttwTheta N r)) (ttwY N r) (fun _ ↦ 1 / 4) := by
  have _ := isProb_ttwBoolCoin; have _ := isProb_ttwP1 N r; have _ := isProb_ttwP2 N
  have _ := isProb_ttwP N r
  have hm : rateSigmaAlg (ttRate (ttwTheta N r)) ≤
      (inferInstance : MeasurableSpace (TTWOmega N r)) :=
    rateSigmaAlg_le (fun _ ↦ Measurable.of_discrete)
  have hmeas_eta : ∀ i, Measurable[rateSigmaAlg (ttRate (ttwTheta N r))]
      (fun ω : TTWOmega N r ↦ ttwEta0 N r i ω.1) := fun i ↦ by
    rw [rateSigmaAlg_def]
    have hpi := (measurable_pi_apply i).comp
      (comap_measurable (fun ω j ↦ ttRate (ttwTheta N r) j ω))
    convert hpi using 1; ext ω; exact (ttRate_ttwTheta N r i ω).symm
  have hy : ∀ i (ω₁ : TTWOmega1 N r) (ω₂ : TTWOmega2 N),
      ttwY N r i (ω₁, ω₂) = ttwEta0 N r i ω₁ + ttwNoise (ω₂ i) := fun i ω₁ ω₂ ↦ by
    simp only [ttwY, ttRate_ttwTheta]
  have hce : ∀ i, (ttwP N r)[ttwY N r i | rateSigmaAlg (ttRate (ttwTheta N r))] =ᵐ[ttwP N r]
      ttRate (ttwTheta N r) i := fun i ↦ by
    have heq : (fun ω : TTWOmega N r ↦ ttwEta0 N r i ω.1) = ttRate (ttwTheta N r) i := by
      ext ω; exact (ttRate_ttwTheta N r i ω).symm
    rw [← heq]
    refine (ae_eq_condExp_ttwSlice N r hm (ttwEta0 N r i)
      (hmeas_eta i).stronglyMeasurable.aestronglyMeasurable fun ω₁ ↦ ?_).symm
    rw [show (fun ω₂ ↦ ttwY N r i (ω₁, ω₂)) = fun ω₂ ↦ ttwEta0 N r i ω₁ + ttwNoise (ω₂ i) from
        funext (hy i ω₁),
      integral_add (integrable_const _) Integrable.of_finite, integral_const, ttwP2,
      integral_comp_eval (μ := fun _ : TensorIndex N ↦ ttwBoolCoin)
        (f := ttwNoise) Measurable.of_discrete.aestronglyMeasurable, integral_ttwBoolCoin]
    norm_num [ttwNoise]
  have hcond : iCondIndepFun (rateSigmaAlg (ttRate (ttwTheta N r))) hm (ttwY N r) (ttwP N r) := by
    rw [iCondIndepFun_iff_condExp_inter_preimage_eq_mul _ _ (fun _ ↦ Measurable.of_discrete)]
    intro S sets hsets
    let ψ : TensorIndex N → ℝ → ℝ := fun i y ↦
      ((sets i).indicator (fun _ ↦ (1 : ℝ)) (y + 1 / 2) +
        (sets i).indicator (fun _ ↦ (1 : ℝ)) (y - 1 / 2)) / 2
    have hψ_meas : ∀ i ∈ S, Measurable (ψ i) := fun i hi ↦
      (((measurable_const.indicator (hsets i hi)).comp (measurable_id.add_const _)).add
        ((measurable_const.indicator (hsets i hi)).comp (measurable_id.sub_const _))).div_const 2
    have hslice1 : ∀ i ω₁, ∫ ω₂ : TTWOmega2 N, (sets i).indicator (fun _ ↦ (1 : ℝ))
        (ttwEta0 N r i ω₁ + ttwNoise (ω₂ i)) ∂(ttwP2 N) = ψ i (ttwEta0 N r i ω₁) := fun i ω₁ ↦ by
      rw [ttwP2, integral_comp_eval (μ := fun _ : TensorIndex N ↦ ttwBoolCoin)
        (f := fun b : Bool ↦ (sets i).indicator (fun _ ↦ (1 : ℝ)) (ttwEta0 N r i ω₁ + ttwNoise b))
        Measurable.of_discrete.aestronglyMeasurable, integral_ttwBoolCoin]
      simp [ψ, ttwNoise, sub_eq_add_neg, add_comm]
    have hsingle : ∀ i ∈ S, (fun ω : TTWOmega N r ↦ ψ i (ttwEta0 N r i ω.1)) =ᵐ[ttwP N r]
        (ttwP N r)[(ttwY N r i ⁻¹' sets i).indicator fun _ ↦ (1 : ℝ) |
          rateSigmaAlg (ttRate (ttwTheta N r))] := fun i hi ↦ by
      refine ae_eq_condExp_ttwSlice N r hm (fun ω₁ ↦ ψ i (ttwEta0 N r i ω₁))
        ((hψ_meas i hi).comp (hmeas_eta i)).stronglyMeasurable.aestronglyMeasurable fun ω₁ ↦ ?_
      have heq : (fun ω₂ ↦ (ttwY N r i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ)) (ω₁, ω₂)) =
          fun ω₂ ↦ (sets i).indicator (fun _ ↦ (1 : ℝ)) (ttwEta0 N r i ω₁ + ttwNoise (ω₂ i)) := by
        ext ω₂; by_cases h : ttwY N r i (ω₁, ω₂) ∈ sets i
        · have h' : ttwEta0 N r i ω₁ + ttwNoise (ω₂ i) ∈ sets i := by rwa [← hy i ω₁ ω₂]
          rw [Set.indicator_of_mem (Set.mem_preimage.mpr h), Set.indicator_of_mem h']
        · have h' : ttwEta0 N r i ω₁ + ttwNoise (ω₂ i) ∉ sets i := by rwa [← hy i ω₁ ω₂]
          rw [Set.indicator_of_notMem (Set.mem_preimage.not.mpr h), Set.indicator_of_notMem h']
      rw [heq, hslice1]
    have hinter_meas : AEStronglyMeasurable[rateSigmaAlg (ttRate (ttwTheta N r))]
        (fun ω : TTWOmega N r ↦ ∏ i ∈ S, ψ i (ttwEta0 N r i ω.1)) (ttwP N r) :=
      (Finset.measurable_fun_prod S fun i hi ↦
        (hψ_meas i hi).comp (hmeas_eta i)).stronglyMeasurable.aestronglyMeasurable
    have hinter_slice : ∀ ω₁ : TTWOmega1 N r, ∫ ω₂ : TTWOmega2 N,
        ((⋂ i ∈ S, ttwY N r i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ))) (ω₁, ω₂) ∂(ttwP2 N) =
        ∏ i ∈ S, ψ i (ttwEta0 N r i ω₁) := by
      intro ω₁
      have hprod_ind : (fun ω₂ : TTWOmega2 N ↦
          ((⋂ i ∈ S, ttwY N r i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ))) (ω₁, ω₂)) =
          fun ω₂ ↦ ∏ i : TensorIndex N, if i ∈ S then
            (sets i).indicator (fun _ ↦ (1 : ℝ)) (ttwEta0 N r i ω₁ + ttwNoise (ω₂ i)) else 1 := by
        ext ω₂
        classical
        rw [Finset.prod_ite_mem, Finset.univ_inter]
        by_cases h : ∀ i ∈ S, ttwY N r i (ω₁, ω₂) ∈ sets i
        · rw [Set.indicator_of_mem (Set.mem_iInter₂.mpr h)]
          refine (Finset.prod_eq_one fun i hi ↦ ?_).symm
          rw [Set.indicator_of_mem (by rw [← hy i ω₁ ω₂]; exact h i hi)]
        · rw [Set.indicator_of_notMem fun hm ↦ h (Set.mem_iInter₂.mp hm)]
          push Not at h; rcases h with ⟨i, hi, hni⟩
          refine (Finset.prod_eq_zero hi ?_).symm
          have h' : ttwEta0 N r i ω₁ + ttwNoise (ω₂ i) ∉ sets i := by rwa [← hy i ω₁ ω₂]
          rw [Set.indicator_of_notMem h']
      have hind2 : iIndepFun (fun i (ω₂ : TTWOmega2 N) ↦ if i ∈ S then
          (sets i).indicator (fun _ ↦ (1 : ℝ)) (ttwEta0 N r i ω₁ + ttwNoise (ω₂ i)) else 1)
          (ttwP2 N) :=
        iIndepFun_pi (X := fun i b ↦ if i ∈ S then
          (sets i).indicator (fun _ ↦ (1 : ℝ)) (ttwEta0 N r i ω₁ + ttwNoise b) else 1)
          (fun _ ↦ Measurable.of_discrete.aemeasurable)
      rw [hprod_ind, hind2.integral_fun_prod_eq_prod_integral
        (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)]
      trans ∏ i : TensorIndex N, if i ∈ S then ψ i (ttwEta0 N r i ω₁) else 1
      · exact Finset.prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [hi, hslice1]
      · rw [Finset.prod_ite_mem, Finset.univ_inter]
    have hprod_ae : (fun ω : TTWOmega N r ↦ ∏ i ∈ S, ψ i (ttwEta0 N r i ω.1)) =ᵐ[ttwP N r]
        ∏ i ∈ S, (ttwP N r)[(ttwY N r i ⁻¹' sets i).indicator fun _ ↦ (1 : ℝ) |
          rateSigmaAlg (ttRate (ttwTheta N r))] := by
      filter_upwards [(Finset.eventually_all S).mpr hsingle] with ω hω
      simp only [Finset.prod_apply]; exact Finset.prod_congr rfl hω
    exact (ae_eq_condExp_ttwSlice N r hm (fun ω₁ ↦ ∏ i ∈ S, ψ i (ttwEta0 N r i ω₁))
      hinter_meas hinter_slice).symm.trans hprod_ae
  refine ⟨fun _ ↦ Measurable.of_discrete, fun _ ↦ Measurable.of_discrete,
    fun _ ↦ MemLp.of_discrete, fun _ ↦ MemLp.of_discrete, hcond, hce, fun i ↦ ?_⟩
  rw [condVar]
  have hsq : (fun ω ↦ (ttwY N r i ω -
      (ttwP N r)[ttwY N r i | rateSigmaAlg (ttRate (ttwTheta N r))] ω) ^ 2) =ᵐ[ttwP N r]
      fun _ ↦ (1 / 4 : ℝ) := by
    filter_upwards [hce i] with ω hω
    rw [hω, ttwY, add_sub_cancel_left]; cases ω.2 i <;> norm_num [ttwNoise]
  exact (condExp_congr_ae hsq).trans (condExp_const hm (1 / 4 : ℝ)).eventuallyEq

private noncomputable def ttwCobs (M : ℕ) (r : Fin (M - 1) → ℕ) (T : Finset (Fin M)) : ℝ :=
  cov[ttwY (fun _ ↦ 2) r (fun _ ↦ 0), ttwY (fun _ ↦ 2) r (fun m ↦ if m ∈ T then 0 else 1);
    ttwP (fun _ ↦ 2) r]

private lemma ttwCobs_spec (M : ℕ) (r : Fin (M - 1) → ℕ) :
    ∀ T ⊂ Finset.univ, ∀ i j : TensorIndex (fun _ : Fin M ↦ 2), IsExactSharing T i j →
      ttwCobs M r T = cov[ttwY (fun _ ↦ 2) r i, ttwY (fun _ ↦ 2) r j; ttwP (fun _ ↦ 2) r] := by
  intro T hTsub i j hij
  have _ := isProb_ttwP (fun _ : Fin M ↦ 2) r
  have hθ := isTTPrior_ttw (fun _ : Fin M ↦ 2) r
  have hY := isCondObsTensor_ttw (fun _ : Fin M ↦ 2) r
  let i_T : TensorIndex (fun _ : Fin M ↦ 2) := fun _ ↦ 0
  let j_T : TensorIndex (fun _ : Fin M ↦ 2) := fun m ↦ if m ∈ T then 0 else 1
  have hij_T : IsExactSharing T i_T j_T := by
    rw [isExactSharing_iff]; intro m; by_cases hm : m ∈ T <;> simp [i_T, j_T, hm]
  have hsm_T : sharedModes i_T j_T = T := (isExactSharing_def T i_T j_T).mp hij_T
  have hsm : sharedModes i j = T := (isExactSharing_def T i j).mp hij
  change cov[ttwY _ r i_T, ttwY _ r j_T; ttwP _ r] = cov[ttwY _ r i, ttwY _ r j; ttwP _ r]
  rw [hY.obsCov_eq_rateCov (ne_of_sharedModes_ssubset hTsub hsm_T),
    hY.obsCov_eq_rateCov (ne_of_sharedModes_ssubset hTsub hsm),
    tt_rateCov hθ i_T j_T, tt_rateCov hθ i j, hsm_T, hsm]

private lemma ttw_const_pack (M : ℕ) (r : Fin (M - 1) → ℕ) :
    let _ : IsProbabilityMeasure (ttwP (fun _ : Fin M ↦ 2) r) := isProb_ttwP _ r
    (∀ m : Fin M, 2 ≤ (fun _ : Fin M ↦ 2) m) ∧
    (∀ m : Fin M, (fun _ : Fin M ↦ (3 / 2 : ℝ)) m ≠ 0) ∧
    (∀ m : Fin M, (fun _ : Fin M ↦ (1 / 4 : ℝ)) m ≠ 0) ∧
    IsTTPrior (ttwP (fun _ : Fin M ↦ 2) r) (fun _ ↦ 2) r (ttwTheta _ r)
      (fun _ ↦ 3 / 2) (fun _ ↦ 1 / 4) ∧
    IsCondObsTensor (ttwP (fun _ : Fin M ↦ 2) r)
      (ttRate (ttwTheta (fun _ : Fin M ↦ 2) r)) (ttwY _ r) (fun _ ↦ 1 / 4) ∧
    (∀ T ⊂ Finset.univ, ∀ i j : TensorIndex (fun _ : Fin M ↦ 2), IsExactSharing T i j →
      ttwCobs M r T = cov[ttwY _ r i, ttwY _ r j; ttwP _ r]) :=
  ⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    isTTPrior_ttw _ r, isCondObsTensor_ttw _ r, ttwCobs_spec M r⟩

/-- Concrete `StandardBorelSpace` disproof of Lemma `lem:TT-monomials`: at `M = 6`,
`r = fun _ ↦ 2`, `N = fun _ ↦ 2`, `p = 2` (1-indexed `p = 3` with `1 < 3 < 5` and all bonds
`r_2, r_3, r_4, r_5` in-bounds), all four monomial equations and `eq:TT-int-id1` fail. -/
theorem disproof_lem_TT_monomials :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : @StandardBorelSpace Ω mΩ)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (N : Fin 6 → ℕ) (r : Fin 5 → ℕ) (θ : (p : Fin 6) → TTCoreIdx r N p → Ω → ℝ)
      (μ σSq : Fin 6 → ℝ) (Y : TensorIndex N → Ω → ℝ) (φ : ℝ → ℝ)
      (C_obs : Finset (Fin 6) → ℝ),
      (∀ m, 2 ≤ N m) ∧ (∀ ℓ, 0 < r ℓ) ∧ (∀ m, μ m ≠ 0) ∧ (∀ m, σSq m ≠ 0) ∧
      IsTTPrior P N r θ μ σSq ∧ IsCondObsTensor P (ttRate θ) Y φ ∧
      (∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
        C_obs T = cov[Y i, Y j; P]) ∧
      pureTerm C_obs {3} ≠ (r 2 * r 3 * r 4 : ℝ) * μ 2 ^ 2 * σSq 3 * μ 4 ^ 2 *
        (μ 0 ^ 2 * μ 1 ^ 2 * μ 5 ^ 2) ∧
      pureTerm C_obs {2, 3} ≠ (r 2 * r 3 * r 4 : ℝ) * σSq 2 * σSq 3 * μ 4 ^ 2 *
        (μ 0 ^ 2 * μ 1 ^ 2 * μ 5 ^ 2) ∧
      pureTerm C_obs {1, 4} ≠ (r 1 * r 2 * r 3 * r 4 : ℝ) * σSq 1 * μ 2 ^ 2 * σSq 4 *
        (μ 0 ^ 2 * μ 3 ^ 2 * μ 5 ^ 2) ∧
      pureTerm C_obs {1, 2, 4} ≠ (r 1 * r 2 * r 3 * r 4 : ℝ) * σSq 1 * σSq 2 * σSq 4 *
        (μ 0 ^ 2 * μ 3 ^ 2 * μ 5 ^ 2) ∧
      pureTerm C_obs {2, 3} / pureTerm C_obs {3} ≠ σSq 2 / μ 2 ^ 2 := by
  let N : Fin 6 → ℕ := fun _ ↦ 2; let r : Fin 5 → ℕ := fun _ ↦ 2
  have _ := isProb_ttwP N r
  obtain ⟨hN, hμ, hσ, hθ, hY, hC⟩ := ttw_const_pack 6 r
  have hr : ∀ ℓ, 0 < r ℓ := fun _ ↦ by decide
  have hprod : ∀ S : Finset (Fin 6),
      (∏ p ∈ S, (fun _ : Fin 6 ↦ (1 / 4 : ℝ)) p) *
        (∏ p ∈ Finset.univ \ S, (fun _ : Fin 6 ↦ (3 / 2 : ℝ)) p ^ 2) =
        ((1 / 4 : ℝ) ^ S.card) * ((9 / 4 : ℝ) ^ (6 - S.card)) := fun S ↦ by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin]
    norm_num
  have hid := tt_int_id1_true hθ hY hN hr hμ (ttwCobs 6 r) hC (2 : Fin 5) (by decide) (hσ 3)
  refine ⟨TTWOmega N r, inferInstance, inferInstance, ttwP N r, inferInstance,
    N, r, ttwTheta N r, fun _ ↦ 3 / 2, fun _ ↦ 1 / 4, ttwY N r, fun _ ↦ 1 / 4,
    ttwCobs 6 r, hN, hr, hμ, hσ, hθ, hY, hC, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tt_obsPureTerm_singleton hθ hY (by omega) hN _ hC 3, ttMonomial_def, mul_assoc, hprod,
      Fin.prod_univ_five]
    simp [ttAlpha_def, ttLeftMode_def, ttRightMode_def, r]; norm_num
  · rw [tt_obsPureTerm_pair hθ hY (by omega) hN _ hC 2 3, ttMonomial_def, mul_assoc, hprod,
      Fin.prod_univ_five]
    simp [ttAlpha_def, ttLeftMode_def, ttRightMode_def, r]; norm_num
  · rw [tt_obsPureTerm_pair hθ hY (by omega) hN _ hC 1 4, ttMonomial_def, mul_assoc, hprod,
      Fin.prod_univ_five]
    simp [ttAlpha_def, ttLeftMode_def, ttRightMode_def, r]; norm_num
  · rw [tt_obsPureTerm_triple hθ hY (by omega) hN _ hC 1 2 4, ttMonomial_def, mul_assoc, hprod,
      Fin.prod_univ_five]
    simp [ttAlpha_def, ttLeftMode_def, ttRightMode_def, r]; norm_num
  · have hid' : pureTerm (ttwCobs 6 r) {2, 3} / pureTerm (ttwCobs 6 r) {3} =
        1 / 2 * (1 / 4 / (3 / 2) ^ 2) := by simpa [r] using hid
    rw [hid']; norm_num

/-- Concrete `StandardBorelSpace` disproof of `eq:TT-int-id1`: at `M = 4, r = ![2, 2, 2]`,
`v_{1,2} / v_2 ≠ σSq 1 / μ 1 ^ 2`. -/
theorem disproof_eq_TT_int_id1 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : @StandardBorelSpace Ω mΩ)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (N : Fin 4 → ℕ) (r : Fin 3 → ℕ) (θ : (p : Fin 4) → TTCoreIdx r N p → Ω → ℝ)
      (μ σSq : Fin 4 → ℝ) (Y : TensorIndex N → Ω → ℝ) (φ : ℝ → ℝ)
      (C_obs : Finset (Fin 4) → ℝ),
      (∀ m, 2 ≤ N m) ∧ (∀ ℓ, 0 < r ℓ) ∧ (∀ m, μ m ≠ 0) ∧ (∀ m, σSq m ≠ 0) ∧
      IsTTPrior P N r θ μ σSq ∧ IsCondObsTensor P (ttRate θ) Y φ ∧
      (∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
        C_obs T = cov[Y i, Y j; P]) ∧
      pureTerm C_obs {1, 2} / pureTerm C_obs {2} ≠ σSq 1 / μ 1 ^ 2 := by
  let N : Fin 4 → ℕ := fun _ ↦ 2; let r : Fin 3 → ℕ := fun _ ↦ 2
  have _ := isProb_ttwP N r
  obtain ⟨hN, hμ, hσ, hθ, hY, hC⟩ := ttw_const_pack 4 r
  have hr : ∀ ℓ, 0 < r ℓ := fun _ ↦ by decide
  have hid := tt_int_id1_true hθ hY hN hr hμ (ttwCobs 4 r) hC (1 : Fin 3) (by decide) (hσ 2)
  refine ⟨TTWOmega N r, inferInstance, inferInstance, ttwP N r, inferInstance,
    N, r, ttwTheta N r, fun _ ↦ 3 / 2, fun _ ↦ 1 / 4, ttwY N r, fun _ ↦ 1 / 4,
    ttwCobs 4 r, hN, hr, hμ, hσ, hθ, hY, hC, ?_⟩
  have hid' : pureTerm (ttwCobs 4 r) {1, 2} / pureTerm (ttwCobs 4 r) {2} =
      1 / 2 * (1 / 4 / (3 / 2) ^ 2) := by simpa [r] using hid
  rw [hid']; norm_num

/-- Concrete `StandardBorelSpace` disproof of `thm:TT-interior-estimator` (`eq:tt:closed`):
at `M = 4, r = ![2, 2, 2]`, the paper's interior estimator gives `1 ≠ 2`. -/
theorem disproof_thm_TT_interior_estimator :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : @StandardBorelSpace Ω mΩ)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (N : Fin 4 → ℕ) (r : Fin 3 → ℕ) (θ : (p : Fin 4) → TTCoreIdx r N p → Ω → ℝ)
      (μ σSq : Fin 4 → ℝ) (Y : TensorIndex N → Ω → ℝ) (φ : ℝ → ℝ)
      (C_obs : Finset (Fin 4) → ℝ),
      (∀ m, 2 ≤ N m) ∧ (∀ ℓ, 0 < r ℓ) ∧ (∀ m, μ m ≠ 0) ∧ (∀ m, σSq m ≠ 0) ∧
      IsTTPrior P N r θ μ σSq ∧ IsCondObsTensor P (ttRate θ) Y φ ∧
      (∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
        C_obs T = cov[Y i, Y j; P]) ∧
      (pureTerm C_obs {1, 2} * pureTerm C_obs {0, 3}) /
        (pureTerm C_obs {2} * pureTerm C_obs {0, 1, 3}) ≠ (r 1 : ℝ) := by
  let N : Fin 4 → ℕ := fun _ ↦ 2; let r : Fin 3 → ℕ := fun _ ↦ 2
  have _ := isProb_ttwP N r
  obtain ⟨hN, hμ, hσ, hθ, hY, hC⟩ := ttw_const_pack 4 r
  have hr : ∀ ℓ, 0 < r ℓ := fun _ ↦ by decide
  have hrat := tt_paper_interior_estimator_eq_ratio hθ hY hN hr hμ (ttwCobs 4 r) hC
    (1 : Fin 3) (by decide) (by decide) (hσ 0) (hσ 1) (hσ 2) (hσ 3)
  refine ⟨TTWOmega N r, inferInstance, inferInstance, ttwP N r, inferInstance,
    N, r, ttwTheta N r, fun _ ↦ 3 / 2, fun _ ↦ 1 / 4, ttwY N r, fun _ ↦ 1 / 4,
    ttwCobs 4 r, hN, hr, hμ, hσ, hθ, hY, hC, ?_⟩
  have hrat' : (pureTerm (ttwCobs 4 r) {1, 2} * pureTerm (ttwCobs 4 r) {0, 3}) /
      (pureTerm (ttwCobs 4 r) {2} * pureTerm (ttwCobs 4 r) {0, 1, 3}) = 1 := by
    simpa [r] using hrat
  rw [hrat']; norm_num [r]

/-- Concrete `StandardBorelSpace` disproof of `eq:TT-right-id1` and `eq:TT-right-id2`:
at `M = 4, r = ![2, 2, 2]`, both right-boundary intermediate identities fail. -/
theorem disproof_eq_TT_right_id1_and_id2 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : @StandardBorelSpace Ω mΩ)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (N : Fin 4 → ℕ) (r : Fin 3 → ℕ) (θ : (p : Fin 4) → TTCoreIdx r N p → Ω → ℝ)
      (μ σSq : Fin 4 → ℝ) (Y : TensorIndex N → Ω → ℝ) (φ : ℝ → ℝ)
      (C_obs : Finset (Fin 4) → ℝ),
      (∀ m, 2 ≤ N m) ∧ (∀ ℓ, 0 < r ℓ) ∧ (∀ m, μ m ≠ 0) ∧ (∀ m, σSq m ≠ 0) ∧
      IsTTPrior P N r θ μ σSq ∧ IsCondObsTensor P (ttRate θ) Y φ ∧
      (∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
        C_obs T = cov[Y i, Y j; P]) ∧
      pureTerm C_obs {2, 3} / pureTerm C_obs {3} ≠ σSq 2 / μ 2 ^ 2 ∧
      pureTerm C_obs {0, 2} / pureTerm C_obs {0} ≠ (1 / (r 2 : ℝ)) * (σSq 2 / μ 2 ^ 2) := by
  let N : Fin 4 → ℕ := fun _ ↦ 2; let r : Fin 3 → ℕ := fun _ ↦ 2
  have _ := isProb_ttwP N r
  obtain ⟨hN, hμ, hσ, hθ, hY, hC⟩ := ttw_const_pack 4 r
  have hr : ∀ ℓ, 0 < r ℓ := fun _ ↦ by decide
  have hid1 := tt_right_id1_true hθ hY hN hr hμ (ttwCobs 4 r) hC (M := 4) (by omega) (hσ 3)
  have hid2 := tt_right_id2_true hθ hY hN hr hμ (ttwCobs 4 r) hC (M := 4) le_rfl (hσ 0)
  change pureTerm (ttwCobs 4 r) {2, 3} / pureTerm (ttwCobs 4 r) {3} =
    (1 / (r 1 : ℝ)) * ((1 / 4 : ℝ) / (3 / 2 : ℝ) ^ 2) at hid1
  change pureTerm (ttwCobs 4 r) {0, 2} / pureTerm (ttwCobs 4 r) {0} =
    (1 / ((r 1 : ℝ) * (r 2 : ℝ))) * ((1 / 4 : ℝ) / (3 / 2 : ℝ) ^ 2) at hid2
  refine ⟨TTWOmega N r, inferInstance, inferInstance, ttwP N r, inferInstance,
    N, r, ttwTheta N r, fun _ ↦ 3 / 2, fun _ ↦ 1 / 4, ttwY N r, fun _ ↦ 1 / 4,
    ttwCobs 4 r, hN, hr, hμ, hσ, hθ, hY, hC, ?_⟩
  rw [hid1, hid2]; refine ⟨?_, ?_⟩ <;> (dsimp [r]; norm_num)

/-- Concrete `StandardBorelSpace` disproof of `thm:TT-boundary-estimators` at `M = 3`:
1-indexed mode `M - 3 = 0` is out of `{1, 2, 3}`, and under the Appendix B.1 `M = 3` realization
`r_2 = v_{1,2} v_0 / (v_2 v_{0,1})` with `r = ![2, 2]` it gives `1 ≠ 2`. -/
theorem disproof_thm_TT_boundary_estimators_m3 :
    (3 - 3 : ℕ) ∉ Set.Icc (1 : ℕ) 3 ∧
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : @StandardBorelSpace Ω mΩ)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (N : Fin 3 → ℕ) (r : Fin 2 → ℕ) (θ : (p : Fin 3) → TTCoreIdx r N p → Ω → ℝ)
      (μ σSq : Fin 3 → ℝ) (Y : TensorIndex N → Ω → ℝ) (φ : ℝ → ℝ)
      (C_obs : Finset (Fin 3) → ℝ),
      (∀ m, 2 ≤ N m) ∧ (∀ ℓ, 0 < r ℓ) ∧ (∀ m, μ m ≠ 0) ∧ (∀ m, σSq m ≠ 0) ∧
      IsTTPrior P N r θ μ σSq ∧ IsCondObsTensor P (ttRate θ) Y φ ∧
      (∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
        C_obs T = cov[Y i, Y j; P]) ∧
      (pureTerm C_obs {1, 2} * pureTerm C_obs {0}) /
        (pureTerm C_obs {2} * pureTerm C_obs {0, 1}) ≠ (r 1 : ℝ) := by
  refine ⟨by decide, ?_⟩
  let N : Fin 3 → ℕ := fun _ ↦ 2; let r : Fin 2 → ℕ := fun _ ↦ 2
  have _ := isProb_ttwP N r
  obtain ⟨hN, hμ, hσ, hθ, hY, hC⟩ := ttw_const_pack 3 r
  have hr : ∀ ℓ, 0 < r ℓ := fun _ ↦ by decide
  have hrat := tt_paper_m3_r2_eq_ratio hθ hY hN hr hμ (ttwCobs 3 r) hC (hσ 0) (hσ 1) (hσ 2)
  refine ⟨TTWOmega N r, inferInstance, inferInstance, ttwP N r, inferInstance,
    N, r, ttwTheta N r, fun _ ↦ 3 / 2, fun _ ↦ 1 / 4, ttwY N r, fun _ ↦ 1 / 4,
    ttwCobs 3 r, hN, hr, hμ, hσ, hθ, hY, hC, ?_⟩
  rw [hrat]; norm_num [r]

/-- Concrete `StandardBorelSpace` disproof of the Appendix B.1 `M = 3` `r_2` formula
(`r = ![2, 3]` yields `3 / 2 ≠ 3`). -/
theorem disproof_appB_m3_r2 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : @StandardBorelSpace Ω mΩ)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (N : Fin 3 → ℕ) (r : Fin 2 → ℕ) (θ : (p : Fin 3) → TTCoreIdx r N p → Ω → ℝ)
      (μ σSq : Fin 3 → ℝ) (Y : TensorIndex N → Ω → ℝ) (φ : ℝ → ℝ)
      (C_obs : Finset (Fin 3) → ℝ),
      (∀ m, 2 ≤ N m) ∧ (∀ ℓ, 0 < r ℓ) ∧ (∀ m, μ m ≠ 0) ∧ (∀ m, σSq m ≠ 0) ∧
      IsTTPrior P N r θ μ σSq ∧ IsCondObsTensor P (ttRate θ) Y φ ∧
      (∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
        C_obs T = cov[Y i, Y j; P]) ∧
      (pureTerm C_obs {1, 2} * pureTerm C_obs {0}) /
        (pureTerm C_obs {2} * pureTerm C_obs {0, 1}) ≠ (r 1 : ℝ) := by
  let N : Fin 3 → ℕ := fun _ ↦ 2; let r : Fin 2 → ℕ := ![2, 3]
  have _ := isProb_ttwP N r
  obtain ⟨hN, hμ, hσ, hθ, hY, hC⟩ := ttw_const_pack 3 r
  have hr : ∀ ℓ, 0 < r ℓ := fun ℓ ↦ by
    have hℓ : ℓ.1 = 0 ∨ ℓ.1 = 1 := by omega
    rcases hℓ with h | h <;> [have h' : ℓ = 0 := Fin.ext h; have h' : ℓ = 1 := Fin.ext h] <;>
      (subst h'; decide)
  have hrat := tt_paper_m3_r2_eq_ratio hθ hY hN hr hμ (ttwCobs 3 r) hC (hσ 0) (hσ 1) (hσ 2)
  refine ⟨TTWOmega N r, inferInstance, inferInstance, ttwP N r, inferInstance,
    N, r, ttwTheta N r, fun _ ↦ 3 / 2, fun _ ↦ 1 / 4, ttwY N r, fun _ ↦ 1 / 4,
    ttwCobs 3 r, hN, hr, hμ, hσ, hθ, hY, hC, ?_⟩
  rw [hrat]; norm_num [r]

/-- Concrete `StandardBorelSpace` disproof of the Appendix B.1 `M = 4` formulas for `r_2` and `r_3`:
at `r = ![2, 2, 3]`, the paper's `r_2` formula gives `1 ≠ 2` and `r_3` gives `2 ≠ 3`. -/
theorem disproof_appB_m4_r2_and_r3 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : @StandardBorelSpace Ω mΩ)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (N : Fin 4 → ℕ) (r : Fin 3 → ℕ) (θ : (p : Fin 4) → TTCoreIdx r N p → Ω → ℝ)
      (μ σSq : Fin 4 → ℝ) (Y : TensorIndex N → Ω → ℝ) (φ : ℝ → ℝ)
      (C_obs : Finset (Fin 4) → ℝ),
      (∀ m, 2 ≤ N m) ∧ (∀ ℓ, 0 < r ℓ) ∧ (∀ m, μ m ≠ 0) ∧ (∀ m, σSq m ≠ 0) ∧
      IsTTPrior P N r θ μ σSq ∧ IsCondObsTensor P (ttRate θ) Y φ ∧
      (∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
        C_obs T = cov[Y i, Y j; P]) ∧
      (pureTerm C_obs {1, 2} * pureTerm C_obs {0, 3}) /
        (pureTerm C_obs {2} * pureTerm C_obs {0, 1, 3}) ≠ (r 1 : ℝ) ∧
      (pureTerm C_obs {2, 3} * pureTerm C_obs {0, 1}) /
        (pureTerm C_obs {1} * pureTerm C_obs {0, 2, 3}) ≠ (r 2 : ℝ) := by
  let N : Fin 4 → ℕ := fun _ ↦ 2; let r : Fin 3 → ℕ := ![2, 2, 3]
  have _ := isProb_ttwP N r
  obtain ⟨hN, hμ, hσ, hθ, hY, hC⟩ := ttw_const_pack 4 r
  have hr : ∀ ℓ, 0 < r ℓ := fun ℓ ↦ by
    have hℓ : ℓ.1 = 0 ∨ ℓ.1 = 1 ∨ ℓ.1 = 2 := by omega
    rcases hℓ with h | h | h <;> [have h' : ℓ = 0 := Fin.ext h;
      have h' : ℓ = 1 := Fin.ext h; have h' : ℓ = 2 := Fin.ext h] <;> (subst h'; decide)
  have h2 := tt_paper_m4_r2_eq_ratio hθ hY hN hr hμ (ttwCobs 4 r) hC (hσ 0) (hσ 2) (hσ 3) (hσ 1)
  have h3 := tt_paper_m4_r3_eq_r0 hθ hY hN hr hμ (ttwCobs 4 r) hC (hσ 0) (hσ 2) (hσ 3) (hσ 1)
  refine ⟨TTWOmega N r, inferInstance, inferInstance, ttwP N r, inferInstance,
    N, r, ttwTheta N r, fun _ ↦ 3 / 2, fun _ ↦ 1 / 4, ttwY N r, fun _ ↦ 1 / 4,
    ttwCobs 4 r, hN, hr, hμ, hσ, hθ, hY, hC, ?_⟩
  rw [h2, h3]; norm_num [r]

/-- **Joint Non-Vacuity Witness** on a concrete `StandardBorelSpace` probability space
(`M = 4`, `r = ![2, 3, 2]`, `N = fun _ ↦ 2`, `μ ≡ 3 / 2`, `σSq ≡ 1 / 4`, `φ ≡ 1 / 4`):
verifies all hypotheses jointly and confirms that the left boundary, sharp interior repair,
right boundary, and universal mean-plus-covariance estimators all recover `(2, 3, 2)`. -/
theorem tt_joint_nonvacuity_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : @StandardBorelSpace Ω mΩ)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (N : Fin 4 → ℕ) (θ : (p : Fin 4) → TTCoreIdx ![2, 3, 2] N p → Ω → ℝ)
      (μ σSq : Fin 4 → ℝ) (Y : TensorIndex N → Ω → ℝ) (φ : ℝ → ℝ)
      (i₀ : TensorIndex N) (C_obs : Finset (Fin 4) → ℝ),
      (∀ m, 2 ≤ N m) ∧ (∀ m, μ m ≠ 0) ∧ (∀ m, σSq m ≠ 0) ∧
      IsTTPrior P N ![2, 3, 2] θ μ σSq ∧ IsCondObsTensor P (ttRate θ) Y φ ∧
      (∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
        C_obs T = cov[Y i, Y j; P]) ∧
      (pureTerm C_obs {0, 1} * pureTerm C_obs {2}) /
        (pureTerm C_obs {1} * pureTerm C_obs {0, 2}) = (2 : ℝ) ∧
      (pureTerm C_obs {0, 1, 2} * pureTerm C_obs {0, 3}) /
        (pureTerm C_obs {0, 2} * pureTerm C_obs {0, 1, 3}) = (3 : ℝ) ∧
      (pureTerm C_obs {2, 3} * pureTerm C_obs {0}) /
        (pureTerm C_obs {3} * pureTerm C_obs {0, 2}) = (2 : ℝ) ∧
      (∀ b : Fin 3, ((∫ ω, Y i₀ ω ∂P) ^ 2 *
          pureTerm C_obs {⟨b.1, by omega⟩, ⟨b.1 + 1, by omega⟩}) /
        (pureTerm C_obs {⟨b.1, by omega⟩} * pureTerm C_obs {⟨b.1 + 1, by omega⟩}) =
          ((![2, 3, 2] : Fin 3 → ℕ) b : ℝ)) := by
  let N : Fin 4 → ℕ := fun _ ↦ 2; let r : Fin 3 → ℕ := ![2, 3, 2]
  let i₀ : TensorIndex N := fun _ ↦ 0
  have _ := isProb_ttwP N r
  obtain ⟨hN, hμ, hσ, hθ, hY, hC⟩ := ttw_const_pack 4 r
  have hr : ∀ ℓ, 0 < r ℓ := fun ℓ ↦ by
    have hℓ : ℓ.1 = 0 ∨ ℓ.1 = 1 ∨ ℓ.1 = 2 := by omega
    rcases hℓ with h | h | h <;> [have h' : ℓ = 0 := Fin.ext h;
      have h' : ℓ = 1 := Fin.ext h; have h' : ℓ = 2 := Fin.ext h] <;> (subst h'; decide)
  have hL := tt_left_boundary_identifiability hθ hY hN hr hμ (ttwCobs 4 r) hC (by omega)
    (hσ 0) (hσ 1) (hσ 2)
  have hI := tt_m4_r2_repair hθ hY hN hr hμ (ttwCobs 4 r) hC (hσ 0) (hσ 2) (hσ 3) (hσ 1)
  have hR := tt_m4_r3_repair hθ hY hN hr hμ (ttwCobs 4 r) hC (hσ 0) (hσ 2) (hσ 3)
  have hU := fun b : Fin 3 ↦ tt_universal_mean_cov_identifiability hθ hY hN hr hμ (ttwCobs 4 r)
    hC (by omega) i₀ b (hσ ⟨b.1, by omega⟩) (hσ ⟨b.1 + 1, by omega⟩)
  refine ⟨TTWOmega N r, inferInstance, inferInstance, ttwP N r, inferInstance,
    N, ttwTheta N r, fun _ ↦ 3 / 2, fun _ ↦ 1 / 4, ttwY N r, fun _ ↦ 1 / 4,
    i₀, ttwCobs 4 r, hN, hμ, hσ, hθ, hY, hC, ?_⟩
  exact ⟨by simpa [r] using hL, by simpa [r] using hI, by simpa [r] using hR,
    fun b ↦ by simpa [r] using hU b⟩

end TTWitnessAndDisproofs

end Papers.arxiv_2510_14523
