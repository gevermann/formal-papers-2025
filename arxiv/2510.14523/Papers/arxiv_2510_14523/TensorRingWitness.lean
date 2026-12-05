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

public import Papers.arxiv_2510_14523.TensorRingIdentifiability

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Tensor Ring Joint Non-Vacuity Witness and Errata Disproofs

Constructs a concrete `StandardBorelSpace` probability-space witness (`M = 3`, `r = ![2, 3, 4]`,
`N ≡ 2`) and proves disproofs of the erroneous Tensor Ring identities in Appendix A.4
(`app:tensor_ring`) and Appendix B.1 of *On the Identifiability of Tensor Ranks via Prior
Predictive Matching* (`arXiv:2510.14523v2`):

* `disprove_lem_TR_moments_final_single`: refutes `eq:TR-singleton` (`r_p^2` vs. true `r_p`)
  at `M = 3`, `r ≡ 2`, `N ≡ 2`.
* `disprove_lem_TR_moments_final_adj`: refutes `eq:TR-adjacent` (`∏ r_k` vs. true
  `r_{p-1} r_p r_{p+1} ∏_{k ∉ {p-1,p,p+1}} r_k^2`) at `M = 4`, `r ≡ 2`, `N ≡ 2`.
* `disprove_prop_TR_rank_ratio`: refutes `eq:TR-ratio` (`ξ_p = r_p r_{p-1} / r_{p+1}`) and the
  rank-log equation `C *ᵥ log r = log ξ` (`eq:TR-circulant-eq`) at `M = 3`, `r = ![2, 3, 4]`.
* `tr_joint_nonvacuity_witness`: verifies all TR standing hypotheses jointly on a
  `StandardBorelSpace` witness at `M = 3`, `r = ![2, 3, 4]`, `N ≡ 2`, recovering `(2, 3, 4)` via
  both `tr_xi_eq_rank` and `tr_direct_log_rank_unique` while refuting `eq:TR-ratio`.
-/

public section

namespace Papers.arxiv_2510_14523

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ENNReal

section TRWitnessAndDisproofs

private noncomputable def trwBoolCoin : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count
private lemma isProb_trwBoolCoin : IsProbabilityMeasure trwBoolCoin := ⟨by
  rw [trwBoolCoin, smul_apply, smul_eq_mul, Measure.count_univ]; norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
private lemma integral_trwBoolCoin (f : Bool → ℝ) :
    ∫ b, f b ∂trwBoolCoin = (f false + f true) / 2 := by
  rw [trwBoolCoin, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    integral_fintype (μ := Measure.count) (Integrable.of_finite (f := f))]
  simp [smul_eq_mul]; ring

private abbrev TRWIdx {M : ℕ} [NeZero M] (N r : Fin M → ℕ) : Type :=
  Σ p : Fin M, TRCoreIdx r N p
private abbrev TRWOmega1 {M : ℕ} [NeZero M] (N r : Fin M → ℕ) : Type := TRWIdx N r → Bool
private abbrev TRWOmega2 {M : ℕ} (N : Fin M → ℕ) : Type := TensorIndex N → Bool
private abbrev TRWOmega {M : ℕ} [NeZero M] (N r : Fin M → ℕ) : Type :=
  TRWOmega1 N r × TRWOmega2 N

private noncomputable def trwP1 {M : ℕ} [NeZero M] (N r : Fin M → ℕ) :
    Measure (TRWOmega1 N r) := let _ := isProb_trwBoolCoin; Measure.pi fun _ ↦ trwBoolCoin
private noncomputable def trwP2 {M : ℕ} (N : Fin M → ℕ) : Measure (TRWOmega2 N) :=
  let _ := isProb_trwBoolCoin; Measure.pi fun _ ↦ trwBoolCoin
private noncomputable def trwP {M : ℕ} [NeZero M] (N r : Fin M → ℕ) :
    Measure (TRWOmega N r) := (trwP1 N r).prod (trwP2 N)
private lemma isProb_trwP1 {M : ℕ} [NeZero M] (N r : Fin M → ℕ) :
    IsProbabilityMeasure (trwP1 N r) :=
  @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ fun _ ↦ isProb_trwBoolCoin
private lemma isProb_trwP2 {M : ℕ} (N : Fin M → ℕ) : IsProbabilityMeasure (trwP2 N) :=
  @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ fun _ ↦ isProb_trwBoolCoin
private lemma isProb_trwP {M : ℕ} [NeZero M] (N r : Fin M → ℕ) :
    IsProbabilityMeasure (trwP N r) :=
  @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ (isProb_trwP1 N r) (isProb_trwP2 N)

private noncomputable def trwTheta {M : ℕ} [NeZero M] (N r : Fin M → ℕ)
    (p : Fin M) (a : TRCoreIdx r N p) (ω : TRWOmega N r) : ℝ := cond (ω.1 ⟨p, a⟩) 2 1
private noncomputable def trwEta0 {M : ℕ} [NeZero M] (N r : Fin M → ℕ)
    (i : TensorIndex N) (ω₁ : TRWOmega1 N r) : ℝ :=
  ∑ s : TRBondTuple r, ∏ p : Fin M, cond (ω₁ ⟨p, trIdxMap r N p i s⟩) (2 : ℝ) 1
private noncomputable def trwNoise (b : Bool) : ℝ := cond b (1 / 2 : ℝ) (-(1 / 2 : ℝ))
private noncomputable def trwY {M : ℕ} [NeZero M] (N r : Fin M → ℕ)
    (i : TensorIndex N) (ω : TRWOmega N r) : ℝ := trRate (trwTheta N r) i ω + trwNoise (ω.2 i)

private lemma trRate_trwTheta {M : ℕ} [NeZero M] (N r : Fin M → ℕ)
    (i : TensorIndex N) (ω : TRWOmega N r) :
    trRate (trwTheta N r) i ω = trwEta0 N r i ω.1 := by
  rw [trRate_eq_rateOfFactors, rateOfFactors_def]; rfl

private lemma isTRPrior_trw {M : ℕ} [NeZero M] (N r : Fin M → ℕ) :
    let _ : IsProbabilityMeasure (trwP N r) := isProb_trwP N r
    IsTRPrior (trwP N r) N r (trwTheta N r) (fun _ ↦ 3 / 2) (fun _ ↦ 1 / 4) := by
  have _ := isProb_trwBoolCoin; have _ := isProb_trwP1 N r; have _ := isProb_trwP2 N
  have _ := isProb_trwP N r
  have hind1 : iIndepFun (fun (x : TRWIdx N r) (ω₁ : TRWOmega1 N r) ↦ cond (ω₁ x) (2 : ℝ) 1)
      (trwP1 N r) :=
    iIndepFun_pi (X := fun _ b ↦ cond b (2 : ℝ) 1) (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hmean : ∀ p a, ∫ ω, trwTheta N r p a ω ∂(trwP N r) = 3 / 2 := fun p a ↦ by
    rw [trwP, integral_prod _ Integrable.of_finite]
    have hf : (fun ω₁ : TRWOmega1 N r ↦
        ∫ ω₂ : TRWOmega2 N, trwTheta N r p a (ω₁, ω₂) ∂(trwP2 N)) =
        fun ω₁ ↦ cond (ω₁ ⟨p, a⟩) (2 : ℝ) 1 := by ext ω₁; simp [trwTheta]
    rw [hf, trwP1, integral_comp_eval (μ := fun _ : TRWIdx N r ↦ trwBoolCoin)
      (f := fun b : Bool ↦ cond b (2 : ℝ) 1) Measurable.of_discrete.aestronglyMeasurable,
      integral_trwBoolCoin]; norm_num
  refine ⟨fun _ _ ↦ Measurable.of_discrete, fun _ _ ↦ MemLp.of_discrete, ?_, hmean, ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets; rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind1
    have hpre : ∀ pa, (fun ω : TRWOmega N r ↦ trwTheta N r pa.1 pa.2 ω) ⁻¹' sets pa =
        Prod.fst ⁻¹' ((fun ω₁ : TRWOmega1 N r ↦ cond (ω₁ pa) (2 : ℝ) 1) ⁻¹' sets pa) :=
      fun _ ↦ rfl
    simp_rw [hpre, ← Set.preimage_iInter₂]
    rw [trwP, measurePreserving_fst.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
      hind1 S (sets := sets) hsets]
    exact Finset.prod_congr rfl fun _ _ ↦
      (measurePreserving_fst.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet).symm
  · intro p a
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hmean p a, trwP,
      integral_prod _ Integrable.of_finite]
    have hinner : (fun ω₁ : TRWOmega1 N r ↦
        ∫ ω₂ : TRWOmega2 N, (trwTheta N r p a (ω₁, ω₂) - 3 / 2) ^ 2 ∂(trwP2 N)) =
        fun ω₁ ↦ (cond (ω₁ ⟨p, a⟩) (2 : ℝ) 1 - 3 / 2) ^ 2 := by
      ext ω₁; simp only [trwTheta]; rw [integral_const]; simp
    rw [hinner, trwP1, integral_comp_eval (μ := fun _ : TRWIdx N r ↦ trwBoolCoin)
      (f := fun b : Bool ↦ (cond b (2 : ℝ) 1 - 3 / 2) ^ 2)
      Measurable.of_discrete.aestronglyMeasurable, integral_trwBoolCoin]; norm_num

private lemma ae_eq_condExp_trwSlice {M : ℕ} [NeZero M] (N r : Fin M → ℕ)
    (hm : rateSigmaAlg (trRate (trwTheta N r)) ≤ (inferInstance : MeasurableSpace (TRWOmega N r)))
    {f : TRWOmega N r → ℝ} (g₁ : TRWOmega1 N r → ℝ)
    (hgm : AEStronglyMeasurable[rateSigmaAlg (trRate (trwTheta N r))]
      (fun ω : TRWOmega N r ↦ g₁ ω.1) (trwP N r))
    (hslice : ∀ ω₁ : TRWOmega1 N r, ∫ ω₂ : TRWOmega2 N, f (ω₁, ω₂) ∂(trwP2 N) = g₁ ω₁) :
    (fun ω : TRWOmega N r ↦ g₁ ω.1) =ᵐ[trwP N r]
      (trwP N r)[f | rateSigmaAlg (trRate (trwTheta N r))] := by
  have _ := isProb_trwBoolCoin; have _ := isProb_trwP1 N r; have _ := isProb_trwP2 N
  have _ := isProb_trwP N r
  refine ae_eq_condExp_of_forall_setIntegral_eq hm Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite) ?_ hgm
  intro s hs _; rw [rateSigmaAlg_def] at hs; rcases hs with ⟨B, _, rfl⟩
  let s₁ : Set (TRWOmega1 N r) := (fun ω₁ i ↦ trwEta0 N r i ω₁) ⁻¹' B
  have hs_eq : (fun ω : TRWOmega N r ↦ fun i ↦ trRate (trwTheta N r) i ω) ⁻¹' B =
      s₁ ×ˢ Set.univ := by ext ⟨ω₁, ω₂⟩; simp [s₁, trRate_trwTheta N r _ (ω₁, ω₂)]
  rw [hs_eq, trwP, setIntegral_prod _ Integrable.of_finite.integrableOn,
    setIntegral_prod _ Integrable.of_finite.integrableOn]
  refine setIntegral_congr_fun MeasurableSet.of_discrete fun ω₁ _ ↦ ?_
  rw [setIntegral_univ, setIntegral_univ, hslice ω₁]; simp

private lemma isCondObsTensor_trw {M : ℕ} [NeZero M] (N r : Fin M → ℕ) :
    let _ : IsProbabilityMeasure (trwP N r) := isProb_trwP N r
    IsCondObsTensor (trwP N r) (trRate (trwTheta N r)) (trwY N r) (fun _ ↦ 1 / 4) := by
  have _ := isProb_trwBoolCoin; have _ := isProb_trwP1 N r; have _ := isProb_trwP2 N
  have _ := isProb_trwP N r
  have hm : rateSigmaAlg (trRate (trwTheta N r)) ≤
      (inferInstance : MeasurableSpace (TRWOmega N r)) :=
    rateSigmaAlg_le (fun _ ↦ Measurable.of_discrete)
  have hmeas_eta : ∀ i, Measurable[rateSigmaAlg (trRate (trwTheta N r))]
      (fun ω : TRWOmega N r ↦ trwEta0 N r i ω.1) := fun i ↦ by
    rw [rateSigmaAlg_def]
    have hpi := (measurable_pi_apply i).comp
      (comap_measurable (fun ω j ↦ trRate (trwTheta N r) j ω))
    convert hpi using 1; ext ω; exact (trRate_trwTheta N r i ω).symm
  have hy : ∀ i (ω₁ : TRWOmega1 N r) (ω₂ : TRWOmega2 N),
      trwY N r i (ω₁, ω₂) = trwEta0 N r i ω₁ + trwNoise (ω₂ i) := fun i ω₁ ω₂ ↦ by
    simp only [trwY, trRate_trwTheta]
  have hce : ∀ i, (trwP N r)[trwY N r i | rateSigmaAlg (trRate (trwTheta N r))] =ᵐ[trwP N r]
      trRate (trwTheta N r) i := fun i ↦ by
    have heq : (fun ω : TRWOmega N r ↦ trwEta0 N r i ω.1) = trRate (trwTheta N r) i := by
      ext ω; exact (trRate_trwTheta N r i ω).symm
    rw [← heq]
    refine (ae_eq_condExp_trwSlice N r hm (trwEta0 N r i)
      (hmeas_eta i).stronglyMeasurable.aestronglyMeasurable fun ω₁ ↦ ?_).symm
    rw [show (fun ω₂ ↦ trwY N r i (ω₁, ω₂)) = fun ω₂ ↦ trwEta0 N r i ω₁ + trwNoise (ω₂ i) from
        funext (hy i ω₁),
      integral_add (integrable_const _) Integrable.of_finite, integral_const, trwP2,
      integral_comp_eval (μ := fun _ : TensorIndex N ↦ trwBoolCoin)
        (f := trwNoise) Measurable.of_discrete.aestronglyMeasurable, integral_trwBoolCoin]
    norm_num [trwNoise]
  have hcond : iCondIndepFun (rateSigmaAlg (trRate (trwTheta N r))) hm (trwY N r) (trwP N r) := by
    rw [iCondIndepFun_iff_condExp_inter_preimage_eq_mul _ _ (fun _ ↦ Measurable.of_discrete)]
    intro S sets hsets
    let ψ : TensorIndex N → ℝ → ℝ := fun i y ↦
      ((sets i).indicator (fun _ ↦ (1 : ℝ)) (y + 1 / 2) +
        (sets i).indicator (fun _ ↦ (1 : ℝ)) (y - 1 / 2)) / 2
    have hψ_meas : ∀ i ∈ S, Measurable (ψ i) := fun i hi ↦
      (((measurable_const.indicator (hsets i hi)).comp (measurable_id.add_const _)).add
        ((measurable_const.indicator (hsets i hi)).comp (measurable_id.sub_const _))).div_const 2
    have hslice1 : ∀ i ω₁, ∫ ω₂ : TRWOmega2 N, (sets i).indicator (fun _ ↦ (1 : ℝ))
        (trwEta0 N r i ω₁ + trwNoise (ω₂ i)) ∂(trwP2 N) = ψ i (trwEta0 N r i ω₁) := fun i ω₁ ↦ by
      rw [trwP2, integral_comp_eval (μ := fun _ : TensorIndex N ↦ trwBoolCoin)
        (f := fun b : Bool ↦ (sets i).indicator (fun _ ↦ (1 : ℝ))
          (trwEta0 N r i ω₁ + trwNoise b))
        Measurable.of_discrete.aestronglyMeasurable, integral_trwBoolCoin]
      simp [ψ, trwNoise, sub_eq_add_neg, add_comm]
    have hsingle : ∀ i ∈ S, (fun ω : TRWOmega N r ↦ ψ i (trwEta0 N r i ω.1)) =ᵐ[trwP N r]
        (trwP N r)[(trwY N r i ⁻¹' sets i).indicator fun _ ↦ (1 : ℝ) |
          rateSigmaAlg (trRate (trwTheta N r))] := fun i hi ↦ by
      refine ae_eq_condExp_trwSlice N r hm (fun ω₁ ↦ ψ i (trwEta0 N r i ω₁))
        ((hψ_meas i hi).comp (hmeas_eta i)).stronglyMeasurable.aestronglyMeasurable fun ω₁ ↦ ?_
      have heq : (fun ω₂ ↦ (trwY N r i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ)) (ω₁, ω₂)) =
          fun ω₂ ↦ (sets i).indicator (fun _ ↦ (1 : ℝ)) (trwEta0 N r i ω₁ + trwNoise (ω₂ i)) := by
        ext ω₂; by_cases h : trwY N r i (ω₁, ω₂) ∈ sets i
        · have h' : trwEta0 N r i ω₁ + trwNoise (ω₂ i) ∈ sets i := by rwa [← hy i ω₁ ω₂]
          rw [Set.indicator_of_mem (Set.mem_preimage.mpr h), Set.indicator_of_mem h']
        · have h' : trwEta0 N r i ω₁ + trwNoise (ω₂ i) ∉ sets i := by rwa [← hy i ω₁ ω₂]
          rw [Set.indicator_of_notMem (Set.mem_preimage.not.mpr h), Set.indicator_of_notMem h']
      rw [heq, hslice1]
    have hinter_meas : AEStronglyMeasurable[rateSigmaAlg (trRate (trwTheta N r))]
        (fun ω : TRWOmega N r ↦ ∏ i ∈ S, ψ i (trwEta0 N r i ω.1)) (trwP N r) :=
      (Finset.measurable_fun_prod S fun i hi ↦
        (hψ_meas i hi).comp (hmeas_eta i)).stronglyMeasurable.aestronglyMeasurable
    have hinter_slice : ∀ ω₁ : TRWOmega1 N r, ∫ ω₂ : TRWOmega2 N,
        ((⋂ i ∈ S, trwY N r i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ))) (ω₁, ω₂) ∂(trwP2 N) =
        ∏ i ∈ S, ψ i (trwEta0 N r i ω₁) := by
      intro ω₁
      have hprod_ind : (fun ω₂ : TRWOmega2 N ↦
          ((⋂ i ∈ S, trwY N r i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ))) (ω₁, ω₂)) =
          fun ω₂ ↦ ∏ i : TensorIndex N, if i ∈ S then
            (sets i).indicator (fun _ ↦ (1 : ℝ)) (trwEta0 N r i ω₁ + trwNoise (ω₂ i)) else 1 := by
        ext ω₂
        classical
        rw [Finset.prod_ite_mem, Finset.univ_inter]
        by_cases h : ∀ i ∈ S, trwY N r i (ω₁, ω₂) ∈ sets i
        · rw [Set.indicator_of_mem (Set.mem_iInter₂.mpr h)]
          refine (Finset.prod_eq_one fun i hi ↦ ?_).symm
          rw [Set.indicator_of_mem (by rw [← hy i ω₁ ω₂]; exact h i hi)]
        · rw [Set.indicator_of_notMem fun hm ↦ h (Set.mem_iInter₂.mp hm)]
          push Not at h; rcases h with ⟨i, hi, hni⟩
          refine (Finset.prod_eq_zero hi ?_).symm
          have h' : trwEta0 N r i ω₁ + trwNoise (ω₂ i) ∉ sets i := by rwa [← hy i ω₁ ω₂]
          rw [Set.indicator_of_notMem h']
      have hind2 : iIndepFun (fun i (ω₂ : TRWOmega2 N) ↦ if i ∈ S then
          (sets i).indicator (fun _ ↦ (1 : ℝ)) (trwEta0 N r i ω₁ + trwNoise (ω₂ i)) else 1)
          (trwP2 N) :=
        iIndepFun_pi (X := fun i b ↦ if i ∈ S then
          (sets i).indicator (fun _ ↦ (1 : ℝ)) (trwEta0 N r i ω₁ + trwNoise b) else 1)
          (fun _ ↦ Measurable.of_discrete.aemeasurable)
      rw [hprod_ind, hind2.integral_fun_prod_eq_prod_integral
        (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)]
      trans ∏ i : TensorIndex N, if i ∈ S then ψ i (trwEta0 N r i ω₁) else 1
      · exact Finset.prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [hi, hslice1]
      · rw [Finset.prod_ite_mem, Finset.univ_inter]
    have hprod_ae : (fun ω : TRWOmega N r ↦ ∏ i ∈ S, ψ i (trwEta0 N r i ω.1)) =ᵐ[trwP N r]
        ∏ i ∈ S, (trwP N r)[(trwY N r i ⁻¹' sets i).indicator fun _ ↦ (1 : ℝ) |
          rateSigmaAlg (trRate (trwTheta N r))] := by
      filter_upwards [(Finset.eventually_all S).mpr hsingle] with ω hω
      simp only [Finset.prod_apply]; exact Finset.prod_congr rfl hω
    exact (ae_eq_condExp_trwSlice N r hm (fun ω₁ ↦ ∏ i ∈ S, ψ i (trwEta0 N r i ω₁))
      hinter_meas hinter_slice).symm.trans hprod_ae
  refine ⟨fun _ ↦ Measurable.of_discrete, fun _ ↦ Measurable.of_discrete,
    fun _ ↦ MemLp.of_discrete, fun _ ↦ MemLp.of_discrete, hcond, hce, fun i ↦ ?_⟩
  rw [condVar]
  have hsq : (fun ω ↦ (trwY N r i ω -
      (trwP N r)[trwY N r i | rateSigmaAlg (trRate (trwTheta N r))] ω) ^ 2) =ᵐ[trwP N r]
      fun _ ↦ (1 / 4 : ℝ) := by
    filter_upwards [hce i] with ω hω
    rw [hω, trwY, add_sub_cancel_left]; cases ω.2 i <;> norm_num [trwNoise]
  exact (condExp_congr_ae hsq).trans (condExp_const hm (1 / 4 : ℝ)).eventuallyEq

private noncomputable def trwCobs (M : ℕ) [NeZero M] (r : Fin M → ℕ) (T : Finset (Fin M)) : ℝ :=
  cov[trwY (fun _ ↦ 2) r (fun _ ↦ 0), trwY (fun _ ↦ 2) r (fun m ↦ if m ∈ T then 0 else 1);
    trwP (fun _ ↦ 2) r]

private lemma trwCobs_spec (M : ℕ) [NeZero M] (r : Fin M → ℕ) :
    ∀ T ⊂ Finset.univ, ∀ i j : TensorIndex (fun _ : Fin M ↦ 2), IsExactSharing T i j →
      trwCobs M r T = cov[trwY (fun _ ↦ 2) r i, trwY (fun _ ↦ 2) r j; trwP (fun _ ↦ 2) r] := by
  intro T hTsub i j hij
  have _ := isProb_trwP (fun _ : Fin M ↦ 2) r
  have hθ := isTRPrior_trw (fun _ : Fin M ↦ 2) r
  have hY := isCondObsTensor_trw (fun _ : Fin M ↦ 2) r
  let i_T : TensorIndex (fun _ : Fin M ↦ 2) := fun _ ↦ 0
  let j_T : TensorIndex (fun _ : Fin M ↦ 2) := fun m ↦ if m ∈ T then 0 else 1
  have hij_T : IsExactSharing T i_T j_T := by
    rw [isExactSharing_iff]; intro m; by_cases hm : m ∈ T <;> simp [i_T, j_T, hm]
  have hsm_T : sharedModes i_T j_T = T := (isExactSharing_def T i_T j_T).mp hij_T
  have hsm : sharedModes i j = T := (isExactSharing_def T i j).mp hij
  change cov[trwY _ r i_T, trwY _ r j_T; trwP _ r] = cov[trwY _ r i, trwY _ r j; trwP _ r]
  rw [hY.obsCov_eq_rateCov (ne_of_sharedModes_ssubset hTsub hsm_T),
    hY.obsCov_eq_rateCov (ne_of_sharedModes_ssubset hTsub hsm),
    tr_rateCov hθ i_T j_T, tr_rateCov hθ i j, hsm_T, hsm]

private lemma trw_const_pack (M : ℕ) [NeZero M] (r : Fin M → ℕ) :
    let _ : IsProbabilityMeasure (trwP (fun _ : Fin M ↦ 2) r) := isProb_trwP _ r
    (∀ m : Fin M, 2 ≤ (fun _ : Fin M ↦ 2) m) ∧
    (∀ m : Fin M, (fun _ : Fin M ↦ (3 / 2 : ℝ)) m ≠ 0) ∧
    (∀ m : Fin M, (fun _ : Fin M ↦ (1 / 4 : ℝ)) m ≠ 0) ∧
    IsTRPrior (trwP (fun _ : Fin M ↦ 2) r) (fun _ ↦ 2) r (trwTheta _ r)
      (fun _ ↦ 3 / 2) (fun _ ↦ 1 / 4) ∧
    IsCondObsTensor (trwP (fun _ : Fin M ↦ 2) r)
      (trRate (trwTheta (fun _ : Fin M ↦ 2) r)) (trwY _ r) (fun _ ↦ 1 / 4) ∧
    (∀ T ⊂ Finset.univ, ∀ i j : TensorIndex (fun _ : Fin M ↦ 2), IsExactSharing T i j →
      trwCobs M r T = cov[trwY _ r i, trwY _ r j; trwP _ r]) :=
  ⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    isTRPrior_trw _ r, isCondObsTensor_trw _ r, trwCobs_spec M r⟩

/-- Concrete `StandardBorelSpace` disproof of `eq:TR-singleton` (`lem:TR-moments`):
at `M = 3`, `r ≡ 2`, `N ≡ 2`, `v_{0}` uses `r_0`, not `r_0^2`. -/
theorem disprove_lem_TR_moments_final_single :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : @StandardBorelSpace Ω mΩ)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (N r : Fin 3 → ℕ) (θ : (p : Fin 3) → TRCoreIdx r N p → Ω → ℝ)
      (μ σSq : Fin 3 → ℝ) (Y : TensorIndex N → Ω → ℝ) (φ : ℝ → ℝ)
      (C_obs : Finset (Fin 3) → ℝ),
      (∀ m, 2 ≤ N m) ∧ (∀ k, 0 < r k) ∧ (∀ m, μ m ≠ 0) ∧ (∀ m, σSq m ≠ 0) ∧
      IsTRPrior P N r θ μ σSq ∧ IsCondObsTensor P (trRate θ) Y φ ∧
      (∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
        C_obs T = cov[Y i, Y j; P]) ∧
      pureTerm C_obs {0} ≠
        (∏ k ∈ Finset.univ \ ({0 - 1, 0} : Finset (Fin 3)), (r k : ℝ) ^ 2) *
          (r (0 - 1) : ℝ) * (r 0 : ℝ) ^ 2 * σSq 0 *
          ∏ k ∈ Finset.univ \ ({0} : Finset (Fin 3)), μ k ^ 2 := by
  let N : Fin 3 → ℕ := fun _ ↦ 2; let r : Fin 3 → ℕ := fun _ ↦ 2
  have _ := isProb_trwP N r
  obtain ⟨hN, hμ, hσ, hθ, hY, hC⟩ := trw_const_pack 3 r
  have hr : ∀ k, 0 < r k := fun _ ↦ by decide
  refine ⟨TRWOmega N r, inferInstance, inferInstance, trwP N r, inferInstance,
    N, r, trwTheta N r, fun _ ↦ 3 / 2, fun _ ↦ 1 / 4, trwY N r, fun _ ↦ 1 / 4,
    trwCobs 3 r, hN, hr, hμ, hσ, hθ, hY, hC, ?_⟩
  rw [tr_obsPureTerm_singleton_true (by omega) hθ hY hN _ hC 0]
  have h1 : (∏ k ∈ Finset.univ \ ({0 - 1, 0} : Finset (Fin 3)), (r k : ℝ) ^ 2) = 4 := by
    have hs : Finset.univ \ ({0 - 1, 0} : Finset (Fin 3)) = {1} := by decide
    rw [hs, Finset.prod_singleton]; norm_num [r]
  have h2 : (∏ k ∈ Finset.univ \ ({0} : Finset (Fin 3)), (3 / 2 : ℝ) ^ 2) = 81 / 16 := by
    have hs : Finset.univ \ ({0} : Finset (Fin 3)) = {1, 2} := by decide
    rw [hs, Finset.prod_pair (by decide)]; norm_num
  rw [h1, h2]; norm_num [r]

/-- Concrete `StandardBorelSpace` disproof of `eq:TR-adjacent` (`lem:TR-moments`):
at `M = 4`, `r ≡ 2`, `N ≡ 2`, `v_{0, 1}` retains `r_2^2 = 4` (not `r_2 = 2`), giving `32` times
variance/mean factors vs `16`. -/
theorem disprove_lem_TR_moments_final_adj :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : @StandardBorelSpace Ω mΩ)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (N r : Fin 4 → ℕ) (θ : (p : Fin 4) → TRCoreIdx r N p → Ω → ℝ)
      (μ σSq : Fin 4 → ℝ) (Y : TensorIndex N → Ω → ℝ) (φ : ℝ → ℝ)
      (C_obs : Finset (Fin 4) → ℝ),
      (∀ m, 2 ≤ N m) ∧ (∀ k, 0 < r k) ∧ (∀ m, μ m ≠ 0) ∧ (∀ m, σSq m ≠ 0) ∧
      IsTRPrior P N r θ μ σSq ∧ IsCondObsTensor P (trRate θ) Y φ ∧
      (∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
        C_obs T = cov[Y i, Y j; P]) ∧
      pureTerm C_obs {0, 1} ≠
        (∏ k : Fin 4, (r k : ℝ)) * σSq 0 * σSq 1 *
          ∏ k ∈ Finset.univ \ ({0, 1} : Finset (Fin 4)), μ k ^ 2 := by
  let N : Fin 4 → ℕ := fun _ ↦ 2; let r : Fin 4 → ℕ := fun _ ↦ 2
  have _ := isProb_trwP N r
  obtain ⟨hN, hμ, hσ, hθ, hY, hC⟩ := trw_const_pack 4 r
  have hr : ∀ k, 0 < r k := fun _ ↦ by decide
  refine ⟨TRWOmega N r, inferInstance, inferInstance, trwP N r, inferInstance,
    N, r, trwTheta N r, fun _ ↦ 3 / 2, fun _ ↦ 1 / 4, trwY N r, fun _ ↦ 1 / 4,
    trwCobs 4 r, hN, hr, hμ, hσ, hθ, hY, hC, ?_⟩
  nth_rw 1 [show ({0, 1} : Finset (Fin 4)) = {0, 0 + 1} from rfl]
  rw [tr_obsPureTerm_adj_true (by omega) hθ hY hN _ hC 0,
    show ({0, 0 + 1} : Finset (Fin 4)) = {0, 1} from rfl]
  dsimp only
  have h1 : (∏ k ∈ Finset.univ \ ({0 - 1, 0, 1} : Finset (Fin 4)), (r k : ℝ) ^ 2) = 4 := by
    have hs : Finset.univ \ ({0 - 1, 0, 1} : Finset (Fin 4)) = {2} := by decide
    rw [hs, Finset.prod_singleton]; norm_num [r]
  have h2 : (∏ k ∈ Finset.univ \ ({0, 1} : Finset (Fin 4)), (3 / 2 : ℝ) ^ 2) = 81 / 16 := by
    have hs : Finset.univ \ ({0, 1} : Finset (Fin 4)) = {2, 3} := by decide
    rw [hs, Finset.prod_pair (by decide)]; norm_num
  have h3 : (∏ k : Fin 4, (r k : ℝ)) = 16 := by
    rw [Fin.prod_univ_four]; norm_num [r]
  rw [h1, h2, h3]; norm_num [r]

/-- Concrete `StandardBorelSpace` disproof of `prop:TR-rank-ratio` (`eq:TR-ratio`,
`eq:TR-circulant-eq`, and `C *ᵥ log r = log ξ`): at `M = 3`, `r = ![2, 3, 4]`, `N ≡ 2`,
`ξ_0 = 2 ≠ 2 * 4 / 3` and `(C *ᵥ log r)_0 ≠ log ξ_0`. -/
theorem disprove_prop_TR_rank_ratio :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : @StandardBorelSpace Ω mΩ)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (N r : Fin 3 → ℕ) (θ : (p : Fin 3) → TRCoreIdx r N p → Ω → ℝ)
      (μ σSq : Fin 3 → ℝ) (Y : TensorIndex N → Ω → ℝ) (φ : ℝ → ℝ)
      (i₀ : TensorIndex N) (C_obs : Finset (Fin 3) → ℝ),
      (∀ m, 2 ≤ N m) ∧ (∀ k, 0 < r k) ∧ (∀ m, μ m ≠ 0) ∧ (∀ m, σSq m ≠ 0) ∧
      IsTRPrior P N r θ μ σSq ∧ IsCondObsTensor P (trRate θ) Y φ ∧
      (∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
        C_obs T = cov[Y i, Y j; P]) ∧
      trXi (∫ ω, Y i₀ ω ∂P) (pureTerm C_obs {0}) (pureTerm C_obs {1})
          (pureTerm C_obs {0, 1}) ≠
        (r 0 : ℝ) * (r (0 - 1) : ℝ) / (r (0 + 1) : ℝ) ∧
      trCirculantMatrix 3 *ᵥ (fun p ↦ Real.log (r p : ℝ)) ≠
        fun p ↦ Real.log (trXi (∫ ω, Y i₀ ω ∂P) (pureTerm C_obs {p})
          (pureTerm C_obs {p + 1}) (pureTerm C_obs {p, p + 1})) := by
  let N : Fin 3 → ℕ := fun _ ↦ 2; let r : Fin 3 → ℕ := ![2, 3, 4]
  let i₀ : TensorIndex N := fun _ ↦ 0
  have _ := isProb_trwP N r
  obtain ⟨hN, hμ, hσ, hθ, hY, hC⟩ := trw_const_pack 3 r
  have hr : ∀ k, 0 < r k := fun k ↦ by fin_cases k <;> decide
  have hxi : ∀ p : Fin 3, trXi (∫ ω, trwY N r i₀ ω ∂(trwP N r)) (pureTerm (trwCobs 3 r) {p})
      (pureTerm (trwCobs 3 r) {p + 1}) (pureTerm (trwCobs 3 r) {p, p + 1}) = (r p : ℝ) :=
    fun p ↦ tr_xi_eq_rank le_rfl hθ hY hN hr hμ p (hσ p) (hσ (p + 1)) i₀ _ hC
  refine ⟨TRWOmega N r, inferInstance, inferInstance, trwP N r, inferInstance,
    N, r, trwTheta N r, fun _ ↦ 3 / 2, fun _ ↦ 1 / 4, trwY N r, fun _ ↦ 1 / 4,
    i₀, trwCobs 3 r, hN, hr, hμ, hσ, hθ, hY, hC, ?_, ?_⟩
  · have h0 := hxi 0
    rw [show (0 + 1 : Fin 3) = 1 from rfl, show ({0, 1} : Finset (Fin 3)) = {0, 0 + 1} from rfl]
      at *
    rw [h0]
    norm_num [r, show (0 - 1 : Fin 3) = 2 from rfl]
  · intro heq
    have h0 := congrFun heq 0
    rw [trCirculantMatrix_mulVec_apply, hxi 0,
      show (0 - 1 : Fin 3) = 2 from rfl, show (0 + 1 : Fin 3) = 1 from rfl] at h0
    have hexp := congrArg Real.exp h0
    rw [Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num [r]),
      Real.exp_log (by norm_num [r]), Real.exp_log (by norm_num [r])] at hexp
    norm_num [r] at hexp

/-- **Joint Non-Vacuity Witness** on a concrete `StandardBorelSpace` probability space
(`M = 3`, `r = ![2, 3, 4]`, `N ≡ 2`, `μ ≡ 3 / 2`, `σSq ≡ 1 / 4`, `φ ≡ 1 / 4`):
verifies all TR standing hypotheses jointly, recovers `(2, 3, 4)` via both `trXi` (`tr_xi_eq_rank`)
and `trDirectLogLinearSystem` (`tr_direct_log_rank_unique`), while showing `prop:TR-rank-ratio`
fails on the same witness. -/
theorem tr_joint_nonvacuity_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : @StandardBorelSpace Ω mΩ)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (N : Fin 3 → ℕ) (θ : (p : Fin 3) → TRCoreIdx ![2, 3, 4] N p → Ω → ℝ)
      (μ σSq : Fin 3 → ℝ) (Y : TensorIndex N → Ω → ℝ) (φ : ℝ → ℝ)
      (i₀ : TensorIndex N) (C_obs : Finset (Fin 3) → ℝ),
      (∀ m, 2 ≤ N m) ∧ (∀ k, 0 < (![2, 3, 4] : Fin 3 → ℕ) k) ∧
      (∀ k, μ k ≠ 0) ∧ (∀ k, σSq k ≠ 0) ∧
      IsTRPrior P N ![2, 3, 4] θ μ σSq ∧ IsCondObsTensor P (trRate θ) Y φ ∧
      (∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
        C_obs T = cov[Y i, Y j; P]) ∧
      (∀ p : Fin 3, trXi (∫ ω, Y i₀ ω ∂P) (pureTerm C_obs {p})
        (pureTerm C_obs {p + 1}) (pureTerm C_obs {p, p + 1}) =
          ((![2, 3, 4] : Fin 3 → ℕ) p : ℝ)) ∧
      (∀ (x_r' : Fin 3 → ℝ) (x_nuis' : Fin 6 → ℝ),
        trDirectDesignMatrix 3 *ᵥ Sum.elim x_r' x_nuis' = trDirectLogRhs P Y i₀ C_obs →
        ∀ p : Fin 3, Real.exp (x_r' p) = ((![2, 3, 4] : Fin 3 → ℕ) p : ℝ)) ∧
      trXi (∫ ω, Y i₀ ω ∂P) (pureTerm C_obs {0}) (pureTerm C_obs {1})
          (pureTerm C_obs {0, 1}) ≠
        ((![2, 3, 4] : Fin 3 → ℕ) 0 : ℝ) * ((![2, 3, 4] : Fin 3 → ℕ) (0 - 1) : ℝ) /
          ((![2, 3, 4] : Fin 3 → ℕ) (0 + 1) : ℝ) := by
  let N : Fin 3 → ℕ := fun _ ↦ 2; let r : Fin 3 → ℕ := ![2, 3, 4]
  let i₀ : TensorIndex N := fun _ ↦ 0
  have _ := isProb_trwP N r
  obtain ⟨hN, hμ, hσ, hθ, hY, hC⟩ := trw_const_pack 3 r
  have hr : ∀ k, 0 < r k := fun k ↦ by fin_cases k <;> decide
  have hxi : ∀ p : Fin 3, trXi (∫ ω, trwY N r i₀ ω ∂(trwP N r)) (pureTerm (trwCobs 3 r) {p})
      (pureTerm (trwCobs 3 r) {p + 1}) (pureTerm (trwCobs 3 r) {p, p + 1}) = (r p : ℝ) :=
    fun p ↦ tr_xi_eq_rank le_rfl hθ hY hN hr hμ p (hσ p) (hσ (p + 1)) i₀ _ hC
  have huniq : ∀ (x_r' : Fin 3 → ℝ) (x_nuis' : Fin 6 → ℝ),
      trDirectDesignMatrix 3 *ᵥ Sum.elim x_r' x_nuis' = trDirectLogRhs (trwP N r) (trwY N r)
        i₀ (trwCobs 3 r) →
      ∀ p : Fin 3, Real.exp (x_r' p) = (r p : ℝ) :=
    fun x_r' x_nuis' hsol ↦
      (tr_direct_log_rank_unique le_rfl hN hr hθ hY hμ hσ i₀ (trwCobs 3 r) hC hsol).2
  refine ⟨TRWOmega N r, inferInstance, inferInstance, trwP N r, inferInstance,
    N, trwTheta N r, fun _ ↦ 3 / 2, fun _ ↦ 1 / 4, trwY N r, fun _ ↦ 1 / 4,
    i₀, trwCobs 3 r, hN, hr, hμ, hσ, hθ, hY, hC, hxi, huniq, ?_⟩
  have h0 := hxi 0
  rw [show (0 + 1 : Fin 3) = 1 from rfl] at h0
  rw [h0]
  norm_num [r, show (0 - 1 : Fin 3) = 2 from rfl]

end TRWitnessAndDisproofs

end Papers.arxiv_2510_14523
