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

public import Papers.arxiv_2510_14523.Tucker

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# Tucker Standing-Hypothesis Witness and Refutations
Section 3 (`sec:tucker_analysis`) & Appendix A.2 (`app:tucker`) refutations and a
`StandardBorelSpace` witness (`M = 3, N = 2, r = 2`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_14523

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ENNReal

/-! ### 1. Concrete `StandardBorelSpace` Standing-Hypothesis Witness (`M = 3, N = 2, r = 2`) -/

private noncomputable def tuckerBoolCoin : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count
private lemma isProb_tuckerBoolCoin : IsProbabilityMeasure tuckerBoolCoin := ⟨by
  rw [tuckerBoolCoin, smul_apply, smul_eq_mul, Measure.count_univ]; norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
private lemma integral_tuckerBoolCoin (f : Bool → ℝ) :
    ∫ b, f b ∂tuckerBoolCoin = (f false + f true) / 2 := by
  rw [tuckerBoolCoin, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    integral_fintype (μ := Measure.count) (Integrable.of_finite (f := f))]
  simp [smul_eq_mul]; ring

private abbrev TuckerWitnessN : Fin 3 → ℕ := fun _ ↦ 2
private abbrev TuckerWitnessR : Fin 3 → ℕ := fun _ ↦ 2
private abbrev TuckerWitnessIdx : Type := ((q : Fin 3) → Fin 2) ⊕ (Fin 3 × Fin 2 × Fin 2)
private abbrev TuckerWitnessOmega1 : Type := TuckerWitnessIdx → Bool
private abbrev TuckerWitnessOmega2 : Type := TensorIndex TuckerWitnessN → Bool
private abbrev TuckerWitnessOmega : Type := TuckerWitnessOmega1 × TuckerWitnessOmega2
private def tuckerLatentEmbed :
    (Σ x : Option (Fin 3), tuckerDomain TuckerWitnessN TuckerWitnessR x) → TuckerWitnessIdx
  | ⟨none, k⟩ => Sum.inl k | ⟨some p, ab⟩ => Sum.inr (p, ab)
private lemma tuckerLatentEmbed_injective : Function.Injective tuckerLatentEmbed := by
  rintro ⟨_ | _, _⟩ ⟨_ | _, _⟩ h <;> cases h <;> rfl
private noncomputable def tuckerWitnessP1 : Measure TuckerWitnessOmega1 :=
  let _ := isProb_tuckerBoolCoin; Measure.pi fun _ ↦ tuckerBoolCoin
private noncomputable def tuckerWitnessP2 : Measure TuckerWitnessOmega2 :=
  let _ := isProb_tuckerBoolCoin; Measure.pi fun _ ↦ tuckerBoolCoin
private noncomputable def tuckerWitnessP : Measure TuckerWitnessOmega :=
  tuckerWitnessP1.prod tuckerWitnessP2
private lemma isProb_tuckerWitnessP1 : IsProbabilityMeasure tuckerWitnessP1 :=
  @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ fun _ ↦ isProb_tuckerBoolCoin
private lemma isProb_tuckerWitnessP2 : IsProbabilityMeasure tuckerWitnessP2 :=
  @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ fun _ ↦ isProb_tuckerBoolCoin
private lemma isProb_tuckerWitnessP : IsProbabilityMeasure tuckerWitnessP :=
  @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ isProb_tuckerWitnessP1 isProb_tuckerWitnessP2
private lemma integral_tuckerWitnessP2_eval (f : Bool → ℝ) (i : TensorIndex TuckerWitnessN) :
    ∫ ω₂ : TuckerWitnessOmega2, f (ω₂ i) ∂tuckerWitnessP2 = (f false + f true) / 2 := by
  have _ := isProb_tuckerBoolCoin; rw [tuckerWitnessP2, integral_comp_eval
    (μ := fun _ ↦ tuckerBoolCoin) Measurable.of_discrete.aestronglyMeasurable,
    integral_tuckerBoolCoin]

private noncomputable def tuckerWitnessG (k : (q : Fin 3) → Fin 2)
    (ω : TuckerWitnessOmega) : ℝ := cond (ω.1 (Sum.inl k)) (2 : ℝ) 1
private noncomputable def tuckerWitnessTheta (p : Fin 3) (ab : Fin 2 × Fin 2)
    (ω : TuckerWitnessOmega) : ℝ := cond (ω.1 (Sum.inr (p, ab))) (2 : ℝ) 1
private noncomputable def tuckerWitnessEta0 (i : TensorIndex TuckerWitnessN)
    (ω₁ : TuckerWitnessOmega1) : ℝ := ∑ k : (q : Fin 3) → Fin 2,
  cond (ω₁ (Sum.inl k)) (2 : ℝ) 1 * ∏ p : Fin 3, cond (ω₁ (Sum.inr (p, (i p, k p)))) (2 : ℝ) 1
private noncomputable def tuckerWitnessNoise (b : Bool) : ℝ := cond b (1 / 2) (-(1 / 2))
private noncomputable def tuckerWitnessY (i : TensorIndex TuckerWitnessN) (ω : TuckerWitnessOmega) :
    ℝ := tuckerRate tuckerWitnessG tuckerWitnessTheta i ω + tuckerWitnessNoise (ω.2 i)
private lemma tuckerRate_witness_eq (i : TensorIndex TuckerWitnessN) (ω : TuckerWitnessOmega) :
    tuckerRate tuckerWitnessG tuckerWitnessTheta i ω = tuckerWitnessEta0 i ω.1 := by
  rw [tuckerRate_def]; rfl

private lemma isTuckerPrior_witness :
    let _ : IsProbabilityMeasure tuckerWitnessP := isProb_tuckerWitnessP
    IsTuckerPrior tuckerWitnessP TuckerWitnessN TuckerWitnessR tuckerWitnessG tuckerWitnessTheta
      (3 / 2) (1 / 4) (fun _ ↦ 3 / 2) (fun _ ↦ 1 / 4) := by
  have _ := isProb_tuckerBoolCoin; have _ := isProb_tuckerWitnessP1
  have _ := isProb_tuckerWitnessP2; have _ := isProb_tuckerWitnessP
  have hind_sig := (iIndepFun_pi (μ := fun _ ↦ tuckerBoolCoin) (X := fun _ b ↦ cond b (2 : ℝ) 1)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)).precomp tuckerLatentEmbed_injective
  have hval (x a) (ω : TuckerWitnessOmega) : tuckerFactors tuckerWitnessG tuckerWitnessTheta x a ω
      = cond (ω.1 (tuckerLatentEmbed ⟨x, a⟩)) (2 : ℝ) 1 := by
    cases x <;> [exact tuckerFactors_none _ _ _ _; exact tuckerFactors_some _ _ _ _ _]
  have hint_eval (f : Bool → ℝ) (idx : TuckerWitnessIdx) : ∫ ω : TuckerWitnessOmega,
      f (ω.1 idx) ∂tuckerWitnessP = (f false + f true) / 2 := by
    rw [tuckerWitnessP, integral_prod _ Integrable.of_finite]
    simp [tuckerWitnessP1, integral_comp_eval (μ := fun _ ↦ tuckerBoolCoin)
      Measurable.of_discrete.aestronglyMeasurable, integral_tuckerBoolCoin]
  have hmean (x a) : ∫ ω, tuckerFactors tuckerWitnessG tuckerWitnessTheta x a ω ∂tuckerWitnessP =
      (3 / 2 : ℝ) := by simp_rw [hval]; rw [hint_eval (fun b ↦ cond b (2 : ℝ) 1)]; norm_num
  refine ⟨fun _ _ ↦ Measurable.of_discrete, fun _ _ ↦ MemLp.of_discrete, ?_, ?_, ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_sig
    simp_rw [show ∀ pa, tuckerFactors tuckerWitnessG tuckerWitnessTheta pa.1 pa.2 ⁻¹' sets pa =
      Prod.fst ⁻¹' ((fun ω₁ : TuckerWitnessOmega1 ↦ cond (ω₁ (tuckerLatentEmbed pa)) (2 : ℝ) 1)
        ⁻¹' sets pa) from fun pa ↦ by ext ω; simp [hval], ← Set.preimage_iInter₂]
    rw [tuckerWitnessP, measurePreserving_fst.measure_preimage
      MeasurableSet.of_discrete.nullMeasurableSet, tuckerWitnessP1, hind_sig S (sets := sets) hsets]
    exact Finset.prod_congr rfl fun _ _ ↦
      (measurePreserving_fst.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet).symm
  · intro x a; rw [hmean x a]; cases x <;> norm_num
  · intro x a; rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hmean]; simp_rw [hval]
    rw [hint_eval (fun b : Bool ↦ (cond b (2 : ℝ) 1 - 3 / 2) ^ 2)]; cases x <;> norm_num

private noncomputable abbrev witnessAlg : MeasurableSpace TuckerWitnessOmega :=
  rateSigmaAlg (tuckerRate tuckerWitnessG tuckerWitnessTheta)

private lemma ae_eq_condExp_tuckerWitness_slice
    (hm : witnessAlg ≤ (inferInstance : MeasurableSpace TuckerWitnessOmega))
    {f : TuckerWitnessOmega → ℝ} (g₁ : TuckerWitnessOmega1 → ℝ)
    (hgm : AEStronglyMeasurable[witnessAlg] (fun ω : TuckerWitnessOmega ↦ g₁ ω.1) tuckerWitnessP)
    (hslice : ∀ ω₁, ∫ ω₂ : TuckerWitnessOmega2, f (ω₁, ω₂) ∂tuckerWitnessP2 = g₁ ω₁) :
    (fun ω : TuckerWitnessOmega ↦ g₁ ω.1) =ᵐ[tuckerWitnessP] tuckerWitnessP[f | witnessAlg] := by
  have _ := isProb_tuckerBoolCoin; have _ := isProb_tuckerWitnessP1
  have _ := isProb_tuckerWitnessP2; have _ := isProb_tuckerWitnessP
  refine ae_eq_condExp_of_forall_setIntegral_eq hm Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite) ?_ hgm
  intro s hs _; rw [witnessAlg, rateSigmaAlg_def] at hs; rcases hs with ⟨B, _, rfl⟩
  rw [show (fun ω i ↦ tuckerRate tuckerWitnessG tuckerWitnessTheta i ω) ⁻¹' B =
      ((fun ω₁ i ↦ tuckerWitnessEta0 i ω₁) ⁻¹' B) ×ˢ Set.univ from by
      ext ⟨ω₁, ω₂⟩; simp [tuckerRate_witness_eq], tuckerWitnessP,
    setIntegral_prod _ Integrable.of_finite.integrableOn,
    setIntegral_prod _ Integrable.of_finite.integrableOn]
  refine setIntegral_congr_fun MeasurableSet.of_discrete fun ω₁ _ ↦ ?_
  rw [setIntegral_univ, setIntegral_univ, hslice ω₁]; simp

private lemma isCondObsTensor_witness :
    let _ : IsProbabilityMeasure tuckerWitnessP := isProb_tuckerWitnessP
    IsCondObsTensor tuckerWitnessP (tuckerRate tuckerWitnessG tuckerWitnessTheta)
      tuckerWitnessY (fun _ ↦ 1 / 4) := by
  have _ := isProb_tuckerBoolCoin; have _ := isProb_tuckerWitnessP1
  have _ := isProb_tuckerWitnessP2; have _ := isProb_tuckerWitnessP
  have hm : witnessAlg ≤ (inferInstance : MeasurableSpace TuckerWitnessOmega) :=
    rateSigmaAlg_le (fun _ ↦ Measurable.of_discrete)
  have hmeas_eta (i) : Measurable[witnessAlg]
      (fun ω : TuckerWitnessOmega ↦ tuckerWitnessEta0 i ω.1) := by
    rw [show (fun ω : TuckerWitnessOmega ↦ tuckerWitnessEta0 i ω.1) =
        (fun f ↦ f i) ∘ fun ω j ↦ tuckerRate tuckerWitnessG tuckerWitnessTheta j ω from
      funext fun ω ↦ (tuckerRate_witness_eq i ω).symm, witnessAlg, rateSigmaAlg_def]
    exact (measurable_pi_apply i).comp (comap_measurable _)
  have hy (i ω₁ ω₂) : tuckerWitnessY i (ω₁, ω₂) = tuckerWitnessEta0 i ω₁ +
      tuckerWitnessNoise (ω₂ i) := by rw [tuckerWitnessY, tuckerRate_witness_eq]
  have hce (i) : tuckerWitnessP[tuckerWitnessY i | witnessAlg] =ᵐ[tuckerWitnessP]
      tuckerRate tuckerWitnessG tuckerWitnessTheta i := by
    refine (ae_eq_condExp_tuckerWitness_slice hm (tuckerWitnessEta0 i)
      (hmeas_eta i).stronglyMeasurable.aestronglyMeasurable fun ω₁ ↦ ?_).symm.trans
      (Filter.EventuallyEq.of_eq (funext fun ω ↦ (tuckerRate_witness_eq i ω).symm))
    simp_rw [hy]; rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
      integral_tuckerWitnessP2_eval]; norm_num [tuckerWitnessNoise]
  have hcond : iCondIndepFun witnessAlg hm tuckerWitnessY tuckerWitnessP := by
    rw [iCondIndepFun_iff_condExp_inter_preimage_eq_mul _ _ (fun _ ↦ Measurable.of_discrete)]
    intro S sets hsets
    let ψ (i : TensorIndex TuckerWitnessN) (y : ℝ) : ℝ := ((sets i).indicator (fun _ ↦ 1)
      (y + 1 / 2) + (sets i).indicator (fun _ ↦ 1) (y - 1 / 2)) / 2
    have hψ_meas : ∀ i ∈ S, Measurable (ψ i) := fun i hi ↦
      (((measurable_const.indicator (hsets i hi)).comp (measurable_id.add_const _)).add
        ((measurable_const.indicator (hsets i hi)).comp (measurable_id.sub_const _))).div_const 2
    let indY (i : TensorIndex TuckerWitnessN) (ω₁ : TuckerWitnessOmega1) (b : Bool) : ℝ :=
      (sets i).indicator (fun _ ↦ 1) (tuckerWitnessEta0 i ω₁ + tuckerWitnessNoise b)
    have hind_eq (i ω₁ ω₂) : (tuckerWitnessY i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ)) (ω₁, ω₂) =
        indY i ω₁ (ω₂ i) := by
      classical
      simp only [indY, Set.indicator_apply, Set.mem_preimage, hy i ω₁ ω₂]
    have hslice1 (i ω₁) : ∫ ω₂ : TuckerWitnessOmega2, indY i ω₁ (ω₂ i) ∂tuckerWitnessP2 =
        ψ i (tuckerWitnessEta0 i ω₁) := by
      rw [integral_tuckerWitnessP2_eval]
      simp [ψ, indY, tuckerWitnessNoise, sub_eq_add_neg, add_comm]
    have hinter_meas : AEStronglyMeasurable[witnessAlg] (fun ω : TuckerWitnessOmega ↦
        ∏ i ∈ S, ψ i (tuckerWitnessEta0 i ω.1)) tuckerWitnessP := (Finset.measurable_fun_prod S
      fun i hi ↦ (hψ_meas i hi).comp (hmeas_eta i)).stronglyMeasurable.aestronglyMeasurable
    have hinter_slice (ω₁ : TuckerWitnessOmega1) : ∫ ω₂ : TuckerWitnessOmega2,
        ((⋂ i ∈ S, tuckerWitnessY i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ))) (ω₁, ω₂)
          ∂tuckerWitnessP2 = ∏ i ∈ S, ψ i (tuckerWitnessEta0 i ω₁) := by
      classical
      rw [show (fun ω₂ ↦ ((⋂ i ∈ S, tuckerWitnessY i ⁻¹' sets i).indicator (fun _ ↦ (1 : ℝ)))
            (ω₁, ω₂)) = fun ω₂ ↦ ∏ i, if i ∈ S then indY i ω₁ (ω₂ i) else 1 from by
          ext ω₂; simp_rw [← hind_eq]
          simp [Finset.prod_ite_mem, Set.indicator_apply, Finset.prod_boole],
        tuckerWitnessP2, (iIndepFun_pi (μ := fun _ ↦ tuckerBoolCoin)
          (X := fun i b ↦ if i ∈ S then indY i ω₁ b else 1)
          fun _ ↦ Measurable.of_discrete.aemeasurable).integral_fun_prod_eq_prod_integral
            fun _ ↦ Measurable.of_discrete.aestronglyMeasurable]
      trans ∏ i : TensorIndex TuckerWitnessN, if i ∈ S then ψ i (tuckerWitnessEta0 i ω₁) else 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ S <;> [simpa [hi, tuckerWitnessP2] using hslice1 i ω₁; simp [hi]]
      · rw [Finset.prod_ite_mem, Finset.univ_inter]
    refine (ae_eq_condExp_tuckerWitness_slice hm _ hinter_meas hinter_slice).symm.trans ?_
    filter_upwards [(Finset.eventually_all S).mpr fun i hi ↦
      ae_eq_condExp_tuckerWitness_slice hm (f := (tuckerWitnessY i ⁻¹' sets i).indicator
          fun _ ↦ (1 : ℝ)) (fun ω₁ ↦ ψ i (tuckerWitnessEta0 i ω₁))
        ((hψ_meas i hi).comp (hmeas_eta i)).stronglyMeasurable.aestronglyMeasurable
        fun ω₁ ↦ by simp_rw [hind_eq]; exact hslice1 i ω₁] with ω hω
    simp only [Finset.prod_apply]; exact Finset.prod_congr rfl hω
  refine ⟨fun _ ↦ Measurable.of_discrete, fun _ ↦ Measurable.of_discrete,
    fun _ ↦ MemLp.of_discrete, fun _ ↦ MemLp.of_discrete, hcond, hce, fun i ↦ ?_⟩
  rw [condVar]; refine (condExp_congr_ae ?_).trans (condExp_const hm (1 / 4 : ℝ)).eventuallyEq
  filter_upwards [hce i] with ω hω; simp only [Pi.pow_apply, Pi.sub_apply]
  rw [hω, tuckerWitnessY, add_sub_cancel_left]; cases ω.2 i <;> norm_num [tuckerWitnessNoise]

private noncomputable def tuckerWitnessCObs (T : Finset (Fin 3)) : ℝ :=
  cov[tuckerWitnessY (fun _ ↦ 0), tuckerWitnessY (fun m ↦ if m ∈ T then 0 else 1); tuckerWitnessP]
private lemma tuckerWitnessCObs_spec :
    ∀ S ⊂ Finset.univ, ∀ i j : TensorIndex TuckerWitnessN, IsExactSharing S i j →
      tuckerWitnessCObs S = cov[tuckerWitnessY i, tuckerWitnessY j; tuckerWitnessP] := by
  have _ := isProb_tuckerWitnessP; intro S hS i j hij
  rw [tuckerWitnessCObs, tucker_obsCov_eq_of_isExactSharing isCondObsTensor_witness
      isTuckerPrior_witness hS (isExactSharing_iff.mpr fun m ↦ by
        by_cases hm : m ∈ S <;> simp [hm]),
    tucker_obsCov_eq_of_isExactSharing isCondObsTensor_witness isTuckerPrior_witness hS hij]

/-- Standing-hypothesis `StandardBorelSpace` witness (`M = 3, N = 2, r = 2`, `μ = 3/2`,
`σ^2 = 1/4`, `φ ≡ 1/4`) satisfying `IsTuckerPrior` and `IsCondObsTensor`. -/
theorem tucker_standing_hypotheses_nonvacuous :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : @StandardBorelSpace Ω mΩ)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P) (M : ℕ) (N r : Fin M → ℕ)
      (G : ((q : Fin M) → Fin (r q)) → Ω → ℝ)
      (θ : (p : Fin M) → (Fin (N p) × Fin (r p)) → Ω → ℝ) (Y : TensorIndex N → Ω → ℝ)
      (φ : ℝ → ℝ) (μG σGSq : ℝ) (μ σSq : Fin M → ℝ),
      M = 3 ∧ (∀ m, 2 ≤ N m) ∧ (∀ m, 2 ≤ r m) ∧ (∀ m, r m = 2) ∧ 0 < σGSq ∧ μG ≠ 0 ∧
      (∀ m, 0 < σSq m ∧ μ m ≠ 0) ∧ IsTuckerPrior P N r G θ μG σGSq μ σSq ∧
      IsCondObsTensor P (tuckerRate G θ) Y φ :=
  ⟨TuckerWitnessOmega, inferInstance, inferInstance, tuckerWitnessP, isProb_tuckerWitnessP,
    3, TuckerWitnessN, TuckerWitnessR, tuckerWitnessG, tuckerWitnessTheta, tuckerWitnessY,
    (fun _ ↦ 1 / 4), 3 / 2, 1 / 4, (fun _ ↦ 3 / 2), (fun _ ↦ 1 / 4), rfl, (fun _ ↦ le_rfl),
    (fun _ ↦ le_rfl), (fun _ ↦ rfl), by norm_num, by norm_num, (fun _ ↦ by norm_num),
    isTuckerPrior_witness, isCondObsTensor_witness⟩

/-! ### 2. Refutation of `lemma:tucker_moments` / `lem:tucker-monomials-appendix` -/

/-- Disproof of `lemma:tucker_moments` (`lem:tucker-monomials-appendix`) for both
variance-source bookkeeping (`v_G`, `v_{G,p}`) and observable pure terms (`C_obs`). -/
theorem disprove_lemma_tucker_moments :
    (¬ ∀ {M : ℕ} {r : Fin M → ℕ} {μG σGSq : ℝ} {μ σSq : Fin M → ℝ},
      3 ≤ M → (∀ m, 2 ≤ r m) → 0 < σGSq → μG ≠ 0 → (∀ m, 0 < σSq m ∧ μ m ≠ 0) →
      tuckerBookkeeping_vG r σGSq μ = σGSq * ∏ q : Fin M, ((r q : ℝ) ^ 2 * μ q ^ 2) ∧
      ∀ p : Fin M, tuckerBookkeeping_vGp r σGSq μ σSq p =
        σGSq * ((r p : ℝ) * σSq p) * ∏ q ∈ Finset.univ \ {p}, ((r q : ℝ) ^ 2 * μ q ^ 2)) ∧
    (¬ ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {M : ℕ} {N r : Fin M → ℕ}
      {G : ((q : Fin M) → Fin (r q)) → Ω → ℝ}
      {θ : (p : Fin M) → (Fin (N p) × Fin (r p)) → Ω → ℝ} {Y : TensorIndex N → Ω → ℝ}
      {φ : ℝ → ℝ} {μG σGSq : ℝ} {μ σSq : Fin M → ℝ} {C_obs : Finset (Fin M) → ℝ},
      3 ≤ M → (∀ m, 2 ≤ N m) → (∀ m, 2 ≤ r m) → 0 < σGSq → μG ≠ 0 →
      (∀ m, 0 < σSq m ∧ μ m ≠ 0) → IsTuckerPrior P N r G θ μG σGSq μ σSq →
      IsCondObsTensor P (tuckerRate G θ) Y φ → (∀ S ⊂ Finset.univ, ∀ i j : TensorIndex N,
        IsExactSharing S i j → C_obs S = cov[Y i, Y j; P]) → C_obs ∅ = 0 ∧
      ∀ p : Fin M, pureTerm C_obs {p} =
        μG ^ 2 * ((r p : ℝ) * σSq p) * ∏ q ∈ Finset.univ \ {p}, ((r q : ℝ) ^ 2 * μ q ^ 2)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hvG := (h (M := 3) (r := TuckerWitnessR) (μG := 3 / 2) (σGSq := 1 / 4)
      (μ := fun _ ↦ 3 / 2) (σSq := fun _ ↦ 1 / 4) le_rfl (fun _ ↦ le_rfl) (by norm_num)
      (by norm_num) (fun _ ↦ by norm_num)).1
    simp only [tuckerBookkeeping_vG_def, Fin.prod_univ_three] at hvG; norm_num at hvG
  · have _ := isProb_tuckerWitnessP
    have h0 := (h (P := tuckerWitnessP) (C_obs := tuckerWitnessCObs) le_rfl (fun _ ↦ le_rfl)
      (fun _ ↦ le_rfl) (by norm_num) (by norm_num) (fun _ ↦ by norm_num) isTuckerPrior_witness
      isCondObsTensor_witness tuckerWitnessCObs_spec).1
    have hij : IsExactSharing (∅ : Finset (Fin 3)) (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1) :=
      isExactSharing_iff.mpr fun _ ↦ by simp
    have hc0 := tucker_obsCov_empty (by decide) isCondObsTensor_witness isTuckerPrior_witness hij
      (tuckerWitnessCObs_spec ∅ (by decide) _ _ hij)
    rw [h0, tuckerBookkeeping_vG_def] at hc0; norm_num at hc0

/-! ### 3. Refutation of `lem:tucker_identity` / `eq:tucker_id` / `eq:tucker-identity` -/

/-- True log-identity gap: `(log v_{G,p} - log v_G) - (log v_p - 2 log E[Y]) = log r_p`. -/
theorem tuckerBookkeeping_log_identity_gap {M : ℕ} {r : Fin M → ℕ} {μG σGSq : ℝ}
    {μ σSq : Fin M → ℝ} (p : Fin M) (hr : ∀ m, 0 < r m) (hσG : 0 < σGSq) (hμG : 0 < μG)
    (hμσ : ∀ m, 0 < σSq m ∧ 0 < μ m) :
    (Real.log (tuckerBookkeeping_vGp r σGSq μ σSq p) - Real.log (tuckerBookkeeping_vG r σGSq μ)) -
      (Real.log (tuckerBookkeeping_vp r μG μ σSq p) -
        2 * Real.log ((∏ q : Fin M, (r q : ℝ)) * μG * ∏ q : Fin M, μ q)) =
      Real.log (r p : ℝ) := by
  have hrp : (0 : ℝ) < (r p : ℝ) := Nat.cast_pos.mpr (hr p)
  have hσp := (hμσ p).1; have hμp := (hμσ p).2
  have hpr : 0 < ∏ q : Fin M, (r q : ℝ) := Finset.prod_pos fun q _ ↦ Nat.cast_pos.mpr (hr q)
  have hpμ : 0 < ∏ q : Fin M, μ q := Finset.prod_pos fun q _ ↦ (hμσ q).2
  have hpμ2 : 0 < ∏ q : Fin M, μ q ^ 2 := Finset.prod_pos fun q _ ↦ sq_pos_of_pos (hμσ q).2
  have hpμ2' : 0 < ∏ q ∈ Finset.univ \ {p}, μ q ^ 2 :=
    Finset.prod_pos fun q _ ↦ sq_pos_of_pos (hμσ q).2
  have hprμ2 : 0 < ∏ q ∈ Finset.univ \ {p}, ((r q : ℝ) ^ 2 * μ q ^ 2) := Finset.prod_pos
    fun q _ ↦ mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (hr q))) (sq_pos_of_pos (hμσ q).2)
  have hratio1 : tuckerBookkeeping_vGp r σGSq μ σSq p / tuckerBookkeeping_vG r σGSq μ =
      σSq p / μ p ^ 2 := by
    rw [tuckerBookkeeping_vGp_def, tuckerBookkeeping_vG_def, (Finset.mul_prod_erase Finset.univ
      (fun q ↦ μ q ^ 2) (Finset.mem_univ p)).symm, Finset.erase_eq]
    field_simp [hσG.ne', hpr.ne', hμp.ne', hpμ2'.ne']
  have hratio2 : tuckerBookkeeping_vp r μG μ σSq p / ((∏ q : Fin M, (r q : ℝ)) * μG *
      ∏ q : Fin M, μ q) ^ 2 = (σSq p / μ p ^ 2) / (r p : ℝ) := by
    rw [tuckerBookkeeping_vp_def, show ((∏ q : Fin M, (r q : ℝ)) * μG * ∏ q : Fin M, μ q) ^ 2 =
        μG ^ 2 * ∏ q : Fin M, ((r q : ℝ) ^ 2 * μ q ^ 2) from by
        simp only [mul_pow, ← Finset.prod_pow, Finset.prod_mul_distrib]; ring,
      (Finset.mul_prod_erase Finset.univ (fun q ↦ (r q : ℝ) ^ 2 * μ q ^ 2)
        (Finset.mem_univ p)).symm, Finset.erase_eq]
    field_simp [hμG.ne', hrp.ne', hμp.ne', hprμ2.ne']
  have hσμ : 0 < σSq p / μ p ^ 2 := div_pos hσp (sq_pos_of_pos hμp)
  rw [← Real.log_div (by rw [tuckerBookkeeping_vGp_def]; positivity) (by
      rw [tuckerBookkeeping_vG_def]; positivity), hratio1, show 2 * Real.log ((∏ q : Fin M,
        (r q : ℝ)) * μG * ∏ q : Fin M, μ q) = Real.log (((∏ q : Fin M, (r q : ℝ)) * μG *
        ∏ q : Fin M, μ q) ^ 2) by rw [Real.log_pow]; norm_num,
    ← Real.log_div (by rw [tuckerBookkeeping_vp_def]; positivity) (by positivity), hratio2,
    ← Real.log_div hσμ.ne' (div_pos hσμ hrp).ne']
  congr 1; field_simp [hσp.ne', hμp.ne', hrp.ne']

/-- Disproof of `lem:tucker_identity` (`eq:tucker_id` / `eq:tucker-identity`) for both
bookkeeping and observable pure terms. -/
theorem disprove_lem_tucker_identity :
    (¬ ∀ {M : ℕ} {r : Fin M → ℕ} {μG σGSq : ℝ} {μ σSq : Fin M → ℝ} (p : Fin M),
      3 ≤ M → (∀ m, 2 ≤ r m) → 0 < σGSq → 0 < μG → (∀ m, 0 < σSq m ∧ 0 < μ m) →
      Real.log (tuckerBookkeeping_vp r μG μ σSq p) -
          2 * Real.log ((∏ q : Fin M, (r q : ℝ)) * μG * ∏ q : Fin M, μ q) =
        Real.log (tuckerBookkeeping_vGp r σGSq μ σSq p) -
          Real.log (tuckerBookkeeping_vG r σGSq μ)) ∧
    (¬ ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {M : ℕ} {N r : Fin M → ℕ}
      {G : ((q : Fin M) → Fin (r q)) → Ω → ℝ}
      {θ : (p : Fin M) → (Fin (N p) × Fin (r p)) → Ω → ℝ} {Y : TensorIndex N → Ω → ℝ}
      {φ : ℝ → ℝ} {μG σGSq : ℝ} {μ σSq : Fin M → ℝ} {C_obs : Finset (Fin M) → ℝ}
      (i₀ : TensorIndex N) (p : Fin M), 3 ≤ M → (∀ m, 2 ≤ N m) → (∀ m, 2 ≤ r m) →
      0 < σGSq → 0 < μG → (∀ m, 0 < σSq m ∧ 0 < μ m) → IsTuckerPrior P N r G θ μG σGSq μ σSq →
      IsCondObsTensor P (tuckerRate G θ) Y φ → (∀ S ⊂ Finset.univ, ∀ i j : TensorIndex N,
        IsExactSharing S i j → C_obs S = cov[Y i, Y j; P]) → Real.log (pureTerm C_obs {p}) -
        2 * Real.log (∫ ω, Y i₀ ω ∂P) =
        Real.log (tuckerBookkeeping_vGp r σGSq μ σSq p) - Real.log (C_obs ∅)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq := h (M := 3) (r := TuckerWitnessR) (μG := 3 / 2) (σGSq := 1 / 4)
      (μ := fun _ ↦ 3 / 2) (σSq := fun _ ↦ 1 / 4) (0 : Fin 3) le_rfl (fun _ ↦ le_rfl)
      (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
    have hgap := tuckerBookkeeping_log_identity_gap (M := 3) (r := TuckerWitnessR) (μG := 3 / 2)
      (σGSq := 1 / 4) (μ := fun _ ↦ 3 / 2) (σSq := fun _ ↦ 1 / 4) (0 : Fin 3)
      (fun _ ↦ by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
    rw [heq, sub_self] at hgap
    linarith [Real.log_pos (show (1 : ℝ) < TuckerWitnessR (0 : Fin 3) by norm_num)]
  · have _ := isProb_tuckerWitnessP; let i₀ : TensorIndex TuckerWitnessN := fun _ ↦ 0
    have heq := h (P := tuckerWitnessP) i₀ (0 : Fin 3) le_rfl (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (by norm_num) (by norm_num) (fun _ ↦ by norm_num) isTuckerPrior_witness
      isCondObsTensor_witness tuckerWitnessCObs_spec
    have heY : ∫ ω, tuckerWitnessY i₀ ω ∂tuckerWitnessP = 81 / 2 := by
      rw [isCondObsTensor_witness.obsMean_eq_rateMean i₀,
        tucker_rateMean isTuckerPrior_witness i₀]; norm_num
    have hc0 : tuckerWitnessCObs ∅ = 729 / 32 := by
      have hij : IsExactSharing (∅ : Finset (Fin 3)) (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1) :=
        isExactSharing_iff.mpr fun _ ↦ by simp
      rw [tucker_obsCov_empty (by decide) isCondObsTensor_witness isTuckerPrior_witness hij
        (tuckerWitnessCObs_spec ∅ (by decide) _ _ hij), tuckerBookkeeping_vG_def]; norm_num
    have hdiff : (Finset.univ \ {(0 : Fin 3)} : Finset (Fin 3)) = {1, 2} := by decide
    have hpure0 : pureTerm tuckerWitnessCObs {(0 : Fin 3)} = 2997 / 32 := by
      rw [tucker_obsPureTerm_nonempty (fun _ ↦ le_rfl) isCondObsTensor_witness
        isTuckerPrior_witness (by decide) (Finset.singleton_nonempty _)
        (fun T hT i j hij ↦ tuckerWitnessCObs_spec T (lt_of_le_of_lt hT (by decide)) i j hij),
        tuckerCoreTerm_def, tuckerFactorTerm_def, hdiff]; norm_num
    have hvGp0 : tuckerBookkeeping_vGp TuckerWitnessR (1 / 4) (fun _ ↦ 3 / 2)
        (fun _ ↦ 1 / 4) 0 = 81 / 32 := by rw [tuckerBookkeeping_vGp_def, hdiff]; norm_num
    rw [heY, hc0, hpure0, hvGp0, show 2 * Real.log (81 / 2 : ℝ) = Real.log ((81 / 2 : ℝ) ^ 2) by
        rw [Real.log_pow]; norm_num, ← Real.log_div (by norm_num) (by norm_num),
      ← Real.log_div (by norm_num) (by norm_num)] at heq
    exact (Real.log_lt_log (by norm_num) (by norm_num)).ne heq

/-! ### 4. True Tucker Log-Linear System and Refutation of `thm:tucker-appendix` -/

/-- Entry `(row, col)` of `tuckerTrueLogDesignMatrix M`. -/
def tuckerTrueDesignEntry (M : ℕ) (row : Fin (2 + 2 * M))
    (col : Fin M ⊕ Fin (2 + 2 * M)) : ℝ := match col with
  | Sum.inl j => if row.1 = 0 then 2 else if row.1 = 1 then 1
    else if row.1 < 2 + M then (if row.1 - 2 = j.1 then 1 else 2) else 1
  | Sum.inr k => if k.1 = 0 then (if row.1 = 0 ∨ (2 ≤ row.1 ∧ row.1 < 2 + M) then 1 else 0)
    else if k.1 = 1 then (if row.1 = 1 ∨ 2 + M ≤ row.1 then 1 else 0)
    else if k.1 < 2 + M then if row.1 < 2 then 1
      else if row.1 < 2 + M then (if k.1 - 2 = row.1 - 2 then 0 else 1)
      else (if k.1 - 2 = row.1 - (2 + M) then 0 else 1)
    else if row.1 < 2 then 0 else if row.1 < 2 + M then
      (if k.1 - (2 + M) = row.1 - 2 then 1 else 0)
    else (if k.1 - (2 + M) = row.1 - (2 + M) then 1 else 0)

/-- True `(2 + 2 * M) × (M + (2 + 2 * M))` log-linear design matrix for
`(E[Y])^2, v_G, v_p, v_{G,p}`. -/
def tuckerTrueLogDesignMatrix (M : ℕ) :
    Matrix (Fin (2 + 2 * M)) (Fin M ⊕ Fin (2 + 2 * M)) ℝ := Matrix.of (tuckerTrueDesignEntry M)
theorem tuckerTrueLogDesignMatrix_def (M : ℕ) :
    tuckerTrueLogDesignMatrix M = Matrix.of (tuckerTrueDesignEntry M) := by rfl
@[simp, grind =] theorem tuckerTrueLogDesignMatrix_apply (M : ℕ) (row : Fin (2 + 2 * M))
    (col : Fin M ⊕ Fin (2 + 2 * M)) :
    tuckerTrueLogDesignMatrix M row col = tuckerTrueDesignEntry M row col := by rfl

/-- Nuisance log-moment vector `(log(μ_G^2), log(σ_G^2), log(μ_q^2), log(σ_q^2))`. -/
noncomputable def tuckerTrueLogNuisance {M : ℕ} (μG σGSq : ℝ) (μ σSq : Fin M → ℝ)
    (k : Fin (2 + 2 * M)) : ℝ :=
  if h0 : k.1 = 0 then Real.log (μG ^ 2) else if h1 : k.1 = 1 then Real.log σGSq
  else if hk : k.1 < 2 + M then Real.log (μ ⟨k.1 - 2, by omega⟩ ^ 2)
  else Real.log (σSq ⟨k.1 - (2 + M), by omega⟩)
theorem tuckerTrueLogNuisance_def {M : ℕ} (μG σGSq : ℝ) (μ σSq : Fin M → ℝ) :
    tuckerTrueLogNuisance μG σGSq μ σSq = fun k ↦ if h0 : k.1 = 0 then Real.log (μG ^ 2)
      else if h1 : k.1 = 1 then Real.log σGSq else if hk : k.1 < 2 + M then
        Real.log (μ ⟨k.1 - 2, by omega⟩ ^ 2) else Real.log (σSq ⟨k.1 - (2 + M), by omega⟩) := by
  rfl
@[simp, grind =] theorem tuckerTrueLogNuisance_apply {M : ℕ} (μG σGSq : ℝ) (μ σSq : Fin M → ℝ)
    (k : Fin (2 + 2 * M)) : tuckerTrueLogNuisance μG σGSq μ σSq k = if h0 : k.1 = 0 then
      Real.log (μG ^ 2) else if h1 : k.1 = 1 then Real.log σGSq else if hk : k.1 < 2 + M then
        Real.log (μ ⟨k.1 - 2, by omega⟩ ^ 2) else Real.log (σSq ⟨k.1 - (2 + M), by omega⟩) := by
  rfl

/-- Log-moment right-hand side vector built from `(E[Y])^2, v_G, v_p, v_{G,p}`. -/
noncomputable def tuckerTrueLogRhs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {M : ℕ}
    {N r : Fin M → ℕ} (Y : TensorIndex N → Ω → ℝ) (i₀ : TensorIndex N)
    (μG σGSq : ℝ) (μ σSq : Fin M → ℝ) (row : Fin (2 + 2 * M)) : ℝ :=
  if h0 : row.1 = 0 then Real.log ((∫ ω, Y i₀ ω ∂P) ^ 2)
  else if h1 : row.1 = 1 then Real.log (tuckerBookkeeping_vG r σGSq μ)
  else if h2 : row.1 < 2 + M then Real.log (tuckerBookkeeping_vp r μG μ σSq ⟨row.1 - 2, by omega⟩)
  else Real.log (tuckerBookkeeping_vGp r σGSq μ σSq ⟨row.1 - (2 + M), by omega⟩)
theorem tuckerTrueLogRhs_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {M : ℕ}
    {N r : Fin M → ℕ} (Y : TensorIndex N → Ω → ℝ) (i₀ : TensorIndex N) (μG σGSq : ℝ)
    (μ σSq : Fin M → ℝ) : tuckerTrueLogRhs (r := r) P Y i₀ μG σGSq μ σSq = fun row ↦
      if h0 : row.1 = 0 then Real.log ((∫ ω, Y i₀ ω ∂P) ^ 2)
      else if h1 : row.1 = 1 then Real.log (tuckerBookkeeping_vG r σGSq μ)
      else if h2 : row.1 < 2 + M then Real.log (tuckerBookkeeping_vp r μG μ σSq
        ⟨row.1 - 2, by omega⟩)
      else Real.log (tuckerBookkeeping_vGp r σGSq μ σSq ⟨row.1 - (2 + M), by omega⟩) := by rfl
@[simp, grind =] theorem tuckerTrueLogRhs_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : ℕ} {N r : Fin M → ℕ} (Y : TensorIndex N → Ω → ℝ) (i₀ : TensorIndex N) (μG σGSq : ℝ)
    (μ σSq : Fin M → ℝ) (row : Fin (2 + 2 * M)) :
    tuckerTrueLogRhs (r := r) P Y i₀ μG σGSq μ σSq row =
      if h0 : row.1 = 0 then Real.log ((∫ ω, Y i₀ ω ∂P) ^ 2)
      else if h1 : row.1 = 1 then Real.log (tuckerBookkeeping_vG r σGSq μ)
      else if h2 : row.1 < 2 + M then Real.log (tuckerBookkeeping_vp r μG μ σSq
        ⟨row.1 - 2, by omega⟩)
      else Real.log (tuckerBookkeeping_vGp r σGSq μ σSq ⟨row.1 - (2 + M), by omega⟩) := by rfl

/-- Row elimination matrix `elim`: row `p` computes `rowEY - rowVG - rowVp p + rowVGp p`. -/
def tuckerTrueElimMatrix (M : ℕ) : Matrix (Fin M) (Fin (2 + 2 * M)) ℝ := Matrix.of fun p row ↦
  (if row.1 = 0 then 1 else 0) - (if row.1 = 1 then 1 else 0) -
    (if row.1 = 2 + p.1 then 1 else 0) + (if row.1 = 2 + M + p.1 then 1 else 0)
theorem tuckerTrueElimMatrix_def (M : ℕ) : tuckerTrueElimMatrix M = Matrix.of fun p row ↦
    (if row.1 = 0 then 1 else 0) - (if row.1 = 1 then 1 else 0) -
      (if row.1 = 2 + p.1 then 1 else 0) + (if row.1 = 2 + M + p.1 then 1 else 0) := by rfl
@[simp, grind =] theorem tuckerTrueElimMatrix_apply (M : ℕ) (p : Fin M) (row : Fin (2 + 2 * M)) :
    tuckerTrueElimMatrix M p row = (if row.1 = 0 then 1 else 0) - (if row.1 = 1 then 1 else 0) -
      (if row.1 = 2 + p.1 then 1 else 0) + (if row.1 = 2 + M + p.1 then 1 else 0) := by rfl

private def rowEY (M : ℕ) : Fin (2 + 2 * M) := ⟨0, by omega⟩
private def rowVG (M : ℕ) : Fin (2 + 2 * M) := ⟨1, by omega⟩
private def rowVp (M : ℕ) (p : Fin M) : Fin (2 + 2 * M) := ⟨2 + p.1, by omega⟩
private def rowVGp (M : ℕ) (p : Fin M) : Fin (2 + 2 * M) := ⟨2 + M + p.1, by omega⟩
private lemma row_arith {M : ℕ} (q : Fin M) : 2 + q.1 < 2 + M ∧ 2 + q.1 ≠ 1 ∧ ¬ 2 + q.1 < 2 ∧
    ¬ 2 + M ≤ 2 + q.1 ∧ ¬ 2 + M + q.1 < 2 + M ∧ 2 + M + q.1 ≠ 1 ∧ ¬ 2 + M + q.1 < 2 ∧
    2 + M ≤ 2 + M + q.1 := by omega

private lemma fin_cases_two_add_two_mul {M : ℕ} (P : Fin (2 + 2 * M) → Prop)
    (h0 : P (rowEY M)) (h1 : P (rowVG M)) (h2 : ∀ p : Fin M, P (rowVp M p))
    (h3 : ∀ p : Fin M, P (rowVGp M p)) (x : Fin (2 + 2 * M)) : P x := by
  by_cases hx0 : x.1 = 0; · convert h0 using 1; exact Fin.ext hx0
  by_cases hx1 : x.1 = 1; · convert h1 using 1; exact Fin.ext hx1
  by_cases hx2 : x.1 < 2 + M
  · convert h2 ⟨x.1 - 2, by omega⟩ using 1; exact Fin.ext (by simp [rowVp]; omega)
  · convert h3 ⟨x.1 - (2 + M), by omega⟩ using 1; exact Fin.ext (by simp [rowVGp]; omega)

private lemma sum_fin_two_add_two_mul {M : ℕ} (f : Fin (2 + 2 * M) → ℝ) :
    ∑ k : Fin (2 + 2 * M), f k = f (rowEY M) + f (rowVG M) +
      (∑ q : Fin M, f (rowVp M q)) + ∑ q : Fin M, f (rowVGp M q) := by
  let e : Fin (2 + 2 * M) ≃ Fin ((2 + M) + M) := finCongr (by omega)
  rw [Fintype.sum_equiv e f (fun k ↦ f (e.symm k)) (fun k ↦ by simp), Fin.sum_univ_add,
    Fin.sum_univ_add, Fin.sum_univ_two]; rfl

private lemma tuckerElim_mul_sum {M : ℕ} (p : Fin M) (f : Fin (2 + 2 * M) → ℝ) :
    ∑ row : Fin (2 + 2 * M), tuckerTrueElimMatrix M p row * f row =
      f (rowEY M) - f (rowVG M) - f (rowVp M p) + f (rowVGp M p) := by
  have heq n (x : Fin (2 + 2 * M)) (hx : x.1 = n) r : r.1 = n ↔ r = x := by rw [Fin.ext_iff, hx]
  simp only [tuckerTrueElimMatrix_apply, heq 0 (rowEY M) rfl, heq 1 (rowVG M) rfl,
    heq (2 + p.1) (rowVp M p) rfl, heq (2 + M + p.1) (rowVGp M p) rfl, sub_mul, add_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private lemma entry_inl {M : ℕ} (p j : Fin M) :
    tuckerTrueDesignEntry M (rowEY M) (Sum.inl j) = 2 ∧
    tuckerTrueDesignEntry M (rowVG M) (Sum.inl j) = 1 ∧
    tuckerTrueDesignEntry M (rowVp M p) (Sum.inl j) = (if j = p then 1 else 2) ∧
    tuckerTrueDesignEntry M (rowVGp M p) (Sum.inl j) = 1 := by
  have hp := row_arith p
  exact ⟨by simp [tuckerTrueDesignEntry, rowEY], by simp [tuckerTrueDesignEntry, rowVG],
    by simp [tuckerTrueDesignEntry, rowVp, hp, Fin.ext_iff, eq_comm],
    by simp [tuckerTrueDesignEntry, rowVGp, hp]⟩

private lemma entry_inr_EY_VG {M : ℕ} :
    tuckerTrueDesignEntry M (rowEY M) (Sum.inr (rowEY M)) = 1 ∧
    tuckerTrueDesignEntry M (rowEY M) (Sum.inr (rowVG M)) = 0 ∧
    (∀ q, tuckerTrueDesignEntry M (rowEY M) (Sum.inr (rowVp M q)) = 1) ∧
    (∀ q, tuckerTrueDesignEntry M (rowEY M) (Sum.inr (rowVGp M q)) = 0) ∧
    tuckerTrueDesignEntry M (rowVG M) (Sum.inr (rowEY M)) = 0 ∧
    tuckerTrueDesignEntry M (rowVG M) (Sum.inr (rowVG M)) = 1 ∧
    (∀ q, tuckerTrueDesignEntry M (rowVG M) (Sum.inr (rowVp M q)) = 1) ∧
    (∀ q, tuckerTrueDesignEntry M (rowVG M) (Sum.inr (rowVGp M q)) = 0) :=
  ⟨by simp [tuckerTrueDesignEntry, rowEY], by simp [tuckerTrueDesignEntry, rowEY, rowVG],
    fun q ↦ by have h := row_arith q; simp [tuckerTrueDesignEntry, rowEY, rowVp, h],
    fun q ↦ by have h := row_arith q; simp [tuckerTrueDesignEntry, rowEY, rowVGp, h],
    by simp [tuckerTrueDesignEntry, rowEY, rowVG], by simp [tuckerTrueDesignEntry, rowVG],
    fun q ↦ by have h := row_arith q; simp [tuckerTrueDesignEntry, rowVG, rowVp, h],
    fun q ↦ by have h := row_arith q; simp [tuckerTrueDesignEntry, rowVG, rowVGp, h]⟩

private lemma entry_inr_Vp_VGp {M : ℕ} (p : Fin M) :
    tuckerTrueDesignEntry M (rowVp M p) (Sum.inr (rowEY M)) = 1 ∧
    tuckerTrueDesignEntry M (rowVp M p) (Sum.inr (rowVG M)) = 0 ∧
    (∀ q, tuckerTrueDesignEntry M (rowVp M p) (Sum.inr (rowVp M q)) = if q = p then 0 else 1) ∧
    (∀ q, tuckerTrueDesignEntry M (rowVp M p) (Sum.inr (rowVGp M q)) = if q = p then 1 else 0) ∧
    tuckerTrueDesignEntry M (rowVGp M p) (Sum.inr (rowEY M)) = 0 ∧
    tuckerTrueDesignEntry M (rowVGp M p) (Sum.inr (rowVG M)) = 1 ∧
    (∀ q, tuckerTrueDesignEntry M (rowVGp M p) (Sum.inr (rowVp M q)) = if q = p then 0 else 1) ∧
    (∀ q, tuckerTrueDesignEntry M (rowVGp M p) (Sum.inr (rowVGp M q)) =
      if q = p then 1 else 0) := by
  have hp := row_arith p
  refine ⟨by simp [tuckerTrueDesignEntry, rowEY, rowVp, hp],
    by simp [tuckerTrueDesignEntry, rowVG, rowVp, hp],
    fun q ↦ by have h := row_arith q; simp [tuckerTrueDesignEntry, rowVp, hp, h, Fin.ext_iff],
    fun q ↦ by
      have h := row_arith q; simp [tuckerTrueDesignEntry, rowVp, rowVGp, hp, h, Fin.ext_iff],
    by simp [tuckerTrueDesignEntry, rowEY, rowVGp, hp],
    by simp [tuckerTrueDesignEntry, rowVG, rowVGp, hp],
    fun q ↦ by
      have h := row_arith q; simp [tuckerTrueDesignEntry, rowVp, rowVGp, hp, h, Fin.ext_iff],
    fun q ↦ by have h := row_arith q; simp [tuckerTrueDesignEntry, rowVGp, hp, h, Fin.ext_iff]⟩

private lemma tuckerElim_mul_nuisance_col (M : ℕ) (p : Fin M) (k : Fin (2 + 2 * M)) :
    ∑ row : Fin (2 + 2 * M),
      tuckerTrueElimMatrix M p row * tuckerTrueDesignEntry M row (Sum.inr k) = 0 := by
  rw [tuckerElim_mul_sum]; have h1 := entry_inr_EY_VG (M := M); have h2 := entry_inr_Vp_VGp p
  revert k; refine fin_cases_two_add_two_mul _ ?_ ?_ ?_ ?_
  · rw [h1.1, h1.2.2.2.2.1, h2.1, h2.2.2.2.2.1]; norm_num
  · rw [h1.2.1, h1.2.2.2.2.2.1, h2.2.1, h2.2.2.2.2.2.1]; norm_num
  · intro q; rw [h1.2.2.1 q, h1.2.2.2.2.2.2.1 q, h2.2.2.1 q, h2.2.2.2.2.2.2.1 q]
    split_ifs <;> norm_num
  · intro q; rw [h1.2.2.2.1 q, h1.2.2.2.2.2.2.2 q, h2.2.2.2.1 q, h2.2.2.2.2.2.2.2 q]
    split_ifs <;> norm_num

private lemma sum_ite_sdiff {M : ℕ} (p : Fin M) (f : Fin M → ℝ) :
    ∑ q : Fin M, (if q = p then (0 : ℝ) else 1) * f q = ∑ q ∈ Finset.univ \ {p}, f q := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), Finset.erase_eq]
  simp only [↓reduceIte, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun q hq ↦ by simp at hq; simp [hq]
private lemma sum_ite_single {M : ℕ} (p : Fin M) (f : Fin M → ℝ) :
    ∑ q : Fin M, (if q = p then (1 : ℝ) else 0) * f q = f p := by
  rw [Finset.sum_eq_single p (fun _ _ hne ↦ by simp [hne]) (by simp)]; simp
private lemma sum_rank_single_sdiff {M : ℕ} (p : Fin M) (g : Fin M → ℝ) :
    ∑ j : Fin M, (if j = p then (1 : ℝ) else 2) * g j =
      g p + 2 * ∑ j ∈ Finset.univ \ {p}, g j := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p), Finset.erase_eq, Finset.mul_sum]
  simp only [↓reduceIte, one_mul]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by simp at hj; simp [hj]

section TrueSystem

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {M : ℕ} {N r : Fin M → ℕ} {G : ((q : Fin M) → Fin (r q)) → Ω → ℝ}
  {θ : (p : Fin M) → (Fin (N p) × Fin (r p)) → Ω → ℝ} {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
  {μG σGSq : ℝ} {μ σSq : Fin M → ℝ} (hr : ∀ m, 0 < r m) (hσG : 0 < σGSq) (hμG : μG ≠ 0)
  (hμσ : ∀ m, 0 < σSq m ∧ μ m ≠ 0) (hobs : IsCondObsTensor P (tuckerRate G θ) Y φ)
  (hprior : IsTuckerPrior P N r G θ μG σGSq μ σSq) (i₀ : TensorIndex N)

include Ω P N r G θ Y φ μG σGSq μ σSq hr hσG hμG hμσ hobs hprior i₀ in
/-- True `LogLinearSystem (2 + 2 * M) M (2 + 2 * M)` built from `(E[Y])^2, v_G, v_p, v_{G,p}`. -/
noncomputable def tuckerTrueLogLinearSystem : LogLinearSystem (2 + 2 * M) M (2 + 2 * M) where
  A := tuckerTrueLogDesignMatrix M; logRanks := fun p ↦ Real.log (r p : ℝ)
  logNuisance := tuckerTrueLogNuisance μG σGSq μ σSq
  rhs := tuckerTrueLogRhs (r := r) P Y i₀ μG σGSq μ σSq
  eq_rhs := by
    have hr0 : ∀ m, (r m : ℝ) ≠ 0 := fun m ↦ Nat.cast_ne_zero.mpr (hr m).ne'
    have hμ0 : ∀ m, μ m ^ 2 ≠ 0 := fun m ↦ pow_ne_zero 2 (hμσ m).2
    have hσ0 m : σSq m ≠ 0 := (hμσ m).1.ne'; have hμG2 : μG ^ 2 ≠ 0 := pow_ne_zero 2 hμG
    have hprod_r : (∏ q : Fin M, (r q : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ ↦ hr0 q
    have hprod_μ s := Finset.prod_ne_zero_iff (s := s).mpr fun q _ ↦ hμ0 q
    have hprod_rμ : ∀ s : Finset (Fin M), (∏ q ∈ s, ((r q : ℝ) ^ 2 * μ q ^ 2)) ≠ 0 :=
      fun _ ↦ Finset.prod_ne_zero_iff.mpr fun q _ ↦ mul_ne_zero (pow_ne_zero 2 (hr0 q)) (hμ0 q)
    have hlog_rμ (s : Finset (Fin M)) : Real.log (∏ q ∈ s, ((r q : ℝ) ^ 2 * μ q ^ 2)) =
        (∑ q ∈ s, 2 * Real.log (r q : ℝ)) + ∑ q ∈ s, Real.log (μ q ^ 2) := by
      rw [Real.log_prod (fun q _ ↦ mul_ne_zero (pow_ne_zero 2 (hr0 q)) (hμ0 q)),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by
        rw [Real.log_mul (pow_ne_zero 2 (hr0 q)) (hμ0 q), Real.log_pow]; norm_num
    have hnuis : tuckerTrueLogNuisance μG σGSq μ σSq (rowEY M) = Real.log (μG ^ 2) ∧
        tuckerTrueLogNuisance μG σGSq μ σSq (rowVG M) = Real.log σGSq ∧
        (∀ q, tuckerTrueLogNuisance μG σGSq μ σSq (rowVp M q) = Real.log (μ q ^ 2)) ∧
        (∀ q, tuckerTrueLogNuisance μG σGSq μ σSq (rowVGp M q) = Real.log (σSq q)) :=
      ⟨by simp [rowEY], by simp [rowVG], fun q ↦ by have h := row_arith q; simp [rowVp, h],
        fun q ↦ by have h := row_arith q; simp [rowVGp, h]⟩
    have hrhs : tuckerTrueLogRhs (r := r) P Y i₀ μG σGSq μ σSq (rowEY M) =
          Real.log ((∫ ω, Y i₀ ω ∂P) ^ 2) ∧ tuckerTrueLogRhs (r := r) P Y i₀ μG σGSq μ σSq
          (rowVG M) = Real.log (tuckerBookkeeping_vG r σGSq μ) ∧
        (∀ p, tuckerTrueLogRhs (r := r) P Y i₀ μG σGSq μ σSq (rowVp M p) =
          Real.log (tuckerBookkeeping_vp r μG μ σSq p)) ∧
        (∀ p, tuckerTrueLogRhs (r := r) P Y i₀ μG σGSq μ σSq (rowVGp M p) =
          Real.log (tuckerBookkeeping_vGp r σGSq μ σSq p)) :=
      ⟨by simp [rowEY], by simp [rowVG], fun p ↦ by have h := row_arith p; simp [rowVp, h],
        fun p ↦ by have h := row_arith p; simp [rowVGp, h]⟩
    have h1 := entry_inr_EY_VG (M := M); ext row
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, tuckerTrueLogDesignMatrix_apply]
    rw [sum_fin_two_add_two_mul]; revert row; refine fin_cases_two_add_two_mul _ ?_ ?_ ?_ ?_
    · simp_rw [fun j ↦ (entry_inl j j).1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, hnuis.1, hnuis.2.2.1,
        hrhs.1]; simp only [one_mul, zero_mul, add_zero, Finset.sum_const_zero, ← Finset.mul_sum]
      rw [tucker_obsMean_sq hobs hprior i₀, Real.log_mul hμG2 (hprod_rμ _), hlog_rμ,
        Finset.mul_sum]; ring
    · simp_rw [fun j ↦ (entry_inl j j).2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1,
        h1.2.2.2.2.2.2.2, hnuis.2.1, hnuis.2.2.1, hrhs.2.1]
      simp only [one_mul, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
      rw [tuckerBookkeeping_vG_def, Real.log_mul (mul_ne_zero hσG.ne' hprod_r) (hprod_μ _),
        Real.log_mul hσG.ne' hprod_r, Real.log_prod (fun q _ ↦ hr0 q),
        Real.log_prod (fun q _ ↦ hμ0 q)]; ring
    · intro p; have h2 := entry_inr_Vp_VGp p
      simp_rw [fun j ↦ (entry_inl p j).2.2.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, hnuis.1,
        hnuis.2.2.1, hnuis.2.2.2, hrhs.2.2.1 p]
      rw [sum_rank_single_sdiff p, sum_ite_sdiff p, sum_ite_single p]
      simp only [one_mul, zero_mul, add_zero]; rw [tuckerBookkeeping_vp_def,
        Real.log_mul (mul_ne_zero hμG2 (mul_ne_zero (hr0 p) (hσ0 p))) (hprod_rμ _),
        Real.log_mul hμG2 (mul_ne_zero (hr0 p) (hσ0 p)), Real.log_mul (hr0 p) (hσ0 p), hlog_rμ,
        ← Finset.mul_sum]; ring
    · intro p; have h2 := entry_inr_Vp_VGp p
      simp_rw [fun j ↦ (entry_inl p j).2.2.2, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1,
        h2.2.2.2.2.2.2.2, hnuis.2.1, hnuis.2.2.1, hnuis.2.2.2, hrhs.2.2.2 p]
      rw [sum_ite_sdiff p, sum_ite_single p]; simp only [one_mul, zero_mul, zero_add]
      rw [tuckerBookkeeping_vGp_def,
        Real.log_mul (mul_ne_zero (mul_ne_zero hσG.ne' hprod_r) (hσ0 p)) (hprod_μ _),
        Real.log_mul (mul_ne_zero hσG.ne' hprod_r) (hσ0 p), Real.log_mul hσG.ne' hprod_r,
        Real.log_prod (fun q _ ↦ hμ0 q), Real.log_prod (fun q _ ↦ hr0 q)]; ring

/-- Reduced rank-only system `A_red * x_r = b_red` via `tuckerTrueElimMatrix M`, eliminating
every nuisance column and yielding `A_red = 1`. -/
noncomputable def tuckerTrueReducedLogLinearSystem :
    ReducedLogLinearSystem (tuckerTrueLogLinearSystem hr hσG hμG hμσ hobs hprior i₀) M where
  elim := tuckerTrueElimMatrix M
  elim_nuisance := fun p k ↦ by rw [Matrix.mul_apply]; exact tuckerElim_mul_nuisance_col M p k

/-- The reduced log-rank matrix of the true Tucker `(E[Y])^2, v_G, v_p, v_{G,p}` system is
the `M × M` identity matrix `1`. -/
theorem tuckerTrueReducedMatrix_eq_one :
    (tuckerTrueReducedLogLinearSystem hr hσG hμG hμσ hobs hprior i₀).reducedMatrix =
      (1 : Matrix (Fin M) (Fin M) ℝ) := by
  ext p j; rw [ReducedLogLinearSystem.reducedMatrix_apply, Matrix.mul_apply]
  change (∑ row : Fin (2 + 2 * M), tuckerTrueElimMatrix M p row *
      tuckerTrueDesignEntry M row (Sum.inl j)) = (1 : Matrix (Fin M) (Fin M) ℝ) p j
  have h := entry_inl p j; rw [tuckerElim_mul_sum, h.1, h.2.1, h.2.2.1, h.2.2.2, Matrix.one_apply]
  by_cases hjp : p = j <;> simp [hjp, eq_comm]; norm_num

/-- The reduced log-rank matrix `A_red = 1` has injective `mulVec`. -/
theorem tuckerTrueReducedMatrix_injective : Function.Injective
    (tuckerTrueReducedLogLinearSystem hr hσG hμG hμσ hobs hprior i₀).reducedMatrix.mulVec := by
  rw [tuckerTrueReducedMatrix_eq_one hr hσG hμG hμσ hobs hprior i₀]
  intro x y hxy; simpa [Matrix.one_mulVec] using hxy

end TrueSystem

/-- For `0 < M`, the `M` log-rank columns of `tuckerTrueLogDesignMatrix M` do NOT lie in the
span of the nuisance columns. -/
theorem tuckerTrue_rank_cols_not_in_nuisance_span {M : ℕ} (hM : 0 < M) :
    ¬ ∃ C : Matrix (Fin (2 + 2 * M)) (Fin M) ℝ, ∀ row j,
      tuckerTrueLogDesignMatrix M row (Sum.inl j) =
        ∑ k : Fin (2 + 2 * M), tuckerTrueLogDesignMatrix M row (Sum.inr k) * C k j := by
  rintro ⟨C, hC⟩; let p₀ : Fin M := ⟨0, hM⟩
  have hsum : (∑ row : Fin (2 + 2 * M), tuckerTrueElimMatrix M p₀ row *
      tuckerTrueDesignEntry M row (Sum.inl p₀)) = ∑ k : Fin (2 + 2 * M), (∑ row,
      tuckerTrueElimMatrix M p₀ row * tuckerTrueDesignEntry M row (Sum.inr k)) * C k p₀ := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun row _ ↦ ?_
    have hcr := hC row p₀; simp only [tuckerTrueLogDesignMatrix_apply] at hcr
    rw [hcr, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hrhs0 : (∑ k : Fin (2 + 2 * M), (∑ row : Fin (2 + 2 * M), tuckerTrueElimMatrix M p₀ row *
      tuckerTrueDesignEntry M row (Sum.inr k)) * C k p₀) = 0 := Finset.sum_eq_zero fun k _ ↦ by
    rw [tuckerElim_mul_nuisance_col M p₀ k, zero_mul]
  have h := entry_inl p₀ p₀
  rw [hrhs0, tuckerElim_mul_sum, h.1, h.2.1, h.2.2.1, h.2.2.2] at hsum; norm_num at hsum

/-- **Disproof of `thm:tucker-appendix`**: under all standing hypotheses (`M ≥ 3`, `N ≥ 2`,
`r ≥ 2`, positive variances, nonzero means, `IsTuckerPrior`, `IsCondObsTensor`), the true
log-linear system for `(E[Y])^2, v_G, v_p, v_{G,p}` neither puts rank columns in the nuisance span
nor reduces to `A_red = 0` / non-injective `A_red`. -/
theorem disprove_thm_tucker_appendix :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {M : ℕ} {N r : Fin M → ℕ}
        {G : ((q : Fin M) → Fin (r q)) → Ω → ℝ}
        {θ : (p : Fin M) → (Fin (N p) × Fin (r p)) → Ω → ℝ} {Y : TensorIndex N → Ω → ℝ}
        {φ : ℝ → ℝ} {μG σGSq : ℝ} {μ σSq : Fin M → ℝ} (i₀ : TensorIndex N)
        (hr : ∀ m, 2 ≤ r m) (hσG : 0 < σGSq) (hμG : μG ≠ 0) (hμσ : ∀ m, 0 < σSq m ∧ μ m ≠ 0)
        (hobs : IsCondObsTensor P (tuckerRate G θ) Y φ)
        (hprior : IsTuckerPrior P N r G θ μG σGSq μ σSq), 3 ≤ M → (∀ m, 2 ≤ N m) →
        let sys := tuckerTrueLogLinearSystem (fun m ↦ by have := hr m; omega) hσG hμG hμσ
          hobs hprior i₀
        (∃ C : Matrix (Fin (2 + 2 * M)) (Fin M) ℝ, ∀ row j,
          sys.A row (Sum.inl j) = ∑ k, sys.A row (Sum.inr k) * C k j) ∨
        (∀ m' (red : ReducedLogLinearSystem sys m'),
          red.reducedMatrix = 0 ∧ ¬ Function.Injective red.reducedMatrix.mulVec)) := by
  intro h; have _ := isProb_tuckerWitnessP; let i₀ : TensorIndex TuckerWitnessN := fun _ ↦ 0
  rcases h (P := tuckerWitnessP) i₀ (fun _ ↦ le_rfl) (by norm_num) (by norm_num)
    (fun _ ↦ by norm_num) isCondObsTensor_witness isTuckerPrior_witness le_rfl
    (fun _ ↦ le_rfl) with hspan | hzero
  · exact tuckerTrue_rank_cols_not_in_nuisance_span (by decide) hspan
  · exact (hzero 3 _).2 (tuckerTrueReducedMatrix_injective (fun _ ↦ by norm_num) (by norm_num)
      (by norm_num) (fun _ ↦ by norm_num) isCondObsTensor_witness isTuckerPrior_witness i₀)

/-! ### 5. Refutation of `thm:tucker:complete` -/

/-- **Disproof of `thm:tucker:complete`**: negates universal rank non-identifiability
from `(E[Y], Cov(Y_i, Y_j)_{i ≠ j})` for `M ≥ 3` via `tucker_ranks_unique_of_obsCov_eq`. -/
theorem disprove_thm_tucker_complete :
    ¬ (∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (M : ℕ) (N r : Fin M → ℕ)
        (G : ((q : Fin M) → Fin (r q)) → Ω → ℝ)
        (θ : (p : Fin M) → (Fin (N p) × Fin (r p)) → Ω → ℝ) (Y : TensorIndex N → Ω → ℝ)
        (φ : ℝ → ℝ) (μG σGSq : ℝ) (μ σSq : Fin M → ℝ), 3 ≤ M → (∀ m, 2 ≤ N m) →
        (∀ m, 2 ≤ r m) → 0 < σGSq → μG ≠ 0 → (∀ m, 0 < σSq m ∧ μ m ≠ 0) →
        IsTuckerPrior P N r G θ μG σGSq μ σSq → IsCondObsTensor P (tuckerRate G θ) Y φ →
        ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (_ : @StandardBorelSpace Ω' mΩ')
          (P' : @Measure Ω' mΩ') (_ : @IsProbabilityMeasure Ω' mΩ' P') (r' : Fin M → ℕ)
          (G' : ((q : Fin M) → Fin (r' q)) → Ω' → ℝ)
          (θ' : (p : Fin M) → (Fin (N p) × Fin (r' p)) → Ω' → ℝ) (Y' : TensorIndex N → Ω' → ℝ)
          (φ' : ℝ → ℝ) (μG' σGSq' : ℝ) (μ' σSq' : Fin M → ℝ), (∀ m, 2 ≤ r' m) ∧
          0 < σGSq' ∧ μG' ≠ 0 ∧ (∀ m, 0 < σSq' m ∧ μ' m ≠ 0) ∧
          IsTuckerPrior P' N r' G' θ' μG' σGSq' μ' σSq' ∧
          IsCondObsTensor P' (tuckerRate G' θ') Y' φ' ∧
          (∀ i, ∫ ω, Y i ω ∂P = ∫ ω', Y' i ω' ∂P') ∧
          (∀ i j, i ≠ j → cov[Y i, Y j; P] = cov[Y' i, Y' j; P']) ∧ r' ≠ r) := by
  intro h; have _ := isProb_tuckerWitnessP
  rcases h TuckerWitnessOmega tuckerWitnessP 3 TuckerWitnessN TuckerWitnessR tuckerWitnessG
    tuckerWitnessTheta tuckerWitnessY (fun _ ↦ 1 / 4) (3 / 2) (1 / 4) (fun _ ↦ 3 / 2)
    (fun _ ↦ 1 / 4) le_rfl (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (by norm_num) (by norm_num)
    (fun _ ↦ by norm_num) isTuckerPrior_witness isCondObsTensor_witness with
    ⟨Ω', mΩ', hsb', P', hp', r', G', θ', Y', φ', μG', σGSq', μ', σSq',
      hr', hσG', hμG', hμσ', hprior', hobs', heY', hcov', hne⟩
  let i₀ : TensorIndex TuckerWitnessN := fun _ ↦ 0
  exact hne (tucker_ranks_unique_of_obsCov_eq (P := tuckerWitnessP) (P' := P') le_rfl
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hr' (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
    hσG' hμG' (fun m ↦ ⟨(hμσ' m).2, (hμσ' m).1⟩) isCondObsTensor_witness isTuckerPrior_witness
    hobs' hprior' i₀ i₀ (by rw [heY' i₀]) hcov').symm

end Papers.arxiv_2510_14523
