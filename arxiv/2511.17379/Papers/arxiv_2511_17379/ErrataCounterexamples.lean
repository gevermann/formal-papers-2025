module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Wen, Aaron L. Sarvet, Jessica G. Young,
   "On treating right-censoring events like treatments", arXiv:2511.17379 (v1),
   https://arxiv.org/abs/2511.17379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17379.CondDistribChainRule

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Count

/-!
# Counterexamples for Literal Source Treatment-Index and Irrelevance Formulations

Constructs finite probability-space counterexamples on canonical measure-theoretic carriers
establishing the necessity of the two mathematical repairs recorded in `Assumptions.lean`:

1. **Literal $A_k$ treatment-index counterexample (`Fin 8`, `literalIndexMeasure`)**: under the
   printed $A_k$-indexed conditional treatment-exchangeability conditions (`IsInLiteralClassM1`,
   `IsInLiteralClassM2`, and `IsInLiteralClassM2Prime` at horizon `K = 1`), baseline treatment $A_0$
   is left unconstrained while $A_1$ is constant. Both causal survival estimands equal
   $\Psi_1^g(1) = \Psi_2^g(1) = 1 / 2$, whereas Robins's $g$-formula evaluates to `3 / 4`.
2. **Right-censoring irrelevance omission in $\mathcal{M}_2'$ (`Fin 4`, `m2PrimeGapMeasure`)**:
   under `IsInClassM2Prime` together with `IsConsistentElim` at horizon `K = 1`, without assuming
   `RightCensoringIrrelevance`, the natural-censoring estimand satisfies
   $\Psi_2^g(1) = 1 = \mathrm{gFormula}(1)$ while the censoring-eliminated estimand satisfies
   $\Psi_1^g(1) = 1 / 2 \neq \mathrm{gFormula}(1)$.

## Main declarations

- `Papers.arxiv_2511_17379.literalIndexMeasure`,
  `Papers.arxiv_2511_17379.isInLiteralClassM1_literalIndexMeasure`,
  `Papers.arxiv_2511_17379.isInLiteralClassM2_literalIndexMeasure`,
  `Papers.arxiv_2511_17379.isInLiteralClassM2Prime_literalIndexMeasure`
- `Papers.arxiv_2511_17379.psi1_literalIndexMeasure_eq`,
  `Papers.arxiv_2511_17379.psi2_literalIndexMeasure_eq`,
  `Papers.arxiv_2511_17379.gFormula_literalIndexMeasure_eq`,
  `Papers.arxiv_2511_17379.exists_literal_classes_psi_ne_gFormula`
- `Papers.arxiv_2511_17379.m2PrimeGapMeasure`,
  `Papers.arxiv_2511_17379.isConsistentElim_m2PrimeGapMeasure`,
  `Papers.arxiv_2511_17379.isInClassM2Prime_m2PrimeGapMeasure`
- `Papers.arxiv_2511_17379.psi1_m2PrimeGapMeasure_eq`,
  `Papers.arxiv_2511_17379.psi2_m2PrimeGapMeasure_eq`,
  `Papers.arxiv_2511_17379.gFormula_m2PrimeGapMeasure_eq`,
  `Papers.arxiv_2511_17379.exists_isInClassM2Prime_psi1_ne_gFormula`

## Source correspondence

- `newmain.tex:603,612-619`: literal $A_k$-indexed Assumption 1.2 and $\Psi_1^g$ identification.
- `newmain.tex:650,658-661`: literal $A_k$-indexed Assumption 2.2a and $\Psi_2^g$ identification.
- `newmain.tex:730,733`: literal $A_k$-indexed Assumption 2.2b and printed $\mathcal{M}_2'$ without
  right-censoring event irrelevance.

## Formalization Notes

- `newmain.tex:603,650,730,612-619,658-661,733`: `exists_literal_classes_psi_ne_gFormula` disproves
  identification of $\Psi_1^g$ and $\Psi_2^g$ by the $g$-formula under the literal $A_k$-indexed
  classes `IsInLiteralClassM1`, `IsInLiteralClassM2`, and `IsInLiteralClassM2Prime`.
- `newmain.tex:733`: `exists_isInClassM2Prime_psi1_ne_gFormula` shows that `IsInClassM2Prime`
  (with repaired $A_{k-1}$ exchangeability and counterfactual consistency `IsConsistentElim`)
  identifies $\Psi_2^g$ via the $g$-formula (`psi2 = gFormula = 1`) but does not identify $\Psi_1^g$
  (`psi1 = 1 / 2 ≠ 1`) without `RightCensoringIrrelevance`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2511_17379

public section

/-! ### 1. Shared regime, unit covariate process, and finite-measure helpers -/

/-- Static regime $g_m = 1$ (`true`) prescribing treatment at every follow-up interval `m`. -/
def constTrueRegime : ℕ → Bool := fun _ ↦ true

@[simp, grind =]
theorem constTrueRegime_apply (m : ℕ) : constTrueRegime m = true := by rfl

/-- Trivial baseline and time-varying covariate process taking values in `Unit`. -/
def unitCovariate {Ω : Type*} : ℕ → Ω → Unit := fun _ _ ↦ ()

@[simp, grind =]
theorem unitCovariate_apply {Ω : Type*} (m : ℕ) (ω : Ω) : unitCovariate m ω = () := by rfl

private lemma isProbabilityMeasure_inv_smul_count {n : ℕ} [NeZero n] :
    IsProbabilityMeasure ((n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin n))) := by
  refine ⟨?_⟩
  rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)

private lemma smul_count_apply {n : ℕ} (c : ℝ≥0∞) (S : Set (Fin n)) [DecidablePred (· ∈ S)] :
    ((c • (Measure.count : Measure (Fin n))) S) =
      c * ((Finset.univ.filter (· ∈ S)).card : ℝ≥0∞) := by
  have hset : S.toFinite.toFinset = Finset.univ.filter (· ∈ S) := by ext ω; simp
  rw [smul_apply, smul_eq_mul, Measure.count_apply_finite S S.toFinite, hset]

private lemma smul_count_real_apply {n : ℕ} (c : ℝ≥0∞) (S : Set (Fin n)) [DecidablePred (· ∈ S)] :
    ((c • (Measure.count : Measure (Fin n))).real S) =
      c.toReal * ((Finset.univ.filter (· ∈ S)).card : ℝ) := by
  rw [measureReal_def, smul_count_apply, ENNReal.toReal_mul, ENNReal.toReal_natCast]

private lemma integral_covHist0_unit_prob {ν : Measure (CovHist (fun _ : ℕ ↦ Unit) 0)}
    (hν : IsProbabilityMeasure ν) (f : CovHist (fun _ : ℕ ↦ Unit) 0 → ℝ)
    (a : CovHist (fun _ : ℕ ↦ Unit) 0) :
    (∫ x, f x ∂ν) = f a := by
  have hsub : Subsingleton (CovHist (fun _ : ℕ ↦ Unit) 0) :=
    ⟨fun x y ↦ by cases x; cases y; rfl⟩
  have hfn : f = fun _ ↦ f a := by
    ext x
    exact congrArg f (hsub.elim x a)
  rw [hfn, integral_const]
  simp

private lemma condIndepOn_const_right {Ω 𝒳 𝒵 𝒲 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] {P : Measure Ω}
    (X : Ω → 𝒳) (c : 𝒵) (W : Ω → 𝒲) (S : Set Ω) :
    CondIndepOn P X (fun _ ↦ c) W S := by
  rw [condIndepOn_def]
  exact condIndepFun_const_right X c

private lemma condIndepOn_const_left {Ω 𝒳 𝒵 𝒲 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] {P : Measure Ω}
    (c : 𝒳) (Z : Ω → 𝒵) (W : Ω → 𝒲) (S : Set Ω) :
    CondIndepOn P (fun _ ↦ c) Z W S := by
  rw [condIndepOn_def]
  exact condIndepFun_const_left c Z

private lemma gFormula_one_unitCovariate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Ω → Bool} {C : ℕ → Unit → Ω → Bool} {Y : ℕ → Ω → Bool}
    (hY : ∀ m, Measurable (Y m)) (g : ℕ → Bool)
    (hpos : P (stratumPreOutcome A C Y g 1) ≠ 0) :
    gFormula P unitCovariate A C Y g 1 =
      (P[|stratumPreOutcome A C Y g 1]).real {ω | Y 1 ω = true} := by
  have hL0 : Measurable (unitCovariate (Ω := Ω) 0) := measurable_const
  have hmap0 : IsProbabilityMeasure (P.map (unitCovariate (Ω := Ω) 0)) := by
    rw [Measure.isProbabilityMeasure_map_iff hL0.aemeasurable]; infer_instance
  let l₀ : CovHist (fun _ ↦ Unit) 0 := ()
  have hg1 : gFormula P unitCovariate A C Y g 1 =
      condSurvProb P unitCovariate A C Y g 1 l₀ := by
    rw [gFormula_succ_eq_integral_gFormulaStage]
    simp only [gFormulaStage_zero]
    exact integral_covHist0_unit_prob hmap0 (condSurvProb P unitCovariate A C Y g 1) l₀
  let μ : Measure Ω := P[|stratumPreOutcome A C Y g 1]
  have : IsProbabilityMeasure μ := cond_isProbabilityMeasure hpos
  have hcov0 : Measurable (covHist (unitCovariate (Ω := Ω)) 0) :=
    measurable_covHist (fun _ ↦ measurable_const) 0
  have hmapμ : IsProbabilityMeasure (μ.map (covHist (unitCovariate (Ω := Ω)) 0)) := by
    rw [Measure.isProbabilityMeasure_map_iff hcov0.aemeasurable]; infer_instance
  have hcs : condSurvProb P unitCovariate A C Y g 1 l₀ = μ.real {ω | Y 1 ω = true} := by
    rw [condSurvProb_def P unitCovariate A C Y g 1 l₀,
      ← integral_covHist0_unit_prob hmapμ
        (fun lbar ↦ (condDistrib (Y 1) (covHist unitCovariate 0) μ lbar).real {true}) l₀,
      integral_condDistrib_bool_map_eq_measureReal (hY 1) hcov0]
  rw [hg1, hcs]

private lemma hasSequentialPositivity_one_unitCovariate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Ω → Bool} {C : ℕ → Unit → Ω → Bool}
    {Y : ℕ → Ω → Bool} (hY : IsSurvivalProcess Y) (hC : IsMonotoneCensoring C) (g : ℕ → Bool)
    (hpos : 0 < P {ω | A 0 ω = g 0 ∧ nonObsIndicator C 1 ω = false}) :
    HasSequentialPositivity P unitCovariate A C Y g 1 := by
  rw [hasSequentialPositivity_iff]
  intro k hk1 hkK D _ hPD
  obtain rfl : k = 1 := by omega
  simp only [Nat.sub_self, stratumSurvUncens_zero_eq_univ hY hC g, univ_inter] at hPD ⊢
  have hmem : (fun _ : Fin 1 ↦ ()) ∈ D := by
    by_contra hnot
    have hempty : histUpTo (unitCovariate (Ω := Ω)) 0 ⁻¹' D = ∅ := by
      ext ω
      simp [histUpTo_def, unitCovariate, hnot]
    rw [hempty, measure_empty] at hPD
    exact lt_irrefl 0 hPD
  have huniv : histUpTo (unitCovariate (Ω := Ω)) 0 ⁻¹' D = univ := by
    ext ω
    simp [histUpTo_def, unitCovariate, hmem]
  rw [huniv, cond_univ]
  exact hpos

/-! ### 2. Counterexample 1: Literal $A_k$-indexed exchangeability (`Fin 8`) -/

/-- Uniform probability measure on `Fin 8` for the literal $A_k$-index counterexample. -/
noncomputable def literalIndexMeasure : Measure (Fin 8) :=
  (8 : ℝ≥0∞)⁻¹ • Measure.count

theorem literalIndexMeasure_def :
    literalIndexMeasure = (8 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 8)) := by rfl

/-- `literalIndexMeasure` is a probability measure on `Fin 8`. -/
instance instIsProbabilityMeasureLiteralIndexMeasure :
    IsProbabilityMeasure literalIndexMeasure :=
  isProbabilityMeasure_inv_smul_count (n := 8)

/-- Explicit theorem witness that `literalIndexMeasure` is a probability measure. -/
theorem isProbabilityMeasure_literalIndexMeasure :
    IsProbabilityMeasure literalIndexMeasure :=
  inferInstance

/-- Latent baseline survival propensity $U(\omega) = \mathbf{1}\{\omega < 4\}$ on `Fin 8`. -/
def literalLatentSurv (ω : Fin 8) : Bool := decide (ω.1 < 4)

/-- Longitudinal treatment process on `Fin 8`: baseline $A_0$ is `true` on states `0, 1, 2, 4`,
whereas follow-up treatments $A_{m+1}$ are identically `false`. -/
def literalTreatment : ℕ → Fin 8 → Bool
  | 0, ω => decide (ω.1 < 3 ∨ ω.1 = 4)
  | _ + 1, _ => false

@[simp, grind =]
theorem literalTreatment_zero (ω : Fin 8) :
    literalTreatment 0 ω = decide (ω.1 < 3 ∨ ω.1 = 4) := by rfl

@[simp, grind =]
theorem literalTreatment_succ (m : ℕ) (ω : Fin 8) : literalTreatment (m + 1) ω = false := by rfl

/-- Identically zero observation-terminating process on `Fin 8`. -/
def literalCensoring : ℕ → Unit → Fin 8 → Bool := fun _ _ _ ↦ false

@[simp, grind =]
theorem literalCensoring_apply (m : ℕ) (j : Unit) (ω : Fin 8) :
    literalCensoring m j ω = false := by rfl

/-- Factual survival process on `Fin 8`: alive at `0`, equal to `literalLatentSurv` at `m + 1`. -/
def literalOutcome : ℕ → Fin 8 → Bool
  | 0, _ => true
  | _ + 1, ω => literalLatentSurv ω

@[simp, grind =]
theorem literalOutcome_zero (ω : Fin 8) : literalOutcome 0 ω = true := by rfl

@[simp, grind =]
theorem literalOutcome_succ (m : ℕ) (ω : Fin 8) :
    literalOutcome (m + 1) ω = literalLatentSurv ω := by rfl

/-- `literalOutcome` satisfies survival monotonicity on `Fin 8`. -/
theorem isSurvivalProcess_literalOutcome : IsSurvivalProcess literalOutcome := by
  rw [isSurvivalProcess_iff]
  refine ⟨fun _ ↦ rfl, fun m n hmn _ hn ↦ ?_⟩
  cases m with
  | zero => rfl
  | succ _ => cases n with | zero => omega | succ _ => exact hn

/-- `literalCensoring` is monotone and identically `false`. -/
theorem isMonotoneCensoring_literalCensoring : IsMonotoneCensoring literalCensoring := by
  rw [isMonotoneCensoring_iff]
  exact ⟨fun _ _ ↦ rfl, fun _ _ _ _ _ h ↦ h⟩

private lemma hasSequentialPositivity_literalIndexMeasure :
    HasSequentialPositivity literalIndexMeasure unitCovariate literalTreatment
      literalCensoring literalOutcome constTrueRegime 1 := by
  refine hasSequentialPositivity_one_unitCovariate isSurvivalProcess_literalOutcome
    isMonotoneCensoring_literalCensoring constTrueRegime ?_
  rw [literalIndexMeasure_def, smul_count_apply]
  have hcard : (Finset.univ.filter fun ω : Fin 8 ↦
      ω ∈ {ω' : Fin 8 | literalTreatment 0 ω' = constTrueRegime 0 ∧
        nonObsIndicator literalCensoring 1 ω' = false}).card = 4 := by
    have hset : ∀ ω : Fin 8,
        (literalTreatment 0 ω = constTrueRegime 0 ∧
          nonObsIndicator literalCensoring 1 ω = false) ↔
          literalTreatment 0 ω = true := fun _ ↦ by simp
    simp_rw [Set.mem_ofPred_eq, hset]
    decide
  rw [hcard]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by norm_num)) (by norm_num)

/-- The `Fin 8` model satisfies the literal $A_k$-indexed class `IsInLiteralClassM1` at `K = 1`. -/
theorem isInLiteralClassM1_literalIndexMeasure :
    IsInLiteralClassM1 literalIndexMeasure unitCovariate literalTreatment literalCensoring
      literalOutcome (fun _ ↦ unitCovariate) (fun _ ↦ literalOutcome) constTrueRegime 1 := by
  rw [isInLiteralClassM1_iff, condCensoringExchangeable_iff,
    literalCondTreatmentExchangeableElim_iff, isConsistentElim_iff]
  refine ⟨?_, ?_, fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩, hasSequentialPositivity_literalIndexMeasure⟩
  · intro k hk1 hkK; obtain rfl : k = 1 := by omega
    have hconst : (fun ω j ↦ literalCensoring 1 j ω) = fun _ _ ↦ false := by ext ω j; rfl
    rw [hconst]; exact condIndepOn_const_right _ _ _ _
  · intro k hk1 hkK; obtain rfl : k = 1 := by omega
    have hconst : literalTreatment 1 = fun _ ↦ false := by ext ω; rfl
    rw [hconst]; exact condIndepOn_const_right _ _ _ _

/-- The `Fin 8` model satisfies the literal $A_k$-indexed class `IsInLiteralClassM2` at `K = 1`. -/
theorem isInLiteralClassM2_literalIndexMeasure :
    IsInLiteralClassM2 literalIndexMeasure unitCovariate literalTreatment literalCensoring
      literalOutcome (fun _ ↦ literalOutcome) (fun _ ↦ unitCovariate) (fun _ ↦ literalCensoring)
      (fun _ ↦ literalOutcome) constTrueRegime 1 := by
  rw [isInLiteralClassM2_iff, condIndepNonObsNat_iff, literalCondTreatmentExchangeableNat_iff,
    isConsistentNat_iff]
  refine ⟨fun _ _ _ ↦ rightCensoringIrrelevance_iff.mpr EventuallyEq.rfl,
    hasSequentialPositivity_literalIndexMeasure, ?_, ?_,
    fun _ _ _ _ _ ↦ ⟨rfl, fun _ _ _ ↦ rfl, rfl⟩⟩
  · intro k hk1 hkK; obtain rfl : k = 1 := by omega
    have hconst : nonObsIndicator literalCensoring 1 = fun _ ↦ false := by ext ω; simp
    rw [hconst]; exact condIndepOn_const_right _ _ _ _
  · intro k hk1 hkK; obtain rfl : k = 1 := by omega
    have hconst : literalTreatment 1 = fun _ ↦ false := by ext ω; rfl
    rw [hconst]; exact condIndepOn_const_right _ _ _ _

/-- The `Fin 8` model satisfies the literal $A_k$-indexed class `IsInLiteralClassM2Prime` at
`K = 1`. -/
theorem isInLiteralClassM2Prime_literalIndexMeasure :
    IsInLiteralClassM2Prime literalIndexMeasure unitCovariate literalTreatment literalCensoring
      literalOutcome (fun _ ↦ literalOutcome) (fun _ ↦ unitCovariate) (fun _ ↦ literalCensoring)
      (fun _ ↦ literalOutcome) constTrueRegime 1 := by
  rw [isInLiteralClassM2Prime_iff, condIndepNonObsFactual_iff,
    literalCondTreatmentExchangeableUncensFree_iff, isConsistentNat_iff]
  refine ⟨fun _ _ _ ↦ rightCensoringIrrelevance_iff.mpr EventuallyEq.rfl,
    hasSequentialPositivity_literalIndexMeasure, ?_, ?_,
    fun _ _ _ _ _ ↦ ⟨rfl, fun _ _ _ ↦ rfl, rfl⟩⟩
  · intro k hk1 hkK; obtain rfl : k = 1 := by omega
    have hconst : nonObsIndicator literalCensoring 1 = fun _ ↦ false := by ext ω; simp
    rw [hconst]; exact condIndepOn_const_right _ _ _ _
  · intro k hk1 hkK; obtain rfl : k = 1 := by omega
    have hconst : literalTreatment 1 = fun _ ↦ false := by ext ω; rfl
    rw [hconst]; exact condIndepOn_const_right _ _ _ _

/-- Under `literalIndexMeasure`, the censoring-eliminated survival estimand $\Psi_1^g(1)$ equals
`1 / 2`. -/
theorem psi1_literalIndexMeasure_eq :
    psi1 literalIndexMeasure (fun _ ↦ literalOutcome) constTrueRegime 1 = 1 / 2 := by
  rw [psi1_eq_measureReal (measurable_of_countable _), literalIndexMeasure_def,
    smul_count_real_apply]
  have hcard : (Finset.univ.filter fun ω : Fin 8 ↦
      ω ∈ {ω' : Fin 8 | literalOutcome 1 ω' = true}).card = 4 := by
    simp only [Set.mem_ofPred_eq, literalOutcome_succ]; decide
  rw [hcard]; norm_num

/-- Under `literalIndexMeasure`, the natural-censoring survival estimand $\Psi_2^g(1)$ equals
`1 / 2`. -/
theorem psi2_literalIndexMeasure_eq :
    psi2 literalIndexMeasure (fun _ ↦ literalOutcome) constTrueRegime 1 = 1 / 2 := by
  rw [psi2_eq_measureReal (measurable_of_countable _)]
  rw [← psi1_eq_measureReal (Y_elim := fun _ ↦ literalOutcome) (g := constTrueRegime)
    (measurable_of_countable _)]
  exact psi1_literalIndexMeasure_eq

private lemma stratumPreOutcome_literalIndexMeasure :
    stratumPreOutcome literalTreatment literalCensoring literalOutcome constTrueRegime 1 =
      {ω : Fin 8 | literalTreatment 0 ω = true} := by
  rw [stratumPreOutcome_def, stratumActUncens_def]
  ext ω
  simp [stratumSurvUncens_zero_eq_univ isSurvivalProcess_literalOutcome
    isMonotoneCensoring_literalCensoring]

/-- Under `literalIndexMeasure`, Robins's $g$-formula at `K = 1` evaluates to `3 / 4`. -/
theorem gFormula_literalIndexMeasure_eq :
    gFormula literalIndexMeasure unitCovariate literalTreatment literalCensoring literalOutcome
      constTrueRegime 1 = 3 / 4 := by
  have hpre := stratumPreOutcome_literalIndexMeasure
  have hcard1 : (Finset.univ.filter fun ω : Fin 8 ↦
      ω ∈ {ω' : Fin 8 | literalTreatment 0 ω' = true}).card = 4 := by
    simp only [Set.mem_ofPred_eq]; decide
  have hcard2 : (Finset.univ.filter fun ω : Fin 8 ↦
      ω ∈ ({ω' : Fin 8 | literalTreatment 0 ω' = true} ∩
        {ω' : Fin 8 | literalOutcome 1 ω' = true})).card = 3 := by
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, literalOutcome_succ]; decide
  have hpos : literalIndexMeasure (stratumPreOutcome literalTreatment literalCensoring
      literalOutcome constTrueRegime 1) ≠ 0 := by
    rw [hpre, literalIndexMeasure_def, smul_count_apply, hcard1]
    exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by norm_num)) (by norm_num)).ne'
  rw [gFormula_one_unitCovariate (Y := literalOutcome) (fun _ ↦ measurable_of_countable _)
      constTrueRegime hpos, hpre, measureReal_def, cond_apply MeasurableSet.of_discrete,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    literalIndexMeasure_def, smul_count_real_apply, smul_count_real_apply, hcard1, hcard2]
  norm_num

/-- Combined disproof of $g$-formula identification under the literal $A_k$-indexed causal classes:
there exist a finite probability space (`Fin 8` with `literalIndexMeasure`) and longitudinal
processes satisfying all standing survival, monotonicity, and measurability conditions together
with `IsInLiteralClassM1`, `IsInLiteralClassM2`, and `IsInLiteralClassM2Prime` at `K = 1`, yet
both $\Psi_1^g(1)$ and $\Psi_2^g(1)$ differ from `gFormula` at `1`. -/
theorem exists_literal_classes_psi_ne_gFormula :
    ∃ (P : Measure (Fin 8)) (_ : IsProbabilityMeasure P)
      (L : ℕ → Fin 8 → Unit) (A : ℕ → Fin 8 → Bool)
      (C : ℕ → Unit → Fin 8 → Bool) (Y : ℕ → Fin 8 → Bool)
      (L_elim L_nat : (ℕ → Bool) → ℕ → Fin 8 → Unit)
      (C_nat : (ℕ → Bool) → ℕ → Unit → Fin 8 → Bool)
      (Y_elim Y_nat : (ℕ → Bool) → ℕ → Fin 8 → Bool) (g : ℕ → Bool),
      IsSurvivalProcess Y ∧ IsSurvivalProcess (Y_elim g) ∧ IsSurvivalProcess (Y_nat g) ∧
      IsMonotoneCensoring C ∧ IsMonotoneCensoring (C_nat g) ∧
      (∀ m, Measurable (L m)) ∧ (∀ m, Measurable (A m)) ∧ (∀ m j, Measurable (C m j)) ∧
      (∀ m, Measurable (Y m)) ∧
      (∀ m, Measurable (Y_elim g m)) ∧ (∀ m, Measurable (Y_nat g m)) ∧
      IsInLiteralClassM1 P L A C Y L_elim Y_elim g 1 ∧
      IsInLiteralClassM2 P L A C Y Y_elim L_nat C_nat Y_nat g 1 ∧
      IsInLiteralClassM2Prime P L A C Y Y_elim L_nat C_nat Y_nat g 1 ∧
      psi1 P Y_elim g 1 ≠ gFormula P L A C Y g 1 ∧
      psi2 P Y_nat g 1 ≠ gFormula P L A C Y g 1 := by
  refine ⟨literalIndexMeasure, isProbabilityMeasure_literalIndexMeasure,
    unitCovariate, literalTreatment, literalCensoring, literalOutcome,
    fun _ ↦ unitCovariate, fun _ ↦ unitCovariate, fun _ ↦ literalCensoring,
    fun _ ↦ literalOutcome, fun _ ↦ literalOutcome, constTrueRegime,
    isSurvivalProcess_literalOutcome, isSurvivalProcess_literalOutcome,
    isSurvivalProcess_literalOutcome, isMonotoneCensoring_literalCensoring,
    isMonotoneCensoring_literalCensoring,
    fun _ ↦ measurable_const, fun _ ↦ measurable_of_countable _,
    fun _ _ ↦ measurable_const, fun _ ↦ measurable_of_countable _,
    fun _ ↦ measurable_of_countable _, fun _ ↦ measurable_of_countable _,
    isInLiteralClassM1_literalIndexMeasure, isInLiteralClassM2_literalIndexMeasure,
    isInLiteralClassM2Prime_literalIndexMeasure, ?_, ?_⟩
  · rw [psi1_literalIndexMeasure_eq, gFormula_literalIndexMeasure_eq]; norm_num
  · rw [psi2_literalIndexMeasure_eq, gFormula_literalIndexMeasure_eq]; norm_num

/-! ### 3. Counterexample 2: Omitted `RightCensoringIrrelevance` in $\mathcal{M}_2'$ (`Fin 4`) -/

/-- Uniform probability measure on `Fin 4` separating $\Psi_1^g(1)$ from $\Psi_2^g(1)$ and
`gFormula` under `IsInClassM2Prime`. -/
noncomputable def m2PrimeGapMeasure : Measure (Fin 4) :=
  (4 : ℝ≥0∞)⁻¹ • Measure.count

theorem m2PrimeGapMeasure_def :
    m2PrimeGapMeasure = (4 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 4)) := by rfl

/-- `m2PrimeGapMeasure` is a probability measure on `Fin 4`. -/
instance instIsProbabilityMeasureM2PrimeGapMeasure :
    IsProbabilityMeasure m2PrimeGapMeasure :=
  isProbabilityMeasure_inv_smul_count (n := 4)

/-- Explicit theorem witness that `m2PrimeGapMeasure` is a probability measure. -/
theorem isProbabilityMeasure_m2PrimeGapMeasure :
    IsProbabilityMeasure m2PrimeGapMeasure :=
  inferInstance

/-- Latent censoring indicator $U(\omega) = \mathbf{1}\{\omega < 2\}$ on `Fin 4`. -/
def m2PrimeGapLatent (ω : Fin 4) : Bool := decide (ω.1 < 2)

/-- Longitudinal treatment process on `Fin 4`: $A_0$ is `true` on even states `0, 2`, and
$A_{m+1}$ is identically `true`. -/
def m2PrimeGapTreatment : ℕ → Fin 4 → Bool
  | 0, ω => decide (ω.1 % 2 = 0)
  | _ + 1, _ => true

@[simp, grind =]
theorem m2PrimeGapTreatment_zero (ω : Fin 4) :
    m2PrimeGapTreatment 0 ω = decide (ω.1 % 2 = 0) := by rfl

@[simp, grind =]
theorem m2PrimeGapTreatment_succ (m : ℕ) (ω : Fin 4) :
    m2PrimeGapTreatment (m + 1) ω = true := by rfl

/-- Monotone observation-terminating process on `Fin 4`: `false` at `0` and equal to
`m2PrimeGapLatent` at all steps `m + 1`. -/
def m2PrimeGapCensoring : ℕ → Unit → Fin 4 → Bool
  | 0, _, _ => false
  | _ + 1, _, ω => m2PrimeGapLatent ω

@[simp, grind =]
theorem m2PrimeGapCensoring_zero (j : Unit) (ω : Fin 4) :
    m2PrimeGapCensoring 0 j ω = false := by rfl

@[simp, grind =]
theorem m2PrimeGapCensoring_succ (m : ℕ) (j : Unit) (ω : Fin 4) :
    m2PrimeGapCensoring (m + 1) j ω = m2PrimeGapLatent ω := by rfl

/-- Factual survival process on `Fin 4` (`true` everywhere). -/
def m2PrimeGapOutcome : ℕ → Fin 4 → Bool := fun _ _ ↦ true

@[simp, grind =]
theorem m2PrimeGapOutcome_apply (m : ℕ) (ω : Fin 4) : m2PrimeGapOutcome m ω = true := by rfl

/-- Potential survival process under censoring elimination on `Fin 4`: eliminating censoring alters
survival on `m2PrimeGapLatent = true` (`!m2PrimeGapLatent ω` at steps `m + 1`) while remaining
consistent on uncensored subjects. -/
def m2PrimeGapOutcomeElim : (ℕ → Bool) → ℕ → Fin 4 → Bool
  | _, 0, _ => true
  | _, _ + 1, ω => !m2PrimeGapLatent ω

@[simp, grind =]
theorem m2PrimeGapOutcomeElim_zero (g : ℕ → Bool) (ω : Fin 4) :
    m2PrimeGapOutcomeElim g 0 ω = true := by rfl

@[simp, grind =]
theorem m2PrimeGapOutcomeElim_succ (g : ℕ → Bool) (m : ℕ) (ω : Fin 4) :
    m2PrimeGapOutcomeElim g (m + 1) ω = !m2PrimeGapLatent ω := by rfl

/-- `m2PrimeGapOutcome` satisfies survival monotonicity. -/
theorem isSurvivalProcess_m2PrimeGapOutcome : IsSurvivalProcess m2PrimeGapOutcome := by
  rw [isSurvivalProcess_iff]; exact ⟨fun _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

/-- `m2PrimeGapOutcomeElim g` satisfies survival monotonicity for every regime `g`. -/
theorem isSurvivalProcess_m2PrimeGapOutcomeElim (g : ℕ → Bool) :
    IsSurvivalProcess (m2PrimeGapOutcomeElim g) := by
  rw [isSurvivalProcess_iff]
  refine ⟨fun _ ↦ rfl, fun m n hmn _ hn ↦ ?_⟩
  cases m with
  | zero => rfl
  | succ _ => cases n with | zero => omega | succ _ => exact hn

/-- `m2PrimeGapCensoring` satisfies censoring monotonicity. -/
theorem isMonotoneCensoring_m2PrimeGapCensoring : IsMonotoneCensoring m2PrimeGapCensoring := by
  rw [isMonotoneCensoring_iff]
  refine ⟨fun _ _ ↦ rfl, fun m n hmn _ _ hm ↦ ?_⟩
  cases m with
  | zero => exact absurd hm Bool.false_ne_true
  | succ _ => cases n with | zero => omega | succ _ => exact hm

/-- Counterfactual consistency `IsConsistentElim` holds at `K = 1` on the `Fin 4` model: whenever
`m2PrimeGapCensoring 1 () ω = false`, `m2PrimeGapLatent ω = false`, so
`m2PrimeGapOutcomeElim g 1 ω = true = m2PrimeGapOutcome 1 ω`. -/
theorem isConsistentElim_m2PrimeGapMeasure :
    IsConsistentElim unitCovariate m2PrimeGapTreatment m2PrimeGapCensoring m2PrimeGapOutcome
      (fun _ ↦ unitCovariate) m2PrimeGapOutcomeElim constTrueRegime 1 := by
  rw [isConsistentElim_iff]
  intro k hk1 hkK ω _ hC
  obtain rfl : k = 1 := by omega
  refine ⟨rfl, ?_⟩
  ext ⟨i, hi⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp [histUpTo_apply]
  · have hC1 : m2PrimeGapLatent ω = false := hC 1 le_rfl ()
    simp [histUpTo_apply, hC1]

/-- The `Fin 4` model satisfies the repaired causal class `IsInClassM2Prime` at `K = 1`. -/
theorem isInClassM2Prime_m2PrimeGapMeasure :
    IsInClassM2Prime m2PrimeGapMeasure unitCovariate m2PrimeGapTreatment m2PrimeGapCensoring
      m2PrimeGapOutcome (fun _ ↦ unitCovariate) (fun _ ↦ m2PrimeGapCensoring)
      (fun _ ↦ m2PrimeGapOutcome) constTrueRegime 1 := by
  rw [isInClassM2Prime_iff, condIndepNonObsFactual_iff,
    condTreatmentExchangeableUncensFree_iff, isConsistentNat_iff]
  refine ⟨?_, ?_, ?_, fun _ _ _ _ _ ↦ ⟨rfl, fun _ _ _ ↦ rfl, rfl⟩⟩
  · refine hasSequentialPositivity_one_unitCovariate isSurvivalProcess_m2PrimeGapOutcome
      isMonotoneCensoring_m2PrimeGapCensoring constTrueRegime ?_
    rw [m2PrimeGapMeasure_def, smul_count_apply]
    have hcard : (Finset.univ.filter fun ω : Fin 4 ↦
        ω ∈ {ω' : Fin 4 | m2PrimeGapTreatment 0 ω' = constTrueRegime 0 ∧
          nonObsIndicator m2PrimeGapCensoring 1 ω' = false}).card = 1 := by
      have hset : ∀ ω : Fin 4,
          (m2PrimeGapTreatment 0 ω = constTrueRegime 0 ∧
            nonObsIndicator m2PrimeGapCensoring 1 ω = false) ↔
            (m2PrimeGapTreatment 0 ω = true ∧ m2PrimeGapLatent ω = false) := fun _ ↦ by simp
      simp_rw [Set.mem_ofPred_eq, hset]
      decide
    rw [hcard]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by norm_num)) (by norm_num)
  · intro k hk1 hkK; obtain rfl : k = 1 := by omega
    have hconst :
        (fun ω : Fin 4 ↦
          (futureFrom m2PrimeGapOutcome 1 1 ω,
           futureFrom (unitCovariate (Ω := Fin 4)) 1 1 ω,
           futureFrom m2PrimeGapTreatment 1 1 ω)) =
        fun _ ↦ (fun _ ↦ true, fun _ ↦ (), fun _ ↦ true) := by
      funext ω
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · funext m; simp [futureFrom_apply]
      · funext m
        have hi2 := m.1.isLt
        have hi1 := m.2
        have hi : m.1.1 = 1 := by omega
        simp [futureFrom_apply, hi]
    rw [hconst]
    exact condIndepOn_const_left _ _ _ _
  · intro k hk1 hkK; obtain rfl : k = 1 := by omega
    have hconst : futureFrom m2PrimeGapOutcome 1 1 = fun _ _ ↦ true := by
      ext ω m; simp [futureFrom_apply]
    rw [hconst]
    exact condIndepOn_const_left _ _ _ _

/-- Under `m2PrimeGapMeasure`, the censoring-eliminated estimand $\Psi_1^g(1)$ equals `1 / 2`. -/
theorem psi1_m2PrimeGapMeasure_eq :
    psi1 m2PrimeGapMeasure m2PrimeGapOutcomeElim constTrueRegime 1 = 1 / 2 := by
  rw [psi1_eq_measureReal (measurable_of_countable _), m2PrimeGapMeasure_def,
    smul_count_real_apply]
  have hcard : (Finset.univ.filter fun ω : Fin 4 ↦
      ω ∈ {ω' : Fin 4 | m2PrimeGapOutcomeElim constTrueRegime 1 ω' = true}).card = 2 := by
    simp only [Set.mem_ofPred_eq, m2PrimeGapOutcomeElim_succ]; decide
  rw [hcard]; norm_num

/-- Under `m2PrimeGapMeasure`, the natural-censoring estimand $\Psi_2^g(1)$ equals `1`. -/
theorem psi2_m2PrimeGapMeasure_eq :
    psi2 m2PrimeGapMeasure (fun _ ↦ m2PrimeGapOutcome) constTrueRegime 1 = 1 := by
  rw [psi2_eq_measureReal (measurable_of_countable _)]
  simp

private lemma mem_stratumPreOutcome_m2PrimeGap :
    (2 : Fin 4) ∈ stratumPreOutcome m2PrimeGapTreatment m2PrimeGapCensoring
      m2PrimeGapOutcome constTrueRegime 1 := by
  rw [stratumPreOutcome_def, stratumActUncens_def]
  simp [stratumSurvUncens_zero_eq_univ isSurvivalProcess_m2PrimeGapOutcome
    isMonotoneCensoring_m2PrimeGapCensoring, m2PrimeGapLatent]

/-- Under `m2PrimeGapMeasure`, Robins's $g$-formula at `K = 1` equals `1` (matching $\Psi_2^g(1)$
and differing from $\Psi_1^g(1) = 1 / 2$). -/
theorem gFormula_m2PrimeGapMeasure_eq :
    gFormula m2PrimeGapMeasure unitCovariate m2PrimeGapTreatment m2PrimeGapCensoring
      m2PrimeGapOutcome constTrueRegime 1 = 1 := by
  have hpos : m2PrimeGapMeasure (stratumPreOutcome m2PrimeGapTreatment m2PrimeGapCensoring
      m2PrimeGapOutcome constTrueRegime 1) ≠ 0 := by
    have hle : m2PrimeGapMeasure {(2 : Fin 4)} ≤
        m2PrimeGapMeasure (stratumPreOutcome m2PrimeGapTreatment m2PrimeGapCensoring
          m2PrimeGapOutcome constTrueRegime 1) :=
      measure_mono (singleton_subset_iff.mpr mem_stratumPreOutcome_m2PrimeGap)
    have hpos2 : 0 < m2PrimeGapMeasure {(2 : Fin 4)} := by
      rw [m2PrimeGapMeasure_def, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
      exact ENNReal.inv_pos.mpr (by norm_num)
    exact (lt_of_lt_of_le hpos2 hle).ne'
  rw [gFormula_one_unitCovariate (Y := m2PrimeGapOutcome) (fun _ ↦ measurable_of_countable _)
      constTrueRegime hpos]
  have : IsProbabilityMeasure (m2PrimeGapMeasure[|stratumPreOutcome m2PrimeGapTreatment
      m2PrimeGapCensoring m2PrimeGapOutcome constTrueRegime 1]) :=
    cond_isProbabilityMeasure hpos
  simp

/-- Combined disproof of $\Psi_1^g$ identification under `IsInClassM2Prime` without
`RightCensoringIrrelevance`: there exist a finite probability space (`Fin 4` with
`m2PrimeGapMeasure`) and longitudinal processes satisfying all standing survival, monotonicity,
and measurability conditions together with `IsInClassM2Prime` and `IsConsistentElim` at `K = 1`,
for which $\Psi_2^g(1) = \mathrm{gFormula}(1) = 1$ whereas $\Psi_1^g(1) = 1 / 2 \neq
\mathrm{gFormula}(1)$. -/
theorem exists_isInClassM2Prime_psi1_ne_gFormula :
    ∃ (P : Measure (Fin 4)) (_ : IsProbabilityMeasure P)
      (L : ℕ → Fin 4 → Unit) (A : ℕ → Fin 4 → Bool)
      (C : ℕ → Unit → Fin 4 → Bool) (Y : ℕ → Fin 4 → Bool)
      (L_elim L_nat : (ℕ → Bool) → ℕ → Fin 4 → Unit)
      (C_nat : (ℕ → Bool) → ℕ → Unit → Fin 4 → Bool)
      (Y_elim Y_nat : (ℕ → Bool) → ℕ → Fin 4 → Bool) (g : ℕ → Bool),
      IsSurvivalProcess Y ∧ IsSurvivalProcess (Y_elim g) ∧ IsSurvivalProcess (Y_nat g) ∧
      IsMonotoneCensoring C ∧ IsMonotoneCensoring (C_nat g) ∧
      (∀ m, Measurable (L m)) ∧ (∀ m, Measurable (A m)) ∧ (∀ m j, Measurable (C m j)) ∧
      (∀ m, Measurable (Y m)) ∧ (∀ m, Measurable (Y_elim g m)) ∧ (∀ m, Measurable (Y_nat g m)) ∧
      IsConsistentElim L A C Y L_elim Y_elim g 1 ∧
      IsInClassM2Prime P L A C Y L_nat C_nat Y_nat g 1 ∧
      psi2 P Y_nat g 1 = gFormula P L A C Y g 1 ∧
      psi1 P Y_elim g 1 ≠ gFormula P L A C Y g 1 := by
  refine ⟨m2PrimeGapMeasure, isProbabilityMeasure_m2PrimeGapMeasure,
    unitCovariate, m2PrimeGapTreatment, m2PrimeGapCensoring, m2PrimeGapOutcome,
    fun _ ↦ unitCovariate, fun _ ↦ unitCovariate, fun _ ↦ m2PrimeGapCensoring,
    m2PrimeGapOutcomeElim, fun _ ↦ m2PrimeGapOutcome, constTrueRegime,
    isSurvivalProcess_m2PrimeGapOutcome,
    isSurvivalProcess_m2PrimeGapOutcomeElim constTrueRegime,
    isSurvivalProcess_m2PrimeGapOutcome,
    isMonotoneCensoring_m2PrimeGapCensoring, isMonotoneCensoring_m2PrimeGapCensoring,
    fun _ ↦ measurable_const, fun _ ↦ measurable_of_countable _,
    fun _ _ ↦ measurable_of_countable _, fun _ ↦ measurable_const,
    fun _ ↦ measurable_of_countable _, fun _ ↦ measurable_const,
    isConsistentElim_m2PrimeGapMeasure, isInClassM2Prime_m2PrimeGapMeasure, ?_, ?_⟩
  · rw [psi2_m2PrimeGapMeasure_eq, gFormula_m2PrimeGapMeasure_eq]
  · rw [psi1_m2PrimeGapMeasure_eq, gFormula_m2PrimeGapMeasure_eq]; norm_num

end

end Papers.arxiv_2511_17379
