module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bondaschi, Michael Gastpar, "The
   Conditional Regret-Capacity Theorem for Batch Universal Prediction", arXiv:2508.10282 (v1),
   https://arxiv.org/abs/2508.10282. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10282.AlphaRegretCapacity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section V (Part 3): Eq. (68) Prefactor Counterexample and Theorem 4 Non-Vacuity Witnesses

This module companion to `Papers.arxiv_2508_10282.AlphaRegretCapacity` formalizes:

* Public counterexample (`eq68_missing_prefactor_counterexample`) showing that omitting the
  $(\alpha - 1)^{-1}$ prefactor in Eq. (68) (`ITW25_final.tex:350`) of Marco Bondaschi and Michael
  Gastpar, *"The Conditional Regret-Capacity Theorem for Batch Universal Prediction"*
  (`arXiv:2508.10282v1`), produces a false derivative formula even on a strictly positive family at
  a capacity-achieving prior.
* Domain-authentic non-vacuity witnesses (`exists_alpha_regret_capacity_witness` on
  `twoPointBinaryFamily`, and `exists_alpha_regret_capacity_boundary_witness` on the boundary-zero
  point-mass family `PMF.pure`) jointly satisfying all hypotheses of **Theorem 4**
  (`alpha_regret_capacity`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2508_10282

/-! ### Counterexample to the missing $(\alpha - 1)^{-1}$ prefactor in Eq. (68) -/

section Eq68Counterexample

private def threePointBinaryFamily (θ : Fin 3) : PMF Bool :=
  match θ with
  | 0 => bernoulliBoolPMF (1 / 4) (by norm_num) (by norm_num)
  | 1 => bernoulliBoolPMF (3 / 4) (by norm_num) (by norm_num)
  | 2 => uniformBoolPMF

private theorem threePointBinaryFamily_pos (θ : Fin 3) (y : Bool) :
    0 < (threePointBinaryFamily θ y).toReal := by
  fin_cases θ <;> cases y <;>
    simp [threePointBinaryFamily, bernoulliBoolPMF_toReal] <;> norm_num

private theorem integral_twoPointFin3 (g : Fin 3 → ℝ) :
    (∫ θ, g θ ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : Fin 3) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : Fin 3))) = 2⁻¹ * g 0 + 2⁻¹ * g 1 := by
  have hg : Measurable g := Measurable.of_discrete
  have hd0 : Integrable g (Measure.dirac (0 : Fin 3)) :=
    integrable_dirac' hg.stronglyMeasurable (by simp)
  have hd1 : Integrable g (Measure.dirac (1 : Fin 3)) :=
    integrable_dirac' hg.stronglyMeasurable (by simp)
  rw [integral_add_measure (hd0.smul_measure (by simp)) (hd1.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure,
    integral_dirac' g 0 hg.stronglyMeasurable, integral_dirac' g 1 hg.stronglyMeasurable]
  simp [smul_eq_mul]

/-- **Counterexample to Eq. (68) without the $(\alpha - 1)^{-1}$ prefactor**:
For $\Theta = \mathrm{Fin}\ 3$, $X = \mathrm{Bool}$, $n = 0$, $\alpha = 3$, the strictly positive
family $p_0 = \mathrm{Bernoulli}(1/4)$, $p_1 = \mathrm{Bernoulli}(3/4)$, $p_2 = \mathrm{Unif}$,
the capacity-achieving prior $w^* = \tfrac{1}{2}\delta_0 + \tfrac{1}{2}\delta_1$, and
$\tilde{\theta} = 2$, the right-hand derivative $f'_3(0)$ equals $-3/14$, whereas the unscaled
expression $\exp(2 R_3(\hat{p}_3^*, 2)) / \exp(2 I_3^{w^*}) - 1$ equals $-3/7 \ne -3/14$. -/
theorem eq68_missing_prefactor_counterexample :
    ∃ (p : Fin 3 → PMF Bool) (wStar : Measure (Fin 3)),
      IsProbabilityMeasure wStar ∧
      (∀ θ y, 0 < (p θ y).toReal) ∧
      (∀ w : Measure (Fin 3), IsProbabilityMeasure w →
        condSibsonMutualInfoENN 3 0 p w ≤ condSibsonMutualInfoENN 3 0 p wStar) ∧
      0 < condSibsonMutualInfoENN 3 0 p wStar ∧
      ∃ f' : ℝ,
        HasDerivWithinAt (perturbedCondSibsonMutualInfo 3 0 p wStar 2) f' (Set.Icc 0 1) 0 ∧
        f' ≠ Real.exp ((3 - 1) *
            batchAlphaRegret 3 p (condAlphaNMLPredictor 3 0 p wStar) 2) /
          Real.exp ((3 - 1) * condSibsonMutualInfo 3 0 p wStar) - 1 := by
  let p := threePointBinaryFamily
  let wStar : Measure (Fin 3) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : Fin 3) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : Fin 3)
  have hwStar : IsProbabilityMeasure wStar := ⟨by
    simp [wStar, ENNReal.inv_two_add_inv_two]⟩
  have hm : ∀ y : Bool, Measurable fun θ : Fin 3 ↦ (p θ y).toReal :=
    fun _ ↦ Measurable.of_discrete
  have hα : (1 : ℝ) < 3 := by norm_num
  have h3_cast : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  have h2_cast : (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) := by norm_num
  have hA : ∀ (x : Fin 0 → Bool) (y : Bool), priorAlphaJointWeight 3 0 p wStar x y = 7 / 32 := by
    intro x y
    rw [priorAlphaJointWeight_def, integral_twoPointFin3]
    simp only [iidBatchPMF_toReal, Finset.univ_eq_empty, Finset.prod_empty, one_mul, h3_cast,
      Real.rpow_natCast]
    cases y <;> simp [p, threePointBinaryFamily, bernoulliBoolPMF_toReal] <;> norm_num
  have hS : ∀ (x : Fin 0 → Bool),
      condSibsonPartition 3 0 p wStar x = 2 * (7 / 32 : ℝ) ^ (3 : ℝ)⁻¹ := fun x ↦ by
    rw [condSibsonPartition_def, Fintype.sum_bool, hA x true, hA x false]; ring
  have hS_pow : ∀ (x : Fin 0 → Bool), (condSibsonPartition 3 0 p wStar x) ^ (3 : ℝ) = 7 / 4 := by
    intro x
    rw [hS x, Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num), inv_mul_cancel₀ (by norm_num), Real.rpow_one,
      h3_cast, Real.rpow_natCast]
    norm_num
  have hsum : ∑ x : Fin 0 → Bool, (condSibsonPartition 3 0 p wStar x) ^ (3 : ℝ) = 7 / 4 := by
    rw [Fintype.sum_unique, hS_pow]
  have hI_real : condSibsonMutualInfo 3 0 p wStar = 2⁻¹ * Real.log (7 / 4) := by
    rw [condSibsonMutualInfo_eq_closedForm hα hm threePointBinaryFamily_pos wStar, hsum]
    norm_num
  have hI_enn : condSibsonMutualInfoENN 3 0 p wStar = ENNReal.ofReal (2⁻¹ * Real.log (7 / 4)) := by
    rw [condSibsonMutualInfoENN_eq_closedForm hα hm wStar, hsum]; norm_num
  have hpred : ∀ (x : Fin 0 → Bool) (y : Bool),
      (condAlphaNMLPredictor 3 0 p wStar x y).toReal = 2⁻¹ := fun x y ↦ by
    have hSpos : 0 < condSibsonPartition 3 0 p wStar x := by
      rw [hS x]; positivity
    rw [condAlphaNMLPredictor_toReal_of_pos 3 0 p wStar x y hSpos, hA x y, hS x]
    have hne : (7 / 32 : ℝ) ^ (3 : ℝ)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hne]
  have hpred_pos : ∀ (x : Fin 0 → Bool) (y : Bool),
      0 < (condAlphaNMLPredictor 3 0 p wStar x y).toReal := fun x y ↦ by
    rw [hpred x y]; norm_num
  have hmom0 : batchAlphaMoment 3 p (condAlphaNMLPredictor 3 0 p wStar) 0 = 7 / 4 := by
    rw [batchAlphaMoment_def, Fintype.sum_unique]
    simp only [iidBatchPMF_toReal, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      pmfRenyiSum_def, Fintype.sum_bool, hpred, h2_cast, Real.rpow_natCast]
    simp [p, threePointBinaryFamily, bernoulliBoolPMF_toReal]; norm_num
  have hmom1 : batchAlphaMoment 3 p (condAlphaNMLPredictor 3 0 p wStar) 1 = 7 / 4 := by
    rw [batchAlphaMoment_def, Fintype.sum_unique]
    simp only [iidBatchPMF_toReal, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      pmfRenyiSum_def, Fintype.sum_bool, hpred, h2_cast, Real.rpow_natCast]
    simp [p, threePointBinaryFamily, bernoulliBoolPMF_toReal]; norm_num
  have hmom2 : batchAlphaMoment 3 p (condAlphaNMLPredictor 3 0 p wStar) 2 = 1 := by
    rw [batchAlphaMoment_def, Fintype.sum_unique]
    simp only [iidBatchPMF_toReal, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      pmfRenyiSum_def, Fintype.sum_bool, hpred, h2_cast, Real.rpow_natCast]
    simp [p, threePointBinaryFamily]; norm_num
  have hreg_le : ∀ θ : Fin 3,
      batchAlphaRegretENN 3 p (condAlphaNMLPredictor 3 0 p wStar) θ ≤
        condSibsonMutualInfoENN 3 0 p wStar := fun θ ↦ by
    rw [batchAlphaRegretENN_eq_ofReal_of_support hα p _ θ
      (fun x y _ _ h0 ↦ by have := hpred x y; simp [h0] at this), hI_enn]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [batchAlphaRegret_def]
    have hmom_le : batchAlphaMoment 3 p (condAlphaNMLPredictor 3 0 p wStar) θ ≤ 7 / 4 := by
      fin_cases θ
      · exact hmom0.le
      · exact hmom1.le
      · exact hmom2.le.trans (by norm_num)
    have hmom_pos : 0 < batchAlphaMoment 3 p (condAlphaNMLPredictor 3 0 p wStar) θ :=
      batchAlphaMoment_pos 3 p _ θ hpred_pos
    have hlog := Real.log_le_log hmom_pos hmom_le
    norm_num; linarith
  have hmax : ∀ w : Measure (Fin 3), IsProbabilityMeasure w →
      condSibsonMutualInfoENN 3 0 p w ≤ condSibsonMutualInfoENN 3 0 p wStar := fun w _ ↦
    (condSibsonMutualInfoENN_le_maxBatchAlphaRegretENN hα p w _).trans
      (by rw [maxBatchAlphaRegretENN_def]; exact iSup_le hreg_le)
  have hpos : 0 < condSibsonMutualInfoENN 3 0 p wStar := by
    rw [hI_enn]
    exact ENNReal.ofReal_pos.2 (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  have hd := hasDerivWithinAt_perturbedCondSibsonMutualInfo_zero (n := 0) hα hm
    threePointBinaryFamily_pos wStar 2
  refine ⟨p, wStar, hwStar, threePointBinaryFamily_pos, hmax, hpos, _, hd, ?_⟩
  have hexp2 : Real.exp ((3 - 1) * batchAlphaRegret 3 p (condAlphaNMLPredictor 3 0 p wStar) 2) =
      1 := by
    rw [exp_mul_batchAlphaRegret hα p _ 2 hpred_pos, hmom2]
  have hexpI : Real.exp ((3 - 1) * condSibsonMutualInfo 3 0 p wStar) = 7 / 4 := by
    rw [exp_mul_condSibsonMutualInfo hα hm threePointBinaryFamily_pos wStar, hsum]
  rw [hexp2, hexpI]
  norm_num

end Eq68Counterexample

/-! ### Domain-authentic non-vacuity witnesses for Theorem 4 -/

section NonVacuityWitness

theorem priorAlphaJointWeight_twoPointBinaryFamily_flip (α : ℝ) (n : ℕ)
    (x : Fin n → Bool) (y : Bool) :
    priorAlphaJointWeight α n twoPointBinaryFamily uniformBoolPMF.toMeasure
        (flipBoolSeq n x) (!y) =
      priorAlphaJointWeight α n twoPointBinaryFamily uniformBoolPMF.toMeasure x y := by
  rw [priorAlphaJointWeight_def, priorAlphaJointWeight_def,
    integral_uniformBoolPMF_toMeasure, integral_uniformBoolPMF_toMeasure]
  have htrue := iidBatchPMF_twoPointBinaryFamily_flip n false x
  have hfalse := iidBatchPMF_twoPointBinaryFamily_flip n true x
  have hy_true := twoPointBinaryFamily_not_not_toReal false y
  have hy_false := twoPointBinaryFamily_not_not_toReal true y
  simp only [Bool.not_false, Bool.not_true] at htrue hfalse hy_true hy_false
  rw [htrue, hfalse, hy_true, hy_false]; ring

theorem condSibsonPartition_twoPointBinaryFamily_flip (α : ℝ) (n : ℕ)
    (x : Fin n → Bool) :
    condSibsonPartition α n twoPointBinaryFamily uniformBoolPMF.toMeasure (flipBoolSeq n x) =
      condSibsonPartition α n twoPointBinaryFamily uniformBoolPMF.toMeasure x := by
  rw [condSibsonPartition_def, condSibsonPartition_def, Fintype.sum_bool, Fintype.sum_bool]
  have ht := priorAlphaJointWeight_twoPointBinaryFamily_flip α n x false
  have hf := priorAlphaJointWeight_twoPointBinaryFamily_flip α n x true
  simp only [Bool.not_false, Bool.not_true] at ht hf
  rw [ht, hf, add_comm]

theorem condAlphaNMLPredictor_twoPointBinaryFamily_flip {α : ℝ} (hα : 0 < α) (n : ℕ)
    (x : Fin n → Bool) (y : Bool) :
    (condAlphaNMLPredictor α n twoPointBinaryFamily uniformBoolPMF.toMeasure
        (flipBoolSeq n x) (!y)).toReal =
      (condAlphaNMLPredictor α n twoPointBinaryFamily uniformBoolPMF.toMeasure x y).toReal := by
  have hm : ∀ y : Bool, Measurable fun θ ↦ (twoPointBinaryFamily θ y).toReal :=
    fun _ ↦ Measurable.of_discrete
  rw [condAlphaNMLPredictor_toReal_of_pos _ _ _ _ _ _
      (condSibsonPartition_pos hα hm twoPointBinaryFamily_pos uniformBoolPMF.toMeasure _),
    condAlphaNMLPredictor_toReal_of_pos _ _ _ _ _ _
      (condSibsonPartition_pos hα hm twoPointBinaryFamily_pos uniformBoolPMF.toMeasure _),
    priorAlphaJointWeight_twoPointBinaryFamily_flip,
    condSibsonPartition_twoPointBinaryFamily_flip]

theorem batchAlphaMoment_twoPointBinaryFamily_false_eq_true {α : ℝ} (hα : 0 < α) (n : ℕ) :
    batchAlphaMoment α twoPointBinaryFamily
        (condAlphaNMLPredictor α n twoPointBinaryFamily uniformBoolPMF.toMeasure) false =
      batchAlphaMoment α twoPointBinaryFamily
        (condAlphaNMLPredictor α n twoPointBinaryFamily uniformBoolPMF.toMeasure) true := by
  rw [batchAlphaMoment_def, batchAlphaMoment_def, ← Equiv.sum_comp (flipBoolSeq n)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx := iidBatchPMF_twoPointBinaryFamily_flip n true x
  simp only [Bool.not_true] at hx
  rw [hx]; congr 1
  rw [pmfRenyiSum_def, pmfRenyiSum_def, Fintype.sum_bool, Fintype.sum_bool]
  have hy_t := twoPointBinaryFamily_not_not_toReal true false
  have hy_f := twoPointBinaryFamily_not_not_toReal true true
  have hp_t := condAlphaNMLPredictor_twoPointBinaryFamily_flip hα n x false
  have hp_f := condAlphaNMLPredictor_twoPointBinaryFamily_flip hα n x true
  simp only [Bool.not_true, Bool.not_false] at hy_t hy_f hp_t hp_f
  rw [hy_t, hy_f, hp_t, hp_f, add_comm]

theorem batchAlphaRegret_twoPointBinaryFamily_false_eq_true {α : ℝ} (hα : 0 < α) (n : ℕ) :
    batchAlphaRegret α twoPointBinaryFamily
        (condAlphaNMLPredictor α n twoPointBinaryFamily uniformBoolPMF.toMeasure) false =
      batchAlphaRegret α twoPointBinaryFamily
        (condAlphaNMLPredictor α n twoPointBinaryFamily uniformBoolPMF.toMeasure) true := by
  rw [batchAlphaRegret_def, batchAlphaRegret_def,
    batchAlphaMoment_twoPointBinaryFamily_false_eq_true hα]

theorem condSibsonMutualInfo_twoPointBinaryFamily_uniform_eq {α : ℝ} (hα : 1 < α) (n : ℕ) :
    condSibsonMutualInfo α n twoPointBinaryFamily uniformBoolPMF.toMeasure =
      batchAlphaRegret α twoPointBinaryFamily
        (condAlphaNMLPredictor α n twoPointBinaryFamily uniformBoolPMF.toMeasure) true := by
  have hm : ∀ y : Bool, Measurable fun θ ↦ (twoPointBinaryFamily θ y).toReal :=
    fun _ ↦ Measurable.of_discrete
  let pHatStar := condAlphaNMLPredictor α n twoPointBinaryFamily uniformBoolPMF.toMeasure
  have hconst : ∀ θ : Bool, batchAlphaMoment α twoPointBinaryFamily pHatStar θ =
      batchAlphaMoment α twoPointBinaryFamily pHatStar true := fun θ ↦ by
    cases θ
    · exact batchAlphaMoment_twoPointBinaryFamily_false_eq_true (zero_lt_one.trans hα) n
    · rfl
  rw [condSibsonMutualInfo_eq_condRenyiDiv_condAlphaNMLPredictor hα hm
    twoPointBinaryFamily_pos uniformBoolPMF.toMeasure, condRenyiDiv_def, batchAlphaRegret_def]
  change (α - 1)⁻¹ * Real.log
      (∫ θ, batchAlphaMoment α twoPointBinaryFamily pHatStar θ ∂uniformBoolPMF.toMeasure) = _
  simp_rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rfl

/-- On the non-degenerate two-point binary family $p_{\mathrm{true}} = \mathrm{Bernoulli}(1/4)$,
$p_{\mathrm{false}} = \mathrm{Bernoulli}(3/4)$, the uniform prior on `Bool` maximizes
$I_\alpha^w(\theta, Y \mid X^n)$ over all probability measures $w$ on `Bool`. -/
theorem condSibsonMutualInfo_twoPointBinaryFamily_le_uniform {α : ℝ} (hα : 1 < α) (n : ℕ)
    (w : Measure Bool) [IsProbabilityMeasure w] :
    condSibsonMutualInfo α n twoPointBinaryFamily w ≤
      condSibsonMutualInfo α n twoPointBinaryFamily uniformBoolPMF.toMeasure := by
  have hm : ∀ y : Bool, Measurable fun θ ↦ (twoPointBinaryFamily θ y).toReal :=
    fun _ ↦ Measurable.of_discrete
  let pHatStar := condAlphaNMLPredictor α n twoPointBinaryFamily uniformBoolPMF.toMeasure
  have hconst : ∀ θ : Bool, batchAlphaMoment α twoPointBinaryFamily pHatStar θ =
      batchAlphaMoment α twoPointBinaryFamily pHatStar true := fun θ ↦ by
    cases θ
    · exact batchAlphaMoment_twoPointBinaryFamily_false_eq_true (zero_lt_one.trans hα) n
    · rfl
  have hle := condSibsonMutualInfo_le_condRenyiDiv hα hm twoPointBinaryFamily_pos w pHatStar
    (condAlphaNMLPredictor_toReal_pos (zero_lt_one.trans hα) hm twoPointBinaryFamily_pos _)
  rw [condSibsonMutualInfo_twoPointBinaryFamily_uniform_eq hα n]
  refine hle.trans_eq ?_
  rw [condRenyiDiv_def, batchAlphaRegret_def]
  simp_rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rfl

/-- The maximal conditional Sibson mutual information $I_\alpha^{w^*}(\theta, Y \mid X^n)$ of the
two-point asymmetric binary family is strictly positive for all $\alpha > 1$ and
$n \in \mathbb{N}$. -/
theorem condSibsonMutualInfo_twoPointBinaryFamily_pos {α : ℝ} (hα : 1 < α) (n : ℕ) :
    0 < condSibsonMutualInfo α n twoPointBinaryFamily uniformBoolPMF.toMeasure := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hm : ∀ y : Bool, Measurable fun θ ↦ (twoPointBinaryFamily θ y).toReal :=
    fun _ ↦ Measurable.of_discrete
  let pHatStar := condAlphaNMLPredictor α n twoPointBinaryFamily uniformBoolPMF.toMeasure
  have hpHatStar : ∀ x y, 0 < (pHatStar x y).toReal :=
    condAlphaNMLPredictor_toReal_pos hα0 hm twoPointBinaryFamily_pos uniformBoolPMF.toMeasure
  rw [condSibsonMutualInfo_twoPointBinaryFamily_uniform_eq hα n, batchAlphaRegret_def]
  refine mul_pos (inv_pos.2 (sub_pos.2 hα)) (Real.log_pos ?_)
  refine lt_of_le_of_ne (one_le_batchAlphaMoment hα twoPointBinaryFamily pHatStar true hpHatStar)
    fun heq ↦ ?_
  let x₀ : Fin n → Bool := fun _ ↦ true
  have htheta_eq : ∀ θ : Bool,
      batchAlphaMoment α twoPointBinaryFamily pHatStar θ = 1 →
        twoPointBinaryFamily θ = pHatStar x₀ := fun θ hmom ↦ by
    have hsum_zero :
        ∑ x : Fin n → Bool, (iidBatchPMF n (twoPointBinaryFamily θ) x).toReal *
          (pmfRenyiSum α (twoPointBinaryFamily θ) (pHatStar x) - 1) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← batchAlphaMoment_def,
        hmom, PMF.sum_toReal_eq_one, sub_self]
    have hterm_nonneg : ∀ x : Fin n → Bool,
        0 ≤ (iidBatchPMF n (twoPointBinaryFamily θ) x).toReal *
          (pmfRenyiSum α (twoPointBinaryFamily θ) (pHatStar x) - 1) := fun x ↦
      mul_nonneg (iidBatchPMF_toReal_nonneg n (twoPointBinaryFamily θ) x)
        (sub_nonneg.2
          (one_le_pmfRenyiSum hα (twoPointBinaryFamily θ) (pHatStar x) (hpHatStar x)))
    have hx₀_zero :
        (iidBatchPMF n (twoPointBinaryFamily θ) x₀).toReal *
          (pmfRenyiSum α (twoPointBinaryFamily θ) (pHatStar x₀) - 1) = 0 :=
      le_antisymm
        ((Finset.single_le_sum (fun x _ ↦ hterm_nonneg x) (Finset.mem_univ x₀)).trans_eq hsum_zero)
        (hterm_nonneg x₀)
    have hrenyi_eq : pmfRenyiSum α (twoPointBinaryFamily θ) (pHatStar x₀) = 1 :=
      sub_eq_zero.1 ((mul_eq_zero.1 hx₀_zero).resolve_left
        (iidBatchPMF_toReal_pos (twoPointBinaryFamily_pos θ) x₀).ne')
    exact (pmfRenyiSum_eq_one_iff hα (twoPointBinaryFamily θ) (pHatStar x₀) (hpHatStar x₀)).1
      hrenyi_eq
  have htrue : twoPointBinaryFamily true = pHatStar x₀ := htheta_eq true heq.symm
  have hfalse : twoPointBinaryFamily false = pHatStar x₀ :=
    htheta_eq false ((batchAlphaMoment_twoPointBinaryFamily_false_eq_true hα0 n).trans heq.symm)
  have htf : (twoPointBinaryFamily true true).toReal =
      (twoPointBinaryFamily false true).toReal := by rw [htrue, hfalse]
  simp only [twoPointBinaryFamily_def, ↓reduceIte, Bool.false_eq_true,
    bernoulliBoolPMF_toReal] at htf
  norm_num at htf

/-- **Domain-authentic non-vacuity witness for Theorem 4 (`alpha_regret_capacity`)**:
On $\Theta = \mathrm{Bool}$ and $X = \mathrm{Bool}$, for every $\alpha > 1$ and $n \in \mathbb{N}$,
the non-degenerate two-point binary family `twoPointBinaryFamily`
($p_{\mathrm{true}} = \mathrm{Bernoulli}(1/4)$, $p_{\mathrm{false}} = \mathrm{Bernoulli}(3/4)$)
and the uniform prior $w^*$ on `Bool` jointly satisfy all hypotheses of Theorem 4 with strictly
positive minimax batch $\alpha$-regret $I_\alpha^{w^*}(\theta, Y \mid X^n) > 0$. -/
theorem exists_alpha_regret_capacity_witness {α : ℝ} (hα : 1 < α) (n : ℕ) :
    ∃ (p : Bool → PMF Bool) (_ : ∀ y : Bool, Measurable fun θ ↦ (p θ y).toReal)
      (wStar : Measure Bool) (_ : IsProbabilityMeasure wStar),
      0 < condSibsonMutualInfoENN α n p wStar ∧
      (∀ w : Measure Bool, IsProbabilityMeasure w →
        condSibsonMutualInfoENN α n p w ≤ condSibsonMutualInfoENN α n p wStar) ∧
      (∀ θ x, iidBatchPMF n (p θ) x ≠ 0 → 0 < priorBatchProb n p wStar x) ∧
      maxBatchAlphaRegretENN (n := n) α p (condAlphaNMLPredictor α n p wStar) =
        condSibsonMutualInfoENN α n p wStar ∧
      minimaxBatchAlphaRegret n α p = condSibsonMutualInfoENN α n p wStar := by
  have hm : ∀ y : Bool, Measurable fun θ ↦ (twoPointBinaryFamily θ y).toReal :=
    fun _ ↦ Measurable.of_discrete
  have henn_eq : ∀ w : Measure Bool, IsProbabilityMeasure w →
      condSibsonMutualInfoENN α n twoPointBinaryFamily w =
        ENNReal.ofReal (condSibsonMutualInfo α n twoPointBinaryFamily w) := fun w _ ↦ by
    rw [condSibsonMutualInfoENN_eq_closedForm hα hm w,
      condSibsonMutualInfo_eq_closedForm hα hm twoPointBinaryFamily_pos w]
  have hmax : ∀ w : Measure Bool, IsProbabilityMeasure w →
      condSibsonMutualInfoENN α n twoPointBinaryFamily w ≤
        condSibsonMutualInfoENN α n twoPointBinaryFamily uniformBoolPMF.toMeasure := fun w _ ↦ by
    rw [henn_eq w inferInstance, henn_eq uniformBoolPMF.toMeasure inferInstance]
    exact ENNReal.ofReal_le_ofReal (condSibsonMutualInfo_twoPointBinaryFamily_le_uniform hα n w)
  have hpos : 0 < condSibsonMutualInfoENN α n twoPointBinaryFamily uniformBoolPMF.toMeasure := by
    rw [henn_eq uniformBoolPMF.toMeasure inferInstance]
    exact ENNReal.ofReal_pos.2 (condSibsonMutualInfo_twoPointBinaryFamily_pos hα n)
  have hbatch : ∀ θ x, iidBatchPMF n (twoPointBinaryFamily θ) x ≠ 0 →
      0 < priorBatchProb n twoPointBinaryFamily uniformBoolPMF.toMeasure x := fun _ x _ ↦
    priorBatchProb_pos hm twoPointBinaryFamily_pos uniformBoolPMF.toMeasure x
  have hrc := alpha_regret_capacity hα hm uniformBoolPMF.toMeasure hmax hbatch
  exact ⟨twoPointBinaryFamily, hm, uniformBoolPMF.toMeasure, inferInstance,
    hpos, hmax, hbatch, hrc.1, hrc.2.2⟩

/-- **Boundary-zero non-vacuity witness for Theorem 4 (`alpha_regret_capacity`)**:
On $\Theta = \mathrm{Bool}$, $X = \mathrm{Bool}$, and $n = 0$, the point-mass family
$p_\theta = \delta_\theta$ (`PMF.pure`) has boundary zeros yet satisfies all hypotheses of
Theorem 4 under the uniform prior $w^*$ with $I_\alpha^{w^*}(\theta, Y \mid X^0) = \log 2 > 0$
for every $\alpha > 1$. -/
theorem exists_alpha_regret_capacity_boundary_witness {α : ℝ} (hα : 1 < α) :
    ∃ (p : Bool → PMF Bool) (_ : ∀ y : Bool, Measurable fun θ ↦ (p θ y).toReal)
      (wStar : Measure Bool) (_ : IsProbabilityMeasure wStar),
      (∃ θ y, p θ y = 0) ∧
      0 < condSibsonMutualInfoENN α 0 p wStar ∧
      (∀ w : Measure Bool, IsProbabilityMeasure w →
        condSibsonMutualInfoENN α 0 p w ≤ condSibsonMutualInfoENN α 0 p wStar) ∧
      (∀ θ x, iidBatchPMF 0 (p θ) x ≠ 0 → 0 < priorBatchProb 0 p wStar x) ∧
      minimaxBatchAlphaRegret 0 α p = condSibsonMutualInfoENN α 0 p wStar := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  let p : Bool → PMF Bool := PMF.pure
  let wStar : Measure Bool := uniformBoolPMF.toMeasure
  have hm : ∀ y : Bool, Measurable fun θ : Bool ↦ (p θ y).toReal := fun _ ↦ Measurable.of_discrete
  have hbatch : ∀ (x : Fin 0 → Bool), priorBatchProb 0 p wStar x = 1 := fun x ↦ by
    rw [priorBatchProb_def, integral_uniformBoolPMF_toMeasure]; simp; norm_num
  have hA : ∀ (x : Fin 0 → Bool) (y : Bool), priorAlphaJointWeight α 0 p wStar x y = 2⁻¹ := by
    intro x y
    rw [priorAlphaJointWeight_def, integral_uniformBoolPMF_toMeasure]
    cases y <;> simp [p, Real.zero_rpow hα0.ne']
  have hS : ∀ (x : Fin 0 → Bool), condSibsonPartition α 0 p wStar x = 2 * (2⁻¹ : ℝ) ^ α⁻¹ :=
    fun x ↦ by rw [condSibsonPartition_def, Fintype.sum_bool, hA x true, hA x false]; ring
  have hS_pow : ∀ (x : Fin 0 → Bool),
      (condSibsonPartition α 0 p wStar x) ^ α = (2 : ℝ) ^ (α - 1) := fun x ↦ by
    rw [hS x, Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hα0.ne', Real.rpow_one,
      Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, div_eq_mul_inv]
  have hI_star : condSibsonMutualInfoENN α 0 p wStar = ENNReal.ofReal (Real.log 2) := by
    rw [condSibsonMutualInfoENN_eq_closedForm hα hm wStar, Fintype.sum_unique, hS_pow,
      Real.log_rpow (by norm_num : (0 : ℝ) < 2), inv_mul_cancel_left₀ (sub_ne_zero.2 hα.ne')]
  have hpred : ∀ (x : Fin 0 → Bool) (y : Bool),
      (condAlphaNMLPredictor α 0 p wStar x y).toReal = 2⁻¹ := fun x y ↦ by
    have hSpos : 0 < condSibsonPartition α 0 p wStar x := by rw [hS x]; positivity
    rw [condAlphaNMLPredictor_toReal_of_pos α 0 p wStar x y hSpos, hA x y, hS x]
    have hne : (2⁻¹ : ℝ) ^ α⁻¹ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp [hne]
  have hregENN : ∀ θ : Bool,
      batchAlphaRegretENN α p (condAlphaNMLPredictor α 0 p wStar) θ =
        ENNReal.ofReal (Real.log 2) := fun θ ↦ by
    rw [batchAlphaRegretENN_eq_ofReal_of_support hα p _ θ
      (fun x y _ _ h0 ↦ by have := hpred x y; simp [h0] at this),
      batchAlphaRegret_def, batchAlphaMoment_def, Fintype.sum_unique]
    simp only [iidBatchPMF_toReal, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      pmfRenyiSum_def, Fintype.sum_bool, hpred]
    cases θ <;> simp [p, Real.zero_rpow (sub_pos.2 hα).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 2), inv_mul_cancel_left₀ (sub_ne_zero.2 hα.ne')]
  have hmax : ∀ w : Measure Bool, IsProbabilityMeasure w →
      condSibsonMutualInfoENN α 0 p w ≤ condSibsonMutualInfoENN α 0 p wStar := fun w _ ↦
    (condSibsonMutualInfoENN_le_maxBatchAlphaRegretENN hα p w _).trans
      (by rw [maxBatchAlphaRegretENN_def, hI_star]; exact iSup_le fun θ ↦ (hregENN θ).le)
  have hbatch_pos : ∀ θ (x : Fin 0 → Bool), iidBatchPMF 0 (p θ) x ≠ 0 →
      0 < priorBatchProb 0 p wStar x := fun _ x _ ↦ by rw [hbatch x]; norm_num
  exact ⟨p, hm, wStar, inferInstance, ⟨true, false, by simp [p]⟩,
    by rw [hI_star]; exact ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two),
    hmax, hbatch_pos, (alpha_regret_capacity hα hm wStar hmax hbatch_pos).2.2⟩

end NonVacuityWitness

end Papers.arxiv_2508_10282
