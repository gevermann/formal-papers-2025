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

/-!
# Boundary Counterexamples: Necessity of `hbatch_pos` in Theorems 1 and 4

This module formalizes positive-capacity counterexamples demonstrating that without the
Bayes-posterior support hypothesis `hbatch_pos` (`∀ θ x, iidBatchPMF n (p θ) x ≠ 0 →
0 < priorBatchProb n p wStar x`), the conditional mixture predictor formula (Theorem 1,
Eqs. (10)–(11), `ITW25_final.tex:115-122`) and the conditional $\alpha$-NML predictor formula
(Theorem 4, Eqs. (56)–(57), `ITW25_final.tex:305-312`) have zero denominator $0/0$ for every
capacity-achieving prior $w^*$ and fail to achieve minimax capacity.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2508_10282

/-! ### Shared three-class parametric family and measure decomposition helpers -/

section SharedFamily

private def threeClassWeight (θ y : Fin 3) : ℝ≥0∞ :=
  match θ, y with
  | 0, 0 => ENNReal.ofReal (3 / 4 : ℝ)
  | 0, 1 => ENNReal.ofReal (1 / 4 : ℝ)
  | 1, 0 => ENNReal.ofReal (1 / 4 : ℝ)
  | 1, 1 => ENNReal.ofReal (3 / 4 : ℝ)
  | 2, 2 => 1
  | _, _ => 0

private theorem sum_threeClassWeight (θ : Fin 3) : ∑ y : Fin 3, threeClassWeight θ y = 1 := by
  have h1 : ENNReal.ofReal (3 / 4 : ℝ) + (4⁻¹ : ℝ≥0∞) = 1 := by
    rw [show (4⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) by
      simp [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)],
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  fin_cases θ <;> simp [threeClassWeight, Fin.sum_univ_three] <;>
    simpa [add_comm] using h1

private def threeClassFamily (θ : Fin 3) : PMF (Fin 3) :=
  ⟨threeClassWeight θ, sum_threeClassWeight θ ▸ hasSum_fintype _⟩

private theorem threeClassFamily_apply (θ y : Fin 3) :
    threeClassFamily θ y = threeClassWeight θ y := rfl

private theorem threeClassFamily_toReal (θ y : Fin 3) :
    (threeClassFamily θ y).toReal =
      match θ, y with
      | 0, 0 => 3 / 4
      | 0, 1 => 1 / 4
      | 1, 0 => 1 / 4
      | 1, 1 => 3 / 4
      | 2, 2 => 1
      | _, _ => 0 := by
  fin_cases θ <;> fin_cases y <;> simp [threeClassFamily_apply, threeClassWeight] <;> norm_num

private def threeClassPrior : Measure (Fin 3) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : Fin 3) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : Fin 3)

private theorem isProbabilityMeasure_threeClassPrior : IsProbabilityMeasure threeClassPrior :=
  ⟨by simp [threeClassPrior, ENNReal.inv_two_add_inv_two]⟩

private theorem integral_fin3 (w : Measure (Fin 3)) [IsFiniteMeasure w] (g : Fin 3 → ℝ) :
    (∫ θ, g θ ∂w) = (w {0}).toReal * g 0 + (w {1}).toReal * g 1 + (w {2}).toReal * g 2 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
  simp [Measure.real, smul_eq_mul, add_assoc]

private theorem sum_measure_fin3 (w : Measure (Fin 3)) [IsProbabilityMeasure w] :
    (w {0}).toReal + (w {1}).toReal + (w {2}).toReal = 1 := by
  have h := integral_fin3 w (fun _ ↦ 1)
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h; exact h.symm

private theorem priorBatchProb_threeClass_two (w : Measure (Fin 3)) [IsFiniteMeasure w] :
    priorBatchProb 1 threeClassFamily w (fun _ ↦ 2) = (w {2}).toReal := by
  rw [priorBatchProb_def, integral_fin3]; simp [threeClassFamily_toReal]

private theorem threeClassPrior_singleton (θ : Fin 3) :
    (threeClassPrior {θ}).toReal = match θ with | 0 => 2⁻¹ | 1 => 2⁻¹ | 2 => 0 := by
  fin_cases θ <;> simp [threeClassPrior]

private theorem sum_fin1_fin3 (f : (Fin 1 → Fin 3) → ℝ) :
    ∑ x : Fin 1 → Fin 3, f x = f (fun _ ↦ 0) + f (fun _ ↦ 1) + f (fun _ ↦ 2) := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 3)).symm, Fin.sum_univ_three]; rfl

private theorem sum_fin1_bool (f : (Fin 1 → Bool) → ℝ) :
    ∑ x : Fin 1 → Bool, f x = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm, Fintype.sum_bool, add_comm]; rfl

private theorem iidBatchPMF_threeClass_two_toReal (x₀ : Fin 3) :
    (iidBatchPMF 1 (threeClassFamily 2) (fun _ ↦ x₀)).toReal = if x₀ = 2 then 1 else 0 := by
  fin_cases x₀ <;> simp [threeClassFamily_toReal]

end SharedFamily

/-! ### Theorem 1 Counterexample (`condMixturePredictor`) -/

section Theorem1Counterexample

private def θOfBool (b : Bool) : Fin 3 := if b then 1 else 0

private def yOfBool (b : Bool) : Fin 3 := if b then 0 else 1

private theorem threeClassFamily_ofBool (b₁ b₂ : Bool) :
    (threeClassFamily (θOfBool b₁) (yOfBool b₂)).toReal = (twoPointBinaryFamily b₁ b₂).toReal := by
  cases b₁ <;> cases b₂ <;>
    simp [θOfBool, yOfBool, threeClassFamily_toReal, twoPointBinaryFamily_def,
      bernoulliBoolPMF_toReal] <;> norm_num

private def rescaledBoolPrior (w : Measure (Fin 3)) (s : ℝ) : Measure Bool :=
  ENNReal.ofReal ((w {0}).toReal / s) • Measure.dirac false +
    ENNReal.ofReal ((w {1}).toReal / s) • Measure.dirac true

private theorem isProbabilityMeasure_rescaledBoolPrior (w : Measure (Fin 3))
    (hs : 0 < (w {0}).toReal + (w {1}).toReal) :
    IsProbabilityMeasure (rescaledBoolPrior w ((w {0}).toReal + (w {1}).toReal)) := by
  set s := (w {0}).toReal + (w {1}).toReal
  have h1 : (w {0}).toReal / s + (w {1}).toReal / s = 1 := by
    dsimp [s]; rw [← add_div, div_self hs.ne']
  constructor
  simp only [rescaledBoolPrior, _root_.add_apply, _root_.smul_apply, measure_univ, smul_eq_mul,
    mul_one, ← ENNReal.ofReal_add (div_nonneg ENNReal.toReal_nonneg hs.le)
      (div_nonneg ENNReal.toReal_nonneg hs.le), h1, ENNReal.ofReal_one]

private theorem integral_rescaledBoolPrior (w : Measure (Fin 3))
    (hs : 0 < (w {0}).toReal + (w {1}).toReal) (g : Bool → ℝ) :
    (∫ b, g b ∂rescaledBoolPrior w ((w {0}).toReal + (w {1}).toReal)) =
      ((w {0}).toReal / ((w {0}).toReal + (w {1}).toReal)) * g false +
        ((w {1}).toReal / ((w {0}).toReal + (w {1}).toReal)) * g true := by
  have hg : Measurable g := Measurable.of_discrete
  have hdf : Integrable g (Measure.dirac false) :=
    integrable_dirac' hg.stronglyMeasurable (by simp)
  have hdt : Integrable g (Measure.dirac true) :=
    integrable_dirac' hg.stronglyMeasurable (by simp)
  rw [rescaledBoolPrior, integral_add_measure (hdf.smul_measure ENNReal.ofReal_ne_top)
      (hdt.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac' g false hg.stronglyMeasurable,
    integral_dirac' g true hg.stronglyMeasurable,
    ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hs.le),
    ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hs.le), smul_eq_mul, smul_eq_mul]

private theorem condMutualInfo_threeClass_two_term (w : Measure (Fin 3)) [IsFiniteMeasure w] :
    ∑ y : Fin 3,
      ((∫ θ, (iidBatchPMF 1 (threeClassFamily θ) (fun _ ↦ 2)).toReal *
          ((threeClassFamily θ y).toReal * Real.log (threeClassFamily θ y).toReal) ∂w) -
        priorJointProb 1 threeClassFamily w (fun _ ↦ 2) y *
          Real.log (priorJointProb 1 threeClassFamily w (fun _ ↦ 2) y /
            priorBatchProb 1 threeClassFamily w (fun _ ↦ 2))) = 0 := by
  have hlog : ∀ y : Fin 3,
      (∫ θ, (iidBatchPMF 1 (threeClassFamily θ) (fun _ ↦ 2)).toReal *
          ((threeClassFamily θ y).toReal * Real.log (threeClassFamily θ y).toReal) ∂w) = 0 := by
    intro y; rw [integral_fin3]; fin_cases y <;> simp [threeClassFamily_toReal]
  have hjp : ∀ y : Fin 3, priorJointProb 1 threeClassFamily w (fun _ ↦ 2) y =
      if y = 2 then (w {2}).toReal else 0 := by
    intro y; rw [priorJointProb_def, integral_fin3]; fin_cases y <;> simp [threeClassFamily_toReal]
  simp_rw [hlog, hjp, priorBatchProb_threeClass_two, Fin.sum_univ_three]
  by_cases hw2 : (w {2}).toReal = 0 <;> simp [hw2]

private theorem condMutualInfo_threeClass_eq_zero_of_sum_zero (w : Measure (Fin 3))
    [IsFiniteMeasure w] (hs : (w {0}).toReal + (w {1}).toReal = 0) :
    condMutualInfo 1 threeClassFamily w = 0 := by
  have hw0_nn : 0 ≤ (w {0}).toReal := ENNReal.toReal_nonneg
  have hw1_nn : 0 ≤ (w {1}).toReal := ENNReal.toReal_nonneg
  have hw0 : (w {0}).toReal = 0 := by linarith
  have hw1 : (w {1}).toReal = 0 := by linarith
  have hm : ∀ y : Fin 3, Measurable fun θ ↦ (threeClassFamily θ y).toReal :=
    fun _ ↦ Measurable.of_discrete
  rw [condMutualInfo_eq_sum hm w, sum_fin1_fin3, condMutualInfo_threeClass_two_term]
  have hzero : ∀ b : Fin 3, b = 0 ∨ b = 1 →
      ∑ y : Fin 3,
        ((∫ θ, (iidBatchPMF 1 (threeClassFamily θ) (fun _ ↦ b)).toReal *
            ((threeClassFamily θ y).toReal * Real.log (threeClassFamily θ y).toReal) ∂w) -
          priorJointProb 1 threeClassFamily w (fun _ ↦ b) y *
            Real.log (priorJointProb 1 threeClassFamily w (fun _ ↦ b) y /
              priorBatchProb 1 threeClassFamily w (fun _ ↦ b))) = 0 := fun b hb ↦
    Finset.sum_eq_zero fun y _ ↦ by
      have h1 : (∫ θ, (iidBatchPMF 1 (threeClassFamily θ) (fun _ ↦ b)).toReal *
          ((threeClassFamily θ y).toReal * Real.log (threeClassFamily θ y).toReal) ∂w) = 0 := by
        rw [integral_fin3, hw0, hw1]; rcases hb with rfl | rfl <;> simp [threeClassFamily_toReal]
      have h2 : priorJointProb 1 threeClassFamily w (fun _ ↦ b) y = 0 := by
        rw [priorJointProb_def, integral_fin3, hw0, hw1]
        rcases hb with rfl | rfl <;> simp [threeClassFamily_toReal]
      rw [h1, h2, zero_mul, sub_zero]
  rw [hzero 0 (Or.inl rfl), hzero 1 (Or.inr rfl), add_zero, add_zero]

private theorem integral_fin3_eq_mul_rescaledBoolPrior (w : Measure (Fin 3))
    [IsFiniteMeasure w] (hs : 0 < (w {0}).toReal + (w {1}).toReal)
    (b₁ : Bool) (g₃ : Fin 3 → ℝ) (g₂ : Bool → ℝ)
    (hg0 : g₃ 0 = g₂ false) (hg1 : g₃ 1 = g₂ true) :
    (∫ θ, (iidBatchPMF 1 (threeClassFamily θ) (fun _ ↦ yOfBool b₁)).toReal * g₃ θ ∂w) =
      ((w {0}).toReal + (w {1}).toReal) *
        ∫ b, (iidBatchPMF 1 (twoPointBinaryFamily b) (fun _ ↦ b₁)).toReal * g₂ b
          ∂rescaledBoolPrior w ((w {0}).toReal + (w {1}).toReal) := by
  set s := (w {0}).toReal + (w {1}).toReal
  rw [integral_fin3, integral_rescaledBoolPrior w hs]
  have h2f : (threeClassFamily 2 (yOfBool b₁)).toReal = 0 := by
    cases b₁ <;> simp [yOfBool, threeClassFamily_toReal]
  have h0f := threeClassFamily_ofBool false b₁
  have h1f := threeClassFamily_ofBool true b₁
  simp only [θOfBool, ↓reduceIte, Bool.false_eq_true] at h0f h1f
  simp only [iidBatchPMF_toReal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    pow_one, h2f, zero_mul, h0f, h1f, hg0, hg1]
  change _ = s * (((w {0}).toReal / s) * _ + ((w {1}).toReal / s) * _)
  field_simp [hs.ne']
  ring

private theorem condMutualInfo_threeClass_eq_mul (w : Measure (Fin 3))
    [IsProbabilityMeasure w] (hs : 0 < (w {0}).toReal + (w {1}).toReal) :
    condMutualInfo 1 threeClassFamily w =
      ((w {0}).toReal + (w {1}).toReal) *
        condMutualInfo 1 twoPointBinaryFamily
          (rescaledBoolPrior w ((w {0}).toReal + (w {1}).toReal)) := by
  set s := (w {0}).toReal + (w {1}).toReal
  set wSub := rescaledBoolPrior w s
  have _ := isProbabilityMeasure_rescaledBoolPrior w hs
  have hm3 : ∀ y : Fin 3, Measurable fun θ ↦ (threeClassFamily θ y).toReal :=
    fun _ ↦ Measurable.of_discrete
  have hm2 : ∀ y : Bool, Measurable fun θ ↦ (twoPointBinaryFamily θ y).toReal :=
    fun _ ↦ Measurable.of_discrete
  rw [condMutualInfo_eq_sum hm3 w, condMutualInfo_eq_sum hm2 wSub,
    sum_fin1_fin3, condMutualInfo_threeClass_two_term, add_zero, sum_fin1_bool, mul_add]
  have hterm : ∀ b₁ b₂ : Bool,
      ((∫ θ, (iidBatchPMF 1 (threeClassFamily θ) (fun _ ↦ yOfBool b₁)).toReal *
          ((threeClassFamily θ (yOfBool b₂)).toReal *
            Real.log (threeClassFamily θ (yOfBool b₂)).toReal) ∂w) -
        priorJointProb 1 threeClassFamily w (fun _ ↦ yOfBool b₁) (yOfBool b₂) *
          Real.log (priorJointProb 1 threeClassFamily w (fun _ ↦ yOfBool b₁) (yOfBool b₂) /
            priorBatchProb 1 threeClassFamily w (fun _ ↦ yOfBool b₁))) =
      s * ((∫ b, (iidBatchPMF 1 (twoPointBinaryFamily b) (fun _ ↦ b₁)).toReal *
          ((twoPointBinaryFamily b b₂).toReal *
            Real.log (twoPointBinaryFamily b b₂).toReal) ∂wSub) -
        priorJointProb 1 twoPointBinaryFamily wSub (fun _ ↦ b₁) b₂ *
          Real.log (priorJointProb 1 twoPointBinaryFamily wSub (fun _ ↦ b₁) b₂ /
            priorBatchProb 1 twoPointBinaryFamily wSub (fun _ ↦ b₁))) := by
    intro b₁ b₂
    have h0g := threeClassFamily_ofBool false b₂
    have h1g := threeClassFamily_ofBool true b₂
    simp only [θOfBool, ↓reduceIte, Bool.false_eq_true] at h0g h1g
    have hH := integral_fin3_eq_mul_rescaledBoolPrior w hs b₁
      (fun θ ↦ (threeClassFamily θ (yOfBool b₂)).toReal *
        Real.log (threeClassFamily θ (yOfBool b₂)).toReal)
      (fun b ↦ (twoPointBinaryFamily b b₂).toReal *
        Real.log (twoPointBinaryFamily b b₂).toReal)
      (by rw [h0g]) (by rw [h1g])
    have hA : priorJointProb 1 threeClassFamily w (fun _ ↦ yOfBool b₁) (yOfBool b₂) =
        s * priorJointProb 1 twoPointBinaryFamily wSub (fun _ ↦ b₁) b₂ := by
      rw [priorJointProb_def, priorJointProb_def]
      exact integral_fin3_eq_mul_rescaledBoolPrior w hs b₁ _ _ h0g h1g
    have hB : priorBatchProb 1 threeClassFamily w (fun _ ↦ yOfBool b₁) =
        s * priorBatchProb 1 twoPointBinaryFamily wSub (fun _ ↦ b₁) := by
      rw [priorBatchProb_def, priorBatchProb_def]
      simpa only [mul_one] using
        integral_fin3_eq_mul_rescaledBoolPrior w hs b₁ (fun _ ↦ 1) (fun _ ↦ 1) rfl rfl
    rw [hH, hA, hB, mul_div_mul_left _ _ hs.ne']
    ring
  have hy2 : ∀ b₁ : Bool,
      ((∫ θ, (iidBatchPMF 1 (threeClassFamily θ) (fun _ ↦ yOfBool b₁)).toReal *
          ((threeClassFamily θ 2).toReal * Real.log (threeClassFamily θ 2).toReal) ∂w) -
        priorJointProb 1 threeClassFamily w (fun _ ↦ yOfBool b₁) 2 *
          Real.log (priorJointProb 1 threeClassFamily w (fun _ ↦ yOfBool b₁) 2 /
            priorBatchProb 1 threeClassFamily w (fun _ ↦ yOfBool b₁))) = 0 := by
    intro b₁
    have h2f : (threeClassFamily 2 (yOfBool b₁)).toReal = 0 := by
      cases b₁ <;> simp [yOfBool, threeClassFamily_toReal]
    have h1 : (∫ θ, (iidBatchPMF 1 (threeClassFamily θ) (fun _ ↦ yOfBool b₁)).toReal *
        ((threeClassFamily θ 2).toReal * Real.log (threeClassFamily θ 2).toReal) ∂w) = 0 := by
      rw [integral_fin3]; simp [threeClassFamily_toReal, h2f]
    have h2 : priorJointProb 1 threeClassFamily w (fun _ ↦ yOfBool b₁) 2 = 0 := by
      rw [priorJointProb_def, integral_fin3]; simp [threeClassFamily_toReal, h2f]
    rw [h1, h2, zero_mul, sub_zero]
  have hsum3 : ∀ b₁ : Bool,
      (∑ y : Fin 3,
        ((∫ θ, (iidBatchPMF 1 (threeClassFamily θ) (fun _ ↦ yOfBool b₁)).toReal *
            ((threeClassFamily θ y).toReal * Real.log (threeClassFamily θ y).toReal) ∂w) -
          priorJointProb 1 threeClassFamily w (fun _ ↦ yOfBool b₁) y *
            Real.log (priorJointProb 1 threeClassFamily w (fun _ ↦ yOfBool b₁) y /
              priorBatchProb 1 threeClassFamily w (fun _ ↦ yOfBool b₁)))) =
      s * ∑ y : Bool,
        ((∫ b, (iidBatchPMF 1 (twoPointBinaryFamily b) (fun _ ↦ b₁)).toReal *
            ((twoPointBinaryFamily b y).toReal *
              Real.log (twoPointBinaryFamily b y).toReal) ∂wSub) -
          priorJointProb 1 twoPointBinaryFamily wSub (fun _ ↦ b₁) y *
            Real.log (priorJointProb 1 twoPointBinaryFamily wSub (fun _ ↦ b₁) y /
              priorBatchProb 1 twoPointBinaryFamily wSub (fun _ ↦ b₁))) := by
    intro b₁
    rw [Fin.sum_univ_three, Fintype.sum_bool, mul_add]
    have hy01 : (0 : Fin 3) = yOfBool true ∧ (1 : Fin 3) = yOfBool false := ⟨rfl, rfl⟩
    rw [hy01.1, hy01.2, hy2 b₁, add_zero, hterm b₁ true, hterm b₁ false, add_comm]
  have h01 : (fun _ : Fin 1 ↦ (0 : Fin 3)) = (fun _ ↦ yOfBool true) ∧
      (fun _ : Fin 1 ↦ (1 : Fin 3)) = (fun _ ↦ yOfBool false) := ⟨rfl, rfl⟩
  rw [h01.1, h01.2, hsum3 true, hsum3 false]
  ring

private theorem condMutualInfo_threeClassPrior_eq :
    condMutualInfo 1 threeClassFamily threeClassPrior =
      condMutualInfo 1 twoPointBinaryFamily uniformBoolPMF.toMeasure := by
  have _ := isProbabilityMeasure_threeClassPrior
  have hs : (threeClassPrior {0}).toReal + (threeClassPrior {1}).toReal = 1 := by
    simp [threeClassPrior_singleton]; norm_num
  have hmul := condMutualInfo_threeClass_eq_mul threeClassPrior (by linarith)
  rw [hs, one_mul] at hmul
  have hw_eq : rescaledBoolPrior threeClassPrior 1 = uniformBoolPMF.toMeasure := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    cases b <;>
      simp [rescaledBoolPrior, threeClassPrior_singleton, uniformBoolPMF_apply]
  simpa [hs, hw_eq] using hmul

private theorem condMutualInfo_twoPointBinaryFamily_le_log_two :
    condMutualInfo 1 twoPointBinaryFamily uniformBoolPMF.toMeasure ≤ Real.log 2 := by
  have hm : ∀ y : Bool, Measurable fun θ ↦ (twoPointBinaryFamily θ y).toReal :=
    fun _ ↦ Measurable.of_discrete
  have hp_unif : ∀ (_ : Fin 1 → Bool) (y : Bool), 0 < (uniformBoolPMF y).toReal := by
    intro _ y; rw [uniformBoolPMF_toReal]; norm_num
  have hle := condMutualInfo_le_integral_batchRegret hm uniformBoolPMF.toMeasure
    (priorJointProb_pos hm twoPointBinaryFamily_pos uniformBoolPMF.toMeasure)
    (fun _ ↦ uniformBoolPMF) hp_unif
  refine hle.trans ?_
  have hreg : ∀ θ : Bool,
      batchRegret twoPointBinaryFamily (fun _ ↦ uniformBoolPMF) θ ≤ Real.log 2 := fun θ ↦ by
    rw [batchRegret_eq_sum_pmfKLDiv]
    have hkl : pmfKLDiv (twoPointBinaryFamily θ) uniformBoolPMF ≤ Real.log 2 := by
      rw [pmfKLDiv_def]
      calc ∑ y : Bool, (twoPointBinaryFamily θ y).toReal *
              Real.log ((twoPointBinaryFamily θ y).toReal / (uniformBoolPMF y).toReal)
          ≤ ∑ y : Bool, (twoPointBinaryFamily θ y).toReal * Real.log 2 := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            have hq_pos : 0 < (twoPointBinaryFamily θ y).toReal := twoPointBinaryFamily_pos θ y
            have hq1 : (twoPointBinaryFamily θ y).toReal ≤ 1 :=
              ENNReal.toReal_mono ENNReal.one_ne_top ((twoPointBinaryFamily θ).coe_le_one y)
            rw [uniformBoolPMF_toReal, div_inv_eq_mul,
              Real.log_mul hq_pos.ne' (by norm_num), mul_add]
            linarith [mul_nonpos_of_nonneg_of_nonpos hq_pos.le (Real.log_nonpos hq_pos.le hq1)]
        _ = Real.log 2 := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    calc ∑ x : Fin 1 → Bool, (iidBatchPMF 1 (twoPointBinaryFamily θ) x).toReal *
            pmfKLDiv (twoPointBinaryFamily θ) uniformBoolPMF
        ≤ ∑ x : Fin 1 → Bool, (iidBatchPMF 1 (twoPointBinaryFamily θ) x).toReal * Real.log 2 :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left hkl ENNReal.toReal_nonneg
      _ = Real.log 2 := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  calc (∫ θ, batchRegret twoPointBinaryFamily (fun _ ↦ uniformBoolPMF) θ ∂uniformBoolPMF.toMeasure)
      ≤ ∫ _ : Bool, Real.log 2 ∂uniformBoolPMF.toMeasure :=
        integral_mono Integrable.of_finite (integrable_const _) hreg
    _ = Real.log 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Positive-capacity counterexample showing `hbatch_pos` is necessary for Theorem 1
(`cond_regret_capacity`)**: on the 3-class family `threeClassFamily` with strictly positive
capacity $I_{w^*}(\theta; Y \mid X^1) > 0$, every capacity-achieving prior $w'$ puts zero mass on
$\theta = 2$ and hence assigns $p_{w'}(2) = 0$ on the observable batch $x^1 = (2)$. Thus
Eqs. (10)–(11) yield $0/0$, and the conditional mixture fallback fails to achieve capacity:
$I_{w^*}(\theta; Y \mid X^1) \le \log 2 < \log 3 = R(\hat{p}_{w^*}, 2)$. -/
theorem thm1_condMixture_fails_without_hbatch_pos :
    ∃ (p : Fin 3 → PMF (Fin 3)) (wStar : Measure (Fin 3)),
      IsProbabilityMeasure wStar ∧
      (∀ w : Measure (Fin 3), IsProbabilityMeasure w →
        condMutualInfoENN 1 p w ≤ condMutualInfoENN 1 p wStar) ∧
      0 < condMutualInfoENN 1 p wStar ∧
      (∀ w' : Measure (Fin 3), IsProbabilityMeasure w' →
        (∀ w : Measure (Fin 3), IsProbabilityMeasure w →
          condMutualInfoENN 1 p w ≤ condMutualInfoENN 1 p w') →
        priorBatchProb 1 p w' (fun _ ↦ 2) = 0) ∧
      iidBatchPMF 1 (p 2) (fun _ ↦ 2) ≠ 0 ∧
      condMutualInfoENN 1 p wStar < maxBatchRegretENN p (condMixturePredictor 1 p wStar) := by
  have _ := isProbabilityMeasure_threeClassPrior
  have hm : ∀ y : Fin 3, Measurable fun θ ↦ (threeClassFamily θ y).toReal :=
    fun _ ↦ Measurable.of_discrete
  set C₁ := condMutualInfo 1 twoPointBinaryFamily uniformBoolPMF.toMeasure
  have hC₁_pos : 0 < C₁ := condMutualInfo_twoPointBinaryFamily_pos 1
  have hbound : ∀ (w : Measure (Fin 3)) [IsProbabilityMeasure w],
      condMutualInfo 1 threeClassFamily w ≤ (1 - (w {2}).toReal) * C₁ := fun w _ ↦ by
    have hsum := sum_measure_fin3 w
    set s := (w {0}).toReal + (w {1}).toReal
    have hs_eq : s = 1 - (w {2}).toReal := by linarith
    have hs_nn : 0 ≤ s := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · rw [condMutualInfo_threeClass_eq_zero_of_sum_zero w hs0.symm, ← hs_eq, ← hs0, zero_mul]
    · have _ := isProbabilityMeasure_rescaledBoolPrior w hs_pos
      rw [condMutualInfo_threeClass_eq_mul w hs_pos, ← hs_eq]
      exact mul_le_mul_of_nonneg_left
        (condMutualInfo_twoPointBinaryFamily_le_uniform 1 (rescaledBoolPrior w s)) hs_pos.le
  have hmax : ∀ w : Measure (Fin 3), IsProbabilityMeasure w →
      condMutualInfoENN 1 threeClassFamily w ≤
        condMutualInfoENN 1 threeClassFamily threeClassPrior :=
    fun w _ ↦ by
      rw [condMutualInfoENN_eq_ofReal_condMutualInfo hm w,
        condMutualInfoENN_eq_ofReal_condMutualInfo hm threeClassPrior,
        condMutualInfo_threeClassPrior_eq]
      exact ENNReal.ofReal_le_ofReal <| (hbound w).trans <|
        mul_le_of_le_one_left hC₁_pos.le (sub_le_self 1 ENNReal.toReal_nonneg)
  have hpos : 0 < condMutualInfoENN 1 threeClassFamily threeClassPrior := by
    rw [condMutualInfoENN_eq_ofReal_condMutualInfo hm threeClassPrior,
      condMutualInfo_threeClassPrior_eq]
    exact ENNReal.ofReal_pos.2 hC₁_pos
  have hw'_zero : ∀ w' : Measure (Fin 3), IsProbabilityMeasure w' →
      (∀ w : Measure (Fin 3), IsProbabilityMeasure w →
        condMutualInfoENN 1 threeClassFamily w ≤ condMutualInfoENN 1 threeClassFamily w') →
      priorBatchProb 1 threeClassFamily w' (fun _ ↦ 2) = 0 := fun w' _ hw' ↦ by
    have hle := hw' threeClassPrior isProbabilityMeasure_threeClassPrior
    rw [condMutualInfoENN_eq_ofReal_condMutualInfo hm threeClassPrior,
      condMutualInfoENN_eq_ofReal_condMutualInfo hm w',
      condMutualInfo_threeClassPrior_eq] at hle
    have hreal := (ENNReal.ofReal_le_ofReal_iff (condMutualInfo_nonneg_of_measurable hm w')).1 hle
    have h2 : C₁ ≤ (1 - (w' {2}).toReal) * C₁ := hreal.trans (hbound w')
    have hle0 : (w' {2}).toReal ≤ 0 := by nlinarith
    rw [priorBatchProb_threeClass_two]
    exact le_antisymm hle0 ENNReal.toReal_nonneg
  have hobs : iidBatchPMF 1 (threeClassFamily 2) (fun _ ↦ 2) ≠ 0 := by
    simp [iidBatchPMF_apply, threeClassFamily_apply, threeClassWeight]
  have hmix2 : ∀ y : Fin 3,
      condMixturePredictor 1 threeClassFamily threeClassPrior (fun _ ↦ 2) y = (3 : ℝ≥0∞)⁻¹ := by
    intro y
    have hsum0 : ∑ y' : Fin 3,
        priorJointProb 1 threeClassFamily threeClassPrior (fun _ ↦ 2) y' = 0 := by
      rw [sum_priorJointProb_eq_priorBatchProb hm threeClassPrior,
        priorBatchProb_threeClass_two, threeClassPrior_singleton]
    change (if 0 < ∑ y' : Fin 3,
        priorJointProb 1 threeClassFamily threeClassPrior (fun _ ↦ 2) y' then
      ENNReal.ofReal (priorJointProb 1 threeClassFamily threeClassPrior (fun _ ↦ 2) y /
        ∑ y' : Fin 3, priorJointProb 1 threeClassFamily threeClassPrior (fun _ ↦ 2) y')
      else (Fintype.card (Fin 3) : ℝ≥0∞)⁻¹) = (3 : ℝ≥0∞)⁻¹
    rw [hsum0]
    simp
  have hsupp2 : ∀ x (y : Fin 3), iidBatchPMF 1 (threeClassFamily 2) x ≠ 0 →
      threeClassFamily 2 y ≠ 0 →
      condMixturePredictor 1 threeClassFamily threeClassPrior x y ≠ 0 := by
    intro x y hx _
    have hx2 : x = fun _ ↦ 2 := by
      ext i; fin_cases i
      by_contra hne
      have hfin : ∀ a : Fin 3, a ≠ 2 → threeClassFamily 2 a = 0 := by
        intro a ha; fin_cases a <;> simp_all [threeClassFamily_apply, threeClassWeight]
      have hne' : x 0 ≠ 2 := Fin.ext_iff.not.2 hne
      simp [iidBatchPMF_apply, hfin (x 0) hne'] at hx
    rw [hx2, hmix2 y]
    simp
  have hreg2 : batchRegretENN threeClassFamily
      (condMixturePredictor 1 threeClassFamily threeClassPrior) 2 =
        ENNReal.ofReal (Real.log 3) := by
    rw [batchRegretENN_eq_ofReal_batchRegret threeClassFamily _ 2 hsupp2,
      batchRegret_def, sum_fin1_fin3]
    simp only [iidBatchPMF_threeClass_two_toReal, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      zero_mul, zero_add, one_mul, Fin.sum_univ_three]
    have hm2 : (condMixturePredictor 1 threeClassFamily threeClassPrior (fun _ ↦ 2) 2).toReal =
        (3 : ℝ)⁻¹ := by
      rw [hmix2 2]; simp
    simp [threeClassFamily_toReal, hm2]
  have hlt : condMutualInfoENN 1 threeClassFamily threeClassPrior <
      maxBatchRegretENN threeClassFamily
        (condMixturePredictor 1 threeClassFamily threeClassPrior) := by
    have hlt_real : C₁ < Real.log 3 :=
      condMutualInfo_twoPointBinaryFamily_le_log_two.trans_lt
        (Real.log_lt_log (by norm_num) (by norm_num))
    calc condMutualInfoENN 1 threeClassFamily threeClassPrior
        = ENNReal.ofReal C₁ := by
          rw [condMutualInfoENN_eq_ofReal_condMutualInfo hm threeClassPrior,
            condMutualInfo_threeClassPrior_eq]
      _ < ENNReal.ofReal (Real.log 3) :=
          (ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (by norm_num))).2 hlt_real
      _ = batchRegretENN threeClassFamily
            (condMixturePredictor 1 threeClassFamily threeClassPrior) 2 := hreg2.symm
      _ ≤ maxBatchRegretENN threeClassFamily
            (condMixturePredictor 1 threeClassFamily threeClassPrior) := by
          rw [maxBatchRegretENN_def]; exact le_iSup _ (2 : Fin 3)
  exact ⟨threeClassFamily, threeClassPrior, isProbabilityMeasure_threeClassPrior,
    hmax, hpos, hw'_zero, hobs, hlt⟩

end Theorem1Counterexample

/-! ### Theorem 4 Counterexample (`condAlphaNMLPredictor`) -/

section Theorem4Counterexample

private theorem priorAlphaJointWeight_threeClass (w : Measure (Fin 3)) [IsFiniteMeasure w]
    (x₀ y : Fin 3) :
    priorAlphaJointWeight 2 1 threeClassFamily w (fun _ ↦ x₀) y =
      if x₀ = 0 then
        if y = 0 then (27 * (w {0}).toReal + (w {1}).toReal) / 64
        else if y = 1 then (3 * (w {0}).toReal + 9 * (w {1}).toReal) / 64
        else 0
      else if x₀ = 1 then
        if y = 0 then (9 * (w {0}).toReal + 3 * (w {1}).toReal) / 64
        else if y = 1 then ((w {0}).toReal + 27 * (w {1}).toReal) / 64
        else 0
      else
        if y = 2 then (w {2}).toReal else 0 := by
  rw [priorAlphaJointWeight_def, integral_fin3]
  simp only [iidBatchPMF_toReal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    pow_one, Real.rpow_two]
  fin_cases x₀ <;> fin_cases y <;> simp [threeClassFamily_toReal] <;> ring

private theorem add_sqrt_sq_eq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt (a / 64) + Real.sqrt (b / 64)) ^ 2 = (a + b) / 64 + Real.sqrt (a * b) / 32 := by
  have ha' : 0 ≤ a / 64 := by positivity
  have hb' : 0 ≤ b / 64 := by positivity
  rw [add_sq, Real.sq_sqrt ha', Real.sq_sqrt hb', mul_assoc, ← Real.sqrt_mul ha',
    show (a / 64) * (b / 64) = (a * b) / (64 : ℝ) ^ 2 by ring,
    Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
  ring

private theorem condSibsonPartition_threeClass_zero_sq (w : Measure (Fin 3))
    [IsFiniteMeasure w] :
    (condSibsonPartition 2 1 threeClassFamily w (fun _ ↦ 0)) ^ (2 : ℝ) =
      (30 * (w {0}).toReal + 10 * (w {1}).toReal) / 64 +
        Real.sqrt ((27 * (w {0}).toReal + (w {1}).toReal) *
          (3 * (w {0}).toReal + 9 * (w {1}).toReal)) / 32 := by
  rw [Real.rpow_two, condSibsonPartition_def, Fin.sum_univ_three,
    priorAlphaJointWeight_threeClass, priorAlphaJointWeight_threeClass,
    priorAlphaJointWeight_threeClass]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
  have h12 : (2 : ℝ)⁻¹ = (1 : ℝ) / 2 := (one_div 2).symm
  rw [h12, Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0), add_zero,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    add_sqrt_sq_eq _ _ (by positivity) (by positivity)]
  ring

private theorem condSibsonPartition_threeClass_one_sq (w : Measure (Fin 3))
    [IsFiniteMeasure w] :
    (condSibsonPartition 2 1 threeClassFamily w (fun _ ↦ 1)) ^ (2 : ℝ) =
      (10 * (w {0}).toReal + 30 * (w {1}).toReal) / 64 +
        Real.sqrt (((w {0}).toReal + 27 * (w {1}).toReal) *
          (9 * (w {0}).toReal + 3 * (w {1}).toReal)) / 32 := by
  rw [Real.rpow_two, condSibsonPartition_def, Fin.sum_univ_three,
    priorAlphaJointWeight_threeClass, priorAlphaJointWeight_threeClass,
    priorAlphaJointWeight_threeClass]
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Fin.reduceEq]
  have h12 : (2 : ℝ)⁻¹ = (1 : ℝ) / 2 := (one_div 2).symm
  rw [h12, Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0), add_zero,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    add_sqrt_sq_eq _ _ (by positivity) (by positivity),
    mul_comm (9 * (w {0}).toReal + 3 * (w {1}).toReal)]
  ring

private theorem condSibsonPartition_threeClass_two_sq (w : Measure (Fin 3))
    [IsFiniteMeasure w] :
    (condSibsonPartition 2 1 threeClassFamily w (fun _ ↦ 2)) ^ (2 : ℝ) = (w {2}).toReal := by
  rw [Real.rpow_two, condSibsonPartition_def, Fin.sum_univ_three,
    priorAlphaJointWeight_threeClass, priorAlphaJointWeight_threeClass,
    priorAlphaJointWeight_threeClass]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  have h12 : (2 : ℝ)⁻¹ = (1 : ℝ) / 2 := (one_div 2).symm
  have hw2 : 0 ≤ (w {2}).toReal := ENNReal.toReal_nonneg
  rw [h12, Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0), zero_add, zero_add,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt hw2]

private theorem sum_condSibsonPartition_threeClass_le (w : Measure (Fin 3))
    [IsProbabilityMeasure w] :
    (∑ x : Fin 1 → Fin 3, (condSibsonPartition 2 1 threeClassFamily w x) ^ (2 : ℝ)) ≤
      (5 + Real.sqrt 21) / 8 - (w {2}).toReal * ((Real.sqrt 21 - 3) / 8) := by
  have hw0 : 0 ≤ (w {0}).toReal := ENNReal.toReal_nonneg
  have hw1 : 0 ≤ (w {1}).toReal := ENNReal.toReal_nonneg
  have hsum := sum_measure_fin3 w
  set w₀ := (w {0}).toReal
  set w₁ := (w {1}).toReal
  set s := w₀ + w₁
  have hs_nn : 0 ≤ s := add_nonneg hw0 hw1
  have hs_eq : s = 1 - (w {2}).toReal := by linarith
  set A := (27 * w₀ + w₁) * (3 * w₀ + 9 * w₁)
  set B := (w₀ + 27 * w₁) * (9 * w₀ + 3 * w₁)
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hsq : (Real.sqrt A + Real.sqrt B) ^ 2 ≤ (4 * Real.sqrt 21 * s) ^ 2 := by
    have h1 : (Real.sqrt A + Real.sqrt B) ^ 2 ≤ 2 * (A + B) := by
      have hid : (Real.sqrt A + Real.sqrt B) ^ 2 + (Real.sqrt A - Real.sqrt B) ^ 2 =
          2 * (Real.sqrt A ^ 2 + Real.sqrt B ^ 2) := by ring
      rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn] at hid
      linarith [sq_nonneg (Real.sqrt A - Real.sqrt B)]
    have h2 : 2 * (A + B) = 180 * s ^ 2 + 624 * (w₀ * w₁) := by
      dsimp [A, B, s]; ring
    have h3 : 4 * (w₀ * w₁) ≤ s ^ 2 := by
      dsimp [s]; nlinarith [sq_nonneg (w₀ - w₁)]
    have h4 : (4 * Real.sqrt 21 * s) ^ 2 = 336 * s ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    linarith
  have hsqrt_le : Real.sqrt A + Real.sqrt B ≤ 4 * Real.sqrt 21 * s :=
    le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
  rw [sum_fin1_fin3, condSibsonPartition_threeClass_zero_sq,
    condSibsonPartition_threeClass_one_sq, condSibsonPartition_threeClass_two_sq]
  have hlin : (30 * w₀ + 10 * w₁) / 64 + Real.sqrt A / 32 +
      ((10 * w₀ + 30 * w₁) / 64 + Real.sqrt B / 32) + (w {2}).toReal =
      5 / 8 * s + (Real.sqrt A + Real.sqrt B) / 32 + (w {2}).toReal := by
    dsimp [s]; ring
  have hdiv32 : (Real.sqrt A + Real.sqrt B) / 32 ≤ (Real.sqrt 21 / 8) * s := by linarith
  have hrhs : (5 + Real.sqrt 21) / 8 - (w {2}).toReal * ((Real.sqrt 21 - 3) / 8) =
      5 / 8 * (1 - (w {2}).toReal) + (Real.sqrt 21 / 8) * (1 - (w {2}).toReal) +
        (w {2}).toReal := by ring
  rw [hlin, hrhs, ← hs_eq]
  linarith

private theorem sum_condSibsonPartition_threeClassPrior :
    (∑ x : Fin 1 → Fin 3,
        (condSibsonPartition 2 1 threeClassFamily threeClassPrior x) ^ (2 : ℝ)) =
      (5 + Real.sqrt 21) / 8 := by
  have _ := isProbabilityMeasure_threeClassPrior
  rw [sum_fin1_fin3, condSibsonPartition_threeClass_zero_sq,
    condSibsonPartition_threeClass_one_sq, condSibsonPartition_threeClass_two_sq]
  simp only [threeClassPrior_singleton]
  have h84 : (84 : ℝ) = 4 * 21 := by norm_num
  have hA : (27 * (2⁻¹ : ℝ) + 2⁻¹) * (3 * 2⁻¹ + 9 * 2⁻¹) = 84 := by norm_num
  have hB : ((2⁻¹ : ℝ) + 27 * 2⁻¹) * (9 * 2⁻¹ + 3 * 2⁻¹) = 84 := by norm_num
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hA, hB, h84, Real.sqrt_mul (by norm_num), h4]
  ring

private theorem condSibsonMutualInfo_threeClass_bounds :
    1 < (5 + Real.sqrt 21) / 8 ∧
      (5 + Real.sqrt 21) / 8 < 3 ∧
      0 < (Real.sqrt 21 - 3) / 8 := by
  have h4 : (4 : ℝ) < Real.sqrt 21 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤
      4)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5 : Real.sqrt 21 < 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤
      5)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Positive-capacity counterexample showing `hbatch_pos` is necessary for Theorem 4
(`alpha_regret_capacity`)**: on the 3-class family `threeClassFamily` with $\alpha = 2$,
$n = 1$, and strictly positive capacity $I_2^{w^*}(\theta, Y \mid X^1) = \log((5 + \sqrt{21})/8) >
0$, every capacity-achieving prior $w'$ puts zero mass on $\theta = 2$ and hence assigns
$p_{w'}(2) = 0$ on the observable batch $x^1 = (2)$. Thus Eqs. (56)–(57) yield $0/0$, and the
conditional $\alpha$-NML fallback fails to achieve capacity:
$I_2^{w^*}(\theta, Y \mid X^1) = \log((5 + \sqrt{21})/8) < \log 3 = R_2(\hat{p}_2^*, 2)$. -/
theorem thm4_condAlphaNML_fails_without_hbatch_pos :
    ∃ (p : Fin 3 → PMF (Fin 3)) (wStar : Measure (Fin 3)),
      IsProbabilityMeasure wStar ∧
      (∀ w : Measure (Fin 3), IsProbabilityMeasure w →
        condSibsonMutualInfoENN 2 1 p w ≤ condSibsonMutualInfoENN 2 1 p wStar) ∧
      0 < condSibsonMutualInfoENN 2 1 p wStar ∧
      (∀ w' : Measure (Fin 3), IsProbabilityMeasure w' →
        (∀ w : Measure (Fin 3), IsProbabilityMeasure w →
          condSibsonMutualInfoENN 2 1 p w ≤ condSibsonMutualInfoENN 2 1 p w') →
        priorBatchProb 1 p w' (fun _ ↦ 2) = 0) ∧
      iidBatchPMF 1 (p 2) (fun _ ↦ 2) ≠ 0 ∧
      condSibsonMutualInfoENN 2 1 p wStar <
        maxBatchAlphaRegretENN 2 p (condAlphaNMLPredictor 2 1 p wStar) := by
  have _ := isProbabilityMeasure_threeClassPrior
  have hm : ∀ y : Fin 3, Measurable fun θ ↦ (threeClassFamily θ y).toReal :=
    fun _ ↦ Measurable.of_discrete
  have hα : (1 : ℝ) < 2 := by norm_num
  have hinv1 : ((2 : ℝ) - 1)⁻¹ = 1 := by norm_num
  obtain ⟨hgt1, hlt3, hgap⟩ := condSibsonMutualInfo_threeClass_bounds
  have hI_star : condSibsonMutualInfoENN 2 1 threeClassFamily threeClassPrior =
      ENNReal.ofReal (Real.log ((5 + Real.sqrt 21) / 8)) := by
    rw [condSibsonMutualInfoENN_eq_closedForm hα hm threeClassPrior,
      sum_condSibsonPartition_threeClassPrior, hinv1, one_mul]
  have hmax : ∀ w : Measure (Fin 3), IsProbabilityMeasure w →
      condSibsonMutualInfoENN 2 1 threeClassFamily w ≤
        condSibsonMutualInfoENN 2 1 threeClassFamily threeClassPrior := fun w _ ↦ by
    rw [condSibsonMutualInfoENN_eq_closedForm hα hm w, hI_star, hinv1, one_mul]
    refine ENNReal.ofReal_le_ofReal (Real.log_le_log
      (sum_condSibsonPartition_rpow_pos_of_measurable (n := 1) (by norm_num) hm w) ?_)
    have hle := sum_condSibsonPartition_threeClass_le w
    have hnn : 0 ≤ (w {2}).toReal * ((Real.sqrt 21 - 3) / 8) :=
      mul_nonneg ENNReal.toReal_nonneg hgap.le
    linarith
  have hpos : 0 < condSibsonMutualInfoENN 2 1 threeClassFamily threeClassPrior := by
    rw [hI_star]
    exact ENNReal.ofReal_pos.2 (Real.log_pos hgt1)
  have hw'_zero : ∀ w' : Measure (Fin 3), IsProbabilityMeasure w' →
      (∀ w : Measure (Fin 3), IsProbabilityMeasure w →
        condSibsonMutualInfoENN 2 1 threeClassFamily w ≤
          condSibsonMutualInfoENN 2 1 threeClassFamily w') →
      priorBatchProb 1 threeClassFamily w' (fun _ ↦ 2) = 0 := fun w' _ hw' ↦ by
    have hle := hw' threeClassPrior isProbabilityMeasure_threeClassPrior
    rw [hI_star, condSibsonMutualInfoENN_eq_closedForm hα hm w', hinv1, one_mul] at hle
    have hsum_ge1 : 1 ≤ ∑ x : Fin 1 → Fin 3,
        (condSibsonPartition 2 1 threeClassFamily w' x) ^ (2 : ℝ) :=
      one_le_sum_condSibsonPartition_rpow hα hm w'
    have hreal := (ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg hsum_ge1)).1 hle
    have hS_le : (5 + Real.sqrt 21) / 8 ≤
        ∑ x : Fin 1 → Fin 3, (condSibsonPartition 2 1 threeClassFamily w' x) ^ (2 : ℝ) :=
      (Real.log_le_log_iff (by linarith)
        (sum_condSibsonPartition_rpow_pos_of_measurable (n := 1) (by norm_num) hm w')).1 hreal
    have hupper := sum_condSibsonPartition_threeClass_le w'
    have hprod_le : (w' {2}).toReal * ((Real.sqrt 21 - 3) / 8) ≤ 0 := by linarith
    have hw2_le : (w' {2}).toReal ≤ 0 := nonpos_of_mul_nonpos_left hprod_le hgap
    rw [priorBatchProb_threeClass_two]
    exact le_antisymm hw2_le ENNReal.toReal_nonneg
  have hobs : iidBatchPMF 1 (threeClassFamily 2) (fun _ ↦ 2) ≠ 0 := by
    simp [iidBatchPMF_apply, threeClassFamily_apply, threeClassWeight]
  have hlt : condSibsonMutualInfoENN 2 1 threeClassFamily threeClassPrior <
      maxBatchAlphaRegretENN 2 threeClassFamily
        (condAlphaNMLPredictor 2 1 threeClassFamily threeClassPrior) := by
    let pHat := condAlphaNMLPredictor 2 1 threeClassFamily threeClassPrior
    have hlt_real : Real.log ((5 + Real.sqrt 21) / 8) < Real.log 3 :=
      Real.log_lt_log (by linarith) hlt3
    by_cases hzero : ∃ x y, iidBatchPMF 1 (threeClassFamily 2) x ≠ 0 ∧
        threeClassFamily 2 y ≠ 0 ∧ pHat x y = 0
    · have htop := batchAlphaRegretENN_eq_top_of_exists_zero hα threeClassFamily pHat 2 hzero
      calc condSibsonMutualInfoENN 2 1 threeClassFamily threeClassPrior
          = ENNReal.ofReal (Real.log ((5 + Real.sqrt 21) / 8)) := hI_star
        _ < ⊤ := ENNReal.ofReal_lt_top
        _ = batchAlphaRegretENN 2 threeClassFamily pHat 2 := htop.symm
        _ ≤ maxBatchAlphaRegretENN 2 threeClassFamily pHat := by
            rw [maxBatchAlphaRegretENN_def]; exact le_iSup _ (2 : Fin 3)
    · push Not at hzero
      have hp22_eq : (pHat (fun _ ↦ 2) 2).toReal = 3⁻¹ := by
        have hsq :
            (condSibsonPartition 2 1 threeClassFamily threeClassPrior (fun _ ↦ 2)) ^ (2 : ℝ) =
              0 := by
          rw [condSibsonPartition_threeClass_two_sq, threeClassPrior_singleton]
        rw [Real.rpow_two, sq_eq_zero_iff] at hsq
        rw [show pHat = condAlphaNMLPredictor 2 1 threeClassFamily threeClassPrior from rfl,
          condAlphaNMLPredictor_toReal_of_nonpos 2 1 threeClassFamily threeClassPrior
            (fun _ ↦ 2) 2 hsq.le]
        norm_num
      have hmom_ge : (3 : ℝ) ≤ batchAlphaMoment 2 threeClassFamily pHat 2 := by
        rw [batchAlphaMoment_def, sum_fin1_fin3]
        simp only [iidBatchPMF_threeClass_two_toReal, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          zero_mul, zero_add, one_mul, pmfRenyiSum_def, Fin.sum_univ_three,
          threeClassFamily_toReal, one_div, hp22_eq]
        norm_num
      have hreg_eq : batchAlphaRegretENN 2 threeClassFamily pHat 2 =
          ENNReal.ofReal (batchAlphaRegret 2 threeClassFamily pHat 2) :=
        batchAlphaRegretENN_eq_ofReal_of_support hα threeClassFamily pHat 2 hzero
      have hlog_ge : Real.log 3 ≤ batchAlphaRegret 2 threeClassFamily pHat 2 := by
        rw [batchAlphaRegret_def, hinv1, one_mul]
        exact Real.log_le_log (by norm_num) hmom_ge
      calc condSibsonMutualInfoENN 2 1 threeClassFamily threeClassPrior
          = ENNReal.ofReal (Real.log ((5 + Real.sqrt 21) / 8)) := hI_star
        _ < ENNReal.ofReal (Real.log 3) :=
            (ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (by norm_num))).2 hlt_real
        _ ≤ ENNReal.ofReal (batchAlphaRegret 2 threeClassFamily pHat 2) :=
            ENNReal.ofReal_le_ofReal hlog_ge
        _ = batchAlphaRegretENN 2 threeClassFamily pHat 2 := hreg_eq.symm
        _ ≤ maxBatchAlphaRegretENN 2 threeClassFamily pHat := by
            rw [maxBatchAlphaRegretENN_def]; exact le_iSup _ (2 : Fin 3)
  exact ⟨threeClassFamily, threeClassPrior, isProbabilityMeasure_threeClassPrior,
    hmax, hpos, hw'_zero, hobs, hlt⟩

end Theorem4Counterexample

end Papers.arxiv_2508_10282
