module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Chugg, Tyron Lardy, Aaditya Ramdas,
   Peter Grünwald, "On admissibility in post-hoc hypothesis testing", arXiv:2508.00770,
   https://arxiv.org/abs/2508.00770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.NeymanPearson
public import Papers.arxiv_2508_00770.Properties

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Neyman–Pearson Post-Hoc Decision Rules and Admissibility Notions

Section 3 and Appendix B.1 of Chugg, Lardy, Ramdas, and Grünwald, *On admissibility in post-hoc
hypothesis testing* (`arXiv:2508.00770`).

## Main declarations

- `lrNPTest`, `isRandomizedTest_lrNPTest`, `lrNPTest_excess_power_le`, `lrNPTest_ae_eq_off_tie`,
  `likelihoodRatio_ae_eq_npLikelihoodRatio`, `lrNPTest_ae_eq_npTest`
- `npPostHocTest`, `npPostHocTest_eq_piecewise_of_binary`, `isSimpleTypeIRiskSafe_npPostHocTest`,
  `isGammaAdmissible_const_npPostHocTest`, `isGammaAdmissible_npPostHocTest_of_no_tie`,
  `ae_eq_npPostHocTest_of_isGammaAdmissible`
- `npBinaryPostHocTest`, `npBinaryPostHocTest_apply_eq_piecewise`,
  `isSimpleTypeIRiskSafe_npBinaryPostHocTest`, `isBinaryGammaAdmissible_npBinaryPostHocTest`,
  `ae_eq_npBinaryPostHocTest_of_isBinaryGammaAdmissible`,
  `ae_eq_npBinaryPostHocTest_piecewise_of_isBinaryGammaAdmissible`
- `isGAdmissible_of_isGammaAdmissible_const`, `IsStringentlyAdmissible`,
  `not_exists_isStringentlyAdmissible_fin2`

## Source correspondence

`{body,appendix}.tex` (`arXiv:2508.00770`): `\label{eq:np-test}`, and
`\label{eq:stringent_admissibility}`. See `README.md#formalization-notes` for tie-set notes.
-/

public section

namespace Papers.arxiv_2508_00770

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### Private integration helpers -/

private lemma integral_lt_of_ae_le_of_pos_measure {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {f g : 𝒳 → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : f ≤ᵐ[μ] g) (hpos : 0 < μ {x | f x < g x}) : ∫ x, f x ∂μ < ∫ x, g x ∂μ := by
  have hnn : 0 ≤ᵐ[μ] fun x ↦ g x - f x := hle.mono fun _ hx ↦ sub_nonneg.mpr hx
  have hne : ∫ x, (g x - f x) ∂μ ≠ 0 := fun h0 ↦ hpos.ne' <|
    measure_mono_null (fun _ hx ↦ sub_ne_zero.mpr (ne_of_gt hx))
      (ae_iff.mp ((integral_eq_zero_iff_of_nonneg_ae hnn (hg.sub hf)).mp h0))
  have hdiff := lt_of_le_of_ne (integral_nonneg_of_ae hnn) hne.symm
  rw [integral_sub hg hf] at hdiff; linarith

private lemma typeIIRisk_le_of_ae_le {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] [Preorder ℬ]
    {Q : Measure 𝒳} {L : LossFamily ℬ} {φ δ : 𝒳 → ℬ → ℝ} {B : 𝒳 → ℬ}
    (hle : ∀ᵐ x ∂Q, δ x (B x) ≤ φ x (B x)) : typeIIRisk Q L φ B ≤ typeIIRisk Q L δ B := by
  rw [typeIIRisk_def, typeIIRisk_def]
  exact lintegral_mono_ae (hle.mono fun _ hx ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) (L.typeII_nonneg _)))

private lemma testPower_eq_integral_lr_mul {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P Q : Measure 𝒳} [SigmaFinite P] [IsFiniteMeasure Q] (hQP : Q ≪ P) (φ : 𝒳 → ℝ) :
    testPower φ Q = ∫ x, likelihoodRatio P Q x * φ x ∂P := by
  rw [testPower_def, ← integral_toReal_rnDeriv_mul hQP]; simp_rw [likelihoodRatio_def]

private lemma integrable_lr_mul {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P Q : Measure 𝒳} [SigmaFinite P] [IsFiniteMeasure Q] (hQP : Q ≪ P)
    {φ : 𝒳 → ℝ} (hφ : IsRandomizedTest φ) :
    Integrable (fun x ↦ likelihoodRatio P Q x * φ x) P := by
  rw [show (fun x ↦ likelihoodRatio P Q x * φ x) = fun x ↦ (Q.rnDeriv P x).toReal * φ x from
    funext fun x ↦ by rw [likelihoodRatio_def]]
  exact (integrable_toReal_rnDeriv_mul_iff hQP).mpr (hφ.integrable Q)

private lemma eValueOfTest_ae_eq_of_testPower_eq_inv {𝒳 ℬ : Type*} [MeasurableSpace 𝒳]
    [Preorder ℬ] {P : Measure 𝒳} [IsFiniteMeasure P] {L : LossFamily ℬ} {bStar : ℬ}
    {φ : 𝒳 → ℬ → ℝ} (hsafe : IsSimpleTypeIRiskSafe P L φ)
    (hsize : testPower (fun x ↦ φ x bStar) P = (L.typeI bStar)⁻¹) :
    eValueOfTest L φ =ᵐ[P] fun x ↦ L.typeI bStar * φ x bStar := by
  have htf := (isSimpleTypeIRiskSafe_iff.mp hsafe).1
  have hE := hsafe.isEVariable
  have hint_mul := (((isTestFamily_iff.mp htf) bStar).integrable P).const_mul (L.typeI bStar)
  have hnn : 0 ≤ᵐ[P] fun x ↦ eValueOfTest L φ x - L.typeI bStar * φ x bStar :=
    hsafe.ae_eValueENNReal_ne_top.mono fun x hfin ↦ sub_nonneg.mpr (mul_le_eValueOfTest hfin bStar)
  have hdiff_le : ∫ x, (eValueOfTest L φ x - L.typeI bStar * φ x bStar) ∂P ≤ 0 := by
    rw [testPower_def] at hsize
    rw [integral_sub hE.integrable hint_mul, integral_const_mul, hsize,
      mul_inv_cancel₀ (L.typeI_ne_zero bStar)]
    linarith [hE.integral_le_one]
  exact ((integral_eq_zero_iff_of_nonneg_ae hnn (hE.integrable.sub hint_mul)).mp
    (le_antisymm hdiff_le (integral_nonneg_of_ae hnn))).mono fun _ hx ↦ sub_eq_zero.mp hx

/-! ### Likelihood-ratio Neyman–Pearson tests and bridge to `ProbabilityTheory.npTest` -/

section LikelihoodRatioNPTest

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Likelihood-ratio Neyman–Pearson test
$\mathbf{1}\{\Lambda(x) > \kappa\} + \gamma \mathbf{1}\{\Lambda(x) = \kappa\}$. -/
noncomputable def lrNPTest (P Q : Measure 𝒳) (κ γ : ℝ) (x : 𝒳) : ℝ :=
  if κ < likelihoodRatio P Q x then 1 else if likelihoodRatio P Q x = κ then γ else 0

/-- Definitional expansion of `lrNPTest`. -/
lemma lrNPTest_def (P Q : Measure 𝒳) (κ γ : ℝ) : lrNPTest P Q κ γ =
    fun x ↦ if κ < likelihoodRatio P Q x then 1 else if likelihoodRatio P Q x = κ then γ else 0 :=
  (rfl)

/-- Pointwise evaluation formula for `lrNPTest`. -/
@[simp] lemma lrNPTest_apply (P Q : Measure 𝒳) (κ γ : ℝ) (x : 𝒳) : lrNPTest P Q κ γ x =
    if κ < likelihoodRatio P Q x then 1 else if likelihoodRatio P Q x = κ then γ else 0 := (rfl)

/-- For $\gamma = 1$, `lrNPTest P Q κ 1` is the indicator $\mathbf{1}\{\kappa \le \Lambda(x)\}$. -/
lemma lrNPTest_one_apply (P Q : Measure 𝒳) (κ : ℝ) (x : 𝒳) :
    lrNPTest P Q κ 1 x = if κ ≤ likelihoodRatio P Q x then 1 else 0 := by
  rw [lrNPTest_apply]; rcases lt_trichotomy κ (likelihoodRatio P Q x) with h | h | h
  · simp [h, h.le]
  · simp [h]
  · simp [not_lt.mpr h.le, h.ne, not_le.mpr h]

/-- For every $\gamma \in [0, 1]$, `lrNPTest P Q κ γ` is a randomized hypothesis test. -/
lemma isRandomizedTest_lrNPTest (P Q : Measure 𝒳) (κ : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    IsRandomizedTest (lrNPTest P Q κ γ) := by
  have hm := measurable_likelihoodRatio P Q
  refine isRandomizedTest_iff.mpr ⟨Measurable.ite (measurableSet_lt measurable_const hm)
    measurable_const (Measurable.ite (measurableSet_eq_fun hm measurable_const)
      measurable_const measurable_const), fun x ↦ by
    rw [lrNPTest_apply]; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hγ
    · exact ⟨le_rfl, zero_le_one⟩⟩

private lemma lrNPTest_pointwise_mul_nonneg (P Q : Measure 𝒳) {κ γ : ℝ} {φ : 𝒳 → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (x : 𝒳) :
    0 ≤ (lrNPTest P Q κ γ x - φ x) * (likelihoodRatio P Q x - κ) := by
  rw [lrNPTest_apply]; split_ifs with hlt heq
  · exact mul_nonneg (sub_nonneg.mpr (hφ x).2) (sub_nonneg.mpr hlt.le)
  · rw [heq, sub_self, mul_zero]
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(hφ x).1])
      (sub_nonpos.mpr (lt_of_le_of_ne (not_lt.mp hlt) heq).le)

private lemma integral_lrNPTest_gap_eq {P Q : Measure 𝒳} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hQP : Q ≪ P) (κ : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {φ : 𝒳 → ℝ} (hφ : IsRandomizedTest φ) :
    ∫ x, (lrNPTest P Q κ γ x - φ x) * (likelihoodRatio P Q x - κ) ∂P =
      (testPower (lrNPTest P Q κ γ) Q - testPower φ Q) -
        κ * (testPower (lrNPTest P Q κ γ) P - testPower φ P) := by
  have hnp := isRandomizedTest_lrNPTest P Q κ hγ
  have hQ1 := integrable_lr_mul hQP hnp; have hQ2 := integrable_lr_mul hQP hφ
  have hP1 := hnp.integrable P; have hP2 := hφ.integrable P
  calc ∫ x, (lrNPTest P Q κ γ x - φ x) * (likelihoodRatio P Q x - κ) ∂P
      = ∫ x, ((likelihoodRatio P Q x * lrNPTest P Q κ γ x - likelihoodRatio P Q x * φ x) -
          κ * (lrNPTest P Q κ γ x - φ x)) ∂P := by congr 1 with x; ring
    _ = (∫ x, (likelihoodRatio P Q x * lrNPTest P Q κ γ x - likelihoodRatio P Q x * φ x) ∂P) -
          ∫ x, κ * (lrNPTest P Q κ γ x - φ x) ∂P :=
        integral_sub (hQ1.sub hQ2) ((hP1.sub hP2).const_mul κ)
    _ = (testPower (lrNPTest P Q κ γ) Q - testPower φ Q) -
          κ * (testPower (lrNPTest P Q κ γ) P - testPower φ P) := by
        rw [integral_sub hQ1 hQ2, integral_const_mul, integral_sub hP1 hP2,
          ← testPower_eq_integral_lr_mul hQP, ← testPower_eq_integral_lr_mul hQP,
          ← testPower_def, ← testPower_def]

/-- Direct Neyman–Pearson excess-power inequality for `lrNPTest P Q κ γ`. -/
theorem lrNPTest_excess_power_le {P Q : Measure 𝒳} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hQP : Q ≪ P) (κ : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {φ : 𝒳 → ℝ} (hφ : IsRandomizedTest φ) :
    κ * (testPower (lrNPTest P Q κ γ) P - testPower φ P) ≤
      testPower (lrNPTest P Q κ γ) Q - testPower φ Q := by
  have hnn : 0 ≤ ∫ x, (lrNPTest P Q κ γ x - φ x) * (likelihoodRatio P Q x - κ) ∂P :=
    integral_nonneg (lrNPTest_pointwise_mul_nonneg P Q hφ.mem_Icc)
  rw [integral_lrNPTest_gap_eq hQP κ hγ hφ] at hnn; linarith

/-- Neyman–Pearson optimality and off-tie uniqueness for `lrNPTest P Q κ γ`. -/
theorem lrNPTest_ae_eq_off_tie {P Q : Measure 𝒳} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hQP : Q ≪ P) {κ γ : ℝ} (hκ : 0 < κ) (hγ : γ ∈ Icc (0 : ℝ) 1)
    {φ : 𝒳 → ℝ} (hφ : IsRandomizedTest φ)
    (hP : testPower φ P ≤ testPower (lrNPTest P Q κ γ) P)
    (hQ : testPower (lrNPTest P Q κ γ) Q ≤ testPower φ Q) :
    testPower φ Q = testPower (lrNPTest P Q κ γ) Q ∧
      testPower φ P = testPower (lrNPTest P Q κ γ) P ∧
      ∀ᵐ x ∂P, likelihoodRatio P Q x ≠ κ → φ x = lrNPTest P Q κ γ x := by
  have hex := lrNPTest_excess_power_le hQP κ hγ hφ
  have hmul_nn := mul_nonneg hκ.le (sub_nonneg.mpr hP)
  have hQ_eq : testPower φ Q = testPower (lrNPTest P Q κ γ) Q := by linarith
  have hP_diff := nonpos_of_mul_nonpos_right
    (show κ * (testPower (lrNPTest P Q κ γ) P - testPower φ P) ≤ 0 by linarith) hκ
  have hP_eq : testPower φ P = testPower (lrNPTest P Q κ γ) P := by linarith
  refine ⟨hQ_eq, hP_eq, ?_⟩
  have hnp := isRandomizedTest_lrNPTest P Q κ hγ
  have hΔ_int : Integrable (fun x ↦ (lrNPTest P Q κ γ x - φ x) * (likelihoodRatio P Q x - κ)) P :=
    (((integrable_lr_mul hQP hnp).sub (integrable_lr_mul hQP hφ)).sub
      (((hnp.integrable P).sub (hφ.integrable P)).const_mul κ)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  have hΔ_zero : ∫ x, (lrNPTest P Q κ γ x - φ x) * (likelihoodRatio P Q x - κ) ∂P = 0 := by
    rw [integral_lrNPTest_gap_eq hQP κ hγ hφ, hQ_eq, hP_eq]; ring
  exact ((integral_eq_zero_iff_of_nonneg (lrNPTest_pointwise_mul_nonneg P Q hφ.mem_Icc)
    hΔ_int).mp hΔ_zero).mono fun x hx hne ↦
    (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right (sub_ne_zero.mpr hne))).symm

private lemma ae_rnDeriv_add_mul {P Q : Measure 𝒳} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hQP : Q ≪ P) :
    ∀ᵐ x ∂P, 0 < (P.rnDeriv (P + Q) x).toReal ∧
      (Q.rnDeriv (P + Q) x).toReal = likelihoodRatio P Q x * (P.rnDeriv (P + Q) x).toReal := by
  have hP_ac : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  filter_upwards [hP_ac.ae_eq (Measure.rnDeriv_mul_rnDeriv (κ := P + Q) hQP),
    Measure.rnDeriv_pos hP_ac, hP_ac.ae_le (P.rnDeriv_lt_top (P + Q))] with x hch h0 ht
  refine ⟨ENNReal.toReal_pos h0.ne' ht.ne, ?_⟩
  rw [← hch, Pi.mul_apply, ENNReal.toReal_mul, likelihoodRatio_def]

/-- Bridge between `likelihoodRatio P Q` and `ProbabilityTheory.npLikelihoodRatio P Q`. -/
lemma likelihoodRatio_ae_eq_npLikelihoodRatio {P Q : Measure 𝒳} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (hQP : Q ≪ P) : likelihoodRatio P Q =ᵐ[P] npLikelihoodRatio P Q := by
  filter_upwards [ae_rnDeriv_add_mul hQP] with x ⟨hp0, hmul⟩
  rw [npLikelihoodRatio_apply, ite_eq_left_iff.mpr fun h ↦ absurd hp0 h, hmul,
    mul_div_cancel_right₀ _ hp0.ne']

/-- Bridge connecting `lrNPTest P Q κ γ` with `ProbabilityTheory.npTest P Q κ γ`. -/
theorem lrNPTest_ae_eq_npTest {P Q : Measure 𝒳} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hQP : Q ≪ P) (κ γ : ℝ) : lrNPTest P Q κ γ =ᵐ[P] npTest P Q κ γ := by
  filter_upwards [ae_rnDeriv_add_mul hQP] with x ⟨hp0, hmul⟩
  rw [lrNPTest_apply, npTest_apply, hmul]
  simp only [mul_lt_mul_iff_left₀ hp0, mul_left_inj' hp0.ne', eq_comm (a := κ)]

private lemma ae_eq_lrNPTest_of_tie_cases {P Q : Measure 𝒳} [IsFiniteMeasure P] {κ γ : ℝ}
    {f : 𝒳 → ℝ} (hf : IsRandomizedTest f)
    (hoff : ∀ᵐ x ∂P, likelihoodRatio P Q x ≠ κ → f x = lrNPTest P Q κ γ x)
    (hT_eq : ∫ x in {x | likelihoodRatio P Q x = κ}, f x ∂P =
      γ * P.real {x | likelihoodRatio P Q x = κ})
    (htie : P {x | likelihoodRatio P Q x = κ} = 0 ∨ γ = 0 ∨ γ = 1) :
    f =ᵐ[P] lrNPTest P Q κ γ := by
  let T : Set 𝒳 := {x | likelihoodRatio P Q x = κ}
  have hTm : MeasurableSet T :=
    measurableSet_eq_fun (measurable_likelihoodRatio P Q) measurable_const
  rcases htie with hP0 | rfl | rfl
  · exact hoff.and (ae_iff.mpr (by simpa [ofPred_mem_eq] using hP0)) |>.mono fun _ ⟨h1, h2⟩ ↦ h1 h2
  · have hT_ae := (ae_restrict_iff' hTm).mp <|
      (integral_eq_zero_iff_of_nonneg hf.nonneg (hf.integrable P).integrableOn).mp
        (by simpa [T] using hT_eq)
    filter_upwards [hoff, hT_ae] with x hxoff hxT
    by_cases h : likelihoodRatio P Q x = κ
    · rw [hxT h, lrNPTest_apply]; simp [h]
    · exact hxoff h
  · have h0 : ∫ x in T, (1 - f x) ∂P = 0 := by
      rw [integral_sub (integrable_const 1).integrableOn (hf.integrable P).integrableOn,
        setIntegral_const, smul_eq_mul, mul_one, show ∫ x in T, f x ∂P = 1 * P.real T from hT_eq,
        one_mul, sub_self]
    have hT_ae := (ae_restrict_iff' hTm).mp <|
      (integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr (hf.le_one x))
        ((integrable_const 1).sub (hf.integrable P)).integrableOn).mp h0
    filter_upwards [hoff, hT_ae] with x hxoff hxT
    by_cases h : likelihoodRatio P Q x = κ
    · rw [(sub_eq_zero.mp (hxT h)).symm, lrNPTest_apply]; simp [h]
    · exact hxoff h

end LikelihoodRatioNPTest

/-! ### Post-hoc randomized Neyman–Pearson decision rules -/

section PostHocNPTest

variable {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] [Preorder ℬ]

/-- Post-hoc randomized Neyman–Pearson decision rule
$\delta(x, b) = \min\{1, (L_{b^*}(0, 1) / L_b(0, 1)) \varphi^{\mathrm{NP}}(x, b^*)\}$. -/
noncomputable def npPostHocTest (P Q : Measure 𝒳) (L : LossFamily ℬ) (bStar : ℬ)
    (κ γ : ℝ) : 𝒳 → ℬ → ℝ :=
  randomizedTestOfE L (fun x ↦ L.typeI bStar * lrNPTest P Q κ γ x)

/-- Definitional expansion of `npPostHocTest`. -/
lemma npPostHocTest_def (P Q : Measure 𝒳) (L : LossFamily ℬ) (bStar : ℬ) (κ γ : ℝ) :
    npPostHocTest P Q L bStar κ γ =
      randomizedTestOfE L (fun x ↦ L.typeI bStar * lrNPTest P Q κ γ x) := (rfl)

/-- Pointwise evaluation formula for `npPostHocTest`. -/
@[simp] lemma npPostHocTest_apply (P Q : Measure 𝒳) (L : LossFamily ℬ) (bStar : ℬ)
    (κ γ : ℝ) (x : 𝒳) (b : ℬ) :
    npPostHocTest P Q L bStar κ γ x b =
      randomizedTestOfE L (fun y ↦ L.typeI bStar * lrNPTest P Q κ γ y) x b := (rfl)

/-- Explicit ratio form of `npPostHocTest` when $\gamma \ge 0$. -/
lemma npPostHocTest_apply_of_nonneg (P Q : Measure 𝒳) (L : LossFamily ℬ) (bStar : ℬ)
    {κ γ : ℝ} (hγ : 0 ≤ γ) (x : 𝒳) (b : ℬ) :
    npPostHocTest P Q L bStar κ γ x b = min 1 (L.typeI bStar / L.typeI b * lrNPTest P Q κ γ x) := by
  have hnp_nn : 0 ≤ lrNPTest P Q κ γ x := by rw [lrNPTest_apply]; split_ifs <;> linarith
  rw [npPostHocTest_apply,
    randomizedTestOfE_of_nonneg L (E := fun y ↦ L.typeI bStar * lrNPTest P Q κ γ y)
      (mul_nonneg (L.typeI_nonneg bStar) hnp_nn) b, mul_div_right_comm]

/-- At $b = b^*$, `npPostHocTest` agrees with `lrNPTest` for $\gamma \in [0, 1]$. -/
lemma npPostHocTest_apply_self (P Q : Measure 𝒳) (L : LossFamily ℬ) (bStar : ℬ)
    {κ γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) (x : 𝒳) :
    npPostHocTest P Q L bStar κ γ x bStar = lrNPTest P Q κ γ x := by
  rw [npPostHocTest_apply_of_nonneg P Q L bStar hγ.1 x bStar,
    div_self (L.typeI_ne_zero bStar), one_mul]
  exact min_eq_right ((isRandomizedTest_lrNPTest P Q κ hγ).le_one x)

/-- For $b \le b^*$ and binary `lrNPTest`, `npPostHocTest` agrees with `lrNPTest`. -/
lemma npPostHocTest_eq_of_le_of_binary (P Q : Measure 𝒳) (L : LossFamily ℬ) {bStar b : ℬ}
    (hb : b ≤ bStar) {κ γ : ℝ} {x : 𝒳}
    (hbin : lrNPTest P Q κ γ x = 0 ∨ lrNPTest P Q κ γ x = 1) :
    npPostHocTest P Q L bStar κ γ x b = lrNPTest P Q κ γ x := by
  have hnn : 0 ≤ L.typeI bStar * lrNPTest P Q κ γ x :=
    hbin.elim (fun h0 ↦ by rw [h0, mul_zero]) (fun h1 ↦ by rw [h1, mul_one]; exact L.typeI_nonneg _)
  rw [npPostHocTest_apply,
    randomizedTestOfE_of_nonneg L (E := fun y ↦ L.typeI bStar * lrNPTest P Q κ γ y) hnn b]
  rcases hbin with h0 | h1
  · rw [h0, mul_zero, zero_div, min_eq_right zero_le_one]
  · rw [h1, mul_one, min_eq_left ((one_le_div (L.typeI_pos b)).mpr (L.typeI_mono hb))]

/-- For $b^* \le b$ and $\gamma \in [0, 1]$, `npPostHocTest` scales `lrNPTest` by
$L_{b^*}(0, 1) / L_b(0, 1)$. -/
lemma npPostHocTest_eq_of_ge (P Q : Measure 𝒳) (L : LossFamily ℬ) {bStar b : ℬ}
    (hb : bStar ≤ b) {κ γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) (x : 𝒳) :
    npPostHocTest P Q L bStar κ γ x b = L.typeI bStar / L.typeI b * lrNPTest P Q κ γ x := by
  rw [npPostHocTest_apply_of_nonneg P Q L bStar hγ.1 x b, min_eq_right]
  exact (mul_le_of_le_one_right (div_nonneg (L.typeI_nonneg bStar) (L.typeI_nonneg b))
    ((isRandomizedTest_lrNPTest P Q κ hγ).le_one x)).trans
    ((div_le_one (L.typeI_pos b)).mpr (L.typeI_mono hb))

/-- Simple type-I risk safety and exact type-I risk $1$ for `npPostHocTest`. -/
theorem isSimpleTypeIRiskSafe_npPostHocTest {P Q : Measure 𝒳} [IsFiniteMeasure P]
    (L : LossFamily ℬ) (bStar : ℬ) {κ γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    (hsize : testPower (lrNPTest P Q κ γ) P = (L.typeI bStar)⁻¹) :
    IsSimpleTypeIRiskSafe P L (npPostHocTest P Q L bStar κ γ) ∧
      typeIRisk P L (npPostHocTest P Q L bStar κ γ) = 1 := by
  have hnp := isRandomizedTest_lrNPTest P Q κ hγ
  let E : 𝒳 → ℝ := fun x ↦ L.typeI bStar * lrNPTest P Q κ γ x
  have hEnn : ∀ x, 0 ≤ E x := fun x ↦ mul_nonneg (L.typeI_nonneg bStar) (hnp.nonneg x)
  have hrisk : typeIRisk P L (npPostHocTest P Q L bStar κ γ) = 1 := by
    calc typeIRisk P L (npPostHocTest P Q L bStar κ γ)
        = ∫⁻ x, min (ENNReal.ofReal (E x)) (supTypeILoss L) ∂P := by
          rw [typeIRisk_def, npPostHocTest_def]
          exact lintegral_congr fun x ↦ eValueENNReal_randomizedTestOfE (hEnn x)
      _ = ∫⁻ x, ENNReal.ofReal (E x) ∂P := lintegral_congr fun x ↦ min_eq_left
          ((ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (L.typeI_nonneg _)
            (hnp.le_one x))).trans (le_supTypeILoss L bStar))
      _ = ENNReal.ofReal (∫ x, E x ∂P) := (ofReal_integral_eq_lintegral_ofReal
            ((hnp.integrable P).const_mul _) (Eventually.of_forall hEnn)).symm
      _ = 1 := by simp only [E, integral_const_mul, ← testPower_def, hsize,
          mul_inv_cancel₀ (L.typeI_ne_zero bStar), ENNReal.ofReal_one]
  exact ⟨isSimpleTypeIRiskSafe_iff.mpr ⟨by
    rw [npPostHocTest_def]
    exact isTestFamily_randomizedTestOfE L (measurable_const.mul hnp.measurable), by
    rw [npPostHocTest_def]
    exact (measurable_eValueENNReal_randomizedTestOfE L
      (measurable_const.mul hnp.measurable) hEnn).aemeasurable, hrisk.le⟩, hrisk⟩

private lemma np_weak_bStar_facts {P Q : Measure 𝒳} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hQP : Q ≪ P) {L : LossFamily ℬ} {bStar : ℬ} {κ γ : ℝ} (hκ : 0 < κ) (hγ : γ ∈ Icc (0 : ℝ) 1)
    (hsize : testPower (lrNPTest P Q κ γ) P = (L.typeI bStar)⁻¹) {Γ : Set (𝒳 → ℬ)}
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {φ δ : 𝒳 → ℬ → ℝ} (hδtf : IsTestFamily δ)
    (hδself : ∀ x, δ x bStar = lrNPTest P Q κ γ x) (hweak : IsWeaklyPreferable {P} {Q} L Γ φ δ) :
    (∀ᵐ x ∂P, likelihoodRatio P Q x ≠ κ → φ x bStar = lrNPTest P Q κ γ x) ∧
      (∫ x in {x | likelihoodRatio P Q x = κ}, φ x bStar ∂P =
        γ * P.real {x | likelihoodRatio P Q x = κ}) ∧
      (eValueOfTest L φ =ᵐ[P] fun x ↦ L.typeI bStar * φ x bStar) := by
  have hφsafe : IsSimpleTypeIRiskSafe P L φ := by
    rw [isSimpleTypeIRiskSafe_def]; exact (isWeaklyPreferable_iff.mp hweak).1
  have hφtf := (isSimpleTypeIRiskSafe_iff.mp hφsafe).1
  have hQ_le : testPower (lrNPTest P Q κ γ) Q ≤ testPower (fun x ↦ φ x bStar) Q := by
    have hle := (typeIIRisk_const_le_iff Q L hφtf hδtf bStar).mp
      ((isWeaklyPreferable_iff.mp hweak).2 Q (mem_singleton Q) (fun _ ↦ bStar)
        (hΓ (const_mem_constAdversaries bStar)))
    rwa [show (fun x ↦ δ x bStar) = lrNPTest P Q κ γ from funext hδself] at hle
  obtain ⟨_, hP_eq, hoff⟩ := lrNPTest_ae_eq_off_tie hQP hκ hγ
    ((isTestFamily_iff.mp hφtf) bStar) (hsize ▸ hφsafe.testPower_le_inv_typeI bStar) hQ_le
  let T : Set 𝒳 := {x | likelihoodRatio P Q x = κ}
  have hTm : MeasurableSet T :=
    measurableSet_eq_fun (measurable_likelihoodRatio P Q) measurable_const
  have hTc := setIntegral_congr_ae hTm.compl (hoff.mono fun x hx hmem ↦ hx hmem)
  have hT_eq : ∫ x in T, φ x bStar ∂P = γ * P.real T := by
    have h1 := integral_add_compl hTm (((isTestFamily_iff.mp hφtf) bStar).integrable P)
    have h2 := integral_add_compl hTm ((isRandomizedTest_lrNPTest P Q κ hγ).integrable P)
    have htot : ∫ x, φ x bStar ∂P = ∫ x, lrNPTest P Q κ γ x ∂P := by
      simpa only [testPower_def] using hP_eq
    have hnpT : ∫ x in T, lrNPTest P Q κ γ x ∂P = γ * P.real T := by
      rw [show ∫ x in T, lrNPTest P Q κ γ x ∂P = ∫ _ in T, γ ∂P from setIntegral_congr_fun hTm
          fun x hx ↦ by change likelihoodRatio P Q x = κ at hx; simp [lrNPTest_apply, hx],
        setIntegral_const, smul_eq_mul, mul_comm]
    linarith
  exact ⟨hoff, hT_eq, eValueOfTest_ae_eq_of_testPower_eq_inv hφsafe (hP_eq.trans hsize)⟩

/-- $\mathbf{C}$-admissibility of `npPostHocTest` for all finite measures with $Q \ll P$. -/
theorem isGammaAdmissible_const_npPostHocTest {P Q : Measure 𝒳} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (hQP : Q ≪ P) (L : LossFamily ℬ) (bStar : ℬ) {κ γ : ℝ}
    (hκ : 0 < κ) (hγ : γ ∈ Icc (0 : ℝ) 1)
    (hsize : testPower (lrNPTest P Q κ γ) P = (L.typeI bStar)⁻¹) :
    IsGammaAdmissible {P} {Q} L (constAdversaries 𝒳 ℬ) (npPostHocTest P Q L bStar κ γ) := by
  have hδsafe := (isSimpleTypeIRiskSafe_npPostHocTest L bStar hγ hsize).1
  have hδtf := (isSimpleTypeIRiskSafe_iff.mp hδsafe).1
  refine isGammaAdmissible_iff_forall_weaklyPreferable.mpr
    ⟨by rwa [← isSimpleTypeIRiskSafe_def], fun φ hweak Q' hQ' B hB ↦ ?_⟩
  rcases (mem_singleton_iff.mp hQ').symm with rfl
  obtain ⟨b, rfl⟩ := mem_constAdversaries_iff.mp hB
  have hφsafe : IsSimpleTypeIRiskSafe P L φ := by
    rw [isSimpleTypeIRiskSafe_def]; exact (isWeaklyPreferable_iff.mp hweak).1
  have hφtf := (isSimpleTypeIRiskSafe_iff.mp hφsafe).1
  obtain ⟨hoff, hT_eq, hE_eq⟩ := np_weak_bStar_facts hQP hκ hγ hsize subset_rfl hδtf
    (npPostHocTest_apply_self P Q L bStar hγ) hweak
  let T : Set 𝒳 := {x | likelihoodRatio P Q x = κ}
  have hTm : MeasurableSet T :=
    measurableSet_eq_fun (measurable_likelihoodRatio P Q) measurable_const
  have hpow_le : testPower (fun x ↦ φ x b) Q ≤
      testPower (fun x ↦ npPostHocTest P Q L bStar κ γ x b) Q := by
    have hφ_int := integrable_lr_mul hQP ((isTestFamily_iff.mp hφtf) b)
    have hδ_int := integrable_lr_mul hQP ((isTestFamily_iff.mp hδtf) b)
    rw [testPower_eq_integral_lr_mul hQP, testPower_eq_integral_lr_mul hQP,
      ← integral_add_compl hTm hφ_int, ← integral_add_compl hTm hδ_int]
    have hTc : ∫ x in Tᶜ, likelihoodRatio P Q x * φ x b ∂P ≤
        ∫ x in Tᶜ, likelihoodRatio P Q x * npPostHocTest P Q L bStar κ γ x b ∂P := by
      refine integral_mono_ae hφ_int.integrableOn hδ_int.integrableOn
        ((ae_restrict_iff' hTm.compl).mpr ?_)
      filter_upwards [hoff, hE_eq, hφsafe.ae_eValueENNReal_ne_top] with x hxoff hxE hfin hmem
      refine mul_le_mul_of_nonneg_left ?_ (likelihoodRatio_nonneg P Q x)
      rw [npPostHocTest_apply_of_nonneg P Q L bStar hγ.1 x b, ← hxoff hmem]
      refine le_min (hφtf.le_one x b) ?_
      rw [← mul_div_right_comm, le_div_iff₀' (L.typeI_pos b), ← hxE]
      exact mul_le_eValueOfTest hfin b
    have hT : ∫ x in T, likelihoodRatio P Q x * φ x b ∂P ≤
        ∫ x in T, likelihoodRatio P Q x * npPostHocTest P Q L bStar κ γ x b ∂P := by
      rw [show ∫ x in T, likelihoodRatio P Q x * φ x b ∂P = ∫ x in T, κ * φ x b ∂P from
          setIntegral_congr_fun hTm fun x hx ↦ by
            change likelihoodRatio P Q x = κ at hx; rw [hx], integral_const_mul,
        show ∫ x in T, likelihoodRatio P Q x * npPostHocTest P Q L bStar κ γ x b ∂P =
            ∫ _ in T, κ * min 1 (L.typeI bStar / L.typeI b * γ) ∂P from
          setIntegral_congr_fun hTm fun x hx ↦ by
            change likelihoodRatio P Q x = κ at hx
            rw [hx, npPostHocTest_apply_of_nonneg P Q L bStar hγ.1 x b]; simp [lrNPTest_apply, hx],
        setIntegral_const, smul_eq_mul, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ hκ.le
      rw [mul_comm, min_mul_of_nonneg _ _ measureReal_nonneg, one_mul]
      refine le_min
        ((setIntegral_mono_on (((isTestFamily_iff.mp hφtf) b).integrable P).integrableOn
          (integrable_const 1).integrableOn hTm fun x _ ↦ hφtf.le_one x b).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, mul_one])) ?_
      calc ∫ x in T, φ x b ∂P
          ≤ ∫ x in T, (L.typeI bStar / L.typeI b * φ x bStar) ∂P := by
            refine setIntegral_mono_ae (((isTestFamily_iff.mp hφtf) b).integrable P).integrableOn
              ((((isTestFamily_iff.mp hφtf) bStar).integrable P).const_mul _).integrableOn ?_
            filter_upwards [hE_eq, hφsafe.ae_eValueENNReal_ne_top] with x hxE hfin
            rw [← mul_div_right_comm, le_div_iff₀' (L.typeI_pos b), ← hxE]
            exact mul_le_eValueOfTest hfin b
        _ = L.typeI bStar / L.typeI b * γ * P.real T := by rw [integral_const_mul, hT_eq]; ring
    linarith
  exact le_antisymm ((isWeaklyPreferable_iff.mp hweak).2 Q (mem_singleton Q) (fun _ ↦ b)
    (const_mem_constAdversaries b)) ((typeIIRisk_const_le_iff Q L hδtf hφtf b).mpr hpow_le)

/-- $\Gamma$-admissibility of `npPostHocTest` for any $\Gamma \supseteq \mathbf{C}$ when
$P(\Lambda = \kappa) = 0$ or $\gamma \in \{0, 1\}$. -/
theorem isGammaAdmissible_npPostHocTest_of_no_tie {P Q : Measure 𝒳} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (hQP : Q ≪ P) (L : LossFamily ℬ) {Γ : Set (𝒳 → ℬ)}
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) (bStar : ℬ) {κ γ : ℝ} (hκ : 0 < κ) (hγ : γ ∈ Icc (0 : ℝ) 1)
    (hsize : testPower (lrNPTest P Q κ γ) P = (L.typeI bStar)⁻¹)
    (htie : P {x | likelihoodRatio P Q x = κ} = 0 ∨ γ = 0 ∨ γ = 1) :
    IsGammaAdmissible {P} {Q} L Γ (npPostHocTest P Q L bStar κ γ) := by
  have hδsafe := (isSimpleTypeIRiskSafe_npPostHocTest L bStar hγ hsize).1
  refine isGammaAdmissible_iff_forall_weaklyPreferable.mpr
    ⟨by rwa [← isSimpleTypeIRiskSafe_def], fun φ hweak Q' hQ' B hB ↦ ?_⟩
  rcases (mem_singleton_iff.mp hQ').symm with rfl
  have hφsafe : IsSimpleTypeIRiskSafe P L φ := by
    rw [isSimpleTypeIRiskSafe_def]; exact (isWeaklyPreferable_iff.mp hweak).1
  have hφtf := (isSimpleTypeIRiskSafe_iff.mp hφsafe).1
  obtain ⟨hoff, hT_eq, hE_eq⟩ := np_weak_bStar_facts hQP hκ hγ hsize hΓ
    (isSimpleTypeIRiskSafe_iff.mp hδsafe).1 (npPostHocTest_apply_self P Q L bStar hγ) hweak
  have hae_bStar := ae_eq_lrNPTest_of_tie_cases ((isTestFamily_iff.mp hφtf) bStar) hoff hT_eq htie
  have hle_P : ∀ᵐ x ∂P, ∀ b : ℬ, φ x b ≤ npPostHocTest P Q L bStar κ γ x b := by
    filter_upwards [hae_bStar, hE_eq, hφsafe.ae_eValueENNReal_ne_top] with x hxb hxE hfin b
    rw [npPostHocTest_apply_of_nonneg P Q L bStar hγ.1 x b, ← hxb]
    refine le_min (hφtf.le_one x b) ?_
    rw [← mul_div_right_comm, le_div_iff₀' (L.typeI_pos b), ← hxE]
    exact mul_le_eValueOfTest hfin b
  exact le_antisymm ((isWeaklyPreferable_iff.mp hweak).2 Q (mem_singleton Q) B hB)
    (typeIIRisk_le_of_ae_le (Eventually.mono (hQP hle_P) fun x hx ↦ hx (B x)))

/-- Converse of Proposition `prop:np-decision-rules`: uniqueness of $\Gamma$-admissible rules
matching `lrNPTest P Q κ γ` at $b^*$. -/
theorem ae_eq_npPostHocTest_of_isGammaAdmissible {P Q : Measure 𝒳} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) {L : LossFamily ℬ} {Γ : Set (𝒳 → ℬ)}
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {bStar : ℬ} {κ γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    (hsize : testPower (lrNPTest P Q κ γ) P = (L.typeI bStar)⁻¹)
    {φ : 𝒳 → ℬ → ℝ} (hφ : IsGammaAdmissible {P} {Q} L Γ φ)
    (hbStar : ∀ᵐ x ∂P, φ x bStar = lrNPTest P Q κ γ x) :
    ∀ b : ℬ, ∀ᵐ x ∂P, φ x b = npPostHocTest P Q L bStar κ γ x b := by
  have hsafe : IsSimpleTypeIRiskSafe P L φ := by
    rw [isSimpleTypeIRiskSafe_def]; exact (isGammaAdmissible_iff.mp hφ).1
  have hcan := isCanonicalRandomized_of_isGammaAdmissible hPQ hQP hΓ hφ
  have hE_eq := eValueOfTest_ae_eq_of_testPower_eq_inv hsafe
    (by rw [testPower_def, integral_congr_ae hbStar, ← testPower_def, hsize])
  intro b; filter_upwards [(isCanonicalRandomized_iff.mp hcan) b, hE_eq, hbStar] with x hc hxE hxb
  rw [hc, hxE, hxb, npPostHocTest_apply_of_nonneg P Q L bStar hγ.1 x b, mul_div_right_comm]

end PostHocNPTest

/-! ### Post-hoc binary Neyman–Pearson decision rules -/

section PostHocBinaryNPTest

variable {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] [Preorder ℬ]

/-- Post-hoc binary Neyman–Pearson rule
$\mathbf{1}\{L_b(0, 1) \le L_{b^*}(0, 1) \mathbf{1}\{\Lambda \ge \kappa\}\}$. -/
noncomputable def npBinaryPostHocTest (P Q : Measure 𝒳) (L : LossFamily ℬ) (bStar : ℬ)
    (κ : ℝ) : 𝒳 → ℬ → ℝ :=
  binaryTestOfE L (fun x ↦ L.typeI bStar * lrNPTest P Q κ 1 x)

/-- Definitional expansion of `npBinaryPostHocTest`. -/
lemma npBinaryPostHocTest_def (P Q : Measure 𝒳) (L : LossFamily ℬ) (bStar : ℬ) (κ : ℝ) :
    npBinaryPostHocTest P Q L bStar κ =
      binaryTestOfE L (fun x ↦ L.typeI bStar * lrNPTest P Q κ 1 x) := (rfl)

/-- Pointwise evaluation formula for `npBinaryPostHocTest`. -/
@[simp] lemma npBinaryPostHocTest_apply (P Q : Measure 𝒳) (L : LossFamily ℬ) (bStar : ℬ)
    (κ : ℝ) (x : 𝒳) (b : ℬ) : npBinaryPostHocTest P Q L bStar κ x b =
      binaryTestOfE L (fun y ↦ L.typeI bStar * lrNPTest P Q κ 1 y) x b := (rfl)

/-- `npBinaryPostHocTest` is a binary test family. -/
lemma isBinaryTestFamily_npBinaryPostHocTest (P Q : Measure 𝒳) (L : LossFamily ℬ) (bStar : ℬ)
    (κ : ℝ) : IsBinaryTestFamily (npBinaryPostHocTest P Q L bStar κ) :=
  isBinaryTestFamily_binaryTestOfE L
    (measurable_const.mul (isRandomizedTest_lrNPTest P Q κ ⟨zero_le_one, le_rfl⟩).measurable)

/-- At $b = b^*$, `npBinaryPostHocTest` agrees with `lrNPTest P Q κ 1`. -/
lemma npBinaryPostHocTest_apply_self (P Q : Measure 𝒳) (L : LossFamily ℬ) (bStar : ℬ)
    (κ : ℝ) (x : 𝒳) : npBinaryPostHocTest P Q L bStar κ x bStar = lrNPTest P Q κ 1 x := by
  rw [npBinaryPostHocTest_apply, binaryTestOfE_def, lrNPTest_one_apply]
  by_cases hκ : κ ≤ likelihoodRatio P Q x <;> simp [hκ, not_le.mpr (L.typeI_pos bStar)]

/-- Simple type-I risk safety and exact type-I risk $1$ for `npBinaryPostHocTest`. -/
theorem isSimpleTypeIRiskSafe_npBinaryPostHocTest {P Q : Measure 𝒳} [IsFiniteMeasure P]
    (L : LossFamily ℬ) (bStar : ℬ) {κ : ℝ}
    (hsize : testPower (lrNPTest P Q κ 1) P = (L.typeI bStar)⁻¹) :
    IsSimpleTypeIRiskSafe P L (npBinaryPostHocTest P Q L bStar κ) ∧
      typeIRisk P L (npBinaryPostHocTest P Q L bStar κ) = 1 := by
  have hnp := isRandomizedTest_lrNPTest P Q κ ⟨zero_le_one, le_rfl⟩
  let E : 𝒳 → ℝ := fun x ↦ L.typeI bStar * lrNPTest P Q κ 1 x
  have hEnn : ∀ x, 0 ≤ E x := fun x ↦ mul_nonneg (L.typeI_nonneg bStar) (hnp.nonneg x)
  have hrisk : typeIRisk P L (npBinaryPostHocTest P Q L bStar κ) = 1 := by
    calc typeIRisk P L (npBinaryPostHocTest P Q L bStar κ)
        = ∫⁻ x, ENNReal.ofReal (E x) ∂P := by
          rw [typeIRisk_def, npBinaryPostHocTest_def]
          refine lintegral_congr fun x ↦ (eValueENNReal_binaryTestOfE_eq_iff (hEnn x)).mpr
            (lossSpan_union_zero_subset_leftClosure L ?_)
          dsimp only [E]; rw [lrNPTest_one_apply]; split_ifs
          · exact Or.inl (mem_lossSpan_iff.mpr ⟨bStar, by simp⟩)
          · exact Or.inr (by simp)
      _ = ENNReal.ofReal (∫ x, E x ∂P) := (ofReal_integral_eq_lintegral_ofReal
            ((hnp.integrable P).const_mul _) (Eventually.of_forall hEnn)).symm
      _ = 1 := by simp only [E, integral_const_mul, ← testPower_def, hsize,
          mul_inv_cancel₀ (L.typeI_ne_zero bStar), ENNReal.ofReal_one]
  exact ⟨isSimpleTypeIRiskSafe_iff.mpr
    ⟨(isBinaryTestFamily_npBinaryPostHocTest P Q L bStar κ).isTestFamily, by
      rw [npBinaryPostHocTest_def]
      exact (measurable_eValueENNReal_binaryTestOfE L
        (measurable_const.mul hnp.measurable)).aemeasurable, hrisk.le⟩, hrisk⟩

/-- Binary $\Gamma$-admissibility of `npBinaryPostHocTest` for any $\Gamma \supseteq \mathbf{C}$. -/
theorem isBinaryGammaAdmissible_npBinaryPostHocTest {P Q : Measure 𝒳} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (hQP : Q ≪ P) (L : LossFamily ℬ) {Γ : Set (𝒳 → ℬ)}
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) (bStar : ℬ) {κ : ℝ} (hκ : 0 < κ)
    (hsize : testPower (lrNPTest P Q κ 1) P = (L.typeI bStar)⁻¹) :
    IsBinaryGammaAdmissible {P} {Q} L Γ (npBinaryPostHocTest P Q L bStar κ) := by
  have hφbin := isBinaryTestFamily_npBinaryPostHocTest P Q L bStar κ
  have hφsafe := (isSimpleTypeIRiskSafe_npBinaryPostHocTest L bStar hsize).1
  refine isBinaryGammaAdmissible_iff_forall_weaklyPreferable.mpr
    ⟨hφbin, by rwa [← isSimpleTypeIRiskSafe_def], fun ψ hψbin hweak Q' hQ' B hB ↦ ?_⟩
  rcases (mem_singleton_iff.mp hQ').symm with rfl
  have hψsafe : IsSimpleTypeIRiskSafe P L ψ := by
    rw [isSimpleTypeIRiskSafe_def]; exact (isWeaklyPreferable_iff.mp hweak).1
  have hψtf := hψbin.isTestFamily
  obtain ⟨hoff, hT_eq, hE_eq⟩ := np_weak_bStar_facts hQP hκ ⟨zero_le_one, le_rfl⟩ hsize hΓ
    hφbin.isTestFamily (npBinaryPostHocTest_apply_self P Q L bStar κ) hweak
  have hae_bStar := ae_eq_lrNPTest_of_tie_cases
    ((isTestFamily_iff.mp hψtf) bStar) hoff hT_eq (Or.inr (Or.inr rfl))
  have hle_P : ∀ᵐ x ∂P, ∀ b : ℬ, ψ x b ≤ npBinaryPostHocTest P Q L bStar κ x b := by
    filter_upwards [hae_bStar, hE_eq, hψsafe.ae_eValueENNReal_ne_top] with x hxb hxE hfin b
    rw [npBinaryPostHocTest_apply, binaryTestOfE_def, ← hxb, ← hxE]
    split_ifs with hle
    · exact hψtf.le_one x b
    · rcases hψbin.zero_or_one x b with h0 | h1
      · simp [h0]
      · exact absurd (by simpa [h1] using mul_le_eValueOfTest hfin b) hle
  exact le_antisymm ((isWeaklyPreferable_iff.mp hweak).2 Q (mem_singleton Q) B hB)
    (typeIIRisk_le_of_ae_le (Eventually.mono (hQP hle_P) fun x hx ↦ hx (B x)))

/-- Converse of Proposition `prop:binary-np-rules`: uniqueness of binary $\Gamma$-admissible rules
matching `lrNPTest P Q κ 1` at $b^*$. -/
theorem ae_eq_npBinaryPostHocTest_of_isBinaryGammaAdmissible {P Q : Measure 𝒳} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) {L : LossFamily ℬ} {Γ : Set (𝒳 → ℬ)}
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {bStar : ℬ} {κ : ℝ}
    (hsize : testPower (lrNPTest P Q κ 1) P = (L.typeI bStar)⁻¹)
    {ψ : 𝒳 → ℬ → ℝ} (hψ : IsBinaryGammaAdmissible {P} {Q} L Γ ψ)
    (hbStar : ∀ᵐ x ∂P, ψ x bStar = lrNPTest P Q κ 1 x) :
    ∀ b : ℬ, ∀ᵐ x ∂P, ψ x b = npBinaryPostHocTest P Q L bStar κ x b := by
  have hsafe : IsSimpleTypeIRiskSafe P L ψ := by
    rw [isSimpleTypeIRiskSafe_def]; exact (isBinaryGammaAdmissible_iff.mp hψ).2.1
  have hcan := isCanonicalBinary_of_isBinaryGammaAdmissible hPQ hQP hΓ hψ
  have hE_eq := eValueOfTest_ae_eq_of_testPower_eq_inv hsafe
    (by rw [testPower_def, integral_congr_ae hbStar, ← testPower_def, hsize])
  intro b; filter_upwards [(isCanonicalBinary_iff.mp hcan) b, hE_eq, hbStar] with x hxcan hxE hxb
  rw [hxcan, hxE, hxb, npBinaryPostHocTest_apply, binaryTestOfE_def]

end PostHocBinaryNPTest

/-! ### Piecewise characterizations on linearly ordered scenarios -/

section LinearOrderPiecewise

variable {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] [LinearOrder ℬ]

/-- Piecewise form of `npPostHocTest` when `lrNPTest` takes values in $\{0, 1\}$. -/
theorem npPostHocTest_eq_piecewise_of_binary (P Q : Measure 𝒳) (L : LossFamily ℬ) (bStar : ℬ)
    {κ γ : ℝ} {x : 𝒳} (hbin : lrNPTest P Q κ γ x = 0 ∨ lrNPTest P Q κ γ x = 1) (b : ℬ) :
    npPostHocTest P Q L bStar κ γ x b =
      if b ≤ bStar then lrNPTest P Q κ γ x else L.typeI bStar / L.typeI b * lrNPTest P Q κ γ x := by
  split_ifs with hb
  · exact npPostHocTest_eq_of_le_of_binary P Q L hb hbin
  · have hnn : 0 ≤ L.typeI bStar * lrNPTest P Q κ γ x := hbin.elim
      (fun h0 ↦ by rw [h0, mul_zero]) (fun h1 ↦ by rw [h1, mul_one]; exact L.typeI_nonneg _)
    rw [npPostHocTest_apply,
      randomizedTestOfE_of_nonneg L (E := fun y ↦ L.typeI bStar * lrNPTest P Q κ γ y) hnn b,
      mul_div_right_comm, min_eq_right]
    rcases hbin with h0 | h1
    · rw [h0, mul_zero]; exact zero_le_one
    · rw [h1, mul_one]; exact (div_le_one (L.typeI_pos b)).mpr (L.typeI_mono (le_of_not_ge hb))

/-- Piecewise form of `npBinaryPostHocTest` under strict monotonicity of `L.typeI`. -/
theorem npBinaryPostHocTest_apply_eq_piecewise (P Q : Measure 𝒳) {L : LossFamily ℬ}
    (hmono : StrictMono L.typeI) (bStar : ℬ) (κ : ℝ) (x : 𝒳) (b : ℬ) :
    npBinaryPostHocTest P Q L bStar κ x b = if b ≤ bStar then lrNPTest P Q κ 1 x else 0 := by
  rw [npBinaryPostHocTest_apply, binaryTestOfE_def, lrNPTest_one_apply]
  by_cases hb : b ≤ bStar
  · by_cases hκ : κ ≤ likelihoodRatio P Q x
    · simp only [hb, hκ, ↓reduceIte, mul_one]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (L.typeI_mono hb) h
    · simp only [hb, hκ, ↓reduceIte, mul_zero]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (L.typeI_pos b))
  · simp only [hb, ↓reduceIte]
    have hlt := hmono (lt_of_not_ge hb)
    refine ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ?_)
    split_ifs <;> linarith [L.typeI_pos bStar]

/-- Piecewise corollary of `ae_eq_npBinaryPostHocTest_of_isBinaryGammaAdmissible`. -/
theorem ae_eq_npBinaryPostHocTest_piecewise_of_isBinaryGammaAdmissible {P Q : Measure 𝒳}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) {L : LossFamily ℬ}
    (hmono : StrictMono L.typeI) {Γ : Set (𝒳 → ℬ)} (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {bStar : ℬ}
    {κ : ℝ} (hsize : testPower (lrNPTest P Q κ 1) P = (L.typeI bStar)⁻¹) {ψ : 𝒳 → ℬ → ℝ}
    (hψ : IsBinaryGammaAdmissible {P} {Q} L Γ ψ)
    (hbStar : ∀ᵐ x ∂P, ψ x bStar = lrNPTest P Q κ 1 x) :
    ∀ b : ℬ, ∀ᵐ x ∂P, ψ x b = if b ≤ bStar then lrNPTest P Q κ 1 x else 0 := fun b ↦
  (ae_eq_npBinaryPostHocTest_of_isBinaryGammaAdmissible hPQ hQP hΓ hsize hψ hbStar b).mono
    fun x hx ↦ hx.trans (npBinaryPostHocTest_apply_eq_piecewise P Q hmono bStar κ x b)

end LinearOrderPiecewise

/-! ### Appendix B.1: G-admissibility and non-existence of stringent admissibility -/

section AppendixB1

variable {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] [Preorder ℬ]

/-- $\mathbf{C}$-admissibility implies G-admissibility for finite alternative measures. -/
theorem isGAdmissible_of_isGammaAdmissible_const {Pset Qset : Set (Measure 𝒳)}
    (hQfin : ∀ Q ∈ Qset, IsFiniteMeasure Q) {L : LossFamily ℬ} {δ : 𝒳 → ℬ → ℝ}
    (hδ : IsGammaAdmissible Pset Qset L (constAdversaries 𝒳 ℬ) δ) :
    IsGAdmissible Pset Qset L δ := by
  have hδsafe := (isGammaAdmissible_iff.mp hδ).1
  have hδtf := (isTypeIRiskSafe_iff.mp hδsafe).1
  rw [isGAdmissible_def]; refine ⟨hδsafe, ?_⟩
  rintro ⟨φ, hφsafe, hle_loss, Q₀, hQ₀, b₀, hpos_loss⟩
  have hφtf := (isTypeIRiskSafe_iff.mp hφsafe).1
  have hle_test : ∀ Q ∈ Qset, ∀ b : ℬ, ∀ᵐ x ∂Q, δ x b ≤ φ x b := fun Q hQ b ↦
    (hle_loss Q hQ b).mono fun x hx ↦ by
      simp only [expectedTypeIILoss_apply] at hx; nlinarith [L.typeII_pos b]
  have hweak : IsWeaklyPreferable Pset Qset L (constAdversaries 𝒳 ℬ) φ δ :=
    isWeaklyPreferable_iff.mpr ⟨hφsafe, fun Q hQ B hB ↦ by
      obtain ⟨b, rfl⟩ := mem_constAdversaries_iff.mp hB
      exact typeIIRisk_le_of_ae_le (hle_test Q hQ b)⟩
  have _ := hQfin Q₀ hQ₀
  have hpos_test : 0 < Q₀ {x | δ x b₀ < φ x b₀} := by
    convert hpos_loss using 2; ext x; simp only [mem_ofPred_eq, expectedTypeIILoss_apply]
    exact ⟨fun h ↦ by nlinarith [L.typeII_pos b₀], fun h ↦ by nlinarith [L.typeII_pos b₀]⟩
  have hpow_lt : testPower (fun x ↦ δ x b₀) Q₀ < testPower (fun x ↦ φ x b₀) Q₀ := by
    rw [testPower_def, testPower_def]
    exact integral_lt_of_ae_le_of_pos_measure (((isTestFamily_iff.mp hδtf) b₀).integrable Q₀)
      (((isTestFamily_iff.mp hφtf) b₀).integrable Q₀) (hle_test Q₀ hQ₀ b₀) hpos_test
  exact (isGammaAdmissible_iff.mp hδ).2 ⟨φ, isStrictlyPreferable_iff.mpr ⟨hweak, Q₀, hQ₀,
    fun _ ↦ b₀, const_mem_constAdversaries b₀,
    (typeIIRisk_const_lt_iff Q₀ L hφtf hδtf b₀).mpr hpow_lt⟩⟩

/-- Stringent admissibility (`eq:stringent_admissibility`, Appendix B.1) on finite nonempty `ℬ`. -/
def IsStringentlyAdmissible [Fintype ℬ] [Nonempty ℬ] (P Q : Measure 𝒳) (L : LossFamily ℬ)
    (δ : 𝒳 → ℬ → ℝ) : Prop :=
  IsSimpleTypeIRiskSafe P L δ ∧ ∀ φ, IsSimpleTypeIRiskSafe P L φ →
    ∫ x, Finset.univ.sup' Finset.univ_nonempty
      (fun b : ℬ ↦ expectedTypeIILoss L b (δ x b) - expectedTypeIILoss L b (φ x b)) ∂Q ≤ 0

/-- Definitional expansion of `IsStringentlyAdmissible`. -/
lemma isStringentlyAdmissible_def [Fintype ℬ] [Nonempty ℬ] (P Q : Measure 𝒳) (L : LossFamily ℬ)
    (δ : 𝒳 → ℬ → ℝ) :
    IsStringentlyAdmissible P Q L δ = (IsSimpleTypeIRiskSafe P L δ ∧
      ∀ φ, IsSimpleTypeIRiskSafe P L φ → ∫ x, Finset.univ.sup' Finset.univ_nonempty
        (fun b : ℬ ↦ expectedTypeIILoss L b (δ x b) - expectedTypeIILoss L b (φ x b)) ∂Q ≤ 0) :=
  (rfl)

/-- Equivalence characterization of `IsStringentlyAdmissible`. -/
@[simp] lemma isStringentlyAdmissible_iff [Fintype ℬ] [Nonempty ℬ] {P Q : Measure 𝒳}
    {L : LossFamily ℬ} {δ : 𝒳 → ℬ → ℝ} :
    IsStringentlyAdmissible P Q L δ ↔ IsSimpleTypeIRiskSafe P L δ ∧
      ∀ φ, IsSimpleTypeIRiskSafe P L φ → ∫ x, Finset.univ.sup' Finset.univ_nonempty
        (fun b : ℬ ↦ expectedTypeIILoss L b (δ x b) - expectedTypeIILoss L b (φ x b)) ∂Q ≤ 0 :=
  (Iff.rfl)

private lemma integrable_finset_sup' {ι : Type*} {μ : Measure 𝒳} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → 𝒳 → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ s.sup' hs (fun i ↦ f i x)) μ := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [show (fun x ↦ (t.cons a ha).sup' (Finset.cons_nonempty _) (fun i ↦ f i x)) =
        fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) from funext fun _ ↦ Finset.sup'_cons ..]
    exact (hf a (Finset.mem_cons_self a t)).sup (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma exists_lrNPTest_pos_threshold {P Q : Measure 𝒳} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    [NullSingletonClass (P.map (likelihoodRatio P Q))] {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ κ : ℝ, 0 < κ ∧ testPower (lrNPTest P Q κ 1) P = α := by
  have hm := measurable_likelihoodRatio P Q
  let μL : Measure ℝ := P.map (likelihoodRatio P Q)
  have _ : IsProbabilityMeasure μL :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let κ : ℝ := μL.quantile (1 - α)
  have hIic : μL.real (Iic κ) = 1 - α :=
    cdf_eq_real μL κ ▸ Measure.cdf_quantile_of_noAtoms μL (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1)
  have hIci : μL.real (Ici κ) = α := by
    have hIoi : μL.real (Ioi κ) = α := by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, hIic]; ring
    rw [show Ici κ = {κ} ∪ Ioi κ from by ext y; simp [le_iff_eq_or_lt, eq_comm],
      measureReal_union (by simp) measurableSet_Ioi,
      show μL.real {κ} = 0 by simp [measureReal_def], hIoi, zero_add]
  have hpow : testPower (lrNPTest P Q κ 1) P = α := by
    have hset : {x | κ ≤ likelihoodRatio P Q x} = likelihoodRatio P Q ⁻¹' Ici κ := rfl
    rw [show lrNPTest P Q κ 1 = ({x | κ ≤ likelihoodRatio P Q x}).indicator (1 : 𝒳 → ℝ) from
        funext fun x ↦ by rw [lrNPTest_one_apply, Set.indicator_apply]; simp,
      testPower_indicator_one (hset ▸ measurableSet_Ici.preimage hm), hset, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hm.aemeasurable measurableSet_Ici, ← measureReal_def]
    exact hIci
  refine ⟨κ, by_contra fun hle ↦ ?_, hpow⟩
  push Not at hle
  have hQ0 : Q {x | likelihoodRatio P Q x = 0} = 0 := by
    have hQZ : Q.real {x | likelihoodRatio P Q x = 0} = 0 := by
      rw [← setIntegral_likelihoodRatio hQP (measurableSet_eq_fun hm measurable_const)]
      exact setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦ hx
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hQZ
    exact hQZ.resolve_right (measure_ne_top Q _)
  have hne : ∀ᵐ x ∂P, likelihoodRatio P Q x ≠ 0 :=
    ae_iff.mpr (by simpa [ofPred_mem_eq] using hPQ hQ0)
  have hae_one : ∀ᵐ x ∂P, lrNPTest P Q κ 1 x = 1 := hne.mono fun x hx ↦ by
    rw [lrNPTest_one_apply, ite_eq_left_iff.mpr fun h ↦ absurd
      (hle.trans (lt_of_le_of_ne (likelihoodRatio_nonneg P Q x) (Ne.symm hx)).le) h]
  have hpow1 : testPower (lrNPTest P Q κ 1) P = 1 := by
    rw [testPower_def, integral_congr_ae hae_one, integral_const]; simp
  linarith [hα.2]

/-- Non-existence of stringently admissible test families on $\mathcal{B} = \{0, 1\}$. -/
theorem not_exists_isStringentlyAdmissible_fin2 {P Q : Measure 𝒳} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    [NullSingletonClass (P.map (likelihoodRatio P Q))]
    (L : LossFamily (Fin 2)) (h0 : 1 < L.typeI 0) (h01 : L.typeI 0 < L.typeI 1) :
    ¬ ∃ δ : 𝒳 → Fin 2 → ℝ, IsStringentlyAdmissible P Q L δ := by
  rintro ⟨δ, hδ⟩
  have hδsafe := (isStringentlyAdmissible_iff.mp hδ).1
  have hδtf := (isSimpleTypeIRiskSafe_iff.mp hδsafe).1
  have hstep : ∀ i : Fin 2, ∃ κ : ℝ, 0 < κ ∧
      testPower (lrNPTest P Q κ 1) P = (L.typeI i)⁻¹ ∧ ∀ᵐ x ∂P, δ x i = lrNPTest P Q κ 1 x := by
    intro i
    have hα : (L.typeI i)⁻¹ ∈ Ioo (0 : ℝ) 1 := by
      fin_cases i <;> exact ⟨inv_pos.mpr (L.typeI_pos _), inv_lt_one_of_one_lt₀ (by simp; linarith)⟩
    obtain ⟨κ, hκ_pos, hpow⟩ := exists_lrNPTest_pos_threshold hPQ hQP hα
    let φ : 𝒳 → Fin 2 → ℝ := fun x b ↦ if b = i then lrNPTest P Q κ 1 x else 0
    have hnp := isRandomizedTest_lrNPTest P Q κ ⟨zero_le_one, le_rfl⟩
    have hφtf : IsTestFamily φ := isTestFamily_iff.mpr fun b ↦ by
      by_cases hb : b = i <;> [ (subst hb; simpa only [φ, ↓reduceIte] using hnp); simp [φ, hb] ]
    have hφe : ∀ x, eValueENNReal L φ x = ENNReal.ofReal (L.typeI i * lrNPTest P Q κ 1 x) := by
      intro x; rw [eValueENNReal_def]
      refine le_antisymm (iSup_le fun b ↦ ?_) (le_iSup_of_le i (by simp [φ]))
      by_cases hb : b = i <;> [ (subst hb; simp [φ]); simp [φ, hb] ]
    have hφsafe : IsSimpleTypeIRiskSafe P L φ := isSimpleTypeIRiskSafe_iff.mpr ⟨hφtf, by
      rw [show eValueENNReal L φ = fun x ↦ ENNReal.ofReal (L.typeI i * lrNPTest P Q κ 1 x) from
        funext hφe]
      exact (ENNReal.measurable_ofReal.comp (measurable_const.mul hnp.measurable)).aemeasurable, by
      rw [typeIRisk_def, lintegral_congr hφe,
        ← ofReal_integral_eq_lintegral_ofReal ((hnp.integrable P).const_mul _)
          (Eventually.of_forall fun x ↦ mul_nonneg (L.typeI_nonneg i) (hnp.nonneg x)),
        integral_const_mul, ← testPower_def, hpow, mul_inv_cancel₀ (L.typeI_ne_zero i),
        ENNReal.ofReal_one]⟩
    have hterm : ∀ b : Fin 2,
        Integrable (fun x ↦ expectedTypeIILoss L b (δ x b) - expectedTypeIILoss L b (φ x b)) Q :=
      fun b ↦ by
        simp_rw [expectedTypeIILoss_apply]
        exact (((integrable_const 1).sub (((isTestFamily_iff.mp hδtf) b).integrable Q)).const_mul
          _).sub (((integrable_const 1).sub (((isTestFamily_iff.mp hφtf) b).integrable Q)).const_mul
            _)
    have hi_le : ∫ x, (expectedTypeIILoss L i (δ x i) - expectedTypeIILoss L i (φ x i)) ∂Q ≤ 0 :=
      (integral_mono (hterm i) (integrable_finset_sup' Finset.univ_nonempty fun b _ ↦ hterm b)
        fun x ↦ Finset.le_sup' (fun b : Fin 2 ↦ expectedTypeIILoss L b (δ x b) -
          expectedTypeIILoss L b (φ x b)) (Finset.mem_univ i)).trans
        ((isStringentlyAdmissible_iff.mp hδ).2 φ hφsafe)
    rw [show (fun x ↦ expectedTypeIILoss L i (δ x i) - expectedTypeIILoss L i (φ x i)) =
        fun x ↦ L.typeII i * (lrNPTest P Q κ 1 x - δ x i) from
      funext fun x ↦ by simp only [expectedTypeIILoss_apply, φ, ↓reduceIte]; ring,
      integral_const_mul,
      integral_sub (hnp.integrable Q) (((isTestFamily_iff.mp hδtf) i).integrable Q),
      ← testPower_def, ← testPower_def] at hi_le
    obtain ⟨_, _, hoff⟩ := lrNPTest_ae_eq_off_tie hQP hκ_pos ⟨zero_le_one, le_rfl⟩
      ((isTestFamily_iff.mp hδtf) i) (hpow ▸ hδsafe.testPower_le_inv_typeI i)
      (by linarith [nonpos_of_mul_nonpos_right hi_le (L.typeII_pos i)])
    have hne : ∀ᵐ x ∂P, likelihoodRatio P Q x ≠ κ := ae_iff.mpr <| by
      simpa [ofPred_mem_eq] using show P {x | likelihoodRatio P Q x = κ} = 0 by
        change P (likelihoodRatio P Q ⁻¹' {κ}) = 0
        rw [← Measure.map_apply_of_aemeasurable (measurable_likelihoodRatio P Q).aemeasurable
          (measurableSet_singleton κ), measure_singleton]
    exact ⟨κ, hκ_pos, hpow, hoff.and hne |>.mono fun _ ⟨h1, h2⟩ ↦ h1 h2⟩
  obtain ⟨κ₀, _, hpow₀, hae₀⟩ := hstep 0; obtain ⟨κ₁, _, hpow₁, hae₁⟩ := hstep 1
  have hκ_lt : κ₀ < κ₁ := by
    by_contra hle; push Not at hle
    have hpow_le : testPower (lrNPTest P Q κ₀ 1) P ≤ testPower (lrNPTest P Q κ₁ 1) P := by
      rw [testPower_def, testPower_def]
      refine integral_mono ((isRandomizedTest_lrNPTest P Q κ₀ ⟨zero_le_one, le_rfl⟩).integrable P)
        ((isRandomizedTest_lrNPTest P Q κ₁ ⟨zero_le_one, le_rfl⟩).integrable P) fun x ↦ ?_
      rw [lrNPTest_one_apply, lrNPTest_one_apply]; split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (hle.trans h1) h2
      · exact zero_le_one
      · exact le_rfl
    rw [hpow₀, hpow₁] at hpow_le; linarith [inv_strictAnti₀ (L.typeI_pos 0) h01]
  let A₁ : Set 𝒳 := {x | κ₁ ≤ likelihoodRatio P Q x}
  let A₀ : Set 𝒳 := {x | κ₀ ≤ likelihoodRatio P Q x ∧ likelihoodRatio P Q x < κ₁}
  have hm := measurable_likelihoodRatio P Q
  have hA₁_m : MeasurableSet A₁ := measurableSet_le measurable_const hm
  have hA₀_m : MeasurableSet A₀ :=
    (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)
  have hdisj : Disjoint A₀ A₁ := disjoint_left.mpr fun _ h0 h1 ↦ not_le.mpr h0.2 h1
  have hP_A₁ : P.real A₁ = (L.typeI 1)⁻¹ := by
    rw [← hpow₁, show lrNPTest P Q κ₁ 1 = A₁.indicator (1 : 𝒳 → ℝ) from
      funext fun x ↦ by rw [lrNPTest_one_apply, Set.indicator_apply]; simp [A₁],
      testPower_indicator_one hA₁_m]
  have hP_union : P.real (A₀ ∪ A₁) = (L.typeI 0)⁻¹ := by
    have hunion : A₀ ∪ A₁ = {x | κ₀ ≤ likelihoodRatio P Q x} := by
      ext x; simp only [A₀, A₁, mem_union, mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.left (hκ_lt.le.trans ·), fun h ↦
        if h1 : κ₁ ≤ likelihoodRatio P Q x then Or.inr h1 else Or.inl ⟨h, lt_of_not_ge h1⟩⟩
    rw [← hpow₀, show lrNPTest P Q κ₀ 1 = (A₀ ∪ A₁).indicator (1 : 𝒳 → ℝ) from by
      rw [hunion]; ext x; rw [lrNPTest_one_apply, Set.indicator_apply]; simp,
      testPower_indicator_one (hA₀_m.union hA₁_m)]
  have hP_A₀ : P.real A₀ = (L.typeI 0)⁻¹ - (L.typeI 1)⁻¹ := by
    have := measureReal_union hdisj hA₁_m (μ := P); linarith
  let g : 𝒳 → ℝ := fun x ↦ A₁.indicator (fun _ ↦ L.typeI 1) x + A₀.indicator (fun _ ↦ L.typeI 0) x
  have hg_int : Integrable g P := ((integrable_const (L.typeI 1)).indicator hA₁_m).add
    ((integrable_const (L.typeI 0)).indicator hA₀_m)
  have hg_le : g ≤ᵐ[P] eValueOfTest L δ := by
    filter_upwards [hae₀, hae₁, hδsafe.ae_eValueENNReal_ne_top] with x hx₀ hx₁ hfin
    by_cases hxA₁ : x ∈ A₁
    · have hδ1 : δ x 1 = 1 := by
        rw [hx₁, lrNPTest_one_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hxA₁ h
      simpa [g, hxA₁, disjoint_right.mp hdisj hxA₁, hδ1] using mul_le_eValueOfTest hfin (1 : Fin 2)
    · by_cases hxA₀ : x ∈ A₀
      · have hδ0 : δ x 0 = 1 := by
          rw [hx₀, lrNPTest_one_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hxA₀.1 h
        simpa [g, hxA₁, hxA₀, hδ0] using mul_le_eValueOfTest hfin (0 : Fin 2)
      · simp only [g, indicator_of_notMem hxA₁, indicator_of_notMem hxA₀, add_zero]
        exact eValueOfTest_nonneg L δ x
  have hg_int_eq : ∫ x, g x ∂P = L.typeI 1 * P.real A₁ + L.typeI 0 * P.real A₀ := by
    dsimp only [g]
    rw [integral_add ((integrable_const _).indicator hA₁_m) ((integrable_const _).indicator hA₀_m),
      integral_indicator_const _ hA₁_m, integral_indicator_const _ hA₀_m, smul_eq_mul, smul_eq_mul,
      mul_comm (P.real A₁), mul_comm (P.real A₀)]
  have h1_lt : 1 < ∫ x, g x ∂P := by
    rw [hg_int_eq, hP_A₁, hP_A₀, mul_inv_cancel₀ (L.typeI_ne_zero 1)]
    nlinarith [L.typeI_pos 0, sub_pos.mpr (inv_strictAnti₀ (L.typeI_pos 0) h01)]
  have hE := hδsafe.isEVariable
  linarith [(integral_mono_ae hg_int hE.integrable hg_le).trans hE.integral_le_one]

end AppendixB1

end Papers.arxiv_2508_00770

end
