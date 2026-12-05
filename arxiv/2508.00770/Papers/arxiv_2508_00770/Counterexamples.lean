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

public import Papers.arxiv_2508_00770.ConstantAdmissibility
public import Papers.arxiv_2508_00770.NeymanPearson
public import Papers.arxiv_2508_00770.UniversalAdmissibility

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Counterexamples for Source Discrepancies and Non-Vacuity Witness

Explicit standard-Lean-axiom counterexamples for the compiled-source discrepancies in
`README.md#formalization-notes` (`arXiv:2508.00770`), plus a joint intended-domain non-vacuity
witness for the continuous post-hoc model:
- `counterexample_null_alt_all_reject`
- `counterexample_np_discrete_tie_nonconst_gamma`
- `counterexample_binary_np_plateau`
- `counterexample_decreasing_in_b_converse`, `counterexample_decreasing_in_b_converse_randomized`
- `counterexample_compatibility_nonclosed`, `counterexample_rao_blackwell_binary`
- `counterexample_inc_in_lr_discrete_tie`, `counterexample_atomless_PQ_atomic_LR`
- `nonvacuity_continuous_posthoc_model`
-/

public section

namespace Papers.arxiv_2508_00770

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

private def mkSingleLoss {l₀ l₁ : ℝ} (hl₀ : 0 < l₀) (hl₁ : 0 < l₁) : LossFamily Unit where
  typeI := fun _ ↦ l₀; typeII := fun _ ↦ l₁
  typeI_pos := fun _ ↦ hl₀; typeII_pos := fun _ ↦ hl₁; typeI_mono := fun _ _ _ ↦ le_rfl

private def mkPlateauLoss : LossFamily (Fin 2) where
  typeI := fun _ ↦ 2; typeII := fun _ ↦ 1
  typeI_pos := fun _ ↦ zero_lt_two; typeII_pos := fun _ ↦ zero_lt_one
  typeI_mono := fun _ _ _ ↦ le_rfl

private lemma ofReal_lincomb3 {a b c x y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ENNReal.ofReal a * ENNReal.ofReal x + ENNReal.ofReal b * ENNReal.ofReal y +
      ENNReal.ofReal c * ENNReal.ofReal z = ENNReal.ofReal (a * x + b * y + c * z) := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_add (mul_nonneg ha hx) (mul_nonneg hb hy),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)) (mul_nonneg hc hz)]

/-! ### Private continuous linear-density model on `[0, 1]` -/

private noncomputable def contP : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
private noncomputable def contQ : Measure ℝ := contP.withDensity (fun x ↦ ENNReal.ofReal (2 * x))

private lemma contP_apply_subset {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Icc 0 1) :
    contP s = volume s := by rw [contP, Measure.restrict_apply hs, inter_eq_left.mpr hsub]
private lemma contP_apply_Ici {a : ℝ} (ha : 0 ≤ a) : contP (Ici a) = ENNReal.ofReal (1 - a) := by
  rw [contP, Measure.restrict_apply measurableSet_Ici, show Ici a ∩ Icc 0 1 = Icc a 1 from by
    ext x; simp only [mem_inter_iff, mem_Ici, mem_Icc]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ha.trans h1, h2⟩⟩, Real.volume_Icc]

private lemma contP_isProb : IsProbabilityMeasure contP :=
  ⟨by rw [contP, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
private lemma contP_isAtomless : IsAtomless contP :=
  IsAtomless.restrict (μ := (volume : Measure ℝ)) measurableSet_Icc
private lemma contQ_ac_contP : contQ ≪ contP := withDensity_absolutelyContinuous contP _

private lemma contP_ac_withDensity {f : ℝ → ℝ} (hm : Measurable f) (hpos : ∀ᵐ x ∂contP, 0 < f x) :
    contP ≪ contP.withDensity (fun x ↦ ENNReal.ofReal (f x)) := fun s hs ↦ by
  let μ := contP.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have h0 : ∫⁻ x in toMeasurable μ s, ENNReal.ofReal (f x) ∂contP = 0 :=
    (withDensity_apply _ (measurableSet_toMeasurable μ s)).symm.trans
      ((measure_toMeasurable s).trans hs)
  have hae : ∀ᵐ x ∂contP.restrict (toMeasurable μ s), ENNReal.ofReal (f x) = 0 :=
    (lintegral_eq_zero_iff hm.ennreal_ofReal).mp h0
  rw [ae_restrict_iff' (measurableSet_toMeasurable μ s)] at hae
  have hnot : ∀ᵐ x ∂contP, x ∉ toMeasurable μ s := by
    filter_upwards [hae, hpos] with x h1 h2 hx; exact (ENNReal.ofReal_pos.mpr h2).ne' (h1 hx)
  exact measure_mono_null (subset_toMeasurable μ s) (by simpa [ae_iff] using hnot)

private lemma contQ_isProb : IsProbabilityMeasure contQ := ⟨by
  have := contP_isProb
  have hc : Continuous fun x : ℝ ↦ (2 : ℝ) * x := continuous_const.mul continuous_id
  have hint : Integrable (fun x : ℝ ↦ 2 * x) contP := hc.continuousOn.integrableOn_Icc
  rw [contQ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Icc
      fun _ hx ↦ by change (0 : ℝ) ≤ 2 * _; linarith [hx.1]),
    show ∫ x, (2 : ℝ) * x ∂contP = 1 from by
      rw [contP, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul, integral_id]; norm_num, ENNReal.ofReal_one]⟩

private lemma contP_ac_contQ : contP ≪ contQ := by
  have := contP_isAtomless
  refine contP_ac_withDensity (measurable_const_mul (2 : ℝ)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    show ∀ᵐ x ∂contP, x ≠ (0 : ℝ) by rw [ae_iff]; simp] with x hx h0
  linarith [lt_of_le_of_ne hx.1 (Ne.symm h0)]
private lemma contQ_isAtomless : IsAtomless contQ := by
  have := contP_isProb; have := contP_isAtomless; have := contQ_isProb
  exact IsAtomless.of_absolutelyContinuous contQ_ac_contP
private lemma cont_lr_ae : likelihoodRatio contP contQ =ᵐ[contP] fun x ↦ 2 * x := by
  have := contP_isProb
  filter_upwards [Measure.rnDeriv_withDensity contP (measurable_const_mul (2 : ℝ)).ennreal_ofReal,
    ae_restrict_mem measurableSet_Icc] with x hrx hx
  rw [likelihoodRatio_def, contQ, hrx, ENNReal.toReal_ofReal (by linarith [hx.1])]
private lemma cont_lr_nullSingleton :
    NullSingletonClass (contP.map (likelihoodRatio contP contQ)) := ⟨fun t ↦ by
  have := contP_isProb; have := contP_isAtomless
  rw [Measure.map_apply (measurable_likelihoodRatio contP contQ) (measurableSet_singleton t)]
  exact measure_mono_null (t := {t / 2} ∪ {x | likelihoodRatio contP contQ x ≠ 2 * x})
    (fun x hx ↦ by
      by_cases h : likelihoodRatio contP contQ x = 2 * x
      · left; simp only [mem_preimage, mem_singleton_iff] at hx ⊢; linarith
      · exact Or.inr h)
    (measure_union_null (IsAtomless.measure_singleton_eq_zero (measurableSet_singleton _))
      (ae_iff.mp cont_lr_ae))⟩
private lemma cont_np_ae :
    lrNPTest contP contQ 1 1 =ᵐ[contP] fun x ↦ if (1 / 2 : ℝ) ≤ x then 1 else 0 :=
  cont_lr_ae.mono fun _ hx ↦ by
    dsimp only at hx ⊢; rw [lrNPTest_one_apply, hx]; split_ifs <;> first | rfl | linarith
private lemma cont_ind_half_integral_P :
    ∫ x, (if (1 / 2 : ℝ) ≤ x then (1 : ℝ) else 0) ∂contP = 1 / 2 := by
  rw [show (fun x : ℝ ↦ if (1 / 2 : ℝ) ≤ x then (1 : ℝ) else 0) =
      (Ici (1 / 2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) by ext x; simp [indicator, mem_Ici],
    integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, contP_apply_Ici (by norm_num)]; norm_num
private lemma cont_plateau_size :
    testPower (lrNPTest contP contQ 1 1) contP = (mkPlateauLoss.typeI 0)⁻¹ := by
  rw [testPower_def, integral_congr_ae cont_np_ae, cont_ind_half_integral_P]; simp [mkPlateauLoss]

private lemma contQ_testPower {g : ℝ → ℝ} (_hg : IsRandomizedTest g) :
    testPower g contQ = ∫ x, (2 * x) * g x ∂contP := by
  rw [testPower_def, contQ, integral_withDensity_eq_integral_toReal_smul
    (measurable_const_mul (2 : ℝ)).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun _ hx ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (by linarith [hx.1])])

private lemma contP_integrable_mul_two_mul {g : ℝ → ℝ} (hg : IsRandomizedTest g) :
    Integrable (fun x ↦ (2 * x) * g x) contP := by
  have := contP_isProb
  exact Integrable.of_bound ((measurable_const_mul (2 : ℝ)).mul hg.measurable).aestronglyMeasurable
    2 ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hx.1]) (hg.nonneg x))]
      nlinarith [hx.2, hg.le_one x, hg.nonneg x])

/-! ### Private discrete 3-point model -/

private noncomputable def discP3 : Measure (Fin 3) :=
  ENNReal.ofReal (1 / 3) • Measure.dirac 0 + ENNReal.ofReal (1 / 3) • Measure.dirac 1 +
    ENNReal.ofReal (1 / 3) • Measure.dirac 2

private noncomputable def discQ3 : Measure (Fin 3) :=
  ENNReal.ofReal (2 / 3) • Measure.dirac 0 + ENNReal.ofReal (1 / 6) • Measure.dirac 1 +
    ENNReal.ofReal (1 / 6) • Measure.dirac 2

private lemma discP3_singleton (x : Fin 3) : discP3 {x} = ENNReal.ofReal (1 / 3) := by
  fin_cases x <;> simp [discP3]
private lemma discQ3_singleton (x : Fin 3) :
    discQ3 {x} = ENNReal.ofReal (if x = 0 then 2 / 3 else 1 / 6) := by
  fin_cases x <;> simp [discQ3]

private lemma fin3_prob {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    IsProbabilityMeasure (ENNReal.ofReal a • Measure.dirac (0 : Fin 3) +
      ENNReal.ofReal b • Measure.dirac 1 + ENNReal.ofReal c • Measure.dirac 2) := ⟨by
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, mul_one, ← ENNReal.ofReal_add ha hb,
    ← ENNReal.ofReal_add (add_nonneg ha hb) hc, h, ENNReal.ofReal_one]⟩

private lemma discP3_isProb : IsProbabilityMeasure discP3 :=
  fin3_prob (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private lemma discQ3_isProb : IsProbabilityMeasure discQ3 :=
  fin3_prob (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma discP3_lintegral (f : Fin 3 → ℝ≥0∞) : ∫⁻ x, f x ∂discP3 =
    ENNReal.ofReal (1 / 3) * f 0 + ENNReal.ofReal (1 / 3) * f 1 + ENNReal.ofReal (1 / 3) * f 2 := by
  simp [discP3, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
private lemma discQ3_lintegral (f : Fin 3 → ℝ≥0∞) : ∫⁻ x, f x ∂discQ3 =
    ENNReal.ofReal (2 / 3) * f 0 + ENNReal.ofReal (1 / 6) * f 1 + ENNReal.ofReal (1 / 6) * f 2 := by
  simp [discQ3, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]

private lemma discP3_integral (f : Fin 3 → ℝ) :
    ∫ x, f x ∂discP3 = (1 / 3) * f 0 + (1 / 3) * f 1 + (1 / 3) * f 2 := by
  have := discP3_isProb; rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
  simp only [measureReal_def, discP3_singleton, smul_eq_mul]; norm_num
private lemma discQ3_integral (f : Fin 3 → ℝ) :
    ∫ x, f x ∂discQ3 = (2 / 3) * f 0 + (1 / 6) * f 1 + (1 / 6) * f 2 := by
  have := discQ3_isProb; rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
  simp only [measureReal_def, discQ3_singleton, smul_eq_mul]; norm_num

private lemma discQ3_eq_withDensity :
    discQ3 = discP3.withDensity (fun x : Fin 3 ↦ ENNReal.ofReal (if x = 0 then 2 else 1 / 2)) :=
  Measure.ext fun s _ ↦ by
    rw [withDensity_apply _ MeasurableSet.of_discrete,
      ← lintegral_indicator MeasurableSet.of_discrete, discP3_lintegral]
    have hm0 : ENNReal.ofReal (1 / 3) * ENNReal.ofReal 2 = ENNReal.ofReal (2 / 3) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    have hm1 : ENNReal.ofReal (1 / 3) * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 6) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    simp only [discQ3, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    by_cases h0 : (0 : Fin 3) ∈ s <;> by_cases h1 : (1 : Fin 3) ∈ s <;>
      by_cases h2 : (2 : Fin 3) ∈ s <;>
      simp only [indicator, h0, h1, h2, Pi.one_apply, ite_true, ite_false,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, mul_one, mul_zero, hm0, hm1]

private lemma discQ3_ac_discP3 : discQ3 ≪ discP3 :=
  discQ3_eq_withDensity ▸ withDensity_absolutelyContinuous discP3 _
private lemma discP3_ac_discQ3 : discP3 ≪ discQ3 := fun s hs ↦ by
  have hs0 : s = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have hq0 := measure_mono_null (singleton_subset_iff.mpr hx) hs
    rw [discQ3_singleton] at hq0; fin_cases x <;> norm_num at hq0
  rw [hs0, measure_empty]

private lemma disc3_lr (x : Fin 3) :
    likelihoodRatio discP3 discQ3 x = if x = 0 then (2 : ℝ) else 1 / 2 := by
  have := discP3_isProb
  have hrn : discQ3.rnDeriv discP3 =ᵐ[discP3]
      fun y : Fin 3 ↦ ENNReal.ofReal (if y = 0 then 2 else 1 / 2) :=
    discQ3_eq_withDensity ▸ Measure.rnDeriv_withDensity discP3 Measurable.of_discrete
  have hpt : discQ3.rnDeriv discP3 x = ENNReal.ofReal (if x = 0 then 2 else 1 / 2) := by
    by_contra hne
    have h0 := measure_mono_null (singleton_subset_iff.mpr hne) (ae_iff.mp hrn)
    rw [discP3_singleton] at h0; norm_num at h0
  rw [likelihoodRatio_def, hpt]; fin_cases x <;> norm_num

/-- Counterexample to the second half of `eq:Q<<P` (`body.tex:402-405`): an admissible test family
can place positive rejection probability on a $Q$-null set $C$ when $\delta(x, b) = 1$ $Q$-a.s.,
since its type-II risk is already $0$ for every adversary $B$. -/
theorem counterexample_null_alt_all_reject :
    ∃ (P Q : Measure (Fin 2)) (L : LossFamily Unit) (δ : Fin 2 → Unit → ℝ) (C : Set (Fin 2)),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ HasLossGtOne L ∧
        (∀ Γ, IsGammaAdmissible {P} {Q} L Γ δ) ∧ MeasurableSet C ∧ Q C = 0 ∧
        ¬ (∀ᵐ x ∂P, x ∈ C → δ x () = 0) := by
  let P : Measure (Fin 2) :=
    ENNReal.ofReal (1 / 3) • Measure.dirac 0 + ENNReal.ofReal (2 / 3) • Measure.dirac 1
  let Q : Measure (Fin 2) := Measure.dirac 0
  let L : LossFamily Unit := mkSingleLoss zero_lt_two zero_lt_one
  let δ : Fin 2 → Unit → ℝ := fun x _ ↦ if x = 0 then 1 else 1 / 4
  have hPprob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, mul_one, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num : (0 : ℝ) ≤ 2 / 3)]; norm_num⟩
  have hδtf : IsTestFamily δ := isTestFamily_iff.mpr fun _ ↦
    isRandomizedTest_iff.mpr ⟨Measurable.of_discrete, fun x ↦ by fin_cases x <;> simp [δ]; norm_num⟩
  have hsafe : IsTypeIRiskSafe {P} L δ := by
    rw [← isSimpleTypeIRiskSafe_def, isSimpleTypeIRiskSafe_iff]
    refine ⟨hδtf, Measurable.of_discrete.aemeasurable, ?_⟩
    simp only [typeIRisk_def, P, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul, eValueENNReal_def, iSup_unique, L, mkSingleLoss, δ, ite_true, mul_one,
      show (1 : Fin 2) ≠ 0 by decide, ite_false,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 3),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 3 * 2)
        (by norm_num : (0 : ℝ) ≤ 2 / 3 * (2 * (1 / 4)))]; norm_num
  refine ⟨P, Q, L, δ, {1}, hPprob, inferInstance,
    hasLossGtOne_iff.mpr ⟨(), by simp [L, mkSingleLoss]⟩,
    fun Γ ↦ isGammaAdmissible_iff.mpr ⟨hsafe, ?_⟩, measurableSet_singleton 1, by simp [Q], ?_⟩
  · rintro ⟨φ, hstrict⟩
    obtain ⟨_, Q', hQ', B, _, hlt⟩ := isStrictlyPreferable_iff.mp hstrict
    rcases mem_singleton_iff.mp hQ' with rfl
    have h0 : typeIIRisk Q L δ B = 0 := by
      rw [typeIIRisk_def, lintegral_dirac]; simp [L, mkSingleLoss, δ]
    exact not_lt_of_ge zero_le (h0 ▸ hlt)
  · intro hae
    have h10 : P {1} = 0 := measure_mono_null (fun x hx ↦ by
      rcases mem_singleton_iff.mp hx with rfl; simp [δ]) (ae_iff.mp hae)
    simp [P] at h10; norm_num at h10

/-- Counterexample to `prop:np-decision-rules` (`body.tex:458-461`) for non-constant adversary
classes $\Gamma \supseteq \mathbf{C}$ in the presence of a positive-probability likelihood-ratio
tie set. -/
theorem counterexample_np_discrete_tie_nonconst_gamma :
    ∃ (P Q : Measure (Fin 3)) (L : LossFamily (Fin 2)) (Γ : Set (Fin 3 → Fin 2))
      (bStar : Fin 2) (κ γ : ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≪ Q ∧ Q ≪ P ∧ HasLossGtOne L ∧
        constAdversaries (Fin 3) (Fin 2) ⊆ Γ ∧ 0 < κ ∧ γ ∈ Icc (0 : ℝ) 1 ∧
        testPower (lrNPTest P Q κ γ) P = (L.typeI bStar)⁻¹ ∧
        ¬ IsGammaAdmissible {P} {Q} L Γ (npPostHocTest P Q L bStar κ γ) := by
  have := discP3_isProb; have := discQ3_isProb
  let L : LossFamily (Fin 2) :=
    { typeI := fun b ↦ if b = 0 then 2 else 4, typeII := fun b ↦ if b = 0 then 10 else 1
      typeI_pos := fun b ↦ by fin_cases b <;> norm_num
      typeII_pos := fun b ↦ by fin_cases b <;> norm_num
      typeI_mono := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all; norm_num }
  let B₀ : Fin 3 → Fin 2 := fun x ↦ if x = 1 then 0 else 1
  have hnp : ∀ x : Fin 3, lrNPTest discP3 discQ3 (1 / 2) (1 / 4) x =
      if x = 0 then (1 : ℝ) else 1 / 4 := fun x ↦ by
    rw [lrNPTest_apply, disc3_lr]; fin_cases x <;> norm_num
  have hsize : testPower (lrNPTest discP3 discQ3 (1 / 2) (1 / 4)) discP3 = (L.typeI 0)⁻¹ := by
    rw [testPower_def, discP3_integral]; simp only [hnp, L]; norm_num
  let δ := npPostHocTest discP3 discQ3 L 0 (1 / 2) (1 / 4)
  let φ : Fin 3 → Fin 2 → ℝ := fun x b ↦
    let v : ℝ := if x = 0 then 1 else if x = 1 then 1 / 2 else 0
    if b = 0 then v else v / 2
  have hφtf : IsTestFamily φ := isTestFamily_iff.mpr fun b ↦ isRandomizedTest_iff.mpr
    ⟨Measurable.of_discrete, fun x ↦ by fin_cases x <;> fin_cases b <;> simp [φ] <;> norm_num⟩
  have hφsafe : IsTypeIRiskSafe {discP3} L φ := by
    rw [← isSimpleTypeIRiskSafe_def, isSimpleTypeIRiskSafe_iff]
    refine ⟨hφtf, Measurable.of_discrete.aemeasurable, ?_⟩
    have hev : ∀ x : Fin 3, eValueENNReal L φ x =
        ENNReal.ofReal (if x = 0 then 2 else if x = 1 then 1 else 0) := fun x ↦ by
      rw [eValueENNReal_def]; fin_cases x <;> exact le_antisymm
        (iSup_le fun b ↦ ENNReal.ofReal_le_ofReal
          (by fin_cases b <;> simp only [L, φ] <;> norm_num))
        (le_iSup_of_le 0 (by simp [L, φ]))
    rw [typeIRisk_def, discP3_lintegral]
    simp only [hev, ite_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ite_false]
    rw [ofReal_lincomb3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) le_rfl]; norm_num
  have hδ_val : ∀ x b, δ x b =
      min 1 ((L.typeI 0 / L.typeI b) * (if x = 0 then (1 : ℝ) else 1 / 4)) := fun x b ↦ by
    rw [show δ x b = npPostHocTest discP3 discQ3 L 0 (1 / 2) (1 / 4) x b from rfl,
      npPostHocTest_apply_of_nonneg discP3 discQ3 L 0 (by norm_num), hnp]
  have hδtf : IsTestFamily δ := (isSimpleTypeIRiskSafe_iff.mp
    (isSimpleTypeIRiskSafe_npPostHocTest L 0 ⟨by norm_num, by norm_num⟩ hsize).1).1
  have hB0_lt : typeIIRisk discQ3 L φ B₀ < typeIIRisk discQ3 L δ B₀ := by
    have hnn : ∀ {ψ} (_ : IsTestFamily ψ) (x : Fin 3), 0 ≤ L.typeII (B₀ x) * (1 - ψ x (B₀ x)) :=
      fun hψ x ↦ mul_nonneg (L.typeII_pos _).le (sub_nonneg.mpr (hψ.le_one x (B₀ x)))
    rw [typeIIRisk_def, typeIIRisk_def, discQ3_lintegral, discQ3_lintegral,
      ofReal_lincomb3 (by norm_num) (by norm_num) (by norm_num)
        (hnn hφtf 0) (hnn hφtf 1) (hnn hφtf 2),
      ofReal_lincomb3 (by norm_num) (by norm_num) (by norm_num)
        (hnn hδtf 0) (hnn hδtf 1) (hnn hδtf 2)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by simp [hδ_val, L, B₀]; norm_num)).mpr ?_
    simp only [hδ_val, L, φ, B₀, show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, ite_true, ite_false]; norm_num
  refine ⟨discP3, discQ3, L, constAdversaries (Fin 3) (Fin 2) ∪ {B₀}, 0, 1 / 2, 1 / 4,
    discP3_isProb, discQ3_isProb, discP3_ac_discQ3, discQ3_ac_discP3,
    hasLossGtOne_iff.mpr ⟨0, by simp [L]⟩, subset_union_left, by norm_num,
    ⟨by norm_num, by norm_num⟩, hsize, fun hadm ↦ (isGammaAdmissible_iff.mp hadm).2
      ⟨φ, isStrictlyPreferable_iff.mpr ⟨isWeaklyPreferable_iff.mpr ⟨hφsafe, fun Q' hQ' B hB ↦ ?_⟩,
        discQ3, mem_singleton _, B₀, Or.inr (mem_singleton _), hB0_lt⟩⟩⟩
  rcases mem_singleton_iff.mp hQ' with rfl; rcases hB with hconst | hB0
  · obtain ⟨b, rfl⟩ := mem_constAdversaries_iff.mp hconst
    rw [typeIIRisk_const_le_iff discQ3 L hφtf hδtf b, testPower_def, testPower_def,
      discQ3_integral, discQ3_integral]
    fin_cases b <;> simp only [hδ_val, L, φ] <;> norm_num
  · rcases mem_singleton_iff.mp hB0 with rfl; exact hB0_lt.le

/-- Counterexample to `prop:binary-np-rules` (`body.tex:488-492`): when $L_b(0, 1)$ has a plateau,
the literal piecewise formula $\varphi(x, b) = \mathbf{1}\{b \le b^*\} \varphi^*(x)$ is strictly
dominated and not binary $\mathbf{C}$-admissible. -/
theorem counterexample_binary_np_plateau :
    ∃ (P Q : Measure ℝ) (L : LossFamily (Fin 2)) (bStar : Fin 2) (κ : ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ IsAtomless P ∧ IsAtomless Q ∧
        P ≪ Q ∧ Q ≪ P ∧ NullSingletonClass (P.map (likelihoodRatio P Q)) ∧ HasLossGtOne L ∧
        0 < κ ∧ testPower (lrNPTest P Q κ 1) P = (L.typeI bStar)⁻¹ ∧
        ¬ IsBinaryGammaAdmissible {P} {Q} L (constAdversaries ℝ (Fin 2))
          (fun x b ↦ if b ≤ bStar then lrNPTest P Q κ 1 x else 0) := by
  have := contP_isProb; have := contQ_isProb
  refine ⟨contP, contQ, mkPlateauLoss, 0, 1, contP_isProb, contQ_isProb, contP_isAtomless,
    contQ_isAtomless, contP_ac_contQ, contQ_ac_contP, cont_lr_nullSingleton,
    hasLossGtOne_iff.mpr ⟨0, by simp [mkPlateauLoss]⟩, zero_lt_one, cont_plateau_size, ?_⟩
  have hψ_eq : ∀ x b, npBinaryPostHocTest contP contQ mkPlateauLoss 0 1 x b =
      lrNPTest contP contQ 1 1 x := fun x b ↦ by
    rw [npBinaryPostHocTest_apply, binaryTestOfE_def, lrNPTest_one_apply]
    simp only [mkPlateauLoss]; split_ifs <;> first | rfl | norm_num at *
  refine not_isBinaryGammaAdmissible_of_ae_le_of_pos contP_ac_contQ contQ_ac_contP subset_rfl
    (isBinaryTestFamily_npBinaryPostHocTest contP contQ mkPlateauLoss 0 1)
    (isSimpleTypeIRiskSafe_npBinaryPostHocTest mkPlateauLoss 0 cont_plateau_size).1
    (Eventually.of_forall fun x b ↦ by
      rw [hψ_eq]; split_ifs
      · exact le_rfl
      · exact (isRandomizedTest_lrNPTest contP contQ 1 ⟨zero_le_one, le_rfl⟩).nonneg x) ⟨1, ?_⟩
  refine lt_of_lt_of_le (b := contP (Ici (1 / 2 : ℝ) \
      {x | lrNPTest contP contQ 1 1 x ≠ if (1 / 2 : ℝ) ≤ x then 1 else 0}))
    (by rw [measure_sdiff_null (ae_iff.mp cont_np_ae), contP_apply_Ici (by norm_num)]
        exact ENNReal.ofReal_pos.mpr (by norm_num))
    (measure_mono fun x ⟨hx1, hx2⟩ ↦ by
      have hnot : ¬ ((1 : Fin 2) ≤ 0) := by decide
      have hxeq : lrNPTest contP contQ 1 1 x = if (1 / 2 : ℝ) ≤ x then 1 else 0 := not_not.mp hx2
      simp only [mem_ofPred_eq, hnot, ite_false, hψ_eq, hxeq, mem_Ici.mp hx1, ite_true]
      exact zero_lt_one)

/-- Counterexample to the "only if" direction of `lem:decreasing_in_b` (`body.tex:517-520`) for
binary test families when $L_b(0, 1)$ has a plateau. -/
theorem counterexample_decreasing_in_b_converse :
    ∃ (P Q : Measure ℝ) (L : LossFamily (Fin 2)) (φ : ℝ → Fin 2 → ℝ) (b₁ b₂ : Fin 2),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ IsAtomless P ∧ IsAtomless Q ∧
        P ≪ Q ∧ Q ≪ P ∧ NullSingletonClass (P.map (likelihoodRatio P Q)) ∧ HasLossGtOne L ∧
        IsBinaryGammaAdmissible {P} {Q} L (constAdversaries ℝ (Fin 2)) φ ∧
        (∀ᵐ x ∂P, φ x b₁ ≤ φ x b₂) ∧ ¬ (b₂ ≤ b₁) := by
  have := contP_isProb; have := contQ_isProb
  exact ⟨contP, contQ, mkPlateauLoss, npBinaryPostHocTest contP contQ mkPlateauLoss 0 1, 0, 1,
    contP_isProb, contQ_isProb, contP_isAtomless, contQ_isAtomless, contP_ac_contQ, contQ_ac_contP,
    cont_lr_nullSingleton, hasLossGtOne_iff.mpr ⟨0, by simp [mkPlateauLoss]⟩,
    isBinaryGammaAdmissible_npBinaryPostHocTest contQ_ac_contP mkPlateauLoss subset_rfl 0
      zero_lt_one cont_plateau_size,
    Eventually.of_forall fun _ ↦ by
      simp [npBinaryPostHocTest_apply, binaryTestOfE_def, mkPlateauLoss], by decide⟩

/-- Counterexample to the "only if" direction of `lem:decreasing_in_b` (`body.tex:517-520`) for
randomized test families when $L_b(0, 1)$ has a plateau. -/
theorem counterexample_decreasing_in_b_converse_randomized :
    ∃ (P Q : Measure ℝ) (L : LossFamily (Fin 2)) (δ : ℝ → Fin 2 → ℝ) (b₁ b₂ : Fin 2),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ IsAtomless P ∧ IsAtomless Q ∧
        P ≪ Q ∧ Q ≪ P ∧ NullSingletonClass (P.map (likelihoodRatio P Q)) ∧ HasLossGtOne L ∧
        IsGammaAdmissible {P} {Q} L (constAdversaries ℝ (Fin 2)) δ ∧
        (∀ᵐ x ∂P, δ x b₁ ≤ δ x b₂) ∧ ¬ (b₂ ≤ b₁) := by
  have := contP_isProb; have := contQ_isProb
  exact ⟨contP, contQ, mkPlateauLoss, npPostHocTest contP contQ mkPlateauLoss 0 1 1, 0, 1,
    contP_isProb, contQ_isProb, contP_isAtomless, contQ_isAtomless, contP_ac_contQ, contQ_ac_contP,
    cont_lr_nullSingleton, hasLossGtOne_iff.mpr ⟨0, by simp [mkPlateauLoss]⟩,
    isGammaAdmissible_const_npPostHocTest contQ_ac_contP mkPlateauLoss 0 zero_lt_one
      ⟨zero_le_one, le_rfl⟩ cont_plateau_size,
    Eventually.of_forall fun _ ↦ by
      simp [npPostHocTest_apply, randomizedTestOfE_def, mkPlateauLoss], by decide⟩

/-- Counterexample showing that for a non-closed loss span $\mathcal{L} = (1, 2) \cup (2, \infty)$
satisfying `(C2)`, `binaryTestOfE L E` can be both $\mathbf{U}$-admissible and
$\mathbf{C}$-admissible while $E$ is sharp and left-closure compatible yet not compatible. -/
theorem counterexample_compatibility_nonclosed :
    let ℬ : Type := {y : ℝ // (1 < y ∧ y < 2) ∨ 2 < y}
    ∃ (P Q : Measure ℝ) (L : LossFamily ℬ) (E : ℝ → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ IsAtomless P ∧ IsAtomless Q ∧
        P ≪ Q ∧ Q ≪ P ∧ NullSingletonClass (P.map (likelihoodRatio P Q)) ∧
        SatisfiesC2 L ∧ IsSharpEVariable E P ∧ IsLeftClosureCompatible P L E ∧
        IsBinaryGammaAdmissible {P} {Q} L (allAdversaries ℝ ℬ) (binaryTestOfE L E) ∧
        IsBinaryGammaAdmissible {P} {Q} L (constAdversaries ℝ ℬ) (binaryTestOfE L E) ∧
        ¬ IsCompatible P L E := by
  intro ℬ
  have := contP_isProb; have := contQ_isProb; have := contP_isAtomless
  let L : LossFamily ℬ :=
    { typeI := fun b ↦ b.1, typeII := fun _ ↦ 1
      typeI_pos := fun b ↦ by rcases b.2 with ⟨h, _⟩ | h <;> linarith
      typeII_pos := fun _ ↦ zero_lt_one, typeI_mono := fun _ _ h ↦ h }
  let E : ℝ → ℝ := fun x ↦ if (1 / 2 : ℝ) ≤ x then 2 else 0
  have hEm : Measurable E := measurable_const.ite measurableSet_Ici measurable_const
  have hC2 : SatisfiesC2 L := by
    rw [satisfiesC2_def]
    refine ⟨1, zero_lt_one, fun y hy ↦ ?_, fun y hy ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
    · obtain ⟨b, rfl⟩ := mem_lossSpan_iff.mp hy
      rcases b.2 with ⟨h, _⟩ | h <;> exact le_of_lt (by linarith)
    · by_cases h1 : y = 1
      · let z : ℝ := 1 + min (ε / 2) (1 / 2)
        have hm : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
        refine ⟨z, mem_lossSpan_iff.mpr ⟨⟨z, Or.inl ⟨by linarith,
          by linarith [min_le_right (ε / 2) (1 / 2)]⟩⟩, rfl⟩, ?_⟩
        rw [h1, Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left (ε / 2) (1 / 2)]
      · by_cases h2 : y = 2
        · refine ⟨2 + ε / 2, mem_lossSpan_iff.mpr ⟨⟨2 + ε / 2, Or.inr (by linarith)⟩, rfl⟩, ?_⟩
          rw [h2, Real.dist_eq, abs_lt]; constructor <;> linarith
        · exact ⟨y, mem_lossSpan_iff.mpr ⟨⟨y, (lt_or_gt_of_ne h2).imp
            (fun h ↦ ⟨lt_of_le_of_ne hy (Ne.symm h1), h⟩) id⟩, rfl⟩, by simpa using hε⟩
  have hEint : Integrable E contP := Integrable.of_bound hEm.aestronglyMeasurable 2
    (Eventually.of_forall fun _ ↦ by dsimp [E]; split_ifs <;> norm_num)
  have hE_int_eq : ∫ x, E x ∂contP = 1 := by
    rw [show E = fun x ↦ 2 * (if (1 / 2 : ℝ) ≤ x then (1 : ℝ) else 0) by
      ext x; dsimp [E]; split_ifs <;> norm_num, integral_const_mul, cont_ind_half_integral_P]
    norm_num
  have hEsharp : IsSharpEVariable E contP := isSharpEVariable_iff.mpr ⟨isEVariable_iff.mpr
    ⟨hEint, Eventually.of_forall fun _ ↦ by dsimp [E]; split_ifs <;> norm_num, hE_int_eq.le⟩,
    hE_int_eq⟩
  have hEvar := (isSharpEVariable_iff.mp hEsharp).1
  have hleft : IsLeftClosureCompatible contP L E := by
    rw [isLeftClosureCompatible_def]
    refine Eventually.of_forall fun x ↦ mem_lossSpanLeftClosure_iff.mpr ?_
    by_cases hx : (1 / 2 : ℝ) ≤ x
    · simp only [E, hx, ite_true]
      exact ⟨by norm_num, Or.inr fun ε hε ↦
        ⟨⟨max (3 / 2) (2 - ε / 2), Or.inl ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
          max_lt (by norm_num) (by linarith)⟩⟩,
          lt_of_lt_of_le (by linarith) (le_max_right _ _), (max_lt (by norm_num) (by linarith)).le⟩⟩
    · simp only [E, hx, ite_false]; exact ⟨le_rfl, Or.inl trivial⟩
  have hadmU :=
    (isBinaryGammaAdmissible_all_binaryTestOfE_iff contP_ac_contQ contQ_ac_contP hC2 hEm hEvar).mpr
      ⟨hEsharp, hleft⟩
  have hadmC : IsBinaryGammaAdmissible {contP} {contQ} L (constAdversaries ℝ ℬ)
      (binaryTestOfE L E) := by
    let φ := binaryTestOfE L E
    have hφbin := isBinaryTestFamily_binaryTestOfE L hEm
    have hφsafe := isSimpleTypeIRiskSafe_binaryTestOfE L hEm hEvar
    refine isBinaryGammaAdmissible_iff_forall_weaklyPreferable.mpr
      ⟨hφbin, by rwa [← isSimpleTypeIRiskSafe_def], fun ψ hψbin hweak Q' hQ' B hB ↦ ?_⟩
    rcases mem_singleton_iff.mp hQ' with rfl; obtain ⟨b, rfl⟩ := mem_constAdversaries_iff.mp hB
    have hψsafe : IsSimpleTypeIRiskSafe contP L ψ := by
      rw [isSimpleTypeIRiskSafe_def]; exact (isWeaklyPreferable_iff.mp hweak).1
    have hψtf := hψbin.isTestFamily
    have hEψ_ge : E ≤ᵐ[contP] eValueOfTest L ψ := by
      have hstrip : ∀ k : ℕ, ∀ᵐ x ∂contP, x ∈ Icc (1 / 2 + 1 / ((k : ℝ) + 1)) 1 →
          (2 : ℝ) ≤ eValueOfTest L ψ x := fun k ↦ by
        let ε : ℝ := 1 / ((k : ℝ) + 1); have hε : 0 < ε := by positivity
        let S : Set ℝ := Icc (1 / 2 + ε) 1
        let f : ℝ → ℝ := fun x ↦ max (2 - eValueOfTest L ψ x) 0
        have hf_int : IntegrableOn f S contP :=
          (((integrable_const (2 : ℝ)).sub hψsafe.isEVariable.integrable).sup
            (integrable_const 0)).integrableOn
        have hf_nn : 0 ≤ᵐ[contP.restrict S] f := Eventually.of_forall fun _ ↦ le_max_right _ _
        have hf_le_zero : ∫ x in S, f x ∂contP ≤ 0 := by
          refine le_of_forall_pos_le_add fun δ hδ ↦ ?_; rw [zero_add]
          let η : ℝ := min (1 / 2) (min (δ / 2) (δ * ε / 2))
          have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
          have hη_le : η ≤ 1 / 2 ∧ η ≤ δ / 2 ∧ η ≤ δ * ε / 2 :=
            ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
              (min_le_right _ _).trans (min_le_right _ _)⟩
          let bn : ℬ := ⟨2 - η, Or.inl ⟨by linarith, by linarith⟩⟩
          have hφn_eq : ∀ x, φ x bn = if (1 / 2 : ℝ) ≤ x then 1 else 0 := fun x ↦ by
            rw [show φ x bn = if L.typeI bn ≤ E x then 1 else 0 from binaryTestOfE_def L E x bn]
            have hlt2 : bn.1 < 2 := by simp only [bn]; linarith
            by_cases hx : (1 / 2 : ℝ) ≤ x
            · simp only [E, L, hx, ite_true, hlt2.le]
            · simp only [E, L, hx, ite_false, not_le.mpr (L.typeI_pos bn)]
          have hQ_le := (typeIIRisk_const_le_iff contQ L hψtf hφbin.isTestFamily bn).mp
            ((isWeaklyPreferable_iff.mp hweak).2 contQ (mem_singleton _) _
              (const_mem_constAdversaries bn))
          have hP_le : testPower (fun x ↦ ψ x bn) contP ≤ (bn.1)⁻¹ :=
            hψsafe.testPower_le_inv_typeI bn
          let h : ℝ → ℝ := fun x ↦ (2 * x - 1) * (φ x bn - ψ x bn)
          have hh_nn : 0 ≤ᵐ[contP] h := Eventually.of_forall fun x ↦ by
            change (0 : ℝ) ≤ (2 * x - 1) * (φ x bn - ψ x bn); rw [hφn_eq x]
            split_ifs with hx
            · exact mul_nonneg (by linarith) (sub_nonneg.mpr (hψtf.le_one x bn))
            · nlinarith [hψtf.nonneg x bn]
          have hφn_rt := (isTestFamily_iff.mp hφbin.isTestFamily) bn
          have hψn_rt := (isTestFamily_iff.mp hψtf) bn
          have h1 := contP_integrable_mul_two_mul hφn_rt
          have h2 := contP_integrable_mul_two_mul hψn_rt
          have h3 := hφn_rt.integrable contP; have h4 := hψn_rt.integrable contP
          have h12 : Integrable (fun x ↦ (2 * x) * φ x bn - (2 * x) * ψ x bn) contP := h1.sub h2
          have h34 : Integrable (fun x ↦ φ x bn - ψ x bn) contP := h3.sub h4
          have hrew : h = fun x ↦ ((2 * x) * φ x bn - (2 * x) * ψ x bn) - (φ x bn - ψ x bn) := by
            ext x; simp only [h]; ring
          have hh_int : Integrable h contP := hrew ▸ h12.sub h34
          have hh_le : ∫ x, h x ∂contP ≤ (bn.1)⁻¹ - 1 / 2 := by
            have hφP : testPower (fun x ↦ φ x bn) contP = 1 / 2 := by
              rw [testPower_def]; simp_rw [hφn_eq]; exact cont_ind_half_integral_P
            rw [hrew, integral_sub h12 h34, integral_sub h1 h2, integral_sub h3 h4,
              ← contQ_testPower hφn_rt, ← contQ_testPower hψn_rt, ← testPower_def, ← testPower_def]
            linarith
          have hS_le : 2 * ∫ x in S, (1 - ψ x bn) ∂contP ≤ ε⁻¹ * ((bn.1)⁻¹ - 1 / 2) := by
            have hmul_le : ∫ x in S, (2 * ε) * (1 - ψ x bn) ∂contP ≤ ∫ x in S, h x ∂contP :=
              setIntegral_mono_on (((integrable_const 1).sub h4).const_mul _).integrableOn
                hh_int.integrableOn measurableSet_Icc fun x hx ↦ by
                  simp only [h, hφn_eq x, show (1 / 2 : ℝ) ≤ x by linarith [hx.1], ite_true]
                  exact mul_le_mul_of_nonneg_right (by linarith [hx.1])
                    (sub_nonneg.mpr (hψtf.le_one x bn))
            rw [integral_const_mul] at hmul_le
            have hle' := hmul_le.trans ((setIntegral_le_integral hh_int hh_nn).trans hh_le)
            rw [show 2 * ∫ x in S, (1 - ψ x bn) ∂contP =
              ε⁻¹ * ((2 * ε) * ∫ x in S, (1 - ψ x bn) ∂contP) by field_simp]
            exact mul_le_mul_of_nonneg_left hle' (by positivity)
          have hc_int : IntegrableOn (fun _ : ℝ ↦ 2 - bn.1) S contP :=
            integrableOn_const (hs := measure_ne_top contP S)
          have hr_int : IntegrableOn (fun x : ℝ ↦ 2 * (1 - ψ x bn)) S contP :=
            (((integrable_const 1).sub h4).const_mul 2).integrableOn
          have hbound : ∫ x in S, f x ∂contP ≤
              ∫ x in S, ((2 - bn.1) + 2 * (1 - ψ x bn)) ∂contP :=
            integral_mono_ae hf_int (hc_int.add hr_int)
              ((ae_restrict_of_ae hψsafe.ae_eValueENNReal_ne_top).mono fun x hxf ↦ by
                have := mul_le_eValueOfTest hxf bn; have := hψtf.le_one x bn
                exact max_le (by nlinarith) (by nlinarith))
          rw [integral_add hc_int hr_int, setIntegral_const, smul_eq_mul,
            integral_const_mul] at hbound
          have hPS : contP.real S ≤ 1 :=
            (measureReal_mono (subset_univ S)).trans_eq (probReal_univ (μ := contP))
          have hinv_le : (bn.1)⁻¹ - 1 / 2 ≤ η / 2 := by
            have hbn32 : (3 / 2 : ℝ) ≤ bn.1 := by simp only [bn]; linarith
            rw [show (bn.1)⁻¹ - 1 / 2 = η / (2 * bn.1) by
              simp only [bn]; field_simp [show (2 : ℝ) - η ≠ 0 by linarith]; ring,
              div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
          have hterm2 : ε⁻¹ * ((bn.1)⁻¹ - 1 / 2) ≤ δ / 2 :=
            (mul_le_mul_of_nonneg_left (hinv_le.trans (show η / 2 ≤ δ * ε / 4 by linarith))
              (inv_nonneg.mpr hε.le)).trans
              (by rw [show ε⁻¹ * (δ * ε / 4) = δ / 4 by field_simp]; linarith)
          have h2m : 2 - bn.1 = η := by simp [bn]
          nlinarith
        have hfae := (integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp
          (le_antisymm hf_le_zero (integral_nonneg_of_ae hf_nn))
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hfae
        exact hfae.mono fun x hx hxS ↦ by
          have h0 : max (2 - eValueOfTest L ψ x) 0 = 0 := hx hxS
          linarith [le_max_left (2 - eValueOfTest L ψ x) 0]
      filter_upwards [ae_all_iff.mpr hstrip, show ∀ᵐ x ∂contP, x ≠ (1 / 2 : ℝ) by rw [ae_iff]; simp,
        ae_restrict_mem measurableSet_Icc] with x hx hne hIcc
      by_cases h12 : (1 / 2 : ℝ) ≤ x
      · simp only [E, h12, ite_true]
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_le_of_ne h12 (Ne.symm hne)))
        exact hx k ⟨by linarith, hIcc.2⟩
      · simp only [E, h12, ite_false]; exact eValueOfTest_nonneg L ψ x
    have hEψ_eq : E =ᵐ[contP] eValueOfTest L ψ := by
      have hnn : 0 ≤ᵐ[contP] fun x ↦ eValueOfTest L ψ x - E x :=
        hEψ_ge.mono fun _ hx ↦ sub_nonneg.mpr hx
      have hle0 : ∫ x, (eValueOfTest L ψ x - E x) ∂contP ≤ 0 := by
        rw [integral_sub hψsafe.isEVariable.integrable hEint, hE_int_eq]
        linarith [hψsafe.isEVariable.integral_le_one]
      exact ((integral_eq_zero_iff_of_nonneg_ae hnn (hψsafe.isEVariable.integrable.sub hEint)).mp
        (le_antisymm hle0 (integral_nonneg_of_ae hnn))).mono fun _ hx ↦ (sub_eq_zero.mp hx).symm
    have hψ_le_φ : ∀ᵐ x ∂contP, ψ x b ≤ φ x b := by
      filter_upwards [hEψ_eq, hψsafe.ae_eValueENNReal_ne_top] with x hxE hxf
      rw [show φ x b = if L.typeI b ≤ E x then 1 else 0 from binaryTestOfE_def L E x b]
      rcases hψbin.zero_or_one x b with h0 | h1
      · rw [h0]; split_ifs <;> norm_num
      · rw [h1]; have := mul_le_eValueOfTest hxf b; rw [h1, mul_one, ← hxE] at this; simp [this]
    exact le_antisymm
      ((isWeaklyPreferable_iff.mp hweak).2 contQ (mem_singleton _) _ (const_mem_constAdversaries b))
      ((typeIIRisk_const_le_iff contQ L hφbin.isTestFamily hψtf b).mpr (by
        rw [testPower_def, testPower_def]
        exact integral_mono_ae ((isTestFamily_iff.mp hψtf b).integrable contQ)
          ((isTestFamily_iff.mp hφbin.isTestFamily b).integrable contQ)
          (contQ_ac_contP.ae_le hψ_le_φ)))
  have hnotcompat : ¬ IsCompatible contP L E := by
    rw [isCompatible_def]; intro hc
    have h0 : contP (Ici (1 / 2 : ℝ)) = 0 := measure_mono_null (fun x hx ↦ by
      simp only [mem_ofPred_eq, E, mem_Ici.mp hx, ite_true, mem_union, mem_singleton_iff,
        mem_lossSpan_iff]
      rintro (⟨b, hb⟩ | h0)
      · rcases b.2 with ⟨_, hlt⟩ | hgt <;> linarith
      · norm_num at h0) (ae_iff.mp hc)
    rw [contP_apply_Ici (by norm_num)] at h0; norm_num at h0
  exact ⟨contP, contQ, L, E, contP_isProb, contQ_isProb, contP_isAtomless, contQ_isAtomless,
    contP_ac_contQ, contQ_ac_contP, cont_lr_nullSingleton, hC2, hEsharp, hleft, hadmU, hadmC,
    hnotcompat⟩

/-- Counterexample to the binary claim in `prop:rao-blackwell` (`body.tex:753-776`): conditioning a
sharp compatible e-variable on a sufficient statistic can strictly reduce the power of the induced
binary post-hoc test (because $e \mapsto \mathbf{1}\{e \ge c\}$ is not concave), even on a
continuous model with atomless $P, Q$ and atomless likelihood ratio. -/
theorem counterexample_rao_blackwell_binary :
    ∃ (P Q : Measure (ℝ × ℝ)) (T : ℝ × ℝ → ℝ) (L : LossFamily Unit) (E : ℝ × ℝ → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ IsAtomless P ∧ IsAtomless Q ∧
        P ≪ Q ∧ Q ≪ P ∧ NullSingletonClass (P.map (likelihoodRatio P Q)) ∧ HasLossGtOne L ∧
        IsSufficientStatistic P Q T ∧ IsSharpEVariable E P ∧ IsCompatible P L E ∧
        ¬ IsWeaklyPreferable {P} {Q} L (constAdversaries (ℝ × ℝ) Unit)
          (binaryTestOfE L (raoBlackwellEValue P T E)) (binaryTestOfE L E) := by
  have := contP_isProb; have := contQ_isProb; have := contP_isAtomless
  let P : Measure (ℝ × ℝ) := contP.prod contP; let Q : Measure (ℝ × ℝ) := contQ.prod contP
  let T : ℝ × ℝ → ℝ := Prod.fst; let L : LossFamily Unit := mkSingleLoss zero_lt_two zero_lt_one
  let E : ℝ × ℝ → ℝ := fun p ↦ if (1 / 2 : ℝ) ≤ p.2 then 2 else 0
  have hPQ : P ≪ Q := contP_ac_contQ.prod Measure.AbsolutelyContinuous.rfl
  have hQP : Q ≪ P := contQ_ac_contP.prod Measure.AbsolutelyContinuous.rfl
  have hP_atomless : IsAtomless P := (isAtomless_iff_nullSingletonClass (μ := P)).mpr ⟨fun p ↦ by
    rw [show ({p} : Set (ℝ × ℝ)) = {p.1} ×ˢ {p.2} by ext ⟨x, y⟩; simp [Prod.ext_iff],
      show P ({p.1} ×ˢ {p.2}) = (contP.prod contP) ({p.1} ×ˢ {p.2}) from rfl, Measure.prod_prod,
      IsAtomless.measure_singleton_eq_zero (measurableSet_singleton p.1), zero_mul]⟩
  have hQ_atomless : IsAtomless Q := IsAtomless.of_absolutelyContinuous hQP
  have hQ_wd : Q = P.withDensity (fun p ↦ ENNReal.ofReal (2 * p.1)) := Measure.ext fun s hs ↦ by
    have hd : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (2 * p.1)) :=
      ((measurable_const_mul (2 : ℝ)).comp measurable_fst).ennreal_ofReal
    rw [withDensity_apply _ hs, ← lintegral_indicator hs,
      lintegral_prod _ (hd.indicator hs).aemeasurable,
      show Q s = (contQ.prod contP) s from rfl, Measure.prod_apply hs, contQ,
      lintegral_withDensity_eq_lintegral_mul _
        (measurable_const_mul (2 : ℝ)).ennreal_ofReal (measurable_measure_prodMk_left hs)]
    refine lintegral_congr fun x ↦ ?_; simp only [Pi.mul_apply]
    simp_rw [show ∀ y, s.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (2 * p.1)) (x, y) =
      ENNReal.ofReal (2 * x) * (Prod.mk x ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) y from fun y ↦ by
        by_cases hxy : (x, y) ∈ s <;> simp [indicator, hxy]]
    rw [lintegral_const_mul _ (measurable_const.indicator (measurable_prodMk_left hs)),
      lintegral_indicator (measurable_prodMk_left hs), setLIntegral_one]
  have hlr : likelihoodRatio P Q =ᵐ[P] fun p ↦ 2 * p.1 := by
    have hrn : Q.rnDeriv P =ᵐ[P] fun p ↦ ENNReal.ofReal (2 * p.1) := hQ_wd ▸
      Measure.rnDeriv_withDensity P
        ((measurable_const_mul (2 : ℝ)).comp measurable_fst).ennreal_ofReal
    have hfst : ∀ᵐ p ∂P, p.1 ∈ Icc (0 : ℝ) 1 := by
      have h0 : contP {x | x ∉ Icc (0 : ℝ) 1} = 0 := ae_iff.mp (ae_restrict_mem measurableSet_Icc)
      rw [ae_iff, show {p : ℝ × ℝ | p.1 ∉ Icc (0 : ℝ) 1} = {x | x ∉ Icc (0 : ℝ) 1} ×ˢ univ from
        by ext ⟨x, y⟩; simp, show P _ = (contP.prod contP) _ from rfl, Measure.prod_prod, h0,
        zero_mul]
    filter_upwards [hrn, hfst] with p hrp hp
    rw [likelihoodRatio_def, hrp, ENNReal.toReal_ofReal (by linarith [hp.1])]
  have hlr_null : NullSingletonClass (P.map (likelihoodRatio P Q)) := ⟨fun t ↦ by
    rw [Measure.map_apply (measurable_likelihoodRatio P Q) (measurableSet_singleton t)]
    refine measure_mono_null
      (t := ({t / 2} ×ˢ (univ : Set ℝ)) ∪ {p | likelihoodRatio P Q p ≠ 2 * p.1}) (fun p hp ↦ by
        by_cases h : likelihoodRatio P Q p = 2 * p.1
        · left; simp only [mem_preimage, mem_singleton_iff] at hp
          exact ⟨by simp only [mem_singleton_iff]; linarith, trivial⟩
        · exact Or.inr h)
      (measure_union_null ?_ (ae_iff.mp hlr))
    rw [show P ({t / 2} ×ˢ univ) = (contP.prod contP) ({t / 2} ×ˢ univ) from rfl,
      Measure.prod_prod, IsAtomless.measure_singleton_eq_zero (measurableSet_singleton _),
      zero_mul]⟩
  have hsuff : IsSufficientStatistic P Q T := isSufficientStatistic_iff.mpr
    ⟨measurable_fst, fun x ↦ 2 * x, measurable_const_mul (2 : ℝ), hlr⟩
  have hEm : Measurable E :=
    measurable_const.ite (measurableSet_Ici.preimage measurable_snd) measurable_const
  have hEint : Integrable E P := Integrable.of_bound hEm.aestronglyMeasurable 2
    (Eventually.of_forall fun _ ↦ by dsimp [E]; split_ifs <;> norm_num)
  have hE_slice : ∀ x : ℝ, ∫ y, E (x, y) ∂contP = 1 := fun _ ↦ by
    dsimp only [E]
    rw [show (fun y ↦ if (1 / 2 : ℝ) ≤ y then (2 : ℝ) else 0) =
      fun y ↦ 2 * (if (1 / 2 : ℝ) ≤ y then (1 : ℝ) else 0) by ext y; split_ifs <;> norm_num,
      integral_const_mul, cont_ind_half_integral_P]; norm_num
  have hE_int : ∫ p, E p ∂P = 1 := by
    rw [show P = contP.prod contP from rfl, integral_prod E hEint]; simp_rw [hE_slice]; simp
  have hEsharp : IsSharpEVariable E P := isSharpEVariable_iff.mpr ⟨isEVariable_iff.mpr
    ⟨hEint, Eventually.of_forall fun _ ↦ by dsimp [E]; split_ifs <;> norm_num, hE_int.le⟩, hE_int⟩
  have hEcompat : IsCompatible P L E := isCompatible_iff.mpr (Eventually.of_forall fun p ↦ by
    dsimp only [E]; split_ifs
    · exact Or.inl (mem_lossSpan_iff.mpr ⟨(), by simp [L, mkSingleLoss]⟩)
    · exact Or.inr rfl)
  have hcond : P[E | MeasurableSpace.comap T inferInstance] =ᵐ[P] fun _ ↦ (1 : ℝ) :=
    (ae_eq_condExp_of_forall_setIntegral_eq (m := MeasurableSpace.comap T inferInstance)
      measurable_fst.comap_le hEint (fun _ _ _ ↦ integrableOn_const) (fun s hs _ ↦ by
        rcases hs with ⟨A, _, rfl⟩
        have hrest : P.restrict (A ×ˢ univ) = (contP.restrict A).prod contP :=
          (Measure.prod_restrict A univ).symm.trans (by rw [Measure.restrict_univ])
        rw [show T ⁻¹' A = A ×ˢ univ by ext ⟨x, y⟩; simp [T], setIntegral_const, smul_eq_mul,
          mul_one, measureReal_def, show P (A ×ˢ univ) = (contP.prod contP) (A ×ˢ univ) from rfl,
          Measure.prod_prod, measure_univ, mul_one, hrest,
          integral_prod E (hEint.mono_measure (hrest ▸ Measure.restrict_le_self))]
        simp_rw [hE_slice]
        rw [integral_const, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ])
      aestronglyMeasurable_const).symm
  have hrb : raoBlackwellEValue P T E =ᵐ[P] fun _ ↦ (1 : ℝ) :=
    (raoBlackwellEValue_ae_eq_condExp (Eventually.of_forall fun _ ↦ by
      dsimp [E]; split_ifs <;> norm_num)).trans hcond
  refine ⟨P, Q, T, L, E, inferInstance, inferInstance, hP_atomless, hQ_atomless, hPQ, hQP,
    hlr_null, hasLossGtOne_iff.mpr ⟨(), by simp [L, mkSingleLoss]⟩, hsuff, hEsharp, hEcompat,
    fun hweak ↦ ?_⟩
  have htf1 := (isBinaryTestFamily_binaryTestOfE L
    (measurable_raoBlackwellEValue (P := P) measurable_fst E)).isTestFamily
  have htf2 := (isBinaryTestFamily_binaryTestOfE L hEm).isTestFamily
  have hpow_le := (typeIIRisk_const_le_iff Q L htf1 htf2 ()).mp
    ((isWeaklyPreferable_iff.mp hweak).2 Q (mem_singleton _) _ (const_mem_constAdversaries ()))
  have hpow1 : testPower (fun p ↦ binaryTestOfE L (raoBlackwellEValue P T E) p ()) Q = 0 := by
    have h0 : (fun p ↦ binaryTestOfE L (raoBlackwellEValue P T E) p ()) =ᵐ[Q] fun _ ↦ (0 : ℝ) :=
      (hQP.ae_eq hrb).mono fun p hp ↦ by
        dsimp only at hp ⊢; rw [binaryTestOfE_def, hp]; simp [L, mkSingleLoss]
    rw [testPower_def, integral_congr_ae h0, integral_zero]
  have hpow2 : testPower (fun p ↦ binaryTestOfE L E p ()) Q = 1 / 2 := by
    have hbin_eq : (fun p ↦ binaryTestOfE L E p ()) =
        fun p ↦ if (1 / 2 : ℝ) ≤ p.2 then (1 : ℝ) else 0 := by
      ext p; rw [binaryTestOfE_def]
      by_cases hp : (1 / 2 : ℝ) ≤ p.2 <;>
        simp only [E, L, mkSingleLoss, hp, ite_true, ite_false] <;> norm_num
    rw [testPower_def, hbin_eq, show Q = contQ.prod contP from rfl, integral_prod]
    · simp_rw [cont_ind_half_integral_P]; simp
    · exact ((isTestFamily_iff.mp htf2 ()).integrable Q).congr
        (Eventually.of_forall fun p ↦ congrFun hbin_eq p)
  linarith

/-- Counterexample to `lem:inc-in-lr` (`body.tex:827-830`) on a discrete space with a
likelihood-ratio tie set: a $\mathbf{C}$-admissible test can assign distinct rejection
probabilities on two positive-probability points with the same likelihood ratio. -/
theorem counterexample_inc_in_lr_discrete_tie :
    ∃ (P Q : Measure (Fin 3)) (L : LossFamily Unit) (δ : Fin 3 → Unit → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≪ Q ∧ Q ≪ P ∧ HasLossGtOne L ∧
        IsGammaAdmissible {P} {Q} L (constAdversaries (Fin 3) Unit) δ ∧
        ¬ IsIncreasingInLR P Q (eValueOfTest L δ) := by
  have := discP3_isProb; have := discQ3_isProb
  let L : LossFamily Unit := mkSingleLoss (by norm_num : (0 : ℝ) < 3 / 2) zero_lt_one
  let δ : Fin 3 → Unit → ℝ := fun x _ ↦ if x = 2 then 0 else 1
  have hδtf : IsTestFamily δ := isTestFamily_iff.mpr fun _ ↦
    isRandomizedTest_iff.mpr ⟨Measurable.of_discrete, fun x ↦ by fin_cases x <;> simp [δ]⟩
  have hδsafe : IsTypeIRiskSafe {discP3} L δ := by
    rw [← isSimpleTypeIRiskSafe_def, isSimpleTypeIRiskSafe_iff]
    refine ⟨hδtf, Measurable.of_discrete.aemeasurable, ?_⟩
    simp only [typeIRisk_def, discP3_lintegral, eValueENNReal_def, iSup_unique, L, mkSingleLoss, δ,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ite_true, ite_false]
    rw [ofReal_lincomb3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hadm : IsGammaAdmissible {discP3} {discQ3} L (constAdversaries (Fin 3) Unit) δ := by
    refine isGammaAdmissible_iff_forall_weaklyPreferable.mpr ⟨hδsafe, fun φ hweak Q' hQ' B hB ↦ ?_⟩
    rcases mem_singleton_iff.mp hQ' with rfl; obtain ⟨b, rfl⟩ := mem_constAdversaries_iff.mp hB
    have hφsafe : IsSimpleTypeIRiskSafe discP3 L φ := by
      rw [isSimpleTypeIRiskSafe_def]; exact (isWeaklyPreferable_iff.mp hweak).1
    have hφtf := (isSimpleTypeIRiskSafe_iff.mp hφsafe).1
    have hPφ : testPower (fun x ↦ φ x ()) discP3 ≤ 2 / 3 := by
      have h := hφsafe.testPower_le_inv_typeI (); simp only [L, mkSingleLoss] at h; linarith
    rw [testPower_def, discP3_integral] at hPφ
    exact le_antisymm
      ((isWeaklyPreferable_iff.mp hweak).2 discQ3 (mem_singleton _) _
        (const_mem_constAdversaries ()))
      ((typeIIRisk_const_le_iff discQ3 L hδtf hφtf ()).mpr (by
        rw [testPower_def, testPower_def, discQ3_integral, discQ3_integral]
        have h0 := hφtf.le_one 0 (); simp only [δ]; norm_num; linarith))
  have hnotinc : ¬ IsIncreasingInLR discP3 discQ3 (eValueOfTest L δ) := by
    rw [isIncreasingInLR_def]; rintro ⟨S, _, hS0, hmono⟩
    have hmem : ∀ x : Fin 3, x ∈ S := fun x ↦ by
      by_contra hx; have h0 := measure_mono_null (singleton_subset_iff.mpr hx) hS0
      rw [discP3_singleton] at h0; norm_num at h0
    have hle := hmono 1 (hmem 1) 2 (hmem 2) (by rw [disc3_lr, disc3_lr]; norm_num)
    simp only [eValueOfTest_def, eValueENNReal_def, iSup_unique, L, mkSingleLoss, δ] at hle
    norm_num at hle
  exact ⟨discP3, discQ3, L, δ, discP3_isProb, discQ3_isProb, discP3_ac_discQ3, discQ3_ac_discP3,
    hasLossGtOne_iff.mpr ⟨(), by simp [L, mkSingleLoss]; norm_num⟩, hadm, hnotinc⟩

/-- Counterexample showing that atomless $P$ and $Q$ with $P \ll Q \ll P$ are insufficient for
LR-monotonicity of binary $\mathbf{C}$-admissible tests when $dQ/dP$ has an atom. -/
theorem counterexample_atomless_PQ_atomic_LR :
    ∃ (P Q : Measure ℝ) (L : LossFamily Unit) (φ : ℝ → Unit → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ IsAtomless P ∧ IsAtomless Q ∧
        P ≪ Q ∧ Q ≪ P ∧ HasLossGtOne L ∧
        IsBinaryGammaAdmissible {P} {Q} L (constAdversaries ℝ Unit) φ ∧
        ¬ IsIncreasingInLR P Q (eValueOfTest L φ) := by
  have := contP_isProb; have := contP_isAtomless
  let d : ℝ → ℝ := fun x ↦ if x < (1 / 2 : ℝ) then 1 / 2 else 3 / 2
  have hdm : Measurable d := measurable_const.ite measurableSet_Iio measurable_const
  have hd_nn : ∀ x, 0 ≤ d x := fun _ ↦ by dsimp [d]; split_ifs <;> norm_num
  let Q : Measure ℝ := contP.withDensity (fun x ↦ ENNReal.ofReal (d x))
  have hQP : Q ≪ contP := withDensity_absolutelyContinuous contP _
  have hPQ : contP ≪ Q := contP_ac_withDensity hdm
    (Eventually.of_forall fun _ ↦ by dsimp [d]; split_ifs <;> norm_num)
  have hd_int : Integrable d contP := Integrable.of_bound hdm.aestronglyMeasurable 2
    (Eventually.of_forall fun _ ↦ by dsimp [d]; split_ifs <;> norm_num)
  have hIio_half : contP.real (Iio (1 / 2 : ℝ)) = 1 / 2 := by
    rw [measureReal_def, contP, Measure.restrict_apply measurableSet_Iio,
      show Iio (1 / 2 : ℝ) ∩ Icc 0 1 = Ico 0 (1 / 2) from by
        ext x; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩,
      Real.volume_Ico]; norm_num
  have hIci_half : contP.real (Ici (1 / 2 : ℝ)) = 1 / 2 := by
    rw [measureReal_def, contP_apply_Ici (by norm_num)]; norm_num
  have hsplit : ∀ {f : ℝ → ℝ} (c₁ c₂ : ℝ), Integrable f contP →
      (∀ x < (1 / 2 : ℝ), f x = c₁) → (∀ x, (1 / 2 : ℝ) ≤ x → f x = c₂) →
      ∫ x, f x ∂contP = (1 / 2) * c₁ + (1 / 2) * c₂ := fun c₁ c₂ hf h1 h2 ↦ by
    rw [← integral_add_compl measurableSet_Iio hf,
      setIntegral_congr_fun measurableSet_Iio (fun x hx ↦ h1 x (mem_Iio.mp hx)),
      setIntegral_const, smul_eq_mul, hIio_half, compl_Iio,
      setIntegral_congr_fun measurableSet_Ici (fun x hx ↦ h2 x (mem_Ici.mp hx)),
      setIntegral_const, smul_eq_mul, hIci_half]
  have hQprob : IsProbabilityMeasure Q := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hd_int (Eventually.of_forall hd_nn),
      hsplit (1 / 2) (3 / 2) hd_int (fun _ hx ↦ by simp only [d, hx, ite_true])
        (fun _ hx ↦ by simp only [d, not_lt.mpr hx, ite_false])]; norm_num⟩
  have hlr : likelihoodRatio contP Q =ᵐ[contP] d :=
    (Measure.rnDeriv_withDensity contP hdm.ennreal_ofReal).mono fun x hx ↦ by
      rw [likelihoodRatio_def, hx, ENNReal.toReal_ofReal (hd_nn x)]
  let L : LossFamily Unit := mkSingleLoss (by norm_num : (0 : ℝ) < 4 / 3) zero_lt_one
  let φ : ℝ → Unit → ℝ := fun x _ ↦ if (1 / 4 : ℝ) ≤ x then 1 else 0
  have hφbin : IsBinaryTestFamily φ := isBinaryTestFamily_iff.mpr ⟨isTestFamily_iff.mpr fun _ ↦
    isRandomizedTest_iff.mpr ⟨measurable_const.ite measurableSet_Ici measurable_const,
      fun _ ↦ by dsimp [φ]; split_ifs <;> norm_num⟩, fun _ _ ↦ by dsimp [φ]; split_ifs <;> simp⟩
  have hφ_rt := (isTestFamily_iff.mp hφbin.isTestFamily) ()
  have hφP : testPower (fun x ↦ φ x ()) contP = 3 / 4 := by
    rw [testPower_def, show (fun x ↦ φ x ()) = (Ici (1 / 4 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) by
      ext x; simp [φ, indicator, mem_Ici], integral_indicator measurableSet_Ici, setIntegral_const,
      smul_eq_mul, mul_one, measureReal_def, contP_apply_Ici (by norm_num)]; norm_num
  have hφsafe : IsTypeIRiskSafe {contP} L φ := by
    rw [← isSimpleTypeIRiskSafe_def, isSimpleTypeIRiskSafe_iff]
    have hev : eValueENNReal L φ = fun x ↦ ENNReal.ofReal ((4 / 3 : ℝ) * φ x ()) := by
      ext x; simp [eValueENNReal_def, L, mkSingleLoss]
    refine ⟨hφbin.isTestFamily, hev ▸
      (measurable_const.mul hφ_rt.measurable).ennreal_ofReal.aemeasurable, ?_⟩
    rw [typeIRisk_def, hev, ← ofReal_integral_eq_lintegral_ofReal
      ((hφ_rt.integrable contP).const_mul _)
      (Eventually.of_forall fun x ↦ mul_nonneg (by norm_num) (hφ_rt.nonneg x)),
      integral_const_mul, ← testPower_def, hφP]; norm_num
  have hnp_ae : lrNPTest contP Q (1 / 2) (1 / 2) =ᵐ[contP]
      fun x ↦ if x < (1 / 2 : ℝ) then (1 / 2 : ℝ) else 1 :=
    hlr.mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [lrNPTest_apply, hx]
      by_cases h : x < (1 / 2 : ℝ) <;> simp only [d, h, ite_true, ite_false] <;> norm_num
  have hnpP : testPower (lrNPTest contP Q (1 / 2) (1 / 2)) contP = 3 / 4 := by
    rw [testPower_def, integral_congr_ae hnp_ae, hsplit (1 / 2) 1 (Integrable.of_bound
        (measurable_const.ite measurableSet_Iio measurable_const).aestronglyMeasurable 1
        (Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num))
      (fun _ hx ↦ by simp only [hx, ite_true]) (fun _ hx ↦ by simp only [not_lt.mpr hx, ite_false])]
    norm_num
  have hnpQ : testPower (lrNPTest contP Q (1 / 2) (1 / 2)) Q = 7 / 8 := by
    have hint : Integrable (fun x ↦ (if x < (1 / 2 : ℝ) then (1 / 2 : ℝ) else 1) * d x) contP :=
      Integrable.of_bound
        ((measurable_const.ite measurableSet_Iio measurable_const).mul hdm).aestronglyMeasurable 2
        (Eventually.of_forall fun _ ↦ by dsimp [d]; split_ifs <;> norm_num)
    rw [testPower_withDensity_ofReal contP hdm hd_nn,
      integral_congr_ae (hnp_ae.mono fun _ hx ↦ by rw [hx]),
      hsplit (1 / 4) (3 / 2) hint (fun _ hx ↦ by simp only [d, hx, ite_true]; norm_num)
        (fun _ hx ↦ by simp only [d, not_lt.mpr hx, ite_false]; norm_num)]; norm_num
  have hφQ : testPower (fun x ↦ φ x ()) Q = 7 / 8 := by
    have hint : Integrable (fun x ↦ φ x () * d x) contP :=
      Integrable.of_bound (hφ_rt.measurable.mul hdm).aestronglyMeasurable 2
        (Eventually.of_forall fun _ ↦ by dsimp [d, φ]; split_ifs <;> norm_num)
    rw [testPower_withDensity_ofReal contP hdm hd_nn,
      ← integral_add_compl (s := Iio (1 / 2 : ℝ)) measurableSet_Iio hint]
    have h1 : ∫ x in Iio (1 / 2 : ℝ), φ x () * d x ∂contP = (1 / 4) * (1 / 2) := by
      have heq : EqOn (fun x ↦ φ x () * d x)
          ((Ico (1 / 4 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 / 2 : ℝ))) (Iio (1 / 2)) :=
        fun x hx ↦ by
          by_cases h14 : (1 / 4 : ℝ) ≤ x <;>
            simp only [d, φ, mem_Iio.mp hx, h14, ite_true, ite_false, one_mul, zero_mul, indicator,
              mem_Ico, and_self, false_and]
      rw [setIntegral_congr_fun measurableSet_Iio heq, setIntegral_indicator measurableSet_Ico,
        show Iio (1 / 2 : ℝ) ∩ Ico (1 / 4) (1 / 2) = Ico (1 / 4) (1 / 2) from
          inter_eq_right.mpr fun _ hx ↦ hx.2, setIntegral_const, smul_eq_mul, measureReal_def,
        contP_apply_subset measurableSet_Ico fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        Real.volume_Ico]; norm_num
    have h2 : ∫ x in (Iio (1 / 2 : ℝ))ᶜ, φ x () * d x ∂contP = (1 / 2) * (3 / 2) := by
      rw [compl_Iio, setIntegral_congr_fun measurableSet_Ici (fun x hx ↦ by
        have h12 : (1 / 2 : ℝ) ≤ x := mem_Ici.mp hx
        change φ x () * d x = 3 / 2
        simp only [d, φ, not_lt.mpr h12, show (1 / 4 : ℝ) ≤ x by linarith,
          ite_false, ite_true, one_mul]), setIntegral_const, smul_eq_mul, hIci_half]
    rw [h1, h2]; norm_num
  have hadm : IsBinaryGammaAdmissible {contP} {Q} L (constAdversaries ℝ Unit) φ := by
    refine isBinaryGammaAdmissible_iff_forall_weaklyPreferable.mpr
      ⟨hφbin, hφsafe, fun ψ hψbin hweak Q' hQ' B hB ↦ ?_⟩
    rcases mem_singleton_iff.mp hQ' with rfl; obtain ⟨b, rfl⟩ := mem_constAdversaries_iff.mp hB
    have hψsafe : IsSimpleTypeIRiskSafe contP L ψ := by
      rw [isSimpleTypeIRiskSafe_def]; exact (isWeaklyPreferable_iff.mp hweak).1
    have hψtf := hψbin.isTestFamily
    have hPψ : testPower (fun x ↦ ψ x ()) contP ≤ 3 / 4 := by
      have h := hψsafe.testPower_le_inv_typeI (); simp only [L, mkSingleLoss] at h; linarith
    have hexcess := lrNPTest_excess_power_le hQP (1 / 2) (γ := 1 / 2)
      ⟨by norm_num, by norm_num⟩ ((isTestFamily_iff.mp hψtf) ())
    rw [hnpP, hnpQ] at hexcess
    exact le_antisymm
      ((isWeaklyPreferable_iff.mp hweak).2 Q (mem_singleton _) _ (const_mem_constAdversaries ()))
      ((typeIIRisk_const_le_iff Q L hφbin.isTestFamily hψtf ()).mpr (by rw [hφQ]; linarith))
  have hnotinc : ¬ IsIncreasingInLR contP Q (eValueOfTest L φ) := by
    rw [isIncreasingInLR_def]; rintro ⟨S, _, hS0, hmono⟩
    let N : Set ℝ := Sᶜ ∪ {x | likelihoodRatio contP Q x ≠ d x}
    have hN0 : contP N = 0 := measure_union_null hS0 (ae_iff.mp hlr)
    have hpick : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (Ioo a b \ N).Nonempty := fun a b ha hab hb ↦
      Set.nonempty_iff_ne_empty.mpr fun h ↦ by
        have hpos : 0 < contP (Ioo a b \ N) := by
          rw [measure_sdiff_null hN0,
            contP_apply_subset measurableSet_Ioo fun _ hx ↦ ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩,
            Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
        rw [h, measure_empty] at hpos; exact lt_irrefl 0 hpos
    obtain ⟨x₁, hx1I, hx1N⟩ := hpick (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨x₂, hx2I, hx2N⟩ := hpick 0 (1 / 4) le_rfl (by norm_num) (by norm_num)
    have hle := hmono x₁ (not_not.mp fun h ↦ hx1N (Or.inl h)) x₂
      (not_not.mp fun h ↦ hx2N (Or.inl h)) (by
        rw [not_not.mp fun h ↦ hx1N (Or.inr h), not_not.mp fun h ↦ hx2N (Or.inr h)]
        simp only [d, hx1I.2, show x₂ < 1 / 2 by linarith [hx2I.2], ite_true]; exact le_rfl)
    simp only [eValueOfTest_def, eValueENNReal_def, iSup_unique, L, mkSingleLoss, φ,
      hx1I.1.le, not_le.mpr hx2I.2, ite_true, ite_false] at hle; norm_num at hle
  exact ⟨contP, Q, L, φ, contP_isProb, hQprob, contP_isAtomless,
    IsAtomless.of_absolutelyContinuous hQP, hPQ, hQP,
    hasLossGtOne_iff.mpr ⟨(), by simp [L, mkSingleLoss]; norm_num⟩, hadm, hnotinc⟩

/-- Joint intended-domain non-vacuity witness: the uniform/linear-density pair on $[0, 1]$ together
with the standard linear loss family on $[1, \infty)$ ($L_b(0, 1) = b$, $L_b(1, 0) = 1$) satisfies
all standing regularity, standard-Borel, measurable-loss, `(C1)`, `(C2)`, and closed-loss-span
hypotheses simultaneously. -/
theorem nonvacuity_continuous_posthoc_model :
    ∃ (P Q : Measure ℝ) (L : LossFamily (Set.Ici (1 : ℝ))),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ IsAtomless P ∧ IsAtomless Q ∧
        P ≪ Q ∧ Q ≪ P ∧ NullSingletonClass (P.map (likelihoodRatio P Q)) ∧
        StandardBorelSpace ℝ ∧ StandardBorelSpace (Set.Ici (1 : ℝ)) ∧
        Measurable L.typeI ∧ Measurable L.typeII ∧
        HasLossGtOne L ∧ SatisfiesC1 L ∧ SatisfiesC2 L ∧ IsClosed (lossSpan L) := by
  let L : LossFamily (Set.Ici (1 : ℝ)) :=
    { typeI := fun b ↦ (b : ℝ), typeII := fun _ ↦ 1
      typeI_pos := fun b ↦ lt_of_lt_of_le zero_lt_one b.2
      typeII_pos := fun _ ↦ zero_lt_one, typeI_mono := fun _ _ h ↦ h }
  have hspan : lossSpan L = Set.Ici (1 : ℝ) := by
    ext y; simp only [mem_lossSpan_iff, L, mem_Ici]
    exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ b.2, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  have hC1 : SatisfiesC1 L := by
    rw [satisfiesC1_def]; intro ε hε b₀
    refine ⟨⟨max b₀.1 (ε⁻¹ + 1), le_trans b₀.2 (le_max_left _ _)⟩, le_max_left _ _, ?_⟩
    change 1 / max b₀.1 (ε⁻¹ + 1) < ε
    rw [one_div, inv_lt_comm₀ (by linarith [inv_pos.mpr hε, le_max_right b₀.1 (ε⁻¹ + 1)]) hε]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have : PolishSpace (Set.Ici (1 : ℝ)) := isClosed_Ici.polishSpace
  exact ⟨contP, contQ, L, contP_isProb, contQ_isProb, contP_isAtomless, contQ_isAtomless,
    contP_ac_contQ, contQ_ac_contP, cont_lr_nullSingleton, inferInstance, inferInstance,
    measurable_subtype_coe, measurable_const,
    hasLossGtOne_iff.mpr ⟨⟨2, by norm_num⟩, by simp [L]⟩, hC1,
    by rw [satisfiesC2_def, hspan]; exact ⟨1, zero_lt_one, subset_rfl, subset_closure⟩,
    hspan.symm ▸ isClosed_Ici⟩

end Papers.arxiv_2508_00770

end
