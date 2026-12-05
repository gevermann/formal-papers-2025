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

public import PaperLib.MeasureTheory.Measure.Atomless
public import Papers.arxiv_2508_00770.Canonical

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm

/-!
# General Properties of $\Gamma$-Admissible Post-Hoc Test Families

General properties of $\Gamma$-admissible randomized and binary test families for any adversary
class $\Gamma \supseteq \mathbf{C}$ from Chugg, Lardy, Ramdas, and Grünwald (`arXiv:2508.00770`).

## Main declarations

- `testPower_eq_of_isGammaAdmissible_unique`, `isUMPTest_of_isGammaAdmissible_unique`
- `eq_one_ae_of_null_under_nulls`, `eq_one_ae_restrict_of_null_under_nulls`,
  `eq_zero_ae_of_null_under_alt`, `test_eq_zero_ae_of_null_under_alt`
- `isStrictlyPreferable_of_ae_le_of_pos`, `isStrictlyPreferable_of_le_of_pos`,
  `not_isGammaAdmissible_of_ae_le_of_pos`, `not_isBinaryGammaAdmissible_of_ae_le_of_pos`
- `ae_antitone_of_isGammaAdmissible`, `ae_antitone_of_isBinaryGammaAdmissible`
- `isSharpEVariable_eValueOfTest_of_isGammaAdmissible`,
  `isSharpEVariable_eValueOfTest_of_isBinaryGammaAdmissible`,
  `not_isGammaAdmissible_of_eValue_ae_le_of_pos`,
  `not_isBinaryGammaAdmissible_of_eValue_ae_le_of_pos`
- `isCanonicalRandomized_of_isGammaAdmissible`, `isCanonicalBinary_of_isBinaryGammaAdmissible`
- `eValueOfTest_randomizedTestOfE_ae_eq`, `not_isGammaAdmissible_randomizedTestOfE_of_gt_sup`,
  `ae_le_supTypeILoss_of_isGammaAdmissible_randomizedTestOfE`,
  `eValueOfTest_randomizedTestOfE_ae_eq_of_isGammaAdmissible`
- `eValueOfTest_binaryTestOfE_ae_eq_of_isLeftClosureCompatible`,
  `eValueOfTest_binaryTestOfE_ae_eq_of_isBinaryGammaAdmissible`,
  `isLeftClosureCompatible_of_isBinaryGammaAdmissible_binaryTestOfE`,
  `isCompatible_of_isBinaryGammaAdmissible_binaryTestOfE`

## Source correspondence

`{body,appendix}.tex` (`arXiv:2508.00770`):
`\label{obs:generalization-of-np}`,
and `\label{lem:compatible}`.

## Formalization Notes

See `README.md#formalization-notes` for the non-vacuous power condition on null-alternative
sets, one-way monotonicity in $b$, and left-closure compatibility for non-closed loss spans.
-/

public section

namespace Papers.arxiv_2508_00770

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### Private integration and single-coordinate perturbation helpers -/

private noncomputable def updateCoord {𝒳 ℬ : Type*} (δ : 𝒳 → ℬ → ℝ) (b₀ : ℬ) (f : 𝒳 → ℝ)
    (x : 𝒳) (b : ℬ) : ℝ := by
  classical exact if b = b₀ then f x else δ x b

private lemma updateCoord_self {𝒳 ℬ : Type*} (δ : 𝒳 → ℬ → ℝ) (b₀ : ℬ) (f : 𝒳 → ℝ) (x : 𝒳) :
    updateCoord δ b₀ f x b₀ = f x := by classical simp [updateCoord]

private lemma le_updateCoord {𝒳 ℬ : Type*} {δ : 𝒳 → ℬ → ℝ} {b₀ : ℬ} {f : 𝒳 → ℝ}
    (hle : ∀ x, δ x b₀ ≤ f x) (x : 𝒳) (b : ℬ) : δ x b ≤ updateCoord δ b₀ f x b := by
  classical by_cases hb : b = b₀
  · subst hb; simpa [updateCoord] using hle x
  · simp [updateCoord, hb]

private lemma isTestFamily_updateCoord {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] {δ : 𝒳 → ℬ → ℝ}
    (hδ : IsTestFamily δ) (b₀ : ℬ) {f : 𝒳 → ℝ} (hf : IsRandomizedTest f) :
    IsTestFamily (updateCoord δ b₀ f) := by
  classical refine isTestFamily_iff.mpr fun b ↦ ?_
  by_cases hb : b = b₀
  · subst hb; simpa [updateCoord] using hf
  · simpa [updateCoord, hb] using (isTestFamily_iff.mp hδ) b

private lemma isBinaryTestFamily_updateCoord {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] {φ : 𝒳 → ℬ → ℝ}
    (hφ : IsBinaryTestFamily φ) (b₀ : ℬ) {f : 𝒳 → ℝ} (hf : IsRandomizedTest f)
    (hbin : ∀ x, f x = 0 ∨ f x = 1) : IsBinaryTestFamily (updateCoord φ b₀ f) := by
  classical
  refine isBinaryTestFamily_iff.mpr ⟨isTestFamily_updateCoord hφ.isTestFamily b₀ hf, fun x b ↦ ?_⟩
  by_cases hb : b = b₀
  · subst hb; simpa [updateCoord] using hbin x
  · simpa [updateCoord, hb] using hφ.zero_or_one x b

private lemma isRandomizedTest_min_one_add {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] {δ : 𝒳 → ℬ → ℝ}
    (hδ : IsTestFamily δ) (b₀ : ℬ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsRandomizedTest (fun x ↦ min 1 (δ x b₀ + ε)) :=
  isRandomizedTest_iff.mpr ⟨measurable_const.min ((hδ.measurable_eval b₀).add measurable_const),
    fun x ↦ ⟨le_min zero_le_one (by linarith [hδ.nonneg x b₀]), min_le_left _ _⟩⟩

variable {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] [Preorder ℬ]

private lemma simpleSafe_of_singleton {P : Measure 𝒳} {L : LossFamily ℬ} {δ : 𝒳 → ℬ → ℝ}
    (h : IsTypeIRiskSafe {P} L δ) : IsSimpleTypeIRiskSafe P L δ := by
  rw [isSimpleTypeIRiskSafe_def]; exact h

private lemma singleton_of_simpleSafe {P : Measure 𝒳} {L : LossFamily ℬ} {δ : 𝒳 → ℬ → ℝ}
    (h : IsSimpleTypeIRiskSafe P L δ) : IsTypeIRiskSafe {P} L δ := by
  rwa [isSimpleTypeIRiskSafe_def] at h

private lemma integral_lt_of_ae_le_of_pos_measure {μ : Measure 𝒳} {f g : 𝒳 → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hle : f ≤ᵐ[μ] g)
    (hpos : 0 < μ {x | f x < g x}) : ∫ x, f x ∂μ < ∫ x, g x ∂μ := by
  have hnn : 0 ≤ᵐ[μ] fun x ↦ g x - f x := hle.mono fun _ hx ↦ sub_nonneg.mpr hx
  have hne : ∫ x, (g x - f x) ∂μ ≠ 0 := fun h0 ↦ hpos.ne' <|
    measure_mono_null (fun _ hx ↦ sub_ne_zero.mpr (ne_of_gt hx))
      (ae_iff.mp ((integral_eq_zero_iff_of_nonneg_ae hnn (hg.sub hf)).mp h0))
  have hdiff := lt_of_le_of_ne (integral_nonneg_of_ae hnn) hne.symm
  rw [integral_sub hg hf] at hdiff; linarith

private lemma typeIIRisk_le_of_ae_le {Q : Measure 𝒳} {L : LossFamily ℬ} {φ δ : 𝒳 → ℬ → ℝ}
    {B : 𝒳 → ℬ} (hle : ∀ᵐ x ∂Q, δ x (B x) ≤ φ x (B x)) :
    typeIIRisk Q L φ B ≤ typeIIRisk Q L δ B := by
  rw [typeIIRisk_def, typeIIRisk_def]
  exact lintegral_mono_ae (hle.mono fun _ hx ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) (L.typeII_nonneg _)))

private lemma exists_pos_measure_lt_one_of_hasLossGtOne {P : Measure 𝒳} [IsProbabilityMeasure P]
    {L : LossFamily ℬ} (hL : HasLossGtOne L) {δ : 𝒳 → ℬ → ℝ}
    (hsafe : IsSimpleTypeIRiskSafe P L δ) :
    ∃ b₀ : ℬ, 1 < L.typeI b₀ ∧ 0 < P {x | δ x b₀ < 1} := by
  obtain ⟨b₀, hb₀⟩ := hasLossGtOne_iff.mp hL
  refine ⟨b₀, hb₀, pos_iff_ne_zero.mpr fun hzero ↦ ?_⟩
  have hs := isSimpleTypeIRiskSafe_iff.mp hsafe
  have hae : ∀ᵐ x ∂P, δ x b₀ = 1 :=
    (ae_iff.mpr (by simpa only [not_le] using hzero)).mono fun x hx ↦
      le_antisymm (hs.1.le_one x b₀) hx
  have hle : ENNReal.ofReal (L.typeI b₀) ≤ typeIRisk P L δ := by
    calc ENNReal.ofReal (L.typeI b₀) = ∫⁻ _, ENNReal.ofReal (L.typeI b₀) ∂P := by simp
      _ ≤ typeIRisk P L δ := by
          rw [typeIRisk_def]
          exact lintegral_mono_ae (hae.mono fun x hx ↦ by
            simpa [hx] using ofReal_mul_le_eValueENNReal L δ x b₀)
  exact not_lt_of_ge (hle.trans hs.2.2)
    (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (L.typeI_pos b₀)).mpr hb₀)

omit [MeasurableSpace 𝒳] in
private lemma eValueENNReal_updateCoord (L : LossFamily ℬ) {δ : 𝒳 → ℬ → ℝ} {b₀ : ℬ}
    {f : 𝒳 → ℝ} (hle : ∀ x, δ x b₀ ≤ f x) (x : 𝒳) :
    eValueENNReal L (updateCoord δ b₀ f) x =
      max (eValueENNReal L δ x) (ENNReal.ofReal (L.typeI b₀ * f x)) := by
  classical
  refine le_antisymm ?_ (max_le (eValueENNReal_mono (le_updateCoord hle) x)
    (by simpa [updateCoord_self] using ofReal_mul_le_eValueENNReal L (updateCoord δ b₀ f) x b₀))
  rw [eValueENNReal_def]
  refine iSup_le fun b ↦ ?_
  by_cases hb : b = b₀
  · subst hb; simp [updateCoord]
  · simp only [updateCoord, hb, ↓reduceIte]
    exact (ofReal_mul_le_eValueENNReal L δ x b).trans (le_max_left _ _)

private lemma aemeasurable_eValueENNReal_updateCoord {P : Measure 𝒳} {L : LossFamily ℬ}
    {δ : 𝒳 → ℬ → ℝ} (hm : AEMeasurable (eValueENNReal L δ) P) {b₀ : ℬ} {f : 𝒳 → ℝ}
    (hf : Measurable f) (hle : ∀ x, δ x b₀ ≤ f x) :
    AEMeasurable (eValueENNReal L (updateCoord δ b₀ f)) P :=
  (hm.sup (ENNReal.measurable_ofReal.comp (measurable_const.mul hf)).aemeasurable).congr
    (Eventually.of_forall fun x ↦ (eValueENNReal_updateCoord L hle x).symm)

private lemma eValueENNReal_updateCoord_add_le {L : LossFamily ℬ} {δ : 𝒳 → ℬ → ℝ}
    (hδ : IsTestFamily δ) {b₀ : ℬ} {ε : ℝ} (hε : 0 ≤ ε) (x : 𝒳) :
    eValueENNReal L (updateCoord δ b₀ (fun x ↦ min 1 (δ x b₀ + ε))) x ≤
      eValueENNReal L δ x + ENNReal.ofReal (L.typeI b₀ * ε) := by
  rw [eValueENNReal_updateCoord L (fun y ↦ le_min (hδ.le_one y b₀) (by linarith)) x, max_le_iff]
  refine ⟨le_self_add, ?_⟩
  calc ENNReal.ofReal (L.typeI b₀ * min 1 (δ x b₀ + ε))
      ≤ ENNReal.ofReal (L.typeI b₀ * (δ x b₀ + ε)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_right _ _) (L.typeI_nonneg b₀))
    _ = ENNReal.ofReal (L.typeI b₀ * δ x b₀) + ENNReal.ofReal (L.typeI b₀ * ε) := by
        rw [mul_add, ENNReal.ofReal_add (mul_nonneg (L.typeI_nonneg b₀) (hδ.nonneg x b₀))
          (mul_nonneg (L.typeI_nonneg b₀) hε)]
    _ ≤ eValueENNReal L δ x + ENNReal.ofReal (L.typeI b₀ * ε) := by
        gcongr; exact ofReal_mul_le_eValueENNReal L δ x b₀

/-! ### Single-loss reduction to uniformly most powerful tests -/

/-- In the single-loss setting (`[Unique ℬ]`), any $\Gamma$-admissible test family achieves the
same power as any uniformly most powerful level-$L(0, 1)^{-1}$ test on every $Q \in \mathcal{Q}$. -/
theorem testPower_eq_of_isGammaAdmissible_unique [Unique ℬ] {Pset Qset : Set (Measure 𝒳)}
    (L : LossFamily ℬ) {Γ : Set (𝒳 → ℬ)} (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ)
    (hPfin : ∀ P ∈ Pset, IsFiniteMeasure P) (hQfin : ∀ Q ∈ Qset, IsFiniteMeasure Q)
    {φStar : 𝒳 → ℝ} (hUMP : IsUMPTest id Pset Qset (L.typeI default)⁻¹ φStar)
    {δ : 𝒳 → ℬ → ℝ} (hδ : IsGammaAdmissible Pset Qset L Γ δ) :
    ∀ Q ∈ Qset, testPower (fun x ↦ δ x default) Q = testPower φStar Q := by
  have hδsafe := (isGammaAdmissible_iff.mp hδ).1
  have hδtf := (isTypeIRiskSafe_iff.mp hδsafe).1
  have hle_power : ∀ Q ∈ Qset, testPower (fun x ↦ δ x default) Q ≤ testPower φStar Q :=
    (isUMPTest_iff.mp hUMP).2.2 (fun x ↦ δ x default) ((isTestFamily_iff.mp hδtf) default)
      fun P hP ↦ have _ := hPfin P hP; (isSimpleTypeIRiskSafe_iff.mpr
        ⟨hδtf, (isTypeIRiskSafe_iff.mp hδsafe).2 P hP⟩).testPower_le_inv_typeI default
  let φ : 𝒳 → ℬ → ℝ := fun x _ ↦ φStar x
  have hφtf : IsTestFamily φ := isTestFamily_iff.mpr fun _ ↦ (isUMPTest_iff.mp hUMP).1
  have hφe : ∀ x, eValueENNReal L φ x = ENNReal.ofReal (L.typeI default * φStar x) := fun x ↦ by
    rw [eValueENNReal_def, iSup_unique]
  have hφsafe : IsTypeIRiskSafe Pset L φ := isTypeIRiskSafe_iff.mpr ⟨hφtf, fun P hP ↦ ⟨by
    rw [show eValueENNReal L φ = fun x ↦ ENNReal.ofReal (L.typeI default * φStar x) from funext hφe]
    exact (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (isUMPTest_iff.mp hUMP).1.measurable)).aemeasurable, by
    have _ := hPfin P hP
    have hint := ((isUMPTest_iff.mp hUMP).1.integrable P).const_mul (L.typeI default)
    have hnn : 0 ≤ᵐ[P] fun x ↦ L.typeI default * φStar x := Eventually.of_forall fun x ↦
      mul_nonneg (L.typeI_nonneg default) ((isUMPTest_iff.mp hUMP).1.nonneg x)
    rw [typeIRisk_def, lintegral_congr hφe, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_const_mul, ← testPower_def]
    have hmul : L.typeI default * testPower φStar P ≤ 1 :=
      (mul_le_mul_of_nonneg_left ((isUMPTest_iff.mp hUMP).2.1 P hP)
        (L.typeI_nonneg default)).trans_eq (mul_inv_cancel₀ (L.typeI_ne_zero default))
    simpa using ENNReal.ofReal_le_ofReal hmul⟩⟩
  have hweak : IsWeaklyPreferable Pset Qset L Γ φ δ :=
    isWeaklyPreferable_iff.mpr ⟨hφsafe, fun Q hQ B _ ↦ by
      have _ := hQfin Q hQ
      rw [show B = fun _ ↦ default from funext fun x ↦ Unique.eq_default (B x),
        typeIIRisk_const_le_iff Q L hφtf hδtf default]
      exact hle_power Q hQ⟩
  intro Q hQ
  have _ := hQfin Q hQ
  have hr := (isGammaAdmissible_iff_forall_weaklyPreferable.mp hδ).2 φ hweak Q hQ (fun _ ↦ default)
    (hΓ (const_mem_constAdversaries default))
  exact le_antisymm (hle_power Q hQ) (le_of_not_gt fun hlt ↦
    ((typeIIRisk_const_lt_iff Q L hφtf hδtf default).mpr hlt).ne hr)

/-- In the single-loss setting (`[Unique ℬ]`), if a uniformly most powerful level-$L(0, 1)^{-1}$
test exists, then every $\Gamma$-admissible test family is uniformly most powerful at that level. -/
theorem isUMPTest_of_isGammaAdmissible_unique [Unique ℬ] {Pset Qset : Set (Measure 𝒳)}
    (L : LossFamily ℬ) {Γ : Set (𝒳 → ℬ)} (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ)
    (hPfin : ∀ P ∈ Pset, IsFiniteMeasure P) (hQfin : ∀ Q ∈ Qset, IsFiniteMeasure Q)
    {φStar : 𝒳 → ℝ} (hUMP : IsUMPTest id Pset Qset (L.typeI default)⁻¹ φStar)
    {δ : 𝒳 → ℬ → ℝ} (hδ : IsGammaAdmissible Pset Qset L Γ δ) :
    IsUMPTest id Pset Qset (L.typeI default)⁻¹ (fun x ↦ δ x default) := by
  have hδsafe := (isGammaAdmissible_iff.mp hδ).1
  have hδtf := (isTypeIRiskSafe_iff.mp hδsafe).1
  have hpow := testPower_eq_of_isGammaAdmissible_unique L hΓ hPfin hQfin hUMP hδ
  refine isUMPTest_iff.mpr ⟨(isTestFamily_iff.mp hδtf) default, fun P hP ↦
    have _ := hPfin P hP; (isSimpleTypeIRiskSafe_iff.mpr
      ⟨hδtf, (isTypeIRiskSafe_iff.mp hδsafe).2 P hP⟩).testPower_le_inv_typeI default,
    fun ψ hψ hψlev Q hQ ↦ ?_⟩
  change testPower ψ Q ≤ testPower (fun x ↦ δ x default) Q
  rw [hpow Q hQ]; exact (isUMPTest_iff.mp hUMP).2.2 ψ hψ hψlev Q hQ

/-! ### Support alignment on null-only and alternative-only sets -/

/-- Any $\Gamma$-admissible test family ($\mathbf{C} \subseteq \Gamma$) rejects $Q$-almost surely
on any measurable event $A$ with $P(A) = 0$ for all $P \in \mathcal{P}$. -/
theorem eq_one_ae_of_null_under_nulls {Pset Qset : Set (Measure 𝒳)} {L : LossFamily ℬ}
    {Γ : Set (𝒳 → ℬ)} (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {δ : 𝒳 → ℬ → ℝ}
    (hδ : IsGammaAdmissible Pset Qset L Γ δ) {A : Set 𝒳} (hA : MeasurableSet A)
    (hPA : ∀ P ∈ Pset, P A = 0) {Q : Measure 𝒳} [IsFiniteMeasure Q] (hQ : Q ∈ Qset) (b : ℬ) :
    ∀ᵐ x ∂Q, x ∈ A → δ x b = 1 := by
  classical
  have hδsafe := (isGammaAdmissible_iff.mp hδ).1
  have hδtf := (isTypeIRiskSafe_iff.mp hδsafe).1
  let φ : 𝒳 → ℬ → ℝ := fun x b' ↦ if x ∈ A then 1 else δ x b'
  have hφtf : IsTestFamily φ := isTestFamily_iff.mpr fun b' ↦
    isRandomizedTest_iff.mpr ⟨measurable_const.ite hA (hδtf.measurable_eval b'), fun x ↦ by
      by_cases hx : x ∈ A <;> simp [φ, hx, hδtf.nonneg x b', hδtf.le_one x b']⟩
  have hle : ∀ x b', δ x b' ≤ φ x b' := fun x b' ↦ by
    by_cases hx : x ∈ A <;> simp [φ, hx, hδtf.le_one x b']
  have hφsafe : IsTypeIRiskSafe Pset L φ := isTypeIRiskSafe_iff.mpr ⟨hφtf, fun P hP ↦ by
    have hnotA : ∀ᵐ x ∂P, x ∉ A := ae_iff.mpr (by simpa [ofPred_mem_eq] using hPA P hP)
    have hae : eValueENNReal L φ =ᵐ[P] eValueENNReal L δ := hnotA.mono fun x hx ↦ by
      rw [eValueENNReal_def, eValueENNReal_def]; exact iSup_congr fun b' ↦ by simp [φ, hx]
    have hPδ := (isTypeIRiskSafe_iff.mp hδsafe).2 P hP
    exact ⟨hPδ.1.congr hae.symm,
      by rw [typeIRisk_def, lintegral_congr_ae hae, ← typeIRisk_def]; exact hPδ.2⟩⟩
  have heq := (isGammaAdmissible_iff_forall_weaklyPreferable.mp hδ).2 φ
    (isWeaklyPreferable_iff.mpr ⟨hφsafe, fun _ _ B _ ↦
      typeIIRisk_le_of_ae_le (Eventually.of_forall fun x ↦ hle x (B x))⟩)
    Q hQ (fun _ ↦ b) (hΓ (const_mem_constAdversaries b))
  have hpow_eq := le_antisymm ((typeIIRisk_const_le_iff Q L hδtf hφtf b).mp heq.symm.le)
    ((typeIIRisk_const_le_iff Q L hφtf hδtf b).mp heq.le)
  have hφb := ((isTestFamily_iff.mp hφtf) b).integrable Q
  have hδb := ((isTestFamily_iff.mp hδtf) b).integrable Q
  have hdiff0 : ∫ x, (φ x b - δ x b) ∂Q = 0 := by
    rw [integral_sub hφb hδb, ← testPower_def, ← testPower_def, hpow_eq, sub_self]
  exact ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦ sub_nonneg.mpr (hle x b))
    (hφb.sub hδb)).mp hdiff0).mono fun x hx hxA ↦ by
    simpa [φ, hxA] using (sub_eq_zero.mp hx).symm

/-- Restricted-measure form of `eq_one_ae_of_null_under_nulls`. -/
theorem eq_one_ae_restrict_of_null_under_nulls {Pset Qset : Set (Measure 𝒳)} {L : LossFamily ℬ}
    {Γ : Set (𝒳 → ℬ)} (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {δ : 𝒳 → ℬ → ℝ}
    (hδ : IsGammaAdmissible Pset Qset L Γ δ) {A : Set 𝒳} (hA : MeasurableSet A)
    (hPA : ∀ P ∈ Pset, P A = 0) {Q : Measure 𝒳} [IsFiniteMeasure Q] (hQ : Q ∈ Qset) (b : ℬ) :
    ∀ᵐ x ∂(Q.restrict A), δ x b = 1 :=
  (ae_restrict_iff' hA).mpr (eq_one_ae_of_null_under_nulls hΓ hδ hA hPA hQ b)

/-- For finite measures $P, Q$, if $\delta$ is $\Gamma$-admissible ($\mathbf{C} \subseteq \Gamma$)
and not identically $1$ $Q$-a.s. on some $b_0$, then on any measurable $C$ with $Q(C) = 0$ the
associated e-variable vanishes $P$-almost surely. -/
theorem eq_zero_ae_of_null_under_alt {P Q : Measure 𝒳} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {L : LossFamily ℬ} {Γ : Set (𝒳 → ℬ)} (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {δ : 𝒳 → ℬ → ℝ}
    (hδ : IsGammaAdmissible {P} {Q} L Γ δ) {C : Set 𝒳} (hC : MeasurableSet C) (hQC : Q C = 0)
    (hnt : ∃ b₀ : ℬ, 0 < Q {x | δ x b₀ < 1}) :
    ∀ᵐ x ∂P, x ∈ C → eValueOfTest L δ x = 0 := by
  classical
  have hs := isSimpleTypeIRiskSafe_iff.mp (simpleSafe_of_singleton (isGammaAdmissible_iff.mp hδ).1)
  by_cases hr0 : ∫⁻ x in C, eValueENNReal L δ x ∂P = 0
  · exact ((ae_restrict_iff' hC).mp ((lintegral_eq_zero_iff' hs.2.1.restrict).mp hr0)).mono
      fun x hx hxC ↦ by have h0 : eValueENNReal L δ x = 0 := hx hxC; rw [eValueOfTest_def, h0]; rfl
  · exfalso
    obtain ⟨b₀, hb₀pos⟩ := hnt
    set r : ℝ≥0∞ := ∫⁻ x in C, eValueENNReal L δ x ∂P
    have hr_ne_top : r ≠ ∞ := (lt_of_le_of_lt ((setLIntegral_le_lintegral C _).trans
      (by rw [← typeIRisk_def]; exact hs.2.2)) ENNReal.one_lt_top).ne
    set ε : ℝ := r.toReal / (L.typeI b₀ * (P.real Cᶜ + 1))
    have hε_pos : 0 < ε :=
      div_pos (ENNReal.toReal_pos hr0 hr_ne_top) (mul_pos (L.typeI_pos b₀) (by positivity))
    let f : 𝒳 → ℝ := fun x ↦ min 1 (δ x b₀ + ε)
    have hf : IsRandomizedTest f := isRandomizedTest_min_one_add hs.1 b₀ hε_pos.le
    have hf_ge : ∀ x, δ x b₀ ≤ f x := fun x ↦ le_min (hs.1.le_one x b₀) (by linarith)
    let ψ : 𝒳 → ℬ → ℝ := updateCoord δ b₀ f
    have hψtf : IsTestFamily ψ := isTestFamily_updateCoord hs.1 b₀ hf
    let φ : 𝒳 → ℬ → ℝ := fun x b ↦ if x ∈ C then 0 else ψ x b
    have hφtf : IsTestFamily φ := isTestFamily_iff.mpr fun b ↦
      isRandomizedTest_iff.mpr ⟨measurable_const.ite hC (hψtf.measurable_eval b), fun x ↦ by
        by_cases hx : x ∈ C <;> simp [φ, hx, hψtf.nonneg x b, hψtf.le_one x b]⟩
    have hφe : ∀ x, eValueENNReal L φ x = if x ∈ C then 0 else eValueENNReal L ψ x := fun x ↦ by
      by_cases hx : x ∈ C
      · simp only [hx, ↓reduceIte, eValueENNReal_def]
        exact le_antisymm (iSup_le fun b ↦ by simp [φ, hx]) zero_le
      · simp only [hx, ↓reduceIte, eValueENNReal_def]; exact iSup_congr fun b ↦ by simp [φ, hx]
    have hφsafe : IsSimpleTypeIRiskSafe P L φ := isSimpleTypeIRiskSafe_iff.mpr ⟨hφtf,
      ((aemeasurable_eValueENNReal_updateCoord hs.2.1 hf.measurable hf_ge).indicator hC.compl).congr
        (Eventually.of_forall fun x ↦ by rw [hφe x]; by_cases hx : x ∈ C <;> simp [hx, ψ]), by
      have hbound : ENNReal.ofReal (L.typeI b₀ * ε) * P Cᶜ ≤ r := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P Cᶜ), ← measureReal_def,
          ← ENNReal.ofReal_mul (mul_nonneg (L.typeI_nonneg b₀) hε_pos.le),
          ← ENNReal.ofReal_toReal hr_ne_top]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmul : L.typeI b₀ * ε * P.real Cᶜ = r.toReal * (P.real Cᶜ / (P.real Cᶜ + 1)) := by
          simp only [ε]; field_simp [L.typeI_ne_zero b₀]
        have hfrac : P.real Cᶜ / (P.real Cᶜ + 1) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith)
        rw [hmul]; nlinarith [ENNReal.toReal_nonneg (a := r)]
      calc typeIRisk P L φ
          ≤ ∫⁻ x in Cᶜ, (eValueENNReal L δ x + ENNReal.ofReal (L.typeI b₀ * ε)) ∂P := by
            rw [typeIRisk_def, ← lintegral_indicator hC.compl]; refine lintegral_mono fun x ↦ ?_
            rw [hφe x]; by_cases hx : x ∈ C
            · simp [hx]
            · simp only [hx, ↓reduceIte, mem_compl_iff, not_false_eq_true, indicator_of_mem]
              exact eValueENNReal_updateCoord_add_le hs.1 hε_pos.le x
        _ = (∫⁻ x in Cᶜ, eValueENNReal L δ x ∂P) + ENNReal.ofReal (L.typeI b₀ * ε) * P Cᶜ := by
            rw [lintegral_add_right' _ aemeasurable_const, setLIntegral_const]
        _ ≤ (∫⁻ x in Cᶜ, eValueENNReal L δ x ∂P) + r := by gcongr
        _ = typeIRisk P L δ := by rw [add_comm, typeIRisk_def, lintegral_add_compl _ hC]
        _ ≤ 1 := hs.2.2⟩
    have hnotC_Q : ∀ᵐ x ∂Q, x ∉ C := ae_iff.mpr (by simpa [ofPred_mem_eq] using hQC)
    have hweak : IsWeaklyPreferable {P} {Q} L Γ φ δ :=
      isWeaklyPreferable_iff.mpr ⟨singleton_of_simpleSafe hφsafe, fun Q' hQ' B _ ↦ by
        rw [mem_singleton_iff] at hQ'; subst hQ'
        exact typeIIRisk_le_of_ae_le (hnotC_Q.mono fun x hx ↦ by
          simpa [φ, hx] using le_updateCoord hf_ge x (B x))⟩
    have hstrict_pos : 0 < Q {x | δ x b₀ < φ x b₀} :=
      lt_of_lt_of_le (by rw [measure_sdiff_null hQC]; exact hb₀pos)
        (measure_mono (s := {x | δ x b₀ < 1} \ C) fun x hx ↦ by
          change δ x b₀ < φ x b₀
          simp only [φ, hx.2, ↓reduceIte, ψ, updateCoord_self, f, lt_min_iff]
          exact ⟨hx.1, by linarith⟩)
    have hpow_lt : testPower (fun x ↦ δ x b₀) Q < testPower (fun x ↦ φ x b₀) Q := by
      rw [testPower_def, testPower_def]
      exact integral_lt_of_ae_le_of_pos_measure (((isTestFamily_iff.mp hs.1) b₀).integrable Q)
        (((isTestFamily_iff.mp hφtf) b₀).integrable Q)
        (hnotC_Q.mono fun x hx ↦ by simpa [φ, hx] using le_updateCoord hf_ge x b₀) hstrict_pos
    exact (isGammaAdmissible_iff.mp hδ).2 ⟨φ, isStrictlyPreferable_iff.mpr ⟨hweak, Q,
      mem_singleton Q, fun _ ↦ b₀, hΓ (const_mem_constAdversaries b₀),
      (typeIIRisk_const_lt_iff Q L hφtf hs.1 b₀).mpr hpow_lt⟩⟩

/-- Under the hypotheses of `eq_zero_ae_of_null_under_alt`, every test $\delta(\cdot, b)$ vanishes
$P$-almost surely on any measurable event $C$ with $Q(C) = 0$. -/
theorem test_eq_zero_ae_of_null_under_alt {P Q : Measure 𝒳} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {L : LossFamily ℬ} {Γ : Set (𝒳 → ℬ)} (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {δ : 𝒳 → ℬ → ℝ}
    (hδ : IsGammaAdmissible {P} {Q} L Γ δ) {C : Set 𝒳} (hC : MeasurableSet C) (hQC : Q C = 0)
    (hnt : ∃ b₀ : ℬ, 0 < Q {x | δ x b₀ < 1}) (b : ℬ) :
    ∀ᵐ x ∂P, x ∈ C → δ x b = 0 := by
  have hsafe := simpleSafe_of_singleton (isGammaAdmissible_iff.mp hδ).1
  have hδtf := (isSimpleTypeIRiskSafe_iff.mp hsafe).1
  filter_upwards [eq_zero_ae_of_null_under_alt hΓ hδ hC hQC hnt,
    hsafe.ae_eValueENNReal_ne_top] with x hx0 hfin hxC
  have hmul0 : L.typeI b * δ x b = 0 := le_antisymm
    ((mul_le_eValueOfTest hfin b).trans (hx0 hxC).le)
    (mul_nonneg (L.typeI_nonneg b) (hδtf.nonneg x b))
  exact (mul_eq_zero.mp hmul0).resolve_left (L.typeI_ne_zero b)

/-! ### Dominance, monotonicity in the loss index, and sharpness -/

section SimpleNullAlt

variable {P Q : Measure 𝒳} {L : LossFamily ℬ} {Γ : Set (𝒳 → ℬ)}

/-- If $\phi$ is type-I risk safe, $\delta \le \phi$ for all $b$ $P$-a.s., and
$P(\delta(X, b^*) < \phi(X, b^*)) > 0$ for some $b^*$, then $\phi$ is strictly preferable to
$\delta$ for any $\Gamma \supseteq \mathbf{C}$. -/
theorem isStrictlyPreferable_of_ae_le_of_pos [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {φ δ : 𝒳 → ℬ → ℝ} (hφ : IsSimpleTypeIRiskSafe P L φ)
    (hδ : IsTestFamily δ) (hle : ∀ᵐ x ∂P, ∀ b : ℬ, δ x b ≤ φ x b)
    (hpos : ∃ bStar : ℬ, 0 < P {x | δ x bStar < φ x bStar}) :
    IsStrictlyPreferable {P} {Q} L Γ φ δ := by
  have hφtf := (isSimpleTypeIRiskSafe_iff.mp hφ).1
  have hleQ : ∀ᵐ x ∂Q, ∀ b : ℬ, δ x b ≤ φ x b := hQP hle
  have hweak : IsWeaklyPreferable {P} {Q} L Γ φ δ :=
    isWeaklyPreferable_iff.mpr ⟨singleton_of_simpleSafe hφ, fun Q' hQ' B _ ↦ by
      rw [mem_singleton_iff] at hQ'; subst hQ'
      exact typeIIRisk_le_of_ae_le (hleQ.mono fun x hx ↦ hx (B x))⟩
  obtain ⟨bStar, hbStar⟩ := hpos
  have hQpos : 0 < Q {x | δ x bStar < φ x bStar} :=
    pos_iff_ne_zero.mpr fun h0 ↦ hbStar.ne' (hPQ h0)
  have hpow_lt : testPower (fun x ↦ δ x bStar) Q < testPower (fun x ↦ φ x bStar) Q := by
    rw [testPower_def, testPower_def]
    exact integral_lt_of_ae_le_of_pos_measure (((isTestFamily_iff.mp hδ) bStar).integrable Q)
      (((isTestFamily_iff.mp hφtf) bStar).integrable Q) (hleQ.mono fun x hx ↦ hx bStar) hQpos
  exact isStrictlyPreferable_iff.mpr ⟨hweak, Q, mem_singleton Q, fun _ ↦ bStar,
    hΓ (const_mem_constAdversaries bStar), (typeIIRisk_const_lt_iff Q L hφtf hδ bStar).mpr hpow_lt⟩

/-- Pointwise-dominance specialization of `isStrictlyPreferable_of_ae_le_of_pos`. -/
theorem isStrictlyPreferable_of_le_of_pos [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {φ δ : 𝒳 → ℬ → ℝ} (hφ : IsSimpleTypeIRiskSafe P L φ)
    (hδ : IsTestFamily δ) (hle : ∀ x b, δ x b ≤ φ x b)
    (hpos : ∃ bStar : ℬ, 0 < P {x | δ x bStar < φ x bStar}) :
    IsStrictlyPreferable {P} {Q} L Γ φ δ :=
  isStrictlyPreferable_of_ae_le_of_pos hPQ hQP hΓ hφ hδ (Eventually.of_forall hle) hpos

/-- Any test family strictly dominated almost surely by a type-I risk safe test family is
$\Gamma$-inadmissible for every $\Gamma \supseteq \mathbf{C}$. -/
theorem not_isGammaAdmissible_of_ae_le_of_pos [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {φ δ : 𝒳 → ℬ → ℝ} (hφ : IsSimpleTypeIRiskSafe P L φ)
    (hle : ∀ᵐ x ∂P, ∀ b : ℬ, δ x b ≤ φ x b)
    (hpos : ∃ bStar : ℬ, 0 < P {x | δ x bStar < φ x bStar}) :
    ¬ IsGammaAdmissible {P} {Q} L Γ δ := fun hδ ↦
  (isGammaAdmissible_iff.mp hδ).2 ⟨φ, isStrictlyPreferable_of_ae_le_of_pos hPQ hQP hΓ hφ
    (isTypeIRiskSafe_iff.mp (isGammaAdmissible_iff.mp hδ).1).1 hle hpos⟩

/-- Binary-test analogue of `not_isGammaAdmissible_of_ae_le_of_pos`. -/
theorem not_isBinaryGammaAdmissible_of_ae_le_of_pos [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {φ δ : 𝒳 → ℬ → ℝ} (hφbin : IsBinaryTestFamily φ)
    (hφ : IsSimpleTypeIRiskSafe P L φ) (hle : ∀ᵐ x ∂P, ∀ b : ℬ, δ x b ≤ φ x b)
    (hpos : ∃ bStar : ℬ, 0 < P {x | δ x bStar < φ x bStar}) :
    ¬ IsBinaryGammaAdmissible {P} {Q} L Γ δ := fun hδ ↦
  (isBinaryGammaAdmissible_iff.mp hδ).2.2 ⟨φ, hφbin, isStrictlyPreferable_of_ae_le_of_pos hPQ hQP hΓ
    hφ (isBinaryGammaAdmissible_iff.mp hδ).1.isTestFamily hle hpos⟩

private lemma ae_le_of_updateCoord_inadmissible [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {δ : 𝒳 → ℬ → ℝ} (hsafe : IsSimpleTypeIRiskSafe P L δ)
    {b : ℬ} {g' : 𝒳 → ℝ} (hg'm : Measurable g') (hg'1 : ∀ x, g' x ≤ 1)
    (hbound : ∀ᵐ x ∂P, ENNReal.ofReal (L.typeI b * g' x) ≤ eValueENNReal L δ x)
    {Pred : (𝒳 → ℬ → ℝ) → Prop} (hPred : Pred (updateCoord δ b (fun x ↦ max (δ x b) (g' x))))
    (hno : ¬∃ φ, Pred φ ∧ IsStrictlyPreferable {P} {Q} L Γ φ δ) :
    ∀ᵐ x ∂P, g' x ≤ δ x b := by
  by_contra hnot
  have hs := isSimpleTypeIRiskSafe_iff.mp hsafe
  let f : 𝒳 → ℝ := fun x ↦ max (δ x b) (g' x)
  have hf : IsRandomizedTest f := isRandomizedTest_iff.mpr
    ⟨(hs.1.measurable_eval b).max hg'm, fun x ↦
      ⟨le_max_of_le_left (hs.1.nonneg x b), max_le (hs.1.le_one x b) (hg'1 x)⟩⟩
  have hf_ge : ∀ x, δ x b ≤ f x := fun _ ↦ le_max_left _ _
  have hae : eValueENNReal L (updateCoord δ b f) =ᵐ[P] eValueENNReal L δ :=
    hbound.mono fun x hx ↦ by
      rw [eValueENNReal_updateCoord L hf_ge x, max_eq_left]
      simp only [f, mul_max_of_nonneg _ _ (L.typeI_nonneg b),
        Monotone.map_max (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)]
      exact max_le (ofReal_mul_le_eValueENNReal L δ x b) hx
  have hφsafe : IsSimpleTypeIRiskSafe P L (updateCoord δ b f) := isSimpleTypeIRiskSafe_iff.mpr
    ⟨isTestFamily_updateCoord hs.1 b hf, hs.2.1.congr hae.symm,
      by rw [typeIRisk_def, lintegral_congr_ae hae, ← typeIRisk_def]; exact hs.2.2⟩
  have hpos : 0 < P {x | δ x b < updateCoord δ b f x b} := by
    rw [ae_iff] at hnot
    refine lt_of_lt_of_le (by simpa only [not_le] using pos_iff_ne_zero.mpr hnot)
      (measure_mono fun x hx ↦ ?_)
    change δ x b < updateCoord δ b f x b; rw [updateCoord_self]; exact lt_max_of_lt_right hx
  exact hno ⟨updateCoord δ b f, hPred,
    isStrictlyPreferable_of_le_of_pos hPQ hQP hΓ hφsafe hs.1 (le_updateCoord hf_ge) ⟨b, hpos⟩⟩

/-- Any $\Gamma$-admissible test family ($\mathbf{C} \subseteq \Gamma$) is $P$-almost surely
antitone in the loss index: $b_1 \le b_2$ implies $\delta(X, b_2) \le \delta(X, b_1)$ $P$-a.s. -/
theorem ae_antitone_of_isGammaAdmissible [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {δ : 𝒳 → ℬ → ℝ} (hδ : IsGammaAdmissible {P} {Q} L Γ δ)
    {b₁ b₂ : ℬ} (hb : b₁ ≤ b₂) : ∀ᵐ x ∂P, δ x b₂ ≤ δ x b₁ := by
  have hsafe := simpleSafe_of_singleton (isGammaAdmissible_iff.mp hδ).1
  have hδtf := (isSimpleTypeIRiskSafe_iff.mp hsafe).1
  exact ae_le_of_updateCoord_inadmissible hPQ hQP hΓ hsafe (hδtf.measurable_eval b₂)
    (fun x ↦ hδtf.le_one x b₂) (Eventually.of_forall fun x ↦ (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (L.typeI_mono hb) (hδtf.nonneg x b₂))).trans
      (ofReal_mul_le_eValueENNReal L δ x b₂))
    (Pred := fun _ ↦ True) trivial (fun ⟨φ, _, hs⟩ ↦ (isGammaAdmissible_iff.mp hδ).2 ⟨φ, hs⟩)

/-- Binary-test analogue of `ae_antitone_of_isGammaAdmissible`. -/
theorem ae_antitone_of_isBinaryGammaAdmissible [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {φ : 𝒳 → ℬ → ℝ} (hφ : IsBinaryGammaAdmissible {P} {Q} L Γ φ)
    {b₁ b₂ : ℬ} (hb : b₁ ≤ b₂) : ∀ᵐ x ∂P, φ x b₂ ≤ φ x b₁ := by
  have hbin := (isBinaryGammaAdmissible_iff.mp hφ).1
  have hsafe := simpleSafe_of_singleton (isBinaryGammaAdmissible_iff.mp hφ).2.1
  have hφtf := hbin.isTestFamily
  have hmax : IsRandomizedTest (fun x ↦ max (φ x b₁) (φ x b₂)) := isRandomizedTest_iff.mpr
    ⟨(hφtf.measurable_eval b₁).max (hφtf.measurable_eval b₂), fun x ↦
      ⟨le_max_of_le_left (hφtf.nonneg x b₁), max_le (hφtf.le_one x b₁) (hφtf.le_one x b₂)⟩⟩
  exact ae_le_of_updateCoord_inadmissible hPQ hQP hΓ hsafe (hφtf.measurable_eval b₂)
    (fun x ↦ hφtf.le_one x b₂) (Eventually.of_forall fun x ↦ (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (L.typeI_mono hb) (hφtf.nonneg x b₂))).trans
      (ofReal_mul_le_eValueENNReal L φ x b₂))
    (isBinaryTestFamily_updateCoord hbin b₁ hmax fun x ↦ by
      rcases hbin.zero_or_one x b₁ with h1 | h1 <;> rcases hbin.zero_or_one x b₂ with h2 | h2 <;>
        simp [h1, h2]) (isBinaryGammaAdmissible_iff.mp hφ).2.2

/-- Under $L_{b_0}(0, 1) > 1$ for some $b_0$, the associated e-variable of any $\Gamma$-admissible
randomized test family ($\mathbf{C} \subseteq \Gamma$) is sharp under $P$. -/
theorem isSharpEVariable_eValueOfTest_of_isGammaAdmissible [IsProbabilityMeasure P]
    [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL : HasLossGtOne L)
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {δ : 𝒳 → ℬ → ℝ} (hδ : IsGammaAdmissible {P} {Q} L Γ δ) :
    IsSharpEVariable (eValueOfTest L δ) P := by
  have hsafe := simpleSafe_of_singleton (isGammaAdmissible_iff.mp hδ).1
  have hE := hsafe.isEVariable
  refine isSharpEVariable_iff.mpr ⟨hE, le_antisymm hE.integral_le_one (le_of_not_gt fun hlt ↦ ?_)⟩
  set η : ℝ := 1 - ∫ x, eValueOfTest L δ x ∂P
  have hη_pos : 0 < η := sub_pos.mpr hlt
  obtain ⟨b₀, _, hb₀pos⟩ := exists_pos_measure_lt_one_of_hasLossGtOne hL hsafe
  have hs := isSimpleTypeIRiskSafe_iff.mp hsafe
  set ε : ℝ := η / L.typeI b₀
  have hε_pos : 0 < ε := div_pos hη_pos (L.typeI_pos b₀)
  let f : 𝒳 → ℝ := fun x ↦ min 1 (δ x b₀ + ε)
  have hf : IsRandomizedTest f := isRandomizedTest_min_one_add hs.1 b₀ hε_pos.le
  have hf_ge : ∀ x, δ x b₀ ≤ f x := fun x ↦ le_min (hs.1.le_one x b₀) (by linarith)
  let φ : 𝒳 → ℬ → ℝ := updateCoord δ b₀ f
  have hφsafe : IsSimpleTypeIRiskSafe P L φ := isSimpleTypeIRiskSafe_iff.mpr
    ⟨isTestFamily_updateCoord hs.1 b₀ hf,
      aemeasurable_eValueENNReal_updateCoord hs.2.1 hf.measurable hf_ge, by
      calc typeIRisk P L φ
          ≤ ∫⁻ x, (eValueENNReal L δ x + ENNReal.ofReal (L.typeI b₀ * ε)) ∂P := by
            rw [typeIRisk_def]
            exact lintegral_mono (eValueENNReal_updateCoord_add_le hs.1 hε_pos.le)
        _ = ENNReal.ofReal (∫ x, eValueOfTest L δ x ∂P) + ENNReal.ofReal η := by
            rw [lintegral_add_right' _ aemeasurable_const, lintegral_const, measure_univ, mul_one,
              ← typeIRisk_def, hsafe.typeIRisk_eq_ofReal_integral,
              mul_div_cancel₀ _ (L.typeI_ne_zero b₀)]
        _ = 1 := by rw [← ENNReal.ofReal_add hE.integral_nonneg hη_pos.le]; simp [η]⟩
  have hpos : 0 < P {x | δ x b₀ < φ x b₀} :=
    lt_of_lt_of_le hb₀pos (measure_mono fun x hx ↦ by
      change δ x b₀ < φ x b₀
      simp only [φ, updateCoord_self, f, lt_min_iff]
      exact ⟨hx, by linarith⟩)
  exact (isGammaAdmissible_iff.mp hδ).2
    ⟨φ, isStrictlyPreferable_of_le_of_pos hPQ hQP hΓ hφsafe hs.1 (le_updateCoord hf_ge) ⟨b₀, hpos⟩⟩

/-- Under $L_{b_0}(0, 1) > 1$ for some $b_0$ and an atomless null $P$, the associated e-variable of
any binary $\Gamma$-admissible test family ($\mathbf{C} \subseteq \Gamma$) is sharp under $P$. -/
theorem isSharpEVariable_eValueOfTest_of_isBinaryGammaAdmissible [IsProbabilityMeasure P]
    [IsAtomless P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL : HasLossGtOne L)
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {φ : 𝒳 → ℬ → ℝ}
    (hφ : IsBinaryGammaAdmissible {P} {Q} L Γ φ) :
    IsSharpEVariable (eValueOfTest L φ) P := by
  classical
  have hbin := (isBinaryGammaAdmissible_iff.mp hφ).1
  have hsafe := simpleSafe_of_singleton (isBinaryGammaAdmissible_iff.mp hφ).2.1
  have hE := hsafe.isEVariable
  refine isSharpEVariable_iff.mpr ⟨hE, le_antisymm hE.integral_le_one (le_of_not_gt fun hlt ↦ ?_)⟩
  set η : ℝ := 1 - ∫ x, eValueOfTest L φ x ∂P
  have hη_pos : 0 < η := sub_pos.mpr hlt
  obtain ⟨b₀, _, hb₀pos⟩ := exists_pos_measure_lt_one_of_hasLossGtOne hL hsafe
  have hs := isSimpleTypeIRiskSafe_iff.mp hsafe
  let A : Set 𝒳 := {x | φ x b₀ = 0}
  have hA_meas : MeasurableSet A := measurableSet_eq_fun (hs.1.measurable_eval b₀) measurable_const
  have hA_eq : A = {x | φ x b₀ < 1} := by
    ext x; change φ x b₀ = 0 ↔ φ x b₀ < 1
    rcases hbin.zero_or_one x b₀ with h0 | h1
    · simp [h0]
    · simp [h1]
  set t : ℝ≥0∞ := min (P A) (ENNReal.ofReal (η / L.typeI b₀))
  have ht_pos : 0 < t :=
    lt_min (hA_eq ▸ hb₀pos) (ENNReal.ofReal_pos.mpr (div_pos hη_pos (L.typeI_pos b₀)))
  obtain ⟨A₀, hA₀_meas, hA₀_sub, hA₀_eq⟩ :=
    IsAtomless.exists_subset_measure_eq (μ := P) hA_meas (t := t) (min_le_left _ _)
  let f : 𝒳 → ℝ := fun x ↦ if x ∈ A₀ then 1 else φ x b₀
  have hf : IsRandomizedTest f := isRandomizedTest_iff.mpr
    ⟨measurable_const.ite hA₀_meas (hs.1.measurable_eval b₀), fun x ↦ by
      by_cases hx : x ∈ A₀ <;> simp [f, hx, hs.1.nonneg x b₀, hs.1.le_one x b₀]⟩
  have hf_ge : ∀ x, φ x b₀ ≤ f x := fun x ↦ by
    by_cases hx : x ∈ A₀ <;> simp [f, hx, hs.1.le_one x b₀]
  let ψ : 𝒳 → ℬ → ℝ := updateCoord φ b₀ f
  have hψbin := isBinaryTestFamily_updateCoord hbin b₀ hf fun x ↦ by
    by_cases hx : x ∈ A₀ <;> simp [f, hx, hbin.zero_or_one x b₀]
  have hψsafe : IsSimpleTypeIRiskSafe P L ψ := isSimpleTypeIRiskSafe_iff.mpr
    ⟨hψbin.isTestFamily, aemeasurable_eValueENNReal_updateCoord hs.2.1 hf.measurable hf_ge, by
      have hterm : ENNReal.ofReal (L.typeI b₀) * P A₀ ≤ ENNReal.ofReal η := by
        calc ENNReal.ofReal (L.typeI b₀) * P A₀
            ≤ ENNReal.ofReal (L.typeI b₀) * ENNReal.ofReal (η / L.typeI b₀) := by
              rw [hA₀_eq]; gcongr; exact min_le_right _ _
          _ = ENNReal.ofReal η := by
              rw [← ENNReal.ofReal_mul (L.typeI_nonneg b₀), mul_div_cancel₀ _ (L.typeI_ne_zero b₀)]
      calc typeIRisk P L ψ
          ≤ ∫⁻ x, (eValueENNReal L φ x +
              A₀.indicator (fun _ ↦ ENNReal.ofReal (L.typeI b₀)) x) ∂P := by
            rw [typeIRisk_def]; refine lintegral_mono fun x ↦ ?_
            rw [eValueENNReal_updateCoord L hf_ge x, max_le_iff]; refine ⟨le_self_add, ?_⟩
            by_cases hx : x ∈ A₀
            · simp [f, hx]
            · simp only [f, hx, ↓reduceIte, indicator_of_notMem, not_false_eq_true, add_zero]
              exact ofReal_mul_le_eValueENNReal L φ x b₀
        _ = ENNReal.ofReal (∫ x, eValueOfTest L φ x ∂P) + ENNReal.ofReal (L.typeI b₀) * P A₀ := by
            rw [lintegral_add_right' _ (measurable_const.indicator hA₀_meas).aemeasurable,
              lintegral_indicator_const hA₀_meas, ← typeIRisk_def,
              hsafe.typeIRisk_eq_ofReal_integral]
        _ ≤ ENNReal.ofReal (∫ x, eValueOfTest L φ x ∂P) + ENNReal.ofReal η := by gcongr
        _ = 1 := by rw [← ENNReal.ofReal_add hE.integral_nonneg hη_pos.le]; simp [η]⟩
  have hpos : 0 < P {x | φ x b₀ < ψ x b₀} :=
    lt_of_lt_of_le (hA₀_eq.symm ▸ ht_pos) (measure_mono fun x hx ↦ by
      have hx0 : φ x b₀ = 0 := hA₀_sub hx
      change φ x b₀ < ψ x b₀; simp [ψ, updateCoord_self, f, hx, hx0])
  exact (isBinaryGammaAdmissible_iff.mp hφ).2.2
    ⟨ψ, hψbin, isStrictlyPreferable_of_le_of_pos hPQ hQP hΓ hψsafe hs.1 (le_updateCoord hf_ge)
      ⟨b₀, hpos⟩⟩

/-- If $E_\delta \le E_\phi$ $P$-a.s. with strict inequality on a positive-measure set for some
type-I risk safe $\phi$, then $\delta$ is $\Gamma$-inadmissible for all
$\Gamma \supseteq \mathbf{C}$. -/
theorem not_isGammaAdmissible_of_eValue_ae_le_of_pos [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL : HasLossGtOne L) (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ)
    {φ δ : 𝒳 → ℬ → ℝ} (hφ : IsSimpleTypeIRiskSafe P L φ)
    (hle : eValueOfTest L δ ≤ᵐ[P] eValueOfTest L φ)
    (hpos : 0 < P {x | eValueOfTest L δ x < eValueOfTest L φ x}) :
    ¬ IsGammaAdmissible {P} {Q} L Γ δ := fun hδ ↦ by
  have hsharp := isSharpEVariable_eValueOfTest_of_isGammaAdmissible hPQ hQP hL hΓ hδ
  have hlt := integral_lt_of_ae_le_of_pos_measure
    (isSharpEVariable_iff.mp hsharp).1.integrable hφ.isEVariable.integrable hle hpos
  linarith [(isSharpEVariable_iff.mp hsharp).2, hφ.isEVariable.integral_le_one]

/-- Binary-test analogue of `not_isGammaAdmissible_of_eValue_ae_le_of_pos` for atomless $P$. -/
theorem not_isBinaryGammaAdmissible_of_eValue_ae_le_of_pos [IsProbabilityMeasure P] [IsAtomless P]
    [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL : HasLossGtOne L)
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {φ δ : 𝒳 → ℬ → ℝ} (hφ : IsSimpleTypeIRiskSafe P L φ)
    (hle : eValueOfTest L δ ≤ᵐ[P] eValueOfTest L φ)
    (hpos : 0 < P {x | eValueOfTest L δ x < eValueOfTest L φ x}) :
    ¬ IsBinaryGammaAdmissible {P} {Q} L Γ δ := fun hδ ↦ by
  have hsharp := isSharpEVariable_eValueOfTest_of_isBinaryGammaAdmissible hPQ hQP hL hΓ hδ
  have hlt := integral_lt_of_ae_le_of_pos_measure
    (isSharpEVariable_iff.mp hsharp).1.integrable hφ.isEVariable.integrable hle hpos
  linarith [(isSharpEVariable_iff.mp hsharp).2, hφ.isEVariable.integral_le_one]

/-! ### Canonical representation and upper bound for randomized test families -/

/-- Every $\Gamma$-admissible randomized test family ($\mathbf{C} \subseteq \Gamma$) satisfies
$\delta(X, b) = \min\{1, E_\delta(X) / L_b(0, 1)\}$ $P$-almost surely for every
$b \in \mathcal{B}$. -/
theorem isCanonicalRandomized_of_isGammaAdmissible [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {δ : 𝒳 → ℬ → ℝ} (hδ : IsGammaAdmissible {P} {Q} L Γ δ) :
    IsCanonicalRandomized P L δ := by
  have hsafe := simpleSafe_of_singleton (isGammaAdmissible_iff.mp hδ).1
  have hs := isSimpleTypeIRiskSafe_iff.mp hsafe
  let g : 𝒳 → ℝ≥0∞ := hs.2.1.mk (eValueENNReal L δ)
  let E' : 𝒳 → ℝ := fun x ↦ (g x).toReal
  have hE'_meas : Measurable E' := hs.2.1.measurable_mk.ennreal_toReal
  refine isCanonicalRandomized_iff.mpr fun b ↦ ?_
  have hle_ae : ∀ᵐ x ∂P, δ x b ≤ min 1 (eValueOfTest L δ x / L.typeI b) :=
    hsafe.ae_eValueENNReal_ne_top.mono fun x hfin ↦
      le_min (hs.1.le_one x b) ((le_div_iff₀' (L.typeI_pos b)).mpr (mul_le_eValueOfTest hfin b))
  have hbound : ∀ᵐ x ∂P,
      ENNReal.ofReal (L.typeI b * min 1 (E' x / L.typeI b)) ≤ eValueENNReal L δ x := by
    filter_upwards [hs.2.1.ae_eq_mk, hsafe.ae_eValueENNReal_ne_top] with x hxg hfin
    have hmul : L.typeI b * min 1 (E' x / L.typeI b) ≤ eValueOfTest L δ x :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (L.typeI_nonneg b)).trans_eq
        (by rw [mul_div_cancel₀ _ (L.typeI_ne_zero b)]; simp only [E', g, ← hxg, eValueOfTest_def])
    exact (ENNReal.ofReal_le_ofReal hmul).trans_eq
      (by rw [eValueOfTest_def, ENNReal.ofReal_toReal hfin])
  have hge' : ∀ᵐ x ∂P, min 1 (E' x / L.typeI b) ≤ δ x b :=
    ae_le_of_updateCoord_inadmissible hPQ hQP hΓ hsafe
      (measurable_const.min (hE'_meas.div_const (L.typeI b))) (fun _ ↦ min_le_left _ _) hbound
      (Pred := fun _ ↦ True) trivial (fun ⟨φ, _, hst⟩ ↦ (isGammaAdmissible_iff.mp hδ).2 ⟨φ, hst⟩)
  filter_upwards [hle_ae, hge', hs.2.1.ae_eq_mk] with x h1 h2 hxg
  have hE'x : E' x = eValueOfTest L δ x := by simp only [E', g, ← hxg, eValueOfTest_def]
  exact le_antisymm h1 (hE'x ▸ h2)

/-- If $0 \le E \le \sup_b L_b(0, 1)$ $P$-a.s., then `eValueOfTest L (randomizedTestOfE L E)`
recovers $E$ $P$-almost surely. -/
theorem eValueOfTest_randomizedTestOfE_ae_eq {E : 𝒳 → ℝ} (hnn : 0 ≤ᵐ[P] E)
    (hle : ∀ᵐ x ∂P, ENNReal.ofReal (E x) ≤ supTypeILoss L) :
    eValueOfTest L (randomizedTestOfE L E) =ᵐ[P] E := by
  filter_upwards [hnn, hle] with x hx hsup
  rw [eValueOfTest_def, eValueENNReal_randomizedTestOfE hx, min_eq_left hsup,
    ENNReal.toReal_ofReal hx]

/-- If an e-variable $E$ exceeds $\sup_b L_b(0, 1)$ with positive $P$-measure, then
`randomizedTestOfE L E` is $\Gamma$-inadmissible for every $\Gamma \supseteq \mathbf{C}$. -/
theorem not_isGammaAdmissible_randomizedTestOfE_of_gt_sup [IsProbabilityMeasure P]
    [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL : HasLossGtOne L)
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {E : 𝒳 → ℝ} (hnn : ∀ x, 0 ≤ E x) (hE : IsEVariable E P)
    (hpos : 0 < P {x | supTypeILoss L < ENNReal.ofReal (E x)}) :
    ¬ IsGammaAdmissible {P} {Q} L Γ (randomizedTestOfE L E) := fun hadm ↦ by
  have hsharp := isSharpEVariable_eValueOfTest_of_isGammaAdmissible hPQ hQP hL hΓ hadm
  have hle : eValueOfTest L (randomizedTestOfE L E) ≤ᵐ[P] E := Eventually.of_forall fun x ↦ by
    rw [eValueOfTest_def, eValueENNReal_randomizedTestOfE (hnn x)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)).trans_eq
      (ENNReal.toReal_ofReal (hnn x))
  have hpos_lt : 0 < P {x | eValueOfTest L (randomizedTestOfE L E) x < E x} :=
    lt_of_lt_of_le hpos (measure_mono fun x hx ↦ by
      change eValueOfTest L (randomizedTestOfE L E) x < E x
      rw [eValueOfTest_def, eValueENNReal_randomizedTestOfE (hnn x), min_eq_right (le_of_lt hx)]
      exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hx).trans_eq
        (ENNReal.toReal_ofReal (hnn x)))
  have hlt := integral_lt_of_ae_le_of_pos_measure
    (isSharpEVariable_iff.mp hsharp).1.integrable hE.integrable hle hpos_lt
  linarith [(isSharpEVariable_iff.mp hsharp).2, hE.integral_le_one]

/-- If `randomizedTestOfE L E` is $\Gamma$-admissible ($\mathbf{C} \subseteq \Gamma$), then
$E(X) \le \sup_b L_b(0, 1)$ holds $P$-almost surely. -/
theorem ae_le_supTypeILoss_of_isGammaAdmissible_randomizedTestOfE [IsProbabilityMeasure P]
    [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL : HasLossGtOne L)
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {E : 𝒳 → ℝ} (hnn : ∀ x, 0 ≤ E x) (hE : IsEVariable E P)
    (hadm : IsGammaAdmissible {P} {Q} L Γ (randomizedTestOfE L E)) :
    ∀ᵐ x ∂P, ENNReal.ofReal (E x) ≤ supTypeILoss L := by
  by_contra hnot; rw [ae_iff] at hnot
  exact not_isGammaAdmissible_randomizedTestOfE_of_gt_sup hPQ hQP hL hΓ hnn hE
    (by simpa only [not_le] using pos_iff_ne_zero.mpr hnot) hadm

/-- If `randomizedTestOfE L E` is $\Gamma$-admissible ($\mathbf{C} \subseteq \Gamma$), then its
associated e-variable recovers $E$ $P$-almost surely. -/
theorem eValueOfTest_randomizedTestOfE_ae_eq_of_isGammaAdmissible [IsProbabilityMeasure P]
    [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL : HasLossGtOne L)
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {E : 𝒳 → ℝ} (hnn : ∀ x, 0 ≤ E x) (hE : IsEVariable E P)
    (hadm : IsGammaAdmissible {P} {Q} L Γ (randomizedTestOfE L E)) :
    eValueOfTest L (randomizedTestOfE L E) =ᵐ[P] E :=
  eValueOfTest_randomizedTestOfE_ae_eq (Eventually.of_forall hnn)
    (ae_le_supTypeILoss_of_isGammaAdmissible_randomizedTestOfE hPQ hQP hL hΓ hnn hE hadm)

/-! ### Canonical representation and compatibility for binary test families -/

/-- Every binary $\Gamma$-admissible test family ($\mathbf{C} \subseteq \Gamma$) satisfies
$\varphi(X, b) = \mathbf{1}\{L_b(0, 1) \le E_\varphi(X)\}$ $P$-almost surely for every $b$. -/
theorem isCanonicalBinary_of_isBinaryGammaAdmissible [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {φ : 𝒳 → ℬ → ℝ} (hφ : IsBinaryGammaAdmissible {P} {Q} L Γ φ) :
    IsCanonicalBinary P L φ := by
  have hbin := (isBinaryGammaAdmissible_iff.mp hφ).1
  have hsafe := simpleSafe_of_singleton (isBinaryGammaAdmissible_iff.mp hφ).2.1
  have hs := isSimpleTypeIRiskSafe_iff.mp hsafe
  let g : 𝒳 → ℝ≥0∞ := hs.2.1.mk (eValueENNReal L φ)
  let E' : 𝒳 → ℝ := fun x ↦ (g x).toReal
  have hE'_meas : Measurable E' := hs.2.1.measurable_mk.ennreal_toReal
  refine isCanonicalBinary_iff.mpr fun b ↦ ?_
  have hle_ae : ∀ᵐ x ∂P, φ x b ≤ if L.typeI b ≤ eValueOfTest L φ x then 1 else 0 :=
    hsafe.ae_eValueENNReal_ne_top.mono fun x hfin ↦ by
      split_ifs with hle
      · exact hs.1.le_one x b
      · rcases hbin.zero_or_one x b with h0 | h1
        · simp [h0]
        · exact absurd (by simpa [h1] using mul_le_eValueOfTest hfin b) hle
  have hind_m : Measurable fun x ↦ if L.typeI b ≤ E' x then (1 : ℝ) else 0 :=
    measurable_const.ite (measurableSet_le measurable_const hE'_meas) measurable_const
  have hbound : ∀ᵐ x ∂P,
      ENNReal.ofReal (L.typeI b * (if L.typeI b ≤ E' x then 1 else 0)) ≤ eValueENNReal L φ x := by
    filter_upwards [hs.2.1.ae_eq_mk, hsafe.ae_eValueENNReal_ne_top] with x hxg hfin
    have hE'x : E' x = eValueOfTest L φ x := by simp only [E', g, ← hxg, eValueOfTest_def]
    have h2 : L.typeI b * (if L.typeI b ≤ E' x then 1 else 0) ≤ eValueOfTest L φ x := by
      split_ifs with hcond
      · simpa [hE'x] using hcond
      · simpa using eValueOfTest_nonneg L φ x
    exact (ENNReal.ofReal_le_ofReal h2).trans_eq
      (by rw [eValueOfTest_def, ENNReal.ofReal_toReal hfin])
  have hmax : IsRandomizedTest (fun x ↦ max (φ x b) (if L.typeI b ≤ E' x then 1 else 0)) :=
    isRandomizedTest_iff.mpr ⟨(hs.1.measurable_eval b).max hind_m, fun x ↦
      ⟨le_max_of_le_left (hs.1.nonneg x b),
        max_le (hs.1.le_one x b) (by split_ifs <;> norm_num)⟩⟩
  have hge' : ∀ᵐ x ∂P, (if L.typeI b ≤ E' x then 1 else 0) ≤ φ x b :=
    ae_le_of_updateCoord_inadmissible hPQ hQP hΓ hsafe hind_m (fun _ ↦ by split_ifs <;> norm_num)
      hbound (isBinaryTestFamily_updateCoord hbin b hmax fun x ↦ by
        rcases hbin.zero_or_one x b with h0 | h1
        · by_cases hc : L.typeI b ≤ E' x <;> simp [h0, hc]
        · by_cases hc : L.typeI b ≤ E' x <;> simp [h1, hc])
      (isBinaryGammaAdmissible_iff.mp hφ).2.2
  filter_upwards [hle_ae, hge', hs.2.1.ae_eq_mk] with x h1 h2 hxg
  have hE'x : E' x = eValueOfTest L φ x := by simp only [E', g, ← hxg, eValueOfTest_def]
  exact le_antisymm h1 (hE'x ▸ h2)

/-- If $E$ is left-closure compatible with $\mathcal{L}$, then `eValueOfTest L (binaryTestOfE L E)`
recovers $E$ $P$-almost surely. -/
theorem eValueOfTest_binaryTestOfE_ae_eq_of_isLeftClosureCompatible {E : 𝒳 → ℝ}
    (hE : IsEVariable E P) (hcompat : IsLeftClosureCompatible P L E) :
    eValueOfTest L (binaryTestOfE L E) =ᵐ[P] E := by
  rw [isLeftClosureCompatible_def] at hcompat
  filter_upwards [hE.ae_nonneg, hcompat] with x hx hmem
  rw [eValueOfTest_def, (eValueENNReal_binaryTestOfE_eq_iff hx).mpr hmem, ENNReal.toReal_ofReal hx]

/-- If `binaryTestOfE L E` is binary $\Gamma$-admissible ($\mathbf{C} \subseteq \Gamma$) for an
atomless null $P$, then its associated e-variable equals $E$ $P$-almost surely. -/
theorem eValueOfTest_binaryTestOfE_ae_eq_of_isBinaryGammaAdmissible [IsProbabilityMeasure P]
    [IsAtomless P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL : HasLossGtOne L)
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {E : 𝒳 → ℝ} (hE : IsEVariable E P)
    (hadm : IsBinaryGammaAdmissible {P} {Q} L Γ (binaryTestOfE L E)) :
    eValueOfTest L (binaryTestOfE L E) =ᵐ[P] E := by
  have hsharp := isSharpEVariable_eValueOfTest_of_isBinaryGammaAdmissible hPQ hQP hL hΓ hadm
  have hle : eValueOfTest L (binaryTestOfE L E) ≤ᵐ[P] E := hE.ae_nonneg.mono fun x hx ↦ by
    rw [eValueOfTest_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eValueENNReal_binaryTestOfE_le L E x)).trans_eq (ENNReal.toReal_ofReal hx)
  have hnn : 0 ≤ᵐ[P] fun x ↦ E x - eValueOfTest L (binaryTestOfE L E) x :=
    hle.mono fun _ hx ↦ sub_nonneg.mpr hx
  have hint_sub := hE.integrable.sub (isSharpEVariable_iff.mp hsharp).1.integrable
  have hdiff_le : ∫ x, (E x - eValueOfTest L (binaryTestOfE L E) x) ∂P ≤ 0 := by
    rw [integral_sub hE.integrable (isSharpEVariable_iff.mp hsharp).1.integrable,
      (isSharpEVariable_iff.mp hsharp).2]
    linarith [hE.integral_le_one]
  exact ((integral_eq_zero_iff_of_nonneg_ae hnn hint_sub).mp
    (le_antisymm hdiff_le (integral_nonneg_of_ae hnn))).mono fun _ hx ↦ (sub_eq_zero.mp hx).symm

/-- If `binaryTestOfE L E` is binary $\Gamma$-admissible ($\mathbf{C} \subseteq \Gamma$) for an
atomless null $P$, then $E$ is left-closure compatible with $\mathcal{L}$. -/
theorem isLeftClosureCompatible_of_isBinaryGammaAdmissible_binaryTestOfE [IsProbabilityMeasure P]
    [IsAtomless P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL : HasLossGtOne L)
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {E : 𝒳 → ℝ} (hE : IsEVariable E P)
    (hadm : IsBinaryGammaAdmissible {P} {Q} L Γ (binaryTestOfE L E)) :
    IsLeftClosureCompatible P L E := by
  have heq := eValueOfTest_binaryTestOfE_ae_eq_of_isBinaryGammaAdmissible hPQ hQP hL hΓ hE hadm
  have hsafe := simpleSafe_of_singleton (isBinaryGammaAdmissible_iff.mp hadm).2.1
  rw [isLeftClosureCompatible_def]
  filter_upwards [hE.ae_nonneg, heq, hsafe.ae_eValueENNReal_ne_top] with x hx hxeq hfin
  refine (eValueENNReal_binaryTestOfE_eq_iff hx).mp ?_
  rw [← hxeq, eValueOfTest_def, ENNReal.ofReal_toReal hfin]

/-- When the loss span $\mathcal{L}$ is closed in $\mathbb{R}$, binary $\Gamma$-admissibility of
`binaryTestOfE L E` implies compatibility $E(X) \in \mathcal{L} \cup \{0\}$ $P$-almost surely. -/
theorem isCompatible_of_isBinaryGammaAdmissible_binaryTestOfE [IsProbabilityMeasure P]
    [IsAtomless P] [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL : HasLossGtOne L)
    (hclosed : IsClosed (lossSpan L)) (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {E : 𝒳 → ℝ}
    (hE : IsEVariable E P) (hadm : IsBinaryGammaAdmissible {P} {Q} L Γ (binaryTestOfE L E)) :
    IsCompatible P L E :=
  (isLeftClosureCompatible_iff_isCompatible hclosed).mp
    (isLeftClosureCompatible_of_isBinaryGammaAdmissible_binaryTestOfE hPQ hQP hL hΓ hE hadm)

private lemma exists_seq_tendsto_supTypeILoss (L : LossFamily ℬ) (hL : HasLossGtOne L) :
    ∃ seq : ℕ → ℬ, ⨆ n : ℕ, ENNReal.ofReal (L.typeI (seq n)) = supTypeILoss L := by
  classical
  by_cases htop : supTypeILoss L = ∞
  · have hex : ∀ n : ℕ, ∃ b : ℬ, (n : ℝ≥0∞) < ENNReal.ofReal (L.typeI b) := fun n ↦
      lt_iSup_iff.mp (by rw [← supTypeILoss_def, htop]; exact ENNReal.natCast_lt_top n)
    refine ⟨fun n ↦ (hex n).choose, le_antisymm (iSup_le fun n ↦ le_supTypeILoss L _) ?_⟩
    rw [htop]
    refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hc.ne
    exact lt_of_lt_of_le (hn.trans (hex n).choose_spec)
      (le_iSup (fun k ↦ ENNReal.ofReal (L.typeI (hex k).choose)) n)
  · obtain ⟨b₀, hb₀⟩ := hasLossGtOne_iff.mp hL
    set s : ℝ := (supTypeILoss L).toReal
    have hs_eq : supTypeILoss L = ENNReal.ofReal s := (ENNReal.ofReal_toReal htop).symm
    have hs_pos : 0 < s := by
      have h1 : (1 : ℝ≥0∞) < supTypeILoss L :=
        lt_of_lt_of_le (by simpa using (ENNReal.ofReal_lt_ofReal_iff (L.typeI_pos b₀)).mpr hb₀)
          (le_supTypeILoss L b₀)
      have := ENNReal.toReal_strict_mono htop h1
      simpa [s] using zero_lt_one.trans this
    have hex : ∀ n : ℕ, ∃ b : ℬ,
        ENNReal.ofReal (s - 1 / ((n : ℝ) + 1)) < ENNReal.ofReal (L.typeI b) := fun n ↦ by
      refine lt_iSup_iff.mp ?_
      rw [← supTypeILoss_def, hs_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr (by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
    refine ⟨fun n ↦ (hex n).choose, le_antisymm (iSup_le fun n ↦ le_supTypeILoss L _) ?_⟩
    rw [hs_eq]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
    have hreal : s - 1 / ((n : ℝ) + 1) < L.typeI (hex n).choose :=
      (ENNReal.ofReal_lt_ofReal_iff (L.typeI_pos _)).mp (hex n).choose_spec
    calc ENNReal.ofReal s
        ≤ ENNReal.ofReal (L.typeI (hex n).choose + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (L.typeI (hex n).choose) + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (L.typeI_nonneg _) (NNReal.coe_nonneg _),
            ENNReal.ofReal_coe_nnreal]
      _ ≤ (⨆ k : ℕ, ENNReal.ofReal (L.typeI (hex k).choose)) + (ε : ℝ≥0∞) := by
          gcongr; exact le_iSup (fun k ↦ ENNReal.ofReal (L.typeI (hex k).choose)) n

/-- Lemma 4.1, randomized case under the literal per-scenario dominance
hypothesis $\forall b \in \mathcal{B},\, \delta(X, b) \le \phi(X, b)$ $P$-a.s. -/
theorem not_isGammaAdmissible_of_forall_ae_le_of_pos [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL : HasLossGtOne L) (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ)
    {φ δ : 𝒳 → ℬ → ℝ} (hφ : IsSimpleTypeIRiskSafe P L φ)
    (hle : ∀ b : ℬ, ∀ᵐ x ∂P, δ x b ≤ φ x b)
    (hpos : ∃ bStar : ℬ, 0 < P {x | δ x bStar < φ x bStar}) :
    ¬ IsGammaAdmissible {P} {Q} L Γ δ := fun hδ ↦ by
  obtain ⟨bStar, hbStar⟩ := hpos
  have hsafe := simpleSafe_of_singleton (isGammaAdmissible_iff.mp hδ).1
  have hδtf := (isSimpleTypeIRiskSafe_iff.mp hsafe).1
  have hφtf := (isSimpleTypeIRiskSafe_iff.mp hφ).1
  have hsharp := isSharpEVariable_eValueOfTest_of_isGammaAdmissible hPQ hQP hL hΓ hδ
  have hcan :=
    isCanonicalRandomized_iff.mp (isCanonicalRandomized_of_isGammaAdmissible hPQ hQP hΓ hδ)
  obtain ⟨seq, hseq⟩ := exists_seq_tendsto_supTypeILoss L hL
  have hall_n : ∀ᵐ x ∂P, ∀ n : ℕ,
      δ x (seq n) = min 1 (eValueOfTest L δ x / L.typeI (seq n)) ∧ δ x (seq n) ≤ φ x (seq n) :=
    ae_all_iff.mpr fun n ↦ (hcan (seq n)).and (hle (seq n))
  have hEle : eValueOfTest L δ ≤ᵐ[P] eValueOfTest L φ := by
    filter_upwards [hall_n, hsafe.ae_eValueENNReal_ne_top, hφ.ae_eValueENNReal_ne_top] with
      x hxn hfinδ hfinφ
    have hE_le : eValueENNReal L δ x ≤ eValueENNReal L φ x := by
      have hsup : eValueENNReal L δ x ≤ supTypeILoss L := eValueENNReal_le_supTypeILoss hδtf x
      have hmin : eValueENNReal L δ x =
          min (ENNReal.ofReal (eValueOfTest L δ x)) (supTypeILoss L) := by
        rw [eValueOfTest_def, ENNReal.ofReal_toReal hfinδ, min_eq_left hsup]
      rw [hmin, ← hseq]
      refine le_of_forall_lt fun c hc ↦ ?_
      have hc1 : c < ENNReal.ofReal (eValueOfTest L δ x) := lt_of_lt_of_le hc (min_le_left _ _)
      have hc2 : c < ⨆ n : ℕ, ENNReal.ofReal (L.typeI (seq n)) :=
        lt_of_lt_of_le hc (min_le_right _ _)
      obtain ⟨n, hn⟩ := lt_iSup_iff.mp hc2
      have hterm : min (ENNReal.ofReal (eValueOfTest L δ x)) (ENNReal.ofReal (L.typeI (seq n))) =
          ENNReal.ofReal (L.typeI (seq n) * δ x (seq n)) := by
        rw [(hxn n).1, mul_min_of_nonneg _ _ (L.typeI_nonneg _), mul_one,
          mul_div_cancel₀ _ (L.typeI_ne_zero _),
          Monotone.map_min (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h), min_comm]
      have hlt : c < ENNReal.ofReal (L.typeI (seq n) * δ x (seq n)) := by
        rw [← hterm]; exact lt_min hc1 hn
      exact lt_of_lt_of_le hlt ((ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hxn n).2 (L.typeI_nonneg _))).trans
        (ofReal_mul_le_eValueENNReal L φ x (seq n)))
    rw [eValueOfTest_def, eValueOfTest_def]
    exact ENNReal.toReal_mono hfinφ hE_le
  have hEeq : eValueOfTest L δ =ᵐ[P] eValueOfTest L φ := by
    have hnn : 0 ≤ᵐ[P] fun x ↦ eValueOfTest L φ x - eValueOfTest L δ x :=
      hEle.mono fun _ hx ↦ sub_nonneg.mpr hx
    have hint := hφ.isEVariable.integrable.sub (isSharpEVariable_iff.mp hsharp).1.integrable
    have hle0 : ∫ x, (eValueOfTest L φ x - eValueOfTest L δ x) ∂P ≤ 0 := by
      rw [integral_sub hφ.isEVariable.integrable (isSharpEVariable_iff.mp hsharp).1.integrable,
        (isSharpEVariable_iff.mp hsharp).2]
      linarith [hφ.isEVariable.integral_le_one]
    exact ((integral_eq_zero_iff_of_nonneg_ae hnn hint).mp
      (le_antisymm hle0 (integral_nonneg_of_ae hnn))).mono fun _ hx ↦ (sub_eq_zero.mp hx).symm
  have hφ_le_δ : ∀ᵐ x ∂P, φ x bStar ≤ δ x bStar := by
    filter_upwards [hcan bStar, hEeq, hφ.ae_eValueENNReal_ne_top] with x hxcan hxE hfinφ
    rw [hxcan, hxE]
    exact le_min (hφtf.le_one x bStar)
      ((le_div_iff₀' (L.typeI_pos bStar)).mpr (mul_le_eValueOfTest hfinφ bStar))
  exact hbStar.ne' (measure_mono_null (fun x hx ↦ not_le.mpr hx) (ae_iff.mp hφ_le_δ))

private lemma exists_countable_left_approx (L : LossFamily ℬ) :
    ∃ D : Set ℬ, D.Countable ∧ ∀ v ∈ lossSpanLeftClosure L,
      ENNReal.ofReal v = ⨆ b ∈ D, if L.typeI b ≤ v then ENNReal.ofReal (L.typeI b) else 0 := by
  classical
  let f₁ : ℚ × ℚ → Set ℬ := fun p ↦
    if h : ∃ b : ℬ, (p.1 : ℝ) < L.typeI b ∧ L.typeI b < (p.2 : ℝ) then {h.choose} else ∅
  let f₂ : ℚ → Set ℬ := fun q ↦
    if h : ∃ b : ℬ, (q : ℝ) < L.typeI b ∧ ∀ b' : ℬ, L.typeI b' ≤ (q : ℝ) ∨ L.typeI b ≤ L.typeI b'
    then {h.choose} else ∅
  let D : Set ℬ := (⋃ p : ℚ × ℚ, f₁ p) ∪ (⋃ q : ℚ, f₂ q)
  have hD : D.Countable := (Set.countable_iUnion fun p ↦ by
    dsimp only [f₁]; split_ifs <;> simp).union (Set.countable_iUnion fun q ↦ by
    dsimp only [f₂]; split_ifs <;> simp)
  refine ⟨D, hD, fun v hv ↦ le_antisymm ?_ ?_⟩
  · rcases mem_lossSpanLeftClosure_iff.mp hv with ⟨hv0, rfl | happrox⟩
    · simp
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      by_cases hiso : ∃ q : ℚ, (q : ℝ) < v ∧ ∀ b' : ℬ, L.typeI b' ≤ (q : ℝ) ∨ v ≤ L.typeI b'
      · obtain ⟨q, hqv, hmin⟩ := hiso
        obtain ⟨b, hb1, hb2⟩ := happrox (v - (q : ℝ)) (sub_pos.mpr hqv)
        have hvb : L.typeI b = v := le_antisymm hb2 ((hmin b).resolve_left (by linarith))
        have hex : ∃ b₀ : ℬ, (q : ℝ) < L.typeI b₀ ∧
            ∀ b' : ℬ, L.typeI b' ≤ (q : ℝ) ∨ L.typeI b₀ ≤ L.typeI b' :=
          ⟨b, hvb ▸ hqv, fun b' ↦ hvb ▸ hmin b'⟩
        have hmem : hex.choose ∈ D := Or.inr (Set.mem_iUnion.mpr ⟨q, by simp [f₂, hex]⟩)
        have heq : L.typeI hex.choose = v := le_antisymm
          ((hex.choose_spec.2 b).resolve_left (not_le.mpr (hvb ▸ hqv)) |>.trans_eq hvb)
          ((hmin hex.choose).resolve_left (not_le.mpr hex.choose_spec.1))
        calc ENNReal.ofReal v = ENNReal.ofReal (L.typeI hex.choose) := by rw [heq]
          _ ≤ ⨆ b ∈ D, if L.typeI b ≤ v then ENNReal.ofReal (L.typeI b) else 0 :=
              le_iSup₂_of_le hex.choose hmem (by simp [heq])
          _ ≤ (⨆ b ∈ D, if L.typeI b ≤ v then ENNReal.ofReal (L.typeI b) else 0) + ε := le_self_add
      · obtain ⟨q₁, hq₁lo, hq₁hi⟩ := exists_rat_btwn (show v - (ε : ℝ) < v by
          linarith [NNReal.coe_pos.mpr hε])
        obtain ⟨q₂, hq₂lo, hq₂hi⟩ := exists_rat_btwn hq₁hi
        have hnot : ¬ ∀ b' : ℬ, L.typeI b' ≤ (q₂ : ℝ) ∨ v ≤ L.typeI b' :=
          fun h ↦ hiso ⟨q₂, hq₂hi, h⟩
        push Not at hnot
        obtain ⟨b, hb1, hb2⟩ := hnot
        obtain ⟨q₃, hq₃lo, hq₃hi⟩ := exists_rat_btwn hb2
        have hex : ∃ b₀ : ℬ, (q₂ : ℝ) < L.typeI b₀ ∧ L.typeI b₀ < (q₃ : ℝ) := ⟨b, hb1, hq₃lo⟩
        have hmem : hex.choose ∈ D := Or.inl (Set.mem_iUnion.mpr ⟨(q₂, q₃), by simp [f₁, hex]⟩)
        have hle_v : L.typeI hex.choose ≤ v := hex.choose_spec.2.le.trans hq₃hi.le
        have hlo_v : v - (ε : ℝ) < L.typeI hex.choose :=
          hq₁lo.trans (hq₂lo.trans hex.choose_spec.1)
        calc ENNReal.ofReal v
            ≤ ENNReal.ofReal (L.typeI hex.choose + (ε : ℝ)) :=
              ENNReal.ofReal_le_ofReal (by linarith)
          _ = ENNReal.ofReal (L.typeI hex.choose) + (ε : ℝ≥0∞) := by
              rw [ENNReal.ofReal_add (L.typeI_nonneg _) (NNReal.coe_nonneg _),
                ENNReal.ofReal_coe_nnreal]
          _ ≤ (⨆ b ∈ D, if L.typeI b ≤ v then ENNReal.ofReal (L.typeI b) else 0) + ε := by
              gcongr; exact le_iSup₂_of_le hex.choose hmem (by simp [hle_v])
  · refine iSup₂_le fun b _ ↦ ?_
    split_ifs with h
    · exact ENNReal.ofReal_le_ofReal h
    · exact zero_le

/-- Lemma 4.1, binary case under the literal per-scenario dominance
hypothesis $\forall b \in \mathcal{B},\, \delta(X, b) \le \phi(X, b)$ $P$-a.s. -/
theorem not_isBinaryGammaAdmissible_of_forall_ae_le_of_pos [IsProbabilityMeasure P] [IsAtomless P]
    [IsFiniteMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL : HasLossGtOne L)
    (hΓ : constAdversaries 𝒳 ℬ ⊆ Γ) {φ δ : 𝒳 → ℬ → ℝ} (hφbin : IsBinaryTestFamily φ)
    (hφ : IsSimpleTypeIRiskSafe P L φ) (hle : ∀ b : ℬ, ∀ᵐ x ∂P, δ x b ≤ φ x b)
    (hpos : ∃ bStar : ℬ, 0 < P {x | δ x bStar < φ x bStar}) :
    ¬ IsBinaryGammaAdmissible {P} {Q} L Γ δ := fun hδ ↦ by
  obtain ⟨bStar, hbStar⟩ := hpos
  have hδbin := (isBinaryGammaAdmissible_iff.mp hδ).1
  have hsafe := simpleSafe_of_singleton (isBinaryGammaAdmissible_iff.mp hδ).2.1
  have hsharp := isSharpEVariable_eValueOfTest_of_isBinaryGammaAdmissible hPQ hQP hL hΓ hδ
  have hcan := isCanonicalBinary_iff.mp (isCanonicalBinary_of_isBinaryGammaAdmissible hPQ hQP hΓ hδ)
  obtain ⟨D, hD, hDapprox⟩ := exists_countable_left_approx L
  have hall_D : ∀ᵐ x ∂P, ∀ b ∈ D,
      δ x b = (if L.typeI b ≤ eValueOfTest L δ x then 1 else 0) ∧ δ x b ≤ φ x b :=
    (ae_ball_iff hD).mpr fun b _ ↦ (hcan b).and (hle b)
  have hEle : eValueOfTest L δ ≤ᵐ[P] eValueOfTest L φ := by
    filter_upwards [hall_D, hsafe.ae_eValueENNReal_ne_top, hφ.ae_eValueENNReal_ne_top] with
      x hxD hfinδ hfinφ
    have hmem : eValueOfTest L δ x ∈ lossSpanLeftClosure L := by
      refine mem_lossSpanLeftClosure_iff.mpr ⟨eValueOfTest_nonneg L δ x, ?_⟩
      by_cases h0 : eValueOfTest L δ x = 0
      · exact Or.inl h0
      · right
        intro ε hε
        have hposE : 0 < eValueOfTest L δ x :=
          lt_of_le_of_ne (eValueOfTest_nonneg L δ x) (Ne.symm h0)
        have hlt : ENNReal.ofReal (eValueOfTest L δ x - ε) < eValueENNReal L δ x := by
          rw [← ENNReal.ofReal_toReal hfinδ, ← eValueOfTest_def]
          exact (ENNReal.ofReal_lt_ofReal_iff hposE).mpr (by linarith)
        rw [eValueENNReal_def, lt_iSup_iff] at hlt
        obtain ⟨b, hb⟩ := hlt
        rcases hδbin.zero_or_one x b with hδ0 | hδ1
        · simp [hδ0] at hb
        · refine ⟨b, ?_, ?_⟩
          · rw [hδ1, mul_one] at hb
            exact (ENNReal.ofReal_lt_ofReal_iff (L.typeI_pos b)).mp hb
          · simpa [hδ1] using mul_le_eValueOfTest hfinδ b
    have hE_le : eValueENNReal L δ x ≤ eValueENNReal L φ x := by
      rw [← ENNReal.ofReal_toReal hfinδ, ← eValueOfTest_def, hDapprox _ hmem]
      refine iSup₂_le fun b hbD ↦ ?_
      split_ifs with hle_b
      · have hδ1 : δ x b = 1 := by simp [(hxD b hbD).1, hle_b]
        have hφ_ge : 1 ≤ φ x b := hδ1 ▸ (hxD b hbD).2
        calc ENNReal.ofReal (L.typeI b)
            = ENNReal.ofReal (L.typeI b * 1) := by rw [mul_one]
          _ ≤ ENNReal.ofReal (L.typeI b * φ x b) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hφ_ge (L.typeI_nonneg b))
          _ ≤ eValueENNReal L φ x := ofReal_mul_le_eValueENNReal L φ x b
      · exact zero_le
    rw [eValueOfTest_def, eValueOfTest_def]
    exact ENNReal.toReal_mono hfinφ hE_le
  have hEeq : eValueOfTest L δ =ᵐ[P] eValueOfTest L φ := by
    have hnn : 0 ≤ᵐ[P] fun x ↦ eValueOfTest L φ x - eValueOfTest L δ x :=
      hEle.mono fun _ hx ↦ sub_nonneg.mpr hx
    have hint := hφ.isEVariable.integrable.sub (isSharpEVariable_iff.mp hsharp).1.integrable
    have hle0 : ∫ x, (eValueOfTest L φ x - eValueOfTest L δ x) ∂P ≤ 0 := by
      rw [integral_sub hφ.isEVariable.integrable (isSharpEVariable_iff.mp hsharp).1.integrable,
        (isSharpEVariable_iff.mp hsharp).2]
      linarith [hφ.isEVariable.integral_le_one]
    exact ((integral_eq_zero_iff_of_nonneg_ae hnn hint).mp
      (le_antisymm hle0 (integral_nonneg_of_ae hnn))).mono fun _ hx ↦ (sub_eq_zero.mp hx).symm
  have hφ_le_δ : ∀ᵐ x ∂P, φ x bStar ≤ δ x bStar := by
    filter_upwards [hcan bStar, hEeq, hφ.ae_eValueENNReal_ne_top] with x hxcan hxE hfinφ
    rw [hxcan, hxE]
    split_ifs with hle_b
    · exact hφbin.isTestFamily.le_one x bStar
    · rcases hφbin.zero_or_one x bStar with h0 | h1
      · simp [h0]
      · exact absurd (by simpa [h1] using mul_le_eValueOfTest hfinφ bStar) hle_b
  exact hbStar.ne' (measure_mono_null (fun x hx ↦ not_le.mpr hx) (ae_iff.mp hφ_le_δ))

end SimpleNullAlt

end Papers.arxiv_2508_00770

end
