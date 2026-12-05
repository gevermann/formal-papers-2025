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

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import TauCeti.Probability.Cdf

/-!
# Classification of Binary $\mathbf{C}$-Admissible Post-Hoc Test Families

This module formalizes the characterization of binary $\mathbf{C}$-admissible post-hoc test
families for continuous simple hypotheses $P$ and $Q$ from Chugg, Lardy, Ramdas, and Grünwald,
*On admissibility in post-hoc hypothesis testing* (`arXiv:2508.00770`), under standard Lean axioms.

## Main declarations

- `isAtomless_of_nullSingletonClass_map_lr`: an atomless likelihood ratio under $P$ implies that
  $P$ itself is atomless.
- `genInv`, `monotone_genInv`, `genInv_iSup`, `genInv_biSup`, `ae_le_comp_lr_iff_genInv_le`,
  `exists_hasMinimalDecisionCurve_of_isCanonicalBinary_of_isIncreasingInLR`,
  `exists_hasMinimalDecisionCurve_binaryTestOfE`: generalized inverse of a monotone function of the
  likelihood ratio and automatic existence of minimal decision curves.
- `not_isBinaryGammaAdmissible_const_iff_exists_qStrictlyDominates`: decision-curve
  characterization of binary $\mathbf{C}$-inadmissibility.
- `hasMinimalDecisionCurve_of_isBinaryGammaAdmissible_const`: every decision curve of a binary
  $\mathbf{C}$-admissible test family is minimal.
- `ae_eValueENNReal_le_of_binary_canonical_le`, `ae_eValueOfTest_le_of_binary_canonical_le`,
  `isBinaryGammaAdmissible_const_iff_of_isCanonicalBinary`,
  `isBinaryGammaAdmissible_const_binaryTestOfE_iff`,
  `isBinaryGammaAdmissible_const_binaryTestOfE_iff_of_isClosed`,
  `isBinaryGammaAdmissible_const_iff_exists_eVariable`,
  `isBinaryGammaAdmissible_const_iff_exists_eVariable_of_isClosed`: complete classification of
  binary $\mathbf{C}$-admissible test families via sharp, left-closure compatible, LR-increasing
  e-variables.
- `isBinaryGammaAdmissible_const_single_iff_lrNPTest`,
  `isBinaryGammaAdmissible_const_binaryTestOfE_likelihoodRatio`: recovery of the single-loss
  Neyman–Pearson test and $\mathbf{C}$-admissibility of the canonical likelihood-ratio test family.

## Source correspondence

Source files: `{body,appendix}.tex` (`arXiv:2508.00770`):
Section 2.2 (`body.tex:368`), Section 5.3.1 (`body.tex:894-947`), and Appendix A
(`appendix.tex:93-132`, `appendix.tex:698-746`).
-/

public section

namespace Papers.arxiv_2508_00770

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

section PrivateHelpers

variable {𝒳 ℬ : Type*} [MeasurableSpace 𝒳]

private lemma ae_lr_ne_local {P Q : Measure 𝒳} [NullSingletonClass (P.map (likelihoodRatio P Q))]
    (k : ℝ) : ∀ᵐ x ∂P, likelihoodRatio P Q x ≠ k := by
  have h0 := measure_singleton (μ := P.map (likelihoodRatio P Q)) k
  rw [Measure.map_apply (measurable_likelihoodRatio P Q) (measurableSet_singleton k)] at h0
  exact ae_iff.mpr (by simpa [Set.preimage] using h0)

private lemma isIncreasingInLR_congr_ae {P Q : Measure 𝒳} {f g : 𝒳 → ℝ}
    (hf : IsIncreasingInLR P Q f) (hfg : f =ᵐ[P] g) : IsIncreasingInLR P Q g := by
  rw [isIncreasingInLR_def] at hf ⊢
  obtain ⟨S, hSm, hS0, hmono⟩ := hf
  let N := toMeasurable P {x | f x ≠ g x}
  have hN0 : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hfg
  have heq : ∀ {x}, x ∉ N → f x = g x := fun hx ↦ by_contra fun h ↦ hx (subset_toMeasurable P _ h)
  refine ⟨S \ N, hSm.diff (measurableSet_toMeasurable P _), ?_, fun x₁ hx₁ x₂ hx₂ hle ↦ ?_⟩
  · rw [Set.sdiff_eq, compl_inter, compl_compl]; exact measure_union_null hS0 hN0
  · rw [← heq hx₁.2, ← heq hx₂.2]; exact hmono x₁ hx₁.1 x₂ hx₂.1 hle

private lemma isSharpEVariable_congr_ae {P : Measure 𝒳} {E₁ E₂ : 𝒳 → ℝ}
    (hE₁ : IsSharpEVariable E₁ P) (hE₂ : IsEVariable E₂ P) (heq : E₁ =ᵐ[P] E₂) :
    IsSharpEVariable E₂ P :=
  isSharpEVariable_iff.mpr ⟨hE₂, (integral_congr_ae heq).symm.trans (isSharpEVariable_iff.mp hE₁).2⟩

private lemma exists_measurable_eValue_version [Preorder ℬ] {P : Measure 𝒳} {L : LossFamily ℬ}
    {φ : 𝒳 → ℬ → ℝ} (hsafe : IsSimpleTypeIRiskSafe P L φ) :
    ∃ E : 𝒳 → ℝ, Measurable E ∧ IsEVariable E P ∧ E =ᵐ[P] eValueOfTest L φ := by
  have hm := (isSimpleTypeIRiskSafe_iff.mp hsafe).2.1
  let E : 𝒳 → ℝ := fun x ↦ (hm.mk (eValueENNReal L φ) x).toReal
  have hEae : E =ᵐ[P] eValueOfTest L φ := hm.ae_eq_mk.mono fun x hx ↦ by
    simp only [E, eValueOfTest_def, ← hx]
  have hEv := hsafe.isEVariable
  exact ⟨E, hm.measurable_mk.ennreal_toReal, isEVariable_iff.mpr
    ⟨hEv.integrable.congr hEae.symm, Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg,
      (integral_congr_ae hEae).trans_le hEv.integral_le_one⟩, hEae⟩

private lemma testPower_eq_measureReal_of_isDecisionCurve [Preorder ℬ] {P Q : Measure 𝒳}
    (hQP : Q ≪ P) {φ : 𝒳 → ℬ → ℝ} {t : ℬ → ℝ≥0∞}
    (hcurve : IsDecisionCurve P Q φ t) (b : ℬ) :
    testPower (fun x ↦ φ x b) Q =
      Q.real {x | t b ≤ ENNReal.ofReal (likelihoodRatio P Q x)} := by
  have hm : MeasurableSet {x | t b ≤ ENNReal.ofReal (likelihoodRatio P Q x)} :=
    measurableSet_le measurable_const (measurable_likelihoodRatio P Q).ennreal_ofReal
  rw [testPower_def]
  have hae : (fun x ↦ φ x b) =ᵐ[Q]
      {x | t b ≤ ENNReal.ofReal (likelihoodRatio P Q x)}.indicator (1 : 𝒳 → ℝ) :=
    (hQP.ae_eq ((isDecisionCurve_def P Q φ t ▸ hcurve).2 b)).mono fun x hx ↦ by
      dsimp only; rw [hx, Set.indicator_apply]; simp
  rw [integral_congr_ae hae, integral_indicator_one hm]

private lemma testPower_sub_eq_measureReal_interval [Preorder ℬ] {P Q : Measure 𝒳}
    [IsFiniteMeasure Q] (hQP : Q ≪ P) {φ₁ φ₂ : 𝒳 → ℬ → ℝ} {t₁ t₂ : ℬ → ℝ≥0∞}
    (h₁ : IsDecisionCurve P Q φ₁ t₁) (h₂ : IsDecisionCurve P Q φ₂ t₂)
    {b : ℬ} (hle : t₁ b ≤ t₂ b) :
    testPower (fun x ↦ φ₁ x b) Q - testPower (fun x ↦ φ₂ x b) Q =
      Q.real {x | t₁ b ≤ ENNReal.ofReal (likelihoodRatio P Q x) ∧
        ENNReal.ofReal (likelihoodRatio P Q x) < t₂ b} := by
  let S₁ : Set 𝒳 := {x | t₁ b ≤ ENNReal.ofReal (likelihoodRatio P Q x)}
  let S₂ : Set 𝒳 := {x | t₂ b ≤ ENNReal.ofReal (likelihoodRatio P Q x)}
  have hS₂m : MeasurableSet S₂ :=
    measurableSet_le measurable_const (measurable_likelihoodRatio P Q).ennreal_ofReal
  have hdiff : S₁ \ S₂ = {x | t₁ b ≤ ENNReal.ofReal (likelihoodRatio P Q x) ∧
      ENNReal.ofReal (likelihoodRatio P Q x) < t₂ b} := by ext x; simp [S₁, S₂, not_le]
  have hsub : S₂ ⊆ S₁ := fun _ hx ↦ hle.trans hx
  rw [testPower_eq_measureReal_of_isDecisionCurve hQP h₁ b,
    testPower_eq_measureReal_of_isDecisionCurve hQP h₂ b, ← hdiff]
  exact (measureReal_sdiff (μ := Q) hsub hS₂m).symm

private lemma integral_lt_of_ae_le_of_pos_local {μ : Measure 𝒳} {f g : 𝒳 → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hle : f ≤ᵐ[μ] g)
    (hpos : 0 < μ {x | f x < g x}) : ∫ x, f x ∂μ < ∫ x, g x ∂μ := by
  have hnn : 0 ≤ᵐ[μ] fun x ↦ g x - f x := hle.mono fun _ hx ↦ sub_nonneg.mpr hx
  have hne : ∫ x, (g x - f x) ∂μ ≠ 0 := fun h0 ↦ hpos.ne' <|
    measure_mono_null (fun _ hx ↦ sub_ne_zero.mpr (ne_of_gt hx))
      (ae_iff.mp ((integral_eq_zero_iff_of_nonneg_ae hnn (hg.sub hf)).mp h0))
  have hdiff := lt_of_le_of_ne (integral_nonneg_of_ae hnn) hne.symm
  rw [integral_sub hg hf] at hdiff; linarith

private lemma isBinaryGammaAdmissible_const_congr_ae [Preorder ℬ] {P Q : Measure 𝒳}
    [IsFiniteMeasure Q] (hQP : Q ≪ P) {L : LossFamily ℬ} {φ₁ φ₂ : 𝒳 → ℬ → ℝ}
    (hbin₁ : IsBinaryTestFamily φ₁) (hsafe₁ : IsSimpleTypeIRiskSafe P L φ₁)
    (hbin₂ : IsBinaryTestFamily φ₂) (hsafe₂ : IsSimpleTypeIRiskSafe P L φ₂)
    (hae : ∀ b : ℬ, ∀ᵐ x ∂P, φ₁ x b = φ₂ x b) :
    IsBinaryGammaAdmissible {P} {Q} L (constAdversaries 𝒳 ℬ) φ₁ ↔
      IsBinaryGammaAdmissible {P} {Q} L (constAdversaries 𝒳 ℬ) φ₂ := by
  have hrisk_eq : ∀ b : ℬ, typeIIRisk Q L φ₁ (fun _ ↦ b) = typeIIRisk Q L φ₂ (fun _ ↦ b) :=
    fun b ↦ by
    rw [typeIIRisk_const Q L hbin₁.isTestFamily b, typeIIRisk_const Q L hbin₂.isTestFamily b,
      testPower_def, testPower_def, integral_congr_ae (hQP.ae_eq (hae b))]
  have hstrict : ∀ ψ, IsStrictlyPreferable {P} {Q} L (constAdversaries 𝒳 ℬ) ψ φ₁ ↔
      IsStrictlyPreferable {P} {Q} L (constAdversaries 𝒳 ℬ) ψ φ₂ := fun ψ ↦ by
    simp only [isStrictlyPreferable_iff, isWeaklyPreferable_iff, mem_singleton_iff,
      forall_eq, exists_eq_left, mem_constAdversaries_iff]
    constructor <;> rintro ⟨⟨hs, hle⟩, B, ⟨b, rfl⟩, hlt⟩
    · refine ⟨⟨hs, fun B' ⟨b', hb'⟩ ↦ ?_⟩, fun _ ↦ b, ⟨b, rfl⟩, hrisk_eq b ▸ hlt⟩
      subst hb'; exact (hle _ ⟨b', rfl⟩).trans_eq (hrisk_eq b')
    · refine ⟨⟨hs, fun B' ⟨b', hb'⟩ ↦ ?_⟩, fun _ ↦ b, ⟨b, rfl⟩, (hrisk_eq b).symm ▸ hlt⟩
      subst hb'; exact (hle _ ⟨b', rfl⟩).trans_eq (hrisk_eq b').symm
  simp only [isBinaryGammaAdmissible_iff, hbin₁, hbin₂, true_and,
    show IsTypeIRiskSafe {P} L φ₁ from isSimpleTypeIRiskSafe_def P L φ₁ ▸ hsafe₁,
    show IsTypeIRiskSafe {P} L φ₂ from isSimpleTypeIRiskSafe_def P L φ₂ ▸ hsafe₂, hstrict]

private lemma exists_seq_lt_iSup_eq [Preorder ℬ] {bStar : ℬ} {t : ℬ → ℝ≥0∞}
    (hpos : 0 < ⨆ (b : ℬ) (_ : b < bStar), t b) :
    ∃ seq : ℕ → ℬ, (∀ n, seq n < bStar) ∧
      (⨆ n, t (seq n)) = ⨆ (b : ℬ) (_ : b < bStar), t b := by
  set s := ⨆ (b : ℬ) (_ : b < bStar), t b
  by_cases htop : s = ∞
  · have hex : ∀ n : ℕ, ∃ b : ℬ, b < bStar ∧ (n : ℝ≥0∞) < t b := fun n ↦ by
      obtain ⟨b, hb⟩ := lt_iSup_iff.mp (htop ▸ ENNReal.natCast_lt_top n)
      obtain ⟨hblt, htb⟩ := lt_iSup_iff.mp hb; exact ⟨b, hblt, htb⟩
    choose seq hseq_lt hseq_gt using hex
    refine ⟨seq, hseq_lt, le_antisymm
      (iSup_le fun n ↦ le_iSup₂ (f := fun b (_ : b < bStar) ↦ t b) (seq n) (hseq_lt n)) ?_⟩
    rw [htop, top_le_iff, eq_top_iff]
    refine le_of_forall_lt fun u hu ↦ ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hu.ne
    exact hn.trans ((hseq_gt n).trans_le (le_iSup (fun k ↦ t (seq k)) n))
  · set r : ℝ := s.toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos hpos.ne' htop
    have hex : ∀ n : ℕ, ∃ b : ℬ, b < bStar ∧ ENNReal.ofReal (r - r / ((n : ℝ) + 2)) < t b :=
      fun n ↦ by
      have hlt : ENNReal.ofReal (r - r / ((n : ℝ) + 2)) < s := by
        rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr
          (by linarith [div_pos hr_pos (show (0 : ℝ) < (n : ℝ) + 2 by positivity)])
      obtain ⟨b, hb⟩ := lt_iSup_iff.mp hlt
      obtain ⟨hblt, htb⟩ := lt_iSup_iff.mp hb; exact ⟨b, hblt, htb⟩
    choose seq hseq_lt hseq_gt using hex
    refine ⟨seq, hseq_lt, le_antisymm
      (iSup_le fun n ↦ le_iSup₂ (f := fun b (_ : b < bStar) ↦ t b) (seq n) (hseq_lt n)) ?_⟩
    refine le_of_forall_lt fun u hu ↦ ?_
    have hu_ne : u ≠ ∞ := ne_top_of_lt (hu.trans_le (le_of_lt (lt_top_iff_ne_top.mpr htop)))
    have hur : u.toReal < r := (ENNReal.toReal_lt_toReal hu_ne htop).mpr hu
    obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - u.toReal))
    have hle_real : u.toReal ≤ r - r / ((n : ℝ) + 2) := by
      have hmul : r < ((n : ℝ) + 2) * (r - u.toReal) :=
        (div_lt_iff₀ (sub_pos.mpr hur)).mp (by linarith)
      linarith [(div_lt_iff₀' (show (0 : ℝ) < (n : ℝ) + 2 by positivity)).mpr hmul]
    calc u = ENNReal.ofReal u.toReal := (ENNReal.ofReal_toReal hu_ne).symm
      _ ≤ ENNReal.ofReal (r - r / ((n : ℝ) + 2)) := ENNReal.ofReal_le_ofReal hle_real
      _ < t (seq n) := hseq_gt n
      _ ≤ ⨆ k, t (seq k) := le_iSup (fun k ↦ t (seq k)) n

end PrivateHelpers

/-! ### Atomlessness and generalized inverse of monotone LR functions -/

section AtomlessAndGenInv

variable {𝒳 ℬ : Type*} [MeasurableSpace 𝒳]

/-- If the pushforward law of the likelihood ratio under $P$ has no atoms, then $P$ is atomless. -/
theorem isAtomless_of_nullSingletonClass_map_lr {P Q : Measure 𝒳} [IsProbabilityMeasure P]
    [NullSingletonClass (P.map (likelihoodRatio P Q))] :
    IsAtomless P := by
  refine isAtomless_iff.mpr fun A hA hApos ↦ ?_
  obtain ⟨A₁, A₂, _, _, hA₁, hA₂, hsub₁, hsub₂, hdisj, heq, hpos₁, _⟩ :=
    exists_lr_separated_subsets_eq_measure (P := P) (Q := Q) hA hApos
  refine ⟨A₁, hA₁, hsub₁, hpos₁, ?_⟩
  have hlt : P A₁ < P A₁ + P A₂ :=
    ENNReal.lt_add_right (measure_ne_top P A₁) (heq ▸ hpos₁.ne')
  rw [← measure_union hdisj hA₂] at hlt
  exact lt_of_lt_of_le hlt (measure_mono (union_subset hsub₁ hsub₂))

/-- Generalized inverse $h^-(y) = \inf \{z \ge 0 : y \le h(z)\}$ in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def genInv (h : ℝ → ℝ≥0∞) (y : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (z : ℝ) (_ : 0 ≤ z ∧ y ≤ h z), ENNReal.ofReal z

/-- Definitional expansion of `genInv`. -/
lemma genInv_def (h : ℝ → ℝ≥0∞) (y : ℝ≥0∞) :
    genInv h y = ⨅ (z : ℝ) (_ : 0 ≤ z ∧ y ≤ h z), ENNReal.ofReal z :=
  (rfl)

/-- The generalized inverse `genInv h` is monotone. -/
lemma monotone_genInv (h : ℝ → ℝ≥0∞) : Monotone (genInv h) := fun _ _ hle ↦
  le_iInf₂ fun z ⟨hz, hy⟩ ↦ iInf₂_le z ⟨hz, hle.trans hy⟩

/-- The generalized inverse vanishes at `0`. -/
@[simp]
lemma genInv_zero (h : ℝ → ℝ≥0∞) : genInv h 0 = 0 :=
  le_antisymm ((iInf₂_le (0 : ℝ) ⟨le_rfl, zero_le⟩).trans (by simp)) zero_le

/-- For monotone $h : \mathbb{R} \to \mathbb{R}_{\ge 0}^\infty$, `genInv h` preserves arbitrary
suprema (left-continuity of the generalized inverse). -/
theorem genInv_iSup {ι : Sort*} {h : ℝ → ℝ≥0∞} (hh : Monotone h) (f : ι → ℝ≥0∞) :
    genInv h (⨆ i, f i) = ⨆ i, genInv h (f i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ monotone_genInv h (le_iSup f i))
  refine le_of_forall_lt fun u hu ↦ ?_
  obtain ⟨t, hut, htlt⟩ := exists_between hu
  set r : ℝ := t.toReal
  have htr : ENNReal.ofReal r = t := ENNReal.ofReal_toReal (ne_top_of_lt htlt)
  have hnot : ¬ (⨆ i, f i) ≤ h r := fun hle ↦
    not_le_of_gt htlt (htr ▸ iInf₂_le r ⟨ENNReal.toReal_nonneg, hle⟩)
  obtain ⟨i, hi⟩ := lt_iSup_iff.mp (lt_of_not_ge hnot)
  refine lt_of_lt_of_le hut (le_trans ?_ (le_iSup (fun j ↦ genInv h (f j)) i))
  rw [genInv_def]
  refine le_iInf₂ fun z ⟨_, hfz⟩ ↦ htr ▸ ENNReal.ofReal_le_ofReal ?_
  exact le_of_not_gt fun hzr ↦ not_lt_of_ge (hfz.trans (hh hzr.le)) hi

/-- For monotone $h$, `genInv h` preserves indexed suprema. -/
theorem genInv_biSup {ι : Sort*} {p : ι → Prop} {h : ℝ → ℝ≥0∞} (hh : Monotone h)
    (f : ι → ℝ≥0∞) :
    genInv h (⨆ (i : ι) (_ : p i), f i) = ⨆ (i : ι) (_ : p i), genInv h (f i) := by
  rw [genInv_iSup hh]; congr 1 with i; exact genInv_iSup hh (fun _ : p i ↦ f i)

/-- Under an atomless likelihood ratio, $y \le h(\Lambda(X)) \iff h^-(y) \le \Lambda(X)$ holds
$P$-almost surely for every monotone $h : \mathbb{R} \to \mathbb{R}_{\ge 0}^\infty$ and
$y \in \mathbb{R}_{\ge 0}^\infty$. -/
theorem ae_le_comp_lr_iff_genInv_le {P Q : Measure 𝒳}
    [NullSingletonClass (P.map (likelihoodRatio P Q))]
    {h : ℝ → ℝ≥0∞} (hh : Monotone h) (y : ℝ≥0∞) :
    ∀ᵐ x ∂P, y ≤ h (likelihoodRatio P Q x) ↔
      genInv h y ≤ ENNReal.ofReal (likelihoodRatio P Q x) := by
  by_cases htop : genInv h y = ∞
  · refine Eventually.of_forall fun x ↦ ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · have hle' : genInv h y ≤ ENNReal.ofReal (likelihoodRatio P Q x) := by
        rw [genInv_def]; exact iInf₂_le (likelihoodRatio P Q x) ⟨likelihoodRatio_nonneg P Q x, hle⟩
      exact absurd (top_le_iff.mp (htop ▸ hle')) ENNReal.ofReal_ne_top
    · exact absurd (top_le_iff.mp (htop ▸ hle)) ENNReal.ofReal_ne_top
  · set k : ℝ := (genInv h y).toReal
    have hk_eq : ENNReal.ofReal k = genInv h y := ENNReal.ofReal_toReal htop
    filter_upwards [ae_lr_ne_local (P := P) (Q := Q) k] with x hne
    refine ⟨fun hy ↦ iInf₂_le (likelihoodRatio P Q x) ⟨likelihoodRatio_nonneg P Q x, hy⟩,
      fun hge ↦ ?_⟩
    have hlt : genInv h y < ENNReal.ofReal (likelihoodRatio P Q x) := by
      refine lt_of_le_of_ne hge fun heq ↦ hne ?_
      rw [← hk_eq] at heq
      exact ((ENNReal.ofReal_eq_ofReal_iff ENNReal.toReal_nonneg
        (likelihoodRatio_nonneg P Q x)).mp heq).symm
    rw [genInv_def] at hlt
    obtain ⟨z, hz⟩ := iInf_lt_iff.mp hlt
    obtain ⟨⟨_, hyz⟩, hzlt⟩ := iInf_lt_iff.mp hz
    have hpos_lr : 0 < likelihoodRatio P Q x := lt_of_not_ge fun hle ↦
      not_lt_zero ((ENNReal.ofReal_eq_zero.mpr hle) ▸ hzlt)
    exact hyz.trans (hh ((ENNReal.ofReal_lt_ofReal_iff hpos_lr).mp hzlt).le)

private lemma exists_hasMinimalDecisionCurve_of_ae_threshold [Preorder ℬ] {P Q : Measure 𝒳}
    [NullSingletonClass (P.map (likelihoodRatio P Q))] {L : LossFamily ℬ} {φ : 𝒳 → ℬ → ℝ}
    {E : 𝒳 → ℝ} (hinc : IsIncreasingInLR P Q E) (hnn : 0 ≤ᵐ[P] E)
    (hthresh : ∀ b : ℬ, ∀ᵐ x ∂P, φ x b = if L.typeI b ≤ E x then 1 else 0) :
    ∃ t : ℬ → ℝ≥0∞, HasMinimalDecisionCurve P Q L φ t := by
  obtain ⟨h, hh, hh_ae⟩ := exists_monotone_ennreal_of_isIncreasingInLR hinc
  let t : ℬ → ℝ≥0∞ := fun b ↦ genInv h (ENNReal.ofReal (L.typeI b))
  refine ⟨t, hasMinimalDecisionCurve_def P Q L φ t ▸ ⟨isDecisionCurve_def P Q φ t ▸
    ⟨fun _ _ hb ↦ monotone_genInv h (ENNReal.ofReal_le_ofReal (L.typeI_mono hb)), fun b ↦ ?_⟩,
    fun bStar hsup ↦ Or.inl ?_⟩⟩
  · filter_upwards [hthresh b, hnn, hh_ae,
      ae_le_comp_lr_iff_genInv_le (P := P) (Q := Q) hh (ENNReal.ofReal (L.typeI b))] with
        x h1 hx h2 h3
    rw [h1]
    have hiff : L.typeI b ≤ E x ↔ t b ≤ ENNReal.ofReal (likelihoodRatio P Q x) := by
      rw [← ENNReal.ofReal_le_ofReal_iff hx, h2]; exact h3
    simp only [hiff]
  · change (⨆ (b : ℬ) (_ : b < bStar), genInv h (ENNReal.ofReal (L.typeI b))) =
      genInv h (ENNReal.ofReal (L.typeI bStar))
    rw [← genInv_biSup hh, hsup]

/-- Every canonical binary test family whose associated e-variable is increasing in the likelihood
ratio admits a minimal decision curve. -/
theorem exists_hasMinimalDecisionCurve_of_isCanonicalBinary_of_isIncreasingInLR
    [Preorder ℬ] {P Q : Measure 𝒳} [NullSingletonClass (P.map (likelihoodRatio P Q))]
    {L : LossFamily ℬ} {φ : 𝒳 → ℬ → ℝ} (hcan : IsCanonicalBinary P L φ)
    (hinc : IsIncreasingInLR P Q (eValueOfTest L φ)) :
    ∃ t : ℬ → ℝ≥0∞, HasMinimalDecisionCurve P Q L φ t :=
  exists_hasMinimalDecisionCurve_of_ae_threshold hinc
    (Eventually.of_forall (eValueOfTest_nonneg L φ)) (isCanonicalBinary_iff.mp hcan)

/-- For any nonnegative e-variable $E$ increasing in the likelihood ratio, `binaryTestOfE L E`
admits a minimal decision curve. -/
theorem exists_hasMinimalDecisionCurve_binaryTestOfE
    [Preorder ℬ] {P Q : Measure 𝒳} [NullSingletonClass (P.map (likelihoodRatio P Q))]
    {L : LossFamily ℬ} {E : 𝒳 → ℝ} (hinc : IsIncreasingInLR P Q E) (hnn : 0 ≤ᵐ[P] E) :
    ∃ t : ℬ → ℝ≥0∞, HasMinimalDecisionCurve P Q L (binaryTestOfE L E) t :=
  exists_hasMinimalDecisionCurve_of_ae_threshold hinc hnn fun b ↦
    Eventually.of_forall fun x ↦ binaryTestOfE_def L E x b

end AtomlessAndGenInv

/-! ### Decision-curve characterization and minimality (Lemmas A.4 and A.5) -/

section DecisionCurveLemmas

variable {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] [Preorder ℬ]
variable {P Q : Measure 𝒳} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Decision-curve characterization of binary $\mathbf{C}$-inadmissibility: a type-I risk safe
binary test family with decision curve $t_\varphi$ is $\mathbf{C}$-inadmissible if and only if
some type-I risk safe binary test family $\psi$ has a decision curve $t_\psi$ that $Q$-strictly
dominates $t_\varphi$. -/
theorem not_isBinaryGammaAdmissible_const_iff_exists_qStrictlyDominates
    (hPQ : P ≪ Q) (hQP : Q ≪ P) [NullSingletonClass (P.map (likelihoodRatio P Q))]
    {L : LossFamily ℬ} {φ : 𝒳 → ℬ → ℝ} {tφ : ℬ → ℝ≥0∞}
    (hbin : IsBinaryTestFamily φ) (hsafe : IsSimpleTypeIRiskSafe P L φ)
    (hcurve : IsDecisionCurve P Q φ tφ) :
    ¬ IsBinaryGammaAdmissible {P} {Q} L (constAdversaries 𝒳 ℬ) φ ↔
      ∃ ψ tψ, IsBinaryTestFamily ψ ∧ IsSimpleTypeIRiskSafe P L ψ ∧
        IsDecisionCurve P Q ψ tψ ∧ QStrictlyDominates P Q tψ tφ := by
  let Λ : 𝒳 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (likelihoodRatio P Q x)
  constructor
  · intro hnot
    have hex : ∃ ψ₀, IsBinaryTestFamily ψ₀ ∧
        IsStrictlyPreferable {P} {Q} L (constAdversaries 𝒳 ℬ) ψ₀ φ := by
      by_contra hno
      exact hnot (isBinaryGammaAdmissible_iff.mpr
        ⟨hbin, isSimpleTypeIRiskSafe_def P L φ ▸ hsafe, hno⟩)
    obtain ⟨ψ₀, hψ₀bin, hψ₀strict⟩ := hex
    obtain ⟨hψ₀weak, Q', hQ', B', hB', hlt_risk⟩ := isStrictlyPreferable_iff.mp hψ₀strict
    have hQeq : Q' = Q := mem_singleton_iff.mp hQ'; subst Q'
    obtain ⟨bStar, rfl⟩ := mem_constAdversaries_iff.mp hB'
    have hψ₀safe : IsSimpleTypeIRiskSafe P L ψ₀ :=
      isSimpleTypeIRiskSafe_def P L ψ₀ ▸ (isWeaklyPreferable_iff.mp hψ₀weak).1
    have hpow_le₀ : ∀ b, testPower (fun x ↦ φ x b) Q ≤ testPower (fun x ↦ ψ₀ x b) Q := fun b ↦
      (typeIIRisk_const_le_iff Q L hψ₀bin.isTestFamily hbin.isTestFamily b).mp
        ((isWeaklyPreferable_iff.mp hψ₀weak).2 Q (mem_singleton Q) (fun _ ↦ b)
          (const_mem_constAdversaries b))
    have hpow_lt₀ : testPower (fun x ↦ φ x bStar) Q < testPower (fun x ↦ ψ₀ x bStar) Q :=
      (typeIIRisk_const_lt_iff Q L hψ₀bin.isTestFamily hbin.isTestFamily bStar).mp hlt_risk
    obtain ⟨E₀, hE₀m, hE₀, hE₀ae⟩ := exists_measurable_eValue_version hψ₀safe
    let ψ := binaryTestOfE L (monotoneRearrangement P Q E₀)
    have hE'm := measurable_monotoneRearrangement P Q E₀
    have hψbin := isBinaryTestFamily_binaryTestOfE L hE'm
    have hψsafe := isSimpleTypeIRiskSafe_binaryTestOfE L hE'm
      (isEVariable_monotoneRearrangement hE₀m hE₀).1
    obtain ⟨t', ht'⟩ := exists_isDecisionCurve_binaryTestOfE_of_monotoneRearrangement
      (P := P) (Q := Q) L hE₀m
    have hpow_le : ∀ b, testPower (fun x ↦ φ x b) Q ≤ testPower (fun x ↦ ψ x b) Q := fun b ↦
      (hpow_le₀ b).trans
        (testPower_binaryTestOfE_le_monotoneRearrangement hPQ hQP L hψ₀bin hψ₀safe hE₀m hE₀ae b)
    have hpow_lt : testPower (fun x ↦ φ x bStar) Q < testPower (fun x ↦ ψ x bStar) Q :=
      lt_of_lt_of_le hpow_lt₀
        (testPower_binaryTestOfE_le_monotoneRearrangement hPQ hQP L hψ₀bin hψ₀safe hE₀m hE₀ae
          bStar)
    let tψ : ℬ → ℝ≥0∞ := fun b ↦ min (t' b) (tφ b)
    have htψ_curve : IsDecisionCurve P Q ψ tψ := by
      refine isDecisionCurve_def P Q ψ tψ ▸
        ⟨(isDecisionCurve_def P Q ψ t' ▸ ht').1.min (isDecisionCurve_def P Q φ tφ ▸ hcurve).1,
          fun b ↦ ?_⟩
      by_cases hle : t' b ≤ tφ b
      · simpa [tψ, min_eq_left hle] using (isDecisionCurve_def P Q ψ t' ▸ ht').2 b
      · have hlt : tφ b < t' b := lt_of_not_ge hle
        have hQreal : Q.real {x | tφ b ≤ Λ x ∧ Λ x < t' b} = 0 := by
          have hsub := testPower_sub_eq_measureReal_interval hQP hcurve ht' hlt.le
          have hnn : 0 ≤ Q.real {x | tφ b ≤ Λ x ∧ Λ x < t' b} := measureReal_nonneg
          linarith [hpow_le b]
        have hPzero : P {x | tφ b ≤ Λ x ∧ Λ x < t' b} = 0 :=
          hPQ ((measureReal_eq_zero_iff (measure_ne_top Q _)).mp hQreal)
        have hnot_in : ∀ᵐ x ∂P, ¬ (tφ b ≤ Λ x ∧ Λ x < t' b) := ae_iff.mpr (by simpa using hPzero)
        filter_upwards [(isDecisionCurve_def P Q ψ t' ▸ ht').2 b, hnot_in] with x hx hno
        rw [hx, show tψ b = tφ b from min_eq_right hlt.le]
        by_cases h1 : tφ b ≤ Λ x
        · have h2 : t' b ≤ Λ x := le_of_not_gt fun hlt' ↦ hno ⟨h1, hlt'⟩
          simp [Λ, h1, h2]
        · have h2 : ¬ t' b ≤ Λ x := fun h' ↦ h1 (hlt.le.trans h')
          simp [Λ, h1, h2]
    have hQpos : 0 < Q {x | tψ bStar ≤ Λ x ∧ Λ x < tφ bStar} := by
      have hsub := testPower_sub_eq_measureReal_interval hQP htψ_curve hcurve
        (min_le_right (t' bStar) (tφ bStar))
      have hreal_pos : 0 < Q.real {x | tψ bStar ≤ Λ x ∧ Λ x < tφ bStar} := by linarith
      exact pos_iff_ne_zero.mpr fun h0 ↦ hreal_pos.ne' (by simp [measureReal_def, h0])
    have ht_lt : tψ bStar < tφ bStar :=
      lt_of_le_of_ne (min_le_right _ _) fun heq ↦ hQpos.ne' <| by
        have hemp : {x | tψ bStar ≤ Λ x ∧ Λ x < tφ bStar} = ∅ := by ext x; simp [heq]
        rw [hemp, measure_empty]
    exact ⟨ψ, tψ, hψbin, hψsafe, htψ_curve,
      qStrictlyDominates_def P Q tψ tφ ▸ ⟨fun b ↦ min_le_right _ _, bStar, ht_lt, hQpos⟩⟩
  · rintro ⟨ψ, tψ, hψbin, hψsafe, htψ_curve, hdom⟩ hadm
    rw [qStrictlyDominates_def] at hdom
    obtain ⟨hle, bStar, _, hQpos⟩ := hdom
    have hweak : IsWeaklyPreferable {P} {Q} L (constAdversaries 𝒳 ℬ) ψ φ := by
      refine isWeaklyPreferable_iff.mpr ⟨isSimpleTypeIRiskSafe_def P L ψ ▸ hψsafe,
        fun Q' hQ' B hB ↦ ?_⟩
      have hQeq : Q' = Q := mem_singleton_iff.mp hQ'; subst Q'
      obtain ⟨b, rfl⟩ := mem_constAdversaries_iff.mp hB
      refine (typeIIRisk_const_le_iff Q L hψbin.isTestFamily hbin.isTestFamily b).mpr ?_
      have hsub := testPower_sub_eq_measureReal_interval hQP htψ_curve hcurve (hle b)
      have hnn : 0 ≤ Q.real {x | tψ b ≤ Λ x ∧ Λ x < tφ b} := measureReal_nonneg
      linarith
    have hlt_pow : testPower (fun x ↦ φ x bStar) Q < testPower (fun x ↦ ψ x bStar) Q := by
      have hsub := testPower_sub_eq_measureReal_interval hQP htψ_curve hcurve (hle bStar)
      have hreal_pos : 0 < Q.real {x | tψ bStar ≤ Λ x ∧ Λ x < tφ bStar} :=
        ENNReal.toReal_pos hQpos.ne' (measure_ne_top Q _)
      linarith
    exact (isBinaryGammaAdmissible_iff.mp hadm).2.2 ⟨ψ, hψbin,
      isStrictlyPreferable_iff.mpr ⟨hweak, Q, mem_singleton Q, fun _ ↦ bStar,
        const_mem_constAdversaries bStar,
        (typeIIRisk_const_lt_iff Q L hψbin.isTestFamily hbin.isTestFamily bStar).mpr hlt_pow⟩⟩

/-- Every decision curve of a binary $\mathbf{C}$-admissible test family is minimal. -/
theorem hasMinimalDecisionCurve_of_isBinaryGammaAdmissible_const
    (hPQ : P ≪ Q) (hQP : Q ≪ P) [NullSingletonClass (P.map (likelihoodRatio P Q))]
    {L : LossFamily ℬ} {φ : 𝒳 → ℬ → ℝ} {t : ℬ → ℝ≥0∞}
    (hφ : IsBinaryGammaAdmissible {P} {Q} L (constAdversaries 𝒳 ℬ) φ)
    (ht : IsDecisionCurve P Q φ t) :
    HasMinimalDecisionCurve P Q L φ t := by
  let Λ : 𝒳 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (likelihoodRatio P Q x)
  obtain ⟨t₀, ht₀⟩ := exists_hasMinimalDecisionCurve_of_isCanonicalBinary_of_isIncreasingInLR
    (isCanonicalBinary_of_isBinaryGammaAdmissible hPQ hQP Subset.rfl hφ)
    (isIncreasingInLR_binary_of_isBinaryGammaAdmissible_const hPQ hQP hφ).1
  rw [hasMinimalDecisionCurve_def] at ht₀ ⊢
  refine ⟨ht, fun bStar hsup ↦ Or.inr ?_⟩
  let s := ⨆ (b : ℬ) (_ : b < bStar), t b
  let s₀ := ⨆ (b : ℬ) (_ : b < bStar), t₀ b
  have hs₀_null : P {x | s₀ ≤ Λ x ∧ Λ x < t₀ bStar} = 0 := by
    rcases ht₀.2 bStar hsup with heq | h0
    · have hemp : {x | s₀ ≤ Λ x ∧ Λ x < t₀ bStar} = ∅ := by ext x; simp [s₀, heq]
      rw [hemp, measure_empty]
    · exact h0
  have htop_null : P {x | t₀ bStar ≤ Λ x ∧ Λ x < t bStar} = 0 := by
    refine measure_mono_null ?_ (measure_between_decisionCurves_eq_zero ht ht₀.1 bStar)
    rintro x ⟨h1, h2⟩; exact ⟨(min_le_right _ _).trans h1, h2.trans_le (le_max_left _ _)⟩
  by_cases hs₀0 : s₀ = 0
  · refine measure_mono_null (t := {x | t₀ bStar ≤ Λ x ∧ Λ x < t bStar} ∪
      {x | s₀ ≤ Λ x ∧ Λ x < t₀ bStar}) (fun x ⟨_, h2⟩ ↦ ?_)
      (measure_union_null htop_null hs₀_null)
    by_cases hcmp : t₀ bStar ≤ Λ x
    · exact Or.inl ⟨hcmp, h2⟩
    · exact Or.inr ⟨by rw [hs₀0]; exact zero_le, lt_of_not_ge hcmp⟩
  · obtain ⟨seq, hseq_lt, hseq_sup⟩ := exists_seq_lt_iSup_eq (pos_iff_ne_zero.mpr hs₀0)
    have hseq_null : ∀ n : ℕ, P {x | t (seq n) ≤ Λ x ∧ Λ x < t₀ (seq n)} = 0 := fun n ↦ by
      refine measure_mono_null ?_ (measure_between_decisionCurves_eq_zero ht ht₀.1 (seq n))
      rintro x ⟨h1, h2⟩; exact ⟨(min_le_left _ _).trans h1, h2.trans_le (le_max_right _ _)⟩
    refine measure_mono_null (t := ({x | t₀ bStar ≤ Λ x ∧ Λ x < t bStar} ∪
        {x | s₀ ≤ Λ x ∧ Λ x < t₀ bStar}) ∪ ⋃ n, {x | t (seq n) ≤ Λ x ∧ Λ x < t₀ (seq n)})
      (fun x ⟨h1, h2⟩ ↦ ?_)
      (measure_union_null (measure_union_null htop_null hs₀_null) (measure_iUnion_null hseq_null))
    by_cases hcmp : t₀ bStar ≤ Λ x
    · exact Or.inl (Or.inl ⟨hcmp, h2⟩)
    · by_cases hcmp₀ : s₀ ≤ Λ x
      · exact Or.inl (Or.inr ⟨hcmp₀, lt_of_not_ge hcmp⟩)
      · have hlt_sup : Λ x < ⨆ n, t₀ (seq n) := by rw [hseq_sup]; exact lt_of_not_ge hcmp₀
        obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt_sup
        have ht_le : t (seq n) ≤ s :=
          le_iSup₂ (f := fun b (_ : b < bStar) ↦ t b) (seq n) (hseq_lt n)
        exact Or.inr (mem_iUnion.mpr ⟨n, ht_le.trans h1, hn⟩)

end DecisionCurveLemmas

/-! ### Classification of binary $\mathbf{C}$-admissible test families -/

section Classification

variable {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] [Preorder ℬ]

/-- If $\varphi$ is a canonical binary type-I risk safe test family with $\varphi(\cdot, b) \le
\psi(\cdot, b)$ $P$-a.s. for every $b \in \mathcal{B}$, then `eValueENNReal L φ ≤ᵐ[P]
eValueENNReal L ψ`. -/
theorem ae_eValueENNReal_le_of_binary_canonical_le {P : Measure 𝒳} {L : LossFamily ℬ}
    {φ ψ : 𝒳 → ℬ → ℝ} (hbin : IsBinaryTestFamily φ) (hsafe : IsSimpleTypeIRiskSafe P L φ)
    (hcan : IsCanonicalBinary P L φ) (hle : ∀ b : ℬ, ∀ᵐ x ∂P, φ x b ≤ ψ x b) :
    eValueENNReal L φ ≤ᵐ[P] eValueENNReal L ψ := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_lossSpan_left_approx L
  have hcanD : ∀ᵐ x ∂P, ∀ b ∈ D, φ x b = if L.typeI b ≤ eValueOfTest L φ x then 1 else 0 :=
    (ae_ball_iff hDc).mpr fun b _ ↦ isCanonicalBinary_iff.mp hcan b
  have hleD : ∀ᵐ x ∂P, ∀ b ∈ D, φ x b ≤ ψ x b := (ae_ball_iff hDc).mpr fun b _ ↦ hle b
  filter_upwards [hsafe.ae_eValueENNReal_ne_top, hcanD, hleD] with x hfin hcx hlx
  have hsup_eq : eValueENNReal L φ x =
      ⨆ b : ℬ, if L.typeI b ≤ eValueOfTest L φ x then ENNReal.ofReal (L.typeI b) else 0 := by
    refine le_antisymm ?_ (iSup_le fun b ↦ ?_)
    · rw [eValueENNReal_def]
      refine iSup_le fun b ↦ ?_
      rcases hbin.zero_or_one x b with h0 | h1
      · simp [h0]
      · have hlb : L.typeI b ≤ eValueOfTest L φ x := by
          simpa [h1] using mul_le_eValueOfTest hfin b
        exact (by simp [h1, hlb] : ENNReal.ofReal (L.typeI b * φ x b) ≤ _).trans
          (le_iSup (fun b' : ℬ ↦
            if L.typeI b' ≤ eValueOfTest L φ x then ENNReal.ofReal (L.typeI b') else 0) b)
    · split_ifs with hlb
      · exact (ENNReal.ofReal_le_ofReal hlb).trans_eq
          (by rw [eValueOfTest_def, ENNReal.ofReal_toReal hfin])
      · exact zero_le
  rw [hsup_eq, hD (eValueOfTest L φ x)]
  refine iSup₂_le fun b hbD ↦ ?_
  have hterm : (if L.typeI b ≤ eValueOfTest L φ x then ENNReal.ofReal (L.typeI b) else 0) =
      ENNReal.ofReal (L.typeI b * φ x b) := by rw [hcx b hbD]; split_ifs <;> simp
  rw [hterm]
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hlx b hbD)
    (L.typeI_nonneg b))).trans (ofReal_mul_le_eValueENNReal L ψ x b)

/-- Real-valued version of `ae_eValueENNReal_le_of_binary_canonical_le`. -/
theorem ae_eValueOfTest_le_of_binary_canonical_le {P : Measure 𝒳} {L : LossFamily ℬ}
    {φ ψ : 𝒳 → ℬ → ℝ} (hbin : IsBinaryTestFamily φ) (hsafe : IsSimpleTypeIRiskSafe P L φ)
    (hcan : IsCanonicalBinary P L φ) (hψsafe : IsSimpleTypeIRiskSafe P L ψ)
    (hle : ∀ b : ℬ, ∀ᵐ x ∂P, φ x b ≤ ψ x b) :
    eValueOfTest L φ ≤ᵐ[P] eValueOfTest L ψ := by
  filter_upwards [ae_eValueENNReal_le_of_binary_canonical_le hbin hsafe hcan hle,
    hψsafe.ae_eValueENNReal_ne_top] with x hle_x hψfin
  rw [eValueOfTest_def, eValueOfTest_def]
  exact ENNReal.toReal_mono hψfin hle_x

variable {P Q : Measure 𝒳} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {L : LossFamily ℬ}

/-- Classification of canonical binary $\mathbf{C}$-admissible test families: a canonical binary
type-I risk safe test family $\varphi$ is $\mathbf{C}$-admissible if and only if $E_\varphi$ is
sharp, increasing in the likelihood ratio, and $\varphi$ admits a minimal decision curve. -/
theorem isBinaryGammaAdmissible_const_iff_of_isCanonicalBinary
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL : HasLossGtOne L)
    [NullSingletonClass (P.map (likelihoodRatio P Q))]
    {φ : 𝒳 → ℬ → ℝ} (hbin : IsBinaryTestFamily φ) (hsafe : IsSimpleTypeIRiskSafe P L φ)
    (hcan : IsCanonicalBinary P L φ) :
    IsBinaryGammaAdmissible {P} {Q} L (constAdversaries 𝒳 ℬ) φ ↔
      IsSharpEVariable (eValueOfTest L φ) P ∧ IsIncreasingInLR P Q (eValueOfTest L φ) ∧
        ∃ t : ℬ → ℝ≥0∞, HasMinimalDecisionCurve P Q L φ t := by
  constructor
  · intro hadm
    have : IsAtomless P := isAtomless_of_nullSingletonClass_map_lr (Q := Q)
    obtain ⟨t, ht⟩ := exists_isDecisionCurve_of_isBinaryGammaAdmissible_const hPQ hQP hadm
    exact ⟨isSharpEVariable_eValueOfTest_of_isBinaryGammaAdmissible hPQ hQP hL Subset.rfl hadm,
      (isIncreasingInLR_binary_of_isBinaryGammaAdmissible_const hPQ hQP hadm).1,
      t, hasMinimalDecisionCurve_of_isBinaryGammaAdmissible_const hPQ hQP hadm ht⟩
  · rintro ⟨hsharp, _, tφ, htφ⟩
    by_contra hnot
    have hcurve : IsDecisionCurve P Q φ tφ := (hasMinimalDecisionCurve_def P Q L φ tφ ▸ htφ).1
    obtain ⟨ψ, tψ, hψbin, hψsafe, htψ, hdom⟩ :=
      (not_isBinaryGammaAdmissible_const_iff_exists_qStrictlyDominates
        hPQ hQP hbin hsafe hcurve).mp hnot
    rw [qStrictlyDominates_def] at hdom
    obtain ⟨ht_le, bStar, _, hQpos⟩ := hdom
    have hle_test : ∀ b : ℬ, ∀ᵐ x ∂P, φ x b ≤ ψ x b := fun b ↦ by
      filter_upwards [(isDecisionCurve_def P Q φ tφ ▸ hcurve).2 b,
        (isDecisionCurve_def P Q ψ tψ ▸ htψ).2 b] with x h1 h2
      rw [h1, h2]
      split_ifs with c1 c2
      · exact le_rfl
      · exact absurd ((ht_le b).trans c1) c2
      · exact zero_le_one
      · exact le_rfl
    have hE_le := ae_eValueOfTest_le_of_binary_canonical_le hbin hsafe hcan hψsafe hle_test
    let I : Set 𝒳 := {x | tψ bStar ≤ ENNReal.ofReal (likelihoodRatio P Q x) ∧
      ENNReal.ofReal (likelihoodRatio P Q x) < tφ bStar}
    have hPpos : 0 < P I := pos_iff_ne_zero.mpr fun h0 ↦ hQpos.ne' (hQP h0)
    have hlt_on_I : ∀ᵐ x ∂P, x ∈ I → eValueOfTest L φ x < eValueOfTest L ψ x := by
      filter_upwards [(isDecisionCurve_def P Q φ tφ ▸ hcurve).2 bStar,
        (isDecisionCurve_def P Q ψ tψ ▸ htψ).2 bStar, isCanonicalBinary_iff.mp hcan bStar,
        hψsafe.ae_eValueENNReal_ne_top] with x hφx hψx hcanx hψfin hxI
      have hφ0 : φ x bStar = 0 := by rw [hφx]; simp [not_le.mpr hxI.2]
      have hψ1 : ψ x bStar = 1 := by rw [hψx]; simp [hxI.1]
      have hφ_lt : eValueOfTest L φ x < L.typeI bStar := by_contra fun hge ↦ by
        have h1 : φ x bStar = 1 := by rw [hcanx]; simp [not_lt.mp hge]
        linarith
      exact lt_of_lt_of_le hφ_lt (by simpa [hψ1] using mul_le_eValueOfTest hψfin bStar)
    have hpos_lt : 0 < P {x | eValueOfTest L φ x < eValueOfTest L ψ x} := by
      by_contra h0
      have hI0 : P I = 0 := measure_mono_null (t := {x | ¬ (x ∈ I →
          eValueOfTest L φ x < eValueOfTest L ψ x)} ∪
          {x | eValueOfTest L φ x < eValueOfTest L ψ x})
        (fun x hxI ↦ by
          by_cases hlt : eValueOfTest L φ x < eValueOfTest L ψ x
          · exact Or.inr hlt
          · exact Or.inl fun h ↦ hlt (h hxI))
        (measure_union_null (ae_iff.mp hlt_on_I) (le_antisymm (not_lt.mp h0) zero_le))
      exact hPpos.ne' hI0
    have hint_lt := integral_lt_of_ae_le_of_pos_local (isSharpEVariable_iff.mp hsharp).1.integrable
      hψsafe.isEVariable.integrable hE_le hpos_lt
    linarith [(isSharpEVariable_iff.mp hsharp).2, hψsafe.isEVariable.integral_le_one]

/-- Characterization of binary $\mathbf{C}$-admissibility for tests `binaryTestOfE L E` induced by
a measurable e-variable $E$ (general sharp version via left-closure compatibility). -/
theorem isBinaryGammaAdmissible_const_binaryTestOfE_iff
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL : HasLossGtOne L)
    [NullSingletonClass (P.map (likelihoodRatio P Q))]
    {E : 𝒳 → ℝ} (hEm : Measurable E) (hE : IsEVariable E P) :
    IsBinaryGammaAdmissible {P} {Q} L (constAdversaries 𝒳 ℬ) (binaryTestOfE L E) ↔
      IsSharpEVariable E P ∧ IsLeftClosureCompatible P L E ∧ IsIncreasingInLR P Q E := by
  constructor
  · intro hadm
    have : IsAtomless P := isAtomless_of_nullSingletonClass_map_lr (Q := Q)
    have heq := eValueOfTest_binaryTestOfE_ae_eq_of_isBinaryGammaAdmissible
      hPQ hQP hL Subset.rfl hE hadm
    exact ⟨isSharpEVariable_congr_ae
        (isSharpEVariable_eValueOfTest_of_isBinaryGammaAdmissible hPQ hQP hL Subset.rfl hadm)
        hE heq,
      isLeftClosureCompatible_of_isBinaryGammaAdmissible_binaryTestOfE
        hPQ hQP hL Subset.rfl hE hadm,
      isIncreasingInLR_congr_ae
        (isIncreasingInLR_binary_of_isBinaryGammaAdmissible_const hPQ hQP hadm).1 heq⟩
  · rintro ⟨hsharp, hcompat, hinc⟩
    have hbin := isBinaryTestFamily_binaryTestOfE L hEm
    have hsafe := isSimpleTypeIRiskSafe_binaryTestOfE L hEm hE
    have heq := eValueOfTest_binaryTestOfE_ae_eq_of_isLeftClosureCompatible hE hcompat
    have hcan : IsCanonicalBinary P L (binaryTestOfE L E) :=
      isCanonicalBinary_iff.mpr fun b ↦ heq.mono fun x hx ↦ by rw [binaryTestOfE_def, hx]
    exact (isBinaryGammaAdmissible_const_iff_of_isCanonicalBinary hPQ hQP hL hbin hsafe hcan).mpr
      ⟨isSharpEVariable_congr_ae hsharp hsafe.isEVariable heq.symm,
        isIncreasingInLR_congr_ae hinc heq.symm,
        exists_hasMinimalDecisionCurve_binaryTestOfE (L := L) hinc hE.ae_nonneg⟩

/-- When the loss span $\mathcal{L}$ is closed in $\mathbb{R}$, `binaryTestOfE L E` is binary
$\mathbf{C}$-admissible if and only if $E$ is sharp, compatible with $\mathcal{L}$, and increasing
in the likelihood ratio. -/
theorem isBinaryGammaAdmissible_const_binaryTestOfE_iff_of_isClosed
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL : HasLossGtOne L) (hclosed : IsClosed (lossSpan L))
    [NullSingletonClass (P.map (likelihoodRatio P Q))]
    {E : 𝒳 → ℝ} (hEm : Measurable E) (hE : IsEVariable E P) :
    IsBinaryGammaAdmissible {P} {Q} L (constAdversaries 𝒳 ℬ) (binaryTestOfE L E) ↔
      IsSharpEVariable E P ∧ IsCompatible P L E ∧ IsIncreasingInLR P Q E := by
  rw [isBinaryGammaAdmissible_const_binaryTestOfE_iff hPQ hQP hL hEm hE,
    isLeftClosureCompatible_iff_isCompatible hclosed]

/-- Complete correspondence between binary $\mathbf{C}$-admissible test families and sharp,
left-closure compatible, LR-increasing e-variables (general sharp form). -/
theorem isBinaryGammaAdmissible_const_iff_exists_eVariable
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL : HasLossGtOne L)
    [NullSingletonClass (P.map (likelihoodRatio P Q))] {φ : 𝒳 → ℬ → ℝ} :
    IsBinaryGammaAdmissible {P} {Q} L (constAdversaries 𝒳 ℬ) φ ↔
      IsBinaryTestFamily φ ∧ IsSimpleTypeIRiskSafe P L φ ∧
        ∃ E : 𝒳 → ℝ, Measurable E ∧ IsSharpEVariable E P ∧
          IsLeftClosureCompatible P L E ∧ IsIncreasingInLR P Q E ∧
          ∀ b : ℬ, ∀ᵐ x ∂P, φ x b = binaryTestOfE L E x b := by
  constructor
  · intro hadm
    have hbin := (isBinaryGammaAdmissible_iff.mp hadm).1
    have hsafe : IsSimpleTypeIRiskSafe P L φ :=
      isSimpleTypeIRiskSafe_def P L φ ▸ (isBinaryGammaAdmissible_iff.mp hadm).2.1
    have hcan := isCanonicalBinary_of_isBinaryGammaAdmissible hPQ hQP Subset.rfl hadm
    obtain ⟨E, hEm, hE, hEae⟩ := exists_measurable_eValue_version hsafe
    have hae : ∀ b : ℬ, ∀ᵐ x ∂P, φ x b = binaryTestOfE L E x b := fun b ↦ by
      filter_upwards [isCanonicalBinary_iff.mp hcan b, hEae] with x h1 h2
      rw [h1, binaryTestOfE_def, h2]
    have hadmE := (isBinaryGammaAdmissible_const_congr_ae hQP hbin hsafe
      (isBinaryTestFamily_binaryTestOfE L hEm)
      (isSimpleTypeIRiskSafe_binaryTestOfE L hEm hE) hae).mp hadm
    obtain ⟨hsharp, hcompat, hinc⟩ :=
      (isBinaryGammaAdmissible_const_binaryTestOfE_iff hPQ hQP hL hEm hE).mp hadmE
    exact ⟨hbin, hsafe, E, hEm, hsharp, hcompat, hinc, hae⟩
  · rintro ⟨hbin, hsafe, E, hEm, hsharp, hcompat, hinc, hae⟩
    have hadmE := (isBinaryGammaAdmissible_const_binaryTestOfE_iff hPQ hQP hL hEm
      (isSharpEVariable_iff.mp hsharp).1).mpr ⟨hsharp, hcompat, hinc⟩
    exact (isBinaryGammaAdmissible_const_congr_ae hQP hbin hsafe
      (isBinaryTestFamily_binaryTestOfE L hEm)
      (isSimpleTypeIRiskSafe_binaryTestOfE L hEm (isSharpEVariable_iff.mp hsharp).1) hae).mpr hadmE

/-- Closed-loss-span form of `isBinaryGammaAdmissible_const_iff_exists_eVariable`: when
$\mathcal{L}$ is closed, a binary test family is $\mathbf{C}$-admissible if and only if it agrees
$P$-a.s. with `binaryTestOfE L E` for a sharp, compatible, LR-increasing e-variable $E$. -/
theorem isBinaryGammaAdmissible_const_iff_exists_eVariable_of_isClosed
    (hPQ : P ≪ Q) (hQP : Q ≪ P) (hL : HasLossGtOne L) (hclosed : IsClosed (lossSpan L))
    [NullSingletonClass (P.map (likelihoodRatio P Q))] {φ : 𝒳 → ℬ → ℝ} :
    IsBinaryGammaAdmissible {P} {Q} L (constAdversaries 𝒳 ℬ) φ ↔
      IsBinaryTestFamily φ ∧ IsSimpleTypeIRiskSafe P L φ ∧
        ∃ E : 𝒳 → ℝ, Measurable E ∧ IsSharpEVariable E P ∧
          IsCompatible P L E ∧ IsIncreasingInLR P Q E ∧
          ∀ b : ℬ, ∀ᵐ x ∂P, φ x b = binaryTestOfE L E x b := by
  rw [isBinaryGammaAdmissible_const_iff_exists_eVariable hPQ hQP hL]
  simp_rw [isLeftClosureCompatible_iff_isCompatible hclosed]

end Classification

/-! ### Applications: single-loss Neyman–Pearson recovery and the likelihood-ratio test -/

section Applications

variable {𝒳 ℬ : Type*} [MeasurableSpace 𝒳]
variable {P Q : Measure 𝒳} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Single-loss Neyman–Pearson recovery from the binary $\mathbf{C}$-admissibility classification:
for a single-scenario loss family $L$ with $L(0, 1) = \alpha^{-1}$ ($\alpha \in (0, 1)$) and
threshold $\kappa = q_{1-\alpha}(P \circ \Lambda^{-1})$, a type-I risk safe binary test family
$\varphi$ on `Unit` is $\mathbf{C}$-admissible if and only if
$\varphi(X, ()) = \mathbf{1}\{\Lambda(X) \ge \kappa\}$ $P$-almost surely. -/
theorem isBinaryGammaAdmissible_const_single_iff_lrNPTest
    (hPQ : P ≪ Q) (hQP : Q ≪ P) [NullSingletonClass (P.map (likelihoodRatio P Q))]
    {L : LossFamily Unit} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL_val : L.typeI () = α⁻¹)
    {φ : 𝒳 → Unit → ℝ} (hbin : IsBinaryTestFamily φ) (hsafe : IsSimpleTypeIRiskSafe P L φ) :
    let κ := (P.map (likelihoodRatio P Q)).quantile (1 - α)
    IsBinaryGammaAdmissible {P} {Q} L (constAdversaries 𝒳 Unit) φ ↔
      ∀ᵐ x ∂P, φ x () = lrNPTest P Q κ 1 x := by
  intro κ
  have hΛm : Measurable (likelihoodRatio P Q) := measurable_likelihoodRatio P Q
  have : IsProbabilityMeasure (P.map (likelihoodRatio P Q)) :=
    ⟨by rw [Measure.map_apply hΛm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hL : HasLossGtOne L := hasLossGtOne_iff.mpr ⟨(), hL_val.symm ▸ (one_lt_inv₀ hα0).mpr hα1⟩
  have hL_span : lossSpan L = {α⁻¹} := by ext y; simp [lossSpan_def, hL_val, eq_comm]
  have hL_closed : IsClosed (lossSpan L) := hL_span ▸ isClosed_singleton
  have hcdf_κ : cdf (P.map (likelihoodRatio P Q)) κ = 1 - α :=
    Measure.cdf_quantile_of_noAtoms (P.map (likelihoodRatio P Q)) (by linarith) (by linarith)
  have hIci_eq : P {x | κ ≤ likelihoodRatio P Q x} = (P.map (likelihoodRatio P Q)) (Ioi κ) := by
    rw [Measure.map_apply hΛm measurableSet_Ioi]
    have hdiff : {x | κ ≤ likelihoodRatio P Q x} =
        (likelihoodRatio P Q ⁻¹' Ioi κ) ∪ (likelihoodRatio P Q ⁻¹' {κ}) := by
      ext x; simp [le_iff_lt_or_eq, eq_comm]
    have hsing : P (likelihoodRatio P Q ⁻¹' {κ}) = 0 := by
      simpa [Measure.map_apply hΛm (measurableSet_singleton κ)] using
        measure_singleton (μ := P.map (likelihoodRatio P Q)) κ
    rw [hdiff]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hsing, add_zero]))
      (measure_mono subset_union_left)
  have hIci_real : P.real {x | κ ≤ likelihoodRatio P Q x} = α := by
    rw [measureReal_def, hIci_eq, ← measureReal_def, Measure.measureReal_Ioi_eq_one_sub_cdf,
      hcdf_κ]; ring
  have hnp_pow : testPower (lrNPTest P Q κ 1) P = α := by
    rw [testPower_def,
      show lrNPTest P Q κ 1 = {x | κ ≤ likelihoodRatio P Q x}.indicator (1 : 𝒳 → ℝ) from
        funext fun x ↦ by rw [lrNPTest_one_apply, Set.indicator_apply]; simp,
      integral_indicator_one (measurableSet_le measurable_const hΛm), hIci_real]
  constructor
  · intro hadm
    obtain ⟨_, _, E, _, hsharp, hcompat, hinc, hae⟩ :=
      (isBinaryGammaAdmissible_const_iff_exists_eVariable_of_isClosed
        hPQ hQP hL hL_closed).mp hadm
    have hE := (isSharpEVariable_iff.mp hsharp).1
    have hE_eq : E =ᵐ[P] fun x ↦ α⁻¹ * φ x () := by
      rw [isCompatible_def] at hcompat
      filter_upwards [hcompat, hae ()] with x hmem hφx
      rw [hφx, binaryTestOfE_def, hL_val]
      simp only [hL_span, mem_union, mem_singleton_iff] at hmem
      rcases hmem with h1 | h0
      · simp [h1]
      · simp [h0, not_le.mpr (inv_pos.mpr hα0)]
    have hφ_pow : testPower (fun x ↦ φ x ()) P = α := by
      have hint : ∫ x, α⁻¹ * φ x () ∂P = 1 :=
        (integral_congr_ae hE_eq).symm.trans (isSharpEVariable_iff.mp hsharp).2
      rw [integral_const_mul, ← testPower_def] at hint
      have hmul : α * (α⁻¹ * testPower (fun x ↦ φ x ()) P) = α * 1 := congrArg (α * ·) hint
      rwa [← mul_assoc, mul_inv_cancel₀ hα0.ne', one_mul, mul_one] at hmul
    obtain ⟨t, ht⟩ := exists_hasMinimalDecisionCurve_binaryTestOfE (L := L) hinc hE.ae_nonneg
    have hφ_t : ∀ᵐ x ∂P, φ x () =
        if t () ≤ ENNReal.ofReal (likelihoodRatio P Q x) then 1 else 0 := by
      filter_upwards [hae (), (isDecisionCurve_def P Q (binaryTestOfE L E) t ▸
        (hasMinimalDecisionCurve_def P Q L _ t ▸ ht).1).2 ()] with x h1 h2
      exact h1.trans h2
    have ht_ne_top : t () ≠ ∞ := fun htop ↦ by
      have h0 : testPower (fun x ↦ φ x ()) P = 0 := by
        rw [testPower_def, integral_congr_ae (hφ_t.mono fun x hx ↦
          show φ x () = 0 by rw [hx, htop]; simp [ENNReal.ofReal_ne_top]), integral_zero]
      linarith
    set k : ℝ := (t ()).toReal
    have hφ_k : ∀ᵐ x ∂P, φ x () = if k ≤ likelihoodRatio P Q x then 1 else 0 :=
      hφ_t.mono fun x hx ↦ by
        have hiff : t () ≤ ENNReal.ofReal (likelihoodRatio P Q x) ↔ k ≤ likelihoodRatio P Q x := by
          rw [← ENNReal.ofReal_toReal ht_ne_top,
            ENNReal.ofReal_le_ofReal_iff (likelihoodRatio_nonneg P Q x)]
        rw [hx]; simp only [hiff]
    have hk_real : P.real {x | k ≤ likelihoodRatio P Q x} = α := by
      have hae_ind : (fun x ↦ φ x ()) =ᵐ[P]
          {x | k ≤ likelihoodRatio P Q x}.indicator (1 : 𝒳 → ℝ) :=
        hφ_k.mono fun x hx ↦ by dsimp only; rw [hx, Set.indicator_apply]; simp
      rw [← hφ_pow, testPower_def, integral_congr_ae hae_ind,
        integral_indicator_one (measurableSet_le measurable_const hΛm)]
    have hsym_aux : ∀ {a b : ℝ}, a ≤ b → P.real {x | a ≤ likelihoodRatio P Q x} = α →
        P.real {x | b ≤ likelihoodRatio P Q x} = α →
        ∀ᵐ x ∂P, (if a ≤ likelihoodRatio P Q x then (1 : ℝ) else 0) =
          if b ≤ likelihoodRatio P Q x then 1 else 0 := fun {a b} hab ha hb ↦ by
      have hsub : {x | b ≤ likelihoodRatio P Q x} ⊆ {x | a ≤ likelihoodRatio P Q x} :=
        fun _ hx ↦ hab.trans hx
      have hdiff_real : P.real ({x | a ≤ likelihoodRatio P Q x} \
          {x | b ≤ likelihoodRatio P Q x}) = 0 := by
        rw [measureReal_sdiff (μ := P) hsub (measurableSet_le measurable_const hΛm), ha, hb,
          sub_self]
      refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_)
        ((measureReal_eq_zero_iff (measure_ne_top P _)).mp hdiff_real))
      by_cases h1 : a ≤ likelihoodRatio P Q x
      · exact ⟨h1, fun h2 ↦ hx (by simp [h1, show b ≤ likelihoodRatio P Q x from h2])⟩
      · exact absurd
          (by simp [h1, show ¬ b ≤ likelihoodRatio P Q x from fun h2 ↦ h1 (hab.trans h2)]) hx
    have hsym_ae : ∀ᵐ x ∂P, (if k ≤ likelihoodRatio P Q x then (1 : ℝ) else 0) =
        if κ ≤ likelihoodRatio P Q x then 1 else 0 :=
      (le_total k κ).elim (fun h ↦ hsym_aux h hk_real hIci_real)
        (fun h ↦ (hsym_aux h hIci_real hk_real).mono fun _ hx ↦ hx.symm)
    filter_upwards [hφ_k, hsym_ae] with x hx heq
    rw [hx, heq, lrNPTest_one_apply]
  · intro hae_np
    let E_np : 𝒳 → ℝ := fun x ↦ α⁻¹ * lrNPTest P Q κ 1 x
    have hnp_rt := isRandomizedTest_lrNPTest P Q κ ⟨zero_le_one, le_rfl⟩
    have hE_sharp : IsSharpEVariable E_np P := by
      have hint_eq : ∫ x, E_np x ∂P = 1 := by
        rw [integral_const_mul, ← testPower_def, hnp_pow, inv_mul_cancel₀ hα0.ne']
      exact isSharpEVariable_iff.mpr ⟨isEVariable_iff.mpr ⟨(hnp_rt.integrable P).const_mul α⁻¹,
        Eventually.of_forall fun x ↦ mul_nonneg (inv_pos.mpr hα0).le (hnp_rt.nonneg x),
        hint_eq.le⟩, hint_eq⟩
    have hE_compat : IsCompatible P L E_np := isCompatible_def P L E_np ▸ Eventually.of_forall
      fun x ↦ by
        rw [hL_span, mem_union, mem_singleton_iff, mem_singleton_iff]
        dsimp only [E_np]; rw [lrNPTest_one_apply]; split_ifs <;> simp
    have hE_inc : IsIncreasingInLR P Q E_np := isIncreasingInLR_def P Q E_np ▸
      ⟨univ, MeasurableSet.univ, by simp, fun x₁ _ x₂ _ hle ↦ by
        dsimp only [E_np]; rw [lrNPTest_one_apply, lrNPTest_one_apply]
        split_ifs with c1 c2
        · exact le_rfl
        · exact absurd (c1.trans hle) c2
        · exact mul_le_mul_of_nonneg_left zero_le_one (inv_pos.mpr hα0).le
        · exact le_rfl⟩
    have hae_bin : ∀ b : Unit, ∀ᵐ x ∂P, φ x b = binaryTestOfE L E_np x b := fun () ↦
      hae_np.mono fun x hx ↦ by
        rw [hx, binaryTestOfE_def, hL_val]
        have h1 := lrNPTest_one_apply P Q κ x
        simp only [E_np, h1]
        by_cases c1 : κ ≤ likelihoodRatio P Q x <;>
          simp [c1, not_le.mpr (inv_pos.mpr hα0)]
    exact (isBinaryGammaAdmissible_const_iff_exists_eVariable_of_isClosed
      hPQ hQP hL hL_closed).mpr
      ⟨hbin, hsafe, E_np, hnp_rt.measurable.const_mul α⁻¹, hE_sharp, hE_compat, hE_inc, hae_bin⟩

/-- When $(0, \infty) \subseteq \mathcal{L}$ (for instance $L_b(0, 1) = b$ for all $b > 0$), the
canonical likelihood-ratio test family $\varphi_\Lambda(X, b) = \mathbf{1}\{\Lambda(X) \ge
L_b(0, 1)\}$ is binary $\mathbf{C}$-admissible. -/
theorem isBinaryGammaAdmissible_const_binaryTestOfE_likelihoodRatio
    [Preorder ℬ] (hPQ : P ≪ Q) (hQP : Q ≪ P) [NullSingletonClass (P.map (likelihoodRatio P Q))]
    {L : LossFamily ℬ} (hL_span : Set.Ioi (0 : ℝ) ⊆ lossSpan L) :
    IsBinaryGammaAdmissible {P} {Q} L (constAdversaries 𝒳 ℬ)
      (binaryTestOfE L (likelihoodRatio P Q)) := by
  have hL : HasLossGtOne L := by
    obtain ⟨b, hb⟩ := mem_lossSpan_iff.mp (hL_span (show (0 : ℝ) < 2 by norm_num))
    exact hasLossGtOne_iff.mpr ⟨b, by linarith⟩
  have hsharp : IsSharpEVariable (likelihoodRatio P Q) P := isSharpEVariable_likelihoodRatio hQP
  have hcompat : IsLeftClosureCompatible P L (likelihoodRatio P Q) :=
    IsCompatible.isLeftClosureCompatible (isCompatible_iff.mpr (Eventually.of_forall fun x ↦
      (likelihoodRatio_nonneg P Q x).eq_or_lt.elim (fun h0 ↦ Or.inr h0.symm)
        (fun hpos ↦ Or.inl (hL_span hpos))))
  have hinc : IsIncreasingInLR P Q (likelihoodRatio P Q) :=
    isIncreasingInLR_def P Q (likelihoodRatio P Q) ▸
      ⟨univ, MeasurableSet.univ, by simp, fun _ _ _ _ h ↦ h⟩
  exact (isBinaryGammaAdmissible_const_binaryTestOfE_iff hPQ hQP hL (measurable_likelihoodRatio P Q)
    (isSharpEVariable_iff.mp hsharp).1).mpr ⟨hsharp, hcompat, hinc⟩

end Applications

end Papers.arxiv_2508_00770

end
