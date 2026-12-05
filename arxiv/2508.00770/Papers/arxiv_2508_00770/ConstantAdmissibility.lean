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

public import Papers.arxiv_2508_00770.Properties
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Norm
import Papers.arxiv_2508_00770.NeymanPearson
import TauCeti.Probability.Cdf

/-!
# $\mathbf{C}$-Admissibility: Likelihood-Ratio Monotonicity, Compatibility, and Decision Curves

LR separation, LR-monotonicity and compatibility of $\mathbf{C}$-admissible tests, monotone
rearrangements, and decision-curve existence/uniqueness under standard Lean axioms
(`{body,appendix}.tex`, `arXiv:2508.00770`: `\label{lem:QA>QB}`).
-/

public section

namespace Papers.arxiv_2508_00770

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

section LRInfrastructure

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P Q : Measure 𝒳}

private lemma nonempty_of_measure_pos {s : Set 𝒳} (h : 0 < P s) : s.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun e ↦ by simp [e] at h

private lemma ae_lr_ne [NullSingletonClass (P.map (likelihoodRatio P Q))] (k : ℝ) :
    ∀ᵐ x ∂P, likelihoodRatio P Q x ≠ k := by
  have h0 := measure_singleton (μ := P.map (likelihoodRatio P Q)) k
  rw [Measure.map_apply (measurable_likelihoodRatio P Q) (measurableSet_singleton k)] at h0
  rw [ae_iff]; convert h0 using 2; ext x; simp

section SeparatedBounds

variable [SigmaFinite P] [IsFiniteMeasure Q]

private lemma integrableOn_likelihoodRatio (hQP : Q ≪ P) (s : Set 𝒳) :
    IntegrableOn (likelihoodRatio P Q) s P := by
  refine Integrable.integrableOn ⟨(measurable_likelihoodRatio P Q).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (likelihoodRatio_nonneg P Q))]
  exact (lintegral_mono (g := Q.rnDeriv P) fun _ ↦ by
    rw [likelihoodRatio_def]; exact ENNReal.ofReal_toReal_le).trans_lt
      (by rw [Measure.lintegral_rnDeriv hQP]; exact measure_lt_top Q univ)

private lemma setIntegral_lr_le (hQP : Q ≪ P) {A : Set 𝒳} (hA : MeasurableSet A)
    (hPfin : P A ≠ ∞) {c : ℝ} (h : ∀ x ∈ A, likelihoodRatio P Q x ≤ c) :
    Q.real A ≤ c * P.real A := by
  rw [← setIntegral_likelihoodRatio hQP hA, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrableOn_likelihoodRatio hQP A)
    (integrableOn_const (hs := hPfin)) hA h

private lemma setIntegral_lr_ge (hQP : Q ≪ P) {A : Set 𝒳} (hA : MeasurableSet A)
    (hPfin : P A ≠ ∞) {c : ℝ} (h : ∀ x ∈ A, c ≤ likelihoodRatio P Q x) :
    c * P.real A ≤ Q.real A := by
  rw [← setIntegral_likelihoodRatio hQP hA, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrableOn_const (hs := hPfin))
    (integrableOn_likelihoodRatio hQP A) hA h

/-- Likelihood-ratio separation inequality (`measureReal` form). -/
theorem measureReal_lt_of_lr_separated (hQP : Q ≪ P) {A₁ A₂ : Set 𝒳} (hA₁ : MeasurableSet A₁)
    (hA₂ : MeasurableSet A₂) {c₁ c₂ : ℝ} (hc : c₁ < c₂) (hc₂ : 0 < c₂)
    (h₁ : ∀ x ∈ A₁, likelihoodRatio P Q x ≤ c₁) (h₂ : ∀ x ∈ A₂, c₂ ≤ likelihoodRatio P Q x)
    (hP₂pos : 0 < P A₂) (hP₂fin : P A₂ ≠ ∞) (hPle : P A₁ ≤ P A₂) : Q.real A₁ < Q.real A₂ := by
  have hQ₁ := setIntegral_lr_le hQP hA₁ (lt_of_le_of_lt hPle hP₂fin.lt_top).ne h₁
  have hQ₂ := setIntegral_lr_ge hQP hA₂ hP₂fin h₂
  have hP₂r : 0 < P.real A₂ := ENNReal.toReal_pos hP₂pos.ne' hP₂fin
  by_cases hc₁ : 0 ≤ c₁
  · have hP₁₂ : P.real A₁ ≤ P.real A₂ := by
      rw [measureReal_def, measureReal_def]; exact ENNReal.toReal_mono hP₂fin hPle
    linarith [mul_le_mul_of_nonneg_left hP₁₂ hc₁, mul_lt_mul_of_pos_right hc hP₂r]
  · have : Q.real A₁ = 0 := by
      simp [Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hc₁ ((likelihoodRatio_nonneg P Q x).trans (h₁ x hx))]
    linarith [mul_pos hc₂ hP₂r]

/-- Likelihood-ratio separation inequality (`ℝ≥0∞` form). -/
theorem measure_lt_of_lr_separated (hQP : Q ≪ P) {A₁ A₂ : Set 𝒳} (hA₁ : MeasurableSet A₁)
    (hA₂ : MeasurableSet A₂) {c₁ c₂ : ℝ} (hc : c₁ < c₂) (hc₂ : 0 < c₂)
    (h₁ : ∀ x ∈ A₁, likelihoodRatio P Q x ≤ c₁) (h₂ : ∀ x ∈ A₂, c₂ ≤ likelihoodRatio P Q x)
    (hP₂pos : 0 < P A₂) (hP₂fin : P A₂ ≠ ∞) (hPle : P A₁ ≤ P A₂) : Q A₁ < Q A₂ :=
  (ENNReal.toReal_lt_toReal (measure_ne_top Q A₁) (measure_ne_top Q A₂)).mp <| by
    simpa only [← measureReal_def] using
      measureReal_lt_of_lr_separated hQP hA₁ hA₂ hc hc₂ h₁ h₂ hP₂pos hP₂fin hPle

/-- Ratio form of the likelihood-ratio separation inequality. -/
theorem measureReal_div_lt_of_lr_separated (hQP : Q ≪ P) {A₁ A₂ : Set 𝒳} (hA₁ : MeasurableSet A₁)
    (hA₂ : MeasurableSet A₂) {c₁ c₂ : ℝ} (hc : c₁ < c₂)
    (h₁ : ∀ x ∈ A₁, likelihoodRatio P Q x ≤ c₁) (h₂ : ∀ x ∈ A₂, c₂ ≤ likelihoodRatio P Q x)
    (hP₁pos : 0 < P A₁) (hP₁fin : P A₁ ≠ ∞) (hP₂pos : 0 < P A₂) (hP₂fin : P A₂ ≠ ∞) :
    Q.real A₁ / Q.real A₂ < P.real A₁ / P.real A₂ := by
  obtain ⟨x₁, hx₁⟩ := nonempty_of_measure_pos hP₁pos
  have hc₂ : 0 < c₂ := lt_of_le_of_lt ((likelihoodRatio_nonneg P Q x₁).trans (h₁ x₁ hx₁)) hc
  have hQ₁ := setIntegral_lr_le hQP hA₁ hP₁fin h₁; have hQ₂ := setIntegral_lr_ge hQP hA₂ hP₂fin h₂
  have hP₁r : 0 < P.real A₁ := ENNReal.toReal_pos hP₁pos.ne' hP₁fin
  have hP₂r : 0 < P.real A₂ := ENNReal.toReal_pos hP₂pos.ne' hP₂fin
  rw [div_lt_div_iff₀ (lt_of_lt_of_le (mul_pos hc₂ hP₂r) hQ₂) hP₂r]
  exact (mul_le_mul_of_nonneg_right hQ₁ hP₂r.le).trans_lt <|
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hc hP₁r) hP₂r).trans_le <|
      (show (c₂ * P.real A₁) * P.real A₂ = P.real A₁ * (c₂ * P.real A₂) by ring).le.trans
        (mul_le_mul_of_nonneg_left hQ₂ hP₁r.le)

end SeparatedBounds

private lemma countable_of_lt_rat {S : Set ℝ} {q : ∀ x ∈ S, ℚ}
    (hbad : ∀ {a b : S}, a.1 < b.1 → q a.1 a.2 = q b.1 b.2 → False) : S.Countable :=
  Set.countable_coe_iff.mp <| Function.Injective.countable (f := fun x : S ↦ q x.1 x.2)
    fun a b heq ↦ Subtype.ext <| (lt_trichotomy a.1 b.1).elim (fun h ↦ absurd heq (hbad h))
      fun h ↦ h.resolve_right fun hgt ↦ hbad hgt heq.symm

/-- Atomless likelihood ratios allow splitting any positive-measure event into two equal-measure
strictly LR-separated subsets. -/
theorem exists_lr_separated_subsets_eq_measure [IsProbabilityMeasure P]
    [NullSingletonClass (P.map (likelihoodRatio P Q))]
    {A : Set 𝒳} (hA : MeasurableSet A) (hApos : 0 < P A) :
    ∃ (A₁ A₂ : Set 𝒳) (c₁ c₂ : ℝ),
      MeasurableSet A₁ ∧ MeasurableSet A₂ ∧ A₁ ⊆ A ∧ A₂ ⊆ A ∧ Disjoint A₁ A₂ ∧
      P A₁ = P A₂ ∧ 0 < P A₁ ∧ 0 ≤ c₁ ∧ c₁ < c₂ ∧
      (∀ x ∈ A₁, likelihoodRatio P Q x ≤ c₁) ∧ (∀ x ∈ A₂, c₂ ≤ likelihoodRatio P Q x) := by
  let Λ : 𝒳 → ℝ := likelihoodRatio P Q; have hΛ : Measurable Λ := measurable_likelihoodRatio P Q
  let ν : Measure ℝ := (P A)⁻¹ • ((P.restrict A).map Λ); have hPAfin : P A ≠ ∞ := measure_ne_top P A
  have hν_eq : ∀ {s : Set ℝ}, MeasurableSet s → P (A ∩ Λ ⁻¹' s) = P A * ν s := fun hs ↦ by
    simp only [ν, smul_apply, smul_eq_mul, Measure.map_apply hΛ hs, Measure.restrict_apply (hΛ hs),
      inter_comm A]; rw [← mul_assoc, ENNReal.mul_inv_cancel hApos.ne' hPAfin, one_mul]
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, smul_eq_mul, Measure.map_apply hΛ MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ]; exact ENNReal.inv_mul_cancel hApos.ne' hPAfin⟩
  have : NullSingletonClass ν := ⟨fun y ↦ by
    simp only [ν, smul_apply, smul_eq_mul, Measure.map_apply hΛ (measurableSet_singleton y),
      Measure.restrict_apply (hΛ (measurableSet_singleton y))]
    rw [measure_mono_null inter_subset_left (by
      simpa [Measure.map_apply hΛ (measurableSet_singleton y)] using
        measure_singleton (μ := P.map Λ) y), mul_zero]⟩
  set c₁ : ℝ := ν.quantile (1 / 4); set c₂ : ℝ := ν.quantile (3 / 4)
  have hc_lt : c₁ < c₂ := Measure.strictMonoOn_quantile_of_noAtoms ν
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hν₁ : ν (Iic c₁) = ENNReal.ofReal (1 / 4) := by
    have h := cdf_eq_real ν c₁
    rw [Measure.cdf_quantile_of_noAtoms ν (by norm_num) (by norm_num), measureReal_def] at h
    rw [h, ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have hν₂ : ν (Ioi c₂) = ENNReal.ofReal (1 / 4) := by
    have h := Measure.measureReal_Ioi_eq_one_sub_cdf ν c₂
    rw [Measure.cdf_quantile_of_noAtoms ν (by norm_num) (by norm_num), measureReal_def,
      show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] at h
    rw [← h, ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have hPA₁ := (hν_eq measurableSet_Iic).trans (by rw [hν₁])
  have hPA₁pos : 0 < P (A ∩ Λ ⁻¹' Iic c₁) :=
    hPA₁ ▸ ENNReal.mul_pos hApos.ne' (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  obtain ⟨x₁, hx₁⟩ := nonempty_of_measure_pos hPA₁pos
  exact ⟨A ∩ Λ ⁻¹' Iic c₁, A ∩ Λ ⁻¹' Ioi c₂, c₁, c₂, hA.inter (hΛ measurableSet_Iic),
    hA.inter (hΛ measurableSet_Ioi), inter_subset_left, inter_subset_left,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 (lt_trans hc_lt h2.2),
    hPA₁.trans ((hν_eq measurableSet_Ioi).trans (by rw [hν₂])).symm, hPA₁pos,
    (likelihoodRatio_nonneg P Q x₁).trans hx₁.2, hc_lt, fun _ hx ↦ hx.2, fun _ hx ↦ le_of_lt hx.2⟩

/-- Rational-grid characterization of `IsStrictlyIncreasingInLR`. -/
theorem isStrictlyIncreasingInLR_of_no_inversion {f : 𝒳 → ℝ} (hf : AEMeasurable f P)
    (hno : ∀ q₁ q₂ r₁ r₂ : ℚ, q₁ < q₂ → r₁ < r₂ →
      P {x | likelihoodRatio P Q x ≤ q₁ ∧ (r₂ : ℝ) ≤ f x} = 0 ∨
        P {x | (q₂ : ℝ) ≤ likelihoodRatio P Q x ∧ f x ≤ r₁} = 0) :
    IsStrictlyIncreasingInLR P Q f := by
  classical
  let g := hf.mk f; have hgm := hf.measurable_mk; let E₀ := toMeasurable P {x | f x ≠ g x}
  have hE₀0 : P E₀ = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hf.ae_eq_mk
  have hfg : ∀ {x}, x ∉ E₀ → f x = g x := fun hx ↦ by_contra fun h ↦ hx (subset_toMeasurable P _ h)
  let Λ := likelihoodRatio P Q; have hΛm := measurable_likelihoodRatio P Q
  let Aset : ℚ × ℚ → Set 𝒳 := fun p ↦ {x | Λ x ≤ p.1 ∧ (p.2 : ℝ) ≤ g x}
  let Bset : ℚ × ℚ → Set 𝒳 := fun p ↦ {x | (p.1 : ℝ) ≤ Λ x ∧ g x ≤ p.2}
  let N : ℚ × ℚ × ℚ × ℚ → Set 𝒳 := fun t ↦ if t.1 < t.2.1 ∧ t.2.2.1 < t.2.2.2 then
    if P (Aset (t.1, t.2.2.2)) = 0 then Aset (t.1, t.2.2.2) else Bset (t.2.1, t.2.2.1) else ∅
  have hNm : ∀ t, MeasurableSet (N t) := fun t ↦ by
    dsimp only [N]; split_ifs
    · exact (measurableSet_le hΛm measurable_const).inter (measurableSet_le measurable_const hgm)
    · exact (measurableSet_le measurable_const hΛm).inter (measurableSet_le hgm measurable_const)
    · exact MeasurableSet.empty
  have hN0 : ∀ t, P (N t) = 0 := fun t ↦ by
    have htr : ∀ (p : 𝒳 → ℝ → Prop), P {x | p x (f x)} = 0 → P {x | p x (g x)} = 0 := fun p h0 ↦
      measure_mono_null (t := {x | p x (f x)} ∪ E₀)
        (fun x hx ↦ if hxe : x ∈ E₀ then Or.inr hxe
          else Or.inl (by change p x (f x); rwa [hfg hxe]))
        (measure_union_null h0 hE₀0)
    dsimp only [N]; split_ifs with hlt hA0
    · exact hA0
    · exact (hno t.1 t.2.1 t.2.2.1 t.2.2.2 hlt.1 hlt.2).elim
        (fun h1 ↦ absurd (htr (fun x v ↦ Λ x ≤ t.1 ∧ (t.2.2.2 : ℝ) ≤ v) h1) hA0)
        (htr (fun x v ↦ (t.2.1 : ℝ) ≤ Λ x ∧ v ≤ t.2.2.1))
    · exact measure_empty
  rw [isStrictlyIncreasingInLR_def]
  refine ⟨(E₀ ∪ ⋃ t, N t)ᶜ, ((measurableSet_toMeasurable P _).union (.iUnion hNm)).compl,
    by rw [compl_compl]; exact measure_union_null hE₀0 (measure_iUnion_null hN0),
    fun x₁ hx₁ x₂ hx₂ hlt ↦ le_of_not_gt fun hgt ↦ ?_⟩
  have hgx₁ := (hfg fun h ↦ hx₁ (Or.inl h)).symm; have hgx₂ := (hfg fun h ↦ hx₂ (Or.inl h)).symm
  obtain ⟨q₁, hq1, hq1'⟩ := exists_rat_btwn hlt; obtain ⟨q₂, hq2, hq2'⟩ := exists_rat_btwn hq1'
  obtain ⟨r₁, hr1, hr1'⟩ := exists_rat_btwn hgt; obtain ⟨r₂, hr2, hr2'⟩ := exists_rat_btwn hr1'
  have hq : q₁ < q₂ := Rat.cast_lt.mp hq2; have hr : r₁ < r₂ := Rat.cast_lt.mp hr2
  by_cases hA0 : P (Aset (q₁, r₂)) = 0
  · exact hx₁ (Or.inr (mem_iUnion.mpr ⟨(q₁, q₂, r₁, r₂), by
      simp [N, hq, hr, hA0, Aset, show Λ x₁ ≤ q₁ from hq1.le, hgx₁ ▸ hr2'.le]⟩))
  · exact hx₂ (Or.inr (mem_iUnion.mpr ⟨(q₁, q₂, r₁, r₂), by
      simp [N, hq, hr, hA0, Bset, show (q₂ : ℝ) ≤ Λ x₂ from hq2'.le, hgx₂ ▸ hr1.le]⟩))

/-- Under atomless likelihood ratio, `IsStrictlyIncreasingInLR` upgrades to `IsIncreasingInLR`. -/
theorem isIncreasingInLR_of_isStrictlyIncreasingInLR
    [NullSingletonClass (P.map (likelihoodRatio P Q))] {f : 𝒳 → ℝ}
    (h : IsStrictlyIncreasingInLR P Q f) : IsIncreasingInLR P Q f := by
  classical
  rw [isStrictlyIncreasingInLR_def] at h; obtain ⟨S, hSm, hS0, hmono⟩ := h
  let Λ := likelihoodRatio P Q; have hΛm := measurable_likelihoodRatio P Q
  let lo : ℝ → EReal := fun t ↦ ⨅ x ∈ S ∩ Λ ⁻¹' {t}, (f x : EReal)
  let hi : ℝ → EReal := fun t ↦ ⨆ x ∈ S ∩ Λ ⁻¹' {t}, (f x : EReal)
  have hhi_le_lo : ∀ {t₁ t₂ : ℝ}, t₁ < t₂ → hi t₁ ≤ lo t₂ := fun hlt ↦
    iSup₂_le fun x₁ hx₁ ↦ le_iInf₂ fun x₂ hx₂ ↦
      EReal.coe_le_coe_iff.mpr (hmono x₁ hx₁.1 x₂ hx₂.1 (by change Λ x₁ < Λ x₂; rwa [hx₁.2, hx₂.2]))
  let D : Set ℝ := {t | lo t < hi t}
  have hD_countable : D.Countable := by
    have hex : ∀ t ∈ D, ∃ q : ℚ, lo t < (q : ℝ) ∧ ((q : ℝ) : EReal) < hi t := fun t ht ↦ by
      have hlt_ex : ∃ x₁ ∈ S ∩ Λ ⁻¹' {t}, ∃ x₂ ∈ S ∩ Λ ⁻¹' {t}, f x₁ < f x₂ := by
        by_contra hnot; push Not at hnot
        exact not_lt_of_ge (iSup₂_le fun x₁ hx₁ ↦ le_iInf₂ fun x₂ hx₂ ↦
          EReal.coe_le_coe_iff.mpr (hnot x₂ hx₂ x₁ hx₁)) ht
      obtain ⟨x₁, hx₁, x₂, hx₂, hfx⟩ := hlt_ex; obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hfx
      exact ⟨q, lt_of_le_of_lt (iInf₂_le x₁ hx₁) (EReal.coe_lt_coe_iff.mpr hq₁),
        lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hq₂)
          (le_iSup₂ (f := fun x (_ : x ∈ S ∩ Λ ⁻¹' {t}) ↦ (f x : EReal)) x₂ hx₂)⟩
    choose q hq using hex
    exact countable_of_lt_rat (q := q) fun {a b} hlt hqeq ↦
      lt_irrefl _ (lt_trans (hqeq ▸ (hq a.1 a.2).2) (lt_of_le_of_lt (hhi_le_lo hlt) (hq b.1 b.2).1))
  rw [isIncreasingInLR_def]
  refine ⟨S \ Λ ⁻¹' D, hSm.diff (hΛm hD_countable.measurableSet), by
      rw [Set.sdiff_eq, compl_inter, compl_compl]
      exact measure_union_null hS0 (by rw [← Measure.map_apply hΛm hD_countable.measurableSet]
                                       exact hD_countable.measure_zero (P.map Λ)),
    fun x₁ hx₁ x₂ hx₂ hle ↦ (lt_or_eq_of_le hle).elim (hmono x₁ hx₁.1 x₂ hx₂.1) fun heq ↦
      EReal.coe_le_coe_iff.mp
        ((le_iSup₂ (f := fun x (_ : x ∈ S ∩ Λ ⁻¹' {Λ x₁}) ↦ (f x : EReal)) x₁ ⟨hx₁.1, rfl⟩).trans
          ((not_lt.mp hx₁.2).trans
            (iInf₂_le (f := fun x (_ : x ∈ S ∩ Λ ⁻¹' {Λ x₁}) ↦ (f x : EReal))
              x₂ ⟨hx₂.1, heq.symm⟩)))⟩

/-- Any `IsIncreasingInLR` function factors `P`-a.e. in `ℝ≥0∞` through a monotone function of LR. -/
theorem exists_monotone_ennreal_of_isIncreasingInLR {f : 𝒳 → ℝ} (h : IsIncreasingInLR P Q f) :
    ∃ g : ℝ → ℝ≥0∞, Monotone g ∧ ∀ᵐ x ∂P, ENNReal.ofReal (f x) = g (likelihoodRatio P Q x) := by
  rw [isIncreasingInLR_def] at h; obtain ⟨S, _, hS0, hmono⟩ := h
  refine ⟨fun t ↦ ⨆ x ∈ S ∩ {y | likelihoodRatio P Q y ≤ t}, ENNReal.ofReal (f x),
    fun _ t₂ ht ↦ iSup₂_le fun x hx ↦
      le_iSup₂ (f := fun y (_ : y ∈ S ∩ {z | likelihoodRatio P Q z ≤ t₂}) ↦ ENNReal.ofReal (f y))
        x ⟨hx.1, hx.2.trans ht⟩, ?_⟩
  filter_upwards [ae_iff.mpr (by simpa [Set.compl_def] using hS0)] with x hx
  exact le_antisymm
    (le_iSup₂ (f := fun y (_ : y ∈ S ∩ {z | likelihoodRatio P Q z ≤ likelihoodRatio P Q x}) ↦
      ENNReal.ofReal (f y)) x ⟨hx, show likelihoodRatio P Q x ≤ likelihoodRatio P Q x from le_rfl⟩)
    (iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal (hmono y hy.1 x hx hy.2))

/-- Countable left-closure approximation for any `LossFamily ℬ`. -/
lemma exists_countable_lossSpan_left_approx {ℬ : Type*} [Preorder ℬ] (L : LossFamily ℬ) :
    ∃ D : Set ℬ, D.Countable ∧
      ∀ v : ℝ, (⨆ b : ℬ, if L.typeI b ≤ v then ENNReal.ofReal (L.typeI b) else 0) =
        ⨆ b ∈ D, if L.typeI b ≤ v then ENNReal.ofReal (L.typeI b) else 0 := by
  classical
  let R : Set ℝ := Set.range L.typeI
  obtain ⟨S₀, hS₀c, hS₀dense⟩ := TopologicalSpace.exists_countable_dense R
  let S₁ : Set ℝ := {y ∈ R | ∃ q : ℚ, (q : ℝ) < y ∧ ∀ z ∈ R, z < y → z ≤ (q : ℝ)}
  have hS₁c : S₁.Countable := by
    choose q hq using fun y (hy : y ∈ S₁) ↦ hy.2
    exact countable_of_lt_rat (q := q) fun {a b} hlt hqeq ↦
      not_lt_of_ge (hqeq ▸ (hq b.1 b.2).2 a.1 a.2.1 hlt) (hq a.1 a.2).1
  let S : Set ℝ := (Subtype.val '' S₀) ∪ S₁
  have hSsub : S ⊆ R := union_subset (fun _ ⟨⟨_, hy⟩, _, heq⟩ ↦ heq ▸ hy) fun _ hy ↦ hy.1
  choose idx hidx using fun y (hy : y ∈ S) ↦ hSsub hy
  let D : Set ℬ := range fun y : S ↦ idx y.1 y.2
  have : Countable S := ((hS₀c.image _).union hS₁c).to_subtype
  refine ⟨D, countable_range _, fun v ↦ le_antisymm (iSup_le fun b ↦ ?_) (iSup₂_le fun b _ ↦
    le_iSup (fun b' : ℬ ↦ if L.typeI b' ≤ v then ENNReal.ofReal (L.typeI b') else 0) b)⟩
  split_ifs with hbv
  · by_cases hiso : L.typeI b ∈ S₁
    · exact le_iSup₂_of_le (idx (L.typeI b) (Or.inr hiso)) ⟨⟨L.typeI b, Or.inr hiso⟩, rfl⟩
        (by simp [hidx (L.typeI b) (Or.inr hiso), hbv])
    · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (sub_lt_self (L.typeI b) (NNReal.coe_pos.mpr hδ))
      have hexz : ∃ z ∈ R, (q : ℝ) < z ∧ z < L.typeI b := by
        by_contra hnot; push Not at hnot
        exact hiso ⟨⟨b, rfl⟩, q, hq_hi, fun z hz hzy ↦
          le_of_not_gt fun hqz ↦ not_lt_of_ge (hnot z hz hqz) hzy⟩
      obtain ⟨z, hzR, hqz, hzb⟩ := hexz; set r : ℝ := min (z - q) (L.typeI b - z)
      obtain ⟨w, hwS₀, hwdist⟩ := Metric.mem_closure_iff.mp
        (hS₀dense.closure_eq ▸ mem_univ (⟨z, hzR⟩ : R)) r
        (lt_min (sub_pos.mpr hqz) (sub_pos.mpr hzb))
      have hlr := abs_lt.mp (by simpa [Subtype.dist_eq, Real.dist_eq] using hwdist : |z - w| < r)
      have hw_hi : (w : ℝ) < L.typeI b := by linarith [hlr.1, min_le_right (z - q) (L.typeI b - z)]
      have hw_lo : (q : ℝ) < (w : ℝ) := by linarith [hlr.2, min_le_left (z - q) (L.typeI b - z)]
      let b' : ℬ := idx (w : ℝ) (Or.inl ⟨w, hwS₀, rfl⟩)
      have hb'eq : L.typeI b' = (w : ℝ) := hidx (w : ℝ) (Or.inl ⟨w, hwS₀, rfl⟩)
      calc ENNReal.ofReal (L.typeI b) ≤ ENNReal.ofReal (L.typeI b' + (δ : ℝ)) :=
            ENNReal.ofReal_le_ofReal (by rw [hb'eq]; linarith)
        _ = ENNReal.ofReal (L.typeI b') + (δ : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add (L.typeI_nonneg b') (NNReal.coe_nonneg δ),
              ENNReal.ofReal_coe_nnreal]
        _ ≤ (⨆ b'' ∈ D, if L.typeI b'' ≤ v then ENNReal.ofReal (L.typeI b'') else 0) + δ := by
            gcongr; exact le_iSup₂_of_le b' ⟨⟨w, Or.inl ⟨w, hwS₀, rfl⟩⟩, rfl⟩
              (by simp [hb'eq, hw_hi.le.trans hbv])
  · exact zero_le

end LRInfrastructure

section TestEValueAndRandomized

variable {𝒳 ℬ : Type*} [MeasurableSpace 𝒳] [Preorder ℬ] {P Q : Measure 𝒳} {L : LossFamily ℬ}

private lemma isLRMono_of_ae_monotone {R : 𝒳 → 𝒳 → Prop} {f g : 𝒳 → ℝ}
    {m : ℝ → ℝ} (hm : Monotone m) (hae : f =ᵐ[P] fun x ↦ m (g x))
    (hg : ∃ S : Set 𝒳, MeasurableSet S ∧ P Sᶜ = 0 ∧ ∀ x₁ ∈ S, ∀ x₂ ∈ S, R x₁ x₂ → g x₁ ≤ g x₂) :
    ∃ S : Set 𝒳, MeasurableSet S ∧ P Sᶜ = 0 ∧ ∀ x₁ ∈ S, ∀ x₂ ∈ S, R x₁ x₂ → f x₁ ≤ f x₂ := by
  obtain ⟨S, hSm, hS0, hmono⟩ := hg; let N := toMeasurable P {x | f x ≠ m (g x)}
  refine ⟨S \ N, hSm.diff (measurableSet_toMeasurable P _), by
      rw [Set.sdiff_eq, compl_inter, compl_compl]
      exact measure_union_null hS0 (by rw [measure_toMeasurable]; exact ae_iff.mp hae),
    fun x₁ hx₁ x₂ hx₂ hR ↦ by
      rw [by_contra fun h ↦ hx₁.2 (subset_toMeasurable P _ h),
        by_contra fun h ↦ hx₂.2 (subset_toMeasurable P _ h)]
      exact hm (hmono x₁ hx₁.1 x₂ hx₂.1 hR)⟩

private lemma monotone_threshold (c : ℝ) : Monotone (fun y : ℝ ↦ if c ≤ y then (1 : ℝ) else 0) :=
  fun _ _ h ↦ by dsimp only; split_ifs with c1 c2 <;>
    first | exact le_rfl | exact zero_le_one | exact absurd (c1.trans h) c2

/-- Canonical randomized tests inherit `IsStrictlyIncreasingInLR` from their e-variable. -/
theorem isStrictlyIncreasingInLR_eval_of_eValue {δ : 𝒳 → ℬ → ℝ} (hcan : IsCanonicalRandomized P L δ)
    (hE : IsStrictlyIncreasingInLR P Q (eValueOfTest L δ)) (b : ℬ) :
    IsStrictlyIncreasingInLR P Q (fun x ↦ δ x b) := by
  rw [isStrictlyIncreasingInLR_def] at hE ⊢
  exact isLRMono_of_ae_monotone (m := fun y ↦ min 1 (y / L.typeI b))
    (fun _ _ h ↦ min_le_min le_rfl (div_le_div_of_nonneg_right h (L.typeI_nonneg b)))
    ((isCanonicalRandomized_iff.mp hcan) b) hE

/-- Canonical randomized tests inherit `IsIncreasingInLR` from their e-variable. -/
theorem isIncreasingInLR_eval_of_eValue {δ : 𝒳 → ℬ → ℝ} (hcan : IsCanonicalRandomized P L δ)
    (hE : IsIncreasingInLR P Q (eValueOfTest L δ)) (b : ℬ) :
    IsIncreasingInLR P Q (fun x ↦ δ x b) := by
  rw [isIncreasingInLR_def] at hE ⊢
  exact isLRMono_of_ae_monotone (m := fun y ↦ min 1 (y / L.typeI b))
    (fun _ _ h ↦ min_le_min le_rfl (div_le_div_of_nonneg_right h (L.typeI_nonneg b)))
    ((isCanonicalRandomized_iff.mp hcan) b) hE

/-- Canonical binary tests inherit `IsStrictlyIncreasingInLR` from their e-variable. -/
theorem isStrictlyIncreasingInLR_eval_of_eValue_binary {φ : 𝒳 → ℬ → ℝ}
    (hcan : IsCanonicalBinary P L φ) (hE : IsStrictlyIncreasingInLR P Q (eValueOfTest L φ))
    (b : ℬ) : IsStrictlyIncreasingInLR P Q (fun x ↦ φ x b) := by
  rw [isStrictlyIncreasingInLR_def] at hE ⊢
  exact isLRMono_of_ae_monotone (monotone_threshold (L.typeI b))
    ((isCanonicalBinary_iff.mp hcan) b) hE

/-- Canonical binary tests inherit `IsIncreasingInLR` from their e-variable. -/
theorem isIncreasingInLR_eval_of_eValue_binary {φ : 𝒳 → ℬ → ℝ} (hcan : IsCanonicalBinary P L φ)
    (hE : IsIncreasingInLR P Q (eValueOfTest L φ)) (b : ℬ) :
    IsIncreasingInLR P Q (fun x ↦ φ x b) := by
  rw [isIncreasingInLR_def] at hE ⊢
  exact isLRMono_of_ae_monotone (monotone_threshold (L.typeI b))
    ((isCanonicalBinary_iff.mp hcan) b) hE

private lemma exists_countable_supTypeILoss (L : LossFamily ℬ) :
    ∃ D : Set ℬ, D.Countable ∧ (⨆ b ∈ D, ENNReal.ofReal (L.typeI b)) = supTypeILoss L := by
  obtain ⟨D, hDc, happrox⟩ := exists_countable_lossSpan_left_approx L
  refine ⟨D, hDc, le_antisymm (iSup₂_le fun b _ ↦ le_supTypeILoss L b) ?_⟩
  rw [supTypeILoss_def]
  exact iSup_le fun b ↦ (show ENNReal.ofReal (L.typeI b) ≤ _ by
    rw [← happrox (L.typeI b)]; exact le_iSup_of_le b (by simp)).trans (iSup₂_le fun b' hb' ↦ by
      split_ifs; · exact le_iSup₂ (f := fun b'' (_ : b'' ∈ D) ↦ ENNReal.ofReal (L.typeI b'')) b' hb'
      · exact zero_le)

private lemma eValueENNReal_eq_biSup_of_canonical_randomized {δ : 𝒳 → ℬ → ℝ}
    (hsafe : IsSimpleTypeIRiskSafe P L δ) (hcan : IsCanonicalRandomized P L δ) {D : Set ℬ}
    (hDc : D.Countable) (hDsup : (⨆ b ∈ D, ENNReal.ofReal (L.typeI b)) = supTypeILoss L) :
    ∀ᵐ x ∂P, eValueENNReal L δ x = ⨆ b ∈ D, ENNReal.ofReal (L.typeI b * δ x b) := by
  filter_upwards [hsafe.ae_eValueENNReal_ne_top,
    (ae_ball_iff hDc).mpr fun b _ ↦ (isCanonicalRandomized_iff.mp hcan) b] with x hfin hcanx
  refine le_antisymm (le_of_forall_lt fun c hc ↦ ?_)
    (iSup₂_le fun b _ ↦ ofReal_mul_le_eValueENNReal L δ x b)
  obtain ⟨b, hb⟩ := lt_iSup_iff.mp (hDsup.symm ▸ lt_of_lt_of_le hc
    (eValueENNReal_le_supTypeILoss (isSimpleTypeIRiskSafe_iff.mp hsafe).1 x))
  obtain ⟨hbD, hcb⟩ := lt_iSup_iff.mp hb
  refine lt_iSup_iff.mpr ⟨b, lt_iSup_iff.mpr ⟨hbD, ?_⟩⟩
  rw [hcanx b hbD, mul_min_of_nonneg _ _ (L.typeI_nonneg b), mul_one,
    mul_div_cancel₀ _ (L.typeI_ne_zero b),
    Monotone.map_min (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h),
    eValueOfTest_def, ENNReal.ofReal_toReal hfin]; exact lt_min hcb hc

private lemma eValueOfTest_mem_lossSpanLeftClosure_of_binary {φ : 𝒳 → ℬ → ℝ}
    (hbin : IsBinaryTestFamily φ) {x : 𝒳} (hfin : eValueENNReal L φ x ≠ ∞) :
    eValueOfTest L φ x ∈ lossSpanLeftClosure L := by
  rw [mem_lossSpanLeftClosure_iff]
  refine ⟨eValueOfTest_nonneg L φ x, (eq_or_ne (eValueOfTest L φ x) 0).imp_right fun h0 ε hε ↦ ?_⟩
  have hpos : 0 < eValueOfTest L φ x := lt_of_le_of_ne (eValueOfTest_nonneg L φ x) h0.symm
  set ε' := min ε (eValueOfTest L φ x / 2); have hε'pos : 0 < ε' := lt_min hε (half_pos hpos)
  have hlt : ENNReal.ofReal (eValueOfTest L φ x - ε') < eValueENNReal L φ x := by
    rw [← ENNReal.ofReal_toReal hfin, ← eValueOfTest_def]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
  rw [eValueENNReal_def, lt_iSup_iff] at hlt; obtain ⟨b, hb⟩ := hlt
  have hmul_pos : 0 < L.typeI b * φ x b := by_contra fun hnp ↦
    not_lt_of_ge zero_le (by rwa [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hnp)] at hb)
  have hφ1 : φ x b = 1 := (hbin.zero_or_one x b).resolve_left fun h ↦ by simp [h] at hmul_pos
  exact ⟨b, lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) _) (by
      simpa [hφ1] using (ENNReal.ofReal_lt_ofReal_iff (by simpa [hφ1] using L.typeI_pos b)).mp hb),
    by simpa [hφ1] using mul_le_eValueOfTest hfin b⟩

private lemma eValueENNReal_eq_biSup_of_canonical_binary {φ : 𝒳 → ℬ → ℝ}
    (hbin : IsBinaryTestFamily φ) (hsafe : IsSimpleTypeIRiskSafe P L φ)
    (hcan : IsCanonicalBinary P L φ) {D : Set ℬ} (hDc : D.Countable)
    (happrox : ∀ v : ℝ, (⨆ b : ℬ, if L.typeI b ≤ v then ENNReal.ofReal (L.typeI b) else 0) =
      ⨆ b ∈ D, if L.typeI b ≤ v then ENNReal.ofReal (L.typeI b) else 0) :
    ∀ᵐ x ∂P, eValueENNReal L φ x = ⨆ b ∈ D, ENNReal.ofReal (L.typeI b * φ x b) := by
  filter_upwards [hsafe.ae_eValueENNReal_ne_top,
    (ae_ball_iff hDc).mpr fun b _ ↦ (isCanonicalBinary_iff.mp hcan) b] with x hfin hcanx
  have hbin_eq := (eValueENNReal_binaryTestOfE_eq_iff (E := eValueOfTest L φ) (x := x)
    (eValueOfTest_nonneg L φ x)).mpr (eValueOfTest_mem_lossSpanLeftClosure_of_binary hbin hfin)
  rw [show eValueENNReal L φ x = ENNReal.ofReal (eValueOfTest L φ x) by
      rw [eValueOfTest_def, ENNReal.ofReal_toReal hfin],
    ← hbin_eq, eValueENNReal_binaryTestOfE, happrox (eValueOfTest L φ x)]
  exact iSup_congr fun b ↦ iSup_congr fun hbD ↦ by rw [hcanx b hbD]; split_ifs <;> simp

private lemma isLRMono_eValue_of_biSup {R : 𝒳 → 𝒳 → Prop} {δ : 𝒳 → ℬ → ℝ} {D : Set ℬ}
    (hDc : D.Countable) (hfin : ∀ᵐ x ∂P, eValueENNReal L δ x ≠ ∞)
    (hbi : ∀ᵐ x ∂P, eValueENNReal L δ x = ⨆ b ∈ D, ENNReal.ofReal (L.typeI b * δ x b))
    (hall : ∀ b : ℬ, ∃ S : Set 𝒳, MeasurableSet S ∧ P Sᶜ = 0 ∧
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, R x₁ x₂ → δ x₁ b ≤ δ x₂ b) :
    ∃ S : Set 𝒳, MeasurableSet S ∧ P Sᶜ = 0 ∧
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, R x₁ x₂ → eValueOfTest L δ x₁ ≤ eValueOfTest L δ x₂ := by
  classical
  choose S hSm hS0 hSmono using hall
  let N₀ := toMeasurable P {x | ¬ (eValueENNReal L δ x ≠ ∞ ∧
    eValueENNReal L δ x = ⨆ b ∈ D, ENNReal.ofReal (L.typeI b * δ x b))}
  have hok : ∀ {x}, x ∉ N₀ → eValueENNReal L δ x ≠ ∞ ∧
      eValueENNReal L δ x = ⨆ b ∈ D, ENNReal.ofReal (L.typeI b * δ x b) :=
    fun hx ↦ by_contra fun h ↦ hx (subset_toMeasurable P _ h)
  refine ⟨(⋂ b ∈ D, S b) \ N₀,
    (MeasurableSet.biInter hDc fun b _ ↦ hSm b).diff (measurableSet_toMeasurable P _), by
      rw [Set.sdiff_eq, compl_inter, compl_compl, compl_iInter₂]
      exact measure_union_null ((measure_biUnion_null_iff hDc).mpr fun b _ ↦ hS0 b)
        (by rw [measure_toMeasurable]; exact ae_iff.mp (hfin.and hbi)),
    fun x₁ hx₁ x₂ hx₂ hR ↦ by
      rw [eValueOfTest_def, eValueOfTest_def]
      exact ENNReal.toReal_mono (hok hx₂.2).1 <|
        (hok hx₁.2).2.symm ▸ (hok hx₂.2).2.symm ▸ iSup₂_mono fun b hbD ↦
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (hSmono b x₁ (mem_iInter₂.mp hx₁.1 b hbD) x₂ (mem_iInter₂.mp hx₂.1 b hbD) hR)
            (L.typeI_nonneg b))⟩

/-- Converse of `isStrictlyIncreasingInLR_eval_of_eValue`. -/
theorem isStrictlyIncreasingInLR_eValue_of_forall_eval {δ : 𝒳 → ℬ → ℝ}
    (hsafe : IsSimpleTypeIRiskSafe P L δ) (hcan : IsCanonicalRandomized P L δ)
    (hall : ∀ b : ℬ, IsStrictlyIncreasingInLR P Q (fun x ↦ δ x b)) :
    IsStrictlyIncreasingInLR P Q (eValueOfTest L δ) := by
  obtain ⟨D, hDc, hDsup⟩ := exists_countable_supTypeILoss L
  simp_rw [isStrictlyIncreasingInLR_def] at hall ⊢
  exact isLRMono_eValue_of_biSup hDc hsafe.ae_eValueENNReal_ne_top
    (eValueENNReal_eq_biSup_of_canonical_randomized hsafe hcan hDc hDsup) hall

/-- Converse of `isIncreasingInLR_eval_of_eValue`. -/
theorem isIncreasingInLR_eValue_of_forall_eval {δ : 𝒳 → ℬ → ℝ}
    (hsafe : IsSimpleTypeIRiskSafe P L δ) (hcan : IsCanonicalRandomized P L δ)
    (hall : ∀ b : ℬ, IsIncreasingInLR P Q (fun x ↦ δ x b)) :
    IsIncreasingInLR P Q (eValueOfTest L δ) := by
  obtain ⟨D, hDc, hDsup⟩ := exists_countable_supTypeILoss L
  simp_rw [isIncreasingInLR_def] at hall ⊢
  exact isLRMono_eValue_of_biSup hDc hsafe.ae_eValueENNReal_ne_top
    (eValueENNReal_eq_biSup_of_canonical_randomized hsafe hcan hDc hDsup) hall

/-- Converse of `isIncreasingInLR_eval_of_eValue_binary`. -/
theorem isIncreasingInLR_eValue_of_forall_eval_binary {φ : 𝒳 → ℬ → ℝ} (hbin : IsBinaryTestFamily φ)
    (hsafe : IsSimpleTypeIRiskSafe P L φ) (hcan : IsCanonicalBinary P L φ)
    (hall : ∀ b : ℬ, IsIncreasingInLR P Q (fun x ↦ φ x b)) :
    IsIncreasingInLR P Q (eValueOfTest L φ) := by
  obtain ⟨D, hDc, happrox⟩ := exists_countable_lossSpan_left_approx L
  simp_rw [isIncreasingInLR_def] at hall ⊢
  exact isLRMono_eValue_of_biSup hDc hsafe.ae_eValueENNReal_ne_top
    (eValueENNReal_eq_biSup_of_canonical_binary hbin hsafe hcan hDc happrox) hall

private lemma exists_measurable_eValue {δ : 𝒳 → ℬ → ℝ} (hsafe : IsSimpleTypeIRiskSafe P L δ) :
    ∃ E : 𝒳 → ℝ, Measurable E ∧ (∀ x, 0 ≤ E x) ∧ E =ᵐ[P] eValueOfTest L δ :=
  let hs := isSimpleTypeIRiskSafe_iff.mp hsafe
  ⟨fun x ↦ (hs.2.1.mk (eValueENNReal L δ) x).toReal, hs.2.1.measurable_mk.ennreal_toReal,
    fun _ ↦ ENNReal.toReal_nonneg,
    hs.2.1.ae_eq_mk.mono fun _ hx ↦ by simp only [← hx, eValueOfTest_def]⟩

private lemma isEVariable_of_ae_eValue {δ : 𝒳 → ℬ → ℝ} (hsafe : IsSimpleTypeIRiskSafe P L δ)
    {E : 𝒳 → ℝ} (hEnn : ∀ x, 0 ≤ E x) (hEae : E =ᵐ[P] eValueOfTest L δ) : IsEVariable E P :=
  isEVariable_iff.mpr ⟨hsafe.isEVariable.integrable.congr hEae.symm, Eventually.of_forall hEnn,
    by rw [integral_congr_ae hEae]; exact hsafe.isEVariable.integral_le_one⟩

private lemma exists_typeI_gt_of_pos_eValue {δ : 𝒳 → ℬ → ℝ} (hsafe : IsSimpleTypeIRiskSafe P L δ)
    {E : 𝒳 → ℝ} (hEae : E =ᵐ[P] eValueOfTest L δ) {A : Set 𝒳} (hApos : 0 < P A) {c : ℝ}
    (hc : 0 ≤ c) (hAgt : ∀ x ∈ A, c < E x) : ∃ bStar : ℬ, c < L.typeI bStar := by
  let S : Set 𝒳 := {x | E x = eValueOfTest L δ x ∧ eValueENNReal L δ x ≠ ∞}
  have hnot0 : P (A ∩ S) ≠ 0 := fun h0 ↦ hApos.ne' (measure_mono_null (t := (A ∩ S) ∪ Sᶜ)
    (fun x hx ↦ if hok : x ∈ S then Or.inl ⟨hx, hok⟩ else Or.inr hok)
    (measure_union_null h0 (ae_iff.mp (hEae.and hsafe.ae_eValueENNReal_ne_top))))
  obtain ⟨x₀, hx₀A, hx₀eq, hx₀fin⟩ := nonempty_of_measure_pos (pos_iff_ne_zero.mpr hnot0)
  have hlt : ENNReal.ofReal c < supTypeILoss L :=
    ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hc (hAgt x₀ hx₀A))).mpr (hAgt x₀ hx₀A)).trans_le
      (by rw [hx₀eq, eValueOfTest_def, ENNReal.ofReal_toReal hx₀fin]
          exact eValueENNReal_le_supTypeILoss (isSimpleTypeIRiskSafe_iff.mp hsafe).1 x₀)
  rw [supTypeILoss_def, lt_iSup_iff] at hlt; obtain ⟨bStar, hbStar⟩ := hlt
  exact ⟨bStar, (ENNReal.ofReal_lt_ofReal_iff (L.typeI_pos bStar)).mp hbStar⟩

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private lemma not_isGammaAdmissible_const_of_lr_perturb (hPQ : P ≪ Q) (hQP : Q ≪ P)
    {δ : 𝒳 → ℬ → ℝ} (hδ : IsGammaAdmissible {P} {Q} L (constAdversaries 𝒳 ℬ) δ)
    {E : 𝒳 → ℝ} (hEm : Measurable E) (hEnn : ∀ x, 0 ≤ E x) (hEae : E =ᵐ[P] eValueOfTest L δ)
    {A₁ A₂ : Set 𝒳} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hdisj : Disjoint A₁ A₂)
    (hP₁pos : 0 < P A₁) (hP₂pos : 0 < P A₂) {c₁ c₂ : ℝ} (hc : c₁ < c₂)
    (hΛ₁ : ∀ x ∈ A₁, likelihoodRatio P Q x ≤ c₁) (hΛ₂ : ∀ x ∈ A₂, c₂ ≤ likelihoodRatio P Q x)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hbal : ε₁ * P.real A₁ = ε₂ * P.real A₂)
    (hE₁ : ∀ x ∈ A₁, ε₁ ≤ E x)
    (hsplit : ∀ b : ℬ, (∀ x ∈ A₁, L.typeI b ≤ E x - ε₁) ∨ (∀ x ∈ A₂, E x + ε₂ ≤ L.typeI b))
    (hbStar : ∃ bStar : ℬ, ∀ x ∈ A₂, E x + ε₂ ≤ L.typeI bStar) : False := by
  have hsafe : IsSimpleTypeIRiskSafe P L δ := by
    rw [isSimpleTypeIRiskSafe_def]; exact (isGammaAdmissible_iff.mp hδ).1
  have hδtf := (isSimpleTypeIRiskSafe_iff.mp hsafe).1
  have hE_evar := isEVariable_of_ae_eValue hsafe hEnn hEae
  let Enew : 𝒳 → ℝ := fun x ↦ E x - A₁.indicator (fun _ ↦ ε₁) x + A₂.indicator (fun _ ↦ ε₂) x
  have hEnew_m : Measurable Enew :=
    (hEm.sub (measurable_const.indicator hA₁)).add (measurable_const.indicator hA₂)
  have hEnew_nn : ∀ x, 0 ≤ Enew x := fun x ↦ by
    dsimp only [Enew]; by_cases hx₁ : x ∈ A₁
    · simp [hx₁, Set.disjoint_left.mp hdisj hx₁]; linarith [hE₁ x hx₁]
    · by_cases hx₂ : x ∈ A₂ <;> simp [hx₁, hx₂] <;> linarith [hEnn x]
  have hEnew_evar : IsEVariable Enew P := by
    have hi₁ := (integrable_const ε₁).indicator hA₁ (μ := P)
    have hi₂ := (integrable_const ε₂).indicator hA₂ (μ := P)
    refine isEVariable_iff.mpr ⟨(hE_evar.integrable.sub hi₁).add hi₂,
      Eventually.of_forall hEnew_nn, ?_⟩
    rw [show ∫ x, Enew x ∂P = ∫ x, E x ∂P by
      dsimp only [Enew]
      rw [integral_add (f := fun x ↦ E x - A₁.indicator (fun _ ↦ ε₁) x)
          (hE_evar.integrable.sub hi₁) hi₂, integral_sub hE_evar.integrable hi₁,
        integral_indicator_const ε₁ hA₁, integral_indicator_const ε₂ hA₂, smul_eq_mul, smul_eq_mul]
      linarith]; exact hE_evar.integral_le_one
  let φ := randomizedTestOfE L Enew; let δ₀ := randomizedTestOfE L E
  have hφsafe := isSimpleTypeIRiskSafe_randomizedTestOfE L hEnew_m hEnew_nn hEnew_evar
  have hφtf := (isSimpleTypeIRiskSafe_iff.mp hφsafe).1
  have hδ₀tf := isTestFamily_randomizedTestOfE L hEm
  have hcan := isCanonicalRandomized_of_isGammaAdmissible hPQ hQP Subset.rfl hδ
  have hpow_eq : ∀ b : ℬ, testPower (fun x ↦ δ x b) Q = testPower (fun x ↦ δ₀ x b) Q := fun b ↦ by
    rw [testPower_def, testPower_def]; refine integral_congr_ae (hQP ?_)
    filter_upwards [(isCanonicalRandomized_iff.mp hcan) b, hEae] with x hxb hEx
    rw [hxb, ← hEx]; exact (randomizedTestOfE_of_nonneg L (hEnn x) b).symm
  have hQgap : 0 < ε₂ * Q.real A₂ - ε₁ * Q.real A₁ := by
    have hdiv := measureReal_div_lt_of_lr_separated hQP hA₁ hA₂ hc hΛ₁ hΛ₂
      hP₁pos (measure_ne_top P A₁) hP₂pos (measure_ne_top P A₂)
    have hP₂r : 0 < P.real A₂ := ENNReal.toReal_pos hP₂pos.ne' (measure_ne_top P A₂)
    have hQ₂r : 0 < Q.real A₂ :=
      ENNReal.toReal_pos (fun h0 ↦ hP₂pos.ne' (hPQ h0)) (measure_ne_top Q A₂)
    rw [show P.real A₁ / P.real A₂ = ε₂ / ε₁ by rw [div_eq_div_iff hP₂r.ne' hε₁.ne']; linarith,
      div_lt_div_iff₀ hQ₂r hε₁] at hdiv; linarith
  have hpow_gt : ∀ b : ℬ, (∀ x ∈ A₂, E x + ε₂ ≤ L.typeI b) →
      testPower (fun x ↦ δ x b) Q < testPower (fun x ↦ φ x b) Q := fun b hb₂ ↦ by
    rw [hpow_eq b, testPower_def, testPower_def]
    let g : 𝒳 → ℝ := fun x ↦
      A₂.indicator (fun _ ↦ ε₂ / L.typeI b) x - A₁.indicator (fun _ ↦ ε₁ / L.typeI b) x
    have hg_int : Integrable g Q :=
      ((integrable_const _).indicator hA₂).sub ((integrable_const _).indicator hA₁)
    have hg_le : ∀ x, g x ≤ φ x b - δ₀ x b := fun x ↦ by
      dsimp only [g, φ, δ₀]
      rw [randomizedTestOfE_of_nonneg L (hEnew_nn x) b, randomizedTestOfE_of_nonneg L (hEnn x) b]
      by_cases hx₁ : x ∈ A₁
      · have hx₂ := Set.disjoint_left.mp hdisj hx₁
        simp only [indicator_of_notMem hx₂, indicator_of_mem hx₁, zero_sub,
          show Enew x = E x - ε₁ by simp [Enew, hx₁, hx₂]]
        linarith [le_min (show min 1 (E x / L.typeI b) - ε₁ / L.typeI b ≤ 1 by
            linarith [min_le_left (1 : ℝ) (E x / L.typeI b), div_nonneg hε₁.le (L.typeI_nonneg b)])
          (show min 1 (E x / L.typeI b) - ε₁ / L.typeI b ≤ (E x - ε₁) / L.typeI b by
            rw [sub_div]; linarith [min_le_right (1 : ℝ) (E x / L.typeI b)])]
      · by_cases hx₂ : x ∈ A₂
        · simp only [indicator_of_mem hx₂, indicator_of_notMem hx₁, sub_zero,
            show Enew x = E x + ε₂ by simp [Enew, hx₁, hx₂]]
          rw [min_eq_right ((div_le_one (L.typeI_pos b)).mpr (hb₂ x hx₂)),
            min_eq_right ((div_le_one (L.typeI_pos b)).mpr (by linarith [hb₂ x hx₂])), add_div]
          linarith
        · simp [Enew, hx₁, hx₂]
    have hg_pos : 0 < ∫ x, g x ∂Q := by
      dsimp only [g]
      rw [integral_sub ((integrable_const _).indicator hA₂) ((integrable_const _).indicator hA₁),
        integral_indicator_const _ hA₂, integral_indicator_const _ hA₁, smul_eq_mul, smul_eq_mul,
        show Q.real A₂ * (ε₂ / L.typeI b) - Q.real A₁ * (ε₁ / L.typeI b) =
          (ε₂ * Q.real A₂ - ε₁ * Q.real A₁) / L.typeI b by ring]
      exact div_pos hQgap (L.typeI_pos b)
    have hφi := ((isTestFamily_iff.mp hφtf) b).integrable Q
    have hδ₀i := ((isTestFamily_iff.mp hδ₀tf) b).integrable Q
    have hle := integral_mono (g := fun x ↦ φ x b - δ₀ x b) hg_int (hφi.sub hδ₀i) hg_le
    rw [integral_sub hφi hδ₀i] at hle; linarith
  have hweak : IsWeaklyPreferable {P} {Q} L (constAdversaries 𝒳 ℬ) φ δ :=
    isWeaklyPreferable_iff.mpr ⟨by rwa [isSimpleTypeIRiskSafe_def] at hφsafe, fun Q' hQ' B hB ↦ by
      rcases mem_singleton_iff.mp hQ' with rfl; obtain ⟨b, rfl⟩ := mem_constAdversaries_iff.mp hB
      refine (typeIIRisk_const_le_iff Q' L hφtf hδtf b).mpr <| (hsplit b).elim (fun hb₁ ↦ ?_)
        fun hb₂ ↦ (hpow_gt b hb₂).le
      rw [hpow_eq b, testPower_def, testPower_def]
      refine integral_mono (((isTestFamily_iff.mp hδ₀tf) b).integrable Q')
        (((isTestFamily_iff.mp hφtf) b).integrable Q') fun x ↦ ?_
      dsimp only [φ, δ₀]
      rw [randomizedTestOfE_of_nonneg L (hEnn x) b, randomizedTestOfE_of_nonneg L (hEnew_nn x) b]
      by_cases hx₁ : x ∈ A₁
      · rw [show Enew x = E x - ε₁ by simp [Enew, hx₁, Set.disjoint_left.mp hdisj hx₁],
          min_eq_left ((one_le_div (L.typeI_pos b)).mpr (hb₁ x hx₁))]; exact min_le_left _ _
      · by_cases hx₂ : x ∈ A₂
        · rw [show Enew x = E x + ε₂ by simp [Enew, hx₁, hx₂]]
          exact min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) (L.typeI_nonneg b))
        · simp [Enew, hx₁, hx₂]⟩
  obtain ⟨bStar, hbStar⟩ := hbStar
  exact (isGammaAdmissible_iff.mp hδ).2 ⟨φ, isStrictlyPreferable_iff.mpr ⟨hweak, Q,
    mem_singleton Q, fun _ ↦ bStar, const_mem_constAdversaries bStar,
    (typeIIRisk_const_lt_iff Q L hφtf hδtf bStar).mpr (hpow_gt bStar hbStar)⟩⟩

/-- Strict-inequality LR-monotonicity for randomized `C`-admissible test families. -/
theorem isStrictlyIncreasingInLR_eValue_of_isGammaAdmissible_const (hPQ : P ≪ Q) (hQP : Q ≪ P)
    {δ : 𝒳 → ℬ → ℝ} (hδ : IsGammaAdmissible {P} {Q} L (constAdversaries 𝒳 ℬ) δ) :
    IsStrictlyIncreasingInLR P Q (eValueOfTest L δ) ∧
      ∀ b : ℬ, IsStrictlyIncreasingInLR P Q (fun x ↦ δ x b) := by
  have hsafe : IsSimpleTypeIRiskSafe P L δ := by
    rw [isSimpleTypeIRiskSafe_def]; exact (isGammaAdmissible_iff.mp hδ).1
  obtain ⟨E, hEm, hEnn, hEae⟩ := exists_measurable_eValue hsafe
  have hE : IsStrictlyIncreasingInLR P Q (eValueOfTest L δ) := by
    refine isStrictlyIncreasingInLR_of_no_inversion (hEm.aemeasurable.congr hEae)
      fun q₁ q₂ r₁ r₂ hq hr ↦ by_contra fun hnot ↦ ?_
    push Not at hnot; let Λ := likelihoodRatio P Q; have hΛm := measurable_likelihoodRatio P Q
    let A₁ : Set 𝒳 := {x | Λ x ≤ q₁ ∧ (r₂ : ℝ) ≤ E x}
    let A₂ : Set 𝒳 := {x | (q₂ : ℝ) ≤ Λ x ∧ E x ≤ r₁}
    have hpos_of : ∀ (p : 𝒳 → ℝ → Prop), P {x | p x (eValueOfTest L δ x)} ≠ 0 →
        0 < P {x | p x (E x)} := fun p hne ↦ pos_iff_ne_zero.mpr fun h0 ↦ hne <|
      measure_mono_null (t := {x | p x (E x)} ∪ {x | E x ≠ eValueOfTest L δ x})
        (fun x hx ↦ if he : E x = eValueOfTest L δ x then Or.inl (by change p x (E x); rwa [he])
          else Or.inr he) (measure_union_null h0 (ae_iff.mp hEae))
    have hP₁pos : 0 < P A₁ := hpos_of (fun x v ↦ Λ x ≤ q₁ ∧ (r₂ : ℝ) ≤ v) hnot.1
    have hP₂pos : 0 < P A₂ := hpos_of (fun x v ↦ (q₂ : ℝ) ≤ Λ x ∧ v ≤ r₁) hnot.2
    obtain ⟨x₂, hx₂⟩ := nonempty_of_measure_pos hP₂pos
    have hr₁_nn := (hEnn x₂).trans hx₂.2; have hr_real : (r₁ : ℝ) < r₂ := Rat.cast_lt.mpr hr
    set m : ℝ := ((r₁ : ℝ) + (r₂ : ℝ)) / 2
    have hm_lo : (r₁ : ℝ) < m := by dsimp only [m]; linarith
    have hm_hi : m < (r₂ : ℝ) := by dsimp only [m]; linarith
    have hP₁r : 0 < P.real A₁ := ENNReal.toReal_pos hP₁pos.ne' (measure_ne_top P A₁)
    have hP₂r : 0 < P.real A₂ := ENNReal.toReal_pos hP₂pos.ne' (measure_ne_top P A₂)
    set w : ℝ := min ((r₂ - m) / P.real A₂) ((m - r₁) / P.real A₁)
    have hw_pos : 0 < w := lt_min (div_pos (by linarith) hP₂r) (div_pos (by linarith) hP₁r)
    have hε₁_le : w * P.real A₂ ≤ r₂ - m :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hP₂r.le).trans_eq (div_mul_cancel₀ _ hP₂r.ne')
    have hε₂_le : w * P.real A₁ ≤ m - r₁ :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hP₁r.le).trans_eq (div_mul_cancel₀ _ hP₁r.ne')
    obtain ⟨bStar, hmb⟩ := exists_typeI_gt_of_pos_eValue hsafe hEae hP₁pos (by linarith)
      fun _ hx ↦ lt_of_lt_of_le hm_hi hx.2
    exact not_isGammaAdmissible_const_of_lr_perturb hPQ hQP hδ hEm hEnn hEae (A₁ := A₁) (A₂ := A₂)
      ((measurableSet_le hΛm measurable_const).inter (measurableSet_le measurable_const hEm))
      ((measurableSet_le measurable_const hΛm).inter (measurableSet_le hEm measurable_const))
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (h2.1.trans h1.1) (Rat.cast_lt.mpr hq))
      hP₁pos hP₂pos (Rat.cast_lt.mpr hq) (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1)
      (mul_pos hw_pos hP₂r) (mul_pos hw_pos hP₁r) (by ring) (fun _ hx ↦ by linarith [hx.2])
      (fun b ↦ if hbm : L.typeI b ≤ m then Or.inl fun _ hx ↦ by linarith [hx.2]
        else Or.inr fun _ hx ↦ by linarith [hx.2]) ⟨bStar, fun _ hx ↦ by linarith [hx.2]⟩
  exact ⟨hE, isStrictlyIncreasingInLR_eval_of_eValue
    (isCanonicalRandomized_of_isGammaAdmissible hPQ hQP Subset.rfl hδ) hE⟩

/-- LR-monotonicity for randomized `C`-admissible test families under atomless likelihood ratio. -/
theorem isIncreasingInLR_eValue_of_isGammaAdmissible_const (hPQ : P ≪ Q) (hQP : Q ≪ P)
    [NullSingletonClass (P.map (likelihoodRatio P Q))] {δ : 𝒳 → ℬ → ℝ}
    (hδ : IsGammaAdmissible {P} {Q} L (constAdversaries 𝒳 ℬ) δ) :
    IsIncreasingInLR P Q (eValueOfTest L δ) ∧ ∀ b : ℬ, IsIncreasingInLR P Q (fun x ↦ δ x b) :=
  let hE := isIncreasingInLR_of_isStrictlyIncreasingInLR
    (isStrictlyIncreasingInLR_eValue_of_isGammaAdmissible_const hPQ hQP hδ).1
  ⟨hE, isIncreasingInLR_eval_of_eValue
    (isCanonicalRandomized_of_isGammaAdmissible hPQ hQP Subset.rfl hδ) hE⟩

/-- Closure-compatibility of randomized `C`-admissible e-variables under atomless LR. -/
theorem isClosureCompatible_eValue_of_isGammaAdmissible_const (hPQ : P ≪ Q) (hQP : Q ≪ P)
    [NullSingletonClass (P.map (likelihoodRatio P Q))] {δ : 𝒳 → ℬ → ℝ}
    (hδ : IsGammaAdmissible {P} {Q} L (constAdversaries 𝒳 ℬ) δ) :
    IsClosureCompatible P L (eValueOfTest L δ) := by
  have hsafe : IsSimpleTypeIRiskSafe P L δ := by
    rw [isSimpleTypeIRiskSafe_def]; exact (isGammaAdmissible_iff.mp hδ).1
  obtain ⟨E, hEm, hEnn, hEae⟩ := exists_measurable_eValue hsafe
  rw [isClosureCompatible_def]; suffices hEcomp : ∀ᵐ x ∂P, E x ∈ closure (lossSpan L) ∪ {0} by
    filter_upwards [hEcomp, hEae] with x hx heq; rwa [← heq]
  by_contra hnot; rw [ae_iff] at hnot
  let T : Set (ℚ × ℚ × ℚ × ℚ) := {t | 0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧
    t.2.2.1 < t.2.2.2 ∧ Disjoint (Icc (t.1 : ℝ) (t.2.2.2 : ℝ)) (lossSpan L)}
  have hcover : {x | E x ∉ closure (lossSpan L) ∪ {0}} ⊆
      ⋃ t ∈ T, {x | (t.2.1 : ℝ) ≤ E x ∧ E x ≤ (t.2.2.1 : ℝ)} := fun x hx ↦ by
    have hnotcl : E x ∉ closure (lossSpan L) := fun h ↦ hx (Or.inl h)
    rw [Metric.mem_closure_iff] at hnotcl; push Not at hnotcl
    obtain ⟨ρ, hρpos, hρdist⟩ := hnotcl; set δ₀ : ℝ := min (E x / 2) (ρ / 2)
    have hδ₀pos : 0 < δ₀ :=
      lt_min (half_pos (lt_of_le_of_ne (hEnn x) fun h ↦ hx (Or.inr h.symm))) (half_pos hρpos)
    obtain ⟨q₁, h1, h1'⟩ := exists_rat_btwn (sub_lt_self (E x) hδ₀pos)
    obtain ⟨q₂, h2, h2'⟩ := exists_rat_btwn h1'
    obtain ⟨q₃, h3, h3'⟩ := exists_rat_btwn (lt_add_of_pos_right (E x) hδ₀pos)
    obtain ⟨q₄, h4, h4'⟩ := exists_rat_btwn h3'
    exact mem_biUnion (show (q₁, q₂, q₃, q₄) ∈ T from
      ⟨(Rat.cast_lt (K := ℝ)).mp (by
          simp only [Rat.cast_zero]; linarith [min_le_left (E x / 2) (ρ / 2)]),
        Rat.cast_lt.mp h2, Rat.cast_lt.mp (h2'.trans h3), Rat.cast_lt.mp h4,
        Set.disjoint_left.mpr fun y hyIcc hyL ↦ by
          have hdist := hρdist y hyL; rw [Real.dist_eq] at hdist
          linarith [(abs_lt.mpr ⟨by linarith [hyIcc.2, min_le_right (E x / 2) (ρ / 2)],
            by linarith [hyIcc.1, min_le_right (E x / 2) (ρ / 2)]⟩ : |E x - y| < ρ)]⟩)
      ⟨h2'.le, h3.le⟩
  have hex : ∃ t ∈ T, 0 < P {x | (t.2.1 : ℝ) ≤ E x ∧ E x ≤ (t.2.2.1 : ℝ)} := by
    by_contra hall; push Not at hall
    exact hnot (measure_mono_null hcover ((measure_biUnion_null_iff (Set.to_countable T)).mpr
      fun t ht ↦ le_antisymm (hall t ht) zero_le))
  obtain ⟨⟨q₁, q₂, q₃, q₄⟩, ⟨hq₁pos, hq₁₂, _, hq₃₄, hdisj_Icc⟩, hApos⟩ := hex
  let A : Set 𝒳 := {x | (q₂ : ℝ) ≤ E x ∧ E x ≤ (q₃ : ℝ)}
  obtain ⟨A₁, A₂, c₁, c₂, hA₁m, hA₂m, hA₁sub, hA₂sub, hdisj, hPeq, hP₁pos, _, hc, hΛ₁, hΛ₂⟩ :=
    exists_lr_separated_subsets_eq_measure (Q := Q) (A := A)
      ((measurableSet_le measurable_const hEm).inter (measurableSet_le hEm measurable_const)) hApos
  set ε : ℝ := min ((q₂ : ℝ) - (q₁ : ℝ)) ((q₄ : ℝ) - (q₃ : ℝ))
  have hεpos : 0 < ε := lt_min (sub_pos.mpr (Rat.cast_lt.mpr hq₁₂))
    (sub_pos.mpr (Rat.cast_lt.mpr hq₃₄))
  have hq₁pos' : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁pos
  have hgt_of : ∀ b : ℬ, (q₁ : ℝ) ≤ L.typeI b → (q₄ : ℝ) < L.typeI b := fun b hge ↦
    lt_of_not_ge fun hle ↦ disjoint_right.mp hdisj_Icc (mem_lossSpan_iff.mpr ⟨b, rfl⟩) ⟨hge, hle⟩
  obtain ⟨bStar, hltStar⟩ := exists_typeI_gt_of_pos_eValue hsafe hEae hApos hq₁pos'.le
    fun _ hx ↦ lt_of_lt_of_le (Rat.cast_lt.mpr hq₁₂) hx.1
  exact not_isGammaAdmissible_const_of_lr_perturb hPQ hQP hδ hEm hEnn hEae hA₁m hA₂m hdisj
    hP₁pos (hPeq ▸ hP₁pos) hc hΛ₁ hΛ₂ hεpos hεpos (by rw [measureReal_def, measureReal_def, hPeq])
    (fun _ hx ↦ by linarith [(hA₁sub hx).1, min_le_left ((q₂ : ℝ) - q₁) ((q₄ : ℝ) - q₃)])
    (fun b ↦ (lt_or_ge (L.typeI b) (q₁ : ℝ)).imp
      (fun hlt _ hx ↦ by linarith [(hA₁sub hx).1, min_le_left ((q₂ : ℝ) - q₁) ((q₄ : ℝ) - q₃)])
      (fun hge _ hx ↦ by
        linarith [hgt_of b hge, (hA₂sub hx).2, min_le_right ((q₂ : ℝ) - q₁) ((q₄ : ℝ) - q₃)]))
    ⟨bStar, fun _ hx ↦ by
      linarith [hgt_of bStar hltStar.le, (hA₂sub hx).2,
        min_le_right ((q₂ : ℝ) - q₁) ((q₄ : ℝ) - q₃)]⟩

/-- Compatibility of randomized `C`-admissible e-variables when `lossSpan L` is closed. -/
theorem isCompatible_eValue_of_isGammaAdmissible_const (hPQ : P ≪ Q) (hQP : Q ≪ P)
    [NullSingletonClass (P.map (likelihoodRatio P Q))] (hclosed : IsClosed (lossSpan L))
    {δ : 𝒳 → ℬ → ℝ} (hδ : IsGammaAdmissible {P} {Q} L (constAdversaries 𝒳 ℬ) δ) :
    IsCompatible P L (eValueOfTest L δ) :=
  (isClosureCompatible_iff_isCompatible hclosed).mp
    (isClosureCompatible_eValue_of_isGammaAdmissible_const hPQ hQP hδ)

/-- Lower bound `infTypeILoss L ≤ eValueOfTest L δ` on the positive support (`C`-admissible). -/
theorem ae_infTypeILoss_le_eValue_of_isGammaAdmissible_const (hPQ : P ≪ Q) (hQP : Q ≪ P)
    [NullSingletonClass (P.map (likelihoodRatio P Q))] {δ : 𝒳 → ℬ → ℝ}
    (hδ : IsGammaAdmissible {P} {Q} L (constAdversaries 𝒳 ℬ) δ) :
    ∀ᵐ x ∂P, 0 < eValueOfTest L δ x → infTypeILoss L ≤ ENNReal.ofReal (eValueOfTest L δ x) := by
  have hcomp := isClosureCompatible_eValue_of_isGammaAdmissible_const hPQ hQP hδ
  rw [isClosureCompatible_def] at hcomp; filter_upwards [hcomp] with x hx hpos
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp (hx.resolve_right hpos.ne')
    (ε : ℝ) (NNReal.coe_pos.mpr hε)
  obtain ⟨b, rfl⟩ := mem_lossSpan_iff.mp hy; rw [Real.dist_eq, abs_lt] at hdist
  calc infTypeILoss L ≤ ENNReal.ofReal (L.typeI b) := infTypeILoss_le L b
    _ ≤ ENNReal.ofReal (eValueOfTest L δ x + (ε : ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (eValueOfTest L δ x) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (eValueOfTest_nonneg L δ x) (NNReal.coe_nonneg _),
          ENNReal.ofReal_coe_nnreal]

end TestEValueAndRandomized

section MonotoneRearrangementAndBinary

variable {𝒳 ℬ : Type*} [MeasurableSpace 𝒳]

/-- Monotone rearrangement of `E : 𝒳 → ℝ` with respect to the likelihood ratio `Λ = dQ/dP`. -/
noncomputable def monotoneRearrangement (P Q : Measure 𝒳) (E : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  (P.map E).quantile (cdf (P.map (likelihoodRatio P Q)) (likelihoodRatio P Q x))

/-- Definitional expansion of `monotoneRearrangement`. -/
lemma monotoneRearrangement_def (P Q : Measure 𝒳) (E : 𝒳 → ℝ) :
    monotoneRearrangement P Q E = fun x ↦
      (P.map E).quantile (cdf (P.map (likelihoodRatio P Q)) (likelihoodRatio P Q x)) := (rfl)

/-- Application simplification for `monotoneRearrangement`. -/
@[simp] lemma monotoneRearrangement_apply (P Q : Measure 𝒳) (E : 𝒳 → ℝ) (x : 𝒳) :
    monotoneRearrangement P Q E x =
      (P.map E).quantile (cdf (P.map (likelihoodRatio P Q)) (likelihoodRatio P Q x)) := (rfl)

/-- `monotoneRearrangement P Q E` is measurable. -/
theorem measurable_monotoneRearrangement (P Q : Measure 𝒳) (E : 𝒳 → ℝ) :
    Measurable (monotoneRearrangement P Q E) :=
  ((Measure.measurable_quantile (P.map E)).comp
    (cdf (P.map (likelihoodRatio P Q))).mono.measurable).comp (measurable_likelihoodRatio P Q)

private lemma isProbMap {P : Measure 𝒳} [IsProbabilityMeasure P] {f : 𝒳 → ℝ} (hf : Measurable f) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

section AtomlessRearrangement

variable {P Q : Measure 𝒳} [IsProbabilityMeasure P]
  [NullSingletonClass (P.map (likelihoodRatio P Q))]

private lemma map_cdf_lr_eq :
    P.map (fun x ↦ cdf (P.map (likelihoodRatio P Q)) (likelihoodRatio P Q x)) =
      volume.restrict (Icc (0 : ℝ) 1) := by
  let Λ : 𝒳 → ℝ := likelihoodRatio P Q; have hΛ : Measurable Λ := measurable_likelihoodRatio P Q
  have : IsProbabilityMeasure (P.map Λ) := isProbMap hΛ
  change P.map (cdf (P.map Λ) ∘ Λ) = _
  rw [← Measure.map_map (cdf (P.map Λ)).mono.measurable hΛ,
    Measure.cdf_map_eq_volume_restrict (P.map Λ)]

/-- Under an atomless likelihood ratio, `monotoneRearrangement P Q E` has the same `P`-law. -/
theorem map_monotoneRearrangement_eq {E : 𝒳 → ℝ} (hEm : Measurable E) :
    P.map (monotoneRearrangement P Q E) = P.map E := by
  let Λ : 𝒳 → ℝ := likelihoodRatio P Q; have : IsProbabilityMeasure (P.map E) := isProbMap hEm
  have hm : Measurable (fun x ↦ cdf (P.map Λ) (Λ x)) :=
    (cdf (P.map Λ)).mono.measurable.comp (measurable_likelihoodRatio P Q)
  change P.map ((P.map E).quantile ∘ fun x ↦ cdf (P.map Λ) (Λ x)) = P.map E
  rw [← Measure.map_map (Measure.measurable_quantile (P.map E)) hm, map_cdf_lr_eq (P := P) (Q := Q),
    ← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ))),
    Measure.map_quantile_volume_Ioo (P.map E)]

/-- Monotone rearrangement preserves e-variables and their `P`-expectation. -/
theorem isEVariable_monotoneRearrangement {E : 𝒳 → ℝ} (hEm : Measurable E) (hE : IsEVariable E P) :
    IsEVariable (monotoneRearrangement P Q E) P ∧
      ∫ x, monotoneRearrangement P Q E x ∂P = ∫ x, E x ∂P := by
  let E' := monotoneRearrangement P Q E; have hE'm := measurable_monotoneRearrangement P Q E
  have hmap : P.map E' = P.map E := map_monotoneRearrangement_eq hEm
  have hint' : Integrable E' P := (integrable_map_measure aestronglyMeasurable_id
    hE'm.aemeasurable).mp (hmap ▸ (integrable_map_measure aestronglyMeasurable_id
    hEm.aemeasurable).mpr hE.integrable)
  have hInt : ∫ x, E' x ∂P = ∫ x, E x ∂P :=
    (integral_map hE'm.aemeasurable aestronglyMeasurable_id).symm.trans <|
      (congrArg (fun μ ↦ ∫ y, y ∂μ) hmap).trans
        (integral_map hEm.aemeasurable aestronglyMeasurable_id)
  have hnn' : 0 ≤ᵐ[P] E' := ae_iff.mpr <| measure_mono_null (fun _ hx ↦ lt_of_not_ge hx) <| by
    rw [← Measure.map_apply hE'm measurableSet_Iio, hmap, Measure.map_apply hEm measurableSet_Iio]
    exact measure_mono_null (fun _ hx ↦ not_le.mpr hx) (ae_iff.mp hE.ae_nonneg)
  exact ⟨isEVariable_iff.mpr ⟨hint', hnn', hInt.symm ▸ hE.integral_le_one⟩, hInt⟩

private lemma ae_cdf_lr_mem_Ioo :
    ∀ᵐ x ∂P, cdf (P.map (likelihoodRatio P Q)) (likelihoodRatio P Q x) ∈ Ioo (0 : ℝ) 1 := by
  let Λ := likelihoodRatio P Q
  have hm : Measurable (fun x ↦ cdf (P.map Λ) (Λ x)) :=
    (cdf (P.map Λ)).mono.measurable.comp (measurable_likelihoodRatio P Q)
  rw [ae_iff, show P {x | cdf (P.map Λ) (Λ x) ∉ Ioo (0 : ℝ) 1} =
      (volume.restrict (Icc (0 : ℝ) 1)) (Ioo (0 : ℝ) 1)ᶜ by
    rw [← map_cdf_lr_eq (P := P) (Q := Q), Measure.map_apply hm measurableSet_Ioo.compl]; rfl,
    Measure.restrict_apply measurableSet_Ioo.compl]
  refine measure_mono_null (fun u ⟨hnot, hlo, hhi⟩ ↦ by_contra fun hne ↦ ?_)
    ((Set.to_countable ({0, 1} : Set ℝ)).measure_zero _)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
  exact hnot ⟨lt_of_le_of_ne hlo (Ne.symm hne.1), lt_of_le_of_ne hhi hne.2⟩

/-- `monotoneRearrangement P Q E` is `P`-a.s. increasing in the likelihood ratio. -/
theorem isIncreasingInLR_monotoneRearrangement (E : 𝒳 → ℝ) :
    IsIncreasingInLR P Q (monotoneRearrangement P Q E) := by
  let Λ := likelihoodRatio P Q; rw [isIncreasingInLR_def]
  exact ⟨{x | cdf (P.map Λ) (Λ x) ∈ Ioo (0 : ℝ) 1},
    ((cdf (P.map Λ)).mono.measurable.comp (measurable_likelihoodRatio P Q)) measurableSet_Ioo,
    by simpa only [Set.compl_ofPred] using ae_iff.mp (ae_cdf_lr_mem_Ioo (P := P) (Q := Q)),
    fun _ hx₁ _ hx₂ hle ↦ Measure.monotoneOn_quantile (P.map E) hx₁ hx₂ ((cdf (P.map Λ)).mono hle)⟩

private lemma threshold_test_optimality_and_uniqueness [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQP : Q ≪ P) {t : ℝ≥0∞} {φ ψ : 𝒳 → ℝ} (hφ : IsRandomizedTest φ)
    (hψt : ∀ᵐ x ∂P, ψ x = if t ≤ ENNReal.ofReal (likelihoodRatio P Q x) then 1 else 0)
    (hP : testPower φ P ≤ testPower ψ P) :
    testPower φ Q ≤ testPower ψ Q ∧ (testPower φ Q = testPower ψ Q → φ =ᵐ[P] ψ) := by
  by_cases ht_top : t = ∞
  · subst ht_top; have hψ0 : ∀ᵐ x ∂P, ψ x = 0 := hψt.mono fun _ hx ↦ by simp [hx]
    have hφ0 : ∀ᵐ x ∂P, φ x = 0 := (integral_eq_zero_iff_of_nonneg hφ.nonneg
      (hφ.integrable P)).mp <| le_antisymm (by
        rw [← testPower_def, ← integral_zero (μ := P) (G := ℝ), ← integral_congr_ae hψ0,
          ← testPower_def]; exact hP) (integral_nonneg hφ.nonneg)
    have hφψ : φ =ᵐ[P] ψ := by filter_upwards [hφ0, hψ0] with x h1 h2; rw [h1, h2]
    exact ⟨le_of_eq (by rw [testPower_def, testPower_def]; exact integral_congr_ae (hQP hφψ)),
      fun _ ↦ hφψ⟩
  · lift t to ℝ≥0 using ht_top; let k : ℝ := (t : ℝ)
    have hψnp : ψ =ᵐ[P] lrNPTest P Q k 1 := hψt.mono fun x hx ↦ by
      rw [hx, lrNPTest_one_apply]; congr 1
      exact propext (by rw [← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_le_ofReal_iff (likelihoodRatio_nonneg P Q x)])
    have hPeq : testPower ψ P = testPower (lrNPTest P Q k 1) P := by
      rw [testPower_def, testPower_def]; exact integral_congr_ae hψnp
    have hQeq' : testPower ψ Q = testPower (lrNPTest P Q k 1) Q := by
      rw [testPower_def, testPower_def]; exact integral_congr_ae (hQP hψnp)
    have hex := lrNPTest_excess_power_le hQP k ⟨zero_le_one, le_rfl⟩ hφ
    refine ⟨by linarith [mul_nonneg (NNReal.coe_nonneg t) (sub_nonneg.mpr (hPeq ▸ hP))],
      fun hQeq ↦ ?_⟩
    by_cases hk0 : k = 0
    · have hψ1 : ∀ᵐ x ∂P, ψ x = 1 := hψnp.mono fun x hx ↦ by
        simpa [hx, hk0] using fun h ↦ le_antisymm h (likelihoodRatio_nonneg P Q x)
      have hφ1Q : ∀ᵐ x ∂Q, φ x = 1 :=
        ((integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr (hφ.le_one x))
          ((integrable_const 1).sub (hφ.integrable Q))).mp (by
            rw [integral_sub (integrable_const 1) (hφ.integrable Q), integral_const, smul_eq_mul,
              mul_one, ← testPower_def, hQeq, testPower_def, integral_congr_ae (hQP hψ1),
              integral_const, smul_eq_mul, mul_one, sub_self])).mono fun x hx ↦ by
          dsimp only [Pi.zero_apply] at hx; linarith
      filter_upwards [hPQ hφ1Q, hψ1] with x h1 h2; rw [h1, h2]
    · have hoff := (lrNPTest_ae_eq_off_tie hQP
        (lt_of_le_of_ne (NNReal.coe_nonneg t) (Ne.symm hk0)) ⟨zero_le_one, le_rfl⟩ hφ
        (hPeq ▸ hP) (by linarith)).2.2
      filter_upwards [hoff, ae_lr_ne (P := P) (Q := Q) k, hψnp] with x h1 h2 h3; rw [h1 h2, h3]

variable [Preorder ℬ]

/-- The binary test family induced by `monotoneRearrangement P Q E` admits a decision curve. -/
theorem exists_isDecisionCurve_binaryTestOfE_of_monotoneRearrangement
    (L : LossFamily ℬ) {E : 𝒳 → ℝ} (hEm : Measurable E) :
    ∃ t : ℬ → ℝ≥0∞, IsDecisionCurve P Q (binaryTestOfE L (monotoneRearrangement P Q E)) t := by
  classical
  let Λ := likelihoodRatio P Q; have hΛm := measurable_likelihoodRatio P Q
  have : IsProbabilityMeasure (P.map Λ) := isProbMap hΛm
  have : IsProbabilityMeasure (P.map E) := isProbMap hEm
  let A : ℬ → Set ℝ := fun b ↦ {u ∈ Ioo (0 : ℝ) 1 | L.typeI b ≤ (P.map E).quantile u}
  have hAbdd : ∀ b, BddBelow (A b) := fun _ ↦ ⟨0, fun _ hv ↦ hv.1.1.le⟩
  let p : ℬ → ℝ := fun b ↦ if (A b).Nonempty then sInf (A b) else 1
  have hp_mono : Monotone p := fun b₁ b₂ hb ↦ by
    have hsub : A b₂ ⊆ A b₁ := fun _ hu ↦ ⟨hu.1, (L.typeI_mono hb).trans hu.2⟩
    dsimp only [p]; split_ifs with h1 h2 h3
    · exact csInf_le_csInf (hAbdd b₁) h2 hsub
    · obtain ⟨u, hu⟩ := h1; exact (csInf_le (hAbdd b₁) hu).trans hu.1.2.le
    · exact absurd (Set.Nonempty.mono hsub h3) h1
    · exact le_rfl
  let t : ℬ → ℝ≥0∞ := fun b ↦
    if 1 ≤ p b then ∞ else if p b ≤ 0 then 0 else ENNReal.ofReal ((P.map Λ).quantile (p b))
  have ht_mono : Monotone t := fun b₁ b₂ hb ↦ by
    have hple := hp_mono hb; dsimp only [t]
    split_ifs <;> first | exact le_rfl | exact le_top | exact zero_le | linarith |
      exact ENNReal.ofReal_le_ofReal (Measure.monotoneOn_quantile (P.map Λ)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hple)
  refine ⟨t, ?_⟩; rw [isDecisionCurve_def]; refine ⟨ht_mono, fun b ↦ ?_⟩
  have hcdf_ne : ∀ᵐ x ∂P, cdf (P.map Λ) (Λ x) ≠ p b := by
    have hm : Measurable (fun x ↦ cdf (P.map Λ) (Λ x)) := (cdf (P.map Λ)).mono.measurable.comp hΛm
    rw [ae_iff, show P {x | ¬ cdf (P.map Λ) (Λ x) ≠ p b} =
        (volume.restrict (Icc (0 : ℝ) 1)) {p b} by
      rw [← map_cdf_lr_eq (P := P) (Q := Q), Measure.map_apply hm (measurableSet_singleton _)]
      congr 1; ext x; simp, Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left (by simp)
  have hup : ∀ {u : ℝ}, u ∈ Ioo (0 : ℝ) 1 → u ≠ p b →
      (L.typeI b ≤ (P.map E).quantile u ↔ p b < u) := fun {u} hu hne ↦ ⟨fun hle ↦
      lt_of_le_of_ne (by
        dsimp only [p]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨u, hu, hle⟩ h]
        exact csInf_le (hAbdd b) ⟨hu, hle⟩) hne.symm,
    fun hgt ↦ by
      have hAne : (A b).Nonempty :=
        by_contra fun hemp ↦ by linarith [hu.2, show p b = 1 by simp [p, hemp]]
      obtain ⟨v, hvA, hvu⟩ := exists_lt_of_csInf_lt hAne (by simpa [p, hAne] using hgt)
      exact hvA.2.trans (Measure.monotoneOn_quantile (P.map E) hvA.1 hu hvu.le)⟩
  dsimp only [t]; split_ifs with h1 h0
  · filter_upwards [ae_cdf_lr_mem_Ioo (P := P) (Q := Q), hcdf_ne] with x hx hne
    simp [binaryTestOfE_def, Λ, show ¬ L.typeI b ≤ (P.map E).quantile (cdf (P.map Λ) (Λ x)) by
      rw [hup hx hne]; linarith [hx.2]]
  · filter_upwards [ae_cdf_lr_mem_Ioo (P := P) (Q := Q), hcdf_ne] with x hx hne
    simp [binaryTestOfE_def, Λ, show L.typeI b ≤ (P.map E).quantile (cdf (P.map Λ) (Λ x)) by
      rw [hup hx hne]; linarith [hx.1]]
  · have hp0 : 0 < p b := lt_of_not_ge h0; have hp1 : p b < 1 := lt_of_not_ge h1
    set k : ℝ := (P.map Λ).quantile (p b)
    have hcdf_k : cdf (P.map Λ) k = p b := Measure.cdf_quantile_of_noAtoms (P.map Λ) hp0 hp1
    have hplat : ∀ᵐ x ∂P, ¬ (k < Λ x ∧ cdf (P.map Λ) k = cdf (P.map Λ) (Λ x)) := by
      have h0' := Measure.measure_plateau_eq_zero (ν := P.map Λ) (y := k)
      have hm' : MeasurableSet {z : ℝ | k < z ∧ cdf (P.map Λ) k = cdf (P.map Λ) z} :=
        (measurableSet_lt measurable_const measurable_id).inter
          (measurableSet_eq_fun measurable_const (cdf (P.map Λ)).mono.measurable)
      rw [Measure.map_apply hΛm hm'] at h0'
      exact ae_iff.mpr (by simpa [Set.preimage_ofPred_eq] using h0')
    filter_upwards [ae_cdf_lr_mem_Ioo (P := P) (Q := Q), hcdf_ne, ae_lr_ne (P := P) (Q := Q) k,
      hplat] with x hx hne hxk hpl
    have hiff : L.typeI b ≤ (P.map E).quantile (cdf (P.map Λ) (Λ x)) ↔
        ENNReal.ofReal k ≤ ENNReal.ofReal (Λ x) := by
      rw [hup hx hne, ENNReal.ofReal_le_ofReal_iff (likelihoodRatio_nonneg P Q x)]
      exact ⟨fun hgt ↦ by_contra fun hlt' ↦ by
          linarith [(Measure.lt_quantile_iff (P.map Λ) hp0 hp1).mp (lt_of_not_ge hlt')],
        fun hge ↦ lt_of_le_of_ne (hcdf_k ▸ (cdf (P.map Λ)).mono hge) fun heq ↦
          hpl ⟨lt_of_le_of_ne hge (Ne.symm hxk), hcdf_k.trans heq⟩⟩
    simp only [binaryTestOfE_def, monotoneRearrangement_apply, Λ, hiff]

private lemma testPower_le_monotoneRearrangement_left (L : LossFamily ℬ) {ψ : 𝒳 → ℬ → ℝ}
    (hbin : IsBinaryTestFamily ψ) (hsafe : IsSimpleTypeIRiskSafe P L ψ) {E : 𝒳 → ℝ}
    (hEm : Measurable E) (hEae : E =ᵐ[P] eValueOfTest L ψ) (b : ℬ) :
    testPower (fun x ↦ ψ x b) P ≤
      testPower (fun x ↦ binaryTestOfE L (monotoneRearrangement P Q E) x b) P := by
  classical
  have hP_le : testPower (fun x ↦ ψ x b) P ≤ testPower (fun x ↦ binaryTestOfE L E x b) P := by
    rw [testPower_def, testPower_def]
    refine integral_mono_ae (((isTestFamily_iff.mp hbin.isTestFamily) b).integrable P)
      (((isTestFamily_iff.mp (isBinaryTestFamily_binaryTestOfE L hEm).isTestFamily) b).integrable
        P) ?_
    filter_upwards [hsafe.ae_eValueENNReal_ne_top, hEae] with x hfin hEx
    rw [binaryTestOfE_def]; split_ifs with hle
    · exact hbin.isTestFamily.le_one x b
    · exact (hbin.zero_or_one x b).elim (fun h0 ↦ by simp [h0])
        fun h1 ↦ absurd (by simpa [h1, ← hEx] using mul_le_eValueOfTest hfin b) hle
  have hbind : ∀ F : 𝒳 → ℝ, Measurable F →
      testPower (fun x ↦ binaryTestOfE L F x b) P = (P.map F).real (Ici (L.typeI b)) :=
    fun F hF ↦ by
    rw [testPower_def, show (fun x ↦ binaryTestOfE L F x b) = (F ⁻¹' Ici (L.typeI b)).indicator 1
        from funext fun x ↦ by rw [binaryTestOfE_def, Set.indicator_apply]; simp,
      integral_indicator_one (hF measurableSet_Ici), measureReal_def, measureReal_def,
      Measure.map_apply hF measurableSet_Ici]
  rwa [hbind E hEm, ← map_monotoneRearrangement_eq (Q := Q) hEm,
    ← hbind _ (measurable_monotoneRearrangement P Q E)] at hP_le

variable [IsProbabilityMeasure Q]

/-- Monotone rearrangement weakly increases `Q`-power for binary type-I risk safe families. -/
theorem testPower_binaryTestOfE_le_monotoneRearrangement (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (L : LossFamily ℬ) {ψ : 𝒳 → ℬ → ℝ} (hbin : IsBinaryTestFamily ψ)
    (hsafe : IsSimpleTypeIRiskSafe P L ψ) {E : 𝒳 → ℝ} (hEm : Measurable E)
    (hEae : E =ᵐ[P] eValueOfTest L ψ) (b : ℬ) :
    testPower (fun x ↦ ψ x b) Q ≤
      testPower (fun x ↦ binaryTestOfE L (monotoneRearrangement P Q E) x b) Q := by
  obtain ⟨t, ht⟩ := exists_isDecisionCurve_binaryTestOfE_of_monotoneRearrangement
    (P := P) (Q := Q) L hEm
  rw [isDecisionCurve_def] at ht; exact (threshold_test_optimality_and_uniqueness hPQ hQP
    ((isTestFamily_iff.mp hbin.isTestFamily) b) (ht.2 b)
    (testPower_le_monotoneRearrangement_left (Q := Q) L hbin hsafe hEm hEae b)).1

/-- Under atomless likelihood ratio, every binary `C`-admissible family has a decision curve. -/
theorem exists_isDecisionCurve_of_isBinaryGammaAdmissible_const (hPQ : P ≪ Q) (hQP : Q ≪ P)
    {L : LossFamily ℬ} {φ : 𝒳 → ℬ → ℝ}
    (hφ : IsBinaryGammaAdmissible {P} {Q} L (constAdversaries 𝒳 ℬ) φ) :
    ∃ t : ℬ → ℝ≥0∞, IsDecisionCurve P Q φ t := by
  have hbin := (isBinaryGammaAdmissible_iff.mp hφ).1
  have hsafe : IsSimpleTypeIRiskSafe P L φ := by
    rw [isSimpleTypeIRiskSafe_def]; exact (isBinaryGammaAdmissible_iff.mp hφ).2.1
  obtain ⟨E, hEm, hEnn, hEae⟩ := exists_measurable_eValue hsafe
  let ψ := binaryTestOfE L (monotoneRearrangement P Q E)
  have hE'm := measurable_monotoneRearrangement P Q E
  have hψbin := isBinaryTestFamily_binaryTestOfE L hE'm
  have hψsafe := isSimpleTypeIRiskSafe_binaryTestOfE L hE'm
    (isEVariable_monotoneRearrangement hEm (isEVariable_of_ae_eValue hsafe hEnn hEae)).1
  obtain ⟨t, ht⟩ := exists_isDecisionCurve_binaryTestOfE_of_monotoneRearrangement
    (P := P) (Q := Q) L hEm
  have hweak : IsWeaklyPreferable {P} {Q} L (constAdversaries 𝒳 ℬ) ψ φ :=
    isWeaklyPreferable_iff.mpr ⟨by rwa [isSimpleTypeIRiskSafe_def] at hψsafe, fun Q' hQ' B hB ↦ by
      rcases mem_singleton_iff.mp hQ' with rfl; obtain ⟨b, rfl⟩ := mem_constAdversaries_iff.mp hB
      exact (typeIIRisk_const_le_iff Q' L hψbin.isTestFamily hbin.isTestFamily b).mpr
        (testPower_binaryTestOfE_le_monotoneRearrangement hPQ hQP L hbin hsafe hEm hEae b)⟩
  rw [isDecisionCurve_def] at ht; refine ⟨t, ?_⟩
  rw [isDecisionCurve_def]; refine ⟨ht.1, fun b ↦ ?_⟩
  have hr := (isBinaryGammaAdmissible_iff_forall_weaklyPreferable.mp hφ).2.2 ψ hψbin hweak Q
    (mem_singleton Q) (fun _ ↦ b) (const_mem_constAdversaries b)
  have hQeq : testPower (fun x ↦ φ x b) Q = testPower (fun x ↦ ψ x b) Q := le_antisymm
    ((typeIIRisk_const_le_iff Q L hψbin.isTestFamily hbin.isTestFamily b).mp hr.le)
    ((typeIIRisk_const_le_iff Q L hbin.isTestFamily hψbin.isTestFamily b).mp hr.symm.le)
  have hae_eq := (threshold_test_optimality_and_uniqueness hPQ hQP
    ((isTestFamily_iff.mp hbin.isTestFamily) b) (ht.2 b)
    (testPower_le_monotoneRearrangement_left (Q := Q) L hbin hsafe hEm hEae b)).2 hQeq
  filter_upwards [hae_eq, ht.2 b] with x h1 h2; exact h1.trans h2

/-- Under atomless likelihood ratio, binary `C`-admissible families are LR-increasing. -/
theorem isIncreasingInLR_binary_of_isBinaryGammaAdmissible_const (hPQ : P ≪ Q) (hQP : Q ≪ P)
    {L : LossFamily ℬ} {φ : 𝒳 → ℬ → ℝ}
    (hφ : IsBinaryGammaAdmissible {P} {Q} L (constAdversaries 𝒳 ℬ) φ) :
    IsIncreasingInLR P Q (eValueOfTest L φ) ∧ ∀ b : ℬ, IsIncreasingInLR P Q (fun x ↦ φ x b) := by
  obtain ⟨t, ht⟩ := exists_isDecisionCurve_of_isBinaryGammaAdmissible_const hPQ hQP hφ
  rw [isDecisionCurve_def] at ht
  have hall : ∀ b : ℬ, IsIncreasingInLR P Q (fun x ↦ φ x b) := fun b ↦ by
    rw [isIncreasingInLR_def]
    exact isLRMono_of_ae_monotone (m := fun y ↦ if t b ≤ ENNReal.ofReal y then (1 : ℝ) else 0)
      (fun _ _ h ↦ by
        dsimp only; split_ifs with c1 c2
        all_goals try first | exact le_rfl | exact zero_le_one
        exact absurd (c1.trans (ENNReal.ofReal_le_ofReal h)) c2)
      (ht.2 b) ⟨univ, MeasurableSet.univ, by simp, fun _ _ _ _ h ↦ h⟩
  exact ⟨isIncreasingInLR_eValue_of_forall_eval_binary (isBinaryGammaAdmissible_iff.mp hφ).1
    (by rw [isSimpleTypeIRiskSafe_def]; exact (isBinaryGammaAdmissible_iff.mp hφ).2.1)
    (isCanonicalBinary_of_isBinaryGammaAdmissible hPQ hQP Subset.rfl hφ) hall, hall⟩

end AtomlessRearrangement

/-- Essential uniqueness of decision curves: two curves differ only on a `P`-null LR interval. -/
theorem measure_between_decisionCurves_eq_zero [Preorder ℬ] {P Q : Measure 𝒳} {φ : 𝒳 → ℬ → ℝ}
    {t₁ t₂ : ℬ → ℝ≥0∞} (h₁ : IsDecisionCurve P Q φ t₁) (h₂ : IsDecisionCurve P Q φ t₂) (b : ℬ) :
    P {x | min (t₁ b) (t₂ b) ≤ ENNReal.ofReal (likelihoodRatio P Q x) ∧
      ENNReal.ofReal (likelihoodRatio P Q x) < max (t₁ b) (t₂ b)} = 0 := by
  rw [isDecisionCurve_def] at h₁ h₂; let f x := ENNReal.ofReal (likelihoodRatio P Q x)
  refine measure_mono_null (t := {x | (if t₁ b ≤ f x then (1 : ℝ) else 0) ≠
      (if t₂ b ≤ f x then (1 : ℝ) else 0)}) (fun x ⟨hlo, hhi⟩ ↦ ?_)
    (ae_iff.mp <| (h₁.2 b).mp <| (h₂.2 b).mono fun _ hx₂ hx₁ ↦ hx₁.symm.trans hx₂)
  rcases le_total (t₁ b) (t₂ b) with hle | hle
  · rw [min_eq_left hle] at hlo; rw [max_eq_right hle] at hhi; simp [f, hlo, not_le.mpr hhi]
  · rw [min_eq_right hle] at hlo; rw [max_eq_left hle] at hhi; simp [f, hlo, not_le.mpr hhi]

end MonotoneRearrangementAndBinary

end Papers.arxiv_2508_00770

end
