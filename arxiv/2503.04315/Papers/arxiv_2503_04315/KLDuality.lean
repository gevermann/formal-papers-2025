module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuang Liu, Yihan Wang, Yifan Zhu, Yibo
   Miao, Xiao-Shan Gao, "Provable Robust Overfitting Mitigation in Wasserstein Distributionally
   Robust Optimization", arXiv:2503.04315 (v1), https://arxiv.org/abs/2503.04315v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04315.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# KL Divergence Distributionally Robust Optimization Strong Duality (`arXiv:2503.04315v1`)

This module proves the repaired KL DRO strong duality lemma (Appendix A.5 Lemma 21,
) for upper semicontinuous, bounded-below losses on nonempty compact Borel
spaces via Lebesgue decomposition for weak duality and an explicit inverse-tilted probability
measure plus the Intermediate Value Theorem for strong duality, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_04315.klDualObj_of_forall_lt`: specialization of `klDualObj` on compact
  spaces when $\beta \ne 0$ and $f < \eta$ pointwise.
- `Papers.arxiv_2503_04315.kl_dual_eq`: KL DRO strong duality (repaired Appendix A.5 Lemma 21,
   with $\mathbb{E}_{\mathcal{Q}}$ on the left-hand side).

## Source correspondence

- `main.tex:1418-1425`: `kl_dual_eq` (repaired LHS $\mathbb{E}_Q$).

## Formalization Notes

See `README.md#formalization-notes` for the LHS integration measure typo in Appendix A.5
Lemma 21 (, `main.tex:1422`), disproved in
`Papers/arxiv_2503_04315/ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2503_04315

open Filter MeasureTheory InformationTheory Metric Set Topology
open scoped ENNReal NNReal Topology

section Helpers

private lemma exists_max_of_usc_compact {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [Nonempty Z] {f : Z → ℝ} (hf : UpperSemicontinuous f) :
    ∃ zMax : Z, ∀ z : Z, f z ≤ f zMax := by
  obtain ⟨zMax, -, hmax⟩ :=
    (hf.upperSemicontinuousOn Set.univ).exists_isMaxOn Set.univ_nonempty isCompact_univ
  exact ⟨zMax, fun z ↦ hmax (Set.mem_univ z)⟩

private lemma integrable_of_usc_bddBelow {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [Nonempty Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] {f : Z → ℝ}
    (hf_usc : UpperSemicontinuous f) (hf_bdd : BddBelow (Set.range f))
    (μ : Measure Z) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨zMax, hzMax⟩ := exists_max_of_usc_compact hf_usc
  obtain ⟨m, hm⟩ := hf_bdd
  exact Integrable.of_mem_Icc m (f zMax) hf_usc.measurable.aemeasurable
    (.of_forall fun z ↦ ⟨hm ⟨z, rfl⟩, hzMax z⟩)

private lemma ereal_le_of_forall_pos_le_add {a b : EReal}
    (h : ∀ τ : ℝ, 0 < τ → a ≤ b + (τ : EReal)) : a ≤ b := by
  induction b using EReal.rec with
  | bot => simpa using h 1 zero_lt_one
  | top => exact le_top
  | coe r =>
    by_contra! hlt
    induction a using EReal.rec with
    | bot => exact not_lt_bot hlt
    | top =>
      have h1 := h 1 zero_lt_one; rw [← EReal.coe_add] at h1
      exact (EReal.coe_lt_top (r + 1)).not_ge h1
    | coe x =>
      have hτ := h ((x - r) / 2) (by linarith [EReal.coe_lt_coe_iff.1 hlt])
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hτ
      linarith [EReal.coe_lt_coe_iff.1 hlt]

private lemma tendsto_add_inv_nat (M : ℝ) :
    Tendsto (fun n : ℕ ↦ M + (n + 1 : ℝ)⁻¹) atTop (𝓝 M) := by
  simpa [one_div] using (tendsto_const_nhds (x := M)).add tendsto_one_div_add_atTop_nhds_zero_nat

private lemma integrable_log_sub {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsFiniteMeasure μ] {f : Z → ℝ} (hf_meas : Measurable f) {m M η : ℝ}
    (hm : ∀ z, m ≤ f z) (hM : ∀ z, f z ≤ M) (hη : M < η) :
    Integrable (fun z ↦ Real.log (η - f z)) μ :=
  Integrable.of_mem_Icc (Real.log (η - M)) (Real.log (η - m))
    (measurable_const.sub hf_meas).log.aemeasurable (.of_forall fun z ↦
      ⟨Real.log_le_log (sub_pos.2 hη) (by linarith [hM z]),
       Real.log_le_log ((sub_pos.2 hη).trans_le (by linarith [hM z])) (by linarith [hm z])⟩)

private noncomputable def probWithDensity {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    {w : Z → ℝ} (hw_int : Integrable w μ) (hw_nonneg : ∀ z, 0 ≤ w z)
    (hw_sum : ∫ z, w z ∂μ = 1) : ProbabilityMeasure Z :=
  ⟨μ.withDensity (fun z ↦ ENNReal.ofReal (w z)), ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hw_int (.of_forall hw_nonneg), hw_sum,
      ENNReal.ofReal_one]⟩⟩

end Helpers

section KLDuality

/-- Evaluation of `klDualObj` on a nonempty compact space when $\beta \ne 0$ and the upper
semicontinuous loss satisfies $f(z) < \eta$ pointwise. -/
theorem klDualObj_of_forall_lt {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [Nonempty Z] [MeasurableSpace Z] {γ : ℝ≥0} {f : Z → ℝ} {μ : ProbabilityMeasure Z}
    {β η : ℝ} (hf_usc : UpperSemicontinuous f) (hβ : β ≠ 0) (hlt : ∀ z, f z < η) :
    klDualObj γ f μ β η =
      ((∫ z, β * Real.log (β / (η - f z)) ∂(μ : Measure Z) +
        ((γ : ℝ) - 1) * β + η : ℝ) : EReal) := by
  obtain ⟨zMax, hzMax⟩ := exists_max_of_usc_compact hf_usc
  exact klDualObj_of_pos_margin hβ
    ⟨η - f zMax, sub_pos.2 (hlt zMax), fun z ↦ by linarith [hzMax z]⟩

private lemma kl_dual_weak {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    [MeasurableSpace Z] [BorelSpace Z] {γ : ℝ≥0} {D' Q : ProbabilityMeasure Z}
    {f : Z → ℝ} (hf_usc : UpperSemicontinuous f) (hf_bdd : BddBelow (Set.range f))
    (hQ : Q ∈ klBall γ D') {β η : ℝ} (hβ : 0 ≤ β) (hη : ∀ z, f z ≤ η) :
    ((∫ z, f z ∂(Q : Measure Z) : ℝ) : EReal) ≤ klDualObj γ f D' β η := by
  have hfQ := integrable_of_usc_bddBelow hf_usc hf_bdd (Q : Measure Z)
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · rw [klDualObj_zero, EReal.coe_le_coe_iff]
    simpa using integral_mono hfQ (integrable_const η) hη
  by_cases hlt : ∀ z, f z < η
  · rw [klDualObj_of_forall_lt hf_usc hβ_pos.ne' hlt, EReal.coe_le_coe_iff]
    obtain ⟨zMax, hzMax⟩ := exists_max_of_usc_compact hf_usc
    obtain ⟨m, hm⟩ := hf_bdd
    let τ : ℝ := η - f zMax
    have hτ : 0 < τ := sub_pos.2 (hlt zMax)
    let μ : Measure Z := (D' : Measure Z); let ν : Measure Z := (Q : Measure Z)
    let g : Z → ℝ := fun z ↦ η - f z
    have hg_bounds : ∀ z, τ ≤ g z ∧ g z ≤ η - m := fun z ↦
      ⟨by dsimp [g, τ]; linarith [hzMax z], by dsimp [g]; linarith [hm ⟨z, rfl⟩]⟩
    have hg_meas : Measurable g := measurable_const.sub hf_usc.measurable
    have hg_int_ν : Integrable g ν := (integrable_const η).sub hfQ
    have hνs_le := Measure.singularPart_le ν μ; have hνac_le := Measure.withDensity_rnDeriv_le ν μ
    have : IsFiniteMeasure (ν.singularPart μ) := isFiniteMeasure_of_le ν hνs_le
    have : IsFiniteMeasure (μ.withDensity (ν.rnDeriv μ)) := isFiniteMeasure_of_le ν hνac_le
    have hsplit : ∫ z, g z ∂ν =
        ∫ z, g z ∂(ν.singularPart μ) + ∫ z, g z ∂(μ.withDensity (ν.rnDeriv μ)) := by
      conv_lhs => rw [(Measure.singularPart_add_rnDeriv ν μ).symm]
      exact integral_add_measure (hg_int_ν.mono_measure hνs_le) (hg_int_ν.mono_measure hνac_le)
    have hνs_nonneg : 0 ≤ ∫ z, g z ∂(ν.singularPart μ) :=
      integral_nonneg fun z ↦ hτ.le.trans (hg_bounds z).1
    have hνac_eq : ∫ z, g z ∂(μ.withDensity (ν.rnDeriv μ)) =
        ∫ z, (ν.rnDeriv μ z).toReal * g z ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul
        (Measure.measurable_rnDeriv ν μ) (Measure.rnDeriv_lt_top ν μ)]
      simp only [smul_eq_mul]
    have hkl : klDiv μ ν ≤ (γ : ℝ≥0∞) := (mem_klBall_iff).1 hQ
    obtain ⟨h_ac, h_llr⟩ := klDiv_ne_top_iff.1 (ne_top_of_le_ne_top ENNReal.coe_ne_top hkl)
    have hkl_toReal : (klDiv μ ν).toReal ≤ (γ : ℝ) :=
      ENNReal.toReal_le_of_le_ofReal γ.coe_nonneg (by simpa using hkl)
    have h_neg_llr : (fun z ↦ -Real.log (ν.rnDeriv μ z).toReal) =ᵐ[μ] llr μ ν := by
      filter_upwards [neg_llr h_ac] with z hz
      have hz' : -llr μ ν z = Real.log (ν.rnDeriv μ z).toReal := hz; linarith
    have h_log_q_eq : ∫ z, -Real.log (ν.rnDeriv μ z).toReal ∂μ = (klDiv μ ν).toReal := by
      rw [integral_congr_ae h_neg_llr, toReal_klDiv_of_measure_eq h_ac (by simp)]
    have h_q_pos : ∀ᵐ z ∂μ, 0 < (ν.rnDeriv μ z).toReal := by
      filter_upwards [Measure.rnDeriv_pos' h_ac, Measure.rnDeriv_lt_top ν μ] with z hp ht
      exact ENNReal.toReal_pos hp.ne' ht.ne
    have h_log_g_int : Integrable (fun z ↦ β * Real.log (β / g z)) μ := by
      have hsp : (fun z ↦ β * Real.log (β / g z)) =
          fun z ↦ β * Real.log β - β * Real.log (η - f z) := by
        ext z; rw [Real.log_div hβ_pos.ne' (hτ.trans_le (hg_bounds z).1).ne']; ring
      exact hsp ▸ (integrable_const _).sub ((integrable_log_sub μ hf_usc.measurable
        (fun z ↦ hm ⟨z, rfl⟩) hzMax (hlt zMax)).const_mul β)
    have h_qg_int : Integrable (fun z ↦ (ν.rnDeriv μ z).toReal * g z) μ :=
      Measure.integrable_toReal_rnDeriv.mul_bdd (c := η - m) hg_meas.aestronglyMeasurable
        (.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (hτ.le.trans (hg_bounds z).1)]; exact (hg_bounds z).2)
    have h_ptwise : ∀ᵐ z ∂μ, β - (ν.rnDeriv μ z).toReal * g z ≤
        β * Real.log (β / g z) + β * (-Real.log (ν.rnDeriv μ z).toReal) := by
      filter_upwards [h_q_pos] with z hqz
      have hgz : 0 < g z := hτ.trans_le (hg_bounds z).1
      have hlog_eq : Real.log ((ν.rnDeriv μ z).toReal * g z / β) =
          Real.log (ν.rnDeriv μ z).toReal - Real.log (β / g z) := by
        rw [Real.log_div (mul_pos hqz hgz).ne' hβ_pos.ne', Real.log_mul hqz.ne' hgz.ne',
          Real.log_div hβ_pos.ne' hgz.ne']; ring
      have hmul := mul_le_mul_of_nonneg_left
        (hlog_eq ▸ Real.log_le_sub_one_of_pos (div_pos (mul_pos hqz hgz) hβ_pos)) hβ_pos.le
      have hcancel : β * ((ν.rnDeriv μ z).toReal * g z / β - 1) =
          (ν.rnDeriv μ z).toReal * g z - β := by field_simp
      linarith [hcancel ▸ hmul]
    have hint_pt := integral_mono_ae ((integrable_const β).sub h_qg_int)
      (h_log_g_int.add ((h_llr.congr h_neg_llr.symm).const_mul β)) h_ptwise
    change ∫ z, (β - (ν.rnDeriv μ z).toReal * g z) ∂μ ≤
        ∫ z, (β * Real.log (β / g z) + β * (-Real.log (ν.rnDeriv μ z).toReal)) ∂μ at hint_pt
    rw [integral_sub (integrable_const β) h_qg_int, integral_const, probReal_univ, smul_eq_mul,
      one_mul, integral_add h_log_g_int ((h_llr.congr h_neg_llr.symm).const_mul β),
      integral_const_mul β (fun z ↦ -Real.log (ν.rnDeriv μ z).toReal),
      h_log_q_eq, ← hνac_eq] at hint_pt
    have hg_ν_eq : ∫ z, g z ∂ν = η - ∫ z, f z ∂ν := by
      rw [integral_sub (integrable_const η) hfQ, integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    have h_le_kl : β - (η - ∫ z, f z ∂ν) ≤ ∫ z, β * Real.log (β / g z) ∂μ + β * (γ : ℝ) :=
      calc β - (η - ∫ z, f z ∂ν) = β - ∫ z, g z ∂ν := by rw [hg_ν_eq]
        _ ≤ β - ∫ z, g z ∂(μ.withDensity (ν.rnDeriv μ)) := by linarith [hsplit, hνs_nonneg]
        _ ≤ ∫ z, β * Real.log (β / g z) ∂μ + β * (klDiv μ ν).toReal := hint_pt
        _ ≤ ∫ z, β * Real.log (β / g z) ∂μ + β * (γ : ℝ) := by gcongr
    linarith
  · rw [klDualObj_of_not_forall_lt hβ_pos.ne' hlt]; exact le_top

private lemma bdd_inv_sub_of_gt {Z : Type*} {f : Z → ℝ} {m M η : ℝ}
    (hm : ∀ z, m ≤ f z) (hM : ∀ z, f z ≤ M) (hη : M < η) (z : Z) :
    (η - m)⁻¹ ≤ (η - f z)⁻¹ ∧ (η - f z)⁻¹ ≤ (η - M)⁻¹ :=
  ⟨inv_anti₀ (by linarith [hM z]) (by linarith [hm z]),
    inv_anti₀ (sub_pos.2 hη) (by linarith [hM z])⟩

private lemma integrable_inv_sub {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsFiniteMeasure μ] {f : Z → ℝ} (hf_meas : Measurable f) {m M η : ℝ}
    (hm : ∀ z, m ≤ f z) (hM : ∀ z, f z ≤ M) (hη : M < η) :
    Integrable (fun z ↦ (η - f z)⁻¹) μ :=
  Integrable.of_mem_Icc (η - m)⁻¹ (η - M)⁻¹ (measurable_const.sub hf_meas).inv.aemeasurable
    (.of_forall fun z ↦ bdd_inv_sub_of_gt hm hM hη z)

private noncomputable def tiltedNorm {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (f : Z → ℝ) (η : ℝ) : ℝ :=
  ∫ z, (η - f z)⁻¹ ∂μ

private lemma tiltedNorm_bounds {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] {f : Z → ℝ} (hf_meas : Measurable f) {m M η : ℝ}
    (hm : ∀ z, m ≤ f z) (hM : ∀ z, f z ≤ M) (hη : M < η) :
    (η - m)⁻¹ ≤ tiltedNorm μ f η ∧ tiltedNorm μ f η ≤ (η - M)⁻¹ := by
  have hint := integrable_inv_sub μ hf_meas hm hM hη
  dsimp only [tiltedNorm]
  exact ⟨by simpa using (integral_mono (integrable_const _) hint
      fun z ↦ (bdd_inv_sub_of_gt hm hM hη z).1),
    by simpa using (integral_mono hint (integrable_const _)
      fun z ↦ (bdd_inv_sub_of_gt hm hM hη z).2)⟩

private lemma tiltedNorm_pos {Z : Type*} [Nonempty Z] [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] {f : Z → ℝ} (hf_meas : Measurable f) {m M η : ℝ}
    (hm : ∀ z, m ≤ f z) (hM : ∀ z, f z ≤ M) (hη : M < η) : 0 < tiltedNorm μ f η := by
  have hpos : 0 < (η - m)⁻¹ := inv_pos.2
    (by linarith [sub_pos.2 hη, hm (Classical.arbitrary Z), hM (Classical.arbitrary Z)])
  exact hpos.trans_le (tiltedNorm_bounds μ hf_meas hm hM hη).1

private noncomputable def invTiltProb {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    {f : Z → ℝ} {η : ℝ} (hη : ∀ z, f z ≤ η)
    (hinv : Integrable (fun z ↦ (η - f z)⁻¹) μ) (hI_pos : 0 < ∫ z, (η - f z)⁻¹ ∂μ) :
    ProbabilityMeasure Z :=
  probWithDensity μ (hinv.const_mul (∫ z, (η - f z)⁻¹ ∂μ)⁻¹)
    (fun z ↦ mul_nonneg (inv_nonneg.2 hI_pos.le) (inv_nonneg.2 (sub_nonneg.2 (hη z))))
    (by rw [integral_const_mul]; exact inv_mul_cancel₀ hI_pos.ne')

private lemma invTiltProb_props {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] {f : Z → ℝ} (hf_meas : Measurable f) {m η : ℝ}
    (hm : ∀ z, m ≤ f z) (hη : ∀ z, f z ≤ η) (hae : ∀ᵐ z ∂μ, f z < η)
    (hinv : Integrable (fun z ↦ (η - f z)⁻¹) μ) (hlog : Integrable (fun z ↦ Real.log (η - f z)) μ)
    (hI_pos : 0 < ∫ z, (η - f z)⁻¹ ∂μ) :
    let Q := invTiltProb μ hη hinv hI_pos
    let I := ∫ z, (η - f z)⁻¹ ∂μ
    μ ≪ (Q : Measure Z) ∧ Integrable (llr μ (Q : Measure Z)) μ ∧
      klDiv μ (Q : Measure Z) ≠ ∞ ∧
      (klDiv μ (Q : Measure Z)).toReal = Real.log I + ∫ z, Real.log (η - f z) ∂μ ∧
      ∫ z, f z ∂(Q : Measure Z) = η - I⁻¹ := by
  intro Q I
  have hw_meas : Measurable (fun z ↦ ENNReal.ofReal (I⁻¹ * (η - f z)⁻¹)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.sub hf_meas).inv)
  have hw_ne0 : ∀ᵐ z ∂μ, ENNReal.ofReal (I⁻¹ * (η - f z)⁻¹) ≠ 0 := by
    filter_upwards [hae] with z hz
    exact (ENNReal.ofReal_pos.2 (mul_pos (inv_pos.2 hI_pos) (inv_pos.2 (sub_pos.2 hz)))).ne'
  have hac : μ ≪ (Q : Measure Z) := withDensity_absolutelyContinuous' hw_meas.aemeasurable hw_ne0
  have hllr : llr μ (Q : Measure Z) =ᵐ[μ] fun z ↦ Real.log I + Real.log (η - f z) := by
    filter_upwards [Measure.rnDeriv_withDensity_right μ μ hw_meas.aemeasurable hw_ne0
      (.of_forall fun _ ↦ ENNReal.ofReal_ne_top), Measure.rnDeriv_self μ, hae]
      with z hz hz1 hlt
    have hw_pos : 0 < I⁻¹ * (η - f z)⁻¹ := mul_pos (inv_pos.2 hI_pos) (inv_pos.2 (sub_pos.2 hlt))
    rw [llr, show (Q : Measure Z) = μ.withDensity (fun x ↦ ENNReal.ofReal (I⁻¹ * (η - f x)⁻¹))
        from rfl, hz, hz1, mul_one, ← ENNReal.ofReal_inv_of_pos hw_pos, mul_inv, inv_inv, inv_inv,
      ENNReal.toReal_ofReal (mul_nonneg hI_pos.le (sub_pos.2 hlt).le),
      Real.log_mul hI_pos.ne' (sub_pos.2 hlt).ne']
  have hllr_int : Integrable (llr μ (Q : Measure Z)) μ :=
    ((integrable_const (Real.log I)).add hlog).congr hllr.symm
  have hkl_eq : (klDiv μ (Q : Measure Z)).toReal = Real.log I + ∫ z, Real.log (η - f z) ∂μ := by
    rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr,
      integral_add (integrable_const _) hlog, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hf_int : Integrable f (Q : Measure Z) :=
    Integrable.of_mem_Icc m η hf_meas.aemeasurable (.of_forall fun z ↦ ⟨hm z, hη z⟩)
  have hf_eq : ∫ z, f z ∂(Q : Measure Z) = η - I⁻¹ := by
    have hsub : ∫ z, (η - f z) ∂(Q : Measure Z) = I⁻¹ := by
      change ∫ z, (η - f z) ∂(μ.withDensity fun x ↦ ENNReal.ofReal (I⁻¹ * (η - f x)⁻¹)) = I⁻¹
      rw [integral_withDensity_eq_integral_toReal_smul hw_meas (.of_forall fun _ ↦ by simp)]
      simp only [smul_eq_mul]
      have hcongr : (fun z ↦ (ENNReal.ofReal (I⁻¹ * (η - f z)⁻¹)).toReal * (η - f z)) =ᵐ[μ]
          fun _ ↦ I⁻¹ := by
        filter_upwards [hae] with z hlt
        rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.2 hI_pos.le)
          (inv_nonneg.2 (sub_nonneg.2 (hη z)))), mul_assoc,
          inv_mul_cancel₀ (sub_pos.2 hlt).ne', mul_one]
      rw [integral_congr_ae hcongr, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [integral_sub (integrable_const η) hf_int, integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hsub; linarith
  exact ⟨hac, hllr_int, klDiv_ne_top hac hllr_int, hkl_eq, hf_eq⟩

private noncomputable def klDivTiltedVal {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (f : Z → ℝ) (η : ℝ) : ℝ :=
  Real.log (tiltedNorm μ f η) + ∫ z, Real.log (η - f z) ∂μ

private lemma continuousOn_klDivTiltedVal {Z : Type*} [Nonempty Z] [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {f : Z → ℝ} (hf_meas : Measurable f) {m M : ℝ}
    (hm : ∀ z, m ≤ f z) (hM : ∀ z, f z ≤ M) :
    ContinuousOn (klDivTiltedVal μ f) (Ioi M) := by
  intro η₀ (hη₀ : M < η₀)
  let a : ℝ := (M + η₀) / 2; let b : ℝ := η₀ + 1
  have haM : M < a := by dsimp [a]; linarith
  have hmem : Icc a b ∈ 𝓝[Ioi M] η₀ :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith))
  have hg_cont : ContinuousWithinAt (tiltedNorm μ f) (Ioi M) η₀ :=
    tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ ↦ (a - M)⁻¹)
      (eventually_of_mem self_mem_nhdsWithin fun _ _ ↦
        (measurable_const.sub hf_meas).inv.aestronglyMeasurable)
      (eventually_of_mem hmem fun η hη ↦ .of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (inv_nonneg.2 (by linarith [hη.1, haM, hM z]))]
        exact inv_anti₀ (sub_pos.2 haM) (by linarith [hη.1, hM z]))
      (integrable_const _) (.of_forall fun z ↦
        ((continuousAt_id.sub continuousAt_const).inv₀
          (show η₀ - f z ≠ 0 by linarith [hM z])).continuousWithinAt)
  have hlog_cont : ContinuousWithinAt (fun η ↦ ∫ z, Real.log (η - f z) ∂μ) (Ioi M) η₀ := by
    let B : ℝ := max (abs (Real.log (a - M))) (abs (Real.log (b - m)))
    refine tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ ↦ B)
      (eventually_of_mem self_mem_nhdsWithin fun _ _ ↦
        (measurable_const.sub hf_meas).log.aestronglyMeasurable)
      (eventually_of_mem hmem fun η hη ↦ .of_forall fun z ↦ by
        have h1 : a - M ≤ η - f z := by linarith [hη.1, hM z]
        have h2 : η - f z ≤ b - m := by dsimp [b]; linarith [hη.2, hm z]
        have hl1 := Real.log_le_log (sub_pos.2 haM) h1
        have hl2 := Real.log_le_log ((sub_pos.2 haM).trans_le h1) h2
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [neg_abs_le (Real.log (a - M)),
            le_max_left (abs (Real.log (a - M))) (abs (Real.log (b - m)))],
          by linarith [le_abs_self (Real.log (b - m)),
            le_max_right (abs (Real.log (a - M))) (abs (Real.log (b - m)))]⟩)
      (integrable_const _) (.of_forall fun z ↦
        ((continuousAt_id.sub continuousAt_const).log
          (show η₀ - f z ≠ 0 by linarith [hM z])).continuousWithinAt)
  exact ((Real.continuousAt_log (tiltedNorm_pos μ hf_meas hm hM hη₀).ne').comp_continuousWithinAt
    hg_cont).add hlog_cont

private lemma exists_hi_klDivTiltedVal_lt {Z : Type*} [Nonempty Z] [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {f : Z → ℝ} (hf_meas : Measurable f) {m M : ℝ}
    (hm : ∀ z, m ≤ f z) (hM : ∀ z, f z ≤ M) (hmM : m < M) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ηHi : ℝ, M < ηHi ∧ klDivTiltedVal μ f ηHi < γ := by
  have hexp : 1 < Real.exp (γ / 2) := Real.one_lt_exp_iff.2 (by linarith)
  let δ : ℝ := (M - m) / (Real.exp (γ / 2) - 1)
  have hδ : 0 < δ := div_pos (sub_pos.2 hmM) (sub_pos.2 hexp)
  let ηHi : ℝ := M + δ + 1
  have hηHi : M < ηHi := by linarith
  refine ⟨ηHi, hηHi, ?_⟩
  have hbd := tiltedNorm_bounds μ hf_meas hm hM hηHi
  have hpos_g := tiltedNorm_pos μ hf_meas hm hM hηHi
  have hpt : ∀ z, Real.log (tiltedNorm μ f ηHi * (ηHi - f z)) ≤ γ / 2 := fun z ↦ by
    have h1 : tiltedNorm μ f ηHi * (ηHi - f z) ≤ (ηHi - M)⁻¹ * (ηHi - m) :=
      mul_le_mul hbd.2 (by linarith [hm z]) (by linarith [hM z, hηHi])
        (inv_nonneg.2 (sub_pos.2 hηHi).le)
    have h2 : (ηHi - M)⁻¹ * (ηHi - m) ≤ Real.exp (γ / 2) := by
      rw [inv_mul_le_iff₀ (sub_pos.2 hηHi)]
      have hcalc : M - m = δ * (Real.exp (γ / 2) - 1) := by
        dsimp [δ]; field_simp [(sub_pos.2 hexp).ne']
      nlinarith
    exact (Real.log_le_log (mul_pos hpos_g (by linarith [hM z])) (h1.trans h2)).trans_eq
      (Real.log_exp _)
  have hsp : (fun z ↦ Real.log (tiltedNorm μ f ηHi * (ηHi - f z))) =
      fun z ↦ Real.log (tiltedNorm μ f ηHi) + Real.log (ηHi - f z) := by
    ext z; exact Real.log_mul hpos_g.ne' (by linarith [hM z])
  have hlog_int : Integrable (fun z ↦ Real.log (tiltedNorm μ f ηHi * (ηHi - f z))) μ :=
    hsp ▸ (integrable_const _).add (integrable_log_sub μ hf_meas hm hM hηHi)
  have hint := integral_mono hlog_int (integrable_const _) hpt
  rw [hsp, integral_add (integrable_const _) (integrable_log_sub μ hf_meas hm hM hηHi),
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
  change klDivTiltedVal μ f ηHi ≤ _ at hint
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint; linarith

private lemma exists_s_pos_measure_sub_lt {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] {f : Z → ℝ} (hf_meas : Measurable f) {M : ℝ}
    (hM : ∀ z, f z ≤ M) (hE_lt : μ {z | f z = M} < 1) :
    ∃ δ > 0, 0 < μ.real {z | f z ≤ M - δ} := by
  have hE_compl_ne : μ {z | f z = M}ᶜ ≠ 0 := fun h0 ↦ hE_lt.ne (by
    have htot := measure_add_measure_compl (hf_meas (measurableSet_singleton M)) (μ := μ)
    change μ {z | f z = M} + μ {z | f z = M}ᶜ = μ univ at htot
    rwa [h0, add_zero, measure_univ] at htot)
  have hcov : {z | f z = M}ᶜ ⊆ ⋃ n : ℕ, {z | f z ≤ M - (n + 1 : ℝ)⁻¹} := fun z hz ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (lt_of_le_of_ne (hM z) hz))
    have hn' : (n + 1 : ℝ)⁻¹ < M - f z := by simpa [one_div] using hn
    exact Set.mem_iUnion.2 ⟨n, show f z ≤ M - (n + 1 : ℝ)⁻¹ by linarith⟩
  have hnot : ¬ ∀ n : ℕ, μ {z | f z ≤ M - (n + 1 : ℝ)⁻¹} = 0 :=
    fun hall ↦ hE_compl_ne (measure_mono_null hcov (measure_iUnion_null hall))
  push Not at hnot; obtain ⟨n, hn⟩ := hnot
  exact ⟨(n + 1 : ℝ)⁻¹, inv_pos.2 (by positivity), ENNReal.toReal_pos hn (measure_ne_top μ _)⟩

private lemma integral_beta_log_div {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] {f : Z → ℝ} (hf_meas : Measurable f) {m M β η : ℝ}
    (hβ : 0 < β) (hm : ∀ z, m ≤ f z) (hM : ∀ z, f z ≤ M) (hη : M < η) :
    ∫ z, β * Real.log (β / (η - f z)) ∂μ =
      β * Real.log β - β * ∫ z, Real.log (η - f z) ∂μ := by
  have hsp : (fun z ↦ β * Real.log (β / (η - f z))) =
      fun z ↦ β * Real.log β - β * Real.log (η - f z) := by
    ext z; rw [Real.log_div hβ.ne' (by linarith [hM z])]; ring
  rw [hsp, integral_sub (integrable_const _) ((integrable_log_sub μ hf_meas hm hM hη).const_mul β),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]

private lemma kl_dual_strong {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    [MeasurableSpace Z] [BorelSpace Z] {γ : ℝ≥0} (hγ : 0 < γ) (D' : ProbabilityMeasure Z)
    {f : Z → ℝ} (hf_usc : UpperSemicontinuous f) (hf_bdd : BddBelow (Set.range f)) :
    ⨅ (β : ℝ) (_ : 0 ≤ β) (η : ℝ) (_ : ∀ z, f z ≤ η), klDualObj γ f D' β η ≤
      ⨆ Q ∈ klBall γ D', ((∫ z, f z ∂(Q : Measure Z) : ℝ) : EReal) := by
  obtain ⟨zMax, hzMax⟩ := exists_max_of_usc_compact hf_usc
  obtain ⟨m, hm_lb⟩ := hf_bdd
  let M : ℝ := f zMax; have hM : ∀ z, f z ≤ M := hzMax
  have hm : ∀ z, m ≤ f z := fun z ↦ hm_lb ⟨z, rfl⟩
  have hf_meas : Measurable f := hf_usc.measurable
  let μ : Measure Z := (D' : Measure Z); let E : Set Z := {z | f z = M}
  have hE_meas : MeasurableSet E := hf_meas (measurableSet_singleton M)
  let LHS : EReal := ⨅ (β : ℝ) (_ : 0 ≤ β) (η : ℝ) (_ : ∀ z, f z ≤ η), klDualObj γ f D' β η
  let RHS : EReal := ⨆ Q ∈ klBall γ D', ((∫ z, f z ∂(Q : Measure Z) : ℝ) : EReal)
  by_cases hE1 : μ E = 1
  · have hE_null : μ Eᶜ = 0 := by
      rw [measure_compl hE_meas (measure_ne_top μ E), measure_univ, hE1, tsub_self]
    have hint : ∫ z, f z ∂μ = M := by
      rw [integral_congr_ae (show f =ᵐ[μ] fun _ ↦ M by change ∀ᵐ z ∂μ, f z = M; rwa [ae_iff]),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    change ∫ z, f z ∂(D' : Measure Z) = M at hint
    exact (iInf₂_le_of_le 0 le_rfl (iInf₂_le M hM)).trans
      (by rw [klDualObj_zero]; exact le_iSup₂_of_le D' (self_mem_klBall γ D') (by rw [hint]))
  have hE_lt : μ E < 1 :=
    lt_of_le_of_ne ((measure_mono (Set.subset_univ E)).trans_eq measure_univ) hE1
  obtain ⟨δ, hδ, hS_pos⟩ := exists_s_pos_measure_sub_lt μ hf_meas hM hE_lt
  let S : Set Z := {z | f z ≤ M - δ}
  have hmM : m < M := by
    by_contra! hMm
    by_cases hSne : S.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hSne; linarith [hm z₀, show f z₀ ≤ M - δ from hz₀]
    · rw [Set.not_nonempty_iff_eq_empty] at hSne; simp [S, hSne] at hS_pos
  obtain ⟨ηHi, hηHi, hvalHi⟩ :=
    exists_hi_klDivTiltedVal_lt μ hf_meas hm hM hmM (NNReal.coe_pos.2 hγ)
  have tilt_props (η : ℝ) (hη : M < η) := invTiltProb_props μ hf_meas hm
    (fun z ↦ (hM z).trans hη.le) (.of_forall fun z ↦ (hM z).trans_lt hη)
    (integrable_inv_sub μ hf_meas hm hM hη) (integrable_log_sub μ hf_meas hm hM hη)
    (tiltedNorm_pos μ hf_meas hm hM hη)
  have finish_ivt : ∀ {ηLo : ℝ}, M < ηLo → (γ : ℝ) < klDivTiltedVal μ f ηLo → LHS ≤ RHS := by
    intro ηLo hηLo hvalLo
    have hcont := continuousOn_klDivTiltedVal μ hf_meas hm hM
    obtain ⟨ηStar, hηStar, hvalStar⟩ :
        ∃ ηStar, M < ηStar ∧ klDivTiltedVal μ f ηStar = (γ : ℝ) := by
      rcases le_total ηLo ηHi with hle | hle
      · have hsub : Icc ηLo ηHi ⊆ Ioi M := fun _ hx ↦ hηLo.trans_le hx.1
        obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hle (hcont.mono hsub) ⟨hvalHi.le, hvalLo.le⟩
        exact ⟨x, hsub hx, hfx⟩
      · have hsub : Icc ηHi ηLo ⊆ Ioi M := fun _ hx ↦ hηHi.trans_le hx.1
        obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hle (hcont.mono hsub) ⟨hvalHi.le, hvalLo.le⟩
        exact ⟨x, hsub hx, hfx⟩
    obtain ⟨-, -, hne_top, hkl_eq, hQ_int⟩ := tilt_props ηStar hηStar
    let QStar := invTiltProb μ (fun z ↦ (hM z).trans hηStar.le)
      (integrable_inv_sub μ hf_meas hm hM hηStar) (tiltedNorm_pos μ hf_meas hm hM hηStar)
    let βStar := (tiltedNorm μ f ηStar)⁻¹
    have hβStar_pos : 0 < βStar := inv_pos.2 (tiltedNorm_pos μ hf_meas hm hM hηStar)
    have hQStar_mem : QStar ∈ klBall γ D' := by
      rw [mem_klBall_iff, ← ENNReal.ofReal_toReal hne_top]
      change ENNReal.ofReal (klDiv μ (QStar : Measure Z)).toReal ≤ (γ : ℝ≥0∞)
      rw [hkl_eq]; change ENNReal.ofReal (klDivTiltedVal μ f ηStar) ≤ (γ : ℝ≥0∞)
      rw [hvalStar, ENNReal.ofReal_coe_nnreal]
    have hobj : klDualObj γ f D' βStar ηStar =
        ((∫ z, f z ∂(QStar : Measure Z) : ℝ) : EReal) := by
      rw [klDualObj_of_forall_lt hf_usc hβStar_pos.ne' (fun z ↦ (hM z).trans_lt hηStar)]
      congr 1; rw [integral_beta_log_div μ hf_meas hβStar_pos hm hM hηStar]
      have hlogβ : Real.log βStar = -Real.log (tiltedNorm μ f ηStar) := Real.log_inv _
      change ∫ z, f z ∂(QStar : Measure Z) = ηStar - βStar at hQ_int
      have hkl_val : Real.log (tiltedNorm μ f ηStar) + ∫ z, Real.log (ηStar - f z) ∂μ = (γ : ℝ) :=
        hvalStar
      rw [hQ_int, hlogβ]; nlinarith
    exact (iInf₂_le_of_le βStar hβStar_pos.le (iInf₂_le ηStar fun z ↦ (hM z).trans hηStar.le)).trans
      (hobj ▸ le_iSup₂_of_le QStar hQStar_mem le_rfl)
  let t : ℝ := ((γ : ℝ) + 1) / μ.real S
  let C : ℝ := max 1 ((Real.exp t - 1) * μ.real S * δ⁻¹) + 1
  have hC_pos : 0 < C := by positivity
  have h_large_norm : ∀ {η : ℝ}, M < η → C ≤ tiltedNorm μ f η →
      (γ : ℝ) < klDivTiltedVal μ f η := by
    intro η hη hC_le
    let g := tiltedNorm μ f η
    have hg_pos : 0 < g := tiltedNorm_pos μ hf_meas hm hM hη
    let Q := invTiltProb μ (fun z ↦ (hM z).trans hη.le)
      (integrable_inv_sub μ hf_meas hm hM hη) hg_pos
    have hS_meas : MeasurableSet S := hf_meas measurableSet_Iic
    have hQ_S_le : (Q : Measure Z).real S ≤ μ.real S * (g⁻¹ * δ⁻¹) := by
      have hle_enn : (Q : Measure Z) S ≤ ENNReal.ofReal (g⁻¹ * δ⁻¹) * μ S := by
        change (μ.withDensity fun z ↦ ENNReal.ofReal (g⁻¹ * (η - f z)⁻¹)) S ≤ _
        rw [withDensity_apply _ hS_meas]
        refine (setLIntegral_mono' hS_meas fun z hz ↦ ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (inv_anti₀ hδ (by linarith [show f z ≤ M - δ from hz]))
            (inv_nonneg.2 hg_pos.le))).trans_eq (by simp)
      calc (Q : Measure Z).real S
          ≤ (ENNReal.ofReal (g⁻¹ * δ⁻¹) * μ S).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ S))
              hle_enn
        _ = μ.real S * (g⁻¹ * δ⁻¹) := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; change _ * μ.real S = _
            ring
    obtain ⟨-, -, hne_top, hkl_eq, -⟩ := tilt_props η hη
    have hle_real : t * μ.real S - (Real.exp t - 1) * (Q : Measure Z).real S ≤
        klDivTiltedVal μ f η := by
      have h1 := (ENNReal.ofReal_le_iff_le_toReal hne_top).1
        (TauCeti.ofReal_mul_measureReal_sub_le_klDiv (μ := μ) (ν := (Q : Measure Z)) (s := S) t)
      change (klDiv μ (Q : Measure Z)).toReal = klDivTiltedVal μ f η at hkl_eq; rwa [← hkl_eq]
    have ht_eq : t * μ.real S = (γ : ℝ) + 1 := by dsimp [t]; rw [div_mul_cancel₀ _ hS_pos.ne']
    have hsub_lt : (Real.exp t - 1) * (Q : Measure Z).real S < 1 := by
      rcases le_or_gt (Real.exp t - 1) 0 with hexp | hexp
      · have h0 : (Real.exp t - 1) * (Q : Measure Z).real S ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hexp ENNReal.toReal_nonneg
        linarith
      · have hC1 : (Real.exp t - 1) * μ.real S * δ⁻¹ < g :=
          (le_max_right (1 : ℝ) _).trans_lt (by linarith)
        exact ((mul_le_mul_of_nonneg_left hQ_S_le hexp.le).trans_eq
          (by ring : (Real.exp t - 1) * (μ.real S * (g⁻¹ * δ⁻¹)) =
            ((Real.exp t - 1) * μ.real S * δ⁻¹) * g⁻¹)).trans_lt
          ((mul_inv_lt_iff₀ hg_pos).2 (by simpa using hC1))
    linarith
  by_cases hE_pos : 0 < μ E
  · have hE_real_pos : 0 < μ.real E := ENNReal.toReal_pos hE_pos.ne' (measure_ne_top μ E)
    let ηLo : ℝ := M + μ.real E / C
    have hηLo : M < ηLo := by linarith [div_pos hE_real_pos hC_pos]
    have h_norm_ge : C ≤ tiltedNorm μ f ηLo := by
      have hset := setIntegral_le_integral (integrable_inv_sub μ hf_meas hm hM hηLo)
        (.of_forall fun z ↦ inv_nonneg.2 (by linarith [hM z])) (s := E)
      rw [setIntegral_congr_fun hE_meas fun z hz ↦ by rw [show f z = M from hz],
        setIntegral_const, smul_eq_mul] at hset
      have hcalc : μ.real E * (ηLo - M)⁻¹ = C := by
        rw [show ηLo - M = μ.real E / C by dsimp [ηLo]; ring, inv_div]; field_simp [hE_real_pos.ne']
      exact hcalc ▸ hset
    exact finish_ivt hηLo (h_large_norm hηLo h_norm_ge)
  have hE0 : μ E = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hE_pos)
  have hae_lt : ∀ᵐ z ∂μ, f z < M := by
    rw [ae_iff]; exact measure_mono_null (fun z hz ↦ le_antisymm (hM z) (not_lt.1 hz)) hE0
  let invM_enn : Z → ℝ≥0∞ := fun z ↦ (ENNReal.ofReal (M - f z))⁻¹
  let ηseq : ℕ → ℝ := fun n ↦ M + (n + 1 : ℝ)⁻¹
  have hη_gt : ∀ n, M < ηseq n := fun n ↦ by
    dsimp [ηseq]; linarith [inv_pos.2 (by positivity : 0 < (n + 1 : ℝ))]
  by_cases hI_top : ∫⁻ z, invM_enn z ∂μ = ∞
  · let F : ℕ → Z → ℝ≥0∞ := fun n z ↦ ENNReal.ofReal ((ηseq n - f z)⁻¹)
    have hF_meas : ∀ n, Measurable (F n) := fun n ↦
      ENNReal.measurable_ofReal.comp (measurable_const.sub hf_meas).inv
    have hF_mono : Monotone F := fun a b hab z ↦ ENNReal.ofReal_le_ofReal
      (inv_anti₀ (sub_pos.2 ((hM z).trans_lt (hη_gt b))) (by
        have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hab
        dsimp [ηseq]; linarith [inv_anti₀ (by positivity : (0 : ℝ) < a + 1) hab']))
    have hF_sup : (fun z ↦ ⨆ n, F n z) =ᵐ[μ] invM_enn := by
      filter_upwards [hae_lt] with z hz
      dsimp only [invM_enn]; rw [← ENNReal.ofReal_inv_of_pos (sub_pos.2 hz)]
      exact le_antisymm
        (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (inv_anti₀ (sub_pos.2 hz) (by
          dsimp [ηseq]; linarith [inv_pos.2 (by positivity : 0 < (n + 1 : ℝ))])))
        (le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (((tendsto_add_inv_nat M).sub tendsto_const_nhds).inv₀ (sub_pos.2 hz).ne'))
          (.of_forall fun n ↦ le_iSup (fun k ↦ F k z) n))
    have hsup_eq : ⨆ n, ∫⁻ z, F n z ∂μ = ∞ := by
      rw [← lintegral_iSup hF_meas hF_mono, lintegral_congr_ae hF_sup, hI_top]
    have hF_int : ∀ n, ∫⁻ z, F n z ∂μ = ENNReal.ofReal (tiltedNorm μ f (ηseq n)) := fun n ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_inv_sub μ hf_meas hm hM (hη_gt n))
        (.of_forall fun z ↦ inv_nonneg.2 (by linarith [hM z, hη_gt n]))]; rfl
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 (hsup_eq.symm ▸ ENNReal.ofReal_lt_top (r := C))
    rw [hF_int n] at hn
    exact finish_ivt (hη_gt n) (h_large_norm (hη_gt n)
      ((ENNReal.ofReal_lt_ofReal_iff (tiltedNorm_pos μ hf_meas hm hM (hη_gt n))).1 hn).le)
  have h_inv_int : Integrable (fun z ↦ (M - f z)⁻¹) μ := by
    refine ⟨(measurable_const.sub hf_meas).inv.aestronglyMeasurable, ?_⟩
    have hcongr : (fun z ↦ ‖(M - f z)⁻¹‖ₑ) =ᵐ[μ] invM_enn := by
      filter_upwards [hae_lt] with z hz
      rw [Real.eNorm_of_nonneg (inv_nonneg.2 (sub_nonneg.2 (hM z))),
        ENNReal.ofReal_inv_of_pos (sub_pos.2 hz)]
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hcongr]; exact lt_top_iff_ne_top.2 hI_top
  let I_M : ℝ := ∫ z, (M - f z)⁻¹ ∂μ
  have hI_M_pos : 0 < I_M := by
    have hle : (fun _ : Z ↦ (M - m)⁻¹) ≤ᵐ[μ] fun z ↦ (M - f z)⁻¹ := by
      filter_upwards [hae_lt] with z hz; exact inv_anti₀ (sub_pos.2 hz) (by linarith [hm z])
    have hint_m := integral_mono_ae (integrable_const _) h_inv_int hle
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_m
    exact (inv_pos.2 (sub_pos.2 hmM)).trans_le hint_m
  have hlogM_int : Integrable (fun z ↦ Real.log (M - f z)) μ := by
    refine ((integrable_const |Real.log (M - m)|).add h_inv_int).mono'
      (measurable_const.sub hf_meas).log.aestronglyMeasurable ?_
    filter_upwards [hae_lt] with z hz
    have hpos : 0 < M - f z := sub_pos.2 hz
    have hhi : Real.log (M - f z) ≤ |Real.log (M - m)| :=
      (Real.log_le_log hpos (by linarith [hm z])).trans (le_abs_self _)
    have hlo : -Real.log (M - f z) ≤ (M - f z)⁻¹ := by
      rw [← Real.log_inv]; exact (Real.log_le_sub_one_of_pos (inv_pos.2 hpos)).trans (by linarith)
    rw [Pi.add_apply, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [abs_nonneg (Real.log (M - m))], by linarith [inv_nonneg.2 hpos.le]⟩
  let Q_M := invTiltProb μ hM h_inv_int hI_M_pos
  obtain ⟨hQM_ac, hllr_M_int, hQM_ne_top, hQM_kl_eq, hf_QM_eq⟩ :=
    invTiltProb_props μ hf_meas hm hM hae_lt h_inv_int hlogM_int hI_M_pos
  have htend_log : Tendsto (fun n ↦ ∫ z, Real.log (ηseq n - f z) ∂μ) atTop
      (𝓝 (∫ z, Real.log (M - f z) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ |Real.log (M + 1 - m)| + |Real.log (M - f z)|)
      (fun _ ↦ (measurable_const.sub hf_meas).log.aestronglyMeasurable)
      ((integrable_const _).add hlogM_int.abs) (fun n ↦ ?_) ?_
    · filter_upwards [hae_lt] with z hz
      have hη_le : ηseq n ≤ M + 1 := by
        dsimp [ηseq]; linarith [inv_le_one_of_one_le₀ (by norm_cast; omega : (1 : ℝ) ≤ n + 1)]
      have h1 : Real.log (M - f z) ≤ Real.log (ηseq n - f z) :=
        Real.log_le_log (sub_pos.2 hz) (by linarith [hη_gt n])
      have h2 : Real.log (ηseq n - f z) ≤ Real.log (M + 1 - m) :=
        Real.log_le_log ((sub_pos.2 hz).trans_le (by linarith [hη_gt n]))
          (by linarith [hm z, hη_le])
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log (M - f z)), abs_nonneg (Real.log (M + 1 - m))],
        by linarith [le_abs_self (Real.log (M + 1 - m)), abs_nonneg (Real.log (M - f z))]⟩
    · filter_upwards [hae_lt] with z hz
      exact ((tendsto_add_inv_nat M).sub tendsto_const_nhds).log (sub_pos.2 hz).ne'
  by_cases h_gt_kl : (γ : ℝ) < (klDiv μ (Q_M : Measure Z)).toReal
  · have htend_norm : Tendsto (fun n ↦ tiltedNorm μ f (ηseq n)) atTop (𝓝 I_M) := by
      refine tendsto_integral_of_dominated_convergence (fun z ↦ (M - f z)⁻¹)
        (fun _ ↦ (measurable_const.sub hf_meas).inv.aestronglyMeasurable) h_inv_int
        (fun n ↦ ?_) ?_
      · filter_upwards [hae_lt] with z hz
        rw [Real.norm_of_nonneg (inv_nonneg.2 (by linarith [hM z, hη_gt n]))]
        exact inv_anti₀ (sub_pos.2 hz) (by dsimp [ηseq]; linarith [hη_gt n])
      · filter_upwards [hae_lt] with z hz
        exact ((tendsto_add_inv_nat M).sub tendsto_const_nhds).inv₀ (sub_pos.2 hz).ne'
    have htend_val : Tendsto (fun n ↦ klDivTiltedVal μ f (ηseq n)) atTop
        (𝓝 (klDiv μ (Q_M : Measure Z)).toReal) := by
      rw [hQM_kl_eq]; exact (htend_norm.log hI_M_pos.ne').add htend_log
    obtain ⟨n, hn⟩ := (htend_val.eventually (Ioi_mem_nhds h_gt_kl)).exists
    exact finish_ivt (hη_gt n) hn
  have hkl_le_γ : (klDiv μ (Q_M : Measure Z)).toReal ≤ (γ : ℝ) := not_lt.1 h_gt_kl
  let c : ℝ := Real.exp ((klDiv μ (Q_M : Measure Z)).toReal - (γ : ℝ))
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_le_one : c ≤ 1 := Real.exp_le_one_iff.2 (sub_nonpos.2 hkl_le_γ)
  let cNN : ℝ≥0 := ⟨c, hc_pos.le⟩
  have hcNN_pos : 0 < cNN := hc_pos
  have hcNN_le : cNN ≤ 1 := hc_le_one
  let QStar : ProbabilityMeasure Z :=
    ⟨cNN • (Q_M : Measure Z) + (1 - cNN) • Measure.dirac zMax, ⟨by
      simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
        ← ENNReal.coe_add, add_tsub_cancel_of_le hcNN_le, ENNReal.coe_one]⟩⟩
  have hQStar_mem : QStar ∈ klBall γ D' := by
    rw [mem_klBall_iff]
    rcases hcNN_le.eq_or_lt with hc1 | _
    · have hQeq : (QStar : Measure Z) = (Q_M : Measure Z) := by
        change cNN • (Q_M : Measure Z) + (1 - cNN) • Measure.dirac zMax = (Q_M : Measure Z)
        rw [hc1, tsub_self, zero_smul, add_zero, one_smul]
      rw [hQeq, ← ENNReal.ofReal_toReal hQM_ne_top]
      exact (ENNReal.ofReal_le_ofReal hkl_le_γ).trans_eq ENNReal.ofReal_coe_nnreal
    · let ν₁ : Measure Z := cNN • (Q_M : Measure Z)
      let ν₂ : Measure Z := (1 - cNN) • Measure.dirac zMax
      have hQM_E : (Q_M : Measure Z) E = 0 := by
        change (μ.withDensity fun z ↦ ENNReal.ofReal (I_M⁻¹ * (M - f z)⁻¹)) E = 0
        rw [withDensity_apply _ hE_meas]; exact setLIntegral_measure_zero E _ hE0
      have hmut : ν₁ ⟂ₘ ν₂ := ⟨E, hE_meas, by simp [ν₁, hQM_E], by
        simp [ν₂, Measure.dirac_apply' _ hE_meas.compl, show zMax ∈ E from rfl]⟩
      have h_ac_ν₁ : μ ≪ ν₁ := hQM_ac.smul_right (ENNReal.coe_ne_zero.2 hcNN_pos.ne')
      have h_ac_QStar : μ ≪ (QStar : Measure Z) :=
        h_ac_ν₁.trans (Measure.le_add_right le_rfl).absolutelyContinuous
      have hllr_QStar_eq : llr μ (QStar : Measure Z) =ᵐ[μ]
          fun z ↦ llr μ (Q_M : Measure Z) z - Real.log c := by
        filter_upwards [h_ac_ν₁.ae_eq (Measure.rnDeriv_add_right_of_mutuallySingular (μ := μ)
            hmut), llr_smul_nnreal_right hQM_ac cNN hcNN_pos.ne'] with z hz1 hz2
        change Real.log (μ.rnDeriv (QStar : Measure Z) z).toReal = _
        rw [show (QStar : Measure Z) = ν₁ + ν₂ from rfl, hz1]; exact hz2
      have hkl_ne_top : klDiv μ (QStar : Measure Z) ≠ ∞ :=
        klDiv_ne_top h_ac_QStar ((hllr_M_int.sub (integrable_const _)).congr hllr_QStar_eq.symm)
      have hkl_val : (klDiv μ (QStar : Measure Z)).toReal = (γ : ℝ) := by
        rw [toReal_klDiv_of_measure_eq h_ac_QStar (by simp), integral_congr_ae hllr_QStar_eq,
          integral_sub hllr_M_int (integrable_const _), integral_const, probReal_univ,
          smul_eq_mul, one_mul, ← toReal_klDiv_of_measure_eq hQM_ac (by simp)]
        dsimp [c]; rw [Real.log_exp]; ring
      rw [← ENNReal.ofReal_toReal hkl_ne_top, hkl_val, ENNReal.ofReal_coe_nnreal]
  have hf_QM_int := integrable_of_usc_bddBelow hf_usc ⟨m, hm_lb⟩ (Q_M : Measure Z)
  have hf_QStar_eq : ∫ z, f z ∂(QStar : Measure Z) = M - c * I_M⁻¹ := by
    change ∫ z, f z ∂(cNN • (Q_M : Measure Z) + (1 - cNN) • Measure.dirac zMax) = M - c * I_M⁻¹
    rw [integral_add_measure hf_QM_int.smul_measure_nnreal
        ((integrable_dirac' hf_meas.stronglyMeasurable (by simp)).smul_measure_nnreal),
      integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_dirac' f zMax hf_meas.stronglyMeasurable]
    change (cNN : ℝ) * (∫ z, f z ∂(Q_M : Measure Z)) + ((1 - cNN : ℝ≥0) : ℝ) * M = _
    have hf_QM_eq' : ∫ z, f z ∂(Q_M : Measure Z) = M - I_M⁻¹ := hf_QM_eq
    rw [hf_QM_eq', NNReal.coe_sub hcNN_le, NNReal.coe_one, show (cNN : ℝ) = c from rfl]; ring
  let βStar : ℝ := c * I_M⁻¹
  have hβStar_pos : 0 < βStar := mul_pos hc_pos (inv_pos.2 hI_M_pos)
  have htend_obj : Tendsto (fun n ↦
      ∫ z, βStar * Real.log (βStar / (ηseq n - f z)) ∂μ + ((γ : ℝ) - 1) * βStar + ηseq n)
      atTop (𝓝 (M - βStar)) := by
    simp_rw [integral_beta_log_div μ hf_meas hβStar_pos hm hM (hη_gt _)]
    have hlim_val : βStar * Real.log βStar - βStar * ∫ z, Real.log (M - f z) ∂μ +
        ((γ : ℝ) - 1) * βStar + M = M - βStar := by
      have hlogc : Real.log c = (klDiv μ (Q_M : Measure Z)).toReal - (γ : ℝ) := Real.log_exp _
      have hlogβ : Real.log βStar = Real.log c - Real.log I_M := by
        dsimp [βStar]; rw [Real.log_mul hc_pos.ne' (inv_pos.2 hI_M_pos).ne', Real.log_inv]; ring
      rw [hlogβ, hlogc, hQM_kl_eq]; ring
    rw [← hlim_val]
    exact (((tendsto_const_nhds.sub (htend_log.const_mul βStar)).add tendsto_const_nhds)).add
      (tendsto_add_inv_nat M)
  have hLHS_le : LHS ≤ ((M - βStar : ℝ) : EReal) := by
    refine ereal_le_of_forall_pos_le_add fun τ hτ ↦ ?_
    obtain ⟨n, hn⟩ :=
      (htend_obj.eventually (Iio_mem_nhds (by linarith : M - βStar < M - βStar + τ))).exists
    have hlt : ∀ z, f z < ηseq n := fun z ↦ (hM z).trans_lt (hη_gt n)
    have h1 : LHS ≤ klDualObj γ f D' βStar (ηseq n) :=
      iInf₂_le_of_le βStar hβStar_pos.le (iInf₂_le (ηseq n) fun z ↦ (hlt z).le)
    rw [klDualObj_of_forall_lt hf_usc hβStar_pos.ne' hlt] at h1
    exact h1.trans (by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; exact hn.le)
  exact hLHS_le.trans (hf_QStar_eq ▸ le_iSup₂_of_le QStar hQStar_mem le_rfl)

/-- Repaired Appendix A.5 Lemma 21: KL DRO strong duality for upper
semicontinuous, bounded-below losses on a nonempty compact Borel space. -/
theorem kl_dual_eq {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    [MeasurableSpace Z] [BorelSpace Z] {γ : ℝ≥0} (hγ : 0 < γ) (D' : ProbabilityMeasure Z)
    {f : Z → ℝ} (hf_usc : UpperSemicontinuous f) (hf_bdd : BddBelow (Set.range f)) :
    ⨆ Q ∈ klBall γ D', ((∫ z, f z ∂(Q : Measure Z) : ℝ) : EReal) =
      ⨅ (β : ℝ) (_ : 0 ≤ β) (η : ℝ) (_ : ∀ z, f z ≤ η), klDualObj γ f D' β η := by
  refine le_antisymm ?_ (kl_dual_strong hγ D' hf_usc hf_bdd)
  exact iSup₂_le fun Q hQ ↦ le_iInf₂ fun β hβ ↦ le_iInf₂ fun η hη ↦
    kl_dual_weak hf_usc hf_bdd hQ hβ hη

end KLDuality

end Papers.arxiv_2503_04315
