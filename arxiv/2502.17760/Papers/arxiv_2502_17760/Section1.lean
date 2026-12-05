module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Chen, "Probabilistic Dual Frames
   and Minimization of Dual Frame Potentials", arXiv:2502.17760,
   https://arxiv.org/abs/2502.17760, DOI: https://doi.org/10.1007/s00041-025-10227-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17760.Defs

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.TFAE

/-!
# Probabilistic Frame Characterizations, Continuous Frames, and Frame Potential Bounds

This module formalizes the foundational characterizations and bounds in the introduction and
opening remarks of Dongwei Chen, *Probabilistic Dual Frames and Minimization of Dual Frame
Potentials* (`arXiv:2502.17760`), under standard Lean axioms.

## Main declarations

- `probFrame_characterization`: equivalence of being a probabilistic frame, positive
  definiteness of the frame operator, and spanning of the support.
- `tightProbFrame_characterization`: operator characterization of tight probabilistic frames.
- `isContinuousFrame_id_of_hasProbFrameBounds`,
  `hasProbFrameBounds_map_normalize_of_isContinuousFrame`: correspondence between finite-measure
  continuous frames and probabilistic frames.
- `probFramePotential_ge`, `probFramePotential_eq_iff`, `probFramePotential_eq_iff_exists_tight`,
  `probFramePotential_eq_iff_of_ne_dirac_zero`: lower bound and tightness equality
  characterization for the probabilistic frame potential.
- `IsProbDualFrame.hasProbFrameBounds`, `IsProbDualFrame.isProbFrame`: every probabilistic dual
  frame is itself a probabilistic frame.

## Source correspondence

- Proposition 1.2 (`TAcharacterization`, `JFAA_25034FIN.tex:146-153`, `arXiv:2502.17760`):
  `probFrame_characterization`, `tightProbFrame_characterization`.
- Proposition 1.3 (`JFAA_25034FIN.tex:173-176`, `arXiv:2502.17760`):
  `isContinuousFrame_id_of_hasProbFrameBounds`,
  `hasProbFrameBounds_map_normalize_of_isContinuousFrame`.
- Section 1 probabilistic frame potential bound (`JFAA_25034FIN.tex:184-186`, `arXiv:2502.17760`):
  `probFramePotential_ge`, `probFramePotential_eq_iff`,
  `probFramePotential_eq_iff_exists_tight`, `probFramePotential_eq_iff_of_ne_dirac_zero`.
- Section 2 dual-frame frame-property remark (`JFAA_25034FIN.tex:212`, `arXiv:2502.17760`):
  `IsProbDualFrame.hasProbFrameBounds`, `IsProbDualFrame.isProbFrame`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17760

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

section FrameCharacterizations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A Borel probability measure on a finite-dimensional real inner product space is a
probabilistic frame if and only if it has finite second moment and strictly positive frame
operator, and if and only if it has finite second moment and its support spans the whole space. -/
theorem probFrame_characterization (μ : Measure E) :
    List.TFAE
      [IsProbFrame μ,
        IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧ IsStrictlyPositive (probFrameOp μ),
        IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧
          Submodule.span ℝ (Measure.support μ) = ⊤] := by
  tfae_have 1 ↔ 2 := isProbFrame_iff_isStrictlyPositive_probFrameOp
  tfae_have 1 ↔ 3 := isProbFrame_iff_span_support_eq_top
  tfae_finish

/-- A Borel probability measure is a tight probabilistic frame with bound $A > 0$ if and only if
it has finite second moment and its frame operator equals $A \cdot \mathrm{Id}$. -/
theorem tightProbFrame_characterization (A : ℝ) (μ : Measure E) :
    IsTightProbFrame A μ ↔
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧ 0 < A ∧
        probFrameOp μ = A • (1 : E →L[ℝ] E) :=
  isTightProbFrame_iff_probFrameOp_eq_smul_one

end FrameCharacterizations

section ContinuousFrameCorrespondence

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Every probabilistic frame with bounds $0 < A \le B$ makes the identity map a continuous frame
with the same bounds. -/
theorem isContinuousFrame_id_of_hasProbFrameBounds [OpensMeasurableSpace E]
    {A B : ℝ} {μ : Measure E} (hμ : HasProbFrameBounds A B μ) :
    IsContinuousFrame A B μ (id : E → E) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rw [isContinuousFrame_iff]
  refine ⟨measurable_id.aemeasurable, hμ.lower_pos, hμ.lower_le_upper, fun f ↦ ?_⟩
  exact ⟨integrable_inner_sq hμ.hasFiniteMoment f, hμ.lower_bound f, hμ.upper_bound f⟩

/-- A continuous frame on a finite measure space valued in a nontrivial space forces the total
measure to be strictly positive. -/
theorem measure_univ_toReal_pos_of_isContinuousFrame {μ : Measure Ω} [IsFiniteMeasure μ]
    [Nontrivial E] {A B : ℝ} {Ψ : Ω → E} (hΨ : IsContinuousFrame A B μ Ψ) :
    0 < (μ Set.univ).toReal := by
  rw [isContinuousFrame_iff] at hΨ
  rcases hΨ with ⟨_, hA, _, hframe⟩
  have hne : μ ≠ 0 := by
    intro hzero
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hlow := (hframe x).2.1
    rw [hzero, integral_zero_measure] at hlow
    have hpos : 0 < A * ‖x‖ ^ 2 := mul_pos hA (sq_pos_of_pos (norm_pos_iff.mpr hx))
    linarith
  have huniv_ne : μ Set.univ ≠ 0 := fun h ↦ hne (Measure.measure_univ_eq_zero.mp h)
  exact ENNReal.toReal_pos huniv_ne (measure_ne_top μ Set.univ)

/-- The pushforward of a normalized finite measure under a continuous frame is a probabilistic
frame with bounds scaled by $\mu(\Omega)^{-1}$. -/
theorem hasProbFrameBounds_map_normalize_of_isContinuousFrame {μ : Measure Ω} [IsFiniteMeasure μ]
    [Nontrivial E] [FiniteDimensional ℝ E] [BorelSpace E]
    {A B : ℝ} {Ψ : Ω → E} (hΨ : IsContinuousFrame A B μ Ψ) :
    HasProbFrameBounds (A / (μ Set.univ).toReal) (B / (μ Set.univ).toReal)
      (((μ Set.univ)⁻¹ • μ).map Ψ) := by
  have hmpos : 0 < (μ Set.univ).toReal := measure_univ_toReal_pos_of_isContinuousFrame hΨ
  rw [isContinuousFrame_iff] at hΨ
  rcases hΨ with ⟨hmeas, hA, hAB, hframe⟩
  have hm_ne_zero : μ Set.univ ≠ 0 := by
    intro h
    rw [h, ENNReal.toReal_zero] at hmpos
    exact lt_irrefl 0 hmpos
  have hm_ne_top : μ Set.univ ≠ ∞ := measure_ne_top μ Set.univ
  set μ_norm : Measure Ω := (μ Set.univ)⁻¹ • μ
  have hprob_norm : IsProbabilityMeasure μ_norm := by
    refine ⟨?_⟩
    simp only [μ_norm, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hm_ne_zero hm_ne_top
  have hmeas_norm : AEMeasurable Ψ μ_norm := hmeas.smul_measure _
  have hprob_map : IsProbabilityMeasure (μ_norm.map Ψ) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_norm).2 hprob_norm
  have hnorm_int : Integrable (fun t : Ω ↦ ‖Ψ t‖ ^ 2) μ := by
    let b := stdOrthonormalBasis ℝ E
    have hsum_int : Integrable (fun t : Ω ↦ ∑ i, ⟪b i, Ψ t⟫_ℝ ^ 2) μ := by
      classical
      have haux : ∀ s : Finset (Fin (Module.finrank ℝ E)),
          Integrable (fun t : Ω ↦ ∑ i ∈ s, ⟪b i, Ψ t⟫_ℝ ^ 2) μ := by
        intro s
        refine Finset.induction_on s (by simp) fun a t ha ih ↦ ?_
        refine ((hframe (b a)).1.add ih).congr (ae_of_all _ fun ω ↦ ?_)
        simp [Finset.sum_insert ha]
      exact haux Finset.univ
    refine hsum_int.congr (ae_of_all _ fun t ↦ ?_)
    have hparseval := b.sum_inner_mul_inner (Ψ t) (Ψ t)
    rw [real_inner_self_eq_norm_sq] at hparseval
    simpa [sq, real_inner_comm] using hparseval
  have hmom : TauCeti.HasFiniteMoment 2 (μ_norm.map Ψ) := by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by simp) (by simp) (0 : E)]
    have hed_meas : Measurable (fun y : E ↦ edist (0 : E) y ^ (2 : ℝ≥0∞).toReal) :=
      (measurable_const.edist measurable_id).pow_const _
    rw [lintegral_map' hed_meas.aemeasurable hmeas_norm]
    simp only [μ_norm, lintegral_smul_measure, smul_eq_mul, ENNReal.toReal_ofNat]
    have hcongr : ∫⁻ t, edist (0 : E) (Ψ t) ^ (2 : ℝ) ∂μ =
        ∫⁻ t, ENNReal.ofReal (‖Ψ t‖ ^ 2) ∂μ := by
      refine lintegral_congr fun t ↦ ?_
      rw [edist_dist, dist_zero_left, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hcongr]
    have hfin : ∫⁻ t, ENNReal.ofReal (‖Ψ t‖ ^ 2) ∂μ < ∞ := by
      have hhi := hnorm_int.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)] at hhi
      exact hhi
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hm_ne_zero) hfin.ne
  rw [hasProbFrameBounds_iff]
  refine ⟨hprob_map, hmom, div_pos hA hmpos, div_le_div_of_nonneg_right hAB hmpos.le, fun f ↦ ?_⟩
  have hint_eq : ∫ y, ⟪f, y⟫_ℝ ^ 2 ∂(μ_norm.map Ψ) =
      (∫ t, ⟪f, Ψ t⟫_ℝ ^ 2 ∂μ) / (μ Set.univ).toReal := by
    have hcont : Continuous (fun y : E ↦ ⟪f, y⟫_ℝ ^ 2) := (innerSL ℝ f).continuous.pow 2
    rw [integral_map hmeas_norm hcont.aestronglyMeasurable]
    simp only [μ_norm, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, div_eq_inv_mul]
  rw [hint_eq]
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hframe f).2.1 hmpos.le
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hframe f).2.2 hmpos.le

end ContinuousFrameCorrespondence

section FramePotentialBound

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A Borel probability measure with finite second moment has zero second moment if and only if
it is the Dirac mass at zero. -/
theorem secondMoment_eq_zero_iff_eq_dirac_zero [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    secondMoment μ = 0 ↔ μ = Measure.dirac 0 := by
  constructor
  · intro hzero
    rw [secondMoment_def,
      integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (integrable_norm_sq_of_hasFiniteMoment hμ)] at hzero
    have hae : ∀ᵐ x ∂μ, x = 0 := by
      filter_upwards [hzero] with x hx
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    have hcompl : μ ({(0 : E)}ᶜ) = 0 := by
      rwa [ae_iff] at hae
    ext s hs
    by_cases h0 : (0 : E) ∈ s
    · rw [Measure.dirac_apply' 0 hs, Set.indicator_of_mem h0, Pi.one_apply]
      have hsub : sᶜ ⊆ ({(0 : E)}ᶜ : Set E) := fun x hx hmem ↦
        hx (by rw [Set.mem_singleton_iff.mp hmem]; exact h0)
      have hsc : μ sᶜ = 0 := measure_mono_null hsub hcompl
      have hadd := measure_add_measure_compl (μ := μ) hs
      rw [hsc, add_zero, measure_univ] at hadd
      exact hadd
    · rw [Measure.dirac_apply' 0 hs, Set.indicator_of_notMem h0]
      have hsub : s ⊆ ({(0 : E)}ᶜ : Set E) := fun x hx hmem ↦
        h0 (by rw [← Set.mem_singleton_iff.mp hmem]; exact hx)
      exact measure_mono_null hsub hcompl
  · rintro rfl
    rw [secondMoment_def, integral_dirac]
    simp

/-- A Borel probability measure with finite second moment has strictly positive second moment if
and only if it is not the Dirac mass at zero. -/
theorem secondMoment_pos_iff_ne_dirac_zero [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    0 < secondMoment μ ↔ μ ≠ Measure.dirac 0 := by
  rw [← not_iff_not, not_lt, not_not, le_iff_eq_or_lt]
  constructor
  · rintro (h0 | hneg)
    · exact (secondMoment_eq_zero_iff_eq_dirac_zero hμ).mp h0
    · linarith [secondMoment_nonneg μ]
  · intro hdir
    left
    exact (secondMoment_eq_zero_iff_eq_dirac_zero hμ).mpr hdir

variable [InnerProductSpace ℝ E]

/-- Elementary variance identity on `Fin n`: twice $n \sum \lambda_i^2 - (\sum \lambda_i)^2$
equals $\sum_{i,j} (\lambda_i - \lambda_j)^2$. -/
private theorem sum_sq_sub_eq_two_mul_fin {n : ℕ} (lam : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (lam i - lam j) ^ 2 =
      2 * ((n : ℝ) * ∑ i : Fin n, lam i ^ 2 - (∑ i : Fin n, lam i) ^ 2) := by
  have h1 : ∀ i : Fin n, ∑ j : Fin n, (lam i - lam j) ^ 2 =
      (n : ℝ) * lam i ^ 2 - 2 * (lam i * (∑ j : Fin n, lam j)) + ∑ j : Fin n, lam j ^ 2 := by
    intro i
    have hexp : ∀ j : Fin n, (lam i - lam j) ^ 2 =
        lam i ^ 2 - 2 * (lam i * lam j) + lam j ^ 2 := fun j ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- The probabilistic frame potential of $\mu$ equals the sum of squares of the eigenvalues of
`probFrameOp μ`. -/
private theorem probDualFramePotential_self_eq_sum_eigenvalues_sq [FiniteDimensional ℝ E]
    [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    probDualFramePotential μ μ =
      ∑ i : Fin (Module.finrank ℝ E),
        ((isSelfAdjoint_probFrameOp μ).isSymmetric.eigenvalues rfl i) ^ 2 := by
  set hsym := (isSelfAdjoint_probFrameOp μ).isSymmetric
  set b := hsym.eigenvectorBasis rfl
  set lam := hsym.eigenvalues rfl
  rw [probDualFramePotential_eq_integral_inner_probFrameOp hμ]
  have hpoint : ∀ y : E, ⟪y, probFrameOp μ y⟫_ℝ = ∑ i, lam i * ⟪b i, y⟫_ℝ ^ 2 := by
    intro y
    have hparseval := b.sum_inner_mul_inner y (probFrameOp μ y)
    rw [← hparseval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heig : probFrameOp μ (b i) = lam i • b i := hsym.apply_eigenvectorBasis rfl i
    have hsym_eq : ⟪probFrameOp μ (b i), y⟫_ℝ = ⟪b i, probFrameOp μ y⟫_ℝ := hsym (b i) y
    have hinner : ⟪b i, probFrameOp μ y⟫_ℝ = lam i * ⟪b i, y⟫_ℝ := by
      rw [← hsym_eq, heig, inner_smul_left, RCLike.conj_to_real]
    rw [hinner, real_inner_comm y (b i)]
    ring
  simp_rw [hpoint]
  have hsum_int : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      Integrable (fun y : E ↦ ∑ i ∈ s, lam i * ⟪b i, y⟫_ℝ ^ 2) μ ∧
        ∫ y : E, ∑ i ∈ s, lam i * ⟪b i, y⟫_ℝ ^ 2 ∂μ =
          ∑ i ∈ s, ∫ y : E, lam i * ⟪b i, y⟫_ℝ ^ 2 ∂μ := by
    classical
    intro s
    refine Finset.induction_on s ⟨by simp, by simp⟩ fun a t ha ih ↦ ?_
    have ha_int : Integrable (fun y : E ↦ lam a * ⟪b a, y⟫_ℝ ^ 2) μ :=
      (integrable_inner_sq hμ (b a)).const_mul (lam a)
    refine ⟨?_, ?_⟩
    · refine (ha_int.add ih.1).congr (ae_of_all _ fun y ↦ ?_)
      simp [Finset.sum_insert ha]
    · simp_rw [Finset.sum_insert ha]
      rw [integral_add ha_int ih.1, ih.2]
  rw [(hsum_int Finset.univ).2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heig : probFrameOp μ (b i) = lam i • b i := hsym.apply_eigenvectorBasis rfl i
  rw [integral_const_mul, ← inner_probFrameOp_self hμ (b i), heig, inner_smul_right,
    real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one, sq]

/-- Lower bound for the probabilistic frame potential:
$\mathrm{PFP}(\mu) \ge M_2(\mu)^2 / \dim(E)$ for any probability measure with finite second
moment on a nontrivial finite-dimensional inner product space. -/
theorem probFramePotential_ge [Nontrivial E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    secondMoment μ ^ 2 / (Module.finrank ℝ E : ℝ) ≤ probDualFramePotential μ μ := by
  set n := Module.finrank ℝ E
  set hsym := (isSelfAdjoint_probFrameOp μ).isSymmetric
  set lam := hsym.eigenvalues rfl
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hpfp : probDualFramePotential μ μ = ∑ i : Fin n, lam i ^ 2 :=
    probDualFramePotential_self_eq_sum_eigenvalues_sq hμ
  have hm2 : secondMoment μ = ∑ i : Fin n, lam i := by
    rw [secondMoment_eq_trace_probFrameOp hμ,
      ContinuousLinearMap.trace_toLinearMap_eq_sum_eigenvalues (isSelfAdjoint_probFrameOp μ) rfl]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rfl
  rw [hpfp, hm2, div_le_iff₀ hn]
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (lam i - lam j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [sum_sq_sub_eq_two_mul_fin lam] at hnonneg
  linarith

/-- Equality in the probabilistic frame potential lower bound holds (for a probability measure
with positive second moment) if and only if the measure is a tight probabilistic frame with
bound $M_2(\mu) / \dim(E)$. -/
theorem probFramePotential_eq_iff [Nontrivial E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hpos : 0 < secondMoment μ) :
    probDualFramePotential μ μ = secondMoment μ ^ 2 / (Module.finrank ℝ E : ℝ) ↔
      IsTightProbFrame (secondMoment μ / (Module.finrank ℝ E : ℝ)) μ := by
  set n := Module.finrank ℝ E
  set hsym := (isSelfAdjoint_probFrameOp μ).isSymmetric
  set b := hsym.eigenvectorBasis rfl
  set lam := hsym.eigenvalues rfl
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hpfp : probDualFramePotential μ μ = ∑ i : Fin n, lam i ^ 2 :=
    probDualFramePotential_self_eq_sum_eigenvalues_sq hμ
  have hm2 : secondMoment μ = ∑ i : Fin n, lam i := by
    rw [secondMoment_eq_trace_probFrameOp hμ,
      ContinuousLinearMap.trace_toLinearMap_eq_sum_eigenvalues (isSelfAdjoint_probFrameOp μ) rfl]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rfl
  rw [tightProbFrame_characterization]
  constructor
  · intro heq
    refine ⟨inferInstance, hμ, div_pos hpos hn, ?_⟩
    rw [hpfp, hm2] at heq
    have hdiff : ∑ i : Fin n, ∑ j : Fin n, (lam i - lam j) ^ 2 = 0 := by
      rw [sum_sq_sub_eq_two_mul_fin lam]
      have hmul : (n : ℝ) * ∑ i : Fin n, lam i ^ 2 = (∑ i : Fin n, lam i) ^ 2 := by
        rw [heq, mul_div_cancel₀ _ hn.ne']
      linarith
    have hconst : ∀ i j : Fin n, lam i = lam j := by
      intro i j
      have hi : ∑ k : Fin n, (lam i - lam k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _)).mp
          hdiff i (Finset.mem_univ i)
      have hij : (lam i - lam j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp hi j (Finset.mem_univ j)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij)
    have hval : ∀ i : Fin n, lam i = secondMoment μ / (n : ℝ) := by
      intro i
      have hsum : ∑ j : Fin n, lam j = (n : ℝ) * lam i := by
        calc
          ∑ j : Fin n, lam j = ∑ _j : Fin n, lam i :=
            Finset.sum_congr rfl fun j _ ↦ hconst j i
          _ = (n : ℝ) * lam i := by simp [nsmul_eq_mul]
      rw [hm2, hsum, mul_div_cancel_left₀ _ hn.ne']
    ext v
    have hv : v = ∑ i : Fin n, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
    conv_lhs => rw [hv]
    rw [map_sum]
    simp_rw [map_smul]
    have hbasis : ∀ i : Fin n, probFrameOp μ (b i) = (secondMoment μ / (n : ℝ)) • b i := by
      intro i
      have h1 : probFrameOp μ (b i) = lam i • b i := hsym.apply_eigenvectorBasis rfl i
      rw [h1, hval i]
    simp_rw [hbasis, smul_comm _ (secondMoment μ / (n : ℝ)), ← Finset.smul_sum, ← hv]
    rw [smul_apply, one_apply_eq_self]
  · rintro ⟨_, _, _, hS⟩
    have hval : ∀ i : Fin n, lam i = secondMoment μ / (n : ℝ) := by
      intro i
      have h1 : probFrameOp μ (b i) = lam i • b i := hsym.apply_eigenvectorBasis rfl i
      have h2 : probFrameOp μ (b i) = (secondMoment μ / (n : ℝ)) • b i := by
        rw [hS, smul_apply, one_apply_eq_self]
      have h3 : (lam i - secondMoment μ / (n : ℝ)) • b i = 0 := by
        rw [sub_smul, ← h1, ← h2, sub_self]
      have hbi : b i ≠ 0 := b.orthonormal.ne_zero i
      exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hbi)
    rw [hpfp]
    simp_rw [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn.ne']

/-- For a probability measure with positive second moment, equality in the probabilistic frame
potential lower bound holds if and only if the measure is a tight probabilistic frame. -/
theorem probFramePotential_eq_iff_exists_tight [Nontrivial E] [FiniteDimensional ℝ E]
    [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hpos : 0 < secondMoment μ) :
    probDualFramePotential μ μ = secondMoment μ ^ 2 / (Module.finrank ℝ E : ℝ) ↔
      ∃ A : ℝ, IsTightProbFrame A μ := by
  rw [probFramePotential_eq_iff hμ hpos]
  constructor
  · intro h
    exact ⟨secondMoment μ / (Module.finrank ℝ E : ℝ), h⟩
  · rintro ⟨A, hA⟩
    have hn : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    have hm2 : secondMoment μ = (Module.finrank ℝ E : ℝ) * A := by
      rw [secondMoment_def]
      exact hA.integral_norm_sq_eq
    have hAeq : A = secondMoment μ / (Module.finrank ℝ E : ℝ) := by
      rw [hm2, mul_div_cancel_left₀ _ hn.ne']
    rwa [← hAeq]

/-- For a probability measure $\mu \neq \delta_0$ with finite second moment, equality in the
probabilistic frame potential lower bound holds if and only if $\mu$ is a tight probabilistic
frame. -/
theorem probFramePotential_eq_iff_of_ne_dirac_zero [Nontrivial E] [FiniteDimensional ℝ E]
    [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hne : μ ≠ Measure.dirac 0) :
    probDualFramePotential μ μ = secondMoment μ ^ 2 / (Module.finrank ℝ E : ℝ) ↔
      ∃ A : ℝ, IsTightProbFrame A μ :=
  probFramePotential_eq_iff_exists_tight hμ ((secondMoment_pos_iff_ne_dirac_zero hμ).mpr hne)

end FramePotentialBound

section DualFrameIsProbFrame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Every probabilistic dual frame $\nu$ of a probabilistic frame $\mu$ with frame bounds
$0 < A \le B$ on a nontrivial finite-dimensional space has probabilistic frame bounds
$B^{-1}$ and $M_2(\nu)$. -/
theorem IsProbDualFrame.hasProbFrameBounds [Nontrivial E] [FiniteDimensional ℝ E] [BorelSpace E]
    {A B : ℝ} {μ ν : Measure E} (hdual : IsProbDualFrame μ ν)
    (hμ : HasProbFrameBounds A B μ) :
    HasProbFrameBounds B⁻¹ (secondMoment ν) ν := by
  rw [isProbDualFrame_iff] at hdual
  rcases hdual with ⟨γ, hγ⟩
  have hprob_μ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hprob_ν : IsProbabilityMeasure ν := hγ.isProbabilityMeasure_right
  have hmom_μ : TauCeti.HasFiniteMoment 2 μ := hμ.hasFiniteMoment
  have hmom_ν : TauCeti.HasFiniteMoment 2 ν := hγ.hasFiniteMoment_right
  have hcoup : TauCeti.IsCoupling γ μ ν := hγ.isCoupling
  have hlow_all : ∀ f : E, B⁻¹ * ‖f‖ ^ 2 ≤ ∫ y, ⟪f, y⟫_ℝ ^ 2 ∂ν := by
    intro f
    by_cases hf : f = 0
    · subst hf
      simp
    · have hfpos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
      have hint1 : Integrable (fun p : E × E ↦ ⟪p.1, f⟫_ℝ ^ 2) γ := by
        have h1 : Integrable (fun x : E ↦ ⟪f, x⟫_ℝ ^ 2) μ := integrable_inner_sq hmom_μ f
        rw [← hcoup.fst_eq] at h1
        refine (h1.comp_measurable measurable_fst).congr (ae_of_all _ fun p ↦ ?_)
        simp [real_inner_comm]
      have hint2 : Integrable (fun p : E × E ↦ ⟪p.2, f⟫_ℝ ^ 2) γ := by
        have h2 : Integrable (fun y : E ↦ ⟪f, y⟫_ℝ ^ 2) ν := integrable_inner_sq hmom_ν f
        rw [← hcoup.snd_eq] at h2
        refine (h2.comp_measurable measurable_snd).congr (ae_of_all _ fun p ↦ ?_)
        simp [real_inner_comm]
      have hint12 : Integrable (fun p : E × E ↦ ⟪p.1, f⟫_ℝ * ⟪p.2, f⟫_ℝ) γ :=
        integrable_inner_mul_inner_of_isCoupling hmom_μ hmom_ν hcoup f f
      set a : ℝ := ∫ x, ⟪f, x⟫_ℝ ^ 2 ∂μ
      set c : ℝ := ∫ y, ⟪f, y⟫_ℝ ^ 2 ∂ν
      have ha_eq : ∫ p : E × E, ⟪p.1, f⟫_ℝ ^ 2 ∂γ = a := by
        have hcont : Continuous (fun x : E ↦ ⟪x, f⟫_ℝ ^ 2) :=
          (continuous_inner.comp (continuous_id.prodMk continuous_const)).pow 2
        have hm : ∫ y, ⟪y, f⟫_ℝ ^ 2 ∂γ.fst = ∫ p : E × E, ⟪p.1, f⟫_ℝ ^ 2 ∂γ :=
          integral_map (μ := γ) (measurable_fst (α := E) (β := E)).aemeasurable
            hcont.aestronglyMeasurable
        rw [hcoup.fst_eq] at hm
        calc
          ∫ p : E × E, ⟪p.1, f⟫_ℝ ^ 2 ∂γ = ∫ x, ⟪x, f⟫_ℝ ^ 2 ∂μ := hm.symm
          _ = a := by simp_rw [real_inner_comm]; rfl
      have hc_eq : ∫ p : E × E, ⟪p.2, f⟫_ℝ ^ 2 ∂γ = c := by
        have hcont : Continuous (fun y : E ↦ ⟪y, f⟫_ℝ ^ 2) :=
          (continuous_inner.comp (continuous_id.prodMk continuous_const)).pow 2
        have hm : ∫ y, ⟪y, f⟫_ℝ ^ 2 ∂γ.snd = ∫ p : E × E, ⟪p.2, f⟫_ℝ ^ 2 ∂γ :=
          integral_map (μ := γ) (measurable_snd (α := E) (β := E)).aemeasurable
            hcont.aestronglyMeasurable
        rw [hcoup.snd_eq] at hm
        calc
          ∫ p : E × E, ⟪p.2, f⟫_ℝ ^ 2 ∂γ = ∫ y, ⟪y, f⟫_ℝ ^ 2 ∂ν := hm.symm
          _ = c := by simp_rw [real_inner_comm]; rfl
      have hb_eq : ∫ p : E × E, ⟪p.1, f⟫_ℝ * ⟪p.2, f⟫_ℝ ∂γ = ‖f‖ ^ 2 := by
        rw [← inner_crossFrameOp_right hmom_μ hmom_ν hcoup f f, hγ.crossFrameOp_eq_one,
          one_apply_eq_self, real_inner_self_eq_norm_sq]
      have ha_pos : 0 < a := lt_of_lt_of_le (mul_pos hμ.lower_pos hfpos) (hμ.lower_bound f)
      have ha_le : a ≤ B * ‖f‖ ^ 2 := hμ.upper_bound f
      let t : ℝ := ‖f‖ ^ 2 / a
      have hquad : 0 ≤ ∫ p : E × E, (t * ⟪p.1, f⟫_ℝ - ⟪p.2, f⟫_ℝ) ^ 2 ∂γ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∀ p : E × E, (t * ⟪p.1, f⟫_ℝ - ⟪p.2, f⟫_ℝ) ^ 2 =
          t ^ 2 * ⟪p.1, f⟫_ℝ ^ 2 - 2 * t * (⟪p.1, f⟫_ℝ * ⟪p.2, f⟫_ℝ) + ⟪p.2, f⟫_ℝ ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hexp] at hquad
      have hsub_int : Integrable
          (fun p : E × E ↦ t ^ 2 * ⟪p.1, f⟫_ℝ ^ 2 - 2 * t * (⟪p.1, f⟫_ℝ * ⟪p.2, f⟫_ℝ)) γ :=
        (hint1.const_mul (t ^ 2)).sub (hint12.const_mul (2 * t))
      rw [integral_add hsub_int hint2,
        integral_sub (hint1.const_mul (t ^ 2)) (hint12.const_mul (2 * t)),
        integral_const_mul, integral_const_mul, ha_eq, hb_eq, hc_eq] at hquad
      have hcs : (‖f‖ ^ 2) ^ 2 ≤ a * c := by
        have hmul := mul_nonneg ha_pos.le hquad
        have hsimp : a * (t ^ 2 * a - 2 * t * ‖f‖ ^ 2 + c) = a * c - (‖f‖ ^ 2) ^ 2 := by
          dsimp only [t]
          field_simp [ha_pos.ne']
          ring
        linarith
      have hc_nonneg : 0 ≤ c := integral_nonneg fun _ ↦ sq_nonneg _
      have hle_bc : (‖f‖ ^ 2) ^ 2 ≤ (B * ‖f‖ ^ 2) * c :=
        le_trans hcs (mul_le_mul_of_nonneg_right ha_le hc_nonneg)
      have hBpos : 0 < B := hμ.upper_pos
      rw [inv_mul_eq_div, div_le_iff₀ hBpos]
      nlinarith
  have hle_bounds : B⁻¹ ≤ secondMoment ν := by
    obtain ⟨f, hf⟩ := exists_ne (0 : E)
    have hfpos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
    have h1 := hlow_all f
    have h2 := integral_inner_sq_le_secondMoment_mul hmom_ν f
    nlinarith
  rw [hasProbFrameBounds_iff]
  exact ⟨hprob_ν, hmom_ν, inv_pos.mpr hμ.upper_pos, hle_bounds,
    fun f ↦ ⟨hlow_all f, integral_inner_sq_le_secondMoment_mul hmom_ν f⟩⟩

/-- Every probabilistic dual frame of a probabilistic frame is itself a probabilistic frame. -/
theorem IsProbDualFrame.isProbFrame [FiniteDimensional ℝ E] [BorelSpace E]
    {μ ν : Measure E} (hdual : IsProbDualFrame μ ν) :
    IsProbFrame ν := by
  rw [isProbDualFrame_iff] at hdual
  rcases hdual with ⟨γ, hγ⟩
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [isProbFrame_iff]
    refine ⟨1, 1, ?_⟩
    rw [hasProbFrameBounds_iff]
    refine ⟨hγ.isProbabilityMeasure_right, hγ.hasFiniteMoment_right, one_pos, le_rfl, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    simp
  · have hμ := hγ.isProbFrame
    rw [isProbFrame_iff] at hμ
    rcases hμ with ⟨A, B, hAB⟩
    exact (hγ.isProbDualFrame.hasProbFrameBounds hAB).isProbFrame

end DualFrameIsProbFrame

end Papers.arxiv_2502_17760
