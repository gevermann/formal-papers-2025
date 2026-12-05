/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Francesca Cavallini,
   Svetlana Dubinkina, Gabriel J. Lord, "Neural Field Equations with random data",
   arXiv:2505.16343, https://arxiv.org/abs/2505.16343. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16343.ProjectedRegularity

import Mathlib.MeasureTheory.Function.LpSeminorm.Trim

/-!
# Spatially-Projected Sub-`σ`-Algebra Measurability (`cor:subSigma_Pn`)

Formalizes Corollary `cor:subSigma_Pn` from Section 6 of *Neural Field Equations with random data*
(`arXiv:2505.16343`, `manuscript.tex:3019-3026`) under standard Lean axioms across both the linear
(`L = 1`) and nonlinear (`L = 0`) neural field models, producing a `prodSubSigma`-measurable
`C¹(J, X_n)`-valued representative coinciding a.e. with every solution of `eq:NRNFOp_Pn`.

## Main declarations

* `Papers.arxiv_2505_16343.subSigma_proj_linear_of_aestronglyMeasurable`,
  `Papers.arxiv_2505_16343.subSigma_proj_nonlinear_of_aestronglyMeasurable`.
* `Papers.arxiv_2505_16343.subSigma_proj_linear_of_aemeasurable`,
  `Papers.arxiv_2505_16343.subSigma_proj_nonlinear_of_aemeasurable`.
* `Papers.arxiv_2505_16343.subSigma_proj_linear`,
  `Papers.arxiv_2505_16343.subSigma_proj_nonlinear`.

## Source correspondence

* `cor:subSigma_Pn` (`manuscript.tex:3019-3026`): `subSigma_proj_linear`,
  `subSigma_proj_nonlinear`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_16343

universe u

section ProjectedSubSigma

private theorem isProbabilityMeasure_trim {Ω : Type*} {G m : MeasurableSpace Ω}
    (μ : @Measure Ω m) [@IsProbabilityMeasure Ω m μ] (hm : G ≤ m) :
    @IsProbabilityMeasure Ω G (μ.trim hm) :=
  ⟨by rw [@trim_measurableSet_eq Ω G m μ Set.univ hm (@MeasurableSet.univ Ω G), measure_univ]⟩

private theorem aestronglyMeasurable_of_aemeasurable_borel
    {Ω Y : Type*} (G : MeasurableSpace Ω) [TopologicalSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y]
    {μ : @Measure Ω G} {u : Ω → Y} (hu : @AEMeasurable Ω Y (borel Y) G u μ) :
    AEStronglyMeasurable[G] u μ := by
  let _ : MeasurableSpace Y := borel Y; have _ : BorelSpace Y := ⟨rfl⟩
  exact hu.aestronglyMeasurable

private theorem aestronglyMeasurable_of_measurable_borel
    {Ω Y : Type*} (G : MeasurableSpace Ω) [TopologicalSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y]
    {μ : @Measure Ω G} {u : Ω → Y} (hu : @Measurable Ω Y G (borel Y) u) :
    AEStronglyMeasurable[G] u μ := by
  let _ : MeasurableSpace Y := borel Y; have _ : BorelSpace Y := ⟨rfl⟩
  exact hu.aestronglyMeasurable

/-- **`cor:subSigma_Pn` (part 1, linear case, strong measurability form)**: under sub-`σ`-algebra
measurability of `w`, `g`, `v`, `nrnfProjSol` is strongly measurable and `L^p` for `prodSubSigma`
on the trimmed product measure (both in `C¹(J, X)` and `C¹(J, X_n)`), and agrees a.e. with a
`prodSubSigma`-measurable `C¹(J, X_n)`-valued representative `u₀`. -/
theorem subSigma_proj_linear_of_aestronglyMeasurable
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    (Gw : MeasurableSpace Ωw) (Gg : MeasurableSpace Ωg) (Gv : MeasurableSpace Ωv)
    [mw : MeasurableSpace Ωw] [mf : MeasurableSpace Ωf]
    [mg : MeasurableSpace Ωg] [mv : MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (hmw : Gw ≤ mw) (hmg : Gg ≤ mg) (hmv : Gv ≤ mv)
    (Xn : Submodule ℝ (PhaseSpace D c)) {P : PhaseSpace D c →L[ℝ] PhaseSpace D c}
    (hP_mem : ∀ x, P x ∈ Xn) (hP_idem : P.comp P = P)
    {w : Ωw → KernelSpace D c} (f : Ωf → BoundedContDiffOne)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hw : MemLp w ∞ μw) (hg : MemLp g p μg) (hv : MemLp v p μv)
    (hw_sub : AEStronglyMeasurable[Gw] w (μw.trim hmw))
    (hg_sub : AEStronglyMeasurable[Gg] g (μg.trim hmg))
    (hv_sub : AEStronglyMeasurable[Gv] v (μv.trim hmv)) :
    @IsStrongRandomVariable (EventOmega .linear Ωw Ωf Ωg Ωv)
        (ContDiffOneIcc T hT (PhaseSpace D c)) (prodSubSigma .linear Gw mf Gg Gv) _
        ((eventMeasure .linear μw μf μg μv).trim (prodSubSigma_le .linear hmw le_rfl hmg hmv))
        (nrnfProjSol hT .linear c P w f g v) ∧
    MemLp (m0 := prodSubSigma .linear Gw mf Gg Gv) (nrnfProjSol hT .linear c P w f g v) p
        ((eventMeasure .linear μw μf μg μv).trim (prodSubSigma_le .linear hmw le_rfl hmg hmv)) ∧
    MemLp (m0 := prodSubSigma .linear Gw mf Gg Gv)
        (fun ω ↦ projC1Sub hT Xn P hP_mem (nrnfProjSol hT .linear c P w f g v ω)) p
        ((eventMeasure .linear μw μf μg μv).trim (prodSubSigma_le .linear hmw le_rfl hmg hmv)) ∧
    ∃ u₀ : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      @Measurable (EventOmega .linear Ωw Ωf Ωg Ωv) (ContDiffOneIcc T hT (PhaseSpace D c))
          (prodSubSigma .linear Gw mf Gg Gv) _ u₀ ∧
      (∀ ω (t : Set.Icc (0 : ℝ) T), u₀ ω t ∈ Xn ∧ (u₀ ω).derivFun t ∈ Xn) ∧
      u₀ =ᵐ[(eventMeasure .linear μw μf μg μv).trim
          (prodSubSigma_le .linear hmw le_rfl hmg hmv)]
        nrnfProjSol hT .linear c P w f g v ∧
      u₀ =ᵐ[eventMeasure .linear μw μf μg μv] nrnfProjSol hT .linear c P w f g v ∧
      ∀ u : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
        IsNRNFProjSolution hT .linear c μw μf μg μv P w f g v u →
        u =ᵐ[eventMeasure .linear μw μf μg μv] u₀ := by
  have hpw := isProbabilityMeasure_trim μw hmw
  have hpf := isProbabilityMeasure_trim μf (le_rfl : mf ≤ mf)
  have hpg := isProbabilityMeasure_trim μg hmg
  have hpv := isProbabilityMeasure_trim μv hmv
  have hw_trim : MemLp (m0 := Gw) w ∞ (μw.trim hmw) := by
    rw [memLp_iff, eLpNorm_trim_ae hmw hw_sub]; exact hw
  have hg_trim : MemLp (m0 := Gg) g p (μg.trim hmg) := by
    rw [memLp_iff, eLpNorm_trim_ae hmg hg_sub]; exact hg
  have hv_trim : MemLp (m0 := Gv) v p (μv.trim hmv) := by
    rw [memLp_iff, eLpNorm_trim_ae hmv hv_sub]; exact hv
  have hreg := @lpRegularity_proj_linear d D _ T hT c Ωw Ωf Ωg Ωv Gw mf Gg Gv
    (μw.trim hmw) (μf.trim le_rfl) (μg.trim hmg) (μv.trim hmv)
    hpw hpf hpg hpv Xn P hP_mem hP_idem w f g v p hp1 hptop hw_trim hg_trim hv_trim
  have hevent := eventMeasure_trim_eq .linear μw μf μg μv hmw le_rfl hmg hmv
  have hmem_trim : MemLp (m0 := prodSubSigma .linear Gw mf Gg Gv)
      (nrnfProjSol hT .linear c P w f g v) p
      ((eventMeasure .linear μw μf μg μv).trim (prodSubSigma_le .linear hmw le_rfl hmg hmv)) := by
    rw [memLp_iff, hevent]; exact hreg.1
  have hmem_sub_trim : MemLp (m0 := prodSubSigma .linear Gw mf Gg Gv)
      (fun ω ↦ projC1Sub hT Xn P hP_mem (nrnfProjSol hT .linear c P w f g v ω)) p
      ((eventMeasure .linear μw μf μg μv).trim (prodSubSigma_le .linear hmw le_rfl hmg hmv)) :=
    (projC1Sub hT Xn P hP_mem).comp_memLp' hmem_trim
  have hstrong_trim : @IsStrongRandomVariable (EventOmega .linear Ωw Ωf Ωg Ωv)
      (ContDiffOneIcc T hT (PhaseSpace D c)) (prodSubSigma .linear Gw mf Gg Gv) _
      ((eventMeasure .linear μw μf μg μv).trim (prodSubSigma_le .linear hmw le_rfl hmg hmv))
      (nrnfProjSol hT .linear c P w f g v) := hmem_trim.aestronglyMeasurable
  obtain ⟨u₀_raw, hu₀_raw_meas, hu₀_raw_ae⟩ :=
    (@isStrongRandomVariable_iff_ae_isRandomVariable
      (EventOmega .linear Ωw Ωf Ωg Ωv) (ContDiffOneIcc T hT (PhaseSpace D c))
      (prodSubSigma .linear Gw mf Gg Gv) _ _ _ _ _
      ((eventMeasure .linear μw μf μg μv).trim (prodSubSigma_le .linear hmw le_rfl hmg hmv))
      (nrnfProjSol hT .linear c P w f g v)).mp hstrong_trim
  let u₀ : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c) :=
    fun ω ↦ projC1 hT P (u₀_raw ω)
  have hu₀_meas : @Measurable (EventOmega .linear Ωw Ωf Ωg Ωv)
      (ContDiffOneIcc T hT (PhaseSpace D c)) (prodSubSigma .linear Gw mf Gg Gv) _ u₀ :=
    (projC1 hT P).continuous.measurable.comp hu₀_raw_meas
  have hu₀_ae_trim : u₀ =ᵐ[(eventMeasure .linear μw μf μg μv).trim
      (prodSubSigma_le .linear hmw le_rfl hmg hmv)] nrnfProjSol hT .linear c P w f g v := by
    filter_upwards [hu₀_raw_ae] with ω hω
    change projC1 hT P (u₀_raw ω) = nrnfProjSol hT .linear c P w f g v ω
    rw [← hω, projC1_nrnfProjSol_eq_self hT .linear c hP_idem w f g v ω]
  have hu₀_ae_amb : u₀ =ᵐ[eventMeasure .linear μw μf μg μv] nrnfProjSol hT .linear c P w f g v :=
    ae_of_ae_trim (prodSubSigma_le .linear hmw le_rfl hmg hmv) hu₀_ae_trim
  refine ⟨hstrong_trim, hmem_trim, hmem_sub_trim, u₀, hu₀_meas, fun ω t ↦ ?_,
    hu₀_ae_trim, hu₀_ae_amb, fun u hu ↦
    (nrnfProjSol_ae_unique hT .linear c μw μf μg μv P hu).trans hu₀_ae_amb.symm⟩
  rw [show u₀ ω t = P (u₀_raw ω t) from projC1_apply hT P (u₀_raw ω) t,
    show (u₀ ω).derivFun t = P ((u₀_raw ω).derivFun t) from
      DFunLike.congr_fun (derivFun_projC1 hT P (u₀_raw ω)) t]
  exact ⟨hP_mem _, hP_mem _⟩

/-- **`cor:subSigma_Pn` (part 2, nonlinear case, strong/a.e.-measurability form)**. -/
theorem subSigma_proj_nonlinear_of_aestronglyMeasurable
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    (Gw : MeasurableSpace Ωw) (Gf : MeasurableSpace Ωf)
    (Gg : MeasurableSpace Ωg) (Gv : MeasurableSpace Ωv)
    [mw : MeasurableSpace Ωw] [mf : MeasurableSpace Ωf]
    [mg : MeasurableSpace Ωg] [mv : MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (hmw : Gw ≤ mw) (hmf : Gf ≤ mf) (hmg : Gg ≤ mg) (hmv : Gv ≤ mv)
    (Xn : Submodule ℝ (PhaseSpace D c)) {P : PhaseSpace D c →L[ℝ] PhaseSpace D c}
    (hP_mem : ∀ x, P x ∈ Xn) (hP_idem : P.comp P = P)
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hw : MemLp w p μw) (hf_strong : IsStrongRandomVariable μf f)
    (hf_bcf : MemLp (fun ω ↦ (f ω).toBCF) p μf) (hg : MemLp g p μg) (hv : MemLp v p μv)
    (hw_sub : AEStronglyMeasurable[Gw] w (μw.trim hmw))
    (hf_sub : AEMeasurable[Gf] f (μf.trim hmf))
    (hg_sub : AEStronglyMeasurable[Gg] g (μg.trim hmg))
    (hv_sub : AEStronglyMeasurable[Gv] v (μv.trim hmv)) :
    @IsStrongRandomVariable (EventOmega .nonlinear Ωw Ωf Ωg Ωv)
        (ContDiffOneIcc T hT (PhaseSpace D c)) (prodSubSigma .nonlinear Gw Gf Gg Gv) _
        ((eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv))
        (nrnfProjSol hT .nonlinear c P w f g v) ∧
    MemLp (m0 := prodSubSigma .nonlinear Gw Gf Gg Gv) (nrnfProjSol hT .nonlinear c P w f g v) p
        ((eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv)) ∧
    MemLp (m0 := prodSubSigma .nonlinear Gw Gf Gg Gv)
        (fun ω ↦ projC1Sub hT Xn P hP_mem (nrnfProjSol hT .nonlinear c P w f g v ω)) p
        ((eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv)) ∧
    ∃ u₀ : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      @Measurable (EventOmega .nonlinear Ωw Ωf Ωg Ωv) (ContDiffOneIcc T hT (PhaseSpace D c))
          (prodSubSigma .nonlinear Gw Gf Gg Gv) _ u₀ ∧
      (∀ ω (t : Set.Icc (0 : ℝ) T), u₀ ω t ∈ Xn ∧ (u₀ ω).derivFun t ∈ Xn) ∧
      u₀ =ᵐ[(eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv)]
        nrnfProjSol hT .nonlinear c P w f g v ∧
      u₀ =ᵐ[eventMeasure .nonlinear μw μf μg μv] nrnfProjSol hT .nonlinear c P w f g v ∧
      ∀ u : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
        IsNRNFProjSolution hT .nonlinear c μw μf μg μv P w f g v u →
        u =ᵐ[eventMeasure .nonlinear μw μf μg μv] u₀ := by
  have hpw := isProbabilityMeasure_trim μw hmw
  have hpf := isProbabilityMeasure_trim μf hmf
  have hpg := isProbabilityMeasure_trim μg hmg
  have hpv := isProbabilityMeasure_trim μv hmv
  have hw_trim : MemLp (m0 := Gw) w p (μw.trim hmw) := by
    rw [memLp_iff, eLpNorm_trim_ae hmw hw_sub]; exact hw
  have hf_trim_strong : AEStronglyMeasurable[Gf] f (μf.trim hmf) :=
    aestronglyMeasurable_trim_of_aestronglyMeasurable_of_aemeasurable hmf hf_strong hf_sub
  have hf_bcf_trim_strong :
      AEStronglyMeasurable[Gf] (fun ω ↦ (f ω).toBCF) (μf.trim hmf) :=
    BoundedContDiffOne.toBCFCLM.continuous.comp_aestronglyMeasurable hf_trim_strong
  have hf_bcf_trim : MemLp (m0 := Gf) (fun ω ↦ (f ω).toBCF) p (μf.trim hmf) := by
    rw [memLp_iff, eLpNorm_trim_ae hmf hf_bcf_trim_strong]; exact hf_bcf
  have hg_trim : MemLp (m0 := Gg) g p (μg.trim hmg) := by
    rw [memLp_iff, eLpNorm_trim_ae hmg hg_sub]; exact hg
  have hv_trim : MemLp (m0 := Gv) v p (μv.trim hmv) := by
    rw [memLp_iff, eLpNorm_trim_ae hmv hv_sub]; exact hv
  have hreg := @lpRegularity_proj_nonlinear d D _ T hT c Ωw Ωf Ωg Ωv Gw Gf Gg Gv
    (μw.trim hmw) (μf.trim hmf) (μg.trim hmg) (μv.trim hmv)
    hpw hpf hpg hpv Xn P hP_mem hP_idem w f g v p hp1 hptop hw_trim hf_trim_strong
    hf_bcf_trim hg_trim hv_trim
  have hevent := eventMeasure_trim_eq .nonlinear μw μf μg μv hmw hmf hmg hmv
  have hmem_trim : MemLp (m0 := prodSubSigma .nonlinear Gw Gf Gg Gv)
      (nrnfProjSol hT .nonlinear c P w f g v) p
      ((eventMeasure .nonlinear μw μf μg μv).trim
        (prodSubSigma_le .nonlinear hmw hmf hmg hmv)) := by
    rw [memLp_iff, hevent]; exact hreg.1
  have hmem_sub_trim : MemLp (m0 := prodSubSigma .nonlinear Gw Gf Gg Gv)
      (fun ω ↦ projC1Sub hT Xn P hP_mem (nrnfProjSol hT .nonlinear c P w f g v ω)) p
      ((eventMeasure .nonlinear μw μf μg μv).trim
        (prodSubSigma_le .nonlinear hmw hmf hmg hmv)) :=
    (projC1Sub hT Xn P hP_mem).comp_memLp' hmem_trim
  have hstrong_trim : @IsStrongRandomVariable (EventOmega .nonlinear Ωw Ωf Ωg Ωv)
      (ContDiffOneIcc T hT (PhaseSpace D c)) (prodSubSigma .nonlinear Gw Gf Gg Gv) _
      ((eventMeasure .nonlinear μw μf μg μv).trim (prodSubSigma_le .nonlinear hmw hmf hmg hmv))
      (nrnfProjSol hT .nonlinear c P w f g v) := hmem_trim.aestronglyMeasurable
  obtain ⟨u₀_raw, hu₀_raw_meas, hu₀_raw_ae⟩ :=
    (@isStrongRandomVariable_iff_ae_isRandomVariable
      (EventOmega .nonlinear Ωw Ωf Ωg Ωv) (ContDiffOneIcc T hT (PhaseSpace D c))
      (prodSubSigma .nonlinear Gw Gf Gg Gv) _ _ _ _ _
      ((eventMeasure .nonlinear μw μf μg μv).trim (prodSubSigma_le .nonlinear hmw hmf hmg hmv))
      (nrnfProjSol hT .nonlinear c P w f g v)).mp hstrong_trim
  let u₀ : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c) :=
    fun ω ↦ projC1 hT P (u₀_raw ω)
  have hu₀_meas : @Measurable (EventOmega .nonlinear Ωw Ωf Ωg Ωv)
      (ContDiffOneIcc T hT (PhaseSpace D c)) (prodSubSigma .nonlinear Gw Gf Gg Gv) _ u₀ :=
    (projC1 hT P).continuous.measurable.comp hu₀_raw_meas
  have hu₀_ae_trim : u₀ =ᵐ[(eventMeasure .nonlinear μw μf μg μv).trim
      (prodSubSigma_le .nonlinear hmw hmf hmg hmv)] nrnfProjSol hT .nonlinear c P w f g v := by
    filter_upwards [hu₀_raw_ae] with ω hω
    change projC1 hT P (u₀_raw ω) = nrnfProjSol hT .nonlinear c P w f g v ω
    rw [← hω, projC1_nrnfProjSol_eq_self hT .nonlinear c hP_idem w f g v ω]
  have hu₀_ae_amb :
      u₀ =ᵐ[eventMeasure .nonlinear μw μf μg μv] nrnfProjSol hT .nonlinear c P w f g v :=
    ae_of_ae_trim (prodSubSigma_le .nonlinear hmw hmf hmg hmv) hu₀_ae_trim
  refine ⟨hstrong_trim, hmem_trim, hmem_sub_trim, u₀, hu₀_meas, fun ω t ↦ ?_,
    hu₀_ae_trim, hu₀_ae_amb, fun u hu ↦
    (nrnfProjSol_ae_unique hT .nonlinear c μw μf μg μv P hu).trans hu₀_ae_amb.symm⟩
  rw [show u₀ ω t = P (u₀_raw ω t) from projC1_apply hT P (u₀_raw ω) t,
    show (u₀ ω).derivFun t = P ((u₀_raw ω).derivFun t) from
      DFunLike.congr_fun (derivFun_projC1 hT P (u₀_raw ω)) t]
  exact ⟨hP_mem _, hP_mem _⟩

/-- **`cor:subSigma_Pn` (part 1, linear case, Borel a.e.-measurability form)**. -/
theorem subSigma_proj_linear_of_aemeasurable
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    (Gw : MeasurableSpace Ωw) (Gg : MeasurableSpace Ωg) (Gv : MeasurableSpace Ωv)
    [mw : MeasurableSpace Ωw] [mf : MeasurableSpace Ωf]
    [mg : MeasurableSpace Ωg] [mv : MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (hmw : Gw ≤ mw) (hmg : Gg ≤ mg) (hmv : Gv ≤ mv)
    (Xn : Submodule ℝ (PhaseSpace D c)) {P : PhaseSpace D c →L[ℝ] PhaseSpace D c}
    (hP_mem : ∀ x, P x ∈ Xn) (hP_idem : P.comp P = P)
    {w : Ωw → KernelSpace D c} (f : Ωf → BoundedContDiffOne)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hw : MemLp w ∞ μw) (hg : MemLp g p μg) (hv : MemLp v p μv)
    (hw_sub : @AEMeasurable Ωw (KernelSpace D c) (borel _) Gw w (μw.trim hmw))
    (hg_sub :
      @AEMeasurable Ωg C(Set.Icc (0 : ℝ) T, PhaseSpace D c) (borel _) Gg g (μg.trim hmg))
    (hv_sub : @AEMeasurable Ωv (PhaseSpace D c) (borel _) Gv v (μv.trim hmv)) :
    @IsStrongRandomVariable (EventOmega .linear Ωw Ωf Ωg Ωv)
        (ContDiffOneIcc T hT (PhaseSpace D c)) (prodSubSigma .linear Gw mf Gg Gv) _
        ((eventMeasure .linear μw μf μg μv).trim (prodSubSigma_le .linear hmw le_rfl hmg hmv))
        (nrnfProjSol hT .linear c P w f g v) ∧
    MemLp (m0 := prodSubSigma .linear Gw mf Gg Gv) (nrnfProjSol hT .linear c P w f g v) p
        ((eventMeasure .linear μw μf μg μv).trim (prodSubSigma_le .linear hmw le_rfl hmg hmv)) ∧
    MemLp (m0 := prodSubSigma .linear Gw mf Gg Gv)
        (fun ω ↦ projC1Sub hT Xn P hP_mem (nrnfProjSol hT .linear c P w f g v ω)) p
        ((eventMeasure .linear μw μf μg μv).trim (prodSubSigma_le .linear hmw le_rfl hmg hmv)) ∧
    ∃ u₀ : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      @Measurable (EventOmega .linear Ωw Ωf Ωg Ωv) (ContDiffOneIcc T hT (PhaseSpace D c))
          (prodSubSigma .linear Gw mf Gg Gv) _ u₀ ∧
      (∀ ω (t : Set.Icc (0 : ℝ) T), u₀ ω t ∈ Xn ∧ (u₀ ω).derivFun t ∈ Xn) ∧
      u₀ =ᵐ[(eventMeasure .linear μw μf μg μv).trim
          (prodSubSigma_le .linear hmw le_rfl hmg hmv)]
        nrnfProjSol hT .linear c P w f g v ∧
      u₀ =ᵐ[eventMeasure .linear μw μf μg μv] nrnfProjSol hT .linear c P w f g v ∧
      ∀ u : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
        IsNRNFProjSolution hT .linear c μw μf μg μv P w f g v u →
        u =ᵐ[eventMeasure .linear μw μf μg μv] u₀ :=
  subSigma_proj_linear_of_aestronglyMeasurable hT c Gw Gg Gv μw μf μg μv hmw hmg hmv
    Xn hP_mem hP_idem f hp1 hptop hw hg hv
    (aestronglyMeasurable_of_aemeasurable_borel Gw hw_sub)
    (aestronglyMeasurable_of_aemeasurable_borel Gg hg_sub)
    (aestronglyMeasurable_of_aemeasurable_borel Gv hv_sub)

/-- **`cor:subSigma_Pn` (part 2, nonlinear case, Borel a.e.-measurability form)**. -/
theorem subSigma_proj_nonlinear_of_aemeasurable
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    (Gw : MeasurableSpace Ωw) (Gf : MeasurableSpace Ωf)
    (Gg : MeasurableSpace Ωg) (Gv : MeasurableSpace Ωv)
    [mw : MeasurableSpace Ωw] [mf : MeasurableSpace Ωf]
    [mg : MeasurableSpace Ωg] [mv : MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (hmw : Gw ≤ mw) (hmf : Gf ≤ mf) (hmg : Gg ≤ mg) (hmv : Gv ≤ mv)
    (Xn : Submodule ℝ (PhaseSpace D c)) {P : PhaseSpace D c →L[ℝ] PhaseSpace D c}
    (hP_mem : ∀ x, P x ∈ Xn) (hP_idem : P.comp P = P)
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hw : MemLp w p μw) (hf_strong : IsStrongRandomVariable μf f)
    (hf_bcf : MemLp (fun ω ↦ (f ω).toBCF) p μf) (hg : MemLp g p μg) (hv : MemLp v p μv)
    (hw_sub : @AEMeasurable Ωw (KernelSpace D c) (borel _) Gw w (μw.trim hmw))
    (hf_sub : AEMeasurable[Gf] f (μf.trim hmf))
    (hg_sub :
      @AEMeasurable Ωg C(Set.Icc (0 : ℝ) T, PhaseSpace D c) (borel _) Gg g (μg.trim hmg))
    (hv_sub : @AEMeasurable Ωv (PhaseSpace D c) (borel _) Gv v (μv.trim hmv)) :
    @IsStrongRandomVariable (EventOmega .nonlinear Ωw Ωf Ωg Ωv)
        (ContDiffOneIcc T hT (PhaseSpace D c)) (prodSubSigma .nonlinear Gw Gf Gg Gv) _
        ((eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv))
        (nrnfProjSol hT .nonlinear c P w f g v) ∧
    MemLp (m0 := prodSubSigma .nonlinear Gw Gf Gg Gv) (nrnfProjSol hT .nonlinear c P w f g v) p
        ((eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv)) ∧
    MemLp (m0 := prodSubSigma .nonlinear Gw Gf Gg Gv)
        (fun ω ↦ projC1Sub hT Xn P hP_mem (nrnfProjSol hT .nonlinear c P w f g v ω)) p
        ((eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv)) ∧
    ∃ u₀ : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      @Measurable (EventOmega .nonlinear Ωw Ωf Ωg Ωv) (ContDiffOneIcc T hT (PhaseSpace D c))
          (prodSubSigma .nonlinear Gw Gf Gg Gv) _ u₀ ∧
      (∀ ω (t : Set.Icc (0 : ℝ) T), u₀ ω t ∈ Xn ∧ (u₀ ω).derivFun t ∈ Xn) ∧
      u₀ =ᵐ[(eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv)]
        nrnfProjSol hT .nonlinear c P w f g v ∧
      u₀ =ᵐ[eventMeasure .nonlinear μw μf μg μv] nrnfProjSol hT .nonlinear c P w f g v ∧
      ∀ u : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
        IsNRNFProjSolution hT .nonlinear c μw μf μg μv P w f g v u →
        u =ᵐ[eventMeasure .nonlinear μw μf μg μv] u₀ :=
  subSigma_proj_nonlinear_of_aestronglyMeasurable hT c Gw Gf Gg Gv μw μf μg μv hmw hmf hmg hmv
    Xn hP_mem hP_idem hp1 hptop hw hf_strong hf_bcf hg hv
    (aestronglyMeasurable_of_aemeasurable_borel Gw hw_sub) hf_sub
    (aestronglyMeasurable_of_aemeasurable_borel Gg hg_sub)
    (aestronglyMeasurable_of_aemeasurable_borel Gv hv_sub)

/-- **`cor:subSigma_Pn` (part 1, linear case)**: if `w`, `g`, `v` are measurable with respect to
sub-`σ`-algebras `G_w ⊆ F_w`, `G_g ⊆ F_g`, `G_v ⊆ F_v`, then `nrnfProjSol` is strongly
measurable and `L^p` for `G_w × G_g × G_v`, and agrees a.e. with a `G_w × G_g × G_v`-measurable
`C¹(J, X_n)`-valued solution `u₀`. -/
theorem subSigma_proj_linear
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    (Gw : MeasurableSpace Ωw) (Gg : MeasurableSpace Ωg) (Gv : MeasurableSpace Ωv)
    [mw : MeasurableSpace Ωw] [mf : MeasurableSpace Ωf]
    [mg : MeasurableSpace Ωg] [mv : MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (hmw : Gw ≤ mw) (hmg : Gg ≤ mg) (hmv : Gv ≤ mv)
    (Xn : Submodule ℝ (PhaseSpace D c)) {P : PhaseSpace D c →L[ℝ] PhaseSpace D c}
    (hP_mem : ∀ x, P x ∈ Xn) (hP_idem : P.comp P = P)
    {w : Ωw → KernelSpace D c} (f : Ωf → BoundedContDiffOne)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hw : MemLp w ∞ μw) (hg : MemLp g p μg) (hv : MemLp v p μv)
    (hw_meas : @Measurable Ωw (KernelSpace D c) Gw (borel _) w)
    (hg_meas : @Measurable Ωg C(Set.Icc (0 : ℝ) T, PhaseSpace D c) Gg (borel _) g)
    (hv_meas : @Measurable Ωv (PhaseSpace D c) Gv (borel _) v) :
    @IsStrongRandomVariable (EventOmega .linear Ωw Ωf Ωg Ωv)
        (ContDiffOneIcc T hT (PhaseSpace D c)) (prodSubSigma .linear Gw mf Gg Gv) _
        ((eventMeasure .linear μw μf μg μv).trim (prodSubSigma_le .linear hmw le_rfl hmg hmv))
        (nrnfProjSol hT .linear c P w f g v) ∧
    MemLp (m0 := prodSubSigma .linear Gw mf Gg Gv) (nrnfProjSol hT .linear c P w f g v) p
        ((eventMeasure .linear μw μf μg μv).trim (prodSubSigma_le .linear hmw le_rfl hmg hmv)) ∧
    MemLp (m0 := prodSubSigma .linear Gw mf Gg Gv)
        (fun ω ↦ projC1Sub hT Xn P hP_mem (nrnfProjSol hT .linear c P w f g v ω)) p
        ((eventMeasure .linear μw μf μg μv).trim (prodSubSigma_le .linear hmw le_rfl hmg hmv)) ∧
    ∃ u₀ : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      @Measurable (EventOmega .linear Ωw Ωf Ωg Ωv) (ContDiffOneIcc T hT (PhaseSpace D c))
          (prodSubSigma .linear Gw mf Gg Gv) _ u₀ ∧
      (∀ ω (t : Set.Icc (0 : ℝ) T), u₀ ω t ∈ Xn ∧ (u₀ ω).derivFun t ∈ Xn) ∧
      u₀ =ᵐ[(eventMeasure .linear μw μf μg μv).trim
          (prodSubSigma_le .linear hmw le_rfl hmg hmv)]
        nrnfProjSol hT .linear c P w f g v ∧
      u₀ =ᵐ[eventMeasure .linear μw μf μg μv] nrnfProjSol hT .linear c P w f g v ∧
      ∀ u : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
        IsNRNFProjSolution hT .linear c μw μf μg μv P w f g v u →
        u =ᵐ[eventMeasure .linear μw μf μg μv] u₀ :=
  subSigma_proj_linear_of_aestronglyMeasurable hT c Gw Gg Gv μw μf μg μv hmw hmg hmv
    Xn hP_mem hP_idem f hp1 hptop hw hg hv
    (aestronglyMeasurable_of_measurable_borel Gw hw_meas)
    (aestronglyMeasurable_of_measurable_borel Gg hg_meas)
    (aestronglyMeasurable_of_measurable_borel Gv hv_meas)

/-- **`cor:subSigma_Pn` (part 2, nonlinear case)**: if `w`, `f`, `g`, `v` are measurable with
respect to sub-`σ`-algebras `G_w ⊆ F_w`, `G_f ⊆ F_f`, `G_g ⊆ F_g`, `G_v ⊆ F_v`, then `nrnfProjSol`
is strongly measurable and `L^p` for `G_w × G_f × G_g × G_v`, and agrees a.e. with a
`G_w × G_f × G_g × G_v`-measurable `C¹(J, X_n)`-valued solution `u₀`. -/
theorem subSigma_proj_nonlinear
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    (Gw : MeasurableSpace Ωw) (Gf : MeasurableSpace Ωf)
    (Gg : MeasurableSpace Ωg) (Gv : MeasurableSpace Ωv)
    [mw : MeasurableSpace Ωw] [mf : MeasurableSpace Ωf]
    [mg : MeasurableSpace Ωg] [mv : MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (hmw : Gw ≤ mw) (hmf : Gf ≤ mf) (hmg : Gg ≤ mg) (hmv : Gv ≤ mv)
    (Xn : Submodule ℝ (PhaseSpace D c)) {P : PhaseSpace D c →L[ℝ] PhaseSpace D c}
    (hP_mem : ∀ x, P x ∈ Xn) (hP_idem : P.comp P = P)
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hw : MemLp w p μw) (hf_strong : IsStrongRandomVariable μf f)
    (hf_bcf : MemLp (fun ω ↦ (f ω).toBCF) p μf) (hg : MemLp g p μg) (hv : MemLp v p μv)
    (hw_meas : @Measurable Ωw (KernelSpace D c) Gw (borel _) w)
    (hf_meas : @Measurable Ωf BoundedContDiffOne Gf _ f)
    (hg_meas : @Measurable Ωg C(Set.Icc (0 : ℝ) T, PhaseSpace D c) Gg (borel _) g)
    (hv_meas : @Measurable Ωv (PhaseSpace D c) Gv (borel _) v) :
    @IsStrongRandomVariable (EventOmega .nonlinear Ωw Ωf Ωg Ωv)
        (ContDiffOneIcc T hT (PhaseSpace D c)) (prodSubSigma .nonlinear Gw Gf Gg Gv) _
        ((eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv))
        (nrnfProjSol hT .nonlinear c P w f g v) ∧
    MemLp (m0 := prodSubSigma .nonlinear Gw Gf Gg Gv) (nrnfProjSol hT .nonlinear c P w f g v) p
        ((eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv)) ∧
    MemLp (m0 := prodSubSigma .nonlinear Gw Gf Gg Gv)
        (fun ω ↦ projC1Sub hT Xn P hP_mem (nrnfProjSol hT .nonlinear c P w f g v ω)) p
        ((eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv)) ∧
    ∃ u₀ : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      @Measurable (EventOmega .nonlinear Ωw Ωf Ωg Ωv) (ContDiffOneIcc T hT (PhaseSpace D c))
          (prodSubSigma .nonlinear Gw Gf Gg Gv) _ u₀ ∧
      (∀ ω (t : Set.Icc (0 : ℝ) T), u₀ ω t ∈ Xn ∧ (u₀ ω).derivFun t ∈ Xn) ∧
      u₀ =ᵐ[(eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv)]
        nrnfProjSol hT .nonlinear c P w f g v ∧
      u₀ =ᵐ[eventMeasure .nonlinear μw μf μg μv] nrnfProjSol hT .nonlinear c P w f g v ∧
      ∀ u : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
        IsNRNFProjSolution hT .nonlinear c μw μf μg μv P w f g v u →
        u =ᵐ[eventMeasure .nonlinear μw μf μg μv] u₀ :=
  subSigma_proj_nonlinear_of_aestronglyMeasurable hT c Gw Gf Gg Gv μw μf μg μv hmw hmf hmg hmv
    Xn hP_mem hP_idem hp1 hptop hw hf_strong hf_bcf hg hv
    (aestronglyMeasurable_of_measurable_borel Gw hw_meas)
    (Measurable.aemeasurable (μ := μf.trim hmf) hf_meas)
    (aestronglyMeasurable_of_measurable_borel Gg hg_meas)
    (aestronglyMeasurable_of_measurable_borel Gv hv_meas)

end ProjectedSubSigma

end Papers.arxiv_2505_16343
