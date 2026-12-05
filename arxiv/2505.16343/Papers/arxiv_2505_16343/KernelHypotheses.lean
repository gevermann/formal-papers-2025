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

public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Papers.arxiv_2505_16343.RandomData

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Kernel Regularity, Boundedness, and Exponential Moment Hypotheses (§4.1)

Formalizes the synaptic-kernel `L^p`-regularity lemmas and hypotheses from Section 4.1 of
*Neural Field Equations with random data* (`arXiv:2505.16343`, `manuscript.tex:1986-2088`):

1. **`L^p`-regularity of the random integral operator (`manuscript.tex:1996-2009`)**:
   given `w ∈ L^p(Ω_w, W(X))`, the random integral operator `W = H ∘ w` belongs to both
   `L^p(Ω_w, BL(X))` (`memLp_randW`) and `L^p(Ω_w, H(W(X)))` (`memLp_randWRange`), with
   `eLpNorm` bounded by `eLpNorm w p μw`.
2. **Boundedness of the synaptic kernel (`hyp:wBounded`, `manuscript.tex:2023-2045`)**:
   when `w ∈ L^∞(Ω_w, W(X))`, `κ_w(ω_w) ≤ ‖w‖_{L^∞}` and `‖W(ω_w)‖ ≤ ‖w‖_{L^∞}` hold
   `μ_w`-almost surely (`ae_κw_le_eLpNorm_top`, `ae_norm_randW_le_eLpNorm_top`).
3. **Uniform spatial-stochastic criteria (`hyp:wUniform`, `manuscript.tex:2058-2062`)**:
   canonical continuous linear embeddings `kernelContOfContinuousCLM : C(D × D, ℝ) →L[ℝ] W(C(D))`
   and `kernelL2OfLinftyCLM : L^∞(D × D) →L[ℝ] W(L²(D))`, showing that `L^∞(Ω_w, C(D × D))`
   (resp. `L^∞(Ω_w, L^∞(D × D))`) yields both `hyp:randomData` and `hyp:wBounded`.
4. **Exponential kernel moments (`hyp:exponential`, `manuscript.tex:2075-2088`)**:
   `HasExponentialKernelMoments μw w p` and the proof that `w ∈ L^∞(Ω_w, W(X))` on a finite
   measure space implies `HasExponentialKernelMoments μw w p` for every `p : ℝ≥0∞`, together
   with explicit `eLpNorm` estimates.

## Main declarations

* `Papers.arxiv_2505_16343.randWRange`, `Papers.arxiv_2505_16343.memLp_randW`,
  `Papers.arxiv_2505_16343.memLp_randWRange`, `Papers.arxiv_2505_16343.eLpNorm_randW_le`,
  `Papers.arxiv_2505_16343.eLpNorm_randWRange_le`.
* `Papers.arxiv_2505_16343.ae_κw_le_eLpNorm_top`,
  `Papers.arxiv_2505_16343.ae_norm_randW_le_eLpNorm_top`.
* `Papers.arxiv_2505_16343.kernelContOfContinuousCLM`,
  `Papers.arxiv_2505_16343.kernelL2OfLinftyCLM`,
  `Papers.arxiv_2505_16343.isStrongRandomVariable_and_memLp_top_of_continuous`,
  `Papers.arxiv_2505_16343.isStrongRandomVariable_and_memLp_top_of_l2_linfty`.
* `Papers.arxiv_2505_16343.HasExponentialKernelMoments`,
  `Papers.arxiv_2505_16343.eLpNorm_exp_κw_mul_le`,
  `Papers.arxiv_2505_16343.eLpNorm_κw_mul_exp_κw_mul_le`,
  `Papers.arxiv_2505_16343.hasExponentialKernelMoments_of_memLp_top`.

## Source correspondence

* `manuscript.tex:1996-2009`: `randWRange`, `memLp_randW`, `memLp_randWRange`,
  `eLpNorm_randW_le`, `eLpNorm_randWRange_le`.
* `hyp:wBounded` (`manuscript.tex:2023-2045`): `ae_κw_le_eLpNorm_top`,
  `ae_norm_randW_le_eLpNorm_top`.
* `hyp:wUniform` (`manuscript.tex:2058-2062`): `kernelContOfContinuousCLM`,
  `kernelL2OfLinftyCLM`, `isStrongRandomVariable_and_memLp_top_of_continuous`,
  `isStrongRandomVariable_and_memLp_top_of_l2_linfty`.
* `hyp:exponential` (`manuscript.tex:2075-2086`): `HasExponentialKernelMoments`.
* `manuscript.tex:2087-2088`: `hasExponentialKernelMoments_of_memLp_top`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_16343

/-! ### Section 1: `L^p`-regularity of the random integral operator (`manuscript.tex:1996-2009`) -/

section KernelLpRegularity

/-- Random integral operator `W(ω_w) = H(w(ω_w))` viewed inside the submodule
`H(W(X)) = LinearMap.range (kernelOp D c).toLinearMap ⊆ BL(X)`. -/
def randWRange {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D] (c : PhaseChoice)
    {Ωw : Type*} (w : Ωw → KernelSpace D c) (ω : Ωw) :
    LinearMap.range (kernelOp D c).toLinearMap :=
  (kernelOp D c).rangeRestrict (w ω)

theorem randWRange_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (c : PhaseChoice) {Ωw : Type*} (w : Ωw → KernelSpace D c) (ω : Ωw) :
    randWRange D c w ω = (kernelOp D c).rangeRestrict (w ω) :=
  rfl

@[simp, grind =]
theorem coe_randWRange {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (c : PhaseChoice) {Ωw : Type*} (w : Ωw → KernelSpace D c) (ω : Ωw) :
    (randWRange D c w ω : PhaseSpace D c →L[ℝ] PhaseSpace D c) = randW D c w ω :=
  rfl

@[simp, grind =]
theorem norm_randWRange_eq {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (c : PhaseChoice) {Ωw : Type*} (w : Ωw → KernelSpace D c) (ω : Ωw) :
    ‖randWRange D c w ω‖ = ‖randW D c w ω‖ :=
  (Submodule.norm_coe _).symm

theorem norm_randWRange_le {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) [CompactSpace D]
    (c : PhaseChoice) {Ωw : Type*} (w : Ωw → KernelSpace D c) (ω : Ωw) :
    ‖randWRange D c w ω‖ ≤ κw w ω := by
  rw [norm_randWRange_eq]
  exact norm_randW_le c w ω

/-- Strong `μ_w`-measurability of `W = H ∘ w` with values in `H(W(X))`. -/
theorem aestronglyMeasurable_randWRange {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (c : PhaseChoice) {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    {w : Ωw → KernelSpace D c} (hw : IsStrongRandomVariable μw w) :
    IsStrongRandomVariable μw (randWRange D c w) :=
  (kernelOp D c).rangeRestrict.continuous.comp_aestronglyMeasurable hw

/-- `L^p`-seminorm bound `‖W‖_{L^p(Ω_w, BL(X))} ≤ ‖w‖_{L^p(Ω_w, W(X))}`. -/
theorem eLpNorm_randW_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (c : PhaseChoice) {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    (w : Ωw → KernelSpace D c) (p : ℝ≥0∞) :
    eLpNorm (randW D c w) p μw ≤ eLpNorm w p μw := by
  by_cases hw : AEStronglyMeasurable w μw
  · exact eLpNorm_mono_ae (aestronglyMeasurable_randW c μw hw)
      (.of_forall (norm_randW_le c w))
  · rw [eLpNorm_of_not_aestronglyMeasurable hw]
    exact le_top

/-- `L^p`-seminorm bound `‖W‖_{L^p(Ω_w, H(W(X)))} ≤ ‖w‖_{L^p(Ω_w, W(X))}`. -/
theorem eLpNorm_randWRange_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (c : PhaseChoice) {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    (w : Ωw → KernelSpace D c) (p : ℝ≥0∞) :
    eLpNorm (randWRange D c w) p μw ≤ eLpNorm w p μw := by
  by_cases hw : AEStronglyMeasurable w μw
  · exact eLpNorm_mono_ae (aestronglyMeasurable_randWRange c μw hw)
      (.of_forall (norm_randWRange_le D c w))
  · rw [eLpNorm_of_not_aestronglyMeasurable hw]
    exact le_top

/-- Under strong measurability of `w`, `randWRange` and `randW` have identical `L^p` seminorms. -/
theorem eLpNorm_randWRange_eq {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (c : PhaseChoice) {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    {w : Ωw → KernelSpace D c} (hw : IsStrongRandomVariable μw w) (p : ℝ≥0∞) :
    eLpNorm (randWRange D c w) p μw = eLpNorm (randW D c w) p μw := by
  refine le_antisymm ?_ ?_
  · exact eLpNorm_mono_ae (aestronglyMeasurable_randWRange c μw hw)
      (.of_forall fun ω ↦ (norm_randWRange_eq D c w ω).le)
  · exact eLpNorm_mono_ae (aestronglyMeasurable_randW c μw hw)
      (.of_forall fun ω ↦ (norm_randWRange_eq D c w ω).symm.le)

/-- `manuscript.tex:1996-2009`: if `w ∈ L^p(Ω_w, W(X))`, then `W ∈ L^p(Ω_w, BL(X))`. -/
theorem memLp_randW {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (c : PhaseChoice) {Ωw : Type*} [MeasurableSpace Ωw] {μw : Measure Ωw}
    {w : Ωw → KernelSpace D c} {p : ℝ≥0∞} (hw : MemLp w p μw) :
    MemLp (randW D c w) p μw :=
  (kernelOp D c).comp_memLp' hw

/-- `manuscript.tex:1996-2009`: if `w ∈ L^p(Ω_w, W(X))`, then `W ∈ L^p(Ω_w, H(W(X)))`. -/
theorem memLp_randWRange {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (c : PhaseChoice) {Ωw : Type*} [MeasurableSpace Ωw] {μw : Measure Ωw}
    {w : Ωw → KernelSpace D c} {p : ℝ≥0∞} (hw : MemLp w p μw) :
    MemLp (randWRange D c w) p μw :=
  (kernelOp D c).rangeRestrict.comp_memLp' hw

/-- `eLpNorm` of `κ_w` equals `eLpNorm` of `w` whenever `w` is strongly measurable. -/
theorem eLpNorm_κw_eq {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    {w : Ωw → KernelSpace D c} (hw : IsStrongRandomVariable μw w) (p : ℝ≥0∞) :
    eLpNorm (κw w) p μw = eLpNorm w p μw :=
  eLpNorm_norm w hw

/-- If `w ∈ L^p(Ω_w, W(X))`, then `κ_w ∈ L^p(Ω_w, ℝ)`. -/
theorem memLp_κw {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw] {μw : Measure Ωw}
    {w : Ωw → KernelSpace D c} {p : ℝ≥0∞} (hw : MemLp w p μw) :
    MemLp (κw w) p μw := by
  rw [memLp_iff, eLpNorm_κw_eq μw hw.aestronglyMeasurable]
  exact hw.eLpNorm_lt_top

end KernelLpRegularity

/-! ### Section 2: Hypothesis `hyp:wBounded` (`manuscript.tex:2023-2045`) -/

section KernelBoundedness

/-- Under `hyp:wBounded` (`w ∈ L^∞(Ω_w, W(X))`), `eLpNorm (κ_w w) ∞ μ_w` equals
`eLpNormEssSup w μ_w`. -/
theorem eLpNorm_κw_top_eq_eLpNormEssSup {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    {w : Ωw → KernelSpace D c} (hw : IsStrongRandomVariable μw w) :
    eLpNorm (κw w) ∞ μw = eLpNormEssSup w μw := by
  rw [eLpNorm_κw_eq μw hw, eLpNorm_exponent_top hw]

/-- `hyp:wBounded` (`manuscript.tex:2037-2045`): if `w ∈ L^∞(Ω_w, W(X))`, then for
`μ_w`-almost every `ω`, `κ_w(ω) ≤ ‖w‖_{L^∞(Ω_w, W(X))}`. -/
theorem ae_κw_le_eLpNorm_top {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    {w : Ωw → KernelSpace D c} (hw : MemLp w ∞ μw) :
    ∀ᵐ ω ∂μw, κw w ω ≤ (eLpNorm w ∞ μw).toReal := by
  have hle : ∀ᵐ ω ∂μw, ‖w ω‖ₑ ≤ eLpNorm w ∞ μw := by
    rw [eLpNorm_exponent_top hw.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  filter_upwards [hle] with ω hω
  have hreal := ENNReal.toReal_mono hw.eLpNorm_lt_top.ne hω
  rwa [toReal_eNorm] at hreal

/-- Under `hyp:wBounded`, `‖W(ω)‖_{BL(X)} ≤ ‖w‖_{L^∞(Ω_w, W(X))}` `μ_w`-almost surely. -/
theorem ae_norm_randW_le_eLpNorm_top {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (c : PhaseChoice) {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    {w : Ωw → KernelSpace D c} (hw : MemLp w ∞ μw) :
    ∀ᵐ ω ∂μw, ‖randW D c w ω‖ ≤ (eLpNorm w ∞ μw).toReal := by
  filter_upwards [ae_κw_le_eLpNorm_top μw hw] with ω hω
  exact (norm_randW_le c w ω).trans hω

/-- Under `hyp:wBounded`, `‖W(ω)‖_{H(W(X))} ≤ ‖w‖_{L^∞(Ω_w, W(X))}` `μ_w`-almost surely. -/
theorem ae_norm_randWRange_le_eLpNorm_top {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (c : PhaseChoice) {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    {w : Ωw → KernelSpace D c} (hw : MemLp w ∞ μw) :
    ∀ᵐ ω ∂μw, ‖randWRange D c w ω‖ ≤ (eLpNorm w ∞ μw).toReal := by
  filter_upwards [ae_norm_randW_le_eLpNorm_top c μw hw] with ω hω
  simpa only [norm_randWRange_eq] using hω

end KernelBoundedness

/-! ### Section 3: Uniform spatial-stochastic boundedness (`hyp:wUniform`) -/

section UniformKernelEmbedding

/-- Pointwise continuous `L¹(D)`-valued kernel map induced by `k ∈ C(D × D, ℝ)`. -/
def kernelContOfContinuous {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (k : C(D × D, ℝ)) : KernelSpace D .cont where
  toFun x := ContinuousMap.toLp 1 (domainMeasure D) ℝ (k.curry x)
  continuous_toFun :=
    (ContinuousMap.toLp (E := ℝ) 1 (domainMeasure D) ℝ).continuous.comp k.curry.continuous

theorem norm_kernelContOfContinuous_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (k : C(D × D, ℝ)) :
    ‖kernelContOfContinuous k‖ ≤ (domainMeasure D).real Set.univ * ‖k‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg measureReal_nonneg (norm_nonneg k))).mpr fun x ↦ ?_
  change ‖ContinuousMap.toLp 1 (domainMeasure D) ℝ (k.curry x)‖ ≤
    (domainMeasure D).real Set.univ * ‖k‖
  rw [Lp.norm_def]
  have hcongr : (ContinuousMap.toLp (E := ℝ) 1 (domainMeasure D) ℝ (k.curry x) : D → ℝ) =ᵐ[
      domainMeasure D] fun y ↦ k (x, y) :=
    ContinuousMap.coeFn_toLp (E := ℝ) (p := 1) (μ := domainMeasure D) (𝕜 := ℝ) (k.curry x)
  rw [eLpNorm_congr_ae hcongr]
  have hmeas : AEStronglyMeasurable (fun y : D ↦ k (x, y)) (domainMeasure D) :=
    (k.curry x).continuous.aestronglyMeasurable
  have hel : eLpNorm (fun y : D ↦ k (x, y)) 1 (domainMeasure D) ≤
      domainMeasure D Set.univ ^ (1 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal ‖k‖ :=
    eLpNorm_le_of_ae_bound hmeas (.of_forall fun y ↦ by
      simpa only [Real.norm_eq_abs] using k.norm_coe_le_norm (x, y))
  have hne_top :
      domainMeasure D Set.univ ^ (1 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal ‖k‖ ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
      ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hne_top hel
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_one, inv_one, Real.rpow_one,
    ENNReal.toReal_ofReal (norm_nonneg k)] at hreal
  exact hreal

/-- Canonical continuous linear embedding `C(D × D, ℝ) →L[ℝ] C(D, L¹(D))` sending `k` to
`x ↦ L¹(y ↦ k(x, y))` (`hyp:wUniform`). -/
def kernelContOfContinuousCLM {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] :
    C(D × D, ℝ) →L[ℝ] KernelSpace D .cont :=
  LinearMap.mkContinuous
    { toFun := kernelContOfContinuous
      map_add' := fun k₁ k₂ ↦ by
        ext1 x
        change ContinuousMap.toLp 1 (domainMeasure D) ℝ ((k₁ + k₂).curry x) =
          ContinuousMap.toLp 1 (domainMeasure D) ℝ (k₁.curry x) +
            ContinuousMap.toLp 1 (domainMeasure D) ℝ (k₂.curry x)
        have hcurry : (k₁ + k₂).curry x = k₁.curry x + k₂.curry x := by
          ext y; rfl
        rw [hcurry, map_add]
      map_smul' := fun r k ↦ by
        ext1 x
        change ContinuousMap.toLp 1 (domainMeasure D) ℝ ((r • k).curry x) =
          r • ContinuousMap.toLp 1 (domainMeasure D) ℝ (k.curry x)
        have hcurry : (r • k).curry x = r • k.curry x := by
          ext y; rfl
        rw [hcurry, map_smul] }
    ((domainMeasure D).real Set.univ)
    norm_kernelContOfContinuous_le

theorem kernelContOfContinuousCLM_apply {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (k : C(D × D, ℝ)) (x : D) :
    kernelContOfContinuousCLM k x = ContinuousMap.toLp 1 (domainMeasure D) ℝ (k.curry x) :=
  rfl

theorem kernelContOfContinuousCLM_coeFn_ae {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (k : C(D × D, ℝ)) (x : D) :
    ((kernelContOfContinuousCLM k x : Lp ℝ 1 (domainMeasure D)) : D → ℝ) =ᵐ[domainMeasure D]
      fun y ↦ k (x, y) :=
  ContinuousMap.coeFn_toLp (E := ℝ) (p := 1) (μ := domainMeasure D) (𝕜 := ℝ) (k.curry x)

theorem norm_kernelContOfContinuousCLM_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] :
    ‖(kernelContOfContinuousCLM (D := D))‖ ≤ (domainMeasure D).real Set.univ :=
  LinearMap.mkContinuous_norm_le _ measureReal_nonneg _

theorem norm_kernelContOfContinuousCLM_apply_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (k : C(D × D, ℝ)) :
    ‖kernelContOfContinuousCLM k‖ ≤ (domainMeasure D).real Set.univ * ‖k‖ :=
  norm_kernelContOfContinuous_le k

/-- Coercion of an `L^∞(D × D)` kernel into `L^2(D × D)` on finite product measure space. -/
def kernelL2OfLinfty {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    (k : Lp ℝ ∞ ((domainMeasure D).prod (domainMeasure D))) : KernelSpace D .l2 :=
  ((Lp.memLp k).mono_exponent (p := 2) le_top).toLp k

theorem norm_kernelL2OfLinfty_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (k : Lp ℝ ∞ ((domainMeasure D).prod (domainMeasure D))) :
    ‖kernelL2OfLinfty k‖ ≤
      Real.sqrt (((domainMeasure D).prod (domainMeasure D)).real Set.univ) * ‖k‖ := by
  let μprod : Measure (D × D) := (domainMeasure D).prod (domainMeasure D)
  change ‖(((Lp.memLp k).mono_exponent (p := 2) le_top).toLp (k : D × D → ℝ))‖ ≤
    Real.sqrt (μprod.real Set.univ) * ‖k‖
  rw [Lp.norm_toLp, Lp.norm_def]
  have hel : eLpNorm (k : D × D → ℝ) 2 μprod ≤
      eLpNorm (k : D × D → ℝ) ∞ μprod *
        μprod Set.univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (∞ : ℝ≥0∞).toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ le_top (Lp.aestronglyMeasurable k)
  have hpow_eq : (1 / (2 : ℝ≥0∞).toReal - 1 / (∞ : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by
    norm_num
  rw [hpow_eq] at hel
  have hne_top :
      eLpNorm (k : D × D → ℝ) ∞ μprod * μprod Set.univ ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top k)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
  have hreal := ENNReal.toReal_mono hne_top hel
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at hreal
  change _ ≤ (eLpNorm (k : D × D → ℝ) ∞ μprod).toReal * Real.sqrt (μprod.real Set.univ) at hreal
  simpa only [mul_comm] using hreal

theorem kernelL2OfLinfty_coeFn_ae {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (k : Lp ℝ ∞ ((domainMeasure D).prod (domainMeasure D))) :
    (kernelL2OfLinfty k : D × D → ℝ) =ᵐ[(domainMeasure D).prod (domainMeasure D)] k :=
  MemLp.coeFn_toLp ((Lp.memLp k).mono_exponent (p := 2) le_top)

/-- Canonical continuous linear embedding `L^∞(D × D) →L[ℝ] L^2(D × D)` on the finite
product measure space `(domainMeasure D).prod (domainMeasure D)` (`hyp:wUniform`). -/
def kernelL2OfLinftyCLM {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] :
    Lp ℝ ∞ ((domainMeasure D).prod (domainMeasure D)) →L[ℝ] KernelSpace D .l2 :=
  LinearMap.mkContinuous
    { toFun := kernelL2OfLinfty
      map_add' := fun k₁ k₂ ↦ by
        refine Lp.ext ?_
        have h12 := kernelL2OfLinfty_coeFn_ae (k₁ + k₂)
        have h1 := kernelL2OfLinfty_coeFn_ae k₁
        have h2 := kernelL2OfLinfty_coeFn_ae k₂
        have hadd_inf := Lp.coeFn_add k₁ k₂
        have hadd_two := Lp.coeFn_add (kernelL2OfLinfty k₁) (kernelL2OfLinfty k₂)
        filter_upwards [h12, h1, h2, hadd_inf, hadd_two] with p hp12 hp1 hp2 hi ht
        change ((kernelL2OfLinfty (k₁ + k₂) : KernelSpace D .l2) : D × D → ℝ) p =
          ((kernelL2OfLinfty k₁ + kernelL2OfLinfty k₂ : KernelSpace D .l2) : D × D → ℝ) p
        rw [hp12, hi, Pi.add_apply, ht, Pi.add_apply, hp1, hp2]
      map_smul' := fun r k ↦ by
        refine Lp.ext ?_
        have hrk := kernelL2OfLinfty_coeFn_ae (r • k)
        have hk := kernelL2OfLinfty_coeFn_ae k
        have hsmul_inf := Lp.coeFn_smul r k
        have hsmul_two := Lp.coeFn_smul r (kernelL2OfLinfty k)
        filter_upwards [hrk, hk, hsmul_inf, hsmul_two] with p hprk hpk hi ht
        change ((kernelL2OfLinfty (r • k) : KernelSpace D .l2) : D × D → ℝ) p =
          (((r • kernelL2OfLinfty k) : KernelSpace D .l2) : D × D → ℝ) p
        rw [hprk, hi, Pi.smul_apply, ht, Pi.smul_apply, hpk] }
    (Real.sqrt (((domainMeasure D).prod (domainMeasure D)).real Set.univ))
    norm_kernelL2OfLinfty_le

theorem kernelL2OfLinftyCLM_coeFn_ae {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (k : Lp ℝ ∞ ((domainMeasure D).prod (domainMeasure D))) :
    (kernelL2OfLinftyCLM k : D × D → ℝ) =ᵐ[(domainMeasure D).prod (domainMeasure D)] k :=
  kernelL2OfLinfty_coeFn_ae k

theorem norm_kernelL2OfLinftyCLM_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] :
    ‖(kernelL2OfLinftyCLM (D := D))‖ ≤
      Real.sqrt (((domainMeasure D).prod (domainMeasure D)).real Set.univ) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

theorem norm_kernelL2OfLinftyCLM_apply_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] (k : Lp ℝ ∞ ((domainMeasure D).prod (domainMeasure D))) :
    ‖kernelL2OfLinftyCLM k‖ ≤
      Real.sqrt (((domainMeasure D).prod (domainMeasure D)).real Set.univ) * ‖k‖ :=
  norm_kernelL2OfLinfty_le k

/-- `hyp:wUniform` (`manuscript.tex:2058-2062`), `X = C(D)`: if `w₀ : Ω_w → C(D × D, ℝ)` is a
strong random variable in `L^∞(Ω_w, C(D × D, ℝ))`, then `kernelContOfContinuousCLM ∘ w₀`
satisfies both `hyp:randomData` (`IsStrongRandomVariable`) and `hyp:wBounded` (`MemLp _ ∞`). -/
theorem isStrongRandomVariable_and_memLp_top_of_continuous
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    {w₀ : Ωw → C(D × D, ℝ)}
    (hw₀_meas : IsStrongRandomVariable μw w₀) (hw₀_mem : MemLp w₀ ∞ μw) :
    IsStrongRandomVariable μw (kernelContOfContinuousCLM (D := D) ∘ w₀) ∧
      MemLp (kernelContOfContinuousCLM (D := D) ∘ w₀) ∞ μw :=
  ⟨(kernelContOfContinuousCLM (D := D)).continuous.comp_aestronglyMeasurable hw₀_meas,
    (kernelContOfContinuousCLM (D := D)).comp_memLp' hw₀_mem⟩

/-- `hyp:wUniform` (`manuscript.tex:2058-2062`), `X = L²(D)`: if `w₀ : Ω_w → L^∞(D × D)` is a
strong random variable in `L^∞(Ω_w, L^∞(D × D))`, then `kernelL2OfLinftyCLM ∘ w₀` satisfies
both `hyp:randomData` (`IsStrongRandomVariable`) and `hyp:wBounded` (`MemLp _ ∞`). -/
theorem isStrongRandomVariable_and_memLp_top_of_l2_linfty
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    {w₀ : Ωw → Lp ℝ ∞ ((domainMeasure D).prod (domainMeasure D))}
    (hw₀_meas : IsStrongRandomVariable μw w₀) (hw₀_mem : MemLp w₀ ∞ μw) :
    IsStrongRandomVariable μw (kernelL2OfLinftyCLM (D := D) ∘ w₀) ∧
      MemLp (kernelL2OfLinftyCLM (D := D) ∘ w₀) ∞ μw :=
  ⟨(kernelL2OfLinftyCLM (D := D)).continuous.comp_aestronglyMeasurable hw₀_meas,
    (kernelL2OfLinftyCLM (D := D)).comp_memLp' hw₀_mem⟩

end UniformKernelEmbedding

/-! ### Section 4: Exponential kernel moments (`hyp:exponential`, `manuscript.tex:2075-2086`) -/

section ExponentialMoments

/-- Exponential kernel moment hypothesis (`hyp:exponential`, `manuscript.tex:2075-2086`): for
every `t ≥ 0`, both `ω ↦ exp(κ_w(ω) t)` and `ω ↦ κ_w(ω) exp(κ_w(ω) t)` belong to `L^p(Ω_w)`. -/
def HasExponentialKernelMoments {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw]
    (μw : Measure Ωw) (w : Ωw → KernelSpace D c) (p : ℝ≥0∞) : Prop :=
  (∀ t : ℝ, 0 ≤ t → MemLp (fun ω ↦ Real.exp (κw w ω * t)) p μw) ∧
  (∀ t : ℝ, 0 ≤ t → MemLp (fun ω ↦ κw w ω * Real.exp (κw w ω * t)) p μw)

theorem hasExponentialKernelMoments_def {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw]
    (μw : Measure Ωw) (w : Ωw → KernelSpace D c) (p : ℝ≥0∞) :
    HasExponentialKernelMoments μw w p =
      ((∀ t : ℝ, 0 ≤ t → MemLp (fun ω ↦ Real.exp (κw w ω * t)) p μw) ∧
       (∀ t : ℝ, 0 ≤ t → MemLp (fun ω ↦ κw w ω * Real.exp (κw w ω * t)) p μw)) :=
  rfl

@[simp, grind =]
theorem hasExponentialKernelMoments_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw]
    (μw : Measure Ωw) (w : Ωw → KernelSpace D c) (p : ℝ≥0∞) :
    HasExponentialKernelMoments μw w p ↔
      (∀ t : ℝ, 0 ≤ t → MemLp (fun ω ↦ Real.exp (κw w ω * t)) p μw) ∧
      (∀ t : ℝ, 0 ≤ t → MemLp (fun ω ↦ κw w ω * Real.exp (κw w ω * t)) p μw) :=
  Iff.rfl

theorem HasExponentialKernelMoments.memLp_exp {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw]
    {μw : Measure Ωw} {w : Ωw → KernelSpace D c} {p : ℝ≥0∞}
    (h : HasExponentialKernelMoments μw w p) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω ↦ Real.exp (κw w ω * t)) p μw :=
  h.1 t ht

theorem HasExponentialKernelMoments.memLp_mul_exp {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw]
    {μw : Measure Ωw} {w : Ωw → KernelSpace D c} {p : ℝ≥0∞}
    (h : HasExponentialKernelMoments μw w p) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω ↦ κw w ω * Real.exp (κw w ω * t)) p μw :=
  h.2 t ht

theorem HasExponentialKernelMoments.mono_exponent {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw]
    {μw : Measure Ωw} [IsFiniteMeasure μw] {w : Ωw → KernelSpace D c} {p q : ℝ≥0∞}
    (h : HasExponentialKernelMoments μw w p) (hqp : q ≤ p) :
    HasExponentialKernelMoments μw w q :=
  ⟨fun t ht ↦ (h.1 t ht).mono_exponent hqp, fun t ht ↦ (h.2 t ht).mono_exponent hqp⟩

end ExponentialMoments

/-! ### Section 5: `hyp:wBounded ⟹ hyp:exponential` (`manuscript.tex:2087-2088`) -/

section BoundedImpliesExponential

private theorem aestronglyMeasurable_exp_κw_mul {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    {w : Ωw → KernelSpace D c} (hw : IsStrongRandomVariable μw w) (t : ℝ) :
    AEStronglyMeasurable (fun ω ↦ Real.exp (κw w ω * t)) μw :=
  (Real.continuous_exp.comp (continuous_id.mul continuous_const)).comp_aestronglyMeasurable
    (aestronglyMeasurable_κw μw hw)

private theorem aestronglyMeasurable_κw_mul_exp_κw_mul {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {c : PhaseChoice}
    {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw) {w : Ωw → KernelSpace D c}
    (hw : IsStrongRandomVariable μw w) (t : ℝ) :
    AEStronglyMeasurable (fun ω ↦ κw w ω * Real.exp (κw w ω * t)) μw :=
  (continuous_id.mul (Real.continuous_exp.comp
    (continuous_id.mul continuous_const))).comp_aestronglyMeasurable
      (aestronglyMeasurable_κw μw hw)

/-- Explicit `L^p`-seminorm bound for `ω ↦ exp(κ_w(ω) t)` under `hyp:wBounded`. -/
theorem eLpNorm_exp_κw_mul_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    {w : Ωw → KernelSpace D c} (hw : MemLp w ∞ μw) (p : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (fun ω ↦ Real.exp (κw w ω * t)) p μw ≤
      μw Set.univ ^ p.toReal⁻¹ * ENNReal.ofReal (Real.exp ((eLpNorm w ∞ μw).toReal * t)) := by
  refine eLpNorm_le_of_ae_bound (aestronglyMeasurable_exp_κw_mul μw hw.aestronglyMeasurable t) ?_
  filter_upwards [ae_κw_le_eLpNorm_top μw hw] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hω ht)

/-- Explicit `L^p`-seminorm bound for `ω ↦ κ_w(ω) exp(κ_w(ω) t)` under `hyp:wBounded`. -/
theorem eLpNorm_κw_mul_exp_κw_mul_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    {w : Ωw → KernelSpace D c} (hw : MemLp w ∞ μw) (p : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (fun ω ↦ κw w ω * Real.exp (κw w ω * t)) p μw ≤
      μw Set.univ ^ p.toReal⁻¹ *
        ENNReal.ofReal ((eLpNorm w ∞ μw).toReal * Real.exp ((eLpNorm w ∞ μw).toReal * t)) := by
  refine eLpNorm_le_of_ae_bound
    (aestronglyMeasurable_κw_mul_exp_κw_mul μw hw.aestronglyMeasurable t) ?_
  filter_upwards [ae_κw_le_eLpNorm_top μw hw] with ω hω
  have hκ_nonneg : 0 ≤ κw w ω := norm_nonneg (w ω)
  have hexp_pos : 0 < Real.exp (κw w ω * t) := Real.exp_pos _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hκ_nonneg hexp_pos.le)]
  exact mul_le_mul hω (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hω ht))
    hexp_pos.le (hκ_nonneg.trans hω)

/-- Real `L^p`-norm bound for `ω ↦ exp(κ_w(ω) t)` under `hyp:wBounded` on a finite measure
space. -/
theorem eLpNorm_toReal_exp_κw_mul_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw) [IsFiniteMeasure μw]
    {w : Ωw → KernelSpace D c} (hw : MemLp w ∞ μw) (p : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    (eLpNorm (fun ω ↦ Real.exp (κw w ω * t)) p μw).toReal ≤
      (μw.real Set.univ) ^ p.toReal⁻¹ * Real.exp ((eLpNorm w ∞ μw).toReal * t) := by
  have hne_top :
      μw Set.univ ^ p.toReal⁻¹ * ENNReal.ofReal (Real.exp ((eLpNorm w ∞ μw).toReal * t)) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (measure_ne_top _ _))
      ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hne_top (eLpNorm_exp_κw_mul_le μw hw p ht)
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal

/-- Real `L^p`-norm bound for `ω ↦ κ_w(ω) exp(κ_w(ω) t)` under `hyp:wBounded` on a finite
measure space. -/
theorem eLpNorm_toReal_κw_mul_exp_κw_mul_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    [IsFiniteMeasure μw] {w : Ωw → KernelSpace D c} (hw : MemLp w ∞ μw) (p : ℝ≥0∞)
    {t : ℝ} (ht : 0 ≤ t) :
    (eLpNorm (fun ω ↦ κw w ω * Real.exp (κw w ω * t)) p μw).toReal ≤
      (μw.real Set.univ) ^ p.toReal⁻¹ *
        ((eLpNorm w ∞ μw).toReal * Real.exp ((eLpNorm w ∞ μw).toReal * t)) := by
  have hne_top :
      μw Set.univ ^ p.toReal⁻¹ *
        ENNReal.ofReal ((eLpNorm w ∞ μw).toReal * Real.exp ((eLpNorm w ∞ μw).toReal * t)) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (measure_ne_top _ _))
      ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hne_top (eLpNorm_κw_mul_exp_κw_mul_le μw hw p ht)
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)] at hreal

/-- Probability-measure specialization of `eLpNorm_exp_κw_mul_le`. -/
theorem eLpNorm_exp_κw_mul_le_of_isProbabilityMeasure {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {c : PhaseChoice} {Ωw : Type*}
    [MeasurableSpace Ωw] (μw : Measure Ωw) [IsProbabilityMeasure μw]
    {w : Ωw → KernelSpace D c} (hw : MemLp w ∞ μw) (p : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (fun ω ↦ Real.exp (κw w ω * t)) p μw ≤
      ENNReal.ofReal (Real.exp ((eLpNorm w ∞ μw).toReal * t)) := by
  simpa only [measure_univ, ENNReal.one_rpow, one_mul] using eLpNorm_exp_κw_mul_le μw hw p ht

/-- Probability-measure specialization of `eLpNorm_κw_mul_exp_κw_mul_le`. -/
theorem eLpNorm_κw_mul_exp_κw_mul_le_of_isProbabilityMeasure {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {c : PhaseChoice} {Ωw : Type*}
    [MeasurableSpace Ωw] (μw : Measure Ωw) [IsProbabilityMeasure μw]
    {w : Ωw → KernelSpace D c} (hw : MemLp w ∞ μw) (p : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (fun ω ↦ κw w ω * Real.exp (κw w ω * t)) p μw ≤
      ENNReal.ofReal ((eLpNorm w ∞ μw).toReal * Real.exp ((eLpNorm w ∞ μw).toReal * t)) := by
  simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
    eLpNorm_κw_mul_exp_κw_mul_le μw hw p ht

/-- Probability-measure real `L^p` bound for `ω ↦ exp(κ_w(ω) t)`. -/
theorem eLpNorm_toReal_exp_κw_mul_le_of_isProbabilityMeasure {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {c : PhaseChoice} {Ωw : Type*}
    [MeasurableSpace Ωw] (μw : Measure Ωw) [IsProbabilityMeasure μw]
    {w : Ωw → KernelSpace D c} (hw : MemLp w ∞ μw) (p : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    (eLpNorm (fun ω ↦ Real.exp (κw w ω * t)) p μw).toReal ≤
      Real.exp ((eLpNorm w ∞ μw).toReal * t) := by
  simpa only [Measure.real_def, measure_univ, ENNReal.toReal_one, Real.one_rpow, one_mul] using
    eLpNorm_toReal_exp_κw_mul_le μw hw p ht

/-- Probability-measure real `L^p` bound for `ω ↦ κ_w(ω) exp(κ_w(ω) t)`. -/
theorem eLpNorm_toReal_κw_mul_exp_κw_mul_le_of_isProbabilityMeasure {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {c : PhaseChoice} {Ωw : Type*}
    [MeasurableSpace Ωw] (μw : Measure Ωw) [IsProbabilityMeasure μw]
    {w : Ωw → KernelSpace D c} (hw : MemLp w ∞ μw) (p : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    (eLpNorm (fun ω ↦ κw w ω * Real.exp (κw w ω * t)) p μw).toReal ≤
      (eLpNorm w ∞ μw).toReal * Real.exp ((eLpNorm w ∞ μw).toReal * t) := by
  simpa only [Measure.real_def, measure_univ, ENNReal.toReal_one, Real.one_rpow, one_mul] using
    eLpNorm_toReal_κw_mul_exp_κw_mul_le μw hw p ht

/-- `manuscript.tex:2087-2088`: on any finite measure space (in particular a probability space),
`hyp:wBounded` (`w ∈ L^∞(Ω_w, W(X))`) implies `hyp:exponential` (`HasExponentialKernelMoments`)
for every exponent `p : ℝ≥0∞`. -/
theorem hasExponentialKernelMoments_of_memLp_top {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] {c : PhaseChoice} {Ωw : Type*} [MeasurableSpace Ωw] (μw : Measure Ωw)
    [IsFiniteMeasure μw] {w : Ωw → KernelSpace D c} (hw : MemLp w ∞ μw) (p : ℝ≥0∞) :
    HasExponentialKernelMoments μw w p := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [memLp_iff]
    refine (eLpNorm_exp_κw_mul_le μw hw p ht).trans_lt ?_
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (measure_ne_top _ _))
      ENNReal.ofReal_lt_top
  · rw [memLp_iff]
    refine (eLpNorm_κw_mul_exp_κw_mul_le μw hw p ht).trans_lt ?_
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (measure_ne_top _ _))
      ENNReal.ofReal_lt_top

end BoundedImpliesExponential

end Papers.arxiv_2505_16343
