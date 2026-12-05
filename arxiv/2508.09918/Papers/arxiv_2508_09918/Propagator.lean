module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, Pablo Monzón,
   "Detectability via observability in a nonuniform framework: dual relationship with
   controllability and stabilizability", arXiv:2508.09918v1, https://arxiv.org/abs/2508.09918.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Carathéodory Transition Matrices for Linear Time-Varying Systems

Foundational linear time-varying (LTV) ODE infrastructure for `arXiv:2508.09918v1`:

- **Locally bounded measurable matrix and vector functions** (`IsLocallyBoundedMeasurable`):
  measurable matrix and vector curves on `ℝ` essentially bounded on every compact interval
  `[a, b]`, closed under negation, addition, subtraction, scalar multiplication, time reversal,
  transpose, matrix multiplication, matrix-vector product, and inner products.
- **Carathéodory state-transition matrix** (`transitionMatrix`): unique locally absolutely
  continuous fundamental solution `Φ_A(t, τ)` of `Φ_A(t, τ) = I + ∫_τ^t A(s) Φ_A(s, τ) ds` on
  `ℝ × ℝ`, together with cocycle identity `Φ_A(t, s) Φ_A(s, τ) = Φ_A(t, τ)`, invertibility,
  joint continuity, a.e. and classical forward/backward derivatives, Grönwall norm bounds, scalar
  shift `Φ_{A + c I}(t, τ) = exp(c (t - τ)) • Φ_A(t, τ)`, and exact `1 × 1` exponential formula.

## Main declarations

- `Papers.arxiv_2508_09918.IsLocallyBoundedMeasurable`
- `Papers.arxiv_2508_09918.transitionMatrix`
- `Papers.arxiv_2508_09918.transitionMatrix_mul`
- `Papers.arxiv_2508_09918.norm_transitionMatrix_le_exp_integral`
- `Papers.arxiv_2508_09918.transitionMatrix_add_smul_one`
- `Papers.arxiv_2508_09918.transitionMatrix_fin_one_of_hasDerivAt`

## Source correspondence

Corresponds to Section 1 of Huerta & Monzón (`arXiv:2508.09918v1`): standing measurability and
local boundedness assumptions on `A(t), B(t), C(t), D(t)` (p. 1) and the fundamental transition
matrix `Φ_A(t, τ)` of `\dot{x}(t) = A(t) x(t)`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2508_09918

open Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Topology

/-! ### 1. Locally Bounded Measurable Matrix and Vector Functions -/

section LocallyBoundedMeasurable

/-- A function `f : ℝ → α` into a normed group is locally bounded measurable if it is
`AEStronglyMeasurable` with respect to Lebesgue measure on `ℝ` and essentially bounded on every
compact interval `[a, b]`. -/
structure IsLocallyBoundedMeasurable {α : Type*} [NormedAddCommGroup α] (f : ℝ → α) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable f volume
  exists_bound_Icc : ∀ a b : ℝ, a ≤ b → ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), ‖f t‖ ≤ K

/-- Definitional unfolding of `IsLocallyBoundedMeasurable`. -/
theorem isLocallyBoundedMeasurable_def {α : Type*} [NormedAddCommGroup α] (f : ℝ → α) :
    IsLocallyBoundedMeasurable f ↔
      AEStronglyMeasurable f volume ∧
        ∀ a b : ℝ, a ≤ b → ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), ‖f t‖ ≤ K :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Characterization of `IsLocallyBoundedMeasurable` by measurability and compact bounds. -/
theorem isLocallyBoundedMeasurable_iff {α : Type*} [NormedAddCommGroup α] (f : ℝ → α) :
    IsLocallyBoundedMeasurable f ↔
      AEStronglyMeasurable f volume ∧
        ∀ a b : ℝ, a ≤ b → ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), ‖f t‖ ≤ K :=
  isLocallyBoundedMeasurable_def f

/-- A locally bounded measurable function is `AEStronglyMeasurable` on every compact interval. -/
theorem IsLocallyBoundedMeasurable.aestronglyMeasurable_Icc {α : Type*} [NormedAddCommGroup α]
    {f : ℝ → α} (hf : IsLocallyBoundedMeasurable f) (a b : ℝ) :
    AEStronglyMeasurable f (volume.restrict (Icc a b)) :=
  hf.aestronglyMeasurable.restrict

/-- Every locally bounded measurable function is integrable on every compact interval `[a, b]`. -/
theorem IsLocallyBoundedMeasurable.integrableOn_Icc {α : Type*} [NormedAddCommGroup α]
    {f : ℝ → α} (hf : IsLocallyBoundedMeasurable f) (a b : ℝ) :
    IntegrableOn f (Icc a b) := by
  rcases le_total a b with hab | hba
  · obtain ⟨K, hK⟩ := hf.exists_bound_Icc a b hab
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := max K 0)).mono'
      hf.aestronglyMeasurable.restrict ?_
    filter_upwards [hK] with t ht
    simpa [Real.norm_of_nonneg (le_max_right K 0)] using ht.trans (le_max_left K 0)
  · rcases hba.eq_or_lt with rfl | hlt
    · obtain ⟨K, hK⟩ := hf.exists_bound_Icc b b le_rfl
      refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := max K 0)).mono'
        hf.aestronglyMeasurable.restrict ?_
      filter_upwards [hK] with t ht
      simpa [Real.norm_of_nonneg (le_max_right K 0)] using ht.trans (le_max_left K 0)
    · rw [Icc_eq_empty (not_le_of_gt hlt)]
      exact integrableOn_empty

/-- Every locally bounded measurable function is interval integrable on any `a..b`. -/
theorem IsLocallyBoundedMeasurable.intervalIntegrable {α : Type*} [NormedAddCommGroup α]
    {f : ℝ → α} (hf : IsLocallyBoundedMeasurable f) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hf.integrableOn_Icc a b)
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr (hf.integrableOn_Icc b a)).symm

/-- Pointwise norm preserves `IsLocallyBoundedMeasurable`. -/
theorem IsLocallyBoundedMeasurable.norm {α : Type*} [NormedAddCommGroup α]
    {f : ℝ → α} (hf : IsLocallyBoundedMeasurable f) :
    IsLocallyBoundedMeasurable (fun t ↦ ‖f t‖) := by
  refine ⟨continuous_norm.comp_aestronglyMeasurable hf.aestronglyMeasurable, fun a b hab ↦ ?_⟩
  obtain ⟨K, hK⟩ := hf.exists_bound_Icc a b hab
  refine ⟨max K 0, ?_⟩
  filter_upwards [hK] with t ht
  simpa [Real.norm_of_nonneg (norm_nonneg (f t)), Real.norm_of_nonneg (le_max_right K 0)]
    using ht.trans (le_max_left K 0)

/-- Congruence along pointwise equality preserves `IsLocallyBoundedMeasurable`. -/
theorem IsLocallyBoundedMeasurable.congr_fun {α : Type*} [NormedAddCommGroup α]
    {f g : ℝ → α} (hf : IsLocallyBoundedMeasurable f) (h : ∀ t, g t = f t) :
    IsLocallyBoundedMeasurable g := by
  have heq : g = f := funext h
  rwa [heq]

/-- Every continuous function `ℝ → α` is locally bounded measurable. -/
theorem isLocallyBoundedMeasurable_of_continuous {α : Type*} [NormedAddCommGroup α]
    {f : ℝ → α} (hf : Continuous f) : IsLocallyBoundedMeasurable f := by
  refine ⟨hf.aestronglyMeasurable, fun a b _ ↦ ?_⟩
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨K, ae_restrict_of_forall_mem measurableSet_Icc hK⟩

/-- Every constant function `ℝ → α` is locally bounded measurable. -/
theorem isLocallyBoundedMeasurable_const {α : Type*} [NormedAddCommGroup α] (c : α) :
    IsLocallyBoundedMeasurable (fun _ : ℝ ↦ c) :=
  isLocallyBoundedMeasurable_of_continuous continuous_const

/-- Globally bounded `AEStronglyMeasurable` functions are locally bounded measurable. -/
theorem isLocallyBoundedMeasurable_of_bounded {α : Type*} [NormedAddCommGroup α]
    {f : ℝ → α} (hm : AEStronglyMeasurable f volume) (hb : ∃ K : ℝ, ∀ t : ℝ, ‖f t‖ ≤ K) :
    IsLocallyBoundedMeasurable f := by
  obtain ⟨K, hK⟩ := hb
  exact ⟨hm, fun _ _ _ ↦ ⟨K, Eventually.of_forall hK⟩⟩

/-- Negation preserves `IsLocallyBoundedMeasurable`. -/
theorem IsLocallyBoundedMeasurable.neg {α : Type*} [NormedAddCommGroup α]
    {f : ℝ → α} (hf : IsLocallyBoundedMeasurable f) :
    IsLocallyBoundedMeasurable (fun t ↦ -f t) := by
  refine ⟨hf.aestronglyMeasurable.neg, fun a b hab ↦ ?_⟩
  obtain ⟨K, hK⟩ := hf.exists_bound_Icc a b hab
  refine ⟨K, ?_⟩
  filter_upwards [hK] with t ht
  simpa only [norm_neg] using ht

/-- Pointwise addition preserves `IsLocallyBoundedMeasurable`. -/
theorem IsLocallyBoundedMeasurable.add {α : Type*} [NormedAddCommGroup α]
    {f g : ℝ → α} (hf : IsLocallyBoundedMeasurable f) (hg : IsLocallyBoundedMeasurable g) :
    IsLocallyBoundedMeasurable (fun t ↦ f t + g t) := by
  refine ⟨hf.aestronglyMeasurable.add hg.aestronglyMeasurable, fun a b hab ↦ ?_⟩
  obtain ⟨Kf, hKf⟩ := hf.exists_bound_Icc a b hab
  obtain ⟨Kg, hKg⟩ := hg.exists_bound_Icc a b hab
  refine ⟨Kf + Kg, ?_⟩
  filter_upwards [hKf, hKg] with t htf htg
  exact (norm_add_le _ _).trans (add_le_add htf htg)

/-- Pointwise subtraction preserves `IsLocallyBoundedMeasurable`. -/
theorem IsLocallyBoundedMeasurable.sub {α : Type*} [NormedAddCommGroup α]
    {f g : ℝ → α} (hf : IsLocallyBoundedMeasurable f) (hg : IsLocallyBoundedMeasurable g) :
    IsLocallyBoundedMeasurable (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Constant real scalar multiplication preserves `IsLocallyBoundedMeasurable`. -/
theorem IsLocallyBoundedMeasurable.smul_real {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] (c : ℝ) {f : ℝ → α} (hf : IsLocallyBoundedMeasurable f) :
    IsLocallyBoundedMeasurable (fun t ↦ c • f t) := by
  refine ⟨hf.aestronglyMeasurable.const_smul c, fun a b hab ↦ ?_⟩
  obtain ⟨K, hK⟩ := hf.exists_bound_Icc a b hab
  refine ⟨‖c‖ * max K 0, ?_⟩
  filter_upwards [hK] with t ht
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (ht.trans (le_max_left K 0)) (norm_nonneg c)

/-- Pointwise scalar-vector multiplication preserves `IsLocallyBoundedMeasurable`. -/
theorem IsLocallyBoundedMeasurable.smul_fun {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {c : ℝ → ℝ} {f : ℝ → α}
    (hc : IsLocallyBoundedMeasurable c) (hf : IsLocallyBoundedMeasurable f) :
    IsLocallyBoundedMeasurable (fun t ↦ c t • f t) := by
  refine ⟨hc.aestronglyMeasurable.smul hf.aestronglyMeasurable, fun a b hab ↦ ?_⟩
  obtain ⟨Kc, hKc⟩ := hc.exists_bound_Icc a b hab
  obtain ⟨Kf, hKf⟩ := hf.exists_bound_Icc a b hab
  refine ⟨max Kc 0 * max Kf 0, ?_⟩
  filter_upwards [hKc, hKf] with t htc htf
  rw [norm_smul]
  exact mul_le_mul (htc.trans (le_max_left Kc 0)) (htf.trans (le_max_left Kf 0))
    (norm_nonneg _) (le_max_right Kc 0)

/-- Time-reversal `t ↦ f (-t)` preserves `IsLocallyBoundedMeasurable`. -/
theorem IsLocallyBoundedMeasurable.comp_neg {α : Type*} [NormedAddCommGroup α]
    {f : ℝ → α} (hf : IsLocallyBoundedMeasurable f) :
    IsLocallyBoundedMeasurable (fun t ↦ f (-t)) := by
  have hmp : MeasurePreserving (fun t : ℝ ↦ 0 - t) (volume : Measure ℝ) (volume : Measure ℝ) :=
    Measure.measurePreserving_sub_left (volume : Measure ℝ) 0
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ f (-t)) volume := by
    convert hf.aestronglyMeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving using 2
    simp [Function.comp_apply]
  refine ⟨hmeas, fun a b hab ↦ ?_⟩
  obtain ⟨K, hK⟩ := hf.exists_bound_Icc (-b) (-a) (by linarith)
  refine ⟨K, (ae_restrict_iff' measurableSet_Icc).mpr ?_⟩
  have hK' : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Icc (-b) (-a) → ‖f s‖ ≤ K :=
    (ae_restrict_iff' measurableSet_Icc).mp hK
  filter_upwards [hmp.quasiMeasurePreserving.ae hK'] with t ht htab
  simp only [zero_sub] at ht
  exact ht ⟨by linarith [htab.2], by linarith [htab.1]⟩

/-- Matrix transpose `t ↦ (A t)ᵀ` preserves `IsLocallyBoundedMeasurable`. -/
theorem isLocallyBoundedMeasurable_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) :
    IsLocallyBoundedMeasurable (fun t ↦ (A t)ᵀ) := by
  let fCLM : Matrix ι κ ℝ →L[ℝ] Matrix κ ι ℝ :=
    ({ toFun := Matrix.transpose
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : Matrix ι κ ℝ →ₗ[ℝ] Matrix κ ι ℝ).toContinuousLinearMap
  refine ⟨fCLM.continuous.comp_aestronglyMeasurable hA.aestronglyMeasurable, fun a b hab ↦ ?_⟩
  obtain ⟨K, hK⟩ := hA.exists_bound_Icc a b hab
  refine ⟨K, ?_⟩
  filter_upwards [hK] with t ht
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  exact ht

/-- Pointwise matrix multiplication `t ↦ A t * B t` preserves `IsLocallyBoundedMeasurable`. -/
theorem isLocallyBoundedMeasurable_mul {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {A : ℝ → Matrix ι κ ℝ} {B : ℝ → Matrix κ μ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B) :
    IsLocallyBoundedMeasurable (fun t ↦ A t * B t) := by
  have hbil : IsBoundedBilinearMap ℝ (fun p : Matrix ι κ ℝ × Matrix κ μ ℝ ↦ p.1 * p.2) :=
    { add_left := Matrix.add_mul
      smul_left := fun c X Y ↦ Matrix.smul_mul c X Y
      add_right := Matrix.mul_add
      smul_right := fun c X Y ↦ Matrix.mul_smul X c Y
      bound := ⟨1, zero_lt_one, fun X Y ↦ by simpa using Matrix.l2_opNorm_mul X Y⟩ }
  refine ⟨hbil.continuous.comp_aestronglyMeasurable
    (hA.aestronglyMeasurable.prodMk hB.aestronglyMeasurable), fun a b hab ↦ ?_⟩
  obtain ⟨KA, hKA⟩ := hA.exists_bound_Icc a b hab
  obtain ⟨KB, hKB⟩ := hB.exists_bound_Icc a b hab
  refine ⟨max KA 0 * max KB 0, ?_⟩
  filter_upwards [hKA, hKB] with t htA htB
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul (htA.trans (le_max_left KA 0)) (htB.trans (le_max_left KB 0))
      (norm_nonneg _) (le_max_right KA 0))

/-- Pointwise matrix-vector action `t ↦ (EuclideanSpace.equiv ι ℝ).symm (A t *ᵥ x t)` preserves
`IsLocallyBoundedMeasurable`. -/
theorem isLocallyBoundedMeasurable_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ℝ → Matrix ι κ ℝ} {x : ℝ → EuclideanSpace ℝ κ}
    (hA : IsLocallyBoundedMeasurable A) (hx : IsLocallyBoundedMeasurable x) :
    IsLocallyBoundedMeasurable (fun t ↦ (EuclideanSpace.equiv ι ℝ).symm (A t *ᵥ x t)) := by
  have hbil : IsBoundedBilinearMap ℝ
      (fun p : Matrix ι κ ℝ × EuclideanSpace ℝ κ ↦
        (EuclideanSpace.equiv ι ℝ).symm (p.1 *ᵥ p.2)) :=
    { add_left := fun X Y v ↦ by
        change (EuclideanSpace.equiv ι ℝ).symm ((X + Y) *ᵥ v.ofLp) =
          (EuclideanSpace.equiv ι ℝ).symm (X *ᵥ v.ofLp) +
          (EuclideanSpace.equiv ι ℝ).symm (Y *ᵥ v.ofLp)
        rw [Matrix.add_mulVec, map_add]
      smul_left := fun c X v ↦ by
        change (EuclideanSpace.equiv ι ℝ).symm ((c • X) *ᵥ v.ofLp) =
          c • (EuclideanSpace.equiv ι ℝ).symm (X *ᵥ v.ofLp)
        rw [Matrix.smul_mulVec, map_smul]
      add_right := fun X u v ↦ by
        change (EuclideanSpace.equiv ι ℝ).symm (X *ᵥ (u.ofLp + v.ofLp)) =
          (EuclideanSpace.equiv ι ℝ).symm (X *ᵥ u.ofLp) +
          (EuclideanSpace.equiv ι ℝ).symm (X *ᵥ v.ofLp)
        rw [Matrix.mulVec_add, map_add]
      smul_right := fun c X v ↦ by
        change (EuclideanSpace.equiv ι ℝ).symm (X *ᵥ (c • v.ofLp)) =
          c • (EuclideanSpace.equiv ι ℝ).symm (X *ᵥ v.ofLp)
        rw [Matrix.mulVec_smul, map_smul]
      bound := ⟨1, zero_lt_one, fun X v ↦ by simpa using Matrix.l2_opNorm_mulVec X v⟩ }
  refine ⟨hbil.continuous.comp_aestronglyMeasurable
    (hA.aestronglyMeasurable.prodMk hx.aestronglyMeasurable), fun a b hab ↦ ?_⟩
  obtain ⟨KA, hKA⟩ := hA.exists_bound_Icc a b hab
  obtain ⟨Kx, hKx⟩ := hx.exists_bound_Icc a b hab
  refine ⟨max KA 0 * max Kx 0, ?_⟩
  filter_upwards [hKA, hKx] with t htA htx
  exact (Matrix.l2_opNorm_mulVec _ _).trans
    (mul_le_mul (htA.trans (le_max_left KA 0)) (htx.trans (le_max_left Kx 0))
      (norm_nonneg _) (le_max_right KA 0))

/-- Pointwise inner product `t ↦ inner ℝ (x t) (y t)` preserves `IsLocallyBoundedMeasurable`. -/
theorem isLocallyBoundedMeasurable_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : ℝ → E}
    (hx : IsLocallyBoundedMeasurable x) (hy : IsLocallyBoundedMeasurable y) :
    IsLocallyBoundedMeasurable (fun t ↦ inner ℝ (x t) (y t)) := by
  refine ⟨continuous_inner.comp_aestronglyMeasurable
    (hx.aestronglyMeasurable.prodMk hy.aestronglyMeasurable), fun a b hab ↦ ?_⟩
  obtain ⟨Kx, hKx⟩ := hx.exists_bound_Icc a b hab
  obtain ⟨Ky, hKy⟩ := hy.exists_bound_Icc a b hab
  refine ⟨max Kx 0 * max Ky 0, ?_⟩
  filter_upwards [hKx, hKy] with t htx hty
  exact (norm_inner_le_norm (x t) (y t)).trans
    (mul_le_mul (htx.trans (le_max_left Kx 0)) (hty.trans (le_max_left Ky 0))
      (norm_nonneg _) (le_max_right Kx 0))

end LocallyBoundedMeasurable

/-! ### 2. Carathéodory Matrix ODE Helpers & Transition Matrix -/

section TransitionMatrix

private noncomputable def mulLeftCLM {ι κ μ : Type*} [Fintype κ] [Fintype μ]
    (L : Matrix ι κ ℝ) :
    Matrix κ μ ℝ →L[ℝ] Matrix ι μ ℝ :=
  ({ toFun := fun M ↦ L * M
     map_add' := Matrix.mul_add L
     map_smul' := fun c M ↦ Matrix.mul_smul L c M } :
    Matrix κ μ ℝ →ₗ[ℝ] Matrix ι μ ℝ).toContinuousLinearMap

private noncomputable def mulRightCLM {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    (R : Matrix κ μ ℝ) :
    Matrix ι κ ℝ →L[ℝ] Matrix ι μ ℝ :=
  ({ toFun := fun M ↦ M * R
     map_add' := fun M N ↦ Matrix.add_mul M N R
     map_smul' := fun c M ↦ Matrix.smul_mul c M R } :
    Matrix ι κ ℝ →ₗ[ℝ] Matrix ι μ ℝ).toContinuousLinearMap

private noncomputable def transposeCLM {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Matrix ι κ ℝ →L[ℝ] Matrix κ ι ℝ :=
  ({ toFun := Matrix.transpose
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    Matrix ι κ ℝ →ₗ[ℝ] Matrix κ ι ℝ).toContinuousLinearMap

/-- Pulling a constant matrix factor out on the left of a matrix interval integral. -/
theorem const_mul_intervalIntegral {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq μ] {f : ℝ → Matrix κ μ ℝ} {a b : ℝ} (L : Matrix ι κ ℝ)
    (hf : IntervalIntegrable f volume a b) :
    L * (∫ s in a..b, f s) = ∫ s in a..b, L * f s :=
  ((mulLeftCLM L).intervalIntegral_comp_comm hf).symm

/-- Pulling a constant matrix factor out on the right of a matrix interval integral. -/
theorem intervalIntegral_mul_const {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] {f : ℝ → Matrix ι κ ℝ} {a b : ℝ} (R : Matrix κ μ ℝ)
    (hf : IntervalIntegrable f volume a b) :
    (∫ s in a..b, f s) * R = ∫ s in a..b, f s * R :=
  ((mulRightCLM R).intervalIntegral_comp_comm hf).symm

/-- Commuting matrix transpose with an interval integral. -/
theorem transpose_intervalIntegral {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {f : ℝ → Matrix ι κ ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ s in a..b, f s)ᵀ = ∫ s in a..b, (f s)ᵀ :=
  ((transposeCLM (ι := ι) (κ := κ)).intervalIntegral_comp_comm hf).symm

private lemma absolutelyContinuousOnInterval_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hdiff : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') :
    AbsolutelyContinuousOnInterval f a b := by
  have hint := (isLocallyBoundedMeasurable_of_continuous hf').integrableOn_Icc a b
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab hint).mpr fun r _ ↦ eq_add_of_sub_eq' (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hdiff s) (hf'.intervalIntegrable a r)).symm).1

private lemma isCaratheodory_matMul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) {a b : ℝ} (hab : a ≤ b) :
    ∃ k : ℝ → ℝ, ODE.IsCaratheodoryLipschitzOn (fun s X ↦ A s * X) a b k := by
  let toCLM : Matrix ι ι ℝ →L[ℝ] (Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ) :=
    ({ toFun := mulLeftCLM
       map_add' := fun X₁ X₂ ↦ by ext Y i j; simp [mulLeftCLM, Matrix.add_mul]
       map_smul' := fun c X ↦ by ext Y i j; simp [mulLeftCLM] } :
      Matrix ι ι ℝ →ₗ[ℝ] (Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ)).toContinuousLinearMap
  have hM_meas : AEStronglyMeasurable (fun s ↦ toCLM (A s)) (volume.restrict (Icc a b)) :=
    toCLM.continuous.comp_aestronglyMeasurable (hA.aestronglyMeasurable_Icc a b)
  obtain ⟨K, hK⟩ := hA.exists_bound_Icc a b hab
  have hM_int : IntegrableOn (fun s ↦ ‖toCLM (A s)‖) (Icc a b) := by
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := max K 0)).mono'
      hM_meas.norm ?_
    filter_upwards [hK] with s hs
    have hnorm : ‖toCLM (A s)‖ ≤ ‖A s‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun X ↦ Matrix.l2_opNorm_mul (A s) X
    have h1 : ‖toCLM (A s)‖ ≤ max K 0 := hnorm.trans (hs.trans (le_max_left K 0))
    simpa [Real.norm_of_nonneg (norm_nonneg (toCLM (A s))),
      Real.norm_of_nonneg (le_max_right K 0)] using h1
  refine ⟨fun s ↦ ‖toCLM (A s)‖, ?_⟩
  simpa [toCLM, mulLeftCLM] using
    ODE.isCaratheodoryLipschitzOn_linear hab hM_meas hM_int (integrableOn_zero (μ := volume))

/-- Global existence of a continuous fundamental matrix solution `Φ(t) = I + ∫_τ^t A(s) Φ(s) ds`
anchored at `τ` for any locally bounded measurable coefficient matrix `A`. -/
theorem exists_unique_fundamentalSol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (τ : ℝ) :
    ∃ Φ : ℝ → Matrix ι ι ℝ, Continuous Φ ∧
      ∀ t : ℝ, Φ t = 1 + ∫ s in τ..t, A s * Φ s := by
  have hex_Icc : ∀ N : ℕ, |τ| ≤ N →
      ∃ Φ : ℝ → Matrix ι ι ℝ, ContinuousOn Φ (Icc (-N : ℝ) N) ∧
        ∀ t ∈ Icc (-N : ℝ) N, Φ t = 1 + ∫ s in τ..t, A s * Φ s := by
    intro N hN
    have hτ_le : τ ≤ N := (le_abs_self τ).trans hN
    have h_le_τ : (-N : ℝ) ≤ τ := by linarith [neg_abs_le τ]
    obtain ⟨kR, hkR⟩ := isCaratheodory_matMul hA hτ_le
    obtain ⟨kL, hkL⟩ := isCaratheodory_matMul hA h_le_τ
    let ΦR := hkR.forwardSol (1 : Matrix ι ι ℝ)
    let ΦL := hkL.backwardSol (1 : Matrix ι ι ℝ)
    let Φ : ℝ → Matrix ι ι ℝ := fun t ↦ if t ≤ τ then ΦL t else ΦR t
    have hEqL : EqOn Φ ΦL (Icc (-N : ℝ) τ) := fun t ht ↦ by simp [Φ, ht.2]
    have hEqR : EqOn Φ ΦR (Icc τ N) := fun t ht ↦ by
      by_cases h : t ≤ τ
      · obtain rfl : t = τ := le_antisymm h ht.1
        simp [Φ, ΦL, ΦR]
      · simp [Φ, h]
    have hcont : ContinuousOn Φ (Icc (-N : ℝ) N) := by
      rw [← Icc_union_Icc_eq_Icc h_le_τ hτ_le]
      exact (hkL.continuousOn_backwardSol 1 |>.congr hEqL).union_of_isClosed
        (hkR.continuousOn_forwardSol 1 |>.congr hEqR) isClosed_Icc isClosed_Icc
    refine ⟨Φ, hcont, fun t ht ↦ ?_⟩
    rcases le_total t τ with htτ | hτt
    · have hmemL : t ∈ Icc (-N : ℝ) τ := ⟨ht.1, htτ⟩
      have hcongr : ∫ s in τ..t, A s * Φ s = ∫ s in τ..t, A s * ΦL s := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_ge htτ, mem_Ioc] at hs
        rw [hEqL ⟨ht.1.trans hs.1.le, hs.2⟩]
      rw [hEqL hmemL, hcongr, intervalIntegral.integral_symm t τ, ← sub_eq_add_neg]
      exact hkL.backwardSol_eq_sub_intervalIntegral 1 t hmemL
    · have hmemR : t ∈ Icc τ N := ⟨hτt, ht.2⟩
      have hcongr : ∫ s in τ..t, A s * Φ s = ∫ s in τ..t, A s * ΦR s := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le hτt, mem_Ioc] at hs
        rw [hEqR ⟨hs.1.le, hs.2.trans ht.2⟩]
      rw [hEqR hmemR, hcongr]
      exact hkR.forwardSol_eq_add_intervalIntegral 1 t hmemR
  have huniq_Icc : ∀ {Φ₁ Φ₂ : ℝ → Matrix ι ι ℝ} {a b : ℝ},
      τ ∈ Icc a b → ContinuousOn Φ₁ (Icc a b) → ContinuousOn Φ₂ (Icc a b) →
      (∀ t ∈ Icc a b, Φ₁ t = 1 + ∫ s in τ..t, A s * Φ₁ s) →
      (∀ t ∈ Icc a b, Φ₂ t = 1 + ∫ s in τ..t, A s * Φ₂ s) →
      EqOn Φ₁ Φ₂ (Icc a b) := by
    intro Φ₁ Φ₂ a b hτ hc₁ hc₂ hs₁ hs₂ t ht
    obtain ⟨kR, hkR⟩ := isCaratheodory_matMul hA hτ.2
    obtain ⟨kL, hkL⟩ := isCaratheodory_matMul hA hτ.1
    rcases le_total t τ with htτ | hτt
    · have h1 := hkL.eqOn_backwardSol_of_eq_sub_intervalIntegral
        (hc₁.mono (Icc_subset_Icc_right hτ.2)) fun r hr ↦ by
          have h := hs₁ r ⟨hr.1, hr.2.trans hτ.2⟩
          rwa [intervalIntegral.integral_symm r τ, ← sub_eq_add_neg] at h
      have h2 := hkL.eqOn_backwardSol_of_eq_sub_intervalIntegral
        (hc₂.mono (Icc_subset_Icc_right hτ.2)) fun r hr ↦ by
          have h := hs₂ r ⟨hr.1, hr.2.trans hτ.2⟩
          rwa [intervalIntegral.integral_symm r τ, ← sub_eq_add_neg] at h
      exact (h1 ⟨ht.1, htτ⟩).trans (h2 ⟨ht.1, htτ⟩).symm
    · have h1 := hkR.eqOn_forwardSol_of_eq_add_intervalIntegral
        (hc₁.mono (Icc_subset_Icc_left hτ.1)) fun r hr ↦ hs₁ r ⟨hτ.1.trans hr.1, hr.2⟩
      have h2 := hkR.eqOn_forwardSol_of_eq_add_intervalIntegral
        (hc₂.mono (Icc_subset_Icc_left hτ.1)) fun r hr ↦ hs₂ r ⟨hτ.1.trans hr.1, hr.2⟩
      exact (h1 ⟨hτt, ht.2⟩).trans (h2 ⟨hτt, ht.2⟩).symm
  let N₀ : ℕ := Nat.ceil |τ| + 1
  have hex_n : ∀ n : ℕ, ∃ Φ : ℝ → Matrix ι ι ℝ,
      ContinuousOn Φ (Icc (-(N₀ + n : ℕ) : ℝ) (N₀ + n : ℕ)) ∧
      ∀ t ∈ Icc (-(N₀ + n : ℕ) : ℝ) (N₀ + n : ℕ), Φ t = 1 + ∫ s in τ..t, A s * Φ s := by
    intro n
    refine hex_Icc (N₀ + n) ?_
    have := Nat.le_ceil |τ|
    push_cast [N₀]
    linarith
  choose Φn hΦn_cont hΦn_sol using hex_n
  have hcompat : ∀ m n : ℕ, m ≤ n →
      EqOn (Φn m) (Φn n) (Icc (-(N₀ + m : ℕ) : ℝ) (N₀ + m : ℕ)) := by
    intro m n hmn
    have hτm : τ ∈ Icc (-(N₀ + m : ℕ) : ℝ) (N₀ + m : ℕ) := by
      have := Nat.le_ceil |τ|
      constructor <;> push_cast [N₀] <;> linarith [neg_abs_le τ, le_abs_self τ]
    have hmnR : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    have hsub : Icc (-(N₀ + m : ℕ) : ℝ) (N₀ + m : ℕ) ⊆
        Icc (-(N₀ + n : ℕ) : ℝ) (N₀ + n : ℕ) := by
      refine Icc_subset_Icc ?_ ?_ <;> push_cast <;> linarith
    exact huniq_Icc hτm (hΦn_cont m) ((hΦn_cont n).mono hsub)
      (hΦn_sol m) (fun t ht ↦ hΦn_sol n t (hsub ht))
  let idx : ℝ → ℕ := fun t ↦ Nat.ceil |t| + 1
  let Φ : ℝ → Matrix ι ι ℝ := fun t ↦ Φn (idx t) t
  have hΦ_eq_on : ∀ n : ℕ, EqOn Φ (Φn n) (Icc (-(N₀ + n : ℕ) : ℝ) (N₀ + n : ℕ)) := by
    intro n t ht
    rcases le_total (idx t) n with hle | hle
    · exact hcompat (idx t) n hle (by
        have := Nat.le_ceil |t|
        constructor <;> push_cast [N₀, idx] <;> linarith [neg_abs_le t, le_abs_self t])
    · exact (hcompat n (idx t) hle ht).symm
  have hcont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro t
    let n := idx t
    have ht_int : t ∈ Ioo (-(N₀ + n : ℕ) : ℝ) (N₀ + n : ℕ) := by
      have := Nat.le_ceil |t|
      constructor <;> push_cast [N₀, n, idx] <;> linarith [neg_abs_le t, le_abs_self t,
        Nat.cast_nonneg (α := ℝ) N₀]
    have hnhds : Icc (-(N₀ + n : ℕ) : ℝ) (N₀ + n : ℕ) ∈ 𝓝 t :=
      Icc_mem_nhds ht_int.1 ht_int.2
    exact ((hΦn_cont n).continuousAt hnhds).congr
      (Eventually.mono hnhds fun s hs ↦ (hΦ_eq_on n hs).symm)
  refine ⟨Φ, hcont, fun t ↦ ?_⟩
  let n := max (Nat.ceil |τ|) (Nat.ceil |t|) + 1
  have ht_mem : t ∈ Icc (-(N₀ + n : ℕ) : ℝ) (N₀ + n : ℕ) := by
    have := Nat.le_ceil |t|
    have hle : (Nat.ceil |t| : ℝ) ≤ n :=
      Nat.cast_le.mpr (le_trans (le_max_right _ _) (Nat.le_succ _))
    constructor <;> push_cast [N₀] <;> linarith [neg_abs_le t, le_abs_self t,
      Nat.cast_nonneg (α := ℝ) N₀]
  have hτ_mem : τ ∈ Icc (-(N₀ + n : ℕ) : ℝ) (N₀ + n : ℕ) := by
    have := Nat.le_ceil |τ|
    have hle : (Nat.ceil |τ| : ℝ) ≤ n :=
      Nat.cast_le.mpr (le_trans (le_max_left _ _) (Nat.le_succ _))
    constructor <;> push_cast [N₀] <;> linarith [neg_abs_le τ, le_abs_self τ,
      Nat.cast_nonneg (α := ℝ) N₀]
  have hcongr : ∫ s in τ..t, A s * Φ s = ∫ s in τ..t, A s * Φn n s := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    have hs_uIcc : s ∈ uIcc τ t := uIoc_subset_uIcc hs
    rw [uIcc] at hs_uIcc
    have hs_Icc : s ∈ Icc (-(N₀ + n : ℕ) : ℝ) (N₀ + n : ℕ) :=
      ⟨(le_min hτ_mem.1 ht_mem.1).trans hs_uIcc.1, hs_uIcc.2.trans (max_le hτ_mem.2 ht_mem.2)⟩
    rw [hΦ_eq_on n hs_Icc]
  rw [hΦ_eq_on n ht_mem, hΦn_sol n t ht_mem, hcongr]

/-- The Carathéodory state-transition matrix `Φ_A(t, τ)` for a linear time-varying matrix
function `A : ℝ → Matrix ι ι ℝ`. When `A` is locally bounded measurable,
`t ↦ transitionMatrix A t τ` is the unique continuous solution of
`Φ(t) = I + ∫_τ^t A(s) Φ(s) ds`. -/
@[expose]
noncomputable def transitionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (t τ : ℝ) : Matrix ι ι ℝ := by
  classical
  exact if hA : IsLocallyBoundedMeasurable A then
    (exists_unique_fundamentalSol hA τ).choose t
  else 1

/-- Definitional unfolding of `transitionMatrix`. -/
theorem transitionMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (t τ : ℝ) :
    transitionMatrix A t τ = by
      classical
      exact if hA : IsLocallyBoundedMeasurable A then
        (exists_unique_fundamentalSol hA τ).choose t
      else 1 :=
  rfl

/-- Integral equation `Φ_A(t, τ) = I + ∫_τ^t A(s) Φ_A(s, τ) ds` for the transition matrix. -/
theorem transitionMatrix_eq_one_add_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (t τ : ℝ) :
    transitionMatrix A t τ = 1 + ∫ s in τ..t, A s * transitionMatrix A s τ := by
  classical
  simp only [transitionMatrix, hA, ↓reduceDIte]
  exact (exists_unique_fundamentalSol hA τ).choose_spec.2 t

@[simp, grind =]
theorem transitionMatrix_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (τ : ℝ) :
    transitionMatrix A τ τ = 1 := by
  rw [transitionMatrix_eq_one_add_integral hA τ τ, intervalIntegral.integral_same, add_zero]

/-- Continuity of `t ↦ Φ_A(t, τ)` in the first time argument. -/
theorem continuous_transitionMatrix_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (τ : ℝ) :
    Continuous (fun t ↦ transitionMatrix A t τ) := by
  classical
  simp only [transitionMatrix, hA, ↓reduceDIte]
  exact (exists_unique_fundamentalSol hA τ).choose_spec.1

/-- `t ↦ Φ_A(t, τ)` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_transitionMatrix_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (τ : ℝ) :
    IsLocallyBoundedMeasurable (fun t ↦ transitionMatrix A t τ) :=
  isLocallyBoundedMeasurable_of_continuous (continuous_transitionMatrix_left hA τ)

/-- For any `a b : ℝ`, `Φ_A(b, τ) = Φ_A(a, τ) + ∫_a^b A(s) Φ_A(s, τ) ds`. -/
theorem transitionMatrix_eq_add_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (τ a b : ℝ) :
    transitionMatrix A b τ =
      transitionMatrix A a τ + ∫ s in a..b, A s * transitionMatrix A s τ := by
  have hint : ∀ u v : ℝ,
      IntervalIntegrable (fun s ↦ A s * transitionMatrix A s τ) volume u v := fun u v ↦
    (isLocallyBoundedMeasurable_mul hA
      (isLocallyBoundedMeasurable_transitionMatrix_left hA τ)).intervalIntegrable u v
  rw [transitionMatrix_eq_one_add_integral hA b τ, transitionMatrix_eq_one_add_integral hA a τ,
    ← intervalIntegral.integral_add_adjacent_intervals (hint τ a) (hint a b)]
  abel

/-- `t ↦ Φ_A(t, τ)` is absolutely continuous on every compact interval `[a, b]`. -/
theorem absolutelyContinuousOnInterval_transitionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (τ a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ transitionMatrix A t τ) a b := by
  have hsub : ∀ t ∈ Icc (min a b) (max a b),
      transitionMatrix A t τ = transitionMatrix A (min a b) τ +
        ∫ s in (min a b)..t, A s * transitionMatrix A s τ :=
    fun t _ ↦ transitionMatrix_eq_add_integral hA τ (min a b) t
  have hAC := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    min_le_max
    (isLocallyBoundedMeasurable_mul hA
      (isLocallyBoundedMeasurable_transitionMatrix_left hA τ) |>.integrableOn_Icc _ _)).mpr
    hsub).1
  rcases le_total a b with hab | hba
  · simpa only [min_eq_left hab, max_eq_right hab] using hAC
  · simpa only [min_eq_right hba, max_eq_left hba] using hAC.symm

/-- Almost everywhere differentiability `d/dt Φ_A(t, τ) = A(t) Φ_A(t, τ)` on `ℝ`. -/
theorem ae_hasDerivAt_transitionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (τ : ℝ) :
    ∀ᵐ t, HasDerivAt (fun r ↦ transitionMatrix A r τ) (A t * transitionMatrix A t τ) t := by
  have hN : ∀ N : ℕ, ∀ᵐ t, t ∈ Ioo (-N : ℝ) N →
      HasDerivAt (fun r ↦ transitionMatrix A r τ) (A t * transitionMatrix A t τ) t := by
    intro N
    have hle : (-N : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hsub : ∀ t ∈ Icc (-N : ℝ) N,
        transitionMatrix A t τ = transitionMatrix A (-N : ℝ) τ +
          ∫ s in (-N : ℝ)..t, A s * transitionMatrix A s τ :=
      fun t _ ↦ transitionMatrix_eq_add_integral hA τ (-N : ℝ) t
    have hae := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hle (isLocallyBoundedMeasurable_mul hA
        (isLocallyBoundedMeasurable_transitionMatrix_left hA τ) |>.integrableOn_Icc _ _)).mpr
      hsub).2
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with t ht ht_mem
    exact ht (Ioo_subset_Icc_self ht_mem)
  filter_upwards [ae_all_iff.mpr hN] with t ht
  obtain ⟨N, _⟩ := exists_nat_gt |t|
  exact ht N ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

/-- Classical differentiability `d/dt Φ_A(t, τ) = A(t) Φ_A(t, τ)` when `A` is continuous. -/
theorem hasDerivAt_transitionMatrix_of_continuous {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : Continuous A) (t τ : ℝ) :
    HasDerivAt (fun r ↦ transitionMatrix A r τ) (A t * transitionMatrix A t τ) t := by
  have hAm := isLocallyBoundedMeasurable_of_continuous hA
  have hcont : Continuous (fun s ↦ A s * transitionMatrix A s τ) :=
    hA.matrix_mul (continuous_transitionMatrix_left hAm τ)
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun s ↦ A s * transitionMatrix A s τ) volume u v :=
    fun u v ↦ hcont.intervalIntegrable u v
  have hd := (intervalIntegral.integral_hasDerivAt_right (hint τ t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt).const_add
    (1 : Matrix ι ι ℝ)
  exact hd.congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ transitionMatrix_eq_one_add_integral hAm r τ)

/-- Uniqueness of continuous solutions to `Φ(t) = I + ∫_τ^t A(s) Φ(s) ds` on `[a, b]`. -/
theorem eq_transitionMatrix_of_eq_one_add_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A)
    {Φ : ℝ → Matrix ι ι ℝ} {τ a b : ℝ} (hτ : τ ∈ Icc a b)
    (hcont : ContinuousOn Φ (Icc a b))
    (hsol : ∀ t ∈ Icc a b, Φ t = 1 + ∫ s in τ..t, A s * Φ s) :
    ∀ t ∈ Icc a b, Φ t = transitionMatrix A t τ := by
  intro t ht
  obtain ⟨kR, hkR⟩ := isCaratheodory_matMul hA hτ.2
  obtain ⟨kL, hkL⟩ := isCaratheodory_matMul hA hτ.1
  rcases le_total t τ with htτ | hτt
  · have h1 := hkL.eqOn_backwardSol_of_eq_sub_intervalIntegral
      (hcont.mono (Icc_subset_Icc_right hτ.2)) fun r hr ↦ by
        have h := hsol r ⟨hr.1, hr.2.trans hτ.2⟩
        rwa [intervalIntegral.integral_symm r τ, ← sub_eq_add_neg] at h
    have h2 := hkL.eqOn_backwardSol_of_eq_sub_intervalIntegral
      ((continuous_transitionMatrix_left hA τ).continuousOn.mono (Icc_subset_Icc_right hτ.2))
      fun r hr ↦ by
        have h := transitionMatrix_eq_one_add_integral hA r τ
        rwa [intervalIntegral.integral_symm r τ, ← sub_eq_add_neg] at h
    exact (h1 ⟨ht.1, htτ⟩).trans (h2 ⟨ht.1, htτ⟩).symm
  · have h1 := hkR.eqOn_forwardSol_of_eq_add_intervalIntegral
      (hcont.mono (Icc_subset_Icc_left hτ.1)) fun r hr ↦ hsol r ⟨hτ.1.trans hr.1, hr.2⟩
    have h2 := hkR.eqOn_forwardSol_of_eq_add_intervalIntegral
      ((continuous_transitionMatrix_left hA τ).continuousOn.mono (Icc_subset_Icc_left hτ.1))
      fun r hr ↦ transitionMatrix_eq_one_add_integral hA r τ
    exact (h1 ⟨hτt, ht.2⟩).trans (h2 ⟨hτt, ht.2⟩).symm

/-- Global uniqueness for Carathéodory (locally AC, a.e. differentiable) solutions of
`Φ'(t) = A(t) Φ(t)`, `Φ(τ) = I`. -/
theorem eq_transitionMatrix_of_ae_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A)
    {Φ : ℝ → Matrix ι ι ℝ} (τ : ℝ)
    (hcont : Continuous Φ)
    (hac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval Φ a b)
    (hdiff : ∀ᵐ t, HasDerivAt Φ (A t * Φ t) t) (hinit : Φ τ = 1) (t : ℝ) :
    Φ t = transitionMatrix A t τ := by
  let a := min τ t
  let b := max τ t
  have hab : a ≤ b := min_le_max
  have hint : IntegrableOn (fun s ↦ A s * Φ s) (Icc a b) :=
    (isLocallyBoundedMeasurable_mul hA
      (isLocallyBoundedMeasurable_of_continuous hcont)).integrableOn_Icc a b
  have hae : ∀ᵐ s ∂volume.restrict (Icc a b), HasDerivAt Φ (A s * Φ s) s :=
    ae_restrict_of_ae hdiff
  have hint_eq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab hint).mp ⟨hac a b hab, hae⟩
  have hint_i : ∀ u v : ℝ, IntervalIntegrable (fun s ↦ A s * Φ s) volume u v :=
    fun u v ↦ (isLocallyBoundedMeasurable_mul hA
      (isLocallyBoundedMeasurable_of_continuous hcont)).intervalIntegrable u v
  refine eq_transitionMatrix_of_eq_one_add_integral hA
    ⟨min_le_left τ t, le_max_left τ t⟩ hcont.continuousOn (fun r hr ↦ ?_) t
    ⟨min_le_right τ t, le_max_right τ t⟩
  have h1 := hint_eq r hr
  have h2 := hint_eq τ ⟨min_le_left τ t, le_max_left τ t⟩
  rw [hinit] at h2
  have hdiff_sub : Φ r - 1 = (∫ s in a..r, A s * Φ s) - ∫ s in a..τ, A s * Φ s := by
    rw [h1, h2]; abel
  rw [intervalIntegral.integral_interval_sub_left (hint_i a r) (hint_i a τ)] at hdiff_sub
  exact eq_add_of_sub_eq' hdiff_sub

/-- Global uniqueness for classical differentiable solutions of `Φ'(t) = A(t) Φ(t)`, `Φ(τ) = I`. -/
theorem eq_transitionMatrix_of_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A)
    {Φ : ℝ → Matrix ι ι ℝ} (τ : ℝ)
    (hdiff : ∀ t : ℝ, HasDerivAt Φ (A t * Φ t) t) (hinit : Φ τ = 1) (t : ℝ) :
    Φ t = transitionMatrix A t τ := by
  have hcont : Continuous Φ := continuous_iff_continuousAt.mpr fun r ↦ (hdiff r).continuousAt
  have hac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval Φ a b := by
    intro a b hab
    have hint := (isLocallyBoundedMeasurable_mul hA
      (isLocallyBoundedMeasurable_of_continuous hcont)).integrableOn_Icc a b
    exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab hint).mpr fun r _ ↦ eq_add_of_sub_eq' (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hdiff s) ((isLocallyBoundedMeasurable_mul hA
        (isLocallyBoundedMeasurable_of_continuous hcont)).intervalIntegrable a r)).symm).1
  exact eq_transitionMatrix_of_ae_hasDerivAt hA τ hcont hac (Eventually.of_forall hdiff) hinit t

/-- Cocycle (semigroup) identity `Φ_A(t, s) * Φ_A(s, τ) = Φ_A(t, τ)` for all `t, s, τ ∈ ℝ`. -/
theorem transitionMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (t s τ : ℝ) :
    transitionMatrix A t s * transitionMatrix A s τ = transitionMatrix A t τ := by
  let M : Matrix ι ι ℝ := transitionMatrix A s τ
  let Φ : ℝ → Matrix ι ι ℝ := fun r ↦ transitionMatrix A r s * M
  have hΦ_cont : Continuous Φ :=
    (continuous_transitionMatrix_left hA s).matrix_mul continuous_const
  have hΦ_ac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval Φ a b := by
    intro a b _
    have hlip : LipschitzWith ‖M‖₊ (fun X : Matrix ι ι ℝ ↦ X * M) :=
      LipschitzWith.of_dist_le_mul fun X Y ↦ by
        simpa [dist_eq_norm, sub_mul, mul_comm] using Matrix.l2_opNorm_mul (X - Y) M
    exact hlip.comp_absolutelyContinuousOnInterval
      (absolutelyContinuousOnInterval_transitionMatrix hA s a b)
  have hΦ_diff : ∀ᵐ r, HasDerivAt Φ (A r * Φ r) r := by
    filter_upwards [ae_hasDerivAt_transitionMatrix hA s] with r hr
    exact (hr.mul_const M).congr_deriv (by simp [Φ, Matrix.mul_assoc])
  let a := min s t
  let b := max s t
  have hab : a ≤ b := min_le_max
  have hΦ_int : ∀ u v : ℝ, IntervalIntegrable (fun r ↦ A r * Φ r) volume u v :=
    fun u v ↦ (isLocallyBoundedMeasurable_mul hA
      (isLocallyBoundedMeasurable_of_continuous hΦ_cont)).intervalIntegrable u v
  have hΦ_sol : ∀ r ∈ Icc a b, Φ r = M + ∫ u in s..r, A u * Φ u := by
    have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab ((isLocallyBoundedMeasurable_mul hA
        (isLocallyBoundedMeasurable_of_continuous hΦ_cont)).integrableOn_Icc a b)).mp
      ⟨hΦ_ac a b hab, ae_restrict_of_ae hΦ_diff⟩
    intro r hr
    have h1 := heq r hr
    have h2 := heq s ⟨min_le_left s t, le_max_left s t⟩
    have hs0 : Φ s = M := by simp [Φ, M, transitionMatrix_self hA s]
    rw [hs0] at h2
    have hdiff_sub : Φ r - M = (∫ u in a..r, A u * Φ u) - ∫ u in a..s, A u * Φ u := by
      rw [h1, h2]; abel
    rw [intervalIntegral.integral_interval_sub_left (hΦ_int a r) (hΦ_int a s)] at hdiff_sub
    exact eq_add_of_sub_eq' hdiff_sub
  have hΨ_sol : ∀ r ∈ Icc a b,
      transitionMatrix A r τ = M + ∫ u in s..r, A u * transitionMatrix A u τ :=
    fun r _ ↦ transitionMatrix_eq_add_integral hA τ s r
  obtain ⟨kR, hkR⟩ := isCaratheodory_matMul hA (le_max_left s t)
  obtain ⟨kL, hkL⟩ := isCaratheodory_matMul hA (min_le_left s t)
  rcases le_total t s with hts | hst
  · have h1 := hkL.eqOn_backwardSol_of_eq_sub_intervalIntegral
      (hΦ_cont.continuousOn.mono (Icc_subset_Icc_right (le_max_left s t))) (p_b := M) fun r hr ↦ by
        have h := hΦ_sol r ⟨hr.1, hr.2.trans (le_max_left s t)⟩
        rwa [intervalIntegral.integral_symm r s, ← sub_eq_add_neg] at h
    have h2 := hkL.eqOn_backwardSol_of_eq_sub_intervalIntegral
      ((continuous_transitionMatrix_left hA τ).continuousOn.mono
        (Icc_subset_Icc_right (le_max_left s t))) (p_b := M) fun r hr ↦ by
        have h := hΨ_sol r ⟨hr.1, hr.2.trans (le_max_left s t)⟩
        rwa [intervalIntegral.integral_symm r s, ← sub_eq_add_neg] at h
    exact (h1 ⟨min_le_right s t, hts⟩).trans (h2 ⟨min_le_right s t, hts⟩).symm
  · have h1 := hkR.eqOn_forwardSol_of_eq_add_intervalIntegral
      (hΦ_cont.continuousOn.mono (Icc_subset_Icc_left (min_le_left s t))) (x₀ := M)
      fun r hr ↦ hΦ_sol r ⟨(min_le_left s t).trans hr.1, hr.2⟩
    have h2 := hkR.eqOn_forwardSol_of_eq_add_intervalIntegral
      ((continuous_transitionMatrix_left hA τ).continuousOn.mono
        (Icc_subset_Icc_left (min_le_left s t))) (x₀ := M)
      fun r hr ↦ hΨ_sol r ⟨(min_le_left s t).trans hr.1, hr.2⟩
    exact (h1 ⟨hst, le_max_right s t⟩).trans (h2 ⟨hst, le_max_right s t⟩).symm

@[simp, grind =]
theorem transitionMatrix_mul_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (t s : ℝ) :
    transitionMatrix A t s * transitionMatrix A s t = 1 := by
  rw [transitionMatrix_mul hA t s t, transitionMatrix_self hA t]

/-- `Φ_A(t, s)` is invertible for all `t, s ∈ ℝ`. -/
theorem isUnit_transitionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (t s : ℝ) :
    IsUnit (transitionMatrix A t s) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <| isUnit_iff_exists_inv.mpr ⟨(transitionMatrix A s t).det,
    by rw [← Matrix.det_mul, transitionMatrix_mul_symm hA t s, Matrix.det_one]⟩

/-- The inverse of `Φ_A(t, s)` is `Φ_A(s, t)`. -/
@[simp, grind =]
theorem inv_transitionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (t s : ℝ) :
    (transitionMatrix A t s)⁻¹ = transitionMatrix A s t :=
  Matrix.inv_eq_right_inv (transitionMatrix_mul_symm hA t s)

private lemma nonsing_inv_eq_smul_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : IsUnit M) :
    M⁻¹ = M.det⁻¹ • M.adjugate := by
  rw [Matrix.inv_eq_right_inv]
  calc
    M * (M.det⁻¹ • M.adjugate)
        = M.det⁻¹ • (M * M.adjugate) := Matrix.mul_smul M M.det⁻¹ M.adjugate
    _ = M.det⁻¹ • (M.det • (1 : Matrix ι ι ℝ)) := by rw [Matrix.mul_adjugate]
    _ = (M.det⁻¹ * M.det) • 1 := smul_smul _ _ _
    _ = 1 := by
          obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det M).mp hM
          rw [inv_mul_cancel₀ (hu ▸ u.ne_zero), one_smul]

/-- Continuity of `τ ↦ Φ_A(t, τ)` in the second time argument. -/
theorem continuous_transitionMatrix_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (t : ℝ) :
    Continuous (fun τ ↦ transitionMatrix A t τ) := by
  have heq : (fun τ ↦ transitionMatrix A t τ) =
      fun τ ↦ transitionMatrix A t 0 *
        ((transitionMatrix A τ 0).det⁻¹ • (transitionMatrix A τ 0).adjugate) := by
    ext τ
    rw [← nonsing_inv_eq_smul_adjugate _ (isUnit_transitionMatrix hA τ 0),
      inv_transitionMatrix hA τ 0, transitionMatrix_mul hA t 0 τ]
  rw [heq]
  have hΦ : Continuous (fun τ ↦ transitionMatrix A τ 0) := continuous_transitionMatrix_left hA 0
  have hdet : Continuous (fun τ ↦ (transitionMatrix A τ 0).det) :=
    continuous_iff_continuousAt.mpr fun τ ↦
      (continuous_id.matrix_det.continuousAt).comp hΦ.continuousAt
  have hadj : Continuous (fun τ ↦ (transitionMatrix A τ 0).adjugate) :=
    continuous_iff_continuousAt.mpr fun τ ↦
      (continuous_id.matrix_adjugate.continuousAt).comp hΦ.continuousAt
  have hinv_det : Continuous (fun τ ↦ (transitionMatrix A τ 0).det⁻¹) :=
    continuous_iff_continuousAt.mpr fun τ ↦ by
      obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transitionMatrix hA τ 0)
      exact (continuousAt_inv₀ (hu ▸ u.ne_zero)).comp hdet.continuousAt
  exact continuous_const.matrix_mul (hinv_det.smul hadj)

/-- Joint continuity of `(t, τ) ↦ Φ_A(t, τ)` on `ℝ × ℝ`. -/
theorem continuous_transitionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) :
    Continuous (fun p : ℝ × ℝ ↦ transitionMatrix A p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ transitionMatrix A p.1 p.2) =
      fun p : ℝ × ℝ ↦ transitionMatrix A p.1 0 *
        ((transitionMatrix A p.2 0).det⁻¹ • (transitionMatrix A p.2 0).adjugate) := by
    ext p
    rw [← nonsing_inv_eq_smul_adjugate _ (isUnit_transitionMatrix hA p.2 0),
      inv_transitionMatrix hA p.2 0, transitionMatrix_mul hA p.1 0 p.2]
  rw [heq]
  have hΦ : Continuous (fun τ ↦ transitionMatrix A τ 0) := continuous_transitionMatrix_left hA 0
  have hdet : Continuous (fun p : ℝ × ℝ ↦ (transitionMatrix A p.2 0).det) :=
    continuous_iff_continuousAt.mpr fun p ↦
      (continuous_id.matrix_det.continuousAt).comp (hΦ.comp continuous_snd).continuousAt
  have hadj : Continuous (fun p : ℝ × ℝ ↦ (transitionMatrix A p.2 0).adjugate) :=
    continuous_iff_continuousAt.mpr fun p ↦
      (continuous_id.matrix_adjugate.continuousAt).comp (hΦ.comp continuous_snd).continuousAt
  have hinv_det : Continuous (fun p : ℝ × ℝ ↦ (transitionMatrix A p.2 0).det⁻¹) :=
    continuous_iff_continuousAt.mpr fun p ↦ by
      obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transitionMatrix hA p.2 0)
      exact (continuousAt_inv₀ (hu ▸ u.ne_zero)).comp hdet.continuousAt
  exact (hΦ.comp continuous_fst).matrix_mul (hinv_det.smul hadj)

/-- `τ ↦ Φ_A(t, τ)` is locally bounded measurable on `ℝ`. -/
theorem isLocallyBoundedMeasurable_transitionMatrix_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (t : ℝ) :
    IsLocallyBoundedMeasurable (fun τ ↦ transitionMatrix A t τ) :=
  isLocallyBoundedMeasurable_of_continuous (continuous_transitionMatrix_right hA t)

/-- If `r ↦ Φ_A(r, τ₀)` is differentiable at `τ` with derivative `A τ * Φ_A(τ, τ₀)`, then
`s ↦ Φ_A(t, s)` is differentiable at `τ` with derivative `-Φ_A(t, τ) * A τ`. -/
theorem hasDerivAt_transitionMatrix_right_of_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) {t τ₀ τ : ℝ}
    (hleft : HasDerivAt (fun r ↦ transitionMatrix A r τ₀)
      (A τ * transitionMatrix A τ τ₀) τ) :
    HasDerivAt (fun s ↦ transitionMatrix A t s) (-transitionMatrix A t τ * A τ) τ := by
  by_cases hne : Nonempty ι
  · let : NormedRing (Matrix ι ι ℝ) := Matrix.instL2OpNormedRing
    let M := transitionMatrix A t τ₀
    obtain ⟨u, hu⟩ := isUnit_transitionMatrix hA τ τ₀
    have hinv : HasDerivAt (fun s ↦ Ring.inverse (transitionMatrix A s τ₀))
        (-Ring.inverse (transitionMatrix A τ τ₀) *
          (A τ * transitionMatrix A τ τ₀) * Ring.inverse (transitionMatrix A τ τ₀)) τ := by
      have hinv0 : HasFDerivAt Ring.inverse
          (-((ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ)) ↑u⁻¹) ↑u⁻¹)
          (transitionMatrix A τ τ₀) := hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u
      have hf := hinv0.comp_hasDerivAt τ hleft
      convert hf
      · rfl
      · rw [← hu, Ring.inverse_unit]
        simp [ContinuousLinearMap.mulLeftRight_apply]
    have hmul := hinv.const_mul M
    have heq : (fun s ↦ M * Ring.inverse (transitionMatrix A s τ₀)) =
        fun s ↦ transitionMatrix A t s := by
      ext s
      rw [← Matrix.nonsing_inv_eq_ringInverse, inv_transitionMatrix hA s τ₀,
        transitionMatrix_mul hA t τ₀ s]
    have hderiv_eq : M * (-Ring.inverse (transitionMatrix A τ τ₀) *
        (A τ * transitionMatrix A τ τ₀) * Ring.inverse (transitionMatrix A τ τ₀)) =
        -transitionMatrix A t τ * A τ := by
      rw [← Matrix.nonsing_inv_eq_ringInverse, inv_transitionMatrix hA τ τ₀]
      calc
        M * (-transitionMatrix A τ₀ τ * (A τ * transitionMatrix A τ τ₀) *
            transitionMatrix A τ₀ τ)
            = -(M * transitionMatrix A τ₀ τ) * A τ *
                (transitionMatrix A τ τ₀ * transitionMatrix A τ₀ τ) := by
              simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
        _ = -transitionMatrix A t τ * A τ := by
              rw [transitionMatrix_mul hA t τ₀ τ, transitionMatrix_mul_symm hA τ τ₀, Matrix.mul_one]
    rw [heq, hderiv_eq] at hmul
    exact hmul
  · rw [not_nonempty_iff] at hne
    have h1 : (fun s ↦ transitionMatrix A t s) = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
    have h2 : (-transitionMatrix A t τ * A τ) = 0 := Subsingleton.elim _ _
    rw [h1, h2]
    exact hasDerivAt_const τ (0 : Matrix ι ι ℝ)

/-- Almost everywhere differentiability `d/dτ Φ_A(t, τ) = -Φ_A(t, τ) A(τ)` on `ℝ`. -/
theorem ae_hasDerivAt_transitionMatrix_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (t : ℝ) :
    ∀ᵐ τ, HasDerivAt (fun s ↦ transitionMatrix A t s) (-transitionMatrix A t τ * A τ) τ := by
  filter_upwards [ae_hasDerivAt_transitionMatrix hA 0] with τ hτ
  exact hasDerivAt_transitionMatrix_right_of_left hA hτ

/-- Classical differentiability `d/dτ Φ_A(t, τ) = -Φ_A(t, τ) A(τ)` when `A` is continuous. -/
theorem hasDerivAt_transitionMatrix_right_of_continuous {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : Continuous A) (t τ : ℝ) :
    HasDerivAt (fun s ↦ transitionMatrix A t s) (-transitionMatrix A t τ * A τ) τ :=
  hasDerivAt_transitionMatrix_right_of_left (isLocallyBoundedMeasurable_of_continuous hA)
    (hasDerivAt_transitionMatrix_of_continuous hA τ 0)

/-- Grönwall bound for the transition matrix:
`‖Φ_A(t, τ)‖ ≤ exp (∫ s in min t τ..max t τ, ‖A s‖)` for all `t, τ ∈ ℝ`. -/
theorem norm_transitionMatrix_le_exp_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (t τ : ℝ) :
    ‖transitionMatrix A t τ‖ ≤ Real.exp (∫ s in min t τ..max t τ, ‖A s‖) := by
  let u : ℝ → ℝ := fun r ↦ ‖transitionMatrix A r τ‖
  let k : ℝ → ℝ := fun s ↦ ‖A s‖
  have hu : Continuous u := (continuous_transitionMatrix_left hA τ).norm
  have hu_loc : IsLocallyBoundedMeasurable u := isLocallyBoundedMeasurable_of_continuous hu
  have hk_loc : IsLocallyBoundedMeasurable k := hA.norm
  have h1_le : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
    by_cases hne : Nonempty ι
    · let : NormedRing (Matrix ι ι ℝ) := Matrix.instL2OpNormedRing
      exact norm_one.le
    · rw [not_nonempty_iff] at hne
      rw [Subsingleton.elim (1 : Matrix ι ι ℝ) 0, norm_zero]
      exact zero_le_one
  rcases le_total τ t with hτt | htτ
  · rw [min_eq_right hτt, max_eq_left hτt]
    have hle : ∀ r ∈ Icc τ t, u r ≤ 1 + ∫ s in τ..r, k s * u s := by
      intro r hr
      dsimp only [u, k]
      rw [transitionMatrix_eq_one_add_integral hA r τ]
      calc
        ‖1 + ∫ s in τ..r, A s * transitionMatrix A s τ‖
            ≤ ‖(1 : Matrix ι ι ℝ)‖ + ‖∫ s in τ..r, A s * transitionMatrix A s τ‖ :=
              norm_add_le _ _
        _ ≤ 1 + ∫ s in τ..r, ‖A s * transitionMatrix A s τ‖ :=
              add_le_add h1_le (intervalIntegral.norm_integral_le_integral_norm hr.1)
        _ ≤ 1 + ∫ s in τ..r, ‖A s‖ * ‖transitionMatrix A s τ‖ := by
              gcongr
              refine intervalIntegral.integral_mono_on hr.1 ?_ ?_ fun s _ ↦
                Matrix.l2_opNorm_mul (A s) (transitionMatrix A s τ)
              · exact (isLocallyBoundedMeasurable_mul hA
                  (isLocallyBoundedMeasurable_transitionMatrix_left hA τ)).norm.intervalIntegrable
                  τ r
              · exact (hk_loc.smul_fun hu_loc).intervalIntegrable τ r
    simpa [u, k] using ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu.continuousOn
      (hk_loc.integrableOn_Icc τ t)
      (ae_restrict_of_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)) hle t ⟨hτt, le_rfl⟩
  · rw [min_eq_left htτ, max_eq_right htτ]
    have hle : ∀ r ∈ Icc t τ, u r ≤ 1 + ∫ s in r..τ, k s * u s := by
      intro r hr
      dsimp only [u, k]
      have hid := transitionMatrix_eq_add_integral hA τ r τ
      rw [transitionMatrix_self hA τ] at hid
      have hr_eq : transitionMatrix A r τ = 1 - ∫ s in r..τ, A s * transitionMatrix A s τ :=
        eq_sub_of_add_eq hid.symm
      rw [hr_eq]
      calc
        ‖1 - ∫ s in r..τ, A s * transitionMatrix A s τ‖
            ≤ ‖(1 : Matrix ι ι ℝ)‖ + ‖∫ s in r..τ, A s * transitionMatrix A s τ‖ :=
              norm_sub_le _ _
        _ ≤ 1 + ∫ s in r..τ, ‖A s * transitionMatrix A s τ‖ :=
              add_le_add h1_le (intervalIntegral.norm_integral_le_integral_norm hr.2)
        _ ≤ 1 + ∫ s in r..τ, ‖A s‖ * ‖transitionMatrix A s τ‖ := by
              gcongr
              refine intervalIntegral.integral_mono_on hr.2 ?_ ?_ fun s _ ↦
                Matrix.l2_opNorm_mul (A s) (transitionMatrix A s τ)
              · exact (isLocallyBoundedMeasurable_mul hA
                  (isLocallyBoundedMeasurable_transitionMatrix_left hA τ)).norm.intervalIntegrable
                  r τ
              · exact (hk_loc.smul_fun hu_loc).intervalIntegrable r τ
    simpa [u, k] using ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hu.continuousOn
      (hk_loc.integrableOn_Icc t τ)
      (ae_restrict_of_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)) hle t ⟨le_rfl, htτ⟩

/-- Grönwall bound when `‖A s‖ ≤ K` on `[min t τ, max t τ]`:
`‖Φ_A(t, τ)‖ ≤ exp (max K 0 * |t - τ|)`. -/
theorem norm_transitionMatrix_le_exp_of_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) {K : ℝ} (t τ : ℝ)
    (hK : ∀ s ∈ Icc (min t τ) (max t τ), ‖A s‖ ≤ K) :
    ‖transitionMatrix A t τ‖ ≤ Real.exp (max K 0 * |t - τ|) := by
  refine (norm_transitionMatrix_le_exp_integral hA t τ).trans (Real.exp_le_exp.mpr ?_)
  have hle : min t τ ≤ max t τ := min_le_max
  calc
    ∫ s in min t τ..max t τ, ‖A s‖
        ≤ ∫ _ in min t τ..max t τ, max K 0 := by
          refine intervalIntegral.integral_mono_on hle (hA.norm.intervalIntegrable _ _)
            intervalIntegrable_const fun s hs ↦ (hK s hs).trans (le_max_left K 0)
    _ = (max t τ - min t τ) * max K 0 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = max K 0 * |t - τ| := by
          rw [max_sub_min_eq_abs, abs_sub_comm, mul_comm]

/-- Scalar shift identity: adding a constant multiple of the identity `c • 1` multiplies the
transition matrix by `Real.exp (c * (t - τ))`:
`Φ_{A + c I}(t, τ) = exp (c * (t - τ)) • Φ_A(t, τ)`. -/
theorem transitionMatrix_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (c t τ : ℝ) :
    transitionMatrix (fun s ↦ A s + c • (1 : Matrix ι ι ℝ)) t τ =
      Real.exp (c * (t - τ)) • transitionMatrix A t τ := by
  have hAc : IsLocallyBoundedMeasurable (fun s ↦ A s + c • (1 : Matrix ι ι ℝ)) :=
    hA.add (isLocallyBoundedMeasurable_const _)
  let g : ℝ → ℝ := fun r ↦ Real.exp (-c * (r - τ))
  let Φ : ℝ → Matrix ι ι ℝ := fun r ↦ g r • transitionMatrix (fun s ↦ A s + c • 1) r τ
  have hg_cont : Continuous g := by fun_prop
  have hg_deriv : ∀ r, HasDerivAt g (-c * g r) r := by
    intro r
    have hlin : HasDerivAt (fun u ↦ -c * (u - τ)) (-c) r := by
      simpa using ((hasDerivAt_id r).sub_const τ).const_mul (-c)
    exact ((Real.hasDerivAt_exp (-c * (r - τ))).comp r hlin).congr_deriv (mul_comm _ _)
  have hg'_cont : Continuous (fun r ↦ -c * g r) := continuous_const.mul hg_cont
  have hΦ_cont : Continuous Φ := hg_cont.smul (continuous_transitionMatrix_left hAc τ)
  have hΦ_ac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval Φ a b := fun a b hab ↦
    (absolutelyContinuousOnInterval_of_hasDerivAt hab hg_deriv hg'_cont).smul
      (absolutelyContinuousOnInterval_transitionMatrix hAc τ a b)
  have hΦ_diff : ∀ᵐ r, HasDerivAt Φ (A r * Φ r) r := by
    filter_upwards [ae_hasDerivAt_transitionMatrix hAc τ] with r hr
    have hsmul := (hg_deriv r).smul hr
    refine hsmul.congr_deriv ?_
    dsimp only [Φ]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, smul_add, smul_smul,
      ← Matrix.mul_smul (A r) (g r), add_assoc, ← add_smul,
      show g r * c + -c * g r = 0 by ring, zero_smul, add_zero]
  have hΦ_eq := eq_transitionMatrix_of_ae_hasDerivAt hA τ hΦ_cont hΦ_ac hΦ_diff
    (by simp [Φ, g, transitionMatrix_self hAc τ]) t
  have hexp : Real.exp (c * (t - τ)) * Real.exp (-c * (t - τ)) = 1 := by
    rw [← Real.exp_add, show c * (t - τ) + -c * (t - τ) = 0 by ring, Real.exp_zero]
  calc
    transitionMatrix (fun s ↦ A s + c • 1) t τ
        = Real.exp (c * (t - τ)) • Φ t := by
          simp only [Φ, g, smul_smul, hexp, one_smul]
    _ = Real.exp (c * (t - τ)) • transitionMatrix A t τ := by rw [hΦ_eq]

/-- Exact scalar exponential formula for `1 × 1` systems when an everywhere differentiable
antiderivative `g` of `A t 0 0` is given: `Φ_A(t, τ) 0 0 = exp (g t - g τ)`. -/
theorem transitionMatrix_fin_one_of_hasDerivAt {A : ℝ → Matrix (Fin 1) (Fin 1) ℝ}
    (hA : IsLocallyBoundedMeasurable A) {g : ℝ → ℝ}
    (hg : ∀ r : ℝ, HasDerivAt g (A r 0 0) r) (t τ : ℝ) :
    transitionMatrix A t τ 0 0 = Real.exp (g t - g τ) := by
  let Φ : ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
    fun r ↦ Real.exp (g r - g τ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hdiff : ∀ r : ℝ, HasDerivAt Φ (A r * Φ r) r := by
    intro r
    have hscal : HasDerivAt (fun u ↦ Real.exp (g u - g τ))
        (Real.exp (g r - g τ) * A r 0 0) r :=
      ((hg r).sub_const (g τ)).exp
    refine (hscal.smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)).congr_deriv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [Φ, Matrix.mul_apply, mul_comm]
  have hinit : Φ τ = 1 := by simp [Φ]
  have heq := eq_transitionMatrix_of_hasDerivAt hA τ hdiff hinit t
  simpa [Φ] using congr_arg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) heq.symm

end TransitionMatrix

end Papers.arxiv_2508_09918
