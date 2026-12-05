module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Puzio, Sam McCrosson, "Convolutions
   and Gaussians in Renormalization", arXiv:2511.10663 (v1), https://arxiv.org/abs/2511.10663.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2511_10663.SymmetricTensors
public import Papers.arxiv_2511_10663.SymmetricPosDef
public import Papers.arxiv_2511_10663.OscillatorGroup
public import Papers.arxiv_2511_10663.OscillatorSubgroups
public import Papers.arxiv_2511_10663.OscillatorAction
public import Papers.arxiv_2511_10663.GaussianCharacterization

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Moment, Cumulant, and Effective-Interaction Generating Functions

This module formalizes Sections 1.3 and 3 (Part 1) of Puzio and McCrosson, *Convolutions and
Gaussians in Renormalization* (`arXiv:2511.10663v1`, `main.tex` lines 180–223, 820–1005):
unnormalized and normalized generating functions (`Zunnorm`, `Wunnorm`, `Znorm`, `Wnorm`), the
effective interaction `Wtilde`, closure of bounded-above measurable interactions, `GenAsConvo`,
coarse-graining (`eq:PIadj`, `eq:coarseGrain`, `rmk:CgAction`), `GL(V)` rescaling
(`lem:rescaling`, `eq:TactsonWtilde`), and observable moment recovery (`eq:ObsZ`).

## Source correspondence

* `def:generatingFunction`, `eq:ObsZ` (L182–213): `Zunnorm`, `Wunnorm`, `expectation`,
  `hasDerivAt_Zunnorm_smul`, `hasDerivAt_Znorm_smul`, `deriv_Znorm_smul_div`,
  `Znorm_div_Znorm_zero_eq_expectation`, `Znorm_div_Znorm_zero`.
* `GenAsConvo`, `W-two-terms` (L214–223, L828–891): `Znorm`, `Wnorm`, `Wtilde`,
  `Znorm_eq_exp_mul_conv`, `Wnorm_eq_add_Wtilde`, `Wunnorm_eq_add_Wtilde_add_log`.
* `eq:PIadj`, `eq:coarseGrain`, `rmk:CgAction` (L902–946): `Wtilde_add`, `Wtilde_coarseGrain`,
  `WtildePosDef_add`, `cgActionHom`.
* `lem:rescaling`, `eq:TactsonWtilde` (L954–1004): `conv_gaussianDensity_comp_gl`,
  `Wtilde_comp_gl`, `Znorm_comp_gl_inv`, `Wnorm_comp_gl_inv`.

## Formalization notes

* `def:generatingFunction` (L185) omits the normalization `Z₀(P)` present in `GenAsConvo` (L857);
  `Wunnorm_eq_add_Wtilde_add_log` records the exact `log (gaussianNormConst μ P hP)` term.
* Line 200 starts the power series for `Z[P, I](J) / Z[P, I](0)` at `n = 1`, omitting the `n = 0`
  constant term `1` (`Znorm_div_Znorm_zero`, `expectation_const_one`).
* `rmk:CgAction` (L941) calls `Sym₂⁺(V)` a monoid, whereas `0 ∉ Sym₂⁺(V)` so `(Sym2PosDef V, +)`
  is a commutative semigroup (`cgActionHom`).
-/

public section

namespace Papers.arxiv_2511_10663

section GeneratingFunctionDefs

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]

/-- Unnormalized moment generating function `Z[P, I](J)` (`def:generatingFunction`, L185). -/
noncomputable def Zunnorm (μ : MeasureTheory.Measure V) (P : Sym2Tensor V) (hP : P.IsPosDef)
    (I : V → ℝ) (J : Module.Dual ℝ V) : ℝ :=
  ∫ φ, Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + J φ) ∂μ
theorem Zunnorm_def (μ : MeasureTheory.Measure V) (P : Sym2Tensor V) (hP : P.IsPosDef)
    (I : V → ℝ) (J : Module.Dual ℝ V) : Zunnorm μ P hP I J =
    ∫ φ, Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + J φ) ∂μ := (rfl)

/-- Unnormalized cumulant generating function `W[P, I](J) = log (Zunnorm μ P hP I J)`. -/
noncomputable def Wunnorm (μ : MeasureTheory.Measure V) (P : Sym2Tensor V) (hP : P.IsPosDef)
    (I : V → ℝ) (J : Module.Dual ℝ V) : ℝ := Real.log (Zunnorm μ P hP I J)
theorem Wunnorm_def (μ : MeasureTheory.Measure V) (P : Sym2Tensor V) (hP : P.IsPosDef)
    (I : V → ℝ) (J : Module.Dual ℝ V) :
    Wunnorm μ P hP I J = Real.log (Zunnorm μ P hP I J) := (rfl)

/-- Normalized moment generating function `Znorm μ P hP I J = Zunnorm μ P hP I J / Z₀(P)`. -/
noncomputable def Znorm (μ : MeasureTheory.Measure V) (P : Sym2Tensor V) (hP : P.IsPosDef)
    (I : V → ℝ) (J : Module.Dual ℝ V) : ℝ := Zunnorm μ P hP I J / gaussianNormConst μ P hP
theorem Znorm_def (μ : MeasureTheory.Measure V) (P : Sym2Tensor V) (hP : P.IsPosDef)
    (I : V → ℝ) (J : Module.Dual ℝ V) :
    Znorm μ P hP I J = Zunnorm μ P hP I J / gaussianNormConst μ P hP := (rfl)

/-- Normalized cumulant generating function `Wnorm μ P hP I J = log (Znorm μ P hP I J)`. -/
noncomputable def Wnorm (μ : MeasureTheory.Measure V) (P : Sym2Tensor V) (hP : P.IsPosDef)
    (I : V → ℝ) (J : Module.Dual ℝ V) : ℝ := Real.log (Znorm μ P hP I J)
theorem Wnorm_def (μ : MeasureTheory.Measure V) (P : Sym2Tensor V) (hP : P.IsPosDef)
    (I : V → ℝ) (J : Module.Dual ℝ V) :
    Wnorm μ P hP I J = Real.log (Znorm μ P hP I J) := (rfl)

/-- Effective interaction generating function `Wtilde μ P hP I v = log ((𝒩[P] ⋆ exp ∘ I) v)`. -/
noncomputable def Wtilde (μ : MeasureTheory.Measure V) (P : Sym2Tensor V) (hP : P.IsPosDef)
    (I : V → ℝ) (v : V) : ℝ :=
  Real.log (conv μ (gaussianDensity μ P hP) (fun φ ↦ Real.exp (I φ)) v)
theorem Wtilde_def (μ : MeasureTheory.Measure V) (P : Sym2Tensor V) (hP : P.IsPosDef)
    (I : V → ℝ) : Wtilde μ P hP I =
    fun v ↦ Real.log (conv μ (gaussianDensity μ P hP) (fun φ ↦ Real.exp (I φ)) v) := (rfl)
theorem Wtilde_apply (μ : MeasureTheory.Measure V) (P : Sym2Tensor V) (hP : P.IsPosDef)
    (I : V → ℝ) (v : V) : Wtilde μ P hP I v =
    Real.log (conv μ (gaussianDensity μ P hP) (fun φ ↦ Real.exp (I φ)) v) := (rfl)

private lemma Wtilde_congr (μ : MeasureTheory.Measure V) {P₁ P₂ : Sym2Tensor V} (h : P₁ = P₂)
    (hP₁ : P₁.IsPosDef) (hP₂ : P₂.IsPosDef) (I : V → ℝ) :
    Wtilde μ P₁ hP₁ I = Wtilde μ P₂ hP₂ I := by subst h; rfl

/-- Effective interaction generating function bundled over `Sym2PosDef V`. -/
noncomputable def WtildePosDef (μ : MeasureTheory.Measure V) (P : Sym2PosDef V)
    (I : V → ℝ) (v : V) : ℝ := Wtilde μ P.val P.posDef I v
theorem WtildePosDef_def (μ : MeasureTheory.Measure V) (P : Sym2PosDef V) (I : V → ℝ) :
    WtildePosDef μ P I = Wtilde μ P.val P.posDef I := (rfl)
@[simp] theorem WtildePosDef_apply (μ : MeasureTheory.Measure V) (P : Sym2PosDef V)
    (I : V → ℝ) (v : V) : WtildePosDef μ P I v = Wtilde μ P.val P.posDef I v := (rfl)

/-- Expectation value `⟨O⟩` of `O : V → ℝ` under `exp(-(1/2) * φ P⁻¹ φ + I φ)`. -/
noncomputable def expectation (μ : MeasureTheory.Measure V) (P : Sym2Tensor V)
    (hP : P.IsPosDef) (I : V → ℝ) (O : V → ℝ) : ℝ :=
  (∫ φ, O φ * Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ) ∂μ) / Zunnorm μ P hP I 0
theorem expectation_def (μ : MeasureTheory.Measure V) (P : Sym2Tensor V) (hP : P.IsPosDef)
    (I : V → ℝ) (O : V → ℝ) : expectation μ P hP I O =
    (∫ φ, O φ * Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ) ∂μ) /
      Zunnorm μ P hP I 0 := (rfl)

/-- At `I = 0` and `J = 0`, `Zunnorm` reduces to `gaussianNormConst`. -/
theorem Zunnorm_zero_zero (μ : MeasureTheory.Measure V) (P : Sym2Tensor V) (hP : P.IsPosDef) :
    Zunnorm μ P hP 0 0 = gaussianNormConst μ P hP := by
  simp [Zunnorm_def, gaussianNormConst_def, gaussianUnnorm_apply]

end GeneratingFunctionDefs

section AnalyticGeneratingFunctions

private lemma genIntegrand_eq_mul_gaussianUnnorm {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ)
    (J : Module.Dual ℝ V) (φ : V) :
    Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + J φ) =
      Real.exp ((1 / 2 : ℝ) * P.toBilin J J) *
        (Real.exp (I φ) * gaussianUnnorm P hP (P.toLin J - φ)) := by
  rw [← neg_sub φ (P.toLin J), gaussianUnnorm_neg, gaussianUnnorm_apply,
    P.invBilin_sub_toLin hP φ J, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

private lemma abs_mul_exp_le {u t : ℝ} (ht : |t| < 1) :
    |u| * Real.exp (t * u) ≤ Real.exp (2 * u) + Real.exp (-2 * u) := by
  have hu : |u| ≤ Real.exp |u| :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp |u|)
  have htu : t * u ≤ |u| := (le_abs_self _).trans <| (abs_mul t u).le.trans
    ((mul_le_mul_of_nonneg_right ht.le (abs_nonneg u)).trans_eq (one_mul _))
  have hprod : |u| * Real.exp (t * u) ≤ Real.exp (2 * |u|) :=
    (mul_le_mul hu (Real.exp_le_exp.mpr htu) (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  rcases le_total 0 u with hu0 | hu0
  · exact hprod.trans <| by rw [abs_of_nonneg hu0]; linarith [Real.exp_pos (-2 * u)]
  · exact hprod.trans <| by
      rw [abs_of_nonpos hu0, mul_neg, neg_mul]; linarith [Real.exp_pos (2 * u)]

private lemma integral_pos_of_forall_pos {V : Type*} [TopologicalSpace V] [MeasurableSpace V]
    [Nonempty V] (μ : MeasureTheory.Measure V) [μ.IsOpenPosMeasure] {f : V → ℝ}
    (hf_int : MeasureTheory.Integrable f μ) (hf_pos : ∀ φ, 0 < f φ) : 0 < ∫ φ, f φ ∂μ := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun φ ↦ (hf_pos φ).le) hf_int,
    show Function.support f = Set.univ from Set.eq_univ_iff_forall.mpr fun φ ↦ (hf_pos φ).ne']
  exact isOpen_univ.measure_pos μ Set.univ_nonempty

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma measurable_gaussianDensity (μ : MeasureTheory.Measure V) (P : Sym2Tensor V)
    (hP : P.IsPosDef) : Measurable (gaussianDensity μ P hP) :=
  (ContDiff.gaussianDensity (n := (⊤ : ℕ∞)) μ P hP).continuous.measurable

private lemma gaussianDensity_le_zero (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (v : V) :
    gaussianDensity μ P hP v ≤ gaussianDensity μ P hP 0 := by
  rw [gaussianDensity_apply, gaussianDensity_zero, ← one_div]
  refine div_le_div_of_nonneg_right ?_ (gaussianNormConst_pos μ P hP).le
  rw [gaussianUnnorm_apply]
  exact Real.exp_le_one_iff.mpr (by linarith [(P.invBilin_isPosDef hP).isNonneg.nonneg v])

/-- Integrability of `φ ↦ exp(-(1/2) φ P⁻¹ φ + I φ + J φ)` for measurable bounded-above `I`. -/
theorem integrable_genIntegrand (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) {I : V → ℝ}
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (J : Module.Dual ℝ V) :
    MeasureTheory.Integrable
      (fun φ ↦ Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + J φ)) μ := by
  obtain ⟨M, hM⟩ := hIb
  have hshift : MeasureTheory.Integrable (fun φ ↦ gaussianUnnorm P hP (P.toLin J - φ)) μ := by
    simp_rw [← neg_sub _ (P.toLin J), gaussianUnnorm_neg]
    exact (integrable_gaussianUnnorm μ P hP).comp_sub_right (P.toLin J)
  have hbdd : MeasureTheory.Integrable
      (fun φ ↦ Real.exp (I φ) * gaussianUnnorm P hP (P.toLin J - φ)) μ :=
    hshift.bdd_mul (c := Real.exp M) (Real.measurable_exp.comp hIm).aestronglyMeasurable
      (.of_forall fun φ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr (hM ⟨φ, rfl⟩))
  simpa only [genIntegrand_eq_mul_gaussianUnnorm] using
    hbdd.const_mul (Real.exp ((1 / 2 : ℝ) * P.toBilin J J))

/-- Strict positivity of `Zunnorm μ P hP I J` when `I` is measurable and bounded above. -/
theorem Zunnorm_pos (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) {I : V → ℝ}
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (J : Module.Dual ℝ V) :
    0 < Zunnorm μ P hP I J :=
  integral_pos_of_forall_pos μ (integrable_genIntegrand μ P hP hIm hIb J) fun _ ↦ Real.exp_pos _

/-- Strict positivity of `Znorm μ P hP I J` when `I` is measurable and bounded above. -/
theorem Znorm_pos (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) {I : V → ℝ}
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (J : Module.Dual ℝ V) :
    0 < Znorm μ P hP I J :=
  div_pos (Zunnorm_pos μ P hP hIm hIb J) (gaussianNormConst_pos μ P hP)

/-- Relation `Wunnorm μ P hP I J = Wnorm μ P hP I J + log (gaussianNormConst μ P hP)`. -/
theorem Wunnorm_eq_Wnorm_add_log (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ)
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (J : Module.Dual ℝ V) :
    Wunnorm μ P hP I J = Wnorm μ P hP I J + Real.log (gaussianNormConst μ P hP) := by
  have hz : Znorm μ P hP I J ≠ 0 := (Znorm_pos μ P hP hIm hIb J).ne'
  have hc : gaussianNormConst μ P hP ≠ 0 := gaussianNormConst_ne_zero μ P hP
  rw [Wunnorm_def, Wnorm_def, ← Real.log_mul hz hc, Znorm_def, div_mul_cancel₀ _ hc]

private lemma integrable_gaussianDensity_mul_bdd (μ : MeasureTheory.Measure V)
    [μ.IsAddHaarMeasure] (P : Sym2Tensor V) (hP : P.IsPosDef) {f : V → ℝ} (hf : Measurable f)
    {C : ℝ} (hf_bdd : ∀ v, ‖f v‖ ≤ C) :
    MeasureTheory.Integrable (fun t ↦ gaussianDensity μ P hP t * f t) μ := by
  simpa only [mul_comm] using
    (integrable_gaussianDensity μ P hP).bdd_mul (c := C) hf.aestronglyMeasurable
      (.of_forall hf_bdd)

/-- Integrability of `t ↦ gaussianDensity μ P hP t * Real.exp (I (v - t))`. -/
theorem integrable_gaussianDensity_mul_exp (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) {I : V → ℝ}
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (v : V) :
    MeasureTheory.Integrable (fun t ↦ gaussianDensity μ P hP t * Real.exp (I (v - t))) μ := by
  obtain ⟨M, hM⟩ := hIb
  exact integrable_gaussianDensity_mul_bdd μ P hP
    (Real.measurable_exp.comp (hIm.comp (measurable_id.const_sub v))) fun t ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr (hM ⟨v - t, rfl⟩)

/-- Strict positivity of `conv μ (gaussianDensity μ P hP) (exp ∘ I) v`. -/
theorem conv_gaussianDensity_exp_pos (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) {I : V → ℝ}
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (v : V) :
    0 < conv μ (gaussianDensity μ P hP) (fun φ ↦ Real.exp (I φ)) v := by
  rw [conv_apply]
  exact integral_pos_of_forall_pos μ (integrable_gaussianDensity_mul_exp μ P hP hIm hIb v)
    fun t ↦ mul_pos (gaussianDensity_pos μ P hP t) (Real.exp_pos _)

/-- Pointwise upper bound `conv μ (gaussianDensity μ P hP) (exp ∘ I) v ≤ exp M`. -/
theorem conv_gaussianDensity_exp_le (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) {I : V → ℝ} {M : ℝ} (hIM : ∀ φ, I φ ≤ M) (v : V) :
    conv μ (gaussianDensity μ P hP) (fun φ ↦ Real.exp (I φ)) v ≤ Real.exp M := by
  rw [conv_apply]
  have hmono := MeasureTheory.integral_mono_of_nonneg
    (.of_forall fun t ↦ mul_nonneg (gaussianDensity_nonneg μ P hP t) (Real.exp_pos _).le)
    ((integrable_gaussianDensity μ P hP).mul_const (Real.exp M))
    (.of_forall fun t ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (hIM (v - t))) (gaussianDensity_nonneg μ P hP t))
  rwa [MeasureTheory.integral_mul_const, integral_gaussianDensity, one_mul] at hmono

private lemma measurable_conv_gaussianDensity_exp (μ : MeasureTheory.Measure V)
    [μ.IsAddHaarMeasure] (P : Sym2Tensor V) (hP : P.IsPosDef) {I : V → ℝ}
    (hIm : Measurable I) :
    Measurable (conv μ (gaussianDensity μ P hP) (fun φ ↦ Real.exp (I φ))) := by
  have hm : Measurable fun p : V × V ↦ gaussianDensity μ P hP p.2 * Real.exp (I (p.1 - p.2)) :=
    ((measurable_gaussianDensity μ P hP).comp measurable_snd).mul
      (Real.measurable_exp.comp (hIm.comp (continuous_fst.sub continuous_snd).measurable))
  rw [show conv μ (gaussianDensity μ P hP) (fun φ ↦ Real.exp (I φ)) =
      fun v ↦ ∫ t, gaussianDensity μ P hP t * Real.exp (I (v - t)) ∂μ from
    funext (conv_apply _ _ _)]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- Closure under `Wtilde`: if `I : V → ℝ` is measurable, then `Wtilde μ P hP I` is measurable. -/
theorem measurable_Wtilde (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) {I : V → ℝ} (hIm : Measurable I) :
    Measurable (Wtilde μ P hP I) := by
  rw [Wtilde_def]; exact Real.measurable_log.comp (measurable_conv_gaussianDensity_exp μ P hP hIm)

/-- Pointwise upper bound `Wtilde μ P hP I v ≤ M` when `I` is measurable and bounded by `M`. -/
theorem Wtilde_le (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) {I : V → ℝ} (hIm : Measurable I)
    {M : ℝ} (hIM : ∀ φ, I φ ≤ M) (v : V) : Wtilde μ P hP I v ≤ M := by
  have hIb : BddAbove (Set.range I) := ⟨M, fun _ ⟨φ, hφ⟩ ↦ hφ ▸ hIM φ⟩
  rw [Wtilde_apply]
  exact (Real.log_le_log (conv_gaussianDensity_exp_pos μ P hP hIm hIb v)
    (conv_gaussianDensity_exp_le μ P hP hIM v)).trans_eq (Real.log_exp M)

/-- Closure under `Wtilde`: `Wtilde μ P hP I` is bounded above whenever `I` is measurable and
bounded above. -/
theorem bddAbove_Wtilde (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) {I : V → ℝ}
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) :
    BddAbove (Set.range (Wtilde μ P hP I)) := by
  obtain ⟨M, hM⟩ := hIb
  exact ⟨M, fun _ ⟨v, hv⟩ ↦ hv ▸ Wtilde_le μ P hP hIm (fun φ ↦ hM ⟨φ, rfl⟩) v⟩

/-- Normalized generating function as a Gaussian convolution (`GenAsConvo`, L857–873). -/
theorem Znorm_eq_exp_mul_conv (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ) (J : Module.Dual ℝ V) :
    Znorm μ P hP I J = Real.exp ((1 / 2 : ℝ) * P.toBilin J J) *
      conv μ (gaussianDensity μ P hP) (fun φ ↦ Real.exp (I φ)) (P.toLin J) := by
  rw [Znorm_def, Zunnorm_def, conv_eq_swap, ← MeasureTheory.integral_div,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
  dsimp only; rw [genIntegrand_eq_mul_gaussianUnnorm P hP I J φ, gaussianDensity_apply]; ring

/-- Two-term decomposition `Wnorm μ P hP I J = (1/2) * J P J + Wtilde μ P hP I (P J)`
(`GenAsConvo`, `W-two-terms`, `main.tex` L216, L830–833, L887–890). -/
theorem Wnorm_eq_add_Wtilde (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ)
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (J : Module.Dual ℝ V) :
    Wnorm μ P hP I J = (1 / 2 : ℝ) * P.toBilin J J + Wtilde μ P hP I (P.toLin J) := by
  rw [Wnorm_def, Znorm_eq_exp_mul_conv, Real.log_mul (Real.exp_ne_zero _)
    (conv_gaussianDensity_exp_pos μ P hP hIm hIb _).ne', Real.log_exp, Wtilde_apply]

/-- Unnormalized `GenAsConvo` retaining the `log (gaussianNormConst μ P hP)` term omitted
between `main.tex` lines 185 and 857–877. -/
theorem Wunnorm_eq_add_Wtilde_add_log (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ)
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (J : Module.Dual ℝ V) :
    Wunnorm μ P hP I J = (1 / 2 : ℝ) * P.toBilin J J + Wtilde μ P hP I (P.toLin J) +
      Real.log (gaussianNormConst μ P hP) := by
  rw [Wunnorm_eq_Wnorm_add_log μ P hP I hIm hIb J, Wnorm_eq_add_Wtilde μ P hP I hIm hIb J]

/-- For the free theory (`I = 0`), `Wtilde` vanishes identically. -/
@[simp] theorem Wtilde_zero (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) : Wtilde μ P hP 0 = 0 := by
  ext v
  rw [Wtilde_apply, show (fun φ : V ↦ Real.exp ((0 : V → ℝ) φ)) = fun _ ↦ 1 from
    funext fun _ ↦ Real.exp_zero, gaussianDensity_conv_one]; simp

/-- For the free theory (`I = 0`), `Znorm μ P hP 0 J = exp((1/2) * J P J)`. -/
theorem Znorm_zero_eq_exp (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (J : Module.Dual ℝ V) :
    Znorm μ P hP 0 J = Real.exp ((1 / 2 : ℝ) * P.toBilin J J) := by
  rw [Znorm_eq_exp_mul_conv, show (fun φ : V ↦ Real.exp ((0 : V → ℝ) φ)) = fun _ ↦ 1 from
    funext fun _ ↦ Real.exp_zero, gaussianDensity_conv_one, mul_one]

/-- Free-field cumulant generating function `Wnorm μ P hP 0 J = (1/2) * J P J`. -/
theorem Wnorm_free_zero (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (J : Module.Dual ℝ V) :
    Wnorm μ P hP 0 J = (1 / 2 : ℝ) * P.toBilin J J := by
  rw [Wnorm_def, Znorm_zero_eq_exp, Real.log_exp]

/-- Split of `Wnorm` into free part and `Wtilde` (`W-two-terms`, `main.tex` line 887). -/
theorem Wnorm_eq_free_add_Wtilde (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ)
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (J : Module.Dual ℝ V) :
    Wnorm μ P hP I J = Wnorm μ P hP 0 J + Wtilde μ P hP I (P.toLin J) := by
  rw [Wnorm_free_zero, Wnorm_eq_add_Wtilde μ P hP I hIm hIb J]

/-- Normalized ratio `Znorm μ P hP I 0 / Znorm μ P hP I 0 = 1` (`n = 0` term, `main.tex` L200). -/
theorem Znorm_div_Znorm_zero (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) {I : V → ℝ}
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) :
    Znorm μ P hP I 0 / Znorm μ P hP I 0 = 1 :=
  div_self (Znorm_pos μ P hP hIm hIb 0).ne'

private lemma conv_gaussianDensity_conv_exp (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P₁ P₂ : Sym2Tensor V) (hP₁ : P₁.IsPosDef) (hP₂ : P₂.IsPosDef)
    {I : V → ℝ} (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (v : V) :
    conv μ (gaussianDensity μ (P₁ + P₂) (hP₁.add hP₂)) (fun φ ↦ Real.exp (I φ)) v =
      conv μ (gaussianDensity μ P₁ hP₁)
        (conv μ (gaussianDensity μ P₂ hP₂) (fun φ ↦ Real.exp (I φ))) v := by
  rw [← conv_gaussianDensity μ P₁ P₂ hP₁ hP₂]
  have ⟨M, hM⟩ := hIb
  have h12 : ∀ y, MeasureTheory.ConvolutionExistsAt (gaussianDensity μ P₁ hP₁)
      (gaussianDensity μ P₂ hP₂) y (ContinuousLinearMap.lsmul ℝ ℝ) μ := fun y ↦
    integrable_gaussianDensity_mul_bdd μ P₁ hP₁
      ((measurable_gaussianDensity μ P₂ hP₂).comp (measurable_id.const_sub y)) fun t ↦ by
        rw [Real.norm_of_nonneg (gaussianDensity_nonneg μ P₂ hP₂ _)]
        exact gaussianDensity_le_zero μ P₂ hP₂ _
  have h2I : ∀ x, MeasureTheory.ConvolutionExistsAt (fun t ↦ ‖gaussianDensity μ P₂ hP₂ t‖)
      (fun t ↦ ‖Real.exp (I t)‖) x (ContinuousLinearMap.lsmul ℝ ℝ) μ := fun x ↦ by
    change MeasureTheory.Integrable
      (fun t ↦ ‖gaussianDensity μ P₂ hP₂ t‖ * ‖Real.exp (I (x - t))‖) μ
    simp_rw [Real.norm_of_nonneg (gaussianDensity_nonneg μ P₂ hP₂ _),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact integrable_gaussianDensity_mul_exp μ P₂ hP₂ hIm hIb x
  have h12I : MeasureTheory.ConvolutionExistsAt (fun t ↦ ‖gaussianDensity μ P₁ hP₁ t‖)
      (conv μ (fun t ↦ ‖gaussianDensity μ P₂ hP₂ t‖) (fun t ↦ ‖Real.exp (I t)‖)) v
      (ContinuousLinearMap.lsmul ℝ ℝ) μ := by
    change MeasureTheory.Integrable (fun t ↦ ‖gaussianDensity μ P₁ hP₁ t‖ *
      conv μ (fun s ↦ ‖gaussianDensity μ P₂ hP₂ s‖) (fun s ↦ ‖Real.exp (I s)‖) (v - t)) μ
    rw [show conv μ (fun s ↦ ‖gaussianDensity μ P₂ hP₂ s‖) (fun s ↦ ‖Real.exp (I s)‖) =
        conv μ (gaussianDensity μ P₂ hP₂) (fun s ↦ Real.exp (I s)) from funext fun y ↦ by
      simp_rw [conv_apply, Real.norm_of_nonneg (gaussianDensity_nonneg μ P₂ hP₂ _),
        Real.norm_of_nonneg (Real.exp_pos _).le]]
    simp_rw [Real.norm_of_nonneg (gaussianDensity_nonneg μ P₁ hP₁ _)]
    exact integrable_gaussianDensity_mul_bdd μ P₁ hP₁
      ((measurable_conv_gaussianDensity_exp μ P₂ hP₂ hIm).comp (measurable_id.const_sub v))
      fun t ↦ by
        rw [Real.norm_of_nonneg (conv_gaussianDensity_exp_pos μ P₂ hP₂ hIm hIb _).le]
        exact conv_gaussianDensity_exp_le μ P₂ hP₂ (fun φ ↦ hM ⟨φ, rfl⟩) _
  exact conv_assoc μ (measurable_gaussianDensity μ P₁ hP₁).aestronglyMeasurable
    (measurable_gaussianDensity μ P₂ hP₂).aestronglyMeasurable
    (Real.measurable_exp.comp hIm).aestronglyMeasurable
    (.of_forall h12) (.of_forall h2I) h12I

/-- Additive associativity of `Wtilde` (`eq:PIadj`, `main.tex` line 904). -/
theorem Wtilde_add (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P₁ P₂ : Sym2Tensor V) (hP₁ : P₁.IsPosDef) (hP₂ : P₂.IsPosDef)
    (I : V → ℝ) (hIm : Measurable I) (hIb : BddAbove (Set.range I)) :
    Wtilde μ (P₁ + P₂) (hP₁.add hP₂) I = Wtilde μ P₁ hP₁ (Wtilde μ P₂ hP₂ I) := by
  ext v
  rw [Wtilde_apply, Wtilde_apply, show (fun y ↦ Real.exp (Wtilde μ P₂ hP₂ I y)) =
      conv μ (gaussianDensity μ P₂ hP₂) (fun φ ↦ Real.exp (I φ)) from funext fun y ↦ by
    rw [Wtilde_apply, Real.exp_log (conv_gaussianDensity_exp_pos μ P₂ hP₂ hIm hIb y)]]
  rw [conv_gaussianDensity_conv_exp μ P₁ P₂ hP₁ hP₂ hIm hIb v]

/-- Coarse-graining identity (`eq:coarseGrain`, `main.tex` L930–938): if `P_L₀ = P₁ + P_cL₀`,
then `Wtilde μ P_L₀ hP_L₀ I = Wtilde μ P_cL₀ hP_cL₀ (Wtilde μ P₁ hP₁ I)`. -/
theorem Wtilde_coarseGrain (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    {P_L₀ P_cL₀ P₁ : Sym2Tensor V} (hP_L₀ : P_L₀.IsPosDef) (hP_cL₀ : P_cL₀.IsPosDef)
    (hP₁ : P₁.IsPosDef) (hsum : P_L₀ = P₁ + P_cL₀)
    (I : V → ℝ) (hIm : Measurable I) (hIb : BddAbove (Set.range I)) :
    Wtilde μ P_L₀ hP_L₀ I = Wtilde μ P_cL₀ hP_cL₀ (Wtilde μ P₁ hP₁ I) := by
  rw [Wtilde_congr μ (hsum.trans (add_comm P₁ P_cL₀)) hP_L₀ (hP_cL₀.add hP₁) I]
  exact Wtilde_add μ P_cL₀ P₁ hP_cL₀ hP₁ I hIm hIb

/-- Additive semigroup law for `WtildePosDef` (`eq:PIadj`, `rmk:CgAction`). -/
theorem WtildePosDef_add (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P₁ P₂ : Sym2PosDef V) (I : V → ℝ) (hIm : Measurable I) (hIb : BddAbove (Set.range I)) :
    WtildePosDef μ (P₁ + P₂) I = WtildePosDef μ P₁ (WtildePosDef μ P₂ I) :=
  Wtilde_add μ P₁.val P₂.val P₁.posDef P₂.posDef I hIm hIb

/-- Coarse-graining identity bundled on `Sym2PosDef V` (`eq:coarseGrain`). -/
theorem WtildePosDef_coarseGrain (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    {P_L₀ P_cL₀ P₁ : Sym2PosDef V} (hsum : P_L₀ = P₁ + P_cL₀)
    (I : V → ℝ) (hIm : Measurable I) (hIb : BddAbove (Set.range I)) :
    WtildePosDef μ P_L₀ I = WtildePosDef μ P_cL₀ (WtildePosDef μ P₁ I) := by
  rw [hsum, add_comm]; exact WtildePosDef_add μ P_cL₀ P₁ I hIm hIb

/-- Semigroup homomorphism `(Sym2PosDef V, +) → End({ I // Measurable I ∧ BddAbove (range I) })`
realizing `Wtilde` as an additive semigroup action (`rmk:CgAction`, `main.tex` L940–946). -/
noncomputable def cgActionHom (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure] :
    Multiplicative (Sym2PosDef V) →ₙ*
      Function.End { I : V → ℝ // Measurable I ∧ BddAbove (Set.range I) } where
  toFun P I := ⟨WtildePosDef μ P.toAdd I.1,
    measurable_Wtilde μ P.toAdd.val P.toAdd.posDef I.2.1,
    bddAbove_Wtilde μ P.toAdd.val P.toAdd.posDef I.2.1 I.2.2⟩
  map_mul' P₁ P₂ := funext fun I ↦ Subtype.ext
    (WtildePosDef_add μ P₁.toAdd P₂.toAdd I.1 I.2.1 I.2.2)

theorem cgActionHom_def (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Multiplicative (Sym2PosDef V))
    (I : { I : V → ℝ // Measurable I ∧ BddAbove (Set.range I) }) :
    (cgActionHom μ P I).1 = WtildePosDef μ P.toAdd I.1 := (rfl)

@[simp] theorem cgActionHom_apply_val (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Multiplicative (Sym2PosDef V))
    (I : { I : V → ℝ // Measurable I ∧ BddAbove (Set.range I) }) (v : V) :
    (cgActionHom μ P I).1 v = WtildePosDef μ P.toAdd I.1 v := (rfl)

/-- Gaussian convolution commutes with `M ∈ GL(V)` up to replacing `P` by `actSym M⁻¹ P`
(`lem:rescaling`, `main.tex` lines 966–975). -/
theorem conv_gaussianDensity_comp_gl (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ)
    (M : LinearMap.GeneralLinearGroup ℝ V) (x : V) :
    conv μ (gaussianDensity μ P hP) (fun φ ↦ Real.exp (I φ)) (M.val x) =
      conv μ (gaussianDensity μ (actSym M⁻¹ P) (hP.actSym M⁻¹))
        (fun φ ↦ Real.exp (I (M.val φ))) x := by
  have h := congrFun
    (oscAct_conv_gl_dual μ (gaussianDensity μ P hP) (fun φ ↦ Real.exp (I φ)) M 0) x
  rw [show oscAct (conv μ (gaussianDensity μ P hP) (fun φ ↦ Real.exp (I φ))) ⟨M, 0, 0, 0⟩ x =
      conv μ (gaussianDensity μ P hP) (fun φ ↦ Real.exp (I φ)) (M.val x) by simp [oscAct_apply],
    show oscAct (fun φ ↦ Real.exp (I φ)) ⟨M, 0, 0, 0⟩ = fun φ ↦ Real.exp (I (M.val φ)) from
      funext fun φ ↦ by simp [oscAct_apply],
    (ofGL_apply M).symm, ← smul_eq_mul, ← Pi.smul_apply, ← smul_conv, ← actFun_eq_ofGL,
    actFun_gaussianDensity] at h
  exact h

/-- `GL(V)` equivariance of `Wtilde` (`eq:TactsonWtilde`, `main.tex` line 958). -/
theorem Wtilde_comp_gl (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ)
    (M : LinearMap.GeneralLinearGroup ℝ V) (x : V) :
    Wtilde μ P hP I (M.val x) =
      Wtilde μ (actSym M⁻¹ P) (hP.actSym M⁻¹) (fun φ ↦ I (M.val φ)) x := by
  simp only [Wtilde_apply, conv_gaussianDensity_comp_gl]

/-- `GL(V)` equivariance of `WtildePosDef` (`eq:TactsonWtilde`). -/
theorem WtildePosDef_comp_gl (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2PosDef V) (I : V → ℝ) (M : LinearMap.GeneralLinearGroup ℝ V) (x : V) :
    WtildePosDef μ P I (M.val x) =
      WtildePosDef μ (actSymPosDef M⁻¹ P) (fun φ ↦ I (M.val φ)) x := by
  rw [WtildePosDef_apply, WtildePosDef_apply, Wtilde_comp_gl]
  exact congrFun (Wtilde_congr μ (val_actSymPosDef M⁻¹ P).symm _ _ _) x

/-- `GL(V)` rescaling of the normalized moment generating function `Znorm` (`lem:rescaling`). -/
theorem Znorm_comp_gl_inv (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ)
    (M : LinearMap.GeneralLinearGroup ℝ V) (J : Module.Dual ℝ V) :
    Znorm μ P hP I (dualRightAction J M⁻¹) =
      Znorm μ (actSym M⁻¹ P) (hP.actSym M⁻¹) (fun φ ↦ I (M.val φ)) J := by
  have hlin : P.toLin (dualRightAction J M⁻¹) = M.val ((actSym M⁻¹ P).toLin J) := by
    rw [actSym_toLin, dualRightAction_def, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Module.End.one_eq_id, LinearMap.id_apply]
  rw [Znorm_eq_exp_mul_conv, Znorm_eq_exp_mul_conv, actSym_toBilin, hlin,
    conv_gaussianDensity_comp_gl]
  simp only [dualRightAction_def]

/-- `GL(V)` rescaling of `Wnorm` (`lem:rescaling` part 2, `main.tex` line 960). -/
theorem Wnorm_comp_gl_inv (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ)
    (M : LinearMap.GeneralLinearGroup ℝ V) (J : Module.Dual ℝ V) :
    Wnorm μ P hP I (dualRightAction J M⁻¹) =
      Wnorm μ (actSym M⁻¹ P) (hP.actSym M⁻¹) (fun φ ↦ I (M.val φ)) J := by
  simp only [Wnorm_def, Znorm_comp_gl_inv]

/-- Unnormalized `GL(V)` rescaling law (`lem:rescaling` part 2, `main.tex` line 960), recording
the exact `+ Real.log |det M|` Jacobian term omitted in `arXiv:2511.10663v1`. -/
theorem Wunnorm_comp_gl_inv (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ)
    (hIm : Measurable I) (hIb : BddAbove (Set.range I))
    (M : LinearMap.GeneralLinearGroup ℝ V) (J : Module.Dual ℝ V) :
    Wunnorm μ P hP I (dualRightAction J M⁻¹) =
      Wunnorm μ (actSym M⁻¹ P) (hP.actSym M⁻¹) (fun φ ↦ I (M.val φ)) J +
        Real.log |LinearMap.det (M : V →ₗ[ℝ] V)| := by
  have hIm' : Measurable (fun φ ↦ I (M.val φ)) :=
    hIm.comp (LinearMap.continuous_of_finiteDimensional M.val).measurable
  have hIb' : BddAbove (Set.range (fun φ ↦ I (M.val φ))) := by
    obtain ⟨C, hC⟩ := hIb
    exact ⟨C, fun _ ⟨φ, hφ⟩ ↦ hφ ▸ hC ⟨M.val φ, rfl⟩⟩
  have hdet_mul : LinearMap.det (M⁻¹ : LinearMap.GeneralLinearGroup ℝ V).val *
      LinearMap.det (M : V →ₗ[ℝ] V) = 1 := by
    rw [← LinearMap.det_comp, ← Module.End.mul_eq_comp, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Module.End.one_eq_id, LinearMap.det_id]
  have hdet_ne : |LinearMap.det (M : V →ₗ[ℝ] V)| ≠ 0 := by
    intro h0
    rw [abs_eq_zero] at h0
    rw [h0, mul_zero] at hdet_mul
    exact zero_ne_one hdet_mul
  have hdet_inv : |LinearMap.det (M⁻¹ : LinearMap.GeneralLinearGroup ℝ V).val| =
      |LinearMap.det (M : V →ₗ[ℝ] V)|⁻¹ := by
    rw [eq_inv_of_mul_eq_one_left hdet_mul, abs_inv]
  rw [Wunnorm_eq_Wnorm_add_log μ P hP I hIm hIb (dualRightAction J M⁻¹),
    Wunnorm_eq_Wnorm_add_log μ (actSym M⁻¹ P) (hP.actSym M⁻¹) (fun φ ↦ I (M.val φ)) hIm' hIb' J,
    Wnorm_comp_gl_inv, gaussianNormConst_actSym μ P hP M⁻¹, hdet_inv,
    Real.log_mul (inv_ne_zero hdet_ne) (gaussianNormConst_ne_zero μ P hP), Real.log_inv]
  ring

section ObservablesAndMoments

open scoped Topology

private lemma hasDerivAt_Zunnorm_smul_aux (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) {I : V → ℝ}
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (J : Module.Dual ℝ V) :
    HasDerivAt (fun t : ℝ ↦ Zunnorm μ P hP I (t • J))
      (∫ φ, J φ * Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ) ∂μ) 0 := by
  let F : ℝ → V → ℝ := fun t φ ↦ Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + (t • J) φ)
  let F' : ℝ → V → ℝ :=
    fun t φ ↦ J φ * Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + (t • J) φ)
  let bound : V → ℝ := fun φ ↦
    Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + ((2 : ℝ) • J) φ) +
      Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + ((-2 : ℝ) • J) φ)
  have hmeas_F : ∀ t : ℝ, Measurable (F t) := fun t ↦ by
    rw [show F t = fun φ ↦ gaussianUnnorm P hP φ * Real.exp (I φ) * Real.exp (t * dualToCLM J φ)
      from funext fun φ ↦ by simp only [F, gaussianUnnorm_apply, LinearMap.smul_apply,
        smul_eq_mul, dualToCLM_apply, ← Real.exp_add]]
    exact (((ContDiff.gaussianUnnorm (n := (⊤ : ℕ∞)) P hP).continuous.measurable).mul
      (Real.measurable_exp.comp hIm)).mul
      (Real.measurable_exp.comp ((dualToCLM J).continuous.measurable.const_mul t))
  have h_bound : ∀ᵐ φ ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t φ‖ ≤ bound φ :=
    .of_forall fun φ t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      have hnorm : ‖F' t φ‖ = (|J φ| * Real.exp (t * J φ)) *
          Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ) := by
        simp only [F', Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          LinearMap.smul_apply, smul_eq_mul]; rw [Real.exp_add]; ring
      have hbd : (Real.exp (2 * J φ) + Real.exp (-2 * J φ)) *
          Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ) = bound φ := by
        rw [add_mul, ← Real.exp_add, ← Real.exp_add]
        simp only [bound, LinearMap.smul_apply, smul_eq_mul]; congr 1 <;> congr 1 <;> ring
      exact hnorm.trans_le ((mul_le_mul_of_nonneg_right (abs_mul_exp_le ht)
        (Real.exp_pos _).le).trans_eq hbd)
  have h_diff : ∀ᵐ φ ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun x ↦ F x φ) (F' t φ) t :=
    .of_forall fun φ t _ ↦ by
      simpa only [F, F', LinearMap.smul_apply, smul_eq_mul, id_eq, one_mul, mul_comm (J φ)] using
        (((hasDerivAt_id t).mul_const (J φ)).const_add
          (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ)).exp
  simpa only [F, F', Zunnorm_def, zero_smul, LinearMap.zero_apply, add_zero] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 one_pos)
      (.of_forall fun t ↦ (hmeas_F t).aestronglyMeasurable)
      (integrable_genIntegrand μ P hP hIm hIb (0 • J))
      (by rw [show F' 0 = fun φ ↦ dualToCLM J φ * F 0 φ from funext fun φ ↦ by simp [F, F']]
          exact ((dualToCLM J).continuous.measurable.mul (hmeas_F 0)).aestronglyMeasurable)
      h_bound ((integrable_genIntegrand μ P hP hIm hIb ((2 : ℝ) • J)).add
        (integrable_genIntegrand μ P hP hIm hIb ((-2 : ℝ) • J))) h_diff).2

/-- First-moment recovery for `Zunnorm` along `t ↦ t • J` (`eq:ObsZ`, `main.tex` line 204). -/
theorem hasDerivAt_Zunnorm_smul (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ)
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (J : Module.Dual ℝ V) :
    HasDerivAt (fun t : ℝ ↦ Zunnorm μ P hP I (t • J))
      (Zunnorm μ P hP I 0 * expectation μ P hP I J) 0 := by
  rw [expectation_def, mul_div_cancel₀ _ (Zunnorm_pos μ P hP hIm hIb 0).ne']
  exact hasDerivAt_Zunnorm_smul_aux μ P hP hIm hIb J

/-- First-moment recovery for `Znorm` along `t ↦ t • J` (`eq:ObsZ`, `main.tex` line 204). -/
theorem hasDerivAt_Znorm_smul (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ)
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (J : Module.Dual ℝ V) :
    HasDerivAt (fun t : ℝ ↦ Znorm μ P hP I (t • J))
      (Znorm μ P hP I 0 * expectation μ P hP I J) 0 := by
  simpa only [Znorm_def, mul_div_right_comm] using
    (hasDerivAt_Zunnorm_smul μ P hP I hIm hIb J).div_const (gaussianNormConst μ P hP)

/-- Derivative formula recovering `⟨J⟩` from `Znorm` (`eq:ObsZ`, `main.tex` line 205). -/
theorem deriv_Znorm_smul_div (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ)
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (J : Module.Dual ℝ V) :
    deriv (fun t : ℝ ↦ Znorm μ P hP I (t • J)) 0 / Znorm μ P hP I 0 =
      expectation μ P hP I J := by
  rw [(hasDerivAt_Znorm_smul μ P hP I hIm hIb J).deriv,
    mul_div_cancel_left₀ _ (Znorm_pos μ P hP hIm hIb 0).ne']

/-- Derivative formula recovering `⟨J⟩` from `Zunnorm` (`eq:ObsZ`, `main.tex` line 205). -/
theorem deriv_Zunnorm_smul_div (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ)
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (J : Module.Dual ℝ V) :
    deriv (fun t : ℝ ↦ Zunnorm μ P hP I (t • J)) 0 / Zunnorm μ P hP I 0 =
      expectation μ P hP I J := by
  rw [(hasDerivAt_Zunnorm_smul μ P hP I hIm hIb J).deriv,
    mul_div_cancel_left₀ _ (Zunnorm_pos μ P hP hIm hIb 0).ne']

/-- First-moment recovery directly from `Wnorm`. -/
theorem hasDerivAt_Wnorm_smul (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ)
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (J : Module.Dual ℝ V) :
    HasDerivAt (fun t : ℝ ↦ Wnorm μ P hP I (t • J)) (expectation μ P hP I J) 0 := by
  have hz : Znorm μ P hP I 0 ≠ 0 := (Znorm_pos μ P hP hIm hIb 0).ne'
  simpa only [Wnorm_def, zero_smul, mul_div_cancel_left₀ _ hz] using
    (hasDerivAt_Znorm_smul μ P hP I hIm hIb J).log (by simpa only [zero_smul] using hz)

/-- Invariance of `Z[P, I](J) / Z[P, I](0)` under constant rescaling (`main.tex` line 212). -/
theorem Znorm_div_Znorm_zero_eq_Zunnorm_div (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ) (J : Module.Dual ℝ V) :
    Znorm μ P hP I J / Znorm μ P hP I 0 = Zunnorm μ P hP I J / Zunnorm μ P hP I 0 := by
  simp only [Znorm_def]; exact div_div_div_cancel_right₀ (gaussianNormConst_ne_zero μ P hP) _ _

/-- Exponential moment identity `Z[P, I](J) / Z[P, I](0) = ⟨exp J⟩` (`main.tex` line 199). -/
theorem Znorm_div_Znorm_zero_eq_expectation (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ) (J : Module.Dual ℝ V) :
    Znorm μ P hP I J / Znorm μ P hP I 0 = expectation μ P hP I (fun φ ↦ Real.exp (J φ)) := by
  rw [Znorm_div_Znorm_zero_eq_Zunnorm_div, expectation_def, Zunnorm_def]
  congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
  dsimp only; rw [← Real.exp_add]; congr 1; ring

/-- Normalization of `expectation` on `1` (`n = 0` term of `main.tex` line 200). -/
theorem expectation_const_one (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) {I : V → ℝ}
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) :
    expectation μ P hP I (fun _ ↦ 1) = 1 := by
  rw [expectation_def, show (∫ φ, (1 : ℝ) * Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ)
    ∂μ) = Zunnorm μ P hP I 0 by rw [Zunnorm_def]; simp]
  exact div_self (Zunnorm_pos μ P hP hIm hIb 0).ne'

/-- First moment of any linear observable vanishes in the centered free theory (`I = 0`). -/
theorem expectation_free_dual (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (J : Module.Dual ℝ V) :
    expectation μ P hP 0 J = 0 := by
  have hW : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t * t) * P.toBilin J J) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul (1 / 2 : ℝ)
      |>.mul_const (P.toBilin J J))
  have h0 := hasDerivAt_Wnorm_smul μ P hP 0 measurable_const ⟨0, by simp⟩ J
  rw [show (fun t : ℝ ↦ Wnorm μ P hP 0 (t • J)) = fun t ↦ (1 / 2 : ℝ) * (t * t) * P.toBilin J J
    from funext fun t ↦ by rw [Wnorm_free_zero]; simp only [LinearMap.map_smul,
      LinearMap.smul_apply, smul_eq_mul]; ring] at h0
  exact h0.unique hW

private lemma abs_pow_succ_mul_exp_le {u t : ℝ} (ht : |t| < 1) (n : ℕ) :
    |u| ^ (n + 1) * Real.exp (t * u) ≤
      (Nat.factorial (n + 1) : ℝ) * (Real.exp (2 * u) + Real.exp (-2 * u)) := by
  have hpow : |u| ^ (n + 1) ≤ (Nat.factorial (n + 1) : ℝ) * Real.exp |u| := by
    have h1 := Real.pow_div_factorial_le_exp |u| (abs_nonneg u) (n + 1)
    rwa [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)), mul_comm] at h1
  have htu : t * u ≤ |u| := (le_abs_self _).trans <| (abs_mul t u).le.trans
    ((mul_le_mul_of_nonneg_right ht.le (abs_nonneg u)).trans_eq (one_mul _))
  have h2u : Real.exp (2 * |u|) ≤ Real.exp (2 * u) + Real.exp (-2 * u) := by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0]; linarith [Real.exp_pos (-2 * u)]
    · rw [abs_of_nonpos hu0, mul_neg, neg_mul]; linarith [Real.exp_pos (2 * u)]
  calc |u| ^ (n + 1) * Real.exp (t * u)
      ≤ ((Nat.factorial (n + 1) : ℝ) * Real.exp |u|) * Real.exp |u| :=
        mul_le_mul hpow (Real.exp_le_exp.mpr htu) (Real.exp_pos _).le (by positivity)
    _ = (Nat.factorial (n + 1) : ℝ) * Real.exp (2 * |u|) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (Nat.factorial (n + 1) : ℝ) * (Real.exp (2 * u) + Real.exp (-2 * u)) :=
        mul_le_mul_of_nonneg_left h2u (by positivity)

private lemma measurable_pow_mul_genIntegrand (P : Sym2Tensor V) (hP : P.IsPosDef)
    {I : V → ℝ} (hIm : Measurable I) (J : Module.Dual ℝ V) (k : ℕ) (t : ℝ) :
    Measurable (fun φ ↦ J φ ^ k *
      Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + (t • J) φ)) := by
  have h1 : Measurable (fun φ ↦ (dualToCLM J φ) ^ k) :=
    ((dualToCLM J).continuous.measurable).pow_const k
  have h2 : Measurable (fun φ ↦
      gaussianUnnorm P hP φ * Real.exp (I φ) * Real.exp (t * dualToCLM J φ)) :=
    (((ContDiff.gaussianUnnorm (n := (⊤ : ℕ∞)) P hP).continuous.measurable).mul
      (Real.measurable_exp.comp hIm)).mul
      (Real.measurable_exp.comp ((dualToCLM J).continuous.measurable.const_mul t))
  convert h1.mul h2 using 1
  ext φ
  simp only [Pi.mul_apply, dualToCLM_apply, gaussianUnnorm_apply, LinearMap.smul_apply,
    smul_eq_mul, ← Real.exp_add]

private lemma integrable_pow_mul_genIntegrand (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) {I : V → ℝ}
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (J : Module.Dual ℝ V) (k : ℕ) (t : ℝ) :
    MeasureTheory.Integrable (fun φ ↦ J φ ^ k *
      Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + (t • J) φ)) μ := by
  refine (((integrable_genIntegrand μ P hP hIm hIb ((t + 1) • J)).add
    (integrable_genIntegrand μ P hP hIm hIb ((t - 1) • J))).const_mul
    (Nat.factorial k : ℝ)).mono'
    (measurable_pow_mul_genIntegrand P hP hIm J k t).aestronglyMeasurable (.of_forall fun φ ↦ ?_)
  have hpow : |J φ| ^ k ≤ (Nat.factorial k : ℝ) * Real.exp |J φ| := by
    have h1 := Real.pow_div_factorial_le_exp |J φ| (abs_nonneg (J φ)) k
    rwa [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)), mul_comm] at h1
  have habs : Real.exp |J φ| ≤ Real.exp (J φ) + Real.exp (-J φ) := by
    rcases le_total 0 (J φ) with h0 | h0
    · rw [abs_of_nonneg h0]; linarith [Real.exp_pos (-J φ)]
    · rw [abs_of_nonpos h0]; linarith [Real.exp_pos (J φ)]
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  calc |J φ| ^ k * Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + (t • J) φ)
      ≤ ((Nat.factorial k : ℝ) * (Real.exp (J φ) + Real.exp (-J φ))) *
          Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + (t • J) φ) :=
        mul_le_mul_of_nonneg_right (hpow.trans (mul_le_mul_of_nonneg_left habs (by positivity)))
          (Real.exp_pos _).le
    _ = (Nat.factorial k : ℝ) *
          (Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + ((t + 1) • J) φ) +
           Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + ((t - 1) • J) φ)) := by
        rw [mul_assoc, add_mul, ← Real.exp_add, ← Real.exp_add]
        simp only [LinearMap.smul_apply, smul_eq_mul]; congr 2 <;> congr 1 <;> ring

private lemma hasDerivAt_momentIntegral_smul (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) {I : V → ℝ}
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (J : Module.Dual ℝ V) (n : ℕ)
    {t : ℝ} (ht : t ∈ Metric.ball (0 : ℝ) 1) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ φ, J φ ^ n *
        Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + (s • J) φ) ∂μ)
      (∫ φ, J φ ^ (n + 1) *
        Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + (t • J) φ) ∂μ) t := by
  let F : ℝ → V → ℝ := fun s φ ↦
    J φ ^ n * Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + (s • J) φ)
  let F' : ℝ → V → ℝ := fun s φ ↦
    J φ ^ (n + 1) * Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + (s • J) φ)
  let bound : V → ℝ := fun φ ↦ (Nat.factorial (n + 1) : ℝ) *
    (Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + ((2 : ℝ) • J) φ) +
     Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + ((-2 : ℝ) • J) φ))
  have h_bound : ∀ᵐ φ ∂μ, ∀ s ∈ Metric.ball (0 : ℝ) 1, ‖F' s φ‖ ≤ bound φ :=
    .of_forall fun φ s hs ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      have hnorm : ‖F' s φ‖ = (|J φ| ^ (n + 1) * Real.exp (s * J φ)) *
          Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ) := by
        simp only [F', Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
          LinearMap.smul_apply, smul_eq_mul]
        rw [Real.exp_add]; ring
      have hbd : ((Nat.factorial (n + 1) : ℝ) * (Real.exp (2 * J φ) + Real.exp (-2 * J φ))) *
          Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ) = bound φ := by
        rw [mul_assoc, add_mul, ← Real.exp_add, ← Real.exp_add]
        simp only [bound, LinearMap.smul_apply, smul_eq_mul]; congr 2 <;> congr 1 <;> ring
      exact hnorm.trans_le ((mul_le_mul_of_nonneg_right (abs_pow_succ_mul_exp_le hs n)
        (Real.exp_pos _).le).trans_eq hbd)
  have h_diff : ∀ᵐ φ ∂μ, ∀ s ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun x ↦ F x φ) (F' s φ) s :=
    .of_forall fun φ s _ ↦ by
      have hexp := (((hasDerivAt_id s).mul_const (J φ)).const_add
        (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ)).exp
      convert hexp.const_mul (J φ ^ n) using 1
      · ext x
        simp only [F, LinearMap.smul_apply, smul_eq_mul, id_eq]
      · simp only [F', LinearMap.smul_apply, smul_eq_mul, id_eq, one_mul, pow_succ]
        ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.isOpen_ball.mem_nhds ht)
    (.of_forall fun s ↦ (measurable_pow_mul_genIntegrand P hP hIm J n s).aestronglyMeasurable)
    (integrable_pow_mul_genIntegrand μ P hP hIm hIb J n t)
    (measurable_pow_mul_genIntegrand P hP hIm J (n + 1) t).aestronglyMeasurable
    h_bound
    (((integrable_genIntegrand μ P hP hIm hIb ((2 : ℝ) • J)).add
      (integrable_genIntegrand μ P hP hIm hIb ((-2 : ℝ) • J))).const_mul
      (Nat.factorial (n + 1) : ℝ))
    h_diff).2

/-- Arbitrary-order moment recovery for `Zunnorm` along `t ↦ t • J` (`eq:ObsZ`, `main.tex`
lines 204–208). -/
theorem iteratedDeriv_Zunnorm_smul (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ)
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (J : Module.Dual ℝ V) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ Zunnorm μ P hP I (t • J)) 0 =
      ∫ φ, J φ ^ n * Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ) ∂μ := by
  have hind : ∀ k : ℕ, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      iteratedDeriv k (fun s : ℝ ↦ Zunnorm μ P hP I (s • J)) t =
        ∫ φ, J φ ^ k * Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + (t • J) φ) ∂μ := by
    intro k
    induction k with
    | zero =>
      intro t _
      rw [iteratedDeriv_zero, Zunnorm_def]
      simp only [pow_zero, one_mul]
    | succ k ih =>
      intro t ht
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv k (fun s : ℝ ↦ Zunnorm μ P hP I (s • J)) =ᶠ[𝓝 t]
          fun s : ℝ ↦ ∫ φ, J φ ^ k *
            Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + (s • J) φ) ∂μ :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds ht) fun s hs ↦ ih s hs
      rw [heq.deriv_eq, (hasDerivAt_momentIntegral_smul μ P hP hIm hIb J k ht).deriv]
  simpa only [zero_smul, LinearMap.zero_apply, add_zero] using
    hind n 0 (Metric.mem_ball_self zero_lt_one)

/-- Arbitrary-order derivative formula recovering `⟨J ^ n⟩` from `Znorm` (`eq:ObsZ`, `main.tex`
lines 204–208). -/
theorem iteratedDeriv_Znorm_smul_div (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ)
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (J : Module.Dual ℝ V) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ Znorm μ P hP I (t • J)) 0 / Znorm μ P hP I 0 =
      expectation μ P hP I (fun φ ↦ J φ ^ n) := by
  have hfn : (fun t : ℝ ↦ Znorm μ P hP I (t • J)) =
      fun t : ℝ ↦ Zunnorm μ P hP I (t • J) * (gaussianNormConst μ P hP)⁻¹ :=
    funext fun t ↦ by rw [Znorm_def, div_eq_mul_inv]
  rw [hfn, iteratedDeriv_mul_const_field, ← div_eq_mul_inv, Znorm_def,
    div_div_div_cancel_right₀ (gaussianNormConst_ne_zero μ P hP) _ _,
    iteratedDeriv_Zunnorm_smul μ P hP I hIm hIb J n, expectation_def]

/-- Exponential series expansion `Z[P, I](J) / Z[P, I](0) = ∑' n, (n!)⁻¹ ⟨J ^ n⟩` (`eq:ObsZ`,
`main.tex` lines 199–200). -/
theorem hasSum_Znorm_div_Znorm_zero (μ : MeasureTheory.Measure V) [μ.IsAddHaarMeasure]
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ)
    (hIm : Measurable I) (hIb : BddAbove (Set.range I)) (J : Module.Dual ℝ V) :
    HasSum (fun n : ℕ ↦ (Nat.factorial n : ℝ)⁻¹ * expectation μ P hP I (fun φ ↦ J φ ^ n))
      (Znorm μ P hP I J / Znorm μ P hP I 0) := by
  let F : ℕ → V → ℝ := fun n φ ↦ (Nat.factorial n : ℝ)⁻¹ *
    (J φ ^ n * Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ))
  let bound : ℕ → V → ℝ := fun n φ ↦ ((Nat.factorial n : ℝ)⁻¹ * |J φ| ^ n) *
    Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ)
  have hF_meas : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (F n) μ := fun n ↦ by
    have hm := (measurable_pow_mul_genIntegrand P hP hIm J n 0).const_mul (Nat.factorial n : ℝ)⁻¹
    simpa only [F, zero_smul, LinearMap.zero_apply, add_zero] using hm.aestronglyMeasurable
  have h_bound : ∀ n : ℕ, ∀ᵐ φ ∂μ, ‖F n φ‖ ≤ bound n φ := fun n ↦
    .of_forall fun φ ↦ by
      simp only [F, bound, Real.norm_eq_abs, abs_mul, abs_pow, abs_inv, Nat.abs_cast,
        abs_of_pos (Real.exp_pos _), mul_assoc, le_refl]
  have h_bound_hasSum : ∀ φ : V, HasSum (fun n ↦ bound n φ)
      (Real.exp |J φ| * Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ)) := fun φ ↦ by
    have hs := (NormedSpace.expSeries_div_hasSum_exp |J φ|).mul_right
      (Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ))
    simpa only [bound, div_eq_inv_mul, ← Real.exp_eq_exp_ℝ] using hs
  have h_tsum_eq : (fun φ ↦ ∑' n, bound n φ) = fun φ ↦
      Real.exp |J φ| * Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ) :=
    funext fun φ ↦ (h_bound_hasSum φ).tsum_eq
  have h_bound_meas : Measurable (fun φ ↦ ∑' n, bound n φ) := by
    rw [h_tsum_eq]
    have h1 : Measurable (fun φ ↦ Real.exp |dualToCLM J φ|) :=
      Real.measurable_exp.comp (continuous_abs.measurable.comp (dualToCLM J).continuous.measurable)
    have h2 : Measurable (fun φ ↦ gaussianUnnorm P hP φ * Real.exp (I φ)) :=
      ((ContDiff.gaussianUnnorm (n := (⊤ : ℕ∞)) P hP).continuous.measurable).mul
        (Real.measurable_exp.comp hIm)
    convert h1.mul h2 using 1
    ext φ
    simp only [Pi.mul_apply, dualToCLM_apply, gaussianUnnorm_apply, ← Real.exp_add]
  have h_bound_int : MeasureTheory.Integrable (fun φ ↦ ∑' n, bound n φ) μ := by
    refine ((integrable_genIntegrand μ P hP hIm hIb J).add
      (integrable_genIntegrand μ P hP hIm hIb (-J))).mono'
      h_bound_meas.aestronglyMeasurable (.of_forall fun φ ↦ ?_)
    rw [congrFun h_tsum_eq φ,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    have habs : Real.exp |J φ| ≤ Real.exp (J φ) + Real.exp (-J φ) := by
      rcases le_total 0 (J φ) with h0 | h0
      · rw [abs_of_nonneg h0]; linarith [Real.exp_pos (-J φ)]
      · rw [abs_of_nonpos h0]; linarith [Real.exp_pos (J φ)]
    calc Real.exp |J φ| * Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ)
        ≤ (Real.exp (J φ) + Real.exp (-J φ)) *
            Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ) :=
          mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
      _ = Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + J φ) +
            Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + (-J) φ) := by
          rw [add_mul, ← Real.exp_add, ← Real.exp_add]
          simp only [LinearMap.neg_apply]; ring_nf
  have h_lim : ∀ᵐ φ ∂μ, HasSum (fun n ↦ F n φ)
      (Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ + J φ)) :=
    .of_forall fun φ ↦ by
      have hs := (NormedSpace.expSeries_div_hasSum_exp (J φ)).mul_right
        (Real.exp (-((1 / 2 : ℝ) * P.invBilin hP φ φ) + I φ))
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, add_comm (J φ)] at hs
      simpa only [F, div_eq_inv_mul, mul_assoc] using hs
  have hint_sum := MeasureTheory.hasSum_integral_of_dominated_convergence bound hF_meas h_bound
    (.of_forall fun φ ↦ (h_bound_hasSum φ).summable) h_bound_int h_lim
  have hint_div := hint_sum.div_const (Zunnorm μ P hP I 0)
  rw [Znorm_div_Znorm_zero_eq_Zunnorm_div, Zunnorm_def]
  convert hint_div using 1
  ext n
  rw [expectation_def, mul_div_assoc', ← MeasureTheory.integral_const_mul]

end ObservablesAndMoments

end AnalyticGeneratingFunctions

end Papers.arxiv_2511_10663
