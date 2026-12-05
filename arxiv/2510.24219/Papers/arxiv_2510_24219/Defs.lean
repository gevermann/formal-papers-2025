module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Khartov, "Denseness in total
   variation and the class of rational-infinitely divisible distributions", arXiv:2510.24219,
   https://arxiv.org/abs/2510.24219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Probability.LevyProcess.QuasiInfinitelyDivisibleExt
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.VectorMeasure.Operations
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation
import TauCeti.Probability.Cdf
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Distribution Function Classes, Support Extremes, and Total Variation

Foundational definitions and total-variation API for cumulative distribution functions on `ℝ`,
their Lebesgue–Stieltjes probability measures, supports, extremes, symmetry predicates, lattice
and mixture subclasses, infinitely divisible and rational-infinitely divisible classes, and
denseness in total variation under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_24219

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal Pointwise Topology

/-! ### Distribution functions and canonical Lebesgue–Stieltjes measure bridge -/

/-- Class of cumulative distribution functions on `ℝ`. -/
def DF : Set (ℝ → ℝ) := {F | IsCdf F}
theorem DF_def : DF = {F | IsCdf F} := by rfl
@[simp, grind =] theorem mem_DF_iff {F : ℝ → ℝ} : F ∈ DF ↔ IsCdf F := by rfl
/-- Canonical Borel probability measure on `ℝ` associated with `F : ℝ → ℝ`, coinciding with the
Lebesgue–Stieltjes measure of `F` when `F ∈ DF` and defaulting to `Measure.dirac 0` otherwise. -/
noncomputable def cdfMeasure (F : ℝ → ℝ) : Measure ℝ :=
  @dite (Measure ℝ) (IsCdf F) (Classical.propDecidable _)
    (fun hF ↦ hF.toStieltjesFunction.measure) (fun _ ↦ Measure.dirac 0)
theorem cdfMeasure_def (F : ℝ → ℝ) :
    cdfMeasure F = @dite (Measure ℝ) (IsCdf F) (Classical.propDecidable _)
      (fun hF ↦ hF.toStieltjesFunction.measure) (fun _ ↦ .dirac 0) := by rfl
theorem cdfMeasure_of_mem_DF {F : ℝ → ℝ} (hF : F ∈ DF) :
    cdfMeasure F = (mem_DF_iff.mp hF).toStieltjesFunction.measure :=
  dite_eq_left_of_eq_true (eq_true (mem_DF_iff.mp hF))
/-- `cdfMeasure F` is a Borel probability measure for every `F : ℝ → ℝ`. -/
instance instIsProbabilityMeasureCdfMeasure (F : ℝ → ℝ) : IsProbabilityMeasure (cdfMeasure F) := by
  rw [cdfMeasure_def]; split_ifs with hF; exacts [hF.isProbabilityMeasure_measure, inferInstance]
theorem isProbabilityMeasure_cdfMeasure {F : ℝ → ℝ} (_hF : F ∈ DF) :
    IsProbabilityMeasure (cdfMeasure F) := inferInstance
@[simp, grind =] theorem cdf_cdfMeasure {F : ℝ → ℝ} (hF : F ∈ DF) :
    (cdf (cdfMeasure F) : ℝ → ℝ) = F := by
  rw [cdfMeasure_of_mem_DF hF, (mem_DF_iff.mp hF).cdf_measure]
theorem apply_eq_cdfMeasure_real_Iic {F : ℝ → ℝ} (hF : F ∈ DF) (x : ℝ) :
    F x = (cdfMeasure F).real (Iic x) := by rw [← cdf_eq_real (cdfMeasure F) x, cdf_cdfMeasure hF]
theorem ofReal_apply_eq_cdfMeasure_Iic {F : ℝ → ℝ} (hF : F ∈ DF) (x : ℝ) :
    ENNReal.ofReal (F x) = cdfMeasure F (Iic x) := by
  rw [← ofReal_cdf (cdfMeasure F) x, cdf_cdfMeasure hF]
theorem cdf_mem_DF (μ : Measure ℝ) : (cdf μ : ℝ → ℝ) ∈ DF := isCdf_cdf μ
@[simp, grind =] theorem cdfMeasure_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    cdfMeasure (cdf μ) = μ := by have hF : IsCdf (cdf μ) := isCdf_cdf μ; rw [
  cdfMeasure_of_mem_DF (cdf_mem_DF μ), show mem_DF_iff.mp (cdf_mem_DF μ) = hF from rfl,
  show hF.toStieltjesFunction = cdf μ from
    StieltjesFunction.ext fun x ↦ by rw [hF.coe_toStieltjesFunction], measure_cdf]
theorem cdfMeasure_eq_iff {F G : ℝ → ℝ} (hF : F ∈ DF) (hG : G ∈ DF) :
    cdfMeasure F = cdfMeasure G ↔ F = G := ⟨fun h ↦ by simpa [cdf_cdfMeasure hF, cdf_cdfMeasure hG]
  using (congrArg (fun μ : Measure ℝ ↦ (cdf μ : ℝ → ℝ)) h), fun h ↦ h ▸ rfl⟩
/-- Characteristic function `t ↦ ∫ x, exp (i t x) d(cdfMeasure F)` of `F : ℝ → ℝ`. -/
noncomputable def cdfCharFun (F : ℝ → ℝ) (t : ℝ) : ℂ := charFun (cdfMeasure F) t
theorem cdfCharFun_def (F : ℝ → ℝ) : cdfCharFun F = fun t ↦ charFun (cdfMeasure F) t := by rfl
@[simp, grind =] theorem cdfCharFun_apply (F : ℝ → ℝ) (t : ℝ) :
    cdfCharFun F t = charFun (cdfMeasure F) t := by rfl
/-- Convolution `F₁ * F₂` of two functions on `ℝ` via `cdfMeasure` convolution. -/
noncomputable def cdfConv (F₁ F₂ : ℝ → ℝ) (x : ℝ) : ℝ := cdf (cdfMeasure F₁ ∗ cdfMeasure F₂) x
theorem cdfConv_def (F₁ F₂ : ℝ → ℝ) :
    cdfConv F₁ F₂ = fun x ↦ cdf (cdfMeasure F₁ ∗ cdfMeasure F₂) x := by rfl
theorem cdfConv_apply (F₁ F₂ : ℝ → ℝ) (x : ℝ) :
    cdfConv F₁ F₂ x = cdf (cdfMeasure F₁ ∗ cdfMeasure F₂) x := by rfl
theorem cdfConv_mem_DF (F₁ F₂ : ℝ → ℝ) : cdfConv F₁ F₂ ∈ DF := cdf_mem_DF _
@[simp, grind =] theorem cdfMeasure_cdfConv (F₁ F₂ : ℝ → ℝ) :
    cdfMeasure (cdfConv F₁ F₂) = cdfMeasure F₁ ∗ cdfMeasure F₂ := cdfMeasure_cdf _
@[grind =] theorem cdfCharFun_cdfConv (F₁ F₂ : ℝ → ℝ) (t : ℝ) :
    cdfCharFun (cdfConv F₁ F₂) t = cdfCharFun F₁ t * cdfCharFun F₂ t := by
  rw [cdfCharFun_apply, cdfMeasure_cdfConv, charFun_conv, ← cdfCharFun_apply, ← cdfCharFun_apply]
theorem cdfConv_comm (F₁ F₂ : ℝ → ℝ) : cdfConv F₁ F₂ = cdfConv F₂ F₁ := by
  simp_rw [cdfConv_def, Measure.conv_comm]
theorem cdfConv_assoc (F₁ F₂ F₃ : ℝ → ℝ) :
    cdfConv (cdfConv F₁ F₂) F₃ = cdfConv F₁ (cdfConv F₂ F₃) := by
  rw [← cdfMeasure_eq_iff (cdfConv_mem_DF _ _) (cdfConv_mem_DF _ _)]; simp [Measure.conv_assoc]
/-- Degenerate cumulative distribution function with unit jump at `a : ℝ`. -/
noncomputable def diracCdf (a : ℝ) (x : ℝ) : ℝ := cdf (Measure.dirac a) x
theorem diracCdf_def (a : ℝ) : diracCdf a = fun x ↦ cdf (Measure.dirac a) x := by rfl
theorem diracCdf_mem_DF (a : ℝ) : diracCdf a ∈ DF := cdf_mem_DF (Measure.dirac a)
@[simp, grind =] theorem cdfMeasure_diracCdf (a : ℝ) :
    cdfMeasure (diracCdf a) = Measure.dirac a := cdfMeasure_cdf (Measure.dirac a)
@[simp, grind =] theorem diracCdf_apply (a x : ℝ) : diracCdf a x = if a ≤ x then 1 else 0 := by
  change cdf (Measure.dirac a) x = if a ≤ x then 1 else 0
  rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' a measurableSet_Iic, indicator_apply]
  simp only [mem_Iic, Pi.one_apply]; split_ifs <;> simp
@[grind =] theorem cdfCharFun_diracCdf (a t : ℝ) :
    cdfCharFun (diracCdf a) t = Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)) := by
  rw [cdfCharFun_apply, cdfMeasure_diracCdf, charFun_apply_real, integral_dirac]; congr 1; ring
private lemma convexComb_eq_cdf {F₁ F₂ : ℝ → ℝ} (hF₁ : F₁ ∈ DF) (hF₂ : F₂ ∈ DF)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (ENNReal.ofReal c • cdfMeasure F₁ +
      ENNReal.ofReal (1 - c) • cdfMeasure F₂) ∧
    (fun x ↦ c * F₁ x + (1 - c) * F₂ x) = (cdf (ENNReal.ofReal c • cdfMeasure F₁ +
      ENNReal.ofReal (1 - c) • cdfMeasure F₂) : ℝ → ℝ) := by
  let μ := ENNReal.ofReal c • cdfMeasure F₁ + ENNReal.ofReal (1 - c) • cdfMeasure F₂
  let hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hc.1 (sub_nonneg.mpr hc.2), add_sub_cancel, ENNReal.ofReal_one]⟩
  refine ⟨hprob, funext fun x ↦ ?_⟩
  rw [cdf_eq_real, apply_eq_cdfMeasure_real_Iic hF₁, apply_eq_cdfMeasure_real_Iic hF₂]
  simp only [measureReal_def, add_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hc.2)]
theorem convexComb_mem_DF {F₁ F₂ : ℝ → ℝ} (hF₁ : F₁ ∈ DF) (hF₂ : F₂ ∈ DF)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : (fun x ↦ c * F₁ x + (1 - c) * F₂ x) ∈ DF :=
  (convexComb_eq_cdf hF₁ hF₂ hc).2 ▸ cdf_mem_DF _
theorem cdfMeasure_convexComb {F₁ F₂ : ℝ → ℝ} (hF₁ : F₁ ∈ DF) (hF₂ : F₂ ∈ DF)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    cdfMeasure (fun x ↦ c * F₁ x + (1 - c) * F₂ x) =
      ENNReal.ofReal c • cdfMeasure F₁ + ENNReal.ofReal (1 - c) • cdfMeasure F₂ := by
  obtain ⟨hprob, heq⟩ := convexComb_eq_cdf hF₁ hF₂ hc; exact heq.symm ▸ @cdfMeasure_cdf _ hprob
theorem cdfCharFun_convexComb {F₁ F₂ : ℝ → ℝ} (hF₁ : F₁ ∈ DF) (hF₂ : F₂ ∈ DF)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    cdfCharFun (fun x ↦ c * F₁ x + (1 - c) * F₂ x) t =
      (c : ℂ) * cdfCharFun F₁ t + (1 - (c : ℂ)) * cdfCharFun F₂ t := by
  have hint (μ : Measure ℝ) [IsProbabilityMeasure μ] :=
    (BoundedContinuousFunction.innerProbChar t).integrable (μ := μ)
  rw [cdfCharFun_apply, cdfMeasure_convexComb hF₁ hF₂ hc, charFun_eq_integral_innerProbChar,
    integral_add_measure ((hint _).smul_measure ENNReal.ofReal_ne_top)
      ((hint _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hc.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hc.2), Complex.real_smul,
    Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, ← charFun_eq_integral_innerProbChar,
    ← charFun_eq_integral_innerProbChar, ← cdfCharFun_apply, ← cdfCharFun_apply]

/-! ### Support, boundaries, and symmetry of distribution functions -/

/-- Set of points of increase (support) of `F : ℝ → ℝ`. -/
def cdfSupp (F : ℝ → ℝ) : Set ℝ := {x : ℝ | ∀ ε : ℝ, 0 < ε → 0 < F (x + ε) - F (x - ε)}
theorem cdfSupp_def (F : ℝ → ℝ) :
    cdfSupp F = {x : ℝ | ∀ ε : ℝ, 0 < ε → 0 < F (x + ε) - F (x - ε)} := by rfl
@[simp, grind =] theorem mem_cdfSupp_iff {F : ℝ → ℝ} {x : ℝ} :
    x ∈ cdfSupp F ↔ ∀ ε : ℝ, 0 < ε → 0 < F (x + ε) - F (x - ε) := by rfl
/-- For `F ∈ DF`, `cdfSupp F` coincides with the topological support `(cdfMeasure F).support`. -/
theorem cdfSupp_eq_support_cdfMeasure {F : ℝ → ℝ} (hF : F ∈ DF) :
    cdfSupp F = (cdfMeasure F).support := by
  ext x; rw [mem_cdfSupp_iff, Measure.mem_support_iff_forall]
  have hsub {a b : ℝ} : 0 < F b - F a ↔ 0 < cdfMeasure F (Ioc a b) := by
    conv_lhs => rw [sub_pos, ← cdf_cdfMeasure hF]
    rw [← Measure.measure_Ioc_pos_iff_cdf_lt]
  refine ⟨fun hx U hU ↦ ?_, fun hx ε hε ↦ hsub.mpr ((hx _ (Ioo_mem_nhds (by linarith)
    (by linarith))).trans_le (measure_mono Ioo_subset_Ioc_self))⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine (hsub.mp (hx (δ / 2) (half_pos hδ))).trans_le (measure_mono fun y hy ↦ hball ?_)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
theorem isClosed_cdfSupp {F : ℝ → ℝ} (hF : F ∈ DF) : IsClosed (cdfSupp F) := by
  rw [cdfSupp_eq_support_cdfMeasure hF]; exact Measure.isClosed_support
theorem cdfSupp_nonempty {F : ℝ → ℝ} (hF : F ∈ DF) : (cdfSupp F).Nonempty := by
  rw [cdfSupp_eq_support_cdfMeasure hF]
  exact Measure.nonempty_support (IsProbabilityMeasure.ne_zero (cdfMeasure F))
theorem cdfMeasure_compl_cdfSupp {F : ℝ → ℝ} (hF : F ∈ DF) : cdfMeasure F (cdfSupp F)ᶜ = 0 := by
  rw [cdfSupp_eq_support_cdfMeasure hF]; exact Measure.measure_compl_support
theorem cdfSupp_subset_iff_cdfMeasure_compl_eq_zero {F : ℝ → ℝ} (hF : F ∈ DF) {S : Set ℝ}
    (hS : IsClosed S) : cdfSupp F ⊆ S ↔ cdfMeasure F Sᶜ = 0 := by
  rw [cdfSupp_eq_support_cdfMeasure hF]
  exact ⟨fun h ↦ measure_mono_null (compl_subset_compl.mpr h) Measure.measure_compl_support,
    fun h ↦ Measure.support_subset_of_isClosed hS (mem_ae_iff.mpr h)⟩
theorem cdfSupp_convexComb {F₁ F₂ : ℝ → ℝ} (hF₁ : F₁ ∈ DF) (hF₂ : F₂ ∈ DF)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    cdfSupp (fun x ↦ c * F₁ x + (1 - c) * F₂ x) = cdfSupp F₁ ∪ cdfSupp F₂ := by
  have hc : c ∈ Icc (0 : ℝ) 1 := ⟨hc0.le, hc1.le⟩
  rw [cdfSupp_eq_support_cdfMeasure (convexComb_mem_DF hF₁ hF₂ hc),
    cdfMeasure_convexComb hF₁ hF₂ hc, Measure.support_add,
    Measure.support_smul_measure _ _ (ENNReal.ofReal_pos.mpr hc0).ne',
    Measure.support_smul_measure _ _ (ENNReal.ofReal_pos.mpr (sub_pos.mpr hc1)).ne',
    ← cdfSupp_eq_support_cdfMeasure hF₁, ← cdfSupp_eq_support_cdfMeasure hF₂]
/-- Left extreme `inf (cdfSupp F)` valued in `EReal`. -/
noncomputable def lext (F : ℝ → ℝ) : EReal := sInf (Real.toEReal '' cdfSupp F)
theorem lext_def (F : ℝ → ℝ) : lext F = sInf (Real.toEReal '' cdfSupp F) := by rfl
/-- Right extreme `sup (cdfSupp F)` valued in `EReal`. -/
noncomputable def rext (F : ℝ → ℝ) : EReal := sSup (Real.toEReal '' cdfSupp F)
theorem rext_def (F : ℝ → ℝ) : rext F = sSup (Real.toEReal '' cdfSupp F) := by rfl
/-- Real-valued left extreme `sInf (cdfSupp F)` for bounded-below supports. -/
noncomputable def lextReal (F : ℝ → ℝ) : ℝ := sInf (cdfSupp F)
theorem lextReal_def (F : ℝ → ℝ) : lextReal F = sInf (cdfSupp F) := by rfl
/-- Real-valued right extreme `sSup (cdfSupp F)` for bounded-above supports. -/
noncomputable def rextReal (F : ℝ → ℝ) : ℝ := sSup (cdfSupp F)
theorem rextReal_def (F : ℝ → ℝ) : rextReal F = sSup (cdfSupp F) := by rfl
/-- Center `(sInf (cdfSupp F) + sSup (cdfSupp F)) / 2` of a bounded support. -/
noncomputable def cext (F : ℝ → ℝ) : ℝ := (sInf (cdfSupp F) + sSup (cdfSupp F)) / 2
theorem cext_def (F : ℝ → ℝ) : cext F = (sInf (cdfSupp F) + sSup (cdfSupp F)) / 2 := by rfl
theorem cext_eq_lextReal_add_rextReal_div_two (F : ℝ → ℝ) :
    cext F = (lextReal F + rextReal F) / 2 := by rfl
theorem lext_eq_coe_lextReal {F : ℝ → ℝ} (hF : F ∈ DF) (hb : BddBelow (cdfSupp F)) :
    lext F = (lextReal F : EReal) := by
  rw [lext_def, lextReal_def]; exact le_antisymm
    (sInf_le ⟨sInf (cdfSupp F), (isClosed_cdfSupp hF).csInf_mem (cdfSupp_nonempty hF) hb, rfl⟩)
    (le_sInf fun _ ⟨_, hx, hxe⟩ ↦ hxe ▸ EReal.coe_le_coe_iff.mpr (csInf_le hb hx))
theorem rext_eq_coe_rextReal {F : ℝ → ℝ} (hF : F ∈ DF) (ha : BddAbove (cdfSupp F)) :
    rext F = (rextReal F : EReal) := by
  rw [rext_def, rextReal_def]; exact le_antisymm
    (sSup_le fun _ ⟨_, hx, hxe⟩ ↦ hxe ▸ EReal.coe_le_coe_iff.mpr (le_csSup ha hx))
    (le_sSup ⟨sSup (cdfSupp F), (isClosed_cdfSupp hF).csSup_mem (cdfSupp_nonempty hF) ha, rfl⟩)
theorem sInf_mem_cdfSupp {F : ℝ → ℝ} (hF : F ∈ DF) (hb : Bornology.IsBounded (cdfSupp F)) :
    sInf (cdfSupp F) ∈ cdfSupp F :=
  (isClosed_cdfSupp hF).csInf_mem (cdfSupp_nonempty hF) hb.bddBelow
theorem sSup_mem_cdfSupp {F : ℝ → ℝ} (hF : F ∈ DF) (hb : Bornology.IsBounded (cdfSupp F)) :
    sSup (cdfSupp F) ∈ cdfSupp F :=
  (isClosed_cdfSupp hF).csSup_mem (cdfSupp_nonempty hF) hb.bddAbove
theorem sInf_cdfSupp_le_sSup_cdfSupp {F : ℝ → ℝ} (hF : F ∈ DF)
    (hb : Bornology.IsBounded (cdfSupp F)) : sInf (cdfSupp F) ≤ sSup (cdfSupp F) :=
  csInf_le_csSup (cdfSupp_nonempty hF) hb.bddBelow hb.bddAbove
/-- Symmetry predicate for a distribution function: `F ∈ DF` and `F(-x - 0) = 1 - F(x)`. -/
def IsSymmetricCdf (F : ℝ → ℝ) : Prop := F ∈ DF ∧ ∀ x : ℝ, Tendsto F (𝓝[<] (-x)) (𝓝 (1 - F x))
theorem isSymmetricCdf_def (F : ℝ → ℝ) :
    IsSymmetricCdf F ↔ F ∈ DF ∧ ∀ x : ℝ, Tendsto F (𝓝[<] (-x)) (𝓝 (1 - F x)) := by rfl
@[simp, grind =] theorem isSymmetricCdf_iff {F : ℝ → ℝ} :
    IsSymmetricCdf F ↔ F ∈ DF ∧ ∀ x : ℝ, Tendsto F (𝓝[<] (-x)) (𝓝 (1 - F x)) := by rfl
/-- Measure-invariance characterization of `IsSymmetricCdf` on `DF`. -/
theorem isSymmetricCdf_iff_measure_map_neg {F : ℝ → ℝ} (hF : F ∈ DF) :
    IsSymmetricCdf F ↔ (cdfMeasure F).map Neg.neg = cdfMeasure F := by
  have hI : IsCdf F := mem_DF_iff.mp hF; let μ := cdfMeasure F
  let : IsProbabilityMeasure (μ.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hneg (x : ℝ) : cdf (μ.map Neg.neg) x = 1 - Function.leftLim F (-x) := by
    rw [cdf_eq_real, map_measureReal_apply measurable_neg measurableSet_Iic,
      show Neg.neg ⁻¹' Iic x = Ici (-x) by ext z; simp, ← compl_Iio,
      measureReal_compl measurableSet_Iio, show μ.real univ = 1 by simp [measureReal_def],
      ← cdf_cdfMeasure hF, Measure.leftLim_cdf]
  rw [isSymmetricCdf_iff, and_iff_right hF, ← Measure.cdf_eq_iff (μ.map Neg.neg) μ]
  refine ⟨fun h ↦ StieltjesFunction.ext fun x ↦ ?_, fun h x ↦ ?_⟩
  · rw [hneg x, tendsto_nhds_unique (hI.monotone.tendsto_leftLim (-x)) (h x), sub_sub_cancel,
      show (cdf μ : ℝ → ℝ) x = F x from congrFun (cdf_cdfMeasure hF) x]
  · have hx := congrArg (fun f : StieltjesFunction ℝ ↦ f x) h
    rw [hneg x, show (cdf μ : ℝ → ℝ) x = F x from congrFun (cdf_cdfMeasure hF) x] at hx
    exact (show Function.leftLim F (-x) = 1 - F x by linarith) ▸ hI.monotone.tendsto_leftLim (-x)
theorem isSymmetricCdf_iff_cdfCharFun_im_eq_zero {F : ℝ → ℝ} (hF : F ∈ DF) :
    IsSymmetricCdf F ↔ ∀ t : ℝ, (cdfCharFun F t).im = 0 := by
  let μ := cdfMeasure F
  let : IsProbabilityMeasure (μ.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hcf (t : ℝ) : charFun (μ.map Neg.neg) t = (starRingEnd ℂ) (charFun μ t) := by
    rw [show (Neg.neg : ℝ → ℝ) = (-1 * ·) by ext x; ring, charFun_map_mul, neg_one_mul, charFun_neg]
  rw [isSymmetricCdf_iff_measure_map_neg hF]
  refine ⟨fun h t ↦ ?_, fun h ↦ Measure.ext_of_charFun <| funext fun t ↦ ?_⟩
  · have ht := congrArg (fun ν ↦ (charFun ν t).im) h; rw [hcf t, Complex.conj_im] at ht
    rw [cdfCharFun_apply]; linarith [show -(charFun μ t).im = (charFun μ t).im from ht]
  · rw [hcf t]; exact Complex.ext (Complex.conj_re _)
      (by rw [Complex.conj_im, show (charFun μ t).im = 0 from h t, neg_zero])
/-- Shift-symmetry predicate: `F ∈ DF` and `x ↦ F (x + c)` is symmetric for some `c : ℝ`. -/
def IsShiftSymmetricCdf (F : ℝ → ℝ) : Prop := F ∈ DF ∧ ∃ c : ℝ, IsSymmetricCdf (fun x ↦ F (x + c))
theorem isShiftSymmetricCdf_def (F : ℝ → ℝ) :
    IsShiftSymmetricCdf F ↔ F ∈ DF ∧ ∃ c : ℝ, IsSymmetricCdf (fun x ↦ F (x + c)) := by rfl
@[simp, grind =] theorem isShiftSymmetricCdf_iff {F : ℝ → ℝ} :
    IsShiftSymmetricCdf F ↔ F ∈ DF ∧ ∃ c : ℝ, IsSymmetricCdf (fun x ↦ F (x + c)) := by rfl
/-- If `F ∈ DF` has bounded support and `x ↦ F (x + c)` is symmetric, then `c = cext F`. -/
theorem eq_cext_of_isSymmetricCdf_shift {F : ℝ → ℝ} (hF : F ∈ DF)
    (hb : Bornology.IsBounded (cdfSupp F)) {c : ℝ}
    (hsym : IsSymmetricCdf (fun x ↦ F (x + c))) : c = cext F := by
  let G : ℝ → ℝ := fun x ↦ F (x + c); have hG : G ∈ DF := (isSymmetricCdf_iff.mp hsym).1
  have hmap := (isSymmetricCdf_iff_measure_map_neg hG).mp hsym
  have hsuppG (y : ℝ) : y ∈ cdfSupp G ↔ y + c ∈ cdfSupp F := by
    simp only [mem_cdfSupp_iff, G, add_right_comm, sub_add_eq_add_sub]
  have hnegG {y : ℝ} (hy : y ∈ cdfSupp G) : -y ∈ cdfSupp G := by
    rw [cdfSupp_eq_support_cdfMeasure hG, ← hmap,
      show (Neg.neg : ℝ → ℝ) = (Homeomorph.neg ℝ : ℝ → ℝ) from rfl, Measure.support_map_homeomorph]
    exact ⟨y, cdfSupp_eq_support_cdfMeasure hG ▸ hy, rfl⟩
  have hrefl {x : ℝ} (hx : x ∈ cdfSupp F) : 2 * c - x ∈ cdfSupp F :=
    (show -(x - c) + c = 2 * c - x by ring) ▸
      (hsuppG _).mp (hnegG ((hsuppG (x - c)).mpr (by simpa using hx)))
  rw [cext_def]
  linarith [le_csSup hb.bddAbove (hrefl (sInf_mem_cdfSupp hF hb)),
    csInf_le hb.bddBelow (hrefl (sSup_mem_cdfSupp hF hb))]

/-! ### Subclasses of distribution functions and rational-infinitely divisible laws -/

/-- Class of absolutely continuous cumulative distribution functions on `ℝ`. -/
def DFabs : Set (ℝ → ℝ) := {F ∈ DF | cdfMeasure F ≪ volume}
theorem DFabs_def : DFabs = {F ∈ DF | cdfMeasure F ≪ volume} := by rfl
@[simp, grind =] theorem mem_DFabs_iff {F : ℝ → ℝ} :
    F ∈ DFabs ↔ F ∈ DF ∧ cdfMeasure F ≪ volume := by rfl
theorem mem_DFabs_of_density {F p : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (hp_one : ∫ x, p x = 1) (hF : ∀ x, F x = ∫ u in Iic x, p u) :
    F ∈ DFabs ∧ cdfMeasure F = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
  let μ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
  let : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nn), hp_one, ENNReal.ofReal_one]⟩
  have hF_eq : F = (cdf μ : ℝ → ℝ) := funext fun x ↦ by
    rw [hF x, cdf_eq_real, measureReal_def, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn (ae_of_all _ hp_nn),
      ENNReal.toReal_ofReal (integral_nonneg hp_nn)]
  rw [hF_eq]; exact ⟨mem_DFabs_iff.mpr ⟨cdf_mem_DF μ,
    by rw [cdfMeasure_cdf]; exact withDensity_absolutelyContinuous _ _⟩, cdfMeasure_cdf μ⟩
/-- Density characterization of `DFabs`. -/
theorem mem_DFabs_iff_exists_density {F : ℝ → ℝ} :
    F ∈ DFabs ↔ ∃ p : ℝ → ℝ, Measurable p ∧ (∀ x, 0 ≤ p x) ∧ Integrable p volume ∧
      (∫ x, p x = 1) ∧ ∀ x, F x = ∫ u in Iic x, p u := by
  refine ⟨fun h ↦ ?_, fun ⟨p, _, hp_nn, hp_int, hp_one, hF⟩ ↦
    (mem_DFabs_of_density hp_nn hp_int hp_one hF).1⟩
  obtain ⟨hF, hac⟩ := mem_DFabs_iff.mp h; let μ := cdfMeasure F; let rn := μ.rnDeriv volume
  have hrn_meas : Measurable rn := Measure.measurable_rnDeriv μ volume
  have hrn_lt : ∀ᵐ x ∂volume, rn x < ⊤ := Measure.rnDeriv_lt_top μ volume
  have hwd : volume.withDensity rn = μ := Measure.withDensity_rnDeriv_eq μ volume hac
  have hlint : (∫⁻ x, rn x ∂volume) ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply rn MeasurableSet.univ, hwd, measure_univ]; simp
  refine ⟨fun x ↦ (rn x).toReal, hrn_meas.ennreal_toReal, fun _ ↦ ENNReal.toReal_nonneg,
    integrable_toReal_of_lintegral_ne_top hrn_meas.aemeasurable hlint, ?_, fun x ↦ ?_⟩
  · rw [integral_toReal hrn_meas.aemeasurable hrn_lt, ← setLIntegral_univ,
      ← withDensity_apply rn MeasurableSet.univ, hwd, measure_univ, ENNReal.toReal_one]
  · rw [apply_eq_cdfMeasure_real_Iic hF, show cdfMeasure F = μ from rfl, ← hwd, measureReal_def,
      withDensity_apply rn measurableSet_Iic,
      ← integral_toReal hrn_meas.aemeasurable.restrict (ae_restrict_of_ae hrn_lt)]
/-- Class of continuous cumulative distribution functions on `ℝ`. -/
def DFcont : Set (ℝ → ℝ) := {F ∈ DF | Continuous F}
theorem DFcont_def : DFcont = {F ∈ DF | Continuous F} := by rfl
@[simp, grind =] theorem mem_DFcont_iff {F : ℝ → ℝ} : F ∈ DFcont ↔ F ∈ DF ∧ Continuous F := by rfl
theorem mem_DFcont_iff_nullSingletonClass {F : ℝ → ℝ} (hF : F ∈ DF) :
    F ∈ DFcont ↔ NullSingletonClass (cdfMeasure F) := by
  rw [mem_DFcont_iff, and_iff_right hF]
  conv_lhs => rw [← cdf_cdfMeasure hF, continuous_iff_continuousAt]
  simp_rw [Measure.continuousAt_cdf_iff (cdfMeasure F)]; exact ⟨fun h ↦ ⟨h⟩, fun ⟨h⟩ ↦ h⟩
theorem DFabs_subset_DFcont : DFabs ⊆ DFcont := fun _ h ↦
  (mem_DFcont_iff_nullSingletonClass (mem_DFabs_iff.mp h).1).mpr
    ⟨fun x ↦ (mem_DFabs_iff.mp h).2 (measure_singleton x)⟩
/-- Class of discrete cumulative distribution functions on `ℝ`. -/
def DFdisc : Set (ℝ → ℝ) := {F ∈ DF | ∃ s : Set ℝ, s.Countable ∧ cdfMeasure F sᶜ = 0}
theorem DFdisc_def : DFdisc = {F ∈ DF | ∃ s : Set ℝ, s.Countable ∧ cdfMeasure F sᶜ = 0} := by rfl
@[simp, grind =] theorem mem_DFdisc_iff {F : ℝ → ℝ} :
    F ∈ DFdisc ↔ F ∈ DF ∧ ∃ s : Set ℝ, s.Countable ∧ cdfMeasure F sᶜ = 0 := by rfl
theorem diracCdf_mem_DFdisc (a : ℝ) : diracCdf a ∈ DFdisc :=
  mem_DFdisc_iff.mpr ⟨diracCdf_mem_DF a, {a}, countable_singleton a, by simp⟩
/-- Predicate that `L ⊆ ℝ` lies in a lattice `{a + b * k | k : ℤ}` with `b > 0`. -/
def IsLatticeSubset (L : Set ℝ) : Prop :=
  ∃ a b : ℝ, 0 < b ∧ L ⊆ {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}
theorem isLatticeSubset_def (L : Set ℝ) :
    IsLatticeSubset L ↔ ∃ a b : ℝ, 0 < b ∧ L ⊆ {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)} := by rfl
@[simp, grind =] theorem isLatticeSubset_iff {L : Set ℝ} :
    IsLatticeSubset L ↔ ∃ a b : ℝ, 0 < b ∧ L ⊆ {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)} := by rfl
theorem isClosed_lattice (a : ℝ) {b : ℝ} (hb : 0 < b) :
    IsClosed {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)} := by
  have hInt : IsClosed (range (Int.cast : ℤ → ℝ)) :=
    (Isometry.of_dist_eq (f := (Int.cast : ℤ → ℝ)) Int.dist_eq).isClosedEmbedding.isClosed_range
  have hpre : {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)} =
      (fun x : ℝ ↦ (x - a) / b) ⁻¹' range (Int.cast : ℤ → ℝ) := by
    ext x; simp only [mem_ofPred_eq, mem_preimage, mem_range]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk, add_sub_cancel_left, mul_div_cancel_left₀ _ hb.ne']⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by have hxk := (div_eq_iff hb.ne').mp hk.symm; linarith⟩⟩
  exact hpre ▸ hInt.preimage (by fun_prop)
/-- Class of discrete lattice cumulative distribution functions on `ℝ`. -/
def DFdiscLat : Set (ℝ → ℝ) :=
  {F ∈ DFdisc | ∃ a b : ℝ, 0 < b ∧ cdfSupp F ⊆ {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}}
theorem DFdiscLat_def : DFdiscLat =
    {F ∈ DFdisc | ∃ a b : ℝ, 0 < b ∧ cdfSupp F ⊆ {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}} := by rfl
@[simp, grind =] theorem mem_DFdiscLat_iff {F : ℝ → ℝ} : F ∈ DFdiscLat ↔
    F ∈ DFdisc ∧ ∃ a b : ℝ, 0 < b ∧ cdfSupp F ⊆ {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)} := by rfl
theorem cdfSupp_subset_lattice_iff {F : ℝ → ℝ} (hF : F ∈ DF) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    cdfSupp F ⊆ {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)} ↔
      cdfMeasure F {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}ᶜ = 0 :=
  cdfSupp_subset_iff_cdfMeasure_compl_eq_zero hF (isClosed_lattice a hb)
/-- Class of discrete non-lattice cumulative distribution functions on `ℝ`. -/
def DFdiscNL : Set (ℝ → ℝ) := DFdisc \ DFdiscLat
theorem DFdiscNL_def : DFdiscNL = DFdisc \ DFdiscLat := by rfl
@[simp, grind =] theorem mem_DFdiscNL_iff {F : ℝ → ℝ} :
    F ∈ DFdiscNL ↔ F ∈ DFdisc ∧ F ∉ DFdiscLat := by rfl
/-- Absolutely continuous distribution functions whose support lies in `S`. -/
def DFabsOn (S : Set ℝ) : Set (ℝ → ℝ) := {F ∈ DFabs | cdfSupp F ⊆ S}
theorem DFabsOn_def (S : Set ℝ) : DFabsOn S = {F ∈ DFabs | cdfSupp F ⊆ S} := by rfl
@[simp, grind =] theorem mem_DFabsOn_iff {S : Set ℝ} {F : ℝ → ℝ} :
    F ∈ DFabsOn S ↔ F ∈ DFabs ∧ cdfSupp F ⊆ S := by rfl
@[simp] theorem DFabsOn_univ : DFabsOn univ = DFabs := by ext F; simp
/-- Discrete distribution functions whose support lies in `S`. -/
def DFdiscOn (S : Set ℝ) : Set (ℝ → ℝ) := {F ∈ DFdisc | cdfSupp F ⊆ S}
theorem DFdiscOn_def (S : Set ℝ) : DFdiscOn S = {F ∈ DFdisc | cdfSupp F ⊆ S} := by rfl
@[simp, grind =] theorem mem_DFdiscOn_iff {S : Set ℝ} {F : ℝ → ℝ} :
    F ∈ DFdiscOn S ↔ F ∈ DFdisc ∧ cdfSupp F ⊆ S := by rfl
@[simp] theorem DFdiscOn_univ : DFdiscOn univ = DFdisc := by ext F; simp
theorem DFdiscOn_subset_DFdiscLat {L : Set ℝ} (hL : IsLatticeSubset L) :
    DFdiscOn L ⊆ DFdiscLat := fun _ hF ↦
  let ⟨a, b, hb, hsub⟩ := isLatticeSubset_iff.mp hL
  mem_DFdiscLat_iff.mpr
    ⟨(mem_DFdiscOn_iff.mp hF).1, a, b, hb, (mem_DFdiscOn_iff.mp hF).2.trans hsub⟩
/-- Mixture class `C₁ ⊕ C₂` of convex combinations `c F₁ + (1 - c) F₂` with `c ∈ [0, 1]`. -/
def mixClass (C₁ C₂ : Set (ℝ → ℝ)) : Set (ℝ → ℝ) :=
  {F | ∃ c ∈ Icc (0 : ℝ) 1, ∃ F₁ ∈ C₁, ∃ F₂ ∈ C₂, ∀ x : ℝ, F x = c * F₁ x + (1 - c) * F₂ x}
theorem mixClass_def (C₁ C₂ : Set (ℝ → ℝ)) :
    mixClass C₁ C₂ =
      {F | ∃ c ∈ Icc (0 : ℝ) 1, ∃ F₁ ∈ C₁, ∃ F₂ ∈ C₂, ∀ x : ℝ, F x = c * F₁ x + (1 - c) * F₂ x} :=
  by rfl
@[simp, grind =] theorem mem_mixClass_iff {C₁ C₂ : Set (ℝ → ℝ)} {F : ℝ → ℝ} : F ∈ mixClass C₁ C₂ ↔
    ∃ c ∈ Icc (0 : ℝ) 1, ∃ F₁ ∈ C₁, ∃ F₂ ∈ C₂, ∀ x : ℝ, F x = c * F₁ x + (1 - c) * F₂ x := by rfl
theorem mixClass_mono {A₁ A₂ B₁ B₂ : Set (ℝ → ℝ)} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    mixClass A₁ B₁ ⊆ mixClass A₂ B₂ := fun _ hF ↦
  let ⟨c, hc, F₁, hF₁, F₂, hF₂, hFeq⟩ := mem_mixClass_iff.mp hF
  mem_mixClass_iff.mpr ⟨c, hc, F₁, hA hF₁, F₂, hB hF₂, hFeq⟩
/-- Class of infinitely divisible cumulative distribution functions on `ℝ`. -/
def ID : Set (ℝ → ℝ) := {F ∈ DF | IsInfinitelyDivisible (cdfMeasure F)}
theorem ID_def : ID = {F ∈ DF | IsInfinitelyDivisible (cdfMeasure F)} := by rfl
@[simp, grind =] theorem mem_ID_iff {F : ℝ → ℝ} :
    F ∈ ID ↔ F ∈ DF ∧ IsInfinitelyDivisible (cdfMeasure F) := by rfl
theorem mem_ID_iff_forall_pos {F : ℝ → ℝ} : F ∈ ID ↔ F ∈ DF ∧
    ∀ n : ℕ, 0 < n → ∃ G ∈ DF, (cdfMeasure G).convolutionPower n = cdfMeasure F := by
  rw [mem_ID_iff, isInfinitelyDivisible_iff]
  refine ⟨fun ⟨hF, _, hroot⟩ ↦ ⟨hF, fun n hn ↦ ?_⟩, fun ⟨hF, hroot⟩ ↦ ⟨hF, inferInstance, ?_⟩⟩
  · obtain ⟨ν, _, hpow⟩ := hroot n hn; exact ⟨cdf ν, cdf_mem_DF ν, by rwa [cdfMeasure_cdf]⟩
  · intro n hn; obtain ⟨G, _, hpow⟩ := hroot n hn; exact ⟨cdfMeasure G, inferInstance, hpow⟩
/-- Class of rational-infinitely divisible cumulative distribution functions on `ℝ`. -/
def RID : Set (ℝ → ℝ) := {F ∈ DF | IsConvQuasiInfinitelyDivisible (cdfMeasure F)}
theorem RID_def : RID = {F ∈ DF | IsConvQuasiInfinitelyDivisible (cdfMeasure F)} := by rfl
@[simp, grind =] theorem mem_RID_iff {F : ℝ → ℝ} :
    F ∈ RID ↔ F ∈ DF ∧ IsConvQuasiInfinitelyDivisible (cdfMeasure F) := by rfl
/-- Functional convolution-quotient characterization `F₁ = F * F₂` with `F₁, F₂ ∈ ID`. -/
theorem mem_RID_iff_exists_ID_cdfConv {F : ℝ → ℝ} :
    F ∈ RID ↔ F ∈ DF ∧ ∃ F₁ ∈ ID, ∃ F₂ ∈ ID, F₁ = cdfConv F F₂ := by
  rw [mem_RID_iff, isConvQuasiInfinitelyDivisible_iff]
  refine ⟨fun ⟨hF, _, μ₁, μ₂, hμ₁, hμ₂, heq⟩ ↦ ⟨hF, ?_⟩,
    fun ⟨hF, F₁, h₁, F₂, h₂, heq⟩ ↦ ⟨hF, inferInstance, ?_⟩⟩
  · let := hμ₁.isProbabilityMeasure; let := hμ₂.isProbabilityMeasure
    refine ⟨cdf μ₁, mem_ID_iff.mpr ⟨cdf_mem_DF μ₁, by rwa [cdfMeasure_cdf]⟩,
      cdf μ₂, mem_ID_iff.mpr ⟨cdf_mem_DF μ₂, by rwa [cdfMeasure_cdf]⟩, ?_⟩
    rw [← cdfMeasure_eq_iff (cdf_mem_DF μ₁) (cdfConv_mem_DF _ _), cdfMeasure_cdf,
      cdfMeasure_cdfConv, cdfMeasure_cdf, heq]
  · exact ⟨cdfMeasure F₁, cdfMeasure F₂, (mem_ID_iff.mp h₁).2, (mem_ID_iff.mp h₂).2,
      by rw [← cdfMeasure_cdfConv, ← heq]⟩
theorem ID_subset_RID : ID ⊆ RID := fun _ h ↦
  mem_RID_iff.mpr ⟨(mem_ID_iff.mp h).1, (mem_ID_iff.mp h).2.isConvQuasiInfinitelyDivisible⟩
theorem diracCdf_mem_RID (a : ℝ) : diracCdf a ∈ RID := mem_RID_iff.mpr ⟨diracCdf_mem_DF a,
  by rw [cdfMeasure_diracCdf]; exact isQuasiInfinitelyDivisible_dirac a⟩
theorem cdfConv_mem_RID {F₁ F₂ : ℝ → ℝ} (h₁ : F₁ ∈ RID) (h₂ : F₂ ∈ RID) : cdfConv F₁ F₂ ∈ RID :=
  mem_RID_iff.mpr ⟨cdfConv_mem_DF F₁ F₂,
    by rw [cdfMeasure_cdfConv]; exact (mem_RID_iff.mp h₁).2.conv (mem_RID_iff.mp h₂).2⟩
theorem cdfCharFun_ne_zero_of_mem_RID {F : ℝ → ℝ} (hF : F ∈ RID) (t : ℝ) :
    cdfCharFun F t ≠ 0 := (mem_RID_iff.mp hF).2.charFun_real_ne_zero t
/-- Absolutely continuous rational-infinitely divisible distribution functions. -/
def RIDabs : Set (ℝ → ℝ) := RID ∩ DFabs
theorem RIDabs_def : RIDabs = RID ∩ DFabs := by rfl
@[simp, grind =] theorem mem_RIDabs_iff {F : ℝ → ℝ} : F ∈ RIDabs ↔ F ∈ RID ∧ F ∈ DFabs := by rfl
/-- Absolutely continuous rational-infinitely divisible distribution functions supported in `S`. -/
def RIDabsOn (S : Set ℝ) : Set (ℝ → ℝ) := RID ∩ DFabsOn S
theorem RIDabsOn_def (S : Set ℝ) : RIDabsOn S = RID ∩ DFabsOn S := by rfl
@[simp, grind =] theorem mem_RIDabsOn_iff {S : Set ℝ} {F : ℝ → ℝ} :
    F ∈ RIDabsOn S ↔ F ∈ RID ∧ F ∈ DFabsOn S := by rfl
theorem RIDabsOn_eq (S : Set ℝ) : RIDabsOn S = {F ∈ RIDabs | cdfSupp F ⊆ S} := by
  ext F; simp [and_assoc]
@[simp] theorem RIDabsOn_univ : RIDabsOn univ = RIDabs := by ext F; simp
/-- Continuous singular rational-infinitely divisible distribution functions. -/
def RIDsing : Set (ℝ → ℝ) := {F ∈ RID ∩ DFcont | cdfMeasure F ⟂ₘ volume}
theorem RIDsing_def : RIDsing = {F ∈ RID ∩ DFcont | cdfMeasure F ⟂ₘ volume} := by rfl
@[simp, grind =] theorem mem_RIDsing_iff {F : ℝ → ℝ} :
    F ∈ RIDsing ↔ (F ∈ RID ∧ F ∈ DFcont) ∧ cdfMeasure F ⟂ₘ volume := by rfl
/-- Discrete rational-infinitely divisible distribution functions. -/
def RIDdisc : Set (ℝ → ℝ) := RID ∩ DFdisc
theorem RIDdisc_def : RIDdisc = RID ∩ DFdisc := by rfl
@[simp, grind =] theorem mem_RIDdisc_iff {F : ℝ → ℝ} : F ∈ RIDdisc ↔ F ∈ RID ∧ F ∈ DFdisc := by rfl
/-- Discrete rational-infinitely divisible distribution functions supported in `S`. -/
def RIDdiscOn (S : Set ℝ) : Set (ℝ → ℝ) := RID ∩ DFdiscOn S
theorem RIDdiscOn_def (S : Set ℝ) : RIDdiscOn S = RID ∩ DFdiscOn S := by rfl
@[simp, grind =] theorem mem_RIDdiscOn_iff {S : Set ℝ} {F : ℝ → ℝ} :
    F ∈ RIDdiscOn S ↔ F ∈ RID ∧ F ∈ DFdiscOn S := by rfl
theorem RIDdiscOn_eq (S : Set ℝ) : RIDdiscOn S = {F ∈ RIDdisc | cdfSupp F ⊆ S} := by
  ext F; simp [and_assoc]
@[simp] theorem RIDdiscOn_univ : RIDdiscOn univ = RIDdisc := by ext F; simp
/-- Discrete lattice rational-infinitely divisible distribution functions. -/
def RIDdiscLat : Set (ℝ → ℝ) := RIDdisc ∩ DFdiscLat
theorem RIDdiscLat_def : RIDdiscLat = RIDdisc ∩ DFdiscLat := by rfl
@[simp, grind =] theorem mem_RIDdiscLat_iff {F : ℝ → ℝ} :
    F ∈ RIDdiscLat ↔ F ∈ RIDdisc ∧ F ∈ DFdiscLat := by rfl
theorem RIDdiscOn_subset_RIDdiscLat {L : Set ℝ} (hL : IsLatticeSubset L) :
    RIDdiscOn L ⊆ RIDdiscLat := fun _ hF ↦ let ⟨hR, hD⟩ := mem_RIDdiscOn_iff.mp hF
  mem_RIDdiscLat_iff.mpr ⟨mem_RIDdisc_iff.mpr ⟨hR, (mem_DFdiscOn_iff.mp hD).1⟩,
    DFdiscOn_subset_DFdiscLat hL hD⟩
/-- Discrete non-lattice rational-infinitely divisible distribution functions. -/
def RIDdiscNL : Set (ℝ → ℝ) := RIDdisc ∩ DFdiscNL
theorem RIDdiscNL_def : RIDdiscNL = RIDdisc ∩ DFdiscNL := by rfl
@[simp, grind =] theorem mem_RIDdiscNL_iff {F : ℝ → ℝ} :
    F ∈ RIDdiscNL ↔ F ∈ RIDdisc ∧ F ∈ DFdiscNL := by rfl
/-- Rational-infinitely divisible mixtures of discrete and absolutely continuous distributions. -/
def RIDmixDiscAbs : Set (ℝ → ℝ) := RID ∩ mixClass DFdisc DFabs
theorem RIDmixDiscAbs_def : RIDmixDiscAbs = RID ∩ mixClass DFdisc DFabs := by rfl
@[simp, grind =] theorem mem_RIDmixDiscAbs_iff {F : ℝ → ℝ} :
    F ∈ RIDmixDiscAbs ↔ F ∈ RID ∧ F ∈ mixClass DFdisc DFabs := by rfl
/-- Rational-infinitely divisible mixtures of discrete lattice and absolutely continuous laws. -/
def RIDmixLatAbs : Set (ℝ → ℝ) := RID ∩ mixClass DFdiscLat DFabs
theorem RIDmixLatAbs_def : RIDmixLatAbs = RID ∩ mixClass DFdiscLat DFabs := by rfl
@[simp, grind =] theorem mem_RIDmixLatAbs_iff {F : ℝ → ℝ} :
    F ∈ RIDmixLatAbs ↔ F ∈ RID ∧ F ∈ mixClass DFdiscLat DFabs := by rfl
/-- Support-restricted rational-infinitely divisible mixtures `RID ∩ (DFdiscOn L ⊕ DFabsOn S)`. -/
def RIDmixDiscAbsOn (L S : Set ℝ) : Set (ℝ → ℝ) := RID ∩ mixClass (DFdiscOn L) (DFabsOn S)
theorem RIDmixDiscAbsOn_def (L S : Set ℝ) :
    RIDmixDiscAbsOn L S = RID ∩ mixClass (DFdiscOn L) (DFabsOn S) := by rfl
@[simp, grind =] theorem mem_RIDmixDiscAbsOn_iff {L S : Set ℝ} {F : ℝ → ℝ} :
    F ∈ RIDmixDiscAbsOn L S ↔ F ∈ RID ∧ F ∈ mixClass (DFdiscOn L) (DFabsOn S) := by rfl
theorem RIDmixDiscAbsOn_subset_RIDmixLatAbs {L S : Set ℝ} (hL : IsLatticeSubset L) :
    RIDmixDiscAbsOn L S ⊆ RIDmixLatAbs := fun _ hF ↦ let ⟨hR, hM⟩ := mem_RIDmixDiscAbsOn_iff.mp hF
  mem_RIDmixLatAbs_iff.mpr ⟨hR,
    mixClass_mono (DFdiscOn_subset_DFdiscLat hL) (fun _ h ↦ (mem_DFabsOn_iff.mp h).1) hM⟩
/-- Closed right $\tau$-neighborhood `closure (S + Ioo 0 τ)` of `S ⊆ ℝ`. -/
def posTauNbh (S : Set ℝ) (τ : ℝ) : Set ℝ := closure (S + Ioo 0 τ)
theorem posTauNbh_def (S : Set ℝ) (τ : ℝ) : posTauNbh S τ = closure (S + Ioo 0 τ) := by rfl
@[simp, grind =] theorem mem_posTauNbh_iff {S : Set ℝ} {τ x : ℝ} :
    x ∈ posTauNbh S τ ↔ x ∈ closure (S + Ioo 0 τ) := by rfl
/-- Closed left $\tau$-neighborhood `closure (S + Ioo (-τ) 0)` of `S ⊆ ℝ`. -/
def negTauNbh (S : Set ℝ) (τ : ℝ) : Set ℝ := closure (S + Ioo (-τ) 0)
theorem negTauNbh_def (S : Set ℝ) (τ : ℝ) : negTauNbh S τ = closure (S + Ioo (-τ) 0) := by rfl
@[simp, grind =] theorem mem_negTauNbh_iff {S : Set ℝ} {τ x : ℝ} :
    x ∈ negTauNbh S τ ↔ x ∈ closure (S + Ioo (-τ) 0) := by rfl

/-! ### Total variation on `ℝ` and denseness in variation -/

/-- Real-valued total variation `(eVariationOn H univ).toReal` of `H : ℝ → ℝ` on `ℝ`. -/
noncomputable def totalVar (H : ℝ → ℝ) : ℝ := (eVariationOn H univ).toReal
theorem totalVar_def (H : ℝ → ℝ) : totalVar H = (eVariationOn H univ).toReal := by rfl
@[simp] theorem totalVar_nonneg (H : ℝ → ℝ) : 0 ≤ totalVar H := by rw [totalVar_def]; positivity
@[simp] theorem totalVar_neg (H : ℝ → ℝ) : totalVar (-H) = totalVar H := by
  rw [totalVar_def, eVariationOn.neg, ← totalVar_def]
theorem totalVar_sub_comm (H₁ H₂ : ℝ → ℝ) : totalVar (H₁ - H₂) = totalVar (H₂ - H₁) := by
  rw [← totalVar_neg, neg_sub]
theorem totalVar_add_le {H₁ H₂ : ℝ → ℝ} (h₁ : BoundedVariationOn H₁ univ)
    (h₂ : BoundedVariationOn H₂ univ) : totalVar (H₁ + H₂) ≤ totalVar H₁ + totalVar H₂ := by
  rw [totalVar_def, totalVar_def, totalVar_def, ← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩) eVariationOn.add_le
theorem totalVar_sub_le {H₁ H₂ : ℝ → ℝ} (h₁ : BoundedVariationOn H₁ univ)
    (h₂ : BoundedVariationOn H₂ univ) : totalVar (H₁ - H₂) ≤ totalVar H₁ + totalVar H₂ := by
  rw [sub_eq_add_neg, ← totalVar_neg H₂]
  exact totalVar_add_le h₁ (by rwa [BoundedVariationOn, eVariationOn.neg])
theorem totalVar_triangle {H₁ H₂ H₃ : ℝ → ℝ} (h₁₂ : BoundedVariationOn (H₁ - H₂) univ)
    (h₂₃ : BoundedVariationOn (H₂ - H₃) univ) :
    totalVar (H₁ - H₃) ≤ totalVar (H₁ - H₂) + totalVar (H₂ - H₃) := by
  rw [show H₁ - H₃ = (H₁ - H₂) + (H₂ - H₃) by ext x; simp]; exact totalVar_add_le h₁₂ h₂₃
private lemma eVariationOn_const_mul (c : ℝ) (H : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x ↦ c * H x) s = ‖c‖ₑ * eVariationOn H s := by
  have hle (a : ℝ) (G : ℝ → ℝ) : eVariationOn (fun x ↦ a * G x) s ≤ ‖a‖ₑ * eVariationOn G s := by
    rw [eVariationOn.eVariationOn_eq_strictMonoOn]; refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    have hterm : ∀ i ∈ Finset.range n,
        edist (a * G (u (i + 1))) (a * G (u i)) = ‖a‖ₑ * edist (G (u (i + 1))) (G (u i)) :=
      fun _ _ ↦ by rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ← mul_sub, eNorm_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    gcongr; exact eVariationOn.sum_le_of_monotoneOn_Iic hu.monotoneOn hus
  by_cases hc : c = 0
  · subst hc; rw [(eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ by simp, eNorm_zero, zero_mul]
  · refine le_antisymm (hle c H) ?_; have hinv := hle c⁻¹ (fun x ↦ c * H x)
    rw [show (fun x ↦ c⁻¹ * (c * H x)) = H by ext x; exact inv_mul_cancel_left₀ hc (H x),
      eNorm_inv (by positivity)] at hinv
    exact (mul_le_mul_right hinv ‖c‖ₑ).trans_eq (by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp [hc]) eNorm_ne_top, one_mul])
@[simp] theorem totalVar_smul (c : ℝ) (H : ℝ → ℝ) : totalVar (c • H) = |c| * totalVar H := by
  rw [totalVar_def, Pi.smul_def, show (fun x ↦ c • H x) = fun x ↦ c * H x from rfl,
    eVariationOn_const_mul, ENNReal.toReal_mul, ← totalVar_def, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg c)]
theorem boundedVariationOn_smul (c : ℝ) {H : ℝ → ℝ} (hH : BoundedVariationOn H univ) :
    BoundedVariationOn (c • H) univ := by
  rw [BoundedVariationOn, Pi.smul_def, show (fun x ↦ c • H x) = fun x ↦ c * H x from rfl,
    eVariationOn_const_mul]; exact ENNReal.mul_ne_top eNorm_ne_top hH
theorem boundedVariationOn_of_mem_DF {F : ℝ → ℝ} (hF : F ∈ DF) : BoundedVariationOn F univ := by
  have hI : IsCdf F := mem_DF_iff.mp hF
  exact (hI.monotone.monotoneOn univ).boundedVariationOn (C := 1) fun x _ ↦ by
    rw [abs_of_nonneg (hI.nonneg x)]; exact hI.le_one x
/-- Denseness in total variation of class `A` inside class `B`. -/
def DenseInVariation (A B : Set (ℝ → ℝ)) : Prop :=
  ∀ F ∈ B, ∀ ε : ℝ, 0 < ε → ∃ G ∈ A, totalVar (G - F) < ε
theorem denseInVariation_def (A B : Set (ℝ → ℝ)) :
    DenseInVariation A B ↔ ∀ F ∈ B, ∀ ε : ℝ, 0 < ε → ∃ G ∈ A, totalVar (G - F) < ε := by rfl
@[simp, grind =] theorem denseInVariation_iff {A B : Set (ℝ → ℝ)} :
    DenseInVariation A B ↔ ∀ F ∈ B, ∀ ε : ℝ, 0 < ε → ∃ G ∈ A, totalVar (G - F) < ε := by rfl
theorem denseInVariation_iff_seq {A B : Set (ℝ → ℝ)} :
    DenseInVariation A B ↔ ∀ F ∈ B, ∃ G : ℕ → ℝ → ℝ,
      (∀ n, G n ∈ A) ∧ Tendsto (fun n ↦ totalVar (G n - F)) atTop (𝓝 0) := by
  rw [denseInVariation_def]; refine ⟨fun h F hF ↦ ?_, fun h F hF ε hε ↦ ?_⟩
  · choose G hGA hGlt using fun n : ℕ ↦ h F hF (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨G, hGA, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ totalVar_nonneg _) fun n ↦ (hGlt n).le⟩
  · obtain ⟨G, hGA, htend⟩ := h F hF
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds hε))
    exact ⟨G N, hGA N, hN N le_rfl⟩
theorem DenseInVariation.mono_left {A₁ A₂ B : Set (ℝ → ℝ)} (h : DenseInVariation A₁ B)
    (hA : A₁ ⊆ A₂) : DenseInVariation A₂ B := by
  rw [denseInVariation_def] at h ⊢; exact fun F hF ε hε ↦
    let ⟨G, hG, hlt⟩ := h F hF ε hε; ⟨G, hA hG, hlt⟩
theorem DenseInVariation.mono_right {A B₁ B₂ : Set (ℝ → ℝ)} (h : DenseInVariation A B₂)
    (hB : B₁ ⊆ B₂) : DenseInVariation A B₁ := by
  rw [denseInVariation_def] at h ⊢; exact fun F hF ε hε ↦ h F (hB hF) ε hε
theorem cdfConv_eq_integral {F G : ℝ → ℝ} (hF : F ∈ DF) (_hG : G ∈ DF) (x : ℝ) :
    cdfConv F G x = ∫ y, F (x - y) ∂(cdfMeasure G) := by
  rw [cdfConv_apply, Measure.conv_comm, Measure.cdf_conv]
  exact integral_congr_ae (ae_of_all _ fun y ↦ congrFun (cdf_cdfMeasure hF) (x - y))
/-- Convolution contraction `totalVar (cdfConv F₁ G - cdfConv F₂ G) ≤ totalVar (F₁ - F₂)`. -/
theorem totalVar_conv_sub_le {F₁ F₂ G : ℝ → ℝ} (hF₁ : F₁ ∈ DF) (hF₂ : F₂ ∈ DF) (hG : G ∈ DF) :
    totalVar (cdfConv F₁ G - cdfConv F₂ G) ≤ totalVar (F₁ - F₂) := by
  let ν := cdfMeasure G; let H := F₁ - F₂; let K := cdfConv F₁ G - cdfConv F₂ G
  have hH_bv := (boundedVariationOn_of_mem_DF hF₁).sub (boundedVariationOn_of_mem_DF hF₂)
  have hH_meas : Measurable H :=
    (mem_DF_iff.mp hF₁).monotone.measurable.sub (mem_DF_iff.mp hF₂).monotone.measurable
  have hint_F {F : ℝ → ℝ} (hI : IsCdf F) (x : ℝ) : Integrable (fun y ↦ F (x - y)) ν :=
    Integrable.of_bound (hI.monotone.measurable.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hI.nonneg _)]; exact hI.le_one _)
  have hH_int (x : ℝ) : Integrable (fun y ↦ H (x - y)) ν :=
    (hint_F (mem_DF_iff.mp hF₁) x).sub (hint_F (mem_DF_iff.mp hF₂) x)
  have hK_eq (x : ℝ) : K x = ∫ y, H (x - y) ∂ν := by
    simp only [K, H, Pi.sub_apply, cdfConv_eq_integral hF₁ hG x, cdfConv_eq_integral hF₂ hG x]
    exact (integral_sub (hint_F (mem_DF_iff.mp hF₁) x) (hint_F (mem_DF_iff.mp hF₂) x)).symm
  rw [totalVar_def, totalVar_def]; refine ENNReal.toReal_mono hH_bv ?_
  rw [eVariationOn.eVariationOn_eq_strictMonoOn K univ]
  refine iSup_le fun ⟨n, u, hu_strict, _⟩ ↦ ?_
  have hstep : ∀ i ∈ Finset.range n,
      edist (K (u (i + 1))) (K (u i)) ≤ ∫⁻ y, edist (H (u (i + 1) - y)) (H (u i - y)) ∂ν := by
    intro i _; rw [edist_dist, Real.dist_eq, hK_eq (u (i + 1)), hK_eq (u i),
      ← integral_sub (hH_int (u (i + 1))) (hH_int (u i))]
    have habs : Integrable (fun a ↦ |H (u (i + 1) - a) - H (u i - a)|) ν :=
      ((hH_int (u (i + 1))).sub (hH_int (u i))).norm
    refine (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs).trans_eq ?_
    rw [ofReal_integral_eq_lintegral_ofReal habs (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact lintegral_congr fun _ ↦ by rw [edist_dist, Real.dist_eq]
  have hm : ∀ i ∈ Finset.range n, Measurable (fun y ↦ edist (H (u (i + 1) - y)) (H (u i - y))) :=
    fun _ _ ↦ (hH_meas.comp (by fun_prop)).edist (hH_meas.comp (by fun_prop))
  refine (Finset.sum_le_sum hstep).trans ((lintegral_finsetSum _ hm).symm.trans_le ?_)
  refine (lintegral_mono fun y ↦ eVariationOn.sum_le_of_monotoneOn_Iic (f := H) (s := univ)
    (u := fun k ↦ u k - y) (fun _ ha _ hb hab ↦ sub_le_sub_right (hu_strict.monotoneOn ha hb hab) y)
    (fun _ _ ↦ trivial)).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-! ### Master Stieltjes signed-measure variation identity and concrete formulas -/

private noncomputable def finiteMeasureStieltjes (μ : Measure ℝ) :
    StieltjesFunction ℝ :=
  @dite (StieltjesFunction ℝ) (μ = 0) (Classical.propDecidable _)
    (fun _ ↦ 0) (fun _ ↦ Real.toNNReal (μ.real univ) • cdf ((μ univ)⁻¹ • μ))
private lemma finiteMeasureStieltjes_spec (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∀ x, finiteMeasureStieltjes μ x = μ.real (Iic x)) ∧
      (finiteMeasureStieltjes μ).measure = μ := by
  classical
  by_cases h0 : μ = 0
  · subst h0; simp [finiteMeasureStieltjes, StieltjesFunction.measure_zero]
  · have huniv : μ univ ≠ 0 := fun h ↦ h0 (Measure.measure_univ_eq_zero.mp h)
    let : IsProbabilityMeasure ((μ univ)⁻¹ • μ) :=
      ⟨by simp [ENNReal.inv_mul_cancel huniv (measure_ne_top μ univ)]⟩
    have hdef : finiteMeasureStieltjes μ = Real.toNNReal (μ.real univ) • cdf ((μ univ)⁻¹ • μ) := by
      simp [finiteMeasureStieltjes, h0]
    refine ⟨fun x ↦ ?_, ?_⟩
    · rw [hdef]; change (Real.toNNReal (μ.real univ) : ℝ) * cdf ((μ univ)⁻¹ • μ) x = μ.real (Iic x)
      rw [Real.coe_toNNReal _ measureReal_nonneg, cdf_eq_real]
      simp only [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← mul_assoc]
      rw [mul_inv_cancel₀ (ENNReal.toReal_pos huniv (measure_ne_top μ univ)).ne', one_mul]
    · rw [hdef, StieltjesFunction.measure_smul, measure_cdf]; ext s _
      simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
      have hcoe : ((Real.toNNReal (μ.real univ) : ℝ≥0) : ℝ≥0∞) = μ univ := by
        change ENNReal.ofReal (μ.real univ) = μ univ
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ univ)]
      rw [hcoe, ← mul_assoc, ENNReal.mul_inv_cancel huniv (measure_ne_top μ univ), one_mul]
private lemma eVariationOn_univ_eq_variation_vectorMeasure {f : ℝ → ℝ}
    (hf : BoundedVariationOn f univ) (hrc : ∀ x : ℝ, ContinuousWithinAt f (Ici x) x) :
    eVariationOn f univ = hf.vectorMeasure.variation univ := by
  refine le_antisymm ?_ hf.variation_vectorMeasure_univ_le
  rw [eVariationOn.eVariationOn_eq_strictMonoOn f univ]
  refine iSup_le fun ⟨n, u, hu_strict, _⟩ ↦ ?_; have hu := hu_strict.monotoneOn
  have hstep : ∀ i ∈ Finset.range n,
      edist (f (u (i + 1))) (f (u i)) ≤ hf.vectorMeasure.variation (Ioc (u i) (u (i + 1))) := by
    intro i hi; have hlt := Finset.mem_range.mp hi
    rw [eDist_eq_eNorm_sub, ← show hf.vectorMeasure (Ioc (u i) (u (i + 1))) =
      f (u (i + 1)) - f (u i) by rw [hf.vectorMeasure_Ioc (hu hlt.le (Nat.succ_le_of_lt hlt)
      (Nat.le_succ i)), (hrc _).rightLim_eq, (hrc _).rightLim_eq]]
    exact VectorMeasure.eNorm_measure_le_variation hf.vectorMeasure _
  have hdisj : ∀ k ≤ n, ∑ i ∈ Finset.range k, hf.vectorMeasure.variation (Ioc (u i) (u (i + 1))) =
      hf.vectorMeasure.variation (Ioc (u 0) (u k)) := fun k hk ↦ by induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk),
        ← measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        Ioc_union_Ioc_eq_Ioc (hu (Nat.zero_le n) (Nat.le_of_succ_le hk) (Nat.zero_le k))
          (hu (Nat.le_of_succ_le hk) hk (Nat.le_succ k))]
  exact (Finset.sum_le_sum hstep).trans ((hdisj n le_rfl).trans_le (measure_mono (subset_univ _)))
/-- Master identity: extended variation of `x ↦ μ.real (Iic x) - ν.real (Iic x)` on `ℝ`. -/
theorem eVariationOn_measureReal_Iic_sub (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    eVariationOn (fun x ↦ μ.real (Iic x) - ν.real (Iic x)) univ =
      (μ.toSignedMeasure - ν.toSignedMeasure).variation univ := by
  let f₁ := finiteMeasureStieltjes μ; let f₂ := finiteMeasureStieltjes ν
  have hbv (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      BoundedVariationOn (finiteMeasureStieltjes ρ) univ :=
    ((finiteMeasureStieltjes ρ).mono.monotoneOn univ).boundedVariationOn (C := ρ.real univ)
      fun x _ ↦ by rw [(finiteMeasureStieltjes_spec ρ).1, abs_of_nonneg measureReal_nonneg]; exact
        measureReal_mono (subset_univ _)
  have hf₁ := hbv μ; have hf₂ := hbv ν
  let : IsFiniteMeasure f₁.measure := by rwa [(finiteMeasureStieltjes_spec μ).2]
  let : IsFiniteMeasure f₂.measure := by rwa [(finiteMeasureStieltjes_spec ν).2]
  have hvm : (hf₁.sub hf₂).vectorMeasure = μ.toSignedMeasure - ν.toSignedMeasure := by
    rw [← Measure.toSignedMeasure_congr (finiteMeasureStieltjes_spec μ).2,
      ← Measure.toSignedMeasure_congr (finiteMeasureStieltjes_spec ν).2,
      ← StieltjesFunction.vectorMeasure_eq_toSignedMeasure f₁ hf₁,
      ← StieltjesFunction.vectorMeasure_eq_toSignedMeasure f₂ hf₂]
    refine VectorMeasure.ext_of_Icc _ _ fun a b hab ↦ ?_
    have hleft := tendsto_nhds_unique ((hf₁.sub hf₂).tendsto_leftLim a)
      ((hf₁.tendsto_leftLim a).sub (hf₂.tendsto_leftLim a))
    rw [(hf₁.sub hf₂).vectorMeasure_Icc hab, sub_apply, hf₁.vectorMeasure_Icc hab,
      hf₂.vectorMeasure_Icc hab, f₁.rightLim_eq, f₂.rightLim_eq,
      ((f₁.right_continuous b).sub (f₂.right_continuous b)).rightLim_eq, hleft]
    dsimp only [f₁, f₂, Pi.sub_apply]; ring
  have hfun : (fun x ↦ μ.real (Iic x) - ν.real (Iic x)) = (f₁ : ℝ → ℝ) - (f₂ : ℝ → ℝ) := by
    ext x; simp [f₁, f₂, (finiteMeasureStieltjes_spec _).1]
  rw [hfun, eVariationOn_univ_eq_variation_vectorMeasure (hf₁.sub hf₂)
    (fun x ↦ (f₁.right_continuous x).sub (f₂.right_continuous x)), hvm]
theorem totalVar_measureReal_Iic_sub (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    totalVar (fun x ↦ μ.real (Iic x) - ν.real (Iic x)) =
      ((μ.toSignedMeasure - ν.toSignedMeasure).variation univ).toReal := by
  rw [totalVar_def, eVariationOn_measureReal_Iic_sub]
@[simp, grind =] theorem totalVar_of_mem_DF {F : ℝ → ℝ} (hF : F ∈ DF) : totalVar F = 1 := by
  have hfun : F = fun x ↦ (cdfMeasure F).real (Iic x) - (0 : Measure ℝ).real (Iic x) := by
    ext x; simp [apply_eq_cdfMeasure_real_Iic hF]
  rw [hfun, totalVar_measureReal_Iic_sub, Measure.toSignedMeasure_zero, sub_zero,
    Measure.variation_toSignedMeasure, measure_univ, ENNReal.toReal_one]
theorem totalVar_cdf_eq_one {F : ℝ → ℝ} (hF : F ∈ DF) : totalVar F = 1 := totalVar_of_mem_DF hF
/-- $L^1$ density formula `totalVar (fun x ↦ F x - c * G x) = ∫ x, |p x - c * q x|`. -/
theorem totalVar_sub_smul_of_density {F G p q : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hp_nn : ∀ x, 0 ≤ p x) (hq_nn : ∀ x, 0 ≤ q x) (hp : Integrable p volume)
    (hq : Integrable q volume) (hF : ∀ x, F x = ∫ u in Iic x, p u)
    (hG : ∀ x, G x = ∫ u in Iic x, q u) :
    totalVar (fun x ↦ F x - c * G x) = ∫ x, |p x - c * q x| := by
  have hwd {r : ℝ → ℝ} (hr_nn : ∀ x, 0 ≤ r x) (hr : Integrable r volume) :
      ∃ ρ : Measure ℝ, ∃ _ : IsFiniteMeasure ρ,
        (∀ x, ∫ u in Iic x, r u = ρ.real (Iic x)) ∧ volume.withDensityᵥ r = ρ.toSignedMeasure := by
    have hfin : (∫⁻ x, ENNReal.ofReal (r x) ∂volume) ≠ ⊤ :=
      ofReal_integral_eq_lintegral_ofReal hr (ae_of_all _ hr_nn) ▸ ENNReal.ofReal_ne_top
    let ρ := volume.withDensity (fun x ↦ ENNReal.ofReal (r x))
    let : IsFiniteMeasure ρ := isFiniteMeasure_withDensity hfin
    refine ⟨ρ, inferInstance, fun x ↦ ?_, ?_⟩
    · rw [measureReal_def, withDensity_apply _ measurableSet_Iic,
        ← ofReal_integral_eq_lintegral_ofReal hr.integrableOn (ae_of_all _ hr_nn),
        ENNReal.toReal_ofReal (integral_nonneg hr_nn)]
    · simpa [ENNReal.toReal_ofReal (hr_nn _)] using
        withDensityᵥ_toReal hr.1.aemeasurable.ennreal_ofReal hfin
  have hcq_int : Integrable (fun x ↦ c * q x) volume := hq.const_mul c
  obtain ⟨μ, _, hμ_eq, hsm_p⟩ := hwd hp_nn hp
  obtain ⟨ν, _, hν_eq, hsm_q⟩ := hwd (fun x ↦ mul_nonneg hc (hq_nn x)) hcq_int
  have hfun : (fun x ↦ F x - c * G x) = fun x ↦ μ.real (Iic x) - ν.real (Iic x) := by
    ext x; rw [hF x, hG x, ← integral_const_mul, hμ_eq x, hν_eq x]
  rw [hfun, totalVar_measureReal_Iic_sub, ← hsm_p, ← hsm_q, ← withDensityᵥ_sub hp hcq_int,
    Measure.variation_withDensityᵥ (hp.sub hcq_int), withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← integral_norm_eq_lintegral_eNorm (hp.sub hcq_int).1]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
theorem totalVar_sub_of_density {F G p q : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x) (hq_nn : ∀ x, 0 ≤ q x)
    (hp : Integrable p volume) (hq : Integrable q volume)
    (hF : ∀ x, F x = ∫ u in Iic x, p u) (hG : ∀ x, G x = ∫ u in Iic x, q u) :
    totalVar (F - G) = ∫ x, |p x - q x| := by
  change totalVar (fun x ↦ F x - G x) = ∫ x, |p x - q x|
  simpa [one_mul] using totalVar_sub_smul_of_density zero_le_one hp_nn hq_nn hp hq hF hG
/-- Countable-atom $\ell^1$ formula for `totalVar` of atomic finite-measure differences. -/
theorem totalVar_sum_dirac_sub {ι : Type*} [Countable ι] {x : ι → ℝ} (hx : Function.Injective x)
    {p q : ι → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hq_nn : ∀ k, 0 ≤ q k)
    (hp : Summable p) (hq : Summable q) :
    let μ := Measure.sum (fun k ↦ ENNReal.ofReal (p k) • Measure.dirac (x k))
    let ν := Measure.sum (fun k ↦ ENNReal.ofReal (q k) • Measure.dirac (x k))
    totalVar (fun u ↦ μ.real (Iic u) - ν.real (Iic u)) = ∑' k, |p k - q k| := by
  classical
  intro μ ν; (
  have happly (w : ι → ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
      (Measure.sum fun k ↦ ENNReal.ofReal (w k) • Measure.dirac (x k)) E =
        ∑' k, if x k ∈ E then ENNReal.ofReal (w k) else 0 := by
    rw [Measure.sum_apply _ hE]; congr 1; ext k; simp [Measure.dirac_apply' _ hE, indicator_apply]
  have hfin (w : ι → ℝ) (hw_nn : ∀ k, 0 ≤ w k) (hw : Summable w) :
      IsFiniteMeasure (Measure.sum fun k ↦ ENNReal.ofReal (w k) • Measure.dirac (x k)) :=
    ⟨by simp [happly w MeasurableSet.univ, ← ENNReal.ofReal_tsum_of_nonneg hw_nn hw,
      ENNReal.ofReal_lt_top]⟩
  let : IsFiniteMeasure μ := hfin p hp_nn hp; let : IsFiniteMeasure ν := hfin q hq_nn hq
  let S : Set ℝ := range x; have hS_meas : MeasurableSet S := (countable_range x).measurableSet
  have hc0 (w : ι → ℝ) : (Measure.sum fun k ↦ ENNReal.ofReal (w k) • Measure.dirac (x k)) Sᶜ = 0 :=
    by simp [happly w hS_meas.compl, show ∀ k, x k ∉ Sᶜ from fun k h ↦ h ⟨k, rfl⟩]
  let s : SignedMeasure ℝ := μ.toSignedMeasure - ν.toSignedMeasure
  have hs_compl : s.variation Sᶜ = 0 := le_zero_iff.mp ((VectorMeasure.variation_sub_le Sᶜ).trans_eq
    (by simp [Measure.variation_toSignedMeasure, μ, ν, hc0]))
  have hs_sing (k : ι) : s.variation {x k} = ENNReal.ofReal |p k - q k| := by
    have hat (w : ι → ℝ) :
        (Measure.sum fun j ↦ ENNReal.ofReal (w j) • Measure.dirac (x j)) {x k} =
          ENNReal.ofReal (w k) := by
      rw [happly w (measurableSet_singleton (x k)), tsum_eq_single k]; · simp
      · intro j hj; simp [hx.ne hj]
    rw [VectorMeasure.variation_apply_singleton,
      Measure.toSignedMeasure_sub_apply (measurableSet_singleton (x k)), measureReal_def,
      measureReal_def, hat p, hat q, ENNReal.toReal_ofReal (hp_nn k),
      ENNReal.toReal_ofReal (hq_nn k), Real.eNorm_eq_ofReal_abs]
  have hvar : s.variation univ = ∑' k, ENNReal.ofReal |p k - q k| := by
    rw [← union_compl_self S, measure_union disjoint_compl_right hS_meas.compl, hs_compl, add_zero,
      show S = ⋃ k : ι, ({x k} : Set ℝ) by ext y; simp [S, eq_comm],
      measure_iUnion (fun _ _ hij ↦ disjoint_singleton.mpr (hx.ne hij))
        (fun k ↦ measurableSet_singleton (x k))]; exact tsum_congr hs_sing
  rw [totalVar_measureReal_Iic_sub, hvar, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _)
    (hp.sub hq).abs, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ abs_nonneg _)])
theorem totalVar_sub_of_cdfMeasure_sum_dirac {F G : ℝ → ℝ} (hF : F ∈ DF) (hG : G ∈ DF)
    {ι : Type*} [Countable ι] {x : ι → ℝ} (hx : Function.Injective x) {p q : ι → ℝ}
    (hp_nn : ∀ k, 0 ≤ p k) (hq_nn : ∀ k, 0 ≤ q k) (hp : Summable p) (hq : Summable q)
    (hμ : cdfMeasure F = Measure.sum (fun k ↦ ENNReal.ofReal (p k) • Measure.dirac (x k)))
    (hν : cdfMeasure G = Measure.sum (fun k ↦ ENNReal.ofReal (q k) • Measure.dirac (x k))) :
    totalVar (F - G) = ∑' k, |p k - q k| := by
  have hfun : F - G = fun u ↦ (cdfMeasure F).real (Iic u) - (cdfMeasure G).real (Iic u) := by
    ext u; simp [apply_eq_cdfMeasure_real_Iic hF, apply_eq_cdfMeasure_real_Iic hG]
  rw [hfun, hμ, hν]; exact totalVar_sum_dirac_sub hx hp_nn hq_nn hp hq
private lemma variation_add_of_mutuallySingular {s₁ s₂ : SignedMeasure ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hs₁ : s₁.variation Sᶜ = 0) (hs₂ : s₂.variation S = 0) :
    (s₁ + s₂).variation = s₁.variation + s₂.variation := by
  have hz {v : SignedMeasure ℝ} {T : Set ℝ} (hT : MeasurableSet T) (hv : v.variation T = 0) :
      v.restrict T = 0 := by rwa [← VectorMeasure.variation_eq_zero,
    VectorMeasure.variation_restrict hT, Measure.restrict_eq_zero]
  have hr₁ := VectorMeasure.restrict_add_restrict_compl (v := s₁) hS
  have hr₂ := VectorMeasure.restrict_add_restrict_compl (v := s₂) hS
  rw [hz hS.compl hs₁, add_zero] at hr₁; rw [hz hS hs₂, zero_add] at hr₂
  rw [← Measure.restrict_add_restrict_compl (μ := (s₁ + s₂).variation) hS,
    ← VectorMeasure.variation_restrict hS, ← VectorMeasure.variation_restrict hS.compl,
    VectorMeasure.restrict_add, hr₁, hz hS hs₂, add_zero, VectorMeasure.restrict_add,
    hz hS.compl hs₁, hr₂, zero_add]
/-- Discrete-continuous additivity `totalVar (H_d + H_c) = totalVar H_d + totalVar H_c`. -/
theorem totalVar_add_of_discrete_continuous {μ_d ν_d μ_c ν_c : Measure ℝ}
    [IsFiniteMeasure μ_d] [IsFiniteMeasure ν_d] [IsFiniteMeasure μ_c] [IsFiniteMeasure ν_c]
    [NullSingletonClass μ_c] [NullSingletonClass ν_c]
    (hμ_d : ∃ s : Set ℝ, s.Countable ∧ μ_d sᶜ = 0)
    (hν_d : ∃ s : Set ℝ, s.Countable ∧ ν_d sᶜ = 0) :
    let H_d := fun x ↦ μ_d.real (Iic x) - ν_d.real (Iic x)
    let H_c := fun x ↦ μ_c.real (Iic x) - ν_c.real (Iic x)
    totalVar (H_d + H_c) = totalVar H_d + totalVar H_c := by
  intro H_d H_c; obtain ⟨S₁, hS₁_cnt, hS₁_null⟩ := hμ_d; obtain ⟨S₂, hS₂_cnt, hS₂_null⟩ := hν_d
  let S : Set ℝ := S₁ ∪ S₂; have hS_cnt : S.Countable := hS₁_cnt.union hS₂_cnt
  have hS_meas : MeasurableSet S := hS_cnt.measurableSet
  let s_d := μ_d.toSignedMeasure - ν_d.toSignedMeasure
  let s_c := μ_c.toSignedMeasure - ν_c.toSignedMeasure
  have hfv (v : SignedMeasure ℝ) : IsFiniteMeasure v.variation :=
    SignedMeasure.totalVariation_eq_variation v ▸ inferInstance
  let := hfv s_d; let := hfv s_c
  have hsd_compl : s_d.variation Sᶜ = 0 := le_zero_iff.mp
    ((VectorMeasure.variation_sub_le Sᶜ).trans_eq (by
      simp only [add_apply, Measure.variation_toSignedMeasure]; rw [
        measure_mono_null (compl_subset_compl.mpr subset_union_left) hS₁_null,
        measure_mono_null (compl_subset_compl.mpr subset_union_right) hS₂_null, add_zero]))
  have hsc_S : s_c.variation S = 0 := le_zero_iff.mp ((VectorMeasure.variation_sub_le S).trans_eq
    (by simp only [add_apply, Measure.variation_toSignedMeasure]; rw [
      hS_cnt.measure_zero, hS_cnt.measure_zero, add_zero]))
  have hsum : H_d + H_c = fun x ↦ (μ_d + μ_c).real (Iic x) - (ν_d + ν_c).real (Iic x) := by ext x; (
    simp [H_d, H_c, measureReal_def, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring)
  have hsm_eq : (μ_d + μ_c).toSignedMeasure - (ν_d + ν_c).toSignedMeasure = s_d + s_c := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]; simp only [s_d, s_c]; abel
  rw [hsum, totalVar_measureReal_Iic_sub, hsm_eq,
    variation_add_of_mutuallySingular hS_meas hsd_compl hsc_S, add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← totalVar_measureReal_Iic_sub, ← totalVar_measureReal_Iic_sub]
private lemma totalVar_disc_add_cont {F_d G_d F_c G_c : ℝ → ℝ} (hFd : F_d ∈ DFdisc)
    (hGd : G_d ∈ DFdisc) (hFc : F_c ∈ DFcont) (hGc : G_c ∈ DFcont) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    totalVar ((a • F_d - b • G_d) + (c • F_c - d • G_c)) =
      totalVar (a • F_d - b • G_d) + totalVar (c • F_c - d • G_c) := by
  obtain ⟨hFd_df, S₁, hS₁_cnt, hS₁_null⟩ := mem_DFdisc_iff.mp hFd
  obtain ⟨hGd_df, S₂, hS₂_cnt, hS₂_null⟩ := mem_DFdisc_iff.mp hGd
  have hFc_df := (mem_DFcont_iff.mp hFc).1; have hGc_df := (mem_DFcont_iff.mp hGc).1
  let : NullSingletonClass (cdfMeasure F_c) := (mem_DFcont_iff_nullSingletonClass hFc_df).mp hFc
  let : NullSingletonClass (cdfMeasure G_c) := (mem_DFcont_iff_nullSingletonClass hGc_df).mp hGc
  have hfin (r : ℝ) (F : ℝ → ℝ) : IsFiniteMeasure (ENNReal.ofReal r • cdfMeasure F) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have hns (r : ℝ) (F : ℝ → ℝ) [NullSingletonClass (cdfMeasure F)] :
      NullSingletonClass (ENNReal.ofReal r • cdfMeasure F) := ⟨fun _ ↦ by simp [measure_singleton]⟩
  let := hfin a F_d; let := hfin b G_d; let := hfin c F_c; let := hfin d G_c
  let := hns c F_c; let := hns d G_c
  have hsub {F G : ℝ → ℝ} (hF : F ∈ DF) (hG : G ∈ DF) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
      (fun x ↦ (ENNReal.ofReal u • cdfMeasure F).real (Iic x) -
        (ENNReal.ofReal v • cdfMeasure G).real (Iic x)) = u • F - v • G := by
    ext x; simp [apply_eq_cdfMeasure_real_Iic hF, apply_eq_cdfMeasure_real_Iic hG, measureReal_def,
      ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal hv]
  simpa only [hsub hFd_df hGd_df ha hb, hsub hFc_df hGc_df hc hd] using
    totalVar_add_of_discrete_continuous (μ_d := ENNReal.ofReal a • cdfMeasure F_d)
      (ν_d := ENNReal.ofReal b • cdfMeasure G_d) (μ_c := ENNReal.ofReal c • cdfMeasure F_c)
      (ν_c := ENNReal.ofReal d • cdfMeasure G_c) ⟨S₁, hS₁_cnt, by simp [hS₁_null]⟩
      ⟨S₂, hS₂_cnt, by simp [hS₂_null]⟩
/-- Discrete-continuous variation splitting for `F - (δ * F_d + (1 - δ) * F_c)`. -/
theorem totalVar_sub_convexComb_disc_cont {F F_d F_c : ℝ → ℝ} (hF : F ∈ DFcont)
    (hF_d : F_d ∈ DFdisc) (hF_c : F_c ∈ DFcont) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    totalVar (fun x ↦ F x - (δ * F_d x + (1 - δ) * F_c x)) =
      δ + totalVar (fun x ↦ F x - (1 - δ) * F_c x) := by
  have h := totalVar_disc_add_cont (diracCdf_mem_DFdisc 0) hF_d hF hF_c le_rfl hδ.1 zero_le_one
    (sub_nonneg.mpr hδ.2)
  rw [show (fun x ↦ F x - (δ * F_d x + (1 - δ) * F_c x)) =
      ((0 : ℝ) • diracCdf 0 - δ • F_d) + ((1 : ℝ) • F - (1 - δ) • F_c) by ext x; simp; ring,
    show (fun x ↦ F x - (1 - δ) * F_c x) = F - (1 - δ) • F_c by rfl]
  simpa only [zero_smul, zero_sub, totalVar_neg, totalVar_smul, abs_of_nonneg hδ.1,
    totalVar_of_mem_DF (mem_DFdisc_iff.mp hF_d).1, mul_one, one_smul] using h
/-- Discrete-continuous variation splitting for `(c * F_d + (1 - c) * F_c) - F`. -/
theorem totalVar_convexComb_disc_cont_sub_disc {F_d F_c F : ℝ → ℝ} (hF_d : F_d ∈ DFdisc)
    (hF_c : F_c ∈ DFcont) (hF : F ∈ DFdisc) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    totalVar (fun x ↦ (c * F_d x + (1 - c) * F_c x) - F x) =
      totalVar (fun x ↦ c * F_d x - F x) + (1 - c) := by
  have h := totalVar_disc_add_cont hF_d hF hF_c hF_c hc.1 zero_le_one (sub_nonneg.mpr hc.2) le_rfl
  rw [show (fun x ↦ (c * F_d x + (1 - c) * F_c x) - F x) =
      (c • F_d - (1 : ℝ) • F) + ((1 - c) • F_c - (0 : ℝ) • F_c) by ext x; simp; ring,
    show (fun x ↦ c * F_d x - F x) = c • F_d - F by rfl]
  simpa only [one_smul, zero_smul, sub_zero, totalVar_smul, abs_of_nonneg (sub_nonneg.mpr hc.2),
    totalVar_of_mem_DF (mem_DFcont_iff.mp hF_c).1, mul_one] using h

end Papers.arxiv_2510_24219
